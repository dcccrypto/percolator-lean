/-
  Companions.PushFeed (v2, for the rewritten Core)
    Prices pushed by our own pushers, k-of-N on chain. N registered pusher keys post `(price, conf, pubTime)` per feed in one batched
    `Post`; on every post the program takes the lower median of the fresh posts and accepts it only when at least `k` posts are fresh and
    at least `k` of them agree within `bandBps` of that median. A feed account stores two prices:
    - raw (bytes 8..31): that median, no limit. FeedRelay checks its age and confidence, RiskController compares the mark with it.
    - limited (`limPrice`): what a market follows. It moves towards raw in proportion to the slots since its last step, at most `LIM_BPS` in
      one step, however long the gap was; steps add up (10.5 % in `LIM_SLOTS` slots). A pause clears raw and never touches limited.
    `capUsd` is the open interest, in quote atoms, up to which the pool of a market on this feed opens; only the feed admin raises it. Trades
    between two wallets in Core are bound by the market's `maxOi` alone, which is compared with it once, when the relay is set up.
    Most loosening waits `addDelaySlots`; unpausing, new pausers and RevertTighten act at once, as do removing a key, a pause, a lower cap.
    The first word is "PFR2", not Toly's "FEED": his adapter cannot read the unlimited price.
    Spec: docs/pushfeed-spec.md. Model: Companions/PushFeedModel.lean. Proofs: Companions/PushFeedVerify.lean, Companions/PushFeedLimit.lean.
    Instructions (1-byte opcode): 0 InitRoot, 1 InitSet, 2 InitFeed, 3 Post, 4 Propose, 5 Apply, 6 Cancel, 7 RemoveKey,
    8 Tighten, 9 RevertTighten, 10 SetPause, 11 SetPausers, 12 LowerCap.
-/
import LeanSVM
import Percolator.Layout
import Companions.OldOracle

namespace Companions.PushFeed

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Constants -/

def MAGIC_PFRT : UInt32 := 0x54524650 -- "PFRT"
def TAG_PFRT   : UInt32 := 0x74726670 -- "pfrt" (root PDA seed)
def MAGIC_PSET : UInt32 := 0x54455350 -- "PSET"
def MAGIC_PFDA : UInt32 := 0x41444650 -- "PFDA"
def MAGIC_CLOSED : UInt32 := 0x44534c43 -- "CLSD" (tombstone of a closed feed)
def MAGIC_PFR2 : UInt32 := 0x32524650 -- "PFR2" (first word of a feed)
def PF_VERSION : UInt8 := 2

def KEYS_MAX : UInt64 := 8
/-- Pending-change blocks, cleared as a whole by Apply / Cancel / Tighten: set bytes 104..176 (kind, idx, propose, effective,
    payload), feed bytes 440..496 (kind, propose, effective, policy). -/
def PENDING_SET_WORDS : UInt64 := 9
def PENDING_FEED_WORDS : UInt64 := 8

-- Canon, the same for every cluster (devnet soaks the ELF that ships).
def K_MIN            : UInt64 := 2
def N_MIN            : UInt64 := 3       -- InitSet: at least 3 keys
def AGE_SLOTS_MIN    : UInt64 := 50
def AGE_SLOTS_MAX    : UInt64 := 100
def AGE_SECS_MIN     : UInt64 := 20
def AGE_SECS_MAX     : UInt64 := 60
def FUTURE_SECS_MAX  : UInt64 := 30
def BAND_MIN         : UInt64 := 10
def BAND_MAX         : UInt64 := 100
def CONFCAP_MIN      : UInt64 := 10
def CONFCAP_MAX      : UInt64 := 100
def DELAY_MIN        : UInt64 := 216_000   -- ≈ 24 h at 400 ms
def DELAY_MAX        : UInt64 := 2_160_000
def TTL_MULT         : UInt64 := 7         -- a pending change expires `7 · addDelaySlots` after it became effective

/-- The limited price moves by at most `LIM_BPS` of itself in `LIM_SLOTS` slots (10 % in 36 to 60 s). -/
def LIM_BPS          : UInt64 := 1_000
def LIM_SLOTS        : UInt64 := 150
def LIM_DIV          : UInt64 := 1_500     -- 10_000 * LIM_SLOTS / LIM_BPS
/-- A feed gets no first limited price below this: its steps would round to nothing. -/
def LIM_FIRST_MIN    : UInt64 := 10_000
/-- The limited price follows a quorum price below this only down to this: from less than 10 a tenth rounds to nothing, and the limited price
    could never move again. -/
def LIM_LEAST        : UInt64 := 10
def CAP_MAX          : UInt64 := 100_000_000_000_000 -- capUsd: at most $100M in 1e-6 USD

def EVT_ROOT    : UInt64 := 160
def EVT_SET     : UInt64 := 161
def EVT_FEED    : UInt64 := 162
def EVT_POST    : UInt64 := 163
def EVT_SKIP    : UInt64 := 164
def EVT_AGG     : UInt64 := 165
def EVT_PROPOSE : UInt64 := 166
def EVT_APPLY   : UInt64 := 167
def EVT_CANCEL  : UInt64 := 168
def EVT_REMOVE  : UInt64 := 169
def EVT_TIGHTEN : UInt64 := 170
def EVT_REVERT  : UInt64 := 171
def EVT_PAUSE   : UInt64 := 172
def EVT_PAUSERS : UInt64 := 173
def EVT_CAP     : UInt64 := 174

namespace PFErr
  def badRoot        : UInt64 := 1300 -- not THE root (owner / size / magic)
  def badSet         : UInt64 := 1301 -- not a set of this program (owner / size / magic)
  def badFeed        : UInt64 := 1302 -- not a feed of this program (owner / size / magics)
  def setMismatch    : UInt64 := 1303 -- the feed is bound to another set
  def notAdmin       : UInt64 := 1304
  def notGuardian    : UInt64 := 1305
  def notPusher      : UInt64 := 1306 -- the signer is not live key `keyIdx` of the set (or not active yet)
  def badParams      : UInt64 := 1307 -- outside the canon
  def badKeys        : UInt64 := 1308 -- zero / duplicate key, or the key invariants (2k > nLive, k ≤ nLive) would break
  def pendingBusy    : UInt64 := 1309 -- a change is already pending (Cancel first)
  def noPending      : UInt64 := 1310
  def tooEarly       : UInt64 := 1311 -- Apply before effectiveSlot
  def expired        : UInt64 := 1312 -- Apply after the pending change expired
  def notTighter     : UInt64 := 1313 -- Tighten would loosen a parameter
  def notPauser      : UInt64 := 1314 -- not guardian / admin, or a pauser that is disarmed or tries to unpause
  def alreadyInit    : UInt64 := 1315
  def notUpgradeAuth : UInt64 := 1316
  def badBatch       : UInt64 := 1317 -- Post: B = 0, B > 28, too few accounts or short data
  def badRecipient   : UInt64 := 1318 -- CloseFeed Apply: recipient is not the admin
end PFErr

-- Post per-entry skip codes (logged with EVT_SKIP; the batch continues).
namespace Skip
  def price    : UInt64 := 1 -- price = 0 or > MAX_PRICE
  def conf     : UInt64 := 2 -- conf · 1e4 > confCapBps · price
  def future   : UInt64 := 3 -- pubTime > clock.ts + maxFutureSecs
  def old      : UInt64 := 4 -- clock.ts > pubTime + maxAgeSecs
  def replay   : UInt64 := 5 -- same key generation: pubTime older than the stored post
  def sameSlot : UInt64 := 6 -- same key generation: a post from this key already landed in this slot
  def policy   : UInt64 := 7 -- policyTag != first 4 bytes of the feed's policyHash
end Skip

/-! ### Exact byte offsets -/

/- PushRoot: PDA `["pfrt"]`, one per program, created by the upgrade authority. -/
namespace RootOff
  def size           : UInt64 := 192
  def magic          : UInt64 := 0   -- u32 "PFRT"
  def version        : UInt64 := 4   -- u8
  def bump           : UInt64 := 5   -- u8 (canonical bump of ["pfrt"])
  def admin          : UInt64 := 8   -- Pubkey (protocol Squads vault: sets, feeds, every loosening change through the delay)
  def guardian       : UInt64 := 40  -- Pubkey (Squads fast path: RemoveKey, pause/unpause, RevertTighten, SetPausers, Cancel)
  def pauser0        : UInt64 := 72  -- Pubkey (ops hot key: one pause, then disarmed)
  def pauser1        : UInt64 := 104 -- Pubkey
  def armed0         : UInt64 := 136 -- u8 (1 = may pause once)
  def armed1         : UInt64 := 137 -- u8
  def addDelaySlots  : UInt64 := 144 -- u64 (canon DELAY_MIN..DELAY_MAX)
  def setCount       : UInt64 := 152 -- u64 (informational)
  def feedCount      : UInt64 := 160 -- u64 (informational)
end RootOff
/-- Rent-exempt minimum of the root: `(128 + size) · 3480 · 2` lamports (Rent::default; the live rent is lower). -/
def ROOT_RENT : UInt64 := 2_227_200

/- InitRoot data (152 B). -/
namespace RootIx
  def size          : UInt64 := 152
  def admin         : UInt64 := 8
  def guardian      : UInt64 := 40
  def pauser0       : UInt64 := 72
  def pauser1       : UInt64 := 104
  def addDelaySlots : UInt64 := 136
end RootIx

/- Parameter block (6 × u64), used in the set, in its `prev` copy, in a pending SetParams and in Tighten data. -/
namespace ParOff
  def k            : UInt64 := 0
  def maxAgeSlots  : UInt64 := 8
  def maxAgeSecs   : UInt64 := 16
  def maxFutureSecs : UInt64 := 24
  def bandBps      : UInt64 := 32
  def confCapBps   : UInt64 := 40
  def size         : UInt64 := 48
end ParOff

/- PushSet: 640 B, owned by this program, created by the client and initialised by the admin. -/
namespace SetOff
  def size       : UInt64 := 640
  def magic      : UInt64 := 0   -- u32 "PSET"
  def version    : UInt64 := 4   -- u8
  def nLive      : UInt64 := 5   -- u8 (live keys)
  def params     : UInt64 := 8   -- ParOff block (48 B) to 56
  def prev       : UInt64 := 56  -- ParOff block before the last Tighten (RevertTighten), to 104
  def pKind      : UInt64 := 104 -- u8 (0 none, 1 AddKey, 2 SetParams)
  def pIdx       : UInt64 := 105 -- u8 (AddKey: key index)
  def pPropose   : UInt64 := 112 -- u64 proposeSlot
  def pEffective : UInt64 := 120 -- u64 effectiveSlot
  def pPayload   : UInt64 := 128 -- 48 B: AddKey = Pubkey; SetParams = ParOff block; to 176
  def keys       : UInt64 := 200 -- KeyOff × 8, to 584
end SetOff

namespace KeyOff
  def size       : UInt64 := 48
  def key        : UInt64 := 0   -- Pubkey
  def activeFrom : UInt64 := 32  -- u64 slot
  def gen        : UInt64 := 40  -- u32 (starts at 1; +1 on every add / remove of this index)
  def live       : UInt64 := 44  -- u8
end KeyOff

/- PushFeed feed: 576 B per token, owned by this program. Bytes 8..31 (raw price, conf, publishSlot) sit where Toly's Custom FEED has them. -/
namespace FeedOff
  def size       : UInt64 := 576
  -- 0..31: OracleAdapter.FeedOff (magic "PFR2", raw price, conf, publishSlot)
  def magic2     : UInt64 := 32  -- u32 "PFDA"
  def version    : UInt64 := 36  -- u8
  def paused     : UInt64 := 37  -- u8
  def unitExp    : UInt64 := 38  -- u8 (i8 exponent of the price unit; immutable; informational)
  def set        : UInt64 := 40  -- Pubkey (immutable)
  def policyHash : UInt64 := 72  -- [32] (changed only through the delay)
  def lastAggSlot : UInt64 := 104 -- u64
  def aggCount   : UInt64 := 112 -- u64
  def posts      : UInt64 := 120 -- PostOff × 8, to 440
  def pKind      : UInt64 := 440 -- u8 (0 none, 3 SetPolicy, 4 CloseFeed)
  def pPropose   : UInt64 := 448 -- u64
  def pEffective : UInt64 := 456 -- u64
  def pPolicy    : UInt64 := 464 -- [32], to 496
  def pCap       : UInt64 := 496 -- u64 (SetPolicy: the new capUsd)
  def limPrice   : UInt64 := 512 -- u64 the limited price (0 = none yet)
  def limSlot    : UInt64 := 520 -- u64 the slot from which the limit counts
  def capUsd     : UInt64 := 528 -- u64 largest open interest of a market on this feed, 1e-6 USD
  def aggTime    : UInt64 := 536 -- u64 the clock (unix s) when the pushers last agreed anew. Slots do not count while the chain stands still
end FeedOff

namespace PostOff
  def size     : UInt64 := 40
  def price    : UInt64 := 0
  def conf     : UInt64 := 8
  def pubTime  : UInt64 := 16
  def postSlot : UInt64 := 24
  def gen      : UInt64 := 32  -- u32
end PostOff

/- Post data: `[3, keyIdx, B, pad×5, batchDigest[32], B × entry]`, entry 32 B. -/
namespace PostIx
  def keyIdx   : UInt64 := 1
  def count    : UInt64 := 2
  def digest   : UInt64 := 8
  def entries  : UInt64 := 40
  def entSize  : UInt64 := 32
  def ePrice   : UInt64 := 0
  def eConf    : UInt64 := 8
  def ePubTime : UInt64 := 16
  def eTag     : UInt64 := 24  -- u32 (= first 4 bytes of the feed's policyHash, LE)
end PostIx
def BATCH_MAX : UInt64 := 28

theorem layout_sizes_valid :
    SetOff.keys + KEYS_MAX * KeyOff.size ≤ SetOff.size ∧ SetOff.pPayload + ParOff.size ≤ SetOff.keys ∧
    FeedOff.posts + KEYS_MAX * PostOff.size ≤ FeedOff.pKind ∧ FeedOff.pCap + 8 ≤ FeedOff.limPrice ∧
    FeedOff.limPrice + 8 = FeedOff.limSlot ∧ FeedOff.limSlot + 8 = FeedOff.capUsd ∧ FeedOff.capUsd + 8 = FeedOff.aggTime ∧ FeedOff.aggTime + 8 ≤ FeedOff.size ∧
    OracleAdapter.FeedOff.size ≤ FeedOff.magic2 ∧ RootOff.feedCount + 8 ≤ RootOff.size := by decide

/-- PF12 `layout_custom_words`: raw price, conf and publishSlot are where Toly's Custom FEED record has them; the magic is another one,
    so his parser refuses a feed of this program. -/
theorem layout_custom_words : MAGIC_PFR2 ≠ OracleAdapter.MAGIC_FEED ∧ MAGIC_CLOSED ≠ MAGIC_PFR2 ∧
    OracleAdapter.FeedOff.magic = 0 ∧ OracleAdapter.FeedOff.price = 8 ∧ OracleAdapter.FeedOff.conf = 16 ∧
    OracleAdapter.FeedOff.publishSlot = 24 ∧ OracleAdapter.FeedOff.size = 32 ∧ OracleAdapter.FEED_CUSTOM = 0 := by decide

/-- The pending blocks cleared by Apply / Cancel / Tighten are exactly kind..payload (set) and kind..cap (feed), 8-aligned. -/
theorem layout_pending_blocks :
    SetOff.pKind % 8 = 0 ∧ SetOff.pKind + 8 * PENDING_SET_WORDS = SetOff.pPayload + ParOff.size ∧
    FeedOff.pKind % 8 = 0 ∧ FeedOff.pKind + 8 * PENDING_FEED_WORDS = FeedOff.pCap + 8 := by decide

/-! ### Pure parts (UInt64), linked to the Nat model in Companions.PushFeedVerify -/

/-- Model `counts`: the post `(price, conf, pubTime, postSlot, postGen)` at a key `(live, activeFrom, keyGen)` counts toward the quorum. -/
def countsU (live : UInt8) (activeFrom keyGen : UInt64) (price conf pubTime postSlot postGen : UInt64)
    (nowSlot nowTs maxAgeSlots maxAgeSecs confCap : UInt64) : Bool :=
  live == 1 && activeFrom <= nowSlot && postGen == keyGen &&
  postSlot <= nowSlot && nowSlot - postSlot <= maxAgeSlots &&
  (nowTs <= pubTime || nowTs - pubTime <= maxAgeSecs) &&
  price > 0 && price <= MAX_PRICE &&
  conf <= price * confCap / BPS_DEN

/-- Model `within`: `|x - m| · 1e4 ≤ band · m` (x, m ≤ MAX_PRICE, band ≤ 1e4: no overflow). -/
def withinU (band m x : UInt64) : Bool :=
  (if x <= m then m - x else x - m) * BPS_DEN <= band * m

/-- The canon on a parameter block (k, maxAgeSlots, maxAgeSecs, maxFutureSecs, bandBps, confCapBps). -/
def paramsCanon (k aSl aSe fut band cap : UInt64) : Bool :=
  k >= K_MIN && k <= KEYS_MAX &&
  aSl >= AGE_SLOTS_MIN && aSl <= AGE_SLOTS_MAX &&
  aSe >= AGE_SECS_MIN && aSe <= AGE_SECS_MAX &&
  fut <= FUTURE_SECS_MAX &&
  band >= BAND_MIN && band <= BAND_MAX &&
  cap >= CONFCAP_MIN && cap <= CONFCAP_MAX

/-- PF15: a strict majority of the live keys is needed and a quorum is reachable: `2k > nLive` and `k ≤ nLive`. -/
def keysOk (k nLive : UInt64) : Bool := k * 2 > nLive && k <= nLive

/-- The next limited price: from `lim` towards the quorum price `raw`, at most `lim * min dt LIM_SLOTS / LIM_DIV`. Without a limited price
    the quorum price is taken as it is, unless it is too small to be limited. -/
def limitU (lim raw dt : UInt64) : UInt64 :=
  if lim == 0 then (if raw >= LIM_FIRST_MIN then raw else 0)
  else
    let d := if dt < LIM_SLOTS then dt else LIM_SLOTS
    let room := lim * d / LIM_DIV
    if raw >= lim then (if raw - lim > room then lim + room else raw)
    else (if lim - raw > room then lim - room else raw)

/-- The quorum price as the limited price follows it. -/
def limRaw (raw : UInt64) : UInt64 := if raw < LIM_LEAST then LIM_LEAST else raw

/-- The slot from which the limit counts next: now, except when the step rounded to nothing (then the time is not lost). -/
def limitSlotU (lim raw next limSlot nowSlot : UInt64) : UInt64 := if next == lim && raw != lim then limSlot else nowSlot

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getClock : SolanaM (UInt64 × UInt64) := OldOracle.getClockSlotAndTs

@[inline] def keyIsZero (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return (a ||| b ||| c ||| d) == 0

theorem loop_dec (i count : UInt64) (h : ¬ (i >= count)) : (count - (i + 1)).toNat < (count - i).toNat := by
  have hlt : i.toNat < count.toNat := by
    exact Nat.lt_of_not_ge (fun hge => h (UInt64.le_iff_toNat_le.mpr hge))
  have hc : count.toNat < 18446744073709551616 := count.toNat_lt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

@[noinline] def checkRoot (root : AccountView) (progId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr root) progId) PFErr.badRoot
  SolanaM.require ((← AccountView.dataLen root) == RootOff.size) PFErr.badRoot
  let g := AccountView.dataPtr root
  SolanaM.require ((← loadU32 g RootOff.magic) == MAGIC_PFRT) PFErr.badRoot
  return g

@[noinline] def checkSet (set : AccountView) (progId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr set) progId) PFErr.badSet
  SolanaM.require ((← AccountView.dataLen set) == SetOff.size) PFErr.badSet
  let sd := AccountView.dataPtr set
  SolanaM.require ((← loadU32 sd SetOff.magic) == MAGIC_PSET) PFErr.badSet
  return sd

/-- `feed` is a live feed of this program bound to `set` (owner, size, both magics, set key). -/
@[noinline] def checkFeed (feed set : AccountView) (progId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) progId) PFErr.badFeed
  SolanaM.require ((← AccountView.dataLen feed) == FeedOff.size) PFErr.badFeed
  let fd := AccountView.dataPtr feed
  SolanaM.require ((← loadU32 fd OracleAdapter.FeedOff.magic) == MAGIC_PFR2) PFErr.badFeed
  SolanaM.require ((← loadU32 fd FeedOff.magic2) == MAGIC_PFDA) PFErr.badFeed
  requireKeyEq (fd + FeedOff.set) (AccountView.keyPtr set) PFErr.setMismatch
  return fd

/-- `signer` signed and is the root's admin. -/
@[noinline] def requireAdmin (g : Ptr) (signer : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  requireKeyEq (AccountView.keyPtr signer) (g + RootOff.admin) PFErr.notAdmin

/-- `signer` signed and is the root's guardian. -/
@[noinline] def requireGuardian (g : Ptr) (signer : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  requireKeyEq (AccountView.keyPtr signer) (g + RootOff.guardian) PFErr.notGuardian

/-- `signer` signed and is the admin or the guardian. -/
@[noinline] def requireAdminOrGuardian (g : Ptr) (signer : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  let isA ← pubkeyEq (AccountView.keyPtr signer) (g + RootOff.admin)
  let isG ← pubkeyEq (AccountView.keyPtr signer) (g + RootOff.guardian)
  SolanaM.require (isA || isG) PFErr.notGuardian

/-- The parameter block at `p` is in the canon. -/
@[noinline] def requireCanon (p : Ptr) : SolanaM Unit := do
  let k ← loadU64 p ParOff.k
  let aSl ← loadU64 p ParOff.maxAgeSlots
  let aSe ← loadU64 p ParOff.maxAgeSecs
  let fut ← loadU64 p ParOff.maxFutureSecs
  let band ← loadU64 p ParOff.bandBps
  let cap ← loadU64 p ParOff.confCapBps
  SolanaM.require (paramsCanon k aSl aSe fut band cap) PFErr.badParams

/-- Copy one 48 B parameter block. -/
@[inline] def copyParams (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst ParOff.k (← loadU64 src ParOff.k)
  storeU64 dst ParOff.maxAgeSlots (← loadU64 src ParOff.maxAgeSlots)
  storeU64 dst ParOff.maxAgeSecs (← loadU64 src ParOff.maxAgeSecs)
  storeU64 dst ParOff.maxFutureSecs (← loadU64 src ParOff.maxFutureSecs)
  storeU64 dst ParOff.bandBps (← loadU64 src ParOff.bandBps)
  storeU64 dst ParOff.confCapBps (← loadU64 src ParOff.confCapBps)

/-- Key entry `i` of the set at `sd`, post slot `i` of the feed at `fd` (`i < 8` is checked before every use; the mask keeps the address
    compiler-boundable for lean-svm's store checks). -/
@[inline] def keyEnt (sd : Ptr) (i : UInt64) : Ptr := sd + SetOff.keys + (i &&& 7) * KeyOff.size
@[inline] def postEnt (fd : Ptr) (i : UInt64) : Ptr := fd + FeedOff.posts + (i &&& 7) * PostOff.size

/-- No live key at an index `j ∈ [i, 8)`, `j ≠ skip`, equals `keyPtr` (PF14 distinct keys). -/
def liveKeyDupLoop (sd keyPtr : Ptr) (skip i : UInt64) : SolanaM Unit := do
  if h : i >= KEYS_MAX then
    return ()
  else
    if i != skip then
      let e := keyEnt sd i
      if (← loadU8 e KeyOff.live) == 1 then
        SolanaM.require (!(← pubkeyEq (e + KeyOff.key) keyPtr)) PFErr.badKeys
    liveKeyDupLoop sd keyPtr skip (i + 1)
termination_by (KEYS_MAX - i).toNat
decreasing_by exact loop_dec i KEYS_MAX h

/-! ### Aggregation (SPEC §5, model `aggregate`) -/

/-- Byte offset of scratch slot `j` (`j < 8` at every use; the mask makes the stack offset compiler-boundable, lean-svm stack rule). -/
@[inline] def slotOff (j : UInt64) : UInt64 := (j &&& 7) * 8

/-- Number of `j < n` with `arr[j] ≤ v` (model `cntLe`). -/
def cntLeLoop (arr : Ptr) (n v i acc : UInt64) : SolanaM UInt64 := do
  if h : i >= n then
    return acc
  else
    let x ← loadU64 arr (slotOff i)
    cntLeLoop arr n v (i + 1) (if x <= v then acc + 1 else acc)
termination_by (n - i).toNat
decreasing_by exact loop_dec i n h

/-- Least `arr[i]`, `i ∈ [i, n)`, with at least `need` elements at or below it (model `lowerMedian` with `need = midIdx n + 1`). -/
def medLoop (arr : Ptr) (n need i best : UInt64) : SolanaM UInt64 := do
  if h : i >= n then
    return best
  else
    let x ← loadU64 arr (slotOff i)
    let c ← cntLeLoop arr n x 0 0
    medLoop arr n need (i + 1) (if c >= need && x < best then x else best)
termination_by (n - i).toNat
decreasing_by exact loop_dec i n h

/-- Lower median of `arr[0..n)`, `1 ≤ n ≤ 8`. -/
def lowerMedianU (arr : Ptr) (n : UInt64) : SolanaM UInt64 :=
  medLoop arr n ((n - 1) / 2 + 1) 0 0xFFFFFFFFFFFFFFFF

/- Aggregation scratch (one `stackAlloc`): three 8-slot arrays for the counted posts, two for the agreement set,
    then the loop context words (kept in memory so every outlined loop takes at most 5 arguments: SBF passes no
    more in registers, and lean-svm's strict replay refuses a branch on the result of a stack-packed call). -/
namespace Scr
def prices : UInt64 := 0
def confs : UInt64 := 64
def slots : UInt64 := 128
def aConfs : UInt64 := 192
def aSlots : UInt64 := 256
def nowSlot : UInt64 := 320
def nowTs : UInt64 := 328
def med : UInt64 := 336
def band : UInt64 := 344
def size : UInt64 := 352
end Scr

/-- Collect the counted posts (model `freshPosts`, index order) into the scratch arrays at `buf`; returns their number. -/
def collectLoop (sd fd buf : Ptr) (i nF : UInt64) : SolanaM UInt64 := do
  if h : i >= KEYS_MAX then
    return nF
  else
    let e := keyEnt sd i
    let p := postEnt fd i
    let price ← loadU64 p PostOff.price
    let conf ← loadU64 p PostOff.conf
    let postSlot ← loadU64 p PostOff.postSlot
    let ok := countsU (← loadU8 e KeyOff.live) (← loadU64 e KeyOff.activeFrom) (← loadU32 e KeyOff.gen).toUInt64
      price conf (← loadU64 p PostOff.pubTime) postSlot (← loadU32 p PostOff.gen).toUInt64
      (← loadU64 buf Scr.nowSlot) (← loadU64 buf Scr.nowTs)
      (← loadU64 sd (SetOff.params + ParOff.maxAgeSlots)) (← loadU64 sd (SetOff.params + ParOff.maxAgeSecs))
      (← loadU64 sd (SetOff.params + ParOff.confCapBps))
    if ok then
      storeU64 buf (Scr.prices + slotOff nF) price
      storeU64 buf (Scr.confs + slotOff nF) conf
      storeU64 buf (Scr.slots + slotOff nF) postSlot
    collectLoop sd fd buf (i + 1) (if ok then nF + 1 else nF)
termination_by (KEYS_MAX - i).toNat
decreasing_by exact loop_dec i KEYS_MAX h

/-- Agreement set A (model `A`): copy `confs[j]`, `slots[j]` of every `j < n` with `withinU band m prices[j]` to `aConfs`, `aSlots`;
    returns `|A|`. -/
def bandLoop (buf : Ptr) (n i nA : UInt64) : SolanaM UInt64 := do
  if h : i >= n then
    return nA
  else
    let x ← loadU64 buf (Scr.prices + slotOff i)
    let inBand := withinU (← loadU64 buf Scr.band) (← loadU64 buf Scr.med) x
    if inBand then
      storeU64 buf (Scr.aConfs + slotOff nA) (← loadU64 buf (Scr.confs + slotOff i))
      storeU64 buf (Scr.aSlots + slotOff nA) (← loadU64 buf (Scr.slots + slotOff i))
    bandLoop buf n (i + 1) (if inBand then nA + 1 else nA)
termination_by (n - i).toNat
decreasing_by exact loop_dec i n h

/-- The `k`-th newest of the slots `arr[0..n)`, `1 ≤ k ≤ n ≤ 8`: at least `k` of them are as new (model `kthNewest`). -/
def kthNewestU (arr : Ptr) (n k : UInt64) : SolanaM UInt64 :=
  medLoop arr n (n - k + 1) 0 0xFFFFFFFFFFFFFFFF

/-- Run the aggregation for the feed at `fd` under the set at `sd` after a post of `price`, and write the raw price on a NEW agreement
    (SPEC §5). An agreement is new only if this post is one of those that agree and the `k`-th newest of them is later than the last
    agreement: a post outside the agreeing set, or one beside an old post, renews nothing. The slot of an agreement is that `k`-th newest
    post, for every reader (`publishSlot`, `lastAggSlot`, the limit); its time is the clock at which the `k`-th of them had posted.
    Returns 1 if the record was written, 0 otherwise. -/
@[noinline] def aggregateFeed (sd fd : Ptr) (nowSlot nowTs price : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc Scr.size
  let k ← loadU64 sd (SetOff.params + ParOff.k)
  -- canon (k ≤ 8 = the scratch arrays' size); also makes this outlined helper fallible, which lean-svm#60 needs for its early returns
  SolanaM.require (k <= KEYS_MAX) PFErr.badParams
  storeU64 buf Scr.nowSlot nowSlot
  storeU64 buf Scr.nowTs nowTs
  let nF ← collectLoop sd fd buf 0 0
  if k == 0 then return 0
  if nF < k then return 0
  let m ← lowerMedianU (buf + Scr.prices) nF
  storeU64 buf Scr.med m
  let band ← loadU64 sd (SetOff.params + ParOff.bandBps)
  storeU64 buf Scr.band band
  if !(withinU band m price) then return 0
  let nA ← bandLoop buf nF 0 0
  if nA < k then return 0
  let c ← lowerMedianU (buf + Scr.aConfs) nA
  -- as new as the k-th newest of the posts that agree: an old post beside a fresh quorum does not make the price old
  let pubS ← kthNewestU (buf + Scr.aSlots) nA k
  if pubS <= (← loadU64 fd OracleAdapter.FeedOff.publishSlot) then return 0
  storeU64 fd OracleAdapter.FeedOff.price m
  storeU64 fd OracleAdapter.FeedOff.conf c
  storeU64 fd OracleAdapter.FeedOff.publishSlot pubS
  storeU64 fd FeedOff.lastAggSlot pubS
  storeU64 fd FeedOff.aggTime nowTs
  storeU64 fd FeedOff.aggCount ((← loadU64 fd FeedOff.aggCount) + 1)
  return 1

/-- After a new agreement: move the limited price; `nowSlot` is the slot of the agreement. The only place besides `InitFeed` and `CloseFeed` that writes it. -/
@[noinline] def limitFeed (fd : Ptr) (nowSlot : UInt64) : SolanaM Unit := do
  let raw := limRaw (← loadU64 fd OracleAdapter.FeedOff.price)
  let lim ← loadU64 fd FeedOff.limPrice
  let ls ← loadU64 fd FeedOff.limSlot
  let next := limitU lim raw (if nowSlot > ls then nowSlot - ls else 0)
  storeU64 fd FeedOff.limPrice next
  storeU64 fd FeedOff.limSlot (limitSlotU lim raw next ls nowSlot)

/-! ### Post (SPEC §4) -/

/-- Post per-entry checks (SPEC §4): 0 = accept, else the `Skip` code of the first failed check. -/
def skipCode (price conf pubTime nowSlot nowTs cap fut ageS : UInt64) (sameGen : Bool) (oldPub oldSlot : UInt64)
    (tag ptag : UInt32) : UInt64 :=
  if !(price > 0 && price <= MAX_PRICE) then Skip.price
  else if !(conf <= price * cap / BPS_DEN) then Skip.conf
  else if pubTime > nowTs + fut then Skip.future
  else if !(nowTs <= pubTime || nowTs - pubTime <= ageS) then Skip.old
  else if sameGen && pubTime < oldPub then Skip.replay
  else if sameGen && nowSlot <= oldSlot then Skip.sameSlot
  else if tag != ptag then Skip.policy
  else 0

/-- One batch entry for feed `feed` (data at `ent`), by key index `ki` of the set at `sd`. Per-entry checks skip with a log code. -/
@[noinline] def postOne (sd : Ptr) (set feed : AccountView) (progId ent : Ptr) (ki nowSlot nowTs keyGen : UInt64) : SolanaM UInt64 := do
  requireNonDup feed
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  let fd ← checkFeed feed set progId
  let price ← loadU64 ent PostIx.ePrice
  let conf ← loadU64 ent PostIx.eConf
  let pubTime ← loadU64 ent PostIx.ePubTime
  let p := postEnt fd ki
  let sameGen := (← loadU32 p PostOff.gen).toUInt64 == keyGen
  let cap ← loadU64 sd (SetOff.params + ParOff.confCapBps)
  let fut ← loadU64 sd (SetOff.params + ParOff.maxFutureSecs)
  let ageS ← loadU64 sd (SetOff.params + ParOff.maxAgeSecs)
  let oldPub ← loadU64 p PostOff.pubTime
  let oldSlot ← loadU64 p PostOff.postSlot
  let tag ← loadU32 ent PostIx.eTag
  let ptag ← loadU32 fd FeedOff.policyHash
  let skip := skipCode price conf pubTime nowSlot nowTs cap fut ageS sameGen oldPub oldSlot tag ptag
  if skip != 0 then
    log64 EVT_SKIP ki skip price pubTime
    return 0
  storeU64 p PostOff.price price
  storeU64 p PostOff.conf conf
  storeU64 p PostOff.pubTime pubTime
  storeU64 p PostOff.postSlot nowSlot
  storeU32 p PostOff.gen keyGen.toUInt32
  if (← loadU8 fd FeedOff.paused) != 0 then return 0
  let w ← aggregateFeed sd fd nowSlot nowTs price
  if w == 1 then
    limitFeed fd (← loadU64 fd OracleAdapter.FeedOff.publishSlot)
    log64 EVT_AGG (← loadU64 fd OracleAdapter.FeedOff.price) (← loadU64 fd FeedOff.limPrice)
      (← loadU64 fd OracleAdapter.FeedOff.publishSlot) (← loadU64 fd FeedOff.aggCount)
  return w

/-- The batch walk, unrolled: entry `j` (`j < b ≤ BATCH_MAX`) is account `2 + j`. lean-svm's store checks track an account cursor only
    by its fixed index, so a loop over the feed accounts (cursor carried across iterations) cannot write them; each step therefore
    re-checks the account count with a constant (`n ≥ 3 + j`; implied by `n ≥ 2 + b`). Returns the number of records written. -/
def postChain (n : UInt64) (sd : Ptr) (set : AccountView) (progId ixp : Ptr) (ki nowSlot nowTs keyGen b : UInt64) :
    SolanaM UInt64 := do
  SolanaM.require (n >= 3) PFErr.badBatch
  let c0 ← AccountView.nextCursor set
  let w0 ← postOne sd set c0 progId (ixp + 40) ki nowSlot nowTs keyGen
  let s0 := w0
  if b < 2 then return s0
  SolanaM.require (n >= 4) PFErr.badBatch
  let c1 ← AccountView.nextCursor c0
  let w1 ← postOne sd set c1 progId (ixp + 72) ki nowSlot nowTs keyGen
  let s1 := s0 + w1
  if b < 3 then return s1
  SolanaM.require (n >= 5) PFErr.badBatch
  let c2 ← AccountView.nextCursor c1
  let w2 ← postOne sd set c2 progId (ixp + 104) ki nowSlot nowTs keyGen
  let s2 := s1 + w2
  if b < 4 then return s2
  SolanaM.require (n >= 6) PFErr.badBatch
  let c3 ← AccountView.nextCursor c2
  let w3 ← postOne sd set c3 progId (ixp + 136) ki nowSlot nowTs keyGen
  let s3 := s2 + w3
  if b < 5 then return s3
  SolanaM.require (n >= 7) PFErr.badBatch
  let c4 ← AccountView.nextCursor c3
  let w4 ← postOne sd set c4 progId (ixp + 168) ki nowSlot nowTs keyGen
  let s4 := s3 + w4
  if b < 6 then return s4
  SolanaM.require (n >= 8) PFErr.badBatch
  let c5 ← AccountView.nextCursor c4
  let w5 ← postOne sd set c5 progId (ixp + 200) ki nowSlot nowTs keyGen
  let s5 := s4 + w5
  if b < 7 then return s5
  SolanaM.require (n >= 9) PFErr.badBatch
  let c6 ← AccountView.nextCursor c5
  let w6 ← postOne sd set c6 progId (ixp + 232) ki nowSlot nowTs keyGen
  let s6 := s5 + w6
  if b < 8 then return s6
  SolanaM.require (n >= 10) PFErr.badBatch
  let c7 ← AccountView.nextCursor c6
  let w7 ← postOne sd set c7 progId (ixp + 264) ki nowSlot nowTs keyGen
  let s7 := s6 + w7
  if b < 9 then return s7
  SolanaM.require (n >= 11) PFErr.badBatch
  let c8 ← AccountView.nextCursor c7
  let w8 ← postOne sd set c8 progId (ixp + 296) ki nowSlot nowTs keyGen
  let s8 := s7 + w8
  if b < 10 then return s8
  SolanaM.require (n >= 12) PFErr.badBatch
  let c9 ← AccountView.nextCursor c8
  let w9 ← postOne sd set c9 progId (ixp + 328) ki nowSlot nowTs keyGen
  let s9 := s8 + w9
  if b < 11 then return s9
  SolanaM.require (n >= 13) PFErr.badBatch
  let c10 ← AccountView.nextCursor c9
  let w10 ← postOne sd set c10 progId (ixp + 360) ki nowSlot nowTs keyGen
  let s10 := s9 + w10
  if b < 12 then return s10
  SolanaM.require (n >= 14) PFErr.badBatch
  let c11 ← AccountView.nextCursor c10
  let w11 ← postOne sd set c11 progId (ixp + 392) ki nowSlot nowTs keyGen
  let s11 := s10 + w11
  if b < 13 then return s11
  SolanaM.require (n >= 15) PFErr.badBatch
  let c12 ← AccountView.nextCursor c11
  let w12 ← postOne sd set c12 progId (ixp + 424) ki nowSlot nowTs keyGen
  let s12 := s11 + w12
  if b < 14 then return s12
  SolanaM.require (n >= 16) PFErr.badBatch
  let c13 ← AccountView.nextCursor c12
  let w13 ← postOne sd set c13 progId (ixp + 456) ki nowSlot nowTs keyGen
  let s13 := s12 + w13
  if b < 15 then return s13
  SolanaM.require (n >= 17) PFErr.badBatch
  let c14 ← AccountView.nextCursor c13
  let w14 ← postOne sd set c14 progId (ixp + 488) ki nowSlot nowTs keyGen
  let s14 := s13 + w14
  if b < 16 then return s14
  SolanaM.require (n >= 18) PFErr.badBatch
  let c15 ← AccountView.nextCursor c14
  let w15 ← postOne sd set c15 progId (ixp + 520) ki nowSlot nowTs keyGen
  let s15 := s14 + w15
  if b < 17 then return s15
  SolanaM.require (n >= 19) PFErr.badBatch
  let c16 ← AccountView.nextCursor c15
  let w16 ← postOne sd set c16 progId (ixp + 552) ki nowSlot nowTs keyGen
  let s16 := s15 + w16
  if b < 18 then return s16
  SolanaM.require (n >= 20) PFErr.badBatch
  let c17 ← AccountView.nextCursor c16
  let w17 ← postOne sd set c17 progId (ixp + 584) ki nowSlot nowTs keyGen
  let s17 := s16 + w17
  if b < 19 then return s17
  SolanaM.require (n >= 21) PFErr.badBatch
  let c18 ← AccountView.nextCursor c17
  let w18 ← postOne sd set c18 progId (ixp + 616) ki nowSlot nowTs keyGen
  let s18 := s17 + w18
  if b < 20 then return s18
  SolanaM.require (n >= 22) PFErr.badBatch
  let c19 ← AccountView.nextCursor c18
  let w19 ← postOne sd set c19 progId (ixp + 648) ki nowSlot nowTs keyGen
  let s19 := s18 + w19
  if b < 21 then return s19
  SolanaM.require (n >= 23) PFErr.badBatch
  let c20 ← AccountView.nextCursor c19
  let w20 ← postOne sd set c20 progId (ixp + 680) ki nowSlot nowTs keyGen
  let s20 := s19 + w20
  if b < 22 then return s20
  SolanaM.require (n >= 24) PFErr.badBatch
  let c21 ← AccountView.nextCursor c20
  let w21 ← postOne sd set c21 progId (ixp + 712) ki nowSlot nowTs keyGen
  let s21 := s20 + w21
  if b < 23 then return s21
  SolanaM.require (n >= 25) PFErr.badBatch
  let c22 ← AccountView.nextCursor c21
  let w22 ← postOne sd set c22 progId (ixp + 744) ki nowSlot nowTs keyGen
  let s22 := s21 + w22
  if b < 24 then return s22
  SolanaM.require (n >= 26) PFErr.badBatch
  let c23 ← AccountView.nextCursor c22
  let w23 ← postOne sd set c23 progId (ixp + 776) ki nowSlot nowTs keyGen
  let s23 := s22 + w23
  if b < 25 then return s23
  SolanaM.require (n >= 27) PFErr.badBatch
  let c24 ← AccountView.nextCursor c23
  let w24 ← postOne sd set c24 progId (ixp + 808) ki nowSlot nowTs keyGen
  let s24 := s23 + w24
  if b < 26 then return s24
  SolanaM.require (n >= 28) PFErr.badBatch
  let c25 ← AccountView.nextCursor c24
  let w25 ← postOne sd set c25 progId (ixp + 840) ki nowSlot nowTs keyGen
  let s25 := s24 + w25
  if b < 27 then return s25
  SolanaM.require (n >= 29) PFErr.badBatch
  let c26 ← AccountView.nextCursor c25
  let w26 ← postOne sd set c26 progId (ixp + 872) ki nowSlot nowTs keyGen
  let s26 := s25 + w26
  if b < 28 then return s26
  SolanaM.require (n >= 30) PFErr.badBatch
  let c27 ← AccountView.nextCursor c26
  let w27 ← postOne sd set c27 progId (ixp + 904) ki nowSlot nowTs keyGen
  let s27 := s26 + w27
  return s27

/-- Op 3 (`Post`): pusher key `keyIdx` posts one entry per feed. Accounts: `0. pusher (S)`, `1. set`, `2.. feed_1..feed_B (W)`.
    Data: `[3, keyIdx, B, pad×5, batchDigest[32], B × {price u64, conf u64, pubTime u64, policyTag u32, pad u32}]`.
    Whole-tx checks fail the tx (signer = live, active key `keyIdx`; set and every feed ours, feed bound to the set, no duplicate
    account); per-entry checks skip the entry with a log (SPEC §4). `batchDigest` is not stored (it stays in the ledger). -/
def handlePost (input : Ptr) : SolanaM Unit := do
  let (n, pusher, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= PostIx.entries) PFErr.badBatch
  let ki := (← loadU8 ix.ptr PostIx.keyIdx).toUInt64
  let b := (← loadU8 ix.ptr PostIx.count).toUInt64
  SolanaM.require (b >= 1 && b <= BATCH_MAX) PFErr.badBatch
  SolanaM.require (n >= 2 + b) PFErr.badBatch
  SolanaM.require (ix.len >= PostIx.entries + b * PostIx.entSize) PFErr.badBatch
  let set ← AccountView.nextCursor pusher
  requireNonDup pusher; requireNonDup set
  let sd ← checkSet set progId
  SolanaM.require (ki < KEYS_MAX) PFErr.notPusher
  SolanaM.require (← AccountView.isSigner pusher) Err.missingRequiredSignature
  let e := keyEnt sd ki
  SolanaM.require ((← loadU8 e KeyOff.live) == 1) PFErr.notPusher
  requireKeyEq (AccountView.keyPtr pusher) (e + KeyOff.key) PFErr.notPusher
  let (nowSlot, nowTs) ← getClock
  SolanaM.require ((← loadU64 e KeyOff.activeFrom) <= nowSlot) PFErr.notPusher
  let keyGen := (← loadU32 e KeyOff.gen).toUInt64
  let w ← postChain n sd set progId ix.ptr ki nowSlot nowTs keyGen b
  log64 EVT_POST ki b w nowSlot

/-! ### InitRoot (copy of FeedRelay `InitRoot`) -/

def isUpgradeableLoader (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return a == 0xb0a1884e91f6a802 && b == 0x2bae63f73e1510e2 && c == 0xd224c1163db9c200 &&
    d == 0x00008004107a53c0

/-- `authority` signs and is the upgrade authority of THIS program (copy of FeedRelay `requireUpgradeAuthority`). -/
def requireUpgradeAuthority (progAcc programData authority : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner authority) PFErr.notUpgradeAuth
  SolanaM.require (← pubkeyEq (AccountView.keyPtr progAcc) progId) PFErr.notUpgradeAuth
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr progAcc)) PFErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen progAcc) >= 36) PFErr.notUpgradeAuth
  let pa := AccountView.dataPtr progAcc
  SolanaM.require ((← loadU32 pa 0) == 2) PFErr.notUpgradeAuth
  SolanaM.require (← pubkeyEq (pa + 4) (AccountView.keyPtr programData)) PFErr.notUpgradeAuth
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr programData)) PFErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen programData) >= 45) PFErr.notUpgradeAuth
  let pd := AccountView.dataPtr programData
  SolanaM.require ((← loadU32 pd 0) == 3) PFErr.notUpgradeAuth
  SolanaM.require ((← loadU8 pd 12) == 1) PFErr.notUpgradeAuth
  SolanaM.require (← pubkeyEq (pd + 13) (AccountView.keyPtr authority)) PFErr.notUpgradeAuth

/-- The canonical root PDA `["pfrt"]` must equal `rootKey`; returns its bump (widened, as FeedRelay `rootCanonBump`). -/
@[noinline] def rootCanonBump (progId rootKey : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 72
  storeU32 buf 0 TAG_PFRT
  let seeds := buf + 8
  storeU64 seeds 0 buf; storeU64 seeds 8 4
  let out := buf + 24
  let bumpPtr := buf + 56
  let rc ← tryFindProgramAddress seeds 1 progId out bumpPtr
  SolanaM.require (rc == 0) PFErr.badRoot
  SolanaM.require (← pubkeyEq out rootKey) PFErr.badRoot
  return (← loadU8 bumpPtr 0).toUInt64

/-- One system CPI on the root PDA signed with `["pfrt", bump]`: `kind` 0 = CreateAccount, 8 = Allocate, 1 = Assign. -/
@[noinline] def rootSystemCpi (sysProg payer root : AccountView) (progId : Ptr) (bump : UInt8) (kind : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 304
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 240
  let signersArr ← writePdaSigner2 sbuf TAG_PFRT bump
  if kind == 0 then
    storeU32 data 0 0
    storeU64 data 4 ROOT_RENT
    storeU64 data 12 RootOff.size
    pubkeyCopy (data + 20) progId
    writeMeta metas        payer 1 1
    writeMeta (metas + 16) root  1 1
    writeAccountInfo infos        payer
    writeAccountInfo (infos + 56) root
    writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
    let rc ← sysInvokeSignedC buf infos 2 signersArr 1
    SolanaM.require (rc == 0) rc
  else
    if kind == 8 then
      storeU32 data 0 8
      storeU64 data 4 RootOff.size
    else
      storeU32 data 0 1
      pubkeyCopy (data + 4) progId
    writeMeta metas root 1 1
    writeAccountInfo infos root
    writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data (if kind == 8 then 12 else 36)
    let rc ← sysInvokeSignedC buf infos 1 signersArr 1
    SolanaM.require (rc == 0) rc

def initRootData (g ix : Ptr) (bump : UInt8) : SolanaM Unit := do
  zeroWords g 0 (RootOff.size >>> 3)
  storeU8  g RootOff.version PF_VERSION
  storeU8  g RootOff.bump bump
  pubkeyCopy (g + RootOff.admin) (ix + RootIx.admin)
  pubkeyCopy (g + RootOff.guardian) (ix + RootIx.guardian)
  pubkeyCopy (g + RootOff.pauser0) (ix + RootIx.pauser0)
  pubkeyCopy (g + RootOff.pauser1) (ix + RootIx.pauser1)
  storeU8  g RootOff.armed0 1
  storeU8  g RootOff.armed1 1
  storeU64 g RootOff.addDelaySlots (← loadU64 ix RootIx.addDelaySlots)
  storeU32 g RootOff.magic MAGIC_PFRT

/-- Op 0 (`InitRoot`): create THE root `["pfrt"]`, signed by this program's upgrade authority.
    Accounts (5): `0. root (W)`, `1. upgrade authority (S, W; pays rent)`, `2. systemProgram`, `3. this program`, `4. its programData`.
    Data (152 B): `[0, pad×7, admin, guardian, pauser0, pauser1, addDelaySlots u64]`; admin and guardian non-zero, delay in canon.
    One system CPI per call (FeedRelay `InitRoot`): a fresh address is created in one call; a pre-funded address is Allocated in a
    first call and Assigned + written in a second. -/
def handleInitRoot (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= RootIx.size) Err.invalidInstructionData
  let auth    ← AccountView.nextCursor root
  let sysProg ← AccountView.nextCursor auth
  let progAcc ← AccountView.nextCursor sysProg
  let pdata   ← AccountView.nextCursor progAcc
  requireNonDup root; requireNonDup auth; requireNonDup sysProg; requireNonDup progAcc; requireNonDup pdata
  requireUpgradeAuthority progAcc pdata auth progId
  SolanaM.require (!(← keyIsZero (ix.ptr + RootIx.admin))) PFErr.badParams
  SolanaM.require (!(← keyIsZero (ix.ptr + RootIx.guardian))) PFErr.badParams
  SolanaM.require (!(← pubkeyEq (ix.ptr + RootIx.pauser0) (ix.ptr + RootIx.pauser1))) PFErr.badParams
  let d ← loadU64 ix.ptr RootIx.addDelaySlots
  SolanaM.require (d >= DELAY_MIN && d <= DELAY_MAX) PFErr.badParams
  let bumpW ← rootCanonBump progId (AccountView.keyPtr root)
  let bump := bumpW.toUInt8
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.ownerPtr root) progId)) Err.accountAlreadyInitialized
  checkSystemProg sysProg
  let g := AccountView.dataPtr root
  if (← AccountView.lamports root) == 0 then
    rootSystemCpi sysProg auth root progId bump 0
    initRootData g ix.ptr bump
    log64 EVT_ROOT bumpW 0 0 0
  else if (← AccountView.dataLen root) == 0 then
    rootSystemCpi sysProg auth root progId bump 8
  else
    SolanaM.require ((← AccountView.dataLen root) == RootOff.size) PFErr.badRoot
    rootSystemCpi sysProg auth root progId bump 1
    initRootData g ix.ptr bump
    log64 EVT_ROOT bumpW 1 0 0

/-! ### Sets and feeds -/

/-- Write `nKeys` initial keys from `src` (32 B each): pairwise distinct, non-zero; live, active now, gen 1. -/
def initKeysLoop (sd src : Ptr) (nKeys nowSlot i : UInt64) : SolanaM Unit := do
  if h : i >= nKeys then
    return ()
  else
    let kp := src + i * 32
    SolanaM.require (!(← keyIsZero kp)) PFErr.badKeys
    liveKeyDupLoop sd kp KEYS_MAX 0
    let e := keyEnt sd i
    pubkeyCopy (e + KeyOff.key) kp
    storeU64 e KeyOff.activeFrom nowSlot
    storeU32 e KeyOff.gen 1
    storeU8 e KeyOff.live 1
    initKeysLoop sd src nKeys nowSlot (i + 1)
termination_by (nKeys - i).toNat
decreasing_by exact loop_dec i nKeys h

/-- Op 1 (`InitSet`): the admin initialises a fresh 640 B set (created by the client, owner = this program, all zero).
    Accounts (3): `0. set (W)`, `1. root (W)`, `2. admin (S)`.
    Data: `[1, nKeys u8, pad×6, params (48 B, ParOff: k, maxAgeSlots, maxAgeSecs, maxFutureSecs, bandBps, confCapBps), nKeys × Pubkey]`.
    Checks: params in the canon; `N_MIN ≤ nKeys ≤ 8`; keys non-zero and pairwise distinct (PF14); `2k > nKeys` and `k ≤ nKeys - 1` (PF15). -/
def handleInitSet (input : Ptr) : SolanaM Unit := do
  let (n, set, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 8 + ParOff.size) Err.invalidInstructionData
  let root  ← AccountView.nextCursor set
  let admin ← AccountView.nextCursor root
  requireNonDup set; requireNonDup root; requireNonDup admin
  let g ← checkRoot root progId
  requireAdmin g admin
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable set) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr set) progId) PFErr.badSet
  SolanaM.require ((← AccountView.dataLen set) == SetOff.size) PFErr.badSet
  let sd := AccountView.dataPtr set
  SolanaM.require ((← loadU32 sd SetOff.magic) == 0) PFErr.alreadyInit
  let nKeys := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (nKeys >= N_MIN && nKeys <= KEYS_MAX) PFErr.badKeys
  SolanaM.require (ix.len >= 8 + ParOff.size + nKeys * 32) Err.invalidInstructionData
  let par := ix.ptr + 8
  requireCanon par
  let k ← loadU64 par ParOff.k
  SolanaM.require (keysOk k nKeys && k + 1 <= nKeys) PFErr.badKeys
  zeroWords sd 0 (SetOff.size >>> 3)
  let (nowSlot, _) ← getClock
  initKeysLoop sd (par + ParOff.size) nKeys nowSlot 0
  copyParams (sd + SetOff.params) par
  copyParams (sd + SetOff.prev) par
  storeU8 sd SetOff.nLive nKeys.toUInt8
  storeU8 sd SetOff.version PF_VERSION
  storeU32 sd SetOff.magic MAGIC_PSET
  storeU64 g RootOff.setCount ((← loadU64 g RootOff.setCount) + 1)
  log64 EVT_SET nKeys k 0 0

/-- Op 2 (`InitFeed`): the admin initialises a fresh 576 B feed bound to `set`.
    Accounts (4): `0. feed (W)`, `1. set`, `2. root (W)`, `3. admin (S)`. Data (48 B): `[2, unitExp, pad×6, policyHash[32], capUsd u64]`.
    The FEED record starts as magic "PFR2", price 0, conf 0, publishSlot 0 (Toly's parser refuses it until the first quorum). -/
def handleInitFeed (input : Ptr) : SolanaM Unit := do
  let (n, feed, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 48) Err.invalidInstructionData
  let cap ← loadU64 ix.ptr 40
  SolanaM.require (cap <= CAP_MAX) PFErr.badParams
  let set   ← AccountView.nextCursor feed
  let root  ← AccountView.nextCursor set
  let admin ← AccountView.nextCursor root
  requireNonDup feed; requireNonDup set; requireNonDup root; requireNonDup admin
  let g ← checkRoot root progId
  requireAdmin g admin
  let _ ← checkSet set progId
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) progId) PFErr.badFeed
  SolanaM.require ((← AccountView.dataLen feed) == FeedOff.size) PFErr.badFeed
  let fd := AccountView.dataPtr feed
  SolanaM.require ((← loadU32 fd FeedOff.magic2) == 0 && (← loadU32 fd OracleAdapter.FeedOff.magic) == 0) PFErr.alreadyInit
  zeroWords fd 0 (FeedOff.size >>> 3)
  storeU8 fd FeedOff.version PF_VERSION
  storeU8 fd FeedOff.unitExp (← loadU8 ix.ptr 1)
  pubkeyCopy (fd + FeedOff.set) (AccountView.keyPtr set)
  pubkeyCopy (fd + FeedOff.policyHash) (ix.ptr + 8)
  storeU64 fd FeedOff.capUsd cap
  storeU32 fd FeedOff.magic2 MAGIC_PFDA
  storeU32 fd OracleAdapter.FeedOff.magic MAGIC_PFR2
  storeU64 g RootOff.feedCount ((← loadU64 g RootOff.feedCount) + 1)
  log64 EVT_FEED 0 0 0 0

/-! ### Delayed changes: Propose / Apply / Cancel (PF10) -/

namespace Kind
  def addKey    : UInt8 := 1
  def setParams : UInt8 := 2
  def setPolicy : UInt8 := 3
  def closeFeed : UInt8 := 4
end Kind

/-- Op 4 (`Propose`): the admin proposes a loosening change; it takes effect at `now + addDelaySlots` and expires
    `TTL_MULT · addDelaySlots` later. One pending change per set and one per feed (`pendingBusy`: Cancel first).
    Set changes — accounts (3): `0. set (W)`, `1. root`, `2. admin (S)`:
      `[4, 1 (AddKey), idx, pad×5, newKey]`: index `idx` not live, newKey non-zero and not a live key;
      `[4, 2 (SetParams), pad×6, params (48 B)]`: params in the canon.
    Feed changes — accounts (4): `0. feed (W)`, `1. set`, `2. root`, `3. admin (S)`:
      `[4, 3 (SetPolicy), pad×6, policyHash[32], capUsd u64]`; `[4, 4 (CloseFeed)]`. -/
def handlePropose (input : Ptr) : SolanaM Unit := do
  let (n, tgt, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  let (nowSlot, _) ← getClock
  -- scope 0 = a set change, 1 = a feed change, 2 = unknown kind (no `||` in a branch condition: lean-svm strict replay)
  let scope : UInt8 := if kind == Kind.addKey then 0 else if kind == Kind.setParams then 0
    else if kind == Kind.setPolicy then 1 else if kind == Kind.closeFeed then 1 else 2
  if scope == 0 then
    let root  ← AccountView.nextCursor tgt
    let admin ← AccountView.nextCursor root
    requireNonDup tgt; requireNonDup root; requireNonDup admin
    let g ← checkRoot root progId
    requireAdmin g admin
    SolanaM.require (← AccountView.isWritable tgt) Err.invalidAccountData
    let sd ← checkSet tgt progId
    SolanaM.require ((← loadU8 sd SetOff.pKind) == 0) PFErr.pendingBusy
    SolanaM.require (ix.len >= 8 + ParOff.size) Err.invalidInstructionData
    zeroWords sd SetOff.pPayload (ParOff.size >>> 3)
    if kind == Kind.addKey then
      let idx := (← loadU8 ix.ptr 2).toUInt64
      SolanaM.require (idx < KEYS_MAX) PFErr.badKeys
      SolanaM.require ((← loadU8 (keyEnt sd idx) KeyOff.live) == 0) PFErr.badKeys
      SolanaM.require (!(← keyIsZero (ix.ptr + 8))) PFErr.badKeys
      liveKeyDupLoop sd (ix.ptr + 8) KEYS_MAX 0
      storeU8 sd SetOff.pIdx idx.toUInt8
      pubkeyCopy (sd + SetOff.pPayload) (ix.ptr + 8)
    else
      requireCanon (ix.ptr + 8)
      copyParams (sd + SetOff.pPayload) (ix.ptr + 8)
    let d ← loadU64 g RootOff.addDelaySlots
    storeU64 sd SetOff.pPropose nowSlot
    storeU64 sd SetOff.pEffective (nowSlot + d)
    storeU8 sd SetOff.pKind kind
    log64 EVT_PROPOSE kind.toUInt64 nowSlot (nowSlot + d) 0
  else if scope == 1 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    let set   ← AccountView.nextCursor tgt
    let root  ← AccountView.nextCursor set
    let admin ← AccountView.nextCursor root
    requireNonDup tgt; requireNonDup set; requireNonDup root; requireNonDup admin
    let g ← checkRoot root progId
    requireAdmin g admin
    let _ ← checkSet set progId
    SolanaM.require (← AccountView.isWritable tgt) Err.invalidAccountData
    let fd ← checkFeed tgt set progId
    SolanaM.require ((← loadU8 fd FeedOff.pKind) == 0) PFErr.pendingBusy
    zeroWords fd FeedOff.pPolicy 5
    if kind == Kind.setPolicy then
      SolanaM.require (ix.len >= 48) Err.invalidInstructionData
      let cap ← loadU64 ix.ptr 40
      SolanaM.require (cap <= CAP_MAX) PFErr.badParams
      pubkeyCopy (fd + FeedOff.pPolicy) (ix.ptr + 8)
      storeU64 fd FeedOff.pCap cap
    let d ← loadU64 g RootOff.addDelaySlots
    storeU64 fd FeedOff.pPropose nowSlot
    storeU64 fd FeedOff.pEffective (nowSlot + d)
    storeU8 fd FeedOff.pKind kind
    log64 EVT_PROPOSE kind.toUInt64 nowSlot (nowSlot + d) 1
  else SolanaM.fail PFErr.badParams

/-- `effectiveSlot ≤ now < effectiveSlot + TTL_MULT · addDelaySlots` (`tooEarly` / `expired`). -/
@[noinline] def requireApplicable (g : Ptr) (eff nowSlot : UInt64) : SolanaM Unit := do
  SolanaM.require (nowSlot >= eff) PFErr.tooEarly
  SolanaM.require (nowSlot - eff < (← loadU64 g RootOff.addDelaySlots) * TTL_MULT) PFErr.expired

/-- Op 5 (`Apply`): anyone applies the pending change at `now ≥ effectiveSlot` before it expires; invariants re-checked.
    Set: accounts (2) `0. set (W)`, `1. root`; data `[5, 0]`.
      AddKey: the index is still not live and the key still not a live key, and `2k > nLive + 1` (PF15); the key goes live at once
      with `gen + 1`. SetParams: params replace the current ones and `prev` (so RevertTighten cannot go back past them);
      `keysOk k nLive` and `k ≤ nLive − 1` (the InitSet / Tighten liveness margin). The whole pending block is zeroed.
    Feed: accounts (4) `0. feed (W)`, `1. set`, `2. root`, `3. recipient (W)`; data `[5, 1]`.
      SetPolicy: the policy hash and `capUsd` change. CloseFeed: the record is tombstoned (magic "CLSD") and its
      lamports go to `recipient`, which must be the root's admin. -/
def handleApply (input : Ptr) : SolanaM Unit := do
  let (n, tgt, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 2) Err.invalidInstructionData
  let scope ← loadU8 ix.ptr 1
  let (nowSlot, _) ← getClock
  if scope == 0 then
    let root ← AccountView.nextCursor tgt
    requireNonDup tgt; requireNonDup root
    let g ← checkRoot root progId
    SolanaM.require (← AccountView.isWritable tgt) Err.invalidAccountData
    let sd ← checkSet tgt progId
    let kind ← loadU8 sd SetOff.pKind
    SolanaM.require (kind != 0) PFErr.noPending
    requireApplicable g (← loadU64 sd SetOff.pEffective) nowSlot
    let nLive := (← loadU8 sd SetOff.nLive).toUInt64
    let k ← loadU64 sd (SetOff.params + ParOff.k)
    if kind == Kind.addKey then
      let idx := (← loadU8 sd SetOff.pIdx).toUInt64
      SolanaM.require (idx < KEYS_MAX) PFErr.badKeys
      let e := keyEnt sd idx
      SolanaM.require ((← loadU8 e KeyOff.live) == 0) PFErr.badKeys
      liveKeyDupLoop sd (sd + SetOff.pPayload) KEYS_MAX 0
      SolanaM.require (keysOk k (nLive + 1)) PFErr.badKeys
      pubkeyCopy (e + KeyOff.key) (sd + SetOff.pPayload)
      storeU64 e KeyOff.activeFrom nowSlot
      storeU32 e KeyOff.gen ((← loadU32 e KeyOff.gen) + 1)
      storeU8 e KeyOff.live 1
      storeU8 sd SetOff.nLive (nLive + 1).toUInt8
    else
      let par := sd + SetOff.pPayload
      requireCanon par
      -- same liveness margin as InitSet / Tighten: one pusher down must not stop the feed
      let k' ← loadU64 par ParOff.k
      SolanaM.require (keysOk k' nLive && k' + 1 <= nLive) PFErr.badKeys
      copyParams (sd + SetOff.params) par
      copyParams (sd + SetOff.prev) par
    zeroWords sd SetOff.pKind PENDING_SET_WORDS
    log64 EVT_APPLY kind.toUInt64 nowSlot 0 0
  else
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    let set   ← AccountView.nextCursor tgt
    let root  ← AccountView.nextCursor set
    let recip ← AccountView.nextCursor root
    requireNonDup tgt; requireNonDup set; requireNonDup root; requireNonDup recip
    let g ← checkRoot root progId
    let _ ← checkSet set progId
    SolanaM.require (← AccountView.isWritable tgt) Err.invalidAccountData
    let fd ← checkFeed tgt set progId
    let kind ← loadU8 fd FeedOff.pKind
    SolanaM.require (kind != 0) PFErr.noPending
    requireApplicable g (← loadU64 fd FeedOff.pEffective) nowSlot
    if kind == Kind.setPolicy then
      pubkeyCopy (fd + FeedOff.policyHash) (fd + FeedOff.pPolicy)
      storeU64 fd FeedOff.capUsd (← loadU64 fd FeedOff.pCap)
      zeroWords fd FeedOff.pKind PENDING_FEED_WORDS
      log64 EVT_APPLY kind.toUInt64 nowSlot 1 0
    else
      requireKeyEq (AccountView.keyPtr recip) (g + RootOff.admin) PFErr.badRecipient
      SolanaM.require (← AccountView.isWritable recip) Err.invalidAccountData
      let lam ← AccountView.lamports tgt
      AccountView.setLamports recip (← checkedAdd64 (← AccountView.lamports recip) lam)
      AccountView.setLamports tgt 0
      zeroWords fd 0 (FeedOff.size >>> 3)
      storeU32 fd OracleAdapter.FeedOff.magic MAGIC_CLOSED
      log64 EVT_APPLY kind.toUInt64 nowSlot 1 lam

/-- Op 6 (`Cancel`): the admin or the guardian clears a pending change (the whole pending block is zeroed).
    Set: accounts (3) `0. set (W)`, `1. root`, `2. signer (S)`; data `[6, 0]`.
    Feed: accounts (4) `0. feed (W)`, `1. set`, `2. root`, `3. signer (S)`; data `[6, 1]`. -/
def handleCancel (input : Ptr) : SolanaM Unit := do
  let (n, tgt, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 2) Err.invalidInstructionData
  let scope ← loadU8 ix.ptr 1
  if scope == 0 then
    let root   ← AccountView.nextCursor tgt
    let signer ← AccountView.nextCursor root
    requireNonDup tgt; requireNonDup root; requireNonDup signer
    let g ← checkRoot root progId
    requireAdminOrGuardian g signer
    SolanaM.require (← AccountView.isWritable tgt) Err.invalidAccountData
    let sd ← checkSet tgt progId
    SolanaM.require ((← loadU8 sd SetOff.pKind) != 0) PFErr.noPending
    zeroWords sd SetOff.pKind PENDING_SET_WORDS
    log64 EVT_CANCEL 0 0 0 0
  else
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    let set    ← AccountView.nextCursor tgt
    let root   ← AccountView.nextCursor set
    let signer ← AccountView.nextCursor root
    requireNonDup tgt; requireNonDup set; requireNonDup root; requireNonDup signer
    let g ← checkRoot root progId
    requireAdminOrGuardian g signer
    let _ ← checkSet set progId
    SolanaM.require (← AccountView.isWritable tgt) Err.invalidAccountData
    let fd ← checkFeed tgt set progId
    SolanaM.require ((← loadU8 fd FeedOff.pKind) != 0) PFErr.noPending
    zeroWords fd FeedOff.pKind PENDING_FEED_WORDS
    log64 EVT_CANCEL 1 0 0 0

/-! ### Immediate, trust-tightening changes -/

/-- Op 7 (`RemoveKey`): the admin or the guardian removes live key `idx` at once (`live = 0`, `gen + 1`: its stored posts stop
    counting, PF6). Always allowed, even if the quorum becomes unreachable (stale beats wrong).
    Accounts (3): `0. set (W)`, `1. root`, `2. signer (S)`. Data: `[7, idx]`. -/
def handleRemoveKey (input : Ptr) : SolanaM Unit := do
  let (n, set, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 2) Err.invalidInstructionData
  let root   ← AccountView.nextCursor set
  let signer ← AccountView.nextCursor root
  requireNonDup set; requireNonDup root; requireNonDup signer
  let g ← checkRoot root progId
  requireAdminOrGuardian g signer
  SolanaM.require (← AccountView.isWritable set) Err.invalidAccountData
  let sd ← checkSet set progId
  let idx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (idx < KEYS_MAX) PFErr.badKeys
  let e := keyEnt sd idx
  SolanaM.require ((← loadU8 e KeyOff.live) == 1) PFErr.badKeys
  storeU8 e KeyOff.live 0
  storeU32 e KeyOff.gen ((← loadU32 e KeyOff.gen) + 1)
  let nLive := (← loadU8 sd SetOff.nLive).toUInt64
  storeU8 sd SetOff.nLive (nLive - 1).toUInt8
  log64 EVT_REMOVE idx (nLive - 1) 0 0

/-- Op 8 (`Tighten`): the admin tightens the parameters at once. Every field moves only in the tight direction (k up; ages, future
    window, band and conf cap down), the result is in the canon, `nLive ≥ 3` and `k ≤ nLive - 1` (a quorum survives one key loss).
    Saves the current parameters as `prev` (RevertTighten) and clears a pending set change.
    Accounts (3): `0. set (W)`, `1. root`, `2. admin (S)`. Data: `[8, pad×7, params (48 B)]`. -/
def handleTighten (input : Ptr) : SolanaM Unit := do
  let (n, set, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 8 + ParOff.size) Err.invalidInstructionData
  let root  ← AccountView.nextCursor set
  let admin ← AccountView.nextCursor root
  requireNonDup set; requireNonDup root; requireNonDup admin
  let g ← checkRoot root progId
  requireAdmin g admin
  SolanaM.require (← AccountView.isWritable set) Err.invalidAccountData
  let sd ← checkSet set progId
  let par := ix.ptr + 8
  let cur := sd + SetOff.params
  requireCanon par
  let k ← loadU64 par ParOff.k
  SolanaM.require (k >= (← loadU64 cur ParOff.k) &&
    (← loadU64 par ParOff.maxAgeSlots) <= (← loadU64 cur ParOff.maxAgeSlots) &&
    (← loadU64 par ParOff.maxAgeSecs) <= (← loadU64 cur ParOff.maxAgeSecs) &&
    (← loadU64 par ParOff.maxFutureSecs) <= (← loadU64 cur ParOff.maxFutureSecs) &&
    (← loadU64 par ParOff.bandBps) <= (← loadU64 cur ParOff.bandBps) &&
    (← loadU64 par ParOff.confCapBps) <= (← loadU64 cur ParOff.confCapBps)) PFErr.notTighter
  let nLive := (← loadU8 sd SetOff.nLive).toUInt64
  SolanaM.require (nLive >= N_MIN && k + 1 <= nLive) PFErr.badKeys
  copyParams (sd + SetOff.prev) cur
  copyParams cur par
  zeroWords sd SetOff.pKind PENDING_SET_WORDS
  log64 EVT_TIGHTEN k 0 0 0

/-- Op 9 (`RevertTighten`): the guardian restores `prev` at once; the canon and `keysOk k nLive` are re-checked.
    Accounts (3): `0. set (W)`, `1. root`, `2. guardian (S)`. Data: `[9]`. -/
def handleRevertTighten (input : Ptr) : SolanaM Unit := do
  let (n, set, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let root ← AccountView.nextCursor set
  let gu   ← AccountView.nextCursor root
  requireNonDup set; requireNonDup root; requireNonDup gu
  let g ← checkRoot root progId
  requireGuardian g gu
  SolanaM.require (← AccountView.isWritable set) Err.invalidAccountData
  let sd ← checkSet set progId
  let prev := sd + SetOff.prev
  requireCanon prev
  SolanaM.require (keysOk (← loadU64 prev ParOff.k) (← loadU8 sd SetOff.nLive).toUInt64) PFErr.badKeys
  copyParams (sd + SetOff.params) prev
  log64 EVT_REVERT (← loadU64 prev ParOff.k) 0 0 0

/-- Pause (`on`) or unpause one feed. On: `paused = 1`, `price = 0`, `publishSlot = 0` (PF11: Toly's parser refuses the record from the
    next read on). Off: `paused = 0` (the next quorum writes again). -/
@[noinline] def pauseOne (cur : AccountView) (progId : Ptr) (on : UInt8) : SolanaM Unit := do
  requireNonDup cur
  SolanaM.require (← AccountView.isWritable cur) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cur) progId) PFErr.badFeed
  SolanaM.require ((← AccountView.dataLen cur) == FeedOff.size) PFErr.badFeed
  let fd := AccountView.dataPtr cur
  SolanaM.require ((← loadU32 fd FeedOff.magic2) == MAGIC_PFDA) PFErr.badFeed
  storeU8 fd FeedOff.paused on
  if on == 1 then
    storeU64 fd OracleAdapter.FeedOff.price 0
    storeU64 fd OracleAdapter.FeedOff.publishSlot 0

/-- Feeds `2 .. n-1` (at most BATCH_MAX), unrolled for the same reason as `postChain`. -/
def pauseChain (n : UInt64) (signer : AccountView) (progId : Ptr) (on : UInt8) : SolanaM Unit := do
  SolanaM.require (n >= 3) PFErr.badBatch
  let c0 ← AccountView.nextCursor signer
  pauseOne c0 progId on
  if n < 4 then return ()
  let c1 ← AccountView.nextCursor c0
  pauseOne c1 progId on
  if n < 5 then return ()
  let c2 ← AccountView.nextCursor c1
  pauseOne c2 progId on
  if n < 6 then return ()
  let c3 ← AccountView.nextCursor c2
  pauseOne c3 progId on
  if n < 7 then return ()
  let c4 ← AccountView.nextCursor c3
  pauseOne c4 progId on
  if n < 8 then return ()
  let c5 ← AccountView.nextCursor c4
  pauseOne c5 progId on
  if n < 9 then return ()
  let c6 ← AccountView.nextCursor c5
  pauseOne c6 progId on
  if n < 10 then return ()
  let c7 ← AccountView.nextCursor c6
  pauseOne c7 progId on
  if n < 11 then return ()
  let c8 ← AccountView.nextCursor c7
  pauseOne c8 progId on
  if n < 12 then return ()
  let c9 ← AccountView.nextCursor c8
  pauseOne c9 progId on
  if n < 13 then return ()
  let c10 ← AccountView.nextCursor c9
  pauseOne c10 progId on
  if n < 14 then return ()
  let c11 ← AccountView.nextCursor c10
  pauseOne c11 progId on
  if n < 15 then return ()
  let c12 ← AccountView.nextCursor c11
  pauseOne c12 progId on
  if n < 16 then return ()
  let c13 ← AccountView.nextCursor c12
  pauseOne c13 progId on
  if n < 17 then return ()
  let c14 ← AccountView.nextCursor c13
  pauseOne c14 progId on
  if n < 18 then return ()
  let c15 ← AccountView.nextCursor c14
  pauseOne c15 progId on
  if n < 19 then return ()
  let c16 ← AccountView.nextCursor c15
  pauseOne c16 progId on
  if n < 20 then return ()
  let c17 ← AccountView.nextCursor c16
  pauseOne c17 progId on
  if n < 21 then return ()
  let c18 ← AccountView.nextCursor c17
  pauseOne c18 progId on
  if n < 22 then return ()
  let c19 ← AccountView.nextCursor c18
  pauseOne c19 progId on
  if n < 23 then return ()
  let c20 ← AccountView.nextCursor c19
  pauseOne c20 progId on
  if n < 24 then return ()
  let c21 ← AccountView.nextCursor c20
  pauseOne c21 progId on
  if n < 25 then return ()
  let c22 ← AccountView.nextCursor c21
  pauseOne c22 progId on
  if n < 26 then return ()
  let c23 ← AccountView.nextCursor c22
  pauseOne c23 progId on
  if n < 27 then return ()
  let c24 ← AccountView.nextCursor c23
  pauseOne c24 progId on
  if n < 28 then return ()
  let c25 ← AccountView.nextCursor c24
  pauseOne c25 progId on
  if n < 29 then return ()
  let c26 ← AccountView.nextCursor c25
  pauseOne c26 progId on
  if n < 30 then return ()
  let c27 ← AccountView.nextCursor c26
  pauseOne c27 progId on

/-- Op 10 (`SetPause`): pause or unpause feeds `2..` in one call.
    The guardian or the admin may pause and unpause. An armed pauser may pause (only), once: the call disarms it (PF16) until the
    guardian re-arms it (`SetPausers`). Accounts: `0. root (W)`, `1. signer (S)`, `2.. feed_1..feed_m (W)`, `1 ≤ m ≤ BATCH_MAX`.
    Data: `[10, on (0 | 1)]`. -/
def handleSetPause (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && n <= 2 + BATCH_MAX && ix.len >= 2) Err.invalidInstructionData
  let signer ← AccountView.nextCursor root
  requireNonDup root; requireNonDup signer
  let g ← checkRoot root progId
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  let on ← loadU8 ix.ptr 1
  SolanaM.require (on <= 1) PFErr.badParams
  let sk := AccountView.keyPtr signer
  let isA ← pubkeyEq sk (g + RootOff.admin)
  let isG ← pubkeyEq sk (g + RootOff.guardian)
  -- role: 0 = admin or guardian (pause / unpause), 1 = armed pauser 0, 2 = armed pauser 1, 3 = none
  -- (no `||` / `&&` in a branch condition: lean-svm strict replay)
  let isP0 ← pubkeyEq sk (g + RootOff.pauser0)
  let isP1 ← pubkeyEq sk (g + RootOff.pauser1)
  let a0 ← loadU8 g RootOff.armed0
  let a1 ← loadU8 g RootOff.armed1
  let role : UInt8 := if isA then 0 else if isG then 0 else if isP0 && a0 == 1 then 1 else if isP1 && a1 == 1 then 2 else 3
  if role != 0 then
    SolanaM.require (role != 3) PFErr.notPauser
    SolanaM.require (on == 1) PFErr.notPauser
    SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
    if role == 1 then
      storeU8 g RootOff.armed0 0
    else
      storeU8 g RootOff.armed1 0
  pauseChain n signer progId on
  log64 EVT_PAUSE on.toUInt64 (n - 2) 0 0

/-- Op 11 (`SetPausers`): the guardian replaces both pauser keys (distinct) and re-arms both.
    Accounts (2): `0. root (W)`, `1. guardian (S)`. Data (72 B): `[11, pad×7, pauser0, pauser1]`. -/
def handleSetPausers (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 72) Err.invalidInstructionData
  let gu ← AccountView.nextCursor root
  requireNonDup root; requireNonDup gu
  let g ← checkRoot root progId
  requireGuardian g gu
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  -- two distinct pausers (one key must not hold two one-shot pauses)
  SolanaM.require (!(← pubkeyEq (ix.ptr + 8) (ix.ptr + 40))) PFErr.badParams
  pubkeyCopy (g + RootOff.pauser0) (ix.ptr + 8)
  pubkeyCopy (g + RootOff.pauser1) (ix.ptr + 40)
  storeU8 g RootOff.armed0 1
  storeU8 g RootOff.armed1 1
  log64 EVT_PAUSERS 0 0 0 0

/-- Op 12 (`LowerCap`): the admin or the guardian lowers the feed's `capUsd` at once (0 = no new positions in the pool). Raising it is a
    SetPolicy. A SetPolicy that waits is cancelled with it: it carries the cap of the day it was proposed, and anybody could apply it.
    Accounts (4): `0. feed (W)`, `1. set`, `2. root`, `3. signer (S)`. Data (16 B): `[12, pad×7, capUsd u64]`. -/
def handleLowerCap (input : Ptr) : SolanaM Unit := do
  let (n, feed, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 16) Err.invalidInstructionData
  let set    ← AccountView.nextCursor feed
  let root   ← AccountView.nextCursor set
  let signer ← AccountView.nextCursor root
  requireNonDup feed; requireNonDup set; requireNonDup root; requireNonDup signer
  let g ← checkRoot root progId
  requireAdminOrGuardian g signer
  let _ ← checkSet set progId
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  let fd ← checkFeed feed set progId
  let cap ← loadU64 ix.ptr 8
  let old ← loadU64 fd FeedOff.capUsd
  SolanaM.require (cap <= old) PFErr.notTighter
  storeU64 fd FeedOff.capUsd cap
  if (← loadU8 fd FeedOff.pKind) == Kind.setPolicy then zeroWords fd FeedOff.pKind PENDING_FEED_WORDS
  log64 EVT_CAP cap old 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 3 then handlePost input
  else if op == 0 then handleInitRoot input
  else if op == 1 then handleInitSet input
  else if op == 2 then handleInitFeed input
  else if op == 4 then handlePropose input
  else if op == 5 then handleApply input
  else if op == 6 then handleCancel input
  else if op == 7 then handleRemoveKey input
  else if op == 8 then handleTighten input
  else if op == 9 then handleRevertTighten input
  else if op == 10 then handleSetPause input
  else if op == 11 then handleSetPausers input
  else if op == 12 then handleLowerCap input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.PushFeed
