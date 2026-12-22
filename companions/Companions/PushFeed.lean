/-
  Companions.PushFeed
    Prices pushed by our own pushers, k-of-N on chain. Each market has a PushFeed feed account whose first 32 bytes are Toly's
    Custom `FEED` record (`OracleAdapter.FeedOff`: magic "FEED", price @8, conf @16, publishSlot @24), read unchanged by
    `OracleAdapter.parseOracleFeed` (feed type 0) and, through it, by FeedRelay mode 1.
    N registered pusher keys post `(price, conf, pubTime)` per market in one batched `Post`; on every post the program takes the
    lower median of the fresh posts and writes the record only when at least `k` posts are fresh and at least `k` of them agree
    within `bandBps` of that median. Trust-loosening changes wait `addDelaySlots` on chain; removing a key and pausing act at once.
    Spec: docs/pushfeed-spec.md (design SPEC v2, lane pushfeed-design, plus the build notes). Model: Companions/PushFeedModel.lean.
    Instructions (1-byte opcode): 0 InitRoot, 1 InitSet, 2 InitFeed, 3 Post, 4 Propose, 5 Apply, 6 Cancel, 7 RemoveKey,
    8 Tighten, 9 RevertTighten, 10 SetPause, 11 SetPausers.
-/
import LeanSVM
import Percolator.Layout
import Percolator.OracleAdapter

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
def MAGIC_CLOSED : UInt32 := 0x44534c43 -- "CLSD" (tombstone of a closed feed: Toly's parser refuses it, magic != "FEED")
def PF_VERSION : UInt8 := 1

def KEYS_MAX : UInt64 := 8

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

/- PushFeed feed: 512 B per market, owned by this program. Bytes 0..31 are Toly's Custom FEED record. -/
namespace FeedOff
  def size       : UInt64 := 512
  -- 0..31: OracleAdapter.FeedOff (magic "FEED", price, conf, publishSlot)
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
    FeedOff.posts + KEYS_MAX * PostOff.size ≤ FeedOff.pKind ∧ FeedOff.pPolicy + 32 ≤ FeedOff.size ∧
    OracleAdapter.FeedOff.size ≤ FeedOff.magic2 ∧ RootOff.feedCount + 8 ≤ RootOff.size := by decide

/-- PF12 `layout_custom_compatible`: the feed's first 32 bytes are exactly Toly's Custom FEED record. -/
theorem layout_custom_compatible :
    OracleAdapter.FeedOff.magic = 0 ∧ OracleAdapter.FeedOff.price = 8 ∧ OracleAdapter.FeedOff.conf = 16 ∧
    OracleAdapter.FeedOff.publishSlot = 24 ∧ OracleAdapter.FeedOff.size = 32 ∧ OracleAdapter.FEED_CUSTOM = 0 := by decide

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

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getClock : SolanaM (UInt64 × UInt64) := OracleAdapter.getClockSlotAndTs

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
  SolanaM.require ((← loadU32 fd OracleAdapter.FeedOff.magic) == OracleAdapter.MAGIC_FEED) PFErr.badFeed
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

/-- No live key at an index `j ∈ [i, 8)`, `j ≠ skip`, equals `keyPtr` (PF14 distinct keys). -/
def liveKeyDupLoop (sd keyPtr : Ptr) (skip i : UInt64) : SolanaM Unit := do
  if h : i >= KEYS_MAX then
    return ()
  else
    if i != skip then
      let e := sd + SetOff.keys + i * KeyOff.size
      if (← loadU8 e KeyOff.live) == 1 then
        SolanaM.require (!(← pubkeyEq (e + KeyOff.key) keyPtr)) PFErr.badKeys
    liveKeyDupLoop sd keyPtr skip (i + 1)
termination_by (KEYS_MAX - i).toNat
decreasing_by exact loop_dec i KEYS_MAX h

/-! ### Aggregation (SPEC §5, model `aggregate`) -/

/-- Number of `j < n` with `arr[j] ≤ v` (model `cntLe`). -/
def cntLeLoop (arr : Ptr) (n v i acc : UInt64) : SolanaM UInt64 := do
  if h : i >= n then
    return acc
  else
    let x ← loadU64 arr (i * 8)
    cntLeLoop arr n v (i + 1) (if x <= v then acc + 1 else acc)
termination_by (n - i).toNat
decreasing_by exact loop_dec i n h

/-- Least `arr[i]`, `i ∈ [i, n)`, with at least `need` elements at or below it (model `lowerMedian` with `need = midIdx n + 1`). -/
def medLoop (arr : Ptr) (n need i best : UInt64) : SolanaM UInt64 := do
  if h : i >= n then
    return best
  else
    let x ← loadU64 arr (i * 8)
    let c ← cntLeLoop arr n x 0 0
    medLoop arr n need (i + 1) (if c >= need && x < best then x else best)
termination_by (n - i).toNat
decreasing_by exact loop_dec i n h

/-- Lower median of `arr[0..n)`, `1 ≤ n ≤ 8`. -/
def lowerMedianU (arr : Ptr) (n : UInt64) : SolanaM UInt64 :=
  medLoop arr n ((n - 1) / 2 + 1) 0 0xFFFFFFFFFFFFFFFF

/-- Collect the counted posts (model `freshPosts`, index order) into `prices`, `confs`, `slots`; returns their number. -/
def collectLoop (sd fd prices confs slots : Ptr) (nowSlot nowTs i nF : UInt64) : SolanaM UInt64 := do
  if h : i >= KEYS_MAX then
    return nF
  else
    let e := sd + SetOff.keys + i * KeyOff.size
    let p := fd + FeedOff.posts + i * PostOff.size
    let price ← loadU64 p PostOff.price
    let conf ← loadU64 p PostOff.conf
    let postSlot ← loadU64 p PostOff.postSlot
    let ok := countsU (← loadU8 e KeyOff.live) (← loadU64 e KeyOff.activeFrom) (← loadU32 e KeyOff.gen).toUInt64
      price conf (← loadU64 p PostOff.pubTime) postSlot (← loadU32 p PostOff.gen).toUInt64
      nowSlot nowTs (← loadU64 sd (SetOff.params + ParOff.maxAgeSlots)) (← loadU64 sd (SetOff.params + ParOff.maxAgeSecs))
      (← loadU64 sd (SetOff.params + ParOff.confCapBps))
    if ok then
      storeU64 prices (nF * 8) price
      storeU64 confs (nF * 8) conf
      storeU64 slots (nF * 8) postSlot
      collectLoop sd fd prices confs slots nowSlot nowTs (i + 1) (nF + 1)
    else
      collectLoop sd fd prices confs slots nowSlot nowTs (i + 1) nF
termination_by (KEYS_MAX - i).toNat
decreasing_by all_goals exact loop_dec i KEYS_MAX h

/-- Agreement set A (model `A`): copy `confs[j]`, `slots[j]` of every `j < n` with `withinU band m prices[j]` to `aConfs`, `aSlots`;
    returns `|A|`. -/
def bandLoop (prices confs slots aConfs aSlots : Ptr) (n m band i nA : UInt64) : SolanaM UInt64 := do
  if h : i >= n then
    return nA
  else
    let x ← loadU64 prices (i * 8)
    if withinU band m x then
      storeU64 aConfs (nA * 8) (← loadU64 confs (i * 8))
      storeU64 aSlots (nA * 8) (← loadU64 slots (i * 8))
      bandLoop prices confs slots aConfs aSlots n m band (i + 1) (nA + 1)
    else
      bandLoop prices confs slots aConfs aSlots n m band (i + 1) nA
termination_by (n - i).toNat
decreasing_by all_goals exact loop_dec i n h

/-- Least of `arr[i..n)` and `best` (model `minOf`). -/
def minLoop (arr : Ptr) (n i best : UInt64) : SolanaM UInt64 := do
  if h : i >= n then
    return best
  else
    let x ← loadU64 arr (i * 8)
    minLoop arr n (i + 1) (if x < best then x else best)
termination_by (n - i).toNat
decreasing_by exact loop_dec i n h

/-- Run the aggregation for the feed at `fd` under the set at `sd` and write the FEED record on quorum (SPEC §5).
    Returns 1 if the record was written, 0 otherwise. -/
@[noinline] def aggregateFeed (sd fd : Ptr) (nowSlot nowTs : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 320
  let prices := buf
  let confs := buf + 64
  let slots := buf + 128
  let aConfs := buf + 192
  let aSlots := buf + 256
  let k ← loadU64 sd (SetOff.params + ParOff.k)
  let nF ← collectLoop sd fd prices confs slots nowSlot nowTs 0 0
  if nF < k || k == 0 then return 0
  let m ← lowerMedianU prices nF
  let nA ← bandLoop prices confs slots aConfs aSlots nF m (← loadU64 sd (SetOff.params + ParOff.bandBps)) 0 0
  if nA < k then return 0
  let c ← lowerMedianU aConfs nA
  let minS ← minLoop aSlots nA 1 (← loadU64 aSlots 0)
  let prevS ← loadU64 fd OracleAdapter.FeedOff.publishSlot
  let pubS := if minS < prevS then prevS else minS
  storeU64 fd OracleAdapter.FeedOff.price m
  storeU64 fd OracleAdapter.FeedOff.conf c
  storeU64 fd OracleAdapter.FeedOff.publishSlot pubS
  storeU64 fd FeedOff.lastAggSlot nowSlot
  storeU64 fd FeedOff.aggCount ((← loadU64 fd FeedOff.aggCount) + 1)
  return 1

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
  let p := fd + FeedOff.posts + ki * PostOff.size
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
  let w ← aggregateFeed sd fd nowSlot nowTs
  if w == 1 then
    log64 EVT_AGG (← loadU64 fd OracleAdapter.FeedOff.price) (← loadU64 fd OracleAdapter.FeedOff.conf)
      (← loadU64 fd OracleAdapter.FeedOff.publishSlot) (← loadU64 fd FeedOff.aggCount)
  return w

def postLoop (sd : Ptr) (set : AccountView) (progId ixp : Ptr) (cur : AccountView) (ki nowSlot nowTs keyGen b i written : UInt64) :
    SolanaM UInt64 := do
  if h : i >= b then
    return written
  else
    let w ← postOne sd set cur progId (ixp + PostIx.entries + i * PostIx.entSize) ki nowSlot nowTs keyGen
    let nxt ← AccountView.nextCursor cur
    postLoop sd set progId ixp nxt ki nowSlot nowTs keyGen b (i + 1) (written + w)
termination_by (b - i).toNat
decreasing_by exact loop_dec i b h

/-- Op 3 (`Post`): pusher key `keyIdx` posts one entry per feed. Accounts: `0. pusher (S)`, `1. set`, `2.. feed_1..feed_B (W)`.
    Data: `[3, keyIdx, B, pad×5, batchDigest[32], B × {price u64, conf u64, pubTime u64, policyTag u32, pad u32}]`.
    Whole-tx checks fail the tx (signer = live, active key `keyIdx`; set and every feed ours, feed bound to the set, no duplicate
    account); per-entry checks skip the entry with a log (SPEC §4). `batchDigest` is not stored (it stays in the ledger). -/
def handlePost (input : Ptr) : SolanaM Unit := do
  let (n, pusher, ix, progId) ← parseIxOnly input
  SolanaM.require (ix.len >= PostIx.entries) PFErr.badBatch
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
  let e := sd + SetOff.keys + ki * KeyOff.size
  SolanaM.require ((← loadU8 e KeyOff.live) == 1) PFErr.notPusher
  requireKeyEq (AccountView.keyPtr pusher) (e + KeyOff.key) PFErr.notPusher
  let (nowSlot, nowTs) ← getClock
  SolanaM.require ((← loadU64 e KeyOff.activeFrom) <= nowSlot) PFErr.notPusher
  let keyGen := (← loadU32 e KeyOff.gen).toUInt64
  let first ← AccountView.nextCursor set
  let w ← postLoop sd set progId ix.ptr first ki nowSlot nowTs keyGen b 0 0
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
    let e := sd + SetOff.keys + i * KeyOff.size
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

/-- Op 2 (`InitFeed`): the admin initialises a fresh 512 B feed bound to `set`.
    Accounts (4): `0. feed (W)`, `1. set`, `2. root (W)`, `3. admin (S)`. Data (40 B): `[2, unitExp, pad×6, policyHash[32]]`.
    The FEED record starts as magic "FEED", price 0, conf 0, publishSlot 0 (Toly's parser refuses it until the first quorum). -/
def handleInitFeed (input : Ptr) : SolanaM Unit := do
  let (n, feed, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 40) Err.invalidInstructionData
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
  storeU32 fd FeedOff.magic2 MAGIC_PFDA
  storeU32 fd OracleAdapter.FeedOff.magic OracleAdapter.MAGIC_FEED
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
      `[4, 3 (SetPolicy), pad×6, policyHash[32]]`; `[4, 4 (CloseFeed)]`. -/
def handlePropose (input : Ptr) : SolanaM Unit := do
  let (n, tgt, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  let (nowSlot, _) ← getClock
  if kind == Kind.addKey || kind == Kind.setParams then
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
      SolanaM.require ((← loadU8 (sd + SetOff.keys + idx * KeyOff.size) KeyOff.live) == 0) PFErr.badKeys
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
  else if kind == Kind.setPolicy || kind == Kind.closeFeed then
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
    zeroWords fd FeedOff.pPolicy 4
    if kind == Kind.setPolicy then
      SolanaM.require (ix.len >= 40) Err.invalidInstructionData
      pubkeyCopy (fd + FeedOff.pPolicy) (ix.ptr + 8)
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
      `keysOk k nLive`.
    Feed: accounts (4) `0. feed (W)`, `1. set`, `2. root`, `3. recipient (W)`; data `[5, 1]`.
      SetPolicy: the policy hash changes. CloseFeed: the record is tombstoned (magic "CLSD", so Toly's parser refuses it) and its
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
      let e := sd + SetOff.keys + idx * KeyOff.size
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
      SolanaM.require (keysOk (← loadU64 par ParOff.k) nLive) PFErr.badKeys
      copyParams (sd + SetOff.params) par
      copyParams (sd + SetOff.prev) par
    storeU8 sd SetOff.pKind 0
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
      storeU8 fd FeedOff.pKind 0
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

/-- Op 6 (`Cancel`): the admin or the guardian clears a pending change.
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
    storeU8 sd SetOff.pKind 0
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
    storeU8 fd FeedOff.pKind 0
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
  let e := sd + SetOff.keys + idx * KeyOff.size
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
  storeU8 sd SetOff.pKind 0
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

/-- Pause (`on`) or unpause each feed `cur, …` (`i < m`). On: `paused = 1`, `price = 0`, `publishSlot = 0` (PF11: Toly's parser
    refuses the record from the next read on). Off: `paused = 0` (the next quorum writes again). -/
def pauseLoop (cur : AccountView) (progId : Ptr) (on : UInt8) (m i : UInt64) : SolanaM Unit := do
  if h : i >= m then
    return ()
  else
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
    let nxt ← AccountView.nextCursor cur
    pauseLoop nxt progId on m (i + 1)
termination_by (m - i).toNat
decreasing_by exact loop_dec i m h

/-- Op 10 (`SetPause`): pause or unpause feeds `2..` in one call.
    The guardian or the admin may pause and unpause. An armed pauser may pause (only), once: the call disarms it (PF16) until the
    guardian re-arms it (`SetPausers`). Accounts: `0. root (W)`, `1. signer (S)`, `2.. feed_1..feed_m (W)`, `m ≥ 1`.
    Data: `[10, on (0 | 1)]`. -/
def handleSetPause (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 2) Err.invalidInstructionData
  let signer ← AccountView.nextCursor root
  requireNonDup root; requireNonDup signer
  let g ← checkRoot root progId
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  let on ← loadU8 ix.ptr 1
  SolanaM.require (on <= 1) PFErr.badParams
  let sk := AccountView.keyPtr signer
  let isA ← pubkeyEq sk (g + RootOff.admin)
  let isG ← pubkeyEq sk (g + RootOff.guardian)
  if !(isA || isG) then
    SolanaM.require (on == 1) PFErr.notPauser
    SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
    if (← pubkeyEq sk (g + RootOff.pauser0)) && (← loadU8 g RootOff.armed0) == 1 then
      storeU8 g RootOff.armed0 0
    else if (← pubkeyEq sk (g + RootOff.pauser1)) && (← loadU8 g RootOff.armed1) == 1 then
      storeU8 g RootOff.armed1 0
    else SolanaM.fail PFErr.notPauser
  let first ← AccountView.nextCursor signer
  pauseLoop first progId on (n - 2) 0
  log64 EVT_PAUSE on.toUInt64 (n - 2) 0 0

/-- Op 11 (`SetPausers`): the guardian replaces both pauser keys and re-arms both.
    Accounts (2): `0. root (W)`, `1. guardian (S)`. Data (72 B): `[11, pad×7, pauser0, pauser1]`. -/
def handleSetPausers (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 72) Err.invalidInstructionData
  let gu ← AccountView.nextCursor root
  requireNonDup root; requireNonDup gu
  let g ← checkRoot root progId
  requireGuardian g gu
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  pubkeyCopy (g + RootOff.pauser0) (ix.ptr + 8)
  pubkeyCopy (g + RootOff.pauser1) (ix.ptr + 40)
  storeU8 g RootOff.armed0 1
  storeU8 g RootOff.armed1 1
  log64 EVT_PAUSERS 0 0 0 0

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
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.PushFeed
