/-
  Companions.BufferTrancheLink
  What BufferTranche reads of other programs, under short names:
  - InsuranceModule's pool and receipt (offsets taken from its records, `Percolator/Insurance/Impl/Records.lean`);
  - our Launcher's config and MarketRecord and FeedRelay's config (offsets copied from `Launcher.lean` / `FeedRelay.lean`), with the
    launcher's rule "this record's market is verified NOW" (`verifiedNow`).
  The launcher part is a COPY so that BufferTranche does not import the launcher. `BufferTrancheVerify` does not compare the copies; the e2e
  suite runs InitTranche on markets that the real launcher made, and refuses each wrong instance.

  Oracle class: only class 1 (FeedRelay) is accepted. A record of class 0 (Toly's OracleAdapter) is refused.
-/
import LeanSVM
import LeanSVM.Token2022
import Percolator.Layout
import Percolator.Insurance.Impl.Records
import Companions.CoreCompat

namespace Companions.BufferTranche

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### InsuranceModule -/

-- `Rec.Pool`: 168 bytes, marker "INSP".
namespace ImPool
  abbrev size       : UInt64 := InsuranceModule.Rec.Pool.size
  abbrev marker     : UInt32 := InsuranceModule.Rec.Pool.marker
  abbrev poolKind   : UInt64 := InsuranceModule.Rec.Pool.poolKindOff
  abbrev cooldown   : UInt64 := InsuranceModule.Rec.Pool.cooldownSlotsOff
  abbrev total      : UInt64 := InsuranceModule.Rec.Pool.totalSharesOff
  abbrev percProg   : UInt64 := InsuranceModule.Rec.Pool.percolatorProgOff
  abbrev dex        : UInt64 := InsuranceModule.Rec.Pool.dexOff
  abbrev market     : UInt64 := InsuranceModule.Rec.Pool.marketOff
  abbrev mint       : UInt64 := InsuranceModule.Rec.Pool.quoteMintOff
  abbrev delay      : UInt64 := InsuranceModule.Rec.Pool.withdrawDelaySlotsOff
  abbrev marketId   : UInt64 := InsuranceModule.Rec.Pool.marketIdOff
end ImPool

-- `Rec.Receipt`: 128 bytes, marker "INSR".
namespace ImRec
  abbrev size   : UInt64 := InsuranceModule.Rec.Receipt.size
  abbrev marker : UInt32 := InsuranceModule.Rec.Receipt.marker
  abbrev shares : UInt64 := InsuranceModule.Rec.Receipt.sharesOff
  abbrev pool   : UInt64 := InsuranceModule.Rec.Receipt.poolOff
  abbrev owner  : UInt64 := InsuranceModule.Rec.Receipt.ownerOff
end ImRec

/-- InsuranceModule's operations used here: `Deposit` (both kinds of pool) and `Withdraw` of a buffer pool (op 2 is the insurance pool's). -/
def IM_OP_DEPOSIT         : UInt8 := 1
def IM_OP_WITHDRAW_BUFFER : UInt8 := 8
/-- First seed of a buffer pool's address, "bufp" (`Insurance/Impl/InitPool.lean`, `PoolKind.tag`). -/
def TAG_BUF_POOL : UInt32 := 0x70667562

theorem im_layout : ImPool.size = 168 ∧ ImRec.size = 128 ∧ ImPool.marker = 0x50534E49 ∧ ImRec.marker = 0x52534E49 := by decide

/-! ### Error codes of BufferTranche (band 1060-1090) -/

namespace BErr
  def progMismatch   : UInt64 := 1060 -- percProg / imProg / launcher pins
  def pinMismatch    : UInt64 := 1061 -- an account differs from the one pinned in cfg
  def badPda         : UInt64 := 1062 -- tranchePda is not PDA["btrn", cfg, bump] (or signs at top level)
  def badStaging     : UInt64 := 1063 -- staging token account not fresh/ours/clean
  def badImReceipt   : UInt64 := 1064 -- IM receipt not fresh / not ours
  def badPool        : UInt64 := 1065 -- IM pool is not the market's kind-1 bufferAuth with cooldown 0 and delay 0
  def badRecord      : UInt64 := 1066 -- launcher record missing / not verified / other market
  def notJuniorOwner : UInt64 := 1067 -- junior must be the launcher record's creator
  def badParams      : UInt64 := 1068
  def ratioBreached  : UInt64 := 1069 -- the creator's cushion would fall below juniorMinBps
  def notOwner       : UInt64 := 1070 -- receipt owner / junior owner mismatch
  def timerActive    : UInt64 := 1071 -- exit ticket not matured
  def exitPending    : UInt64 := 1072 -- one pending exit per receipt
  def nothingPending : UInt64 := 1073
  def belowMin       : UInt64 := 1074 -- amount < minDeposit, or credit 0
  def wipedOut       : UInt64 := 1075 -- senior class value is 0 while shares exist: no new senior deposits
  def insufficient   : UInt64 := 1076
  def dustExit       : UInt64 := 1077 -- payout below one IM pool share
  def birthMismatch  : UInt64 := 1078 -- read-back after a CPI disagrees / ledger invariant broken
  def minSharesNotMet : UInt64 := 1079
  -- v2 (band extension 1080-1089, council lean-buffertranche-r1)
  def ticketExpired  : UInt64 := 1080 -- exit ticket past unlock + exitWindow: request again
  def deficitOpen    : UInt64 := 1081 -- senior deposit while the senior class has an open deficit (claim > sv)
  def notUpgradeAuth : UInt64 := 1082 -- InitPins not signed by this program's upgrade authority
  def badPins        : UInt64 := 1083 -- pins account missing / not ours / not initialised / not the canonical PDA (v3)
  -- v3 (council lean-buffertranche-r2)
  def sweepIncomplete : UInt64 := 1084 -- the trailing portfolios do not hold ALL of the market's open legs (Market.activeLegs)
  def lossPending    : UInt64 := 1085 -- senior deposit while a pending (uncharged) loss reaches into the senior class
  def staleOracle    : UInt64 := 1086 -- exit completion while the ACTIVE market's oracle is stale (StartWindDown is permissionless)
  def badPortfolio   : UInt64 := 1087 -- a trailing account is not a Core portfolio of this dex (or is a duplicate)
  -- v4 (council lean-buffertranche-r3): 1084-1087 are retired (no sweep, no oracle gate); v5 reuses 1084 and 1085 (below)
  def juniorLocked   : UInt64 := 1088 -- junior withdrawal while Core can still charge the buffer (open positions, not resolved)
  def seniorLocked   : UInt64 := 1089 -- v4 strict mode only; v5: retired (no strict mode, no path raises it)
  -- v5 (council lean-buffertranche-r4), reusing two retired v3 codes
  def noticeRequired : UInt64 := 1084 -- junior release on a market that is not FINAL: no matured, unexpired JuniorNotice covers it
  def juniorBelowMin : UInt64 := 1085 -- senior deposit: the junior left is below the depositor's `minJunior` (v6: mandatory)
  def releaseWindow  : UInt64 := 1086 -- v6: senior deposit while an announced junior release is usable (retired v3 code reused)
  -- v7 (council lean-buffertranche-r12 veto A5, decision PROD-028)
  def priceGuard     : UInt64 := 1090 -- senior deposit: the minted shares are worth more than 1 bp less than the credit (share price too high for this amount)
end BErr

/-! ### Small helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress")` equals the key at `expectPtr`. -/
@[noinline] def pda3Eq (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr) : SolanaM Bool := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  if rc != 0 then return false
  return (if (← pubkeyEq outPtr expectPtr) then (1 : UInt64) else 0) == 1

/-! ### Launcher and FeedRelay (copies) -/

def MAGIC_LCFG : UInt32 := 0x46434C50 -- "PLCF" (Launcher.lean)
def MAGIC_PLMR : UInt32 := 0x524D4C50 -- "PLMR": the launcher's MarketRecord
def TAG_FRLY   : UInt32 := 0x796C7266 -- "frly": seed of a relay's oracle authority (FeedRelay.TAG_FRLY)
def MAGIC_FRLY : UInt32 := 0x594C5246 -- "FRLY"

-- `LauncherCfg` (Launcher.lean `CfgOff`).
namespace LcfgOff
  def size          : UInt64 := 544
  def version       : UInt64 := 4
  def percProg      : UInt64 := 8
  def dex           : UInt64 := 40
  def feedRelayProg : UInt64 := 376
end LcfgOff
/-- `LAUNCHER_VERSION` -/
def LAUNCHER_VERSION : UInt8 := 11

-- `MarketRecord` (Launcher.lean `RecOff`).
namespace LrecOff
  def size        : UInt64 := 272
  def verified    : UInt64 := 5
  def oracleClass : UInt64 := 6
  def oracleBump  : UInt64 := 7
  def cfg         : UInt64 := 8
  def market      : UInt64 := 40
  def creator     : UInt64 := 72
  def marketId    : UInt64 := 104
  def oracleCfg   : UInt64 := 176
end LrecOff

-- `RelayCfg` (FeedRelay.lean `CfgOff`).
namespace RelOff
  def size          : UInt64 := 352
  def sourceType    : UInt64 := 5
  def halt          : UInt64 := 7
  def sourceAccount : UInt64 := 72
  def sourceOwner   : UInt64 := 104
  def sourceFeedId  : UInt64 := 136
  def maxSourceAge  : UInt64 := 200
  def maxConfBps    : UInt64 := 208
end RelOff

-- Pyth `PriceUpdateV2` (`Percolator/Oracle/Impl/Formats.lean`).
namespace PythOff
  def minSize     : UInt64 := 133
  def verLevel    : UInt64 := 40
  def feedId      : UInt64 := 41
  def price       : UInt64 := 73
  def conf        : UInt64 := 81
  def expo        : UInt64 := 89
  def publishTime : UInt64 := 93
  def postedSlot  : UInt64 := 125
end PythOff

def DISC_PYTH_V2 : UInt64 := 0xCDF47E9D6323F122
def FEED_PYTH_V2 : UInt8 := 1

/-- Exact `10^n` for `0 <= n <= 18`. -/
def pow10Loop (acc n : UInt64) : UInt64 :=
  if h : n = 0 then acc
  else pow10Loop (acc * 10) (n - 1)
termination_by n.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < n.toNat := by
    have hne : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (n - 1).toNat < n.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

def CANON_MAX_MARK         : UInt64 := 500_000_000_000
def CANON_MAX_MOVE_BPS     : UInt64 := 100
def CANON_MAX_MARK_DEV_BPS : UInt64 := 200
def CANON_GRACE_SECS       : UInt64 := 120
def READ_OK         : UInt8 := 0
def READ_GAP        : UInt8 := 1
def READ_UNREADABLE : UInt8 := 2

def stepU (p mv : UInt64) : UInt64 := p * mv / BPS_DEN
def headroomU (p mv : UInt64) : Bool := stepU p (mv >>> 1) ≥ 2
def markAgeU (curSlot lastSlot : UInt64) : UInt64 := if curSlot ≥ lastSlot then curSlot - lastSlot else 0
def markLiveU (st : UInt8) (p mv age lim : UInt64) : Bool :=
  st == STATUS_ACTIVE && p ≤ CANON_MAX_MARK && mv ≤ CANON_MAX_MOVE_BPS && age ≤ lim && headroomU p mv
/-- The launcher's `markAgeLimitU` for class 1: 15/16 of the market's `maxStaleness`. -/
def markAgeLimitU (ms : UInt64) : UInt64 := ms - (ms >>> 4)
def distU (x y : UInt64) : UInt64 := if x ≥ y then x - y else y - x
def markBandU (p t : UInt64) : Bool :=
  p ≤ MAX_PRICE && t ≤ MAX_PRICE && distU p t * BPS_DEN ≤ CANON_MAX_MARK_DEV_BPS * t
def graceAgeU (m : UInt64) : UInt64 := if m ≤ 0xFFFFFFFFFFFFFFFF - CANON_GRACE_SECS then m + CANON_GRACE_SECS else 0xFFFFFFFFFFFFFFFF
def tolyFreshU (curTs pubTime m : UInt64) : Bool :=
  (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
    ((curTs >= pubTime && (curTs - pubTime) <= m) || (pubTime > curTs && (pubTime - curTs) <= 30))
def pastGraceU (curTs pubTime g : UInt64) : Bool := pubTime ≤ curTs && curTs - pubTime > g
def pythScaleRawU (rawPrice rawConf : UInt64) (rawExpo : UInt32) : Bool × UInt64 × UInt64 :=
  let valid := rawPrice > 0 && (rawPrice >>> 63) == 0
  let neg := (rawExpo &&& 0x80000000) != 0
  let negExp := (0 - rawExpo).toUInt64
  let posExp := rawExpo.toUInt64
  let mode : UInt64 :=
    if !valid then 0
    else if neg then (if negExp > 18 then 0 else if negExp == 6 then 1 else if negExp > 6 then 2 else 3)
    else (if posExp > 6 then 0 else 4)
  let k : UInt64 := if mode == 2 then negExp - 6 else if mode == 3 then 6 - negExp else if mode == 4 then posExp + 6 else 0
  let m := pow10Loop 1 k
  let pr : UInt64 := if mode == 0 then 0 else if mode == 2 then rawPrice / m else rawPrice * m
  let cf : UInt64 := if mode == 0 then 0 else if mode == 2 then rawConf / m + (if rawConf % m != 0 then 1 else 0) else rawConf * m
  let ok : Bool := mode != 0 && (mode <= 2 || (pr / m == rawPrice && ((mode == 3 && cf / m == rawConf) ||
    (mode == 4 && (rawConf == 0 || cf / m == rawConf)))))
  (ok, pr, cf)
def pythScaleU (rawPrice rawConf : UInt64) (rawExpo : UInt32) : Bool × UInt64 × UInt64 :=
  let r := pythScaleRawU rawPrice rawConf rawExpo
  (r.1 && r.2.1 > 0 && r.2.1 ≤ MAX_PRICE, r.2.1, r.2.2)
def printClassU (old fresh good : Bool) : UInt8 :=
  if old then READ_UNREADABLE else if fresh && good then READ_OK else READ_GAP

/-- One reading of a Pyth account under the relay's pins: `out` = class u8 @0, price E6 u64 @8 (the launcher's `legReadInto`, for a pinned
    feed id). An account that is not the pinned one refuses the instruction. -/
@[noinline] def legReadInto (out : Ptr) (feed : AccountView) (keyPtr ownerPtr fidPtr : Ptr) (ftype : UInt8)
    (maxAge maxConfBps curSlot curTs : UInt64) : SolanaM Unit := do
  SolanaM.require (ftype == FEED_PYTH_V2) BErr.badRecord
  SolanaM.require (← pubkeyEq (AccountView.keyPtr feed) keyPtr) BErr.badRecord
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) ownerPtr) Err.illegalOwner
  let fData := AccountView.dataPtr feed
  SolanaM.require ((← AccountView.dataLen feed) >= PythOff.minSize) Err.accountDataTooSmall
  SolanaM.require ((← loadU64 fData 0) == DISC_PYTH_V2) BErr.badRecord
  SolanaM.require ((← loadU8 fData PythOff.verLevel) == 1) BErr.badRecord
  SolanaM.require (← pubkeyEq (fData + PythOff.feedId) fidPtr) BErr.badRecord
  let pubTime ← loadU64 fData PythOff.publishTime
  let (sOk, pg, cg) := pythScaleU (← loadU64 fData PythOff.price) (← loadU64 fData PythOff.conf)
    (← loadU32 fData PythOff.expo)
  let good := sOk && cg <= (← mulDiv64 (if sOk then pg else 0) maxConfBps BPS_DEN)
  let fresh := tolyFreshU curTs pubTime maxAge && (← loadU64 fData PythOff.postedSlot) <= curSlot
  storeU8 out 0 (printClassU (pastGraceU curTs pubTime (graceAgeU maxAge)) fresh good)
  storeU64 out 8 (if good then pg else 0)

/-- The launcher's `relayReadInto`: a halted relay is unreadable. -/
@[noinline] def relayReadInto (out : Ptr) (rData : Ptr) (src : AccountView) : SolanaM Unit := do
  if (← loadU8 rData RelOff.halt) != 0 then
    storeU8 out 0 READ_UNREADABLE; storeU64 out 8 0; return
  let clk ← stackAlloc 40
  let rc ← sysGetClock clk
  SolanaM.require (rc == 0) Err.invalidAccountData
  let curSlot ← loadU64 clk 0; let curTs ← loadU64 clk 32
  legReadInto out src (rData + RelOff.sourceAccount) (rData + RelOff.sourceOwner)
    (rData + RelOff.sourceFeedId) (← loadU8 rData RelOff.sourceType)
    (← loadU64 rData RelOff.maxSourceAge) (← loadU64 rData RelOff.maxConfBps) curSlot curTs

/-- The launcher's `instanceBound` for class 1: the market carries the record's dex and market id, and its oracle authority is the PDA of
    the record's relay config. -/
@[noinline] def instanceBound (cData rData mData : Ptr) : SolanaM Bool := do
  let dx := (if (← pubkeyEq (mData + MktOff.dex) (cData + LcfgOff.dex)) then (1 : UInt64) else 0) == 1
  let mi := (← loadU64 mData MktOff.marketId) == (← loadU64 rData LrecOff.marketId)
  let oa ← pda3Eq TAG_FRLY (rData + LrecOff.oracleCfg) (← loadU8 rData LrecOff.oracleBump) (cData + LcfgOff.feedRelayProg)
    (mData + MktOff.oracleAuth)
  return dx && mi && oa

/-- The launcher's `verifiedNow` for a record of class 1 (class 0 is refused): the config is the launcher's and the record's, the market is
    the record's instance, ACTIVE with a young price, and that price is within 2 % of what the pinned relay's source says now. -/
@[noinline] def verifiedNow (lProg : Ptr) (lcfg : AccountView) (rData mData : Ptr) (oc f0 : AccountView) : SolanaM Bool := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lcfg) lProg) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lcfg) == LcfgOff.size) Err.invalidAccountData
  let cData := AccountView.dataPtr lcfg
  SolanaM.require ((← loadU32 cData 0) == MAGIC_LCFG) PErr.invalidMagic
  SolanaM.require ((← loadU8 cData LcfgOff.version) == LAUNCHER_VERSION) BErr.badRecord
  requireKeyEq (rData + LrecOff.cfg) (AccountView.keyPtr lcfg) BErr.badRecord
  SolanaM.require ((← loadU8 rData LrecOff.oracleClass) == 1) BErr.badRecord
  if !(← instanceBound cData rData mData) then return false
  let p ← loadU64 mData MktOff.markPrice
  let age := markAgeU (← getSlot) (← loadU64 mData MktOff.lastOracleSlot)
  let lim := markAgeLimitU (← loadU64 mData MktOff.maxStaleness)
  let live := markLiveU (← loadU8 mData MktOff.status) p (← loadU64 mData MktOff.maxMoveBps) age lim
  if !live then return false
  requireKeyEq (AccountView.keyPtr oc) (rData + LrecOff.oracleCfg) BErr.badRecord
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr oc) (cData + LcfgOff.feedRelayProg)) BErr.badRecord
  SolanaM.require ((← AccountView.dataLen oc) == RelOff.size) BErr.badRecord
  SolanaM.require ((← loadU32 (AccountView.dataPtr oc) 0) == MAGIC_FRLY) BErr.badRecord
  let ob ← stackAlloc 16
  relayReadInto ob (AccountView.dataPtr oc) f0
  let k ← loadU8 ob 0; let spot ← loadU64 ob 8
  return live && k == READ_OK && markBandU p spot

end Companions.BufferTranche
