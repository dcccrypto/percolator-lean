import LeanSVM
import Percolator.Layout
import Percolator.Oracle.Impl.Formats
import Percolator.Oracle.Records
import Percolator.Oracle.Impl.AdapterRecordPlan

/-!
# Companions.OldOracle

The parts of the previous `Percolator.OracleAdapter` that the relay and the launcher still call and that the rewritten oracle
programs no longer export: the four feed parsers, the crank step and the clock read. Copied from upstream 7c96c4eb with our
fixes #405, #406 and #412, with one change: the half step follows the rewritten Core (`stepBps`).
Feed formats, constants, error codes and `ewmaBlendU64` come from the pin (`Percolator.Oracle.Impl.*`).
-/

namespace Companions.OldOracle

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Percolator.OracleAdapter

/-- Funding is counted in index units, `K_SCALE` to a price unit: `POS_SCALE * SLOTS_PER_8H / K_SCALE`. -/
def FUND_DEN : UInt64 := 7_200_000

theorem fund_den_is : FUND_DEN * K_SCALE = POS_SCALE * SLOTS_PER_8H := by decide

/-- `10^(18 - 6)`: Switchboard values have 18 decimals. -/
def SWITCHBOARD_TO_E6 : UInt64 := 1_000_000_000_000

/- The adapter account of the pin, under the offset names that the launcher uses. -/
namespace AdpOff
  abbrev size             : UInt64 := Oracle.Rec.Adapter.size
  abbrev magic            : UInt64 := 0
  abbrev pdaBump          : UInt64 := Oracle.Rec.Adapter.pdaBumpOff
  abbrev feedType         : UInt64 := Oracle.Rec.Adapter.feedTypeOff
  abbrev quoteFeedType    : UInt64 := Oracle.Rec.Adapter.quoteFeedTypeOff
  abbrev flags            : UInt64 := Oracle.Rec.Adapter.flagsOff
  abbrev percProg         : UInt64 := Oracle.Rec.Adapter.percProgOff
  abbrev market           : UInt64 := Oracle.Rec.Adapter.marketOff
  abbrev feedAccount      : UInt64 := Oracle.Rec.Adapter.feedAccountOff
  abbrev maxFeedAge       : UInt64 := Oracle.Rec.Adapter.maxFeedAgeOff
  abbrev maxConfBps       : UInt64 := Oracle.Rec.Adapter.maxConfBpsOff
  abbrev fundingBpsPerStep : UInt64 := Oracle.Rec.Adapter.fundingBpsOff
  abbrev feedOwner        : UInt64 := Oracle.Rec.Adapter.feedOwnerOff
  abbrev feedId           : UInt64 := Oracle.Rec.Adapter.feedIdOff
  abbrev quoteFeed        : UInt64 := Oracle.Rec.Adapter.quoteFeedOff
  abbrev quoteFeedOwner   : UInt64 := Oracle.Rec.Adapter.quoteFeedOwnerOff
  abbrev quoteFeedId      : UInt64 := Oracle.Rec.Adapter.quoteFeedIdOff
  abbrev ewmaAlphaBps     : UInt64 := Oracle.Rec.Adapter.ewmaAlphaBpsOff
  abbrev ewmaPrice        : UInt64 := Oracle.Rec.Adapter.averageOff
  abbrev ewmaMaxDevBps    : UInt64 := Oracle.Rec.Adapter.ewmaMaxDevBpsOff
end AdpOff

/-- One step towards the target as Core allows it: (new price, step). -/
def clampedStepNat (oldP targetP maxMoveBps : Nat) : Nat × Nat :=
  let maxAllowed := (oldP * maxMoveBps) / 10_000
  if targetP ≥ oldP then
    let step := min (targetP - oldP) maxAllowed
    (oldP + step, step)
  else
    let step := min (oldP - targetP) maxAllowed
    if oldP > step then (oldP - step, step) else (1, oldP - 1)

private def div128StepLoop (rem lo q denom : UInt64) (steps : UInt64) : UInt64 :=
  if h : steps = 0 then q
  else
    let topBit := lo >>> 63
    let remCarry := rem >>> 63
    let rem1 := (rem <<< 1) ||| topBit
    let lo1 := lo <<< 1
    let q1 := q <<< 1
    if remCarry != 0 || rem1 >= denom then
      div128StepLoop (rem1 - denom) lo1 (q1 ||| 1) denom (steps - 1)
    else
      div128StepLoop rem1 lo1 q1 denom (steps - 1)
termination_by steps.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < steps.toNat := by
      have hne : steps.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (steps - 1).toNat < steps.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Overflow-checked `⌊(hi * 2^64 + lo) / denom⌋` for non-negative 128-bit oracle values. -/
def divU128By64 (hi lo denom : UInt64) : SolanaM UInt64 := do
  SolanaM.require (denom != 0) Err.arithmeticOverflow
  if hi == 0 then
    return lo / denom
  else
    SolanaM.require (hi < denom) Err.arithmeticOverflow
    return div128StepLoop hi lo 0 denom 64

/-- Ceiling variant of `divU128By64` (confidence values must never truncate to `0`).
    The wrapped low word `q * denom` equals `lo` iff the remainder is zero (`rem < denom < 2^64`). -/
def divU128By64Ceil (hi lo denom : UInt64) : SolanaM UInt64 := do
  let q ← divU128By64 hi lo denom
  if q * denom == lo then return q
  else
    SolanaM.require (q != 0xFFFFFFFFFFFFFFFF) Err.arithmeticOverflow
    return q + 1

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

/-- Scale a positive `u64` value with `10^(-negExp)` decimals to `E6` (`10^(-6)`). -/
def scaleU64ToE6 (val negExp : UInt64) : SolanaM UInt64 := do
  SolanaM.require (negExp <= 18) OErr.badFeedFormat
  if negExp == 6 then
    return val
  else if negExp > 6 then
    let div := pow10Loop 1 (negExp - 6)
    return val / div
  else
    let mult := pow10Loop 1 (6 - negExp)
    let res := val * mult
    SolanaM.require (res / mult == val) Err.arithmeticOverflow
    return res

/-- Ceiling variant of `scaleU64ToE6`: a non-zero confidence never downscales to `0`. -/
def scaleU64ToE6Ceil (val negExp : UInt64) : SolanaM UInt64 := do
  SolanaM.require (negExp <= 18) OErr.badFeedFormat
  if negExp > 6 then
    let div := pow10Loop 1 (negExp - 6)
    return val / div + (if val % div != 0 then 1 else 0)
  else scaleU64ToE6 val negExp

/-- Scale a positive `u128` `(hi, lo)` value with `10^(-dec)` decimals to `E6` (`10^(-6)`). -/
def scaleU128ToE6 (hi lo dec : UInt64) : SolanaM UInt64 := do
  SolanaM.require (dec <= 18) OErr.badFeedFormat
  if dec >= 6 then
    if dec == 6 then
      SolanaM.require (hi == 0) Err.arithmeticOverflow
      return lo
    else
      divU128By64 hi lo (pow10Loop 1 (dec - 6))
  else
    SolanaM.require (hi == 0) Err.arithmeticOverflow
    scaleU64ToE6 lo dec

/-- Parse and validate one oracle account according to `feedType`, returning `(priceE6, confE6)`.
    Always enforces account key, pinned owner, Anchor discriminator, format constraints, and `feed_id`.
    When `allowStale == true` (hybrid after-hours mode), a stale feed returns `(0, 0)` so the caller
    can cleanly fall back to the carried EWMA mark instead of aborting. -/
def parseOracleFeed (feed : AccountView) (expectedKeyPtr expectedOwnerPtr expectedFidPtr : Ptr)
    (feedType : UInt8) (pinFid allowStale : Bool) (maxAge curSlot curTs : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr feed)   expectedKeyPtr)   OErr.feedMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) expectedOwnerPtr) Err.illegalOwner
  let dLen  ← AccountView.dataLen feed
  let fData := AccountView.dataPtr feed

  if feedType == FEED_CUSTOM then
    SolanaM.require (dLen >= FeedOff.size) Err.accountDataTooSmall
    SolanaM.require ((← loadU32 fData FeedOff.magic) == MAGIC_FEED) PErr.invalidMagic
    let price   ← loadU64 fData FeedOff.price
    let conf    ← loadU64 fData FeedOff.conf
    let pubSlot ← loadU64 fData FeedOff.publishSlot
    let fresh := curSlot >= pubSlot && (curSlot - pubSlot) <= maxAge
    if !fresh then
      if allowStale then return (0, 0)
      else SolanaM.fail OErr.feedStale
    SolanaM.require (price > 0 && price <= MAX_PRICE) PErr.invalidParams
    return (price, conf)

  else if feedType == FEED_PYTH_V2 then
    -- Official Pyth Pull Oracle `PriceUpdateV2` (Anchor Borsh LE, VerificationLevel::Full = 1)
    SolanaM.require (dLen >= PythOff.minSize) Err.accountDataTooSmall
    SolanaM.require ((← loadU64 fData 0) == DISC_PYTH_V2) OErr.badFeedFormat
    SolanaM.require ((← loadU8 fData PythOff.verLevel) == 1) OErr.badFeedFormat
    if pinFid then
      SolanaM.require (← pubkeyEq (fData + PythOff.feedId) expectedFidPtr) OErr.badFeedId
    let rawPrice ← loadU64 fData PythOff.price
    let rawConf  ← loadU64 fData PythOff.conf
    let rawExpo  ← loadU32 fData PythOff.expo
    let pubTime  ← loadU64 fData PythOff.publishTime
    let postSlot ← loadU64 fData PythOff.postedSlot
    -- Reject negative/zero `i64` price
    SolanaM.require (rawPrice > 0 && (rawPrice >>> 63) == 0) OErr.badFeedFormat
    let fresh := (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
                 ((curTs >= pubTime && (curTs - pubTime) <= maxAge) ||
                  (pubTime > curTs && (pubTime - curTs) <= 30)) &&
                 postSlot <= curSlot
    if !fresh then
      if allowStale then return (0, 0)
      else SolanaM.fail OErr.feedStale
    -- Convert `i32` exponent to E6 scale
    if (rawExpo &&& 0x80000000) != 0 then
      let negExp := (0 - rawExpo).toUInt64
      let pE6 ← scaleU64ToE6 rawPrice negExp
      let cE6 ← scaleU64ToE6Ceil rawConf negExp
      SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
      return (pE6, cE6)
    else
      let posExp := rawExpo.toUInt64
      SolanaM.require (posExp <= 6) OErr.badFeedFormat
      let mult := pow10Loop 1 (posExp + 6)
      let pE6 := rawPrice * mult
      let cE6 := rawConf  * mult
      SolanaM.require (pE6 / mult == rawPrice && pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
      SolanaM.require (rawConf == 0 || cE6 / mult == rawConf) Err.arithmeticOverflow
      return (pE6, cE6)

  else if feedType == FEED_CHAINLINK then
    -- Official Chainlink Solana OCR2 `Transmissions` (Anchor disc + 192B header + 48B Transmission ring)
    SolanaM.require (dLen >= ChainlinkOff.headerTotal + ChainlinkOff.entrySize) Err.accountDataTooSmall
    SolanaM.require ((← loadU64 fData 0) == DISC_CHAINLINK) OErr.badFeedFormat
    SolanaM.require ((← loadU8 fData ChainlinkOff.version) == 2) OErr.badFeedFormat
    let dec      := (← loadU8  fData ChainlinkOff.decimals).toUInt64
    let roundId  := (← loadU32 fData ChainlinkOff.latestRoundId).toUInt64
    let liveLen  := (← loadU32 fData ChainlinkOff.liveLength).toUInt64
    let liveCur  := (← loadU32 fData ChainlinkOff.liveCursor).toUInt64
    SolanaM.require (roundId > 0 && liveLen > 0) OErr.badFeedFormat
    let idx := (liveCur + liveLen - 1) % liveLen
    let entryOff := ChainlinkOff.headerTotal + idx * ChainlinkOff.entrySize
    SolanaM.require (dLen >= entryOff + ChainlinkOff.entrySize) Err.accountDataTooSmall
    let slot   ← loadU64 fData (entryOff + ChainlinkOff.entrySlot)
    let ansLo  ← loadU64 fData (entryOff + ChainlinkOff.entryAnswerLo)
    let ansHi  ← loadU64 fData (entryOff + ChainlinkOff.entryAnswerHi)
    -- Reject negative `i128` answers (`ansHi` sign bit set) or zero answer
    SolanaM.require ((ansHi >>> 63) == 0 && (ansHi != 0 || ansLo != 0)) OErr.badFeedFormat
    let fresh := curSlot >= slot && (curSlot - slot) <= maxAge
    if !fresh then
      if allowStale then return (0, 0)
      else SolanaM.fail OErr.feedStale
    let pE6 ← scaleU128ToE6 ansHi ansLo dec
    SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
    return (pE6, 0)

  else if feedType == FEED_SWITCHBOARD then
    -- Official Switchboard On-Demand `PullFeedAccountData` (`CurrentResult` at byte 2264, `PRECISION = 18`)
    SolanaM.require (dLen >= SwitchboardOff.minSize) Err.accountDataTooSmall
    SolanaM.require ((← loadU64 fData 0) == DISC_SWITCHBOARD) OErr.badFeedFormat
    let valLo   ← loadU64 fData SwitchboardOff.resValLo
    let valHi   ← loadU64 fData SwitchboardOff.resValHi
    let stdLo   ← loadU64 fData SwitchboardOff.resStdLo
    let stdHi   ← loadU64 fData SwitchboardOff.resStdHi
    let samples ← loadU8  fData SwitchboardOff.numSamples
    let resSlot ← loadU64 fData SwitchboardOff.resSlot
    SolanaM.require (samples >= 1 && resSlot > 0) OErr.badFeedFormat
    SolanaM.require ((valHi >>> 63) == 0 && (valHi != 0 || valLo != 0)) OErr.badFeedFormat
    SolanaM.require ((stdHi >>> 63) == 0) OErr.badFeedFormat
    let fresh := curSlot >= resSlot && (curSlot - resSlot) <= maxAge
    if !fresh then
      if allowStale then return (0, 0)
      else SolanaM.fail OErr.feedStale
    let pE6 ← divU128By64 valHi valLo SWITCHBOARD_TO_E6
    let cE6 ← divU128By64Ceil stdHi stdLo SWITCHBOARD_TO_E6
    SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
    return (pE6, cE6)

  else
    SolanaM.fail OErr.badFeedFormat

/-- Read both `Clock.slot` (offset 0) and `Clock.unix_timestamp` (offset 32) in one syscall. -/
def getClockSlotAndTs : SolanaM (UInt64 × UInt64) := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  let sl ← loadU64 buf 0
  let ts ← loadU64 buf 32
  return (sl, ts)

/-- A crank that has somewhere to go but no room to move is refused, so it does not renew the last-update slot, in two cases:
    only the half step is 0 (the next slot's crank moves the mark), or the mark is the first price below the smallest full step.
    That is the only such price a mark can fall to while positions are open (`stuck_price_is_first_below`), so their holders get the wind-down.
    At lower prices the positions were opened on a mark that could not move: the crank confirms it as before, otherwise one dust position
    could end an empty market. `maxStale < 2`: the next slot's crank could come too late, so nothing is refused. -/
@[inline] def refusesStuck (oldP rawMaxMove maxStale : UInt64) : Bool :=
  maxStale >= 2 && (oldP + 1) * rawMaxMove >= BPS_DEN

/-- The price move that Core Op 4 allows at this slot, in basis points (`Percolator.Core.Impl.NewPrice.withinBudget`): in the slot
    right after the last price only half of it, rounded down. -/
@[inline] def stepBps (maxMove curSlot lastSlot : UInt64) : UInt64 :=
  if curSlot == lastSlot + 1 && maxMove > 1 then maxMove >>> 1 else maxMove

/-- The crank step: an empty market takes the target at once; a loaded one moves by at most Core's budget, and the premium funding
    takes from what is left of it, in index units (`diff * K_SCALE + fundK ≤ ⌊oldP * stepBps / BPS_DEN⌋ * K_SCALE`). -/
@[inline] def computeCrankStep
    (oldP feedPrice rawMaxMove fundBps mktFundCfg curSlot lastSlot : UInt64) (isEmpty : Bool) (maxStale : UInt64 := 2) :
    SolanaM (UInt64 × UInt8 × UInt64) := do
  if isEmpty then
    return (feedPrice, 0, 0)
  let maxAllowed ← mulDiv64 oldP (stepBps rawMaxMove curSlot lastSlot) BPS_DEN
  SolanaM.require (feedPrice == oldP || maxAllowed != 0 || !refusesStuck oldP rawMaxMove maxStale) PErr.oracleClamp
  let (np, step) : UInt64 × UInt64 :=
    if feedPrice >= oldP then
      let raw := feedPrice - oldP
      let s := if raw < maxAllowed then raw else maxAllowed
      (oldP + s, s)
    else
      let raw := oldP - feedPrice
      let s := if raw < maxAllowed then raw else maxAllowed
      if oldP > s then (oldP - s, s) else (1, oldP - 1)
  let remBudget := if maxAllowed >= step then maxAllowed - step else 0
  let (fSign, fK) ← if mktFundCfg != 0 && fundBps > 0 && feedPrice != oldP && remBudget > 0 then do
      let maxFundE6 := ((mktFundCfg >>> 32) &&& 0xFFFF) * 100
      let dt := if curSlot > lastSlot then curSlot - lastSlot else 0
      let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
      let maxFundDelta ←
        if dtCap == 0 then pure 0
        else mulDiv64 oldP (maxFundE6 * dtCap) FUND_DEN
      let remBudgetK ← checkedMul64 remBudget K_SCALE
      let fundCap := if maxFundDelta < remBudgetK then maxFundDelta else remBudgetK
      let rawF ← mulDiv64 oldP (fundBps * K_SCALE) BPS_DEN
      let f := if rawF < fundCap then rawF else fundCap
      if f == 0 then pure (0, 0)
      else
        let sign : UInt8 := if oldP > feedPrice then 0 else 1
        pure (sign, f)
    else pure (0, 0)
  return (np, fSign, fK)

/-- Core charges a side per raw unit: `⌈oi * fundK / raw⌉` to the payer, `⌊oi * fundK / raw⌋` to the receiver. On a side cut by a bankruptcy
    (`raw > oi`) that rounding can be many times the funding itself. This cuts the amount so that the payer is never charged more than `fundK` over its
    whole side, and then sends the least that gives the receiver the same, so nothing is charged that gives the receiver nothing. What the payer is
    charged beyond what the receiver gets (less than one K unit per raw unit it holds plus one per unit of its open interest) stays in the
    vault. Unreduced sides: `fundK` as it is. -/
def wholeFunding (sign : UInt8) (fundK oiL oiS rL rS : UInt64) : SolanaM UInt64 := do
  if fundK == 0 || (rL <= oiL && rS <= oiS) then return fundK
  let (oiP, rP, oiR, rR) := if sign == 0 then (oiL, rL, oiS, rS) else (oiS, rS, oiL, rL)
  let pay ← if rP <= oiP || oiP == 0 then pure fundK else mulDiv64 (← mulDiv64 oiP fundK rP) rP oiP
  if rR <= oiR || oiR == 0 then return pay else mulDiv64Ceil (← mulDiv64 oiR pay rR) rR oiR

/-- An account that a caller supplies as a new record, or as a record to trust, holds lamports. An account without lamports lives only until
    the transaction ends (percolator-lean#392). -/
def requireFunded (a : AccountView) : SolanaM Unit := do SolanaM.require ((← AccountView.lamports a) != 0) Err.accountNotRentExempt

end Companions.OldOracle
