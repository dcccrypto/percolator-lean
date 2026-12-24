import LeanSVM.Verify.DslArith
import Percolator.Oracle.Impl.AdapterRecordPlan

/-!
# Percolator.Oracle.Impl.AdapterCrankPlan

What one adapter crank hands to Core, from the recorded sides and the market.
-/

set_option autoImplicit false

namespace Percolator.Oracle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

/-- The limits the adapter was set up with, and the market's staleness limit. -/
structure CrankLimits where
  maxAge   : UInt64
  maxConf  : UInt64
  /-- Smoothing or after-hours: the base price is the average. -/
  smoothed : Bool
  /-- After-hours: the average is used even without a live base price. -/
  hybrid   : Bool
  /-- `market.maxStaleness`: how long an after-hours average is good. -/
  horizon  : UInt64

/-- Now: the slot and the unix time. -/
structure Now where
  slot : UInt64
  time : UInt64

/-- Age by the feed's own time: seconds for Pyth (at most 30 ahead), slots for the other formats. -/
@[inline] def freshAt (pyth : Bool) (now : Now) (time maxAge : UInt64) : Bool :=
  if pyth then
    let ahead := if time > now.time then time - now.time else 0
    let age := if time > now.time then 0 else now.time - time
    ahead <= 30 && age <= maxAge
  else now.slot >= time && now.slot - time <= maxAge

/-- The side was looked at in this slot, its newest publication is usable, and the stored one is
still inside the limits now. -/
@[inline] def liveNow (s : Side) (pyth : Bool) (lim : CrankLimits) (now : Now) : Bool :=
  s.lookedAt == now.slot && s.live && freshAt pyth now s.time lim.maxAge &&
    s.price != 0 && s.price <= MAX_PRICE && lim.maxConf <= BPS_DEN &&
    s.conf <= s.price * lim.maxConf / BPS_DEN

/-- The base price. An after-hours market takes the average, after a look at the base in this slot,
within `horizon` of the last publication that moved it. -/
@[inline] def basePrice (base : Side) (pyth : Bool) (a : Average) (lim : CrankLimits) (now : Now) :
    Query.Scalar UInt64 :=
  Query.Scalar.ite lim.hybrid
    (do
      Query.Scalar.require (base.lookedAt == now.slot && a.value != 0 && now.slot >= a.movedAt &&
        now.slot - a.movedAt <= lim.horizon) Percolator.OracleAdapter.OErr.feedStale
      return a.value)
    (do
      Query.Scalar.require (liveNow base pyth lim now) Percolator.OracleAdapter.OErr.feedStale
      return (if lim.smoothed then a.value else base.price))

/-- The price the market should move to: the base price, or base over quote in E6. -/
@[inline] def targetPrice (base : Side) (basePyth hasQuote : Bool) (quote : Side) (quotePyth : Bool)
    (a : Average) (lim : CrankLimits) (now : Now) : Query.Scalar UInt64 := do
  let b ← basePrice base basePyth a lim now
  Query.Scalar.require (b != 0 && b <= MAX_PRICE) PErr.invalidParams
  Query.Scalar.ite hasQuote
    (do
      Query.Scalar.require (liveNow quote quotePyth lim now) Percolator.OracleAdapter.OErr.feedStale
      let ratio := b * POS_SCALE / quote.price
      Query.Scalar.require (ratio > 0 && ratio <= MAX_PRICE) PErr.invalidParams
      return ratio)
    (Query.Scalar.pure b)

/-- The market words the step reads. -/
structure CrankMarket where
  mark     : UInt64
  maxMove  : UInt64
  fundCfg  : UInt64
  lastSlot : UInt64
  /-- No open and no dead position. -/
  empty    : Bool

/-- The arguments of `UpdateOracle`. -/
structure Update where
  mark     : UInt64
  fundSign : UInt8
  fund     : UInt64

/-- From the mark towards `target`: straight there in an empty market. Otherwise at most `maxMove`
of the mark (half of it in the next slot), and funding inside what the step leaves of that. Refused: a price away from
the mark when that share of the mark rounds to 0. -/
@[inline] def step (m : CrankMarket) (target fundBps slot : UInt64) : Query.Scalar Update :=
  Query.Scalar.ite m.empty (Query.Scalar.pure ⟨target, 0, 0⟩) do
    let eff := if slot == m.lastSlot + 1 && m.maxMove > 1 then m.maxMove >>> 1 else m.maxMove
    let allowed ← Query.Scalar.mulDiv m.mark eff BPS_DEN
    let gap := if target >= m.mark then target - m.mark else m.mark - target
    -- a crank that cannot move would only keep the old price looking new
    Query.Scalar.require (gap == 0 || allowed != 0) PErr.oracleClamp
    let s := if gap < allowed then gap else allowed
    let mark := if target >= m.mark then m.mark + s else m.mark - s
    let left := allowed - s
    Query.Scalar.ite (m.fundCfg != 0 && fundBps > 0 && target != m.mark && left > 0)
      (do
        let most := ((m.fundCfg >>> 32) &&& 0xFFFF) * 100
        let dt := if slot > m.lastSlot then slot - m.lastSlot else 0
        let capped := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
        let delta ← Query.Scalar.ite (capped == 0) (Query.Scalar.pure 0)
          (Query.Scalar.mulDiv m.mark (most * capped * K_SCALE) (POS_SCALE * SLOTS_PER_8H))
        -- funding goes to Core in index units, `K_SCALE` of them to a price unit
        let room ← checkedMul left K_SCALE Err.arithmeticOverflow
        let cap := if delta < room then delta else room
        -- `fundBps` of the mark: basis points of a price unit are index units
        let raw ← checkedMul m.mark fundBps Err.arithmeticOverflow
        let f := if raw < cap then raw else cap
        return ⟨mark, if f == 0 then 0 else if m.mark > target then 0 else 1, f⟩)
      (Query.Scalar.pure ⟨mark, 0, 0⟩)

/-- One crank. -/
@[inline] def adapterCrank (base : Side) (basePyth hasQuote : Bool) (quote : Side) (quotePyth : Bool)
    (a : Average) (lim : CrankLimits) (m : CrankMarket) (fundBps : UInt64) (now : Now) :
    Query.Scalar Update := do
  let target ← targetPrice base basePyth hasQuote quote quotePyth a lim now
  -- without a price yet: only an empty market, and never a first price below $0.01
  Query.Scalar.require (m.mark != 0 || (m.empty && target >= BPS_DEN)) PErr.invalidParams
  step m target fundBps now.slot

end Percolator.Oracle
