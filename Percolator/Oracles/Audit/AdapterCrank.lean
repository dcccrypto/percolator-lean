import Percolator.Oracle.Impl.AdapterCrankPlan
import Percolator.Oracles.Audit.AdapterRecord

/-!
# Percolator.Oracles.Audit.AdapterCrank

Which price one adapter crank hands to Core, about `adapterCrank`; and what recording does to the
smoothed price, about `average`. In a ratio market base and quote may be from different moments,
each within its own age limit.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterCrank

open LeanSVM.Verify Percolator Percolator.Oracle Percolator.Oracles.Audit.AdapterRecord

/-- **What "young enough" means,** by the feed's own time: seconds for Pyth, at most 30 ahead;
slots for the other formats, never ahead. -/
def Age : Prop :=
  ∀ pyth (now : Now) time maxAge, freshAt pyth now time maxAge = true ↔
    if pyth then time.toNat ≤ now.time.toNat + 30 ∧ now.time.toNat ≤ time.toNat + maxAge.toNat
    else time.toNat ≤ now.slot.toNat ∧ now.slot.toNat - time.toNat ≤ maxAge.toNat

/-- A side's stored price may be used now. -/
structure Good (s : Side) (pyth : Bool) (lim : CrankLimits) (now : Now) : Prop where
  looked : s.lookedAt = now.slot
  live   : s.live = true
  fresh  : freshAt pyth now s.time lim.maxAge = true
  priced : 0 < s.price.toNat ∧ s.price ≤ MAX_PRICE
  narrow : s.conf.toNat ≤ s.price.toNat * lim.maxConf.toNat / 10000

/-- What the base price is, and when there is one. -/
def Base (base : Side) (pyth : Bool) (a : Average) (lim : CrankLimits) (now : Now) (p : UInt64) :
    Prop :=
  if lim.hybrid then
    base.lookedAt = now.slot ∧ p = a.value ∧ a.value ≠ 0 ∧ a.movedAt ≤ now.slot ∧
      now.slot - a.movedAt ≤ lim.horizon
  else Good base pyth lim now ∧ p = if lim.smoothed then a.value else base.price

/-- **Where the price comes from.** An accepted crank took a base price as in `Base`, and in a ratio
market divided it by a quote price that is good now. In every mode the price is above 0 and at
most `MAX_PRICE`. -/
def PriceSource : Prop :=
  ∀ base basePyth hasQuote quote quotePyth a lim m fundBps now u,
    (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u →
    ∃ b target, Base base basePyth a lim now b ∧
      (step m target fundBps now.slot).eval = .ok u ∧
      0 < target.toNat ∧ target ≤ MAX_PRICE ∧
      if hasQuote then Good quote quotePyth lim now ∧
        target.toNat = b.toNat * 1000000 / quote.price.toNat
      else target = b

/-- The most the mark moves in one crank. -/
def allowed (m : CrankMarket) (slot : UInt64) : Nat :=
  m.mark.toNat *
    (if slot = m.lastSlot + 1 ∧ 1 < m.maxMove then m.maxMove.toNat / 2 else m.maxMove.toNat) / 10000

/-- The funding rate per 8 hours the market allows, in millionths. -/
def rateCap (m : CrankMarket) : Nat := m.fundCfg.toNat / 4294967296 % 65536 * 100

/-- How far the mark moves: the distance to the price, but no more than `allowed`. -/
def moved (m : CrankMarket) (target : UInt64) (slot : UInt64) : Nat :=
  min (target.toNat - m.mark.toNat + (m.mark.toNat - target.toNat)) (allowed m slot)

/-- The funding, in Core's index units (10,000 to a unit of price): nothing with the mark at the price. Otherwise the
least of the adapter's rate of the mark, the market's rate over the slots since the last update (counted up to ten
windows of 72,000), and what the move left of `allowed`. It is 0 when the market's funding setting or the adapter's
rate is 0.

Funding is measured at each crank and charged for the whole time since the last one, so it is only as exact as the
cranks are frequent. -/
def funding (m : CrankMarket) (target fundBps slot : UInt64) : Nat :=
  if target = m.mark then 0
  else
    min (min (m.mark.toNat * fundBps.toNat)
        (m.mark.toNat * (rateCap m * min (slot.toNat - m.lastSlot.toNat) 720000 * 10000) / 72000000000))
      ((allowed m slot - moved m target slot) * 10000)

/-- **What the market gets for a price.** An empty market takes it at once, without funding.
Otherwise the mark goes `moved` towards it and `funding` is charged: with the mark above the price
longs pay shorts (sign 0), below it shorts pay longs (sign 1), and without funding the sign is 0. -/
def Steps : Prop :=
  ∀ m target fundBps slot u, (step m target fundBps slot).eval = .ok u →
    if m.empty then u = ⟨target, 0, 0⟩
    else
      u.mark.toNat = (if m.mark ≤ target then m.mark.toNat + moved m target slot
        else m.mark.toNat - moved m target slot) ∧
      u.fund.toNat = funding m target fundBps slot ∧
      u.fundSign = if funding m target fundBps slot = 0 then 0
        else if target < m.mark then 0 else 1

/-- **The first price of a market is exactly the feed's price:** the base price (for a smoothed or
after-hours adapter the average, which starts at the value given at Init), over the quote price in a
ratio market. No move limit, no funding. A price below $0.01 is refused, and so is a market with
open positions and no price. -/
def FirstPrice : Prop :=
  ∀ base basePyth hasQuote quote quotePyth a lim m fundBps now u, m.mark = 0 →
    (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u →
    ∃ b : UInt64, Base base basePyth a lim now b ∧ m.empty = true ∧ BPS_DEN ≤ u.mark ∧ u.fundSign = 0 ∧ u.fund = 0 ∧
      if hasQuote then u.mark.toNat = b.toNat * 1000000 / quote.price.toNat else u.mark = b

/-- **No price before the feed's first publication:** with a smoothed or after-hours adapter there is
none while the average is empty, otherwise none while nothing live has been stored for the feed. -/
def NotBeforeFirstPublication : Prop :=
  ∀ base basePyth hasQuote quote quotePyth a lim m fundBps now u,
    (if lim.hybrid || lim.smoothed then a.value = 0 else base.live = false) →
    (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval ≠ .ok u

/-- The publication's price, at most `dev` basis points (rounded up) from the average `a`. No limit
with `dev = 0` or before the first average. -/
def capped (a p dev : Nat) : Nat :=
  if dev = 0 ∨ a = 0 then p
  else max (a - (a * dev + 9999) / 10000) (min p (a + (a * dev + 9999) / 10000))

/-- The average moved from `a` towards `c` by `alpha` basis points of the gap, rounded up. It takes
`c` itself for the first publication, and with `alpha = 0` (an after-hours market without smoothing:
the carried price is the last publication's, limited by `dev`) or `alpha` at 100% or more. -/
def blended (a c alpha : Nat) : Nat :=
  if a = 0 ∨ alpha = 0 ∨ 10000 ≤ alpha then c
  else if a ≤ c then a + ((c - a) * alpha + 9999) / 10000
  else a - ((a - c) * alpha + 9999) / 10000

/-- **A live price is the newest publication the pinned feed was ever seen to hold.** -/
def LiveIsNewest : Prop :=
  ∀ s pyth lim now, Sound s → Good s pyth lim now → s.id = s.seen

/-- **Only a publication not stored before moves the average.** -/
def AverageOnlyMovesOnce : Prop :=
  ∀ s r a alpha dev slot, moves s r = false → average s r a alpha dev slot = a

/-- **The average after a publication not stored before**, and the slot is noted. -/
def AverageRule : Prop :=
  ∀ s r a alpha dev slot, moves s r = true → a.value ≤ MAX_PRICE → r.price ≤ MAX_PRICE →
    dev ≤ BPS_DEN →
    (average s r a alpha dev slot).value.toNat =
      blended a.value.toNat (capped a.value.toNat r.price.toNat dev.toNat) alpha.toNat ∧
    (average s r a alpha dev slot).movedAt = slot

/-- **The newest publication seen only grows.** -/
def SeenGrows : Prop := ∀ s r slot, s.seen ≤ (record s r slot).seen

/-- **When a price exists (the pure decision, both directions).** With the confidence limit, mark, move limit and
funding rate in range: the crank decides an update exactly when there is a good base price
(`Base`: looked at in this slot and `Good`, or for after-hours a look in this slot and an average moved
within the horizon), in a ratio market also a good quote price, and the result is in 1..MAX_PRICE (at
least $0.01 for a market's first price, which only a market without open positions gets).
So it is refused when the side was not looked at in this slot, is not live, is too old, has too wide a
confidence, or the after-hours horizon is over. With open positions it is also refused when the price is away from the
mark and `allowed` rounds to 0: a crank that cannot move does not keep the old price looking new. -/
def Possible : Prop :=
  ∀ base basePyth hasQuote quote quotePyth a lim m fundBps now,
    lim.maxConf ≤ BPS_DEN → m.mark ≤ MAX_PRICE → m.maxMove.toNat ≤ 10000 → fundBps.toNat ≤ 10000 →
    ((∃ u, (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u) ↔
      ∃ b target : UInt64, Base base basePyth a lim now b ∧ 0 < b.toNat ∧ b ≤ MAX_PRICE ∧
        0 < target.toNat ∧ target ≤ MAX_PRICE ∧ (m.mark = 0 → m.empty = true ∧ BPS_DEN ≤ target) ∧
        (m.empty = true ∨ target = m.mark ∨ 0 < allowed m now.slot) ∧
        if hasQuote then Good quote quotePyth lim now ∧ target.toNat = b.toNat * 1000000 / quote.price.toNat
        else target = b)

structure CrankPromises : Prop where
  age           : Age
  source        : PriceSource
  steps         : Steps
  liveIsNewest  : LiveIsNewest
  averageOnce   : AverageOnlyMovesOnce
  averageRule   : AverageRule
  seenGrows     : SeenGrows
  possible : Possible
  firstPrice    : FirstPrice
  notBefore     : NotBeforeFirstPublication

end Percolator.Oracles.Audit.AdapterCrank
