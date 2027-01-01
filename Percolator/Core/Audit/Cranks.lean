import LeanSVM.Verify.PromiseSyntax
import Percolator.Records
import Percolator.Core.Audit.Funding
import Percolator.Core.Audit.Positions
import Percolator.Core.Program

/-!
# A new price, a new portfolio, and the start of the end (Core Ops 4, 5 and 14)

Each operation has one predicate `Allowed`, necessary and sufficient, and then its effect. A refused call changes
nothing: the runtime ensures it.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.NewPortfolio Percolator.Core.Impl.NewPrice Percolator.Core.Impl.StartWindDown

svm_call WindDown accounts Down entry Core.program opcode IxOp.startWindDown records mkt : Rec.Market

svm_call Price accounts Oracle entry Core.program opcode IxOp.updateOracle records mkt : Rec.Market

svm_call NewPfl accounts Init entry Core.program opcode IxOp.initPortfolio records dex : Rec.Dex, pfl : Rec.Portfolio

/-! ### Op 4: the market's price key gives the price. Data: `[4, price : u64]`. The funding is Core's own
(`Audit/Funding.lean`).

Below, the market's numbers are within their limits (`Positions.Limits`), as in every state that the program can reach
(`Sane`).

WARNING: the price key decides the price. In one update it moves the price by at most the budget, and while nobody
holds a position it can set any price.

WARNING: the gains and losses of a side are counted in an index of 64 bits. It starts in the middle, 2^62 above zero,
and one unit of price is 10,000 units of index (`K_SCALE`). An update that would take an index out of its field is
refused; if the price key cannot give any other price, the market goes stale and can only be wound down. Price moves up
and down cancel in the index while no contract and no unit is opened, closed or taken over (`Price.DownAndUpCancel`,
without funding); funding in one direction adds up. At the highest price (1,000,000 dollars) and the highest funding
(10% in eight hours), always in one direction, the room lasts about four years; at 100 dollars, tens of thousands.

On a side that was cut, one unit's share of a step is not a whole number of index. What is left over is kept for the
side (`remLong`, `remShort`) and counts at the next price. It belongs to no position and stays in the pool: once the
market winds down no price comes any more, and it goes with the rest of what the pool holds above what it owes. -/

def Price.new (d : Price) : UInt64 := byteArrayReadU64 d.ix 1
/-- Slots since the last price. -/
def Price.dt (d : Price) : Nat := d.c.slot.toNat - d.mkt.before.lastOracleSlot.toNat
/-- Nobody holds anything. -/
def Price.empty (d : Price) : Prop := let m := d.mkt.before
  m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0
instance (d : Price) : Decidable d.empty := by unfold Price.empty; infer_instance
def Price.diff (d : Price) : Nat :=
  (d.new.toNat - d.mkt.before.markPrice.toNat) + (d.mkt.before.markPrice.toNat - d.new.toNat)
/-- The most that one update may move. In the very next slot it is half. -/
def Price.budget (d : Price) : Nat :=
  let m := d.mkt.before
  let step := if d.dt = 1 ∧ 1 < m.maxMoveBps then m.maxMoveBps.toNat / 2 else m.maxMoveBps.toNat
  m.markPrice.toNat * step / 10000
/-- Owed now, in premium-slots. Above 0 the longs pay. -/
def Price.owed (d : Price) : Int := Funding.owedAt d.mkt.before d.c.slot.toNat
/-- Premium-slots for one index unit, times the mark: 10,000 index units are a price unit, 72,000 slots eight hours. -/
def Price.perUnit : Nat := PREM_FULL.toNat * SLOTS_PER_8H.toNat / K_SCALE.toNat
/-- The funding that this update charges a long of one coin, in index units: all that is owed, but no more than the
    price move leaves of the step. Nobody holds anything: none. -/
def Price.funding (d : Price) : Nat := if d.empty then 0 else
  min (d.owed.natAbs * d.mkt.before.markPrice.toNat / Price.perUnit) ((d.budget - d.diff) * K_SCALE.toNat)
/-- Its premium-slots, rounded up. -/
def Price.charged (d : Price) : Nat := let mark := d.mkt.before.markPrice.toNat
  (d.funding * Price.perUnit + mark - 1) / mark
/-- What is owed afterwards: the rest, at most 80 hours of the largest premium. Nobody holds anything: nothing. -/
def Price.left (d : Price) : Int := if d.empty then 0 else
  d.owed.sign * min (d.owed.natAbs - d.charged) (Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10))
/-- What a long position of one coin wins (negative: loses), in index units: the price change, and the funding. -/
def Price.gain (d : Price) : Int :=
  ((d.new.toNat : Int) - d.mkt.before.markPrice.toNat) * K_SCALE.toNat - d.owed.sign * d.funding
/-- The same without the sign. -/
def Price.step (d : Price) : Nat := d.gain.natAbs
/-- A side of the market after the price, as one number: `raw` times its index plus what is left over, in parts of
`raw`. The side has `oi` contracts on `raw` units and had index `k` and left over `rem`. The number moves by exactly
`oi` steps, up for the side that wins and down for the side that pays. A side that wins gets at most a full step per
unit. A change of the units may have left `rem` at `raw` or more: then it counts as `raw - 1`, so the change takes less
than one unit of index for each unit that the side had. Nobody holds the side: its index moves by the step. -/
def Price.exact (d : Price) (wins : Bool) (oi raw k rem : UInt64) : Int :=
  let units := max 1 raw.toNat
  let contracts := if raw = 0 ∨ (wins ∧ raw < oi) then units else oi.toNat
  (units * k.toNat + min rem.toNat (units - 1) : Nat) + (if wins then 1 else -1) * (contracts * d.step : Nat)
def Price.long (d : Price) : Int := let m := d.mkt.before
  d.exact (decide (0 ≤ d.gain)) m.oiLong m.rawBasisLong m.kLong m.remLong
def Price.short (d : Price) : Int := let m := d.mkt.before
  d.exact (decide (d.gain < 0)) m.oiShort m.rawBasisShort m.kShort m.remShort
/-- The new index is that number divided by the units, rounded down, and what is left over is the rest. -/
def Price.kLong (d : Price) : Int := d.long / (max 1 d.mkt.before.rawBasisLong.toNat : Nat)
def Price.kShort (d : Price) : Int := d.short / (max 1 d.mkt.before.rawBasisShort.toNat : Nat)
def Price.remLong (d : Price) : Int := d.long % (max 1 d.mkt.before.rawBasisLong.toNat : Nat)
def Price.remShort (d : Price) : Int := d.short % (max 1 d.mkt.before.rawBasisShort.toNat : Nat)
def Price.Allowed (d : Price) : Prop :=
  let m := d.mkt.before
  d.metas.length = 2 ∧ d.Distinct ∧ d.ix.size = 9 ∧ d.mkt.writable ∧ d.oracle.signed ∧
  MarketAt d.mkt.old d.pid ∧ m.status = STATUS_ACTIVE ∧ m.oracleAuth = d.oracle.key ∧
  -- one price per slot, never 0
  m.lastOracleSlot < d.c.slot ∧ 0 < d.new ∧ d.new ≤ MAX_PRICE ∧
  -- with positions the price moves at most by the budget
  (d.empty ∨ Fits d.budget ∧ d.diff ≤ d.budget ∧ Fits (d.budget * K_SCALE.toNat)) ∧
  -- the market does not grow past its size limit by the price alone
  (max m.oiLong.toNat m.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
    MAX_MKT_NOTIONAL.toNat ∧
  -- the numbers stay in their fields
  Fits d.step ∧ 0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧ Fits d.kShort.toNat
def Price.Works : Prop := ∀ d : Price, Positions.Limits d.mkt.before → (d.ok ↔ d.Allowed)
/-- The premium stays as it is: only trades write it. -/
def Price.Effect : Prop := ∀ d : Price, Positions.Limits d.mkt.before → d.ok →
  d.mkt.after = { d.mkt.before with
    markPrice := d.new, lastOracleSlot := d.c.slot
    fundingOwed := UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat
    kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat
    remLong := UInt64.ofNat d.remLong.toNat, remShort := UInt64.ofNat d.remShort.toNat } ∧
  d.mkt.OnlyDataChanges ∧ MarketAt d.mkt.new d.pid ∧ d.OnlyChanges [d.mkt.key]

/-- A move and the same move back give both indexes back, if no contract and no unit was opened, closed or taken over in
between. What is left over is then what it was (cut to less than the units, as above). So rounding in the price updates
does not add up, however often the price goes down and up. This is about the index: a position that is settled in
between is rounded on its own, and funding is part of the step: `gain` counts it. That a side never has more contracts
than units holds in every state that Core reaches (`Headline.StaysSane`). -/
def Price.DownAndUpCancel : Prop := ∀ d e : Price,
  Positions.Limits d.mkt.before → Positions.Limits e.mkt.before → d.ok → e.ok → e.gain = -d.gain →
  let m := d.mkt.before
  let n := d.mkt.after
  let a := e.mkt.before
  m.oiLong ≤ m.rawBasisLong → m.oiShort ≤ m.rawBasisShort →
  a.oiLong = n.oiLong ∧ a.oiShort = n.oiShort ∧ a.rawBasisLong = n.rawBasisLong ∧ a.rawBasisShort = n.rawBasisShort ∧
    a.kLong = n.kLong ∧ a.kShort = n.kShort ∧ a.remLong = n.remLong ∧ a.remShort = n.remShort →
  e.mkt.after.kLong = m.kLong ∧ e.mkt.after.kShort = m.kShort ∧
  e.mkt.after.remLong.toNat = min m.remLong.toNat (max 1 m.rawBasisLong.toNat - 1) ∧
  e.mkt.after.remShort.toNat = min m.remShort.toNat (max 1 m.rawBasisShort.toNat - 1)

/-- Signed premium-slots that an update charged. -/
def Price.took (d : Price) : Int := if d.empty then 0 else d.owed.sign * d.charged
/-- **Who sends price updates, and how often, does not change what is owed.** One update `f`, or first `d`, which leaves
the price, and then `e`: what is charged and what stays owed add up to the same. This holds however far the
price moves in the last one: what does not fit beside a move stays owed. No trade in between, and the wait is at most
80 hours, in time and in what is owed. -/
def Price.UpdatesAddUp : Prop := ∀ d e f : Price,
  Positions.Limits d.mkt.before → d.ok → e.ok → f.ok → ¬ d.empty →
  f.mkt.before = d.mkt.before → d.new = d.mkt.before.markPrice → e.mkt.before = d.mkt.after →
  e.c.slot = f.c.slot → e.new = f.new →
  f.c.slot.toNat ≤ d.mkt.before.lastOracleSlot.toNat + SLOTS_PER_8H.toNat * 10 →
  d.owed.natAbs ≤ Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10) →
  f.owed.natAbs ≤ Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10) →
  d.took + e.took + e.left = f.took + f.left

/-- A first price, and a move with positions and funding. -/
def Price.Examples : Prop := (∃ d : Price, d.ok ∧ d.mkt.before.markPrice = 0) ∧
  (∃ d : Price, d.ok ∧ ¬ d.empty ∧ d.funding ≠ 0) ∧
  -- a move and the same move back on a side that was cut, where something is left over
  ∃ d e : Price, d.ok ∧ e.ok ∧ e.gain = -d.gain ∧ e.mkt.before = d.mkt.after ∧
    d.mkt.before.oiLong < d.mkt.before.rawBasisLong ∧ d.mkt.after.remLong ≠ d.mkt.before.remLong

/-! ### Op 5: a trader makes an empty portfolio. Accounts: dex, portfolio (writable, signs), owner (signs).

The portfolio account is made before, in the same transaction: the System program gives it the size of a portfolio and
this program as owner. It signs, so nobody else can use the account that you prepared. -/

def NewPfl.Allowed (d : NewPfl) : Prop :=
  d.metas.length = 3 ∧ d.Distinct ∧ d.ix.size = 1 ∧ d.pfl.writable ∧ d.pfl.signed ∧ d.owner.signed ∧
  IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
  -- this program's account, of the right size, never used
  d.pfl.old.lamports ≠ 0 ∧ d.pfl.old.owner = d.pid ∧ d.pfl.old.data.size = Rec.Portfolio.accountSize.toNat ∧
  byteArrayReadU32 d.pfl.old.data 0 = 0 ∧
  -- in a closed dex the dex's own key signs, too
  (d.dex.before.closed = 0 ∨ d.dex.signed)
def NewPfl.Works : Prop := ∀ d : NewPfl, d.ok ↔ d.Allowed
/-- Exactly an empty portfolio of this dex and this owner: no money, no matcher, no position, whatever the account held
before. Header and places are the whole account. -/
def NewPfl.Effect : Prop := ∀ d : NewPfl, d.ok →
  d.pfl.after = { Rec.Portfolio.readBytes ByteArray.empty with dex := d.dex.key, owner := d.owner.key } ∧
  (∀ j < MAX_LEGS.toNat, positionIn d.pfl.new.data j = noPosition) ∧
  PortfolioAt d.pfl.new d.pid ∧
  d.pfl.OnlyDataChanges ∧ d.OnlyChanges [d.pfl.key]

def NewPfl.Example : Prop := ∃ d : NewPfl, d.ok

/-! ### Op 14: anybody starts to wind down a market whose price is too old. Data: `[14]`. -/

def WindDown.Allowed (d : WindDown) : Prop :=
  let m := d.mkt.before
  d.metas.length = 1 ∧ d.ix.size = 1 ∧ d.mkt.writable ∧ MarketAt d.mkt.old d.pid ∧ m.status = STATUS_ACTIVE ∧
  -- older than the market allows; a market that never got a price counts from its creation
  m.lastOracleSlot.toNat + m.maxStaleness.toNat < d.c.slot.toNat
def WindDown.Works : Prop := ∀ d : WindDown, d.ok ↔ d.Allowed
def WindDown.Effect : Prop := ∀ d : WindDown, d.ok →
  d.mkt.after = { d.mkt.before with status := STATUS_WINDDOWN, windDownSlot := d.c.slot } ∧
  d.mkt.OnlyDataChanges ∧ MarketAt d.mkt.new d.pid ∧ d.OnlyChanges [d.mkt.key]

def WindDown.Example : Prop := ∃ d : WindDown, d.ok

end Percolator.Core.Audit.Cranks
