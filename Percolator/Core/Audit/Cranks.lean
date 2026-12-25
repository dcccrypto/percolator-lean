import LeanSVM.Verify.PromiseSyntax
import Percolator.Records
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

def Fits (n : Nat) : Prop := n < 2 ^ 64
def MarketAt (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid Rec.Market.size Rec.Market.marker

svm_call NewPfl accounts Init entry Core.program opcode IxOp.initPortfolio records dex : Rec.Dex, pfl : Rec.Portfolio

/-! ### Op 4: the market's price key gives the price. Data: `[4, price : u64, side : u8, funding : u64]`.

WARNING: the price key decides the price. In one update it moves the price by at most the budget, and while nobody
holds a position it can set any price.

WARNING: the gains and losses of a side are counted in an index of 64 bits. It starts in the middle, 2^62 above zero,
and one unit of price is 10,000 units of index (`K_SCALE`). An update that would take an index out of its field is
refused; if the price key cannot give any other price, the market goes stale and can only be wound down. Price moves up
and down cancel; funding in one direction adds up. At the highest price (1,000,000 dollars) and the highest funding
(10% in eight hours), always in one direction, the room lasts about four years; at 100 dollars, tens of thousands. -/

def Price.new (d : Price) : UInt64 := byteArrayReadU64 d.ix 1
/-- 0: the longs pay the funding. 1: the shorts pay it. -/
def Price.side (d : Price) : UInt8 := byteArrayRead d.ix 9
/-- Funding per coin (`POS_SCALE` contracts), in index units: 10,000 of them (`K_SCALE`) are one unit of price. -/
def Price.funding (d : Price) : Nat := (byteArrayReadU64 d.ix 10).toNat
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
/-- The most funding for the time that passed (at most ten times eight hours), at the market's rate, in index units. -/
def Price.fundingCap (d : Price) : Nat :=
  let rate := ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat
  d.mkt.before.markPrice.toNat * (rate * 100 * min d.dt (SLOTS_PER_8H.toNat * 10) * K_SCALE.toNat) /
    (POS_SCALE.toNat * SLOTS_PER_8H.toNat)

/-- What a long position of one coin wins (negative: loses), in index units: the price change, and the funding. -/
def Price.gain (d : Price) : Int :=
  ((d.new.toNat : Int) - d.mkt.before.markPrice.toNat) * K_SCALE.toNat + (if d.side = 0 then -(d.funding : Int) else d.funding)
/-- The same without the sign. -/
def Price.step (d : Price) : Nat := d.gain.natAbs
/-- The winning side, `oi` contracts on `raw` units: rounded down, and never more than one full step per unit. -/
def Price.up (d : Price) (oi raw : UInt64) : Nat :=
  if raw = 0 ∨ raw ≤ oi then d.step else oi.toNat * d.step / raw.toNat
/-- The paying side: rounded up. -/
def Price.down (d : Price) (oi raw : UInt64) : Nat :=
  if raw = 0 then d.step else (oi.toNat * d.step + raw.toNat - 1) / raw.toNat
def Price.kLong (d : Price) : Int := let m := d.mkt.before
  if 0 ≤ d.gain then m.kLong.toNat + d.up m.oiLong m.rawBasisLong else m.kLong.toNat - d.down m.oiLong m.rawBasisLong
def Price.kShort (d : Price) : Int := let m := d.mkt.before
  if 0 ≤ d.gain then m.kShort.toNat - d.down m.oiShort m.rawBasisShort
  else m.kShort.toNat + d.up m.oiShort m.rawBasisShort
/-- The remembered premium goes back to neutral, in a straight line. -/
def Price.premium (d : Price) : UInt64 :=
  let m := d.mkt.before
  let slots := (m.fundingCfg >>> 48) &&& 0xFFFF
  let dt := UInt64.ofNat d.dt
  if d.empty then PREM_ZERO
  else if slots = 0 then m.premiumEwma
  else if slots ≤ dt ∨ m.premiumEwma = 0 then PREM_ZERO
  else if PREM_ZERO ≤ m.premiumEwma then PREM_ZERO + (m.premiumEwma - PREM_ZERO) * (slots - dt) / slots
  else PREM_ZERO - (PREM_ZERO - m.premiumEwma) * (slots - dt) / slots

def Price.Allowed (d : Price) : Prop :=
  let m := d.mkt.before
  d.metas.length = 2 ∧ d.Distinct ∧ d.ix.size = 18 ∧ d.mkt.writable ∧ d.oracle.signed ∧
  MarketAt d.mkt.old d.pid ∧ m.status = STATUS_ACTIVE ∧ m.oracleAuth = d.oracle.key ∧
  -- one price per slot, never 0
  m.lastOracleSlot < d.c.slot ∧ 0 < d.new ∧ d.new ≤ MAX_PRICE ∧
  -- with positions the price moves at most by the budget, and the funding takes from what is left of it
  (if d.empty then d.side = 0 ∧ d.funding = 0
   else Fits d.budget ∧ d.diff ≤ d.budget ∧
     (if m.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
      else d.side.toNat ≤ 1 ∧ Fits (d.budget * K_SCALE.toNat) ∧ Fits d.fundingCap ∧
        d.funding ≤ min d.fundingCap ((d.budget - d.diff) * K_SCALE.toNat))) ∧
  -- the market does not grow past its size limit by the price alone
  (max m.oiLong.toNat m.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
    MAX_MKT_NOTIONAL.toNat ∧
  -- the numbers stay in their fields
  Fits d.step ∧ 0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧ Fits d.kShort.toNat
def Price.Works : Prop := ∀ d : Price, d.ok ↔ d.Allowed
def Price.Effect : Prop := ∀ d : Price, d.ok →
  d.mkt.after = { d.mkt.before with
    markPrice := d.new, lastOracleSlot := d.c.slot, premiumEwma := d.premium
    kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat } ∧
  d.mkt.OnlyDataChanges ∧ MarketAt d.mkt.new d.pid ∧ d.OnlyChanges [d.mkt.key]

def Price.KeepsSane : Prop := ∀ d : Price, d.ok → ∀ dex, Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
/-- A first price, and a move with positions and funding. -/
def Price.Examples : Prop := (∃ d : Price, d.ok ∧ d.mkt.before.markPrice = 0) ∧
  ∃ d : Price, d.ok ∧ ¬ d.empty ∧ d.funding ≠ 0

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
  (d.dex.before.reserved = 0 ∨ d.dex.signed)
def NewPfl.Works : Prop := ∀ d : NewPfl, d.ok ↔ d.Allowed
/-- Exactly an empty portfolio of this dex and this owner: no money, no matcher, no position, whatever the account held
before. Header and places are the whole account. -/
def NewPfl.Effect : Prop := ∀ d : NewPfl, d.ok →
  d.pfl.after = { Rec.Portfolio.readBytes ByteArray.empty with dex := d.dex.key, owner := d.owner.key } ∧
  (∀ j < MAX_LEGS.toNat, positionIn d.pfl.new.data j = noPosition) ∧
  IsRecord d.pfl.new d.pid Rec.Portfolio.accountSize Rec.Portfolio.marker ∧
  d.pfl.OnlyDataChanges ∧ d.OnlyChanges [d.pfl.key]

def NewPfl.KeepsSane : Prop := ∀ d : NewPfl, d.ok → ∀ dex,
  Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
def NewPfl.Example : Prop := ∃ d : NewPfl, d.ok

/-! ### Op 14: anybody starts to wind down a market whose price is too old. Data: `[14]`. -/

def WindDown.Allowed (d : WindDown) : Prop :=
  let m := d.mkt.before
  d.metas.length = 1 ∧ d.ix.size = 1 ∧ d.mkt.writable ∧ MarketAt d.mkt.old d.pid ∧ m.status = STATUS_ACTIVE ∧
  -- older than the market allows; a market that never got a price counts from its creation
  m.lastOracleSlot.toNat + m.maxStaleness.toNat < d.c.slot.toNat
def WindDown.Works : Prop := ∀ d : WindDown, d.ok ↔ d.Allowed
def WindDown.Effect : Prop := ∀ d : WindDown, d.ok →
  d.mkt.after = { d.mkt.before with status := STATUS_WINDDOWN } ∧
  d.mkt.OnlyDataChanges ∧ MarketAt d.mkt.new d.pid ∧ d.OnlyChanges [d.mkt.key]

def WindDown.KeepsSane : Prop := ∀ d : WindDown, d.ok → ∀ dex,
  Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
def WindDown.Example : Prop := ∃ d : WindDown, d.ok

end Percolator.Core.Audit.Cranks
