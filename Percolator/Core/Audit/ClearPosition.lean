import LeanSVM.Verify.PromiseSyntax
import Percolator.Core.Audit.Positions
import Percolator.Core.Program

/-!
# ClearDeadLeg (Op 13)

It closes one position without a counterparty: one that is worth no contract any more, one that is **under the floor**, or
any position in a market that winds down. Anybody may call it for anybody. Accounts: market, portfolio, both writable, and
no others. Data: `[13]`.
-/
namespace Percolator.Core.Audit.ClearPosition
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit.Positions
open Percolator.Core.Impl.ClearPosition

svm_call Call accounts Clear entry Core.program opcode IxOp.clearDeadLeg records mkt : Rec.Market, pfl : Rec.Portfolio

namespace Call
variable (r : Call)
def m : Rec.Market := r.mkt.before
def m' : Rec.Market := r.mkt.after
def h : Rec.Portfolio := r.pfl.before
def h' : Rec.Portfolio := r.pfl.after
def dex : Pubkey := r.h.dex
/-- A call that succeeded, in a sane DEX. -/
def Happened : Prop := r.ok ∧ Sane r.c r.pid r.dex
end Call

/-- **Under the floor**: my free money, the money locked for the position and its own unpaid gain together are less than
    three fifths of the margin that it needs now. Unpaid gains in other markets do not count, booked or not. -/
def UnderFloor (r : Call) (l : Rec.Leg) : Prop :=
  r.h.capital.toNat + l.lockedMm.toNat + l.posPnl.toNat < mm l r.m * 3 / 5

/-- After the closing neither side is cut too far: Op 12 would end the market then, this call is refused. The last
    position of a side can be closed. The other side has no contract left then, and the market takes no new position
    until everybody there is refreshed and cleared. -/
def BothSidesLive (r : Call) (l : Rec.Leg) : Prop :=
  let other := if l.side = SIDE_LONG then r.m.rawBasisShort else r.m.rawBasisLong
  ¬ CutTooFar ((sideContracts l r.m).toNat - contracts l r.m) ((sideUnits l r.m).toNat - l.rawBasis.toNat) other.toNat

/-- 1. Which position can be closed: mine in this market, if it is worth no contract at all, if it is under the floor
    at a young price, or if the market winds down. What the price did must be booked already. Otherwise refresh first,
    in the same transaction. If a loss of mine is more than I can pay, the refresh is refused. Then Op 12 closes the
    broke position, at a young price only, and this call closes only one that is settled already. My other positions
    do not matter.
    WARNING: a stranger may choose the moment at which my position ends. If the market winds down or my position is worth
    no contract, that costs me nothing in this market. If I am under the floor, I am out at the last price, without a
    fee, and do not take part in a recovery. Free money that reaches three fifths of the margin prevents it.
    WARNING: the money locked here becomes free, and free money pays my losses in other markets. While it was locked
    here, it did not.
    WARNING: under the floor it is refused if a side would be cut too far. Then nothing here stops the position from
    running on until the buffer pays. -/
def MayBeClosed (r : Call) (l : Rec.Leg) : Prop :=
  r.ix.size = 1 ∧ MarketOf r.c r.pid r.dex r.mkt.key ∧
  l ∈ positions r.c r.pfl.key ∧ l.market = r.mkt.key ∧ l.side ≠ SIDE_FLAT ∧ l.entryK = index r.m l.side ∧
  (r.m.status = STATUS_WINDDOWN ∨ (r.m.status = STATUS_ACTIVE ∧
    (contracts l r.m = 0 ∨ (UnderFloor r l ∧ Young r.c r.m ∧ BothSidesLive r l))))

/-- 2. What I have afterwards: the money locked for the position is free. A gain that was not paid yet stays booked for
    me. Without one, nothing is left of the position, and its place is free. My other positions stay as they are.
    The freed money does not go into my other locks by itself. If one of them is not full, I need a refresh before I can
    withdraw or trade. -/
def MyMoneyIsFree (r : Call) (l : Rec.Leg) : Prop :=
  r.h'.capital.toNat = r.h.capital.toNat + l.lockedMm.toNat ∧ OnlySums r.h r.h' ∧
  let flat := { l with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 }
  ∀ x, x ∈ positions r.after r.pfl.key ↔
    (x ∈ positions r.c r.pfl.key ∧ x.marketId ≠ l.marketId) ∨ (x = flat ∧ 0 < l.posPnl)

/-- 3. What the others in the market notice: my side has fewer units, by mine, and fewer contracts, by those that I held.
    In an active market the other side keeps its units and gives up as many contracts. In a market that winds down it
    keeps those too. All money, the buffer, the price, the rules and the status stay: nobody pays for the closing, and
    it never ends a market. -/
def OthersKeepTheirs (r : Call) (l : Rec.Leg) : Prop :=
  let m := r.m
  let m' := r.m'
  let long := l.side = SIDE_LONG
  let gone := contracts l m
  let given := if m.status = STATUS_WINDDOWN then 0 else gone
  m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                rawBasisShort := m'.rawBasisShort, activeLegs := m'.activeLegs } ∧
  m'.activeLegs.toNat + 1 = m.activeLegs.toNat ∧
  (if long then m'.oiLong.toNat + gone = m.oiLong.toNat ∧
      m'.rawBasisLong.toNat + l.rawBasis.toNat = m.rawBasisLong.toNat ∧
      m'.oiShort.toNat + given = m.oiShort.toNat ∧ m'.rawBasisShort = m.rawBasisShort
    else m'.oiShort.toNat + gone = m.oiShort.toNat ∧ m'.rawBasisShort.toNat + l.rawBasis.toNat = m.rawBasisShort.toNat ∧
      m'.oiLong.toNat + given = m.oiLong.toNat ∧ m'.rawBasisLong = m.rawBasisLong)

/-- **What a call that succeeded did**: sentences 1 to 3 about one position. 4. The money that the DEX owes stays in its
    vault. The two accounts are still a market and a portfolio of this DEX, only their data changes, no other account
    changes, and what these sentences assume is true again. -/
def ClosesOnePosition : Prop := ∀ r : Call, r.Happened →
  (∃ l, MayBeClosed r l ∧ MyMoneyIsFree r l ∧ OthersKeepTheirs r l) ∧
  (∀ dex vault, vault ∉ [r.mkt.key, r.pfl.key] → MoneyBooked r.pid dex vault [r.mkt.key, r.pfl.key] r.c r.after) ∧
  MarketOf r.after r.pid r.dex r.mkt.key ∧ PortfolioOf r.after r.pid r.dex r.pfl.key ∧
  r.mkt.OnlyDataChanges ∧ r.pfl.OnlyDataChanges ∧ r.OnlyChanges [r.mkt.key, r.pfl.key] ∧ Sane r.after r.pid r.dex

/-- 5. Refused is every call with fewer or more than two accounts, with a market that is neither active nor winding
    down, or where the accounts are not a market and a portfolio of this program. -/
def OnlyIf : Prop := (∀ r : Call, r.ok → r.Distinct ∧ r.mkt.writable ∧ r.pfl.writable ∧
  IsRecord r.mkt.old r.pid Rec.Market.size Rec.Market.marker ∧
  IsRecord r.pfl.old r.pid Rec.Portfolio.accountSize Rec.Portfolio.marker ∧
  (r.m.status = STATUS_ACTIVE ∨ r.m.status = STATUS_WINDDOWN)) ∧ Call.ExactlyThisManyAccounts

/-- 6. It works for every position that sentence 1 allows, for anybody, whoever signs or does not. So nobody can keep a
    market from being resolved by staying in it. It needs that the DEX's vault holds the money that the DEX owes, which
    every instruction keeps true. -/
def ItWorks : Prop := ∀ (r : Call) (l : Rec.Leg) (vault : Pubkey),
  r.metas.length = 2 → r.mkt.writable → r.pfl.writable →
  Sane r.c r.pid r.dex → VaultCovers r.c r.pid r.dex vault → PortfolioOf r.c r.pid r.dex r.pfl.key →
  MayBeClosed r l → r.ok

/-- 7. Examples that must exist: a dead position in an active market; one under the floor; the winding-down market with a
    gain that stays,
    and without one. -/
def Examples : Prop :=
  (∃ r : Call, r.Happened ∧ r.sg = [] ∧ r.m.status = STATUS_ACTIVE ∧ r.m'.oiLong = r.m.oiLong) ∧
  (∃ r : Call, r.Happened ∧ r.sg = [] ∧ r.m.status = STATUS_ACTIVE ∧ r.m'.oiLong < r.m.oiLong) ∧
  (∃ r : Call, r.Happened ∧ r.sg = [] ∧ r.m.status = STATUS_WINDDOWN ∧ positions r.after r.pfl.key ≠ []) ∧
  (∃ r : Call, r.Happened ∧ r.sg = [] ∧ r.m.status = STATUS_WINDDOWN ∧ positions r.after r.pfl.key = [])

end Percolator.Core.Audit.ClearPosition
