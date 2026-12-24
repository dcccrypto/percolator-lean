import Percolator.Core.Proofs.TakeoverExampleCreditRun
import Percolator.Core.Proofs.TradePage

/-!
# Takeover example: the taker has an unpaid gain

The loser is long 10 contracts in market A with a lock of 40 where 50 are needed. The taker has 35 of money and an
unpaid gain of 20 in market C, of which the market can pay half. They take everything that is needed. The gain stays
unpaid and counts nothing: the money alone covers the initial margins, and the position that is left has a full lock.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Credit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords


def call_ : TakeoverText.Call := callOf chain asked passed fits

theorem happened : call_.Happened := by
  obtain ⟨o, is, checks⟩ := of_any checked
  exact ⟨(shown fits is (of_decide_eq_true checks)).1, sane⟩

/-! What is read before the call. -/

theorem sizes : call_.hit.qty = call_.hit.needed ∧ call_.hit.needed ≤ call_.hit.asks.toNat ∧
    call_.hit.qty ≠ call_.hit.held := by
  decide +kernel

theorem gain_before : ∃ l ∈ positions chain (key 21), l.market ≠ call_.hit.market ∧ 0 < l.posPnl := by
  decide +kernel

/-- Everything needed is taken. The taker's gain is still unpaid, and the money covers the initial margins without it. -/
theorem example_ : ∃ r : TakeoverText.Call, r.Happened ∧ r.hit.qty = r.hit.needed ∧ r.hit.x'.side ≠ SIDE_FLAT ∧
    r.hit.x'.lockedMm = r.hit.x'.cachedMm ∧ (∃ l ∈ positions r.after r.taker.key, 0 < l.posPnl) ∧
    TradeText.initialMargins r.after r.taker.key ≤ cash r.taker.after := by
  obtain ⟨all, fits_, some_⟩ := sizes
  have left : call_.hit.x'.side ≠ SIDE_FLAT := fun flat =>
    some_ ((Percolator.Core.Proofs.TakeoverCalls.takesWhatIsNeeded call_ happened).2.2.2.mp flat)
  have full := ((Percolator.Core.Proofs.TakeoverCalls.everyPieceHelps call_ happened).resolve_left left).2 fits_
  obtain ⟨-, -, -, -, -, -, others, -⟩ := Percolator.Core.Proofs.TakeoverCalls.onlyThisPositionMoves call_ happened
  obtain ⟨l, mem, other, gain⟩ := gain_before
  have carried := (Percolator.Core.Proofs.TakeoverCalls.takerCanCarryIt call_ happened).2
  rw [Percolator.Core.Proofs.TradePage.credit_zero, Nat.add_zero] at carried
  exact ⟨call_, happened, all, left, full,
    ⟨l, (others call_.taker.key (by simp) l other).mp mem, gain⟩, carried⟩

end Percolator.Core.Proofs.TakeoverExample.Credit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverExample.Credit."
