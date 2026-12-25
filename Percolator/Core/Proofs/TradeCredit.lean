import Percolator.Core.Proofs.CreditSafe
import Percolator.Core.Proofs.TradeFill
import Percolator.Core.Proofs.TradeReduces

/-! # The credit that the program computes after a fill is at least what can be told before it -/
namespace Percolator.Core.Proofs.TradeCredit

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Settle
open Percolator.Core.Impl (TradeBook.book)
open Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeBook (bookBoth_ok)
open Percolator.Core.Proofs.TradeWorks (lossOf)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.CreditSafe

/-- The unpaid gain that a trader has after booking: what was unpaid, with what the price did. -/
def gainOf (k : UInt64) (p : Pool) (x : Trader) : Nat := ((x.unpaid.toNat : Int) + booked k p x).toNat

theorem booked_owed {k : UInt64} {p p' : Pool} {x : Trader} (h : p.owed = p'.owed) : booked k p x = booked k p' x := by
  unfold booked
  rw [h]

/-- What a trader has after `book`: the booked gain, and the cash less the loss, plus what he owes beyond it. -/
theorem book_trader {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (TradeBook.book k p x).eval = .ok (p', x', debt)) :
    x'.unpaid.toNat = gainOf k p x ∧ x'.cash.toNat + lossOf k p x = x.cash.toNat + debt.toNat := by
  simp only [TradeBook.book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, booked_, one, f1, f2, h3, h4, rfl, rfl⟩ := settle_split h1
  have a1 := add_toNat (a := x.unpaid) (b := got) f2
  have m1 := least_toNat lost (x.unpaid + got)
  have s1 := sub_toNat (a := x.unpaid + got) (b := least lost (x.unpaid + got)) (by omega)
  have s2 := sub_toNat (a := lost) (b := least lost (x.unpaid + got)) (by omega)
  have m2 := least_toNat (lost - least lost (x.unpaid + got)) x.cash
  have s3 := sub_toNat (a := x.cash) (b := least (lost - least lost (x.unpaid + got)) x.cash) (by omega)
  have s4 := sub_toNat (a := lost - least lost (x.unpaid + got))
    (b := least (lost - least lost (x.unpaid + got)) x.cash) (by omega)
  unfold gainOf lossOf
  rw [booked_]
  dsimp only
  omega

/-- **The credit after a fill.** The fill's last step computes it from the pool after the fill. Each trader has then, in
    credit and in the money of this position, at least what he had there and had to pay, plus the share of his booked
    gain by the money that the market had BEFORE the fill. -/
theorem fill_credit {t : Impl.TradeStep.Terms} {o : Order} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (h : (fill t o m a b).eval = .ok (m', (a', ta), (b', tb)))
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat)
    (money : m.pool.insurance.toNat + m.pool.cash.toNat + a.lock.toNat + ta.debt.toNat + b.lock.toNat +
      tb.debt.toNat < 2 ^ 64) : ∃ gainA gainB ca cb,
    let kA := pick a.long m.long.k m.short.k
    let kB := pick b.long m.long.k m.short.k
    let after := m.pool.owed.toNat - a.unpaid.toNat - b.unpaid.toNat + gainA + gainB
    let before (gain : Nat) := if t.active then shareNat (fundsNat t.toTerms m.pool) gain after else 0
    gainA = gainOf kA m.pool (asTrader a) ∧
    gainB = gainOf kB { m.pool with owed := UInt64.ofNat (m.pool.owed.toNat - a.unpaid.toNat + gainA) } (asTrader b) ∧
    (credit t.toTerms m'.pool a'.unpaid).eval = .ok ca ∧ (credit t.toTerms m'.pool b'.unpaid).eval = .ok cb ∧
    before gainA + a.lock.toNat + ta.debt.toNat ≤ ta.freed.toNat + a'.lock.toNat + lossOf kA m.pool (asTrader a) +
      ca.toNat ∧
    before gainB + b.lock.toNat + tb.debt.toNat ≤ tb.freed.toNat + b'.lock.toNat + lossOf kB m.pool (asTrader b) +
      cb.toNat := by
  obtain ⟨_, _, x, y, _, _, _, _, _, -, -, -, -, -, -, book, -, -, -, -, -, -, pa, pb, -⟩ :=
    (Proofs.TradeFill.fill_ok h).parts
  obtain ⟨p1, p2, a1, b1, h1, h2, lowA, lowB, upA, upB⟩ := credit_before book owed
  obtain ⟨u1, c1⟩ := book_trader h1
  obtain ⟨u2, c2⟩ := book_trader h2
  have o1 := book_owed h1
  obtain ⟨p3, p4, p5, a3, b3, g1, g2, g3, g4⟩ := bookBoth_ok book
  obtain ⟨rfl, rfl, -⟩ : p3 = p1 ∧ a3 = a1 ∧ True := by
    have := g1.symm.trans h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at this
    exact ⟨this.1, this.2.1, trivial⟩
  obtain ⟨rfl, rfl⟩ : p4 = p2 ∧ b3 = b1 := by
    have := g2.symm.trans h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at this
    exact ⟨this.1, this.2.1⟩
  obtain ⟨ca, hca, va⟩ := credit_after book (by dsimp only; omega) a'.unpaid
  obtain ⟨cb, hcb, vb⟩ := credit_after book (by dsimp only; omega) b'.unpaid
  have ownedA : p3.owed = UInt64.ofNat (m.pool.owed.toNat - a.unpaid.toNat + a3.unpaid.toNat) := by
    have := p3.owed.toNat_lt
    have e : m.pool.owed.toNat - a.unpaid.toNat + a3.unpaid.toNat = p3.owed.toNat := by
      dsimp only [asTrader] at o1
      omega
    rw [e, UInt64.ofNat_toNat]
  refine ⟨a3.unpaid.toNat, b3.unpaid.toNat, ca, cb, u1, ?_, hca, hcb, ?_, ?_⟩
  · rw [u2]
    unfold gainOf
    let q : Pool := { m.pool with
      owed := UInt64.ofNat (m.pool.owed.toNat - a.unpaid.toNat + a3.unpaid.toNat) }
    rw [booked_owed (p' := q) ownedA]
    rfl
  · have free := pa.freed
    have e : a'.unpaid = x.unpaid := pa.unpaid
    have on : t.toTerms.active = t.active := rfl
    rw [e, on] at va
    rw [va]
    dsimp only [asTrader] at lowA c1 ⊢
    split <;> omega
  · have free := pb.freed
    have e : b'.unpaid = y.unpaid := pb.unpaid
    have on : t.toTerms.active = t.active := rfl
    rw [e, on] at vb
    rw [vb]
    rw [Proofs.TradeWorks.loss_any _ _ m.pool _ (asTrader b).cash] at c2
    dsimp only [asTrader] at lowB c2 ⊢
    split <;> omega

/-- **Each credit is at most what its market holds**: a trader's unpaid gain after a fill is part of what the market
    owes, so the share of it is at most the market's money. -/
theorem credit_le {t : Impl.TradeStep.Terms} {o : Order} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (h : (fill t o m a b).eval = .ok (m', (a', ta), (b', tb)))
    (owed : a.unpaid.toNat + b.unpaid.toNat ≤ m.pool.owed.toNat)
    (money : m.pool.insurance.toNat + m.pool.cash.toNat + a.lock.toNat + ta.debt.toNat + b.lock.toNat +
      tb.debt.toNat < 2 ^ 64) {u c : UInt64} (of_ : u = a'.unpaid ∨ u = b'.unpaid)
    (hc : (credit t.toTerms m'.pool u).eval = .ok c) :
    c.toNat ≤ m'.pool.cash.toNat + m'.pool.insurance.toNat := by
  obtain ⟨_, _, x, y, _, _, _, _, _, -, -, -, -, -, -, book, -, -, -, -, -, -, pa, pb, -⟩ :=
    (Proofs.TradeFill.fill_ok h).parts
  have within : u.toNat ≤ m'.pool.owed.toNat := by
    have ea : a'.unpaid = x.unpaid := pa.unpaid
    have eb : b'.unpaid = y.unpaid := pb.unpaid
    obtain ⟨p1, p2, a1, b1, h1, h2, cases_⟩ := bookBoth_credit book
    have o1 := book_owed h1
    have o2 := book_owed h2
    have pre : (asTrader a).unpaid.toNat + (asTrader b).unpaid.toNat ≤ m.pool.owed.toNat := owed
    rcases cases_ with ⟨za, zb, -, -⟩ | ⟨ex, ey, eo, -⟩
    · have z : u = 0 := by
        rcases of_ with rfl | rfl
        · exact ea.trans za
        · exact eb.trans zb
      rw [z]
      exact Nat.zero_le _
    · rw [eo]
      dsimp only [asTrader] at o1 o2 pre
      rcases of_ with rfl | rfl
      · rw [ea, ex]
        omega
      · rw [eb, ey]
        omega
  obtain ⟨c', hc', value⟩ := credit_after book (by dsimp only [asTrader]; omega) u
  have same : c' = c := Except.ok.inj (hc'.symm.trans hc)
  rw [same] at value
  rw [value]
  split
  · have share : shareNat (fundsNat t.toTerms m'.pool) u.toNat m'.pool.owed.toNat ≤
        fundsNat t.toTerms m'.pool := by
      exact Nat.zero_le _
    refine Nat.le_trans share ?_
    unfold fundsNat
    omega
  · exact Nat.zero_le _

end Percolator.Core.Proofs.TradeCredit
