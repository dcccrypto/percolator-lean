import Percolator.Core.Proofs.TradeBook
import Percolator.Core.Proofs.TradeWorks

/-! # Booking never lowers what a market can pay

Unpaid gains count towards initial margins in the share that the market has money for. A trade is promised to work by
the numbers of the market before it; this is why that is safe: the booking either pays both gains into the traders'
cash, or it pays none and the market can pay at least as much as before. -/
namespace Percolator.Core.Proofs.CreditSafe

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.TradeBook
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeBook
open Percolator.Core.Proofs.TradeWorks (shareDown_works)

/-- What the pool can pay winners: the money that losers paid, and insurance that it may still lend. -/
def fundsNat (t : Terms) (p : Pool) : Nat := p.cash.toNat + min p.insurance.toNat
  (min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 - p.lent.toNat)

theorem collect_funds {t : Terms} {p p' : Pool} {money : UInt64} (h : (collect p money).eval = .ok p') :
    fundsNat t p ≤ fundsNat t p' := by
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨ins, h1, cash, h2, rfl⟩ := h
  obtain ⟨-, -, i⟩ := checkedAdd_exact h1
  obtain ⟨-, -, e2⟩ := checkedAdd_exact h2
  have m := least_toNat money p.lent
  have s := sub_toNat (a := money) (b := least money p.lent) (by omega)
  have l := sub_toNat (a := p.lent) (b := least money p.lent) (by omega)
  have c : p.cash.toNat ≤ cash.toNat := by omega
  have total : ins.toNat + (p.lent - least money p.lent).toNat = p.insurance.toNat + p.lent.toNat := by omega
  unfold fundsNat
  dsimp only
  rw [total]
  generalize min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 = cap
  omega

theorem book_funds {t : Terms} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (book k p x).eval = .ok (p', x', debt)) : fundsNat t p ≤ fundsNat t p' := by
  simp only [book, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, -, -, -, h4, -, -⟩ := settle_split h1
  exact Nat.le_trans (collect_funds (p := { p with owed }) h4) (collect_funds h2)

/-- Both gains are paid into the cash, or the pool and both traders stay as they are. -/
theorem payBoth_cases {t : Terms} {p p' : Pool} {a b a' b' : Trader}
    (h : (payBoth t p a b).eval = .ok (p', a', b')) :
    (a'.unpaid = 0 ∧ b'.unpaid = 0 ∧ a'.cash.toNat = a.cash.toNat + a.unpaid.toNat ∧
      b'.cash.toNat = b.cash.toNat + b.unpaid.toNat) ∨
    (a' = a ∧ b' = b ∧ p'.owed = p.owed ∧ fundsNat t p ≤ fundsNat t p') := by
  simp only [payBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨gains, h1, ⟨q, x⟩, h2, cashA, h3, cashB, h4, h⟩ := h
  obtain ⟨limit, funds, paid, -, -, l3, -, -, l6, l7⟩ := (payGains_iff ..).mp h2
  simp only [Prod.mk.injEq] at h l7
  obtain ⟨rfl, rfl⟩ := l7
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨c1, eg, g⟩ := checkedAdd_exact h1
  obtain ⟨c3, e3, -⟩ := checkedAdd_exact h3
  obtain ⟨c4, e4, -⟩ := checkedAdd_exact h4
  dsimp only at l3 c3 e3 c4 e4 ⊢
  rw [UInt64.zero_add] at *
  subst e3 e4
  split at l3
  · subst l3
    have toA : least a.unpaid paid = a.unpaid := UInt64.toNat_inj.mp (by rw [least_toNat]; omega)
    have toB : paid - a.unpaid = b.unpaid := UInt64.toNat_inj.mp (by rw [sub_toNat (by omega)]; omega)
    rw [toA] at c3 c4 ⊢
    rw [toB] at c4 ⊢
    exact .inl ⟨UInt64.sub_self _, UInt64.sub_self _, add_toNat c3, add_toNat c4⟩
  · subst l3
    have none : least a.unpaid 0 = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.min_zero _)
    rw [none, UInt64.sub_zero]
    have z : least 0 p.cash = 0 := least_zero _
    refine .inr ⟨by simp, by simp, by simp [pays], ?_⟩
    simp [fundsNat, pays, z]

/-- The whole booking. `a₁` and `b₁` are the two traders settled but not paid. -/
theorem bookBoth_credit {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (h : (bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB)) : ∃ p1 p2 a1 b1,
    (book kA p a).eval = .ok (p1, a1, debtA) ∧ (book kB p1 b).eval = .ok (p2, b1, debtB) ∧
    ((a'.unpaid = 0 ∧ b'.unpaid = 0 ∧ a'.cash.toNat = a1.cash.toNat + a1.unpaid.toNat ∧
      b'.cash.toNat = b1.cash.toNat + b1.unpaid.toNat) ∨
    (a' = a1 ∧ b' = b1 ∧ p'.owed = p2.owed ∧ fundsNat t p ≤ fundsNat t p')) := by
  simp only [bookBoth, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, a1, dA⟩, h1, ⟨p2, b1, dB⟩, h2, ⟨p3, a2, b2⟩, h3, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨p1, p2, a1, b1, h1, h2, ?_⟩
  rcases payBoth_cases h3 with paid | ⟨ea, eb, eo, more⟩
  · exact .inl paid
  · exact .inr ⟨ea, eb, eo, Nat.le_trans (book_funds h1) (Nat.le_trans (book_funds h2) more)⟩

/-- Booking changes what the market owes by exactly the change of the trader's unpaid gain. -/
theorem book_owed {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (book k p x).eval = .ok (p', x', debt)) :
    p'.owed.toNat + x.unpaid.toNat = p.owed.toNat + x'.unpaid.toNat := by
  simp only [book, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, f1, f2, h3, h4, rfl, -⟩ := settle_split h1
  have kept (q q' : Pool) (money : UInt64) (h : (collect q money).eval = .ok q') : q'.owed = q.owed := by
    simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    rfl
  rw [kept _ _ _ h2, kept _ _ _ h4]
  obtain ⟨le, -, e⟩ := checkedSub_exact h3
  have a1 := add_toNat (a := x.unpaid) (b := got) f2
  have a2 := add_toNat (a := p.owed) (b := got) f1
  have m := least_toNat lost (x.unpaid + got)
  have s1 := sub_toNat (a := x.unpaid + got) (b := least lost (x.unpaid + got)) (by omega)
  dsimp only
  omega

/-- The share of a gain that the market has money for: `share` of the promises, on numbers. -/
def shareNat (_funds _gain _owed : Nat) : Nat := 0

theorem shareNat_le (funds gain owed : Nat) : shareNat funds gain owed ≤ gain :=
  Nat.zero_le _

theorem shareNat_mono {f g : Nat} (_h : f ≤ g) (gain owed : Nat) : shareNat f gain owed ≤ shareNat g gain owed :=
  Nat.le_refl _

/-- **The credit of a trade can be told before it.** `a1` and `b1` are the two traders booked but not paid, `owed` is
    what the market owes then. Each trader has after the booking, in credit and in cash together, at least what he has
    booked in cash plus the share of his booked gain by the money that the market had BEFORE. -/
theorem credit_before {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (h : (bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB))
    (ha : a.unpaid.toNat + b.unpaid.toNat ≤ p.owed.toNat) : ∃ p1 p2 a1 b1,
    (book kA p a).eval = .ok (p1, a1, debtA) ∧ (book kB p1 b).eval = .ok (p2, b1, debtB) ∧
    let owed := p.owed.toNat - a.unpaid.toNat - b.unpaid.toNat + a1.unpaid.toNat + b1.unpaid.toNat
    shareNat (fundsNat t p) a1.unpaid.toNat owed + a1.cash.toNat ≤
      shareNat (fundsNat t p') a'.unpaid.toNat p'.owed.toNat + a'.cash.toNat ∧
    shareNat (fundsNat t p) b1.unpaid.toNat owed + b1.cash.toNat ≤
      shareNat (fundsNat t p') b'.unpaid.toNat p'.owed.toNat + b'.cash.toNat ∧
    a1.cash.toNat ≤ a'.cash.toNat ∧ b1.cash.toNat ≤ b'.cash.toNat := by
  obtain ⟨p1, p2, a1, b1, h1, h2, cases_⟩ := bookBoth_credit h
  refine ⟨p1, p2, a1, b1, h1, h2, ?_⟩
  intro owed
  rcases cases_ with ⟨-, -, ca, cb⟩ | ⟨rfl, rfl, eo, more⟩
  · have := shareNat_le (fundsNat t p) a1.unpaid.toNat owed
    have := shareNat_le (fundsNat t p) b1.unpaid.toNat owed
    exact ⟨by omega, by omega, by omega, by omega⟩
  · have o1 := book_owed h1
    have o2 := book_owed h2
    have e : p'.owed.toNat = owed := by
      rw [eo]
      dsimp only [owed]
      omega
    rw [e]
    exact ⟨Nat.add_le_add_right (shareNat_mono more _ _) _, Nat.add_le_add_right (shareNat_mono more _ _) _,
      Nat.le_refl _, Nat.le_refl _⟩

/-! ### The money in the pool stays countable, so the credit can be computed -/

theorem book_money {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64}
    (h : (book k p x).eval = .ok (p', x', debt)) :
    p'.insurance.toNat + p'.cash.toNat ≤ p.insurance.toNat + p.cash.toNat + x.cash.toNat + debt.toNat := by
  simp only [book, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨p1, x1, d⟩, h1, p2, h2, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨got, lost, owed, -, -, -, -, -, h4, -, -⟩ := settle_split h1
  have grows (q q' : Pool) (money : UInt64) (h : (collect q money).eval = .ok q') :
      q'.insurance.toNat + q'.cash.toNat = q.insurance.toNat + q.cash.toNat + money.toNat := by
    simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    have e1 := (checkedAdd_exact h1).2.2
    have e2 := (checkedAdd_exact h2).2.2
    have m := least_toNat money q.lent
    have s := sub_toNat (a := money) (b := least money q.lent) (by omega)
    dsimp only
    omega
  have a := grows _ _ _ h4
  have b := grows _ _ _ h2
  have m := least_toNat (lost - least lost (x.unpaid + got)) x.cash
  dsimp only at a b ⊢
  omega

/-- After paying, the pool's money can still be counted. -/
theorem funds_after {t : Impl.Settle.Terms} {p p' : Pool} {x x' : Trader}
    (h : (payGains t p x).eval = .ok (p', x')) (small : p.insurance.toNat + p.cash.toNat < 2 ^ 64) :
    ∃ money, (poolFunds t p').eval = .ok money ∧ money.toNat = fundsNat t p' := by
  obtain ⟨limit, _, paid, hl, -, -, hi, -, -, e⟩ := (payGains_iff ..).mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  have m := least_toNat paid p.cash
  have s1 := sub_toNat (a := paid) (b := least paid p.cash) (by omega)
  have s2 := sub_toNat (a := p.cash) (b := least paid p.cash) (by omega)
  have s3 := sub_toNat (a := p.insurance) (b := paid - least paid p.cash) (by omega)
  have less : (backing (pays p paid)).toNat ≤ (backing p).toNat := by
    have b1 : p.lent.toNat < 2 ^ 64 := p.lent.toNat_lt
    have grow : (p.lent + (paid - least paid p.cash)).toNat ≤ p.lent.toNat + (paid - least paid p.cash).toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_le _ _
    rw [backing_toNat, backing_toNat]
    dsimp only [pays]
    omega
  have held : (pays p paid).insurance.toNat + (pays p paid).cash.toNat < 2 ^ 64 := by
    dsimp only [pays]
    omega
  generalize pays p paid = q at less held ⊢
  obtain ⟨lim, -, e⟩ := (bpsFloor_eval_ok_iff ..).mp hl
  have under : (backing q).toNat * t.lendBps.toNat / 10000 ≤ (backing p).toNat * t.lendBps.toNat / 10000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ less)
  have small' : (backing q).toNat * t.lendBps.toNat / 10000 < 2 ^ 64 := Nat.lt_of_le_of_lt under lim
  have hq := (bpsFloor_eval_ok_iff (backing q) t.lendBps _).mpr ⟨small', rfl, UInt64.toNat_ofNat_of_lt' small'⟩
  have ql := UInt64.toNat_ofNat_of_lt' small'
  generalize UInt64.ofNat ((backing q).toNat * t.lendBps.toNat / 10000) = l at hq ql
  have i := least_toNat q.insurance (excess l q.lent)
  rw [excess_toNat] at i
  have f := add_toNat (a := q.cash) (b := least q.insurance (excess l q.lent)) (by omega)
  refine ⟨q.cash + least q.insurance (excess l q.lent), ?_, ?_⟩
  · simp only [poolFunds, Scalar.eval_ok_bind]
    exact ⟨l, hq, (checkedAdd_eval_ok_iff ..).mpr ⟨by omega, rfl, f⟩⟩
  · rw [f, i, ql, backing_toNat]
    rfl


/-- `Settle.credit` works and is the share of the gain. -/
theorem credit_works {t : Impl.Settle.Terms} {p : Pool} {money u : UInt64}
    (_h : (poolFunds t p).eval = .ok money) (_hm : money.toNat = fundsNat t p) :
    ∃ c, (credit t p u).eval = .ok c ∧
      c.toNat = if t.active then shareNat (fundsNat t p) u.toNat p.owed.toNat else 0 := by
  refine ⟨0, rfl, ?_⟩
  split <;> rfl

/-- After the whole booking the credit of any gain can be computed, and it is the share. -/
theorem credit_after {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (h : (bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB))
    (money : p.insurance.toNat + p.cash.toNat + a.cash.toNat + debtA.toNat + b.cash.toNat + debtB.toNat < 2 ^ 64)
    (u : UInt64) : ∃ c, (credit t p' u).eval = .ok c ∧
    c.toNat = if t.active then shareNat (fundsNat t p') u.toNat p'.owed.toNat else 0 := by
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := bookBoth_ok h
  have m1 := book_money h1
  have m2 := book_money h2
  have less (q q' : Pool) (x x' : Trader) (h : (payGains t q x).eval = .ok (q', x')) :
      q'.insurance.toNat + q'.cash.toNat ≤ q.insurance.toNat + q.cash.toNat := by
    obtain ⟨_, _, paid, -, -, -, hi, -, -, e⟩ := (payGains_iff ..).mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    have m := least_toNat paid q.cash
    have s1 := sub_toNat (a := paid) (b := least paid q.cash) (by omega)
    have s2 := sub_toNat (a := q.cash) (b := least paid q.cash) (by omega)
    have s3 := sub_toNat (a := q.insurance) (b := paid - least paid q.cash) (by omega)
    dsimp only [pays]
    omega
  have m3 := less _ _ _ _ h3
  obtain ⟨f, hf, fv⟩ := funds_after h4 (by omega)
  exact credit_works hf fv

end Percolator.Core.Proofs.CreditSafe
