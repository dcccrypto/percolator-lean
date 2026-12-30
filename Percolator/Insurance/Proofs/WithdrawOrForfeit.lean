import Percolator.Insurance.Proofs.ForfeitPromises
import Percolator.Insurance.Proofs.WithdrawPromises

/-!
# Percolator.Insurance.Proofs.WithdrawOrForfeit

Sentence 7 of `Audit/InsuranceWithdraw.lean`: in a pool without a waiting time for withdrawals nobody is stuck.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.WithdrawOrForfeit

open LeanSVM LeanSVM.Verify
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit

/-- An account that holds data has lamports. -/
theorem lives_of_data {c : Chain} (live : LiveChain c) (k : Pubkey) (some_ : 0 < (c.acctOrEmpty k).data.size) :
    (c.acctOrEmpty k).lamports ≠ 0 := by
  unfold Chain.acctOrEmpty at some_ ⊢
  cases get : c.accts k with
  | none =>
    rw [get] at some_
    exact absurd some_ (Nat.lt_irrefl 0)
  | some a => exact live _ a get

theorem nobody_is_stuck : Withdraw.NobodyIsStuck := by
  intro kind w f same well formed due free all least accepts live
  obtain ⟨c, pid, pool, receipt, owner, mkt⟩ : w.c = f.c ∧ w.pid = f.pid ∧ w.pool.key = f.pool.key ∧
      w.receipt.key = f.receipt.key ∧ w.owner.key = f.owner.key ∧ w.mkt.key = f.mkt.key := by
    unfold Audit.Withdraw.SameAs at same
    simpa only [Prod.mk.injEq] using same
  obtain ⟨some_, held, total, _, _⟩ := id due
  have poolOld : f.pool.old = w.pool.old := by
    change f.c.acctOrEmpty f.pool.key = w.c.acctOrEmpty w.pool.key
    rw [c, pool]
  have receiptOld : f.receipt.old = w.receipt.old := by
    change f.c.acctOrEmpty f.receipt.key = w.c.acctOrEmpty w.receipt.key
    rw [c, receipt]
  have mktOld : f.mkt.old = w.mkt.old := by
    change f.c.acctOrEmpty f.mkt.key = w.c.acctOrEmpty w.mkt.key
    rw [c, mkt]
  have poolIs : f.pool.before = w.pool.before := congrArg (fun a : ChainAcct => Pool.readBytes a.data) poolOld
  have receiptIs : f.receipt.before = w.receipt.before :=
    congrArg (fun a : ChainAcct => Receipt.readBytes a.data) receiptOld
  have mktIs : f.mkt.before = w.mkt.before :=
    congrArg (fun a : ChainAcct => Percolator.Rec.Market.readBytes a.data) mktOld
  have markets : IsMarketOf f.pool.before f.mkt ↔ IsMarketOf w.pool.before w.mkt := by
    unfold IsMarketOf
    rw [poolIs, mktOld, mktIs]
  have forfeits (worthless : f.worth = 0) : f.ok := by
    refine (ForfeitPromises.only_and_always.2 f).mpr ⟨formed, ?_, ?_, worthless⟩
    · rw [receiptIs, UInt64.lt_iff_toNat_lt]
      exact Nat.lt_of_lt_of_le some_ held
    · rw [receiptIs, poolIs]
      exact UInt64.le_iff_toNat_le.mpr total
  by_cases lives : IsMarketOf w.pool.before w.mkt
  · have funded : w.mkt.old.lamports ≠ 0 :=
      lives_of_data live _ (Nat.lt_of_lt_of_le (by decide : 0 < Percolator.Rec.Market.size.toNat) lives.2.1)
    by_cases pays : 0 < w.payout
    · refine .inl (WithdrawPromises.works_if w ⟨well, ⟨funded, lives⟩, due, ?_, ?_⟩ (accepts pays))
      · rw [least]
        decide
      · rw [least]
        exact pays
    have zero : w.payout = 0 := Nat.eq_zero_of_not_pos pays
    have part_ : w.shares * w.cash / w.total = 0 := by
      unfold Audit.Withdraw.payout at zero
      dsimp only at zero
      rwa [ite_eq_right free] at zero
    by_cases lent : kind = .insurance ∧ w.mkt.before.insFronted ≠ 0
    · exact .inr (.inr ⟨⟨funded, lives⟩, zero, .inl lent⟩)
    by_cases fees : kind = .buffer ∧ w.mkt.before.rewardAccrued ≠ 0
    · exact .inr (.inr ⟨⟨funded, lives⟩, zero, .inr fees⟩)
    refine .inr (.inl (forfeits ?_))
    have money : Forfeit.moneyWithFees w.pool.before w.mkt.before = w.cash := by
      have kinds : w.pool.before.poolKind = kind.byte := well.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have noFees : w.pool.before.poolKind = 0 ∨ w.mkt.before.rewardAccrued = 0 := by
        rw [kinds]
        cases kind with
        | insurance => exact .inl rfl
        | buffer => exact .inr (Classical.not_not.mp fun some_ => fees ⟨rfl, some_⟩)
      rw [ForfeitPromises.money_same _ _ noFees]
      unfold moneyBehind
      rw [kinds]
      cases kind with
      | insurance =>
        have none : w.mkt.before.insFronted = 0 := Classical.not_not.mp fun some_ => lent ⟨rfl, some_⟩
        rw [ite_eq_left (show PoolKind.insurance.byte = 0 from rfl), none]
        exact Nat.min_eq_left (Nat.le_pred_of_lt (UInt64.toNat_lt _))
      | buffer => exact ite_eq_right (by decide)
    unfold Forfeit.worth
    rw [ite_eq_left (markets.mpr lives), receiptIs, poolIs, mktIs, money, ← all]
    exact part_
  · refine .inr (.inl (forfeits ?_))
    unfold Forfeit.worth
    exact ite_eq_right fun yes => lives (markets.mp yes)

end Percolator.Insurance.Proofs.WithdrawOrForfeit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.WithdrawOrForfeit."
