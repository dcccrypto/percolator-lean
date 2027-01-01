import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.PromiseHandler
import Percolator.Reward.Audit.Records
import Percolator.Reward.Proofs.ScalarFacts
import Percolator.Reward.Impl.Market

/-!
# Percolator.Reward.Proofs.Market

What `marketRead`, which `Collect` and `StartEpoch` share, says about the accounts.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.Market

open LeanSVM LeanSVM.Verify
open scoped LeanSVM.Verify.Query
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

variable {n l : Nat} (config market claim : Fin n)

/-- The market is this reward's, stated on the accounts that the handler was given. -/
def Live (x : Query.Inputs (Fin n)) : Prop :=
  (x.acct market).owner = rewPercProg (x.acct config).data ∧
  (x.acct market).data.size = Percolator.Rec.Market.size.toNat ∧
  byteArrayReadU32 (x.acct market).data (0 : UInt64).toNat = MAGIC_MARKET ∧
  byteArrayReadPubkey (x.acct market).data Percolator.Rec.Market.dexOff.toNat = rewDex (x.acct config).data ∧
  byteArrayReadU64 (x.acct market).data Percolator.Rec.Market.marketIdOff.toNat = rewMarketId (x.acct config).data ∧
  byteArrayReadPubkey (x.acct market).data Percolator.Rec.Market.rewardRecipientOff.toNat = x.key claim

instance (x : Query.Inputs (Fin n)) : Decidable (Live config market claim x) := by unfold Live; infer_instance

theorem branch_eval {ι α : Type} {l : Nat} (q : Bool) (yes no : Query ι l α) (x : Query.Inputs ι) :
    (Query.branch q yes no).eval x = if q then yes.eval x else no.eval x := rfl

theorem market_ok {x : Query.Inputs (Fin n)} {v : MarketRead}
    (h : (marketRead (l := l) config market claim).eval x = .ok v)
    (size : (x.acct market).data.size < 2 ^ 64) :
    v.accrued = (if Live config market claim x then byteArrayReadU64 (x.acct market).data
        Percolator.Rec.Market.rewardAccruedOff.toNat else 0) ∧
    (v.over = true ↔ ¬ Live config market claim x ∨
      (byteArrayRead (x.acct market).data Percolator.Rec.Market.statusOff.toNat = STATUS_RESOLVED ∧
        byteArrayReadU64 (x.acct market).data Percolator.Rec.Market.totalPosPnlOff.toNat = 0 ∧
        byteArrayReadU64 (x.acct market).data Percolator.Rec.Market.rewardAccruedOff.toNat = 0)) := by
  unfold marketRead at h
  dsl_unpack marketRead at h
  simp only [branch_eval] at h
  split at h
  · next full =>
    dsl_unpack marketRead at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at full
    have sized := (ofNat_eq_iff size).mp full.2
    have owned : (x.acct market).owner = rewPercProg (x.acct config).data := full.1
    have live : (byteArrayReadU32 (x.acct market).data (0 : UInt64).toNat == MAGIC_MARKET &&
        decide (byteArrayReadPubkey (x.acct market).data Percolator.Rec.Market.dexOff.toNat =
          byteArrayReadPubkey (x.acct config).data Rec.Reward.dexOff.toNat) &&
        byteArrayReadU64 (x.acct market).data Percolator.Rec.Market.marketIdOff.toNat ==
          byteArrayReadU64 (x.acct config).data Rec.Reward.marketIdOff.toNat &&
        decide (byteArrayReadPubkey (x.acct market).data Percolator.Rec.Market.rewardRecipientOff.toNat =
          x.key claim)) = true ↔ Live config market claim x := by
      simp only [Live, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun h => ⟨owned, sized, h.1.1.1, h.1.1.2, h.1.2, h.2⟩,
        fun h => ⟨⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩⟩
    obtain ⟨accrued, first, status, second, gains, third, done⟩ := h
    subst done
    by_cases ours : Live config market claim x
    · rw [ite_eq_left (live.mpr ours)] at first second third
      change Except.ok (byteArrayReadU64 (x.acct market).data Percolator.Rec.Market.rewardAccruedOff.toNat) =
          _ at first
      change Except.ok (byteArrayRead (x.acct market).data Percolator.Rec.Market.statusOff.toNat) = _ at second
      change Except.ok (byteArrayReadU64 (x.acct market).data Percolator.Rec.Market.totalPosPnlOff.toNat) =
          _ at third
      cases first
      cases second
      cases third
      rw [ite_eq_left ours]
      refine ⟨rfl, ?_⟩
      have yes : (byteArrayReadU32 (x.acct market).data (0 : UInt64).toNat == MAGIC_MARKET &&
          decide (byteArrayReadPubkey (x.acct market).data Percolator.Rec.Market.dexOff.toNat =
            byteArrayReadPubkey (x.acct config).data Rec.Reward.dexOff.toNat) &&
          byteArrayReadU64 (x.acct market).data Percolator.Rec.Market.marketIdOff.toNat ==
            byteArrayReadU64 (x.acct config).data Rec.Reward.marketIdOff.toNat &&
          decide (byteArrayReadPubkey (x.acct market).data Percolator.Rec.Market.rewardRecipientOff.toNat =
            x.key claim)) = true := live.mpr ours
      simp only [yes, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, ours, not_true_eq_false, false_or,
        and_assoc]
    · have no := mt live.mp ours
      rw [ite_eq_right no] at first second third
      change Except.ok 0 = _ at first
      change Except.ok 0 = _ at second
      change Except.ok 0 = _ at third
      cases first
      cases second
      cases third
      refine ⟨(ite_eq_right ours).symm, fun _ => Or.inl ours, fun _ => ?_⟩
      rw [Bool.not_eq_true] at no
      simp only [no, Bool.not_false, Bool.true_or]
  · next short =>
    have dead : ¬ Live config market claim x := by
      intro live
      apply short
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨live.1, (ofNat_eq_iff size).mpr live.2.1⟩
    dsl_unpack marketRead at h
    obtain ⟨accrued, first, status, second, gains, third, done⟩ := h
    subst done
    change Except.ok 0 = _ at first
    change Except.ok 0 = _ at second
    change Except.ok 0 = _ at third
    cases first
    cases second
    cases third
    exact ⟨(ite_eq_right dead).symm, fun _ => Or.inl dead, fun _ => rfl⟩

theorem branch_ok {ι α : Type} {l : Nat} {q : Bool} {yes no : Query ι l α} {x : Query.Inputs ι}
    (first : ∃ a, yes.eval x = .ok a) (second : ∃ a, no.eval x = .ok a) :
    ∃ a, (Query.branch q yes no).eval x = .ok a := by
  rw [branch_eval]
  cases q
  · exact second
  · exact first

theorem bind_ok {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Query.Inputs ι}
    (first : ∃ a, q.eval x = .ok a) (rest : ∀ a, ∃ b, (f a).eval x = .ok b) : ∃ b, (q >>= f).eval x = .ok b := by
  obtain ⟨a, ha⟩ := first
  obtain ⟨b, hb⟩ := rest a
  exact ⟨b, Query.query_bind.mpr ⟨a, ha, hb⟩⟩

theorem market_exists (x : Query.Inputs (Fin n)) : ∃ m, (marketRead (l := l) config market claim).eval x = .ok m := by
  unfold marketRead
  refine bind_ok ⟨_, rfl⟩ fun ours => bind_ok ⟨_, rfl⟩ fun size => bind_ok (branch_ok ?_ ?_) fun live =>
    bind_ok (branch_ok ?_ ?_) fun accrued => bind_ok (branch_ok ?_ ?_) fun status =>
    bind_ok (branch_ok ?_ ?_) fun gains => ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

/-- What the read returns when the accounts are known. -/
theorem market_value {x : Query.Inputs (Fin n)} (size : (x.acct market).data.size < 2 ^ 64) {claim_ : UInt64}
    {over : Prop} [Decidable over]
    (accrued : claim_ = if Live config market claim x then byteArrayReadU64 (x.acct market).data
      Percolator.Rec.Market.rewardAccruedOff.toNat else 0)
    (ended : over ↔ ¬ Live config market claim x ∨
      (byteArrayRead (x.acct market).data Percolator.Rec.Market.statusOff.toNat = STATUS_RESOLVED ∧
        byteArrayReadU64 (x.acct market).data Percolator.Rec.Market.totalPosPnlOff.toNat = 0 ∧
        byteArrayReadU64 (x.acct market).data Percolator.Rec.Market.rewardAccruedOff.toNat = 0)) :
    (marketRead (l := l) config market claim).eval x = .ok { accrued := claim_, over := decide over } := by
  obtain ⟨m, hm⟩ := market_exists (l := l) config market claim x
  obtain ⟨first, second⟩ := market_ok config market claim hm size
  rw [hm]
  obtain ⟨a, o⟩ := m
  have one : a = claim_ := (show a = _ from first).trans accrued.symm
  have two : o = decide over := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact second.trans ended.symm
  rw [one, two]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Market."

end Percolator.Reward.Proofs.Market
