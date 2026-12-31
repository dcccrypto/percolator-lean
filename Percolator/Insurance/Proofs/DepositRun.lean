import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TransactionHandler
import Percolator.Insurance.Audit.InsuranceDeposit
import Percolator.Insurance.Proofs.Records

/-!
# Percolator.Insurance.Proofs.DepositRun

Op 1 `Deposit`: the declared handler reads inside the accounts and writes only its own.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open scoped LeanSVM.Verify.Query
open Percolator Percolator.InsuranceModule

theorem depositEntry_eq : depositEntry = CheckedDispatch.exactly 10
    (Handler.entry deposit LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 10 e Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem poolCashOff_le (kind : UInt8) : (poolCashOff kind).toNat + 8 ≤ Percolator.Rec.Market.size.toNat := by
  unfold poolCashOff
  split
  all_goals decide

theorem deposit_bounded : (deposit 0).toUpdateN.Bounded := by
  refine (deposit 0).toVerifiedHandlerN.bounded
    (show ∀ p ∈ (deposit 0).specs, p.2.WellFormed by decide) fun x hIx sat _ => ?_
  simp only [deposit, List.forall_mem_cons] at sat
  have hP := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have hR := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  have hM := UInt64.le_iff_toNat_le.mp (sat.2.2.2.1.minSize (by decide))
  have hC (k : UInt8) := Nat.le_trans (poolCashOff_le k) hM
  change depositRead.bounded x
  svm_query_bounds [depositRead, DslPubkeyQuery.keyEqConst, DslPubkeyQuery.readKey]
  all_goals first
    | exact hC _
    | refine Nat.le_trans ?_ hP
      decide
    | refine Nat.le_trans ?_ hM
      decide
    | refine Nat.le_trans ?_ hR
      decide
    | refine Nat.le_trans ?_ hIx
      decide

theorem deposit_safe : (deposit 0).toUpdateN.Safe := by
  refine (deposit 0).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then Rec.Pool.account { writable := true } else
      { writable := true, owner := .program, minSize := Rec.Receipt.size })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) fun _ _ _ _ _ _ _ _ _ i => ?_
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (.head _)
    | 1, 0 => exact .inr (.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact .head _
    | 1 => exact .tail _ (.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact Rec.Pool.set_fits _ _ (by decide)
    | 1 => exact Rec.Receipt.set_fits _ _ (by decide)

end Percolator.Insurance.Proofs.DepositRun
