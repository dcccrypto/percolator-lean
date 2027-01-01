import Percolator.Insurance.Proofs.WithdrawExamples

/-!
# Percolator.Insurance.Proofs.WithdrawEnded

Op 8 `Withdraw`: the example of sentence 10 of `Audit/InsuranceWithdraw.lean`. The market is resolved, 1,000 of 2,000
shares leave and the other 1,000 are the locked ones. The buffer has 10,000. The request was made when it had 4,800, so
its limit is 2,400. The payout is 5,000.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.WithdrawEnded

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.CallRecordTest
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Insurance.Abi Percolator.Core.Abi
open Percolator.Core.Audit.PotPayout (exampleDex)
open WithdrawExamples (address poolAccount)

/-- All 1,000 shares of the receipt are requested. -/
def receiptAccount : ChainAcct :=
  ⟨insReceiptKey, insPid, 1_500_000, patchFieldList Receipt.size.toNat
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes 1_000),
     (Receipt.poolOff.toNat, pubkeyToBytes (address .buffer true).1),
     (Receipt.ownerOff.toNat, pubkeyToBytes insOwnerKey),
     (Receipt.lastDepositSlotOff.toNat, u64ToLeBytes 20), (Receipt.pendingWithdrawSharesOff.toNat, u64ToLeBytes 1_000),
     (Receipt.withdrawUnlockSlotOff.toNat, u64ToLeBytes 150),
     (Receipt.exitCapPayoutOff.toNat, u64ToLeBytes 2_400)], false⟩

def marketAccount : ChainAcct :=
  let put (field : UInt64) (bytes : List UInt8) := (field.toNat, bytes)
  ⟨abiWMktKey, abiVaultPid, 1_000_000, patchFieldList Percolator.Rec.Market.size.toNat
    [(0, u32ToLeBytes Percolator.Rec.Market.marker), put Percolator.Rec.Market.statusOff [STATUS_RESOLVED],
     put Percolator.Rec.Market.dexOff (pubkeyToBytes abiDexKey),
     put Percolator.Rec.Market.marketIdOff (u64ToLeBytes insMktId),
     put Percolator.Rec.Market.bufferOff (u64ToLeBytes 10_000),
     put Percolator.Rec.Market.bufferAuthOff (pubkeyToBytes (address .buffer true).1)], false⟩

def accounts : List ChainAcct :=
  [poolAccount .buffer true 2_000, receiptAccount, mkSysAcct insOwnerKey 500_000, exampleDex, marketAccount,
   openDestAcct, abiMintAcct, openVaultAcct]

theorem small : ∀ m ∈ WithdrawExamples.metas .buffer true,
    ((mkInsChain 200 accounts).acctOrEmpty m.key).data.size ≤ 10_000 := by
  decide +kernel

/-- The owner gives up all of them for at least 5,000. Core stands for any program that accepts the call. -/
def attempt : Audit.Withdraw .buffer where
  c := mkInsChain 200 accounts
  pid := insPid
  sg := [insOwnerKey]
  ix := ⟨(8 :: (u64ToLeBytes 1_000 ++ u64ToLeBytes 5_000)).toArray⟩
  metas := WithdrawExamples.metas .buffer true
  cpi := othersAccept
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (small m member) (by decide)
  opcode := by decide +kernel
  policy := othersAccept_allowed insPid
  unlinked := unlinked_nil

theorem signs : attempt.PoolCanSign := by
  unfold Audit.Withdraw.PoolCanSign DslPdaExt.IsProgramAddress
  decide +kernel

theorem formed : attempt.WellFormed := by
  have gate := signs
  revert gate
  unfold Audit.Withdraw.WellFormed Attempt.Distinct IsRecord
  intro gate
  exact ⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, gate, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem lives : attempt.MarketLives := by
  unfold Audit.Withdraw.MarketLives IsMarketOf
  decide +kernel

theorem due : attempt.Due ∧ 0 < attempt.least ∧ attempt.least ≤ attempt.payout := by
  refine (WithdrawPromises.fine_iff _).mp ?_
  unfold WithdrawAllowed.Fine
  decide +kernel

theorem accepts : attempt.CoreAccepts := by
  refine ⟨by decide +kernel, fun c₁ _ same =>
    DepositExamples.takes (show abiVaultPid ≠ _ by decide) (show abiVaultPid ≠ _ by decide) fun a listed => ?_⟩
  rw [(same a.1).2]
  have passed : a.1 ∈ (WithdrawExamples.metas .buffer true).map TxAccMeta.key := by
    change a ∈ [(abiDexKey, false, false), (abiWMktKey, true, false), ((address .buffer true).1, false, true),
      (abiWDestKey, true, false), (abiWMintKey, false, false), (abiVaultKey, true, false),
      (splTokenProgId, false, false)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    unfold WithdrawExamples.metas
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
    all_goals simp
  obtain ⟨m, member, is⟩ := List.mem_map.mp passed
  rw [← is]
  exact small m member

theorem example_ : ∃ d : Audit.Withdraw .buffer, d.ok ∧ d.waits ∧ d.ended ∧
    d.receipt.before.exitCapPayout.toNat < d.payout := by
  refine ⟨attempt, WithdrawPromises.works_if _ ⟨formed, lives, due.1, due.2⟩ accepts, ?_, ?_, ?_⟩
  · unfold Audit.Withdraw.waits
    decide +kernel
  · unfold Audit.Withdraw.ended
    decide +kernel
  · exact Nat.lt_of_lt_of_le (by decide +kernel) due.2.2

end Percolator.Insurance.Proofs.WithdrawEnded

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.WithdrawEnded."
