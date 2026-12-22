/-
  Percolator.Insurance.Proofs.InsuranceOp2NVFix
  Frozen kernel-decided `Op 2 Withdraw` check-stub witness (`wdFixture_check_ok`) over
  `cpiWithdrawFrontedChain` for `WithdrawCashOnlyAndBoundsNV`, `WithdrawRejectsInvalidCallNV`,
  `ShareLedgerGenesisNV`, and `OwnerOnlyReceiptFrameNV`.
-/
import Percolator.Insurance.Abi.InsuranceCpi

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM.Verify
open Percolator.Insurance.Audit Percolator.Insurance.Abi

theorem wdFixture_check_ok :
    insCpiOk cpiWithdrawFrontedChain insPid
      (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
        insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
      [insOwnerKey] (withdrawIx 500)
      (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500) = true := by
  decide +kernel

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
