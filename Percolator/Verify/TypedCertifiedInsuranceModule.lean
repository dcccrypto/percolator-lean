import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractInsuranceSpecs

/- Checked InsuranceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedInsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto
open Percolator Percolator.InsuranceModule LeanSVM.Verify.CheckedDispatch
open Percolator.Verify.AbstractInsuranceSpecs (compiled_withdraw_timer_gate compiled_withdraw_consumes_pending
  compiled_withdraw_exact_payout
  compiled_withdraw_live_binds_marketId
  insuranceModule_requestWithdraw_mismatched_marketId_zero_cap)
def expectedElfSize : Nat := 28744
def expectedSha256Hex : String := "f452cbdca1896fd0ac89e1b3f8accc5215e8b3a9a720dd22b29ff1a28fedde7c"
def rows : OpcodeRows :=
  [(0, handleInitPool), (1, handleDeposit),
    (2, handleWithdraw), (3, handleCloseReceipt),
    (4, handleRequestWithdraw), (5, handleCancelWithdraw)]
checked_dispatch dispatch_eq_of_opcode for InsuranceModule.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_insuranceModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 6 as certified_insuranceModule_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState} (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)

/-- Certified-ELF `Withdraw` (Op 2, insurance and buffer pools): a succeeding withdrawal passes the timer
    gate, consumes the pending request, pays the exact pro-rata payout and binds a paying market to the pool's
    `marketId`. -/
theorem certified_insuranceModule_withdraw_sound (hOp : OpcodeInput 2 x.ptr s)
    (hLo : 888 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleWithdraw x.ptr s = .ok () post) :
    HandlerGuarantee InsuranceModule.entrypoint obs post
      (And.intro (compiled_withdraw_timer_gate hLo hHi hK hRun)
        (And.intro (compiled_withdraw_consumes_pending hLo hHi hK hRun)
          (And.intro (compiled_withdraw_exact_payout hLo hHi hK hRun)
            (compiled_withdraw_live_binds_marketId hLo hHi hK hRun)))) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Certified-ELF `RequestWithdraw` (Op 4): a mismatched `marketId` forces `exitCapPayout = 0`. -/
theorem certified_insuranceModule_requestWithdraw_sound (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 48 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleRequestWithdraw x.ptr s = .ok () post) :
    HandlerGuarantee InsuranceModule.entrypoint obs post
      (insuranceModule_requestWithdraw_mismatched_marketId_zero_cap hLo hHi hK hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

end Percolator.Verify.TypedCertifiedInsuranceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedInsuranceModule."
