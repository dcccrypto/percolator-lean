import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.TypedEwmaAndOcoSpecs

/- Checked LimitMatcher handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedLimitMatcher
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.LimitMatcher
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedEwmaAndOcoSpecs
def expectedElfSize : Nat := 20088
def expectedSha256Hex : String := "d32d93141776af41de6a1aeaff27c6a511b5a935f0d73165c89cf4a55848b936"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    LimitMatcher.entrypoint input s = (0, post) ↔
      LimitMatcher.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, handleInitBook), (1, handlePlaceOrder),
    (2, handleFillOrders), (3, handleCancelOrder), (4, handleCancelAll),
    (5, handleCrankTrailing)]
checked_dispatch dispatch_eq_of_opcode for LimitMatcher.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_limitMatcher_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 6 as certified_limitMatcher_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Headline certified-ELF cancel security theorem for `LimitMatcher.entrypoint` (Op 3). -/
theorem certified_limitMatcher_cancel_clears_slot
    (obs : CheckedCursorRuntimeObligations art LimitMatcher.dispatch lowerPriv x s) (hOp : OpcodeInput 3 x.ptr s)
    (hEntry : LimitMatcher.entrypoint x.ptr s = (0, post)) :
    CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (limitMatcher_oco_cancel_clears_slot x.ptr s post
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  ⟨checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry),
    limitMatcher_oco_cancel_clears_slot x.ptr s post
      (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩

end Percolator.Verify.TypedCertifiedLimitMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedLimitMatcher."
