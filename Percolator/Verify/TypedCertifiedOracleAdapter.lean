import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.TypedOracleAdapterSpecs

/- Checked OracleAdapter handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedOracleAdapter
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.OracleAdapter
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedOracleAdapterSpecs
def expectedElfSize : Nat := 25072
def expectedSha256Hex : String := "63d0b133bfbc4d688cad680e520b0a2bdc82116b404998290cb38c8d2390faa4"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    OracleAdapter.entrypoint input s = (0, post) ↔ OracleAdapter.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, handleInitAdapter), (1, handleCrank)]
checked_dispatch dispatch_eq_of_opcode for OracleAdapter.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_oracleAdapter_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Headline certified-ELF crank security theorem for `OracleAdapter.entrypoint` (Op 1). -/
theorem certified_oracleAdapter_crank_sound
    (obs : CheckedCursorRuntimeObligations art OracleAdapter.dispatch lowerPriv x s) (hOp : OpcodeInput 1 x.ptr s)
    (hEntry : OracleAdapter.entrypoint x.ptr s = (0, post)) :
    CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (oracleAdapter_crank_respects_pin_and_auth x.ptr s post
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  ⟨checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry),
    oracleAdapter_crank_respects_pin_and_auth x.ptr s post
      (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩
/-- Headline certified-ELF init security theorem for `OracleAdapter.entrypoint` (Op 0). -/
theorem certified_oracleAdapter_init_sound
    (obs : CheckedCursorRuntimeObligations art OracleAdapter.dispatch lowerPriv x s) (hOp : OpcodeInput 0 x.ptr s)
    (hEntry : OracleAdapter.entrypoint x.ptr s = (0, post)) :
    CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (oracleAdapter_init_pins_feed_and_market x.ptr s post
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  ⟨checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry),
    oracleAdapter_init_pins_feed_and_market x.ptr s post
      (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩
/-- Unknown opcodes (`op ∉ {0, 1}`) halt with `PErr.invalidInstruction` (`≠ 0`) on the ELF. -/
theorem certified_oracleAdapter_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art OracleAdapter.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hNe0 : op ≠ 0) (hNe1 : op ≠ 1) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs
    (by simp [dispatch_eq_of_opcode hOp, selectOp, rows, hNe0, hNe1, SolanaM.fail]) (by decide)

end Percolator.Verify.TypedCertifiedOracleAdapter
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedOracleAdapter."
