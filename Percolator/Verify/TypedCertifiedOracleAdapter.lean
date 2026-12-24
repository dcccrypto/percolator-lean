import LeanSVM.Verify.CheckedDispatch
import Percolator.Oracle.Impl.Adapter
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Proofs.AdapterCrank
import Percolator.Oracles.Proofs.AdapterRecord

/- Checked OracleAdapter handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedOracleAdapter
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.OracleAdapter
open LeanSVM.Verify.CheckedDispatch
def expectedElfSize : Nat := 68864
def expectedSha256Hex : String := "27583c6eafd88d1c37e764d580503674bb02c8e286210f19c1ea4cbc606dae92"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    Oracle.Adapter.entrypoint input s = (0, post) ↔ Oracle.Adapter.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, Oracle.Adapter.init), (1, Oracle.crankAdapter), (2, Oracle.Adapter.record)]
checked_dispatch dispatch_eq_of_opcode for Oracle.Adapter.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_oracleAdapter_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 3 as certified_oracleAdapter_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- Certified-ELF init. The certified bytes did what the dispatch did, so the init promises
(`AdapterInit.Promises`, about runs of that dispatch) hold of them. -/
theorem certified_oracleAdapter_init_sound
    (obs : CheckedCursorRuntimeObligations art Oracle.Adapter.dispatch lowerPriv x s)
    (hEntry : Oracle.Adapter.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Oracles.Audit.AdapterInit.Promises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Oracles.Proofs.AdapterInit.promises⟩
/-- Certified-ELF crank, the same way for `AdapterCrank.CrankPromises`. -/
theorem certified_oracleAdapter_crank_sound
    (obs : CheckedCursorRuntimeObligations art Oracle.Adapter.dispatch lowerPriv x s)
    (hEntry : Oracle.Adapter.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Oracles.Audit.AdapterCrank.CrankPromises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Oracles.Proofs.AdapterCrank.crankPromises⟩
/-- Certified-ELF record, the same way for `AdapterRecord.RecordPromises`. -/
theorem certified_oracleAdapter_record_sound
    (obs : CheckedCursorRuntimeObligations art Oracle.Adapter.dispatch lowerPriv x s)
    (hEntry : Oracle.Adapter.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Oracles.Audit.AdapterRecord.RecordPromises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Oracles.Proofs.AdapterRecord.recordPromises⟩

end Percolator.Verify.TypedCertifiedOracleAdapter
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedOracleAdapter."
