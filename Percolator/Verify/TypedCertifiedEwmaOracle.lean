import LeanSVM.Verify.CheckedDispatch
import Percolator.EwmaOracle
import Percolator.Oracles.Proofs.EwmaCrankPlan
import Percolator.Oracles.Proofs.EwmaCrankProgram
import Percolator.Oracles.Proofs.EwmaInit

/- Checked EwmaOracle handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedEwmaOracle
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView LeanSVM.Math
open Percolator Percolator.EwmaOracle
open LeanSVM.Verify.CheckedDispatch Percolator.Oracles.Audit Percolator.Oracles.Proofs
def expectedElfSize : Nat := 79296
def expectedSha256Hex : String := "a43378a8a6071500d786e6f0dd4b33799b5df4930671106c6e69f4ab3cdcd107"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    EwmaOracle.entrypoint input s = (0, post) ↔ EwmaOracle.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, Percolator.EwmaOracle.init), (1, handleCrank),
    (2, handleTriggerSettle)]
checked_dispatch dispatch_eq_of_opcode for EwmaOracle.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_ewmaOracle_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 3 as certified_ewmaOracle_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- **Certified-ELF Init** (Op 0). The certified bytes did what the dispatch did, so the Init
sentences (`EwmaInit.InitPromises`, about runs of that dispatch) hold of them. -/
theorem certified_ewmaOracle_init_sound
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Oracles.Audit.EwmaInit.InitPromises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Oracles.Proofs.EwmaInit.initPromises⟩
/-- **Certified-ELF crank** (Op 1). The certified bytes did what the dispatch did, so the crank
sentences (`EwmaCrankProgram.CrankProgram`, about runs of that dispatch) and the step bound hold of
them. -/
theorem certified_ewmaOracle_crank_sound
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      EwmaCrankProgram.CrankProgram ∧ EwmaCrankPlan.CrankStepBounded :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, EwmaCrankProgram.crankProgram, EwmaCrankPlan.crankStepBounded⟩

end Percolator.Verify.TypedCertifiedEwmaOracle
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedEwmaOracle."
