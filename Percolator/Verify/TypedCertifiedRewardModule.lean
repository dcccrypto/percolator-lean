import LeanSVM.Verify.CheckedDispatch
import Percolator.Reward.Impl.Module
import Percolator.Reward.Proofs.InitRewardPromises
import Percolator.Reward.Proofs.StartEpochWorks
import Percolator.Reward.Proofs.SubmitBidPromises
import Percolator.Reward.Proofs.SettleEpochWorks
import Percolator.Reward.Proofs.ClaimQuoteWorks
import Percolator.Reward.Proofs.CollectWorks

/- Checked Reward handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedRewardModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.Reward LeanSVM.Verify.CheckedDispatch
def expectedElfSize : Nat := 38256
def expectedSha256Hex : String := "dec8326780d77fff6f36da6da048409bfdb14d2c1d637c8665bbb2f8c46f1ebc"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    Reward.Handlers.entrypoint input s = (0, post) ↔ Reward.Handlers.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, Reward.Handlers.handleInitReward), (1, Reward.Handlers.startEpochEntry), (2, Reward.Handlers.handleSubmitBid),
    (3, Reward.Handlers.settleEpochEntry), (4, Reward.Handlers.claimQuoteEntry),
    (5, Reward.Handlers.collectEntry)]
checked_dispatch dispatch_eq_of_opcode for Reward.Handlers.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_rewardModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 6 as certified_rewardModule_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- The certified bytes did what the dispatch did, so the `InitReward` promises (about runs of that program) hold
of them. -/
theorem certified_rewardModule_init_sound
    (obs : CheckedCursorRuntimeObligations art Reward.Handlers.dispatch lowerPriv x s)
    (hEntry : Reward.Handlers.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Reward.Audit.InitReward.Promises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Reward.Proofs.InitReward.promises⟩

/-- The certified bytes did what the dispatch did, so the `StartEpoch` promises (about runs of that program) hold
of them. -/
theorem certified_rewardModule_startEpoch_sound
    (obs : CheckedCursorRuntimeObligations art Reward.Handlers.dispatch lowerPriv x s)
    (hEntry : Reward.Handlers.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Reward.Audit.StartEpoch.Promises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Reward.Proofs.StartEpoch.all⟩

/-- The certified bytes did what the dispatch did, so the `SubmitBid` promises (about runs of that program) hold
of them. -/
theorem certified_rewardModule_submitBid_sound
    (obs : CheckedCursorRuntimeObligations art Reward.Handlers.dispatch lowerPriv x s)
    (hEntry : Reward.Handlers.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Reward.Audit.SubmitBid.Promises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Reward.Proofs.SubmitBid.all⟩

/-- The certified bytes did what the dispatch did, so the `SettleEpoch` promises (about runs of that program) hold
of them. -/
theorem certified_rewardModule_settleEpoch_sound
    (obs : CheckedCursorRuntimeObligations art Reward.Handlers.dispatch lowerPriv x s)
    (hEntry : Reward.Handlers.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Reward.Audit.SettleEpoch.Promises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Reward.Proofs.SettleEpoch.all⟩

/-- The certified bytes did what the dispatch did, so the `ClaimQuote` promises (about runs of that program) hold
of them. -/
theorem certified_rewardModule_claimQuote_sound
    (obs : CheckedCursorRuntimeObligations art Reward.Handlers.dispatch lowerPriv x s)
    (hEntry : Reward.Handlers.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Reward.Audit.ClaimQuote.Promises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Reward.Proofs.ClaimQuote.all⟩

/-- The certified bytes did what the dispatch did, so the `Collect` promises (about runs of that program) hold
of them. -/
theorem certified_rewardModule_collect_sound
    (obs : CheckedCursorRuntimeObligations art Reward.Handlers.dispatch lowerPriv x s)
    (hEntry : Reward.Handlers.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      Percolator.Reward.Audit.Collect.Promises :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, Percolator.Reward.Proofs.Collect.all⟩

end Percolator.Verify.TypedCertifiedRewardModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedRewardModule."
