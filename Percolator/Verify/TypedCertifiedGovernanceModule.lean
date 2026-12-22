import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractGovernanceSpecs

/- Checked GovernanceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedGovernanceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule LeanSVM.Verify.CheckedDispatch
open Percolator.Verify.AbstractGovernanceSpecs (gov_lock_credits_exact_amount
  gov_unlock_owner_only_and_disjoint_from_voting
  gov_castVote_no_double_vote_and_locks_past_end)
def expectedElfSize : Nat := 26704
def expectedSha256Hex : String := "327b50f73c69a07915da6420dbb399753774677516a86f3610822cae88804cae"
def rows : OpcodeRows :=
  [(0, handleInitGovRealm), (1, handleLockVoteCoins),
    (2, handleUnlockVoteCoins), (3, handleCreateProposal),
    (4, handleCastVote), (5, handleFinalizeProposal),
    (6, handleAllocVoteRecord), (7, handleCloseVoteEscrow),
    (8, handleCloseVoteRecord), (9, handleCloseProposal),
    (10, handleVetoProposal)]
checked_dispatch dispatch_eq_of_opcode for GovernanceModule.dispatch with rows else GErr.badOp
  cursor_replay certified_governanceModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 11 as certified_governanceModule_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState} (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s)

/-- Certified-ELF `LockVoteCoins` (Op 1): a succeeding lock is voter-signed, pays the pinned vault and
    credits the escrow by the exact amount (`gov_lock_credits_exact_amount`). -/
theorem certified_governanceModule_lock_sound (hOp : OpcodeInput 1 x.ptr s)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleLockVoteCoins x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post (gov_lock_credits_exact_amount x.ptr s post hLo hHi hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Certified-ELF `UnlockVoteCoins` (Op 2): a succeeding unlock is owner-signed, past `unlockSlot`, and
    debits the escrow by the exact amount (`gov_unlock_owner_only_and_disjoint_from_voting`). -/
theorem certified_governanceModule_unlock_sound (hOp : OpcodeInput 2 x.ptr s)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleUnlockVoteCoins x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (gov_unlock_owner_only_and_disjoint_from_voting x.ptr s post hLo hHi hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Certified-ELF `CastVote` (Op 4): a succeeding vote is CPI-free, uses the unused canonical vote record
    and locks the escrow past the voting window (`gov_castVote_no_double_vote_and_locks_past_end`). -/
theorem certified_governanceModule_castVote_sound (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleCastVote x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (gov_castVote_no_double_vote_and_locks_past_end x.ptr s post hLo hHi hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

end Percolator.Verify.TypedCertifiedGovernanceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedGovernanceModule."
