import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractCompanionSuite

/- Checked PercolatorVault handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedPercolatorVault
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.Verify.CheckedDispatch
open Percolator.Verify.AbstractCompanionSuite (percolatorVault_deposit_withdraw_nav_bounds)
def expectedElfSize : Nat := 76344
def expectedSha256Hex : String := "e3a43f1b53b047d666d08756513944778d932e37bb4a9c9fc7610b7c14f48089"
def rows : OpcodeRows :=
  [(0, handleInitVault), (1, handleSetVaultMatcher),
    (2, handleDepositVault), (3, handleWithdrawVault),
    (4, handleVaultTakeoverLiquidate), (5, handleRequestWithdrawVault),
    (6, handleCancelWithdrawVault), (7, handleRequestVaultAmmExit),
    (8, handleCancelVaultAmmExit), (9, handleSettleMaturedWithdrawVault),
    (10, handleReleaseEarlyRequest)]
checked_dispatch dispatch_eq_of_opcode for PercolatorVault.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_percolatorVault_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 11 as certified_percolatorVault_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState} (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s)

/-- Certified-ELF `DepositVault` (Op 2): a succeeding deposit passed `DepositChecks` (fresh-receipt signer
    and fresh, positive-PnL-free NAV). -/
theorem certified_percolatorVault_deposit_sound (hOp : OpcodeInput 2 x.ptr s)
    (hRun : handleDepositVault x.ptr s = .ok () post) :
    HandlerGuarantee PercolatorVault.entrypoint obs post
      ((percolatorVault_deposit_withdraw_nav_bounds (t := post)).1 hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

/-- Certified-ELF `WithdrawVault` (Op 3): a succeeding withdrawal passed `WithdrawChecks` (share and NAV
    bounds, queue-capped payout and the `20%` exit gate). -/
theorem certified_percolatorVault_withdraw_sound (hOp : OpcodeInput 3 x.ptr s)
    (hRun : handleWithdrawVault x.ptr s = .ok () post) :
    HandlerGuarantee PercolatorVault.entrypoint obs post
      ((percolatorVault_deposit_withdraw_nav_bounds (s := s)).2 hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

end Percolator.Verify.TypedCertifiedPercolatorVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedPercolatorVault."
