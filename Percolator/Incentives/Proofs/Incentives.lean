import Percolator.Incentives.Proofs.IncentivesAdminNV
import Percolator.Incentives.Proofs.IncentivesClaimOp3
import Percolator.Incentives.Proofs.IncentivesClaimNV
import Percolator.Incentives.Proofs.IncentivesEpochInv
import Percolator.Incentives.Proofs.IncentivesScoreLedger
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Incentives.Proofs.Incentives

Thin aggregator for all 15 `Percolator.IncentivesModule` universal audit promises and their
16 paired non-vacuity witnesses (`IncentivesAllPromises`), plus full namespace axiom and
hygiene audit.
-/
namespace Percolator.Incentives.Proofs

open Percolator.Incentives.Audit

theorem incentives_all_complete : IncentivesAllPromises := by
  unfold IncentivesAllPromises
  exact ⟨incentives_admin_complete, incentives_claim_complete, epochCapSumInv_proved,
    poolScoreLedger_proved, op3_claimEpochForwardFromLedger_proved⟩

end Percolator.Incentives.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.Proofs."
