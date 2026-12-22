import Percolator.Incentives.Proofs.IncentivesClaimOp3
import Percolator.Incentives.Proofs.IncentivesClaimFwd
import Percolator.Incentives.Proofs.IncentivesOp2NV
import Percolator.Incentives.Proofs.IncentivesOp3NV
import Percolator.Incentives.Proofs.IncentivesOp5NV

/-!
# Percolator.Incentives.Proofs.IncentivesClaimNV

Thin aggregator combining the universal claim/alloc proofs (`IncentivesClaimOp3`,
`IncentivesClaimFwd`) with the constructive non-vacuity witnesses (`IncentivesOp2NV`,
`IncentivesOp3NV`, `IncentivesOp5NV`, `IncentivesClaimFwd`) to discharge `IncentivesClaimPromises`.
-/
namespace Percolator.Incentives.Proofs

open Percolator.Incentives.Audit

theorem incentives_claim_complete : IncentivesClaimPromises := by
  unfold IncentivesClaimPromises
  exact ⟨op2_submitReceipt_proved, op2_nv_proved, op3_claimEpoch_proved,
    op3_nv_proved, op3_claimEpochForward_proved, op3_claimEpochForward_nv_proved,
    op5_allocRecord_proved, op5_nv_proved⟩

end Percolator.Incentives.Proofs
