import Percolator.Reward.Proofs.RewardCrossStart
import Percolator.Reward.Proofs.RewardCrossNV
import Percolator.Reward.Proofs.RewardCrossLifecycleNV

/-!
# Percolator.Reward.Proofs.RewardCross

Master discharge for `Percolator.Reward.CrossAudit.RewardCrossPromises`:
1. `feeFundedStartEpochViaCore_proved` (`RewardCrossStart`)
2. `feeFundedStartEpochViaCoreNV_proved` (`RewardCrossNV`)
3. `feeFundedLifecycleViaCoreNV_proved` (`RewardCrossLifecycleNV`, real 2-level linked Genesis-to-Claim)

Zero Core imports in `Percolator/Reward/Audit/`: all Core <-> Reward cross-program proofs live
under `Percolator/Reward/CrossAudit.lean` and `Percolator/Reward/Proofs/RewardCross*.lean`.
-/
namespace Percolator.Reward.Proofs

open Percolator.Reward.CrossAudit

/-- Master Core <-> Reward fee-funded `StartEpoch` + Genesis-to-Claim lifecycle discharge. -/
theorem rewardCross_complete : RewardCrossPromises :=
  ⟨feeFundedStartEpochViaCore_proved, feeFundedStartEpochViaCoreNV_proved,
   feeFundedLifecycleViaCoreNV_proved⟩

end Percolator.Reward.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs."
