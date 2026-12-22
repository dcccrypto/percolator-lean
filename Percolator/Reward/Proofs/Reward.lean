import Percolator.Reward.Proofs.RewardInit
import Percolator.Reward.Proofs.RewardStart
import Percolator.Reward.Proofs.RewardBid
import Percolator.Reward.Proofs.RewardBidNV
import Percolator.Reward.Proofs.RewardSettle
import Percolator.Reward.Proofs.RewardClaim
import Percolator.Reward.Proofs.RewardClaimNV
import Percolator.Reward.Proofs.RewardSettleFwd
import Percolator.Reward.Proofs.RewardSettleFwdNV
import Percolator.Reward.Proofs.RewardClaimLiveness
import Percolator.Reward.Proofs.RewardClaimLivenessNV
import Percolator.Reward.Proofs.RewardLedger
import Percolator.Reward.Proofs.RewardGenesisLifecycleNV

/-!
# Percolator.Reward.Proofs.Reward

Thin aggregator exporting `reward_complete : Percolator.Reward.Audit.RewardPromises` (all 5
opcodes `Op 0`–`Op 4`, 14 universal promises + 13 paired non-vacuity witnesses) and running
the kernel-pure hygiene audit over the entire `Percolator.Reward.Proofs.` namespace.
-/
namespace Percolator.Reward.Proofs

theorem reward_complete : Percolator.Reward.Audit.RewardPromises :=
  ⟨initRewardBindsConfigAndPda_proved,
   initRewardRejectsBadAuthPdaOrReinit_proved,
   startEpochConservesPotAndClearsTerminal_proved,
   startEpochRejectsActiveEpoch_proved,
   submitBidTransfersEscrowAndCreditsReceipt_proved,
   submitBidRejectsBadAuthClosedOrAliased_proved,
   settleEpochClearingAndConservation_proved,
   settleEpochRejectsEarlyOrSettled_proved,
   claimQuotePayoutAndReceiptClose_proved,
   claimQuoteRejectsUnauthorizedOrUnsettled_proved,
   initRewardBindsConfigAndPdaNV_proved,
   initRewardRejectsBadAuthPdaOrReinitNV_proved,
   startEpochConservesPotAndClearsTerminalNV_proved,
   startEpochRejectsActiveEpochNV_proved,
   submitBidTransfersEscrowAndCreditsReceiptNV_proved,
   submitBidRejectsBadAuthClosedOrAliasedNV_proved,
   settleEpochClearingAndConservationNV_proved,
   settleEpochRejectsEarlyOrSettledNV_proved,
   claimQuotePayoutAndReceiptCloseNV_proved,
   claimQuoteRejectsUnauthorizedOrUnsettledNV_proved,
   settleEpochForwardLiveness_proved,
   claimQuoteForwardLiveness_proved,
   rewardLedgerReachable_proved,
   reachableClaimQuoteForwardLiveness_proved,
   settleEpochForwardLivenessNV_proved,
   claimQuoteForwardLivenessNV_proved,
   rewardLedgerReachableNV_proved⟩

end Percolator.Reward.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs."
