import Percolator.Reward.Impl.InitReward
import Percolator.Reward.Impl.SubmitBid
import Percolator.Reward.Impl.SettleEpoch
import Percolator.Reward.Impl.StartEpoch
import Percolator.Reward.Impl.ClaimQuote
import Percolator.Reward.Impl.Collect

/-!
# The Reward program on declared handlers

Op 0 `InitReward`, Op 1 `StartEpoch`, Op 2 `SubmitBid`, Op 3 `SettleEpoch`, Op 4 `ClaimQuote`,
Op 5 `Collect`.
-/
namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input Percolator

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitReward input
  else if op == 1 then startEpochEntry input
  else if op == 2 then handleSubmitBid input
  else if op == 3 then settleEpochEntry input
  else if op == 4 then claimQuoteEntry input
  else if op == 5 then collectEntry input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.Reward.Handlers
