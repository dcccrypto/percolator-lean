import LeanSVM.Verify.TransactionStepFacts
import Percolator.Reward.Impl.Module

/-!
# The reward program: an instruction it does not list is refused

Each operation has its own file with its own statements; this one is about the table of the program as a whole.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.Program
open LeanSVM LeanSVM.Verify

/-- The first bytes the program accepts today: `InitReward`, `StartEpoch`, `SubmitBid`, `SettleEpoch`, `ClaimQuote`,
    `Collect`. -/
def opcodes : List UInt8 := [0, 1, 2, 3, 4, 5]

/-- A call that succeeds has instruction data, and its first byte is in the list. So an empty instruction and any
other first byte are refused, whatever the accounts and the signers are. -/
def OnlyListed : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey),
  AgaveTxBounds c ms sg ix → Ran Percolator.Reward.Handlers.dispatch c ms sg ix pid c' →
  0 < ix.size ∧ byteArrayRead ix 0 ∈ opcodes

end Percolator.Reward.Audit.Program
