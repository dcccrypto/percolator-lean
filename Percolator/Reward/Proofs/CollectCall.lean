import Percolator.Reward.Audit.Records
import Percolator.Reward.Audit.Collect
import LeanSVM.Verify.PromiseHandler

/-!
# Percolator.Reward.Proofs.CollectCall

Op 5 `Collect`: the data of the accounts of a call, as the proofs read it byte by byte.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.Collect.Call
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto

variable (d : Call)

def cfgData : ByteArray := (d.c.acctOrEmpty d.config.key).data
def marketData : ByteArray := (d.c.acctOrEmpty d.market.key).data

/-- The data of a passed account is small enough for its length to fit a word. -/
theorem small (i : Fin Percolator.Reward.Handlers.Collect.count) :
    (d.c.acctOrEmpty (Attempt.key d i)).data.size < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 _ (List.getElem_mem _))

end Percolator.Reward.Audit.Collect.Call
