import Percolator.Reward.Audit.Records
import Percolator.Reward.Audit.StartEpoch
import LeanSVM.Verify.PromiseHandler

/-!
# Percolator.Reward.Proofs.StartEpochCall

Op 1 `StartEpoch`: the data of the accounts of a call, as the proofs read it byte by byte.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.StartEpoch.Call
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto

variable (d : Call)

def cfgData (c : Chain) : ByteArray := (c.acctOrEmpty d.config.key).data
def epochData (c : Chain) : ByteArray := (c.acctOrEmpty d.epoch.key).data
def marketData : ByteArray := (d.c.acctOrEmpty d.market.key).data
def vaultData : ByteArray := (d.c.acctOrEmpty d.quoteVault.key).data

/-- The data of a passed account is small enough for its length to fit a word. -/
theorem small (i : Fin Percolator.Reward.Handlers.Start.count) :
    (d.c.acctOrEmpty (Attempt.key d i)).data.size < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 _ (List.getElem_mem _))

end Percolator.Reward.Audit.StartEpoch.Call
