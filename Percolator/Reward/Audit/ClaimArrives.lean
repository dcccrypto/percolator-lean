import LeanSVM.Verify.CalleeAnswers
import LeanSVM.Verify.CalleeDeployed
import Percolator.Core.Audit.Payment
import Percolator.Core.Audit.Plain
import Percolator.Core.Program
import Percolator.Reward.Audit.Collect

/-!
# The claim of `Collect` arrives

`Collect` asks the reward's Core program for what the market has accrued. Here, with Percolator Core as that
program: what the quote vault, the market and the DEX vault hold afterwards (7), and that the instruction succeeds (8).
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.Collect
open LeanSVM LeanSVM.Verify

/-- The program that the reward recorded as its Core runs Percolator Core, and what it writes comes back to the
    caller. This is about what is deployed, so it is assumed. -/
def CoreIsDeployed (d : Call) : Prop := Deployed d.core.key Percolator.Core.program d.cpi d.linked

/-- 7. If it is, a `Collect` that claims puts exactly the claim into the quote vault, and changes nothing else in
    that token account. -/
def ClaimArrives : Prop := ∀ d : Call, d.ok → d.claim ≠ 0 → CoreIsDeployed d →
  Percolator.Core.Audit.OnlyBalance d.quoteVault.old d.quoteVault.committed ∧
  d.quoteVault.committed.splAmount.toNat = d.quoteVault.old.splAmount.toNat + d.claim.toNat

/-- With the real Core the same `Collect` also takes it out of Core: the market has then nothing accrued for the
    reward, and exactly the claim has left the DEX vault. It goes to the reward's quote vault: that the amount arrives
    there is sentence 7, `ClaimArrives`. -/
def ClaimEmptiesTheMarket : Prop := ∀ d : Call, d.ok → d.claim ≠ 0 → CoreIsDeployed d →
  (Percolator.Rec.Market.readBytes d.market.committed.data).rewardAccrued = 0 ∧
  d.dexVault.committed.splAmount.toNat + d.claim.toNat = d.dexVault.old.splAmount.toNat

/-! ### With the real Core, the claim need not be assumed -/

/-- What the real Core asks of the claim and `Allowed` does not say. The dex is a record of Core, the market exists,
    and Core is another program than this one. The claim address is not the zero key. The DEX vault and the mint are
    those of the dex, the token accounts are in order and exist, and the DEX vault holds the claim. This program is
    not the token program, and no account that Core is shown is larger than Solana allows. That the market is a
    record of this DEX that pays this reward is in `claim`, which is 0 otherwise. -/
def Call.CoreWouldTake (d : Call) : Prop :=
  let dex := Percolator.Rec.Dex.readBytes d.dex.old.data
  IsRecord d.dex.old d.core.key Percolator.Rec.Dex.size Percolator.Rec.Dex.marker ∧ d.core.key ≠ d.pid ∧
  d.market.old.lamports ≠ 0 ∧ d.authority.key ≠ Pubkey.zero ∧ d.dexVault.key = dex.vaultPda ∧
  d.quoteMint.key = dex.quoteMint ∧ d.dexVault.old.lamports ≠ 0 ∧
  Percolator.Core.Audit.Payment.VaultReady d.core.key d.dex.key dex.vaultBump dex.decimals d.dexVault.old
    d.quoteMint.old d.quoteVault.old d.dexVault.key d.quoteMint.key d.claim ∧
  d.pid ≠ splTokenProgId ∧ d.quoteVault.old.lamports ≠ 0 ∧
  ∀ a ∈ d.coreAccounts, (d.c.acctOrEmpty a.1).data.size ≤ MAX_PERMITTED_DATA_LENGTH

/-- ASSUMED about Solana: a call of the real Core that would succeed does succeed (`AnswersIfRuns`), on the chain that
    Core is shown: `Collect` writes nothing, so it is the chain as it is. -/
def Call.CoreAnswers (d : Call) : Prop :=
  AnswersIfRuns d.cpi d.pid d.core.key Percolator.Core.program d.coreData d.coreAccounts d.c

/-- 8. With something to claim, an allowed `Collect` succeeds with the real Core: its own visible conditions are
    enough. Nothing is assumed about what Core answers, only that Solana runs a call that would succeed. With nothing
    to claim there is no call, and `Works` needs neither. -/
def SucceedsWithTheRealCore : Prop := ∀ d : Call, d.Allowed → d.Grants →
  (d.claim ≠ 0 → d.CoreWouldTake ∧ d.CoreAnswers) → d.ok

end Percolator.Reward.Audit.Collect
