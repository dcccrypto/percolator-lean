import Percolator.Reward.Impl.Module
import Percolator.Reward.Records
import Percolator.Records
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.DslPdaQueryCore

/-!
# Percolator.Reward.Audit.Collect

Op 5 `Collect`: ask the config's core program to pay what the market has accrued for this reward into the quote vault.
Anyone may call it. It writes nothing of its own: what arrives in the vault is sold by a later `StartEpoch`.

The call is signed by the claim address `["rewc", config]`, which the market pays its rewards to. None of the
reward's accounts is its. The address that owns the quote vault and the bids is another one, and its signature never goes to the core
program.

With nothing accrued, or with a market that is no longer this reward's, it succeeds and calls nobody.

Accounts, exactly these: config, market, claim address, dex, quote mint, dex vault, quote vault, token program, core
program. Data: `[5]`.

A refused call changes nothing: the runtime ensures it.
-/
namespace Percolator.Reward.Audit.Collect
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers

svm_call Call accounts Collect entry dispatch opcode 5 records config : Rec.Reward, market : Percolator.Rec.Market

/-- The seeds of the claim address: `"rewc"` and the config's address. -/
def Call.claimSeeds (d : Call) : List UInt8 := u32ToLeBytes TAG_REW_CLAIM ++ pubkeyToBytes d.config.key

/-- The market is this reward's: the core program's, of this DEX and market id, paying this reward. -/
def Call.live (d : Call) : Prop :=
  let m := d.market.before
  d.market.old.owner = d.core.key ∧ d.market.old.data.size = Percolator.Rec.Market.size.toNat ∧
  byteArrayReadU32 d.market.old.data 0 = Percolator.Rec.Market.marker ∧ m.dex = d.dex.key ∧
  m.marketId = d.config.before.marketId ∧ m.rewardRecipient = d.authority.key
instance (d : Call) : Decidable d.live := by
  unfold Call.live
  infer_instance
/-- What is claimed: all the market has accrued for this reward. -/
def Call.claim (d : Call) : UInt64 := if d.live then d.market.before.rewardAccrued else 0

/-! ### When it works -/

/-- What the program asks of a `Collect`: a reward, and only the reward's own accounts. -/
structure Call.Allowed (d : Call) : Prop where
  count : d.metas.length = Collect.count
  distinct : d.Distinct
  config : IsRecord d.config.old d.pid Rec.Reward.size Rec.Reward.marker
  accounts : d.core.key = d.config.before.percProg ∧ d.dex.key = d.config.before.dex ∧
    d.market.key = d.config.before.market ∧ d.quoteMint.key = d.config.before.quoteMint ∧
    d.quoteVault.key = d.config.before.quoteVault ∧ d.token.key = splTokenProgId
  /-- Neither the account given as the DEX's vault nor the claim address is the reward's escrow: the Core never gets
      the bids. -/
  notEscrow : d.dexVault.key ≠ d.config.before.targetEscrow ∧ d.authority.key ≠ d.config.before.targetEscrow
  /-- The claim address is this program's address for `["rewc", config]`. -/
  authority : AtCanonical d.claimSeeds d.pid d.authority.key

/-- The instruction grants what the claim writes: the market and the two vaults, none of them a program. -/
def Call.Grants (d : Call) : Prop := d.claim ≠ 0 →
  d.market.writable ∧ d.dexVault.writable ∧ d.quoteVault.writable ∧
  d.market.old.executable = false ∧ d.dexVault.old.executable = false ∧ d.quoteVault.old.executable = false

/-- What Core is asked: the accounts (writable, signer) and the data. Only the claim address signs, and the DEX is
    read-only. -/
def Call.coreAccounts (d : Call) : List (Pubkey × Bool × Bool) :=
  [(d.dex.key, false, false), (d.market.key, true, false), (d.authority.key, false, true),
    (d.quoteMint.key, false, false), (d.dexVault.key, true, false), (d.quoteVault.key, true, false),
    (d.token.key, false, false)]
def Call.coreData (d : Call) : List UInt8 := IxOp.claimReward :: u64ToLeBytes d.claim

/-- The core program accepts the claim. This is a sentence about Core, about its Op 21 `ClaimReward` with this
    reward's claim address as receiver: it is assumed here, not proved (`ClaimArrives.lean`, sentence 8). -/
def Call.CoreAccepts (d : Call) : Prop := d.claim ≠ 0 → Accepts d.cpi d.core.key d.coreData d.coreAccounts d.c

/-- 1. Nothing else succeeds, also not with fewer or more than nine accounts. -/
def OnlyIf : Prop := (∀ d : Call, d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-- 2. An allowed `Collect` succeeds, if the instruction grants what the claim writes and the core program accepts
    the claim. -/
def Works : Prop := ∀ d : Call, d.Allowed → d.Grants → d.CoreAccepts → d.ok

/-! ### What it does -/

/-- 3. If the market has accrued something for this reward, the instruction makes exactly one call: the core program's
    `ClaimReward` for all of it, from the DEX vault into the quote vault, signed by the claim address. Otherwise it
    makes no call. So nothing is claimed from a market that was closed and created again at the same address: it has
    another number than the one recorded at setup. -/
def ClaimsWhatAccrued : Prop := ∀ d : Call, d.ok →
  if d.claim = 0 then d.calls = []
  else ∃ made, d.calls = [made] ∧ made.Is d.core.key d.coreAccounts d.coreData

/-- 4. The instruction writes nothing of its own: no account changes other than, when something is claimed, the
    accounts that the call may write. What it does to them is Percolator's promise. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.OnlyChanges (if d.claim = 0 then [] else [d.market.key, d.dexVault.key, d.quoteVault.key])

def Promises : Prop := OnlyIf ∧ Works ∧ ClaimsWhatAccrued ∧ NothingElseChanges

end Percolator.Reward.Audit.Collect
