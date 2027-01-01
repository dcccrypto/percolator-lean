import Percolator.Reward.Impl.Module
import Percolator.Reward.Records
import Percolator.Records
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.DslPdaQueryCore

/-!
# Percolator.Reward.Audit.StartEpoch

Op 1 `StartEpoch`: open the next auction epoch. Anyone may call it with a blank record that signs, and whoever does
picks the moment and so the last slot.

THE POT is what the quote vault holds and nobody is owed: its balance less `pendingClaims`, or the largest part of it
whose reserve bid stays within `MAX_VIRT_BIDS`; the rest waits. So only money that is really
there is sold. `pendingClaims` is what the bidders of settled epochs are owed and have not claimed; the pot of a running
epoch is not in it, and no second epoch can be opened while one runs. An epoch that ends without a bid adds nothing to
it, and what rounding leaves of the shares stays in it (`ClaimQuote`).

ALL FEES COME FIRST. The fees of the market reach the vault by `Collect`, and while the market still owes this reward
something no epoch opens (`FeesComeFirst`). So whoever starts puts both into one transaction; a trade in between would
bring new fees. Without this rule a stranger could open epoch after epoch on a few coins of its own, with the fees out
of sight, and move the rate for little: up with bids on tiny pots, or down with none. What other people send to the vault
is sold too: in a market without fees the rate can be moved on such coins.

NO SALE WITHOUT A RESERVE PRICE TOO EARLY. A pot is sold without a reserve price only when the market is gone, or it is
resolved, every gain is claimed and the rewards are collected (`NoReserveOnlyWhenOver`); then a small last pot still
goes to the first bid. A market that names another address as its reward recipient counts as gone. That such a market
never accrues anything again is how Core is written, not a sentence proved here.

A SMALL LAST POT CAN WAIT. Until then a pot below the smallest batch is not sold, and anybody can send the difference to
the vault.

No other program is called. The blank record of this program that the caller passes becomes the epoch.
Accounts, exactly these: config, blank epoch, market, claim address, quote vault, token program. Data: `[1]`.

There is one predicate `Allowed`: every successful call meets it (1), and every call that meets it succeeds (2). Then
what the call does. A refused call changes nothing: the runtime ensures it.
-/
namespace Percolator.Reward.Audit.StartEpoch
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers

svm_call Call accounts Start entry dispatch opcode 1 records config : Rec.Reward, epoch : Rec.Epoch,
  market : Percolator.Rec.Market

/-- The seeds of the claim address: `"rewc"` and the config's address. The market pays its rewards to it. -/
def Call.claimSeeds (d : Call) : List UInt8 := u32ToLeBytes TAG_REW_CLAIM ++ pubkeyToBytes d.config.key

/-- The market is this reward's: the config's core program's, of the config's DEX and market id, paying this reward. -/
def Call.live (d : Call) : Prop :=
  let m := d.market.before
  d.market.old.owner = d.config.before.percProg ∧ d.market.old.data.size = Percolator.Rec.Market.size.toNat ∧
  byteArrayReadU32 d.market.old.data 0 = Percolator.Rec.Market.marker ∧ m.dex = d.config.before.dex ∧
  m.marketId = d.config.before.marketId ∧ m.rewardRecipient = d.authority.key
instance (d : Call) : Decidable d.live := by
  unfold Call.live
  infer_instance
/-- The market is not this reward's, or it is resolved, every gain is claimed (`totalPosPnl` is what it still owes) and
    the rewards are collected. -/
def Call.over (d : Call) : Prop :=
  ¬ d.live ∨ (d.market.before.status = STATUS_RESOLVED ∧ d.market.before.totalPosPnl = 0 ∧
    d.market.before.rewardAccrued = 0)
instance (d : Call) : Decidable d.over := by
  unfold Call.over
  infer_instance
/-- What the quote vault holds and nobody is owed. -/
def Call.total (d : Call) : Nat := d.quoteVault.old.splAmount.toNat - d.config.before.pendingClaims.toNat
/-- A small last pot, which the first bid takes whole. -/
def Call.dust (d : Call) : Prop := d.over ∧ (d.total < d.config.before.minBatch.toNat ∨ d.total = 1)
instance (d : Call) : Decidable d.dust := by
  unfold Call.dust
  infer_instance
/-- The largest pot whose reserve bid stays within `MAX_VIRT_BIDS`. Below a rate of 250000 every pot does. -/
def Call.pot (d : Call) : Nat :=
  let rate := d.config.before.rate.toNat
  if d.dust ∨ rate < 250000 then d.total else min d.total (MAX_VIRT_BIDS.toNat * 1000000 / rate)
/-- The reserve bid, which keeps the whole pot from going to a tiny bid. -/
def Call.virtBids (d : Call) : Nat :=
  if d.dust then 0 else (d.pot * d.config.before.rate.toNat + 999999) / 1000000

/-! ### When it works -/

/-- What the program asks of a `StartEpoch`: a reward with no epoch running, a blank record of this program, and only
    the reward's own accounts. -/
structure Call.Allowed (d : Call) : Prop where
  count : d.metas.length = Start.count
  distinct : d.Distinct
  writable : d.config.writable ∧ d.epoch.writable
  /-- The new record signs, so nobody else can take a record that was made for another reward. -/
  signed : d.epoch.signed
  config : IsRecord d.config.old d.pid Rec.Reward.size Rec.Reward.marker ∧ d.config.before.activeQuote = 0
  blank : IsRecord d.epoch.old d.pid Rec.Epoch.size 0
  accounts : d.market.key = d.config.before.market ∧ d.quoteVault.key = d.config.before.quoteVault ∧
    d.token.key = splTokenProgId
  vault : d.quoteVault.old.lamports ≠ 0 ∧ d.quoteVault.old.owner = splTokenProgId ∧ 165 ≤ d.quoteVault.old.data.size
  /-- The claim address is this program's address for `["rewc", config]`. -/
  authority : AtCanonical d.claimSeeds d.pid d.authority.key
  /-- The market owes this reward nothing: `Collect` has brought all that it accrued. -/
  collected : d.live → d.market.before.rewardAccrued = 0
  /-- The vault covers what is owed, what is left is not empty and is a batch (or `over` holds); the pot is
      not empty, and the quotient for its reserve bid fits in 64 bits. -/
  pot : d.config.before.pendingClaims.toNat ≤ d.quoteVault.old.splAmount.toNat ∧ 0 < d.total ∧
    (d.config.before.minBatch.toNat ≤ d.total ∨ d.over) ∧ 0 < d.pot ∧
    d.pot * d.config.before.rate.toNat / 1000000 < 2 ^ 64
  room : d.c.slot.toNat + d.config.before.epochSlots.toNat < 2 ^ 64 ∧
    d.config.before.activeEpochId.toNat + 1 < 2 ^ 64

/-- 1. Nothing else succeeds, also not with fewer or more than six accounts. -/
def OnlyIf : Prop := (∀ d : Call, d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-- 2. An allowed `StartEpoch` succeeds. -/
def Works : Prop := ∀ d : Call, d.Allowed → d.ok

/-! ### What it does -/

/-- 3. The new pot is the one above: what the vault holds and nobody is owed, or the largest part of it whose reserve
    bid stays within `MAX_VIRT_BIDS`. So pot and debts together are in the vault. -/
def SellsOnlyWhatIsThere : Prop := ∀ d : Call, d.ok →
  d.config.after.activeQuote.toNat = d.pot ∧
  d.config.before.pendingClaims.toNat + d.config.after.activeQuote.toNat ≤ d.quoteVault.old.splAmount.toNat

/-- 4. The blank record becomes the next epoch: of this reward, open from this slot for the reward's number of slots,
    with the pot, the reserve bid and no bids. -/
def OpensTheNextEpoch : Prop := ∀ d : Call, d.ok →
  d.epoch.after = {
    cfg := d.config.key, settled := 0, reserved := 0, reserved2 := 0,
    epochId := d.config.before.activeEpochId + 1, pot := UInt64.ofNat d.pot, virtBids := UInt64.ofNat d.virtBids,
    totalBids := 0, quotePaid := 0, startSlot := d.c.slot, endSlot := d.c.slot + d.config.before.epochSlots } ∧
  IsRecord d.epoch.new d.pid Rec.Epoch.size Rec.Epoch.marker

/-- 5. In the config only the current epoch, its number and pot change. No account changes other than the config and
    the new epoch, and no other program is called, so no tokens move. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.config.after = {
    d.config.before with
    activeEpochAcc := d.epoch.key, activeEpochId := d.config.before.activeEpochId + 1,
    activeQuote := d.config.after.activeQuote } ∧
  d.config.OnlyDataChanges ∧ IsRecord d.config.new d.pid Rec.Reward.size Rec.Reward.marker ∧
  d.epoch.OnlyDataChanges ∧ d.OnlyChanges [d.config.key, d.epoch.key] ∧ d.calls = []

/-- 6. A pot is sold without a reserve price only if `Call.over` holds. The premise holds of every
    reward that `InitReward` set up: its rate never falls to 0. -/
def NoReserveOnlyWhenOver : Prop := ∀ d : Call, d.ok → 0 < d.config.before.rate.toNat → d.epoch.after.virtBids = 0 →
  d.over

/-- 7. An epoch opens only when its market owes the reward nothing: every fee that it has accrued is in the vault, or was
    sold before. -/
def FeesComeFirst : Prop := ∀ d : Call, d.ok → d.live → d.market.before.rewardAccrued = 0

def Promises : Prop :=
  OnlyIf ∧ Works ∧ SellsOnlyWhatIsThere ∧ OpensTheNextEpoch ∧ NothingElseChanges ∧ NoReserveOnlyWhenOver ∧ FeesComeFirst

end Percolator.Reward.Audit.StartEpoch
