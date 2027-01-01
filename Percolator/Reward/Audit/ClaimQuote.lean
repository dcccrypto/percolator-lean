import Percolator.Reward.Impl.Module
import Percolator.Reward.Records
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.DslPdaQueryCore

/-!
# Percolator.Reward.Audit.ClaimQuote

Op 4 `ClaimQuote`: after an epoch is settled, a bidder takes the quote their bid `b` bought: `floor(Q * b / (B + V))`,
where `Q` is the pot, `B` all the tokens bid and `V` the reserve bid. The receipt is closed, so it is paid once. The
bidder gets its lamports back.

Accounts, exactly these: config, epoch, receipt, bidder (signs), reward authority, quote vault, bidder's token account,
quote mint, token program. Data: `[4]`.

Rounding: a small bid can buy nothing. The dust that rounding leaves stays in `pendingClaims` and in the quote vault, at
most one quote atom per receipt.

There is one predicate `Allowed`: every successful call meets it (1), and a call that meets it succeeds if the
instruction grants what the payment needs and the token accounts are ready (2). Then what the call does. A refused call
changes nothing: the runtime ensures it.

Token-2022 is refused (`TokenProgramAllowed`).

Two things that a claim relies on are sentences over all instructions of this program, not about `ClaimQuote`: per
epoch, the open receipts' bids add up to at most `B`; and the quote vault holds at least the open pot and `pendingClaims`. `Allowed` and `TokensReady` below ask for both for the one claim at hand; `History.lean` says that
they hold (`BidsCounted`, `SharesCovered`, `VaultCoversDebts`).
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.ClaimQuote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Reward Percolator.Reward.Handlers

/-- The one condition that refuses Token-2022: the token program is SPL Token. -/
abbrev TokenProgramAllowed (program : Pubkey) : Prop := program = splTokenProgId

svm_call Call accounts Claim entry dispatch opcode 4 records config : Rec.Reward, epoch : Rec.Epoch,
  receipt : Rec.Bid

/-- The receipt's share. -/
def Call.share (d : Call) : Nat :=
  d.epoch.before.pot.toNat * d.receipt.before.amount.toNat /
    (d.epoch.before.totalBids.toNat + d.epoch.before.virtBids.toNat)
/-- What is paid: the share, or nothing in an epoch that records no bids. -/
def Call.pay (d : Call) : Nat := if d.epoch.before.totalBids = 0 then 0 else d.share

/-! ### When it works -/

/-- No account is passed twice; the bidder signs; the receipt is this program's, names this reward, this epoch, its
    number and this bidder; the epoch is this reward's and is settled; the quote comes from the reward's own vault. -/
structure Call.Allowed (d : Call) : Prop where
  count : d.metas.length = Claim.count
  distinct : d.Distinct
  signed : d.bidder.signed
  writable : d.config.writable ∧ d.receipt.writable ∧ d.bidder.writable ∧ d.vault.writable
  config : IsRecord d.config.old d.pid Rec.Reward.size Rec.Reward.marker
  epoch : IsRecord d.epoch.old d.pid Rec.Epoch.size Rec.Epoch.marker ∧
    d.epoch.before.cfg = d.config.key ∧ d.epoch.before.settled = 1
  receipt : IsRecord d.receipt.old d.pid Rec.Bid.size Rec.Bid.marker ∧
    d.receipt.before.cfg = d.config.key ∧ d.receipt.before.epochAcc = d.epoch.key ∧
    d.receipt.before.bidder = d.bidder.key ∧ d.receipt.before.epochId = d.epoch.before.epochId
  accounts : d.vault.key = d.config.before.quoteVault ∧ d.quoteMint.key = d.config.before.quoteMint ∧
    TokenProgramAllowed d.token.key
  vault : d.vault.old.lamports ≠ 0 ∧ d.vault.old.owner = d.token.key ∧ 165 ≤ d.vault.old.data.size
  /-- The bids and the reserve bid fit in 64 bits together, and the reward owes at least what is paid. -/
  owed : d.epoch.before.totalBids.toNat + d.epoch.before.virtBids.toNat < 2 ^ 64 ∧
    d.pay ≤ d.config.before.pendingClaims.toNat
  /-- The bidder can hold the receipt's lamports. -/
  room : d.bidder.old.lamports.toNat + d.receipt.old.lamports.toNat < 2 ^ 64

/-- What a payment needs of the instruction: the bidder's token account is writable, and the authority is
    `["rewm", config]` at the bump the config stores, an account of a possible size. -/
def Call.Grants (d : Call) : Prop := d.pay ≠ 0 →
  d.bidderTok.writable ∧
  LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes d.config.key⟩⟩,
    ⟨⟨[d.config.before.pdaBump]⟩⟩] d.pid d.authority.key = true ∧
  d.authority.old.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat

/-- What the token program asks of the vault, the mint and the bidder's token account for this `TransferChecked`. -/
def Call.TokensReady (d : Call) : Prop := d.pay ≠ 0 →
  SplTransferFacts d.vault.old d.quoteMint.old d.bidderTok.old d.quoteMint.key d.authority.key (UInt64.ofNat d.pay)
    d.config.before.quoteDecimals

/-- 1. Nothing else succeeds, also not with fewer or more than nine accounts. -/
def OnlyIf : Prop := (∀ d : Call, d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-- 2. -/
def Works : Prop := ∀ d : Call, d.Allowed → d.Grants → d.TokensReady → d.ok

/-! ### What it does -/

/-- 3. If the share is not zero, the program makes exactly one call: SPL Token's `TransferChecked` of the share from the
    vault to the bidder's token account, signed by the reward authority. Otherwise it makes no call. -/
def PaysTheShare : Prop := ∀ d : Call, d.ok →
  if d.pay = 0 then d.calls = []
  else ∃ made, d.calls = [made] ∧ made.Is d.token.key
    [(d.vault.key, true, false), (d.quoteMint.key, false, false), (d.bidderTok.key, true, false),
      (d.authority.key, false, true)]
    (CallRecord.transferCheckedData (UInt64.ofNat d.pay) d.config.before.quoteDecimals)

/-- 4. Exactly the share leaves the vault and arrives, in the reward's quote token, right after the instruction
    (`committed`: right after the instruction, before Solana removes accounts without lamports). `Transferred` also
    says what stays the same in both token accounts. -/
def TokensArrive : Prop := ∀ d : Call, d.ok → d.pay ≠ 0 →
  Transferred d.c d.committed d.quoteMint.key d.vault.key d.bidderTok.key d.authority.key (UInt64.ofNat d.pay)

/-- 5. What the reward still owes falls by exactly what is paid, and nothing else in the config changes. -/
def OwesLess : Prop := ∀ d : Call, d.ok →
  d.config.after =
    { d.config.before with pendingClaims := d.config.before.pendingClaims - UInt64.ofNat d.pay } ∧
  d.config.OnlyDataChanges ∧ IsRecord d.config.new d.pid Rec.Reward.size Rec.Reward.marker

/-- 6. The receipt is closed, and the bidder has got exactly the lamports it held. Apart from lamports the bidder's
    account is unchanged. -/
def ClosesTheReceipt : Prop := ∀ d : Call, d.ok →
  d.receipt.Closed ∧
  d.bidder.new.lamports.toNat = d.bidder.old.lamports.toNat + d.receipt.old.lamports.toNat ∧
  d.bidder.new = { d.bidder.old with lamports := d.bidder.new.lamports }

/-- 7. No other account changes, so not the epoch record. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.OnlyChanges ([d.config.key, d.receipt.key, d.bidder.key] ++
    if d.pay = 0 then [] else [d.vault.key, d.bidderTok.key])

def Promises : Prop :=
  OnlyIf ∧ Works ∧ PaysTheShare ∧ TokensArrive ∧ OwesLess ∧ ClosesTheReceipt ∧ NothingElseChanges

end Percolator.Reward.Audit.ClaimQuote
