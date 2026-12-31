import Percolator.Reward.Audit.StartEpoch
import Percolator.Reward.Audit.Collect
import Percolator.Reward.Audit.SettleEpoch
import Percolator.Reward.Audit.ClaimQuote
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.CallTokens
import LeanSVM.Verify.TransactionStepWhere

/-!
# Percolator.Reward.Audit.History

**What you have won at auction stays in the vault until you claim it.** The one
exception: if the quote token has a freeze authority, its issuer can freeze the vault, and while it is frozen nobody is paid; the claims
stay. Of the core program that a reward records, sentences 5 to 8 assume one thing, as of every program that is called:
the token rule of `MoneyStep`. The others assume nothing of it beyond Solana's own rules.

The recorded core program decides what the market pays and when the market is over. A last pot smaller than the smallest
batch then goes to the first bid without a reserve price.

What holds of a reward after any history of the deployed program: any number of transactions, of this and of other
programs, and the passing of time, starting on a chain on which the program owns nothing.

Two premises are about which program this one is: not SPL Token and not the System program.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Reward Percolator.Reward.Handlers
open Percolator.Reward.Audit

local notation "entry" => Percolator.Reward.Handlers.dispatch

def rewardAt (c : Chain) (k : Pubkey) : Rec.Reward := Rec.Reward.readBytes (c.acctOrEmpty k).data

def IsReward (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Rec.Reward.size Rec.Reward.marker

def epochAt (c : Chain) (k : Pubkey) : Rec.Epoch := Rec.Epoch.readBytes (c.acctOrEmpty k).data
def bidAt (c : Chain) (k : Pubkey) : Rec.Bid := Rec.Bid.readBytes (c.acctOrEmpty k).data

def IsEpochOf (c : Chain) (pid cfg e : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty e) pid Rec.Epoch.size Rec.Epoch.marker ∧ (epochAt c e).cfg = cfg
/-- An open receipt of the reward `cfg` for the epoch `e`. A claim closes it. -/
def IsReceiptOf (c : Chain) (pid cfg e r : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty r) pid Rec.Bid.size Rec.Bid.marker ∧ (bidAt c r).cfg = cfg ∧ (bidAt c r).epochAcc = e
/-- The bids that the receipts `rs` say. -/
def said (c : Chain) (rs : List Pubkey) : Nat := (rs.map fun r => (bidAt c r).amount.toNat).sum

/-- What the receipt `r` is owed in its epoch: its part of the pot, by its bid against all bids and the reserve bid. -/
def share (c : Chain) (r : Pubkey) : Nat :=
  let bid := bidAt c r
  let epoch := epochAt c bid.epochAcc
  epoch.pot.toNat * bid.amount.toNat / (epoch.totalBids.toNat + epoch.virtBids.toNat)

/-- `c` is a chain that the deployed program can be in, from a chain on which it owned nothing. -/
def Began (dep : Deployment) (c : Chain) : Prop :=
  dep.entrypoint = entry ∧ dep.progId ≠ systemProgId ∧ dep.progId ≠ splTokenProgId ∧
  ∃ c₀ history, (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) ∧ HistoryPath (EntryStep dep) c₀ history c

/-- 1. A reward stays, and of its record only the current epoch, the rate, the open epoch's quote and the claims not
    yet paid ever change. So the lowest rate never changes. -/
def RewardFixed : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg : Pubkey),
  Began dep c → HistoryPath (EntryStep dep) c history c' → IsReward c dep.progId cfg →
  IsReward c' dep.progId cfg ∧
  rewardAt c' cfg = { rewardAt c cfg with
    activeEpochAcc := (rewardAt c' cfg).activeEpochAcc, rate := (rewardAt c' cfg).rate,
    activeEpochId := (rewardAt c' cfg).activeEpochId, activeQuote := (rewardAt c' cfg).activeQuote,
    pendingClaims := (rewardAt c' cfg).pendingClaims }

/-- 2. The Core never gets the escrow: in no position of the call of a `Collect` is one of the accounts the reward's
    escrow. -/
def EscrowNeverHanded : Prop := ∀ (dep : Deployment) (d : Collect.Call), Began dep d.c → d.pid = dep.progId →
  IsReward d.c dep.progId d.config.key → d.ok →
  ∀ call ∈ d.calls, ∀ writable signer : Bool,
    ¬ call.hasAccount (rewardAt d.c d.config.key).targetEscrow writable signer

/-- 3. The open receipts of an epoch never say more than the epoch counted. An epoch that is not settled is the current
    one, its receipts add up exactly, and they fit in 64 bits with the reserve bid. -/
def BidsCounted : Prop := ∀ (dep : Deployment) (c : Chain) (cfg e : Pubkey), Began dep c →
  IsReward c dep.progId cfg → IsEpochOf c dep.progId cfg e →
  (∀ rs : List Pubkey, rs.Nodup → (∀ r ∈ rs, IsReceiptOf c dep.progId cfg e r) →
    said c rs ≤ (epochAt c e).totalBids.toNat) ∧
  ((epochAt c e).settled = 0 → (rewardAt c cfg).activeEpochAcc = e ∧
    (∃ rs : List Pubkey, rs.Nodup ∧ (∀ r, r ∈ rs ↔ IsReceiptOf c dep.progId cfg e r) ∧
      said c rs = (epochAt c e).totalBids.toNat) ∧
    (epochAt c e).totalBids.toNat + (epochAt c e).virtBids.toNat < 2 ^ 64)

/-- 4. All the open receipts of settled epochs of a reward together are owed no more than the reward records. -/
def SharesCovered : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Began dep c →
  IsReward c dep.progId cfg → ∀ rs : List Pubkey, rs.Nodup →
  (∀ r ∈ rs, ∃ e, IsReceiptOf c dep.progId cfg e r ∧ IsEpochOf c dep.progId cfg e ∧ (epochAt c e).settled = 1) →
  (rs.map (share c)).sum ≤ (rewardAt c cfg).pendingClaims.toNat

/-! ### The money

For these, one thing is assumed of what other programs do when this one calls them, and the Core that the reward names is
one of them. From a token account that they may write they take nothing, and they change neither who may take from it nor
whether it is frozen, unless its authority signs, or somebody whom the authority allowed.

The token rule includes that nobody freezes a token account. A quote mint like USDC has a freeze authority: a frozen
vault cannot pay, and the sentences from here on say nothing about that. -/

/-- An instruction in which every program that is called obeys the token program's signature rule. -/
def MoneyStep (dep : Deployment) (cfg : Pubkey) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  EntryStepWhere dep (fun cpi _ => CalleeKeepsTokenRule dep cpi) c e c'

/-- Like `Began`, by a history of such instructions. -/
def Backed (dep : Deployment) (cfg : Pubkey) (c : Chain) : Prop :=
  dep.entrypoint = entry ∧ dep.progId ≠ systemProgId ∧ dep.progId ≠ splTokenProgId ∧
  ∃ c₀ history, (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) ∧ HistoryPath (MoneyStep dep cfg) c₀ history c

/-- Nobody outside the program signs for one of its addresses. -/
def ProgramAddresses (dep : Deployment) : Prop := ∀ (seeds : List ByteArray) (k : Pubkey),
  LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes seeds dep.progId k = true →
    dep.isProgPda k ∧ dep.isOffCurve k ∧ ¬ dep.pdaSigns k

/-- `k` is the reward authority of the reward `g`: the program's address for `["rewm", g]`. -/
def IsAuthority (c : Chain) (pid g k : Pubkey) : Prop := LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes
  [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes g⟩⟩, ⟨⟨[(rewardAt c g).pdaBump]⟩⟩] pid k = true

/-- ASSUMED: no two rewards on the chain have the same authority address, and the authority address of `cfg` is not the
claim address of any reward on the chain, which `Collect` signs for (either would be a SHA-256 collision). -/
def OwnAuthority (c : Chain) (pid cfg : Pubkey) : Prop :=
  (∀ g k, IsReward c pid g → IsAuthority c pid g k → IsAuthority c pid cfg k → g = cfg) ∧
  ∀ g k, IsReward c pid g → IsAuthority c pid cfg k →
    ¬ AtCanonical (u32ToLeBytes TAG_REW_CLAIM ++ pubkeyToBytes g) pid k

def escrowHolds (c : Chain) (cfg : Pubkey) : Nat := (c.acctOrEmpty (rewardAt c cfg).targetEscrow).splAmount.toNat
def vaultHolds (c : Chain) (cfg : Pubkey) : Nat := (c.acctOrEmpty (rewardAt c cfg).quoteVault).splAmount.toNat

/-- 5. The pot that is shown and all that is owed are really in the quote vault. -/
def VaultCoversDebts : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Backed dep cfg c →
  ProgramAddresses dep → IsReward c dep.progId cfg → OwnAuthority c dep.progId cfg →
  (rewardAt c cfg).pendingClaims.toNat + (rewardAt c cfg).activeQuote.toNat ≤
    vaultHolds c cfg

/-- 6. While an epoch is not settled, the escrow holds all the tokens bid in it. -/
def EscrowHoldsBids : Prop := ∀ (dep : Deployment) (c : Chain) (cfg e : Pubkey), Backed dep cfg c →
  ProgramAddresses dep → IsReward c dep.progId cfg → OwnAuthority c dep.progId cfg → IsEpochOf c dep.progId cfg e →
  (epochAt c e).settled = 0 → (epochAt c e).totalBids.toNat ≤ escrowHolds c cfg

/-- 7. An epoch that is over can be settled, by anybody: `SettleEpoch` of the running epoch with the reward's escrow,
    mint and authority succeeds, granted what the burn needs. `TokensReady` asks that neither token account is frozen
    and that the burn fits the balance and the supply. -/
def NeverStuck : Prop := ∀ (dep : Deployment) (d : SettleEpoch.Call), Backed dep d.config.key d.c →
  ProgramAddresses dep → d.pid = dep.progId → IsReward d.c dep.progId d.config.key →
  OwnAuthority d.c dep.progId d.config.key → d.config.before.activeQuote ≠ 0 →
  d.config.before.activeEpochAcc = d.epoch.key → d.epoch.before.endSlot.toNat ≤ d.c.slot.toNat →
  d.metas.length = Settle.count → d.Distinct → d.config.writable ∧ d.epoch.writable ∧ d.escrow.writable →
  d.escrow.key = d.config.before.targetEscrow → d.mint.key = d.config.before.targetMint →
  d.token.key = splTokenProgId →
  LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes d.config.key⟩⟩,
    ⟨⟨[d.config.before.pdaBump]⟩⟩] d.pid d.authority.key = true →
  (d.epoch.before.totalBids ≠ 0 → d.mint.old.lamports ≠ 0) → d.Grants → d.TokensReady → d.ok

/-- 8. A bidder can always collect: `ClaimQuote` of an open receipt of a settled epoch, signed by its bidder, with the
    reward's quote vault and mint, succeeds. `TokensReady` asks what the token program does of the three accounts.
    That the vault holds the payment is proved, not assumed: only the rest of `TokensReady` is asked, once it does. -/
def ClaimNeverStuck : Prop := ∀ (dep : Deployment) (d : ClaimQuote.Call), Backed dep d.config.key d.c →
  ProgramAddresses dep → d.pid = dep.progId → IsReward d.c dep.progId d.config.key →
  OwnAuthority d.c dep.progId d.config.key → IsEpochOf d.c dep.progId d.config.key d.epoch.key →
  d.epoch.before.settled = 1 → IsReceiptOf d.c dep.progId d.config.key d.epoch.key d.receipt.key →
  d.receipt.before.bidder = d.bidder.key → d.metas.length = Claim.count → d.Distinct → d.bidder.signed →
  d.config.writable ∧ d.receipt.writable ∧ d.bidder.writable ∧ d.vault.writable →
  d.vault.key = d.config.before.quoteVault → d.quoteMint.key = d.config.before.quoteMint →
  d.token.key = splTokenProgId → d.bidder.old.lamports.toNat + d.receipt.old.lamports.toNat < 2 ^ 64 →
  d.Grants → (d.pay ≤ d.vault.old.splAmount.toNat → d.TokensReady) → d.ok

/-! ### Claims -/

/-- 9. A settled epoch never changes again, whatever runs: its record stays as it is, the pot included. -/
def SettledEpochStays : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg e : Pubkey),
  Began dep c → HistoryPath (EntryStep dep) c history c' → IsEpochOf c dep.progId cfg e → (epochAt c e).settled = 1 →
  IsEpochOf c' dep.progId cfg e ∧ epochAt c' e = epochAt c e

/-- 10. All claims of one epoch together are paid at most that epoch's pot, over any history from a chain on which the
    program owns nothing. `ds` are claims that succeeded on the epoch `e`, in the order in which they ran. -/
def ClaimsWithinPot : Prop := ∀ (dep : Deployment) (c₀ c' : Chain) (ds : List ClaimQuote.Call) (e : Pubkey),
  dep.entrypoint = entry → dep.progId ≠ systemProgId → dep.progId ≠ splTokenProgId →
  (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) → InRow dep c₀ ds c' → (∀ d ∈ ds, d.ok ∧ d.epoch.key = e) →
  (ds.map ClaimQuote.Call.pay).sum ≤ (epochAt c' e).pot.toNat

/-- 11. The reserve rate of every reward is always within the reward's own lowest rate and 10^12. -/
def RateStaysInBounds : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Began dep c →
  IsReward c dep.progId cfg →
  (rewardAt c cfg).minRate.toNat ≤ (rewardAt c cfg).rate.toNat ∧ (rewardAt c cfg).rate.toNat ≤ MAX_RATE_E6.toNat

def Promises : Prop :=
  RewardFixed ∧ EscrowNeverHanded ∧ BidsCounted ∧ SharesCovered ∧ VaultCoversDebts ∧ EscrowHoldsBids ∧ NeverStuck ∧
    ClaimNeverStuck ∧ SettledEpochStays ∧ ClaimsWithinPot ∧ RateStaysInBounds

end Percolator.Reward.Audit.History
