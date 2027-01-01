import Percolator.Reward.Impl.Module
import Percolator.Reward.Records
import LeanSVM.Verify.BurnAccepted
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.DslPdaQueryCore

/-!
# Percolator.Reward.Audit.SettleEpoch

Op 3 `SettleEpoch`: once an epoch is over, anyone can settle it. The bidders together get `Q * B / (B + V)` of the pot
`Q` for their `B` tokens, where `V` is the epoch's reserve bid, and SPL Token burns the `B` tokens. The rest of the pot
stays in the quote vault, owed to nobody, and so is part of the next pot.

Accounts, exactly these: config, epoch, reward authority, escrow, target mint, token program. Data: `[3]`.

Nobody has to sign: anybody may settle an epoch that is over, so nobody can hold it back. An epoch without bids always
settles, whatever its reserve bid: nobody is owed anything and the whole pot is free for the next epoch.

Bids are taken up to slot `endSlot - 1`, and settling starts at slot `endSlot`: no slot allows both. The chain's clock
never goes back, so nobody can bid into a settled epoch.

Risk for bidders. All tokens bid are burned, also when they buy nothing: if `Q * B < B + V` the bidders together get 0,
and a bid `b` with `Q * b < B + V` gets 0 when it is claimed.

Settling needs the escrow to hold the `B` tokens. That the escrow always holds at least the bids of the open epoch is a
sentence over all instructions of this program, not one about `SettleEpoch`; without it the epoch could never be settled
and its pot would be stuck.

`pendingClaims` is what the bidders of settled epochs are owed and have not claimed: a settlement adds what it gives
them, each claim subtracts what it pays. Rounding of the claims leaves dust in it for good.

Two sums must fit in 64 bits (`Allowed.room`). The bids and the reserve bid do: `SubmitBid` refuses a bid with which
they would not. That what is owed plus the bidders' share also fits is no matter of one call: both are quote that the
vault holds, on a chain that the money sentences of `Audit/History.lean` cover (`NeverStuck`).

There is one predicate `Allowed`: every successful call meets it (1), and a call that meets it succeeds if the
instruction grants what the burn needs and the token accounts are ready (2). Then what the call does. When nothing was
bid, nothing is burned and no call is made; the authority's address is checked all the same. A refused call changes
nothing: the runtime ensures it.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.SettleEpoch
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Reward Percolator.Reward.Handlers

svm_call Call accounts Settle entry dispatch opcode 3 records config : Rec.Reward, epoch : Rec.Epoch

/-- What the bidders together get. -/
def Call.paid (d : Call) : Nat :=
  d.epoch.before.pot.toNat * d.epoch.before.totalBids.toNat /
    (d.epoch.before.totalBids.toNat + d.epoch.before.virtBids.toNat)

/-- The rate for the next epoch. If the bids cover the reserve bid: what this epoch cleared at, in tokens per million
    quote, never above twice the old rate. From a quarter of the reserve bid: the old rate. Below that: half.
    Never below the lowest rate of the reward. -/
def Call.newRate (d : Call) : Nat :=
  let pot := d.epoch.before.pot.toNat
  let bids := d.epoch.before.totalBids.toNat
  let reserve := d.epoch.before.virtBids.toNat
  let rate := d.config.before.rate.toNat
  let lowest := d.config.before.minRate.toNat
  if reserve ≤ bids ∧ 0 < bids ∧ 0 < pot then
    Nat.min (Nat.min MAX_RATE_E6.toNat (2 * rate)) (Nat.max lowest (bids * 1000000 / pot))
  else if 0 < bids ∧ (reserve + 3) / 4 ≤ bids then (if rate < lowest then lowest else Nat.min MAX_RATE_E6.toNat rate)
  else Nat.max lowest (rate / 2)

/-! ### When it works -/

/-- No account is passed twice; the reward is open with this epoch, which is this reward's, not settled and over; the
    escrow and the mint are the reward's; the token program is SPL Token; the authority is `["rewm", config]`. -/
structure Call.Allowed (d : Call) : Prop where
  count : d.metas.length = Settle.count
  distinct : d.Distinct
  writable : d.config.writable ∧ d.epoch.writable ∧ d.escrow.writable
  config : IsRecord d.config.old d.pid Rec.Reward.size Rec.Reward.marker ∧
    0 < d.config.before.activeQuote.toNat ∧ d.config.before.activeEpochAcc = d.epoch.key
  epoch : IsRecord d.epoch.old d.pid Rec.Epoch.size Rec.Epoch.marker ∧ d.epoch.before.cfg = d.config.key ∧
    d.epoch.before.settled = 0 ∧ d.epoch.before.endSlot.toNat ≤ d.c.slot.toNat
  accounts : d.escrow.key = d.config.before.targetEscrow ∧ d.mint.key = d.config.before.targetMint ∧
    d.token.key = splTokenProgId
  escrow : d.escrow.old.lamports ≠ 0 ∧ d.escrow.old.owner = splTokenProgId ∧ 165 ≤ d.escrow.old.data.size
  /-- When tokens were bid, the mint has lamports: a mint without them would be gone after the transaction. -/
  mintLive : d.epoch.before.totalBids ≠ 0 → d.mint.old.lamports ≠ 0
  authority : LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩,
    ⟨⟨pubkeyToBytes d.config.key⟩⟩, ⟨⟨[d.config.before.pdaBump]⟩⟩] d.pid d.authority.key = true
  /-- The bids with the reserve bid, and what is owed, stay within 64 bits. -/
  room : d.epoch.before.totalBids.toNat + d.epoch.before.virtBids.toNat < 2 ^ 64 ∧
    d.config.before.pendingClaims.toNat + d.paid < 2 ^ 64

/-- What a burn needs of the instruction: the mint is writable, and neither it nor the escrow is a program. -/
def Call.Grants (d : Call) : Prop := d.epoch.before.totalBids ≠ 0 →
  d.mint.writable ∧ d.mint.old.executable = false ∧ d.escrow.old.executable = false

/-- What the token program asks of the escrow and the mint for this `Burn`. -/
def Call.TokensReady (d : Call) : Prop := d.epoch.before.totalBids ≠ 0 →
  SplBurn.BurnReady d.c d.escrow.key d.mint.key d.authority.key d.epoch.before.totalBids

/-- 1. Nothing else succeeds. -/
def OnlyIf : Prop := ∀ d : Call, d.ok → d.Allowed

/-- 2. -/
def Works : Prop := ∀ d : Call, d.Allowed → d.Grants → d.TokensReady → d.ok

/-! ### What it does -/

/-- 3. The bidders are owed their part of the pot, and no more than the pot. -/
def PotIsShared : Prop := ∀ d : Call, d.ok →
  d.epoch.after.quotePaid.toNat = d.paid ∧
  d.config.after.pendingClaims.toNat = d.config.before.pendingClaims.toNat + d.paid ∧
  d.paid ≤ d.epoch.before.pot.toNat

/-- 4. If tokens were bid, the program makes exactly one call: SPL Token's `Burn` of all of them from the escrow,
    signed by the reward authority. Otherwise it makes no call. -/
def BurnsTheBids : Prop := ∀ d : Call, d.ok →
  if d.epoch.before.totalBids = 0 then d.calls = []
  else ∃ made, d.calls = [made] ∧ made.Is d.token.key
    [(d.escrow.key, true, false), (d.mint.key, true, false), (d.authority.key, false, true)]
    (8 :: u64ToLeBytes d.epoch.before.totalBids)

/-- 5. All the tokens bid leave the escrow and the supply. -/
def TokensAreBurned : Prop := ∀ d : Call, d.ok → d.epoch.before.totalBids ≠ 0 →
  Burned d.c d.after d.mint.key d.escrow.key d.authority.key d.epoch.before.totalBids

/-- 6. The epoch becomes settled, and records what the bidders are owed. -/
def SettlesTheEpoch : Prop := ∀ d : Call, d.ok →
  d.epoch.after =
    { d.epoch.before with settled := 1, reserved := 0, reserved2 := 0, quotePaid := UInt64.ofNat d.paid } ∧
  d.epoch.OnlyDataChanges ∧ IsRecord d.epoch.new d.pid Rec.Epoch.size Rec.Epoch.marker

/-- 7. The next epoch's rate is the one above. From a rate within its bounds it stays within them, and it never more
    than doubles. -/
def SetsTheNextRate : Prop := ∀ d : Call, d.ok →
  d.config.after.rate.toNat = d.newRate ∧
  (d.config.before.minRate.toNat ≤ d.config.before.rate.toNat → d.config.before.rate.toNat ≤ MAX_RATE_E6.toNat →
    d.config.before.minRate.toNat ≤ d.newRate ∧ d.newRate ≤ MAX_RATE_E6.toNat ∧
      d.newRate ≤ 2 * d.config.before.rate.toNat)

/-- 8. Of the config only the rate, the open pot and what is owed change. No account changes other than the config, the
    epoch and, when tokens were bid, the escrow and the mint. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.config.after = { d.config.before with
    rate := d.config.after.rate, activeQuote := 0,
    pendingClaims := d.config.after.pendingClaims } ∧
  d.config.OnlyDataChanges ∧ IsRecord d.config.new d.pid Rec.Reward.size Rec.Reward.marker ∧
  d.OnlyChanges ([d.config.key, d.epoch.key] ++
    if d.epoch.before.totalBids = 0 then [] else [d.escrow.key, d.mint.key])

def Promises : Prop :=
  OnlyIf ∧ Works ∧ PotIsShared ∧ BurnsTheBids ∧ TokensAreBurned ∧ SettlesTheEpoch ∧ SetsTheNextRate ∧
  NothingElseChanges

end Percolator.Reward.Audit.SettleEpoch
