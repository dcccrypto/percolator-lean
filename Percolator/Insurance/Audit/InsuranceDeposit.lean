import LeanSVM.Verify.HandlerMeets
import Percolator.Insurance.Audit.InsuranceWithdraw

/-! Promises of Op 1 `Deposit`.

WARNING: while the market has lent out insurance money, an insurance pool takes no deposit. It takes them again once the
money is repaid, which happens when losing portfolios are refreshed. Anybody can do that.

WARNING: a pool can name any program as Core, and this promise cannot tell a real one from a false one. Look at
`percolatorProg` and at the market's insurance or buffer key before you pay in.

WARNING: a pool whose share is worth less than a thousandth of a unit takes no deposit (`total ≤ 1000 * cash`). Only a
buffer pool that paid large losses gets there: an insurance pool's share never loses value while its market is not
resolved (`ShareValue`, 1). It takes deposits again when holders forfeit their worthless shares (`Forfeit`), or somebody
pays the market's buffer directly (Core's `DepositBuffer`; that money goes to the holders).

Data after the first 17 bytes is ignored.
-/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule
open Percolator.InsuranceModule.Rec (Pool Receipt)

svm_call Deposit accounts InsuranceModule.Deposit entry InsuranceModule.dispatch opcode 1
  records pool : Pool, receipt : Receipt, mkt : Percolator.Rec.Market

namespace Deposit
variable (d : Deposit)
/-- What you pay, and the least number of shares that you accept for it. -/
def amount : Nat := (byteArrayReadU64 d.ix 1).toNat
def least : Nat := (byteArrayReadU64 d.ix 9).toNat
def total : Nat := d.pool.before.totalShares.toNat
/-- The cash of this pool that is in the market: its insurance (kind 0) or its buffer. -/
def cash : Nat := (if d.pool.before.poolKind = 0 then d.mkt.before.insurance else d.mkt.before.buffer).toNat
/-- The new shares: pro rata, rounded down. The first depositor gets one for each unit, less 1000. -/
def minted : Nat := if d.total = 0 then d.amount - 1000 else d.amount * d.total / d.cash
/-- The pool's new total. The first deposit locks 1000 shares, and one for each unit of cash that was there before. -/
def newTotal : Nat := if d.total = 0 then d.cash + d.amount else d.total + d.minted
/-- The new shares' part of the cash, once `amount` has arrived there. -/
def worth : Nat := d.minted * (d.cash + d.amount) / d.newTotal

/-- The receipt is not in use yet: an account of this program with no mark, no shares and no request. It signs, so
    nobody can take an account that somebody else made. -/
def FirstUse : Prop :=
  let r := d.receipt.before
  byteArrayReadU32 d.receipt.old.data 0 = 0 ∧ d.receipt.signed ∧ r.shares = 0 ∧ r.pendingWithdrawShares = 0 ∧
  r.withdrawUnlockSlot = 0 ∧ r.exitCapPayout = 0

/-- The receipt is in use, for this pool and this owner. -/
def InUse : Prop :=
  byteArrayReadU32 d.receipt.old.data 0 = Receipt.marker ∧ d.receipt.before.pool = d.pool.key ∧
  d.receipt.before.owner = d.owner.key

/-- The call is well formed: ten different accounts, writable where needed, and the owner signed. They belong
    together, and Core is another program. The token program is `poolTokenProg`: SPL Token only, no Token-2022. -/
def WellFormed : Prop :=
  d.metas.length = 10 ∧ 17 ≤ d.ix.size ∧ d.Distinct ∧ d.owner.signed ∧
  (d.receipt.old.lamports ≠ 0 ∧ d.receipt.old.owner = d.pid ∧ d.receipt.old.data.size = Receipt.size.toNat) ∧
  (d.FirstUse ∨ d.InUse) ∧
  (IsRecord d.pool.old d.pid Pool.size Pool.marker ∧ d.pool.before.dex = d.dex.key ∧
    d.pool.before.market = d.mkt.key ∧ d.pool.before.quoteMint = d.mint.key ∧
    d.pool.before.percolatorProg = d.core.key ∧ d.core.key ≠ d.pid) ∧
  (d.pool.writable ∧ d.receipt.writable ∧ d.dex.writable ∧ d.mkt.writable ∧ d.src.writable ∧ d.vault.writable) ∧
  d.token.key = poolTokenProg

/-- The pool's market is there and active: not closed, and not replaced by a new one at the same address. For an
    insurance pool, no insurance cash is lent out. -/
def MarketTakesMoney : Prop :=
  d.mkt.old.lamports ≠ 0 ∧ IsMarketOf d.pool.before d.mkt ∧ d.mkt.before.status = STATUS_ACTIVE ∧
  (d.pool.before.poolKind = 0 → d.mkt.before.insFronted = 0)

/-- Who may deposit, and when. You get at least one share, and at least the least that you named. The new totals fit in
    64 bits. A share is not worth less than a thousandth of a unit. (A pool whose cash is all gone, but not its shares,
    takes no deposit: `minted` is 0 then.) -/
def Allowed : Prop :=
  d.WellFormed ∧ d.MarketTakesMoney ∧ 0 < d.minted ∧ d.least ≤ d.minted ∧ d.newTotal < 2 ^ 64 ∧
  d.receipt.before.shares.toNat + d.minted < 2 ^ 64 ∧ d.total ≤ 1000 * d.cash

/-- What Core is asked: the accounts (writable, signer) and the data. Only the owner signs. -/
def asked : List (Pubkey × Bool × Bool) :=
  [(d.dex.key, true, false), (d.mkt.key, true, false), (d.owner.key, false, true), (d.src.key, true, false),
   (d.mint.key, false, false), (d.vault.key, true, false), (d.token.key, false, false)]
def request : List UInt8 :=
  (if d.pool.before.poolKind = 0 then 8 else 24) :: u64ToLeBytes (byteArrayReadU64 d.ix 1)

/-- The kind of the pool: its money is the market's insurance or its buffer. -/
def kind : PoolKind := if d.pool.before.poolKind = 0 then .insurance else .buffer

/-- The program that the pool names as Core runs Percolator Core, and what it writes comes back. This is about what is
    deployed, so it is assumed. -/
def CoreIsDeployed : Prop := Deployed d.core.key Percolator.Core.program d.cpi d.linked

/-- Core accepts this payment. When it asks, the pool and the receipt have their new data, of the same length, and
    everything else is as it was. The accounts that Core may write to are not programs. -/
def CoreAccepts : Prop :=
  (∀ a ∈ [d.dex.old, d.mkt.old, d.src.old, d.vault.old], a.executable = false) ∧
  ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
    (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
      (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
    Accepts d.cpi d.core.key d.request d.asked c₁
end Deposit

/-- 1. A deposit succeeds only when it is allowed. When it is allowed and Core accepts, it succeeds. -/
def Deposit.OnlyAndAlwaysIfAllowed : Prop := Deposit.ExactlyThisManyAccounts ∧
  ∀ d : Deposit, (d.ok → d.Allowed) ∧ (d.Allowed → d.CoreAccepts → d.ok)

/-- 2. The only call is one to Core, which accepted it: move exactly `amount` from the source to a different vault
    account, for this market. Opcode 8 pays into the insurance and 24 into the buffer. Only the owner signs. That the
    money then arrives is not said here: this holds for any program in Core's place, also one that moves nothing. With
    the real Core it arrives (7). -/
def Deposit.AsksCoreForPayment : Prop := ∀ d : Deposit, d.ok → d.src.key ≠ d.vault.key ∧
  ∃ made, d.calls = [made] ∧ made.Is d.core.key d.asked d.request

/-- 3. The pool's total grows to match the new shares. Nothing else of the pool changes, and it is still a pool. -/
def Deposit.PoolHasMore : Prop := ∀ d : Deposit, d.ok →
  d.pool.after = { d.pool.before with totalShares := d.pool.after.totalShares } ∧
  d.pool.after.totalShares.toNat = d.newTotal ∧
  d.pool.OnlyDataChanges ∧ IsRecord d.pool.new d.pid Pool.size Pool.marker

/-- 4. The receipt belongs to the owner and this pool, and holds the new shares on top of its old ones. The waiting time
    restarts, also for the shares it already held. A queued withdrawal stays as it was. `minShares` can only go down
    here, unless the receipt was empty. -/
def Deposit.ReceiptHasMore : Prop := ∀ d : Deposit, d.ok →
  let old := d.receipt.before
  let new := d.receipt.after
  new = { old with
    pool := d.pool.key, owner := d.owner.key, shares := new.shares, lastDepositSlot := d.c.slot, startSlot := d.c.slot
    minShares := if old.shares = 0 then new.shares else min old.minShares new.shares } ∧
  new.shares.toNat = old.shares.toNat + d.minted ∧
  d.receipt.OnlyDataChanges ∧ IsRecord d.receipt.new d.pid Receipt.size Receipt.marker

/-- 5. Valued pro rata at once, the new shares are never worth more than was paid, and the price of an old share does
    not fall. The first depositor gives up 1000. A later one loses only rounding: less than one unit plus the cash for
    one share. This assumes that `amount` arrives in the market, as it does with the real Core (7). -/
def Deposit.OnlyRoundingIsLost : Prop := ∀ d : Deposit, d.ok →
  d.worth ≤ d.amount ∧ (d.total = 0 → d.worth + 1000 = d.amount) ∧
  (d.total ≠ 0 → d.cash * d.newTotal ≤ (d.cash + d.amount) * d.total ∧
    (d.amount - d.worth) * d.newTotal < d.newTotal + d.cash)

/-- 6. No other account of this program loses anything: its data and owner stay, and it has no fewer lamports. (A called
    program may give lamports to an account that you pass to it.) -/
def Deposit.NothingElseOfOurs : Prop := ∀ (d : Deposit) k, d.ok → k ≠ d.pool.key → k ≠ d.receipt.key →
  let old := d.c.acctOrEmpty k
  let new := d.committed.acctOrEmpty k
  old.owner = d.pid → new = { old with lamports := new.lamports } ∧ old.lamports ≤ new.lamports

/-- 7. If Core is the real one, the money arrives: exactly `amount` leaves your token account for the vault of the
    dex, the market's insurance or buffer, by the kind of the pool, is that much larger, and the rest of the market is
    the same, also what is lent out. `committed` is the chain right after the instruction. -/
def Deposit.TheMoneyArrives : Prop := ∀ d : Deposit, d.ok → d.CoreIsDeployed →
  d.vault.key = (Percolator.Rec.Dex.readBytes d.dex.old.data).vaultPda ∧
  Transferred d.c d.committed d.pool.before.quoteMint d.src.key d.vault.key d.owner.key (UInt64.ofNat d.amount) ∧
  cashIn d.kind (Percolator.Core.Audit.marketAt d.committed d.mkt.key) = d.cash + d.amount ∧
  OnlyCashChanges d.kind d.mkt.before (Percolator.Core.Audit.marketAt d.committed d.mkt.key)

/-- 8. There are examples that work: into an insurance pool that has shares, with a receipt in use, and a first deposit
    into a buffer pool with an unused receipt. And for both kinds one with the real Core. -/
def Deposit.SomeCallSucceeds : Prop :=
  (∃ d : Deposit, d.ok ∧ d.pool.before.poolKind = 0 ∧ d.total ≠ 0 ∧ d.InUse) ∧
  (∃ d : Deposit, d.ok ∧ d.pool.before.poolKind = 1 ∧ d.total = 0 ∧ d.FirstUse) ∧
  ∀ kind, ∃ d : Deposit, d.ok ∧ d.kind = kind ∧ d.CoreIsDeployed
/-- 9. A pool that losses have closed opens again. There is a buffer pool that refuses a deposit although all else is in
    order, in which a holder forfeits their worthless shares, and which then takes it. (`shut` and `again` are the same
    deposit before and after.) -/
def Deposit.OpensAgain : Prop := ∃ (f : Forfeit) (shut again : Deposit), f.ok ∧
  shut.pool.before = f.pool.before ∧ shut.mkt.before = f.mkt.before ∧
  shut.WellFormed ∧ shut.MarketTakesMoney ∧ 0 < shut.minted ∧ ¬ shut.ok ∧
  again.pool.before = f.pool.after ∧ again.mkt.before = f.mkt.before ∧ again.ok

/-- 10. A deposit never pushes the pool below the floor: once `amount` has arrived, `newTotal ≤ 1000 * (cash + amount)`. -/
def Deposit.StaysAboveFloor : Prop := ∀ d : Deposit, d.ok → d.newTotal ≤ 1000 * (d.cash + d.amount)

def Deposit.Promises : Prop :=
  OnlyAndAlwaysIfAllowed ∧ AsksCoreForPayment ∧ PoolHasMore ∧ ReceiptHasMore ∧ OnlyRoundingIsLost ∧
  NothingElseOfOurs ∧ TheMoneyArrives ∧ SomeCallSucceeds ∧ OpensAgain ∧ StaysAboveFloor
end Percolator.Insurance.Audit
