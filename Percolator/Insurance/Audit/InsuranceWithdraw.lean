import LeanSVM.Verify.CalleeAnswers
import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.TokenWords
import Percolator.Core.Audit.Accounts
import Percolator.Core.Audit.Payment
import Percolator.Core.Program
import Percolator.Insurance.Audit.InsuranceClose
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceInitPool
import Percolator.Insurance.Audit.InsuranceRequest

/-!
# Insurance Op 2 and Op 8 `Withdraw`

You give up shares and are paid their part of the cash that is in the market now: its insurance (op 2) or its buffer
(op 8). In a pool with a waiting time for withdrawals, request the shares first (`InsuranceRequest`).
Accounts: pool (writable), receipt (writable), owner (signs), dex, market (writable), receiving token account
(writable), mint, vault (writable), token program, core program.
Data: `[op, shares : u64, least : u64]`. Data after the first 17 bytes is ignored.

**WARNING.** Money that the market has lent to winners at this moment is not counted. By leaving you give up your part
of it, also if it comes back later. So name the least that you accept: if it would be less, you are refused, and can
leave when the money is repaid. It is repaid when losing portfolios are refreshed. Anybody can do that, also in the same
transaction before the withdrawal. What a loser can never repay is written off when the market is resolved.

**WARNING.** A waiting payout can shrink until you are paid, and you cannot stop it. In an insurance pool: when a
winner is paid and the losers have not paid yet, the market lends insurance. Anybody can cause that by refreshing the
winner (Core's Op 10), and trades can too. The market's limit `maxFrontBps` says how much it may lend: with 5000 a
loan leaves at least half of a share's value in cash, with 0 nothing is lent, with 10000 all of it can be lent
(`ShareValue`, 7). The loan returns to the insurance when the losers pay, and who has cancelled the request keeps the
share of it. In a buffer pool, broke positions can cost all of the buffer.

Lent money does not lock you in, unless all of the insurance is lent, or so much that your part is less than one unit:
otherwise you can always leave with your part of the rest (7).

**WARNING.** The pool accepts any program as Core. Only 1b and 8 are about the real one. And the receiving account
need not be yours: check it before you sign.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule
open Percolator.InsuranceModule.Rec (Pool Receipt)

svm_call Withdraw (kind : PoolKind) accounts InsuranceModule.Withdraw entry InsuranceModule.dispatch
  opcode kind.withdrawOp
  records pool : Pool, receipt : Receipt, mkt : Percolator.Rec.Market

/-- The cash that a market holds for this kind of pool. -/
def cashIn (kind : PoolKind) (m : Percolator.Rec.Market) : Nat :=
  match kind with | .insurance => m.insurance.toNat | .buffer => m.buffer.toNat

/-- The key that a market names for this kind of pool. -/
def keyIn (kind : PoolKind) (m : Percolator.Rec.Market) : Pubkey :=
  match kind with | .insurance => m.insuranceAuth | .buffer => m.bufferAuth

/-- Of the market only this cash is different. -/
def OnlyCashChanges (kind : PoolKind) (old new : Percolator.Rec.Market) : Prop :=
  match kind with
  | .insurance => new = { old with insurance := new.insurance }
  | .buffer => new = { old with buffer := new.buffer }

namespace Withdraw
variable {kind : PoolKind} (d : Withdraw kind)
/-- The shares that you give up, and the least that you accept for them. -/
def shares : Nat := (byteArrayReadU64 d.ix 1).toNat
def least : Nat := (byteArrayReadU64 d.ix 9).toNat
def total : Nat := d.pool.before.totalShares.toNat
def requested : Nat := d.receipt.before.pendingWithdrawShares.toNat
/-- A pool with a waiting time for withdrawals pays only requested shares. -/
def waits : Prop := d.pool.before.withdrawDelaySlots ≠ 0
instance : Decidable d.waits := inferInstanceAs (Decidable (_ ≠ _))
def cash : Nat := cashIn kind d.mkt.before
/-- The market is resolved: no loss can come any more, and nobody can deposit any more. -/
def ended : Prop := d.mkt.before.status = STATUS_RESOLVED
instance : Decidable d.ended := inferInstanceAs (Decidable (_ = _))
/-- Your shares' part of the cash, rounded down. After a request: never more than the same part of the limit that the
    request fixed, as long as the market is not resolved. -/
def payout : Nat :=
  let part := d.shares * d.cash / d.total
  if d.waits ∧ ¬ d.ended then min part (d.shares * d.receipt.before.exitCapPayout.toNat / d.requested) else part

/-- The pool signs with its own address, made of its kind, its market and its two waiting times. -/
def PoolCanSign : Prop :=
  let p := d.pool.before
  DslPdaExt.IsProgramAddress (u32ToLeBytes kind.tag ++ pubkeyToBytes p.market ++ u64ToLeBytes p.cooldownSlots ++
    u64ToLeBytes p.withdrawDelaySlots) p.bump d.pid d.pool.key

/-- The call is well formed: ten different accounts, writable where needed, and the owner signed. They belong together,
    and Core is another program. The token program is `poolTokenProg`: SPL Token only, no Token-2022. -/
def WellFormed : Prop :=
  d.metas.length = 10 ∧ 17 ≤ d.ix.size ∧ d.Distinct ∧ d.owner.signed ∧
  IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧ d.receipt.before.pool = d.pool.key ∧
  d.receipt.before.owner = d.owner.key ∧
  IsRecord d.pool.old d.pid Pool.size Pool.marker ∧ d.pool.before.market = d.mkt.key ∧
  d.pool.before.dex = d.dex.key ∧ d.pool.before.quoteMint = d.mint.key ∧
  d.pool.before.percolatorProg = d.core.key ∧ d.core.key ≠ d.pid ∧
  d.pool.before.poolKind = kind.byte ∧ d.PoolCanSign ∧
  (d.pool.writable ∧ d.receipt.writable ∧ d.mkt.writable ∧ d.dest.writable ∧ d.vault.writable) ∧
  d.token.key = poolTokenProg

/-- The pool's market is there: not closed, and not replaced by a new one at the same address. -/
def MarketLives : Prop := d.mkt.old.lamports ≠ 0 ∧ IsMarketOf d.pool.before d.mkt

/-- At least one share, at most what the receipt holds. The waiting time after the last deposit is over. In a pool with
    a waiting time for withdrawals: at most what was requested, and that time is over too. -/
def Due : Prop :=
  0 < d.shares ∧ d.shares ≤ d.receipt.before.shares.toNat ∧ d.receipt.before.shares.toNat ≤ d.total ∧
  (d.pool.before.cooldownSlots ≠ 0 →
    d.receipt.before.lastDepositSlot.toNat + d.pool.before.cooldownSlots.toNat ≤ d.c.slot.toNat) ∧
  (d.waits → d.shares ≤ d.requested ∧ d.receipt.before.withdrawUnlockSlot ≤ d.c.slot)

/-- Who may withdraw, and when. The least that you accept is at least 1. The state of the market and its price do not
    matter, and nobody else has to agree. -/
def Allowed : Prop := d.WellFormed ∧ d.MarketLives ∧ d.Due ∧ 0 < d.least ∧ d.least ≤ d.payout

/-- What Core is asked: the accounts (writable, signer) and the data. Only the pool signs. -/
def asked : List (Pubkey × Bool × Bool) :=
  [(d.dex.key, false, false), (d.mkt.key, true, false), (d.pool.key, false, true), (d.dest.key, true, false),
   (d.mint.key, false, false), (d.vault.key, true, false), (d.token.key, false, false)]
def request : List UInt8 :=
  (match kind with | .insurance => 9 | .buffer => 25) :: u64ToLeBytes (UInt64.ofNat d.payout)

/-- Core accepts this payment. The real Core (`Core/Audit/PotPayout.lean`) does when the market names this pool as the
    key of its insurance or buffer, the mint and the vault are those of the dex, the receiving account is one for that
    mint, neither of the two is frozen, and the vault holds enough. It asks nothing about the state of the market. (That
    page leaves out wrapped SOL, which `InitPool` refuses.)
    Here for any program: when it is asked, the pool and the receipt have their new data, of the same length, and
    everything else is as it was. The accounts that Core may write to are not programs. -/
def CoreAccepts : Prop :=
  (∀ a ∈ [d.mkt.old, d.dest.old, d.vault.old], a.executable = false) ∧
  ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
    (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
      (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
    Accepts d.cpi d.core.key d.request d.asked c₁

/-- The program that the pool names as Core runs Percolator Core, and what it writes comes back. This is about what is
    deployed, so it is assumed. -/
def CoreIsDeployed : Prop := Deployed d.core.key Percolator.Core.program d.cpi d.linked

/-- What the real Core asks of this payment and `Allowed` does not say. The market and the dex are live records of
    Core, and the market names this pool. The mint and the vault are those of the dex, the receiving account exists, the
    token accounts are in order and the vault holds the payout. None of the three accounts that Core may write to is a
    program, this program is not the token program, and no account is larger than Solana allows. -/
def CoreWouldPay : Prop :=
  let m := d.mkt.before
  let dex := Percolator.Rec.Dex.readBytes d.dex.old.data
  IsRecord d.dex.old d.core.key Percolator.Rec.Dex.size Percolator.Rec.Dex.marker ∧
  IsRecord d.mkt.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
  m.dex = d.dex.key ∧ keyIn kind m = d.pool.key ∧ d.pool.key ≠ Pubkey.zero ∧
  d.vault.key = dex.vaultPda ∧ d.mint.key = dex.quoteMint ∧ d.dest.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0 ∧
  Percolator.Core.Audit.Payment.VaultReady d.core.key d.dex.key dex.vaultBump dex.decimals d.vault.old d.mint.old
    d.dest.old d.vault.key d.mint.key (UInt64.ofNat d.payout) ∧
  (∀ a ∈ [d.mkt.old, d.dest.old, d.vault.old], a.executable = false) ∧ d.pid ≠ splTokenProgId ∧
  ∀ a ∈ d.asked, (d.c.acctOrEmpty a.1).data.size ≤ MAX_PERMITTED_DATA_LENGTH

/-- ASSUMED about Solana, and only for 1b: a call of the real Core that would succeed does succeed
    (`AnswersIfRuns`), on every chain that Core may be shown: the pool and the receipt have other data. -/
def CoreAnswers : Prop :=
  ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
    (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
      (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
    AnswersIfRuns d.cpi d.pid d.core.key Percolator.Core.program d.request d.asked c₁
end Withdraw

/-- 1. Only the owner can withdraw, and only when it is allowed. So shares are never given up for nothing. When it is
    allowed and Core accepts, it succeeds. -/
def Withdraw.OnlyAndAlwaysIfAllowed : Prop := Withdraw.ExactlyThisManyAccounts ∧
  ∀ {kind} (d : Withdraw kind), (d.ok → d.Allowed) ∧ (d.Allowed → d.CoreAccepts → d.ok)

/-- 1b. If Core is the real one, its own visible conditions are enough: it is a live market that names this pool,
    there is enough in it, the token accounts are in order. Then an allowed withdrawal succeeds. Nothing is assumed
    about what Core answers, only that Solana runs a call that would succeed. -/
def Withdraw.SucceedsWithTheRealCore : Prop := ∀ {kind} (d : Withdraw kind),
  d.Allowed → d.CoreWouldPay → d.CoreAnswers → d.ok

/-- 2. Core is asked once, for exactly the payout, to the account that you named, and accepted it. Only the pool
    signs. -/
def Withdraw.AsksCoreForThePayout : Prop := ∀ {kind} (d : Withdraw kind), d.ok → ∃ made, d.calls = [made] ∧
  made.Is d.core.key d.asked d.request

/-- 3. The pool has exactly these shares fewer. Nothing else of it changes, and it is still a pool. -/
def Withdraw.PoolHasFewer : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  d.pool.after = { d.pool.before with totalShares := d.pool.after.totalShares } ∧
  d.pool.after.totalShares.toNat + d.shares = d.total ∧
  d.pool.OnlyDataChanges ∧ IsRecord d.pool.new d.pid Pool.size Pool.marker

/-- 4. The receipt has exactly these shares fewer. In a pool with a waiting time, the request and its limit shrink with
    them, so nothing can be used twice, and a request that is used up is gone. The reward time goes on. -/
def Withdraw.ReceiptHasFewer : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  let old := d.receipt.before
  let new := d.receipt.after
  let used := new.pendingWithdrawShares = 0
  let rest := { old with shares := new.shares, minShares := min old.minShares new.shares }
  new.shares.toNat + d.shares = old.shares.toNat ∧
  d.receipt.OnlyDataChanges ∧ IsRecord d.receipt.new d.pid Receipt.size Receipt.marker ∧
  (¬ d.waits → new = rest) ∧
  (d.waits → new.pendingWithdrawShares.toNat + d.shares = d.requested ∧
    new = { rest with
      pendingWithdrawShares := new.pendingWithdrawShares, exitCapPayout := new.exitCapPayout
      withdrawUnlockSlot := if used then 0 else old.withdrawUnlockSlot } ∧
    new.exitCapPayout.toNat = if used then 0 else
      old.exitCapPayout.toNat - d.shares * old.exitCapPayout.toNat / d.requested)

/-- 5. Those who stay do not lose: when the payout is taken from the cash (8), the cash for each share is not lower than
    before. -/
def Withdraw.OthersDoNotLose : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  d.payout ≤ d.cash ∧ d.cash * (d.total - d.shares) ≤ (d.cash - d.payout) * d.total

/-- 6. Only five accounts change: the pool and the receipt, and the three that Core may write to, so the market, the
    receiving account and the vault. If one of those three belonged to this program, its data and owner would stay, and
    it would have no fewer lamports. This holds whatever program is in Core's place. -/
def Withdraw.NothingElse : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  d.OnlyChanges [d.pool.key, d.receipt.key, d.mkt.key, d.dest.key, d.vault.key] ∧
  ∀ k, k ≠ d.pool.key → k ≠ d.receipt.key →
    let old := d.c.acctOrEmpty k
    let new := d.committed.acctOrEmpty k
    old.owner = d.pid → new = { old with lamports := new.lamports } ∧ old.lamports ≤ new.lamports

/-- The two attempts are by the same owner, on the same accounts, at the same moment. -/
def Withdraw.SameAs {kind} (w : Withdraw kind) (f : Forfeit) : Prop :=
  (w.c, w.pid, w.pool.key, w.receipt.key, w.owner.key, w.mkt.key) =
    (f.c, f.pid, f.pool.key, f.receipt.key, f.owner.key, f.mkt.key)

/-- 7. In a pool without a waiting time for withdrawals nobody is stuck. Whoever holds shares, once the time after the
    last deposit is over, can withdraw all of them for at least 1, or forfeit them. There are two exceptions: insurance
    is lent out, and so much that their part of the rest is less than one unit; or a buffer is worth that little and
    fees wait in its market. `w` and `f` are two well formed attempts,
    `w` for all shares, and Core accepts a payment. (`LiveChain`: no account is stored without lamports. Solana
    guarantees it at the start of a transaction. `Due` asks that the pool has at least the shares of the receipt: over
    any history it does, `SharesAreCovered`.) In a pool with a waiting time, `Forfeit.RequestOrForfeit` takes this
    place. -/
def Withdraw.NobodyIsStuck : Prop := ∀ {kind} (w : Withdraw kind) (f : Forfeit), w.SameAs f →
  w.WellFormed → f.WellFormed → w.Due → ¬ w.waits → w.shares = w.receipt.before.shares.toNat → w.least = 1 →
  (0 < w.payout → w.CoreAccepts) → LiveChain w.c →
  w.ok ∨ f.ok ∨ w.MarketLives ∧ w.payout = 0 ∧ (kind = .insurance ∧ w.mkt.before.insFronted ≠ 0 ∨
    kind = .buffer ∧ w.mkt.before.rewardAccrued ≠ 0)

/-- 8. If Core is the real one, the payout arrives: exactly it leaves the vault for the account that you named, the
    market has exactly that much less for this kind of pool and is otherwise the same, also what is lent out, and Core
    stays solvent: if its vault covered all the money that Core records for this dex, it still does. `committed` is the
    chain right after the instruction. -/
def Withdraw.ThePayoutArrives : Prop := ∀ {kind} (d : Withdraw kind), d.ok → d.CoreIsDeployed →
  Transferred d.c d.committed d.pool.before.quoteMint d.vault.key d.dest.key d.vault.key (UInt64.ofNat d.payout) ∧
  cashIn kind (Percolator.Core.Audit.marketAt d.committed d.mkt.key) + d.payout = d.cash ∧
  OnlyCashChanges kind d.mkt.before (Percolator.Core.Audit.marketAt d.committed d.mkt.key) ∧
  (Percolator.Core.Audit.VaultCovers d.c d.core.key d.dex.key d.vault.key →
    Percolator.Core.Audit.VaultCovers d.committed d.core.key d.dex.key d.vault.key)

/-- `w` comes after the request `r`: the same receipt, as `r` left it, and the waiting time of the pool is over. -/
def Withdraw.Follows {kind} (w : Withdraw kind) (r : Request) : Prop :=
  let wait := r.pool.before.withdrawDelaySlots
  (w.pid, w.pool.key, w.receipt.key) = (r.pid, r.pool.key, r.receipt.key) ∧ w.receipt.before = r.receipt.after ∧
  w.pool.before.withdrawDelaySlots = wait ∧ r.c.slot.toNat + wait.toNat ≤ w.c.slot.toNat

/-- 9. A request leads out. Whoever requested shares can withdraw them, all or a part, when the waiting time is over
    (and the time after the last deposit, if that is longer), for any least up to the payout. If the market is gone by
    then, they can be forfeited (`Forfeit`). ASSUMED: the pool has at least the shares of the receipt; over any history
    it does, `SharesAreCovered`.
    This says nothing while the payout is 0. The limit of a request is above 0, as only shares that are worth something
    can be requested (`Request.Allowed`). But the payout can be 0 while money is lent out or after a loss. -/
def Withdraw.ARequestLeadsOut : Prop := ∀ {kind} (r : Request) (w : Withdraw kind), r.ok → w.Follows r →
  w.WellFormed → w.MarketLives → w.CoreAccepts → 0 < w.shares → w.shares ≤ r.amount.toNat →
  w.receipt.before.shares.toNat ≤ w.total →
  (w.pool.before.cooldownSlots ≠ 0 →
    w.receipt.before.lastDepositSlot.toNat + w.pool.before.cooldownSlots.toNat ≤ w.c.slot.toNat) →
  0 < w.least → w.least ≤ w.payout → w.ok

/-- 10. When the market is resolved, everybody gets their shares' part of the cash, also of what came in after the
    request, and whoever else has left before. What stays is the part of the other shares, and less than one unit for all
    of them together. So the last one leaves only what the locked shares own. -/
def Withdraw.TheEndPaysEverybody : Prop := ∀ {kind} (d : Withdraw kind), d.ok → d.ended →
  d.payout = d.shares * d.cash / d.total ∧ (d.cash - d.payout) * d.total < (d.total - d.shares) * d.cash + d.total

/-- 11. There are examples that work, for both kinds, with a waiting time and without, while money is lent out, and one
    that follows a request. In one the market is resolved, and pays more than the limit. (Core is a stand-in there, that accepts and moves no money.) For both kinds there are two
    attempts that meet all that 7 asks, and one with the real Core that meets all that 1b and 8 ask. -/
def Withdraw.SomeCallSucceeds : Prop :=
  (∀ kind, (∃ d : Withdraw kind, d.ok ∧ d.waits) ∧ ∃ d : Withdraw kind, d.ok ∧ ¬ d.waits) ∧
  (∃ d : Withdraw .insurance, d.ok ∧ d.mkt.before.insFronted ≠ 0) ∧
  (∃ (r : Request) (w : Withdraw .insurance), r.ok ∧ w.Follows r ∧ w.CoreAccepts ∧ w.ok) ∧
  (∃ d : Withdraw .buffer, d.ok ∧ d.waits ∧ d.ended ∧ d.receipt.before.exitCapPayout.toNat < d.payout) ∧
  (∀ kind, ∃ (w : Withdraw kind) (f : Forfeit), w.SameAs f ∧ w.WellFormed ∧ f.WellFormed ∧ w.Due ∧ ¬ w.waits ∧
    w.shares = w.receipt.before.shares.toNat ∧ w.least = 1 ∧ w.CoreAccepts ∧ LiveChain w.c) ∧
  ∀ kind, ∃ d : Withdraw kind, d.ok ∧ d.Allowed ∧ d.CoreWouldPay ∧ d.CoreAnswers ∧ d.CoreIsDeployed ∧
    Percolator.Core.Audit.VaultCovers d.c d.core.key d.dex.key d.vault.key

def Withdraw.Promises : Prop :=
  OnlyAndAlwaysIfAllowed ∧ SucceedsWithTheRealCore ∧ AsksCoreForThePayout ∧ PoolHasFewer ∧ ReceiptHasFewer ∧
  OthersDoNotLose ∧ NothingElse ∧ NobodyIsStuck ∧ ThePayoutArrives ∧ ARequestLeadsOut ∧
  TheEndPaysEverybody ∧ SomeCallSucceeds
end Percolator.Insurance.Audit
