import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import Percolator.Records
import Percolator.Insurance.Impl.Records

/-!
# Percolator.Insurance.Impl.Request

Op 4 `RequestWithdraw`, as one declared handler: `requestRead` checks the pool, the receipt and the market,
`requestPlan` computes the limit and the slot from which the shares can leave.

Ours, not upstream: for a buffer pool the fees that wait in the market count as money, as in `Forfeit`. Whoever asks
before our Launcher's `Distribute` has paid them out gets their part of them too, if it comes in time.
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.InsuranceModule.Rec

accounts Request := pool, receipt, owner, mkt

structure RequestRead where
  amount : UInt64
  delay : UInt64
  total : UInt64
  kind : UInt8
  insurance : UInt64
  /-- Insurance cash that is lent to winners at the moment. -/
  lent : UInt64
  buffer : UInt64
  /-- Fees that wait in the market. A part of them may come into the buffer. -/
  fees : UInt64

structure RequestPlan where
  limit : UInt64
  unlock : UInt64

open Request LeanSVM.Verify.Query in
@[inline] def requestRead : Query (Fin 4) 9 RequestRead := do
  check (← same (Receipt.q.pool receipt) (.account pool)) IErr.poolMismatch
  check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch
  check (← same (.account mkt) (Pool.q.market pool)) IErr.mktMismatch
  check (← same (.owner mkt) (Pool.q.percolatorProg pool)) IErr.progMismatch
  check ((← Percolator.Rec.Market.q.marketId mkt) == (← Pool.q.marketId pool)) PErr.marketMismatch
  let delay ← Pool.q.withdrawDelaySlots pool
  check (delay > 0) PErr.invalidParams
  check ((← Receipt.q.pendingWithdrawShares receipt) == 0) IErr.withdrawAlreadyPending
  let amount ← arg 1
  check (amount > 0) PErr.invalidParams
  check (amount <= (← Receipt.q.shares receipt)) PErr.insufficientFunds
  return { amount, delay
           kind := ← Pool.q.poolKind pool
           total := ← Pool.q.totalShares pool
           insurance := ← Percolator.Rec.Market.q.insurance mkt
           lent := ← Percolator.Rec.Market.q.insFronted mkt
           buffer := ← Percolator.Rec.Market.q.buffer mkt
           fees := ← Percolator.Rec.Market.q.rewardAccrued mkt }

open LeanSVM.Verify.Query in
/-- The limit is the shares' part of the pool's money, with what is lent or waits, rounded down. A limit of 0 is refused.
    `satAdd`: a sum that does not fit in 64 bits must not block requests. -/
@[inline] def requestPlan (a : RequestRead) (slot : UInt64) : Scalar RequestPlan := do
  let money ← Scalar.ite (a.kind == 0) (Scalar.satAdd a.insurance a.lent) (Scalar.satAdd a.buffer a.fees)
  let limit ← Scalar.mulDiv a.amount money a.total
  Scalar.require (limit > 0) IErr.poolWipedOut
  let unlock ← Scalar.add slot a.delay
  return { limit, unlock }

open Request in
/-- Op 4 (`RequestWithdraw`): ask to withdraw `amount` shares once the pool's waiting time is over.
    Accounts: `pool, receipt (W), owner (S), mkt`. Ix data: `[4, amount:u64]`. More than four accounts are refused. -/
@[inline] def request (_ : UInt64) : Handler 1 (Fin Request.count) 9 RequestRead RequestPlan where
  targets := fun _ => receipt
  specs := [(pool, Pool.account {}), (receipt, Receipt.account { writable := true }), (owner, { signer := true }),
    (mkt, { minSize := Percolator.Rec.Market.size, tag := some (0, Percolator.Rec.Market.marker), errTag :=
        PErr.invalidMagic })]
  errAlias := PErr.aliasedAccounts
  read := requestRead
  compute := requestPlan
  fields := fun _ a _ b => Receipt.set
    [.pendingWithdrawShares a.amount, .withdrawUnlockSlot b.unlock, .exitCapPayout b.limit]
  event := fun a slot b => ⟨EVT_INS_REQ_WITHDRAW, a.amount, b.unlock, b.limit, slot⟩

def requestEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly request LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.InsuranceModule
