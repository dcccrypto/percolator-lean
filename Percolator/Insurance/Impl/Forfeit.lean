import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import Percolator.Records
import Percolator.Insurance.Impl.Records

/-!
# Percolator.Insurance.Impl.Forfeit

Op 6 `Forfeit`, as one declared handler: give up shares that are worth nothing.

Ours, not upstream: for a buffer pool the fees that wait in the market count as money. Our Launcher's `Distribute` pays
a part of them into the buffer, and whoever forfeits a moment before gives that part to those who stay.
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.InsuranceModule.Rec

accounts Forfeit := pool, receipt, owner, mkt

structure ForfeitRead where
  shares : UInt64
  total : UInt64
  /-- The money behind the pool as `RequestWithdraw` counts it, with what is lent, and for a buffer with the fees that
      wait in the market. 0 when the pool's market is gone. -/
  money : UInt64

open Forfeit LeanSVM.Verify.Query in
@[inline] def forfeitRead : Query (Fin 4) 1 ForfeitRead := do
  check (← same (Receipt.q.pool receipt) (.account pool)) IErr.poolMismatch
  check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch
  check (← same (.account mkt) (Pool.q.market pool)) IErr.mktMismatch
  let shares ← Receipt.q.shares receipt
  let total ← Pool.q.totalShares pool
  check (shares > 0) PErr.insufficientFunds
  check (shares <= total) PErr.nonzeroState
  let kind ← Pool.q.poolKind pool
  let money ← branch ((← same (.owner mkt) (Pool.q.percolatorProg pool)) && (← size mkt) >= Percolator.Rec.Market.size)
    (do
      branch ((← tag mkt 0) == Percolator.Rec.Market.marker &&
          (← Percolator.Rec.Market.q.marketId mkt) == (← Pool.q.marketId pool))
        (branch (kind == 0)
          (do satAdd (← Percolator.Rec.Market.q.insurance mkt) (← Percolator.Rec.Market.q.insFronted mkt))
          (do satAdd (← Percolator.Rec.Market.q.buffer mkt) (← Percolator.Rec.Market.q.rewardAccrued mkt)))
        (Pure.pure 0))
    (Pure.pure 0)
  return { shares, total, money }

open LeanSVM.Verify.Query in
/-- The shares' part of the money must be 0, rounded down as `RequestWithdraw` does it. Returns the pool's new total. -/
@[inline] def forfeitPlan (a : ForfeitRead) (_ : UInt64) : Scalar UInt64 := do
  let worth ← Scalar.mulDiv a.shares a.money a.total
  Scalar.require (worth == 0) IErr.sharesWorthSomething
  Scalar.sub a.total a.shares

open Forfeit in
/-- Op 6 (`Forfeit`): burn all shares of a receipt while they are worth nothing, so that it can be closed.
    Accounts: `pool (W), receipt (W), owner (S), mkt`. Ix data: `[6]`. More than four accounts are refused. -/
@[inline] def forfeit (_ : UInt64) : Handler 2 (Fin Forfeit.count) 1 ForfeitRead UInt64 where
  targets := fun i => if i = 0 then pool else receipt
  specs := [(pool, Pool.account { writable := true }), (receipt, Receipt.account { writable := true }),
    (owner, { signer := true })]
  distinct := [(pool, receipt)]
  errAlias := PErr.aliasedAccounts
  read := forfeitRead
  compute := forfeitPlan
  fields := fun i _ _ total => if i = 0 then Pool.set [.totalShares total] else
    Receipt.set [.shares 0, .minShares 0, .pendingWithdrawShares 0, .withdrawUnlockSlot 0, .exitCapPayout 0]
  event := fun a slot total => ⟨EVT_INS_FORFEIT, a.shares, total, slot, 0⟩

def forfeitEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly forfeit LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.InsuranceModule
