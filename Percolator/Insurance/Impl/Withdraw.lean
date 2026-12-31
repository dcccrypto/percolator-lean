import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslPdaStoredBump
import Percolator.Insurance.Impl.InitPool

/-!
# Percolator.Insurance.Impl.Withdraw

`Withdraw`, op 2 for an insurance pool and op 8 for a buffer pool, as one declared handler. The pool signs the call into
Core with the seeds of its address and the bump that `InitPool` stored.

Ours, not upstream: the limit of a request does not count when the market is resolved. No loss can come then and nobody
can deposit, so everybody gets their shares' part, in any order. Otherwise what the limit holds back from the last one
would lie behind the locked shares for ever.
-/
set_option autoImplicit false

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslBoundCpiExt
open Percolator.InsuranceModule.Rec

accounts Withdraw := pool, receipt, owner, dex, mkt, dest, mint, vault, token, core

/-- What `Withdraw` reads. -/
structure WithdrawV where
  shares : UInt64
  least : UInt64
  held : UInt64
  total : UInt64
  cash : UInt64
  cooldown : UInt64
  delay : UInt64
  lastDeposit : UInt64
  requested : UInt64
  unlockSlot : UInt64
  limit : UInt64
  oldMin : UInt64
  status : UInt8

/-- The payout, and what is left of the request. -/
structure WithdrawOut where
  payout : UInt64
  requested : UInt64
  unlockSlot : UInt64
  limit : UInt64

/-- The address that signs: the pool's, with the bump that `InitPool` stored. -/
@[inline] def poolSigns (kind : PoolKind) : PdaCheck (Fin Withdraw.count) where
  tag := kind.tag
  seed1 := .account Withdraw.mkt
  seed2 := .u64Field Withdraw.pool Pool.cooldownSlotsOff
  seed3 := .u64Field Withdraw.pool Pool.withdrawDelaySlotsOff
  account := Withdraw.pool

open Withdraw in
/-- Core's `WithdrawInsurance(payout)` or `WithdrawBuffer(payout)`. -/
@[inline] def withdrawCpi (kind : PoolKind) : BoundCpiSpecExt (Fin Withdraw.count) WithdrawV WithdrawOut :=
  .unsigned (.field pool Pool.percolatorProgOff) core 544 72
    (fun _ _ b => .u8 (poolWithdrawOp kind.byte) <| .u64 b.payout .nil)
    (fun _ _ _ =>
      .cons dex false false <| .cons mkt true false <| .cons pool false true <|
      .cons dest true false <| .cons mint false false <| .cons vault true false <|
      .cons token false false .nil)
    IErr.progMismatch

open Withdraw in
/-- `Withdraw`: give up shares for their part of the cash that is in the market now. In a pool with a waiting time, only
    requested shares, and at most the same part of the limit that the request fixed. The limit does not count
    when the market is resolved.
    Accounts: `pool (W), receipt (W), owner (S), dex, mkt (W), dest (W), mint, vault (W), token, core`.
    Ix data: `[op, shares:u64, least:u64]`. -/
@[inline] def withdraw (kind : PoolKind) (_ : UInt64) :
    VerifiedHandlerN 2 (Fin Withdraw.count) 17 WithdrawV WithdrawOut where
  targets := fun i => if i = 0 then pool else receipt
  specs := [(pool, Pool.account { writable := true }), (receipt, Receipt.account { writable := true }),
    (owner, { signer := true }),
    (mkt, { writable := true, owner := .account core, minSize := Percolator.Rec.Market.size,
            tag := some (0, Percolator.Rec.Market.marker), errTag := PErr.invalidMagic }),
    (dest, { writable := true }), (vault, { writable := true })]
  distinct := [(pool, receipt)]
  errAlias := PErr.aliasedAccounts
  read := do
    check (!(← same (.account core) .program)) IErr.progMismatch
    check ((← Pool.q.poolKind pool) == kind.byte) PErr.invalidParams
    check (← same (Pool.q.dex pool) (.account dex)) IErr.dexMismatch
    check (← same (Pool.q.market pool) (.account mkt)) IErr.mktMismatch
    check (← same (Pool.q.quoteMint pool) (.account mint)) IErr.mintMismatch
    check (← same (Pool.q.percolatorProg pool) (.account core)) IErr.progMismatch
    check ((← Pool.q.marketId pool) == (← Percolator.Rec.Market.q.marketId mkt)) PErr.marketMismatch
    check (← same (Receipt.q.pool receipt) (.account pool)) IErr.poolMismatch
    check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch
    check (← keyEqConst (.account token) poolTokenProg) PErr.invalidTokenProg
    return { shares := ← arg 1, least := ← arg 9
             held := ← Receipt.q.shares receipt, total := ← Pool.q.totalShares pool
             cash := ← word mkt (poolCashOff kind.byte)
             cooldown := ← Pool.q.cooldownSlots pool, delay := ← Pool.q.withdrawDelaySlots pool
             lastDeposit := ← Receipt.q.lastDepositSlot receipt
             requested := ← Receipt.q.pendingWithdrawShares receipt
             unlockSlot := ← Receipt.q.withdrawUnlockSlot receipt, limit := ← Receipt.q.exitCapPayout receipt
             oldMin := ← Receipt.q.minShares receipt, status := ← Percolator.Rec.Market.q.status mkt }
  compute := fun a slot => do
    Scalar.require (0 < a.shares && 0 < a.least) PErr.invalidParams
    Scalar.require (a.shares <= a.held) PErr.insufficientFunds
    Scalar.require (a.held <= a.total) PErr.nonzeroState
    Scalar.when (a.cooldown != 0) do
      let free ← Scalar.add a.lastDeposit a.cooldown
      Scalar.require (free <= slot) IErr.cooldownActive
    let part ← Scalar.mulDiv a.shares a.cash a.total
    let most ← Scalar.ite (a.delay == 0) (return part) do
      Scalar.require (a.shares <= a.requested) IErr.withdrawExceedsRequest
      Scalar.require (a.unlockSlot <= slot) IErr.withdrawTimerActive
      Scalar.mulDiv a.shares a.limit a.requested
    let payout := if a.status == STATUS_RESOLVED || part <= most then part else most
    Scalar.require (a.least <= payout) IErr.minPayoutNotMet
    -- What is left of the request. A request that is used up is gone.
    let left := if a.delay == 0 then a.requested else a.requested - a.shares
    let gone := a.delay != 0 && left == 0
    return { payout, requested := left
             unlockSlot := if gone then 0 else a.unlockSlot
             limit := if a.delay == 0 then a.limit else if gone then 0 else a.limit - most }
  fields := fun i a _ b => if i = 0 then Pool.set [.totalShares (a.total - a.shares)] else
    let left := a.held - a.shares
    Receipt.set [.shares left, .pendingWithdrawShares b.requested, .withdrawUnlockSlot b.unlockSlot,
      .exitCapPayout b.limit, .minShares (if a.oldMin <= left then a.oldMin else left)]
  event := fun a _ b => ⟨EVT_INS_WITHDRAW, a.shares, b.payout, a.total - a.shares, a.cash⟩

def withdrawInsuranceEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Withdraw.count (fun input =>
    unroll_entry (Handler.signedEntry ((poolSigns .insurance).storedBump Withdraw.pool Pool.bumpOff)
      (withdraw .insurance) (withdrawCpi .insurance) (dupErr := PErr.aliasedAccounts) (input := input)))
    (input := input)

def withdrawBufferEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Withdraw.count (fun input =>
    unroll_entry (Handler.signedEntry ((poolSigns .buffer).storedBump Withdraw.pool Pool.bumpOff)
      (withdraw .buffer) (withdrawCpi .buffer) (dupErr := PErr.aliasedAccounts) (input := input)))
    (input := input)

end Percolator.InsuranceModule
