import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import Percolator.Records
import Percolator.Insurance.Impl.Records

/-!
# Percolator.Insurance.Impl.Deposit

Op 1 `Deposit`, as one declared handler: `deposit` names the accounts and their checks, what is read
(`depositRead`), the share price (`depositPrice`), the fields written and the call into Core (`depositCpi`).
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslBoundCpiExt
open Percolator.InsuranceModule.Rec
open LeanSVM.Verify.DslPubkeyQuery

accounts Deposit := pool, receipt, owner, dex, mkt, src, mint, vault, token, core

/-- Everything Op 1 reads before it prices the deposit. -/
structure DepositRead where
  amount : UInt64
  minShares : UInt64
  /-- Liquid cash backing the pool: market `insurance`, or `buffer` for a buffer pool. -/
  nav : UInt64
  total : UInt64
  shares : UInt64
  oldMin : UInt64
  op : UInt8
  poolKey : Pubkey
  ownerKey : Pubkey

/-- What Op 1 commits. -/
structure DepositPlan where
  minted : UInt64
  newTotal : UInt64
  newShares : UInt64

open Deposit LeanSVM.Verify.Query in
@[inline] def depositRead : Query (Fin 10) 17 DepositRead := do
  check (!(← same (.account core) .program)) IErr.progMismatch
  check (← same (Pool.q.percolatorProg pool) (.account core)) IErr.progMismatch
  check (← same (.account dex) (Pool.q.dex pool)) IErr.dexMismatch
  check (← same (.account mkt) (Pool.q.market pool)) IErr.mktMismatch
  check (← same (.account mint) (Pool.q.quoteMint pool)) IErr.mintMismatch
  check ((← Pool.q.marketId pool) == (← Percolator.Rec.Market.q.marketId mkt)) PErr.marketMismatch
  check ((← Percolator.Rec.Market.q.status mkt) == STATUS_ACTIVE) PErr.invalidStatus
  check (← keyEqConst (.account token) poolTokenProg) PErr.invalidTokenProg
  let kind ← Pool.q.poolKind pool
  -- An insurance pool takes no deposit while its cash is fronted: new shares would be diluted.
  check ((← Percolator.Rec.Market.q.insFronted mkt) == 0 || kind != 0) PErr.nonzeroState
  let nav ← word mkt (poolCashOff kind)
  check ((← size receipt) == Receipt.size) Err.invalidAccountData
  let shares ← Receipt.q.shares receipt
  let magic ← tag receipt 0
  branch (magic == 0)
    (do -- First use: the receipt signs, and every balance and exit field is still zero.
      check (← signer receipt) Err.missingRequiredSignature
      check ((shares ||| (← Receipt.q.pendingWithdrawShares receipt) |||
        (← Receipt.q.withdrawUnlockSlot receipt) ||| (← Receipt.q.exitCapPayout receipt)) == 0) Err.invalidAccountData)
    (do
      check (magic == Receipt.marker) PErr.invalidMagic
      check (← same (Receipt.q.pool receipt) (.account pool)) IErr.poolMismatch
      check (← same (Receipt.q.owner receipt) (.account owner)) PErr.ownerMismatch)
  let amount ← arg 1
  check (amount > 0) PErr.invalidParams
  return { amount, nav, shares
           minShares := ← arg 9
           total := ← Pool.q.totalShares pool
           oldMin := ← Receipt.q.minShares receipt
           op := poolDepositOp kind
           poolKey := ← readKey pool
           ownerKey := ← readKey owner }

open LeanSVM.Verify.Query in
/-- The first deposit locks `DEAD_INS_SHARES`. Later ones mint `floor (amount * total / nav)`, and are refused while
    a share is worth less than one `DEAD_INS_SHARES`th of a unit. -/
@[inline] def depositPrice (a : DepositRead) (_slot : UInt64) : Scalar DepositPlan := do
  let minted ← Scalar.ite (a.total == 0)
    (do
      Scalar.require (a.amount > DEAD_INS_SHARES) PErr.invalidParams
      return a.amount - DEAD_INS_SHARES)
    (do
      Scalar.require (a.nav > 0) IErr.poolWipedOut
      -- losses left a share worth almost nothing: new money would get so many shares that they overflow
      Scalar.require ((a.total - 1) / DEAD_INS_SHARES < a.nav) IErr.poolWipedOut
      Scalar.mulDiv a.amount a.total a.nav)
  Scalar.require (minted > 0) PErr.invalidParams
  Scalar.require (minted >= a.minShares) IErr.minSharesNotMet
  let newTotal ← Scalar.ite (a.total == 0) (Scalar.add a.nav a.amount) (Scalar.add a.total minted)
  let newShares ← Scalar.add a.shares minted
  return { minted, newTotal, newShares }

open Deposit in
/-- Core `DepositInsurance(amount)` / `DepositBuffer(amount)`, forwarding the owner's signature. -/
@[inline] def depositCpi : BoundCpiSpecExt (Fin 10) DepositRead DepositPlan :=
  -- 544 bytes hold the instruction, metas and infos of seven accounts. The 9 data bytes get 72: the compiler
  -- refuses a stack size that equals another constant of the handler, such as 16.
  .unsigned (.field pool Pool.percolatorProgOff) core 544 72
    (fun a _ _ => .u8 a.op <| .u64 a.amount .nil)
    (fun _ _ _ =>
      .cons dex true false <| .cons mkt true false <| .cons owner false true <|
      .cons src true false <| .cons mint false false <| .cons vault true false <|
      .cons token false false .nil)
    IErr.progMismatch

open Deposit in
/-- Op 1 (`Deposit`): deposit `amount` quote tokens for at least `minShares` pool shares.
    Accounts: `pool (W), receipt (W), owner (S), dex (W), mkt (W), src (W), mint, vault (W), token, core`.
    Ix data: `[1, amount:u64, minShares:u64]`. An unused receipt also signs. More than ten accounts are refused. -/
@[inline] def deposit (_ : UInt64) : Handler 2 (Fin Deposit.count) 17 DepositRead DepositPlan where
  targets := fun i => if i = 0 then pool else receipt
  specs := [
    (pool, Pool.account { writable := true }),
    (receipt, { writable := true, owner := .program, minSize := Receipt.size }),
    (owner, { signer := true }),
    (dex, { writable := true }),
    (mkt, { writable := true, owner := .account core, minSize := Percolator.Rec.Market.size,
            tag := some (0, Percolator.Rec.Market.marker), errTag := PErr.invalidMagic }),
    (src, { writable := true }),
    (vault, { writable := true })]
  distinct := [(pool, receipt)]
  errAlias := PErr.aliasedAccounts
  read := depositRead
  compute := depositPrice
  fields := fun i a slot b => if i = 0 then Pool.set [.totalShares b.newTotal] else
    Receipt.set [.header, .shares b.newShares, .pool a.poolKey, .owner a.ownerKey, .lastDepositSlot slot,
      .startSlot slot, .minShares (if a.shares == 0 || a.oldMin > b.newShares then b.newShares else a.oldMin)]
  after := depositCpi.toAfter
  event := fun a _ b => ⟨EVT_INS_DEPOSIT, a.amount, b.minted, b.newTotal, a.nav⟩

def depositEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly deposit LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.InsuranceModule
