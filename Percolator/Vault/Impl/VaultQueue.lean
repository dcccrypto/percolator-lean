import Percolator.Vault.Impl.VaultSpecs
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry

/-!
# Percolator.Vault.Impl.VaultQueue

Op 5 queues a withdrawal and Op 6 cancels it. They move no money and call no program.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop
open LeanSVM.Verify.VerifiedHandler (AccountSpec)
open LeanSVM.Verify.DslPubkeyQuery (readKey)
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry
open Percolator Percolator.PercolatorVault

/-- A vault and a receipt of it that belongs to the signer. Accounts 0, 1, 2 of both operations. -/
@[inline] def ownReceipt {ι : Type} {l : Nat} (vault receipt owner : ι) : Query ι l Unit := do
  exactSize vault PvOff.size
  exactSize receipt PvRecOff.size
  check (← same (.field receipt PvRecOff.vault) (.account vault)) VErr.vaultMismatch
  check (← same (.field receipt PvRecOff.owner) (.account owner)) PErr.ownerMismatch

/-- Share-slots earned up to now: queued shares earn nothing. -/
@[inline] def accrued (cum shares pending slot last : UInt64) : UInt64 :=
  satAdd64 cum (satMul64 (if shares >= pending then shares - pending else 0)
    (if slot > last then slot - last else 0))

/-! ## Op 5 RequestWithdraw -/

def marketSpec : AccountSpec (Option (Fin 5)) :=
  { owner := .account (some 4), minSize := Market.size, tag := some (MktOff.magic, MAGIC_MARKET),
    errTag := PErr.invalidMagic }

/-- The eight positions of the portfolio `acct`. -/
@[inline] def legs {ι : Type} (acct : ι) : SlotTable ι :=
  .mk' acct PflOff.headerSize.toNat PflOff.legStride.toNat 8

/-- An open position was refreshed in this slot against its market, and an active market has this slot's
    price. The portfolio is account `pfl`; the market is looked up among the accounts after the fifth, checked against
    `spec`, and `owned` asks what `spec` cannot. With `on` false nothing is asked. -/
@[inline] def freshLeg {l : Nat} (on : Bool) (pfl : Fin 5) (spec : AccountSpec (Option (Fin 5)))
    (owned : Query (Option (Fin 5)) l Unit) (now : UInt64) (i : Fin 8) : Query (Fin 5) l Unit := do
  let active ← (legs pfl).byte i LegOff.active.toNat
  let side ← (legs pfl).byte i LegOff.side.toNat
  if on && active != 0 && side != SIDE_FLAT then
    check ((← (legs pfl).word i LegOff.lastRefreshSlot.toNat) == now) PErr.stalePortfolioLeg
    check ((← (legs pfl).byte i LegOff.bankruptMark.toNat) == 0) PErr.insufficientMargin
    findTrailing ((legs pfl).key i LegOff.market.toNat) PErr.stalePortfolioLeg PErr.aliasedAccounts
      spec do
      owned
      exactSize none Market.size
      let leg := legs (some pfl)
      let kSide ← word none (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      check ((← leg.word i LegOff.entryK.toNat) == kSide) PErr.stalePortfolioLeg
      let oracle ← word none MktOff.lastOracleSlot
      check ((← byte none MktOff.status) != STATUS_ACTIVE || oracle == now) PErr.oracleStale
      check (oracle != now || (← leg.byte i LegOff.postOracle.toNat) == 1) PErr.stalePortfolioLeg
  else
    Pure.pure ()

structure Request where
  asked : UInt64
  minCap : UInt64
  shares : UInt64
  total : UInt64
  delay : UInt64
  pending : UInt64
  queued : UInt64
  last : UInt64
  cum : UInt64
  free : UInt64
  locked : UInt64

structure Queued where
  unlock : UInt64
  cap : UInt64
  queued : UInt64
  cum : UInt64

/-- `now` is the clock slot, read before the accounts. Accounts: vault, receipt, owner, portfolio, core. -/
def request (now : UInt64) : Handler 2 (Fin 5) 17 Request Queued where
  targets := fun i => if i = 0 then 0 else 1
  specs := [(0, vaultSpec), (1, receiptSpec), (2, { signer := true }),
    (3, { owner := .account 4, minSize := PflOff.size, tag := some (PflOff.magic, MAGIC_PORTFOLIO),
          errTag := PErr.invalidMagic })]
  distinct := [(0, 1)]
  errAlias := PErr.aliasedAccounts
  read := do
    ownReceipt 0 1 2
    check (← same (.account 4) (.field 0 PvOff.percProg)) VErr.progMismatch
    check (← same (.account 3) (.field 0 PvOff.vaultPortfolio)) VErr.pflMismatch
    exactSize 3 PflOff.size
    let asked ← arg 1
    let minCap ← arg 9
    let shares ← word 1 PvRecOff.shares
    let total ← word 0 PvOff.totalShares
    check (asked > 0 && asked <= shares && shares <= total && total - asked >= DEAD_PV_SHARES)
      PErr.insufficientFunds
    let pending ← word 1 PvRecOff.pendingWithdrawShares
    check (pending == 0) VErr.withdrawAlreadyPending
    (legs (3 : Fin 5)).allSlots (freshLeg true 3 marketSpec (Pure.pure ()) now)
    let delay ← word 0 PvOff.withdrawDelaySlots
    let queued ← word 0 PvOff.totalPendingShares
    let last ← word 1 PvRecOff.lastAccrualSlot
    let cum ← word 1 PvRecOff.cumShareSlots
    let free ← word 3 PflOff.capital
    let locked ← word 3 PflOff.totalLockedMm
    return ⟨asked, minCap, shares, total, delay, pending, queued, last, cum, free, locked⟩
  compute := fun a slot => do
    let unlock ← Scalar.add slot a.delay
    let value ← Scalar.add a.free a.locked
    let cap ← Scalar.mulDiv a.asked value a.total
    Scalar.require (cap >= a.minCap) VErr.minSharesNotMet
    let queued ← Scalar.add a.queued a.asked
    return ⟨unlock, cap, queued, accrued a.cum a.shares a.pending slot a.last⟩
  fields := fun i a slot b =>
    if i = 0 then .put PvOff.totalPendingShares b.queued .nil else
      .put PvRecOff.cumShareSlots b.cum <|
      .put PvRecOff.lastAccrualSlot slot <|
      .put PvRecOff.pendingWithdrawShares a.asked <|
      .put PvRecOff.withdrawRequestSlot slot <|
      .put PvRecOff.withdrawUnlockSlot b.unlock <|
      .put PvRecOff.exitCapPayout b.cap .nil
  event := fun a slot b => ⟨EVT_PV_REQ_WITHDRAW, a.asked, b.unlock, b.cap, slot⟩

/-! ## Op 6 CancelWithdraw -/

structure Cancel where
  pending : UInt64
  queued : UInt64
  shares : UInt64
  last : UInt64
  cum : UInt64

/-- Accounts: vault, receipt, owner. -/
def cancel (_now : UInt64) : Handler 2 (Fin 3) 1 Cancel (UInt64 × UInt64) where
  targets := fun i => if i = 0 then 0 else 1
  specs := [(0, vaultSpec), (1, receiptSpec), (2, { signer := true })]
  distinct := [(0, 1)]
  errAlias := PErr.aliasedAccounts
  read := do
    ownReceipt 0 1 2
    let pending ← word 1 PvRecOff.pendingWithdrawShares
    let queued ← word 0 PvOff.totalPendingShares
    let shares ← word 1 PvRecOff.shares
    let last ← word 1 PvRecOff.lastAccrualSlot
    let cum ← word 1 PvRecOff.cumShareSlots
    return ⟨pending, queued, shares, last, cum⟩
  compute := fun a slot => do
    let queued ← Scalar.sub a.queued a.pending
    return (queued, accrued a.cum a.shares a.pending slot a.last)
  fields := fun i _ slot b =>
    if i = 0 then .put PvOff.totalPendingShares b.1 .nil else
      .put PvRecOff.cumShareSlots b.2 <|
      .put PvRecOff.lastAccrualSlot slot <|
      .put PvRecOff.pendingWithdrawShares 0 <|
      .put PvRecOff.withdrawRequestSlot 0 <|
      .put PvRecOff.withdrawUnlockSlot 0 <|
      .put PvRecOff.exitCapPayout 0 <|
      .put PvRecOff.startSlot slot .nil
  event := fun a slot b => ⟨EVT_PV_CANCEL_WITHDRAW, a.pending, b.1, slot, 0⟩

/-! ## Entries -/

/-- Markets of the open positions follow the five declared accounts. -/
def requestEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry request getClockSlot PErr.aliasedAccounts input

def cancelEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly cancel getClockSlot PErr.aliasedAccounts input

end Percolator.PercolatorVault.Queue
