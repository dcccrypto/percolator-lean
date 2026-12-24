import Percolator.Vault.Impl.VaultQueue
import Percolator.Matchers.Impl.OracleAmmBase
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslBoundCpiExt

/-!
# Percolator.Vault.Impl.VaultPause

Op 7 Pause and Op 8 Reopen. Accounts: vault, portfolio, authority, matcher program, matcher context, then the markets
of the open positions. A pause writes the slot into the vault and tells the vault's AMM to stop; a reopen clears the
slot and tells the AMM to go on. Nothing dispatches to them yet.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop
open LeanSVM.Verify.VerifiedHandler (AccountSpec)
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslGenericEntry
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher

structure Pause where
  pending : UInt64
  total : UInt64
  free : UInt64
  locked : UInt64
  margin : UInt64
  /-- A liquidation AMM's `paused` byte is 1: it never quotes, so it is not called. -/
  liquidation : Bool
  /-- Bump of the vault's authority, which signs the call to the AMM. -/
  bump : UInt8

def pauseSpecs : List (Fin 5 × AccountSpec (Fin 5)) :=
  [(0, vaultSpec),
    (1, { minSize := PflOff.size, tag := some (PflOff.magic, MAGIC_PORTFOLIO), errTag := PErr.invalidMagic }),
    (4, { writable := true, owner := .account 3, minSize := AmmOff.size,
          tag := some (AmmOff.magic, MAGIC_MRET) })]

/-- The portfolio is the vault's and its authority is account 2; the matcher and its context are the ones they
    name. -/
@[inline] def ownAmm {l : Nat} : Query (Fin 5) l Unit := do
  exactSize 0 PvOff.size
  check (← same (.owner 1) (.field 0 PvOff.percProg)) VErr.progMismatch
  check (← same (.account 1) (.field 0 PvOff.vaultPortfolio)) VErr.pflMismatch
  exactSize 1 PflOff.size
  check (← same (.field 1 PflOff.owner) (.account 2)) VErr.pflMismatch
  check (← same (.account 3) (.field 0 PvOff.allowedMatcherProg)) VErr.progMismatch
  check (← same (.account 4) (.field 1 PflOff.matcherCtx)) VErr.pflMismatch
  exactSize 4 AmmOff.size

/-- A market of Core, looked up among the accounts after the fifth. Its owner is checked against the vault's. -/
def positionMarketSpec : AccountSpec (Option (Fin 5)) :=
  { minSize := Market.size, tag := some (MktOff.magic, MAGIC_MARKET), errTag := PErr.invalidMagic }

/-- The market's owner is the vault's Core. -/
@[inline] def ownedByCore {l : Nat} : Query (Option (Fin 5)) l Unit := do
  check (← same (.owner none) (.field (some 0) PvOff.percProg)) VErr.progMismatch

/-- Position `i` of the portfolio holds no unbooked gain of a market that is not resolved. A market books by moving its
    index K; a position is booked at the K it records. -/
@[inline] def booked {l : Nat} (i : Fin 8) : Query (Fin 5) l Unit := do
  let active ← (legs (1 : Fin 5)).byte i LegOff.active.toNat
  let side ← (legs (1 : Fin 5)).byte i LegOff.side.toNat
  if active != 0 && side != SIDE_FLAT then
    findTrailing ((legs 1).key i LegOff.market.toNat) PErr.stalePortfolioLeg PErr.aliasedAccounts
      positionMarketSpec do
      ownedByCore
      requireLamports none
      exactSize none Market.size
      let k ← word none (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      let entry ← (legs (some (1 : Fin 5))).word i LegOff.entryK.toNat
      let resolved := (← byte none MktOff.status) == STATUS_RESOLVED
      check (resolved || k <= entry) PErr.stalePortfolioLeg
  else
    Pure.pure ()

def pauseRead : Query (Fin 5) 1 Pause := do
  ownAmm
  let pending ← word 0 PvOff.totalPendingShares
  check (pending != 0) PErr.insufficientFunds
  check ((← word 0 PvOff.ammExitEpoch) == 0) VErr.capExceeded
  (legs (1 : Fin 5)).allSlots booked
  let total ← word 0 PvOff.totalShares
  let free ← word 1 PflOff.capital
  let locked ← word 1 PflOff.totalLockedMm
  let margin ← word 1 PflOff.totalIm
  let paused ← byte 4 AmmOff.paused
  let bump ← byte 0 PvOff.pdaBump
  return ⟨pending, total, free, locked, margin, paused == 1, bump⟩

/-- The queued shares, at their value now, are more than the free cash, or paying them would leave margin above a
    fifth of the remaining equity. Slot 0 is refused: a 0 in the vault means "not paused". -/
def pauseCompute (a : Pause) (slot : UInt64) : Scalar Unit := do
  Scalar.require (slot != 0) PErr.insufficientFunds
  let value ← Scalar.add a.free a.locked
  let queued ← Scalar.mulDiv a.pending value a.total
  let rest ← Scalar.sub value queued
  Scalar.require (a.free < queued || rest / 5 < a.margin) PErr.insufficientFunds

/-- Stop quoting: the AMM's Op 3, signed by the vault's authority. -/
def stopCall : BoundCpiSpecExt (Fin 5) Pause Unit :=
  .signed (.field 0 PvOff.allowedMatcherProg) 3 256 16
    (fun _ _ _ => IxBytes.u8 3 IxBytes.nil)
    (fun _ _ _ => BoundEntries.cons 4 true false
      (BoundEntries.cons 1 false false (BoundEntries.cons 2 false true BoundEntries.nil)))
    (fun a _ _ => { tag := TAG_PV_AUTH, seed1 := some (.account 0), bump := a.bump })

def pause (_now : UInt64) : Handler 1 (Fin 5) 1 Pause Unit where
  targets := fun _ => 0
  specs := pauseSpecs
  errAlias := PErr.aliasedAccounts
  read := pauseRead
  compute := pauseCompute
  fields := fun _ _ slot _ => Writes.put PvOff.ammExitEpoch slot Writes.nil
  event := fun a slot _ => ⟨7, a.pending, slot, 0, 0⟩
  after := fun a slot b p => if !a.liquidation then stopCall.toAfter a slot b p else Pure.pure ()

def pauseEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry pause getClockSlot PErr.aliasedAccounts input

/-! ### Op 8 Reopen -/

structure Reopen where
  /-- Neither is nobody waiting nor the day over, so the vault must be able to pay. -/
  mustPay : Bool
  pending : UInt64
  total : UInt64
  free : UInt64
  locked : UInt64
  margin : UInt64
  /-- The AMM has an exit pending, so it is told to cancel it. -/
  stopping : Bool
  bump : UInt8

/-- Slots after every earlier request is due at which a vault that can pay reopens, and at which any vault does. -/
def REOPEN_AFTER : UInt64 := 750
def PAUSE_MAX : UInt64 := 216000

/-- `freshLeg` of a reopen, where the portfolio is account 1. -/
@[inline] def reopenLeg {l : Nat} (on : Bool) (now : UInt64) (i : Fin 8) : Query (Fin 5) l Unit :=
  freshLeg on 1 positionMarketSpec (do
    ownedByCore
    requireLamports none) now i

def reopenRead (now : UInt64) : Query (Fin 5) 1 Reopen := do
  ownAmm
  let since ← word 0 PvOff.ammExitEpoch
  check (since != 0 && since <= now) VErr.capExceeded
  let delay ← word 0 PvOff.withdrawDelaySlots
  let lockup ← word 0 PvOff.lockupSlots
  let wait := if delay < lockup then lockup else delay
  let pending ← word 0 PvOff.totalPendingShares
  let past := now - since
  let over := wait <= past && PAUSE_MAX <= past - wait
  let mustPay := pending != 0 && !over
  check (!mustPay || (wait <= past && REOPEN_AFTER <= past - wait)) PErr.insufficientFunds
  (legs (1 : Fin 5)).allSlots (reopenLeg mustPay now)
  let total ← word 0 PvOff.totalShares
  let free ← word 1 PflOff.capital
  let locked ← word 1 PflOff.totalLockedMm
  let margin ← word 1 PflOff.totalIm
  let exit ← word 4 AmmOff.exitRequestSlot
  let bump ← byte 0 PvOff.pdaBump
  return ⟨mustPay, pending, total, free, locked, margin, exit != 0, bump⟩

/-- The opposite of the test of a pause. -/
@[inline] def canPay (a : Reopen) : Scalar Unit := do
  let value ← Scalar.add a.free a.locked
  let queued ← Scalar.mulDiv a.pending value a.total
  let rest ← Scalar.sub value queued
  Scalar.require (queued <= a.free && a.margin <= rest / 5) PErr.insufficientFunds

def reopenCompute (a : Reopen) (_slot : UInt64) : Scalar Unit :=
  if a.mustPay then canPay a else Pure.pure ()

/-- Quote again: the AMM's Op 4, signed by the vault's authority. -/
def resumeCall : BoundCpiSpecExt (Fin 5) Reopen Unit :=
  .signed (.field 0 PvOff.allowedMatcherProg) 3 256 16
    (fun _ _ _ => IxBytes.u8 4 IxBytes.nil)
    (fun _ _ _ => BoundEntries.cons 4 true false
      (BoundEntries.cons 1 false false (BoundEntries.cons 2 false true BoundEntries.nil)))
    (fun a _ _ => { tag := TAG_PV_AUTH, seed1 := some (.account 0), bump := a.bump })

def reopen (now : UInt64) : Handler 1 (Fin 5) 1 Reopen Unit where
  targets := fun _ => 0
  specs := pauseSpecs
  errAlias := PErr.aliasedAccounts
  read := reopenRead now
  compute := reopenCompute
  fields := fun _ _ _ _ => Writes.put PvOff.ammExitEpoch 0 Writes.nil
  event := fun a slot _ => ⟨8, a.pending, slot, 0, 0⟩
  after := fun a slot b p => if a.stopping then resumeCall.toAfter a slot b p else Pure.pure ()

def reopenEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry reopen getClockSlot PErr.aliasedAccounts input

end Percolator.PercolatorVault.Queue
