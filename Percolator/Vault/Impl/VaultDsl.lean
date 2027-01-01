import Percolator.Vault.Impl.Layout
import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.Token2022Specs

/-!
# Percolator.Vault.Impl.VaultDsl

Declarative stages of the vault queue and exit instructions: Op 3 guards, compute and writes,
the whole Op 5 / Op 6 two-account updates, and the Op 7 / Op 8 guards.
-/
namespace Percolator.PercolatorVault

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Op 3 `WithdrawVault`: guards, compute, writes -/

inductive WithdrawPos where
  | vault | receipt | owner | destTok | dex | vaultPfl | vaultAuthPda | mint | dexVault | tokProg | percProg

structure WithdrawRead where
  burnSh : UInt64
  lockup : UInt64
  curPend : UInt64
  totSh : UInt64
  delay : UInt64
  bump : UInt8
  lastDepSlot : UInt64
  pendingSh : UInt64
  curSh : UInt64
  unlockSlot : UInt64
  reqSlot : UInt64
  exitCap : UInt64
  oldMin : UInt64
  lastAccrual : UInt64
  cum : UInt64
  preIm : UInt64
  freeCap : UInt64
  lockedMm : UInt64
  epoch : UInt64
  armed : UInt64
  stamp : UInt64

structure WithdrawPlan where
  payout : UInt64
  newVaultPend : UInt64
  newTotSh : UInt64
  newRecSh : UInt64
  newMin : UInt64
  newCum : UInt64
  newRecPend : UInt64
  newReqSlot : UInt64
  newUnlock : UInt64
  newExitCap : UInt64
  newArmed : UInt64

section WithdrawScalar
open LeanSVM.Verify.Query

@[inline] def pvCheckTokenProg {ι : Type} {l : Nat} (i : ι) : LeanSVM.Verify.Query ι l Unit where
  run p := checkSplTokenProg (p.slot i)
  eval x := if decide (x.key i = LeanSVM.Verify.splTokenProgId ∨
      x.key i = LeanSVM.Verify.splToken2022ProgId) then .ok () else .error PErr.invalidTokenProg
  bounded _ := True
  valid {x p s} h _ := by
    have hk := h.key (.account i) trivial
    dsimp only [Key.ptr, Key.get] at hk
    unfold checkSplTokenProg LeanSVM.Token2022.checkTokenOr2022ProgWithErr
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, result]
    rw [(LeanSVM.Verify.Token2022Specs.keyIsSplToken_spec ..).mpr ⟨rfl, rfl⟩]
    dsimp only
    rw [(LeanSVM.Verify.Token2022Specs.keyIsToken2022_spec ..).mpr ⟨rfl, rfl⟩, hk, Bool.decide_or]
    dsimp only
    split
    all_goals rfl

@[noinline] def pvAccrueCum (cum shares pending curSlot lastSlot : UInt64) : UInt64 :=
  let active := if shares >= pending then shares - pending else 0
  let dt := if curSlot > lastSlot then curSlot - lastSlot else 0
  satAdd64 cum (satMul64 active dt)

@[noinline] def pvNeedCap (delay curSh burnSh pendingSh : UInt64) : UInt64 :=
  if delay > 0 then 1
  else if curSh != burnSh && pendingSh > 0 && burnSh < pendingSh then 1
  else 0

@[noinline] def pvQueueSlotAfter (pending burn val : UInt64) : UInt64 :=
  if pending > 0 && burn >= pending then 0 else val

@[noinline] def pvQueueCapAfter (pending burn exitCap usedCap : UInt64) : UInt64 :=
  if pending == 0 then exitCap
  else if burn >= pending then 0
  else exitCap - usedCap

@[inline] def mkWithdrawPlan (a : WithdrawRead) (slot : UInt64)
    (newVaultPend payout usedCap : UInt64) : WithdrawPlan :=
  let newTotSh := a.totSh - a.burnSh
  let newRecSh := a.curSh - a.burnSh
  let newMin := if a.oldMin <= newRecSh then a.oldMin else newRecSh
  let newCum := pvAccrueCum a.cum a.curSh a.pendingSh slot a.lastAccrual
  let newRecPend := if a.burnSh >= a.pendingSh then 0 else a.pendingSh - a.burnSh
  let newReqSlot := pvQueueSlotAfter a.pendingSh a.burnSh a.reqSlot
  let newUnlock := pvQueueSlotAfter a.pendingSh a.burnSh a.unlockSlot
  let newExitCap := pvQueueCapAfter a.pendingSh a.burnSh a.exitCap usedCap
  let pendDec := if a.burnSh >= a.pendingSh then a.pendingSh else a.burnSh
  let newArmed := pvArmedAfter a.epoch a.stamp a.armed pendDec
  ⟨payout, newVaultPend, newTotSh, newRecSh, newMin, newCum, newRecPend, newReqSlot, newUnlock,
    newExitCap, newArmed⟩

@[inline] def withdrawComputeSpec (a : WithdrawRead) (slot : UInt64) : Scalar WithdrawPlan := do
  let unlockSlot ← Scalar.add a.lastDepSlot a.lockup
  Scalar.require (slot >= unlockSlot) VErr.lockupActive
  Scalar.require (a.preIm == 0 || slot > a.lastDepSlot) VErr.lockupActive
  let pendDec := if a.burnSh >= a.pendingSh then a.pendingSh else a.burnSh
  let newVaultPend ← Scalar.sub a.curPend pendDec
  Scalar.require (a.burnSh > 0 && a.burnSh <= a.curSh && a.curSh <= a.totSh &&
    a.totSh - a.burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds
  let cap ← Scalar.add a.freeCap a.lockedMm
  let livePayout ← Scalar.mulDiv a.burnSh cap a.totSh
  Scalar.require (a.delay == 0 || a.pendingSh > 0) VErr.withdrawNotRequested
  Scalar.require (a.delay == 0 || a.burnSh <= a.pendingSh) VErr.withdrawExceedsRequest
  Scalar.require (a.delay == 0 || slot >= a.unlockSlot) VErr.withdrawTimerActive
  let needCap := pvNeedCap a.delay a.curSh a.burnSh a.pendingSh
  let capNum := if needCap != 0 then a.burnSh else 0
  let capDen := if needCap != 0 then a.pendingSh else 1
  let usedCap ← Scalar.mulDiv capNum a.exitCap capDen
  let payout := if a.delay > 0 then (if livePayout <= usedCap then livePayout else usedCap) else livePayout
  return mkWithdrawPlan a slot newVaultPend payout usedCap

@[inline] def withdrawComputeRun (a : WithdrawRead) (slot : UInt64) : SolanaM WithdrawPlan := do
  let unlockSlot ← checkedAdd64 a.lastDepSlot a.lockup
  SolanaM.require (slot >= unlockSlot) VErr.lockupActive
  SolanaM.require (a.preIm == 0 || slot > a.lastDepSlot) VErr.lockupActive
  let pendDec := if a.burnSh >= a.pendingSh then a.pendingSh else a.burnSh
  let newVaultPend ← checkedSub64 a.curPend pendDec
  SolanaM.require (a.burnSh > 0 && a.burnSh <= a.curSh && a.curSh <= a.totSh &&
    a.totSh - a.burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds
  let cap ← checkedAdd64 a.freeCap a.lockedMm
  let livePayout ← mulDiv64 a.burnSh cap a.totSh
  SolanaM.require (a.delay == 0 || a.pendingSh > 0) VErr.withdrawNotRequested
  SolanaM.require (a.delay == 0 || a.burnSh <= a.pendingSh) VErr.withdrawExceedsRequest
  SolanaM.require (a.delay == 0 || slot >= a.unlockSlot) VErr.withdrawTimerActive
  let needCap := pvNeedCap a.delay a.curSh a.burnSh a.pendingSh
  let capNum := if needCap != 0 then a.burnSh else 0
  let capDen := if needCap != 0 then a.pendingSh else 1
  let usedCap ← mulDiv64 capNum a.exitCap capDen
  let payout := if a.delay > 0 then (if livePayout <= usedCap then livePayout else usedCap) else livePayout
  return mkWithdrawPlan a slot newVaultPend payout usedCap

private theorem withdrawCompute_run_eq (a : WithdrawRead) (slot : UInt64) :
    (withdrawComputeSpec a slot).run = withdrawComputeRun a slot := by
  simp only [withdrawComputeSpec, withdrawComputeRun, Scalar.add, Scalar.sub, Scalar.mulDiv,
    Scalar.require, Scalar.bind, Scalar.pure, Bind.bind, Pure.pure]

@[inline] def withdrawCompute (a : WithdrawRead) (slot : UInt64) : Scalar WithdrawPlan :=
  ⟨withdrawComputeRun a slot, (withdrawComputeSpec a slot).eval,
    fun s => withdrawCompute_run_eq a slot ▸ (withdrawComputeSpec a slot).valid s⟩

end WithdrawScalar

open WithdrawPos LeanSVM.Verify.Query in
@[inline] def withdrawQuery : LeanSVM.Verify.Query WithdrawPos 9 WithdrawRead := do
  check (← signer owner) Err.missingRequiredSignature
  check (← writable vault) Err.invalidAccountData
  check (← writable receipt) Err.invalidAccountData
  check (← writable owner) Err.invalidAccountData
  check (!(← same (.account vault) (.account receipt))) PErr.aliasedAccounts
  check (!(← same (.account receipt) (.account owner))) PErr.aliasedAccounts
  specialize (do
    check (← same (.owner vault) .program) Err.illegalOwner
    check ((← size vault) == PvOff.size) Err.invalidAccountData
    check ((← tag vault PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic)
    (fun p => checkPvVault (p.slot vault) p.pid) rfl
  check (← same (.account percProg) (.field vault PvOff.percProg)) VErr.progMismatch
  check (← same (.account dex) (.field vault PvOff.dex)) PErr.dexMismatch
  pvCheckTokenProg tokProg
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == PvRecOff.size) Err.invalidAccountData
  check ((← tag receipt PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  check (← same (.field receipt PvRecOff.vault) (.account vault)) VErr.vaultMismatch
  check (← same (.field receipt PvRecOff.owner) (.account owner)) PErr.ownerMismatch
  check (← same (.account vaultPfl) (.field vault PvOff.vaultPortfolio)) VErr.pflMismatch
  check (← same (.owner vaultPfl) (.account percProg)) Err.illegalOwner
  check ((← size vaultPfl) == PflOff.size) Err.invalidAccountData
  check ((← tag vaultPfl PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  let burnSh ← arg 1
  let lockup ← word vault PvOff.lockupSlots
  let curPend ← word vault PvOff.totalPendingShares
  let totSh ← word vault PvOff.totalShares
  let delay ← word vault PvOff.withdrawDelaySlots
  let bump ← byte vault PvOff.pdaBump
  let lastDepSlot ← word receipt PvRecOff.lastDepositSlot
  let pendingSh ← word receipt PvRecOff.pendingWithdrawShares
  let curSh ← word receipt PvRecOff.shares
  let unlockSlot ← word receipt PvRecOff.withdrawUnlockSlot
  let reqSlot ← word receipt PvRecOff.withdrawRequestSlot
  let exitCap ← word receipt PvRecOff.exitCapPayout
  let oldMin ← word receipt PvRecOff.minShares
  let lastAccrual ← word receipt PvRecOff.lastAccrualSlot
  let cum ← word receipt PvRecOff.cumShareSlots
  let preIm ← word vaultPfl PflOff.totalIm
  let freeCap ← word vaultPfl PflOff.capital
  let lockedMm ← word vaultPfl PflOff.totalLockedMm
  let epoch ← word vault PvOff.ammExitEpoch
  let armed ← word vault PvOff.armedPendingShares
  let word0 ← word receipt PvRecOff.magic
  return ⟨burnSh, lockup, curPend, totSh, delay, bump, lastDepSlot, pendingSh, curSh, unlockSlot,
    reqSlot, exitCap, oldMin, lastAccrual, cum, preIm, freeCap, lockedMm, epoch, armed, pvStampOf word0⟩

@[inline] def withdrawVaultWrites (_a : WithdrawRead) (_slot : UInt64) (b : WithdrawPlan) :
    LeanSVM.Writes :=
  .put PvOff.totalPendingShares b.newVaultPend <|
  .put PvOff.totalShares b.newTotSh <|
  .put PvOff.armedPendingShares b.newArmed .nil

@[inline] def withdrawReceiptWrites (_a : WithdrawRead) (slot : UInt64) (b : WithdrawPlan) :
    LeanSVM.Writes :=
  .put PvRecOff.cumShareSlots b.newCum <|
  .put PvRecOff.lastAccrualSlot slot <|
  .put PvRecOff.shares b.newRecSh <|
  .put PvRecOff.minShares b.newMin <|
  .put PvRecOff.pendingWithdrawShares b.newRecPend <|
  .put PvRecOff.withdrawRequestSlot b.newReqSlot <|
  .put PvRecOff.withdrawUnlockSlot b.newUnlock <|
  .put PvRecOff.exitCapPayout b.newExitCap .nil

/-! ### Op 5 `RequestWithdrawVault` -/

inductive RequestPos where
  | vault | receipt | owner | vaultPfl | percProg

structure RequestRead where
  reqShares : UInt64
  curSh : UInt64
  totSh : UInt64
  delay : UInt64
  oldPend : UInt64
  lastSlot : UInt64
  cum : UInt64
  freeCap : UInt64
  lockedMm : UInt64
  epoch : UInt64

structure RequestPlan where
  unlockSlot : UInt64
  capPayout : UInt64
  newPend : UInt64
  newCum : UInt64

section RequestScalar
open LeanSVM.Verify.Query

@[inline] def requestComputeSpec (a : RequestRead) (slot : UInt64) : Scalar RequestPlan := do
  let unlockSlot ← Scalar.add slot a.delay
  let totCap ← Scalar.add a.freeCap a.lockedMm
  let capPayout ← Scalar.ite (totCap == 0)
    (Pure.pure 0)
    (Scalar.mulDiv a.reqShares totCap a.totSh)
  let newPend ← Scalar.add a.oldPend a.reqShares
  let dt := if slot > a.lastSlot then slot - a.lastSlot else 0
  let newCum := satAdd64 a.cum (satMul64 a.curSh dt)
  return ⟨unlockSlot, capPayout, newPend, newCum⟩

@[inline] def requestComputeRun (a : RequestRead) (slot : UInt64) : SolanaM RequestPlan := do
  let unlockSlot ← checkedAdd64 slot a.delay
  let totCap ← checkedAdd64 a.freeCap a.lockedMm
  let capPayout ← if totCap == 0 then Pure.pure 0 else mulDiv64 a.reqShares totCap a.totSh
  let newPend ← checkedAdd64 a.oldPend a.reqShares
  let dt := if slot > a.lastSlot then slot - a.lastSlot else 0
  let newCum := satAdd64 a.cum (satMul64 a.curSh dt)
  return ⟨unlockSlot, capPayout, newPend, newCum⟩

private theorem requestCompute_run_eq (a : RequestRead) (slot : UInt64) :
    (requestComputeSpec a slot).run = requestComputeRun a slot := by
  have hPure : ∀ {α β} (x : α) (f : α → SolanaM β), (SolanaM.pure x).bind f = f x :=
    fun _ _ => rfl
  have hIte : ∀ {α β} (p : Prop) [Decidable p] (t e : SolanaM α) (f : α → SolanaM β),
      (if p then t else e).bind f = if p then t.bind f else e.bind f := by
    intro α β p _ t e f
    split
    all_goals rfl
  simp only [requestComputeSpec, requestComputeRun, Scalar.ite, Scalar.add, Scalar.mulDiv,
    Scalar.bind, Scalar.pure, Bind.bind, Pure.pure, hIte, hPure]

@[inline] def requestCompute (a : RequestRead) (slot : UInt64) : Scalar RequestPlan :=
  ⟨requestComputeRun a slot, (requestComputeSpec a slot).eval,
    fun s => requestCompute_run_eq a slot ▸ (requestComputeSpec a slot).valid s⟩

end RequestScalar

open RequestPos LeanSVM.Verify.Query in
@[inline] def requestQuery : LeanSVM.Verify.Query RequestPos 9 RequestRead := do
  check (!(← same (.account vault) (.account receipt))) PErr.aliasedAccounts
  check (← writable vault) Err.invalidAccountData
  check (← writable receipt) Err.invalidAccountData
  check (← signer owner) Err.missingRequiredSignature
  specialize (do
    check (← same (.owner vault) .program) Err.illegalOwner
    check ((← size vault) == PvOff.size) Err.invalidAccountData
    check ((← tag vault PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic)
    (fun p => checkPvVault (p.slot vault) p.pid) rfl
  check (← same (.account percProg) (.field vault PvOff.percProg)) VErr.progMismatch
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == PvRecOff.size) Err.invalidAccountData
  check ((← tag receipt PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  check (← same (.field receipt PvRecOff.vault) (.account vault)) VErr.vaultMismatch
  check (← same (.field receipt PvRecOff.owner) (.account owner)) PErr.ownerMismatch
  let reqShares ← arg 1
  let curSh ← word receipt PvRecOff.shares
  let totSh ← word vault PvOff.totalShares
  check (reqShares > 0 && reqShares <= curSh && curSh <= totSh &&
         totSh - reqShares >= DEAD_PV_SHARES) PErr.insufficientFunds
  check ((← word receipt PvRecOff.pendingWithdrawShares) == 0) VErr.withdrawAlreadyPending
  check (← same (.account vaultPfl) (.field vault PvOff.vaultPortfolio)) VErr.pflMismatch
  check (← same (.owner vaultPfl) (.account percProg)) Err.illegalOwner
  check ((← size vaultPfl) == PflOff.size) Err.invalidAccountData
  check ((← tag vaultPfl PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  let delay ← word vault PvOff.withdrawDelaySlots
  let oldPend ← word vault PvOff.totalPendingShares
  let lastSlot ← word receipt PvRecOff.lastAccrualSlot
  let cum ← word receipt PvRecOff.cumShareSlots
  let freeCap ← word vaultPfl PflOff.capital
  let lockedMm ← word vaultPfl PflOff.totalLockedMm
  let epoch ← word vault PvOff.ammExitEpoch
  return ⟨reqShares, curSh, totSh, delay, oldPend, lastSlot, cum, freeCap, lockedMm, epoch⟩

@[inline] def requestAction : LeanSVM.Verify.Query.Update2 RequestPos 9 RequestRead RequestPlan where
  first := .vault
  second := .receipt
  read := requestQuery
  compute := requestCompute
  fields₁ := fun _ _ b => .put PvOff.totalPendingShares b.newPend .nil
  fields₂ := fun a slot b =>
    .put PvRecOff.cumShareSlots b.newCum <|
    .put PvRecOff.lastAccrualSlot slot <|
    .put PvRecOff.pendingWithdrawShares a.reqShares <|
    .put PvRecOff.withdrawRequestSlot slot <|
    .put PvRecOff.withdrawUnlockSlot b.unlockSlot <|
    .put PvRecOff.exitCapPayout b.capPayout <|
    .put PvRecOff.magic (pvStampWord a.epoch) .nil
  event := fun a slot b => ⟨EVT_PV_REQ_WITHDRAW, a.reqShares, b.unlockSlot, b.capPayout, slot⟩

/-! ### Op 6 `CancelWithdrawVault` -/

inductive CancelPos where
  | vault | receipt | owner

structure CancelRead where
  oldPend : UInt64
  curPend : UInt64
  shares : UInt64
  lastSlot : UInt64
  cum : UInt64
  epoch : UInt64
  armed : UInt64
  stamp : UInt64

open CancelPos LeanSVM.Verify.Query in
@[inline] def cancelQuery : LeanSVM.Verify.Query CancelPos 1 CancelRead := do
  check (!(← same (.account vault) (.account receipt))) PErr.aliasedAccounts
  check (← writable vault) Err.invalidAccountData
  check (← writable receipt) Err.invalidAccountData
  check (← signer owner) Err.missingRequiredSignature
  specialize (do
    check (← same (.owner vault) .program) Err.illegalOwner
    check ((← size vault) == PvOff.size) Err.invalidAccountData
    check ((← tag vault PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic)
    (fun p => checkPvVault (p.slot vault) p.pid) rfl
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == PvRecOff.size) Err.invalidAccountData
  check ((← tag receipt PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  check (← same (.field receipt PvRecOff.vault) (.account vault)) VErr.vaultMismatch
  check (← same (.field receipt PvRecOff.owner) (.account owner)) PErr.ownerMismatch
  let oldPend ← word receipt PvRecOff.pendingWithdrawShares
  let curPend ← word vault PvOff.totalPendingShares
  let shares ← word receipt PvRecOff.shares
  let lastSlot ← word receipt PvRecOff.lastAccrualSlot
  let cum ← word receipt PvRecOff.cumShareSlots
  let epoch ← word vault PvOff.ammExitEpoch
  let armed ← word vault PvOff.armedPendingShares
  let word0 ← word receipt PvRecOff.magic
  return ⟨oldPend, curPend, shares, lastSlot, cum, epoch, armed, pvStampOf word0⟩

structure CancelPlan where
  newPend : UInt64
  newCum : UInt64
  newArmed : UInt64

/-- Issue #378: a request queued before the arm may be cancelled only if no other armed shares would
    remain, so cancels cannot shrink the snapshot Op 8 waits for. -/
@[inline] def pvCancelHeld (epoch stamp armed pending : UInt64) : Bool :=
  stamp < epoch && 0 < pending && pending < armed

@[inline] def cancelCompute (a : CancelRead) (slot : UInt64) :
    LeanSVM.Verify.Query.Scalar CancelPlan :=
  (LeanSVM.Verify.Query.Scalar.require (!pvCancelHeld a.epoch a.stamp a.armed a.oldPend)
    VErr.withdrawAlreadyPending).bind fun _ =>
  (LeanSVM.Verify.Query.Scalar.sub a.curPend a.oldPend).bind fun newPend =>
    let active := if a.shares >= a.oldPend then a.shares - a.oldPend else 0
    let dt := if slot > a.lastSlot then slot - a.lastSlot else 0
    Pure.pure ⟨newPend, satAdd64 a.cum (satMul64 active dt),
      pvArmedAfter a.epoch a.stamp a.armed a.oldPend⟩

@[inline] def cancelAction :
    LeanSVM.Verify.Query.Update2 CancelPos 1 CancelRead CancelPlan where
  first := .vault
  second := .receipt
  read := cancelQuery
  compute := cancelCompute
  fields₁ := fun _ _ b =>
    .put PvOff.totalPendingShares b.newPend <|
    .put PvOff.armedPendingShares b.newArmed .nil
  fields₂ := fun _ slot b =>
    .put PvRecOff.cumShareSlots b.newCum <|
    .put PvRecOff.lastAccrualSlot slot <|
    .put PvRecOff.pendingWithdrawShares 0 <|
    .put PvRecOff.withdrawRequestSlot 0 <|
    .put PvRecOff.withdrawUnlockSlot 0 <|
    .put PvRecOff.exitCapPayout 0 <|
    .put PvRecOff.startSlot slot .nil
  event := fun a slot b => ⟨EVT_PV_CANCEL_WITHDRAW, a.oldPend, b.newPend, slot, 0⟩

/-! ### Op 10 `ReleaseEarlyRequest` -/

inductive ReleasePos where
  | vault | receipt

structure ReleaseRead where
  pending : UInt64
  queued : UInt64
  total : UInt64
  lastDeposit : UInt64
  lockup : UInt64
  unlock : UInt64
  asked : UInt64
  epoch : UInt64
  armed : UInt64
  stamp : UInt64

open ReleasePos LeanSVM.Verify.Query in
@[inline] def releaseQuery : LeanSVM.Verify.Query ReleasePos 1 ReleaseRead := do
  check (← writable vault) Err.invalidAccountData
  check (← writable receipt) Err.invalidAccountData
  specialize (do
    check (← same (.owner vault) .program) Err.illegalOwner
    check ((← size vault) == PvOff.size) Err.invalidAccountData
    check ((← tag vault PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic)
    (fun p => checkPvVault (p.slot vault) p.pid) rfl
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == PvRecOff.size) Err.invalidAccountData
  check ((← tag receipt PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  check (← same (.field receipt PvRecOff.vault) (.account vault)) VErr.vaultMismatch
  let pending ← word receipt PvRecOff.pendingWithdrawShares
  let queued ← word vault PvOff.totalPendingShares
  let total ← word vault PvOff.totalShares
  let lastDeposit ← word receipt PvRecOff.lastDepositSlot
  let lockup ← word vault PvOff.lockupSlots
  let unlock ← word receipt PvRecOff.withdrawUnlockSlot
  let asked ← word receipt PvRecOff.withdrawRequestSlot
  let epoch ← word vault PvOff.ammExitEpoch
  let armed ← word vault PvOff.armedPendingShares
  let word0 ← word receipt PvRecOff.magic
  return ⟨pending, queued, total, lastDeposit, lockup, unlock, asked, epoch, armed, pvStampOf word0⟩

structure ReleasePlan where
  newArmed : UInt64

/-- Shares of the other requests in the snapshot. -/
@[inline] def releaseOthers (armed pending : UInt64) : UInt64 :=
  if armed >= pending then armed - pending else 0

/-- Slots a request must be old before Op 10 takes it: with a lockup no longer than the delay, whatever is queued after
    the release is due at least this much later. -/
def RELEASE_MIN_AGE : UInt64 := 150

/-- Takes a request queued before the arm that cannot be paid yet, if all queued shares outside the snapshot (made after
    the arm, released before, and this one) are at most a quarter of the shares left once the other requests of the
    snapshot are paid. Anything payable is settled by Op 9; anything larger keeps its place in the snapshot. -/
@[inline] def releaseCompute (a : ReleaseRead) (slot : UInt64) :
    LeanSVM.Verify.Query.Scalar ReleasePlan :=
  (LeanSVM.Verify.Query.Scalar.require (a.stamp < a.epoch && 0 < a.pending)
    VErr.withdrawNotRequested).bind fun _ =>
  (LeanSVM.Verify.Query.Scalar.add a.asked RELEASE_MIN_AGE).bind fun old =>
  (LeanSVM.Verify.Query.Scalar.require (old <= slot) VErr.withdrawTimerActive).bind fun _ =>
  (LeanSVM.Verify.Query.Scalar.sub a.queued (releaseOthers a.armed a.pending)).bind fun outside =>
  (LeanSVM.Verify.Query.Scalar.sub a.total (releaseOthers a.armed a.pending)).bind fun rest =>
  (LeanSVM.Verify.Query.Scalar.require (outside <= rest / 4) VErr.capExceeded).bind fun _ =>
  (LeanSVM.Verify.Query.Scalar.add a.lastDeposit a.lockup).bind fun lockEnd =>
  (LeanSVM.Verify.Query.Scalar.require (slot < lockEnd || slot < a.unlock)
    VErr.withdrawAlreadyPending).bind fun _ =>
    Pure.pure ⟨pvArmedAfter a.epoch a.stamp a.armed a.pending⟩

@[inline] def releaseAction :
    LeanSVM.Verify.Query.Update2 ReleasePos 1 ReleaseRead ReleasePlan where
  first := .vault
  second := .receipt
  read := releaseQuery
  compute := releaseCompute
  fields₁ := fun _ _ b => .put PvOff.armedPendingShares b.newArmed .nil
  fields₂ := fun a _ _ => .put PvRecOff.magic (pvStampWord a.epoch) .nil
  event := fun a slot b => ⟨EVT_PV_RELEASE_REQUEST, a.pending, b.newArmed, slot, 0⟩

/-! ### Op 7 / Op 8 vault AMM exit guards -/

inductive AmmExitPos where
  | vault | vaultPfl | vaultAuthPda | matcherProg | ammCtx

open AmmExitPos LeanSVM.Verify.Query in
@[inline] def ammExitBaseQuery : LeanSVM.Verify.Query AmmExitPos 0 Unit := do
  specialize (do
    check (← same (.owner vault) .program) Err.illegalOwner
    check ((← size vault) == PvOff.size) Err.invalidAccountData
    check ((← tag vault PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic)
    (fun p => checkPvVault (p.slot vault) p.pid) rfl
  check (← same (.account matcherProg) (.field vault PvOff.allowedMatcherProg))
    VErr.matcherNotAllowed
  check (← same (.account vaultPfl) (.field vault PvOff.vaultPortfolio)) VErr.pflMismatch
  check (← same (.owner vaultPfl) (.field vault PvOff.percProg)) Err.illegalOwner
  check ((← size vaultPfl) == PflOff.size) Err.invalidAccountData
  check ((← tag vaultPfl PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  check (← same (.field vaultPfl PflOff.owner) (.account vaultAuthPda)) VErr.pflMismatch
  check (← same (.account ammCtx) (.field vaultPfl PflOff.matcherCtx)) VErr.matcherNotAllowed
  check (← same (.owner ammCtx) (.field vault PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
  check (← writable ammCtx) Err.invalidAccountData

open AmmExitPos LeanSVM.Verify.Query in
@[inline] def requestAmmExitQuery : LeanSVM.Verify.Query AmmExitPos 0 UInt8 := do
  ammExitBaseQuery
  check (← writable vault) Err.invalidAccountData
  check ((← word vault PvOff.armedPendingShares) == 0) VErr.withdrawAlreadyPending
  check ((← word vault PvOff.ammExitEpoch) < 0xFFFFFFFF) VErr.capExceeded
  let totSh ← word vault PvOff.totalShares
  let pendSh ← word vault PvOff.totalPendingShares
  check (totSh > 0 && pendSh > 0 && pendSh <= totSh) VErr.withdrawNotRequested
  let freeCap ← word vaultPfl PflOff.capital
  let lockedMm ← word vaultPfl PflOff.totalLockedMm
  let totIm ← word vaultPfl PflOff.totalIm
  let totCap ← add freeCap lockedMm
  let pendVal ← mulDiv pendSh totCap totSh
  let remEq := if totCap >= pendVal then totCap - pendVal else 0
  check (pendVal > freeCap || (totIm > 0 && totIm > remEq / 5)) VErr.insufficientLiquidity
  byte vault PvOff.pdaBump

open AmmExitPos LeanSVM.Verify.Query in
@[inline] def cancelAmmExitQuery : LeanSVM.Verify.Query AmmExitPos 0 UInt8 := do
  ammExitBaseQuery
  let armed ← word vault PvOff.armedPendingShares
  check (armed == 0) VErr.withdrawAlreadyPending
  byte vault PvOff.pdaBump

end Percolator.PercolatorVault
