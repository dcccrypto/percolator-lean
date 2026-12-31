import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.TypedRecordForm
import Percolator.Records
import Percolator.Insurance.Impl.Records

/-!
# Companions.OpeningStake

The opening stake of a market stays in the market's loss buffer until the market is RESOLVED.

Who launches a market puts the first money into its buffer pool (`Percolator.InsuranceModule`, kind 1). The pool gives a receipt to
whoever deposits, and the owner of a receipt can take the money out while people trade. Here the owner of that receipt is not the
creator but an address of this program, the lock: one for each market and creator, `["opst", market, creator]`. The lock signs for
the receipt in `Ask` and `Take` only, for the creator only, and only when the market is RESOLVED.

What it does not change: losses are taken from the buffer as before, so the creator gets back what is left. What the creator deposits
later has a receipt of its own and is not locked. Neither the Core nor the InsuranceModule nor the Launcher knows this program.

Instructions (1-byte opcode): 0 `Open`, 1 `Lock`, 2 `Ask`, 3 `Take`. There is no way back from `Lock` and no key that can change a lock.

This program does not know which InsuranceModule and which Core are the right ones. It stores the ones that `Lock` used. Who shows a
market as locked must compare them, the pool and the amount.
-/
set_option autoImplicit false

namespace Companions.OpeningStake

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open Percolator.InsuranceModule.Rec (Pool Receipt)

/-- "opst" -/
def TAG_LOCK : UInt32 := 0x7473706F

def EVT_OPEN : UInt64 := 191
def EVT_LOCK : UInt64 := 192
def EVT_ASK  : UInt64 := 193
def EVT_TAKE : UInt64 := 194

namespace OErr
  /-- The market is not RESOLVED: the stake is locked. -/
  def locked       : UInt64 := 1400
  def wrongCreator : UInt64 := 1401
  def wrongMarket  : UInt64 := 1402
  def wrongPool    : UInt64 := 1403
  def wrongProgram : UInt64 := 1404
  def usedBefore   : UInt64 := 1405
  def notUsed      : UInt64 := 1406
  def wrongReceipt : UInt64 := 1407
end OErr

/-- One lock. All after `creator` is zero until `Lock`, and never changes after it. -/
svm_struct Record marker "PLOS" error Percolator.PErr.invalidMagic where
  | bump      : u8     @ 4
  | reserved  : u8     @ 5
  | reserved2 : u16    @ 6
  | market    : pubkey @ 8
  | creator   : pubkey @ 40
  | pool      : pubkey @ 72
  | receipt   : pubkey @ 104
  | insurance : pubkey @ 136
  | core      : pubkey @ 168
  | marketId  : u64    @ 200
  | amount    : u64    @ 208
  | lockedAt  : u64    @ 216

/-! ### Op 0: Open -/

accounts Open := lock, creator, mkt, sys

structure OpenView where
  ixLen : UInt64
  market : Pubkey
  creator : Pubkey

def nobody : Pubkey := ⟨0, 0, 0, 0⟩

/-- The record, at the one address of this market and creator. It is paid by the creator. -/
@[inline] def newLock : CreateCall (Fin Open.count) OpenView Unit where
  address := { tag := TAG_LOCK, seed1 := .account Open.mkt, seed2 := .account Open.creator, account := Open.lock }
  payer := Open.creator
  system := Open.sys
  size := Record.size
  contents := fun v _ _ bump => Record.init
    { bump, reserved := 0, reserved2 := 0, market := v.market, creator := v.creator, pool := nobody, receipt := nobody, insurance := nobody, core := nobody
      marketId := 0, amount := 0, lockedAt := 0 }

open Open in
/-- Op 0 (`Open`): make the record. The market need not exist yet, so this can go ahead of the launch.
    Accounts: `lock (W), creator (W, S), mkt, sys`. Ix data: `[0]`. -/
@[inline] def openLock (_ : UInt64) : VerifiedHandlerN 0 (Fin Open.count) 1 OpenView Unit where
  targets := nofun
  specs := [(lock, { writable := true }), (creator, { signer := true, writable := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    let ixLen ← Query.ixLen
    return { ixLen, market := ← readKey mkt, creator := ← readKey creator }
  compute := fun v _ => Scalar.require (v.ixLen == 1) Err.invalidInstructionData
  fields := nofun
  event := fun _ slot _ => ⟨EVT_OPEN, slot, 0, 0, 0⟩

def openEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Open.count (fun input =>
    unroll_entry (Handler.createEntry newLock openLock PErr.aliasedAccounts input)) (input := input)

/-! ### Op 1: Lock -/

accounts Lock := lock, creator, pool, receipt, dex, mkt, src, mint, vault, token, core, insurance

structure LockView where
  amount : UInt64
  least : UInt64
  marketId : UInt64
  pool : Pubkey
  receipt : Pubkey
  insurance : Pubkey
  core : Pubkey

/-- The address that signs: the lock's own, with the bump that `Open` stored. -/
@[inline] def lockSigns : PdaCheck (Fin Lock.count) where
  tag := TAG_LOCK
  seed1 := .account Lock.mkt
  seed2 := .account Lock.creator
  account := Lock.lock

open Lock in
/-- InsuranceModule `Deposit(amount, least)`. The lock is the owner of the receipt and moves the creator's money, which the creator
    has approved for it. The creator's own signature is not passed on. -/
@[inline] def depositCpi : BoundCpiSpecExt (Fin Lock.count) LockView Unit :=
  .unsigned (.account insurance) insurance 760 80
    (fun a _ _ => .u8 1 <| .u64 a.amount <| .u64 a.least .nil)
    (fun _ _ _ =>
      .cons pool true false <| .cons receipt true true <| .cons lock false true <| .cons dex true false <|
      .cons mkt true false <| .cons src true false <| .cons mint false false <| .cons vault true false <|
      .cons token false false <| .cons core false false .nil)
    OErr.wrongProgram

open Lock in
/-- Op 1 (`Lock`): put the opening stake into the market's buffer, owned by the lock. Once for each record.
    Accounts: `lock (W), creator (S), pool (W), receipt (W, S), dex (W), mkt (W), src (W), mint, vault (W), token, core, insurance`.
    Ix data: `[1, amount:u64, least:u64]`. -/
@[inline] def lockStake (_ : UInt64) : VerifiedHandlerN 1 (Fin Lock.count) 17 LockView Unit where
  targets := fun _ => lock
  specs := [(lock, Record.account { writable := true }), (creator, { signer := true }),
    (pool, { writable := true, owner := .account insurance, minSize := Pool.size, tag := some (0, Pool.marker),
             errTag := PErr.invalidMagic }),
    (receipt, { writable := true, signer := true, owner := .account insurance }),
    (dex, { writable := true }),
    (mkt, { writable := true, owner := .account core, minSize := Percolator.Rec.Market.size,
            tag := some (0, Percolator.Rec.Market.marker), errTag := PErr.invalidMagic }),
    (src, { writable := true }), (vault, { writable := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (!(← same (.account insurance) .program)) OErr.wrongProgram
    check (← same (Record.q.creator lock) (.account creator)) OErr.wrongCreator
    check (← same (Record.q.market lock) (.account mkt)) OErr.wrongMarket
    check ((← Record.q.amount lock) == 0) OErr.usedBefore
    -- the market's own buffer pool: the one that alone can take money out of this market's buffer
    check ((← Pool.q.poolKind pool) == 1) OErr.wrongPool
    check (← same (Pool.q.market pool) (.account mkt)) OErr.wrongPool
    check (← same (Percolator.Rec.Market.q.bufferAuth mkt) (.account pool)) OErr.wrongPool
    check (← same (Pool.q.percolatorProg pool) (.account core)) OErr.wrongProgram
    let amount ← arg 1
    check (amount > 0) PErr.invalidParams
    return { amount, least := ← arg 9, marketId := ← Percolator.Rec.Market.q.marketId mkt, pool := ← readKey pool
             receipt := ← readKey receipt, insurance := ← readKey insurance, core := ← readKey core }
  compute := fun _ _ => return ()
  fields := fun _ a slot _ => Record.set
    [.pool a.pool, .receipt a.receipt, .insurance a.insurance, .core a.core, .marketId a.marketId, .amount a.amount, .lockedAt slot]
  event := fun a slot _ => ⟨EVT_LOCK, a.amount, a.marketId, slot, 0⟩

def lockEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Lock.count (fun input =>
    unroll_entry (Handler.signedEntry (lockSigns.storedBump Lock.lock Record.bumpOff) lockStake depositCpi
      (dupErr := PErr.aliasedAccounts) (input := input))) (input := input)

/-! ### Op 2: Ask -/

accounts Ask := lock, creator, pool, receipt, mkt, insurance

structure AskView where
  shares : UInt64

@[inline] def askSigns : PdaCheck (Fin Ask.count) where
  tag := TAG_LOCK
  seed1 := .account Ask.mkt
  seed2 := .account Ask.creator
  account := Ask.lock

open Ask in
/-- InsuranceModule `RequestWithdraw(shares)`. -/
@[inline] def requestCpi : BoundCpiSpecExt (Fin Ask.count) AskView Unit :=
  .unsigned (.account insurance) insurance 336 72
    (fun a _ _ => .u8 4 <| .u64 a.shares .nil)
    (fun _ _ _ => .cons pool false false <| .cons receipt true false <| .cons lock false true <| .cons mkt false false .nil)
    OErr.wrongProgram

open Ask in
/-- Op 2 (`Ask`): start the waiting time of the pool. Only the creator, and only when the market is RESOLVED.
    Accounts: `lock, creator (S), pool, receipt (W), mkt, insurance`. Ix data: `[2, shares:u64]`. -/
@[inline] def ask (_ : UInt64) : VerifiedHandlerN 0 (Fin Ask.count) 9 AskView Unit where
  targets := nofun
  specs := [(lock, Record.account {}), (creator, { signer := true }), (receipt, { writable := true }),
    (mkt, { minSize := Percolator.Rec.Market.size, tag := some (0, Percolator.Rec.Market.marker), errTag := PErr.invalidMagic })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (!(← same (.account insurance) .program)) OErr.wrongProgram
    check (← same (Record.q.creator lock) (.account creator)) OErr.wrongCreator
    check (← same (Record.q.market lock) (.account mkt)) OErr.wrongMarket
    check (← same (.owner mkt) (Record.q.core lock)) OErr.wrongProgram
    check (← same (Record.q.insurance lock) (.account insurance)) OErr.wrongProgram
    check ((← Percolator.Rec.Market.q.marketId mkt) == (← Record.q.marketId lock)) OErr.wrongMarket
    check ((← Percolator.Rec.Market.q.status mkt) == STATUS_RESOLVED) OErr.locked
    check ((← Record.q.amount lock) != 0) OErr.notUsed
    check (← same (Record.q.pool lock) (.account pool)) OErr.wrongPool
    check (← same (Record.q.receipt lock) (.account receipt)) OErr.wrongReceipt
    return { shares := ← arg 1 }
  compute := fun _ _ => return ()
  fields := nofun
  event := fun a slot _ => ⟨EVT_ASK, a.shares, slot, 0, 0⟩

def askEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Ask.count (fun input =>
    unroll_entry (Handler.signedEntry (askSigns.storedBump Ask.lock Record.bumpOff) ask requestCpi
      (dupErr := PErr.aliasedAccounts) (input := input))) (input := input)

/-! ### Op 3: Take -/

accounts Take := lock, creator, pool, receipt, dex, mkt, dest, mint, vault, token, core, insurance

structure TakeView where
  shares : UInt64
  least : UInt64

@[inline] def takeSigns : PdaCheck (Fin Take.count) where
  tag := TAG_LOCK
  seed1 := .account Take.mkt
  seed2 := .account Take.creator
  account := Take.lock

open Take in
/-- InsuranceModule `Withdraw(shares, least)` of a buffer pool. -/
@[inline] def withdrawCpi : BoundCpiSpecExt (Fin Take.count) TakeView Unit :=
  .unsigned (.account insurance) insurance 760 80
    (fun a _ _ => .u8 8 <| .u64 a.shares <| .u64 a.least .nil)
    (fun _ _ _ =>
      .cons pool true false <| .cons receipt true false <| .cons lock false true <| .cons dex false false <|
      .cons mkt true false <| .cons dest true false <| .cons mint false false <| .cons vault true false <|
      .cons token false false <| .cons core false false .nil)
    OErr.wrongProgram

open Take in
/-- Op 3 (`Take`): after the waiting time, pay what is left of the stake to the token account that the creator names. Only the
    creator, and only when the market is RESOLVED.
    Accounts: `lock, creator (S), pool (W), receipt (W), dex, mkt (W), dest (W), mint, vault (W), token, core, insurance`.
    Ix data: `[3, shares:u64, least:u64]`. -/
@[inline] def take (_ : UInt64) : VerifiedHandlerN 0 (Fin Take.count) 17 TakeView Unit where
  targets := nofun
  specs := [(lock, Record.account {}), (creator, { signer := true }), (pool, { writable := true }), (receipt, { writable := true }),
    (mkt, { writable := true, minSize := Percolator.Rec.Market.size, tag := some (0, Percolator.Rec.Market.marker),
            errTag := PErr.invalidMagic }),
    (dest, { writable := true }), (vault, { writable := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (!(← same (.account insurance) .program)) OErr.wrongProgram
    check (← same (Record.q.creator lock) (.account creator)) OErr.wrongCreator
    check (← same (Record.q.market lock) (.account mkt)) OErr.wrongMarket
    check (← same (.owner mkt) (Record.q.core lock)) OErr.wrongProgram
    check (← same (Record.q.insurance lock) (.account insurance)) OErr.wrongProgram
    check ((← Percolator.Rec.Market.q.marketId mkt) == (← Record.q.marketId lock)) OErr.wrongMarket
    check ((← Percolator.Rec.Market.q.status mkt) == STATUS_RESOLVED) OErr.locked
    check ((← Record.q.amount lock) != 0) OErr.notUsed
    check (← same (Record.q.pool lock) (.account pool)) OErr.wrongPool
    check (← same (Record.q.receipt lock) (.account receipt)) OErr.wrongReceipt
    return { shares := ← arg 1, least := ← arg 9 }
  compute := fun _ _ => return ()
  fields := nofun
  event := fun a slot _ => ⟨EVT_TAKE, a.shares, slot, 0, 0⟩

def takeEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Take.count (fun input =>
    unroll_entry (Handler.signedEntry (takeSigns.storedBump Take.lock Record.bumpOff) take withdrawCpi
      (dupErr := PErr.aliasedAccounts) (input := input))) (input := input)

/-! ### The program -/

/-- One declared handler for each opcode. -/
def rows : CheckedDispatch.OpcodeRows := [(0, openEntry), (1, lockEntry), (2, askEntry), (3, takeEntry)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

/-- The program is the table. -/
theorem dispatch_rows : dispatch = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (dispatch input) s

end Companions.OpeningStake
