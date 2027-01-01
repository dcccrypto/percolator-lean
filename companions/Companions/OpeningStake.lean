import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.TypedRecordForm
import Percolator.Records
import Percolator.Insurance.Impl.Records
import Companions.PoolLock

/-!
# Companions.OpeningStake

The opening stake of a market stays in the market's loss buffer until the market is RESOLVED, or until the creator's public notice for
his pool has run out, nobody holds a position against the pool and none is open in Core.

Who launches a market puts the first money into its buffer pool (`Percolator.InsuranceModule`, kind 1). The pool gives a receipt to
whoever deposits, and the owner of a receipt can take the money out while people trade. Here the owner of that receipt is not the
creator but an address of this program, the lock: one for each market and creator, `["opst", market, creator]`. To take anything out, the lock signs for
the receipt in `Ask` and `Take` only, for the creator only, and only when the stake is free (`free`).

Why the notice: without bad debt a market is RESOLVED only after its price has stopped. While the token's price is still posted, for another market of the
same token say, anybody can pass it on to this one for cents a day. RESOLVED alone would let a stranger hold the stake for as long. The notice is the RiskController's (`Companions.PoolLock`): the same one that frees the
creator's pool, 7 days ahead, once. So one notice frees both. Only the pool of a user's market has one, in a closed DEX, and only if it was
made after the RiskController's update. So `Lock` takes only a user's market in a closed DEX on terms that allow a pool, and `Open` comes before the market is made.

A market is its address, its DEX and its number: a DEX counts its own markets, so an address can have the same number twice, in two DEXes.

What it does not change: losses are taken from the buffer as before, so the creator gets back what is left. What the creator deposits
later has a receipt of its own and is not locked. Neither the Core nor the InsuranceModule nor the Launcher knows this program.

Instructions (1-byte opcode): 0 `Open`, 1 `Lock`, 2 `Ask`, 3 `Take`. There is no way back from `Lock` and no key that can change a lock, short of the program's upgrade key.

This program does not know which InsuranceModule, Core and RiskController are the right ones. It stores the ones that `Open` and `Lock`
were given. Who shows a market as locked must compare them, the pool and the amount.
-/
set_option autoImplicit false

namespace Companions.OpeningStake

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open Percolator.InsuranceModule.Rec (Pool Receipt)
open Companions.RiskController (LOCK_BIT LOCK_A LOCK_B NEVER MAGIC_RCFG)
open Companions.FeedRelay (USER_MOVE_BPS USER_MIN_IM_BPS USER_MIN_MM_BPS USER_MAX_MM_BPS USER_MIN_STALE USER_MAX_STALE USER_MAX_FUND_8H USER_MAX_FADE USER_MAX_LIQ_FEE USER_MAX_MIN_MM)

/-- "opst" -/
def TAG_LOCK : UInt32 := 0x7473706F

def EVT_OPEN : UInt64 := 191
def EVT_LOCK : UInt64 := 192
def EVT_ASK  : UInt64 := 193
def EVT_TAKE : UInt64 := 194

namespace OErr
  /-- The market is not RESOLVED, and the account given is not a pool of this market whose notice has run out: the stake is locked. -/
  def locked       : UInt64 := 1400
  def wrongCreator : UInt64 := 1401
  def wrongMarket  : UInt64 := 1402
  def wrongPool    : UInt64 := 1403
  def wrongProgram : UInt64 := 1404
  def usedBefore   : UInt64 := 1405
  def notUsed      : UInt64 := 1406
  def wrongReceipt : UInt64 := 1407
  /-- The notice has run out, but somebody still holds a position against the pool. RiskController, op 22, closes it while the market is active and the pool can take it over,
      on the first day after the end a healthy one only while the mark is within 1 % of the source; the record of a seat that is closed in Core already goes with op 6. Or a position is still open in Core, the pool's own too. -/
  def holders      : UInt64 := 1408
  def wrongClock   : UInt64 := 1409
  /-- `Lock` on a market that is not a user's, not in a closed DEX, or on terms on which the RiskController makes no pool: there is no notice, so the stake could stay in for ever. -/
  def notUsers     : UInt64 := 1410
  /-- `Open` when the market is there already: its pool may be older than the notice. -/
  def tooLate      : UInt64 := 1411
end OErr

/-- One lock. `pool` to `lockedAt` are zero until `Lock`. Nothing changes after it. -/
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
  | controller : pubkey @ 224
  | dex        : pubkey @ 256

/-! ### Op 0: Open -/

accounts Open := lock, creator, mkt, controller, sys

structure OpenView where
  ixLen : UInt64
  market : Pubkey
  creator : Pubkey
  controller : Pubkey

def nobody : Pubkey := ⟨0, 0, 0, 0⟩

/-- The record, at the one address of this market and creator. It is paid by the creator. -/
@[inline] def newLock : CreateCall (Fin Open.count) OpenView Unit where
  address := { tag := TAG_LOCK, seed1 := .account Open.mkt, seed2 := .account Open.creator, account := Open.lock }
  payer := Open.creator
  system := Open.sys
  size := Record.size
  contents := fun v _ _ bump => Record.init
    { bump, reserved := 0, reserved2 := 0, market := v.market, creator := v.creator, pool := nobody, receipt := nobody, insurance := nobody, core := nobody
      marketId := 0, amount := 0, lockedAt := 0, controller := v.controller, dex := nobody }

/-- The market is not there yet: the account is empty, or it is made and Core has written nothing into it. -/
@[inline] def notYet {n : Nat} {l : Nat} (mkt : Fin n) : Query (Fin n) l Unit := do
  branch (4 <= (← size mkt)) (do check ((← tag mkt 0) != Percolator.Rec.Market.marker) OErr.tooLate) (Query.pure ())

open Open in
/-- Op 0 (`Open`): make the record, ahead of the launch. `controller` is the RiskController's program: its notice will free the stake.
    Accounts: `lock (W), creator (W, S), mkt, controller, sys`. Ix data: `[0]`. -/
@[inline] def openLock (_ : UInt64) : VerifiedHandlerN 0 (Fin Open.count) 1 OpenView Unit where
  targets := nofun
  specs := [(lock, { writable := true }), (creator, { signer := true, writable := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    notYet mkt
    let ixLen ← Query.ixLen
    return { ixLen, market := ← readKey mkt, creator := ← readKey creator, controller := ← readKey controller }
  compute := fun v _ => Scalar.require (v.ixLen == 1) Err.invalidInstructionData
  fields := nofun
  event := fun _ slot _ => ⟨EVT_OPEN, slot, 0, 0, 0⟩

def openEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Open.count (fun input =>
    unroll_entry (Handler.createEntry newLock openLock PErr.aliasedAccounts input)) (input := input)

/-! ### The terms of a market whose pool can have a notice -/

/-- Funding of a user's market: none, or at most 5 per 10,000 in 8 hours, without a base rate, and fading. -/
@[inline] def calmFunding (f : UInt64) : Bool :=
  f == 0 || (((f >>> 32) &&& 0xFFFF) <= USER_MAX_FUND_8H && (f &&& 0xFFFF) == 0 && f >>> 48 >= 1 && f >>> 48 <= USER_MAX_FADE)

/-- The trading terms that the RiskController asks for before it makes a pool that is born locked (`userPool`, `FeedRelay.checkUserTerms`, `dialsOk`). These terms
    never change, so a market that misses one never has a notice, and whoever keeps its price alive would keep the stake in. -/
@[inline] def poolTerms {n : Nat} {l : Nat} (mkt : Fin n) : Query (Fin n) l Unit := do
  check ((← Percolator.Rec.Market.q.maxMoveBps mkt) == USER_MOVE_BPS) OErr.notUsers
  let im ← Percolator.Rec.Market.q.imBps mkt
  let mm ← Percolator.Rec.Market.q.mmBps mkt
  check (USER_MIN_IM_BPS <= im) OErr.notUsers
  check (USER_MIN_MM_BPS <= mm) OErr.notUsers
  check (mm <= USER_MAX_MM_BPS) OErr.notUsers
  -- the spread of a pool is at least two fees and fits between the two margins
  check (mm + 2 * (← Percolator.Rec.Market.q.tradeFeeBps mkt) < im) OErr.notUsers
  check (USER_MIN_STALE <= (← Percolator.Rec.Market.q.maxStaleness mkt)) OErr.notUsers
  check ((← Percolator.Rec.Market.q.maxStaleness mkt) <= USER_MAX_STALE) OErr.notUsers
  check ((← Percolator.Rec.Market.q.liqFeeBps mkt) <= USER_MAX_LIQ_FEE) OErr.notUsers
  check ((← Percolator.Rec.Market.q.minMm mkt) <= USER_MAX_MIN_MM) OErr.notUsers
  check (calmFunding (← Percolator.Rec.Market.q.fundingCfg mkt)) OErr.notUsers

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
  dex : Pubkey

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
    (dex, { writable := true, minSize := Percolator.Rec.Dex.size }),
    (mkt, { writable := true, owner := .account core, minSize := Percolator.Rec.Market.size,
            tag := some (0, Percolator.Rec.Market.marker), errTag := PErr.invalidMagic }),
    (src, { writable := true }), (vault, { writable := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (!(← same (.account insurance) .program)) OErr.wrongProgram
    check (← same (Record.q.creator lock) (.account creator)) OErr.wrongCreator
    check (← same (Record.q.market lock) (.account mkt)) OErr.wrongMarket
    check ((← Record.q.amount lock) == 0) OErr.usedBefore
    poolTerms mkt
    check (← same (Percolator.Rec.Market.q.dex mkt) (.account dex)) OErr.wrongMarket
    check ((← Percolator.Rec.Dex.q.closed dex) != 0) OErr.notUsers
    -- the market's own buffer pool: the one that alone can take money out of this market's buffer
    check ((← Pool.q.poolKind pool) == 1) OErr.wrongPool
    check (← same (Pool.q.market pool) (.account mkt)) OErr.wrongPool
    check (← same (Percolator.Rec.Market.q.bufferAuth mkt) (.account pool)) OErr.wrongPool
    check (← same (Pool.q.percolatorProg pool) (.account core)) OErr.wrongProgram
    let amount ← arg 1
    check (amount > 0) PErr.invalidParams
    return { amount, least := ← arg 9, marketId := ← Percolator.Rec.Market.q.marketId mkt, pool := ← readKey pool
             receipt := ← readKey receipt, insurance := ← readKey insurance, core := ← readKey core, dex := ← readKey dex }
  compute := fun _ _ => return ()
  fields := fun _ a slot _ => Record.set
    [.pool a.pool, .receipt a.receipt, .insurance a.insurance, .core a.core, .marketId a.marketId, .amount a.amount, .lockedAt slot, .dex a.dex]
  event := fun a slot _ => ⟨EVT_LOCK, a.amount, a.marketId, slot, 0⟩

def lockEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Lock.count (fun input =>
    unroll_entry (Handler.signedEntry (lockSigns.storedBump Lock.lock Record.bumpOff) lockStake depositCpi
      (dupErr := PErr.aliasedAccounts) (input := input))) (input := input)

/-! ### When the stake is free -/

/-- The address of the chain's clock, `SysvarC1ock11111111111111111111111111111111`. Its seconds stand at 32. -/
def CLOCK : Pubkey := ⟨0xc974c71817d5a706, 0xb65e1d6998635628, 0x5c6d4b9ba3b85e8b, 0x215b5573⟩

/-- `risk` is the RiskController's account of this market's pool, born locked; its creator gave notice, the end has come, and no record of
    a position against the pool is open, and no position at all in Core. From the end on nobody opens one (RiskController, 1057), and anybody can close the ones that are open (`OErr.holders`). -/
@[inline] def poolEnd {n : Nat} {l : Nat} (lock mkt risk clock : Fin n) : Query (Fin n) l Unit := do
  check (← same (.owner risk) (Record.q.controller lock)) OErr.locked
  check ((← size risk) == RiskController.CfgOff.size) OErr.locked
  check ((← tag risk RiskController.CfgOff.magic) == MAGIC_RCFG) OErr.locked
  check (← same (.field risk RiskController.CfgOff.percProg) (Record.q.core lock)) OErr.locked
  check (← same (.field risk RiskController.CfgOff.dex) (Record.q.dex lock)) OErr.locked
  check (← same (.field risk RiskController.CfgOff.market) (.account mkt)) OErr.locked
  check ((← word risk RiskController.CfgOff.marketId) == (← Record.q.marketId lock)) OErr.locked
  check (LOCK_BIT <= (← byte risk RiskController.CfgOff.attMaxTier)) OErr.locked
  check ((← word risk RiskController.LockOff.markA) == LOCK_A) OErr.locked
  check ((← word risk RiskController.LockOff.markB) == LOCK_B) OErr.locked
  check (← keyEqConst (.account clock) CLOCK) OErr.wrongClock
  check ((← size clock) == 40) OErr.wrongClock
  let last ← word risk RiskController.LockOff.end_
  check (last != NEVER) OErr.locked
  check (last <= (← word clock 32)) OErr.locked
  check ((← word risk RiskController.CfgOff.rcLong) == 0) OErr.holders
  check ((← word risk RiskController.CfgOff.rcShort) == 0) OErr.holders
  -- no position at all is open in Core, the pool's own neither: in a wind-down it can stay open after the traders' are cleared, with a loss that the buffer has yet to pay. Anybody can close it (Core op 10, then 13; or 12 alone if it owes more than it has)
  check ((← Percolator.Rec.Market.q.activeLegs mkt) == 0) OErr.holders

/-- The stake is free: the market is RESOLVED, or its pool has ended and no position is open. -/
@[inline] def free {n : Nat} {l : Nat} (lock mkt risk clock : Fin n) : Query (Fin n) l Unit := do
  branch ((← Percolator.Rec.Market.q.status mkt) == STATUS_RESOLVED) (Query.pure ()) (poolEnd lock mkt risk clock)

/-! ### Op 2: Ask -/

accounts Ask := lock, creator, pool, receipt, mkt, insurance, risk, clock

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
/-- Op 2 (`Ask`): start the waiting time of the buffer, for all shares of the receipt. Only the creator, and only when the stake is free.
    All of them: there is no way to take a request back here, and one for a few shares that lose their last unit would hold the rest.
    Accounts: `lock, creator (S), pool, receipt (W), mkt, insurance, risk, clock`. Ix data: `[2]`.
    When the market is RESOLVED, `risk` and `clock` are not read, but they still have to be two more accounts. -/
@[inline] def ask (_ : UInt64) : VerifiedHandlerN 0 (Fin Ask.count) 1 AskView Unit where
  targets := nofun
  specs := [(lock, Record.account {}), (creator, { signer := true }), (receipt, { writable := true, minSize := Receipt.size }),
    (mkt, { minSize := Percolator.Rec.Market.size, tag := some (0, Percolator.Rec.Market.marker), errTag := PErr.invalidMagic })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (!(← same (.account insurance) .program)) OErr.wrongProgram
    check (← same (Record.q.creator lock) (.account creator)) OErr.wrongCreator
    check (← same (Record.q.market lock) (.account mkt)) OErr.wrongMarket
    check (← same (.owner mkt) (Record.q.core lock)) OErr.wrongProgram
    check (← same (Record.q.insurance lock) (.account insurance)) OErr.wrongProgram
    check ((← Percolator.Rec.Market.q.marketId mkt) == (← Record.q.marketId lock)) OErr.wrongMarket
    check (← same (Percolator.Rec.Market.q.dex mkt) (Record.q.dex lock)) OErr.wrongMarket
    check ((← Record.q.amount lock) != 0) OErr.notUsed
    check (← same (Record.q.pool lock) (.account pool)) OErr.wrongPool
    check (← same (Record.q.receipt lock) (.account receipt)) OErr.wrongReceipt
    free lock mkt risk clock
    return { shares := ← Receipt.q.shares receipt }
  compute := fun _ _ => return ()
  fields := nofun
  event := fun a slot _ => ⟨EVT_ASK, a.shares, slot, 0, 0⟩

def askEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Ask.count (fun input =>
    unroll_entry (Handler.signedEntry (askSigns.storedBump Ask.lock Record.bumpOff) ask requestCpi
      (dupErr := PErr.aliasedAccounts) (input := input))) (input := input)

/-! ### Op 3: Take -/

accounts Take := lock, creator, pool, receipt, dex, mkt, dest, mint, vault, token, core, insurance, risk, clock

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
/-- Op 3 (`Take`): after the waiting time, pay what is left of the stake, or a part of it, to the token account that the creator names. Only
    the creator, and only when the stake is free.
    Accounts: `lock, creator (S), pool (W), receipt (W), dex, mkt (W), dest (W), mint, vault (W), token, core, insurance, risk, clock`.
    Ix data: `[3, shares:u64, least:u64]`. `risk` and `clock` as in `Ask`. -/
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
    check (← same (Percolator.Rec.Market.q.dex mkt) (Record.q.dex lock)) OErr.wrongMarket
    check ((← Record.q.amount lock) != 0) OErr.notUsed
    check (← same (Record.q.pool lock) (.account pool)) OErr.wrongPool
    check (← same (Record.q.receipt lock) (.account receipt)) OErr.wrongReceipt
    free lock mkt risk clock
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
