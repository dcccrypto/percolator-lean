import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseHistory
import Percolator.Insurance.Audit.InsuranceHistory
import Companions.OpeningStake

/-!
# What OpeningStake promises

Statements only; the proofs are in `Companions.OpeningStakeVerify`. The words are those of `LeanSVM.Verify.PromiseWords` and
`PromiseHistory`: `d.ok` is a successful call, `before` and `after` are what a record says, `d.calls` are the calls that it made.

The last one, `StakeStays`, is the rule: a receipt that a lock owns stays byte for byte, in any history of any programs, for as long as
nobody calls this program with the creator's signature while the stake is free. `StakeFree` says when that is: the market is RESOLVED, or
the creator's notice for his pool has run out, the RiskController counts no position against the pool and Core none in the market.

What these sentences do not say:
* The receipt is not the money. Losses are taken from the buffer, and the receipt is then worth less.
* A lock names the InsuranceModule and the Core that were passed to `Lock`, and the RiskController that was passed to `Open`. Whether they
  are the right ones is for the reader to compare.
* That a notice ends 7 days after it was given, once, and that nobody opens a position against the pool from then on, is proved for the
  RiskController (`PoolLockVerify`: `notice_ok`, `only_closes_after_the_end`).
* `StakeFree` asks for a pool of this market, not for the only one. A market of our Launcher has one: its record names one creator
  (`docs/opening-stake.md`, "Limits").
* `StakeStays` begins on a chain that the InsuranceModule of this source has reached (`Reached`): at its address nothing stood before it. Where it
  replaced an older version in place, as the first update does (`docs/update-1.md`, step 2), that is an assumption about the accounts of the older one.
* `Together` knows which signatures this program passes to the InsuranceModule that the lock names. It does not cover a module of the maker's own that
  passes the lock's signature on to the real one. A page answers 0 for a lock with such a module (`lockedStake`).
* RESOLVED is what Core writes into the market. That Core does so only when all positions are closed is a promise of Core.
* This program, the InsuranceModule and the RiskController are what is deployed. Who holds an upgrade key can replace them.
-/
set_option autoImplicit false

namespace Companions.OpeningStake.Audit
open LeanSVM LeanSVM.Verify Companions.OpeningStake Percolator
open Percolator.InsuranceModule.Rec (Pool Receipt)
open Percolator.Rec (Market Dex)
open Percolator.Insurance.Audit (IsReceipt receiptAt)
open Companions.RiskController (LOCK_BIT LOCK_A LOCK_B NEVER MAGIC_RCFG)
open Companions.FeedRelay (USER_MOVE_BPS USER_MIN_IM_BPS USER_MIN_MM_BPS USER_MAX_MM_BPS USER_MIN_STALE USER_MAX_STALE USER_MAX_LIQ_FEE USER_MAX_MIN_MM)

svm_call OpenCall accounts OpeningStake.Open entry OpeningStake.dispatch opcode 0 records lock : Record
svm_call LockCall accounts OpeningStake.Lock entry OpeningStake.dispatch opcode 1 records lock : Record, pool : Pool, mkt : Market
svm_call AskCall accounts OpeningStake.Ask entry OpeningStake.dispatch opcode 2 records lock : Record, receipt : Receipt
svm_call TakeCall accounts OpeningStake.Take entry OpeningStake.dispatch opcode 3 records lock : Record

/-- The account `k` is a lock that holds a stake. -/
def IsLock (c : Chain) (pid k : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty k) pid Record.size Record.marker ∧ (Record.readBytes (c.acctOrEmpty k).data).amount ≠ 0

def lockAt (c : Chain) (k : Pubkey) : Record := Record.readBytes (c.acctOrEmpty k).data

/-- Core's marker of a market stands in the account. -/
def IsMarked (a : ChainAcct) : Prop := 4 ≤ UInt64.ofNat a.data.size ∧ byteArrayReadU32 a.data 0 = Market.marker

/-- The market that the lock names is there and is the same market as when the stake was locked: the same number of the same DEX. Core gives a
    number once in a DEX. -/
def MarketThere (c : Chain) (r : Record) : Prop :=
  let a := c.acctOrEmpty r.market
  a.owner = r.core ∧ byteArrayReadU32 a.data 0 = Market.marker ∧ (Market.readBytes a.data).marketId = r.marketId ∧
  (Market.readBytes a.data).dex = r.dex

/-- The chain's time in seconds, as the clock's account says it. -/
def timeOf (c : Chain) : UInt64 := byteArrayReadU64 (c.acctOrEmpty CLOCK).data 32

/-- `a` is the RiskController's account of the pool of the market that the lock names: made by the recorded program, for this Core, DEX,
    market and number, and born locked. -/
def IsPoolOf (a : ChainAcct) (r : Record) : Prop :=
  a.owner = r.controller ∧ UInt64.ofNat a.data.size = RiskController.CfgOff.size ∧ byteArrayReadU32 a.data RiskController.CfgOff.magic.toNat = MAGIC_RCFG ∧
  byteArrayReadPubkey a.data RiskController.CfgOff.percProg.toNat = r.core ∧ byteArrayReadPubkey a.data RiskController.CfgOff.dex.toNat = r.dex ∧
  byteArrayReadPubkey a.data RiskController.CfgOff.market.toNat = r.market ∧
  byteArrayReadU64 a.data RiskController.CfgOff.marketId.toNat = r.marketId ∧ LOCK_BIT ≤ byteArrayRead a.data RiskController.CfgOff.attMaxTier.toNat ∧
  byteArrayReadU64 a.data RiskController.LockOff.markA.toNat = LOCK_A ∧ byteArrayReadU64 a.data RiskController.LockOff.markB.toNat = LOCK_B

/-- The end that the notice set has come at `now`, and no position against the pool is open. -/
def PoolOver (a : ChainAcct) (now : UInt64) : Prop :=
  byteArrayReadU64 a.data RiskController.LockOff.end_.toNat ≠ NEVER ∧ byteArrayReadU64 a.data RiskController.LockOff.end_.toNat ≤ now ∧
  byteArrayReadU64 a.data RiskController.CfgOff.rcLong.toNat = 0 ∧ byteArrayReadU64 a.data RiskController.CfgOff.rcShort.toNat = 0

/-- **When the stake is free:** Core says RESOLVED, or the pool's end has come, nobody holds a position against it, and Core counts no open position in the market. -/
def StakeFree (c : Chain) (r : Record) : Prop :=
  MarketThere c r ∧ ((Market.readBytes (c.acctOrEmpty r.market).data).status = STATUS_RESOLVED ∨
    (Market.readBytes (c.acctOrEmpty r.market).data).activeLegs = 0 ∧ ∃ risk, IsPoolOf (c.acctOrEmpty risk) r ∧ PoolOver (c.acctOrEmpty risk) (timeOf c))

/-- No funding, or: at most 5 per 10,000 in 8 hours, no base rate, and a decay of 1 to 3,600 slots: each new price takes from
    the premium the part that its wait is of the decay. -/
def CalmFunding (f : UInt64) : Prop :=
  f = 0 ∨ (f >>> 32) &&& 0xFFFF ≤ 5 ∧ f &&& 0xFFFF = 0 ∧ f >>> 48 ≥ 1 ∧ f >>> 48 ≤ 3600

/-- The terms on which the RiskController makes a pool that can have a notice. It also asks who makes the pool and in which DEX. -/
def PoolTerms (m : Market) : Prop :=
  m.maxMoveBps = USER_MOVE_BPS ∧ USER_MIN_IM_BPS ≤ m.imBps ∧ USER_MIN_MM_BPS ≤ m.mmBps ∧ m.mmBps ≤ USER_MAX_MM_BPS ∧ m.mmBps + 2 * m.tradeFeeBps < m.imBps ∧
  USER_MIN_STALE ≤ m.maxStaleness ∧ m.maxStaleness ≤ USER_MAX_STALE ∧ m.liqFeeBps ≤ USER_MAX_LIQ_FEE ∧ m.minMm ≤ USER_MAX_MIN_MM ∧ CalmFunding m.fundingCfg

/-! ### One call -/

/-- 1. `Open`: the creator signs, the market is not there yet, and the new record names him, the market and the RiskController, and holds no
    stake. -/
def OpenIsEmpty : Prop := OpenCall.ExactlyThisManyAccounts ∧ ∀ d : OpenCall, d.ok →
  d.creator.signed ∧ ¬ IsMarked d.mkt.old ∧ Unused d.lock ∧ d.lock.committed.owner = d.pid ∧
  let r := Record.readBytes d.lock.committed.data
  r.market = d.mkt.key ∧ r.creator = d.creator.key ∧ r.controller = d.controller.key ∧ r.amount = 0

/-- 2. `Lock`: only the creator, only once, only on a market of a user in a closed DEX, on terms on which its pool can have a notice, only into the
    pool that the market itself names as its buffer. The record then holds what was locked, and the one call that is made is a deposit whose owner is the lock. -/
def LocksOnce : Prop := LockCall.ExactlyThisManyAccounts ∧ ∀ d : LockCall, d.ok →
  let amount := byteArrayReadU64 d.ix 1
  (d.creator.signed ∧ d.lock.before.creator = d.creator.key ∧ d.lock.before.market = d.mkt.key ∧ d.lock.before.amount = 0 ∧ amount ≠ 0) ∧
  (d.pool.old.owner = d.insurance.key ∧ d.pool.before.poolKind = 1 ∧ d.pool.before.market = d.mkt.key ∧
    d.mkt.old.owner = d.core.key ∧ d.mkt.before.bufferAuth = d.pool.key ∧ PoolTerms d.mkt.before ∧
    d.mkt.before.dex = d.dex.key ∧ (Dex.readBytes d.dex.old.data).closed ≠ 0) ∧
  IsLock d.after d.pid d.lock.key ∧
  d.lock.after = { d.lock.before with
    pool := d.pool.key, receipt := d.receipt.key, insurance := d.insurance.key, core := d.core.key
    marketId := d.mkt.before.marketId, amount := amount, lockedAt := d.c.slot, dex := d.dex.key } ∧
  ∃ one, d.calls = [one] ∧ one.Is d.insurance.key
    [(d.pool.key, true, false), (d.receipt.key, true, true), (d.lock.key, false, true), (d.dex.key, true, false),
      (d.mkt.key, true, false), (d.src.key, true, false), (d.mint.key, false, false), (d.vault.key, true, false),
      (d.token.key, false, false), (d.core.key, false, false)]
    (1 :: u64ToLeBytes amount ++ u64ToLeBytes (byteArrayReadU64 d.ix 9))

/-- 3. `Ask`: only the creator, only for the recorded market, pool and receipt, and only when the stake is free. It makes one call: the
    request, to the recorded InsuranceModule, for all shares of the receipt. -/
def AsksOnlyWhenFree : Prop := AskCall.ExactlyThisManyAccounts ∧ ∀ d : AskCall, d.ok →
  IsLock d.c d.pid d.lock.key ∧ d.creator.signed ∧ d.lock.before.creator = d.creator.key ∧ d.lock.before.market = d.mkt.key ∧
  d.lock.before.pool = d.pool.key ∧ d.lock.before.receipt = d.receipt.key ∧ StakeFree d.c d.lock.before ∧
  ∃ one, d.calls = [one] ∧ one.Is d.lock.before.insurance
    [(d.pool.key, false, false), (d.receipt.key, true, false), (d.lock.key, false, true), (d.mkt.key, false, false)]
    (4 :: u64ToLeBytes d.receipt.before.shares)

/-- 4. `Take`: the same, with the payment to the token account that the creator passed. -/
def TakesOnlyWhenFree : Prop := TakeCall.ExactlyThisManyAccounts ∧ ∀ d : TakeCall, d.ok →
  IsLock d.c d.pid d.lock.key ∧ d.creator.signed ∧ d.lock.before.creator = d.creator.key ∧ d.lock.before.market = d.mkt.key ∧
  d.lock.before.pool = d.pool.key ∧ d.lock.before.receipt = d.receipt.key ∧ StakeFree d.c d.lock.before ∧
  ∃ one, d.calls = [one] ∧ one.Is d.lock.before.insurance
    [(d.pool.key, true, false), (d.receipt.key, true, false), (d.lock.key, false, true), (d.dex.key, false, false),
      (d.mkt.key, true, false), (d.dest.key, true, false), (d.mint.key, false, false), (d.vault.key, true, false),
      (d.token.key, false, false), (d.core.key, false, false)]
    (8 :: u64ToLeBytes (byteArrayReadU64 d.ix 1) ++ u64ToLeBytes (byteArrayReadU64 d.ix 9))

/-! ### Any history -/

/-- 5. A lock is for ever: once it holds a stake, no instruction of any program changes a byte of it or takes SOL from it. So nobody can
    make it name another creator, market or receipt. -/
def LockStaysForever : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  dep.entrypoint = dispatch → dep.progId ≠ systemProgId → HistoryPath (EntryStep dep) c history c' → IsLock c dep.progId k →
  let old := c.acctOrEmpty k
  let new := c'.acctOrEmpty k
  IsLock c' dep.progId k ∧ new = { old with lamports := new.lamports } ∧ old.lamports ≤ new.lamports

/-- A history that both programs are part of: `os` is this program, `ins` the InsuranceModule. Each instruction is one step and is seen
    by both. `ran` lists the calls of this program, each with the chain that it started from and its signers.

    The Solana rule that this states: the address `lock` belongs to this program, so it signs a call of the InsuranceModule only when this
    program made that call and passed it as a signer. It has no private key and signs no transaction. -/
inductive Together (os ins : Deployment) (lock : Pubkey) : Chain → List (Chain × List Pubkey) → Chain → Prop where
  | nil (c : Chain) : Together os ins lock c [] c
  /-- an instruction of the InsuranceModule or of any other program, that this program did not call -/
  | away {c c' c'' p e ran} (seen : EntryStep os c (.other p) c') (step : EntryStep ins c e c')
      (unsigned : ∀ accounts signers data calls, e = .ours accounts signers data calls → lock ∉ signers)
      (rest : Together os ins lock c' ran c'') : Together os ins lock c ran c''
  /-- an instruction of this program, with the calls of the InsuranceModule inside it: who signs those signed this one, or was passed as a
      signer by this program -/
  | run {c c' c'' accounts signers data calls inside ran} (step : EntryStep os c (.ours accounts signers data calls) c')
      (unsigned : lock ∉ signers) (inner : HistoryPath (EntryStep ins) c inside c')
      (passed : ∀ accounts' signers' data' calls', .ours accounts' signers' data' calls' ∈ inside → ∀ k ∈ signers',
        k ∈ signers ∨ ∃ call ∈ calls, call.programIs ins.progId ∧ ∃ writable, call.hasAccount k writable true)
      (rest : Together os ins lock c' ran c'') : Together os ins lock c ((c, signers) :: ran) c''
  | reap {c c'' ran} (rest : Together os ins lock (reapZeroLamportAccounts c) ran c'') : Together os ins lock c ran c''
  | time {c c' c'' ran} (slot : c.slot.toNat ≤ c'.slot.toNat) (accts : c'.accts = c.accts) (rest : Together os ins lock c' ran c'') :
      Together os ins lock c ran c''

/-- 6. **The opening stake stays.** A receipt that a lock owns is there at the end of the history, byte for byte: no shares taken, no
    withdrawal asked for. The only exception is a call of this program that the recorded creator signed while the stake was free. So before
    that moment nobody can take the stake out, not even the creator. -/
def StakeStays : Prop := ∀ (os ins : Deployment) (c c' : Chain) (ran : List (Chain × List Pubkey)) (lock receipt : Pubkey),
  os.entrypoint = dispatch → os.progId ≠ systemProgId → Reached Percolator.InsuranceModule.dispatch ins c → Together os ins lock c ran c' →
  IsLock c os.progId lock → IsReceipt c ins.progId receipt → (receiptAt c receipt).owner = lock →
  (∀ at_ signers, (at_, signers) ∈ ran → ¬ (StakeFree at_ (lockAt c lock) ∧ (lockAt c lock).creator ∈ signers)) →
  let old := c.acctOrEmpty receipt
  let new := c'.acctOrEmpty receipt
  IsReceipt c' ins.progId receipt ∧ new = { old with lamports := new.lamports } ∧ old.lamports ≤ new.lamports

def Promises : Prop :=
  OpenIsEmpty ∧ LocksOnce ∧ AsksOnlyWhenFree ∧ TakesOnlyWhenFree ∧ LockStaysForever ∧ StakeStays
end Companions.OpeningStake.Audit
