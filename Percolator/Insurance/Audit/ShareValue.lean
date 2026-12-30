import LeanSVM.Verify.TransactionStepWhere
import Percolator.Core.Audit.Never
import Percolator.Insurance.Audit.InsuranceDeposit
import Percolator.Insurance.Audit.InsuranceHistory
import Percolator.Insurance.Audit.InsuranceWithdraw

/-!
# When can the value of my share fall?

Over any history of Core and this program together, with any other programs in between, for a pool whose
`percolatorProg` is the real Core.

INSURANCE POOL. The value of a share is what is behind the pool, the market's insurance and what it has lent, divided
by all shares.
1. As long as the market is not resolved, it never falls, whoever deposits, leaves, forfeits or trades. Rounding goes
   to those who stay.
   WARNING: a loan counts here at its full amount, also when the losers who have to repay it are already broke.
   What I can take out NOW is only my share of the cash. That falls whenever insurance is lent, how far says 7, and
   leaving then gives up my part of the loan.
2. It falls at one moment only: when the market is resolved while money is still lent. The loan is written off. The
   fall is at most the loan, for those who are in the pool at that moment.
3. After that it never falls again.

7. The cash behind a share can fall, because the market may lend it, but only down to the part that the market may not
   lend: `10000 - maxFrontBps` of 10000 of the share's value. If it was below that already, it does not fall further.

BUFFER POOL. The value of a share is the buffer divided by all shares.
4. It falls only when Core runs with a position in this market that lost more than its unpaid gain and its lock, and
   the buffer pays at most those losses together. (The owner's free money pays before the buffer: only a position that
   is broke costs the buffer something, see `Broke` in Core's `Portfolio` page.) The only such call is Op 12, which
   closes broke positions (`onlyOp12Pays` in `Proofs/ShareCore.lean`). A trade or a takeover takes nothing from the
   buffer, and neither does resolving the market. Nothing of what it paid comes back.
5. So over a history in which the buffer pays for no loss, it never falls.

BOTH.
6. The market's key for this money is the pool the whole time, and the pool's rules stay. Nobody can change either. The
   market cannot be closed while anything is behind the pool.
   WARNING: the first 1000 shares of a pool stay locked for ever, and what is behind them stays too. So a market whose
   pool ever got a deposit can normally never be closed.

WHAT THIS LEAVES OUT. The page is about the value of one share, not about what I get for mine.
* Rounding: a deposit gives whole shares and a payout is in whole units, both rounded down. What I lose by that goes to
  the other shares.
* Locked shares: who makes the first deposit gives 1000 units for shares that belong to nobody.
* My own request: from the request on I am paid at most what my shares were worth then. So I share the losses after it
  and not the gains. Only a resolved market pays the gains too.

The premises of all seven hold in one history of the two real programs: `Proofs/ShareStoryEnd.lean`.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Audit.ShareValue
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule.Rec
open Percolator.Core.Audit Percolator.Core.Audit.Headline

variable (ins core : Deployment)

/-- One instruction of Core: the chain before and after it, its accounts and who signed. -/
structure CoreRun where
  before : Chain
  after : Chain
  metas : List TxAccMeta
  signers : List Pubkey

/-- What happens inside one step, as Core sees it, with the instructions of Core in it. No time passes, and Solana
    removes empty accounts only at the end of a transaction. -/
inductive CoreRuns : Chain → List CoreRun → Chain → Prop where
  | nil (c : Chain) : CoreRuns c [] c
  | core {c c' c'' metas sg data calls runs} (run : EntryStep core c (.ours metas sg data calls) c')
      (rest : CoreRuns c' runs c'') : CoreRuns c (⟨c, c', metas, sg⟩ :: runs) c''
  | other {c c' c'' p runs} (run : EntryStep core c (.other p) c') (rest : CoreRuns c' runs c'') : CoreRuns c runs c''

/-- One step of a history of both programs, and the instructions of Core that run in it. What one of the programs does
    looks to the other like instructions of strangers, with its own part, if it was called, in between.
    * An instruction of this program. Its calls to Core reach the real Core. A pool can name a false Core: then the
      program that it calls may call the real one, but only with the signatures that this program gave.
    * An instruction of Core, by itself or called by a third program. Nobody else signs for this program's addresses. If
      it calls this program (through a matcher), this program does not call Core: Solana does not let Core be entered
      twice.
    * An instruction of a third program. -/
inductive Step : Chain → TxEntry → List CoreRun → Chain → Prop where
  | insurance {c c' metas sg data calls runs}
      (run : EntryStepWhere ins (Deployed core.progId core.entrypoint) c (.ours metas sg data calls) c')
      (forCore : CoreRuns core c runs c')
      (signed : ∀ r ∈ runs, ∀ k ∈ r.signers, ins.isProgPda k →
        ∃ call ∈ calls, ∃ writable, call.hasAccount k writable true) : Step c (.ours metas sg data calls) runs c'
  | core {c c' metas sg data calls seen} (run : EntryStep core c (.ours metas sg data calls) c')
      (unsigned : ∀ k ∈ sg, ¬ ins.isProgPda k) (forUs : HistoryPath (EntryStep ins) c seen c')
      (once : ∀ metas sg data calls, .ours metas sg data calls ∈ seen →
        ∀ call ∈ calls, ¬ call.programIs core.progId) : Step c (.other core.progId) [⟨c, c', metas, sg⟩] c'
  | third {c c' p} (forUs : EntryStep ins c (.other p) c') (forCore : EntryStep core c (.other p) c') :
      Step c (.other p) [] c'

/-- Any step, whatever Core does in it. -/
def AnyStep (c : Chain) (e : TxEntry) (c' : Chain) : Prop := ∃ runs, Step ins core c e runs c'

def shares (c : Chain) (k : Pubkey) : Nat := (poolAt c k).totalShares.toNat
def marketOf (c : Chain) (k : Pubkey) : Rec.Market := marketAt c (poolAt c k).market

/-- The market of the pool `p` is there, it is the one that the pool was made for, and `k` is its key for this kind of
    money. -/
def PairedWith (p : Pool) (k : Pubkey) (c : Chain) : Prop :=
  let m := marketAt c p.market
  MarketOf c core.progId p.dex p.market ∧ m.marketId = p.marketId ∧
  (if p.poolKind = 0 then m.insuranceAuth else m.bufferAuth) = k

open Classical in
/-- What is behind the pool `p` at `k`: the insurance with what it has lent, or the buffer. Nothing, if its market is
    gone. -/
noncomputable def backing (p : Pool) (k : Pubkey) (c : Chain) : Nat :=
  if ¬ PairedWith core p k c then 0
  else if p.poolKind = 0 then insurers (marketAt c p.market) else (marketAt c p.market).buffer.toNat

def Paired (c : Chain) (k : Pubkey) : Prop := PairedWith core (poolAt c k) k c
noncomputable def behind (c : Chain) (k : Pubkey) : Nat := backing core (poolAt c k) k c

/-- Two deployed programs, and in `c` a pool at `k` with shares, whose Core is the real one.
    Only this program can sign for the pool's address: nobody has a private key for it, and no other program passes it
    on as a signer. On Solana this is so for every address that a program derives. -/
def Pooled (c : Chain) (k : Pubkey) : Prop :=
  Reached InsuranceModule.dispatch ins c ∧ Reached Percolator.Core.program core c ∧ ins.progId ≠ core.progId ∧
  IsRecord (c.acctOrEmpty k) ins.progId Pool.size Pool.marker ∧ (poolAt c k).percolatorProg = core.progId ∧
  OnlyItSigns ins k ∧ 0 < shares c k

/-- One share has at least as much behind it in `c'` as in `c`. -/
def NoLess (c c' : Chain) (k : Pubkey) : Prop :=
  0 < shares c' k ∧ behind core c k * shares c' k ≤ behind core c' k * shares c k

/-- 1. Insurance: from any state to any later one where the market is still there and not resolved. -/
def InsuranceNeverFalls : Prop := ∀ (ins core : Deployment) (k : Pubkey) (c c' : Chain) (es : List TxEntry),
  Pooled ins core c k → (poolAt c k).poolKind = 0 → HistoryPath (AnyStep ins core) c es c' → Paired core c' k →
  (marketOf c' k).status ≠ STATUS_RESOLVED → NoLess core c c' k

/-- 2. Insurance: if a step resolves the market, no share is added in it, and one instruction of Core in it did that.
    The value falls at most by what was lent just before that instruction. (That is what was lent before the step, if
    Core ran only once in it.) -/
def ResolvingLosesTheLoan : Prop := ∀ (ins core : Deployment) (k : Pubkey) (c c' : Chain) (e : TxEntry) runs,
  Pooled ins core c k → (poolAt c k).poolKind = 0 → Step ins core c e runs c' → Paired core c k →
  (marketOf c k).status ≠ STATUS_RESOLVED → (marketOf c' k).status = STATUS_RESOLVED →
  let m := (poolAt c k).market
  shares c' k ≤ shares c k ∧ ∃ r ∈ runs,
    (marketAt r.before m).status ≠ STATUS_RESOLVED ∧ (marketAt r.after m).status = STATUS_RESOLVED ∧
    behind core c k ≤ behind core c' k + (marketAt r.before m).insFronted.toNat

/-- 3. Insurance: after that. -/
def ResolvedNeverFalls : Prop := ∀ (ins core : Deployment) (k : Pubkey) (c c' : Chain) (es : List TxEntry),
  Pooled ins core c k → (poolAt c k).poolKind = 0 → HistoryPath (AnyStep ins core) c es c' →
  (marketOf c k).status = STATUS_RESOLVED → NoLess core c c' k

/-- What the positions of the accounts of this instruction in the market of the pool `p` lost beyond their unpaid gains
    and locks. -/
def lostBeyond (p : Pool) (r : CoreRun) : Nat :=
  ((r.metas.map (·.key)).eraseDups.map fun a =>
    if PortfolioOf r.before core.progId p.dex a then shortIn r.before p.market a else 0).sum

/-- 4. Buffer: in one step the value of a share does not fall, or no share was added, and the buffer paid at most what
    the positions in the instructions of Core lost beyond their own money. So if Core did not run, it does not fall. -/
def BufferFallsOnlyByLosses : Prop := ∀ (ins core : Deployment) (k : Pubkey) (c c' : Chain) (e : TxEntry) runs,
  Pooled ins core c k → (poolAt c k).poolKind ≠ 0 → Step ins core c e runs c' → NoLess core c c' k ∨
  (shares c' k ≤ shares c k ∧
    behind core c k ≤ behind core c' k + (runs.map (lostBeyond core (poolAt c k))).sum)

/-- 5. Buffer: over a history in which Core takes from it only when the pool itself signs, for a withdrawal. -/
def BufferNeverFallsOtherwise : Prop := ∀ (ins core : Deployment) (k : Pubkey) (c c' : Chain) (es : List TxEntry),
  Pooled ins core c k → (poolAt c k).poolKind ≠ 0 →
  HistoryPath (fun a e b => ∃ runs, Step ins core a e runs b ∧
    ∀ r ∈ runs, k ∉ r.signers → backing core (poolAt a k) k r.before ≤ backing core (poolAt a k) k r.after) c es c' →
  NoLess core c c' k

/-- 6. The pool's rules stay, only its number of shares changes. In every step the market keeps the pool as its key, or
    an instruction of Core closed the market while nothing was behind the pool. -/
def TheKeyStays : Prop := ∀ (ins core : Deployment) (k : Pubkey) (c c' : Chain), Pooled ins core c k →
  ((∃ es, HistoryPath (AnyStep ins core) c es c') →
    poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares }) ∧
  ∀ e runs, Step ins core c e runs c' → Paired core c k → Paired core c' k ∨ ∃ r ∈ runs,
    PairedWith core (poolAt c k) k r.before ∧ backing core (poolAt c k) k r.before = 0 ∧
    (r.after.acctOrEmpty (poolAt c k).market).data.size = 0

/-- 7. Insurance: the cash behind one share does not fall, or it is still at least the part of the share's value at the
    start that the market may not lend. This holds from any state to any later one, also when the market is
    resolved. The limit is a rule of the market and never changes. -/
def CashStaysAboveTheLimit : Prop := ∀ (ins core : Deployment) (k : Pubkey) (c c' : Chain) (es : List TxEntry),
  Pooled ins core c k → (poolAt c k).poolKind = 0 → HistoryPath (AnyStep ins core) c es c' →
  Paired core c k → Paired core c' k →
  let m := marketOf c k
  let cash' := (marketOf c' k).insurance.toNat
  m.insurance.toNat * shares c' k ≤ cash' * shares c k ∨
  insurers m * (10000 - m.maxFrontBps.toNat) * shares c' k ≤ cash' * 10000 * shares c k

def Promises : Prop :=
  InsuranceNeverFalls ∧ ResolvingLosesTheLoan ∧ ResolvedNeverFalls ∧ BufferFallsOnlyByLosses ∧
  BufferNeverFallsOtherwise ∧ TheKeyStays ∧ CashStaysAboveTheLimit
end Percolator.Insurance.Audit.ShareValue
