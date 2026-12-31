import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.HandlerMeetsCreate
import LeanSVM.Verify.CallOurs
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TypedRecord
import Percolator.Core.Proofs.Records
import Percolator.Insurance.Proofs.Records
import Percolator.Insurance.Proofs.History
import Companions.OpeningStakePromises

/-! # Proofs of `Companions/OpeningStakePromises.lean` -/
set_option autoImplicit false

namespace Companions.OpeningStake
svm_record_theorems Record
end Companions.OpeningStake

namespace Companions.OpeningStake.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Companions.OpeningStake Companions.OpeningStake.Audit
open Percolator.InsuranceModule.Rec (Pool Receipt)
open Percolator.Rec (Market Dex)
open Companions.RiskController (LOCK_BIT LOCK_A LOCK_B NEVER MAGIC_RCFG)
open Companions.FeedRelay (USER_MOVE_BPS)

/-! ### The rows -/


theorem openRow : ((0 : UInt8), CheckedDispatch.exactly Open.count (Handler.createEntry newLock openLock PErr.aliasedAccounts)
    Err.invalidArgument) ∈ rows := by
  have is : openEntry = CheckedDispatch.exactly 5 (Handler.createEntry newLock openLock PErr.aliasedAccounts) Err.invalidArgument :=
    funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 5 e Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)) input
  exact is ▸ .head _

set_option maxRecDepth 4000 in
theorem lockRow : ((1 : UInt8), CheckedDispatch.exactly Lock.count (Handler.signedEntry (lockSigns.storedBump Lock.lock Record.bumpOff)
    lockStake depositCpi (dupErr := PErr.aliasedAccounts)) Err.invalidArgument) ∈ rows := by
  have is : lockEntry = CheckedDispatch.exactly 12 (Handler.signedEntry (lockSigns.storedBump Lock.lock Record.bumpOff)
      lockStake depositCpi (dupErr := PErr.aliasedAccounts)) Err.invalidArgument :=
    funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 12 e Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)) input
  exact is ▸ .tail _ (.head _)

set_option maxRecDepth 4000 in
theorem askRow : ((2 : UInt8), CheckedDispatch.exactly Ask.count (Handler.signedEntry (askSigns.storedBump Ask.lock Record.bumpOff)
    ask requestCpi (dupErr := PErr.aliasedAccounts)) Err.invalidArgument) ∈ rows := by
  have is : askEntry = CheckedDispatch.exactly 8 (Handler.signedEntry (askSigns.storedBump Ask.lock Record.bumpOff)
      ask requestCpi (dupErr := PErr.aliasedAccounts)) Err.invalidArgument :=
    funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 8 e Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)) input
  exact is ▸ .tail _ (.tail _ (.head _))

set_option maxRecDepth 4000 in
theorem takeRow : ((3 : UInt8), CheckedDispatch.exactly Take.count (Handler.signedEntry (takeSigns.storedBump Take.lock Record.bumpOff)
    take withdrawCpi (dupErr := PErr.aliasedAccounts)) Err.invalidArgument) ∈ rows := by
  have is : takeEntry = CheckedDispatch.exactly 14 (Handler.signedEntry (takeSigns.storedBump Take.lock Record.bumpOff)
      take withdrawCpi (dupErr := PErr.aliasedAccounts)) Err.invalidArgument :=
    funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 14 e Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)) input
  exact is ▸ .tail _ (.tail _ (.tail _ (.head _)))

/-! ### The handlers are well formed -/

theorem open_safe (now : UInt64) : (openLock now).toUpdateN.Safe :=
  (openLock now).safe (tSpecs := nofun) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun _ _ _ _ _ _ _ _ _ i => i.elim0)
theorem ask_safe (now : UInt64) : (ask now).toUpdateN.Safe :=
  (ask now).safe (tSpecs := nofun) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun _ _ _ _ _ _ _ _ _ i => i.elim0)
theorem take_safe (now : UInt64) : (take now).toUpdateN.Safe :=
  (take now).safe (tSpecs := nofun) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun _ _ _ _ _ _ _ _ _ i => i.elim0)
theorem lock_safe (now : UInt64) : (lockStake now).toUpdateN.Safe :=
  (lockStake now).safe (tSpecs := fun _ => Record.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim i j) ne) (fun _ => .head _) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ _ => fun f hf => Record.set_inside _ f hf)

theorem notYet_bounded {n : Nat} {l : Nat} (x : Query.Inputs (Fin n)) (mkt : Fin n) : (notYet mkt : Query (Fin n) l Unit).bounded x := by
  refine ⟨trivial, fun size read => ?_⟩
  change Except.ok _ = _ at read
  cases read
  change if _ then _ else True
  split
  · rename_i long
    exact ⟨Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (of_decide_eq_true long)), fun _ _ => trivial⟩
  · trivial

theorem poolTerms_bounded {n : Nat} {l : Nat} (x : Query.Inputs (Fin n)) (mkt : Fin n)
    (size : Market.size.toNat ≤ (UInt64.ofNat (x.acct mkt).data.size).toNat) : (poolTerms mkt : Query (Fin n) l Unit).bounded x := by
  simp only [poolTerms]
  repeat' first
    | exact trivial
    | apply And.intro
    | intro _ _
  all_goals exact Nat.le_trans (by decide) size

theorem open_bounded (now : UInt64) : (openLock now).toUpdateN.Bounded := by
  refine (openLock now).bounded (by dsl_each decide) (fun x long sat _ => ?_)
  have there : (notYet Open.mkt : Query (Fin Open.count) 1 Unit).bounded x := notYet_bounded x _
  simp only [openLock]
  repeat' first
    | exact trivial
    | exact there
    | apply And.intro
    | intro _ _

/-- The reads of `poolEnd` are inside the two accounts: their sizes are asked first. -/
theorem poolEnd_bounded {n : Nat} {l : Nat} (x : Query.Inputs (Fin n)) (lock mkt risk clock : Fin n)
    (lockSize : UInt64.ofNat (x.acct lock).data.size = Record.size)
    (mktSize : Market.size.toNat ≤ (UInt64.ofNat (x.acct mkt).data.size).toNat) :
    (poolEnd lock mkt risk clock : Query (Fin n) l Unit).bounded x := by
  have own : Record.size.toNat ≤ (UInt64.ofNat (x.acct lock).data.size).toNat := by rw [lockSize]; exact Nat.le_refl _
  svm_query_bounds [poolEnd, Record.q.controller, Record.q.core, Record.q.dex, Record.q.marketId, Market.q.activeLegs, keyEqConst]
  all_goals first
    | (refine Nat.le_trans ?_ own; decide)
    | (refine Nat.le_trans ?_ mktSize; decide)
    | (rename_i h; simp_all; decide)
    | (simp_all [Query.Fits, AccountRegion.fits]; try decide)

theorem free_bounded {n : Nat} {l : Nat} (x : Query.Inputs (Fin n)) (lock mkt risk clock : Fin n)
    (lockSize : UInt64.ofNat (x.acct lock).data.size = Record.size)
    (mktSize : Market.size.toNat ≤ (UInt64.ofNat (x.acct mkt).data.size).toNat) :
    (free lock mkt risk clock : Query (Fin n) l Unit).bounded x := by
  refine ⟨Nat.le_trans (by decide) mktSize, fun a _ => ?_⟩
  change if _ then True else _
  split
  · trivial
  · exact poolEnd_bounded x lock mkt risk clock lockSize mktSize

theorem ask_bounded (now : UInt64) : (ask now).toUpdateN.Bounded := by
  refine (ask now).bounded (by dsl_each decide) (fun x long sat _ => ?_)
  have lockSize : UInt64.ofNat (x.acct Ask.lock).data.size = Record.size := (sat _ (.head _)).exactSize _ rfl
  have receiptSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.head _)))).minSize (by decide))
  have mktSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.tail _ (.head _))))).minSize (by decide))
  have open_ : (free Ask.lock Ask.mkt Ask.risk Ask.clock : Query (Fin Ask.count) 1 Unit).bounded x := free_bounded x _ _ _ _ lockSize mktSize
  simp only [ask]
  repeat' first
    | exact trivial
    | exact open_
    | apply And.intro
    | intro _ _
  all_goals first
    | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct Ask.lock).data.size).toNat
       rw [lockSize]
       decide)
    | exact Nat.le_trans (by decide) mktSize
    | exact Nat.le_trans (by decide) receiptSize

theorem take_bounded (now : UInt64) : (take now).toUpdateN.Bounded := by
  refine (take now).bounded (by dsl_each decide) (fun x long sat _ => ?_)
  have lockSize : UInt64.ofNat (x.acct Take.lock).data.size = Record.size := (sat _ (.head _)).exactSize _ rfl
  have mktSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).minSize (by decide))
  have open_ : (free Take.lock Take.mkt Take.risk Take.clock : Query (Fin Take.count) 17 Unit).bounded x := free_bounded x _ _ _ _ lockSize mktSize
  change 17 ≤ x.ix.size at long
  simp only [take]
  repeat' first
    | exact trivial
    | exact open_
    | apply And.intro
    | intro _ _
  all_goals first
    | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct Take.lock).data.size).toNat
       rw [lockSize]
       decide)
    | exact Nat.le_trans (by decide) mktSize
    | exact Nat.le_trans (show _ ≤ 17 by decide) long

theorem lock_bounded (now : UInt64) : (lockStake now).toUpdateN.Bounded := by
  refine (lockStake now).bounded (by dsl_each decide) (fun x long sat _ => ?_)
  have lockSize : UInt64.ofNat (x.acct Lock.lock).data.size = Record.size := (sat _ (.head _)).exactSize _ rfl
  have poolSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.head _)))).minSize (by decide))
  have dexSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).minSize (by decide))
  have mktSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).minSize (by decide))
  change 17 ≤ x.ix.size at long
  have terms : (poolTerms Lock.mkt : Query (Fin Lock.count) 17 Unit).bounded x := poolTerms_bounded x _ mktSize
  simp only [lockStake]
  repeat' first
    | exact trivial
    | exact terms
    | apply And.intro
    | intro _ _
  all_goals first
    | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct Lock.lock).data.size).toNat
       rw [lockSize]
       decide)
    | exact Nat.le_trans (by decide) mktSize
    | exact Nat.le_trans (by decide) poolSize
    | exact Nat.le_trans (by decide) dexSize
    | exact Nat.le_trans (show _ ≤ 17 by decide) long

theorem deposit_sized : Handler.WellSized depositCpi := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  all_goals
    simp only [depositCpi, BoundCpiSpecExt.unsigned, PdaSpecN.optReserve]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl
theorem request_sized : Handler.WellSized requestCpi := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  all_goals
    simp only [requestCpi, BoundCpiSpecExt.unsigned, PdaSpecN.optReserve]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl
theorem withdraw_sized : Handler.WellSized withdrawCpi := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  all_goals
    simp only [withdrawCpi, BoundCpiSpecExt.unsigned, PdaSpecN.optReserve]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

/-! ### What each handler reads -/

theorem eval_readKey {ι : Type} {l : Nat} (x : Query.Inputs ι) (i : ι) : (readKey i : Query ι l Pubkey).eval x = .ok (x.key i) := rfl

/-- What `free` asks, in the words of the promises. -/
def FreeRead {n : Nat} (x : Query.Inputs (Fin n)) (lock mkt risk clock : Fin n) : Prop :=
  let r := Record.readBytes (x.acct lock).data
  (Market.readBytes (x.acct mkt).data).status = STATUS_RESOLVED ∨
    ((Market.readBytes (x.acct mkt).data).activeLegs = 0 ∧ IsPoolOf (x.acct risk) { r with market := x.key mkt } ∧ x.key clock = CLOCK ∧
      PoolOver (x.acct risk) (byteArrayReadU64 (x.acct clock).data 32))

theorem poolEnd_ok {n : Nat} {l : Nat} (x : Query.Inputs (Fin n)) (lock mkt risk clock : Fin n)
    (ok : (poolEnd lock mkt risk clock : Query (Fin n) l Unit).eval x = .ok ()) :
    (Market.readBytes (x.acct mkt).data).activeLegs = 0 ∧ IsPoolOf (x.acct risk) { Record.readBytes (x.acct lock).data with market := x.key mkt } ∧ x.key clock = CLOCK ∧
      PoolOver (x.acct risk) (byteArrayReadU64 (x.acct clock).data 32) := by
  simp only [poolEnd] at ok
  query_ok [Record.q.controller, Record.q.core, Record.q.dex, Record.eval_q.marketId, Market.eval_q.activeLegs, Query.size, keyEqConst] at ok
  obtain ⟨owner, size, magic, core, dex, market, id, bit, a, b, clock_, -, never, come, long, short, legs⟩ := ok
  exact ⟨legs, ⟨owner, size, magic, core, dex, market, id, bit, a, b⟩, clock_, never, come, long, short⟩

theorem free_ok {n : Nat} {l : Nat} (x : Query.Inputs (Fin n)) (lock mkt risk clock : Fin n)
    (ok : (free lock mkt risk clock : Query (Fin n) l Unit).eval x = .ok ()) : FreeRead x lock mkt risk clock := by
  simp only [free] at ok
  rw [Query.query_bind] at ok
  obtain ⟨status, read, ok⟩ := ok
  rw [Market.eval_q.status] at read
  cases read
  change (if _ then _ else _) = _ at ok
  split at ok
  · rename_i resolved
    exact .inl (beq_iff_eq.mp resolved)
  · exact .inr (poolEnd_ok x lock mkt risk clock ok)

theorem ask_reads (d : AskCall) (v : AskView) (ok : (ask d.c.slot).read.eval d.inputs = .ok v) :
    d.insurance.key ≠ d.pid ∧ d.lock.before.creator = d.creator.key ∧ d.lock.before.market = d.mkt.key ∧
    d.mkt.old.owner = d.lock.before.core ∧ d.lock.before.insurance = d.insurance.key ∧ (Market.readBytes d.mkt.old.data).marketId = d.lock.before.marketId ∧
    (Market.readBytes d.mkt.old.data).dex = d.lock.before.dex ∧
    d.lock.before.amount ≠ 0 ∧ d.lock.before.pool = d.pool.key ∧
    d.lock.before.receipt = d.receipt.key ∧ (free Ask.lock Ask.mkt Ask.risk Ask.clock : Query (Fin Ask.count) 1 Unit).eval d.inputs = .ok () ∧
    (⟨d.receipt.before.shares⟩ : AskView) = v := by
  simp only [ask] at ok
  query_ok [Record.q.creator, Record.q.market, Record.q.core, Record.q.insurance, Record.q.pool, Record.q.receipt, Record.eval_q.marketId,
    Record.eval_q.amount, Record.q.dex, Market.q.dex, Market.eval_q.marketId, Receipt.eval_q.shares, Bool.not_eq_true', decide_eq_false_iff_not] at ok
  exact ok

theorem take_reads (d : TakeCall) (v : TakeView) (ok : (take d.c.slot).read.eval d.inputs = .ok v) :
    d.insurance.key ≠ d.pid ∧ d.lock.before.creator = d.creator.key ∧ d.lock.before.market = d.mkt.key ∧
    d.mkt.old.owner = d.lock.before.core ∧ d.lock.before.insurance = d.insurance.key ∧ (Market.readBytes d.mkt.old.data).marketId = d.lock.before.marketId ∧
    (Market.readBytes d.mkt.old.data).dex = d.lock.before.dex ∧
    d.lock.before.amount ≠ 0 ∧ d.lock.before.pool = d.pool.key ∧
    d.lock.before.receipt = d.receipt.key ∧ (free Take.lock Take.mkt Take.risk Take.clock : Query (Fin Take.count) 17 Unit).eval d.inputs = .ok () ∧
    (⟨byteArrayReadU64 d.ix 1, byteArrayReadU64 d.ix 9⟩ : TakeView) = v := by
  simp only [take] at ok
  query_ok [Record.q.creator, Record.q.market, Record.q.core, Record.q.insurance, Record.q.pool, Record.q.receipt, Record.eval_q.marketId,
    Record.eval_q.amount, Record.q.dex, Market.q.dex, Market.eval_q.marketId, Query.arg, Bool.not_eq_true', decide_eq_false_iff_not] at ok
  exact ok

theorem calmFunding_ok (f : UInt64) (ok : calmFunding f = true) : CalmFunding f := by
  simp only [calmFunding, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  rcases ok with none_ | ⟨⟨⟨limit, base⟩, fades⟩, soon⟩
  · exact .inl none_
  · exact .inr ⟨limit, base, fades, soon⟩

theorem poolTerms_ok {n : Nat} {l : Nat} (x : Query.Inputs (Fin n)) (mkt : Fin n) (ok : (poolTerms mkt : Query (Fin n) l Unit).eval x = .ok ()) :
    PoolTerms (Market.readBytes (x.acct mkt).data) := by
  simp only [poolTerms] at ok
  query_ok [Market.eval_q.maxMoveBps, Market.eval_q.imBps, Market.eval_q.mmBps, Market.eval_q.tradeFeeBps, Market.eval_q.maxStaleness, Market.eval_q.liqFeeBps,
    Market.eval_q.minMm, Market.eval_q.fundingCfg, decide_eq_true_eq] at ok
  obtain ⟨user, im, low, high, room, least, most, fee, min, funding⟩ := ok
  exact ⟨user, im, low, high, room, least, most, fee, min, calmFunding_ok _ funding⟩

theorem lock_reads (d : LockCall) (v : LockView) (ok : (lockStake d.c.slot).read.eval d.inputs = .ok v) :
    d.insurance.key ≠ d.pid ∧ d.lock.before.creator = d.creator.key ∧ d.lock.before.market = d.mkt.key ∧ d.lock.before.amount = 0 ∧
    (poolTerms Lock.mkt : Query (Fin Lock.count) 17 Unit).eval d.inputs = .ok () ∧ d.mkt.before.dex = d.dex.key ∧ (Dex.readBytes d.dex.old.data).closed ≠ 0 ∧ d.pool.before.poolKind = 1 ∧ d.pool.before.market = d.mkt.key ∧ d.mkt.before.bufferAuth = d.pool.key ∧
    d.pool.before.percolatorProg = d.core.key ∧ 0 < byteArrayReadU64 d.ix 1 ∧
    (⟨byteArrayReadU64 d.ix 1, byteArrayReadU64 d.ix 9, d.mkt.before.marketId, d.pool.key, d.receipt.key, d.insurance.key,
      d.core.key, d.dex.key⟩ : LockView) = v := by
  simp only [lockStake] at ok
  query_ok [Record.q.creator, Record.q.market, Record.eval_q.amount, Pool.eval_q.poolKind, Pool.q.market, Pool.q.percolatorProg,
    Market.q.bufferAuth, Market.q.dex, Dex.eval_q.closed, Market.eval_q.marketId, eval_readKey, Query.arg, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at ok
  exact ok

/-! ### What one call does -/

/-- `b` is `a`, with no less SOL. -/
def Same (a b : ChainAcct) : Prop := b = { a with lamports := b.lamports } ∧ a.lamports ≤ b.lamports

theorem Same.of_eq {a b : ChainAcct} (eq : b = a) : Same a b := by
  subst eq
  exact ⟨rfl, UInt64.le_refl _⟩

theorem Same.trans {a b d : ChainAcct} (first : Same a b) (then_ : Same b d) : Same a d :=
  ⟨then_.1.trans (by rw [first.1]), UInt64.le_trans first.2 then_.2⟩

theorem Same.live {a b : ChainAcct} (same : Same a b) (live : a.lamports ≠ 0) : b.lamports ≠ 0 := fun zero => live <| by
  have least := UInt64.le_iff_toNat_le.mp same.2
  rw [zero] at least
  exact UInt64.toNat_inj.mp (Nat.le_zero.mp least)

theorem Same.lock {c c' : Chain} {pid k : Pubkey} (same : Same (c.acctOrEmpty k) (c'.acctOrEmpty k)) (is : IsLock c pid k) :
    IsLock c' pid k ∧ lockAt c' k = lockAt c k := by
  have live := same.live is.1.1
  have data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by rw [same.1]
  have owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by rw [same.1]
  refine ⟨⟨⟨live, owner.trans is.1.2.1, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [data]
    exact is.1.2.2.1
  · rw [data]
    exact is.1.2.2.2
  · rw [data]
    exact is.2
  · unfold lockAt
    rw [data]

/-- What a call of the program leaves of its other accounts, and for whom it signs. -/
structure Left {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (lock : Pubkey) : Prop where
  signs : ∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true → key ∈ d.sg ∨ key = lock
  keeps : ∀ q, (d.c.acctOrEmpty q).owner = d.pid → Same (d.c.acctOrEmpty q) (d.committed.acctOrEmpty q)

/-- What `free` read, as a sentence about the chain. -/
theorem stake_free {op : UInt8} {n : Nat} {d : Attempt dispatch op n} {lock mkt risk clock : Fin n} {r : Record}
    (market : r.market = d.key mkt) (core : (d.c.acctOrEmpty (d.key mkt)).owner = r.core)
    (mark : byteArrayReadU32 (d.c.acctOrEmpty (d.key mkt)).data 0 = Market.marker)
    (id : (Market.readBytes (d.c.acctOrEmpty (d.key mkt)).data).marketId = r.marketId)
    (dex : (Market.readBytes (d.c.acctOrEmpty (d.key mkt)).data).dex = r.dex)
    (read : FreeRead d.inputs lock mkt risk clock) (same : Record.readBytes (d.inputs.acct lock).data = r := by rfl) : StakeFree d.c r := by
  subst same
  unfold StakeFree MarketThere
  rw [market]
  refine ⟨⟨core, mark, id, dex⟩, read.imp (fun resolved => resolved) ?_⟩
  rintro ⟨legs, pool, clock_, over⟩
  refine ⟨legs, d.key risk, ?_, ?_⟩
  · unfold IsPoolOf at pool ⊢
    rw [market]
    exact pool
  · unfold timeOf
    rw [← clock_]
    exact over

theorem ask_did (d : AskCall) (ok : d.ok) : Left d d.lock.key ∧
    IsLock d.c d.pid d.lock.key ∧ d.creator.signed ∧ d.lock.before.creator = d.creator.key ∧ d.lock.before.market = d.mkt.key ∧
    d.lock.before.pool = d.pool.key ∧ d.lock.before.receipt = d.receipt.key ∧ StakeFree d.c d.lock.before ∧
    ∃ one, d.calls = [one] ∧ one.Is d.lock.before.insurance
      [(d.pool.key, false, false), (d.receipt.key, true, false), (d.lock.key, false, true), (d.mkt.key, false, false)]
      (4 :: u64ToLeBytes d.receipt.before.shares) := by
  obtain ⟨met, -, made⟩ := d.met_signed ask dispatch_rows askRow (ask_safe _) (ask_bounded _) request_sized ok
  obtain ⟨_, _, sat, v, new, read, computed⟩ := met
  obtain ⟨other, creator, market, core, insurance, id, dex, used, pool, receipt, open_, -⟩ := ask_reads d v read
  obtain ⟨did, signs⟩ := made v new read computed
  have kept := d.signed_calls_keep_ours (fun _ => ask) dispatch_rows askRow (fun _ => ask_safe _) (fun _ => ask_bounded _)
    request_sized other ok read computed (unsigned := fun _ _ _ => rfl)
  have record := ((d.sat_record Ask.lock _ rfl rfl rfl rfl (by decide)).mp (sat _ (.head _))).2.2
  have signed := of_decide_eq_true ((sat _ (.tail _ (.head _))).signer rfl)
  have mark := (sat _ (.tail _ (.tail _ (.tail _ (.head _))))).tag 0 _ rfl
  obtain ⟨one, single, is⟩ := did.called
  obtain rfl := (ask_reads d v read).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨signs, fun q own => kept.others d (fun i => i.elim0) own⟩, ⟨record, used⟩, signed, creator, market, pool, receipt, ?_,
    one, single, insurance ▸ is⟩
  exact stake_free market core mark id dex (free_ok d.inputs _ _ _ _ open_)

theorem take_did (d : TakeCall) (ok : d.ok) : Left d d.lock.key ∧
    IsLock d.c d.pid d.lock.key ∧ d.creator.signed ∧ d.lock.before.creator = d.creator.key ∧ d.lock.before.market = d.mkt.key ∧
    d.lock.before.pool = d.pool.key ∧ d.lock.before.receipt = d.receipt.key ∧ StakeFree d.c d.lock.before ∧
    ∃ one, d.calls = [one] ∧ one.Is d.lock.before.insurance
      [(d.pool.key, true, false), (d.receipt.key, true, false), (d.lock.key, false, true), (d.dex.key, false, false),
        (d.mkt.key, true, false), (d.dest.key, true, false), (d.mint.key, false, false), (d.vault.key, true, false),
        (d.token.key, false, false), (d.core.key, false, false)]
      (8 :: u64ToLeBytes (byteArrayReadU64 d.ix 1) ++ u64ToLeBytes (byteArrayReadU64 d.ix 9)) := by
  obtain ⟨met, -, made⟩ := d.met_signed take dispatch_rows takeRow (take_safe _) (take_bounded _) withdraw_sized ok
  obtain ⟨_, _, sat, v, new, read, computed⟩ := met
  obtain ⟨other, creator, market, core, insurance, id, dex, used, pool, receipt, open_, -⟩ := take_reads d v read
  obtain ⟨did, signs⟩ := made v new read computed
  have kept := d.signed_calls_keep_ours (fun _ => take) dispatch_rows takeRow (fun _ => take_safe _) (fun _ => take_bounded _)
    withdraw_sized other ok read computed (unsigned := fun _ _ _ => rfl)
  have record := ((d.sat_record Take.lock _ rfl rfl rfl rfl (by decide)).mp (sat _ (.head _))).2.2
  have signed := of_decide_eq_true ((sat _ (.tail _ (.head _))).signer rfl)
  have mark := (sat _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).tag 0 _ rfl
  obtain ⟨one, single, is⟩ := did.called
  obtain rfl := (take_reads d v read).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨signs, fun q own => kept.others d (fun i => i.elim0) own⟩, ⟨record, used⟩, signed, creator, market, pool, receipt, ?_,
    one, single, insurance ▸ is⟩
  exact stake_free market core mark id dex (free_ok d.inputs _ _ _ _ open_)

/-- What `Lock` writes. -/
def lockFields (d : LockCall) : List Record.Put :=
  [.pool d.pool.key, .receipt d.receipt.key, .insurance d.insurance.key, .core d.core.key, .marketId d.mkt.before.marketId,
    .amount (byteArrayReadU64 d.ix 1), .lockedAt d.c.slot, .dex d.dex.key]

theorem lock_terms (d : LockCall) (ok : (poolTerms Lock.mkt : Query (Fin Lock.count) 17 Unit).eval d.inputs = .ok ()) : PoolTerms d.mkt.before :=
  poolTerms_ok d.inputs Lock.mkt ok

set_option maxHeartbeats 1000000 in
theorem lock_did (d : LockCall) (ok : d.ok) :
    (∀ made ∈ d.calls, ∀ key writable, made.hasAccount key writable true → key ∈ d.sg ∨ key = d.lock.key) ∧
    (∀ q, q ≠ d.lock.key → (d.c.acctOrEmpty q).owner = d.pid → Same (d.c.acctOrEmpty q) (d.committed.acctOrEmpty q)) ∧
    IsRecord d.lock.old d.pid Record.size Record.marker ∧
    (d.creator.signed ∧ d.lock.before.creator = d.creator.key ∧ d.lock.before.market = d.mkt.key ∧ d.lock.before.amount = 0 ∧
      byteArrayReadU64 d.ix 1 ≠ 0) ∧
    (d.pool.old.owner = d.insurance.key ∧ d.pool.before.poolKind = 1 ∧ d.pool.before.market = d.mkt.key ∧
      d.mkt.old.owner = d.core.key ∧ d.mkt.before.bufferAuth = d.pool.key ∧ PoolTerms d.mkt.before ∧
      d.mkt.before.dex = d.dex.key ∧ (Dex.readBytes d.dex.old.data).closed ≠ 0) ∧
    d.lock.new = { d.lock.old with data := afterWrites d.lock.old (Record.set (lockFields d)).words } ∧
    ∃ one, d.calls = [one] ∧ one.Is d.insurance.key
      [(d.pool.key, true, false), (d.receipt.key, true, true), (d.lock.key, false, true), (d.dex.key, true, false),
        (d.mkt.key, true, false), (d.src.key, true, false), (d.mint.key, false, false), (d.vault.key, true, false),
        (d.token.key, false, false), (d.core.key, false, false)]
      (1 :: u64ToLeBytes (byteArrayReadU64 d.ix 1) ++ u64ToLeBytes (byteArrayReadU64 d.ix 9)) := by
  obtain ⟨met, -, made⟩ := d.met_signed lockStake dispatch_rows lockRow (lock_safe _) (lock_bounded _) deposit_sized ok
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  obtain ⟨other, creator, market, unused, users, inDex, shut, kind, ofMarket, auth, -, some_, -⟩ := lock_reads d v read
  have terms := lock_terms d users
  obtain ⟨did, signs⟩ := made v new read computed
  have kept := d.signed_calls_keep_ours (fun _ => lockStake) dispatch_rows lockRow (fun _ => lock_safe _) (fun _ => lock_bounded _)
    deposit_sized other ok read computed (unsigned := fun _ _ _ => rfl)
  have record := ((d.sat_record Lock.lock _ rfl rfl rfl rfl (by decide)).mp (sat _ (.head _))).2.2
  have signed := of_decide_eq_true ((sat _ (.tail _ (.head _))).signer rfl)
  have poolOwner := (sat _ (.tail _ (.tail _ (.head _)))).owner
  have mktOwner := (sat _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).owner
  obtain ⟨one, single, is⟩ := did.called
  obtain rfl := (lock_reads d v read).2.2.2.2.2.2.2.2.2.2.2.2
  have different (j : Fin 12) (ne : (0 : Fin 12) ≠ j) : d.key 0 ≠ d.key j := d.apart_of_distinct count distinct ne
  have free : d.key 0 ∉ [d.key 2, d.key 3, d.key 4, d.key 5, d.key 6, d.key 8] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨different _ (by decide), different _ (by decide), different _ (by decide), different _ (by decide),
      different _ (by decide), different _ (by decide)⟩
  have new := d.newData ok did.wrote (i := OpeningStake.Lock.lock) (List.mem_ofFn.mpr ⟨0, rfl⟩) free record.1 Record.readBytes
  refine ⟨signs, fun q apart own => kept.others d (fun _ => apart) own, record,
    ⟨signed, creator, market, unused, fun zero => ?_⟩, ⟨poolOwner, kind, ofMarket, mktOwner, auth, terms, inDex, shut⟩, new, one, single, is⟩
  rw [zero] at some_
  exact absurd some_ (by decide)

theorem notYet_ok {n : Nat} {l : Nat} (x : Query.Inputs (Fin n)) (mkt : Fin n) (ok : (notYet mkt : Query (Fin n) l Unit).eval x = .ok ()) :
    ¬ IsMarked (x.acct mkt) := by
  simp only [notYet] at ok
  rw [Query.query_bind] at ok
  obtain ⟨size, read, ok⟩ := ok
  change Except.ok _ = _ at read
  cases read
  rintro ⟨long, mark⟩
  change (if _ then _ else _) = _ at ok
  split at ok
  · query_ok [] at ok
    exact ok mark
  · rename_i short
    exact short (decide_eq_true long)

theorem open_did (d : OpenCall) (ok : d.ok) : ¬ IsMarked d.mkt.old ∧ ∃ v : OpenView, (v.market = d.mkt.key ∧ v.creator = d.creator.key ∧ v.controller = d.controller.key) ∧
    d.AccountMade (openLock d.c.slot) newLock v () := by
  obtain ⟨met, made⟩ := d.met_create openLock dispatch_rows openRow (open_safe _) (open_bounded _) (fun i => i.elim0) ok
  obtain ⟨_, _, _, v, new, read, computed⟩ := met
  have account := made v new read computed
  simp only [openLock] at read
  query_ok [eval_readKey] at read
  have early : ¬ IsMarked d.mkt.old := notYet_ok d.inputs OpeningStake.Open.mkt read.1
  refine ⟨early, v, ?_, account⟩
  rw [← read.2]
  exact ⟨rfl, rfl, rfl⟩

/-! ### The promises about one call -/

theorem exactly {op : UInt8} {n : Nat} {inner : Ptr → SolanaM Unit}
    (row : (op, CheckedDispatch.exactly n inner Err.invalidArgument) ∈ rows) (fits : n < 2 ^ 64) : Attempt.Exactly dispatch op n :=
  Attempt.exactlyOf (inner := inner) (tooMany := Err.invalidArgument) (fits := fits) fun d ok => d.row dispatch_rows row ok (by decide)

theorem openIsEmpty : OpenIsEmpty := by
  refine ⟨exactly openRow (by decide), fun d ok => ?_⟩
  obtain ⟨early, v, ⟨market, creator, controller⟩, account⟩ := open_did d ok
  have created := account.created
  have wide : Record.size.toNat ≤ (DslCreateRecord.zeroData Record.size).size := by
    rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]
    exact Nat.le_refl _
  have there := congrArg (fun a : Option ChainAcct => a.getD d.lock.committed) created.there
  have now : (d.committed.accts (d.key OpeningStake.Open.lock)).getD d.lock.committed = d.lock.committed := by
    cases get : d.committed.accts (d.key OpeningStake.Open.lock) with
    | none => rfl
    | some a =>
      change a = d.committed.acctOrEmpty (d.key OpeningStake.Open.lock)
      simp only [Chain.acctOrEmpty, get]
  replace there := now.symm.trans there
  refine ⟨account.signed, early, created.unused, congrArg ChainAcct.owner there, ?_⟩
  have data : d.lock.committed.data = _ := congrArg ChainAcct.data there
  have all := (congrArg Record.readBytes data).trans (Record.readBytes_init _ _ wide)
  dsimp only
  rw [all]
  exact ⟨market, creator, controller, rfl⟩

theorem locksOnce : LocksOnce := by
  refine ⟨exactly lockRow (by decide), fun d ok => ?_⟩
  obtain ⟨-, -, record, who, pool, new, calls⟩ := lock_did d ok
  have long : Record.size.toNat ≤ d.lock.old.data.size := Nat.le_of_eq record.2.2.1.symm
  rw [show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..] at new
  have after : d.lock.after = { d.lock.before with
      pool := d.pool.key, receipt := d.receipt.key, insurance := d.insurance.key, core := d.core.key
      marketId := d.mkt.before.marketId, amount := byteArrayReadU64 d.ix 1, lockedAt := d.c.slot, dex := d.dex.key } := by
    change Record.readBytes d.lock.new.data = _
    rw [new]
    exact Record.readBytes_set _ _ long
  refine ⟨who, pool, ⟨?_, ?_⟩, after, calls⟩
  · change IsRecord d.lock.new d.pid _ _
    rw [new]
    exact ⟨record.1, record.2.1, (DslLifecycle.applyWordsBytes_size _ _).trans record.2.2.1,
      Record.set_marker _ _ long record.2.2.2⟩
  · change d.lock.after.amount ≠ 0
    rw [after]
    exact who.2.2.2.2

theorem asksOnlyWhenFree : AsksOnlyWhenFree := ⟨exactly askRow (by decide), fun d ok => (ask_did d ok).2⟩
theorem takesOnlyWhenFree : TakesOnlyWhenFree := ⟨exactly takeRow (by decide), fun d ok => (take_did d ok).2⟩

/-! ### Any instruction of the program -/

/-- What one instruction of the program does to a lock that holds a stake: nothing. And when it signs with its address. -/
def Fine (pid : Pubkey) (signers : List Pubkey) (calls : List CpiCall) (c c' : Chain) : Prop :=
  ∀ k, IsLock c pid k → Same (c.acctOrEmpty k) (c'.acctOrEmpty k) ∧
    ∀ p, p ≠ systemProgId → ∀ call ∈ calls, call.programIs p → ∀ writable, call.hasAccount k writable true →
      k ∈ signers ∨ (StakeFree c (lockAt c k) ∧ (lockAt c k).creator ∈ signers)

theorem open_fine (d : OpenCall) (ok : d.ok) (notSystem : d.pid ≠ systemProgId) : Fine d.pid d.sg d.calls d.c d.committed := by
  obtain ⟨-, v, -, account⟩ := open_did d ok
  have created := account.created
  intro k is
  have mine : (d.c.acctOrEmpty k).owner = d.pid := is.1.2.1
  refine ⟨?_, fun p other call listed is_ => absurd (pubkeyToBytes_injective (is_.symm.trans (account.calls call listed))) other⟩
  have notNew : k ≠ d.key OpeningStake.Open.lock := fun same => notSystem (mine.symm.trans (same ▸ created.unused.1))
  by_cases payer : k = d.key OpeningStake.Open.creator
  · subst payer
    have enough : ¬ (d.c.acctOrEmpty (d.key OpeningStake.Open.lock)).lamports.toNat < rentExemptMinBalance d.c.rent Record.size.toNat :=
      fun less => notSystem (mine.symm.trans (created.payerSystem less))
    have rent := created.rent
    have paid := created.paid
    refine ⟨created.payerKept, UInt64.le_iff_toNat_le.mpr ?_⟩
    change _ = max (d.c.acctOrEmpty (d.key OpeningStake.Open.lock)).lamports.toNat (rentExemptMinBalance d.c.rent Record.size.toNat) at rent
    rw [Nat.max_eq_left (Nat.le_of_not_lt enough)] at rent
    change (d.committed.acctOrEmpty (d.key OpeningStake.Open.lock)).lamports.toNat + (d.committed.acctOrEmpty (d.key OpeningStake.Open.creator)).lamports.toNat =
      (d.c.acctOrEmpty (d.key OpeningStake.Open.lock)).lamports.toNat + (d.c.acctOrEmpty (d.key OpeningStake.Open.creator)).lamports.toNat at paid
    change (d.committed.acctOrEmpty (d.key OpeningStake.Open.lock)).lamports.toNat = _ at rent
    omega
  · refine .of_eq (account.wrote.others k (fun listed => ?_) (fun listed => ?_))
    · obtain ⟨_, member, _⟩ := List.mem_map.mp listed
      obtain ⟨i, _⟩ := List.mem_ofFn.mp member
      exact i.elim0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      exact listed.elim payer notNew

theorem lock_fine (d : LockCall) (ok : d.ok) : Fine d.pid d.sg d.calls d.c d.committed := by
  obtain ⟨signs, keeps, -, ⟨-, -, -, unused, -⟩, -⟩ := lock_did d ok
  intro k is
  have other : k ≠ d.lock.key := fun same => is.2 (same ▸ unused)
  exact ⟨keeps k other is.1.2.1, fun _ _ call listed _ _ passed => .inl ((signs call listed _ _ passed).resolve_right other)⟩

theorem fine_of_left {op : UInt8} {n : Nat} {d : Attempt dispatch op n} {lock : Pubkey} (left : Left d lock)
    (ended : StakeFree d.c (lockAt d.c lock) ∧ (lockAt d.c lock).creator ∈ d.sg) : Fine d.pid d.sg d.calls d.c d.committed :=
  fun k is => ⟨left.keeps k is.1.2.1, fun _ _ call listed _ _ passed => (left.signs call listed _ _ passed).imp id fun same => by
    rw [same]
    exact ended⟩

/-- An attempt that passes this many accounts, as one of the operation. -/
def named {op : UInt8} (d : Attempt dispatch op 0) {n : Nat} (count : d.metas.length = n) : Attempt dispatch op n :=
  { d with enough := Nat.le_of_eq count.symm }

theorem any_fine {op : UInt8} (d : Attempt dispatch op 0) (ok : d.ok) (notSystem : d.pid ≠ systemProgId) :
    Fine d.pid d.sg d.calls d.c d.committed := by
  have ran : RanCalling (CheckedDispatch.dispatchRows rows PErr.invalidInstruction) d.c d.metas d.sg d.ix d.pid d.committed d.calls :=
    dispatch_rows ▸ d.ran ok
  obtain ⟨-, handler, member, -⟩ := RanCalling.row d.fits ran (by decide)
  rw [d.opcode.2] at member
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact open_fine (named d (openIsEmpty.1 d ok)) ok notSystem
  · exact lock_fine (named d (locksOnce.1 d ok)) ok
  · let e := named d (asksOnlyWhenFree.1 d ok)
    obtain ⟨left, -, signed, creator, -, -, -, ended, -⟩ := ask_did e ok
    exact fine_of_left (d := e) left ⟨ended, (congrArg (· ∈ d.sg) creator).mpr signed⟩
  · let e := named d (takesOnlyWhenFree.1 d ok)
    obtain ⟨left, -, signed, creator, -, -, -, ended, -⟩ := take_did e ok
    exact fine_of_left (d := e) left ⟨ended, (congrArg (· ∈ d.sg) creator).mpr signed⟩

theorem ours_fine {dep : Deployment} {c c' : Chain} {ms : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (program : dep.entrypoint = dispatch) (notSystem : dep.progId ≠ systemProgId)
    (step : EntryStep dep c (.ours ms signers data calls) c') : Fine dep.progId signers calls c c' := by
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ bounds unlinked run recorded =>
    rw [program] at run
    have ran : RanCalling (CheckedDispatch.dispatchRows rows PErr.invalidInstruction) c ms signers data dep.progId
        (commitIx c ms signers post) calls := by
      rw [← dispatch_rows]
      exact ⟨{ serializeTxWithCpi c ms signers data dep.progId cpi with linkedCalleeProgs := linked, cpiReturnDataHandler := returns },
        post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, run, rfl, recorded⟩
    obtain ⟨long, handler, member, -⟩ := RanCalling.row bounds ran (by decide)
    let d : Attempt dispatch (byteArrayRead data 0) 0 :=
      { c := c, pid := dep.progId, sg := signers, ix := data, metas := ms, cpi := cpi, linked := linked, returns := returns,
        enough := Nat.zero_le _, fits := bounds, opcode := ⟨long, rfl⟩, policy := policy, unlinked := unlinked }
    have ok : d.ok := ⟨post, run⟩
    have done : dispatch ACC_MEM_LO d.start = .ok () post := run
    have after : d.committed = commitIx c ms signers post := by
      unfold Attempt.committed
      rw [done]
    have made : d.calls = calls := by
      unfold Attempt.calls
      rw [done]
      exact recorded
    rw [← after, ← made]
    exact any_fine d ok notSystem

/-! ### Any history -/

theorem other_same {dep : Deployment} {c c' : Chain} {p k : Pubkey} (notSystem : dep.progId ≠ systemProgId)
    (step : EntryStep dep c (.other p) c') (is : IsLock c dep.progId k) : Same (c.acctOrEmpty k) (c'.acctOrEmpty k) := by
  cases step with
  | other notOurs rules _ =>
    have mine : (c.acctOrEmpty k).owner = dep.progId := is.1.2.1
    cases had : c.accts k with
    | none =>
      simp only [Chain.acctOrEmpty, had] at mine
      exact absurd mine.symm notSystem
    | some a =>
      have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
      rw [old] at mine
      obtain ⟨lam, more, now⟩ := rules.ownerRule k a had fun same => notOurs (same.symm.trans mine)
      have new : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
      rw [new, old]
      exact ⟨rfl, UInt64.le_iff_toNat_le.mpr more⟩

theorem reap_same {c : Chain} {k : Pubkey} (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
  cases had : c.accts k with
  | none => exact absurd (by simp only [Chain.acctOrEmpty, had]) live
  | some a =>
    have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
    have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ live⟩
    rw [old]
    simp only [Chain.acctOrEmpty, kept]

theorem time_same {c c' : Chain} (accts : c'.accts = c.accts) (k : Pubkey) : c'.acctOrEmpty k = c.acctOrEmpty k := by
  simp only [Chain.acctOrEmpty, accts]

theorem lockStaysForever : LockStaysForever := by
  intro dep c c' history k program notSystem path is
  have done : IsLock c' dep.progId k ∧ Same (c.acctOrEmpty k) (c'.acctOrEmpty k) := by
    induction path with
    | nil => exact ⟨is, .of_eq rfl⟩
    | @entry a b _ e _ step _ ih =>
      have same : Same (a.acctOrEmpty k) (b.acctOrEmpty k) := by
        cases e with
        | ours => exact (ours_fine program notSystem step k is).1
        | other => exact other_same notSystem step is
      obtain ⟨there, rest⟩ := ih (same.lock is).1
      exact ⟨there, same.trans rest⟩
    | reap _ ih =>
      have same : Same _ _ := .of_eq (reap_same is.1.1)
      obtain ⟨there, rest⟩ := ih (same.lock is).1
      exact ⟨there, same.trans rest⟩
    | time _ accts _ ih =>
      have same : Same _ _ := .of_eq (time_same accts k)
      obtain ⟨there, rest⟩ := ih (same.lock is).1
      exact ⟨there, same.trans rest⟩
  exact done

section Stake
open Percolator.Insurance.Audit (IsReceipt receiptAt)

/-- A history goes on. -/
theorem join {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry} (first : HistoryPath R a es b)
    (then_ : HistoryPath R b fs c) : HistoryPath R a (es ++ fs) c := by
  induction first with
  | nil => exact then_
  | entry step _ ih => exact .entry step (ih then_)
  | reap _ ih => exact .reap (ih then_)
  | time slot accts _ ih => exact .time slot accts (ih then_)

theorem goes_on {ins : Deployment} {a b : Chain} {es : List TxEntry} (reached : Reached Percolator.InsuranceModule.dispatch ins a)
    (path : HistoryPath (EntryStep ins) a es b) : Reached Percolator.InsuranceModule.dispatch ins b := by
  obtain ⟨program, notSystem, c₀, before, fresh, start⟩ := reached
  exact ⟨program, notSystem, c₀, _, fresh, join start path⟩

/-- One part of a history in which the owner signs no call of the InsuranceModule. -/
theorem receipt_part {ins : Deployment} {a b : Chain} {es : List TxEntry} {lock k : Pubkey}
    (reached : Reached Percolator.InsuranceModule.dispatch ins a) (path : HistoryPath (EntryStep ins) a es b)
    (is : IsReceipt a ins.progId k) (owner : (receiptAt a k).owner = lock)
    (unsigned : ∀ accounts signers data calls, .ours accounts signers data calls ∈ es → lock ∉ signers) :
    Same (a.acctOrEmpty k) (b.acctOrEmpty k) ∧ IsReceipt b ins.progId k ∧ (receiptAt b k).owner = lock := by
  obtain ⟨there, same⟩ := Percolator.Insurance.Proofs.History.myReceiptStaysMine ins a b es k reached path is
    (fun accounts signers data calls listed => owner ▸ unsigned accounts signers data calls listed)
  refine ⟨same, there, ?_⟩
  have data : (b.acctOrEmpty k).data = (a.acctOrEmpty k).data := by rw [same.1]
  unfold receiptAt at owner ⊢
  rw [data]
  exact owner

theorem stakeStays : StakeStays := by
  intro os ins c c' ran lock receipt program notSystem reached path isLock isReceipt owner never
  have done : IsReceipt c' ins.progId receipt ∧ Same (c.acctOrEmpty receipt) (c'.acctOrEmpty receipt) := by
    induction path with
    | nil => exact ⟨isReceipt, .of_eq rfl⟩
    | @away a b _ p e ran seen step unsigned _ ih =>
      have part : HistoryPath (EntryStep ins) a [e] b := .entry step (.nil _)
      obtain ⟨same, there, owned⟩ := receipt_part reached part isReceipt owner
        fun accounts signers data calls listed => unsigned accounts signers data calls (List.mem_singleton.mp listed).symm
      obtain ⟨locked, record⟩ := (other_same notSystem seen isLock).lock isLock
      obtain ⟨last, rest⟩ := ih (goes_on reached part) locked there owned (record ▸ never)
      exact ⟨last, same.trans rest⟩
    | @run a b _ accounts signers data calls inside ran step unsigned inner passed _ ih =>
      obtain ⟨kept, signs⟩ := ours_fine program notSystem step lock isLock
      obtain ⟨same, there, owned⟩ := receipt_part reached inner isReceipt owner
        fun accounts' signers' data' calls' listed signed => by
          rcases passed _ _ _ _ listed lock signed with here | ⟨call, made, to, writable, signed_⟩
          · exact unsigned here
          · rcases signs ins.progId reached.2.1 call made to writable signed_ with here | ended
            · exact unsigned here
            · exact never a signers (.head _) ended
      obtain ⟨locked, record⟩ := kept.lock isLock
      obtain ⟨last, rest⟩ := ih (goes_on reached inner) locked there owned
        (record ▸ fun at_ signers listed => never at_ signers (.tail _ listed))
      exact ⟨last, same.trans rest⟩
    | @reap a _ ran _ ih =>
      have part : HistoryPath (EntryStep ins) a [] (reapZeroLamportAccounts a) := .reap (.nil _)
      obtain ⟨same, there, owned⟩ := receipt_part reached part isReceipt owner fun _ _ _ _ listed => nomatch listed
      obtain ⟨locked, record⟩ := (Same.of_eq (reap_same isLock.1.1)).lock isLock
      obtain ⟨last, rest⟩ := ih (goes_on reached part) locked there owned (record ▸ never)
      exact ⟨last, same.trans rest⟩
    | @time a b _ ran slot accts _ ih =>
      have part : HistoryPath (EntryStep ins) a [] b := .time slot accts (.nil _)
      obtain ⟨same, there, owned⟩ := receipt_part reached part isReceipt owner fun _ _ _ _ listed => nomatch listed
      obtain ⟨locked, record⟩ := (Same.of_eq (time_same accts lock)).lock isLock
      obtain ⟨last, rest⟩ := ih (goes_on reached part) locked there owned (record ▸ never)
      exact ⟨last, same.trans rest⟩
  exact done
end Stake

theorem promises : Promises :=
  ⟨openIsEmpty, locksOnce, asksOnlyWhenFree, takesOnlyWhenFree, lockStaysForever, stakeStays⟩

end Companions.OpeningStake.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Companions.OpeningStake.Proofs."
