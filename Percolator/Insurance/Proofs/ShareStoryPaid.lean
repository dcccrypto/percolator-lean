import Percolator.Insurance.Audit.ShareValue
import Percolator.Insurance.Proofs.DepositRealCore
import Percolator.Insurance.Proofs.ShareStoryPools

/-!
# One history of both programs: a deposit into each pool

`saver` pays 1600 into the insurance pool and 100 into the buffer pool. Core is the real one: it moves the money.
What it left is known from the history of Core, so nothing is run twice.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.ShareStory
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Insurance.Audit
open Percolator.InsuranceModule (PoolKind)
open Percolator.InsuranceModule.Rec (Pool Receipt)
open Percolator.Core.Proofs.Story
open Percolator.Insurance.Audit.ShareValue (CoreRun CoreRuns Step)

/-! ### Before the deposit, when Core is called, and after it -/

def unpaid : PoolKind → World
  | .insurance => bufferMade
  | .buffer => insured
def shared : PoolKind → World
  | .insurance => insuranceShared
  | .buffer => bufferShared
def paid : PoolKind → World
  | .insurance => insured
  | .buffer => buffered
def receiptKey : PoolKind → Pubkey
  | .insurance => insuranceShares
  | .buffer => bufferShares
def receiptIn (w : World) : PoolKind → Body
  | .insurance => w.insuranceReceipt
  | .buffer => w.bufferReceipt
def amount : PoolKind → UInt64
  | .insurance => 1600000000
  | .buffer => 100000000

theorem receipt_in (w : World) (kind : PoolKind) : (receiptIn w kind).at_ (receiptKey kind) ∈ allAccounts w := by
  cases kind
  · change w.insuranceReceipt.at_ insuranceShares ∈ _
    stands
  · change w.bufferReceipt.at_ bufferShares ∈ _
    stands

theorem small_unpaid (kind : PoolKind) : Small (unpaid kind) := by
  cases kind
  all_goals exact small_of (by decide +kernel)

/-! ### Core's part -/

def asked : List (Pubkey × Bool × Bool) :=
  [(dex, true, false), (market, true, false), (saver, false, true), (poolTokens, true, false), (mint, false, false),
    (vault, true, false), (splTokenProgId, false, false)]
def request (kind : PoolKind) : List UInt8 := (DepositArrives.goalOf kind).op :: u64ToLeBytes (amount kind)

/-- The instruction of Core, as the history of Core has it. -/
theorem core_part (kind : PoolKind) : Leads (shared kind) (payMetas market saver poolTokens) [saver]
    (amountData (DepositArrives.goalOf kind).op (amount kind)) (paid kind) := by
  cases kind
  · exact to_insured
  · exact to_buffered

theorem core_ran (kind : PoolKind) :
    CalleeRan program Percolator.Core.program (request kind) asked (chain (shared kind)) (chain (paid kind)) := by
  obtain ⟨calls, step⟩ := core_part kind
  generalize same : chain (paid kind) = c' at step
  cases step with
  | ours policy signed bounds unlinked ok recorded =>
    refine ⟨_, _, _, _, _, _, policy, unlinked, ?_, fun k => ?_, bounds, ok, rfl⟩
    · cases kind
      all_goals decide +kernel
    · simp [asked]

noncomputable def real (kind : PoolKind) : Percolator.Core.Proofs.RealCall where
  program := program
  entry := Percolator.Core.program
  data := request kind
  accounts := asked
  start := chain (shared kind)
  left := chain (paid kind)
  ran := core_ran kind
  kept := by
    cases kind
    all_goals decide +kernel
  small := by
    cases kind
    all_goals decide +kernel

/-! ### The deposit -/

def depositMetas (kind : PoolKind) : List TxAccMeta :=
  [⟨poolKey kind, true⟩, ⟨receiptKey kind, true⟩, ⟨saver, false⟩, ⟨dex, true⟩, ⟨market, true⟩, ⟨poolTokens, true⟩,
    ⟨mint, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩, ⟨program, false⟩]
def depositData (kind : PoolKind) : ByteArray := ⟨⟨1 :: (u64ToLeBytes (amount kind) ++ u64ToLeBytes 1)⟩⟩

noncomputable def pay (kind : PoolKind) : Audit.Deposit where
  c := chain (unpaid kind)
  pid := insurer
  sg := [saver, receiptKey kind]
  ix := depositData kind
  metas := depositMetas kind
  cpi := (real kind).cpi
  linked := [pubkeyToBytes program]
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by
    cases kind
    all_goals decide +kernel) fun m _ => Nat.le_trans (size_le (small_unpaid kind) m.key) (by decide)
  opcode := by
    cases kind
    all_goals decide +kernel
  policy := by
    refine (real kind).policy (show program ≠ splTokenProgId by decide) (show program ≠ systemProgId by decide) ?_
    change ∀ a ∈ asked, a.2.1 = true → ((chain (shared kind)).acctOrEmpty a.1).owner ≠ insurer
    cases kind
    all_goals decide +kernel
  unlinked := by
    unfold PinnedUnlinked
    decide +kernel

theorem pay_once (kind : PoolKind) : ((depositMetas kind).map TxAccMeta.key).Nodup := by
  cases kind
  all_goals decide +kernel

theorem pay_allowed (kind : PoolKind) : (pay kind).Allowed := by
  have fresh : (pay kind).FirstUse := by
    unfold Deposit.FirstUse
    cases kind
    all_goals exact ⟨by decide +kernel, .tail _ (.head _), by decide +kernel⟩
  have once : (pay kind).Distinct := pay_once kind
  unfold Deposit.Allowed Deposit.WellFormed Deposit.MarketTakesMoney IsMarketOf IsRecord
  revert fresh once
  cases kind
  all_goals
    intro fresh once
    exact ⟨⟨rfl, by decide +kernel, once, .head _, by decide +kernel, .inl fresh, by decide +kernel,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem turn_shared (kind : PoolKind) : Turns (unpaid kind) (shared kind)
    [((poolIn (unpaid kind) kind).at_ (poolKey kind), (poolIn (shared kind) kind).at_ (poolKey kind)),
      ((receiptIn (unpaid kind) kind).at_ (receiptKey kind),
        (receiptIn (shared kind) kind).at_ (receiptKey kind))] := by
  cases kind
  · exact turn_insurance_shares bufferMade _ _
  · exact turn_buffer_shares insured _ _

/-- Only the pool and the receipt differ when Core is called. -/
theorem same_shared (kind : PoolKind) (k : Pubkey) (pool : k ≠ poolKey kind) (receipt : k ≠ receiptKey kind) :
    (chain (unpaid kind)).acctOrEmpty k = (chain (shared kind)).acctOrEmpty k := by
  by_cases in_ : k ∈ keys
  · obtain ⟨a, member, rfl⟩ := exists_of (w := shared kind) in_
    have before_ : a ∈ allAccounts (unpaid kind) := by
      have turned := (turn_shared kind).1 a member
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at turned
      rcases turned with same | is | is
      · exact same
      · exact absurd (congrArg (·.key) is) pool
      · exact absurd (congrArg (·.key) is) receipt
    rw [holds member, holds before_]
  · rw [empty in_, empty in_]

theorem pay_accepted (kind : PoolKind) : (pay kind).CoreAccepts := by
  have request_ : (pay kind).request = request kind := by
    cases kind
    all_goals decide +kernel
  refine ⟨?_, fun c₁ others _ => ?_⟩
  · change ∀ a ∈ [(chain (unpaid kind)).acctOrEmpty dex, (chain (unpaid kind)).acctOrEmpty market,
      (chain (unpaid kind)).acctOrEmpty poolTokens, (chain (unpaid kind)).acctOrEmpty vault], a.executable = false
    cases kind
    all_goals decide +kernel
  · rw [request_]
    refine (real kind).accepts fun a member => ?_
    have away : ∀ a ∈ asked, a.1 ≠ poolKey kind ∧ a.1 ≠ receiptKey kind := by
      cases kind
      all_goals decide +kernel
    have away := away a member
    exact (others a.1 away.1 away.2).trans (same_shared kind a.1 away.1 away.2)

theorem pay_ok (kind : PoolKind) : (pay kind).ok := DepositPromises.works_if _ (pay_allowed kind) (pay_accepted kind)

/-! ### What it leaves -/

/-- The pool and the receipt get their new data in the deposit itself. -/
theorem pool_new (kind : PoolKind) :
    (pay kind).committed.acctOrEmpty (poolKey kind) = (poolIn (paid kind) kind).at_ (poolKey kind) ∧
    (pay kind).committed.acctOrEmpty (receiptKey kind) = (receiptIn (paid kind) kind).at_ (receiptKey kind) := by
  have ok := pay_ok kind
  obtain ⟨pool, receipt⟩ := DepositPromises.records (pay kind) ok
  obtain ⟨-, -, -, isPool⟩ := DepositPromises.pool_has_more (pay kind) ok
  obtain ⟨-, -, -, isReceipt⟩ := DepositPromises.receipt_has_more (pay kind) ok
  have first : (pay kind).pool.new = (pay kind).pool.committed := (pay kind).after_survivor ok isPool.1
  have second : (pay kind).receipt.new = (pay kind).receipt.committed := (pay kind).after_survivor ok isReceipt.1
  refine ⟨first.symm.trans (pool.trans ?_), second.symm.trans (receipt.trans ?_)⟩
  all_goals
    unfold DepositPromises.withWords
    cases kind
    all_goals exact accounts_eq rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The dex stays, and of the market only the data changes. -/
theorem core_accounts (d : Audit.Deposit) (ok : d.ok) (deployed : d.CoreIsDeployed)
    (dexSmall : d.dex.old.data.size ≤ 1024) :
    d.committed.acctOrEmpty d.dex.key = d.dex.old ∧
    (d.committed.acctOrEmpty d.mkt.key).owner = d.mkt.old.owner ∧
    (d.committed.acctOrEmpty d.mkt.key).lamports = d.mkt.old.lamports := by
  obtain ⟨c₀, after, run, holds⟩ := DepositArrives.coreRan d ok deployed
  have request : d.request = (DepositArrives.goalOf d.kind).op :: u64ToLeBytes (byteArrayReadU64 d.ix 1) := by
    unfold Audit.Deposit.request Audit.Deposit.kind
    split
    all_goals rfl
  rw [request] at run
  obtain ⟨-, -, -, only, size, sized, -, -, -, still⟩ := DepositArrives.coreTakes d.kind run
  obtain ⟨dexWas, dexNow⟩ := holds d.dex.key (.head _)
  obtain ⟨marketWas, marketNow⟩ := holds d.mkt.key (.tail _ (.head _))
  have now := dexNow (congrArg (·.data.size) still) (by
    rw [← dexWas.2.2]
    exact dexSmall)
  have now' := marketNow size (by
    rw [sized]
    decide)
  have same := shell d d.dex.key
  rw [still] at now
  rw [only] at now'
  exact ⟨accounts_eq same.1 (now.1.trans dexWas.1.symm) (now.2.1.trans dexWas.2.1.symm) (now.2.2.trans dexWas.2.2.symm)
    same.2, now'.1.trans marketWas.1.symm, now'.2.1.trans marketWas.2.1.symm⟩

end Percolator.Insurance.Proofs.ShareStory

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.ShareStory."
