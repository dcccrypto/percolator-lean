import Percolator.Insurance.Proofs.ShareStoryPaid

/-!
# One history of both programs: the deposits as steps, and two pools with shares
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.ShareStory
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Insurance.Audit
open Percolator.InsuranceModule (PoolKind)
open Percolator.InsuranceModule.Rec (Pool Receipt)
open Percolator.Core.Audit (marketAt)
open Percolator.Core.Proofs.Story
open Percolator.Insurance.Audit.ShareValue (CoreRun CoreRuns Step Pooled PairedWith)

/-! ### What the deposit leaves -/

theorem real_deployed (kind : PoolKind) : (pay kind).CoreIsDeployed := (real kind).deployed

/-- What the payer has before and after, and the vault. -/
def purse : PoolKind → UInt64 × UInt64 × UInt64 × UInt64
  | .insurance => (5000000000, 3400000000, 3610000000, 5210000000)
  | .buffer => (3400000000, 3300000000, 5210000000, 5310000000)

theorem tokens_now (kind : PoolKind) :
    (pay kind).committed.acctOrEmpty poolTokens = (tokensOf saver (paid kind).poolHas).at_ poolTokens ∧
    (pay kind).committed.acctOrEmpty vault = (paid kind).vault.at_ vault := by
  obtain ⟨-, moved, -⟩ := DepositArrives.moneyArrives (pay kind) (pay_ok kind) (real_deployed kind)
  change Transferred _ _ _ poolTokens vault saver _ at moved
  have source : (pay kind).c.acctOrEmpty poolTokens = (tokensOf saver (purse kind).1).at_ poolTokens := by
    cases kind
    · exact holds (w := bufferMade) poolTokens_in
    · exact holds (w := insured) poolTokens_in
  have pot : (pay kind).c.acctOrEmpty vault = (tokensOf vault (purse kind).2.2.1).at_ vault := by
    cases kind
    · exact holds (w := bufferMade) vault_in
    · exact holds (w := insured) vault_in
  have plain := token_plain saver (purse kind).1 poolTokens
  rw [← source] at plain
  have left_ := moved.left
  have arrived := moved.arrived
  rw [source, show ((tokensOf saver (purse kind).1).at_ poolTokens).splAmount = _ from token_amount _ _] at left_
  rw [pot, show ((tokensOf vault (purse kind).2.2.1).at_ vault).splAmount = _ from token_amount _ _] at arrived
  have sums : (purse kind).2.1.toNat + (UInt64.ofNat (pay kind).amount).toNat = (purse kind).1.toNat ∧
      (purse kind).2.2.2.toNat = (purse kind).2.2.1.toNat + (UInt64.ofNat (pay kind).amount).toNat := by
    cases kind
    all_goals decide +kernel
  have first := token_now source (moved.sourceByOwner plain.2) (UInt64.toNat_inj.mp
    (show _ = (purse kind).2.1.toNat by omega))
  have second := token_now pot moved.destinationBytes (UInt64.toNat_inj.mp
    (show _ = (purse kind).2.2.2.toNat by omega))
  cases kind
  all_goals exact ⟨first, second⟩

theorem market_now (kind : PoolKind) :
    (pay kind).committed.acctOrEmpty market = (paid kind).market.at_ market := by
  have ok := pay_ok kind
  obtain ⟨-, -, cash, rest⟩ := DepositArrives.moneyArrives (pay kind) ok (real_deployed kind)
  have is := DepositArrives.marketStays (pay kind) ok (real_deployed kind)
  obtain ⟨owner, lamports⟩ := core_accounts (pay kind) ok (real_deployed kind)
  have old : (pay kind).mkt.old = (unpaid kind).market.at_ market := holds market_in
  rw [old] at owner lamports
  change ((pay kind).committed.acctOrEmpty market).owner = _ at owner
  change ((pay kind).committed.acctOrEmpty market).lamports = _ at lamports
  change Percolator.Core.Audit.MarketOf (pay kind).committed program dex market at is
  have record : IsRecord ((pay kind).committed.acctOrEmpty market) program Percolator.Rec.Market.size
      Percolator.Rec.Market.marker := by
    refine ⟨?_, is.1, is.2.1, is.2.2.1⟩
    rw [lamports]
    cases kind
    all_goals decide
  have before_ : (pay kind).mkt.before = Percolator.Rec.Market.readBytes (unpaid kind).market.data :=
    congrArg (fun a : ChainAcct => Percolator.Rec.Market.readBytes a.data) old
  have data : ((pay kind).committed.acctOrEmpty market).data = (paid kind).market.data := by
    change _ = Deposit.cash _ + Deposit.amount _ at cash
    rw [before_] at rest
    unfold Deposit.cash at cash
    rw [before_] at cash
    change OnlyCashChanges (pay kind).kind _ (marketAt (pay kind).committed market) at rest
    change cashIn (pay kind).kind (marketAt (pay kind).committed market) = _ at cash
    have first : (pay kind).pool.before.poolKind = kind.byte := by
      cases kind
      all_goals decide +kernel
    have kind_ : (pay kind).kind = kind := by
      unfold Deposit.kind
      rw [first]
      cases kind
      all_goals rfl
    rw [kind_] at rest cash
    have amount_ : (pay kind).amount = (amount kind).toNat := by
      cases kind
      all_goals decide +kernel
    rw [amount_] at cash
    rw [first] at cash
    refine market_is record ?_ ?_
    · cases kind
      all_goals exact ⟨by decide +kernel, by decide +kernel⟩
    · change marketAt (pay kind).committed market = _
      cases kind
      · have more : (marketAt (pay .insurance).committed market).insurance =
            (Percolator.Rec.Market.readBytes (unpaid .insurance).market.data).insurance + 1600000000 := by
          refine UInt64.toNat_inj.mp (Eq.trans cash ?_)
          decide +kernel
        exact (rest.trans (congrArg (fun n => { Percolator.Rec.Market.readBytes (unpaid .insurance).market.data with
          insurance := n }) more)).trans insured_record
      · have more : (marketAt (pay .buffer).committed market).buffer =
            (Percolator.Rec.Market.readBytes (unpaid .buffer).market.data).buffer + 100000000 := by
          refine UInt64.toNat_inj.mp (Eq.trans cash ?_)
          decide +kernel
        exact (rest.trans (congrArg (fun n => { Percolator.Rec.Market.readBytes (unpaid .buffer).market.data with
          buffer := n }) more)).trans buffered_record
  have same := shell (pay kind) market
  have was : (pay kind).c.acctOrEmpty market = (unpaid kind).market.at_ market := old
  rw [was] at same
  refine accounts_eq (show _ = market from same.1) (owner.trans ?_) (lamports.trans ?_) data
    (show _ = false from same.2)
  all_goals
    cases kind
    all_goals decide +kernel

/-- An account that is not passed as writable stays. -/
theorem unwritten {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (k : Pubkey)
    (no : ∀ m ∈ d.metas, m.isWritable = true → k ≠ m.key) : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
  unfold Attempt.committed
  split
  · next post _ =>
    rcases commitIx_accts_cases d.c d.metas d.sg post k with kept | ⟨_, _, _, writable, _⟩
    · unfold Chain.acctOrEmpty
      rw [kept]
    · obtain ⟨m, member, both⟩ := List.any_eq_true.mp writable
      rw [Bool.and_eq_true] at both
      exact absurd (eq_of_beq both.1).symm (no m member both.2)
  · rfl

/-- The accounts that a deposit changes. -/
def pays (kind : PoolKind) : List ChainAcct :=
  [(poolIn (paid kind) kind).at_ (poolKey kind), (receiptIn (paid kind) kind).at_ (receiptKey kind),
    (paid kind).market.at_ market, (tokensOf saver (paid kind).poolHas).at_ poolTokens, (paid kind).vault.at_ vault]

theorem pay_kept (kind : PoolKind) : ∀ a ∈ allAccounts (paid kind), a ∈ allAccounts (unpaid kind) ∨ a ∈ pays kind := by
  have all (w : World) (p r m v : Body) (n : UInt64) :
      (∀ a ∈ allAccounts { w with insurancePool := p, insuranceReceipt := r, market := m, vault := v, poolHas := n },
        a ∈ allAccounts w ∨ a ∈ [p.at_ insuranceKey, r.at_ insuranceShares, m.at_ market,
          (tokensOf saver n).at_ poolTokens, v.at_ vault]) ∧
      ∀ a ∈ allAccounts { w with bufferPool := p, bufferReceipt := r, market := m, vault := v, poolHas := n },
        a ∈ allAccounts w ∨ a ∈ [p.at_ bufferKey, r.at_ bufferShares, m.at_ market,
          (tokensOf saver n).at_ poolTokens, v.at_ vault] := by
    constructor
    all_goals others
  cases kind
  · exact (all bufferMade _ _ _ _ _).1
  · exact (all insured _ _ _ _ _).2

theorem pay_committed (kind : PoolKind) : (pay kind).committed = chain (paid kind) := by
  have ok := pay_ok kind
  have there : ∀ a ∈ pays kind, a ∈ allAccounts (paid kind) := by
    simp only [pays, List.forall_mem_cons]
    exact ⟨pool_in _ kind, receipt_in _ kind, market_in, poolTokens_in, vault_in,
      fun _ no => absurd no List.not_mem_nil⟩
  refine committed_changes (pay kind) rfl ok (pays kind) (fun k other => ?_) ?_ ?_ (pay_kept kind) fun a member =>
    ⟨there a member, ?_⟩
  · refine unwritten (pay kind) k fun m member writable is => ?_
    subst is
    simp only [pays, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    change m ∈ depositMetas kind at member
    simp only [depositMetas, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact other.1 rfl
    · exact other.2.1 rfl
    · cases writable
    · cases writable
    · exact other.2.2.1 rfl
    · exact other.2.2.2.1 rfl
    · cases writable
    · exact other.2.2.2.2 rfl
    · cases writable
    · cases writable
  · cases kind
    all_goals rfl
  · cases kind
    all_goals decide +kernel
  · simp only [pays, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (pool_new kind).1
    · exact (pool_new kind).2
    · exact market_now kind
    · exact (tokens_now kind).1
    · exact (tokens_now kind).2

/-! ### As a step of both programs -/

/-- The one instruction of Core in it. -/
def coreRun (kind : PoolKind) : CoreRun :=
  ⟨chain (shared kind), chain (paid kind), payMetas market saver poolTokens, [saver]⟩

theorem shared_step (kind : PoolKind) :
    EntryStep dep (chain (unpaid kind)) (.other insurer) (chain (shared kind)) := by
  cases kind
  · exact to_insuranceShared
  · exact to_bufferShared

theorem deposit_step (kind : PoolKind) : Step ins dep (chain (unpaid kind))
    (.ours (pay kind).metas (pay kind).sg (pay kind).ix (pay kind).calls) [coreRun kind] (chain (paid kind)) := by
  obtain ⟨calls, core⟩ := core_part kind
  refine .insurance (ours_step (pay kind) rfl rfl ?_ (pay_ok kind) (pay_committed kind) (real_deployed kind))
    (.other (shared_step kind) (.core core (.nil _))) fun r member k signs mine => ?_
  · change ∀ k ∈ [saver, receiptKey kind], ed25519IsOffCurve k = false
    cases kind
    all_goals decide +kernel
  · obtain rfl := List.mem_singleton.mp member
    obtain rfl := List.mem_singleton.mp signs
    exact absurd mine (show ¬ (saver = insuranceKey ∨ saver = bufferKey) by decide)

/-! ### Both programs reach every stage -/

theorem ins_owns_nothing (k : Pubkey) : ((chain cleoPaid).acctOrEmpty k).owner ≠ insurer := by
  by_cases in_ : k ∈ keys
  · obtain ⟨x, member, rfl⟩ := exists_of (w := cleoPaid) in_
    rw [holds member]
    revert x
    decide +kernel
  · rw [empty in_]
    exact show Pubkey.zero ≠ insurer by decide

/-- A way of the Insurance program. -/
def InsWay (w w' : World) : Prop := ∃ es, HistoryPath (EntryStep ins) (chain w) es (chain w')

theorem InsWay.then {a b c : World} {e : TxEntry} (rest : InsWay a b) (step : EntryStep ins (chain b) e (chain c)) :
    InsWay a c :=
  let ⟨_, path⟩ := rest
  ⟨_, path_append path (.entry step (.nil _))⟩

theorem ins_made (kind : PoolKind) : EntryStep ins (chain (before kind))
    (.ours (make kind).metas (make kind).sg (make kind).ix (make kind).calls) (chain (made kind)) :=
  (to_made kind (fun _ _ => True) trivial).step

theorem ins_insured : InsWay cleoPaid insured := by
  have start : InsWay cleoPaid receiptsBlank := ⟨_, .entry (to_receiptsBlank ins (by decide)) (.nil _)⟩
  have made_ : InsWay cleoPaid insuranceMade := start.then (ins_made .insurance)
  have both : InsWay cleoPaid bufferMade := made_.then (ins_made .buffer)
  exact both.then (ours_step (good := fun _ _ => True) (pay .insurance) rfl rfl (by decide +kernel)
    (pay_ok .insurance) (pay_committed .insurance) trivial).step

theorem ins_buffered : InsWay cleoPaid buffered :=
  ins_insured.then (ours_step (good := fun _ _ => True) (pay .buffer) rfl rfl (by decide +kernel)
    (pay_ok .buffer) (pay_committed .buffer) trivial).step

/-- The pool of this kind has shares in `w`. -/
def Shares (w : World) (kind : PoolKind) : Prop :=
  IsBody (poolIn w kind) Pool.size Pool.marker ∧ (poolIn w kind).owner = insurer ∧ (poolIn w kind).lamports ≠ 0 ∧
  (Pool.readBytes (poolIn w kind).data).percolatorProg = program ∧
  0 < (Pool.readBytes (poolIn w kind).data).totalShares.toNat

instance (w : World) (kind : PoolKind) : Decidable (Shares w kind) := by
  unfold Shares IsBody
  infer_instance

theorem pooled {w : World} (ours : InsWay cleoPaid w) (core : Reached Percolator.Core.program dep (chain w))
    (kind : PoolKind)
    (has : Shares w kind) : Pooled ins dep (chain w) (poolKey kind) := by
  obtain ⟨_, path⟩ := ours
  obtain ⟨body, owner, lamports, named, some_⟩ := has
  have at_ := holds (pool_in w kind)
  refine ⟨⟨rfl, show insurer ≠ systemProgId by decide, _, _, ins_owns_nothing, path⟩, core,
    show insurer ≠ program by decide, ?_, ?_, onlyItSigns kind, ?_⟩
  · unfold IsRecord
    change (chain w).acctOrEmpty (poolKey kind) = _ at at_
    rw [at_]
    exact ⟨lamports, owner, body.1, body.2⟩
  · change (Pool.readBytes ((chain w).acctOrEmpty (poolKey kind)).data).percolatorProg = program
    rw [show (chain w).acctOrEmpty (poolKey kind) = _ from at_]
    exact named
  · change 0 < (Pool.readBytes ((chain w).acctOrEmpty (poolKey kind)).data).totalShares.toNat
    rw [show (chain w).acctOrEmpty (poolKey kind) = _ from at_]
    exact some_

/-- **An insurance pool with shares, and then a step of the Insurance program that calls Core.** -/
theorem pooled_insured : Pooled ins dep (chain insured) insuranceKey :=
  pooled ins_insured (reached (way_withMarket.trans way_insured)) .insurance (by decide +kernel)

/-- Both pools have shares. -/
theorem pooled_buffered (kind : PoolKind) : Pooled ins dep (chain buffered) (poolKey kind) :=
  pooled ins_buffered (reached (way_withMarket.trans way_buffered)) kind (by
    cases kind
    all_goals decide +kernel)

end Percolator.Insurance.Proofs.ShareStory

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.ShareStory."
