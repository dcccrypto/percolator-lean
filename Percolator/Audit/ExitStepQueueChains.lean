import Percolator.Audit.ExitStepChain
import Percolator.Audit.ExitStepReadback

/-!
# Percolator.Audit.ExitStepQueueChains

Cancel, then re-request (`percolator-lean#345`, `#351`), from the `ExitStepIff` instances:
Insurance Op 5 then Op 4, and Vault Op 6 then Op 5. The re-request starts from any later state `c'` that
keeps the records the cancel wrote, under any signer list containing the owner, so slot and NAV may move in
between. Its new exit cap is priced in `c'`. It is at least the old one when NAV has not fallen, and
strictly larger when NAV rose by enough.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.VerifiedHandler (prefixIndex)

/-- `c'` holds the data and owner of account `k` that `c` holds. -/
def Keeps (k : Pubkey) (c c' : Chain) : Prop :=
  (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner

/-- Every signer may sign for the program. -/
abbrev Signers (isOffCurve : IsOffCurvePda) (allowed : Pubkey → Prop) (sg : List Pubkey) : Prop :=
  ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k

/-- From every state `c'`, signer list and instruction that are `Ready`, the single transaction
    `.tx metas sg ix` steps `c'` to a state satisfying `Q c' ix`. -/
def ThenFrom (step : Chain → LivenessEvent → Chain → Prop) (Sign : List Pubkey → Prop) (metas : List TxAccMeta)
    (Ready : Chain → List Pubkey → ByteArray → Prop) (Q : Chain → ByteArray → Chain → Prop) : Prop :=
  ∀ c' sg ix, Sign sg → Ready c' sg ix → ∃ c₂, step c' (.tx metas sg ix) c₂ ∧ Q c' ix c₂

/-- The transaction `.tx metas sg ix` steps `c` to a state `c₁` satisfying `F`, from which `ThenFrom` holds
    for the account list `metas'`. -/
def CancelThen (step : Chain → LivenessEvent → Chain → Prop) (Sign : List Pubkey → Prop) (c : Chain)
    (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (F : Chain → Prop) (metas' : List TxAccMeta)
    (Ready : Chain → Chain → List Pubkey → ByteArray → Prop) (Q : Chain → ByteArray → Chain → Prop) : Prop :=
  ∃ c₁, step c (.tx metas sg ix) c₁ ∧ F c₁ ∧ ThenFrom step Sign metas' (Ready c₁) Q

/-- Weaken the second transaction's postcondition, using what the first one wrote. -/
theorem CancelThen.of {step : Chain → LivenessEvent → Chain → Prop} {Sign : List Pubkey → Prop} {c : Chain}
    {metas metas' : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {F : Chain → Prop}
    {Ready : Chain → Chain → List Pubkey → ByteArray → Prop} {Q Q' : Chain → ByteArray → Chain → Prop}
    (h : CancelThen step Sign c metas sg ix F metas' Ready Q)
    (f : ∀ c₁, F c₁ → ∀ c' sg' ix', Ready c₁ c' sg' ix' → ∀ c₂, Q c' ix' c₂ → Q' c' ix' c₂) :
    CancelThen step Sign c metas sg ix F metas' Ready Q' :=
  let ⟨c₁, first, post, next⟩ := h
  ⟨c₁, first, post, fun c' sg' ix' hs r =>
    let ⟨c₂, second, q⟩ := next c' sg' ix' hs r
    ⟨c₂, second, f c₁ post c' sg' ix' r c₂ q⟩⟩

/-- A new cap is no smaller than the old one, and larger once NAV rose by a whole unit of payout. -/
abbrev CapGrows (shares total nav1 nav2 old new : Nat) : Prop :=
  old ≤ new ∧ (shares * nav1 + total ≤ shares * nav2 → old < new)

/-- Floor-payout monotonicity under NAV growth, and strict growth once NAV rose by a whole unit of payout. -/
theorem requeue_cap_growth {shares total nav1 nav2 : Nat} (hle : nav1 ≤ nav2) :
    shares * nav1 / total ≤ shares * nav2 / total ∧
    (shares * nav1 / total < shares * nav2 / total ↔ shares * nav1 / total ≠ shares * nav2 / total) ∧
    (0 < total → shares * nav1 + total ≤ shares * nav2 → shares * nav1 / total < shares * nav2 / total) := by
  have mono := Nat.div_le_div_right (c := total) (Nat.mul_le_mul_left shares hle)
  refine ⟨mono, ⟨Nat.ne_of_lt, Nat.lt_of_le_of_ne mono⟩, fun ht hstep => ?_⟩
  have h1 : shares * nav1 / total + 1 = (shares * nav1 + total) / total := (Nat.add_div_right _ ht).symm
  have h2 := Nat.div_le_div_right (c := total) hstep
  omega

/-! ### 1. Insurance: Op 5 then Op 4 -/

section Insurance
open Percolator.InsuranceModule Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit (ixReq)

/-- What Insurance Op 5 needs at `c`. -/
structure InsCancelReady (pid receipt owner : Pubkey) (flags : QueueShape) (sg : List Pubkey) (ix : ByteArray)
    (c : Chain) : Prop where
  setup : PrefixWithDup 2 (fun _ => .distinct) c (cancelMetas receipt owner flags) sg ix pid
  funded : Funded c (cancelMetas receipt owner flags)
  auth : owner ∈ sg
  writable : flags.receipt = true
  tag : byteArrayRead ix 0 = 5
  nonempty : 0 < ix.size
  recOwn : (c.acctOrEmpty receipt).owner = pid
  recSize : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat
  recMagic : (recOf c receipt).magic = MAGIC_INS_RECPT
  mine : (recOf c receipt).owner = owner

/-- What Insurance Op 4 needs at `c`, a state keeping the receipt of `c₁`. -/
structure InsRequeueReady (pid pool receipt owner mkt : Pubkey) (q : QueueShape) (c₁ c : Chain)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  keeps : Keeps receipt c₁ c
  setup : PrefixWithDup 4 (fun _ => .distinct) c (requestMetas pool receipt owner mkt q) sg ix pid
  funded : Funded c (requestMetas pool receipt owner mkt q)
  auth : owner ∈ sg
  writable : q.receipt = true
  request : RequestReady c pid pool receipt owner mkt ix

variable {c c₁ : Chain} {pid receipt owner pool mkt : Pubkey} {sg sg' : List Pubkey} {ix ix' : ByteArray}
  {q flags : QueueShape} {isOffCurve : IsOffCurvePda} {isProgPda allowed : Pubkey → Prop}

/-- The receipt on any chain holding Op 4's commit of an idle receipt. -/
theorem insRequeue_readback {c₂ : Chain} (N : InsRequeueReady pid pool receipt owner mkt q c₁ c sg ix)
    (idle : (recOf c receipt).pending = 0)
    (post : c₂.accts = ((insReqAction (Query.inputs c (requestMetas pool receipt owner mkt q) sg ix pid
      (prefixIndex 4 N.setup.lenLe)) c).model (reIdx insReqPos (Query.inputs c
      (requestMetas pool receipt owner mkt q) sg ix pid (prefixIndex 4 N.setup.lenLe))) c.slot).commit
      ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c) :
    recOf c₂ receipt = requested c pool mkt ix (recOf c receipt) := by
  have w : metaIsWritable (requestMetas pool receipt owner mkt q) receipt = true := by
    simp [requestMetas, metaIsWritable, N.writable]
  have hIn := insReq_input c pid ⟨pool, q.pool⟩ ⟨receipt, q.receipt⟩ ⟨owner, q.owner⟩ ⟨mkt, q.market⟩
    q.extra sg ix N.setup.lenLe
  have hE := price (q := q) (sg := sg) N.setup.toStrict N.request N.auth idle w
  have model : (requestContract c pid pool receipt owner mkt sg ix q) =
      Contract.words receipt (requestFields (requested c pool mkt ix (recOf c receipt))) := by
    simp only [requestContract, Query.Update.model, hE, Query.Update.contract]
    rfl
  have h₂ : c₂.accts = (Contract.words receipt (requestFields (requested c pool mkt ix
      (recOf c receipt)))).commit ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c :=
    post.trans (model ▸ congrArg (fun y => ((requestAction (poolOf c pool).kind).model y c.slot).commit
      ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c) hIn)
  have en₂ := model ▸ (request_enabled (q := q) N.setup.toStrict N.request).mpr ⟨w, N.auth, idle⟩
  have view := commit_view h₂ N.funded en₂ (fun k => words_lamports _ _ _ _) receipt
  have rec₂ := insReq_rec c.acctOrEmpty receipt (ixReq ix) c.slot (c.slot + (poolOf c pool).delay)
    (requested c pool mkt ix (recOf c receipt)).exitCap (Nat.le_of_eq N.request.recSize.symm)
  refine (congrArg (fun a : ChainAcct => InsReceipt.readBytes a.data) view).trans (rec₂.trans ?_)
  change requested c pool mkt ix (recOf c receipt) = _
  rfl

/-- From any `nav1` the old cap was priced at, up to the NAV in `c'`, the cap of `c₂` grows. -/
def InsCapGrows (c c' c₂ : Chain) (receipt pool mkt : Pubkey) (ix : ByteArray) : Prop :=
  ∀ nav1, nav1 ≤ (requestCash c' pool mkt).toNat →
    (recOf c receipt).exitCap.toNat = (ixReq ix).toNat * nav1 / (poolOf c' pool).totalShares.toNat →
    CapGrows (ixReq ix).toNat (poolOf c' pool).totalShares.toNat nav1 (requestCash c' pool mkt).toNat
      (recOf c receipt).exitCap.toNat (recOf c₂ receipt).exitCap.toNat

theorem insCapGrows {c' c₂ : Chain} (R : RequestReady c' pid pool receipt owner mkt ix)
    (new : recOf c₂ receipt = requested c' pool mkt ix (recOf c' receipt)) :
    InsCapGrows c c' c₂ receipt pool mkt ix := fun nav1 hNav hOld => by
  have cap : (recOf c₂ receipt).exitCap.toNat =
      (ixReq ix).toNat * (requestCash c' pool mkt).toNat / (poolOf c' pool).totalShares.toNat := by
    rw [new]
    exact UInt64.toNat_ofNat_of_lt' R.capFit
  have g := requeue_cap_growth (shares := (ixReq ix).toNat) (total := (poolOf c' pool).totalShares.toNat) hNav
  rw [hOld, cap]
  exact ⟨g.1, g.2.2 (UInt64.lt_iff_toNat_lt.mp R.total)⟩

/-- **Insurance Op 4 from an idle receipt**: it queues the new shares at the cap priced now. -/
theorem insRequeue_stage (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (N : InsRequeueReady pid pool receipt owner mkt q c₁ c sg ix) (idle : (recOf c receipt).pending = 0) :
    ∃ c₂, exitChainStep pid insDispatch isOffCurve isProgPda allowed c
        (.tx (requestMetas pool receipt owner mkt q) sg ix) c₂ ∧
      recOf c₂ receipt = requested c pool mkt ix (recOf c receipt) := by
  have w : metaIsWritable (requestMetas pool receipt owner mkt q) receipt = true := by
    simp [requestMetas, metaIsWritable, N.writable]
  have hIn := insReq_input c pid ⟨pool, q.pool⟩ ⟨receipt, q.receipt⟩ ⟨owner, q.owner⟩ ⟨mkt, q.market⟩
    q.extra sg ix N.setup.lenLe
  have hE := price (q := q) (sg := sg) N.setup.toStrict N.request N.auth idle w
  have en : InsRequestEnabled (Query.inputs c (requestMetas pool receipt owner mkt q) sg ix pid
      (prefixIndex 4 N.setup.lenLe)) c :=
    ⟨_, (congrArg (fun y => (requestAction (poolOf c pool).kind).eval y c.slot) hIn).trans hE⟩
  have tag : 0 < ix.size ∧ byteArrayRead ix 0 = 4 := ⟨Nat.lt_of_lt_of_le (by decide) N.request.len, N.request.tag⟩
  obtain ⟨c₂, step, post⟩ := exitStep_once (isProgPda := isProgPda) insRequest_exitStep hSign N.setup tag trivial en
  exact ⟨c₂, step, insRequeue_readback N idle post.1⟩

/-- **Insurance cancel, then re-request from any later state** that keeps the receipt the cancel wrote. -/
theorem insCancelRequeue_compose (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (C : InsCancelReady pid receipt owner flags sg ix c) :
    CancelThen (exitChainStep pid insDispatch isOffCurve isProgPda allowed) (Signers isOffCurve allowed) c
      (cancelMetas receipt owner flags) sg ix
      (fun c₁ => recOf c₁ receipt = { recOf c receipt with
          pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot })
      (requestMetas pool receipt owner mkt q) (InsRequeueReady pid pool receipt owner mkt q)
      (fun c' ix' c₂ => recOf c₂ receipt = requested c' pool mkt ix' (recOf c' receipt)) := by
  have w : metaIsWritable (cancelMetas receipt owner flags) receipt = true := by
    simp [cancelMetas, metaIsWritable, C.writable]
  have en : InsCancelEnabled (Query.inputs c (cancelMetas receipt owner flags) sg ix pid
      (prefixIndex 2 C.setup.lenLe)) c := ⟨w, decide_eq_true C.auth, C.recOwn, C.recSize, C.recMagic, C.mine⟩
  have enK := (cancel_enabled (pid := pid) (receipt := receipt) (owner := owner) (c := c) (sg := sg)
    (q := flags)).mpr ⟨w, C.auth, C.recOwn, C.recSize, C.recMagic, C.mine⟩
  obtain ⟨c₁, step, post⟩ := exitStep_once (isProgPda := isProgPda) insCancel_exitStep hSign C.setup
    ⟨C.nonempty, C.tag⟩ trivial en
  have view := commit_view (K := cancelContract c receipt owner) post.1 C.funded enK
    (fun k => words_lamports _ _ _ _) receipt
  have rec₁ : recOf c₁ receipt = { recOf c receipt with
      pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } :=
    (congrArg (fun a : ChainAcct => InsReceipt.readBytes a.data) view).trans (insCancel_rec c receipt owner C.recSize)
  refine ⟨c₁, step, rec₁, fun c' sg' ix' hSign' N => insRequeue_stage hSign' N ?_⟩
  have kept : recOf c' receipt = recOf c₁ receipt := congrArg InsReceipt.readBytes N.keeps.1
  rw [kept, rec₁]

/-- **Insurance cap growth**: `nav1` is the NAV the old cap was priced at, `c'` prices the new one. -/
theorem ins_cancel_requeue_cap_growth (hSign : Signers isOffCurve allowed sg)
    (C : InsCancelReady pid receipt owner flags sg ix c) :
    CancelThen (exitChainStep pid insDispatch isOffCurve isProgPda allowed) (Signers isOffCurve allowed) c
      (cancelMetas receipt owner flags) sg ix
      (fun c₁ => recOf c₁ receipt = { recOf c receipt with
          pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot })
      (requestMetas pool receipt owner mkt q) (InsRequeueReady pid pool receipt owner mkt q)
      (fun c' ix' c₂ => InsCapGrows c c' c₂ receipt pool mkt ix') :=
  CancelThen.of (insCancelRequeue_compose hSign C) fun _ _ c' _ ix' N c₂ new =>
    insCapGrows N.request (new : recOf c₂ receipt = requested c' pool mkt ix' (recOf c' receipt))

end Insurance

/-! ### 2. Vault: Op 6 then Op 5 -/
section Vault
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify Percolator.Vault.Proofs
open Percolator.Core.Kernels

variable {c : Chain} {pid vault receipt owner pfl perc : Pubkey} {sg : List Pubkey} {tail : List TxAccMeta}
  {ix : ByteArray}

/-- Op 6's query on a bound receipt. -/
theorem pvCancel_eval (R : Bound pid vault receipt owner c) (ne : vault ≠ receipt) (packet : 0 < ix.size)
    (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending) (auth : owner ∈ sg)
    (h3 : 3 ≤ (exitMetas vault receipt owner false tail).length) :
    cancelAction.eval (reIdx pvCanPos (Query.inputs c (exitMetas vault receipt owner false tail) sg ix pid
      (prefixIndex 3 h3))) c.slot =
      .ok ([(296, (vaultOf c vault).totalPending - (recOf c receipt).pending)],
        [(136, (cancelled (recOf c receipt) c.slot).cum), (144, c.slot), (88, 0), (112, 0), (96, 0), (120, 0),
          (104, c.slot)]) := by
  refine (Query.Update2.eval_ok ..).mpr ⟨packet,
    ⟨(recOf c receipt).pending, (vaultOf c vault).totalPending, (recOf c receipt).shares,
      (recOf c receipt).lastAccrual, (recOf c receipt).cum⟩, ?_,
    ⟨(vaultOf c vault).totalPending - (recOf c receipt).pending, (cancelled (recOf c receipt) c.slot).cum⟩,
    ?_, rfl, rfl⟩
  · svm_query_ok [cancelAction, cancelQuery]
    exact ⟨by simp [Query.inputs, reIdx, pvCanPos, prefixIndex, exitMetas, ne],
      by simp [Query.inputs, reIdx, pvCanPos, prefixIndex, exitMetas, metaIsWritable],
      by simp [Query.inputs, reIdx, pvCanPos, prefixIndex, exitMetas, metaIsWritable],
      decide_eq_true auth,
      ⟨decide_eq_true R.vOwner, congrArg UInt64.ofNat R.vSize, R.vMagic⟩,
      decide_eq_true R.rOwner, congrArg UInt64.ofNat R.rSize, R.rMagic,
      decide_eq_true R.rVault, decide_eq_true R.rMine, rfl⟩
  · simp only [cancelAction, cancelCompute, Query.Scalar.bind, Query.Scalar.sub,
      Pure.pure, Query.Scalar.pure, Bind.bind, Except.bind, pend, ↓reduceIte]
    rfl

/-- Op 5's query on a bound receipt and pinned portfolio with a fresh request. -/
theorem pvRequest_eval {mkts : List TxAccMeta} (R : Bound pid vault receipt owner c)
    (N : Pinned vault pfl perc c) (ne : vault ≠ receipt) (len : 9 ≤ ix.size) (pos : 0 < ixReq ix)
    (le : ixReq ix ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix) (idle : (recOf c receipt).pending = 0)
    (auth : owner ∈ sg)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64)
    (h5 : 5 ≤ (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)).length) :
    requestAction.eval (reIdx pvReqPos (Query.inputs c
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) sg ix pid
      (prefixIndex 5 h5))) c.slot =
      .ok ([(296, (vaultOf c vault).totalPending + ixReq ix)],
        [(136, (requested c vault pfl ix (recOf c receipt)).cum), (144, c.slot), (88, ixReq ix), (112, c.slot),
          (96, c.slot + (vaultOf c vault).delay), (120, (requested c vault pfl ix (recOf c receipt)).exitCap)]) := by
  let res := requested c vault pfl ix (recOf c receipt)
  have hEqCap : (if equity (pflOf c pfl) == 0 then
      (Pure.pure (f := Query.Scalar) 0) else
      Query.Scalar.mulDiv (ixReq ix) (equity (pflOf c pfl)) (vaultOf c vault).totalShares).eval =
      .ok res.exitCap := by
    by_cases hz : equity (pflOf c pfl) = 0
    · simp [hz, res, requested, floorMulDiv]
      rfl
    · have hne : (vaultOf c vault).totalShares ≠ 0 := fun h =>
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp pos)
          (h ▸ UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)))
      have hq : (ixReq ix).toNat * (equity (pflOf c pfl)).toNat /
          (vaultOf c vault).totalShares.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _
          (UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)))) (UInt64.toNat_lt _)
      simp only [beq_iff_eq, hz, ↓reduceIte, Query.Scalar.mulDiv, hne, hq, ne_eq, not_false_eq_true,
        and_self, res, requested, floorMulDiv]
  refine (Query.Update2.eval_ok ..).mpr ⟨len,
    ⟨ixReq ix, (recOf c receipt).shares, (vaultOf c vault).totalShares, (vaultOf c vault).delay,
      (vaultOf c vault).totalPending, (recOf c receipt).lastAccrual, (recOf c receipt).cum,
      (pflOf c pfl).capital, (pflOf c pfl).totalLockedMm⟩, ?_,
    ⟨c.slot + (vaultOf c vault).delay, res.exitCap, (vaultOf c vault).totalPending + ixReq ix, res.cum⟩, ?_,
    rfl, rfl⟩
  · svm_query_ok [requestAction, requestQuery]
    refine ⟨by simp [Query.inputs, reIdx, pvReqPos, prefixIndex, exitMetas, ne],
      by simp [Query.inputs, reIdx, pvReqPos, prefixIndex, exitMetas, metaIsWritable],
      by simp [Query.inputs, reIdx, pvReqPos, prefixIndex, exitMetas, metaIsWritable],
      decide_eq_true auth,
      ⟨decide_eq_true R.vOwner, congrArg UInt64.ofNat R.vSize, R.vMagic⟩,
      decide_eq_true N.percKey.symm, decide_eq_true R.rOwner, congrArg UInt64.ofNat R.rSize, R.rMagic,
      decide_eq_true R.rVault, decide_eq_true R.rMine, ?_, idle,
      decide_eq_true N.pflKey.symm, decide_eq_true N.owner, congrArg UInt64.ofNat N.size, N.magic, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨pos, le⟩, tot⟩, dead⟩
  · simp only [requestAction, requestCompute, requestComputeSpec, Query.Scalar.eval_ok_bind,
      Query.Scalar.eval_ok_ite, Query.Scalar.eval_ok_pure, Query.Scalar.add, due, N.fits, fitPend,
      ↓reduceIte, Except.ok.injEq]
    refine ⟨c.slot + (vaultOf c vault).delay, rfl, equity (pflOf c pfl), rfl, res.exitCap, ?_,
      (vaultOf c vault).totalPending + ixReq ix, rfl, ?_⟩
    · by_cases hz : equity (pflOf c pfl) = 0
      · exact Or.inl ⟨beq_iff_eq.mpr hz, by simp [hz, res, requested, floorMulDiv]⟩
      · exact Or.inr ⟨beq_eq_false_iff_ne.mpr hz, by simpa [hz] using hEqCap⟩
    · have hAct : (if (recOf c receipt).shares ≥ (recOf c receipt).pending then
          (recOf c receipt).shares - (recOf c receipt).pending else 0) = (recOf c receipt).shares := by
        simp [idle]
      simp only [res, requested, accrued, hAct]

/-- What Vault Op 6 needs at `c`. -/
structure PvCancelReady (pid vault receipt owner : Pubkey) (sg : List Pubkey) (ix : ByteArray) (c : Chain) :
    Prop where
  setup : PrefixWithDup 3 (fun _ => .distinct) c (exitMetas vault receipt owner false []) sg ix pid
  bound : Bound pid vault receipt owner c
  funded : Funded c (exitMetas vault receipt owner false [])
  auth : owner ∈ sg
  tag : byteArrayRead ix 0 = 6
  nonempty : 0 < ix.size
  pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending

/-- What Vault Op 5 needs at `c`, a state keeping the receipt and vault of `c₁`. -/
structure PvRequeueReady (pid vault receipt owner pfl perc : Pubkey) (mkts : List TxAccMeta) (c₁ c : Chain)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  keptReceipt : Keeps receipt c₁ c
  keptVault : Keeps vault c₁ c
  setup : PrefixWithDup 5 (fun _ => .distinct) c
    (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) sg ix pid
  funded : Funded c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
  auth : owner ∈ sg
  pinned : Pinned vault pfl perc c
  legs : ∃ pnl, PvLegs c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
    pfl perc pnl ∧ (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64
  tag : byteArrayRead ix 0 = 5
  len : 9 ≤ ix.size
  pos : 0 < ixReq ix
  le : ixReq ix ≤ (recOf c receipt).shares
  total : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares
  dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix
  due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64
  fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64

variable {c₁ : Chain} {mkts : List TxAccMeta} {sg' : List Pubkey} {ix' : ByteArray} {isOffCurve : IsOffCurvePda}
  {isProgPda allowed : Pubkey → Prop}

/-- **Vault Op 5 from an idle receipt**: it records the request and adds it to `totalPendingShares`. -/
theorem pvRequeue_stage (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (N : PvRequeueReady pid vault receipt owner pfl perc mkts c₁ c sg ix) (R : Bound pid vault receipt owner c)
    (idle : (recOf c receipt).pending = 0) :
    ∃ c₂, exitChainStep pid pvDispatch isOffCurve isProgPda allowed c
        (.tx (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) sg ix) c₂ ∧
      recOf c₂ receipt = requested c vault pfl ix (recOf c receipt) ∧
      vaultOf c₂ vault = { vaultOf c vault with totalPending := (vaultOf c vault).totalPending + ixReq ix } := by
  have ne : vault ≠ receipt := N.setup.valid ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hE := pvRequest_eval (mkts := mkts) (ix := ix) R N.pinned ne N.len N.pos N.le N.total N.dead idle N.auth
    N.due N.fitPend N.setup.lenLe
  obtain ⟨pnl, legs, fit⟩ := N.legs
  obtain ⟨c₂, step, post⟩ := exitStep_once (isProgPda := isProgPda) pvRequest_exitStep hSign N.setup
    ⟨Nat.lt_of_lt_of_le (by decide) N.len, N.tag⟩ trivial ⟨⟨_, hE⟩, pnl, legs, fit⟩
  let K : Contract := .seq (.words vault [(296, (vaultOf c vault).totalPending + ixReq ix)])
    (.words receipt [(136, (requested c vault pfl ix (recOf c receipt)).cum), (144, c.slot),
      (88, ixReq ix), (112, c.slot), (96, c.slot + (vaultOf c vault).delay),
      (120, (requested c vault pfl ix (recOf c receipt)).exitCap)])
  have model : requestAction.model (reIdx pvReqPos (Query.inputs c (exitMetas vault receipt owner false
      (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) sg ix pid (prefixIndex 5 N.setup.lenLe))) c.slot = K := by
    simp only [Query.Update2.model, hE, Query.Update2.contract]
    rfl
  have h := post.1.trans (model ▸ rfl : _ = K.commit ⟨pid, exitMetas vault receipt owner false
    (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts), sg⟩ c)
  have enK : K.Enabled (fun _ _ => False) ⟨pid, exitMetas vault receipt owner false
      (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts), sg⟩ c.acctOrEmpty :=
    model ▸ (requestAction.enabled requestWithdrawVault_safe
      (fun i => prefixIndex 5 N.setup.lenLe (pvReqPos i)) c.slot).mpr ⟨_, hE⟩
  have view := commit_view h N.funded enK (fun k => (words_lamports _ _ _ _).trans (words_lamports _ _ _ _))
  refine ⟨c₂, step, ?_, ?_⟩
  · refine (congrArg (fun a : ChainAcct => PvRec.readBytes a.data) (view receipt)).trans
      ((pvRequest_rec c.acctOrEmpty vault receipt _ _ c.slot _ _ _ (Ne.symm ne)
        (Nat.le_of_eq R.rSize.symm)).trans ?_)
    change requested c vault pfl ix (recOf c receipt) = _
    rfl
  · exact (congrArg (fun a : ChainAcct => PvVault.readBytes a.data) (view vault)).trans
      (pvTotal_rec c.acctOrEmpty vault receipt _ _ ne (Nat.le_of_eq R.vSize.symm))

/-- From any `nav1` the old cap was priced at, up to the equity in `c'`, the cap of `c₂` grows. -/
def PvCapGrows (c c' c₂ : Chain) (vault receipt pfl : Pubkey) (ix : ByteArray) : Prop :=
  ∀ nav1, nav1 ≤ (equity (pflOf c' pfl)).toNat →
    (recOf c receipt).exitCap.toNat = (ixReq ix).toNat * nav1 / (vaultOf c' vault).totalShares.toNat →
    CapGrows (ixReq ix).toNat (vaultOf c' vault).totalShares.toNat nav1 (equity (pflOf c' pfl)).toNat
      (recOf c receipt).exitCap.toNat (recOf c₂ receipt).exitCap.toNat

theorem pvCapGrows {c₂ : Chain} (N : PvRequeueReady pid vault receipt owner pfl perc mkts c₁ c sg ix)
    {c₀ : Chain} (new : recOf c₂ receipt = requested c vault pfl ix (recOf c receipt)) :
    PvCapGrows c₀ c c₂ vault receipt pfl ix := fun nav1 hNav hOld => by
  have leTot := UInt64.le_iff_toNat_le.mp (UInt64.le_trans N.le N.total)
  have ht : 0 < (vaultOf c vault).totalShares.toNat :=
    Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp N.pos) leTot
  have cap : (recOf c₂ receipt).exitCap.toNat =
      (ixReq ix).toNat * (equity (pflOf c pfl)).toNat / (vaultOf c vault).totalShares.toNat := by
    rw [new]
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ leTot))
      (UInt64.toNat_lt _))
  have g := requeue_cap_growth (shares := (ixReq ix).toNat) (total := (vaultOf c vault).totalShares.toNat) hNav
  rw [hOld, cap]
  exact ⟨g.1, g.2.2 ht⟩

/-- **Vault cancel, then re-request from any later state** that keeps the receipt and vault the cancel wrote. -/
theorem pvCancelRequeue_compose (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (C : PvCancelReady pid vault receipt owner sg ix c) :
    CancelThen (exitChainStep pid pvDispatch isOffCurve isProgPda allowed) (Signers isOffCurve allowed) c
      (exitMetas vault receipt owner false []) sg ix
      (fun c₁ => recOf c₁ receipt = cancelled (recOf c receipt) c.slot ∧
        vaultOf c₁ vault = { vaultOf c vault with
          totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending })
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
      (PvRequeueReady pid vault receipt owner pfl perc mkts)
      (fun c' ix' c₂ => recOf c₂ receipt = requested c' vault pfl ix' (recOf c' receipt) ∧
        vaultOf c₂ vault = { vaultOf c' vault with
          totalPending := (vaultOf c' vault).totalPending + ixReq ix' }) := by
  have ne : vault ≠ receipt := C.setup.valid ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hE := pvCancel_eval (tail := []) (ix := ix) C.bound ne C.nonempty C.pend C.auth C.setup.lenLe
  let K : Contract := .seq (.words vault [(296, (vaultOf c vault).totalPending - (recOf c receipt).pending)])
    (.words receipt [(136, (cancelled (recOf c receipt) c.slot).cum), (144, c.slot), (88, 0), (112, 0), (96, 0),
      (120, 0), (104, c.slot)])
  have model : cancelAction.model (reIdx pvCanPos (Query.inputs c (exitMetas vault receipt owner false [])
      sg ix pid (prefixIndex 3 C.setup.lenLe))) c.slot = K := by
    simp only [Query.Update2.model, hE, Query.Update2.contract]
    rfl
  have enK : K.Enabled (fun _ _ => False) ⟨pid, exitMetas vault receipt owner false [], sg⟩ c.acctOrEmpty :=
    model ▸ (cancelAction.enabled cancelWithdrawVault_safe
      (fun i => prefixIndex 3 C.setup.lenLe (pvCanPos i)) c.slot).mpr ⟨_, hE⟩
  obtain ⟨c₁, step, post⟩ := exitStep_once (isProgPda := isProgPda) pvCancel_exitStep hSign C.setup
    ⟨C.nonempty, C.tag⟩ trivial ⟨_, hE⟩
  have h := post.1.trans (model ▸ rfl : _ = K.commit ⟨pid, exitMetas vault receipt owner false [], sg⟩ c)
  have view := commit_view h C.funded enK (fun k => (words_lamports _ _ _ _).trans (words_lamports _ _ _ _))
  have rec₁ : recOf c₁ receipt = cancelled (recOf c receipt) c.slot :=
    (congrArg (fun a : ChainAcct => PvRec.readBytes a.data) (view receipt)).trans
      (pvQueue_rec c.acctOrEmpty vault receipt _ _ c.slot (Ne.symm ne) (Nat.le_of_eq C.bound.rSize.symm))
  have vlt : vaultOf c₁ vault = { vaultOf c vault with
      totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending } :=
    (congrArg (fun a : ChainAcct => PvVault.readBytes a.data) (view vault)).trans
      (pvTotal_rec c.acctOrEmpty vault receipt _ _ ne (Nat.le_of_eq C.bound.vSize.symm))
  refine ⟨c₁, step, ⟨rec₁, vlt⟩, fun c' sg' ix' hSign' N => ?_⟩
  have kr := N.keptReceipt
  have kv := N.keptVault
  have size : ∀ k, (c₁.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := fun k =>
    view k ▸ (Contract.metadata _ _ k).2.2.2
  have own : ∀ k, (c₁.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := fun k =>
    view k ▸ (Contract.metadata _ _ k).2.1
  have rec' : recOf c' receipt = recOf c₁ receipt := congrArg PvRec.readBytes kr.1
  have vlt' : vaultOf c' vault = vaultOf c₁ vault := congrArg PvVault.readBytes kv.1
  have now : recOf c' receipt = cancelled (recOf c receipt) c.slot := rec'.trans rec₁
  have R : Bound pid vault receipt owner c' :=
    ⟨kv.2.trans ((own vault).trans C.bound.vOwner),
      (congrArg ByteArray.size kv.1).trans ((size vault).trans C.bound.vSize), vlt' ▸ vlt ▸ C.bound.vMagic,
      kr.2.trans ((own receipt).trans C.bound.rOwner),
      (congrArg ByteArray.size kr.1).trans ((size receipt).trans C.bound.rSize),
      now ▸ C.bound.rMagic, now ▸ C.bound.rVault, now ▸ C.bound.rMine⟩
  exact pvRequeue_stage hSign' N R (now ▸ rfl)

/-- **Vault cancel then re-request succeeds** and `totalPendingShares` swaps the old request for the new one. -/
theorem vault_cancel_request_exists (hSign : Signers isOffCurve allowed sg)
    (C : PvCancelReady pid vault receipt owner sg ix c) :
    CancelThen (exitChainStep pid pvDispatch isOffCurve isProgPda allowed) (Signers isOffCurve allowed) c
      (exitMetas vault receipt owner false []) sg ix
      (fun c₁ => recOf c₁ receipt = cancelled (recOf c receipt) c.slot ∧
        vaultOf c₁ vault = { vaultOf c vault with
          totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending })
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
      (PvRequeueReady pid vault receipt owner pfl perc mkts) (fun _ ix' c₂ => (vaultOf c₂ vault).totalPending =
        (vaultOf c vault).totalPending - (recOf c receipt).pending + ixReq ix') :=
  CancelThen.of (pvCancelRequeue_compose hSign C) fun c₁ cancel c' _ _ N _ new =>
    have vlt : vaultOf c' vault = _ := (congrArg PvVault.readBytes N.keptVault.1).trans cancel.2
    (congrArg PvVault.totalPending new.2).trans (by rw [vlt])

/-- **Vault cap growth**: `nav1` is the equity the old cap was priced at, `c'` prices the new one. -/
theorem vault_cancel_requeue_cap_growth (hSign : Signers isOffCurve allowed sg)
    (C : PvCancelReady pid vault receipt owner sg ix c) :
    CancelThen (exitChainStep pid pvDispatch isOffCurve isProgPda allowed) (Signers isOffCurve allowed) c
      (exitMetas vault receipt owner false []) sg ix
      (fun c₁ => recOf c₁ receipt = cancelled (recOf c receipt) c.slot ∧
        vaultOf c₁ vault = { vaultOf c vault with
          totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending })
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
      (PvRequeueReady pid vault receipt owner pfl perc mkts)
      (fun c' ix' c₂ => PvCapGrows c c' c₂ vault receipt pfl ix') :=
  CancelThen.of (pvCancelRequeue_compose hSign C) fun _ _ _ _ _ N _ new => pvCapGrows N new.1

end Vault

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.")

end Percolator.Audit
