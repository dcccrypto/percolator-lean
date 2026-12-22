import Percolator.Matchers.Proofs.FootKit
import Percolator.Matchers.Proofs.MatcherSvm
import Percolator.Matchers.Audit.LimitMatcher

/-!
# Percolator.Matchers.Proofs.LimitMatcherFillSvm

Structural `ActFrame` footprints and per-leg fill bounds for `Percolator.LimitMatcher`
(`tryFillOrderSlot`, `scanAndFillSlotLoop`, `fillBatchOffersLoop`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

theorem orderPtrAt_toNat {d slotIdx : Ptr} (hd : d.toNat + 896 < 2 ^ 64) (hs : slotIdx.toNat < 8) :
    (orderPtrAt d slotIdx).toNat = d.toNat + 256 + slotIdx.toNat * 80 := by
  unfold orderPtrAt
  have h256 : BookOff.ordersBase.toNat = 256 := rfl
  have h80 : BookOff.orderStride.toNat = 80 := rfl
  have hBase : (d + BookOff.ordersBase).toNat = d.toNat + 256 := by
    rw [u64_add_toNat_noWrap (by
      rw [h256]
      omega), h256]
  have hMul : (slotIdx * BookOff.orderStride).toNat = slotIdx.toNat * 80 :=
    MathAuto.toNat_mul_eq (by
      rw [h80]
      omega)
  rw [u64_add_toNat_noWrap (by
    rw [hBase, hMul]
    omega), hBase, hMul]

/-! ### 1. Structural Footprints via `FootKit` -/

def FillSpan (d qOff : Ptr) (x : Ptr) : Prop :=
  Rec (d + qOff) 16 x ∨ Rec (d + 256) 640 x

private theorem orderPtr_in_orders {d i off x : Ptr} {k : Nat}
    (hi : i < MAX_ORDERS) (hk : off.toNat + k ≤ 80)
    (h : WSpan (orderPtrAt d i + off) k x) : Rec (d + 256) 640 x := by
  have hi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have h80 : BookOff.orderStride.toNat = 80 := rfl
  have hMul : (i * BookOff.orderStride).toNat = i.toNat * 80 :=
    MathAuto.toNat_mul_eq (by
      rw [h80]
      omega)
  have h1 : orderPtrAt d i + off = d + 256 + (i * BookOff.orderStride + off) := by
    unfold orderPtrAt
    change d + 256 + i * BookOff.orderStride + off = _
    rw [UInt64.add_assoc]
  rw [h1] at h
  exact off_rec (by
    rw [u64_add_toNat_noWrap (by
      rw [hMul]
      omega), hMul]
    omega) h

private theorem quote_in_fillSpan {d qOff x : Ptr} {k : Nat} (hk : k ≤ 16)
    (h : WSpan (d + qOff) k x) : FillSpan d qOff x := by
  left
  have h0 : d + qOff = d + qOff + 0 := by simp
  rw [h0] at h
  exact off_rec (by
    simp
    omega) h

private theorem quote8_in_fillSpan {d qOff x : Ptr} {k : Nat} (hk : 8 + k ≤ 16)
    (h : WSpan (d + (qOff + 8)) k x) : FillSpan d qOff x := by
  left
  have hA : d + (qOff + 8) = d + qOff + 8 := by rw [UInt64.add_assoc]
  rw [hA] at h
  exact off_rec (by
    simp
    omega) h

private theorem orderPtr_in_fillSpan {d qOff i off x : Ptr} {k : Nat}
    (hi : i < MAX_ORDERS) (hk : off.toNat + k ≤ 80)
    (h : WSpan (orderPtrAt d i + off) k x) : FillSpan d qOff x :=
  Or.inr (orderPtr_in_orders hi hk h)

macro_rules
  | `(tactic| rec_span) => `(tactic| first
      | with_reducible exact quote_in_fillSpan (by decide)
      | with_reducible exact quote8_in_fillSpan (by decide)
      | with_reducible exact orderPtr_in_fillSpan (by first | assumption | exact ‹_ ∧ _›.1) (by decide)
      | with_reducible exact orderPtr_in_orders (by first | assumption | exact ‹_ ∧ _›.1) (by decide))

theorem computeTrig_Foot {W : Ptr → Prop} {b : Bool} {m d l sl : UInt64} :
    ActFrame W 8 (computeTriggerExecPrice b m d l sl) := by
  unfold computeTriggerExecPrice
  apply ActFrame.start
  case h => foot_go
  case hk => decide

theorem tryFill_Foot {d o qOff i c : Ptr} (hi : i < MAX_ORDERS) :
    ActFrame (FillSpan d qOff) 24 (tryFillOrderSlot d o qOff i c) := by
  unfold tryFillOrderSlot
  apply ActFrame.start
  case h => foot_go [computeTrig_Foot]
  case hk => decide

theorem scan_Foot {d o qOff c : Ptr} (i : UInt64) :
    ActFrame (FillSpan d qOff) (24 * (8 - i.toNat)) (scanAndFillSlotLoop d o qOff c i) := by
  induction i using scanAndFillSlotLoop.induct with
  | case1 i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    rw [scanAndFillSlotLoop]
    simp only [hi, ↓reduceDIte]
    apply ActFrame.start
    case h => foot_go [tryFill_Foot hi, ih]
    case hk =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, MAX_ORDERS] at lt ⊢
      omega
  | case2 i hi =>
    rw [scanAndFillSlotLoop]
    simp only [hi, ↓reduceDIte]
    exact (ActFrame.pureOp _).start (Nat.zero_le _)

private theorem fillSpan_to_batch {d qOff x : Ptr} (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 16 ≤ 144)
    (h : FillSpan d qOff x) : Rec (d + 16) 128 x ∨ Rec (d + 256) 640 x := by
  rcases h with hQ | hO
  · left
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hSub : (qOff - 16).toNat = qOff.toNat - 16 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [h16]
        omega)), h16]
    have hEq : d + qOff = d + 16 + (qOff - 16) := by
      rw [UInt64.add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by
        rw [h16, hSub]
        omega), h16, hSub]
      omega
    rw [hEq] at hQ
    exact off_rec (by omega) hQ
  · exact Or.inr hO

theorem fillBatch_Foot {d p c k : Ptr} (hk : k ≤ MAX_LEGS) (i : UInt64) :
    ActFrame (fun x => Rec (d + 16) 128 x ∨ Rec (d + 256) 640 x)
      (192 * (k.toNat - i.toNat)) (fillBatchOffersLoop d p c i k) := by
  induction i using fillBatchOffersLoop.induct p k with
  | case1 i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    have le := UInt64.le_iff_toNat_le.mp hk
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at le
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hQ : (BookOff.quotesBase + i * 16).toNat = 16 + i.toNat * 16 := by
      have hB : BookOff.quotesBase.toNat = 16 := rfl
      have hM : (i * 16).toNat = i.toNat * 16 := MathAuto.toNat_mul_eq (by
        rw [h16]
        omega)
      rw [u64_add_toNat_noWrap (by
        rw [hB, hM]
        omega), hB, hM]
    have hScan : ActFrame (fun x => Rec (d + 16) 128 x ∨ Rec (d + 256) 640 x) 192
        (scanAndFillSlotLoop d (p + 32 + i * 48) (BookOff.quotesBase + i * 16) c 0) :=
      ActFrame.mono (scan_Foot 0) (fun _ hx => fillSpan_to_batch (by omega) (by omega) hx) (Nat.le_refl _)
    rw [fillBatchOffersLoop]
    simp only [hi, ↓reduceDIte]
    apply ActFrame.start
    case h => foot_go [hScan, ih]
    case hk =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at lt ⊢
      omega
  | case2 i hi =>
    rw [fillBatchOffersLoop]
    simp only [hi, ↓reduceDIte]
    exact (ActFrame.pureOp _).start (Nat.zero_le _)

/-! ### 2. Per-Leg Bounds via Join-Point-Linear `FillPost` (`tryFillOrderSlot`, `scan`, `fillBatch`) -/

def FillPost (d qOff maxQty takerLim : UInt64) (takerIsBuying : Bool) (m : SolanaM Bool) : Prop :=
  ∀ s t, m s = .ok true t →
    0 < t.readU64 (d + qOff) ∧ t.readU64 (d + qOff) ≤ MAX_PRICE ∧
    0 < t.readU64 (d + (qOff + 8)) ∧ t.readU64 (d + (qOff + 8)) ≤ maxQty ∧
    (takerLim ≠ 0 →
      (takerIsBuying = true → t.readU64 (d + qOff) ≤ takerLim) ∧
      (takerIsBuying = false → takerLim ≤ t.readU64 (d + qOff)))

private theorem FillPost.pure_false {d qOff maxQty takerLim : UInt64} {tb : Bool} :
    FillPost d qOff maxQty takerLim tb (pure false) := by
  intro s t h
  exact absurd ((pure_ok_iff ..).mp h).1 (by decide)

private theorem FillPost.bind {α : Type} {d qOff maxQty takerLim : UInt64} {tb : Bool}
    {m : SolanaM α} {f : α → SolanaM Bool} (hf : ∀ a, FillPost d qOff maxQty takerLim tb (f a)) :
    FillPost d qOff maxQty takerLim tb (m >>= f) := by
  intro s t h
  obtain ⟨a, mid, _, h2⟩ := step_bind h
  exact hf a mid t h2

private theorem FillPost.ite {c : Prop} [Decidable c] {d qOff maxQty takerLim : UInt64} {tb : Bool}
    {a b : SolanaM Bool}
    (ha : c → FillPost d qOff maxQty takerLim tb a)
    (hb : ¬ c → FillPost d qOff maxQty takerLim tb b) :
    FillPost d qOff maxQty takerLim tb (if c then a else b) := by
  intro s t h
  split at h
  · exact ha (by assumption) s t h
  · exact hb (by assumption) s t h

private theorem FillPost.commit_leaf {d qOff maxQty takerLim execP fillQty : UInt64} {tb : Bool}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 16 ≤ 144)
    (hEP : 0 < execP) (hELe : execP ≤ MAX_PRICE)
    (hFQ : 0 < fillQty) (hFLe : fillQty ≤ maxQty)
    (hLim : takerLim ≠ 0 → (tb = true → execP ≤ takerLim) ∧ (tb = false → takerLim ≤ execP)) :
    FillPost d qOff maxQty takerLim tb
      (do storeU64 d qOff execP
          storeU64 d (qOff + 8) fillQty
          return true) := by
  intro s t h
  have hQ8 : (qOff + 8).toNat = qOff.toNat + 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [h8]
      omega), h8]
  have hDQ : (d + qOff).toNat = d.toNat + qOff.toNat := u64_add_toNat_noWrap (by omega)
  have hDQ8 : (d + (qOff + 8)).toNat = d.toNat + qOff.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by
      rw [hQ8]
      omega), hQ8]
    omega
  simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, Pure.pure, SolanaM.pure] at h
  cases h
  have hExecEq : ((s.writeU64 (d + qOff) execP).writeU64 (d + (qOff + 8)) fillQty).readU64 (d + qOff) = execP := by
    have h1 : ((s.writeU64 (d + qOff) execP).writeU64 (d + (qOff + 8)) fillQty).readU64 (d + qOff) =
        (s.writeU64 (d + qOff) execP).readU64 (d + qOff) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hX := u64_add_ofNat_toNat_noWrap (a := d + qOff) (k := k) (by omega)
      exact writeU64_mem_outside (by omega) (by omega)
    rw [h1, SvmState.readU64_writeU64_same]
  rw [hExecEq, SvmState.readU64_writeU64_same]
  exact ⟨hEP, hELe, hFQ, hFLe, hLim⟩

open Lean Meta Elab Tactic in
elab "post_inline" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``FillPost 6 do throwError "post_inline: not a `FillPost` goal"
  let .letE _ _ v b _ := tgt.appArg!.consumeMData | throwError "post_inline: no leading binding"
  replaceMainGoal [← g.replaceTargetDefEq (mkApp tgt.appFn! (b.instantiate1 v))]

open Lean Meta Elab Tactic in
elab "post_let" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``FillPost 6 do throwError "post_let: not a `FillPost` goal"
  let .letE n ty v b _ := tgt.appArg!.consumeMData | throwError "post_let: no leading binding"
  let withProg (e : Expr) : Expr := mkApp tgt.appFn! e
  if ty.isForall && ty.getForallBody.isAppOf ``SolanaM then
    let spec (jp : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
      mkForallFVars xs (withProg (mkAppN jp xs).headBeta)
    let hv ← mkFreshExprSyntheticOpaqueMVar (← spec v)
    let hbTy ← withLocalDeclD n ty fun jp => do
      withLocalDeclD `hjp (← spec jp) fun h => mkForallFVars #[jp, h] (withProg (b.instantiate1 jp))
    let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
    g.assign (mkApp2 (← mkAppM ``id #[hb]) v hv)
    replaceMainGoal [hv.mvarId!, hb.mvarId!]
  else
    replaceMainGoal [← g.replaceTargetDefEq (withProg (b.instantiate1 v))]

open Lean Elab Tactic in
elab "post_call" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let jp := tgt.appArg!.getAppFn
  unless tgt.isAppOfArity ``FillPost 6 && jp.isFVar do throwError "post_call: not a join-point call"
  for d in ← getLCtx do
    let body := d.type.getForallBody
    if body.isAppOfArity ``FillPost 6 && body.appArg!.getAppFn == jp then
      evalTactic (← `(tactic| with_reducible exact $(mkIdent d.userName) ..))
      return
  throwError "post_call: no FillPost hypothesis for this join point"

open Lean Elab Tactic Meta in
local elab "cont_if " h:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getLocalDeclFromUserName h.getId).type).eq? | throwError "ci"
  if (← whnfCore lhs.appFn!).isAppOf ``ite then
    evalTactic (← `(tactic| (obtain ⟨_, $h:ident⟩ := continueOnFill $h)))
  else throwError "ci: not ite"

theorem tryFillOrderSlot_bounds {d oPtr : Ptr} {qOff slotIdx curSlot : UInt64}
    {s post : SvmState}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 16 ≤ 144)
    (hRun : tryFillOrderSlot d oPtr qOff slotIdx curSlot s = .ok true post) :
    let mode := s.readU8 oPtr
    let side := s.readU8 (oPtr + 1)
    let maxQty := s.readU64 (oPtr + 16)
    let takerLim := s.readU64 (oPtr + 24)
    let takerIsBuying := (mode != 1 && side != 0) || (mode == 1 && side == 0)
    let execP := post.readU64 (d + qOff)
    let fillQ := post.readU64 (d + (qOff + 8))
    0 < execP ∧ execP ≤ MAX_PRICE ∧ 0 < fillQ ∧ fillQ ≤ maxQty ∧
    (takerLim ≠ 0 →
      (takerIsBuying = true → execP ≤ takerLim) ∧
      (takerIsBuying = false → takerLim ≤ execP)) := by
  unfold tryFillOrderSlot at hRun
  repeat (first | svm_peel_step_ext hRun | cont_if hRun)
  suffices hFP : FillPost d qOff (s.readU64 (oPtr + 16)) (s.readU64 (oPtr + 24))
      ((s.readU8 (oPtr + 0) != 1 && s.readU8 (oPtr + 1) != 0) ||
       (s.readU8 (oPtr + 0) == 1 && s.readU8 (oPtr + 1) == 0)) _ by
    simpa using hFP _ _ hRun
-- Step 1: peel `mulDiv64` + `postOnly` join point + `5-otype` join point
  with_reducible apply FillPost.bind
  intro maxDelta
  post_let
  · intro _
    post_inline
    post_let
    · intro _ execP capQty
      with_reducible apply FillPost.ite
      · intro _
        exact FillPost.pure_false
      · intro hPBounds
        post_inline
        post_inline
        with_reducible apply FillPost.ite
        · intro _
          exact FillPost.pure_false
        · intro _
-- Inline the `takerLim` join point so `takerLim` guards stay in context!
          post_inline
          repeat' first
            | with_reducible exact FillPost.pure_false
            | post_let
            | post_call
            | with_reducible intro _
            | (with_reducible refine FillPost.commit_leaf hd hQlo hQhi ?_ ?_ ?_ ?_ ?_)
            | with_reducible apply FillPost.bind
            | (with_reducible apply FillPost.ite
               all_goals intro hc)
          all_goals first
            | (show 0 < execP
               have hNe : execP ≠ 0 := fun h => hPBounds (by simp [h])
               exact UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun h => hNe (UInt64.toNat_inj.mp h))))
            | (show execP ≤ MAX_PRICE
               exact Classical.byContradiction fun hGt => hPBounds (by simp [UInt64.not_le.mp hGt]))
            | (show 0 < (if s.readU64 (oPtr + 16) < capQty then s.readU64 (oPtr + 16) else capQty)
               have hFillNe0 :
                   ¬ ((if s.readU64 (oPtr + 16) < capQty then s.readU64 (oPtr + 16)
                       else capQty) == 0) = true := by
                 assumption
               have hNe : (if s.readU64 (oPtr + 16) < capQty then s.readU64 (oPtr + 16) else capQty) ≠ 0 :=
                 fun h => hFillNe0 (by simp [h])
               exact UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun h => hNe (UInt64.toNat_inj.mp h))))
            | (show (if s.readU64 (oPtr + 16) < capQty then s.readU64 (oPtr + 16) else capQty) ≤ s.readU64 (oPtr + 16)
               split
               · exact UInt64.le_refl _
               · rename_i h
                 exact UInt64.not_lt.mp h)
            | (have hLimNe : s.readU64 (oPtr + 24) ≠ 0 := by assumption
               constructor
               · intro hb
                 exact Classical.byContradiction fun hGt => by
                   first
                     | exact (by assumption : ¬ (s.readU64 (oPtr + 24) != 0) = true) (by simp [hLimNe])
                     | (have hG : ¬ (((s.readU8 (oPtr + 0) != 1 && s.readU8 (oPtr + 1) != 0 ||
                            s.readU8 (oPtr + 0) == 1 && s.readU8 (oPtr + 1) == 0) &&
                            decide (execP > s.readU64 (oPtr + 24))) = true) := by assumption
                        exact hG (by simp only [hb, UInt64.not_le.mp hGt, decide_true, Bool.and_self]))
               · intro hb
                 exact Classical.byContradiction fun hLt => by
                   first
                     | exact (by assumption : ¬ (s.readU64 (oPtr + 24) != 0) = true) (by simp [hLimNe])
                     | (have hL : ¬ ((!(s.readU8 (oPtr + 0) != 1 && s.readU8 (oPtr + 1) != 0 ||
                            s.readU8 (oPtr + 0) == 1 && s.readU8 (oPtr + 1) == 0) &&
                            decide (execP < s.readU64 (oPtr + 24))) = true) := by assumption
                        exact hL (by simp only [hb, UInt64.not_le.mp hLt, decide_true, Bool.not_false, Bool.and_self])))
    · intro jp hjp
      repeat' first
        | with_reducible exact FillPost.pure_false
        | post_let
        | post_call
        | with_reducible intro _
        | with_reducible apply FillPost.bind
        | (with_reducible apply FillPost.ite
           all_goals intro hc)
  · intro jp hjp
    repeat' first
      | with_reducible exact FillPost.pure_false
      | post_let
      | post_call
      | with_reducible intro _
      | with_reducible apply FillPost.bind
      | (with_reducible apply FillPost.ite
         all_goals intro hc)

theorem scanAndFillSlotLoop_bounds {d oPtr : Ptr} {qOff curSlot : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 16 ≤ 144)
    (_hOlo : ACC_MEM_LO.toNat ≤ oPtr.toNat) (hODisj : d.toNat + 896 ≤ oPtr.toNat)
    (hOFit : oPtr.toNat + 48 ≤ 2 ^ 64) :
    ∀ {slotIdx : UInt64} {s post : SvmState},
    24 * (8 - slotIdx.toNat) ≤ s.stackSp.toNat →
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    scanAndFillSlotLoop d oPtr qOff curSlot slotIdx s = .ok () post →
    let mode := s.readU8 oPtr
    let side := s.readU8 (oPtr + 1)
    let maxQty := s.readU64 (oPtr + 16)
    let takerLim := s.readU64 (oPtr + 24)
    let takerIsBuying := (mode != 1 && side != 0) || (mode == 1 && side == 0)
    let execP := post.readU64 (d + qOff)
    let fillQ := post.readU64 (d + (qOff + 8))
    0 < execP ∧ execP ≤ MAX_PRICE ∧ 0 < fillQ ∧ fillQ ≤ maxQty ∧
    (takerLim ≠ 0 →
      (takerIsBuying = true → execP ≤ takerLim) ∧
      (takerIsBuying = false → takerLim ≤ execP)) := by
  intro slotIdx
  induction slotIdx using scanAndFillSlotLoop.induct with
  | case1 i hi ih =>
    intro s post hSpLo hSpHi hRun
    rw [scanAndFillSlotLoop] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    obtain ⟨matched, mid, hTry, hRest⟩ := step_bind hRun
    have hi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    cases matched with
    | true =>
      simp only [↓reduceIte] at hRest
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRest
      exact tryFillOrderSlot_bounds hd hQlo hQhi hTry
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hRest
      have ⟨hFr, hSt⟩ := of_act (tryFill_Foot hi) (by omega) hTry
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by
          rw [h1]
          omega), h1]
      have hMidLo : 24 * (8 - (i + 1).toNat) ≤ mid.stackSp.toNat := by
        have := hSt.1
        omega
      have hMidHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hFr.spLe hSpHi
      have hRec := ih hMidLo hMidHi hRest
      have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have hOEq : ∀ k : Nat, k < 48 → mid.mem (oPtr + UInt64.ofNat k) = s.mem (oPtr + UInt64.ofNat k) := by
        intro k hk
        have hX : (oPtr + UInt64.ofNat k).toNat = oPtr.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
        apply hFr.mem _
        rintro (hS | hF)
        · omega
        · rcases hF with hQ | hO
          · have hDQ : (d + qOff).toNat = d.toNat + qOff.toNat := u64_add_toNat_noWrap (by omega)
            have hIn := rec_imp_inSpanNat (by omega) hQ
            unfold inSpanNat at hIn
            omega
          · have h256 : (256 : UInt64).toNat = 256 := rfl
            have hD256 : (d + 256).toNat = d.toNat + 256 := by
              rw [u64_add_toNat_noWrap (by
                rw [h256]
                omega), h256]
            have hIn := rec_imp_inSpanNat (by omega) hO
            unfold inSpanNat at hIn
            omega
      have hM0 : mid.readU8 oPtr = s.readU8 oPtr := by
        simpa [SvmState.readU8] using hOEq 0 (by decide)
      have hM1 : mid.readU8 (oPtr + 1) = s.readU8 (oPtr + 1) := by
        simpa [SvmState.readU8] using hOEq 1 (by decide)
      have hM16 : mid.readU64 (oPtr + 16) = s.readU64 (oPtr + 16) := by
        apply readU64_eq_of_mem_eq
        intro k hk
        have hEq : oPtr + 16 + UInt64.ofNat k = oPtr + UInt64.ofNat (16 + k) := by
          apply UInt64.toNat_inj.mp
          have h16 : (16 : UInt64).toNat = 16 := rfl
          have hA : (oPtr + 16).toNat = oPtr.toNat + 16 := by
            rw [u64_add_toNat_noWrap (by
              rw [h16]
              omega), h16]
          rw [u64_add_ofNat_toNat_noWrap (by omega), hA, u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hEq]
        exact hOEq (16 + k) (by omega)
      have hM24 : mid.readU64 (oPtr + 24) = s.readU64 (oPtr + 24) := by
        apply readU64_eq_of_mem_eq
        intro k hk
        have hEq : oPtr + 24 + UInt64.ofNat k = oPtr + UInt64.ofNat (24 + k) := by
          apply UInt64.toNat_inj.mp
          have h24 : (24 : UInt64).toNat = 24 := rfl
          have hA : (oPtr + 24).toNat = oPtr.toNat + 24 := by
            rw [u64_add_toNat_noWrap (by
              rw [h24]
              omega), h24]
          rw [u64_add_ofNat_toNat_noWrap (by omega), hA, u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hEq]
        exact hOEq (24 + k) (by omega)
      simpa only [hM0, hM1, hM16, hM24] using hRec
  | case2 i hi =>
    intro s post _ _ hRun
    rw [scanAndFillSlotLoop] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    cases hRun

theorem fillBatchOffersLoop_bounds {d ixPtr : Ptr} {curSlot k : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat)
    (hk : k.toNat ≤ 8)
    (hIxA : ACC_MEM_LO.toNat ≤ ixPtr.toNat)
    (hIxDisj : d.toNat + 896 ≤ ixPtr.toNat)
    (hIxFit : ixPtr.toNat + 32 + k.toNat * 48 ≤ 2 ^ 64) :
    ∀ {i : UInt64} {s post : SvmState},
    192 * (k.toNat - i.toNat) ≤ s.stackSp.toNat →
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    fillBatchOffersLoop d ixPtr curSlot i k s = .ok () post →
    ∀ j : UInt64, i ≤ j → j < k →
      let o := ixPtr + 32 + j * 48
      let mode := s.readU8 o
      let side := s.readU8 (o + 1)
      let maxQty := s.readU64 (o + 16)
      let takerLim := s.readU64 (o + 24)
      let markP := s.readU64 (o + 32)
      let takerIsBuying := (mode != 1 && side != 0) || (mode == 1 && side == 0)
      let execP := post.readU64 (d + (BookOff.quotesBase + j * 16))
      let fillQ := post.readU64 (d + ((BookOff.quotesBase + j * 16) + 8))
      (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty ∧ 0 < markP ∧
      0 < execP ∧ execP ≤ MAX_PRICE ∧ 0 < fillQ ∧ fillQ ≤ maxQty ∧
      (takerLim ≠ 0 →
        (takerIsBuying = true → execP ≤ takerLim) ∧
        (takerIsBuying = false → takerLim ≤ execP)) := by
  intro i
  induction i using fillBatchOffersLoop.induct ixPtr k with
  | case1 i hi ih =>
    intro s post hSpLo hSpHi hRun
    rw [fillBatchOffersLoop] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    have hiLt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have hO : (ixPtr + 32 + i * 48).toNat = ixPtr.toNat + 32 + i.toNat * 48 := by
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h48 : (48 : UInt64).toNat = 48 := rfl
      have hA : (ixPtr + 32).toNat = ixPtr.toNat + 32 := by
        rw [u64_add_toNat_noWrap (by
          rw [h32]
          omega), h32]
      have hM : (i * 48).toNat = i.toNat * 48 := MathAuto.toNat_mul_eq (by
        rw [h48]
        omega)
      have hStep := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hiLt)
      rw [Nat.succ_mul] at hStep
      rw [u64_add_toNat_noWrap (by
        rw [hA, hM]
        omega), hA, hM]
    have hOFit : (ixPtr + 32 + i * 48).toNat + 48 ≤ 2 ^ 64 := by
      have hStep := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hiLt)
      rw [Nat.succ_mul] at hStep
      omega
    have hQ : (BookOff.quotesBase + i * 16).toNat = 16 + i.toNat * 16 := by
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have hB : BookOff.quotesBase.toNat = 16 := rfl
      have hM : (i * 16).toNat = i.toNat * 16 := MathAuto.toNat_mul_eq (by
        rw [h16]
        omega)
      rw [u64_add_toNat_noWrap (by
        rw [hB, hM]
        omega), hB, hM]
    simp only [Bind.bind, SolanaM.bind, loadU8, loadU64, rawLoadU8, rawLoadU64,
      SolanaM.require] at hRun
    split at hRun
    · rename_i _ s' hReqEq
      obtain ⟨hReq, hSEq⟩ :
          (((s.readU8 (ixPtr + 32 + i * 48 + 0) == 0 || s.readU8 (ixPtr + 32 + i * 48 + 0) == 1 ||
                s.readU8 (ixPtr + 32 + i * 48 + 0) == 4) &&
              decide (s.readU64 (ixPtr + 32 + i * 48 + 16) > 0) &&
            decide (s.readU64 (ixPtr + 32 + i * 48 + 32) > 0)) = true) ∧ s' = s := by
        split at hReqEq
        · rename_i hC
          cases hReqEq
          exact ⟨hC, rfl⟩
        · cases hReqEq
      rw [hSEq] at hRun
      obtain ⟨mid, hScan, hRest⟩ :
          ∃ mid,
            scanAndFillSlotLoop d (ixPtr + 32 + i * 48) (BookOff.quotesBase + i * 16) curSlot 0 s =
              .ok () mid ∧
            fillBatchOffersLoop d ixPtr curSlot (i + 1) k mid = .ok () post := by
        split at hRun
        · rename_i a' mid hSc
          cases a'
          exact ⟨mid, hSc, hRun⟩
        · cases hRun
      have hLegI := scanAndFillSlotLoop_bounds (slotIdx := 0) (qOff := BookOff.quotesBase + i * 16)
        hd hAcc (by omega) (by omega) (by omega) (by omega) hOFit
        (by
          have h0 : (0 : UInt64).toNat = 0 := rfl
          omega) hSpHi hScan
      have ⟨hFrScan, hStScan⟩ := of_act (scan_Foot 0) (by omega) hScan
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by
          rw [h1]
          omega), h1]
      have hMidLo : 192 * (k.toNat - (i + 1).toNat) ≤ mid.stackSp.toNat := by
        have := hStScan.1
        omega
      have hMidHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hFrScan.spLe hSpHi
      have hTail := ih hMidLo hMidHi hRest
      have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have h256 : (256 : UInt64).toNat = 256 := rfl
      have hD256 : (d + 256).toNat = d.toNat + 256 := by
        rw [u64_add_toNat_noWrap (by
          rw [h256]
          omega), h256]
      intro j hij hjk
      by_cases hEq : j = i
      · subst hEq
        have hTailPres : ∀ x : Ptr,
            inSpanNat (d + (BookOff.quotesBase + j * 16)) 16 x → post.mem x = mid.mem x := by
          have hNoTouch : ∀ {r : UInt64} {a b : SvmState},
              j < r → 192 * (k.toNat - r.toNat) ≤ a.stackSp.toNat → a.stackSp.toNat ≤ STACK_MEM_HI.toNat →
              fillBatchOffersLoop d ixPtr curSlot r k a = .ok () b →
              ∀ x : Ptr, inSpanNat (d + (BookOff.quotesBase + j * 16)) 16 x → b.mem x = a.mem x := by
            intro r
            induction r using fillBatchOffersLoop.induct ixPtr k with
            | case1 r hr ihr =>
              intro a b hjr haLo haHi hR x hx
              rw [fillBatchOffersLoop] at hR
              simp only [hr, ↓reduceDIte, Bind.bind, SolanaM.bind, loadU8, loadU64, rawLoadU8, rawLoadU64,
                SolanaM.require] at hR
              split at hR
              · rename_i _ a' hReqR
                have hAEq : a' = a := by
                  split at hReqR
                  · cases hReqR
                    rfl
                  · cases hReqR
                rw [hAEq] at hR
                split at hR
                · rename_i u1 m1 hSc
                  cases u1
                  have hNx : fillBatchOffersLoop d ixPtr curSlot (r + 1) k m1 = .ok () b := hR
                  have hrLt : r.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hr
                  have ⟨hFr1, hSt1⟩ := of_act (scan_Foot 0) (by omega) hSc
                  have hR1 : (r + 1).toNat = r.toNat + 1 := by
                    rw [u64_add_toNat_noWrap (by
                      rw [h1]
                      omega), h1]
                  have hjrN : j.toNat < r.toNat := UInt64.lt_iff_toNat_lt.mp hjr
                  have h16 : (16 : UInt64).toNat = 16 := rfl
                  have hB : BookOff.quotesBase.toNat = 16 := rfl
                  have hQr : (BookOff.quotesBase + r * 16).toNat = 16 + r.toNat * 16 := by
                    have hM : (r * 16).toNat = r.toNat * 16 := MathAuto.toNat_mul_eq (by
                      rw [h16]
                      omega)
                    rw [u64_add_toNat_noWrap (by
                      rw [hB, hM]
                      omega), hB, hM]
                  have hDQj : (d + (BookOff.quotesBase + j * 16)).toNat = d.toNat + (16 + j.toNat * 16) := by
                    rw [u64_add_toNat_noWrap (by
                      rw [hQ]
                      omega), hQ]
                  have hDQr : (d + (BookOff.quotesBase + r * 16)).toNat = d.toNat + (16 + r.toNat * 16) := by
                    rw [u64_add_toNat_noWrap (by
                      rw [hQr]
                      omega), hQr]
                  have hStep1 : m1.mem x = a.mem x := by
                    apply hFr1.mem x
                    rintro (hSt | hF)
                    · unfold inSpanNat at hx
                      omega
                    · rcases hF with hQ' | hO'
                      · have hIn := rec_imp_inSpanNat (by omega) hQ'
                        unfold inSpanNat at hIn hx
                        omega
                      · have hIn := rec_imp_inSpanNat (by omega) hO'
                        unfold inSpanNat at hIn hx
                        omega
                  have hStep2 := ihr (UInt64.lt_iff_toNat_lt.mpr (by omega))
                    (by
                      have := hSt1.1
                      omega) (Nat.le_trans hFr1.spLe haHi) hNx x hx
                  exact hStep2.trans hStep1
                · cases hR
              · cases hR
            | case2 r hr =>
              intro a b _ _ _ hR x _
              rw [fillBatchOffersLoop] at hR
              simp only [hr, ↓reduceDIte] at hR
              obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hR
              rfl
          exact hNoTouch (UInt64.lt_iff_toNat_lt.mpr (by omega)) hMidLo hMidHi hRest
        have hDQj : (d + (BookOff.quotesBase + j * 16)).toNat = d.toNat + (16 + j.toNat * 16) := by
          rw [u64_add_toNat_noWrap (by
            rw [hQ]
            omega), hQ]
        have hQ8 : ((BookOff.quotesBase + j * 16) + 8).toNat = 16 + j.toNat * 16 + 8 := by
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [u64_add_toNat_noWrap (by
            rw [hQ, h8]
            omega), hQ, h8]
        have hDQj8 : (d + ((BookOff.quotesBase + j * 16) + 8)).toNat = d.toNat + (16 + j.toNat * 16) + 8 := by
          rw [u64_add_toNat_noWrap (by
            rw [hQ8]
            omega), hQ8]
          omega
        have hExecEq : post.readU64 (d + (BookOff.quotesBase + j * 16)) =
            mid.readU64 (d + (BookOff.quotesBase + j * 16)) := by
          apply readU64_eq_of_mem_eq
          intro m hm
          apply hTailPres
          have hX := u64_add_ofNat_toNat_noWrap (a := d + (BookOff.quotesBase + j * 16)) (k := m) (by omega)
          exact ⟨by omega, by omega⟩
        have hFillEq : post.readU64 (d + ((BookOff.quotesBase + j * 16) + 8)) =
            mid.readU64 (d + ((BookOff.quotesBase + j * 16) + 8)) := by
          apply readU64_eq_of_mem_eq
          intro m hm
          apply hTailPres
          have hX := u64_add_ofNat_toNat_noWrap (a := d + ((BookOff.quotesBase + j * 16) + 8)) (k := m) (by omega)
          exact ⟨by omega, by omega⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hReq
        obtain ⟨⟨hMode, hMaxPos⟩, hMarkPos⟩ := hReq
        have hMode' : s.readU8 (ixPtr + 32 + j * 48) = 0 ∨ s.readU8 (ixPtr + 32 + j * 48) = 1 ∨
            s.readU8 (ixPtr + 32 + j * 48) = 4 := by
          rcases hMode with (h0 | h1') | h4
          · exact Or.inl (by simpa using h0)
          · exact Or.inr (Or.inl (by simpa using h1'))
          · exact Or.inr (Or.inr (by simpa using h4))
        have hMP : 0 < s.readU64 (ixPtr + 32 + j * 48 + 32) := hMarkPos
        have hMQ : 0 < s.readU64 (ixPtr + 32 + j * 48 + 16) := hMaxPos
        dsimp only
        rw [hExecEq, hFillEq]
        exact ⟨hMode', hMQ, hMP, hLegI⟩
      · have hjGt : i + 1 ≤ j := UInt64.le_iff_toNat_le.mpr (by
          have hLe := UInt64.le_iff_toNat_le.mp hij
          have hNeN : j.toNat ≠ i.toNat := fun h => hEq (UInt64.toNat_inj.mp h)
          omega)
        have hRec := hTail j hjGt hjk
        have hjLt : j.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hjk
        have hOj : (ixPtr + 32 + j * 48).toNat = ixPtr.toNat + 32 + j.toNat * 48 := by
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have h48 : (48 : UInt64).toNat = 48 := rfl
          have hA : (ixPtr + 32).toNat = ixPtr.toNat + 32 := by
            rw [u64_add_toNat_noWrap (by
              rw [h32]
              omega), h32]
          have hM : (j * 48).toNat = j.toNat * 48 := MathAuto.toNat_mul_eq (by
            rw [h48]
            omega)
          have hStep := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hjLt)
          rw [Nat.succ_mul] at hStep
          rw [u64_add_toNat_noWrap (by
            rw [hA, hM]
            omega), hA, hM]
        have hOjFit : (ixPtr + 32 + j * 48).toNat + 48 ≤ 2 ^ 64 := by
          have hStep := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hjLt)
          rw [Nat.succ_mul] at hStep
          omega
        have hOEq : ∀ m : Nat, m < 48 →
            mid.mem (ixPtr + 32 + j * 48 + UInt64.ofNat m) = s.mem (ixPtr + 32 + j * 48 + UInt64.ofNat m) := by
          intro m hm
          have hX := u64_add_ofNat_toNat_noWrap (a := ixPtr + 32 + j * 48) (k := m) (by omega)
          apply hFrScan.mem _
          rintro (hSt | hF)
          · omega
          · rcases hF with hQ' | hO'
            · have hDQi : (d + (BookOff.quotesBase + i * 16)).toNat = d.toNat + (16 + i.toNat * 16) := by
                rw [u64_add_toNat_noWrap (by
                  rw [hQ]
                  omega), hQ]
              have hIn := rec_imp_inSpanNat (by omega) hQ'
              unfold inSpanNat at hIn
              omega
            · have hIn := rec_imp_inSpanNat (by omega) hO'
              unfold inSpanNat at hIn
              omega
        have hM0 : mid.readU8 (ixPtr + 32 + j * 48) = s.readU8 (ixPtr + 32 + j * 48) := by
          simpa [SvmState.readU8] using hOEq 0 (by decide)
        have hM1 : mid.readU8 (ixPtr + 32 + j * 48 + 1) = s.readU8 (ixPtr + 32 + j * 48 + 1) := by
          simpa [SvmState.readU8] using hOEq 1 (by decide)
        have hU64Eq : ∀ off : UInt64, off.toNat + 8 ≤ 48 →
            mid.readU64 (ixPtr + 32 + j * 48 + off) = s.readU64 (ixPtr + 32 + j * 48 + off) := by
          intro off hoff
          apply readU64_eq_of_mem_eq
          intro m hm
          have hEq' : ixPtr + 32 + j * 48 + off + UInt64.ofNat m =
              ixPtr + 32 + j * 48 + UInt64.ofNat (off.toNat + m) := by
            apply UInt64.toNat_inj.mp
            have hA : (ixPtr + 32 + j * 48 + off).toNat = (ixPtr + 32 + j * 48).toNat + off.toNat :=
              u64_add_toNat_noWrap (by omega)
            rw [u64_add_ofNat_toNat_noWrap (by omega), hA, u64_add_ofNat_toNat_noWrap (by omega)]
            omega
          rw [hEq']
          exact hOEq (off.toNat + m) (by omega)
        have hM16 := hU64Eq 16 (by decide)
        have hM24 := hU64Eq 24 (by decide)
        have hM32 := hU64Eq 32 (by decide)
        simpa only [hM0, hM1, hM16, hM24, hM32] using hRec
    · cases hRun
  | case2 i hi =>
    intro s post _ _ hRun j hij hjk
    exact absurd (UInt64.lt_of_le_of_lt hij hjk) hi

end Percolator.Matchers.Proofs
