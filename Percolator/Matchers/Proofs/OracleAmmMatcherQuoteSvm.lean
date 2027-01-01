import Percolator.Matchers.Proofs.OracleAmmMatcherSvm
import Percolator.Matchers.Proofs.OracleAmmMatcherDslEq

/-!
# Percolator.Matchers.Proofs.OracleAmmMatcherQuoteSvm

Abstract `SvmState` verification lemma for `OracleAmmMatcher` Op 2 (`handleOracleAmmQuote`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.HandlerContract
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 1. Combined `ActFrame` & Continuation-Invariant `PostQ` for `oracleAmmQuoteBody` -/

private def quoteBodyW (d : Ptr) (x : Ptr) : Prop :=
  Rec d 32 x ∨ Rec (d + 336) 48 x ∨ Rec (d + AmmOff.slotsBase) 1472 x

private theorem qb_hdr_rec {d c x : Ptr} {k : Nat} (le : c.toNat + k ≤ 32) (h : WSpan (d + c) k x) :
    quoteBodyW d x :=
  Or.inl (off_rec le h)

private theorem qb_slot_rec {d i c x : Ptr} {k : Nat} (hi : i.toNat < 8) (le : c.toNat + k ≤ 184)
    (h : WSpan (d + AmmOff.slotsBase + i * AmmOff.slotStride + c) k x) :
    quoteBodyW d x :=
  Or.inr (Or.inr (slot_rec_amm hi le h))

local macro_rules | `(tactic| rec_span) => `(tactic| first
  | (with_reducible refine qb_hdr_rec ?_
     decide)
  | (with_reducible refine qb_slot_rec (by assumption) ?_
     decide))

private theorem rewards_Foot_W {d : Ptr} {a f e c : UInt64} :
    ActFrame (quoteBodyW d) 8 (updateAmmRewardCounters d a f e c) := by
  intro s r t hr h
  have ⟨hFr, hCfg⟩ := rewards_Foot (d := d) s r t hr h
  exact ⟨{ hFr with mem := fun x hx => hFr.mem x fun hBad => hx (by
    rcases hBad with hSt | hR
    · exact Or.inl hSt
    · exact Or.inr (Or.inr (Or.inl hR))) }, hCfg⟩

private theorem persist_Foot_W {d : Ptr} {i dc a v : UInt64} {sd : UInt8} (hi : i.toNat < 8) :
    ActFrame (quoteBodyW d) 0
      (persistAmmInvLegacy (d + AmmOff.slotsBase + i * AmmOff.slotStride) dc a v sd) := by
  intro s r t hr h
  have ⟨hFr, hCfg⟩ := persist_Foot (d := d) hi s r t hr h
  exact ⟨{ hFr with mem := fun x hx => hFr.mem x fun hBad => hx (by
    rcases hBad with hSt | hS
    · exact Or.inl hSt
    · exact Or.inr (Or.inr (Or.inr hS))) }, hCfg⟩

private theorem feed_Foot_q {W : Ptr → Prop} {a : AccountView} {k o f : Ptr} {ft : UInt8}
    {pin st : Bool} {age sl ts : UInt64} :
    ActFrame W 0 (parseOracleFeed a k o f ft pin st age sl ts) := by
  unfold parseOracleFeed scaleU128ToE6 scaleU64ToE6Ceil scaleU64ToE6 divU128By64Ceil divU128By64
  apply ActFrame.start
  case h => foot_go
  case hk => decide

private theorem oracleAmmQuoteBody_Foot {d fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64}
    {mode takerIsLong isRamping : UInt8} (hm : mSlot.toNat < 8) :
    ActFrame (quoteBodyW d) 384
      (oracleAmmQuoteBody d (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride) fData feedAcc
        reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping) := by
  unfold oracleAmmQuoteBody
  apply ActFrame.start
  case h => foot_go [pflLoop_Foot 0, clockTs_Foot, feed_Foot_q, act_mulDiv, act_mulDivCeil,
                     exitOpen_Foot, imCap_Foot, sumCorr_Foot 0 0, rewards_Foot_W,
                     persist_Foot_W hm]
  case hk => decide

/-! ### 2. Continuation-Invariant `PostQ` for Exact Return-Data Postconditions -/

private structure PostQ (Q : SvmState → Prop) (m : SolanaM Unit) : Prop where
  run : ∀ {s t}, m s = .ok () t → Q t

private theorem PostQ.bind {α : Type} {Q : SvmState → Prop} {m : SolanaM α}
    {f : α → SolanaM Unit} (hf : ∀ a, PostQ Q (f a)) : PostQ Q (m >>= f) :=
  ⟨fun h => by
    obtain ⟨a, _, _, h2⟩ := step_bind h
    exact (hf a).run h2⟩

private theorem PostQ.ite {Q : SvmState → Prop} {p : Prop} [Decidable p]
    {a b : SolanaM Unit} (ha : PostQ Q a) (hb : PostQ Q b) :
    PostQ Q (if p then a else b) :=
  ⟨fun h => by
    split at h
    · exact ha.run h
    · exact hb.run h⟩

private theorem PostQ.fail {Q : SvmState → Prop} {e : UInt64} : PostQ Q (SolanaM.fail e) :=
  ⟨fun h => by cases h⟩

private def quotePostQ (d : Ptr) (reqSeq fillQty : UInt64) (p : SvmState) : Prop :=
  p.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
  p.readU32 (d + AmmOff.status) = 0 ∧
  p.readU64 (d + AmmOff.seq) = reqSeq ∧
  0 < p.readU64 (d + AmmOff.quotesBase) ∧
  p.readU64 (d + AmmOff.quotesBase) ≤ MAX_PRICE ∧
  p.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty

open Lean Meta Elab Tactic in
elab "postq_let" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``PostQ 2 do throwError "postq_let: not a `PostQ` goal"
  let .letE n ty v b _ := tgt.appArg!.consumeMData | throwError "postq_let: no leading binding"
  let withProg (e : Expr) : Expr := mkApp tgt.appFn! e
  if ty.isForall && ty.getForallBody.isAppOf ``SolanaM then
    let spec (jp : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
      mkForallFVars xs (← mkAppM ``PostQ #[tgt.getArg! 0, (mkAppN jp xs).headBeta])
    let hv ← mkFreshExprSyntheticOpaqueMVar (← spec v)
    let hbTy ← withLocalDeclD n ty fun jp => do
      withLocalDeclD `hjp (← spec jp) fun h => mkForallFVars #[jp, h] (withProg (b.instantiate1 jp))
    let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
    g.assign (mkApp2 (← mkAppM ``id #[hb]) v hv)
    replaceMainGoal [hv.mvarId!, hb.mvarId!]
  else
    replaceMainGoal [← g.replaceTargetDefEq (withProg (b.instantiate1 v))]

open Lean Elab Tactic in
elab "postq_call" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let jp := tgt.appArg!.getAppFn
  unless tgt.isAppOfArity ``PostQ 2 && jp.isFVar do throwError "postq_call: not a join-point call"
  for d in ← getLCtx do
    let body := d.type.getForallBody
    if body.isAppOfArity ``PostQ 2 && body.appArg!.getAppFn == jp then
      evalTactic (← `(tactic| with_reducible exact $(mkIdent d.userName) ..))
      return
  throwError "postq_call: no PostQ hypothesis for this join point"

open Lean Meta Elab Tactic in
elab "postq_tail " t:term : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  unless tgt.isAppOfArity ``PostQ 2 do throwError "postq_tail: not PostQ"
  let prog := tgt.appArg!.consumeMData
  unless prog.isAppOf ``Bind.bind && (prog.getArg! 4).getAppFn.isConstOf ``updateAmmRewardCounters do
    throwError "postq_tail: not at updateAmmRewardCounters"
  evalTactic (← `(tactic| with_reducible exact $t))

private theorem quoteStores_postQ {d : Ptr} {execPrice fillQty reqSeq : UInt64}
    (hD : d.toNat + 1856 < 2 ^ 64)
    (hPos : 0 < execPrice) (hMax : execPrice ≤ MAX_PRICE) :
    PostQ (quotePostQ d reqSeq fillQty)
      (do
        storeU64 d AmmOff.quotesBase execPrice
        storeU64 d (AmmOff.quotesBase + 8) fillQty
        storeU32 d AmmOff.magic MAGIC_MRET
        storeU32 d AmmOff.status 0
        storeU64 d AmmOff.seq reqSeq) := by
  refine ⟨fun {s0 post} h => ?_⟩
  obtain ⟨_, s1, h1, h⟩ := step_bind h
  cases h1
  obtain ⟨_, s2, h2, h⟩ := step_bind h
  cases h2
  obtain ⟨_, s3, h3, h⟩ := step_bind h
  cases h3
  obtain ⟨_, s4, h4, h⟩ := step_bind h
  cases h4
  cases h
  have hOff : ∀ (o : UInt64), o.toNat ≤ 1856 → (d + o).toNat = d.toNat + o.toNat := fun o ho =>
    u64_add_toNat_noWrap (by omega)
  have hO0 := hOff AmmOff.magic (by decide)
  have hO4 := hOff AmmOff.status (by decide)
  have hO8 := hOff AmmOff.seq (by decide)
  have hO16 := hOff AmmOff.quotesBase (by decide)
  have hO24 := hOff (AmmOff.quotesBase + 8) (by decide)
  have hN0 : AmmOff.magic.toNat = 0 := rfl
  have hN4 : AmmOff.status.toNat = 4 := rfl
  have hN8 : AmmOff.seq.toNat = 8 := rfl
  have hN16 : AmmOff.quotesBase.toNat = 16 := rfl
  have hN24 : (AmmOff.quotesBase + 8).toNat = 24 := rfl
  let t1 := s0.writeU64 (d + AmmOff.quotesBase) execPrice
  let t2 := t1.writeU64 (d + (AmmOff.quotesBase + 8)) fillQty
  let t3 := t2.writeU32 (d + AmmOff.magic) MAGIC_MRET
  let t4 := t3.writeU32 (d + AmmOff.status) 0
  let t5 := t4.writeU64 (d + AmmOff.seq) reqSeq
  have hPriceEq : t5.readU64 (d + AmmOff.quotesBase) = execPrice := by
    have hEq : t5.readU64 (d + AmmOff.quotesBase) = t1.readU64 (d + AmmOff.quotesBase) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.quotesBase) (k := k) (by omega)
      have hA1 : (d + AmmOff.seq).toNat + 8 ≤ 2 ^ 64 := by omega
      have hB1 : (d + AmmOff.quotesBase + UInt64.ofNat k).toNat < (d + AmmOff.seq).toNat ∨
          (d + AmmOff.seq).toNat + 8 ≤ (d + AmmOff.quotesBase + UInt64.ofNat k).toNat := by omega
      have hA2 : (d + AmmOff.status).toNat + 4 ≤ 2 ^ 64 := by omega
      have hB2 : (d + AmmOff.quotesBase + UInt64.ofNat k).toNat < (d + AmmOff.status).toNat ∨
          (d + AmmOff.status).toNat + 4 ≤ (d + AmmOff.quotesBase + UInt64.ofNat k).toNat := by omega
      have hA3 : (d + AmmOff.magic).toNat + 4 ≤ 2 ^ 64 := by omega
      have hB3 : (d + AmmOff.quotesBase + UInt64.ofNat k).toNat < (d + AmmOff.magic).toNat ∨
          (d + AmmOff.magic).toNat + 4 ≤ (d + AmmOff.quotesBase + UInt64.ofNat k).toNat := by omega
      have hA4 : (d + (AmmOff.quotesBase + 8)).toNat + 8 ≤ 2 ^ 64 := by omega
      have hB4 : (d + AmmOff.quotesBase + UInt64.ofNat k).toNat < (d + (AmmOff.quotesBase + 8)).toNat ∨
          (d + (AmmOff.quotesBase + 8)).toNat + 8 ≤
            (d + AmmOff.quotesBase + UInt64.ofNat k).toNat := by omega
      exact (writeU64_mem_outside hA1 hB1).trans <|
        (writeU32_mem_outside' hA2 hB2).trans <|
        (writeU32_mem_outside' hA3 hB3).trans <|
        writeU64_mem_outside hA4 hB4
    exact hEq.trans (SvmState.readU64_writeU64_same s0 (d + AmmOff.quotesBase) execPrice)
  have hQtyEq : t5.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty := by
    have hEq : t5.readU64 (d + (AmmOff.quotesBase + 8)) = t2.readU64 (d + (AmmOff.quotesBase + 8)) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hX := u64_add_ofNat_toNat_noWrap (a := d + (AmmOff.quotesBase + 8)) (k := k) (by omega)
      have hA1 : (d + AmmOff.seq).toNat + 8 ≤ 2 ^ 64 := by omega
      have hB1 : (d + (AmmOff.quotesBase + 8) + UInt64.ofNat k).toNat < (d + AmmOff.seq).toNat ∨
          (d + AmmOff.seq).toNat + 8 ≤
            (d + (AmmOff.quotesBase + 8) + UInt64.ofNat k).toNat := by omega
      have hA2 : (d + AmmOff.status).toNat + 4 ≤ 2 ^ 64 := by omega
      have hB2 : (d + (AmmOff.quotesBase + 8) + UInt64.ofNat k).toNat < (d + AmmOff.status).toNat ∨
          (d + AmmOff.status).toNat + 4 ≤
            (d + (AmmOff.quotesBase + 8) + UInt64.ofNat k).toNat := by omega
      have hA3 : (d + AmmOff.magic).toNat + 4 ≤ 2 ^ 64 := by omega
      have hB3 : (d + (AmmOff.quotesBase + 8) + UInt64.ofNat k).toNat < (d + AmmOff.magic).toNat ∨
          (d + AmmOff.magic).toNat + 4 ≤
            (d + (AmmOff.quotesBase + 8) + UInt64.ofNat k).toNat := by omega
      exact (writeU64_mem_outside hA1 hB1).trans <|
        (writeU32_mem_outside' hA2 hB2).trans <|
        writeU32_mem_outside' hA3 hB3
    exact hEq.trans (SvmState.readU64_writeU64_same t1 (d + (AmmOff.quotesBase + 8)) fillQty)
  refine ⟨?_, ?_, SvmState.readU64_writeU64_same t4 (d + AmmOff.seq) reqSeq,
    hPriceEq.symm ▸ hPos, hPriceEq.symm ▸ hMax, hQtyEq⟩
  · have hEq : t5.readU32 (d + AmmOff.magic) = t3.readU32 (d + AmmOff.magic) := by
      apply readU32_eq_of_mem_eq
      intro k hk
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.magic) (k := k) (by omega)
      have hA1 : (d + AmmOff.seq).toNat + 8 ≤ 2 ^ 64 := by omega
      have hB1 : (d + AmmOff.magic + UInt64.ofNat k).toNat < (d + AmmOff.seq).toNat ∨
          (d + AmmOff.seq).toNat + 8 ≤ (d + AmmOff.magic + UInt64.ofNat k).toNat := by omega
      have hA2 : (d + AmmOff.status).toNat + 4 ≤ 2 ^ 64 := by omega
      have hB2 : (d + AmmOff.magic + UInt64.ofNat k).toNat < (d + AmmOff.status).toNat ∨
          (d + AmmOff.status).toNat + 4 ≤ (d + AmmOff.magic + UInt64.ofNat k).toNat := by omega
      exact (writeU64_mem_outside hA1 hB1).trans (writeU32_mem_outside' hA2 hB2)
    exact hEq.trans (readU32_writeU32_same t2 (d + AmmOff.magic) MAGIC_MRET)
  · have hEq : t5.readU32 (d + AmmOff.status) = t4.readU32 (d + AmmOff.status) := by
      apply readU32_eq_of_mem_eq
      intro k hk
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.status) (k := k) (by omega)
      have hA1 : (d + AmmOff.seq).toNat + 8 ≤ 2 ^ 64 := by omega
      have hB1 : (d + AmmOff.status + UInt64.ofNat k).toNat < (d + AmmOff.seq).toNat ∨
          (d + AmmOff.seq).toNat + 8 ≤ (d + AmmOff.status + UInt64.ofNat k).toNat := by omega
      exact writeU64_mem_outside hA1 hB1
    exact hEq.trans (readU32_writeU32_same t3 (d + AmmOff.status) 0)

private theorem quoteTail_postQ {d sPtr : Ptr}
    {authMag cntMag feedP lpEquity curSlot execPrice decaySlots ammInv prevSlot dt
     curVol curFlow fillQty reqSeq : UInt64} {ammSide : UInt8}
    (hD : d.toNat + 1856 < 2 ^ 64) :
    PostQ (quotePostQ d reqSeq fillQty)
      (do
        updateAmmRewardCounters d cntMag feedP lpEquity curSlot
        SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams
        persistAmmInvLegacy sPtr decaySlots authMag ammInv ammSide
        if decaySlots > 0 && authMag > 0 then do
          storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
          storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
          storeU32 sPtr AmmSlotOff.volEwmaBps curVol.toUInt32
          storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
          storeU64 sPtr AmmSlotOff.lastAmmInv ammInv
          storeU8 sPtr AmmSlotOff.lastAmmSide ammSide
        else if decaySlots > 0 && prevSlot == 0 then
          storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
        else if decaySlots > 0 && dt >= decaySlots then do
          storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
          storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
          storeU32 sPtr AmmSlotOff.volEwmaBps 0
          storeU32 sPtr AmmSlotOff.flowEwmaBiased FLOW_ZERO.toUInt32
        storeU64 d AmmOff.quotesBase execPrice
        storeU64 d (AmmOff.quotesBase + 8) fillQty
        storeU32 d AmmOff.magic MAGIC_MRET
        storeU32 d AmmOff.status 0
        storeU64 d AmmOff.seq reqSeq) := by
  refine ⟨fun {s0 post} h => ?_⟩
  obtain ⟨_, s1, _, h⟩ := step_bind h
  obtain ⟨_, s2, hReq, h⟩ := step_bind h
  have ⟨hPos, hMax⟩ : 0 < execPrice ∧ execPrice ≤ MAX_PRICE := by
    unfold SolanaM.require at hReq
    split at hReq
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨hb.1, hb.2⟩
    · cases hReq
  obtain ⟨_, s3, _, h⟩ := step_bind h
  have hQ : PostQ (quotePostQ d reqSeq fillQty) (do
      storeU64 d AmmOff.quotesBase execPrice
      storeU64 d (AmmOff.quotesBase + 8) fillQty
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.seq reqSeq) :=
    quoteStores_postQ (d := d) (execPrice := execPrice) (fillQty := fillQty)
      (reqSeq := reqSeq) hD hPos hMax
  revert h
  suffices hPQ : PostQ (quotePostQ d reqSeq fillQty) _ from fun h => hPQ.run h
  repeat' first
    | with_reducible intro _
    | with_reducible exact hQ
    | postq_let
    | postq_call
    | with_reducible apply PostQ.bind
    | with_reducible apply PostQ.ite
    | with_reducible exact PostQ.fail

private structure PostR (P : SvmState → Prop) (Q : SvmState → Prop) (m : SolanaM Unit) : Prop where
  run : ∀ {s t}, P s → m s = .ok () t → Q t

private theorem PostR.of_ro {α : Type} {P Q : SvmState → Prop} {m : SolanaM α}
    {f : α → SolanaM Unit} (hm : ReadOnly m) (hf : ∀ a, PostR P Q (f a)) :
    PostR P Q (m >>= f) :=
  ⟨fun hP h => by
    obtain ⟨a, mid, h1, h2⟩ := step_bind h
    rw [hm h1] at h2
    exact (hf a).run hP h2⟩

private theorem PostR.ite {P Q : SvmState → Prop} {p : Prop} [Decidable p]
    {a b : SolanaM Unit} (ha : PostR P Q a) (hb : PostR P Q b) :
    PostR P Q (if p then a else b) :=
  ⟨fun hP h => by
    split at h
    · exact ha.run hP h
    · exact hb.run hP h⟩

private theorem PostR.of_step {α : Type} {P P' Q : SvmState → Prop} {m : SolanaM α}
    {f : α → SolanaM Unit}
    (hm : ∀ {s a mid}, P s → m s = .ok a mid → P' mid)
    (hf : ∀ a, PostR P' Q (f a)) :
    PostR P Q (m >>= f) :=
  ⟨fun hP h => by
    obtain ⟨a, mid, h1, h2⟩ := step_bind h
    exact (hf a).run (hm hP h1) h2⟩

private theorem PostR.of_step_prop {α : Type} {P P' Q : SvmState → Prop} {R : Prop} {m : SolanaM α}
    {f : α → SolanaM Unit}
    (hm : ∀ {s a mid}, P s → m s = .ok a mid → P' mid ∧ R)
    (hf : R → ∀ a, PostR P' Q (f a)) :
    PostR P Q (m >>= f) :=
  ⟨fun hP h => by
    obtain ⟨a, mid, h1, h2⟩ := step_bind h
    obtain ⟨hP', hR⟩ := hm hP h1
    exact (hf hR a).run hP' h2⟩

private theorem PostR.of_loadU64_off_to_postQ {P Q : SvmState → Prop} {p off : Ptr} {v0 : UInt64}
    {f : UInt64 → SolanaM Unit}
    (hLoad : ∀ {s}, P s → s.readU64 (p + off) = v0)
    (hf : PostQ Q (f v0)) :
    PostR P Q (loadU64 p off >>= f) :=
  ⟨fun hP h => by
    obtain ⟨a, mid, h1, h2⟩ := step_bind h
    cases h1
    rw [hLoad hP] at h2
    exact hf.run h2⟩

private theorem readOnly_checkedAdd64 (a b : UInt64) : ReadOnly (checkedAdd64 a b) := by
  intro s r t h
  unfold checkedAdd64 at h
  obtain ⟨_, mid, h1, h2⟩ := step_bind h
  rw [ReadOnly.require _ _ h1] at h2
  exact ((pure_ok_iff ..).mp h2).2

private theorem fillQty_bounds (maxQty maxFill ammInv : UInt64) (isReducing : Bool) :
    let rawFill := if maxQty < maxFill then maxQty else maxFill
    let fillQty := if isReducing && rawFill > ammInv then ammInv else rawFill
    fillQty ≤ maxQty ∧ fillQty ≤ maxFill := by
  dsimp only
  have hRaw1 : (if maxQty < maxFill then maxQty else maxFill) ≤ maxQty := by
    by_cases h : maxQty < maxFill
    · simp only [h, ↓reduceIte]
      exact UInt64.le_refl _
    · simp only [h, ↓reduceIte]
      exact UInt64.le_iff_toNat_le.mpr (by
        have hN : ¬ maxQty.toNat < maxFill.toNat := fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)
        omega)
  have hRaw2 : (if maxQty < maxFill then maxQty else maxFill) ≤ maxFill := by
    by_cases h : maxQty < maxFill
    · simp only [h, ↓reduceIte]
      exact UInt64.le_of_lt h
    · simp only [h, ↓reduceIte]
      exact UInt64.le_refl _
  by_cases hC : (isReducing && decide ((if maxQty < maxFill then maxQty else maxFill) > ammInv)) = true
  · simp only [hC, ↓reduceIte]
    have hGt : ammInv < if maxQty < maxFill then maxQty else maxFill :=
      decide_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hC).2
    exact ⟨UInt64.le_trans (UInt64.le_of_lt hGt) hRaw1, UInt64.le_trans (UInt64.le_of_lt hGt) hRaw2⟩
  · simp only [hC]
    exact ⟨hRaw1, hRaw2⟩

open Lean Meta Elab Tactic in
elab "postr_let" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``PostR 3 do throwError "postr_let: not a `PostR` goal"
  let .letE n ty v b _ := tgt.appArg!.consumeMData | throwError "postr_let: no leading binding"
  let withProg (e : Expr) : Expr := mkApp tgt.appFn! e
  if ty.isForall && ty.getForallBody.isAppOf ``SolanaM then
    let spec (jp : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
      mkForallFVars xs (← mkAppM ``PostR #[tgt.getArg! 0, tgt.getArg! 1, (mkAppN jp xs).headBeta])
    let hv ← mkFreshExprSyntheticOpaqueMVar (← spec v)
    let hbTy ← withLocalDeclD n ty fun jp => do
      withLocalDeclD `hjp (← spec jp) fun h => mkForallFVars #[jp, h] (withProg (b.instantiate1 jp))
    let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
    g.assign (mkApp2 (← mkAppM ``id #[hb]) v hv)
    replaceMainGoal [hv.mvarId!, hb.mvarId!]
  else
    replaceMainGoal [← g.replaceTargetDefEq (withProg (b.instantiate1 v))]

open Lean Elab Tactic in
elab "postr_call" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let jp := tgt.appArg!.getAppFn
  unless tgt.isAppOfArity ``PostR 3 && jp.isFVar do throwError "postr_call: not a join-point call"
  for d in ← getLCtx do
    let body := d.type.getForallBody
    if body.isAppOfArity ``PostR 3 && body.appArg!.getAppFn == jp then
      evalTactic (← `(tactic| with_reducible exact $(mkIdent d.userName) ..))
      return
  throwError "postr_call: no PostR hypothesis for this join point"

private def quotePostQBound (d : Ptr) (reqSeq maxQty maxFill : UInt64) (p : SvmState) : Prop :=
  p.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
  p.readU32 (d + AmmOff.status) = 0 ∧
  p.readU64 (d + AmmOff.seq) = reqSeq ∧
  0 < p.readU64 (d + AmmOff.quotesBase) ∧
  p.readU64 (d + AmmOff.quotesBase) ≤ MAX_PRICE ∧
  p.readU64 (d + (AmmOff.quotesBase + 8)) ≤ maxQty ∧
  p.readU64 (d + (AmmOff.quotesBase + 8)) ≤ maxFill

private theorem quoteTail_postQBound {d sPtr : Ptr}
    {authMag cntMag feedP lpEquity curSlot execPrice decaySlots ammInv prevSlot dt
     curVol curFlow maxQty maxFill reqSeq : UInt64} {ammSide : UInt8} {isReducing : Bool}
    (hD : d.toNat + 1856 < 2 ^ 64) :
    let rawFill := if maxQty < maxFill then maxQty else maxFill
    let fillQty := if isReducing && rawFill > ammInv then ammInv else rawFill
    PostQ (quotePostQBound d reqSeq maxQty maxFill)
      (do
        updateAmmRewardCounters d cntMag feedP lpEquity curSlot
        SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams
        persistAmmInvLegacy sPtr decaySlots authMag ammInv ammSide
        if decaySlots > 0 && authMag > 0 then do
          storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
          storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
          storeU32 sPtr AmmSlotOff.volEwmaBps curVol.toUInt32
          storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
          storeU64 sPtr AmmSlotOff.lastAmmInv ammInv
          storeU8 sPtr AmmSlotOff.lastAmmSide ammSide
        else if decaySlots > 0 && prevSlot == 0 then
          storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
        else if decaySlots > 0 && dt >= decaySlots then do
          storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
          storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
          storeU32 sPtr AmmSlotOff.volEwmaBps 0
          storeU32 sPtr AmmSlotOff.flowEwmaBiased FLOW_ZERO.toUInt32
        storeU64 d AmmOff.quotesBase execPrice
        storeU64 d (AmmOff.quotesBase + 8) fillQty
        storeU32 d AmmOff.magic MAGIC_MRET
        storeU32 d AmmOff.status 0
        storeU64 d AmmOff.seq reqSeq) := by
  dsimp only
  have ⟨hF1, hF2⟩ := fillQty_bounds maxQty maxFill ammInv isReducing
  refine ⟨fun h => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (quoteTail_postQ hD).run h
  exact ⟨h1, h2, h3, h4, h5, h6.symm ▸ hF1, h6.symm ▸ hF2⟩

private theorem oracleAmmQuoteBody_postR
    {d fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64}
    {mode takerIsLong isRamping : UInt8}
    {fk0 fo0 sfa0 sfo0 : Pubkey} {mf0 : UInt64}
    (hm : mSlot.toNat < 8)
    (hD : d.toNat + 1856 < 2 ^ 64)
    (hDLo : ACC_MEM_LO.toNat ≤ d.toNat)
    (hFeedKLo : STACK_MEM_HI.toNat ≤ (keyPtr feedAcc).toNat)
    (hFeedKNW : (keyPtr feedAcc).toNat + 32 ≤ 2 ^ 64)
    (hFeedOLo : STACK_MEM_HI.toNat ≤ (ownerPtr feedAcc).toNat)
    (hFeedONW : (ownerPtr feedAcc).toNat + 32 ≤ 2 ^ 64) :
    let sPtr := d + AmmOff.slotsBase + mSlot * AmmOff.slotStride
    PostR
      (fun s => 384 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        readPubkey s (keyPtr feedAcc) = fk0 ∧ readPubkey s (ownerPtr feedAcc) = fo0 ∧
        readPubkey s (sPtr + AmmSlotOff.feedAccount) = sfa0 ∧
        readPubkey s (sPtr + AmmSlotOff.feedOwner) = sfo0 ∧
        s.readU64 (sPtr + AmmSlotOff.maxFillQty) = mf0)
      (fun post => fk0 = sfa0 ∧ fo0 = sfo0 ∧ quotePostQBound d reqSeq maxQty mf0 post)
      (oracleAmmQuoteBody d sPtr fData feedAcc
        reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping) := by
  dsimp only
  let sPtr := d + AmmOff.slotsBase + mSlot * AmmOff.slotStride
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSPtrNat : sPtr.toNat = d.toNat + 384 + mSlot.toNat * 184 := by
    have h384 : AmmOff.slotsBase.toNat = 384 := rfl
    have h184 : AmmOff.slotStride.toNat = 184 := rfl
    have hA1 : (d + AmmOff.slotsBase).toNat = d.toNat + 384 := by
      rw [u64_add_toNat_noWrap (by
        rw [h384]
        omega), h384]
    have hMul : (mSlot * AmmOff.slotStride).toNat = mSlot.toNat * 184 := by
      rw [UInt64.toNat_mul, h184, Nat.mod_eq_of_lt (by omega)]
    change (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [hA1, hMul]
      omega), hA1, hMul]
  have hMemAbove : ∀ {a b : SvmState},
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → b.mem x = a.mem x) →
      readPubkey b (keyPtr feedAcc) = readPubkey a (keyPtr feedAcc) ∧
      readPubkey b (ownerPtr feedAcc) = readPubkey a (ownerPtr feedAcc) ∧
      readPubkey b (sPtr + AmmSlotOff.feedAccount) = readPubkey a (sPtr + AmmSlotOff.feedAccount) ∧
      readPubkey b (sPtr + AmmSlotOff.feedOwner) = readPubkey a (sPtr + AmmSlotOff.feedOwner) ∧
      b.readU64 (sPtr + AmmSlotOff.maxFillQty) = a.readU64 (sPtr + AmmSlotOff.maxFillQty) := by
    intro a b hAb
    have hFA : AmmSlotOff.feedAccount.toNat + 32 ≤ 184 := by decide
    have hFO : AmmSlotOff.feedOwner.toNat + 32 ≤ 184 := by decide
    have hMF : AmmSlotOff.maxFillQty.toNat + 8 ≤ 184 := by decide
    have hA1 : (sPtr + AmmSlotOff.feedAccount).toNat = sPtr.toNat + AmmSlotOff.feedAccount.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hA2 : (sPtr + AmmSlotOff.feedOwner).toNat = sPtr.toNat + AmmSlotOff.feedOwner.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hA3 : (sPtr + AmmSlotOff.maxFillQty).toNat = sPtr.toNat + AmmSlotOff.maxFillQty.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply readPubkey_eq_of_memEqRange hFeedKNW
      intro x hx
      have ⟨hxLo, _⟩ : (keyPtr feedAcc).toNat ≤ x.toNat ∧ x.toNat < (keyPtr feedAcc).toNat + 32 := hx
      exact hAb x (by omega)
    · apply readPubkey_eq_of_memEqRange hFeedONW
      intro x hx
      have ⟨hxLo, _⟩ : (ownerPtr feedAcc).toNat ≤ x.toNat ∧ x.toNat < (ownerPtr feedAcc).toNat + 32 := hx
      exact hAb x (by omega)
    · apply readPubkey_eq_of_memEqRange (by omega)
      intro x hx
      have ⟨hxLo, _⟩ : (sPtr + AmmSlotOff.feedAccount).toNat ≤ x.toNat ∧
          x.toNat < (sPtr + AmmSlotOff.feedAccount).toNat + 32 := hx
      exact hAb x (by omega)
    · apply readPubkey_eq_of_memEqRange (by omega)
      intro x hx
      have ⟨hxLo, _⟩ : (sPtr + AmmSlotOff.feedOwner).toNat ≤ x.toNat ∧
          x.toNat < (sPtr + AmmSlotOff.feedOwner).toNat + 32 := hx
      exact hAb x (by omega)
    · apply readU64_eq_of_mem_eq
      intro k hk
      have hX := u64_add_ofNat_toNat_noWrap (a := sPtr + AmmSlotOff.maxFillQty) (k := k) (by omega)
      exact hAb _ (by omega)
  unfold oracleAmmQuoteBody
  apply PostR.of_ro (findPflLegSlotLoop_readOnly fData mid 0)
  intro ammSlot
  postr_let
  · intro ammSide
    postr_let
    · intro ammInv
      apply PostR.of_ro (ReadOnly.loadU64 _ _)
      intro lpIm
      apply PostR.of_ro (ReadOnly.loadU16 _ _)
      intro slotImBps16
      postr_let
      apply PostR.of_ro (ReadOnly.loadU64 _ _)
      intro slotMinMm
      apply PostR.of_ro (ReadOnly.loadU64 _ _)
      intro cap
      apply PostR.of_ro (ReadOnly.loadU64 _ _)
      intro lmm
      apply PostR.of_ro (readOnly_checkedAdd64 _ _)
      intro lpEquity
      apply PostR.of_step (P' := fun s =>
        344 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        readPubkey s (keyPtr feedAcc) = fk0 ∧ readPubkey s (ownerPtr feedAcc) = fo0 ∧
        readPubkey s (sPtr + AmmSlotOff.feedAccount) = sfa0 ∧
        readPubkey s (sPtr + AmmSlotOff.feedOwner) = sfo0 ∧
        s.readU64 (sPtr + AmmSlotOff.maxFillQty) = mf0)
      · intro s a mid ⟨hLo, hHi, h1, h2, h3, h4, h5⟩ hClk
        have ⟨hFr, hSt⟩ := of_act (clockTs_Foot (W := fun _ => False)) (by omega) hClk
        have hAb : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → mid.mem x = s.mem x := fun x hx =>
          hFr.1 x fun hB => by
            rcases hB with hS | hF
            · omega
            · exact False.elim hF
        obtain ⟨e1, e2, e3, e4, e5⟩ := hMemAbove hAb
        exact ⟨by
          have := hSt.1
          omega, Nat.le_trans hSt.2 hHi,
          e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4, e5.trans h5⟩
      · rintro ⟨curSlot, curTs⟩
        apply PostR.of_ro (ReadOnly.loadU8 _ _)
        intro feedType
        apply PostR.of_ro (ReadOnly.loadU8 _ _)
        intro flags
        apply PostR.of_ro (ReadOnly.loadU64 _ _)
        intro maxFeedAge
        apply PostR.of_ro (ReadOnly.loadU64 _ _)
        intro maxConfBps
        apply PostR.of_step_prop (P' := fun s =>
          344 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
          s.readU64 (sPtr + AmmSlotOff.maxFillQty) = mf0)
          (R := fk0 = sfa0 ∧ fo0 = sfo0)
        · intro s a mid ⟨hLo, hHi, h1, h2, h3, h4, h5⟩ hFeed
          obtain ⟨hFr, hSt, hFK, hFO⟩ := parseOracleFeed_spec hFeed
          have hAb : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → mid.mem x = s.mem x := fun x hx =>
            hFr.1 x fun hB => by
              rcases hB with hS | hF
              · omega
              · exact False.elim hF
          obtain ⟨_, _, _, _, e5⟩ := hMemAbove hAb
          exact ⟨⟨by
            have := hSt.1
            omega, Nat.le_trans hSt.2 hHi, e5.trans h5⟩,
            ⟨h1.symm.trans (hFK.trans h3), h2.symm.trans (hFO.trans h4)⟩⟩
        · rintro ⟨hFK0, hFO0⟩ ⟨feedP, feedC⟩
          apply PostR.of_step (P' := fun s => s.readU64 (sPtr + AmmSlotOff.maxFillQty) = mf0)
          · intro s a mid ⟨hLo, hHi, h5⟩ hMul
            have ⟨hFr, _⟩ := of_act (act_mulDiv (W := fun _ => False)) (by omega) hMul
            have hAb : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → mid.mem x = s.mem x := fun x hx =>
              hFr.1 x fun hB => by
                rcases hB with hS | hF
                · omega
                · exact False.elim hF
            exact (hMemAbove hAb).2.2.2.2.trans h5
          · intro maxC
            apply PostR.of_ro (ReadOnly.require _ _)
            intro _
            postr_let
            postr_let
            apply PostR.of_loadU64_off_to_postQ (v0 := mf0) (fun h => h)
            suffices hPQ : PostQ (quotePostQBound d reqSeq maxQty mf0) _ from
              ⟨fun h => ⟨hFK0, hFO0, hPQ.run h⟩⟩
            repeat' first
              | with_reducible intro _
              | postq_tail (quoteTail_postQBound hD)
              | postq_let
              | postq_call
              | with_reducible apply PostQ.bind
              | with_reducible apply PostQ.ite
              | with_reducible exact PostQ.fail
    · intro jp hjp
      apply PostR.ite
      · apply PostR.of_ro (ReadOnly.loadU64 _ _)
        intro v
        exact hjp v
      · exact hjp 0
  · intro jp hjp
    apply PostR.ite
    · apply PostR.of_ro (ReadOnly.loadU8 _ _)
      intro v
      exact hjp v
    · exact hjp SIDE_FLAT

private theorem oracleAmmQuoteBody_svm
    {d fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64}
    {mode takerIsLong isRamping : UInt8}
    {s post : SvmState}
    (hm : mSlot.toNat < 8)
    (hD : d.toNat + 1856 < 2 ^ 64)
    (hDLo : ACC_MEM_LO.toNat ≤ d.toNat)
    (hFeedKLo : STACK_MEM_HI.toNat ≤ (keyPtr feedAcc).toNat)
    (hFeedKNW : (keyPtr feedAcc).toNat + 32 ≤ 2 ^ 64)
    (hFeedOLo : STACK_MEM_HI.toNat ≤ (ownerPtr feedAcc).toNat)
    (hFeedONW : (ownerPtr feedAcc).toNat + 32 ≤ 2 ^ 64)
    (hLo : 384 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : oracleAmmQuoteBody d (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride) fData feedAcc
      reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () post) :
    let sPtr := d + AmmOff.slotsBase + mSlot * AmmOff.slotStride
    readPubkey s (keyPtr feedAcc) = readPubkey s (sPtr + AmmSlotOff.feedAccount) ∧
    readPubkey s (ownerPtr feedAcc) = readPubkey s (sPtr + AmmSlotOff.feedOwner) ∧
    post.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
    post.readU32 (d + AmmOff.status) = 0 ∧
    post.readU64 (d + AmmOff.seq) = reqSeq ∧
    0 < post.readU64 (d + AmmOff.quotesBase) ∧
    post.readU64 (d + AmmOff.quotesBase) ≤ MAX_PRICE ∧
    post.readU64 (d + (AmmOff.quotesBase + 8)) ≤ maxQty ∧
    post.readU64 (d + (AmmOff.quotesBase + 8)) ≤ s.readU64 (sPtr + AmmSlotOff.maxFillQty) ∧
    (∀ x : Ptr, d.toNat + 32 ≤ x.toNat → x.toNat < d.toNat + 336 → post.mem x = s.mem x) ∧
    MemStackOr s post (inSpanNat d 1856) := by
  dsimp only
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hOff : ∀ (o : UInt64), o.toNat ≤ 1856 → (d + o).toNat = d.toNat + o.toNat := fun o ho =>
    u64_add_toNat_noWrap (by omega)
  have ⟨hBodyFr, _⟩ := of_act (oracleAmmQuoteBody_Foot (d := d) hm) hLo hOk
  have hMidPres : ∀ x : Ptr, d.toNat + 32 ≤ x.toNat → x.toNat < d.toNat + 336 → post.mem x = s.mem x := by
    intro x hxLo hxHi
    apply hBodyFr.1 x
    intro hBad
    rcases hBad with hSt | hHdr | hRew | hSl
    · omega
    · have ⟨ha, hb⟩ := rec_imp_inSpanNat (by omega) hHdr
      omega
    · have hO := hOff 336 (by decide)
      have h336 : (336 : UInt64).toNat = 336 := rfl
      have ⟨ha, hb⟩ := rec_imp_inSpanNat (by omega) hRew
      omega
    · have hO := hOff AmmOff.slotsBase (by decide)
      have hN : AmmOff.slotsBase.toNat = 384 := rfl
      have ⟨ha, hb⟩ := rec_imp_inSpanNat (by omega) hSl
      omega
  have hFrame : MemStackOr s post (inSpanNat d 1856) := by
    intro x hx
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hOut : ¬ inSpanNat d 1856 x := fun h => hx (Or.inr h)
    apply hBodyFr.1 x
    intro hBad
    rcases hBad with hSt | hHdr | hRew | hSl
    · omega
    · have ⟨ha, hb⟩ := rec_imp_inSpanNat (by omega) hHdr
      exact hOut ⟨by omega, by omega⟩
    · have hO := hOff 336 (by decide)
      have h336 : (336 : UInt64).toNat = 336 := rfl
      have ⟨ha, hb⟩ := rec_imp_inSpanNat (by omega) hRew
      exact hOut ⟨by omega, by omega⟩
    · have hO := hOff AmmOff.slotsBase (by decide)
      have hN : AmmOff.slotsBase.toNat = 384 := rfl
      have ⟨ha, hb⟩ := rec_imp_inSpanNat (by omega) hSl
      exact hOut ⟨by omega, by omega⟩
  obtain ⟨hFK, hFO, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (oracleAmmQuoteBody_postR hm hD hDLo hFeedKLo hFeedKNW hFeedOLo hFeedONW).run
      ⟨hLo, hHi, rfl, rfl, rfl, rfl, rfl⟩ hOk
  exact ⟨hFK, hFO, h1, h2, h3, h4, h5, h6, h7, hMidPres, hFrame⟩

theorem quoteOracleAmm_svm
    {input : Ptr} {s post : SvmState} {ctx feedAcc lpPfl : Ptr}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict3 input PErr.aliasedAccounts s =
      .ok (ctx, feedAcc, lpPfl, ix, progId) s)
    (hOk : handleOracleAmmQuote input s = .ok () post)
    (hCtx : ctx.toNat + 88 + 1856 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hFeedKLo : STACK_MEM_HI.toNat ≤ (keyPtr feedAcc).toNat)
    (hFeedKNW : (keyPtr feedAcc).toNat + 32 ≤ 2 ^ 64)
    (hFeedOLo : STACK_MEM_HI.toNat ≤ (ownerPtr feedAcc).toNat)
    (hFeedONW : (ownerPtr feedAcc).toNat + 32 ≤ 2 ^ 64)
    (hLo : 384 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    let d := dataPtr ctx
    let oPtr := ix.ptr + 32
    let mode := s.readU8 oPtr
    let mid := s.readU64 (oPtr + 8)
    let maxQty := s.readU64 (oPtr + 16)
    let markP := s.readU64 (oPtr + 32)
    ∃ mSlot : UInt64,
      let sPtr := d + AmmOff.slotsBase + mSlot * AmmOff.slotStride
      80 ≤ ix.len.toNat ∧
      s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = AmmOff.size ∧
      s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      s.readU8 (ix.ptr + 1) = 1 ∧
      (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty ∧ 0 < markP ∧
      1 ≤ (s.readU8 (d + AmmOff.allowedCount)).toNat ∧
      (s.readU8 (d + AmmOff.allowedCount)).toNat ≤ MAX_LEGS.toNat ∧
      mSlot.toNat < (s.readU8 (d + AmmOff.allowedCount)).toNat ∧
      s.readU64 (d + (AmmOff.allowedMarkets + mSlot * 8)) = mid ∧
      readPubkey s (ownerPtr lpPfl) = readPubkey s (d + AmmOff.percolatorProg) ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
      readPubkey s (dataPtr lpPfl + PflOff.dex) = readPubkey s (d + AmmOff.dex) ∧
      readPubkey s (dataPtr lpPfl + PflOff.matcherCtx) = readPubkey s (keyPtr ctx) ∧
      readPubkey s (keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
      readPubkey s (keyPtr feedAcc) = readPubkey s (sPtr + AmmSlotOff.feedAccount) ∧
      readPubkey s (ownerPtr feedAcc) = readPubkey s (sPtr + AmmSlotOff.feedOwner) ∧
      post.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      post.readU32 (d + AmmOff.status) = 0 ∧
      post.readU64 (d + AmmOff.seq) = s.readU64 (ix.ptr + 24) ∧
      0 < post.readU64 (d + AmmOff.quotesBase) ∧
      post.readU64 (d + AmmOff.quotesBase) ≤ MAX_PRICE ∧
      post.readU64 (d + (AmmOff.quotesBase + 8)) ≤ maxQty ∧
      post.readU64 (d + (AmmOff.quotesBase + 8)) ≤ s.readU64 (sPtr + AmmSlotOff.maxFillQty) ∧
      (∀ x : Ptr, d.toNat + 32 ≤ x.toNat → x.toNat < d.toNat + 336 → post.mem x = s.mem x) ∧
      MemStackOr s post (inSpanNat d 1856) ∧
      oracleAmmQuoteBody d sPtr (dataPtr lpPfl) feedAcc (s.readU64 (ix.ptr + 24)) mid maxQty markP
        (s.readU64 (oPtr + 40)) mSlot (s.readU8 (d + AmmOff.allowedCount)).toUInt64
        mode (s.readU8 (oPtr + 1)) (s.readU8 (oPtr + 2)) s = .ok () post := by
  dsimp only
  let d := dataPtr ctx
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : d.toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  have hD88' : (dataPtr ctx).toNat = ctx.toNat + 88 := hD88
  rw [handleOracleAmmQuote_eq] at hOk
  unfold handleOracleAmmQuoteRef at hOk
  obtain ⟨⟨ctx', feed', lp', ix', progId'⟩, s0, hP, hOk⟩ := step_bind hOk
  cases hParse.symm.trans hP
  obtain ⟨_, sR1, hR1, hOk⟩ := step_bind hOk
  have hS_hR1 := ReadOnly.require _ _ hR1
  rw [hS_hR1] at hR1 hOk
  have hIx80 : 80 ≤ ix.len.toNat := by
    unfold SolanaM.require at hR1
    split at hR1
    · rename_i hb
      have h80 : (80 : UInt64).toNat = 80 := rfl
      have := UInt64.le_iff_toNat_le.mp (decide_eq_true_iff.mp hb)
      omega
    · cases hR1
  obtain ⟨vWr, s1, h1, hOk⟩ := step_bind hOk
  cases h1
  obtain ⟨_, sR2, hR2, hOk⟩ := step_bind hOk
  have hS_hR2 := ReadOnly.require _ _ hR2
  rw [hS_hR2] at hR2 hOk
  have hWr : s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 := by
    unfold SolanaM.require at hR2
    split at hR2
    · rename_i hb
      intro hc
      rw [hc] at hb
      exact absurd hb (by decide)
    · cases hR2
  obtain ⟨bOwn, s2, h2, hOk⟩ := step_bind hOk
  have hS_h2 := ReadOnly.pubkeyEq' _ _ h2
  rw [hS_h2] at h2 hOk
  obtain ⟨_, sR3, hR3, hOk⟩ := step_bind hOk
  have hS_hR3 := ReadOnly.require _ _ hR3
  rw [hS_hR3] at hR3 hOk
  have hOwn : readPubkey s (ownerPtr ctx) = readPubkey s progId := by
    unfold SolanaM.require at hR3
    split at hR3
    · rename_i hb
      subst hb
      exact decide_eq_true_iff.mp ((pubkeyEq_ok_iff _ _ true s s).mp h2).1.symm
    · cases hR3
  obtain ⟨vLen, s3, h3, hOk⟩ := step_bind hOk
  cases h3
  obtain ⟨_, sR4, hR4, hOk⟩ := step_bind hOk
  have hS_hR4 := ReadOnly.require _ _ hR4
  rw [hS_hR4] at hR4 hOk
  have hLen : s.readU64 (ctx + ABI.accDataLenOffset) = AmmOff.size := by
    unfold SolanaM.require at hR4
    split at hR4
    · rename_i hb
      exact beq_iff_eq.mp hb
    · cases hR4
  obtain ⟨vMag, s4, h4, hOk⟩ := step_bind hOk
  cases h4
  obtain ⟨_, sR5, hR5, hOk⟩ := step_bind hOk
  have hS_hR5 := ReadOnly.require _ _ hR5
  rw [hS_hR5] at hR5 hOk
  have hMag : s.readU32 (d + AmmOff.magic) = MAGIC_MRET := by
    unfold SolanaM.require at hR5
    split at hR5
    · rename_i hb
      exact beq_iff_eq.mp hb
    · cases hR5
  obtain ⟨k8, s5, h5, hOk⟩ := step_bind hOk
  cases h5
  obtain ⟨_, sR6, hR6, hOk⟩ := step_bind hOk
  have hS_hR6 := ReadOnly.require _ _ hR6
  rw [hS_hR6] at hR6 hOk
  have hK1 : s.readU8 (ix.ptr + 1) = 1 := by
    unfold SolanaM.require at hR6
    split at hR6
    · rename_i hb
      have hEq : (s.readU8 (ix.ptr + 1)).toUInt64 = 1 := beq_iff_eq.mp hb
      have hN := congrArg UInt64.toNat hEq
      have hU := UInt8.toNat_toUInt64 (s.readU8 (ix.ptr + 1))
      have hOne : (1 : UInt64).toNat = 1 := rfl
      apply UInt8.toNat_inj.mp
      change (s.readU8 (ix.ptr + 1)).toNat = 1
      omega
    · cases hR6
  obtain ⟨reqSeq, s6, h6, hOk⟩ := step_bind hOk
  cases h6
  obtain ⟨mode, s7, h7, hOk⟩ := step_bind hOk
  cases h7
  obtain ⟨takerIsLong, s8, h8, hOk⟩ := step_bind hOk
  cases h8
  obtain ⟨isRamping, s9, h9, hOk⟩ := step_bind hOk
  cases h9
  obtain ⟨mid, s10, h10, hOk⟩ := step_bind hOk
  cases h10
  obtain ⟨maxQty, s11, h11, hOk⟩ := step_bind hOk
  cases h11
  obtain ⟨markP, s12, h12, hOk⟩ := step_bind hOk
  cases h12
  obtain ⟨maxMove, s13, h13, hOk⟩ := step_bind hOk
  cases h13
  obtain ⟨_, sR7, hR7, hOk⟩ := step_bind hOk
  have hS_hR7 := ReadOnly.require _ _ hR7
  rw [hS_hR7] at hR7 hOk
  have ⟨hMode, hQtyPos, hMarkPos⟩ :
      (s.readU8 (ix.ptr + 32) = 0 ∨ s.readU8 (ix.ptr + 32) = 1 ∨ s.readU8 (ix.ptr + 32) = 4) ∧
      0 < s.readU64 (ix.ptr + 32 + 16) ∧ 0 < s.readU64 (ix.ptr + 32 + 32) := by
    unfold SolanaM.require at hR7
    split at hR7
    · rename_i hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      have hM : s.readU8 (ix.ptr + 32) = 0 ∨ s.readU8 (ix.ptr + 32) = 1 ∨
          s.readU8 (ix.ptr + 32) = 4 := by
        have hZ : ix.ptr + 32 + 0 = ix.ptr + 32 := UInt64.add_zero _
        rw [hZ] at hb
        rcases hb.1.1 with (h0 | h1) | h4
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h4)
      exact ⟨hM, hb.1.2, hb.2⟩
    · cases hR7
  obtain ⟨nAll8, s14, h14, hOk⟩ := step_bind hOk
  cases h14
  obtain ⟨_, sR8, hR8, hOk⟩ := step_bind hOk
  have hS_hR8 := ReadOnly.require _ _ hR8
  rw [hS_hR8] at hR8 hOk
  have ⟨hNAGe1, hNALe8⟩ : 1 ≤ (s.readU8 (d + AmmOff.allowedCount)).toNat ∧
      (s.readU8 (d + AmmOff.allowedCount)).toNat ≤ MAX_LEGS.toNat := by
    unfold SolanaM.require at hR8
    split at hR8
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have h1 := UInt64.le_iff_toNat_le.mp hb.1
      have h2 := UInt64.le_iff_toNat_le.mp hb.2
      have hOne : (1 : UInt64).toNat = 1 := rfl
      have hU := UInt8.toNat_toUInt64 (s.readU8 (dataPtr ctx + AmmOff.allowedCount))
      dsimp only [d]
      exact ⟨by omega, by omega⟩
    · cases hR8
  obtain ⟨mSlot, sFnd, hFnd, hOk⟩ := step_bind hOk
  have hCnt8 : (s.readU8 (d + AmmOff.allowedCount)).toUInt64.toNat ≤ 8 := by
    have hU := UInt8.toNat_toUInt64 (s.readU8 (d + AmmOff.allowedCount))
    have h8 : MAX_LEGS.toNat = 8 := rfl
    omega
  obtain ⟨hSFnd, hFndSpec⟩ := findAmmMarketSlotLoop_spec hCnt8 hFnd
  rw [hSFnd] at hOk
  obtain ⟨_, sR9, hR9, hOk⟩ := step_bind hOk
  have hS_hR9 := ReadOnly.require _ _ hR9
  rw [hS_hR9] at hR9 hOk
  have hMSlotLt : mSlot < (s.readU8 (d + AmmOff.allowedCount)).toUInt64 := by
    unfold SolanaM.require at hR9
    split at hR9
    · rename_i hb
      exact decide_eq_true_iff.mp hb
    · cases hR9
  have hMidEq : s.readU64 (d + (AmmOff.allowedMarkets + mSlot * 8)) = s.readU64 (ix.ptr + 32 + 8) :=
    (hFndSpec hMSlotLt).2
  have hMSlotNat : mSlot.toNat < (s.readU8 (d + AmmOff.allowedCount)).toNat := by
    have hLt := UInt64.lt_iff_toNat_lt.mp hMSlotLt
    have hU := UInt8.toNat_toUInt64 (s.readU8 (d + AmmOff.allowedCount))
    omega
  have hMSlot8 : mSlot.toNat < 8 := by
    have h8 : MAX_LEGS.toNat = 8 := rfl
    omega
  -- 6 `lpPfl` checks
  obtain ⟨bPOwn, s15, h15, hOk⟩ := step_bind hOk
  have hS_h15 := ReadOnly.pubkeyEq' _ _ h15
  rw [hS_h15] at h15 hOk
  obtain ⟨_, sR10, hR10, hOk⟩ := step_bind hOk
  have hS_hR10 := ReadOnly.require _ _ hR10
  rw [hS_hR10] at hR10 hOk
  have hLpOwn : readPubkey s (ownerPtr lpPfl) = readPubkey s (d + AmmOff.percolatorProg) := by
    unfold SolanaM.require at hR10
    split at hR10
    · rename_i hb
      subst hb
      exact decide_eq_true_iff.mp ((pubkeyEq_ok_iff _ _ true s s).mp h15).1.symm
    · cases hR10
  obtain ⟨vPLen, s16, h16, hOk⟩ := step_bind hOk
  cases h16
  obtain ⟨_, sR11, hR11, hOk⟩ := step_bind hOk
  have hS_hR11 := ReadOnly.require _ _ hR11
  rw [hS_hR11] at hR11 hOk
  have hLpLen : s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size := by
    unfold SolanaM.require at hR11
    split at hR11
    · rename_i hb
      exact beq_iff_eq.mp hb
    · cases hR11
  obtain ⟨vPMag, s17, h17, hOk⟩ := step_bind hOk
  cases h17
  obtain ⟨_, sR12, hR12, hOk⟩ := step_bind hOk
  have hS_hR12 := ReadOnly.require _ _ hR12
  rw [hS_hR12] at hR12 hOk
  have hLpMag : s.readU32 (dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO := by
    unfold SolanaM.require at hR12
    split at hR12
    · rename_i hb
      exact beq_iff_eq.mp hb
    · cases hR12
  obtain ⟨bDex, s18, h18, hOk⟩ := step_bind hOk
  have hS_h18 := ReadOnly.pubkeyEq' _ _ h18
  rw [hS_h18] at h18 hOk
  obtain ⟨_, sR13, hR13, hOk⟩ := step_bind hOk
  have hS_hR13 := ReadOnly.require _ _ hR13
  rw [hS_hR13] at hR13 hOk
  have hLpDex : readPubkey s (dataPtr lpPfl + PflOff.dex) = readPubkey s (d + AmmOff.dex) := by
    unfold SolanaM.require at hR13
    split at hR13
    · rename_i hb
      subst hb
      exact decide_eq_true_iff.mp ((pubkeyEq_ok_iff _ _ true s s).mp h18).1.symm
    · cases hR13
  obtain ⟨bCtx, s19, h19, hOk⟩ := step_bind hOk
  have hS_h19 := ReadOnly.pubkeyEq' _ _ h19
  rw [hS_h19] at h19 hOk
  obtain ⟨_, sR14, hR14, hOk⟩ := step_bind hOk
  have hS_hR14 := ReadOnly.require _ _ hR14
  rw [hS_hR14] at hR14 hOk
  have hLpCtx : readPubkey s (dataPtr lpPfl + PflOff.matcherCtx) = readPubkey s (keyPtr ctx) := by
    unfold SolanaM.require at hR14
    split at hR14
    · rename_i hb
      subst hb
      exact decide_eq_true_iff.mp ((pubkeyEq_ok_iff _ _ true s s).mp h19).1.symm
    · cases hR14
  obtain ⟨bKey, s20, h20, hOk⟩ := step_bind hOk
  have hS_h20 := ReadOnly.pubkeyEq' _ _ h20
  rw [hS_h20] at h20 hOk
  obtain ⟨_, sR15, hR15, hOk⟩ := step_bind hOk
  have hS_hR15 := ReadOnly.require _ _ hR15
  rw [hS_hR15] at hR15 hOk
  have hLpKey : readPubkey s (keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) := by
    unfold SolanaM.require at hR15
    split at hR15
    · rename_i hb
      subst hb
      exact decide_eq_true_iff.mp ((pubkeyEq_ok_iff _ _ true s s).mp h20).1.symm
    · cases hR15
  obtain ⟨hFK, hFO, hPMag, hPStat, hPSeq, hPPos, hPMax, hFQty, hFMax, hMidPres, hFrame⟩ :=
    oracleAmmQuoteBody_svm hMSlot8 (by omega) (by omega) hFeedKLo hFeedKNW hFeedOLo hFeedONW hLo hHi hOk
  have hZ0 : ix.ptr + 32 + 0 = ix.ptr + 32 := UInt64.add_zero _
  rw [hZ0] at hOk
  exact ⟨mSlot, hIx80, hWr, hOwn, hLen, hMag, hK1, hMode, hQtyPos, hMarkPos,
    hNAGe1, hNALe8, hMSlotNat, hMidEq, hLpOwn, hLpLen, hLpMag, hLpDex, hLpCtx, hLpKey,
    hFK, hFO, hPMag, hPStat, hPSeq, hPPos, hPMax, hFQty, hFMax, hMidPres, hFrame, hOk⟩

end Percolator.Matchers.Proofs
