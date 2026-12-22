import LeanSVM.Verify.TxCpiFrameAuto
import Percolator.Matchers.Proofs.Common

/-!
# Percolator.Matchers.Proofs.FootKit

Compact structural `ActFrame` footprint kit (`foot_go`, `rec_close`, `act_mulDiv`,
`act_mulDivCeil`, `continueOnFill`) over `LeanSVM.Verify.TxCpiFrameAuto` for fast,
join-point-linear footprint proofs of `LimitMatcher` and `OracleAmmMatcher`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCpiFrameAuto

theorem rec_imp_inSpanNat {d x : Ptr} {n : Nat} (hd : d.toNat + n < 2 ^ 64) (h : Rec d n x) :
    inSpanNat d n x := by
  have hSub := Rec.iff_sub.mp h
  have := x.toNat_lt
  rw [UInt64.toNat_sub] at hSub
  unfold inSpanNat
  omega

theorem symFrame_to_memStackOr {W V : Ptr → Prop} {s post : SvmState}
    (hF : SymFrame W s post) (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSub : ∀ x, W x → V x) :
    MemStackOr s post V := by
  intro x hx
  apply hF.mem x
  rintro (hSt | hW)
  · exact hx (Or.inl (Nat.lt_of_lt_of_le hSt hSp))
  · exact hx (Or.inr (hSub x hW))

theorem of_act {W : Ptr → Prop} {k : Nat} {α : Type} {m : SolanaM α} (h : ActFrame W k m)
    {s : SvmState} {r : α} {t : SvmState} (hr : k ≤ s.stackSp.toNat) (e : m s = .ok r t) :
    SymFrame W s t ∧ StackStep s t k :=
  let p := h s r t hr e
  ⟨p.toSymFrame, p.stack⟩

theorem act_mulDiv {W : Ptr → Prop} {a b c : UInt64} : ActFrame W 8 (Math.mulDiv64 a b c) :=
  fun s r t hr e => by
    have cfg : CfgEq s t := (mulDiv64_state_eq a b c r s t e).elim
      (fun h => h ▸ CfgEq.refl _) (fun h => h ▸ CfgEq.refl _)
    svm_symexec e
    exact ⟨AccountFrameAuto.StepFrame.of_symexec (hframe.weaken fun _ => False.elim) hstack, cfg⟩

theorem act_mulDivCeil {W : Ptr → Prop} {a b c : UInt64} :
    ActFrame W 8 (Math.mulDiv64Ceil a b c) := by
  unfold Math.mulDiv64Ceil
  exact (ActFrame.bind (ActFrame.pureOp _) fun _ => ActFrame.ite (fun _ => ActFrame.pureOp _) fun _ =>
    ActFrame.bind act_mulDiv fun _ => ActFrame.ite (fun _ => ActFrame.ite (fun _ => ActFrame.pureOp _)
      fun _ => ActFrame.pureOp _) fun _ => ActFrame.ite (fun _ => ActFrame.pureOp _)
      fun _ => ActFrame.pureOp _).start (by decide)

syntax "rec_span" : tactic
macro_rules | `(tactic| rec_span) => `(tactic| fail "rec_span: no program span rule applies")

macro "rec_close" : tactic => `(tactic| (
  repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
  all_goals first
    | rec_span
    | (with_reducible refine off_rec ?_
       first
         | decide
         | omega
         | (simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
            omega))
    | with_reducible exact id
    | exact False.elim))

open Lean Meta Elab Tactic in
elab "foot_let" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``ActFrame 4 do throwError "foot_let: not an `ActFrame` goal"
  let .letE n ty v b _ := tgt.appArg!.consumeMData | throwError "foot_let: no leading binding"
  let withProg (e : Expr) : Expr := mkApp tgt.appFn! e
  if ty.isForall && ty.getForallBody.isAppOf ``SolanaM then
    let kj ← mkFreshExprMVar (mkConst ``Nat)
    let spec (jp : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
      mkForallFVars xs (← mkAppM ``ActFrame #[tgt.getArg! 0, kj, (mkAppN jp xs).headBeta])
    let hv ← mkFreshExprSyntheticOpaqueMVar (← spec v)
    let hbTy ← withLocalDeclD n ty fun jp => do
      withLocalDeclD `hjp (← spec jp) fun h => mkForallFVars #[jp, h] (withProg (b.instantiate1 jp))
    let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
    g.assign (mkApp2 (← mkAppM ``id #[hb]) v hv)
    replaceMainGoal [hv.mvarId!, hb.mvarId!]
  else
    replaceMainGoal [← g.replaceTargetDefEq (withProg (b.instantiate1 v))]

open Lean Elab Tactic in
elab "foot_call" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let jp := tgt.appArg!.getAppFn
  unless tgt.isAppOfArity ``ActFrame 4 && jp.isFVar do throwError "foot_call: not a join-point call"
  for d in ← getLCtx do
    let body := d.type.getForallBody
    if body.isAppOfArity ``ActFrame 4 && body.appArg!.getAppFn == jp then
      evalTactic (← `(tactic| with_reducible exact $(mkIdent d.userName) ..))
      return
  throwError "foot_call: no ActFrame hypothesis for this join point"

open Lean Elab Tactic in
elab "foot_rule " t:term : tactic => do
  evalTactic (← `(tactic| with_reducible apply $t))
  setGoals (← (← getGoals).filterM fun g => do return !(← g.getType).isConstOf ``Nat)

syntax "foot_go" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| foot_go) => `(tactic| foot_go [])
  | `(tactic| foot_go [$rs,*]) => `(tactic| repeat' first
      | with_reducible intro _
      | foot_let
      | foot_call
      | foot_rule ActFrame.bind
      | (foot_rule ActFrame.ite
         all_goals (
           intro hc
           try simp only [Bool.and_eq_true, decide_eq_true_eq] at hc))
      | (foot_rule ActFrame.storeU8
         intro x
         rec_close)
      | (foot_rule ActFrame.storeU16
         intro x
         rec_close)
      | (foot_rule ActFrame.storeU32
         intro x
         rec_close)
      | (foot_rule ActFrame.storeU64
         intro x
         rec_close)
      | (foot_rule ActFrame.pubkeyCopy
         intro x
         rec_close)
      | (foot_rule ActFrame.zeroWords
         intro x
         rec_close)
      | with_reducible exact act_mulDiv
      | with_reducible exact act_mulDivCeil
      | with_reducible exact ActFrame.pureOp _
      $[| with_reducible exact $rs]*)

theorem continueOnFill {c : Prop} [Decidable c] {next : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else next) s = .ok true t) : ¬ c ∧ next s = .ok true t := by
  split at h
  · exact absurd ((pure_ok_iff ..).mp h).1 (by decide)
  · exact ⟨by assumption, h⟩

theorem optionalFillChecks {p q r u : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable u]
    {next : SolanaM Bool} {s t : SvmState}
    (h : (if p then if q then pure false else if r then pure false else if u then pure false else next
      else next) s = .ok true t) : next s = .ok true t := by
  split at h
  · exact (continueOnFill (continueOnFill (continueOnFill h).2).2).2
  · exact h

theorem writeU8_mem_other' {s : SvmState} {p x : Ptr} {v : UInt8} (h : x ≠ p) :
    (s.writeU8 p v).mem x = s.mem x := by
  simp [SvmState.writeU8, h]

theorem writeU32_mem_outside' {s : SvmState} {p x : Ptr} {v : UInt32}
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hOut : x.toNat < p.toNat ∨ p.toNat + 4 ≤ x.toNat) :
    (s.writeU32 p v).mem x = s.mem x := by
  have hNe : ∀ k : Nat, k < 4 → x ≠ p + UInt64.ofNat k := by
    intro k hk heq
    have := congrArg UInt64.toNat heq
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at this
    omega
  have hP2 : p + 2 + 1 = p + 3 := by
    apply UInt64.toNat_inj.mp
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h3 : (3 : UInt64).toNat = 3 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by
      rw [h2]
      omega), h2, h1]
      omega),
        u64_add_toNat_noWrap (by
          rw [h2]
          omega), u64_add_toNat_noWrap (by
          rw [h3]
          omega), h2, h1, h3]
  have h0 : x ≠ p := by simpa using hNe 0 (by decide)
  have h1 : x ≠ p + 1 := hNe 1 (by decide)
  have h2 : x ≠ p + 2 := hNe 2 (by decide)
  have h3 : x ≠ p + 3 := hNe 3 (by decide)
  unfold SvmState.writeU32 SvmState.writeU16
  dsimp only
  rw [hP2, writeU8_mem_other' h3, writeU8_mem_other' h2, writeU8_mem_other' h1, writeU8_mem_other' h0]

theorem writeU64_mem_outside {s : SvmState} {p x : Ptr} {v : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) :
    (s.writeU64 p v).mem x = s.mem x := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hP4 : (p + 4).toNat = p.toNat + 4 := by
    rw [u64_add_toNat_noWrap (by
      rw [h4]
      omega), h4]
  unfold SvmState.writeU64
  dsimp only
  exact (writeU32_mem_outside' (by omega) (by omega)).trans
    (writeU32_mem_outside' (by omega) (by omega))

theorem writeU64_zero_mem_inside {s : SvmState} {p x : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hIn : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8) :
    (s.writeU64 p 0).mem x = 0 := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hP4 : (p + 4).toNat = p.toNat + 4 := by
    rw [u64_add_toNat_noWrap (by
      rw [h4]
      omega), h4]
  have hP2 : (p + 2).toNat = p.toNat + 2 := by
    rw [u64_add_toNat_noWrap (by
      rw [h2]
      omega), h2]
  have hP6 : (p + 4 + 2).toNat = p.toNat + 6 := by
    rw [u64_add_toNat_noWrap (by
      rw [hP4, h2]
      omega), hP4, h2]
  have hP1 : (p + 1).toNat = p.toNat + 1 := by
    rw [u64_add_toNat_noWrap (by
      rw [h1]
      omega), h1]
  have hP3 : (p + 2 + 1).toNat = p.toNat + 3 := by
    rw [u64_add_toNat_noWrap (by
      rw [hP2, h1]
      omega), hP2, h1]
  have hP5 : (p + 4 + 1).toNat = p.toNat + 5 := by
    rw [u64_add_toNat_noWrap (by
      rw [hP4, h1]
      omega), hP4, h1]
  have hP7 : (p + 4 + 2 + 1).toNat = p.toNat + 7 := by
    rw [u64_add_toNat_noWrap (by
      rw [hP6, h1]
      omega), hP6, h1]
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  simp only [beq_iff_eq]
  split
  · rfl
  · rename_i h7
    split
    · rfl
    · rename_i h6
      split
      · rfl
      · rename_i h5
        split
        · rfl
        · rename_i h4'
          split
          · rfl
          · rename_i h3
            split
            · rfl
            · rename_i h2'
              split
              · rfl
              · rename_i h1'
                split
                · rfl
                · rename_i h0
                  exfalso
                  have hNe : ∀ a : Ptr, x ≠ a → x.toNat ≠ a.toNat := fun a h heq => h (UInt64.toNat_inj.mp heq)
                  have := hNe _ h0
                  have := hNe _ h1'
                  have := hNe _ h2'
                  have := hNe _ h3
                  have := hNe _ h4'
                  have := hNe _ h5
                  have := hNe _ h6
                  have := hNe _ h7
                  omega

theorem zeroWords_mem_spec {base : Ptr} :
    ∀ {off nWords : UInt64} {s post : SvmState},
    base.toNat + off.toNat + nWords.toNat * 8 < 2 ^ 64 →
    CPI.zeroWords base off nWords s = .ok () post →
    post.stackSp = s.stackSp ∧
    (∀ x : Ptr, inSpanNat (base + off) (nWords.toNat * 8) x → post.mem x = 0) ∧
    memEqOutside post.mem s.mem (inSpanNat (base + off) (nWords.toNat * 8)) := by
  intro off nWords
  induction off, nWords using CPI.zeroWords.induct with
  | case1 off nWords hZero =>
    intro s post hNW hRun
    rw [CPI.zeroWords] at hRun
    simp only [hZero, ↓reduceDIte] at hRun
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
    have hn0 : nWords.toNat = 0 := by
      have : nWords = 0 := beq_iff_eq.mp hZero
      rw [this]
      rfl
    refine ⟨rfl, fun x hx => by
      unfold inSpanNat at hx
      omega, fun _ _ => rfl⟩
  | case2 off nWords hNz ih =>
    intro s post hNW hRun
    rw [CPI.zeroWords] at hRun
    simp only [hNz] at hRun
    have hnPos : 0 < nWords.toNat := Nat.pos_of_ne_zero fun h => by
      have h0 : nWords = 0 := UInt64.toNat_inj.mp h
      exact hNz (by
        rw [h0]
        rfl)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hOff8 : (off + 8).toNat = off.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [h8]
        omega), h8]
    have hSub1 : (nWords - 1).toNat = nWords.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [h1]
        omega)), h1]
    have hBO : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hBO8 : (base + (off + 8)).toNat = base.toNat + off.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [hOff8]
        omega), hOff8]
      omega
    obtain ⟨_, s1, hStore, hRest⟩ := step_bind hRun
    simp only [storeU64, rawStoreU64] at hStore
    cases hStore
    obtain ⟨hSp, hZeroRest, hOutRest⟩ := ih (by omega) hRest
    refine ⟨hSp, ?_, ?_⟩
    · intro x hx
      unfold inSpanNat at hx
      by_cases hFirst : x.toNat < (base + off).toNat + 8
      · have hNotRest : ¬ inSpanNat (base + (off + 8)) ((nWords - 1).toNat * 8) x := by
          unfold inSpanNat
          omega
        exact (hOutRest x hNotRest).trans (writeU64_zero_mem_inside (by omega) ⟨hx.1, hFirst⟩)
      · exact hZeroRest x ⟨by omega, by omega⟩
    · intro x hx
      have hNotRest : ¬ inSpanNat (base + (off + 8)) ((nWords - 1).toNat * 8) x := by
        intro hIn
        unfold inSpanNat at hIn
        exact hx ⟨by omega, by omega⟩
      have hNotFirst : x.toNat < (base + off).toNat ∨ (base + off).toNat + 8 ≤ x.toNat := by
        exact Classical.byContradiction fun h => hx ⟨by omega, by omega⟩
      exact (hOutRest x hNotRest).trans (writeU64_mem_outside (by omega) hNotFirst)

theorem writePubkey_mem_outside {s : SvmState} {p x : Ptr} {pk : Pubkey}
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (hOut : x.toNat < p.toNat ∨ p.toNat + 32 ≤ x.toNat) :
    (writePubkey s p pk).mem x = s.mem x := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hP8 : (p + 8).toNat = p.toNat + 8 := by rw [u64_add_toNat_noWrap (by
    rw [h8]
    omega), h8]
  have hP16 : (p + 16).toNat = p.toNat + 16 := by rw [u64_add_toNat_noWrap (by
    rw [h16]
    omega), h16]
  have hP24 : (p + 24).toNat = p.toNat + 24 := by rw [u64_add_toNat_noWrap (by
    rw [h24]
    omega), h24]
  unfold writePubkey
  exact (writeU64_mem_outside (by omega) (by omega)).trans
    ((writeU64_mem_outside (by omega) (by omega)).trans
      ((writeU64_mem_outside (by omega) (by omega)).trans
        (writeU64_mem_outside (by omega) (by omega))))

end Percolator.Matchers.Proofs
