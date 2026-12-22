import Percolator.Verify.TypedOiLeRawIdK
import Percolator.Verify.TypedPoolBucketTradeRules
import LeanSVM.Verify.Hygiene

/-!
# `OiStep` Step Rules for `tradeCore` & `tradeNettedCore` (Issue #135)
-/

namespace Percolator.Verify.TypedOiLeRawTradeRules

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedKernelInvPfl (closeCap_frame)
open TypedPoolBucketTradeRules TypedOiLeRawBase TypedOiLeRawIdK

variable {d m p q : Ptr} {s s' t : SvmState} {Q : PBQuad} {b : Bool}

/-- Preservation of `OiLeRawMkt` together with stack monotonicity across a kernel step. -/
def OiStep (s t : SvmState) (m : Ptr) : Prop :=
  (OiLeRawMkt (Market.read s m) → OiLeRawMkt (Market.read t m)) ∧ t.stackSp.toNat ≤ s.stackSp.toNat

theorem OiStep.refl (s : SvmState) (m : Ptr) : OiStep s s m := ⟨id, Nat.le_refl _⟩

theorem OiStep.trans {u : SvmState} (a : OiStep s t m) (b : OiStep t u m) : OiStep s u m :=
  ⟨fun h => b.1 (a.1 h), Nat.le_trans b.2 a.2⟩

theorem OiStep.of_eq (eq : OiRawEq (Market.read s m) (Market.read t m))
    (hSp : t.stackSp.toNat ≤ s.stackSp.toNat) : OiStep s t m :=
  ⟨fun h => eq.toOiLeRaw h, hSp⟩

theorem OiStep.of_pair {k : Nat} (h : StackStep s s' k ∧ OiRawEq (Market.read s m) (Market.read s' m)) :
    StackStep s s' k ∧ OiStep s s' m :=
  ⟨h.1, OiStep.of_eq h.2 h.1.2⟩

theorem oi_stack (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : SymExec.SymFrame (fun _ => False) s s') : OiStep s s' m :=
  ⟨((QOiRaw.of_stackOnly pf.vm (f.to_memStackOr hHi)).toEq pf.vm).toOiLeRaw, f.spLe⟩

theorem oi_wall (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop}
    (avoid : ∀ x, W x → ¬ inSpan m Market.size x) (f : SymExec.SymFrame W s s') : OiStep s s' m :=
  ⟨(QOiRaw.of_memStackOr pf.vm (f.to_memStackOr hHi) fun x hx hw =>
    avoid x hw (pf.vm.inSpan_sub (off := 208) (w := 32) (by decide) hx)).toEq pf.vm |>.toOiLeRaw, f.spLe⟩

theorem alloc_oi_rule {key : Ptr} {mid i : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    StackStep s s' 0 ∧ OiStep s s' Q.m ∧ i.toNat < 8 := by
  have pf := qf.pfb' b
  obtain ⟨hi, _, _, _, _, mem, hsp, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres pf key mid h
  have st : StackStep s s' 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hsp
  have eq := (QOiRaw.of_disj_span pf.vm pf.mp (mem.to_memStackOr hHi)).toEq pf.vm
  exact ⟨st, OiStep.of_eq eq st.2, hi⟩

theorem free_oi_rule {i : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (h : freeLegIfEmpty (Q.p b) i s = .ok () s') : StackStep s s' 0 ∧ OiStep s s' Q.m := by
  obtain ⟨st, _⟩ := free_rule (b := b) qf hi h
  exact OiStep.of_pair ⟨st, free_oiRaw (qf.pfb' b) hi h⟩

theorem settle_oi_rule {i cur rr : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    (lo : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : settleAndRefreshLeg d m p i cur false s = .ok rr s') : StackStep s s' 56 ∧ OiStep s s' m := by
  obtain ⟨st, _⟩ := settle_rule pf hi lo hHi h
  exact OiStep.of_pair ⟨st, (settle_oiRaw pf hi ⟨lo, hHi⟩ h).toEq pf.vm⟩

theorem premium_oi_rule {qty px mark oi : UInt64} (qf : Q.QF)
    (h : updatePremiumEwma Q.m qty px mark oi s = .ok () s') : StackStep s s' 0 ∧ OiStep s s' Q.m := by
  refine OiStep.of_pair ?_
  have pf := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, ⟨rfl, rfl, rfl, rfl⟩⟩)
      | (refine ⟨hstack, ?_⟩
         obtain ⟨vd, vm, -, dm, -⟩ := pf
         rw [show Market.read s' Q.m = _ from by svm_struct_update]
         exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem sf_oi (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop} {k : Nat}
    (avoid : ∀ x, W x → ¬ inSpan m Market.size x)
    (f : AccountFrameAuto.StepFrame W k s s') : StackStep s s' k ∧ OiStep s s' m :=
  ⟨f.stack, oi_wall pf hHi avoid f.toSymFrame⟩

theorem spread_oi_rule {qty px : UInt64} {clamp : Bool} (qf : Q.QF)
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    StackStep s s' 16 ∧ OiStep s s' Q.m := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_sf, addCap_sf]
  all_goals
    try subst hpost
    exact sf_oi (qf.pfb' b) hHi (W := fun x => inSpan (Q.p b) PflOff.size x ∨ inSpan (Q.p !b) PflOff.size x)
      (fun x hx => hx.elim (fun h1 => (pfl_wall (qf.pfb' b) x h1).2) (fun h2 => (pfl_wall (qf.pfb' !b) x h2).2))
      (by svm_step_compose)

theorem fee_oi_rule {c : UInt64} (qf : Q.QF)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') : StackStep s s' 0 ∧ OiStep s s' Q.m := by
  refine OiStep.of_pair ?_
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  refine ⟨hstack, ?_⟩
  rw [show Market.read s' Q.m = _ from by svm_struct_update]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem requireIm_oi_rule {fc cur : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') : StackStep s s' 320 ∧ OiStep s s' Q.m := by
  obtain ⟨mem, st⟩ := TypedLiqMode1.requirePortfolioIm_stack (Q.p b) fc cur ⟨hlo, hHi⟩ h
  exact OiStep.of_pair ⟨st, (QOiRaw.of_stackOnly (qf.pfb' b).vm mem).toEq (qf.pfb' b).vm⟩

theorem credit_oi_rule {i cur raw : UInt64} {side : UInt8} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') : StackStep s s' 40 ∧ OiStep s s' Q.m := by
  obtain ⟨st, _⟩ := credit_rule (b := b) qf hi lo hHi h
  exact OiStep.of_pair ⟨st, ((credit_oiRaw_idk (qf.pfb' b) hi).run (fun _ => ⟨lo, hHi⟩) h).2.toEq (qf.pfb' b).vm⟩

theorem debit_oi_rule {i cur raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') : StackStep s s' 40 ∧ OiStep s s' Q.m := by
  obtain ⟨st, _⟩ := debit_rule (b := b) qf hi lo hHi h
  exact OiStep.of_pair ⟨st, ((debit_oiRaw_idk (qf.pfb' b) hi).run (fun _ => ⟨lo, hHi⟩) h).2.toEq (qf.pfb' b).vm⟩

theorem setCap_oi_rule {c : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') : StackStep s s' 0 ∧ OiStep s s' Q.m :=
  ⟨(setCap_sf qf h).2, oi_wall (qf.pfb' b) hHi (fun x hx => (pfl_wall (qf.pfb' b) x hx).2) (setCap_sf qf h).1⟩

/-- Conditional `OiStep` produced by the 6-field market write in `tradeCore` mode 0 / `bilateralReduceCore`. -/
def MktWriteOi (oiL oiS rL rS : UInt64) (s t : SvmState) (m : Ptr) : Prop :=
  oiL ≤ rL → oiS ≤ rS → OiStep s t m

theorem mktWrite_oi_rule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF)
    (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, StackStep s t 0 ∧ MktWriteOi oiL oiS rL rS s t Q.m ∧ k t = .ok r s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  svm_symexec h 6
  refine ⟨_, hstack, fun hL hS => ⟨fun _ => ?_, hstack.2⟩, h⟩
  rw [show Market.read s₆ Q.m = _ from by svm_struct_update]
  exact ⟨UInt64.le_iff_toNat_le.mp hL, UInt64.le_iff_toNat_le.mp hS⟩

private theorem reduction_prefix_oi {m p q i j qty x y slot : UInt64} {req : Bool} {s t : SvmState}
    (room : StackRoom s 32) (run : bilateralReduceCore m p q i j qty x y slot req s = .ok () t) :
    ∃ u oiL oiS rL rS adlL adlS x' y', AccountFrameAuto.StepFrame (fun _ => False) 32 s u ∧
      oiL ≤ rL ∧ oiS ≤ rS ∧
      TypedKernelInvPfl.reductionTail m p q i j x' y' slot oiL oiS rL rS adlL adlS u = .ok () t := by
  obtain ⟨u, oiL, oiS, rL, rS, adlL, adlS, x', y', fr, -, -, tail, facts⟩ :=
    TypedKernelInvPfl.reduction_prefix room run
  exact ⟨u, oiL, oiS, rL, rS, adlL, adlS, x', y', fr, facts.oiL_le, facts.oiS_le, tail⟩

theorem bilat_oi_rule {i j qty x y cur : UInt64} {req : Bool} (qf : Q.QF) (hi : i.toNat < 8) (hj : j.toNat < 8)
    (lo : 112 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p b) (Q.p !b) i j qty x y cur req s = .ok () s') :
    StackStep s s' 112 ∧ OiStep s s' Q.m := by
  obtain ⟨u, _, _, _, _, _, _, _, _, fr, hL, hS, tail⟩ :=
    reduction_prefix_oi (⟨by omega, hHi⟩ : StackRoom s 32) h
  unfold TypedKernelInvPfl.reductionTail at tail
  obtain ⟨t1, st1, mk1, rest⟩ := mktWrite_oi_rule qf tail
  have oi1 := mk1 hL hS
  obtain ⟨_, t2, d1, d2⟩ := (bind_ok_iff ..).mp rest
  have f1 := fr.stack
  unfold StackStep at f1 st1
  have u1 := oi1.2
  obtain ⟨sd1, oi2⟩ := debit_oi_rule qf hi (by omega) (by omega) d1
  unfold StackStep at sd1
  obtain ⟨sd2, oi3⟩ := debit_oi_rule (b := !b) qf hj (by omega) (by omega) d2
  unfold StackStep at sd2
  have m0 : OiStep s u Q.m :=
    ⟨(QOiRaw.of_stackOnly qf.pfL.vm (fr.to_memStackOr hHi)).toEq qf.pfL.vm |>.toOiLeRaw, f1.2⟩
  refine ⟨⟨by omega, by omega⟩, (m0.trans oi1).trans (oi2.trans oi3)⟩

#print axioms bilat_oi_rule
#print axioms mktWrite_oi_rule

open Lean Elab Tactic Meta in
elab "oi_close " pf:ident : tactic => withMainContext do
  let empty ← elabTerm (← `(fun (_ : Ptr) => False)) none
  let decls := ((← getLCtx).decls.toList.filterMap id).filter fun d => !d.userName.hasMacroScopes
  let frames := decls.filter fun decl => decl.type.isAppOfArity ``SymExec.SymFrame 3
  let mut idx : Nat := 0
  for decl in frames do
    let h := mkIdent decl.userName
    let nm := mkIdent (Name.mkSimple s!"oiSpF_{idx}")
    evalTactic (← `(tactic| have $nm := ($h).spLe))
    idx := idx + 1
  for decl in decls do
    if decl.type.isAppOfArity ``OiStep 3 then
      let h := mkIdent decl.userName
      let nm := mkIdent (Name.mkSimple s!"oiSpS_{idx}")
      evalTactic (← `(tactic| have $nm := ($h).2))
      idx := idx + 1
    else if decl.type.isAppOfArity ``MktWriteOi 7 then
      let h := mkIdent decl.userName
      let nm := mkIdent (Name.mkSimple s!"oiMk_{idx}")
      let nmB := mkIdent (Name.mkSimple s!"oiMkB_{idx}")
      evalTactic (← `(tactic| have $nm : OiStep _ _ _ := $h
        (UInt64.le_iff_toNat_le.mpr (by
          simp only [UInt64.le_iff_toNat_le] at *
          omega))
        (UInt64.le_iff_toNat_le.mpr (by
          simp only [UInt64.le_iff_toNat_le] at *
          omega))))
      evalTactic (← `(tactic| have $nmB := ($nm).2))
      idx := idx + 1
  for decl in frames do
    if ← isDefEq decl.type.getAppArgs[0]! empty then
      let h := mkIdent decl.userName
      let nm := mkIdent (Name.mkSimple s!"oiFr_{idx}")
      evalTactic (← `(tactic| have $nm : OiStep _ _ _ := oi_stack $pf (by omega) $h))
      idx := idx + 1
  evalTactic (← `(tactic| refine ⟨fun pre => ?_, by omega⟩))
  let mut visited : Array Expr := #[]
  for _ in List.range 40 do
    let stepRes ← withMainContext do
      let goal := (← instantiateMVars (← getMainTarget)).consumeMData
      let curDecls := (← getLCtx).decls.toList.filterMap id
      for d in curDecls do
        let dty := (← instantiateMVars d.type).consumeMData
        if ← withTransparency .reducible (isDefEq dty goal) then
          let h := mkIdent d.userName
          evalTactic (← `(tactic| exact $h))
          return (true, none)
      let targetState := goal.getAppArgs[0]!.getAppArgs[0]!
      for d in curDecls do
        let dty := (← instantiateMVars d.type).consumeMData
        if dty.isAppOfArity ``OiStep 3 then
          let args := dty.getAppArgs
          let src := args[0]!
          let dst := args[1]!
          if ← withTransparency .reducible (isDefEq dst targetState) then
            let mut seen := false
            for v in visited do
              if ← withTransparency .reducible (isDefEq v src) then
                seen := true
                break
            if !seen then
              let h := mkIdent d.userName
              evalTactic (← `(tactic| apply ($h).1))
              return (false, some targetState)
      return (true, none)
    match stepRes with
    | (true, _) => break
    | (false, some st) => visited := visited.push st
    | (false, none) => break

end Percolator.Verify.TypedOiLeRawTradeRules

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawTradeRules."
