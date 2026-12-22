import Percolator.Verify.TypedPoolBucketTradeRules

/-! `QuadWall` memory-frame proof for `tradeCore` across all modes 0-3 (for `tradeNettedCore` composition). -/

namespace Percolator.Verify.AbstractWindDownBookTradeFrame

open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedPoolBucketTradeRules
  Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedKernelInvPfl (closeCap_frame)

variable {Q : PBQuad} {s s' : SvmState} {b : Bool}

private def QW (Q : PBQuad) : Ptr → Prop := QuadWall Q.d Q.m (Q.p true) (Q.p false)

private theorem q_sub_p (b : Bool) {x : Ptr} (h : inSpan (Q.p b) PflOff.size x) : QW Q x := by
  cases b
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem q_sub_tri (b : Bool) {x : Ptr} (h : TriWall Q.d Q.m (Q.p b) x) : QW Q x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact q_sub_p b h

private theorem q_sub_mp (b : Bool) {x : Ptr} (h : MktPflWall Q.m (Q.p b) x) : QW Q x :=
  h.elim (fun hm => Or.inr (Or.inl hm)) (q_sub_p b)

private theorem sf_weaken {W : Ptr → Prop} {k : Nat} (h : ∀ x, W x → QW Q x)
    (f : AccountFrameAuto.StepFrame W k s s') : SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' k :=
  rule_of (f.weaken h)

private theorem alloc_f {key : Ptr} {mid i : UInt64} (qf : Q.QF)
    (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 0 ∧ i.toNat < 8 := by
  obtain ⟨hi, _, _, _, _, mem, hsp, hslot⟩ := findOrAllocLegSlot_pres (qf.pfb' b) key mid h
  exact ⟨⟨mem.weaken (Nat.le_refl _) (fun _ => q_sub_p b), hsp ▸ Nat.le_refl _, hslot⟩,
    PeelFrameAuto.StackStep.of_sp_eq 0 hsp, hi⟩

private theorem free_f {i : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 0 := by
  obtain ⟨_, _, _, _, _, mem, hsp, hslot⟩ := freeLegIfEmpty_pres (qf.pfb' b) hi h
  exact ⟨⟨mem.weaken (Nat.le_refl _) (fun _ => q_sub_p b), hsp ▸ Nat.le_refl _, hslot⟩,
    PeelFrameAuto.StackStep.of_sp_eq 0 hsp⟩

private theorem settle_f {i cur rr : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok rr s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 56 :=
  sf_weaken (Q := Q) (fun _ => q_sub_tri b) (settleAndRefreshLeg_frame (qf.pfb' b) hi ⟨lo, hHi⟩ h)

private theorem spread_f {qty px : UInt64} {clamp : Bool} (qf : Q.QF)
    (lo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨lo, hHi⟩
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_sf, addCap_sf]
  all_goals
    try subst hpost
    exact sf_weaken (Q := Q) (W := fun x => inSpan (Q.p b) PflOff.size x ∨ inSpan (Q.p !b) PflOff.size x)
      (fun _ hx => hx.elim (q_sub_p b) (q_sub_p !b)) (by svm_step_compose)

private theorem setCap_f {c : UInt64} (qf : Q.QF)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 0 :=
  have f := setCap_sf qf h
  ⟨⟨f.1.mem.weaken fun _ => q_sub_p b, f.1.spLe, f.1.slotEq⟩, f.2⟩

private theorem wspan_sub {base sz off : UInt64} {n : Nat} {x : Ptr} (hv : SpanValid base sz)
    (hfit : off.toNat + n ≤ sz.toNat) (hx : SymExec.WSpan (base + off) n x) : inSpan base sz x := by
  have h1 := hv.2
  have hadd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hlt := UInt64.toNat_lt_size x
  have hsz : UInt64.size = 2 ^ 64 := rfl
  simp only [SymExec.WSpan, hadd] at hx
  exact ⟨by omega, by omega⟩

private theorem fee_f {c : UInt64} (qf : Q.QF) (h : creditTradeFee Q.d Q.m c s = .ok () s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 0 := by
  obtain ⟨vd, vm, -, -, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  refine ⟨⟨hframe.mem.weaken fun x hx => ?_, hframe.spLe, hframe.slotEq⟩, hstack⟩
  rcases hx with (h1 | h2) | h3
  · exact Or.inl (wspan_sub vd (by decide) h1)
  · exact Or.inr (Or.inl (wspan_sub vm (by decide) h2))
  · exact Or.inl (wspan_sub vd (by decide) h3)

private theorem prem_f {qty px mark oi : UInt64} (qf : Q.QF)
    (h : updatePremiumEwma Q.m qty px mark oi s = .ok () s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 0 := by
  obtain ⟨-, vm, -, -, -⟩ := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | exact rule_of (.of_eq hpost _ _)
      | exact sf_weaken (Q := Q) (W := inSpan Q.m Market.size) (fun _ hm => Or.inr (Or.inl hm)) (by svm_step_compose)

private theorem credit_f {i cur raw : UInt64} {side : UInt8} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 40 :=
  sf_weaken (Q := Q) (fun _ => q_sub_mp b)
    (TypedKernelInvPfl.rawLeg_frame (side := some side) (qf.pfb' b) hi ⟨lo, hHi⟩ h)

private theorem debit_f {i cur raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 40 :=
  sf_weaken (Q := Q) (fun _ => q_sub_mp b)
    (TypedKernelInvPfl.rawLeg_frame (side := none) (qf.pfb' b) hi ⟨lo, hHi⟩ h)

private theorem mktW_f {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β} (qf : Q.QF)
    (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, SymExec.SymFrame (QW Q) s t ∧ StackStep s t 0 ∧ k t = .ok r s' := by
  obtain ⟨-, vm, -, -, -⟩ := qf.pfL
  svm_symexec h 6
  have st : AccountFrameAuto.StepFrame (inSpan Q.m Market.size) 0 s s₆ := by svm_step_compose
  have sf := sf_weaken (Q := Q) (fun _ hm => Or.inr (Or.inl hm)) st
  exact ⟨s₆, sf.1, sf.2, h⟩

private theorem bilat_f {i j qty x y cur : UInt64} {req : Bool} (qf : Q.QF) (hi : i.toNat < 8) (hj : j.toNat < 8)
    (lo : 112 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p b) (Q.p !b) i j qty x y cur req s = .ok () s') :
    SymExec.SymFrame (QW Q) s s' ∧ StackStep s s' 112 := by
  obtain ⟨u, _, _, _, _, _, _, _, _, fr, _, _, tail, -⟩ :=
    TypedKernelInvPfl.reduction_prefix (⟨by omega, hHi⟩ : StackRoom s 32) h
  obtain ⟨t1, fm1, st1, rest⟩ := mktW_f qf tail
  obtain ⟨_, t2, d1, d2⟩ := (bind_ok_iff ..).mp rest
  have f0 := sf_weaken (Q := Q) (W := fun _ => False) (fun _ => False.elim) fr
  have st0 := f0.2
  unfold StackStep at st0 st1
  obtain ⟨fm2, st2⟩ := debit_f qf hi (by omega) (by omega) d1
  unfold StackStep at st2
  obtain ⟨fm3, st3⟩ := debit_f (b := !b) qf hj (by omega) (by omega) d2
  have fm0 := ((f0.1.trans fm1).trans fm2).trans fm3
  have fmAll : SymExec.SymFrame (QW Q) s s' :=
    ⟨fm0.mem.weaken fun _ hx => by
      rcases hx with ((h | h) | h) | h
      all_goals exact h, fm0.spLe, fm0.slotEq⟩
  exact ⟨fmAll, (((f0.2.trans st1).trans st2).trans st3).mono (by decide)⟩

private theorem frame_m0 {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MemBelowSpOr s s' (QW Q) := by
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, oracle_rule, alloc_f, settle_f, spread_f, postAdl_rule,
    deriveAdl_frame, closeCap_frame, marginReq_rule, setCap_f, fee_f, prem_f, mktW_f, credit_f, requireIm_rule]
  all_goals
    change SymExec.MemBelowSpOr s s' (QW Q)
    svm_frame_close

private theorem frame_m1 {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MemBelowSpOr s s' (QW Q) := by
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, findLeg_rule, settle_f, sideCap_rule, bilat_f, spread_f,
    requireIm_rule, free_f]
  all_goals
    change SymExec.MemBelowSpOr s s' (QW Q)
    svm_frame_close

private theorem frame_m2 {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MemBelowSpOr s s' (QW Q) := by
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  replace h := oracle_ite h
  svm_symexec +split h using [findLeg_rule, alloc_f, settle_f, sideCap_rule, closeCap_frame, debit_f,
    spread_f, marginReq_rule, setCap_f, fee_f, prem_f, credit_f, requireIm_rule, free_f]
  all_goals
    change SymExec.MemBelowSpOr s s' (QW Q)
    svm_frame_close

private theorem frame_m3 {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MemBelowSpOr s s' (QW Q) := by
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  replace h := oracle_ite h
  svm_symexec +split h using [findLeg_rule, alloc_f, settle_f, sideCap_rule, closeCap_frame, debit_f,
    spread_f, marginReq_rule, setCap_f, fee_f, prem_f, credit_f, requireIm_rule, free_f]
  all_goals
    change SymExec.MemBelowSpOr s s' (QW Q)
    svm_frame_close

theorem core_frame {d m pL pS args : Ptr} {s s' : SvmState} (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (h : tradeCore d m pL pS args s = .ok () s') :
    MemBelowSpOr s s' (QuadWall d m pL pS) := by
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact frame_m0 (Q := ⟨d, m, fun b => cond b pL pS⟩) qf room m0 h
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact frame_m1 (Q := ⟨d, m, fun b => cond b pL pS⟩) qf room m1 h
  by_cases m2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact frame_m2 (Q := ⟨d, m, fun b => cond b pL pS⟩) qf room m2 h
  by_cases m3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact frame_m3 (Q := ⟨d, m, fun b => cond b pL pS⟩) qf room m3 h
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h

end Percolator.Verify.AbstractWindDownBookTradeFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownBookTradeFrame."
