import Percolator.Verify.TypedResolveDebtTradeCoreB
/-! Split helper for `TypedResolveDebtTradeCoreC` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtTradeCoreC0
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedPoolBucketTradeRules TypedOiLeRawBase TypedOiLeRawTradeRules
open TypedResolveFrontedDebt TypedPnlSolvent
open TypedResolveDebtBase TypedResolveDebtKernelsA TypedResolveDebtKernels
open TypedResolveDebtLegOps TypedResolveDebtLegKernels TypedResolveDebtDmp
open TypedResolveDebtRawDeltaA TypedResolveDebtRawDelta
open TypedResolveDebtTradeRules TypedResolveDebtTradeRulesB
open TypedResolveDebtTradeRulesC TypedResolveDebtTradeRulesD
open TypedResolveDebtTradeRulesE TypedResolveDebtTradeRulesF
open TypedResolveDebtTradeCoreA TypedResolveDebtTradeCoreB
theorem bilat_mk_pres {d m pL pS : Ptr} {slotL slotS qty redL redS cur : UInt64} {req : Bool}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (room : StackRoom s 112)
    (hActL : (Leg.read s (legPtrAt pL slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt pS slotS)).active ≠ 0)
    (hLeL0 : redL.toNat ≤ (Leg.read s (legPtrAt pL slotL)).rawBasis.toNat)
    (hLeS0 : redS.toNat ≤ (Leg.read s (legPtrAt pS slotS)).rawBasis.toNat)
    (h : bilateralReduceCore m pL pS slotL slotS qty redL redS cur req s = .ok () t) :
    StackStep s t 112 ∧
    (Leg.read t (legPtrAt pL slotL)).market = (Leg.read s (legPtrAt pL slotL)).market ∧
    (Leg.read t (legPtrAt pS slotS)).market = (Leg.read s (legPtrAt pS slotS)).market := by
  have hHi := room.2
  have hSt : StackStep s t 112 :=
    (TypedPoolBucketTradeRules.bilat_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true)
      qf hiL hiS room.1 hHi h).1
  obtain ⟨u, _, _, _, _, _, _, redL', redS', fr, _, _, tail, facts⟩ :=
    TypedKernelInvPfl.reduction_prefix ⟨by
      have := room.1
      omega, hHi⟩ h
  have mem0 := fr.to_memStackOr hHi
  have hL0 := legs_eq_of_memStackOr_avoid qf.pfL mem0 fun _ hf => hf.elim
  have hS0 := legs_eq_of_memStackOr_avoid qf.pfS mem0 fun _ hf => hf.elim
  have hHiU : u.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans fr.spLe hHi
  unfold TypedKernelInvPfl.reductionTail at tail
  obtain ⟨s1, tail, hSp1, _, hL01, hS01⟩ := mktWrite6_debt qf hHiU tail
  obtain ⟨_, s2, hDbL, hDbS⟩ := (bind_ok_iff ..).mp tail
  have hLoU : 80 ≤ u.stackSp.toNat := by
    have := room.1
    have := fr.stack.1
    omega
  have hRoom1 : StackRoom s1 40 := ⟨by
      rw [hSp1]
      omega,
    by
      rw [hSp1]
      exact hHiU⟩
  have hLeL : redL'.toNat ≤ (Leg.read s1 (legPtrAt pL slotL)).rawBasis.toNat := by
    rw [hL01 slotL hiL, hL0 slotL hiL]
    exact UInt64.le_iff_toNat_le.mp facts.x_le_leg
  have hDL := debitLegRaw_debt qf.pfL hiL redL' cur hRoom1 hLeL hDbL
  have hPresL := debitLegRaw_pres qf.pfL hiL redL' cur
    (by
      rw [hL01 slotL hiL, hL0 slotL hiL]
      exact hActL) hRoom1 hDbL
  have hSt12 := hPresL.2.2.2.2.2.2.1
  have hRoom2 : StackRoom s2 40 := ⟨by
      have := hSt12.1
      rw [hSp1] at this
      omega,
    Nat.le_trans hSt12.2 hRoom1.2⟩
  have hS12 : Leg.read s2 (legPtrAt pS slotS) = Leg.read s1 (legPtrAt pS slotS) :=
    legs_eq_of_memStackOr_avoid qf.pfS (hPresL.2.2.2.2.2.1.to_memStackOr hRoom1.2)
      (fun x hx hp => hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm)
        (fun hl => not_inSpan_of_spansDisjoint qf.disjLS hp hl)) slotS hiS
  have hLeS : redS'.toNat ≤ (Leg.read s2 (legPtrAt pS slotS)).rawBasis.toNat := by
    rw [hS12, hS01 slotS hiS, hS0 slotS hiS]
    exact UInt64.le_iff_toNat_le.mp facts.y_le_leg
  have hDS := debitLegRaw_debt qf.pfS hiS redS' cur hRoom2 hLeS hDbS
  have hPresS := debitLegRaw_pres qf.pfS hiS redS' cur
    (by
      rw [hS12, hS01 slotS hiS, hS0 slotS hiS]
      exact hActS) hRoom2 hDbS
  have hL2t : Leg.read t (legPtrAt pL slotL) = Leg.read s2 (legPtrAt pL slotL) :=
    legs_eq_of_memStackOr_avoid qf.pfL (hPresS.2.2.2.2.2.1.to_memStackOr hRoom2.2)
      (fun x hx hp => hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfL.mp hp hm)
        (fun hs => not_inSpan_of_spansDisjoint qf.disjLS hs hp)) slotL hiL
  refine ⟨hSt, ?_, ?_⟩
  · rw [hL2t, hDL.2.2.1, hL01 slotL hiL, hL0 slotL hiL]
  · rw [hDS.2.2.1, hS12, hS01 slotS hiS, hS0 slotS hiS]

theorem mode1_im_jp {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {px markP freshCtx cur : UInt64} {jp : Unit → SolanaM Unit} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 320)
    (h : (if (px != 0 && px != markP) = true then
      if px > markP then
        requirePortfolioIm pS freshCtx cur >>= jp
      else
        requirePortfolioIm pL freshCtx cur >>= jp
      else jp ()) s = .ok () t) :
    ∃ sMid, StackStep s sMid 320 ∧ MktLegsPres m pL pS s sMid ∧
      TradeDebtStep pid c mk m pL pS s sMid ∧ jp () sMid = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨⟨⟩, sMid, hIm, hJp⟩ := (bind_ok_iff ..).mp h
      obtain ⟨st, dIm'⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf.swap room hIm
      obtain ⟨mem, _⟩ := TypedLiqMode1.requirePortfolioIm_stack pS freshCtx cur room hIm
      exact ⟨sMid, st,
        ⟨mkt_eq_of_memStackOr_avoid qf.pfS mem (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _,
         legs_eq_of_memStackOr_avoid qf.pfL mem fun _ hf => hf.elim,
         legs_eq_of_memStackOr_avoid qf.pfS mem fun _ hf => hf.elim⟩,
        dIm'.swap, hJp⟩
    · obtain ⟨⟨⟩, sMid, hIm, hJp⟩ := (bind_ok_iff ..).mp h
      obtain ⟨st, dIm⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf room hIm
      obtain ⟨mem, _⟩ := TypedLiqMode1.requirePortfolioIm_stack pL freshCtx cur room hIm
      exact ⟨sMid, st,
        ⟨mkt_eq_of_memStackOr_avoid qf.pfL mem (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _,
         legs_eq_of_memStackOr_avoid qf.pfL mem fun _ hf => hf.elim,
         legs_eq_of_memStackOr_avoid qf.pfS mem fun _ hf => hf.elim⟩,
        dIm, hJp⟩
  · exact ⟨s, KernelSpecs.stackStep_mono (StackStep.refl s 0) (by decide),
      MktLegsPres.refl _ _ _ _, TradeDebtStep.refl _ _ _ _ _ _ _, h⟩

theorem mode1_suffix_stack {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {slotL slotS qty px freshCtx cur : UInt64} {clamp : Bool} {sB t : SvmState}
    (qf : QuadFrame d m pL pS) (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (room : StackRoom sB 336)
    (h : (do
      applyExecSpread m pS pL qty px clamp
      let markP ← Market.get_markPrice m
      if px != 0 && px != markP then
        if px > markP then
          requirePortfolioIm pS freshCtx cur
        else
          requirePortfolioIm pL freshCtx cur
      freeLegIfEmpty pL slotL
      freeLegIfEmpty pS slotS) sB = .ok () t) :
    StackStep sB t 336 := by
  obtain ⟨⟨⟩, sSp, hSpr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSpr, _⟩ := mktLegsPres_of_spread qf.swap ⟨by
      have := room.1
      omega, room.2⟩ hSpr
  svm_symexec h 1
  have hRoomSp : StackRoom sSp 320 := ⟨by
      have := room.1
      have := stSpr.1
      omega,
    Nat.le_trans stSpr.2 room.2⟩
  obtain ⟨sIm, stIm, _, _, h⟩ := mode1_im_jp (pid := pid) (c := c) (mk := mk) qf hRoomSp h
  obtain ⟨⟨⟩, sFr1, hFrL, hFrS⟩ := (bind_ok_iff ..).mp h
  have stFr1 := (TypedPoolBucketTradeRules.free_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf hiL hFrL).1
  have stFr2 := (TypedPoolBucketTradeRules.free_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf hiS hFrS).1
  exact KernelSpecs.stackStep_mono (((stSpr.trans stIm).trans stFr1).trans stFr2) (by decide)

theorem mode1_suffix_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {slotL slotS qty px freshCtx cur : UInt64} {clamp : Bool} {sB t : SvmState}
    (qf : QuadFrame d m pL pS) (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (room : StackRoom sB 336)
    (hMkL : (Leg.read sB (legPtrAt pL slotL)).market = mk)
    (hMkS : (Leg.read sB (legPtrAt pS slotS)).market = mk)
    (h : (do
      applyExecSpread m pS pL qty px clamp
      let markP ← Market.get_markPrice m
      if px != 0 && px != markP then
        if px > markP then
          requirePortfolioIm pS freshCtx cur
        else
          requirePortfolioIm pL freshCtx cur
      freeLegIfEmpty pL slotL
      freeLegIfEmpty pS slotS) sB = .ok () t) :
    StackStep sB t 336 ∧ TradeDebtStep pid c mk m pL pS sB t := by
  obtain ⟨⟨⟩, sSp, hSpr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSpr, hPresSpr⟩ := mktLegsPres_of_spread qf.swap ⟨by
      have := room.1
      omega, room.2⟩ hSpr
  have hPresSpr' := hPresSpr.swap
  have dSpr : TradeDebtStep pid c mk m pL pS sB sSp :=
    TradeDebtStep.of_pres hPresSpr'.1 hPresSpr'.2.1 hPresSpr'.2.2 stSpr.2
  svm_symexec h 1
  have hRoomSp : StackRoom sSp 320 := ⟨by
      have := room.1
      have := stSpr.1
      omega,
    Nat.le_trans stSpr.2 room.2⟩
  obtain ⟨sIm, stIm, hPresIm, dIm, h⟩ := mode1_im_jp (pid := pid) (c := c) (mk := mk) qf hRoomSp h
  obtain ⟨⟨⟩, sFr1, hFrL, hFrS⟩ := (bind_ok_iff ..).mp h
  have hMkL_Im : (Leg.read sIm (legPtrAt pL slotL)).market = mk := by
    rw [hPresIm.2.1 slotL hiL, hPresSpr'.2.1 slotL hiL]
    exact hMkL
  have hMkS_Im : (Leg.read sIm (legPtrAt pS slotS)).market = mk := by
    rw [hPresIm.2.2 slotS hiS, hPresSpr'.2.2 slotS hiS]
    exact hMkS
  obtain ⟨stFr1, dFr1⟩ := free_debt_step (pid := pid) (c := c) (mk := mk) qf hiL (Or.inr hMkL_Im) hFrL
  have hS_Fr1 : Leg.read sFr1 (legPtrAt pS slotS) = Leg.read sIm (legPtrAt pS slotS) := by
    have hSpec := freeLegIfEmpty_spec qf.pfL slotL hiL sIm sFr1 hFrL
    exact Leg.read_eq_of_mem_agree (qf.pfS.leg hiS).vl fun x hx =>
      (hSpec.1 x (by
        rintro (hStk | ⟨seg, hSeg, hInS⟩)
        · have h1 : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
          have h2 := (qf.pfS.leg hiS).vl.1
          unfold inSpan at hx
          omega
        · rw [List.mem_singleton.mp hSeg] at hInS
          have hInL : inSpan (legPtrAt pL slotL) Leg.size x := by
            simpa only [inFieldSpan, UInt64.add_zero] using hInS
          exact not_inSpan_of_spansDisjoint qf.disjLS
            (legLayout.elemSpan_sub_totalSpan qf.pfS.vp hiS ((legLayout_ptr pS slotS).symm ▸ hx))
            (legLayout.elemSpan_sub_totalSpan qf.pfL.vp hiL ((legLayout_ptr pL slotL).symm ▸ hInL)))).symm
  obtain ⟨stFr2, dFr2'⟩ :=
    free_debt_step (pid := pid) (c := c) (mk := mk) qf.swap hiS (Or.inr (hS_Fr1.symm ▸ hMkS_Im)) hFrS
  exact ⟨KernelSpecs.stackStep_mono (((stSpr.trans stIm).trans stFr1).trans stFr2) (by decide),
    ((dSpr.trans dIm).trans dFr1).trans dFr2'.swap⟩

#print axioms mode1_suffix_debt
end Percolator.Verify.TypedResolveDebtTradeCoreC0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTradeCoreC0."
