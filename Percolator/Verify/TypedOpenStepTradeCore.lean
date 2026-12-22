import Percolator.Verify.TypedOpenStepTradeFields

namespace Percolator.Verify.TypedOpenStepTradeCore
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenStepTradeDefs
open Percolator.Verify.TypedOpenStepSpread Percolator.Verify.TypedOpenStepTradeFields

/-- Market `MktPriceBpsKEq` from `MktTradeFieldsEq`, `MktPres`, and `marketId` preservation. -/
private theorem mktPriceBpsK_of_settle {d m p : Ptr} (pf : PFrame d m p) {i cur : UInt64}
    {s t : SvmState} {sf : UInt64} (hi : i.toNat < 8) (hSp : StackRoom s 56)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (h : settleAndRefreshLeg d m p i cur false s = .ok sf t) :
    MktPriceBpsKEq (Market.read t m) (Market.read s m) := by
  have hEq := settleAndRefreshLeg_equity pf hi hSp h
  have hPr := settleAndRefreshLeg_pres pf hi cur hAct hSp h
  have hFrz := hPr.2.1.2.2.2.2.2.2.1
  exact ⟨hEq.2.2.2.2.1.2.2.2.2.2.2.2.2, congrArg (fun x => x.2.imBps) hFrz,
    congrArg (fun x => x.2.mmBps) hFrz, congrArg (fun x => x.2.tradeFeeBps) hFrz,
    hEq.2.2.2.2.1.2.2.2.2.2.2.1, hEq.2.2.2.2.1.2.2.2.2.2.2.2.1,
    (settleAndRefreshLeg_mktId_legId pf hi hSp h).1⟩

theorem wall_disj_other {d m p1 p2 : Ptr} (qf : QuadFrame d m p1 p2) {i : UInt64}
    (hi : i.toNat < 8) : ∀ x, inSpan p2 PflOff.size x → ¬ Wall d m p1 (legPtrAt p1 i) x := by
  intro x hx hw
  rcases hw with hd | hm | hp | hl
  · exact not_inSpan_of_spansDisjoint qf.pfS.dp hx (inFieldSpans_inSpan qf.pfL.vd (by decide) hd)
  · exact not_inSpan_of_spansDisjoint qf.pfS.mp hx (inFieldSpans_inSpan qf.pfL.vm (by decide) hm)
  · exact not_inSpan_of_spansDisjoint qf.disjLS hx (inFieldSpans_inSpan qf.pfL.vp (by decide) hp)
  · have hL := inFieldSpans_inSpan (qf.pfL.leg hi).vl (by decide) hl
    have hV := Specs.legLayout.elemSpan_sub_totalSpan qf.pfL.vp hi ((legLayout_ptr p1 i).symm ▸ hL)
    exact not_inSpan_of_spansDisjoint qf.disjLS hx hV

theorem settle_quad_equity {d m p1 p2 : Ptr} (qf : QuadFrame d m p1 p2) {i cur sf : UInt64}
    {s t : SvmState} (hi : i.toNat < 8) (hSp : StackRoom s 56)
    (hAct : (Leg.read s (legPtrAt p1 i)).active ≠ 0)
    (h : settleAndRefreshLeg d m p1 i cur false s = .ok sf t) :
    MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p1 i)) 0
      (portfolioEquityState s p1) (portfolioEquityState t p1) ∧
    MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt p1 i)) 0
      (legEquityState s p1 i) (legEquityState t p1 i) ∧
    portfolioEquityState t p2 = portfolioEquityState s p2 ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p2 j = legEquityState s p2 j) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m p1 p2) ∧ StackStep s t 56 ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j)) ∧
    (Leg.read t (legPtrAt p1 i)).marketId = (Leg.read s (legPtrAt p1 i)).marketId ∧
    (Leg.read t (legPtrAt p1 i)).side = (Leg.read s (legPtrAt p1 i)).side ∧
    (Leg.read t (legPtrAt p1 i)).rawBasis = (Leg.read s (legPtrAt p1 i)).rawBasis ∧
    ((Leg.read s (legPtrAt p1 i)).side ≠ SIDE_FLAT → (Leg.read s (legPtrAt p1 i)).rawBasis ≠ 0 →
      (Leg.read t (legPtrAt p1 i)).entryK =
        if (Leg.read s (legPtrAt p1 i)).side = SIDE_LONG then (Market.read s m).kLong
        else (Market.read s m).kShort) := by
  have hEq := settleAndRefreshLeg_equity qf.pfL hi hSp h
  have hSf : sf = 0 := by
    by_cases hz : sf = 0
    · exact hz
    · exact Bool.noConfusion (hEq.2.2.1 hz)
  subst hSf
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p1 i false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _⟩, _⟩ :=
    settleAndRefreshLeg_spec qf.pfL hi cur false s t 0 rfl rfl rfl rfl hSp hSF hRW h
  have hFr := settleAndRefreshLeg_frame qf.pfL hi hSp h
  have hOth (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj ctx.w (wall_disj_other qf hi)
  have hQW : MemStackOr s t (QuadWall d m p1 p2) := ctx.w.weaken fun x hw => by
    rcases hw with hd | hm | hp | hl
    · exact Or.inl (inFieldSpans_inSpan qf.pfL.vd (by decide) hd)
    · exact Or.inr (Or.inl (inFieldSpans_inSpan qf.pfL.vm (by decide) hm))
    · exact Or.inr (Or.inr (Or.inl (inFieldSpans_inSpan qf.pfL.vp (by decide) hp)))
    · exact Or.inr (Or.inr (Or.inl (Specs.legLayout.elemSpan_sub_totalSpan qf.pfL.vp hi
        ((legLayout_ptr p1 i).symm ▸ inFieldSpans_inSpan (qf.pfL.leg hi).vl (by decide) hl))))
  exact ⟨hEq.1, hEq.2.1, (hOth 0 (by decide)).2.2.1, fun j hj => (hOth j hj).2.2.2,
    (hOth 0 (by decide)).2.1, mktPriceBpsK_of_settle qf.pfL hi hSp hAct h, hQW, hFr.stack,
    hEq.2.2.2.2.2.2.2, (settleAndRefreshLeg_mktId_legId qf.pfL hi hSp h).2,
    hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1, hEq.2.2.2.1⟩

/-- Post-debit field preservation for a portfolio leg slot. -/
def DebitLegPost (s t : SvmState) (p slot : Ptr) : Prop :=
  (Leg.read t (legPtrAt p slot)).active ≠ 0 ∧
  (Leg.read t (legPtrAt p slot)).marketId = (Leg.read s (legPtrAt p slot)).marketId ∧
  (Leg.read t (legPtrAt p slot)).entryK = (Leg.read s (legPtrAt p slot)).entryK ∧
  ((Leg.read t (legPtrAt p slot)).rawBasis = 0 → (Leg.read t (legPtrAt p slot)).side = SIDE_FLAT) ∧
  ((Leg.read t (legPtrAt p slot)).rawBasis ≠ 0 →
    (Leg.read t (legPtrAt p slot)).side = (Leg.read s (legPtrAt p slot)).side) ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ slot → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))

/-- Exact equity preservation for `bilateralReduceCore` on BOTH portfolios (`fL` and `fS`). -/
theorem bilateralReduceCore_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotL slotS qty redL redS cur : UInt64} {reqPos : Bool} {s s' : SvmState}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (hActL : (Leg.read s (legPtrAt fL slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt fS slotS)).active ≠ 0)
    (hSp : StackRoom s 112)
    (h : bilateralReduceCore m fL fS slotL slotS qty redL redS cur reqPos s = .ok () s') :
    portfolioEquityState s' fL = portfolioEquityState s fL ∧
    portfolioEquityState s' fS = portfolioEquityState s fS ∧
    legEquityState s' fL slotL = legEquityState s fL slotL ∧
    legEquityState s' fS slotS = legEquityState s fS slotS ∧
    MktPriceBpsKEq (Market.read s' m) (Market.read s m) ∧
    MemStackOr s s' (QuadWall d m fL fS) ∧ StackStep s s' 112 ∧
    DebitLegPost s s' fL slotL ∧ DebitLegPost s s' fS slotS := by
  obtain ⟨u, oiL', oiS', rL', rS', adlL', adlS', redL', redS', fr, _, _, rest, -⟩ :=
    TypedKernelInvPfl.reduction_prefix (hSp.mono (by decide)) h
  have hPreMem : MemStackOr s u (fun _ => False) := fr.toSymFrame.to_memStackOr hSp.2
  have hL0 := equity_eq_of_memStackOr qf.pfL.vp hiL hPreMem (fun _ _ b => b)
  have hS0 := equity_eq_of_memStackOr qf.pfS.vp hiS hPreMem (fun _ _ b => b)
  have hMktU : Market.read u m = Market.read s m :=
    Market.read_eq_of_memStackOr qf.pfL.vm hPreMem (fun _ _ b => b)
  have hRmU := fr.stack.room_after (need := 80) hSp
  unfold TypedKernelInvPfl.reductionTail at rest
  obtain ⟨_, u1, h1, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, u2, h2, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, u3, h3, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, u4, h4, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, u5, h5, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, u6, h6, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨hR1, hW1⟩ := Market.read_after_set_oiLong m oiL' u u1 qf.pfL.vm h1
  obtain ⟨hR2, hW2⟩ := Market.read_after_set_oiShort m oiS' u1 u2 qf.pfL.vm h2
  obtain ⟨hR3, hW3⟩ := Market.read_after_set_rawBasisLong m rL' u2 u3 qf.pfL.vm h3
  obtain ⟨hR4, hW4⟩ := Market.read_after_set_rawBasisShort m rS' u3 u4 qf.pfL.vm h4
  obtain ⟨hR5, hW5⟩ := Market.read_after_set_adlLong m adlL' u4 u5 qf.pfL.vm h5
  obtain ⟨hR6, hW6⟩ := Market.read_after_set_adlShort m adlS' u5 u6 qf.pfL.vm h6
  have hMktW : MemStackOr u u6 (inSpan m Market.size) :=
    (((((MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW1).trans_same
      (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW2)).trans_same
      (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW3)).trans_same
      (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW4)).trans_same
      ((MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW5).trans_same
        (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vm (by decide)) hW6)))
  have hL6 := equity_eq_of_memStackOr qf.pfL.vp hiL hMktW (fun _ hx => not_inSpan_of_spansDisjoint qf.pfL.mp hx)
  have hS6 := equity_eq_of_memStackOr qf.pfS.vp hiS hMktW (fun _ hx => not_inSpan_of_spansDisjoint qf.pfS.mp hx)
  have hMkt6 : MktPriceBpsKEq (Market.read u6 m) (Market.read u m) := by
    rw [hR6, hR5, hR4, hR3, hR2, hR1]
    exact MktPriceBpsKEq.refl _
  obtain ⟨_, u7, hDebL, hDebS⟩ := (bind_ok_iff ..).mp rest
  have hSpU6 : u6.stackSp = u.stackSp := by
    simp only [Market.set_oiLong, Market.set_oiShort, Market.set_rawBasisLong,
      Market.set_rawBasisShort, Market.set_adlLong, Market.set_adlShort] at h1 h2 h3 h4 h5 h6
    grind only [→ storeU64_sp]
  have hRm6 : StackRoom u6 80 := StackRoom.of_sp_eq hRmU hSpU6
  have hActL6 : (Leg.read u6 (legPtrAt fL slotL)).active ≠ 0 := by
    rw [hL6.2.1 slotL hiL, hL0.2.1 slotL hiL]
    exact hActL
  obtain ⟨hEqL7, hLgL7, _, hMkt7, _⟩ := debitLegRaw_equity qf.pfL hiL (hRm6.mono (by omega)) hDebL
  obtain ⟨hMidM7, hMidL7, hEkL7, hFlL7, hSdL7⟩ := debitLegRaw_fields qf.pfL hiL (hRm6.mono (by omega)) hDebL
  obtain ⟨_, hPrL, _, hAL7, hOL7, hMemL, hSpL, _⟩ :=
    debitLegRaw_pres qf.pfL hiL redL' cur hActL6 (hRm6.mono (by omega)) hDebL
  have hWL : MemStackOr u6 u7 (MktPflWall m fL) := hMemL.to_memStackOr hRm6.2
  have hS7 := equity_eq_of_memStackOr qf.pfS.vp hiS hWL fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfS.mp hx) (not_inSpan_of_spansDisjoint qf.disjLS hx)
  have hRm7 : StackRoom u7 40 := hSpL.room_after hRm6
  have hActS7 : (Leg.read u7 (legPtrAt fS slotS)).active ≠ 0 := by
    rw [hS7.2.1 slotS hiS, hS6.2.1 slotS hiS, hS0.2.1 slotS hiS]
    exact hActS
  obtain ⟨hEqS8, hLgS8, _, hMkt8, _⟩ := debitLegRaw_equity qf.pfS hiS hRm7 hDebS
  obtain ⟨hMidM8, hMidS8, hEkS8, hFlS8, hSdS8⟩ := debitLegRaw_fields qf.pfS hiS hRm7 hDebS
  obtain ⟨_, hPrS, _, hAS8, hOS8, hMemS, hSpS, _⟩ := debitLegRaw_pres qf.pfS hiS redS' cur hActS7 hRm7 hDebS
  have hWS : MemStackOr u7 s' (MktPflWall m fS) := hMemS.to_memStackOr hRm7.2
  have hL8 := equity_eq_of_memStackOr qf.pfL.vp hiL hWS fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfL.mp hx)
      (not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) hx)
  have hWAll : MemStackOr s s' (QuadWall d m fL fS) :=
    (((hPreMem.weaken fun _ b => b.elim).trans_same
      (hMktW.weaken fun _ hm => Or.inr (Or.inl hm))).trans_same
      (hWL.weaken fun _ hw => hw.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))).trans_same
      (hWS.weaken fun _ hw => hw.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
  have hM7 : MktPriceBpsKEq (Market.read u7 m) (Market.read u6 m) := by
    have hF := hPrL.2.2.2.2.2.2.1
    exact ⟨hMkt7.2.2.2.2.2.2.2.2, congrArg (fun x => x.2.imBps) hF,
      congrArg (fun x => x.2.mmBps) hF, congrArg (fun x => x.2.tradeFeeBps) hF,
      hMkt7.2.2.2.2.2.2.1, hMkt7.2.2.2.2.2.2.2.1, hMidM7⟩
  have hM8 : MktPriceBpsKEq (Market.read s' m) (Market.read u7 m) := by
    have hF := hPrS.2.2.2.2.2.2.1
    exact ⟨hMkt8.2.2.2.2.2.2.2.2, congrArg (fun x => x.2.imBps) hF,
      congrArg (fun x => x.2.mmBps) hF, congrArg (fun x => x.2.tradeFeeBps) hF,
      hMkt8.2.2.2.2.2.2.1, hMkt8.2.2.2.2.2.2.2.1, hMidM8⟩
  have hStkU6 : StackStep u u6 0 := ⟨by
      rw [hSpU6]
      omega, by
      rw [hSpU6]
      omega⟩
  have hL8Slot := hL8.2.1 slotL hiL
  have hL6Slot := (hL6.2.1 slotL hiL).trans (hL0.2.1 slotL hiL)
  have hS7Slot := (hS7.2.1 slotS hiS).trans ((hS6.2.1 slotS hiS).trans (hS0.2.1 slotS hiS))
  refine ⟨by rw [hL8.2.2.1, hEqL7, hL6.2.2.1, hL0.2.2.1], by rw [hEqS8, hS7.2.2.1, hS6.2.2.1, hS0.2.2.1],
    by rw [hL8.2.2.2, hLgL7, hL6.2.2.2, hL0.2.2.2], by rw [hLgS8, hS7.2.2.2, hS6.2.2.2, hS0.2.2.2],
    (hM8.trans (hM7.trans hMkt6)).trans (hMktU ▸ MktPriceBpsKEq.refl _), hWAll,
    (fr.stack.trans (hStkU6.trans (hSpL.trans hSpS))).mono (by omega),
    ⟨by
      rw [hL8Slot, hAL7]
      exact hActL6,
      by rw [hL8Slot, hMidL7, hL6Slot],
      by rw [hL8Slot, hEkL7, hL6Slot],
      fun h0 => by
        rw [hL8Slot] at h0 ⊢
        exact hFlL7 h0,
      fun hne => by
        rw [hL8Slot] at hne ⊢
        rw [hSdL7 hne, hL6Slot],
      fun j hj hne => by rw [hL8.2.1 j hj, hOL7 j hj hne, hL6.2.1 j hj, hL0.2.1 j hj]⟩,
    ⟨hAS8 ▸ hActS7,
      by rw [hMidS8, hS7Slot],
      by rw [hEkS8, hS7Slot],
      hFlS8,
      fun hne => by rw [hSdS8 hne, hS7Slot],
      fun j hj hne => by rw [hOS8 j hj hne, hS7.2.1 j hj, hS6.2.1 j hj, hS0.2.1 j hj]⟩⟩

/-- Exact equity & frame rule for `creditTradeFee` + `updatePremiumEwma` (writes only dex & market). -/
theorem feeRoute_and_ewma_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {totFee qty execPrice markP maxOi : UInt64} {s s' : SvmState} (hSp : StackRoom s 48)
    (h : (do creditTradeFee d m totFee
             updatePremiumEwma m qty execPrice markP maxOi) s = .ok () s') :
    portfolioEquityState s' fL = portfolioEquityState s fL ∧
    portfolioEquityState s' fS = portfolioEquityState s fS ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState s' fL j = legEquityState s fL j) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState s' fS j = legEquityState s fS j) ∧
    MktPriceBpsKEq (Market.read s' m) (Market.read s m) ∧
    MemStackOr s s' (QuadWall d m fL fS) ∧ StackStep s s' 48 := by
  obtain ⟨_, s1, hFee, hEwma⟩ := (bind_ok_iff ..).mp h
  unfold creditTradeFee at hFee
  obtain ⟨_, sA, hA, hFee⟩ := (bind_ok_iff ..).mp hFee
  obtain ⟨_, sB, hB, hFee⟩ := (bind_ok_iff ..).mp hFee
  obtain ⟨_, sC, hC, hFin⟩ := (bind_ok_iff ..).mp hFee
  obtain ⟨_, hS1Eq⟩ := (pure_ok_iff ..).mp hFin
  subst s1
  obtain ⟨_, _, _, _, hWA⟩ := Dex.read_after_sub_totalCapital d totFee _ _ s sA qf.pfL.vd hA
  obtain ⟨hRB, _, _, _, hWB⟩ := Market.read_after_add_rewardAccrued m totFee _ sA sB qf.pfL.vm hB
  obtain ⟨_, _, _, _, hWC⟩ := Dex.read_after_add_totalRewards d totFee _ sB sC qf.pfL.vd hC
  have hMktA : Market.read sA m = Market.read s m :=
    Market.read_eq_of_memStackOr qf.pfL.vm
      (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vd (by decide)) hWA)
      (fun _ hx => not_inSpan_of_spansDisjoint qf.pfL.dm hx)
  have hMktC : Market.read sC m = Market.read sB m :=
    Market.read_eq_of_memStackOr qf.pfL.vm
      (MemStackOr.weaken (fun _ => inFieldSpans_inSpan qf.pfL.vd (by decide)) hWC)
      (fun _ hx => not_inSpan_of_spansDisjoint qf.pfL.dm hx)
  have hFeeW : MemStackOr s sC (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
    ((MemStackOr.weaken (fun _ hx => Or.inl (inFieldSpans_inSpan qf.pfL.vd (by decide) hx)) hWA).trans_same
      (MemStackOr.weaken (fun _ hx => Or.inr (inFieldSpans_inSpan qf.pfL.vm (by decide) hx)) hWB)).trans_same
      (MemStackOr.weaken (fun _ hx => Or.inl (inFieldSpans_inSpan qf.pfL.vd (by decide) hx)) hWC)
  have hMkt1 : MktPriceBpsKEq (Market.read sC m) (Market.read s m) := by
    rw [hMktC, hRB, hMktA]
    exact MktPriceBpsKEq.refl _
  obtain ⟨hEwEq, hEwSw, _⟩ := updatePremiumEwma_frame_and_bound qf.pfL.vm hEwma
  have hEwM : MemStackOr sC s' (inFieldSpans m [⟨Market.premiumEwmaOff, 8⟩]) := hEwSw
  have hEwW : MemStackOr sC s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
    hEwM.weaken fun _ hx => Or.inr (inFieldSpans_inSpan qf.pfL.vm (by decide) hx)
  have hDM := hFeeW.trans_same hEwW
  have hEqL (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfL.vp hj hDM fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfL.dp hx) (not_inSpan_of_spansDisjoint qf.pfL.mp hx)
  have hEqS (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hDM fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint qf.pfS.dp hx) (not_inSpan_of_spansDisjoint qf.pfS.mp hx)
  have hMkt2 : MktPriceBpsKEq (Market.read s' m) (Market.read sC m) := by
    rw [hEwEq]
    exact MktPriceBpsKEq.refl _
  have hSp1Eq : sC.stackSp = s.stackSp := by
    have hSpA : sA.stackSp = s.stackSp := by
      unfold Dex.sub_totalCapital at hA
      exact subU64At_sp hA
    have hSpB : sB.stackSp = sA.stackSp := by
      unfold Market.add_rewardAccrued addU64AtErr at hB
      simp only [beq_self_eq_true, ↓reduceIte] at hB
      svm_symexec hB
      apply UInt64.toNat_inj.mp
      have h1 := hstack.1
      have h2 := hstack.2
      omega
    have hSpC : sC.stackSp = sB.stackSp := by
      unfold Dex.add_totalRewards addU64AtErr at hC
      simp only [beq_self_eq_true, ↓reduceIte] at hC
      svm_symexec hC
      apply UInt64.toNat_inj.mp
      have h1 := hstack.1
      have h2 := hstack.2
      omega
    exact hSpC.trans (hSpB.trans hSpA)
  have hEwStk : StackStep sC s' 48 := by
    have hRm1 : StackRoom sC 48 := StackRoom.of_sp_eq hSp hSp1Eq
    have hLo1 := hRm1.1
    have hHi1 := hRm1.2
    unfold updatePremiumEwma at hEwma
    svm_symexec +split hEwma
    all_goals
      first
      | exact hstack.mono (by omega)
      | exact hpost ▸ StackStep.refl _ _
  exact ⟨(hEqL 0 (by decide)).2.2.1, (hEqS 0 (by decide)).2.2.1,
    fun j hj => (hEqL j hj).2.2.2, fun j hj => (hEqS j hj).2.2.2, hMkt2.trans hMkt1,
    hDM.weaken fun _ hw => hw.elim Or.inl (fun hm => Or.inr (Or.inl hm)),
    ⟨hSp1Eq ▸ hEwStk.1, hSp1Eq ▸ hEwStk.2⟩⟩

/-- Exact equity preservation for `requirePortfolioIm` (read-only on accounts). -/
theorem requireIm_equity {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {p fc cur : UInt64} (pf : PFrame d m p) {s s' : SvmState} (hSp : StackRoom s 320)
    (h : requirePortfolioIm p fc cur s = .ok () s') :
    portfolioEquityState s' fL = portfolioEquityState s fL ∧
    portfolioEquityState s' fS = portfolioEquityState s fS ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState s' fL j = legEquityState s fL j) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState s' fS j = legEquityState s fS j) ∧
    Market.read s' m = Market.read s m ∧
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' 320 := by
  unfold requirePortfolioIm at h
  obtain ⟨_, s1, hLoop, hTail⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hF, _⟩ := checkAllLegsFreshLoop_stepB pf fc cur 0 true (hSp.mono (by decide)) hLoop
  have hM1 : MemStackOr s s1 (fun _ => False) := hF.2.1.to_memStackOr hSp.2
  svm_symexec hTail
  subst hpost
  have hL (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfL.vp hj hM1 (fun _ _ b => b)
  have hS (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hM1 (fun _ _ b => b)
  exact ⟨(hL 0 (by decide)).2.2.1, (hS 0 (by decide)).2.2.1,
    fun j hj => (hL j hj).2.2.2, fun j hj => (hS j hj).2.2.2,
    Market.read_eq_of_memStackOr qf.pfL.vm hM1 (fun _ _ b => b), hM1,
    hF.1.mono (by decide)⟩

#print axioms bilateralReduceCore_equity
#print axioms feeRoute_and_ewma_equity
#print axioms requireIm_equity
end Percolator.Verify.TypedOpenStepTradeCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepTradeCore."
