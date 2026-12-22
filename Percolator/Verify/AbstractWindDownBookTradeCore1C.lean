import Percolator.Verify.AbstractWindDownBookTradeCore1CAux

/-!
# `tradeCore` Mode 1 (`close_book`) Complete Proof (Issue #146)

Composes `settle_book_quad`, `sideCapAndRedU64_bounds`, `bilateralReduceCore_book`,
`BookReadPres.of_spread`, `optIm_cont`, and `freeLegIfEmpty_book` into
`close_book : StackStep s s' 1056 ∧ TwoPflBookRel d m pL pS mk s s'`.
-/

namespace Percolator.Verify.AbstractWindDownBookTradeCore1C

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums LeanSVM.Verify.MathSpecs TypedTradeWire3
  TypedMarketSumsTransport TypedMarketSumsT1 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps TypedPoolBucketTradeRules TypedKernelInvPfl AbstractWindDownBookBase
  AbstractWindDownBookTransport AbstractWindDownBookKernels1 AbstractWindDownBookKernels2 AbstractWindDownBookKernels3
  AbstractWindDownBookTwoPfl AbstractWindDownBookT2Aux AbstractWindDownBookTradeRules AbstractWindDownBookTradeCore1
  AbstractWindDownBookTradeCoreOpen AbstractWindDownBookTradeCore1M AbstractWindDownBookTradeCore1CAux

/-- Mode 1 (`bilateral reduce`) of `tradeCore` preserves `TwoPflBookRel` and stack room. -/
theorem close_book {d m pL pS args : Ptr} {mk : Pubkey} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hK : MktKeyOk d m pL pS (s.readU64 (args + TradeArgs.mktKeyOff)) mk s)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 1056 ∧ TwoPflBookRel d m pL pS mk s s' := by
  unfold tradeCore at h
  obtain ⟨key, hkeyR, h⟩ := SvmPeel.bind_pureM_ok h
  have hKeyEq : key = s.readU64 (args + TradeArgs.mktKeyOff) := ((loadU64_ok_iff ..).mp hkeyR).1
  subst hKeyEq
  obtain ⟨mode, hmodeR, h⟩ := SvmPeel.bind_pureM_ok h
  have hModeEq : mode = 1 := ((loadU8_ok_iff ..).mp hmodeR).1.trans hm
  subst hModeEq
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨st, hstR, h⟩ := SvmPeel.bind_pureM_ok h
  have hStEq : (Market.read s m).status = st := ((loadU8_ok_iff ..).mp hstR).1.symm
  obtain ⟨s1, _, _, fClk, stClk, h⟩ := step_clock (room.mono (by decide)) h
  have bClk := BookReadPres.of_stack qf (fClk.to_memStackOr room.2)
  have hK1 := hK.of_stack (fClk.to_memStackOr room.2)
  have r1 := stClk.room_after (need := 1016) room
  obtain ⟨mid, hmidR, h⟩ := SvmPeel.bind_pureM_ok h
  have hMid1 : (Market.read s1 m).marketId = mid := ((loadU64_ok_iff ..).mp hmidR).1.symm
  have h01 : ((1 : UInt8) == 0) = false := by decide
  obtain ⟨hStReq, h⟩ := SvmPeel.bind_require_ok h
  have hNotRes0 : (Market.read s m).status ≠ STATUS_RESOLVED := by
    have hOr : st = STATUS_ACTIVE ∨ st = STATUS_WINDDOWN := by
      simpa only [Bool.or_eq_true, beq_iff_eq] using hStReq
    rw [hStEq]
    rcases hOr with rfl | rfl
    · decide
    · decide
  obtain ⟨iL, hLocL, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.findLegLoop_pureM _ _ _⟩) h
  obtain ⟨iS, hLocS, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.findLegLoop_pureM _ _ _⟩) h
  obtain ⟨hIdxReq, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hIdxReq
  have hiL : iL.toNat < 8 := hIdxReq.1
  have hiS : iS.toNat < 8 := hIdxReq.2
  have hActL1 : (Leg.read s1 (legPtrAt pL iL)).active ≠ 0 :=
    (findLegLoop_spec (h := hLocL)).2.elim (·.2.2.1.1) fun h0 => absurd (h0.1 ▸ hiL) (by decide)
  have hMidL1 : (Leg.read s1 (legPtrAt pL iL)).marketId = mid :=
    (findLegLoop_spec (h := hLocL)).2.elim (·.2.2.1.2) fun h0 => absurd (h0.1 ▸ hiL) (by decide)
  have hActS1 : (Leg.read s1 (legPtrAt pS iS)).active ≠ 0 :=
    (findLegLoop_spec (h := hLocS)).2.elim (·.2.2.1.1) fun h0 => absurd (h0.1 ▸ hiS) (by decide)
  have hMidS1 : (Leg.read s1 (legPtrAt pS iS)).marketId = mid :=
    (findLegLoop_spec (h := hLocS)).2.elim (·.2.2.1.2) fun h0 => absurd (h0.1 ▸ hiS) (by decide)
  obtain ⟨⟨⟩, hLML, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.legRequireMarket_pure _ _ _⟩) h
  obtain ⟨⟨⟩, hLMS, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨TypedLiqMode1.legRequireMarket_pure _ _ _⟩) h
  have hMktL1 : (Leg.read s1 (legPtrAt pL iL)).market = mk :=
    ((Leg.require_market_ok_iff ..).mp hLML).1.trans hK1.val
  have hMktS1 : (Leg.read s1 (legPtrAt pS iS)).market = mk :=
    ((Leg.require_market_ok_iff ..).mp hLMS).1.trans hK1.val
  obtain ⟨sL, hsLR, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨sS, hsSR, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hSides, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, beq_iff_eq] at hSides
  have hSideL1 : (Leg.read s1 (legPtrAt pL iL)).side = SIDE_LONG :=
    ((loadU8_ok_iff ..).mp hsLR).1.symm.trans hSides.1
  have hSideS1 : (Leg.read s1 (legPtrAt pS iS)).side = SIDE_SHORT :=
    ((loadU8_ok_iff ..).mp hsSR).1.symm.trans hSides.2
  obtain ⟨_, s2, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSL, sbL, hSLo⟩ := settle_book_quad qf hiL (r1.mono (by decide)) hSetL
  have r2 := stSL.room_after (need := 960) r1
  obtain ⟨_, s3, hSetS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSS, sbS, hSSo⟩ := settle_book_quad qf.swap hiS (r2.mono (by decide)) hSetS
  have r3 := stSS.room_after (need := 904) r2
  obtain ⟨oiL, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨oiS, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rLegL, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rLegS, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rMktL, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rMktS, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨redL, s3a, hSC1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, stSC1, memSC1⟩ := sideCapAndRedU64_bounds (r3.mono (by decide)) hSC1
  have bSC1 := BookReadPres.of_stack qf memSC1
  have r3a := stSC1.room_after (need := 888) r3
  obtain ⟨redS, s4, hSC2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, stSC2, memSC2⟩ := sideCapAndRedU64_bounds (r3a.mono (by decide)) hSC2
  have bSC2 := BookReadPres.of_stack qf memSC2
  have r4 := stSC2.room_after (need := 872) r3a
  have bSC := bSC1.trans bSC2
  obtain ⟨_, s5, hBil, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨redL', redS', -, -, stB, hdB, hmidB, hstB, hpoolB, hpnlB, hrlB, hrsB, hactB, hothBL, hothBS,
      hBLAct, hBLMkt, hBLMid, hBLPnl, hBLSide, hBLRaw, hBLLock,
      hBSAct, hBSMkt, hBSMid, hBSPnl, hBSSide, hBSRaw, hBSLock⟩ :=
    bilateralReduceCore_book qf hiL hiS (r4.mono (by decide)) hBil
  have r5 := stB.room_after (need := 760) r4
  obtain ⟨_, s6, hSp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSp, bSp⟩ := BookReadPres.of_spread qf.swap (r5.mono (by decide)) hSp
  have r6 := stSp.room_after (need := 744) r5
  obtain ⟨s7, stIm, bIm, h⟩ := optIm_cont qf (r6.mono (by decide)) h
  have r7 := stIm.room_after (need := 424) r6
  have bPost := bSp.swap.trans bIm
  obtain ⟨_, s8, hFL, hFS⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hdFL, hmFL, hothFL, hFLc, hFLwf⟩ := freeLegIfEmpty_book qf.pfL hiL hFL
  obtain ⟨_, _, _, _, _, memFL, hspFL, _⟩ := freeLegIfEmpty_pres qf.pfL hiL hFL
  have stFL : StackStep s7 s8 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hspFL
  have hFLo := quad_pfl1_other qf (memFL.to_memStackOr r7.2)
  have r8 := stFL.room_after (need := 424) r7
  obtain ⟨hdFS, hmFS, hothFS, hFSc, hFSwf⟩ := freeLegIfEmpty_book qf.pfS hiS hFS
  obtain ⟨_, _, _, _, _, memFS, hspFS, _⟩ := freeLegIfEmpty_pres qf.pfS hiS hFS
  have stFS : StackStep s8 s' 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hspFS
  have hFSo := quad_pfl1_other qf.swap (memFS.to_memStackOr r8.2)
  have hStAll : StackStep s s' 1056 :=
    ((((((((stClk.trans stSL).trans stSS).trans stSC1).trans stSC2).trans stB).trans stSp).trans stIm).trans
      (stFL.trans stFS)).mono (by decide)
  have hOthL (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ iL) :
      Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j) :=
    (hFSo j hj).trans ((hothFL j hj hne).trans ((bPost.legs1 j hj).trans
      ((hothBL j hj hne).trans ((bSC.legs1 j hj).trans ((hSSo j hj).trans
        ((sbL.otherLeg j hj hne).trans (bClk.legs1 j hj)))))))
  have hOthS (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ iS) :
      Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    (hothFS j hj hne).trans ((hFLo j hj).trans ((bPost.legs2 j hj).trans
      ((hothBS j hj hne).trans ((bSC.legs2 j hj).trans ((sbS.otherLeg j hj hne).trans
        ((hSLo j hj).trans (bClk.legs2 j hj)))))))
  have hMid0 : mid = (Market.read s m).marketId := hMid1.symm.trans bClk.mid
  have hL0 : Leg.read s1 (legPtrAt pL iL) = Leg.read s (legPtrAt pL iL) := bClk.legs1 iL hiL
  have hS0 : Leg.read s1 (legPtrAt pS iS) = Leg.read s (legPtrAt pS iS) := bClk.legs2 iS hiS
  have hL4 : Leg.read s4 (legPtrAt pL iL) = Leg.read s2 (legPtrAt pL iL) :=
    (bSC.legs1 iL hiL).trans (hSSo iL hiL)
  have hS4 : Leg.read s4 (legPtrAt pS iS) = Leg.read s3 (legPtrAt pS iS) := bSC.legs2 iS hiS
  have hL5Act : (Leg.read s5 (legPtrAt pL iL)).active = (Leg.read s1 (legPtrAt pL iL)).active := by
    rw [hBLAct, hL4, sbL.legAct]
  have hS5Act : (Leg.read s5 (legPtrAt pS iS)).active = (Leg.read s1 (legPtrAt pS iS)).active := by
    rw [hBSAct, hS4, sbS.legAct, hSLo iS hiS]
  have hL5Mkt : (Leg.read s5 (legPtrAt pL iL)).market = mk := by rw [hBLMkt, hL4, sbL.legMkt, hMktL1]
  have hS5Mkt : (Leg.read s5 (legPtrAt pS iS)).market = mk := by rw [hBSMkt, hS4, sbS.legMkt, hSLo iS hiS, hMktS1]
  have hL5Mid : (Leg.read s5 (legPtrAt pL iL)).marketId = (Market.read s m).marketId := by
    rw [hBLMid, hL4, sbL.legMid, hMidL1, hMid0]
  have hS5Mid : (Leg.read s5 (legPtrAt pS iS)).marketId = (Market.read s m).marketId := by
    rw [hBSMid, hS4, sbS.legMid, hSLo iS hiS, hMidS1, hMid0]
  have hL4Raw : (Leg.read s4 (legPtrAt pL iL)).rawBasis = (Leg.read s1 (legPtrAt pL iL)).rawBasis := by
    rw [hL4, sbL.legRaw]
  have hS4Raw : (Leg.read s4 (legPtrAt pS iS)).rawBasis = (Leg.read s1 (legPtrAt pS iS)).rawBasis := by
    rw [hS4, sbS.legRaw, hSLo iS hiS]
  have hL4Side : (Leg.read s4 (legPtrAt pL iL)).side = SIDE_LONG := by rw [hL4, sbL.legSide, hSideL1]
  have hS4Side : (Leg.read s4 (legPtrAt pS iS)).side = SIDE_SHORT := by rw [hS4, sbS.legSide, hSLo iS hiS, hSideS1]
  have hL7 : Leg.read s7 (legPtrAt pL iL) = Leg.read s5 (legPtrAt pL iL) := bPost.legs1 iL hiL
  have hS8 : Leg.read s8 (legPtrAt pS iS) = Leg.read s5 (legPtrAt pS iS) := (hFLo iS hiS).trans (bPost.legs2 iS hiS)
  have hFLslot := slot_contributions_free (mk := mk) hFLc
  have hFSslot := slot_contributions_free (mk := mk) hFSc
  have hL1 := svmPfl_single_slot (mk := mk) hiL hOthL
  have hS1 := svmPfl_single_slot (mk := mk) hiS hOthS
  refine ⟨hStAll, ⟨?_, ?_, ?_, fun _ => by
      rw [hmFS, hmFL, bPost.status, hstB, bSC.status]
      exact sbS.notRes (sbL.notRes (by
        rw [bClk.status]
        exact hNotRes0)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hResB : ResidualDelta s4 s5 d m := by
      unfold ResidualDelta
      rw [hdB, hpoolB]
    exact ((bClk.res.trans sbL.res).trans sbS.res).trans (bSC.res.trans
      (hResB.trans (bPost.res.trans (ResidualDelta.of_reads (hdFS.trans hdFL) (hmFS.trans hmFL)))))
  · rw [congrArg Dex.nextMarketId hdFS, congrArg Dex.nextMarketId hdFL, bPost.nextId,
      congrArg Dex.nextMarketId hdB, bSC.nextId, sbS.nextId, sbL.nextId, bClk.nextId]
  · rw [congrArg Market.marketId hmFS, congrArg Market.marketId hmFL, bPost.mid, hmidB,
      bSC.mid, sbS.mid, sbL.mid, bClk.mid]
  · intro wp
    have hHalfL : HalfLegWf (Leg.read s7 (legPtrAt pL iL)) :=
      hL7.symm ▸ close_halfLegWf (Or.inl rfl) hL4Side hBLSide hBLRaw hBLLock
    refine svmPflWf_single_slot hiL wp hOthL ((hFSo iL hiL).symm ▸ hFLwf hHalfL) ?_
    rcases hFLc with heq | ⟨hz, _⟩
    · exact Or.inr (Or.inl ⟨hL0 ▸ hActL1, by rw [hFSo iL hiL, heq, hL7, hL5Mid, ← hL0, hMidL1, hMid0]⟩)
    · exact Or.inl (by
        rw [hFSo iL hiL, hz]
        rfl)
  · intro ws
    have hHalfS : HalfLegWf (Leg.read s8 (legPtrAt pS iS)) :=
      hS8.symm ▸ close_halfLegWf (Or.inr rfl) hS4Side hBSSide hBSRaw hBSLock
    refine svmPflWf_single_slot hiS ws hOthS (hFSwf hHalfS) ?_
    rcases hFSc with heq | ⟨hz, _⟩
    · exact Or.inr (Or.inl ⟨hS0 ▸ hActS1, by rw [heq, hS8, hS5Mid, ← hS0, hMidS1, hMid0]⟩)
    · exact Or.inl (by
        rw [hz]
        rfl)
  · intro j hj
    exact if he : j = iL then he ▸ hFLc.elim (fun heq => Or.inr (Or.inr
        ⟨by rw [hFSo iL hiL, heq, hL7, hL5Mkt], by rw [hFSo iL hiL, heq, hL7, hL5Mid]⟩))
        (fun ⟨hz, _⟩ => Or.inr (Or.inl (congrArg Leg.active ((hFSo iL hiL).trans hz))))
      else Or.inl (hOthL j hj he)
  · intro j hj
    by_cases he : j = iS
    · subst j
      rcases hFSc with heq | ⟨hz, _⟩
      · exact Or.inr (Or.inr ⟨by rw [heq, hS8, hS5Mkt], by rw [heq, hS8, hS5Mid]⟩)
      · exact Or.inr (Or.inl (by
          rw [hz]
          rfl))
    · exact Or.inl (hOthS j hj he)
  · intro mk' hne
    have h1 := svmPfl_single_slot (mk := mk') hiL hOthL
    have hfr := slot_contributions_free (mk := mk') hFLc
    rw [hFSo iL hiL, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2, hL7, ← hL0] at h1
    simp only [slotLong, slotShort, slotActive, slotPosPnl, hL5Mkt, hMktL1, Ne.symm hne,
      and_false, false_and, ↓reduceIte, Nat.add_zero] at h1
    exact h1
  · intro mk' hne
    have h1 := svmPfl_single_slot (mk := mk') hiS hOthS
    have hfr := slot_contributions_free (mk := mk') hFSc
    rw [hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2, hS8, ← hS0] at h1
    simp only [slotLong, slotShort, slotActive, slotPosPnl, hS5Mkt, hMktS1, Ne.symm hne,
      and_false, false_and, ↓reduceIte, Nat.add_zero] at h1
    exact h1
  · intro _ _
    have hL := hL1.1
    have hS := hS1.1
    rw [hFSo iL hiL, hFLslot.1, hL7, ← hL0] at hL
    rw [hFSslot.1, hS8, ← hS0] at hS
    have hm4 := congrArg UInt64.toNat (bSC.rawL.trans (sbS.rawL.trans (sbL.rawL.trans bClk.rawL)))
    have hS5notL : (Leg.read s5 (legPtrAt pS iS)).side ≠ SIDE_LONG := by
      rw [hBSSide, hS4Side]
      split
      · decide
      · decide
    exact close_deltaL hL hS (by
        rw [congrArg Market.rawBasisLong hmFS, congrArg Market.rawBasisLong hmFL, bPost.rawL]
        omega)
      hL5Act hL5Mkt hActL1 hMktL1 hSideL1 hS5Act hS5Mkt hActS1 hMktS1 hSideS1
      hBLSide hBLRaw hL4Side hL4Raw hS5notL
  · intro _ _
    have hL := hL1.2.1
    have hS := hS1.2.1
    rw [hFSo iL hiL, hFLslot.2.1, hL7, ← hL0] at hL
    rw [hFSslot.2.1, hS8, ← hS0] at hS
    have hm4 := congrArg UInt64.toNat (bSC.rawS.trans (sbS.rawS.trans (sbL.rawS.trans bClk.rawS)))
    have hL5notS : (Leg.read s5 (legPtrAt pL iL)).side ≠ SIDE_SHORT := by
      rw [hBLSide, hL4Side]
      split
      · decide
      · decide
    exact close_deltaS hL hS (by
        rw [congrArg Market.rawBasisShort hmFS, congrArg Market.rawBasisShort hmFL, bPost.rawS]
        omega)
      hL5Act hL5Mkt hActL1 hMktL1 hSideL1 hS5Act hS5Mkt hActS1 hMktS1 hSideS1
      hBSSide hBSRaw hS4Side hS4Raw hL5notS
  · intro _ _
    have hL := hL1.2.2.1
    have hS := hS1.2.2.1
    rw [hFSo iL hiL, hFLslot.2.2.1, hL7, ← hL0] at hL
    rw [hFSslot.2.2.1, hS8, ← hS0] at hS
    have hm4 := congrArg UInt64.toNat (bSC.actL.trans (sbS.actL.trans (sbL.actL.trans bClk.actL)))
    exact close_deltaA hL hS (by
        rw [congrArg Market.activeLegs hmFS, congrArg Market.activeLegs hmFL, bPost.actL]
        omega)
      hL5Act hL5Mkt hActL1 hMktL1 hSideL1 hS5Act hS5Mkt hActS1 hMktS1 hSideS1
      (hL4Side ▸ hBLSide) (hS4Side ▸ hBSSide)
  · intro _ _
    have hL := hL1.2.2.2
    have hS := hS1.2.2.2
    rw [hFSo iL hiL, hFLslot.2.2.2, hL7, ← hL0] at hL
    rw [hFSslot.2.2.2, hS8, ← hS0] at hS
    rw [congrArg Market.totalPosPnl hmFS, congrArg Market.totalPosPnl hmFL, bPost.pnl, hpnlB, bSC.pnl]
    have hPnlL := sbL.pnl
    have hPnlS := sbS.pnl
    rw [hSLo iS hiS] at hPnlS
    rw [bClk.pnl] at hPnlL
    simp only [slotPosPnl, hL5Act, hL5Mkt, hActL1, hMktL1, hS5Act, hS5Mkt, hActS1, hMktS1,
      hBLPnl, hBSPnl, hL4, hS4, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hL hS
    omega

end Percolator.Verify.AbstractWindDownBookTradeCore1C

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownBookTradeCore1C."
