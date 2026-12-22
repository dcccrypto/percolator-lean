import Percolator.Verify.AbstractWindDownBookTradeCoreOpen

/-!
# `tradeCore` Mode 1 (`bilateralReduceCore_book` & `close_book`) (Issue #146)

Proves `bilateralReduceCore_book` and `close_book` (`tradeCore`, `mode = 1`) preserving `TwoPflBookRel`.
-/

namespace Percolator.Verify.AbstractWindDownBookTradeCore1M

open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.MathSpecs TypedTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedPoolBucketTradeRules TypedKernelInvPfl AbstractWindDownBookKernels3 AbstractWindDownBookTradeRules
  AbstractWindDownBookTradeCore1

theorem optCloseCap_cont {d m pL pS r oi rm : Ptr} {k : SolanaM Unit} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 8)
    (h : (if r > 0 then do
        SolanaM.require ((← legCloseCap r oi rm) > 0) PErr.invalidParams
        k
      else k) s = .ok () t) :
    ∃ u, StackStep s u 8 ∧ BookReadPres d m pL pS s u ∧ Dex.read u d = Dex.read s d ∧ k u = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h1⟩ | ⟨_, h1⟩
  · obtain ⟨_, s1, hc, h2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨fc, stc⟩ := closeCap_frame room.1 room.2 hc
    obtain ⟨_, h3⟩ := SvmPeel.bind_require_ok h2
    have hMem := fc.to_memStackOr room.2
    exact ⟨s1, stc, BookReadPres.of_stack qf hMem, Dex.read_eq_of_memStackOr qf.pfL.vd hMem fun _ _ => id, h3⟩
  · exact ⟨s, StackStep.refl _ _, BookReadPres.refl d m pL pS s, rfl, h1⟩

theorem optIm_cont {d m pL pS freshCtx cur execPrice markP : Ptr} {k : SolanaM Unit} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 320)
    (h : (if execPrice != 0 && execPrice != markP then do
        if execPrice > markP then requirePortfolioIm pS freshCtx cur
        else requirePortfolioIm pL freshCtx cur
        k
      else k) s = .ok () t) :
    ∃ u, StackStep s u 320 ∧ BookReadPres d m pL pS s u ∧ k u = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases TypedTradeAndLiqSpecs.ifRun h1 with ⟨_, h2⟩ | ⟨_, h2⟩
    · obtain ⟨_, u, hI, hk⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨fI, stI⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf room.1 room.2 hI
      exact ⟨u, stI, BookReadPres.of_stack qf (fI.to_memStackOr room.2), hk⟩
    · obtain ⟨_, u, hI, hk⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨fI, stI⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf room.1 room.2 hI
      exact ⟨u, stI, BookReadPres.of_stack qf (fI.to_memStackOr room.2), hk⟩
  · exact ⟨s, StackStep.refl _ _, BookReadPres.refl d m pL pS s, h1⟩

/-- `bilateralReduceCore` decrements `rawBasisLong/Short`, `activeLegs` (per flattened leg),
    and both legs' `rawBasis` by the effective reductions `redL'`/`redS'` (#236/#237: the requested
    `redL`/`redS`, or the whole leg `rawBasis` of a 0-cap remainder), leaving `Dex`, `totalPosPnl`,
    `realizedPool`, and other legs unchanged. -/
theorem bilateralReduceCore_book {d m pL pS iL iS qty redL redS cur : Ptr} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) (room : StackRoom s 112)
    (h : bilateralReduceCore m pL pS iL iS qty redL redS cur true s = .ok () s') :
    ∃ redL' redS' : Ptr,
      (redL' = redL ∨ redL' = (Leg.read s (legPtrAt pL iL)).rawBasis) ∧
      (redS' = redS ∨ redS' = (Leg.read s (legPtrAt pS iS)).rawBasis) ∧
  StackStep s s' 112 ∧ Dex.read s' d = Dex.read s d ∧
      (Market.read s' m).marketId = (Market.read s m).marketId ∧
      (Market.read s' m).status = (Market.read s m).status ∧
      (Market.read s' m).realizedPool = (Market.read s m).realizedPool ∧
      (Market.read s' m).totalPosPnl = (Market.read s m).totalPosPnl ∧
      (Market.read s' m).rawBasisLong.toNat + redL'.toNat = (Market.read s m).rawBasisLong.toNat ∧
      (Market.read s' m).rawBasisShort.toNat + redS'.toNat = (Market.read s m).rawBasisShort.toNat ∧
      (Market.read s' m).activeLegs.toNat +
        (if (Leg.read s (legPtrAt pL iL)).rawBasis = redL' then 1 else 0) +
        (if (Leg.read s (legPtrAt pS iS)).rawBasis = redS' then 1 else 0) =
        (Market.read s m).activeLegs.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ iL → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ iS → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
      (Leg.read s' (legPtrAt pL iL)).active = (Leg.read s (legPtrAt pL iL)).active ∧
      (Leg.read s' (legPtrAt pL iL)).market = (Leg.read s (legPtrAt pL iL)).market ∧
      (Leg.read s' (legPtrAt pL iL)).marketId = (Leg.read s (legPtrAt pL iL)).marketId ∧
      (Leg.read s' (legPtrAt pL iL)).posPnl = (Leg.read s (legPtrAt pL iL)).posPnl ∧
      (Leg.read s' (legPtrAt pL iL)).side =
        (if (Leg.read s (legPtrAt pL iL)).rawBasis = redL' then SIDE_FLAT else (Leg.read s (legPtrAt pL iL)).side) ∧
      (Leg.read s' (legPtrAt pL iL)).rawBasis.toNat + redL'.toNat = (Leg.read s (legPtrAt pL iL)).rawBasis.toNat ∧
      ((Leg.read s (legPtrAt pL iL)).rawBasis = redL' → (Leg.read s' (legPtrAt pL iL)).lockedMm = 0) ∧
      (Leg.read s' (legPtrAt pS iS)).active = (Leg.read s (legPtrAt pS iS)).active ∧
      (Leg.read s' (legPtrAt pS iS)).market = (Leg.read s (legPtrAt pS iS)).market ∧
      (Leg.read s' (legPtrAt pS iS)).marketId = (Leg.read s (legPtrAt pS iS)).marketId ∧
      (Leg.read s' (legPtrAt pS iS)).posPnl = (Leg.read s (legPtrAt pS iS)).posPnl ∧
      (Leg.read s' (legPtrAt pS iS)).side =
        (if (Leg.read s (legPtrAt pS iS)).rawBasis = redS' then SIDE_FLAT else (Leg.read s (legPtrAt pS iS)).side) ∧
      (Leg.read s' (legPtrAt pS iS)).rawBasis.toNat + redS'.toNat = (Leg.read s (legPtrAt pS iS)).rawBasis.toNat ∧
      ((Leg.read s (legPtrAt pS iS)).rawBasis = redS' → (Leg.read s' (legPtrAt pS iS)).lockedMm = 0)
  := by
  obtain ⟨u, _, _, _, _, adlL', adlS', redL', redS', fr, -, -, h, facts⟩ :=
    TypedKernelInvPfl.reduction_prefix (room.mono (by decide)) h
  have hcL := facts.x_cases
  have hcS := facts.y_cases
  have hLeML : redL'.toNat ≤ (s.readU64 (m + Market.rawBasisLongOff)).toNat :=
    UInt64.le_iff_toNat_le.mp facts.x_le_mkt
  have hLeMS : redS'.toNat ≤ (s.readU64 (m + Market.rawBasisShortOff)).toNat :=
    UInt64.le_iff_toNat_le.mp facts.y_le_mkt
  have hLeLL : redL'.toNat ≤ (Leg.read s (legPtrAt pL iL)).rawBasis.toNat :=
    UInt64.le_iff_toNat_le.mp facts.x_le_leg
  have hLeLS : redS'.toNat ≤ (Leg.read s (legPtrAt pS iS)).rawBasis.toNat :=
    UInt64.le_iff_toNat_le.mp facts.y_le_leg
  obtain ⟨rfl, rfl, rfl, rfl, -, -, -, -, -, -, -, -⟩ := facts
  have memPre := fr.to_memStackOr room.2
  have bPre := BookReadPres.of_stack qf memPre
  have hdPre : Dex.read u d = Dex.read s d := Dex.read_eq_of_memStackOr qf.pfL.vd memPre fun _ _ => id
  have r4 : StackRoom u 80 := fr.room_after (need := 80) room
  unfold TypedKernelInvPfl.reductionTail at h
  obtain ⟨_, s5a, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5b, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5c, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5d, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5e, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5, h6, h⟩ := (bind_ok_iff ..).mp h
  have hMw : (do
      Market.set_oiLong m (s.readU64 (m + Market.oiLongOff) - qty)
      Market.set_oiShort m (s.readU64 (m + Market.oiShortOff) - qty)
      Market.set_rawBasisLong m (s.readU64 (m + Market.rawBasisLongOff) - redL')
      Market.set_rawBasisShort m (s.readU64 (m + Market.rawBasisShortOff) - redS')
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS' : SolanaM Unit) u = .ok () s5 := by
    simp only [bind_ok_iff]
    exact ⟨(), s5a, h1, (), s5b, h2, (), s5c, h3, (), s5d, h4, (), s5e, h5, h6⟩
  obtain ⟨stM, hdM, hmM, hlM1, hlM2⟩ := mktWrite_book qf r4.2 hMw
  have r5 := stM.room_after (need := 80) r4
  obtain ⟨_, s6, hDL, hDS⟩ := (bind_ok_iff ..).mp h
  have hLeLL5 : redL'.toNat ≤ (Leg.read s5 (legPtrAt pL iL)).rawBasis.toNat := by
    rw [hlM1 iL hiL, bPre.legs1 iL hiL]
    exact hLeLL
  obtain ⟨dLd, dLmid, dLst, dLpool, dLrl, dLrs, dLpnl, dLact, dLlact, dLlmkt, dLlmid, dLlpnl, dLlside,
      dLlraw, dLllock, dLoth⟩ := debitLegRaw_book qf.pfL hiL (r5.mono (by decide)) hLeLL5 hDL
  obtain ⟨stDL, hDLo⟩ := quad_rawLeg_other (side := none) qf hiL (r5.mono (by decide)) hDL
  have r6 := stDL.room_after (need := 40) r5
  have hLeLS6 : redS'.toNat ≤ (Leg.read s6 (legPtrAt pS iS)).rawBasis.toNat := by
    rw [hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS]
    exact hLeLS
  obtain ⟨dSd, dSmid, dSst, dSpool, dSrl, dSrs, dSpnl, dSact, dSlact, dSlmkt, dSlmid, dSlpnl, dSlside,
      dSlraw, dSllock, dSoth⟩ := debitLegRaw_book qf.pfS hiS r6 hLeLS6 hDS
  obtain ⟨stDS, hDSo⟩ := quad_rawLeg_other (side := none) qf.swap hiS r6 hDS
  refine ⟨redL', redS', hcL, hcS, (((fr.stack.trans stM).trans stDL).trans stDS).mono (by decide),
    dSd.trans (dLd.trans (hdM.trans hdPre)),
    dSmid.trans (dLmid.trans ((congrArg Market.marketId hmM).trans bPre.mid)),
    dSst.trans (dLst.trans ((congrArg Market.status hmM).trans bPre.status)),
    dSpool.trans (dLpool.trans ((congrArg Market.realizedPool hmM).trans bPre.pool)),
    dSpnl.trans (dLpnl.trans ((congrArg Market.totalPosPnl hmM).trans bPre.pnl)),
    by
      rw [dSrl, dLrl, hmM]
      change (s.readU64 (m + Market.rawBasisLongOff) - redL').toNat + redL'.toNat =
        (s.readU64 (m + Market.rawBasisLongOff)).toNat
      rw [u64_sub_toNat hLeML]
      omega,
    by
      rw [dSrs, dLrs, hmM]
      change (s.readU64 (m + Market.rawBasisShortOff) - redS').toNat + redS'.toNat =
        (s.readU64 (m + Market.rawBasisShortOff)).toNat
      rw [u64_sub_toNat hLeMS]
      omega,
    by
      rw [hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS] at dSact
      rw [hlM1 iL hiL, bPre.legs1 iL hiL, hmM] at dLact
      rw [bPre.actL] at dLact
      omega,
    fun j hj hne => (hDSo j hj).trans ((dLoth j hj hne).trans ((hlM1 j hj).trans (bPre.legs1 j hj))),
    fun j hj hne => (dSoth j hj hne).trans ((hDLo j hj).trans ((hlM2 j hj).trans (bPre.legs2 j hj))),
    by rw [hDSo iL hiL, dLlact, hlM1 iL hiL, bPre.legs1 iL hiL],
    by rw [hDSo iL hiL, dLlmkt, hlM1 iL hiL, bPre.legs1 iL hiL],
    by rw [hDSo iL hiL, dLlmid, hlM1 iL hiL, bPre.legs1 iL hiL],
    by rw [hDSo iL hiL, dLlpnl, hlM1 iL hiL, bPre.legs1 iL hiL],
    by rw [hDSo iL hiL, dLlside, hlM1 iL hiL, bPre.legs1 iL hiL],
    by
      rw [hDSo iL hiL, dLlraw, hlM1 iL hiL, bPre.legs1 iL hiL]
      omega,
    fun he => by
      rw [hDSo iL hiL]
      exact dLllock (by
        rw [hlM1 iL hiL, bPre.legs1 iL hiL]
        exact he),
    by rw [dSlact, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by rw [dSlmkt, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by rw [dSlmid, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by rw [dSlpnl, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by rw [dSlside, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS],
    by
      rw [dSlraw, hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS]
      omega,
    fun he => dSllock (by
      rw [hDLo iS hiS, hlM2 iS hiS, bPre.legs2 iS hiS]
      exact he)⟩

end Percolator.Verify.AbstractWindDownBookTradeCore1M

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownBookTradeCore1M."
