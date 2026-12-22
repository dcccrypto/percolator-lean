import Percolator.Verify.TypedAdlReducePrims

/-!
Post-ADL (`oi ≤ rawBasis`) constructive forward existence for `bilateralReduceCore`
with `requirePosRemEff = true`. Covers both healthy (`oi = rawBasis`) and ADL-haircutted
(`0 < oi < rawBasis`) markets, and both full and partial closes on each side.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedAdlBilateralReduce

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedAdlReducePrims Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1Exists (Below foreign_leg hdr_pfl)
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedTradeWire3

private theorem step_zero {s : SvmState} {k : Nat} : StackStep s s k :=
  ⟨Nat.sub_le _ _, Nat.le_refl _⟩

private theorem remCap_step (rem oi raw : UInt64) (s : SvmState) (hadl : oi ≤ raw)
    (hPos : rem > 0 → 0 < (legCloseCapVal rem oi raw).toNat) (room : StackRoom s 8) :
    ∃ t, (if rem > 0 then do
            SolanaM.require ((← legCloseCap rem oi raw) > 0) PErr.invalidParams
          else pure ()) s = .ok () t ∧
      StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  by_cases h0 : rem > 0
  · simp only [h0, ↓reduceIte]
    obtain ⟨t, hcap, hst, hmem, _, _⟩ := legCloseCap_adl_ok rem oi raw s hadl room
    refine ⟨t, bind_step hcap ?_, hst, hmem⟩
    have hgt : decide (legCloseCapVal rem oi raw > 0) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (hPos h0))
    simp only [SolanaM.require, hgt, ↓reduceIte]
    rfl
  · simp only [h0, ↓reduceIte]
    exact ⟨s, rfl, step_zero, MemStackOr.refl _ _⟩

private theorem remCap_cont {rem oi raw : UInt64} {s t u : SvmState} {rest : SolanaM Unit}
    (h1 : (if rem > 0 then do
            SolanaM.require ((← legCloseCap rem oi raw) > 0) PErr.invalidParams
          else pure ()) s = .ok () t)
    (h2 : rest t = .ok () u) :
    (if rem > 0 then do
      SolanaM.require ((← legCloseCap rem oi raw) > 0) PErr.invalidParams
      rest
     else rest) s = .ok () u := by
  by_cases h0 : rem > 0
  · simp only [h0, ↓reduceIte] at h1 ⊢
    obtain ⟨v, sv, hv, hr⟩ := (bind_ok_iff ..).mp h1
    exact bind_step hv (bind_step hr h2)
  · simp only [h0, ↓reduceIte] at h1 ⊢
    cases h1
    exact h2

/-- Post-ADL effective-reduction selection step (#236/#237): a remainder with a positive close cap
    keeps the requested reduction `red`. -/
private theorem pick_step (rem other oi raw red full : UInt64) (s : SvmState) (hadl : oi ≤ raw)
    (hPos : rem > 0 → 0 < (legCloseCapVal rem oi raw).toNat) (room : StackRoom s 8) :
    ∃ t, StackStep s t 8 ∧ MemStackOr s t (fun _ => False) ∧
      ∀ {k : UInt64 → SolanaM Unit} {u : SvmState}, k red t = .ok () u →
      ((do
        let v ←
          if true && rem > 0 then
            let cap ← legCloseCap rem oi raw
            if other > 0 then
              SolanaM.require (cap > 0) PErr.invalidParams
              pure red
            else if cap == 0 then
              pure full
            else
              pure red
          else
            pure red
        k v) : SolanaM Unit) s = .ok () u := by
  by_cases h0 : rem > 0
  · obtain ⟨t, hcap, hst, hmem, _, _⟩ := legCloseCap_adl_ok rem oi raw s hadl room
    exact ⟨t, hst, hmem, fun hk => pick_red_pos h0 hcap (UInt64.lt_iff_toNat_lt.mpr (hPos h0)) hk⟩
  · exact ⟨s, step_zero, MemStackOr.refl _ _, fun hk => pick_red_zero h0 hk⟩

private theorem word_of_nat {x : UInt64} {n : Nat} (h : x.toNat = n) : x = UInt64.ofNat n := by
  rw [← h]
  exact UInt64.ofNat_toNat.symm

/-- Post-ADL `bilateralReduceCore` forward existence (`requirePosRemEff = true`) for arbitrary
    `0 < M.oiLong ≤ M.rawBasisLong`, `0 < M.oiShort ≤ M.rawBasisShort`, `0 < qty ≤ min(capL, capS)`. -/
theorem bilateralReduceCore_adl_exists {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS : UInt64} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (qty curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} {LL LS : Leg}
    (cL : Ctx s0 s d m pL (legPtrAt pL slotL) D M HL LL)
    (cS : Ctx s0 s d m pS (legPtrAt pS slotS) D M HS LS)
    (room : StackRoom s 112)
    (hsL : LL.side ≠ SIDE_FLAT) (hsS : LS.side ≠ SIDE_FLAT)
    (hoiL : 0 < M.oiLong.toNat) (hoiS : 0 < M.oiShort.toNat)
    (hadlL : M.oiLong ≤ M.rawBasisLong) (hadlS : M.oiShort ≤ M.rawBasisShort)
    (hMktL : LL.rawBasis ≤ M.rawBasisLong) (hMktS : LS.rawBasis ≤ M.rawBasisShort)
    (hq : 0 < qty.toNat)
    (hCapL : qty ≤ sideCapVal M.oiLong M.rawBasisLong LL.rawBasis)
    (hCapS : qty ≤ sideCapVal M.oiShort M.rawBasisShort LS.rawBasis)
    (hRemL : LL.rawBasis - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty > 0 →
      0 < (legCloseCapVal (LL.rawBasis - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
        (M.oiLong - qty) (M.rawBasisLong - sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).toNat)
    (hRemS : LS.rawBasis - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty > 0 →
      0 < (legCloseCapVal (LS.rawBasis - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)
        (M.oiShort - qty) (M.rawBasisShort - sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)).toNat)
    (hCntL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
      1 ≤ M.activeLegs.toNat)
    (hCntS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
      1 ≤ (debitedMkt M LL (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)).activeLegs.toNat)
    (hFullMmL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
      (if HL.totalMm ≥ LL.cachedMm then HL.totalMm - LL.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullImL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty →
      (if HL.totalIm ≥ LL.cachedIm then HL.totalIm - LL.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullMmS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
      (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullImS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty →
      (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFitsL : SyncFits (debitedLeg LL (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty))
      (debitedMkt (baseRedMktAdl M qty (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
        (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
        LL (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)) HL)
    (hFitsS : SyncFits (debitedLeg LS (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
      (reducedMktAdl M LL LS qty (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
        (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)) HS) :
    let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
    let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
    let M3 := reducedMktAdl M LL LS qty redL redS
    ∃ t, bilateralReduceCore m pL pS slotL slotS qty redL redS curSlot true s = .ok () t ∧
      StackStep s t 112 ∧ MemStackOr s t (QuadWall d m pL pS) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
      Ctx t t d m pL (legPtrAt pL slotL) D M3
        (reducedHdrAdl HL LL M3 redL) (reducedLegAdl HL LL M3 redL curSlot) ∧
      Ctx t t d m pS (legPtrAt pS slotS) D M3
        (reducedHdrAdl HS LS M3 redS) (reducedLegAdl HS LS M3 redS curSlot) := by
  dsimp only
  let redL := sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty
  let redS := sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty
  let M1 := baseRedMktAdl M qty redL redS
  let M2 := debitedMkt M1 LL redL
  let M3 := reducedMktAdl M LL LS qty redL redS
  have fL := qf.pfL.leg hiL
  have fS := qf.pfS.leg hiS
  obtain ⟨hRedLPos, hRedLLeg, hRedLMkt, hPostAdlL⟩ := sideRedVal_props hoiL hadlL hMktL hq hCapL
  obtain ⟨hRedSPos, hRedSLeg, hRedSMkt, hPostAdlS⟩ := sideRedVal_props hoiS hadlS hMktS hq hCapS
  change 0 < redL.toNat at hRedLPos
  change redL ≤ LL.rawBasis at hRedLLeg
  change redL ≤ M.rawBasisLong at hRedLMkt
  change M.oiLong - qty ≤ M.rawBasisLong - redL at hPostAdlL
  change 0 < redS.toNat at hRedSPos
  change redS ≤ LS.rawBasis at hRedSLeg
  change redS ≤ M.rawBasisShort at hRedSMkt
  change M.oiShort - qty ≤ M.rawBasisShort - redS at hPostAdlS
  have hqOiL : qty ≤ M.oiLong := UInt64.le_trans hCapL (sideCapVal_toNat hoiL hadlL hMktL).2
  have hqOiS : qty ≤ M.oiShort := UInt64.le_trans hCapS (sideCapVal_toNat hoiS hadlS hMktS).2
  have hReq1 : (decide (qty ≤ M.oiLong) && decide (qty ≤ M.oiShort) && decide (redL > 0) &&
      decide (redS > 0) && decide (M.rawBasisLong ≥ redL) && decide (M.rawBasisShort ≥ redS)) = true := by
    simp [hqOiL, hqOiS, UInt64.lt_iff_toNat_lt, hRedLPos, hRedSPos, hRedLMkt, hRedSMkt]
  have hReq2 : (decide (LL.rawBasis ≥ redL) && decide (LS.rawBasis ≥ redS) &&
      decide (M.rawBasisLong ≥ LL.rawBasis) && decide (M.rawBasisShort ≥ LS.rawBasis)) = true := by
    simp [hRedLLeg, hRedSLeg, hMktL, hMktS]
  have hReq3 : (decide (M.oiLong - qty ≤ M.rawBasisLong - redL) &&
      decide (M.oiShort - qty ≤ M.rawBasisShort - redS)) = true := by
    simp [hPostAdlL, hPostAdlS]
  obtain ⟨sA, spA, mA, hPickL⟩ :=
    pick_step (LL.rawBasis - redL) (LS.rawBasis - redS) (M.oiLong - qty) (M.rawBasisLong - redL) redL
      LL.rawBasis s hPostAdlL hRemL (room.mono (by omega))
  have roomA : StackRoom sA 104 := spA.room_after room
  obtain ⟨sB, spB, mB, hPickS⟩ :=
    pick_step (LS.rawBasis - redS) (LL.rawBasis - redL) (M.oiShort - qty) (M.rawBasisShort - redS) redS
      LS.rawBasis sA hPostAdlS hRemS (roomA.mono (by omega))
  have roomB : StackRoom sB 96 := spB.room_after roomA
  obtain ⟨sC, hAdlL, spC, mC, _, _⟩ :=
    deriveAdlU64_adl_ok (M.oiLong - qty) (M.rawBasisLong - redL) sB hPostAdlL (roomB.mono (by omega))
  have roomC : StackRoom sC 88 := spC.room_after roomB
  obtain ⟨sD, hAdlS, spD, mD, _, _⟩ :=
    deriveAdlU64_adl_ok (M.oiShort - qty) (M.rawBasisShort - redS) sC hPostAdlS (roomC.mono (by omega))
  have roomD : StackRoom sD 80 := spD.room_after roomC
  have sp0D : StackStep s sD 32 := ((spA.trans spB).trans spC).trans spD
  have m0D : MemStackOr s sD (fun _ => False) := ((mA.trans_same mB).trans_same mC).trans_same mD
  have cLD0 : Ctx s sD d m pL (legPtrAt pL slotL) D M HL LL :=
    (⟨cL.rd, cL.rm, cL.rh, cL.rl, MemStackOr.refl _ _⟩ : Ctx s s d m pL _ D M HL LL).stackOnly fL m0D
  have cSD0 : Ctx s sD d m pS (legPtrAt pS slotS) D M HS LS :=
    (⟨cS.rd, cS.rm, cS.rh, cS.rl, MemStackOr.refl _ _⟩ : Ctx s s d m pS _ D M HS LS).stackOnly fS m0D
  have cLD : Ctx sD sD d m pL (legPtrAt pL slotL) D M HL LL :=
    ⟨cLD0.rd, cLD0.rm, cLD0.rh, cLD0.rl, MemStackOr.refl _ _⟩
  have cSD : Ctx sD sD d m pS (legPtrAt pS slotS) D M HS LS :=
    ⟨cSD0.rd, cSD0.rm, cSD0.rh, cSD0.rl, MemStackOr.refl _ _⟩
  obtain ⟨s1, hs1, sp1, c1L⟩ := ctx_set_Market_oiLong fL cLD (M.oiLong - qty)
  obtain ⟨s2, hs2, sp2, c2L⟩ := ctx_set_Market_oiShort fL c1L (M.oiShort - qty)
  obtain ⟨s3, hs3, sp3, c3L⟩ := ctx_set_Market_rawBasisLong fL c2L (M.rawBasisLong - redL)
  obtain ⟨s4, hs4, sp4, c4L⟩ := ctx_set_Market_rawBasisShort fL c3L (M.rawBasisShort - redS)
  obtain ⟨s5, hs5, sp5, c5L⟩ := ctx_set_Market_adlLong fL c4L
    (deriveAdlVal (M.oiLong - qty) (M.rawBasisLong - redL))
  obtain ⟨s6, hs6, sp6, c6L⟩ := ctx_set_Market_adlShort fL c5L
    (deriveAdlVal (M.oiShort - qty) (M.rawBasisShort - redS))
  have sp6Eq : s6.stackSp = sD.stackSp := sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))
  have room6 : StackRoom s6 40 := (roomD.mono (by omega)).of_sp_eq sp6Eq
  have c6L' : Ctx sD s6 d m pL (legPtrAt pL slotL) D M1 HL LL := c6L
  obtain ⟨s7, nML, nIL, hDebL, sp7, hnML, hnIL, c7L, _⟩ :=
    debitLegRaw_reduce_exists qf.pfL hiL redL curSlot c6L' room6 hsL hRedLPos hRedLLeg
      hCntL hFullMmL hFullImL hFitsL
  have c7S : Ctx s7 s7 d m pS (legPtrAt pS slotS) D M2 HS LS :=
    quad_transport_other_pfl qf hiS hiL c7L cSD
  have room7 : StackRoom s7 40 := by
    have h1 := sp7.1
    have h2 := sp7.2
    have h3 := roomD.1
    have h4 := roomD.2
    rw [sp6Eq] at h1 h2
    exact ⟨by omega, by omega⟩
  have hCntS' : LS.rawBasis = redS → 1 ≤ M2.activeLegs.toNat := by
    intro hEq
    have h0 : 1 ≤ (debitedMkt M LL redL).activeLegs.toNat := hCntS hEq
    dsimp only [M2, debitedMkt, M1, baseRedMktAdl] at h0 ⊢
    by_cases hL : LL.rawBasis = redL
    · simp only [hL, ↓reduceIte] at h0 ⊢
      exact h0
    · simp only [hL, ↓reduceIte] at h0 ⊢
      exact h0
  have hMinM2 : M2.minMm = M.minMm := by
    dsimp only [M2, debitedMkt, M1, baseRedMktAdl]
    split
    · rfl
    · rfl
  obtain ⟨s8, nMS, nIS, hDebS, sp8, hnMS, hnIS, c8S, _⟩ :=
    debitLegRaw_reduce_exists qf.pfS hiS redS curSlot c7S room7 hsS hRedSPos hRedSLeg
      hCntS' (fun h => hMinM2.symm ▸ hFullMmS h) (fun h => hMinM2.symm ▸ hFullImS h) hFitsS
  have c7L0 : Ctx s7 s7 d m pL (legPtrAt pL slotL) D _ _ _ :=
    ⟨c7L.rd, c7L.rm, c7L.rh, c7L.rl, MemStackOr.refl _ _⟩
  have c8L_mid := quad_transport_other_pfl qf.swap hiL hiS c8S c7L0
  have hW_D7 := op17_wall_of_ctx fL c7L
  have hW_78 := op17_wall_of_ctx fS c8S
  have hWallD7 : MemStackOr sD s7 (QuadWall d m pL pS) :=
    MemStackOr.weaken (fun _ h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (hdr_pfl h)))
      · exact Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL hiL h)))) hW_D7
  have hWall78 : MemStackOr s7 s8 (QuadWall d m pL pS) :=
    MemStackOr.weaken (fun _ h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (hdr_pfl h)))
      · exact Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS hiS h)))) hW_78
  have hWall08 : MemStackOr s s8 (QuadWall d m pL pS) :=
    ((MemStackOr.weaken (fun _ h => h.elim) m0D).trans_same hWallD7).trans_same hWall78
  have hSpD8 : StackStep sD s8 80 := by
    have h1 := sp7.1
    have h2 := sp7.2
    have h3 := sp8.1
    have h4 := sp8.2
    rw [sp6Eq] at h1 h2
    exact ⟨by omega, Nat.le_trans h4 h2⟩
  have hOtherL : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      Leg.read s8 (legPtrAt pL j) = Leg.read s (legPtrAt pL j) := fun j hj hne =>
    (foreign_leg qf.swap hiS hj hW_78).trans
      ((Ctx.other_leg qf.pfL hiL hj hne.symm c7L).trans
        (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl m0D fun _ _ h => h))
  have hOtherS : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      Leg.read s8 (legPtrAt pS j) = Leg.read s (legPtrAt pS j) := fun j hj hne =>
    (Ctx.other_leg qf.pfS hiS hj hne.symm c8S).trans
      ((foreign_leg qf hiL hj hW_D7).trans
        (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl m0D fun _ _ h => h))
  have hFields := reducedMktAdl_fields M LL LS qty redL redS
  have hNmEq (bps : UInt64) :
      newMarginNat (debitedLeg LL redL) M2 bps = newMarginNat (debitedLeg LL redL) M3 bps :=
    newMarginNat_debitedMkt_eq M1 LL LS (debitedLeg LL redL) redL redS bps
  have hnML' : nML = UInt64.ofNat (newMarginNat (debitedLeg LL redL) M3 M3.mmBps) := by
    apply word_of_nat
    rw [hnML, hNmEq, hFields.2.2.2.2.2.2.2.2.1]
    rfl
  have hnIL' : nIL = UInt64.ofNat (newMarginNat (debitedLeg LL redL) M3 M3.imBps) := by
    apply word_of_nat
    rw [hnIL, hNmEq, hFields.2.2.2.2.2.2.2.1]
    rfl
  have hM2F : M2.mmBps = M.mmBps ∧ M2.imBps = M.imBps ∧ M2.lastOracleSlot = M.lastOracleSlot := by
    dsimp only [M2, debitedMkt, M1, baseRedMktAdl]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have hnMS' : nMS = UInt64.ofNat (newMarginNat (debitedLeg LS redS) M3 M3.mmBps) := by
    apply word_of_nat
    rw [hnMS, hM2F.1, hFields.2.2.2.2.2.2.2.2.1]
    rfl
  have hnIS' : nIS = UInt64.ofNat (newMarginNat (debitedLeg LS redS) M3 M3.imBps) := by
    apply word_of_nat
    rw [hnIS, hM2F.2.1, hFields.2.2.2.2.2.2.2.1]
    rfl
  have hOrM1 : M1.lastOracleSlot = M3.lastOracleSlot := hFields.2.2.2.2.2.2.2.2.2.1.symm
  have hOrM2 : M2.lastOracleSlot = M3.lastOracleSlot := hM2F.2.2.trans hOrM1
  refine ⟨s8, ?_, sp0D.trans hSpD8, hWall08, hOtherL, hOtherS, ?_, ?_⟩
  · unfold bilateralReduceCore
    refine bind_step (fieldRun Market.oiLong cL.rm) (bind_step (fieldRun Market.oiShort cL.rm)
      (bind_step (fieldRun Market.rawBasisLong cL.rm) (bind_step (fieldRun Market.rawBasisShort cL.rm)
      (bind_step (guard hReq1) (bind_step (fieldRun Leg.rawBasis cL.rl)
      (bind_step (fieldRun Leg.rawBasis cS.rl) (bind_step (guard hReq2)
      (bind_step (guard hReq3) ?_))))))))
    refine hPickL ?_
    refine hPickS ?_
    exact bind_step (guard hReq3) (bind_step hAdlL (bind_step hAdlS (bind_step hs1 (bind_step hs2
      (bind_step hs3 (bind_step hs4 (bind_step hs5 (bind_step hs6 (bind_step hDebL hDebS)))))))))
  · refine ⟨c8L_mid.rd, c8L_mid.rm, ?_, ?_, MemStackOr.refl _ _⟩
    · simpa only [reducedHdrAdl, hnML', hnIL'] using c8L_mid.rh
    · simpa only [reducedLegAdl, hnML', hnIL', hOrM1] using c8L_mid.rl
  · refine ⟨c8S.rd, c8S.rm, ?_, ?_, MemStackOr.refl _ _⟩
    · simpa only [reducedHdrAdl, hnMS', hnIS'] using c8S.rh
    · simpa only [reducedLegAdl, hnMS', hnIS', hOrM2] using c8S.rl

end Percolator.Verify.TypedAdlBilateralReduce

#print axioms Percolator.Verify.TypedAdlBilateralReduce.bilateralReduceCore_adl_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAdlBilateralReduce."
