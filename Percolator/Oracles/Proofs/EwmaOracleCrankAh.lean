import Percolator.Oracles.Proofs.EwmaOracleCrank

/-!
# Percolator.Oracles.Proofs.EwmaOracleCrankAh

Pure after-hours fallback step & `[bandLo, bandHi]` band-clamp lemmas for
`Percolator.EwmaOracle.handleCrank` (`STATE_LIVE` stale/wide-conf fallback).
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

theorem ewo_cand_step_le {curMark nudge maxAllowed : UInt64} {premUp : Bool}
    (hCurLo : BPS_DEN ≤ curMark) (hCurHi : curMark ≤ MAX_PRICE)
    (hMaxLe : maxAllowed.toNat ≤ curMark.toNat) (hNudge : nudge ≤ maxAllowed) :
    let cand := if premUp then
        let up := curMark + nudge
        if up <= MAX_PRICE then up else MAX_PRICE
      else
        if curMark > nudge + BPS_DEN then curMark - nudge else BPS_DEN
    if premUp then curMark ≤ cand ∧ cand.toNat - curMark.toNat ≤ maxAllowed.toNat
    else cand ≤ curMark ∧ curMark.toNat - cand.toNat ≤ maxAllowed.toNat := by
  have hBps : BPS_DEN.toNat = 10000 := rfl
  have hMaxP : MAX_PRICE.toNat = 1000000000000 := rfl
  have hCurLoN := UInt64.le_iff_toNat_le.mp hCurLo
  have hCurHiN := UInt64.le_iff_toNat_le.mp hCurHi
  have hNudgeN := UInt64.le_iff_toNat_le.mp hNudge
  cases premUp with
  | true =>
    simp only [↓reduceIte]
    have hUpN : (curMark + nudge).toNat = curMark.toNat + nudge.toNat :=
      u64_add_toNat_noWrap (by omega)
    split
    · rename_i hLe
      exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), by omega⟩
    · rename_i hGt
      have hGtN : MAX_PRICE.toNat < (curMark + nudge).toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hGt
        omega
      exact ⟨hCurHi, by omega⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hNB : (nudge + BPS_DEN).toNat = nudge.toNat + BPS_DEN.toNat :=
      u64_add_toNat_noWrap (by omega)
    split
    · rename_i hGt
      have hGtN : (nudge + BPS_DEN).toNat < curMark.toNat := UInt64.lt_iff_toNat_lt.mp hGt
      have hSubN : (curMark - nudge).toNat = curMark.toNat - nudge.toNat :=
        UInt64.toNat_sub_of_le curMark nudge (UInt64.le_iff_toNat_le.mpr (by omega))
      exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), by omega⟩
    · rename_i hNotGt
      have hLeN : curMark.toNat ≤ (nudge + BPS_DEN).toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr hNotGt
        omega
      exact ⟨hCurLo, by omega⟩

/-- Pure after-hours fallback step analysis: given the after-hours `do`-block returning
    `nextMark ≠ curMark` on `s1`, proves `premBiased ∉ {0, PREM_ZERO}`, step-cap under
    valid market bounds, and exact `[bandLo, bandHi]` band clamp. -/
theorem ewo_crank_afterhours_facts
    {s1 : SvmState} {d mData : Ptr} {curSlot curMark lastSlot rawMaxMove maxAllowed nextMark : UInt64}
    {premBiased : UInt64} {ahBand : UInt16} {lastLive : UInt64}
    (hPbEq : s1.readU64 (mData + MktOff.premiumEwma) = premBiased)
    (hAhEq : s1.readU16 (d + EwoOff.ahBandBps) = ahBand)
    (hLLPEq : s1.readU64 (d + EwoOff.lastLivePrice) = lastLive)
    (hNeCur : nextMark ≠ curMark)
    (hMaxLeCur : rawMaxMove ≤ BPS_DEN → maxAllowed.toNat ≤ curMark.toNat)
    (hNM : (do
      let pb ← loadU64 mData MktOff.premiumEwma
      if pb == 0 || pb == PREM_ZERO then
        pure curMark
      else
        let premUp := pb > PREM_ZERO
        let premMag := if premUp then pb - PREM_ZERO else PREM_ZERO - pb
        let maxPremE6 := rawMaxMove * 100
        let premClamped := if premMag < maxPremE6 then premMag else maxPremE6
        let decaySlots ← loadU64 d EwoOff.decaySlots
        let horizon ← loadU64 d EwoOff.markHorizonSlots
        let dtRaw := if curSlot > lastSlot then curSlot - lastSlot else 0
        let dt := if dtRaw < decaySlots then dtRaw else decaySlots
        let step1 ← mulDiv64 curMark premClamped POS_SCALE
        let rawNudge ← mulDiv64 step1 dt horizon
        let nudge := if rawNudge < maxAllowed then rawNudge else maxAllowed
        let cand := if premUp then
            let up := curMark + nudge
            if up <= MAX_PRICE then up else MAX_PRICE
          else
            if curMark > nudge + BPS_DEN then curMark - nudge else BPS_DEN
        let ahBandBps ← loadU16 d EwoOff.ahBandBps
        if ahBandBps == 0 then pure cand
        else
          let ll ← loadU64 d EwoOff.lastLivePrice
          let bandDelta ← mulDiv64 ll ahBandBps.toUInt64 BPS_DEN
          pure (clampAfterHoursBandU64 curMark cand ll bandDelta ahBandBps premUp)) s1 =
      .ok nextMark s1) :
    premBiased ≠ 0 ∧ premBiased ≠ PREM_ZERO ∧
    (BPS_DEN ≤ curMark → curMark ≤ MAX_PRICE → rawMaxMove ≤ BPS_DEN →
      (if curMark ≤ nextMark then nextMark.toNat - curMark.toNat ≤ maxAllowed.toNat
       else curMark.toNat - nextMark.toNat ≤ maxAllowed.toNat)) ∧
    (ahBand ≠ 0 → lastLive ≠ 0 →
      let bandDelta := UInt64.ofNat (lastLive.toNat * ahBand.toNat / BPS_DEN.toNat)
      let bandLo := if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN
      let bandHi := if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE
      (PREM_ZERO < premBiased → curMark < bandHi ∧ nextMark ≤ bandHi) ∧
      (premBiased < PREM_ZERO → bandLo < curMark ∧ bandLo ≤ nextMark)) := by
  obtain ⟨pb, _, hLPb, hNM⟩ := step_bind hNM
  cases hLPb
  rw [hPbEq] at hNM
  by_cases hPbZ : (premBiased == 0 || premBiased == PREM_ZERO) = true
  · simp only [hPbZ, ↓reduceIte, Pure.pure, SolanaM.pure] at hNM
    cases hNM
    exact absurd rfl hNeCur
  · have hPbZF : (premBiased == 0 || premBiased == PREM_ZERO) = false := Bool.eq_false_iff.mpr hPbZ
    have hPbNe : premBiased ≠ 0 ∧ premBiased ≠ PREM_ZERO := by
      simpa [Bool.or_eq_false_iff, beq_eq_false_iff_ne] using hPbZF
    simp only [hPbZF, Bool.false_eq_true, ↓reduceIte] at hNM
    obtain ⟨ds, _, hL1, hNM⟩ := step_bind hNM
    cases hL1
    obtain ⟨hor, _, hL2, hNM⟩ := step_bind hNM
    cases hL2
    obtain ⟨st1, sA, hM1, hNM⟩ := step_bind hNM
    have hSA : sA = s1 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM1).2.2
    subst sA
    obtain ⟨rawNudge, sB, hM2, hNM⟩ := step_bind hNM
    have hSB : sB = s1 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM2).2.2
    subst sB
    obtain ⟨ahb, _, hLAh, hNM⟩ := step_bind hNM
    cases hLAh
    rw [hAhEq] at hNM
    have hNudgeLe : (if rawNudge < maxAllowed then rawNudge else maxAllowed) ≤ maxAllowed := by
      split
      · rename_i h
        exact UInt64.le_of_lt h
      · exact UInt64.le_refl _
    refine ⟨hPbNe.1, hPbNe.2, ?_, ?_⟩
    · intro hCurLo hCurHi hMMLe
      have hCand := ewo_cand_step_le (nudge := if rawNudge < maxAllowed then rawNudge else maxAllowed)
        (premUp := decide (premBiased > PREM_ZERO)) hCurLo hCurHi (hMaxLeCur hMMLe) hNudgeLe
      have hDecEq : ∀ (α : Type) (x y : α),
          (if decide (premBiased > PREM_ZERO) = true then x else y) =
          (if premBiased > PREM_ZERO then x else y) := fun _ _ _ => by simp
      by_cases hAh0 : (ahBand == 0) = true
      · simp only [hAh0, ↓reduceIte, Pure.pure, SolanaM.pure] at hNM
        cases hNM
        by_cases hUp : premBiased > PREM_ZERO
        · have hUpT : decide (premBiased > PREM_ZERO) = true := decide_eq_true hUp
          simp only [hUpT, ↓reduceIte] at hCand
          simp only [hUp, ↓reduceIte]
          simp only [hCand.1, ↓reduceIte]
          exact hCand.2
        · have hUpF : decide (premBiased > PREM_ZERO) = false := decide_eq_false hUp
          simp only [hUpF, Bool.false_eq_true, ↓reduceIte] at hCand
          simp only [hUp, ↓reduceIte]
          have hLeN := UInt64.le_iff_toNat_le.mp hCand.1
          by_cases hC : curMark ≤ (if curMark > (if rawNudge < maxAllowed then rawNudge else maxAllowed) + BPS_DEN
              then curMark - (if rawNudge < maxAllowed then rawNudge else maxAllowed) else BPS_DEN)
          · simp only [hC, ↓reduceIte]
            have := UInt64.le_iff_toNat_le.mp hC
            omega
          · simp only [hC, ↓reduceIte]
            exact hCand.2
      · have hAhF : (ahBand == 0) = false := Bool.eq_false_iff.mpr hAh0
        simp only [hAhF, Bool.false_eq_true, ↓reduceIte] at hNM
        obtain ⟨ll, _, hLL, hNM⟩ := step_bind hNM
        cases hLL
        obtain ⟨bd, sC, hM3, hNM⟩ := step_bind hNM
        have hSC : sC = s1 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM3).2.2
        subst sC
        cases hNM
        simp only [← hDecEq]
        exact clampAfterHoursBandU64_step_le curMark _ _ bd maxAllowed ahBand
          (decide (premBiased > PREM_ZERO)) hCand
    · intro hAhNz hLLNz
      have hAhF : (ahBand == 0) = false := beq_false_of_ne hAhNz
      simp only [hAhF, Bool.false_eq_true, ↓reduceIte] at hNM
      obtain ⟨ll, _, hLL, hNM⟩ := step_bind hNM
      cases hLL
      rw [hLLPEq] at hNM
      obtain ⟨bd, sC, hM3, hNM⟩ := step_bind hNM
      have hM3S := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hM3
      have hSC : sC = s1 := hM3S.2.2
      subst sC
      cases hNM
      have hBdEq : bd = UInt64.ofNat (lastLive.toNat * ahBand.toNat / BPS_DEN.toNat) := by
        apply UInt64.toNat_inj.mp
        have hlt := bd.toNat_lt
        rw [hM3S.2.1] at hlt
        exact hM3S.2.1.trans (UInt64.toNat_ofNat_of_lt hlt).symm
      rw [hBdEq] at hNeCur ⊢
      let bDelta := UInt64.ofNat (lastLive.toNat * ahBand.toNat / BPS_DEN.toNat)
      let bLo := if lastLive > bDelta + BPS_DEN then lastLive - bDelta else BPS_DEN
      let bHi := if lastLive ≤ MAX_PRICE - bDelta then lastLive + bDelta else MAX_PRICE
      have hBnd := clampAfterHoursBandU64_bounds curMark
        (if premBiased > PREM_ZERO then
          let up := curMark + (if rawNudge < maxAllowed then rawNudge else maxAllowed)
          if up ≤ MAX_PRICE then up else MAX_PRICE
        else
          if curMark > (if rawNudge < maxAllowed then rawNudge else maxAllowed) + BPS_DEN then
            curMark - (if rawNudge < maxAllowed then rawNudge else maxAllowed)
          else BPS_DEN)
        lastLive bDelta ahBand (decide (premBiased > PREM_ZERO)) hAhNz hLLNz
      constructor
      · intro hGt
        have hUpT : decide (premBiased > PREM_ZERO) = true := decide_eq_true hGt
        have hB1 := hBnd.1 hUpT
        have hLt : curMark < bHi :=
          Classical.byContradiction fun hNotLt => by
            have hGe : bHi ≤ curMark := UInt64.le_iff_toNat_le.mpr (by
              have := mt UInt64.lt_iff_toNat_lt.mpr hNotLt
              omega)
            exact hNeCur (hB1.1 hGe)
        exact ⟨hLt, hB1.2 hLt⟩
      · intro hLtP
        have hUpF : decide (premBiased > PREM_ZERO) = false :=
          decide_eq_false (fun h => absurd (UInt64.lt_trans hLtP h) (UInt64.lt_irrefl _))
        have hB2 := hBnd.2 hUpF
        have hGt : bLo < curMark :=
          Classical.byContradiction fun hNotGt => by
            have hLe : curMark ≤ bLo := UInt64.le_iff_toNat_le.mpr (by
              have := mt UInt64.lt_iff_toNat_lt.mpr hNotGt
              omega)
            exact hNeCur (hB2.1 hLe)
        exact ⟨hGt, hB2.2 hGt⟩

end Percolator.Oracles.Proofs
