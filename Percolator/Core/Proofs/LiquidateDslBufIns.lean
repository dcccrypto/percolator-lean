import Percolator.Core.Proofs.LiquidateDslPreFacts
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslBufIns

Buffer-first deduction and insurance-preservation lemmas for `creditMarketFromLoser` and
`settleFirewallLoss` (used by Op 12 Mode 0 bankruptcy safety).
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (Frame Ctx minU writeOffShortfall_spec)

theorem creditMarketFromLoser_buf_ins {d m p lp : Ptr} (f : Frame d m p lp)
    {capDeb : UInt64} {s t : SvmState} (h : creditMarketFromLoser d m capDeb s = .ok () t) :
    let M0 := Market.read s m
    let M1 := Market.read t m
    M1.buffer = M0.buffer ∧
    M0.insurance ≤ M1.insurance ∧
    (M0.insFronted = 0 → M1.insurance = M0.insurance) ∧
    M1.insFronted ≤ M0.insFronted := by
  let M0 := Market.read s m
  unfold creditMarketFromLoser at h
  obtain ⟨fr, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hFr, hS1⟩ := (loadU64_ok_iff ..).mp h1
  subst s1
  change fr = M0.insFronted at hFr
  subst hFr
  let repay := if capDeb < M0.insFronted then capDeb else M0.insFronted
  have hRepayLe : repay ≤ M0.insFronted := by
    dsimp only [repay]
    split
    · exact UInt64.le_of_lt ‹_›
    · exact UInt64.le_refl _
  have hAfterRepay : ∃ sA D1,
      Ctx s sA d m p lp D1
        { M0 with
          insFronted := M0.insFronted - repay,
          insurance := M0.insurance + repay,
          cumRepaid := M0.cumRepaid + repay }
        (PortfolioHeader.read s p) (Leg.read s lp) ∧
      M0.insurance.toNat + repay.toNat < 2 ^ 64 ∧
      (let toR := capDeb - repay
       if toR > 0 then do
         let _ ← Market.add_realizedPool m toR
         let _ ← Dex.add_totalResidual d toR
         Pure.pure ()
       else Pure.pure ()) sA = .ok () t := by
    by_cases hPos : repay > 0
    · simp only [repay] at hPos
      simp only [hPos, ↓reduceIte] at h
      obtain ⟨vFr, s2, h2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hVFr, _, hS2⟩ := (subU64At_ok_iff ..).mp h2
      have hFrS : s.readU64 (m + Market.insFrontedOff) = M0.insFronted := rfl
      have hWrFr : storeU64 m Market.insFrontedOff (M0.insFronted - repay) s = .ok () s2 := by
        unfold storeU64
        rw [hS2, hVFr, hFrS]
        rfl
      obtain ⟨rFr, wFr⟩ := Market.read_after_set_insFronted m (M0.insFronted - repay) s s2 f.vm hWrFr
      have c2 := (Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := lp)).wM f (by decide) (by decide) rFr wFr
      obtain ⟨vIns, s3, h3, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hInsNW, hVIns, _, hS3⟩ := (addU64At_ok_iff ..).mp h3
      have hInsS2 : s2.readU64 (m + Market.insuranceOff) = M0.insurance := by
        change (Market.read s2 m).insurance = M0.insurance
        rw [c2.rm]
      have hWrIns : storeU64 m Market.insuranceOff (M0.insurance + repay) s2 = .ok () s3 := by
        unfold storeU64
        rw [hS3, hVIns, hInsS2]
        rfl
      obtain ⟨rIns, wIns⟩ := Market.read_after_set_insurance m (M0.insurance + repay) s2 s3 f.vm hWrIns
      have c3 := c2.wM f (by decide) (by decide) (by rw [rIns, c2.rm]) wIns
      obtain ⟨v4, s4, h4, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, _, _, hS4⟩ := (addU64At_ok_iff ..).mp h4
      have hWrDi : storeU64 d Dex.totalInsuranceOff v4 s3 = .ok () s4 := by
        unfold storeU64
        rw [hS4]
        rfl
      obtain ⟨rDi, wDi⟩ := Dex.read_after_set_totalInsurance d v4 s3 s4 f.vd hWrDi
      have c4 := c3.wD f (by decide) (by decide) (by rw [rDi, c3.rd]) wDi
      obtain ⟨cr, s5, h5, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hCr, hS5⟩ := (loadU64_ok_iff ..).mp h5
      subst s5
      have hCrEq : cr = M0.cumRepaid := by
        have : cr = (Market.read s4 m).cumRepaid := hCr
        rw [this, c4.rm]
      obtain ⟨_, s6, h6, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rCr, wCr⟩ := Market.read_after_set_cumRepaid m (cr + repay) s4 s6 f.vm h6
      have c6 := c4.wM f (by decide) (by decide) (by rw [rCr, c4.rm, hCrEq]) wCr
      exact ⟨s6, _, c6, hInsS2 ▸ hInsNW, h⟩
    · simp only [repay] at hPos
      simp only [hPos, ↓reduceIte] at h
      have hR0 : repay = 0 := UInt64.le_antisymm (UInt64.not_lt.mp hPos) UInt64.zero_le
      have hNW : M0.insurance.toNat + repay.toNat < 2 ^ 64 := by
        rw [hR0]
        exact M0.insurance.toNat_lt
      have hEqM :
          { M0 with
            insFronted := M0.insFronted - repay,
            insurance := M0.insurance + repay,
            cumRepaid := M0.cumRepaid + repay } = M0 := by
        rw [hR0, UInt64.sub_zero, UInt64.add_zero, UInt64.add_zero]
      exact ⟨s, Dex.read s d, hEqM.symm ▸ Ctx.init, hNW, h⟩
  obtain ⟨sA, D1, cA, hInsNW, hTail⟩ := hAfterRepay
  have hEndM : (Market.read t m).buffer = M0.buffer ∧
      (Market.read t m).insurance = M0.insurance + repay ∧
      (Market.read t m).insFronted = M0.insFronted - repay := by
    by_cases hToR : capDeb - repay > 0
    · simp only [hToR, ↓reduceIte] at hTail
      obtain ⟨v1, sB, hB, hTail⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨_, _, _, hSB⟩ := (addU64At_ok_iff ..).mp hB
      have hWrRp : storeU64 m Market.realizedPoolOff v1 sA = .ok () sB := by
        unfold storeU64
        rw [hSB]
        rfl
      obtain ⟨rRp, wRp⟩ := Market.read_after_set_realizedPool m v1 sA sB f.vm hWrRp
      have cB := cA.wM f (by decide) (by decide) (by rw [rRp, cA.rm]) wRp
      obtain ⟨v2, sC, hC, hPure⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨_, _, _, hSC⟩ := (addU64At_ok_iff ..).mp hC
      have hWrDr : storeU64 d Dex.totalResidualOff v2 sB = .ok () sC := by
        unfold storeU64
        rw [hSC]
        rfl
      obtain ⟨rDr, wDr⟩ := Dex.read_after_set_totalResidual d v2 sB sC f.vd hWrDr
      have cC := cB.wD f (by decide) (by decide) (by rw [rDr, cB.rd]) wDr
      have hT := ((pure_ok_iff ..).mp hPure).2
      subst hT
      rw [cC.rm]
      exact ⟨rfl, rfl, rfl⟩
    · simp only [hToR, ↓reduceIte] at hTail
      have hT := ((pure_ok_iff ..).mp hTail).2
      subst hT
      rw [cA.rm]
      exact ⟨rfl, rfl, rfl⟩
  refine ⟨hEndM.1, ?_, ?_, ?_⟩
  · rw [hEndM.2.1]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hInsNW]
      dsimp only [M0]
      omega)
  · intro hF0
    rw [hEndM.2.1]
    have hR0 : repay = 0 := by
      dsimp only [repay]
      rw [hF0]
      have hNotLt : ¬ (capDeb < 0) := UInt64.not_lt.mpr UInt64.zero_le
      simp [hNotLt]
    rw [hR0, UInt64.add_zero]
  · rw [hEndM.2.2]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_sub_of_le _ _ hRepayLe]
      dsimp only [M0]
      omega)

theorem settleFirewallLoss_buf_ins {d m p lp : Ptr} (f : Frame d m p lp)
    {posPnl loss : UInt64} {ab : Bool} {pp1 sf1 : UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok (pp1, sf1) t) :
    let M0 := Market.read s m
    let M1 := Market.read t m
    M1.buffer = M0.buffer - minU sf1 M0.buffer ∧
    M0.insurance ≤ M1.insurance ∧
    (M0.insFronted = 0 → M1.insurance = M0.insurance) := by
  let M0 := Market.read s m
  unfold settleFirewallLoss at h
  let pb := if loss < posPnl then loss else posPnl
  have h1 : ∃ s1,
      Ctx s s1 d m p lp (Dex.read s d) { M0 with totalPosPnl := M0.totalPosPnl - pb }
        (PortfolioHeader.read s p) (Leg.read s lp) ∧
      (do
        let rem1 := loss - pb
        let freeCap ← PortfolioHeader.get_capital p
        let freeDeb := if rem1 < freeCap then rem1 else freeCap
        if freeDeb > 0 then PortfolioHeader.set_capital p (freeCap - freeDeb)
        let rem2 := rem1 - freeDeb
        let legLock ← Leg.get_lockedMm lp
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          Leg.set_lockedMm lp (legLock - lockDeb)
          let _ ← PortfolioHeader.sub_totalLockedMm p lockDeb
        let sf ← writeOffShortfall d m (rem2 - lockDeb) ab
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          let _ ← Dex.sub_totalCapital d capDeb
          creditMarketFromLoser d m capDeb
        return (posPnl - pb, sf)) s1 = .ok (pp1, sf1) t := by
    by_cases hPb : pb > 0
    · simp only [pb] at hPb
      simp only [hPb, ↓reduceIte] at h
      obtain ⟨v1, s1, hSub, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hV1, _, hS1⟩ := (subU64At_ok_iff ..).mp hSub
      have hTpS : s.readU64 (m + Market.totalPosPnlOff) = M0.totalPosPnl := rfl
      have hWr : storeU64 m Market.totalPosPnlOff (M0.totalPosPnl - pb) s = .ok () s1 := by
        unfold storeU64
        rw [hS1, hV1, hTpS]
        rfl
      obtain ⟨rTp, wTp⟩ := Market.read_after_set_totalPosPnl m (M0.totalPosPnl - pb) s s1 f.vm hWr
      exact ⟨s1, Ctx.init.wM f (by decide) (by decide) rTp wTp, h⟩
    · simp only [pb] at hPb
      simp only [hPb, ↓reduceIte] at h
      have hPb0 : pb = 0 := UInt64.le_antisymm (UInt64.not_lt.mp hPb) UInt64.zero_le
      have hMeq : ({ M0 with totalPosPnl := M0.totalPosPnl - pb } : Market) = M0 := by
        rw [hPb0, UInt64.sub_zero]
      exact ⟨s, hMeq.symm ▸ Ctx.init, h⟩
  obtain ⟨s1, c1, h⟩ := h1
  obtain ⟨freeCap, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hS2⟩ := (loadU64_ok_iff ..).mp h2
  subst s2
  let freeDeb := if loss - pb < freeCap then loss - pb else freeCap
  have h2' : ∃ s3 H3,
      Ctx s s3 d m p lp (Dex.read s d) { M0 with totalPosPnl := M0.totalPosPnl - pb } H3 (Leg.read s lp) ∧
      (do
        let rem2 := loss - pb - freeDeb
        let legLock ← Leg.get_lockedMm lp
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          Leg.set_lockedMm lp (legLock - lockDeb)
          let _ ← PortfolioHeader.sub_totalLockedMm p lockDeb
        let sf ← writeOffShortfall d m (rem2 - lockDeb) ab
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          let _ ← Dex.sub_totalCapital d capDeb
          creditMarketFromLoser d m capDeb
        return (posPnl - pb, sf)) s3 = .ok (pp1, sf1) t := by
    by_cases hFd : freeDeb > 0
    · simp only [freeDeb] at hFd
      simp only [hFd, ↓reduceIte] at h
      obtain ⟨_, s3, hW, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rC, wC⟩ := PortfolioHeader.read_after_set_capital p (freeCap - freeDeb) s1 s3 f.vp hW
      exact ⟨s3, _, c1.wH f (by decide) (by decide) (by rw [rC, c1.rh]) wC, h⟩
    · simp only [freeDeb] at hFd
      simp only [hFd, ↓reduceIte] at h
      exact ⟨s1, _, c1, h⟩
  obtain ⟨s3, H3, c3, h⟩ := h2'
  obtain ⟨legLock, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hS4⟩ := (loadU64_ok_iff ..).mp h4
  subst s4
  let lockDeb := if loss - pb - freeDeb < legLock then loss - pb - freeDeb else legLock
  have h3' : ∃ s5 H5 L5,
      Ctx s s5 d m p lp (Dex.read s d) { M0 with totalPosPnl := M0.totalPosPnl - pb } H5 L5 ∧
      (do
        let sf ← writeOffShortfall d m (loss - pb - freeDeb - lockDeb) ab
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          let _ ← Dex.sub_totalCapital d capDeb
          creditMarketFromLoser d m capDeb
        return (posPnl - pb, sf)) s5 = .ok (pp1, sf1) t := by
    by_cases hLd : lockDeb > 0
    · simp only [lockDeb] at hLd
      simp only [hLd, ↓reduceIte] at h
      obtain ⟨_, s5a, hWa, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rL, wL⟩ := Leg.read_after_set_lockedMm lp (legLock - lockDeb) s3 s5a f.vl hWa
      have c5a := c3.wL f (by decide) (by decide) (by rw [rL, c3.rl]) wL
      obtain ⟨v5, s5b, hWb, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, _, _, hSb⟩ := (subU64At_ok_iff ..).mp hWb
      have hWrTl : storeU64 p PortfolioHeader.totalLockedMmOff v5 s5a = .ok () s5b := by
        unfold storeU64
        rw [hSb]
        rfl
      obtain ⟨rTl, wTl⟩ := PortfolioHeader.read_after_set_totalLockedMm p v5 s5a s5b f.vp hWrTl
      exact ⟨s5b, _, _, c5a.wH f (by decide) (by decide) (by rw [rTl, c5a.rh]) wTl, h⟩
    · simp only [lockDeb] at hLd
      simp only [hLd, ↓reduceIte] at h
      exact ⟨s3, H3, _, c3, h⟩
  obtain ⟨s5, H5, L5, c5, h⟩ := h3'
  obtain ⟨sf, s6, hWo, h⟩ := (bind_ok_iff ..).mp h
  have hWoSpec : (Market.read s6 m).buffer = M0.buffer - minU sf M0.buffer ∧
      M0.insurance ≤ (Market.read s6 m).insurance ∧
      (M0.insFronted = 0 → (Market.read s6 m).insurance = M0.insurance) ∧
      (Market.read s6 m).insFronted ≤ M0.insFronted := by
    unfold writeOffShortfall at hWo
    by_cases hSf0 : (loss - pb - freeDeb - lockDeb == 0) = true
    · simp only [hSf0, ↓reduceIte] at hWo
      obtain ⟨hR, hEq⟩ := (pure_ok_iff ..).mp hWo
      subst hR
      subst hEq
      rw [c5.rm]
      exact ⟨by
        rw [Percolator.Core.Kernels.Specs.minU_zero_left, UInt64.sub_zero],
        UInt64.le_refl _, fun _ => rfl, UInt64.le_refl _⟩
    · simp only [hSf0, Bool.false_eq_true, ↓reduceIte] at hWo
      have hAbT : (!ab) = false := by
        cases hAb : ab
        · simp only [hAb, Bool.not_false, ↓reduceIte] at hWo
          obtain ⟨_, _, hFail, _⟩ := (bind_ok_iff ..).mp hWo
          cases hFail
        · rfl
      simp only [hAbT, Bool.false_eq_true, ↓reduceIte] at hWo
      obtain ⟨buf, sW1, hW1, hWo⟩ := (bind_ok_iff ..).mp hWo
      obtain ⟨hBuf, hSW1⟩ := (loadU64_ok_iff ..).mp hW1
      subst sW1
      have hBufEq : buf = M0.buffer := by
        have : buf = (Market.read s5 m).buffer := hBuf
        rw [this, c5.rm]
      subst hBufEq
      let cAmt := if loss - pb - freeDeb - lockDeb < M0.buffer then loss - pb - freeDeb - lockDeb else M0.buffer
      by_cases hCPos : cAmt > 0
      · simp only [cAmt] at hCPos
        simp only [hCPos, ↓reduceIte] at hWo
        obtain ⟨vB, sW2, hW2, hWo⟩ := (bind_ok_iff ..).mp hWo
        obtain ⟨_, hVB, _, hSW2⟩ := (subU64At_ok_iff ..).mp hW2
        have hB5 : s5.readU64 (m + Market.bufferOff) = M0.buffer := by
          change (Market.read s5 m).buffer = M0.buffer
          rw [c5.rm]
        have hWrB : storeU64 m Market.bufferOff (M0.buffer - cAmt) s5 = .ok () sW2 := by
          unfold storeU64
          rw [hSW2, hVB, hB5]
          rfl
        obtain ⟨rB, wB⟩ := Market.read_after_set_buffer m (M0.buffer - cAmt) s5 sW2 f.vm hWrB
        have cW2 := c5.wM f (by decide) (by decide) (by rw [rB, c5.rm]) wB
        obtain ⟨vDb, sW3, hW3, hWo⟩ := (bind_ok_iff ..).mp hWo
        obtain ⟨_, _, _, hSW3⟩ := (subU64At_ok_iff ..).mp hW3
        have hWrDb : storeU64 d Dex.totalBufferOff vDb sW2 = .ok () sW3 := by
          unfold storeU64
          rw [hSW3]
          rfl
        obtain ⟨rDb, wDb⟩ := Dex.read_after_set_totalBuffer d vDb sW2 sW3 f.vd hWrDb
        have cW3 := cW2.wD f (by decide) (by decide) (by rw [rDb, cW2.rd]) wDb
        obtain ⟨bd, sW4, hW4, hWo⟩ := (bind_ok_iff ..).mp hWo
        obtain ⟨_, hSW4⟩ := (loadU64_ok_iff ..).mp hW4
        subst sW4
        obtain ⟨_, sW5, hW5, hWo⟩ := (bind_ok_iff ..).mp hWo
        obtain ⟨rBd, wBd⟩ := Market.read_after_set_cumBadDebtPaid m (bd + cAmt) sW3 sW5 f.vm hW5
        have cW5 := cW3.wM f (by decide) (by decide) (by rw [rBd, cW3.rm]) wBd
        obtain ⟨_, sW6, hCred, hRet⟩ := (bind_ok_iff ..).mp hWo
        obtain ⟨hSfR, hEq6⟩ := (pure_ok_iff ..).mp hRet
        subst hSfR
        subst hEq6
        have hCr := creditMarketFromLoser_buf_ins f hCred
        rw [cW5.rm] at hCr
        exact ⟨hCr.1, hCr.2.1, hCr.2.2.1, hCr.2.2.2⟩
      · simp only [cAmt] at hCPos
        simp only [hCPos, ↓reduceIte] at hWo
        obtain ⟨hSfR, hEq6⟩ := (pure_ok_iff ..).mp hWo
        subst hSfR
        subst hEq6
        have hC0 : cAmt = 0 := UInt64.le_antisymm (UInt64.not_lt.mp hCPos) UInt64.zero_le
        rw [c5.rm]
        exact ⟨by
          change M0.buffer = M0.buffer - cAmt
          rw [hC0, UInt64.sub_zero], UInt64.le_refl _, fun _ => rfl, UInt64.le_refl _⟩
  obtain ⟨hBuf6, hIns6, hInsF6, hFr6⟩ := hWoSpec
  let capDeb := freeDeb + lockDeb
  by_cases hCd : capDeb > 0
  · simp only [capDeb] at hCd
    simp only [hCd, ↓reduceIte] at h
    obtain ⟨vDc, s7, h7, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, _, hS7⟩ := (subU64At_ok_iff ..).mp h7
    have hWrDc : storeU64 d Dex.totalCapitalOff vDc s6 = .ok () s7 := by
      unfold storeU64
      rw [hS7]
      rfl
    obtain ⟨rDc, wDc⟩ := Dex.read_after_set_totalCapital d vDc s6 s7 f.vd hWrDc
    have c7 := (Ctx.init (s := s6) (d := d) (m := m) (p := p) (lp := lp)).wD f (by decide) (by decide) rDc wDc
    obtain ⟨_, s8, hCred, hRet⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hPair, hEq8⟩ := (pure_ok_iff ..).mp hRet
    injection hPair with _ hSfEq
    subst hSfEq
    subst hEq8
    have hCr := creditMarketFromLoser_buf_ins f hCred
    rw [c7.rm] at hCr
    refine ⟨hCr.1.trans hBuf6, UInt64.le_trans hIns6 hCr.2.1, fun hF0 => ?_⟩
    have hFr6Z : (Market.read s6 m).insFronted = 0 :=
      UInt64.le_antisymm (hF0 ▸ hFr6) UInt64.zero_le
    exact (hCr.2.2.1 hFr6Z).trans (hInsF6 hF0)
  · simp only [capDeb] at hCd
    simp only [hCd, ↓reduceIte] at h
    obtain ⟨hPair, hEq8⟩ := (pure_ok_iff ..).mp h
    injection hPair with _ hSfEq
    subst hSfEq
    subst hEq8
    exact ⟨hBuf6, hIns6, hInsF6⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
