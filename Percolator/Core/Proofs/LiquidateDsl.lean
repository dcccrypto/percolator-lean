import Percolator.Core.Proofs.LiquidateDslBase
import Percolator.Core.Proofs.LiquidateDslTrailMkt
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDsl

Pre-mode symbolic peel (`peel_to_mode`) for Op 12 (`IxOp.liquidate`, `Impl.handleLiquidateDsl`).
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout findLegLoop_spec FirstRes)
open Percolator.Verify.AbstractVaultSpecs (RtMeta)
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot settleAndRefreshLeg_foot checkAllLegsFreshLoop_foot
   wspan_range wspan_off wspan_leg Rec BankruptW)
open Percolator.Verify.PromiseCoreWaveHandlersTrade (DM settle_dm)
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee
  (getClockSlot_rt settleAndRefreshLeg_rt checkAllLegsFreshLoop_rt
   effQtyCeil_rt legCloseCap_rt computeMarginWithAdlFloor_rt mulDiv64_rt mulDiv64Ceil_rt)
open Percolator.Core.Proofs.LiqHelpers

private theorem ceilDiv_eq_div {num den : Nat} (hd : 0 < den) :
    ceilDiv num den = (num + den - 1) / den := by
  unfold ceilDiv
  by_cases h0 : num = 0
  · subst h0
    simp only [true_or, ↓reduceIte, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · have hNe : ¬ (num = 0 ∨ den = 0) := by omega
    simp only [hNe, ↓reduceIte]

private theorem peel_rem_body {mData : Ptr} {side : UInt8}
    {remRaw markP postAvail posPnl : UInt64} {sPre s0 sPost : SvmState}
    {k : SolanaM Unit}
    (hRoom : StackRoom s0 78000) (hRt : RtMeta sPre s0)
    (hMark : markP = (Market.read s0 mData).markPrice)
    (h : (do
        let minMm ← Market.get_minMm mData
        let mmBps ← Market.get_mmBps mData
        let isLong := side == SIDE_LONG
        let oiSide ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
        let rawSide ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
        let remEff ← effQtyCeil remRaw oiSide rawSide
        let remCap ← legCloseCap remRaw oiSide rawSide
        let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide markP mmBps minMm
        let postEq ← checkedAdd64 postAvail posPnl
        SolanaM.require (remCap > 0 && remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm)
          PErr.invalidParams
        k) s0 = .ok () sPost) :
    ∃ (sR : SvmState) (remEff remMm : UInt64),
      k sR = .ok () sPost ∧ MemStackOr s0 sR (fun _ => False) ∧ StackRoom sR 1200 ∧ RtMeta sPre sR ∧
      (let m0 := Market.read s0 mData
       let oiSide := if side = SIDE_LONG then m0.oiLong else m0.oiShort
       let rawSide := if side = SIDE_LONG then m0.rawBasisLong else m0.rawBasisShort
       0 < liqLegCloseCapNat m0 side remRaw ∧
       0 < liqEffQtyCeilNat m0 side remRaw ∧
       0 < postAvail.toNat ∧
       remEff.toNat = liqEffQtyCeilNat m0 side remRaw ∧
       remMm.toNat ≤ postAvail.toNat + posPnl.toNat ∧
       m0.minMm ≤ remMm ∧
       remMm.toNat = Percolator.Core.Kernels.Specs.marginAdlFloorNat
         remEff.toNat oiSide.toNat rawSide.toNat m0.markPrice.toNat m0.mmBps.toNat m0.minMm.toNat) := by
  obtain ⟨minMm, sR1, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMinEq, hE⟩ := (loadU64_ok_iff ..).mp hR1
  subst sR1
  obtain ⟨mmBps, sR2, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMmBEq, hE⟩ := (loadU64_ok_iff ..).mp hR2
  subst sR2
  obtain ⟨oiSide, sR3, hR3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hOiEq, hE⟩ := (loadU64_ok_iff ..).mp hR3
  subst sR3
  obtain ⟨rawSide, sR4, hR4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hRawEq, hE⟩ := (loadU64_ok_iff ..).mp hR4
  subst sR4
  obtain ⟨remEff, sR5, hR5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEffVal, hSt5⟩ := Specs.effQtyCeil_spec ⟨by have := hRoom.1
                                                      omega, hRoom.2⟩ hR5
  have hRtR5 := hRt.trans (effQtyCeil_rt hR5)
  obtain ⟨remCap, sR6, hR6, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hCapVal, hSt6⟩ := Specs.legCloseCap_spec ⟨by have := hSt5.1.1
                                                       have := hRoom.1
                                                       omega,
    Nat.le_trans hSt5.1.2 hRoom.2⟩ hR6
  have hRtR6 := hRtR5.trans (legCloseCap_rt hR6)
  obtain ⟨remMm, sR7, hR7, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMmVal, hSt7⟩ := Specs.computeMarginWithAdlFloor_spec ⟨by have := hSt6.1.1
                                                                    have := hSt5.1.1
                                                                    have := hRoom.1
                                                                    omega,
    Nat.le_trans hSt6.1.2 (Nat.le_trans hSt5.1.2 hRoom.2)⟩ hR7
  have hRtR7 := hRtR6.trans (computeMarginWithAdlFloor_rt hR7)
  obtain ⟨postEq, sR8, hR8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hPostEqNat, hE⟩ := (checkedAdd64_ok_iff ..).mp hR8
  subst sR8
  obtain ⟨hReq, h⟩ := bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
  obtain ⟨⟨⟨⟨hCapPos, hEffPos⟩, hPaPos⟩, hPeGe⟩, hMmGe⟩ := hReq
  have hOiM : oiSide = if side = SIDE_LONG then (Market.read s0 mData).oiLong
      else (Market.read s0 mData).oiShort := by
    by_cases hL : side = SIDE_LONG
    · simp only [hL, beq_self_eq_true, ↓reduceIte] at hOiEq ⊢
      exact hOiEq
    · have hBf : (side == SIDE_LONG) = false := beq_false_of_ne hL
      simp only [hL, hBf, ↓reduceIte, Bool.false_eq_true] at hOiEq ⊢
      exact hOiEq
  have hRawM : rawSide = if side = SIDE_LONG then (Market.read s0 mData).rawBasisLong
      else (Market.read s0 mData).rawBasisShort := by
    by_cases hL : side = SIDE_LONG
    · simp only [hL, beq_self_eq_true, ↓reduceIte] at hRawEq ⊢
      exact hRawEq
    · have hBf : (side == SIDE_LONG) = false := beq_false_of_ne hL
      simp only [hL, hBf, ↓reduceIte, Bool.false_eq_true] at hRawEq ⊢
      exact hRawEq
  have hEffNat : remEff.toNat = liqEffQtyCeilNat (Market.read s0 mData) side remRaw := by
    unfold liqEffQtyCeilNat
    rw [hEffVal, hOiM, hRawM]
    by_cases hL : side = SIDE_LONG
    · simp only [hL, ↓reduceIte]
      by_cases hR0 : (Market.read s0 mData).rawBasisLong = 0
      · simp [hR0]
      · have hR0N : (Market.read s0 mData).rawBasisLong.toNat ≠ 0 :=
          fun hz => hR0 (UInt64.toNat_inj.mp hz)
        simp only [hR0, hR0N, ↓reduceIte]
        by_cases hGe : (Market.read s0 mData).oiLong ≥ (Market.read s0 mData).rawBasisLong
        · have hGeN : (Market.read s0 mData).oiLong.toNat ≥ (Market.read s0 mData).rawBasisLong.toNat :=
            UInt64.le_iff_toNat_le.mp hGe
          simp only [hGe, hGeN, ↓reduceIte]
        · have hGeN : ¬ ((Market.read s0 mData).oiLong.toNat ≥ (Market.read s0 mData).rawBasisLong.toNat) :=
            fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
          simp only [hGe, hGeN, ↓reduceIte]
          exact (ceilDiv_eq_div (Nat.pos_of_ne_zero hR0N)).symm
    · simp only [hL, ↓reduceIte]
      by_cases hR0 : (Market.read s0 mData).rawBasisShort = 0
      · simp [hR0]
      · have hR0N : (Market.read s0 mData).rawBasisShort.toNat ≠ 0 :=
          fun hz => hR0 (UInt64.toNat_inj.mp hz)
        simp only [hR0, hR0N, ↓reduceIte]
        by_cases hGe : (Market.read s0 mData).oiShort ≥ (Market.read s0 mData).rawBasisShort
        · have hGeN : (Market.read s0 mData).oiShort.toNat ≥ (Market.read s0 mData).rawBasisShort.toNat :=
            UInt64.le_iff_toNat_le.mp hGe
          simp only [hGe, hGeN, ↓reduceIte]
        · have hGeN : ¬ ((Market.read s0 mData).oiShort.toNat ≥ (Market.read s0 mData).rawBasisShort.toNat) :=
            fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
          simp only [hGe, hGeN, ↓reduceIte]
          exact (ceilDiv_eq_div (Nat.pos_of_ne_zero hR0N)).symm
  have hCapNat : remCap.toNat = liqLegCloseCapNat (Market.read s0 mData) side remRaw := by
    unfold liqLegCloseCapNat
    rw [hCapVal, hOiM, hRawM]
    by_cases hL : side = SIDE_LONG
    · simp only [hL, ↓reduceIte]
      by_cases hR0 : (Market.read s0 mData).rawBasisLong = 0
      · simp [hR0]
      · have hR0N : (Market.read s0 mData).rawBasisLong.toNat ≠ 0 :=
          fun hz => hR0 (UInt64.toNat_inj.mp hz)
        simp only [hR0, hR0N, ↓reduceIte]
        by_cases hGe : (Market.read s0 mData).oiLong ≥ (Market.read s0 mData).rawBasisLong
        · have hGeN : (Market.read s0 mData).oiLong.toNat ≥ (Market.read s0 mData).rawBasisLong.toNat :=
            UInt64.le_iff_toNat_le.mp hGe
          simp only [hGe, hGeN, ↓reduceIte]
        · have hGeN : ¬ ((Market.read s0 mData).oiLong.toNat ≥ (Market.read s0 mData).rawBasisLong.toNat) :=
            fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
          simp only [hGe, hGeN, ↓reduceIte]
    · simp only [hL, ↓reduceIte]
      by_cases hR0 : (Market.read s0 mData).rawBasisShort = 0
      · simp [hR0]
      · have hR0N : (Market.read s0 mData).rawBasisShort.toNat ≠ 0 :=
          fun hz => hR0 (UInt64.toNat_inj.mp hz)
        simp only [hR0, hR0N, ↓reduceIte]
        by_cases hGe : (Market.read s0 mData).oiShort ≥ (Market.read s0 mData).rawBasisShort
        · have hGeN : (Market.read s0 mData).oiShort.toNat ≥ (Market.read s0 mData).rawBasisShort.toNat :=
            UInt64.le_iff_toNat_le.mp hGe
          simp only [hGe, hGeN, ↓reduceIte]
        · have hGeN : ¬ ((Market.read s0 mData).oiShort.toNat ≥ (Market.read s0 mData).rawBasisShort.toNat) :=
            fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
          simp only [hGe, hGeN, ↓reduceIte]
  refine ⟨sR7, remEff, remMm, h, hSt5.2.1.trans_same (hSt6.2.1.trans_same hSt7.2.1),
    ⟨by have := hSt7.1.1
        have := hSt6.1.1
        have := hSt5.1.1
        have := hRoom.1
        omega,
     Nat.le_trans hSt7.1.2 (Nat.le_trans hSt6.1.2 (Nat.le_trans hSt5.1.2 hRoom.2))⟩, hRtR7,
    ?_, ?_, UInt64.lt_iff_toNat_lt.mp hPaPos, hEffNat, ?_, ?_, ?_⟩
  · rw [← hCapNat]
    exact UInt64.lt_iff_toNat_lt.mp hCapPos
  · rw [← hEffNat]
    exact UInt64.lt_iff_toNat_lt.mp hEffPos
  · have hLe := UInt64.le_iff_toNat_le.mp hPeGe
    omega
  · rw [hMinEq] at hMmGe
    exact hMmGe
  · rw [hMmVal, hOiM, hRawM, hMark, hMmBEq, hMinEq]
    rfl

private theorem peel_fresh_to_fee {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    {side : UInt8} {slotIdx rawB pidPtr mktPtr trailStart trailCnt curSlot freeCap legLock posPnl
      shortfall rawClose : UInt64} {startIdx : Nat}
    {mode : UInt8} {sSet s0 sPost : SvmState}
    {k : Ptr → UInt64 → UInt64 → UInt64 → SolanaM Unit}
    (hNd1 : b.nonDup 1 = true) (hNd2 : b.nonDup 2 = true)
    (hSz1 : (b.acct 1).data.size = Market.size.toNat)
    (hSz2 : (b.acct 2).data.size = PflOff.size.toNat)
    (hVm : SpanValid (b.dataPtr 1) Market.size) (hVp : SpanValid (b.dataPtr 2) PflOff.size)
    (hSetPre : MemStackOr b.sPre sSet (b.inDirtyDataSlots [0, 1, 2]))
    (hMso0 : MemStackOr sSet s0 (fun _ => False))
    (hSp0 : s0.stackSp = sSet.stackSp - 8)
    (hSetRoom : StackRoom sSet 90000) (hRt0 : RtMeta b.sPre s0)
    (hCurSlot : curSlot = c.slot)
    (hM1Act : (Market.read b.sPre (b.dataPtr 1)).status = STATUS_ACTIVE)
    (hM1Fresh : c.slot.toNat - (Market.read b.sPre (b.dataPtr 1)).lastOracleSlot.toNat ≤
      (Market.read b.sPre (b.dataPtr 1)).maxStaleness.toNat)
    (hStart7 : 7 ≤ startIdx) (hStartLe : startIdx ≤ b.specs.length)
    (hTsEq : trailStart =
      if UInt64.ofNat (b.specs.length - startIdx) > 0 then nthCursorAt ACC_MEM_LO b.specs startIdx else 0)
    (hTcEq : trailCnt = UInt64.ofNat (b.specs.length - startIdx))
    (hMktArr0 : s0.readU64 mktPtr = b.slotPtr 1)
    (hMktArrPtr : mktPtr = sSet.stackSp - 8)
    (hi : slotIdx < MAX_LEGS)
    (hSideNe : (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).side ≠ SIDE_FLAT)
    (hOthPre : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      Leg.read sSet (legPtrAt (b.dataPtr 2) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 2) j))
    (hLockSet : legLock = (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm)
    (hPnlSet : posPnl = (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).posPnl)
    (hMmSet : (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).cachedMm.toNat =
      liqLegMmNat (Market.read b.sPre (b.dataPtr 1)) side rawB)
    (hSf0Meta : shortfall = 0 →
      (Market.read sSet (b.dataPtr 1)).status = STATUS_ACTIVE ∧
      (Market.read sSet (b.dataPtr 1)).lastOracleSlot = (Market.read b.sPre (b.dataPtr 1)).lastOracleSlot ∧
      (Market.read sSet (b.dataPtr 1)).maxStaleness = (Market.read b.sPre (b.dataPtr 1)).maxStaleness ∧
      (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 ∧
      (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).market = b.key 1 ∧
      (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).bankruptMark = 0)
    (h :
      (do
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pidPtr
        storeU64 freshCtx 8 mktPtr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 trailCnt
        checkAllLegsFreshLoop (b.dataPtr 2) freshCtx curSlot 0 false
        let availCap ← checkedAdd64 freeCap legLock
        if shortfall == 0 then
          let totMm ← sumPortfolioMmLoop (b.dataPtr 2) 0 0
          let portEq ← sumPortfolioEqLoop (b.dataPtr 2) freshCtx curSlot 0 freeCap
          SolanaM.require (portEq < totMm) PErr.positionHealthy
        SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
        let markP ← Market.get_markPrice (b.dataPtr 1)
        let closeEff ← sideEffQty (b.dataPtr 1) side rawClose
        let notional ← mulDiv64Ceil closeEff markP POS_SCALE
        let liqFeeBps ← Market.get_liqFeeBps (b.dataPtr 1)
        let maxFee ← mulDiv64 notional liqFeeBps BPS_DEN
        k freshCtx availCap markP maxFee) s0 = .ok () sPost) :
    ∃ freshCtx availCap markP maxFee sA7,
      k freshCtx availCap markP maxFee sA7 = .ok () sPost ∧
      MemStackOr sSet sA7 (fun _ => False) ∧ StackRoom sA7 78000 ∧ RtMeta b.sPre sA7 ∧
      availCap.toNat = freeCap.toNat + legLock.toNat ∧
      markP = (Market.read sA7 (b.dataPtr 1)).markPrice ∧
      maxFee.toNat = liqMaxFeeNat (Market.read sA7 (b.dataPtr 1)) side rawClose ∧
      (∀ j : UInt64, j.toNat < 8 →
        (Leg.read sSet (legPtrAt (b.dataPtr 2) j)).active ≠ 0 →
        (Leg.read sSet (legPtrAt (b.dataPtr 2) j)).side ≠ SIDE_FLAT →
        (Leg.read sSet (legPtrAt (b.dataPtr 2) j)).lastRefreshSlot = curSlot) ∧
      (shortfall = 0 →
        let p0Data := (b.acct 2).data
        let totMm := liqLegMmNat (Market.read b.sPre (b.dataPtr 1)) side rawB +
          liqOtherMmSumNat p0Data slotIdx.toNat
        availCap.toNat + posPnl.toNat +
          liqOtherLockSumNat p0Data slotIdx.toNat +
          liqOtherCredPnlSumNat c p0Data slotIdx.toNat < totMm) ∧
      (mode = 0 → 0 < shortfall) := by
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  have hSetLo := hSetRoom.1
  have hSetTop := hSetRoom.2
  obtain ⟨freshCtx, sFc0, hFc0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hFcP, hFcS⟩ := (stackAlloc_ok_iff ..).mp hFc0
  obtain ⟨_, sFc1, hFc1, h⟩ := (bind_ok_iff ..).mp h
  have hE1 := (storeU64_ok_iff ..).mp hFc1
  obtain ⟨_, sFc2, hFc2, h⟩ := (bind_ok_iff ..).mp h
  have hE2 := (storeU64_ok_iff ..).mp hFc2
  obtain ⟨_, sFc3, hFc3, h⟩ := (bind_ok_iff ..).mp h
  have hE3 := (storeU64_ok_iff ..).mp hFc3
  obtain ⟨_, sFc4, hFc4, h⟩ := (bind_ok_iff ..).mp h
  have hE4 := (storeU64_ok_iff ..).mp hFc4
  obtain ⟨_, sFc5, hFc5, h⟩ := (bind_ok_iff ..).mp h
  have hE5 := (storeU64_ok_iff ..).mp hFc5
  have hFcSpEq : sFc0.stackSp = freshCtx := by
    rw [hFcS, hFcP]
  have hFc5SpEq : sFc5.stackSp = freshCtx := by
    rw [hE5, hE4, hE3, hE2, hE1]
    exact hFcSpEq
  have hFreshNat : freshCtx.toNat = sSet.stackSp.toNat - 48 := by
    have hK40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [hFcP, hSp0, hK40]
    have hS1 : (sSet.stackSp - 8).toNat = sSet.stackSp.toNat - 8 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hS1, h40]
                                                                   omega)), hS1, h40]
    omega
  have hFc5Sp : sFc5.stackSp.toNat = sSet.stackSp.toNat - 48 := hFc5SpEq ▸ hFreshNat
  have hFcMso : MemStackOr sSet sFc5 (fun _ => False) := by
    have hWr (st : SvmState) (off v : UInt64) (hOff : off.toNat ≤ 32) :
        MemStackOr st (st.writeU64 (freshCtx + off) v) (fun _ => False) := by
      intro x hNot
      have hGe : STACK_MEM_HI.toNat ≤ x.toNat :=
        Nat.le_of_not_lt fun hLt => hNot (.inl hLt)
      have hAdd : (freshCtx + off).toNat = freshCtx.toNat + off.toNat :=
        u64_add_toNat_noWrap (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega)
      exact readU8_writeU64_disj st (freshCtx + off) x v
        (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega)
        (by omega)
    have hFc0Mso : MemStackOr s0 sFc0 (fun _ => False) := by
      rw [hFcS]
      exact MemStackOr.refl _ _
    have h1 : MemStackOr sFc0 sFc1 (fun _ => False) := hE1 ▸ hWr sFc0 0 pidPtr (by decide)
    have h2 : MemStackOr sFc1 sFc2 (fun _ => False) := hE2 ▸ hWr sFc1 8 mktPtr (by decide)
    have h3 : MemStackOr sFc2 sFc3 (fun _ => False) := hE3 ▸ hWr sFc2 16 1 (by decide)
    have h4 : MemStackOr sFc3 sFc4 (fun _ => False) := hE4 ▸ hWr sFc3 24 trailStart (by decide)
    have h5 : MemStackOr sFc4 sFc5 (fun _ => False) := hE5 ▸ hWr sFc4 32 trailCnt (by decide)
    exact hMso0.trans_same (hFc0Mso.trans_same (h1.trans_same (h2.trans_same (h3.trans_same (h4.trans_same h5)))))
  obtain ⟨_, sFresh, hFresh, h⟩ := (bind_ok_iff ..).mp h
  have hFreshSnap : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read sSet (legPtrAt fData j)).active ≠ 0 →
      (Leg.read sSet (legPtrAt fData j)).side ≠ SIDE_FLAT →
      (Leg.read sSet (legPtrAt fData j)).lastRefreshSlot = curSlot := fun j hj hAct hSd => by
    have hFrameP : portfolioLayout.frame fData := ⟨hVp.1, by
      have hPfl : PflOff.size.toNat = 976 := by decide
      have hHdr : portfolioLayout.hdr.size.toNat = 144 := by decide
      have hMul : portfolioLayout.count.toNat * portfolioLayout.stride.toNat = 832 := by decide
      have h2 := hVp.2
      dsimp only [fData]
      omega⟩
    have hSnap := Percolator.Verify.AbstractTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot
      (locked := false) hFrameP ⟨by
        change 192 ≤ sFc5.stackSp.toNat
        omega, by omega⟩ hFresh j hj
    have hjLt : j < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hj
    have hLegEq : Leg.read sFc5 (legPtrAt fData j) = Leg.read sSet (legPtrAt fData j) :=
      Leg.read_eq_of_memStackOr (legSpanValid hVp hjLt) hFcMso fun _ _ h => h
    have hSnap' := hSnap (by
      change (Leg.read sFc5 (legPtrAt fData j)).active ≠ 0
      rwa [hLegEq]) (by
      change (Leg.read sFc5 (legPtrAt fData j)).side ≠ SIDE_FLAT
      rwa [hLegEq])
    change (Leg.read sFc5 (legPtrAt fData j)).lastRefreshSlot = curSlot at hSnap'
    rwa [hLegEq] at hSnap'
  have hFreshSpLo : 48 * (8 - (0 : UInt64).toNat) ≤ sFc5.stackSp.toNat := by
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  obtain ⟨hFreshF, hFreshS⟩ := checkAllLegsFreshLoop_foot _ _ _ _ _ _ _ hFreshSpLo hFresh
  have hRtFresh : RtMeta b.sPre sFresh :=
    hRt0.trans (by
      have h1 : RtMeta s0 sFc5 := by
        rw [hE5, hE4, hE3, hE2, hE1, hFcS]
        exact ⟨rfl, rfl, rfl, rfl⟩
      exact h1.trans (checkAllLegsFreshLoop_rt hFresh))
  have hFreshTop : sFresh.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hFreshS.2
    omega
  have hFreshLo : 80000 ≤ sFresh.stackSp.toNat := by
    have := hFreshS.1
    omega
  have hFreshMso : MemStackOr sSet sFresh (fun _ => False) :=
    hFcMso.trans_same (hFreshF.mem.to_memStackOr (by omega))
  obtain ⟨availCap, sA1, hA1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hAvailNat, hA1Eq⟩ := (checkedAdd64_ok_iff ..).mp hA1
  subst sA1
  have hPortStep :
      ∃ sEq,
        (do
          SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
          let markP ← Market.get_markPrice mData
          let closeEff ← sideEffQty mData side rawClose
          let notional ← mulDiv64Ceil closeEff markP POS_SCALE
          let liqFeeBps ← Market.get_liqFeeBps mData
          let maxFee ← mulDiv64 notional liqFeeBps BPS_DEN
          k freshCtx availCap markP maxFee) sEq = .ok () sPost ∧
        MemStackOr sFresh sEq (fun _ => False) ∧ StackRoom sEq 79500 ∧ RtMeta b.sPre sEq ∧
        (shortfall = 0 →
          let p0Data := (b.acct 2).data
          let totMm := liqLegMmNat (Market.read b.sPre mData) side rawB +
            liqOtherMmSumNat p0Data slotIdx.toNat
          availCap.toNat + posPnl.toNat +
            liqOtherLockSumNat p0Data slotIdx.toNat +
            liqOtherCredPnlSumNat c p0Data slotIdx.toNat < totMm) := by
    by_cases hSf0 : (shortfall == 0) = true
    · simp only [hSf0, ↓reduceIte] at h
      have hSfEq0 : shortfall = 0 := beq_iff_eq.mp hSf0
      obtain ⟨totMm, sMm, hMmRun, h1⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hSMmEq, hTotMmNat⟩ := sumPortfolioMmLoop_spec fData 0 0 totMm sFresh sMm hMmRun
      subst sMm
      obtain ⟨portEq, sEq, hEqRun, h2⟩ := (bind_ok_iff ..).mp h1
      obtain ⟨hPortLt, h3⟩ := bind_require_ok h2
      have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have hFcOff (off : UInt64) (hOff : off.toNat ≤ 32) :
          (freshCtx + off).toNat = freshCtx.toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      have hMktPtrNat : mktPtr.toNat = sSet.stackSp.toNat - 8 := by
        rw [hMktArrPtr]
        have h8 : (8 : UInt64).toNat = 8 := rfl
        exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      have hFc5Reads :
          sFc5.readU64 (freshCtx + 8) = mktPtr ∧
          sFc5.readU64 mktPtr = b.slotPtr 1 ∧
          sFc5.readU64 (freshCtx + 16) = 1 ∧
          sFc5.readU64 (freshCtx + 24) = trailStart ∧
          sFc5.readU64 (freshCtx + 32) = trailCnt := by
        have hDisj (a c0 : UInt64) (ha : a.toNat + 8 ≤ c0.toNat ∨ c0.toNat + 8 ≤ a.toNat)
            (haB : a.toNat + 8 ≤ 2 ^ 64) (hcB : c0.toNat + 8 ≤ 2 ^ 64) :
            spansDisjoint a 8 c0 8 := by
          unfold spansDisjoint
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
        have hR32 : sFc5.readU64 (freshCtx + 32) = trailCnt := by
          rw [hE5]
          exact readU64_writeU64_same' sFc4 (freshCtx + 32) trailCnt
        have hR24 : sFc5.readU64 (freshCtx + 24) = trailStart := by
          rw [hE5, readU64_writeU64_disjoint_span _ _ _ _
            (by rw [hFcOff 32 (by decide)]
                have : (32 : UInt64).toNat = 32 := rfl
                omega)
            (by rw [hFcOff 24 (by decide)]
                have : (24 : UInt64).toNat = 24 := rfl
                omega)
            (hDisj _ _ (Or.inr (by
              rw [hFcOff 32 (by decide), hFcOff 24 (by decide)]
              have : (32 : UInt64).toNat = 32 := rfl
              have : (24 : UInt64).toNat = 24 := rfl
              omega))
              (by rw [hFcOff 32 (by decide)]
                  have : (32 : UInt64).toNat = 32 := rfl
                  omega)
              (by rw [hFcOff 24 (by decide)]
                  have : (24 : UInt64).toNat = 24 := rfl
                  omega))]
          rw [hE4]
          exact readU64_writeU64_same' sFc3 (freshCtx + 24) trailStart
        have hR16 : sFc5.readU64 (freshCtx + 16) = 1 := by
          have h16B : (freshCtx + 16).toNat + 8 ≤ 2 ^ 64 := by
            rw [hFcOff 16 (by decide)]
            have : (16 : UInt64).toNat = 16 := rfl
            omega
          have h24B : (freshCtx + 24).toNat + 8 ≤ 2 ^ 64 := by
            rw [hFcOff 24 (by decide)]
            have : (24 : UInt64).toNat = 24 := rfl
            omega
          have h32B : (freshCtx + 32).toNat + 8 ≤ 2 ^ 64 := by
            rw [hFcOff 32 (by decide)]
            have : (32 : UInt64).toNat = 32 := rfl
            omega
          rw [hE5, readU64_writeU64_disjoint_span _ _ _ _ h32B h16B
            (hDisj _ _ (Or.inr (by
              rw [hFcOff 32 (by decide), hFcOff 16 (by decide)]
              have : (32 : UInt64).toNat = 32 := rfl
              have : (16 : UInt64).toNat = 16 := rfl
              omega)) h32B h16B)]
          rw [hE4, readU64_writeU64_disjoint_span _ _ _ _ h24B h16B
            (hDisj _ _ (Or.inr (by
              rw [hFcOff 24 (by decide), hFcOff 16 (by decide)]
              have : (24 : UInt64).toNat = 24 := rfl
              have : (16 : UInt64).toNat = 16 := rfl
              omega)) h24B h16B)]
          rw [hE3]
          exact readU64_writeU64_same' sFc2 (freshCtx + 16) 1
        have hR8 : sFc5.readU64 (freshCtx + 8) = mktPtr := by
          have h8B : (freshCtx + 8).toNat + 8 ≤ 2 ^ 64 := by
            rw [hFcOff 8 (by decide)]
            have : (8 : UInt64).toNat = 8 := rfl
            omega
          have h16B : (freshCtx + 16).toNat + 8 ≤ 2 ^ 64 := by
            rw [hFcOff 16 (by decide)]
            have : (16 : UInt64).toNat = 16 := rfl
            omega
          have h24B : (freshCtx + 24).toNat + 8 ≤ 2 ^ 64 := by
            rw [hFcOff 24 (by decide)]
            have : (24 : UInt64).toNat = 24 := rfl
            omega
          have h32B : (freshCtx + 32).toNat + 8 ≤ 2 ^ 64 := by
            rw [hFcOff 32 (by decide)]
            have : (32 : UInt64).toNat = 32 := rfl
            omega
          rw [hE5, readU64_writeU64_disjoint_span _ _ _ _ h32B h8B
            (hDisj _ _ (Or.inr (by
              rw [hFcOff 32 (by decide), hFcOff 8 (by decide)]
              have : (32 : UInt64).toNat = 32 := rfl
              have : (8 : UInt64).toNat = 8 := rfl
              omega)) h32B h8B)]
          rw [hE4, readU64_writeU64_disjoint_span _ _ _ _ h24B h8B
            (hDisj _ _ (Or.inr (by
              rw [hFcOff 24 (by decide), hFcOff 8 (by decide)]
              have : (24 : UInt64).toNat = 24 := rfl
              have : (8 : UInt64).toNat = 8 := rfl
              omega)) h24B h8B)]
          rw [hE3, readU64_writeU64_disjoint_span _ _ _ _ h16B h8B
            (hDisj _ _ (Or.inr (by
              rw [hFcOff 16 (by decide), hFcOff 8 (by decide)]
              have : (16 : UInt64).toNat = 16 := rfl
              have : (8 : UInt64).toNat = 8 := rfl
              omega)) h16B h8B)]
          rw [hE2]
          exact readU64_writeU64_same' sFc1 (freshCtx + 8) mktPtr
        have hRMkt : sFc5.readU64 mktPtr = b.slotPtr 1 := by
          have hStepM (st : SvmState) (off v : UInt64) (hOff : off.toNat ≤ 32) :
              (st.writeU64 (freshCtx + off) v).readU64 mktPtr = st.readU64 mktPtr :=
            readU64_writeU64_disjoint_span st (freshCtx + off) mktPtr v
              (by rw [hFcOff off hOff]
                  omega)
              (by omega)
              (hDisj _ _ (Or.inl (by
                rw [hFcOff off hOff]
                omega))
                (by rw [hFcOff off hOff]
                    omega)
                (by omega))
          rw [hE5, hStepM sFc4 32 trailCnt (by decide),
            hE4, hStepM sFc3 24 trailStart (by decide),
            hE3, hStepM sFc2 16 1 (by decide),
            hE2, hStepM sFc1 8 mktPtr (by decide),
            hE1, hStepM sFc0 0 pidPtr (by decide), hFcS]
          exact hMktArr0
        exact ⟨hR8, hRMkt, hR16, hR24, hR32⟩
      let cred (j : Nat) : Nat :=
        let l := Leg.read sFresh (legPtrAt fData (UInt64.ofNat j))
        liqCreditedPnlNat (Market.readBytes (c.acctOrEmpty l.market).data) l.posPnl c.slot
      have hMeta := hSf0Meta hSfEq0
      have hFreshEqSetM : Market.read sFresh mData = Market.read sSet mData :=
        Market.read_eq_of_memStackOr hVm hFreshMso fun _ _ h => h
      have hFreshEqSetL (j : Nat) (hj : j < 8) :
          Leg.read sFresh (legPtrAt fData (UInt64.ofNat j)) =
            Leg.read sSet (legPtrAt fData (UInt64.ofNat j)) :=
        Leg.read_eq_of_memStackOr (legSpanValid hVp (UInt64.lt_iff_toNat_lt.mpr (by
          rw [UInt64.toNat_ofNat_of_lt' (by
            change j < 2 ^ 64
            omega)]
          exact hj))) hFreshMso fun _ _ h => h
      have hEqSpec := sumPortfolioEqLoop_spec fData freshCtx curSlot 0 freeCap portEq cred sFresh sEq
        hVp ⟨by
          have : (0 : UInt64).toNat = 0 := rfl
          omega, hFreshTop⟩ (fun j hj st m hMsoSt hAbove _ _ => by
          have hjU : UInt64.ofNat j < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by
            rw [UInt64.toNat_ofNat_of_lt' (by
              change j < 2 ^ 64
              omega)]
            exact hj)
          have hLegSt : Leg.read st (legPtrAt fData (UInt64.ofNat j)) =
              Leg.read sFresh (legPtrAt fData (UInt64.ofNat j)) :=
            Leg.read_eq_of_memStackOr (legSpanValid hVp hjU) hMsoSt fun _ _ h => h
          refine ⟨fun hP0 => by
            dsimp only [cred]
            rw [← hLegSt, hP0]
            rfl, fun hPos hRes => ?_⟩
          have hMsoPreSt : MemStackOr b.sPre st (b.inDirtyDataSlots [0, 1, 2]) :=
            hSetPre.trans_same ((hFreshMso.trans_same hMsoSt).weaken fun _ h => False.elim h)
          have hM1StEq : (Market.read st mData).status = STATUS_ACTIVE ∧
              (Market.read st mData).lastOracleSlot = (Market.read b.sPre mData).lastOracleSlot ∧
              (Market.read st mData).maxStaleness = (Market.read b.sPre mData).maxStaleness := by
            have hEq : Market.read st mData = Market.read sSet mData :=
              (Market.read_eq_of_memStackOr hVm hMsoSt fun _ _ h => h).trans hFreshEqSetM
            rw [hEq]
            exact ⟨hMeta.1, hMeta.2.1, hMeta.2.2.1⟩
          have hRdAbove (p : Ptr) (hLo : freshCtx.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ 2 ^ 64) :
              st.readU64 p = sFc5.readU64 p :=
            readU64_eq_of_memEqRange hHi fun x hx => by
              obtain ⟨hxLo, _⟩ := hx
              have hSpLe : sFresh.stackSp.toNat ≤ freshCtx.toNat := hFc5SpEq ▸ hFreshS.2
              have h1 := hAbove x (by omega)
              have h2 := hFreshF.mem x (fun hOr => hOr.elim (fun hLt => by omega) id)
              exact h1.trans h2
          have hFc8 : st.readU64 (freshCtx + 8) = mktPtr :=
            (hRdAbove _ (by rw [hFcOff 8 (by decide)]
                            omega) (by rw [hFcOff 8 (by decide)]
                                       have : (8 : UInt64).toNat = 8 := rfl
                                       omega)).trans hFc5Reads.1
          have hFcMkt : st.readU64 (st.readU64 (freshCtx + 8)) = b.slotPtr 1 := by
            rw [hFc8]
            exact (hRdAbove mktPtr (by omega) (by omega)).trans hFc5Reads.2.1
          have hFc16 : st.readU64 (freshCtx + 16) = 1 :=
            (hRdAbove _ (by rw [hFcOff 16 (by decide)]
                            omega) (by rw [hFcOff 16 (by decide)]
                                       have : (16 : UInt64).toNat = 16 := rfl
                                       omega)).trans hFc5Reads.2.2.1
          have hFc24 : st.readU64 (freshCtx + 24) =
              if UInt64.ofNat (b.specs.length - startIdx) > 0 then nthCursorAt ACC_MEM_LO b.specs startIdx else 0 := by
            rw [← hTsEq]
            exact (hRdAbove _ (by rw [hFcOff 24 (by decide)]
                                  omega) (by rw [hFcOff 24 (by decide)]
                                             have : (24 : UInt64).toNat = 24 := rfl
                                             omega)).trans hFc5Reads.2.2.2.1
          have hFc32 : st.readU64 (freshCtx + 32) = UInt64.ofNat (b.specs.length - startIdx) := by
            rw [← hTcEq]
            exact (hRdAbove _ (by rw [hFcOff 32 (by decide)]
                                  omega) (by rw [hFcOff 32 (by decide)]
                                             have : (32 : UInt64).toNat = 32 := rfl
                                             omega)).trans hFc5Reads.2.2.2.2
          have hCredEq := resolveLegMkt_credited_eq b hNd1 hSz1 hMsoPreSt hCurSlot hM1Act hM1Fresh
            hM1StEq hStart7 hStartLe hFcMkt hFc16 hFc24 hFc32 hPos hRes
          dsimp only [cred]
          rw [← hLegSt]
          exact hCredEq) hEqRun
      obtain ⟨hPortEqNat, hEqStep, hRtEq, hEqSym⟩ := hEqSpec
      have hPortLtNat : portEq.toNat < totMm.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hPortLt)
      have hTotMmLtU64 : totMm.toNat ≤ 2 ^ 64 - 1 := by
        have := totMm.toNat_lt
        omega
      have hUnbounded : freeCap.toNat + sumFrom8 (legEqTerm sFresh fData cred) 0 <
          sumFrom8 (legMmTerm sFresh fData) 0 := by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        rw [h0, Nat.zero_add] at hTotMmNat
        rw [h0] at hPortEqNat
        rw [hPortEqNat, hTotMmNat] at hPortLtNat
        omega
      have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
      have hOfIdx : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
      have hOthLegAt : ∀ j < 8, j ≠ slotIdx.toNat →
          Leg.read sFresh (legPtrAt fData (UInt64.ofNat j)) = legAt (b.acct 2).data j := by
        intro j hj hNe
        have hNeU : UInt64.ofNat j ≠ slotIdx := fun hEq => hNe (by
          have hToN := congrArg UInt64.toNat hEq
          rwa [UInt64.toNat_ofNat_of_lt' (by
            change j < 2 ^ 64
            omega)] at hToN)
        have hjU : (UInt64.ofNat j).toNat < 8 := by
          rw [UInt64.toNat_ofNat_of_lt' (by
            change j < 2 ^ 64
            omega)]
          exact hj
        rw [hFreshEqSetL j hj, hOthPre (UInt64.ofNat j) hjU hNeU]
        have hInfo2 := b.slot_info hNd2
        exact (legAt_eq_legRead hVp hSz2 (fun i hiB => (hInfo2.2.2.2.2.2.2.2.2.2 i hiB).symm) hj).symm
      have hEqLIdx : Leg.read sFresh (legPtrAt fData (UInt64.ofNat slotIdx.toNat)) =
          Leg.read sSet (legPtrAt fData slotIdx) := by
        rw [hOfIdx]
        exact Leg.read_eq_of_memStackOr (legSpanValid hVp hi) hFreshMso fun _ _ h => h
      have hActJ : (Leg.read sFresh (legPtrAt fData (UInt64.ofNat slotIdx.toNat))).active ≠ 0 := by
        rw [hEqLIdx]
        exact hMeta.2.2.2.1
      have hSideJ : (Leg.read sFresh (legPtrAt fData (UInt64.ofNat slotIdx.toNat))).side ≠ SIDE_FLAT := by
        rw [hEqLIdx]
        exact hSideNe
      have hBkJ : (Leg.read sFresh (legPtrAt fData (UInt64.ofNat slotIdx.toNat))).bankruptMark = 0 := by
        rw [hEqLIdx]
        exact hMeta.2.2.2.2.2
      have hCredJ : cred slotIdx.toNat =
          (Leg.read sFresh (legPtrAt fData (UInt64.ofNat slotIdx.toNat))).posPnl.toNat := by
        dsimp only [cred]
        rw [hEqLIdx, hMeta.2.2.2.2.1]
        have hMktPre := read_mkt_pre b hNd1 hSz1
        unfold liqCreditedPnlNat
        rw [← hMktPre]
        by_cases hP0 : (Leg.read sSet (legPtrAt fData slotIdx)).posPnl = 0
        · simp [hP0]
        · have hAgeLe : mktOracleFresh (Market.read b.sPre (b.dataPtr 1)) c.slot := by
            unfold mktOracleFresh
            omega
          simp [hP0, hM1Act, hAgeLe]
      have hMmSplit := mmSumFrom_eq_split hi8 hActJ hSideJ hOthLegAt
      have hEqSplit := eqSumFrom_eq_split hi8 hActJ hSideJ hBkJ hCredJ hOthLegAt
        (fun j hj hNe _ _ => by
          dsimp only [cred]
          rw [hOthLegAt j hj hNe])
      rw [hEqLIdx] at hMmSplit hEqSplit
      rw [hMmSplit, hEqSplit, hMmSet, ← hLockSet, ← hPnlSet] at hUnbounded
      refine ⟨sEq, h3, hEqSym.mem.to_memStackOr hFreshTop,
        ⟨by have h0 : (0 : UInt64).toNat = 0 := rfl
            have := hEqStep.1.1
            rw [h0] at this
            omega, Nat.le_trans hEqStep.1.2 hFreshTop⟩,
        hRtFresh.trans hRtEq, fun _ => by
          dsimp only [mData]
          omega⟩
    · simp only [hSf0, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨sFresh, h, MemStackOr.refl _ _, ⟨by omega, hFreshTop⟩, hRtFresh,
        fun h0 => absurd (beq_iff_eq.mpr h0) hSf0⟩
  obtain ⟨sEq, h, hEqMso, hEqRoom, hRtEq, hPortHealth⟩ := hPortStep
  have hFreshEqMso : MemStackOr sSet sEq (fun _ => False) := hFreshMso.trans_same hEqMso
  obtain ⟨hReqMode, h⟩ := bind_require_ok h
  have hMode0Sf : mode = 0 → 0 < shortfall := fun hM0 => by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hReqMode
    rcases hReqMode with hM1 | hSf
    · exact absurd (hM0.symm.trans hM1) (by decide)
    · exact hSf
  obtain ⟨markP, sA3, hA3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMarkEq, hA3Eq⟩ := (loadU64_ok_iff ..).mp hA3
  subst sA3
  obtain ⟨closeEff, sA4, hA4, h⟩ := (bind_ok_iff ..).mp h
  have hA4Step : MemStackOr sEq sA4 (fun _ => False) ∧ StackRoom sA4 79000 ∧ RtMeta b.sPre sA4 ∧
      closeEff.toNat = liqEffQtyCeilNat (Market.read sEq mData) side rawClose := by
    unfold sideEffQty at hA4
    obtain ⟨oiQ, sQ1, hQ1, hA4⟩ := (bind_ok_iff ..).mp hA4
    obtain ⟨hOiQ, hQ1Eq⟩ := (loadU64_ok_iff ..).mp hQ1
    subst sQ1
    obtain ⟨rawQ, sQ2, hQ2, hA4⟩ := (bind_ok_iff ..).mp hA4
    obtain ⟨hRawQ, hQ2Eq⟩ := (loadU64_ok_iff ..).mp hQ2
    subst sQ2
    obtain ⟨hEffVal, hE2⟩ := Specs.effQtyCeil_spec ⟨by have := hEqRoom.1
                                                       omega, hEqRoom.2⟩ hA4
    have hOiM : oiQ = if side = SIDE_LONG then (Market.read sEq mData).oiLong
        else (Market.read sEq mData).oiShort := by
      by_cases hL : side = SIDE_LONG
      · simp only [hL, beq_self_eq_true, ↓reduceIte] at hOiQ ⊢
        exact hOiQ
      · have hBf : (side == SIDE_LONG) = false := beq_false_of_ne hL
        simp only [hL, hBf, ↓reduceIte, Bool.false_eq_true] at hOiQ ⊢
        exact hOiQ
    have hRawM : rawQ = if side = SIDE_LONG then (Market.read sEq mData).rawBasisLong
        else (Market.read sEq mData).rawBasisShort := by
      by_cases hL : side = SIDE_LONG
      · simp only [hL, beq_self_eq_true, ↓reduceIte] at hRawQ ⊢
        exact hRawQ
      · have hBf : (side == SIDE_LONG) = false := beq_false_of_ne hL
        simp only [hL, hBf, ↓reduceIte, Bool.false_eq_true] at hRawQ ⊢
        exact hRawQ
    have hEffN : closeEff.toNat = liqEffQtyCeilNat (Market.read sEq mData) side rawClose := by
      unfold liqEffQtyCeilNat
      rw [hEffVal, hOiM, hRawM]
      by_cases hL : side = SIDE_LONG
      · simp only [hL, ↓reduceIte]
        by_cases hR0 : (Market.read sEq mData).rawBasisLong = 0
        · simp [hR0]
        · have hR0N : (Market.read sEq mData).rawBasisLong.toNat ≠ 0 :=
            fun hz => hR0 (UInt64.toNat_inj.mp hz)
          simp only [hR0, hR0N, ↓reduceIte]
          by_cases hGe : (Market.read sEq mData).oiLong ≥ (Market.read sEq mData).rawBasisLong
          · have hGeN := UInt64.le_iff_toNat_le.mp hGe
            simp only [hGe, hGeN, ↓reduceIte]
          · have hGeN : ¬ ((Market.read sEq mData).oiLong.toNat ≥ (Market.read sEq mData).rawBasisLong.toNat) :=
              fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
            simp only [hGe, hGeN, ↓reduceIte]
            exact (ceilDiv_eq_div (Nat.pos_of_ne_zero hR0N)).symm
      · simp only [hL, ↓reduceIte]
        by_cases hR0 : (Market.read sEq mData).rawBasisShort = 0
        · simp [hR0]
        · have hR0N : (Market.read sEq mData).rawBasisShort.toNat ≠ 0 :=
            fun hz => hR0 (UInt64.toNat_inj.mp hz)
          simp only [hR0, hR0N, ↓reduceIte]
          by_cases hGe : (Market.read sEq mData).oiShort ≥ (Market.read sEq mData).rawBasisShort
          · have hGeN := UInt64.le_iff_toNat_le.mp hGe
            simp only [hGe, hGeN, ↓reduceIte]
          · have hGeN : ¬ ((Market.read sEq mData).oiShort.toNat ≥ (Market.read sEq mData).rawBasisShort.toNat) :=
              fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
            simp only [hGe, hGeN, ↓reduceIte]
            exact (ceilDiv_eq_div (Nat.pos_of_ne_zero hR0N)).symm
    exact ⟨hE2.2.1, ⟨by
        have := hE2.1.1
        have := hEqRoom.1
        omega, Nat.le_trans hE2.1.2 hEqRoom.2⟩,
      hRtEq.trans (effQtyCeil_rt hA4), hEffN⟩
  obtain ⟨notional, sA5, hA5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hPosScalePos, hNotNat, hA5St⟩ := Specs.mulDiv64Ceil_step ⟨by have := hA4Step.2.1.1
                                                                       omega, hA4Step.2.1.2⟩ hA5
  have hRt5 := hA4Step.2.2.1.trans (mulDiv64Ceil_rt hA5)
  obtain ⟨liqFeeBps, sA6, hA6, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hFeeBpsEq, hA6Eq⟩ := (loadU64_ok_iff ..).mp hA6
  subst sA6
  obtain ⟨maxFee, sA7, hA7, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hMaxFeeNat, hA7St⟩ := Specs.mulDiv64_step ⟨by have := hA5St.1.1
                                                           have := hA4Step.2.1.1
                                                           omega,
    Nat.le_trans hA5St.1.2 hA4Step.2.1.2⟩ hA7
  have hRt7 := hRt5.trans (mulDiv64_rt hA7)
  have hMsoFrA5 : MemStackOr sEq sA5 (fun _ => False) := hA4Step.1.trans_same hA5St.2.1
  have hMsoFrA7 : MemStackOr sEq sA7 (fun _ => False) := hMsoFrA5.trans_same hA7St.2.1
  have hMktFrA5 : Market.read sA5 mData = Market.read sEq mData :=
    Market.read_eq_of_memStackOr hVm hMsoFrA5 fun _ _ h => h
  have hMktFrA7 : Market.read sA7 mData = Market.read sEq mData :=
    Market.read_eq_of_memStackOr hVm hMsoFrA7 fun _ _ h => h
  have hMaxFeeFormula : maxFee.toNat = liqMaxFeeNat (Market.read sA7 mData) side rawClose := by
    rw [hMktFrA7]
    unfold liqMaxFeeNat
    rw [hMaxFeeNat, hNotNat, hA4Step.2.2.2, ← ceilDiv_eq_div hPosScalePos]
    have hBpsFr : liqFeeBps = (Market.read sEq mData).liqFeeBps := by
      have h1 : (Market.read sA5 mData).liqFeeBps = (Market.read sEq mData).liqFeeBps :=
        congrArg Market.liqFeeBps hMktFrA5
      exact hFeeBpsEq.trans h1
    rw [hMarkEq, hBpsFr]
    rfl
  exact ⟨freshCtx, availCap, markP, maxFee, sA7, h,
    hFreshEqMso.trans_same hMsoFrA7,
    ⟨by have := hA7St.1.1
        have := hA5St.1.1
        have := hA4Step.2.1.1
        omega,
     Nat.le_trans hA7St.1.2 (Nat.le_trans hA5St.1.2 hA4Step.2.1.2)⟩, hRt7,
    hAvailNat, hMarkEq.trans (congrArg Market.markPrice hMktFrA7).symm, hMaxFeeFormula,
    hFreshSnap, hPortHealth, hMode0Sf⟩

private theorem settle_summary {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sClk sSet : SvmState}
    (P : LiqPrefixOut c ms sg ix pid) (pf : PFrame (P.b.dataPtr 0) (P.b.dataPtr 1) (P.b.dataPtr 2))
    {slotIdx curSlot rawB shortfall : UInt64} {side : UInt8}
    (hi : slotIdx < MAX_LEGS)
    (hClkMso : MemStackOr P.b.sPre sClk (fun _ => False))
    (hRtClk : RtMeta P.b.sPre sClk)
    (hClkRoom : StackRoom sClk 90500)
    (hFindSpec : FirstRes (Percolator.Core.Kernels.Specs.LegMatch sClk (P.b.dataPtr 2)
      (P.b.sPre.readU64 (P.b.dataPtr 1 + Market.marketIdOff))) 0 slotIdx)
    (hSideEq : side = sClk.readU8 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.sideOff))
    (hRawBEq : rawB = sClk.readU64 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.rawBasisOff))
    (hSet : settleAndRefreshLeg (P.b.dataPtr 0) (P.b.dataPtr 1) (P.b.dataPtr 2) slotIdx curSlot
      (byteArrayRead ix 1 == 0) sClk = .ok shortfall sSet) :
    let dData := P.b.dataPtr 0
    let mData := P.b.dataPtr 1
    let fData := P.b.dataPtr 2
    ((Leg.read P.b.sPre (legPtrAt fData slotIdx)).active ≠ 0 ∧
     (Leg.read P.b.sPre (legPtrAt fData slotIdx)).marketId = (Market.read P.b.sPre mData).marketId ∧
     (Leg.read P.b.sPre (legPtrAt fData slotIdx)).rawBasis = rawB ∧
     (Leg.read P.b.sPre (legPtrAt fData slotIdx)).side = side) ∧
    (Dex.read sSet dData).vaultBalance = (Dex.read P.b.sPre dData).vaultBalance ∧
    (dexSolvent (Dex.read P.b.sPre dData) → dexSolvent (Dex.read sSet dData)) ∧
    (let m0 := Market.read P.b.sPre mData
     let m1 := Market.read sSet mData
     mktRulesFrozen m0 m1 ∧ (m1.status = STATUS_ACTIVE ∨ m1.status = STATUS_WINDDOWN) ∧
     m1.oiLong = m0.oiLong ∧ m1.oiShort = m0.oiShort ∧
     m1.rawBasisLong = m0.rawBasisLong ∧ m1.rawBasisShort = m0.rawBasisShort ∧
     m1.adlLong = m0.adlLong ∧ m1.adlShort = m0.adlShort ∧ m1.markPrice = m0.markPrice) ∧
    sSet.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = rawB ∧
    sSet.readU8 (legPtrAt fData slotIdx + Leg.sideOff) = side ∧
    MemStackOr P.b.sPre sSet (P.b.inDirtyDataSlots [0, 1, 2]) ∧
    RtMeta P.b.sPre sSet ∧
    StackRoom sSet 90000 := by
  let b := P.b
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have hClkTop : sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := hClkRoom.2
  have hClkLo : 96 ≤ sClk.stackSp.toNat := by
    have := hClkRoom.1
    omega
  have hVl := legSpanValid pf.vp hi
  have hLegPre0 : (Leg.read b.sPre (legPtrAt fData slotIdx)).active ≠ 0 ∧
      (Leg.read b.sPre (legPtrAt fData slotIdx)).marketId = (Market.read b.sPre mData).marketId ∧
      (Leg.read b.sPre (legPtrAt fData slotIdx)).rawBasis = rawB ∧
      (Leg.read b.sPre (legPtrAt fData slotIdx)).side = side := by
    have hLegClk : Leg.read sClk (legPtrAt fData slotIdx) = Leg.read b.sPre (legPtrAt fData slotIdx) :=
      Leg.read_eq_of_memStackOr hVl hClkMso fun _ _ h => h
    have hMatch : (Leg.read sClk (legPtrAt fData slotIdx)).active ≠ 0 ∧
        (Leg.read sClk (legPtrAt fData slotIdx)).marketId = b.sPre.readU64 (mData + Market.marketIdOff) := by
      rcases hFindSpec with ⟨_, _, hm, _⟩ | ⟨hEq, _⟩
      · exact hm
      · exact absurd (hEq ▸ hi) (by decide)
    refine ⟨hLegClk ▸ hMatch.1, hLegClk ▸ hMatch.2, ?_, ?_⟩
    · have hSpanR : SpanValid (legPtrAt fData slotIdx + Leg.rawBasisOff) 8 := sub_span_valid hVl (by decide)
      exact (rd64_of_mso hSpanR hClkMso fun _ _ h => h).symm.trans hRawBEq.symm
    · have hSpanS : SpanValid (legPtrAt fData slotIdx + Leg.sideOff) 1 := sub_span_valid hVl (by decide)
      exact (rd8_of_mso hSpanS.1 hClkMso fun h => h).symm.trans hSideEq.symm
  have hCtxClk : Ctx b.sPre sClk dData mData fData (legPtrAt fData slotIdx)
      (Dex.read b.sPre dData) (Market.read b.sPre mData) (PortfolioHeader.read b.sPre fData)
      (Leg.read b.sPre (legPtrAt fData slotIdx)) :=
    (Ctx.init (s := b.sPre) (d := dData) (m := mData) (p := fData) (lp := legPtrAt fData slotIdx)).stackOnly
      (pf.leg hi8) hClkMso
  have hAct0 : (Market.read b.sPre mData).status = STATUS_ACTIVE := by
    have hRd1 := read_mkt_pre b (P.nd 1) P.hSz1
    have hKey1 : b.key 1 = P.mkt.key := by
      unfold TxSlotBundle.key TxSlotBundle.accMeta
      simp only [P.hMs]
      rfl
    rw [hRd1, hKey1]
    exact P.hLink.2.2.1
  obtain ⟨D1, M1, H1, L1, hCtx1, hDm1, _, _, _⟩ := settle_dm
    (ok := fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) (bad := false) (buf := false)
    pf hi8 hCtxClk hLegPre0.1 ⟨by omega, hClkTop⟩ hSet (fun h => by cases h)
    (.inl (fun e => absurd (hAct0.symm.trans e) (by decide)))
    (.inl rfl) (.inr (.inl rfl)) (fun _ => .inr (.inr rfl))
  obtain ⟨hSetNoOi, hSetSt⟩ := settleAndRefreshLeg_noOiSR hi hClkLo hSet
  have hRtSet := hRtClk.trans (settleAndRefreshLeg_rt hSet)
  have hSetTop : sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSetSt.2 hClkTop
  have hSetLo : 90000 ≤ sSet.stackSp.toNat := by
    have := hSetSt.1
    have := hClkRoom.1
    omega
  have hM1St : M1.status = STATUS_ACTIVE ∨ M1.status = STATUS_WINDDOWN := by
    have hLive1 : M1.status ≠ STATUS_RESOLVED := fun e =>
      absurd (hAct0.symm.trans (hDm1.ins.st.mp e)) (by decide)
    exact (hDm1.bufRel (hAct0 ▸ by decide)).mono.elim (Or.imp (·.trans hAct0) (·.2)) fun ⟨_, hr⟩ =>
      absurd hr hLive1
  have hM1Oi := mkt_oi_eq_of_noOi pf hClkTop hSetNoOi
  have hMktClk : Market.read sClk mData = Market.read b.sPre mData :=
    Market.read_eq_of_memStackOr pf.vm hClkMso fun _ _ h => h
  have hL1SR := leg_sr_eq_of_noOi pf hi hClkTop hSetNoOi
  have hSetPre : MemStackOr b.sPre sSet (b.inDirtyDataSlots [0, 1, 2]) :=
    (hClkMso.weaken fun _ h => False.elim h).trans_same
      ((hSetNoOi.mem.to_memStackOr hClkTop).weaken fun x hx => by
        rcases hx with hD | hM | hP
        · refine ⟨0, by simp, P.nd 0, ?_⟩
          have hIn := rec_inSpan pf.vd (by decide) hD
          unfold inSpan at hIn
          unfold inSpanNat
          change (P.b.dataPtr 0).toNat ≤ x.toNat ∧
            x.toNat < (P.b.dataPtr 0).toNat + ((P.b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat)
          have hSz0 := P.hSz0
          omega
        · refine ⟨1, by simp, P.nd 1, ?_⟩
          have h1 : mData.toNat + Market.size.toNat < 2 ^ 64 := pf.vm.2
          have hMkt : Market.size.toNat = 464 := by decide
          simp only [NoOiM, BankruptW] at hM
          have hSub : (x - mData).toNat < 464 := hM.1.2.1
          have hxN := x.toNat_lt
          have hmN := mData.toNat_lt
          rw [UInt64.toNat_sub] at hSub
          unfold inSpanNat
          change mData.toNat ≤ x.toNat ∧
            x.toNat < mData.toNat + ((P.b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat)
          have hSz1 := P.hSz1
          omega
        · refine ⟨2, by simp, P.nd 2, ?_⟩
          simp only [NoLegSRP] at hP
          have hIn := rec_inSpan pf.vp (by decide) hP.1
          unfold inSpan at hIn
          unfold inSpanNat
          change (P.b.dataPtr 2).toNat ≤ x.toNat ∧
            x.toNat < (P.b.dataPtr 2).toNat + ((P.b.acct 2).data.size + ABI.maxPermittedDataIncrease.toNat)
          have hSz2 := P.hSz2
          omega)
  have hD1Vb : D1.vaultBalance = (Dex.read b.sPre dData).vaultBalance :=
    congrArg (fun t => t.2.2.2) hDm1.dex
  have hD1Sol : dexSolvent (Dex.read b.sPre dData) → dexSolvent D1 := fun hSol => by
    unfold dexSolvent at hSol ⊢
    change dexBucketSum D1 ≤ D1.vaultBalance.toNat
    change dexBucketSum (Dex.read b.sPre dData) ≤ (Dex.read b.sPre dData).vaultBalance.toNat at hSol
    rw [dexTrace_bucketSum_eq hDm1.dexStep (fun _ hk => hk), hD1Vb]
    exact hSol
  have hSetVb : (Dex.read sSet dData).vaultBalance = (Dex.read b.sPre dData).vaultBalance := by
    rw [hCtx1.rd]
    exact hD1Vb
  have hSetSol : dexSolvent (Dex.read b.sPre dData) → dexSolvent (Dex.read sSet dData) := by
    rw [hCtx1.rd]
    exact hD1Sol
  refine ⟨hLegPre0, hSetVb, hSetSol, ?_,
    hL1SR.2.trans hRawBEq.symm, hL1SR.1.trans hSideEq.symm, hSetPre, hRtSet, ⟨hSetLo, hSetTop⟩⟩
  rw [hCtx1.rm]
  refine ⟨dm_to_mktRulesFrozen hDm1, hM1St, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Market.oiLong hCtx1.rm).symm.trans (hM1Oi.1.trans (congrArg Market.oiLong hMktClk))
  · exact (congrArg Market.oiShort hCtx1.rm).symm.trans (hM1Oi.2.1.trans (congrArg Market.oiShort hMktClk))
  · exact (congrArg Market.rawBasisLong hCtx1.rm).symm.trans
      (hM1Oi.2.2.1.trans (congrArg Market.rawBasisLong hMktClk))
  · exact (congrArg Market.rawBasisShort hCtx1.rm).symm.trans
      (hM1Oi.2.2.2.1.trans (congrArg Market.rawBasisShort hMktClk))
  · exact (congrArg Market.adlLong hCtx1.rm).symm.trans (hM1Oi.2.2.2.2.1.trans (congrArg Market.adlLong hMktClk))
  · exact (congrArg Market.adlShort hCtx1.rm).symm.trans
      (hM1Oi.2.2.2.2.2.trans (congrArg Market.adlShort hMktClk))
  · have hK := congrArg (fun t => t.2.2.2.1) hDm1.mkt
    simp only [Percolator.Verify.PromiseCoreWaveHandlers.keptOf, ↓reduceIte, Option.some.injEq] at hK
    exact congrArg Prod.fst hK

private theorem peel_clk_to_settle {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (P : LiqPrefixOut c ms sg ix pid) (pf : PFrame (P.b.dataPtr 0) (P.b.dataPtr 1) (P.b.dataPtr 2))
    {k : UInt64 → UInt64 → UInt8 → UInt64 → UInt64 → SolanaM Unit}
    (hH :
      (do
        let curSlot ← Kernels.getClockSlot
        checkOracleFresh (P.b.dataPtr 1) curSlot
        let slotIdx ← findLegLoop (P.b.dataPtr 2) (P.b.sPre.readU64 (P.b.dataPtr 1 + Market.marketIdOff)) 0
        SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
        Leg.require_market (legPtrAt (P.b.dataPtr 2) slotIdx) (AccountView.keyPtr (P.b.slotPtr 1)) PErr.marketMismatch
        let side ← Leg.get_side (legPtrAt (P.b.dataPtr 2) slotIdx)
        let rawB ← Leg.get_rawBasis (legPtrAt (P.b.dataPtr 2) slotIdx)
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
        let oiSide0 ← loadU64 (P.b.dataPtr 1) (if side == SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
        SolanaM.require (oiSide0 > 0) PErr.adlHaircutActive
        let shortfall ← settleAndRefreshLeg (P.b.dataPtr 0) (P.b.dataPtr 1) (P.b.dataPtr 2) slotIdx curSlot
          (byteArrayRead ix 1 == 0)
        k curSlot slotIdx side rawB shortfall) P.b.sPre = .ok () sPost) :
    ∃ curSlot slotIdx side rawB shortfall sSet,
      k curSlot slotIdx side rawB shortfall sSet = .ok () sPost ∧
      slotIdx < MAX_LEGS ∧ side ≠ SIDE_FLAT ∧ 0 < rawB ∧
      ((Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)).active ≠ 0 ∧
       (Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)).marketId =
         (Market.read P.b.sPre (P.b.dataPtr 1)).marketId ∧
       (Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)).rawBasis = rawB ∧
       (Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)).side = side) ∧
      (Dex.read sSet (P.b.dataPtr 0)).vaultBalance = (Dex.read P.b.sPre (P.b.dataPtr 0)).vaultBalance ∧
      (dexSolvent (Dex.read P.b.sPre (P.b.dataPtr 0)) → dexSolvent (Dex.read sSet (P.b.dataPtr 0))) ∧
      (let m0 := Market.read P.b.sPre (P.b.dataPtr 1)
       let m1 := Market.read sSet (P.b.dataPtr 1)
       mktRulesFrozen m0 m1 ∧ (m1.status = STATUS_ACTIVE ∨ m1.status = STATUS_WINDDOWN) ∧
       m1.oiLong = m0.oiLong ∧ m1.oiShort = m0.oiShort ∧
       m1.rawBasisLong = m0.rawBasisLong ∧ m1.rawBasisShort = m0.rawBasisShort ∧
       m1.adlLong = m0.adlLong ∧ m1.adlShort = m0.adlShort ∧ m1.markPrice = m0.markPrice) ∧
      sSet.readU64 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.rawBasisOff) = rawB ∧
      sSet.readU8 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.sideOff) = side ∧
      MemStackOr P.b.sPre sSet (P.b.inDirtyDataSlots [0, 1, 2]) ∧
      RtMeta P.b.sPre sSet ∧
      StackRoom sSet 90000 ∧
      curSlot = c.slot ∧
      c.slot.toNat - (Market.read P.b.sPre (P.b.dataPtr 1)).lastOracleSlot.toNat ≤
        (Market.read P.b.sPre (P.b.dataPtr 1)).maxStaleness.toNat ∧
      (∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
        Leg.read sSet (legPtrAt (P.b.dataPtr 2) k) = Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) k)) ∧
      (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).cachedMm.toNat =
        liqLegMmNat (Market.read P.b.sPre (P.b.dataPtr 1)) side rawB ∧
      (let m0 := Market.read P.b.sPre (P.b.dataPtr 1)
       let p0 := PortfolioHeader.read P.b.sPre (P.b.dataPtr 2)
       let l0 := Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)
       let kSide := if l0.side = SIDE_LONG then m0.kLong else m0.kShort
       let rawLoss := ceilDiv (l0.rawBasis.toNat * (l0.entryK - kSide).toNat)
         (POS_SCALE.toNat * K_SCALE.toNat)
       let sfNat := Nat.min rawLoss (2 ^ 64 - 1) -
         (p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat)
       (0 < shortfall →
         kSide < l0.entryK ∧
         0 < sfNat ∧
         (Market.read sSet (P.b.dataPtr 1)).buffer.toNat =
           m0.buffer.toNat - Nat.min sfNat m0.buffer.toNat ∧
         m0.insurance ≤ (Market.read sSet (P.b.dataPtr 1)).insurance ∧
         (m0.insFronted = 0 → (Market.read sSet (P.b.dataPtr 1)).insurance = m0.insurance) ∧
         (PortfolioHeader.read sSet (P.b.dataPtr 2)).capital = 0 ∧
         (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).lockedMm = 0 ∧
         (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).posPnl = 0) ∧
       (l0.entryK ≤ kSide →
         shortfall = 0 ∧
         p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat ≤
           (PortfolioHeader.read sSet (P.b.dataPtr 2)).capital.toNat +
           (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).lockedMm.toNat +
           (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).posPnl.toNat) ∧
       (shortfall = 0 →
         liqSettledEquityMinNat m0 p0 l0 ≤
           (PortfolioHeader.read sSet (P.b.dataPtr 2)).capital.toNat +
           (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).lockedMm.toNat +
           (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).posPnl.toNat ∧
         (Market.read sSet (P.b.dataPtr 1)).status = m0.status ∧
         (Market.read sSet (P.b.dataPtr 1)).lastOracleSlot = m0.lastOracleSlot ∧
         (Market.read sSet (P.b.dataPtr 1)).maxStaleness = m0.maxStaleness ∧
         (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).active = l0.active ∧
         (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).market = l0.market ∧
         (Leg.read sSet (legPtrAt (P.b.dataPtr 2) slotIdx)).bankruptMark = 0) ∧
       l0.market = P.b.key 1 ∧
       m0.status = STATUS_ACTIVE) := by
  let b := P.b
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  obtain ⟨curSlot, sClk, hClk, hH⟩ := (bind_ok_iff ..).mp hH
  have hCurSlotEq : curSlot = c.slot := (TradeOpenGuards.getClockSlot_slot_res hClk).1
  have hSp0 : b.sPre.stackSp = STACK_MEM_HI := rfl
  have hBig : 100000 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨hClkF, hClkS⟩ := getClockSlot_foot (by rw [hSp0]
                                                 omega) hClk
  have hRtClk : RtMeta b.sPre sClk := getClockSlot_rt hClk
  have hClkMso : MemStackOr b.sPre sClk (fun _ => False) :=
    hClkF.mem.to_memStackOr (by rw [hSp0]
                                exact Nat.le_refl _)
  obtain ⟨_, sOrac, hOrac, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hOracEq, hOracFreshClk⟩ := checkOracleFresh_nat hOrac
  subst sOrac
  have hMktClkPre : Market.read sClk mData = Market.read b.sPre mData :=
    Market.read_eq_of_memStackOr pf.vm hClkMso fun _ _ h => h
  have hOracFreshPre : c.slot.toNat - (Market.read b.sPre mData).lastOracleSlot.toNat ≤
      (Market.read b.sPre mData).maxStaleness.toNat := by
    rw [← hCurSlotEq, ← hMktClkPre]
    exact hOracFreshClk
  obtain ⟨slotIdx, sFind, hFind, hH⟩ := (bind_ok_iff ..).mp hH
  have hFindSpec := findLegLoop_spec fData (b.sPre.readU64 (mData + Market.marketIdOff)) 0 slotIdx sClk sFind hFind
  have hFindEq : sFind = sClk := hFindSpec.1
  subst sFind
  obtain ⟨hSlotLt, hH⟩ := bind_require_ok hH
  have hi : slotIdx < MAX_LEGS := by simpa using hSlotLt
  obtain ⟨_, sRm, hRm, hH⟩ := (bind_ok_iff ..).mp hH
  have hRmRes : sRm = sClk ∧
      readPubkey sClk (legPtrAt fData slotIdx + Leg.marketOff) =
        readPubkey sClk (AccountView.keyPtr (b.slotPtr 1)) := by
    unfold Leg.require_market at hRm
    obtain ⟨eqM, s1, h1, hRm⟩ := (bind_ok_iff ..).mp hRm
    obtain ⟨hEqIff, hS1⟩ := (pubkeyEq_ok_iff ..).mp h1
    subst s1
    obtain ⟨hReqT, hS2⟩ := (require_ok_iff ..).mp hRm
    exact ⟨hS2, of_decide_eq_true (hEqIff.symm.trans hReqT)⟩
  have hRmEq : sRm = sClk := hRmRes.1
  subst sRm
  have hLegMktPre : (Leg.read b.sPre (legPtrAt fData slotIdx)).market = b.key 1 := by
    have hLegClk0 : Leg.read sClk (legPtrAt fData slotIdx) = Leg.read b.sPre (legPtrAt fData slotIdx) :=
      Leg.read_eq_of_memStackOr (legSpanValid pf.vp hi) hClkMso fun _ _ h => h
    have hK1Eq : readPubkey sClk (AccountView.keyPtr (b.slotPtr 1)) = b.key 1 := by
      have hInfo1 := b.slot_info (P.nd 1)
      have hNW1 : (b.slotPtr 1).toNat + 88 < 2 ^ 64 := by
        have hI := hInfo1.2.1
        change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hI
        omega
      have hOff : ABI.accKeyOffset.toNat = 8 := rfl
      have hK8 : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 := by
        change (b.slotPtr 1 + ABI.accKeyOffset).toNat = (b.slotPtr 1).toNat + 8
        rw [UInt64.toNat_add, hOff, Nat.mod_eq_of_lt (by omega)]
      have hStPre : readPubkey sClk (AccountView.keyPtr (b.slotPtr 1)) =
          readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx => by
          obtain ⟨hxLo, _⟩ := hx
          have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          have hLo1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := hInfo1.1
          exact hClkMso x fun hOr => hOr.elim (fun hSt => by omega) id
      exact hStPre.trans hInfo1.2.2.2.1
    rw [← hLegClk0]
    exact hRmRes.2.trans hK1Eq
  have hM0Act : (Market.read b.sPre mData).status = STATUS_ACTIVE := by
    have hRd1 := read_mkt_pre b (P.nd 1) P.hSz1
    have hKey1 : b.key 1 = P.mkt.key := by
      unfold TxSlotBundle.key TxSlotBundle.accMeta
      simp only [P.hMs]
      rfl
    rw [hRd1, hKey1]
    exact P.hLink.2.2.1
  obtain ⟨side, sSd, hSd, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hSideEq, hSdEq⟩ := (loadU8_ok_iff ..).mp hSd
  subst sSd
  obtain ⟨rawB, sRb, hRb, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hRawBEq, hRbEq⟩ := (loadU64_ok_iff ..).mp hRb
  subst sRb
  obtain ⟨hSideRaw, hH⟩ := bind_require_ok hH
  have hSideNe : side ≠ SIDE_FLAT := by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hSideRaw
    exact hSideRaw.1
  have hRawBPos : 0 < rawB := by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hSideRaw
    exact hSideRaw.2
  obtain ⟨oiSide0, sOi, hOi, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨_, hOiEq⟩ := (loadU64_ok_iff ..).mp hOi
  subst sOi
  obtain ⟨_, hH⟩ := bind_require_ok hH
  obtain ⟨shortfall, sSet, hSet, hH⟩ := (bind_ok_iff ..).mp hH
  have hClkRoom : StackRoom sClk 90500 :=
    ⟨by have := hClkS.1
        rw [hSp0] at this
        omega,
     by have := hClkS.2
        rw [hSp0] at this
        exact this⟩
  have hSum := settle_summary P pf hi hClkMso hRtClk hClkRoom hFindSpec.2 hSideEq hRawBEq hSet
  have hLegClkPre : ∀ k : UInt64, k.toNat < 8 →
      Leg.read sClk (legPtrAt fData k) = Leg.read b.sPre (legPtrAt fData k) := fun k hk =>
    Leg.read_eq_of_memStackOr (legSpanValid pf.vp (UInt64.lt_iff_toNat_lt.mpr hk)) hClkMso fun _ _ h => h
  have hPflClkPre : PortfolioHeader.read sClk fData = PortfolioHeader.read b.sPre fData :=
    PortfolioHeader.read_eq_of_memStackOr (legLayout.hdrSpan_valid pf.vp) hClkMso fun _ _ h => h
  have hSideClk : (Leg.read sClk (legPtrAt fData slotIdx)).side ≠ SIDE_FLAT := by
    rw [hLegClkPre slotIdx (UInt64.lt_iff_toNat_lt.mp hi), hSum.1.2.2.2]
    exact hSideNe
  have hRawClk : 0 < (Leg.read sClk (legPtrAt fData slotIdx)).rawBasis := by
    rw [hLegClkPre slotIdx (UInt64.lt_iff_toNat_lt.mp hi), hSum.1.2.2.1]
    exact hRawBPos
  obtain ⟨hSetOth, hSetMm, hSetBk, hSetOk, hSetEq⟩ :=
    settleAndRefreshLeg_liq_facts pf hi hSideClk hRawClk (hClkRoom.mono (by decide)) hSet
  have hSetOthPre : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
      Leg.read sSet (legPtrAt fData k) = Leg.read b.sPre (legPtrAt fData k) := fun k hk hNe =>
    (hSetOth k hk hNe).trans (hLegClkPre k hk)
  have hSetMmPre : (Leg.read sSet (legPtrAt fData slotIdx)).cachedMm.toNat =
      liqLegMmNat (Market.read b.sPre mData) side rawB := by
    rw [hSetMm, hMktClkPre, hLegClkPre slotIdx (UInt64.lt_iff_toNat_lt.mp hi),
      hSum.1.2.2.2, hSum.1.2.2.1]
  rw [hMktClkPre, hPflClkPre, hLegClkPre slotIdx (UInt64.lt_iff_toNat_lt.mp hi)] at hSetBk hSetOk hSetEq
  exact ⟨curSlot, slotIdx, side, rawB, shortfall, sSet, hH, hi, hSideNe, hRawBPos,
    hSum.1, hSum.2.1, hSum.2.2.1, hSum.2.2.2.1, hSum.2.2.2.2.1, hSum.2.2.2.2.2.1,
    hSum.2.2.2.2.2.2.1, hSum.2.2.2.2.2.2.2.1, hSum.2.2.2.2.2.2.2.2,
    hCurSlotEq, hOracFreshPre, hSetOthPre, hSetMmPre, hSetBk, hSetOk, hSetEq, hLegMktPre, hM0Act⟩

private theorem peel_settle_to_trail {fData mktSlot : Ptr} {slotIdx : UInt64}
    {sPre sSet sPost : SvmState}
    {k : UInt64 → UInt64 → UInt64 → Ptr → SolanaM Unit}
    (hSetRoom : StackRoom sSet 90000) (hRtSet : RtMeta sPre sSet)
    (hH :
      (do
        let freeCap ← PortfolioHeader.get_capital fData
        let legLock ← Leg.get_lockedMm (legPtrAt fData slotIdx)
        let posPnl ← Leg.get_posPnl (legPtrAt fData slotIdx)
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mktSlot
        k freeCap legLock posPnl mktArr) sSet = .ok () sPost) :
    ∃ freeCap legLock posPnl mktArr sArr2,
      k freeCap legLock posPnl mktArr sArr2 = .ok () sPost ∧
      MemStackOr sSet sArr2 (fun _ => False) ∧
      sArr2.stackSp = sSet.stackSp - 8 ∧
      RtMeta sPre sArr2 ∧
      freeCap = (PortfolioHeader.read sSet fData).capital ∧
      legLock = (Leg.read sSet (legPtrAt fData slotIdx)).lockedMm ∧
      posPnl = (Leg.read sSet (legPtrAt fData slotIdx)).posPnl ∧
      sArr2.readU64 mktArr = mktSlot ∧
      mktArr = sSet.stackSp - 8 := by
  obtain ⟨freeCap, s1, h1, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hCapEq, h1Eq⟩ := (loadU64_ok_iff ..).mp h1
  subst s1
  obtain ⟨legLock, s2, h2, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hLockEq, h2Eq⟩ := (loadU64_ok_iff ..).mp h2
  subst s2
  obtain ⟨posPnl, s4, h4, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hPnlEq, h4Eq⟩ := (loadU64_ok_iff ..).mp h4
  subst s4
  obtain ⟨mktArr, sArr, hArr, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hArrP, hArrS⟩ := (stackAlloc_ok_iff ..).mp hArr
  obtain ⟨_, sArr2, hArr2, hH⟩ := (bind_ok_iff ..).mp hH
  have hArr2S := (storeU64_ok_iff ..).mp hArr2
  have hK8 : ((8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 8 := by decide
  have hMktArrPtr : mktArr = sSet.stackSp - 8 := by
    rw [hArrP, hK8]
  have hArrSp : sArr2.stackSp = sSet.stackSp - 8 := by
    have h1 : sArr2.stackSp = mktArr := by
      rw [hArr2S, hArrS]
      rfl
    rw [h1, hMktArrPtr]
  have hArrRt : RtMeta sPre sArr2 :=
    hRtSet.trans (by
      rw [hArr2S, hArrS]
      exact ⟨rfl, rfl, rfl, rfl⟩)
  have hArrMso : MemStackOr sSet sArr2 (fun _ => False) := by
    rw [hArr2S, hArrS, hArrP, hK8, UInt64.add_zero]
    intro x hNot
    have hGe : STACK_MEM_HI.toNat ≤ x.toNat :=
      Nat.le_of_not_lt fun hLt => hNot (.inl hLt)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSetLo := hSetRoom.1
    have hSetTop := hSetRoom.2
    have hSub : (sSet.stackSp - 8).toNat = sSet.stackSp.toNat - 8 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    exact readU8_writeU64_disj (withStackSp sSet (sSet.stackSp - 8)) (sSet.stackSp - 8) x mktSlot
      (by
        have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
        omega)
      (by omega)
  have hArrRd : sArr2.readU64 mktArr = mktSlot := by
    rw [hArr2S, UInt64.add_zero]
    exact readU64_writeU64_same' sArr mktArr mktSlot
  exact ⟨freeCap, legLock, posPnl, mktArr, sArr2, hH, hArrMso, hArrSp, hArrRt,
    hCapEq, hLockEq, hPnlEq, hArrRd, hMktArrPtr⟩

theorem peel_to_mode {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hH : handleLiquidateDsl ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    Nonempty (PreModeOut c ms sg ix pid sPost) := by
  obtain ⟨P, hH⟩ := peel_liq_prefix hB hH
  let b := P.b
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  have pf : PFrame dData mData fData :=
    bundle_pframe b (by decide) (P.nd 0) (P.nd 1) (P.nd 2) P.hSz0 P.hSz1 P.hSz2
  obtain ⟨curSlot, slotIdx, side, rawB, shortfall, sSet, hH, hi, hSideNe, hRawBPos,
    hLegPre0, hSetVb, hSetSol, hSetMkt, hSetRaw, hSetSide, hSetPre, hRtSet, hSetRoom,
    hCurSlotEq, hOracFreshPre, hSetOthPre, hSetMmPre, hSetBk, _, hSetEq, hLegMktPre, hM0Act⟩ :=
    peel_clk_to_settle P pf hH
  obtain ⟨freeCap, legLock, posPnl, mktArr, sArr2, hH, hArrMso, hArrSp, hArrRt,
    hCapSet, hLockSet, hPnlSet, hMktArr0, hMktArrPtr⟩ := peel_settle_to_trail hSetRoom hRtSet hH
  let reqQty := if 10 ≤ ix.size then byteArrayReadU64 ix 2 else 0
  let rawClose :=
    if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB
    else reqQty
  have hRawCloseBounds : 0 < rawClose ∧ rawClose ≤ rawB := by
    dsimp only [rawClose]
    split
    · exact ⟨hRawBPos, UInt64.le_refl _⟩
    · rename_i hF
      have hNe0 : reqQty ≠ 0 := fun h0 => hF (by simp [h0])
      have hLt : reqQty < rawB := by
        have hNotGe : ¬ (reqQty ≥ rawB) := fun hG => hF (by simp [hG])
        exact UInt64.lt_iff_toNat_lt.mpr (by
          have : ¬ (rawB.toNat ≤ reqQty.toNat) := fun hle => hNotGe (UInt64.le_iff_toNat_le.mpr hle)
          omega)
      refine ⟨UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => hNe0 (UInt64.toNat_inj.mp hz)),
        UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt))⟩
  have hRawCloseEq : 10 ≤ ix.size → 0 < byteArrayReadU64 ix 2 → rawClose ≠ rawB →
      rawClose = byteArrayReadU64 ix 2 := by
    intro h10 _ hNe
    have hReq : reqQty = byteArrayReadU64 ix 2 :=
      ite_eq_left_iff.mpr fun h => absurd h10 h
    dsimp only [rawClose] at hNe ⊢
    split
    · rename_i hT
      rw [ite_eq_left_iff.mpr fun h => absurd hT h] at hNe
      exact absurd rfl hNe
    · exact hReq
  have hArrPre : MemStackOr b.sPre sArr2 (b.inDirtyDataSlots [0, 1, 2]) :=
    hSetPre.trans_same (hArrMso.weaken fun _ h => False.elim h)
  obtain ⟨startIdx, trailStart, trailCnt, hStart7, hStartLe, hTcEq, hTsEq, hH⟩ :=
    peel_trail_branch_exact b hArrPre hH
  have hSideSetNe : (Leg.read sSet (legPtrAt fData slotIdx)).side ≠ SIDE_FLAT := by
    change sSet.readU8 (legPtrAt fData slotIdx + Leg.sideOff) ≠ SIDE_FLAT
    rw [hSetSide]
    exact hSideNe
  have hSf0Meta : shortfall = 0 →
      (Market.read sSet (b.dataPtr 1)).status = STATUS_ACTIVE ∧
      (Market.read sSet (b.dataPtr 1)).lastOracleSlot = (Market.read b.sPre (b.dataPtr 1)).lastOracleSlot ∧
      (Market.read sSet (b.dataPtr 1)).maxStaleness = (Market.read b.sPre (b.dataPtr 1)).maxStaleness ∧
      (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 ∧
      (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).market = b.key 1 ∧
      (Leg.read sSet (legPtrAt (b.dataPtr 2) slotIdx)).bankruptMark = 0 := fun hSf0 => by
    obtain ⟨_, hSt, hSlot, hStale, hAct, hMkt, hBk⟩ := hSetEq hSf0
    exact ⟨hSt.trans hM0Act, hSlot, hStale, hAct.symm ▸ hLegPre0.1, hMkt.trans hLegMktPre, hBk⟩
  obtain ⟨freshCtx, availCap, markP, maxFee, sA7, hH, hA7Mso, hA7Room, hRt7,
    hAvailNat, hMarkA7, hMaxFeeA7, hFreshSnap, hPortHealth, hMode0Sf⟩ :=
    peel_fresh_to_fee b (P.nd 1) (P.nd 2) P.hSz1 P.hSz2 pf.vm pf.vp hSetPre hArrMso hArrSp
      hSetRoom hArrRt hCurSlotEq hM0Act hOracFreshPre hStart7 hStartLe
      (by rw [← hTcEq]
          exact hTsEq) hTcEq hMktArr0 hMktArrPtr hi hSideSetNe hSetOthPre hLockSet hPnlSet
      hSetMmPre hSf0Meta hH
  let liqFee := if maxFee < availCap then maxFee else availCap
  have hFeeLeAvail : liqFee.toNat ≤ availCap.toNat := by
    dsimp only [liqFee]
    split
    · rename_i hLt
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt)
    · exact Nat.le_refl _
  have hFeeMin : liqFee.toNat = Nat.min maxFee.toNat availCap.toNat := by
    dsimp only [liqFee]
    split
    · rename_i hLt
      exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt))).symm
    · rename_i hGe
      have hLe : availCap.toNat ≤ maxFee.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hGe)
      exact (Nat.min_eq_right hLe).symm
  have hMktEqSet : Market.read sA7 mData = Market.read sSet mData :=
    Market.read_eq_of_memStackOr pf.vm hA7Mso fun _ _ h => h
  have hMktPreA7Fields :
      (Market.read sA7 mData).oiLong = (Market.read b.sPre mData).oiLong ∧
      (Market.read sA7 mData).oiShort = (Market.read b.sPre mData).oiShort ∧
      (Market.read sA7 mData).rawBasisLong = (Market.read b.sPre mData).rawBasisLong ∧
      (Market.read sA7 mData).rawBasisShort = (Market.read b.sPre mData).rawBasisShort ∧
      (Market.read sA7 mData).markPrice = (Market.read b.sPre mData).markPrice ∧
      (Market.read sA7 mData).liqFeeBps = (Market.read b.sPre mData).liqFeeBps ∧
      (Market.read sA7 mData).mmBps = (Market.read b.sPre mData).mmBps ∧
      (Market.read sA7 mData).minMm = (Market.read b.sPre mData).minMm := by
    rw [hMktEqSet]
    obtain ⟨_, _, _, _, _, _, _, _, hMmB, hFeeB, _, _, _, hMinM, _, _, _⟩ := hSetMkt.1
    exact ⟨hSetMkt.2.2.1, hSetMkt.2.2.2.1, hSetMkt.2.2.2.2.1, hSetMkt.2.2.2.2.2.1,
      hSetMkt.2.2.2.2.2.2.2.2, hFeeB, hMmB, hMinM⟩
  have hMaxFeePre : maxFee.toNat = liqMaxFeeNat (Market.read b.sPre mData) side rawClose := by
    rw [hMaxFeeA7]
    unfold liqMaxFeeNat liqEffQtyCeilNat
    rw [hMktPreA7Fields.1, hMktPreA7Fields.2.1, hMktPreA7Fields.2.2.1, hMktPreA7Fields.2.2.2.1,
      hMktPreA7Fields.2.2.2.2.1, hMktPreA7Fields.2.2.2.2.2.1]
  have hFinish (sR : SvmState)
      (hFeeBlock :
        (do
          let liqFee := if maxFee < availCap then maxFee else availCap
          if liqFee > 0 then
            let feeFree := if liqFee < freeCap then liqFee else freeCap
            let feeLock := liqFee - feeFree
            if feeFree > 0 then PortfolioHeader.set_capital fData (freeCap - feeFree)
            if feeLock > 0 then
              Leg.set_lockedMm (legPtrAt fData slotIdx) (legLock - feeLock)
              let _ ← PortfolioHeader.sub_totalLockedMm fData feeLock
            let _ ← Dex.sub_totalCapital dData liqFee
            let _ ← Dex.sub_vaultBalance dData liqFee
            let dec ← Dex.get_decimals dData
            let bump ← Dex.get_vaultBump dData
            runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) dec bump liqFee
          liqModeTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6)
            b.progIdPtr freshCtx (byteArrayRead ix 1) side (UInt64.ofNat ms.length)
            (b.sPre.readU64 (mData + Market.marketIdOff)) slotIdx shortfall rawClose curSlot) sR = .ok () sPost)
      (hRMso0 : MemStackOr sA7 sR (fun _ => False)) (hRRoom : StackRoom sR 1200) (hRRt : RtMeta b.sPre sR)
      (hRemG :
        let m0 := Market.read b.sPre mData
        let oiSide := if side = SIDE_LONG then m0.oiLong else m0.oiShort
        let rawSide := if side = SIDE_LONG then m0.rawBasisLong else m0.rawBasisShort
        0 < rawB - rawClose →
          0 < liqLegCloseCapNat m0 side (rawB - rawClose) ∧
          0 < liqEffQtyCeilNat m0 side (rawB - rawClose) ∧
          0 < availCap.toNat - liqFee.toNat ∧
          ∃ remEff remMm : UInt64,
            remEff.toNat = liqEffQtyCeilNat m0 side (rawB - rawClose) ∧
            remMm.toNat ≤ (availCap.toNat - liqFee.toNat) + posPnl.toNat ∧
            m0.minMm ≤ remMm ∧
            remMm.toNat = Percolator.Core.Kernels.Specs.marginAdlFloorNat
              remEff.toNat oiSide.toNat rawSide.toNat m0.markPrice.toNat m0.mmBps.toNat m0.minMm.toNat) :
      Nonempty (PreModeOut c ms sg ix pid sPost) := by
    have hRMso : MemStackOr sSet sR (fun _ => False) := hA7Mso.trans_same hRMso0
    have hPreR : MemStackOr b.sPre sR (b.inDirtyDataSlots [0, 1, 2]) :=
      hSetPre.trans_same (hRMso.weaken fun _ h => False.elim h)
    have hVl := legSpanValid pf.vp hi
    have hCapR : (PortfolioHeader.read sR fData).capital = freeCap :=
      (rd64_of_mso (sub_span_valid pf.vp (off := PortfolioHeader.capitalOff) (len := 8) (by decide))
        hRMso fun _ _ h => h).trans hCapSet.symm
    have hLockR : (Leg.read sR (legPtrAt fData slotIdx)).lockedMm = legLock :=
      (rd64_of_mso (sub_span_valid hVl (off := Leg.lockedMmOff) (len := 8) (by decide))
        hRMso fun _ _ h => h).trans hLockSet.symm
    have hPnlR : (Leg.read sR (legPtrAt fData slotIdx)).posPnl = posPnl :=
      (rd64_of_mso (sub_span_valid hVl (off := Leg.posPnlOff) (len := 8) (by decide))
        hRMso fun _ _ h => h).trans hPnlSet.symm
    have hFeeLeFL : liqFee.toNat ≤ freeCap.toNat + legLock.toNat := hAvailNat ▸ hFeeLeAvail
    obtain ⟨sM, hTail, hRoomM, hFrameM, hVbEqM, hVbLeM, hSolM, hMktRM, hRawRM, hSideRM,
      hPostAvailM, hPnlM, hSplM, hOthRM⟩ :=
      step_fee_block P pf hi hPreR hRRt hRRoom hCapR hLockR hFeeLeFL
        (liqFee := liqFee) (freeCap := freeCap) (legLock := legLock)
        (k := fun _ =>
          liqModeTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6)
            b.progIdPtr freshCtx (byteArrayRead ix 1) side (UInt64.ofNat ms.length)
            (b.sPre.readU64 (mData + Market.marketIdOff)) slotIdx shortfall rawClose curSlot) hFeeBlock
    have hDexR : Dex.read sR dData = Dex.read sSet dData :=
      Dex.read_eq_of_memStackOr pf.vd hRMso fun _ _ h => h
    have hMktR : Market.read sR mData = Market.read sSet mData :=
      Market.read_eq_of_memStackOr pf.vm hRMso fun _ _ h => h
    have hRawR : sR.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = rawB :=
      (rd64_of_mso (sub_span_valid hVl (by decide)) hRMso fun _ _ h => h).trans hSetRaw
    have hSideR : sR.readU8 (legPtrAt fData slotIdx + Leg.sideOff) = side :=
      (rd8_of_mso (sub_span_valid hVl (off := Leg.sideOff) (len := 1) (by decide)).1 hRMso fun h => h).trans hSetSide
    have hVbEqPre : (Dex.read sM dData).vaultBalance = (Dex.read b.sPre dData).vaultBalance - liqFee := by
      rw [hVbEqM, hDexR, hSetVb]
    have hVbLePre : liqFee ≤ (Dex.read b.sPre dData).vaultBalance := by
      rw [hDexR, hSetVb] at hVbLeM
      exact hVbLeM
    have hDexM : (Dex.read sM dData).vaultBalance ≤ (Dex.read b.sPre dData).vaultBalance ∧
        (dexSolvent (Dex.read b.sPre dData) →
          dexBucketSum (Dex.read sM dData) ≤ (Dex.read sM dData).vaultBalance.toNat) := by
      rw [hDexR] at hSolM
      refine ⟨?_, fun hSol => hSolM (hSetSol hSol)⟩
      rw [hVbEqPre]
      exact UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_sub_of_le _ _ hVbLePre]
        omega)
    have hMktM :
        let m0 := Market.read b.sPre mData
        let mM := Market.read sM mData
        mktRulesFrozen m0 mM ∧ (mM.status = STATUS_ACTIVE ∨ mM.status = STATUS_WINDDOWN) ∧
        mM.oiLong = m0.oiLong ∧ mM.oiShort = m0.oiShort ∧
        mM.rawBasisLong = m0.rawBasisLong ∧ mM.rawBasisShort = m0.rawBasisShort ∧
        mM.adlLong = m0.adlLong ∧ mM.adlShort = m0.adlShort := by
      have hEqM : Market.read sM mData = Market.read sSet mData := hMktRM.trans hMktR
      dsimp only
      rw [hEqM]
      exact ⟨hSetMkt.1, hSetMkt.2.1, hSetMkt.2.2.1, hSetMkt.2.2.2.1, hSetMkt.2.2.2.2.1,
        hSetMkt.2.2.2.2.2.1, hSetMkt.2.2.2.2.2.2.1, hSetMkt.2.2.2.2.2.2.2.1⟩
    have hFeePost :
        let d0 := Dex.read b.sPre dData
        let dM := Dex.read sM dData
        let m0 := Market.read b.sPre mData
        dM.vaultBalance = d0.vaultBalance - liqFee ∧
        liqFee ≤ d0.vaultBalance ∧
        liqFee.toNat = Nat.min (liqMaxFeeNat m0 side rawClose) availCap.toNat ∧
        (PortfolioHeader.read sM fData).capital.toNat +
          (Leg.read sM (legPtrAt fData slotIdx)).lockedMm.toNat = availCap.toNat - liqFee.toNat ∧
        (Leg.read sM (legPtrAt fData slotIdx)).posPnl = posPnl :=
      ⟨hVbEqPre, hVbLePre, by rw [hFeeMin, hMaxFeePre], by rw [hPostAvailM, ← hAvailNat],
        hPnlM.trans hPnlR⟩
    have hMarkM : (Market.read sM mData).markPrice = (Market.read b.sPre mData).markPrice := by
      rw [hMktRM.trans hMktR]
      exact hSetMkt.2.2.2.2.2.2.2.2
    have hOthLegM : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
        Leg.read sM (legPtrAt fData k) = Leg.read b.sPre (legPtrAt fData k) := fun k hk hNe => by
      have hRSet : Leg.read sR (legPtrAt fData k) = Leg.read sSet (legPtrAt fData k) :=
        Leg.read_eq_of_memStackOr (legSpanValid pf.vp (UInt64.lt_iff_toNat_lt.mpr hk)) hRMso fun _ _ h => h
      exact (hOthRM k hk hNe).trans (hRSet.trans (hSetOthPre k hk hNe))
    have hFreshM : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
        (Leg.read sM (legPtrAt fData k)).active ≠ 0 →
        (Leg.read sM (legPtrAt fData k)).side ≠ SIDE_FLAT →
        (Leg.read sM (legPtrAt fData k)).lastRefreshSlot = curSlot := fun k hk hNe hA hS => by
      have hEqSet : Leg.read sM (legPtrAt fData k) = Leg.read sSet (legPtrAt fData k) :=
        (hOthRM k hk hNe).trans
          (Leg.read_eq_of_memStackOr (legSpanValid pf.vp (UInt64.lt_iff_toNat_lt.mpr hk)) hRMso fun _ _ h => h)
      rw [hEqSet] at hA hS ⊢
      exact hFreshSnap k hk hA hS
    have hHealthOut :
        let m0 := Market.read b.sPre mData
        let p0 := PortfolioHeader.read b.sPre fData
        let l0 := Leg.read b.sPre (legPtrAt fData slotIdx)
        let kSide := if l0.side = SIDE_LONG then m0.kLong else m0.kShort
        let rawLoss := ceilDiv (l0.rawBasis.toNat * (l0.entryK - kSide).toNat)
          (POS_SCALE.toNat * K_SCALE.toNat)
        let sfNat := Nat.min rawLoss (2 ^ 64 - 1) -
          (p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat)
        (byteArrayRead ix 1 = 0 → 0 < shortfall) ∧
        (0 < shortfall →
          kSide < l0.entryK ∧
          0 < sfNat ∧
          (Market.read sM mData).buffer.toNat =
            m0.buffer.toNat - Nat.min sfNat m0.buffer.toNat ∧
          m0.insurance ≤ (Market.read sM mData).insurance ∧
          (m0.insFronted = 0 → (Market.read sM mData).insurance = m0.insurance) ∧
          liqFee = 0 ∧
          (PortfolioHeader.read sM fData).capital = 0 ∧
          (Leg.read sM (legPtrAt fData slotIdx)).lockedMm = 0 ∧
          (Leg.read sM (legPtrAt fData slotIdx)).posPnl = 0 ∧
          rawClose = rawB) ∧
        (shortfall = 0 →
          let p0Data := (c.acctOrEmpty P.pfl.key).data
          let totMm := liqLegMmNat m0 side rawB + liqOtherMmSumNat p0Data slotIdx.toNat
          availCap.toNat + posPnl.toNat +
            liqOtherLockSumNat p0Data slotIdx.toNat + liqOtherCredPnlSumNat c p0Data slotIdx.toNat < totMm ∧
          liqSettledEquityMinNat m0 p0 l0 +
            liqOtherLockSumNat p0Data slotIdx.toNat + liqOtherCredPnlSumNat c p0Data slotIdx.toNat < totMm) := by
      refine ⟨hMode0Sf, fun hSfPos => ?_, fun hSf0 => ?_⟩
      · obtain ⟨hKLt, hBkLt, hBufSet, hInsGeSet, hInsEqSet, hCapS0, hLkS0, hPnlS0⟩ := hSetBk hSfPos
        have hFC0 : freeCap = 0 := hCapSet.trans hCapS0
        have hLL0 : legLock = 0 := hLockSet.trans hLkS0
        have hPP0 : posPnl = 0 := hPnlSet.trans hPnlS0
        have hAv0 : availCap.toNat = 0 := by
          rw [hAvailNat, hFC0, hLL0]
          rfl
        have hFee0 : liqFee.toNat = 0 := by omega
        have hFee0U : liqFee = 0 := UInt64.toNat_inj.mp hFee0
        have hMktEqM : Market.read sM mData = Market.read sSet mData := hMktRM.trans hMktR
        have hCapLkM0 : (PortfolioHeader.read sM fData).capital.toNat +
            (Leg.read sM (legPtrAt fData slotIdx)).lockedMm.toNat = 0 := by
          rw [hPostAvailM, hFC0, hLL0, hFee0]
          rfl
        have hCapM0 : (PortfolioHeader.read sM fData).capital = 0 :=
          UInt64.toNat_inj.mp (by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            omega)
        have hLkM0 : (Leg.read sM (legPtrAt fData slotIdx)).lockedMm = 0 :=
          UInt64.toNat_inj.mp (by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            omega)
        have hPnlM0 : (Leg.read sM (legPtrAt fData slotIdx)).posPnl = 0 :=
          (hPnlM.trans hPnlR).trans hPP0
        have hRcFull : rawClose = rawB := by
          dsimp only [rawClose]
          have hT : (decide (shortfall > 0) || (freeCap == 0 && legLock == 0) ||
              reqQty == 0 || decide (reqQty ≥ rawB)) = true := by
            simp [hSfPos]
          simp [hT]
        refine ⟨hKLt, hBkLt, ?_, ?_,
          fun hF0 => (congrArg Market.insurance hMktEqM).trans (hInsEqSet hF0),
          hFee0U, hCapM0, hLkM0, hPnlM0, hRcFull⟩
        · rw [hMktEqM]
          exact hBufSet
        · rw [hMktEqM]
          exact hInsGeSet
      · have hPflDataEq : (b.acct 2).data = (c.acctOrEmpty P.pfl.key).data := by
          have hKey2 : b.key 2 = P.pfl.key := by
            unfold TxSlotBundle.key TxSlotBundle.accMeta
            simp only [P.hMs]
            rfl
          change (c.acctOrEmpty (b.key 2)).data = (c.acctOrEmpty P.pfl.key).data
          rw [hKey2]
        have hEqLtMm := hPortHealth hSf0
        rw [hPflDataEq] at hEqLtMm
        refine ⟨hEqLtMm, ?_⟩
        have hSumLe := (hSetEq hSf0).1
        rw [← hCapSet, ← hLockSet, ← hPnlSet] at hSumLe
        change liqSettledEquityMinNat (Market.read b.sPre mData) (PortfolioHeader.read b.sPre fData)
          (Leg.read b.sPre (legPtrAt fData slotIdx)) ≤ freeCap.toNat + legLock.toNat + posPnl.toNat at hSumLe
        change availCap.toNat + posPnl.toNat +
          liqOtherLockSumNat (c.acctOrEmpty P.pfl.key).data slotIdx.toNat +
          liqOtherCredPnlSumNat c (c.acctOrEmpty P.pfl.key).data slotIdx.toNat <
          liqLegMmNat (Market.read b.sPre mData) side rawB +
            liqOtherMmSumNat (c.acctOrEmpty P.pfl.key).data slotIdx.toNat at hEqLtMm
        omega
    exact ⟨⟨P, pf, slotIdx, hi, side, hSideNe, rawB, hRawBPos, shortfall, rawClose, curSlot,
      freshCtx, sM, hRoomM, hFrameM, hLegPre0, hDexM, hMktM, hMarkM,
      ⟨hRawRM.trans hRawR, hSideRM.trans hSideR⟩, hRawCloseBounds, liqFee, availCap, posPnl,
      hFeePost, hRemG, hRawCloseEq, hCurSlotEq, hOracFreshPre, hSplM, hOthLegM, hFreshM,
      hHealthOut, hTail⟩⟩
  by_cases hRem : (rawB - rawClose) > 0
  · simp only [rawClose, reqQty] at hRem
    simp only [hRem, ↓reduceIte] at hH
    obtain ⟨sR, remEff, remMm, hFeeBlock, hRMso0, hRRoom, hRRt, hRG⟩ :=
      peel_rem_body hA7Room hRt7 hMarkA7 hH
    refine hFinish sR hFeeBlock hRMso0 hRRoom hRRt fun _ => ?_
    have hPostAvailNat : (availCap - liqFee).toNat = availCap.toNat - liqFee.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hFeeLeAvail)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hRG
    rw [hPostAvailNat] at h3 h5
    unfold liqLegCloseCapNat at h1 ⊢
    unfold liqEffQtyCeilNat at h2 h4 ⊢
    rw [hMktPreA7Fields.1, hMktPreA7Fields.2.1, hMktPreA7Fields.2.2.1, hMktPreA7Fields.2.2.2.1] at h1 h2 h4
    rw [hMktPreA7Fields.2.2.2.2.2.2.2] at h6
    have h7' : remMm.toNat = Percolator.Core.Kernels.Specs.marginAdlFloorNat remEff.toNat
        (if side = SIDE_LONG then (Market.read b.sPre mData).oiLong
          else (Market.read b.sPre mData).oiShort).toNat
        (if side = SIDE_LONG then (Market.read b.sPre mData).rawBasisLong
          else (Market.read b.sPre mData).rawBasisShort).toNat
        (Market.read b.sPre mData).markPrice.toNat
        (Market.read b.sPre mData).mmBps.toNat (Market.read b.sPre mData).minMm.toNat := by
      have hOiEq : (if side = SIDE_LONG then (Market.read sA7 mData).oiLong
            else (Market.read sA7 mData).oiShort) =
          (if side = SIDE_LONG then (Market.read b.sPre mData).oiLong
            else (Market.read b.sPre mData).oiShort) := by
        rw [hMktPreA7Fields.1, hMktPreA7Fields.2.1]
      have hRwEq : (if side = SIDE_LONG then (Market.read sA7 mData).rawBasisLong
            else (Market.read sA7 mData).rawBasisShort) =
          (if side = SIDE_LONG then (Market.read b.sPre mData).rawBasisLong
            else (Market.read b.sPre mData).rawBasisShort) := by
        rw [hMktPreA7Fields.2.2.1, hMktPreA7Fields.2.2.2.1]
      rw [← hOiEq, ← hRwEq, ← hMktPreA7Fields.2.2.2.2.1, ← hMktPreA7Fields.2.2.2.2.2.2.1,
        ← hMktPreA7Fields.2.2.2.2.2.2.2]
      exact h7
    exact ⟨h1, h2, h3, remEff, remMm, h4, h5, h6, h7'⟩
  · simp only [rawClose, reqQty] at hRem
    simp only [hRem, ↓reduceIte] at hH
    exact hFinish sA7 hH (MemStackOr.refl _ _) (hA7Room.mono (by decide)) hRt7 (fun hPos => absurd hPos hRem)


end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
