import Percolator.Core.Proofs.LiquidateDslBufIns
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslSettleFacts

Settled health/bankruptcy facts (`settleAndRefreshLeg_liq_facts`) and post-debit/free leg
invariants (`debit_free_liq_post`, `liqLegsFreshAt_of_read`) for Op 12 (`IxOp.liquidate`).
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
  (PFrame Ctx legLayout marginAdlFloorNat newMarginNat effNat lockRebal minU
   syncLegMargins_spec realizeWinnerPnl_spec settleFirewallLoss_spec creditSatGain_spec
   mulDiv64Sat_spec mulDiv64CeilSat_spec storeU64_sp storeU8_sp zeroWordsLoop_eq)
open Percolator.Verify.PromiseCoreKernelFootprints
  (wspan_leg Rec realizeWinnerPnl_foot settleFirewallLoss_foot)
open Percolator.Core.Proofs.LiqHelpers

/-! ### 1. `newMarginNat` Agreement with Pure `liqLegMmNat` -/

theorem effNat_eq_liqEffQtyCeilNat (L : Leg) (M : Market)
    (hSide : L.side ≠ SIDE_FLAT) (hRaw : 0 < L.rawBasis) :
    effNat L M = liqEffQtyCeilNat M L.side L.rawBasis := by
  have hNe0 : L.rawBasis ≠ 0 := UInt64.pos_iff_ne_zero.mp hRaw
  have hNotOr : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0) := fun h => h.elim hSide hNe0
  unfold effNat liqEffQtyCeilNat ceilDiv
  simp only [hNotOr, ↓reduceIte]
  by_cases hL : L.side = SIDE_LONG
  · simp only [hL, ↓reduceIte]
    by_cases hR0 : M.rawBasisLong = 0
    · simp [hR0]
    · have hR0N : M.rawBasisLong.toNat ≠ 0 := fun e => hR0 (UInt64.toNat_inj.mp e)
      simp only [hR0, hR0N, ↓reduceIte]
      by_cases hGe : M.oiLong ≥ M.rawBasisLong
      · have hGeN : M.oiLong.toNat ≥ M.rawBasisLong.toNat := UInt64.le_iff_toNat_le.mp hGe
        simp [hGe, hGeN]
      · have hGeN : ¬ (M.oiLong.toNat ≥ M.rawBasisLong.toNat) :=
          fun h => hGe (UInt64.le_iff_toNat_le.mpr h)
        simp only [hGe, hGeN, ↓reduceIte]
        by_cases hP0 : L.rawBasis.toNat * M.oiLong.toNat = 0
        · simp only [hP0, true_or, ↓reduceIte]
          exact Nat.div_eq_of_lt (by omega)
        · simp only [hP0, or_self, ↓reduceIte]
  · simp only [hL, ↓reduceIte]
    by_cases hR0 : M.rawBasisShort = 0
    · simp [hR0]
    · have hR0N : M.rawBasisShort.toNat ≠ 0 := fun e => hR0 (UInt64.toNat_inj.mp e)
      simp only [hR0, hR0N, ↓reduceIte]
      by_cases hGe : M.oiShort ≥ M.rawBasisShort
      · have hGeN : M.oiShort.toNat ≥ M.rawBasisShort.toNat := UInt64.le_iff_toNat_le.mp hGe
        simp [hGe, hGeN]
      · have hGeN : ¬ (M.oiShort.toNat ≥ M.rawBasisShort.toNat) :=
          fun h => hGe (UInt64.le_iff_toNat_le.mpr h)
        simp only [hGe, hGeN, ↓reduceIte]
        by_cases hP0 : L.rawBasis.toNat * M.oiShort.toNat = 0
        · simp only [hP0, true_or, ↓reduceIte]
          exact Nat.div_eq_of_lt (by omega)
        · simp only [hP0, or_self, ↓reduceIte]

theorem newMarginNat_eq_liqLegMmNat (L : Leg) (M : Market)
    (hSide : L.side ≠ SIDE_FLAT) (hRaw : 0 < L.rawBasis) :
    newMarginNat L M M.mmBps = liqLegMmNat M L.side L.rawBasis := by
  have hEff := effNat_eq_liqEffQtyCeilNat L M hSide hRaw
  have hMm := liqLegMmNat_eq_marginAdlFloor M L.side L.rawBasis hSide hRaw
  dsimp only at hMm
  rw [hMm]
  unfold newMarginNat
  rw [hEff]
  have hRawPos : 0 < L.rawBasis.toNat := UInt64.lt_iff_toNat_lt.mp hRaw
  have hAct : L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat := ⟨hSide, hRawPos⟩
  by_cases hL : L.side = SIDE_LONG
  · simp only [hL, hAct, ↓reduceIte]
    have hNe : SIDE_LONG ≠ SIDE_FLAT := by decide
    simp [hNe]
  · simp only [hL, hAct, ↓reduceIte]
    simp [hSide]

/-! ### 2. `settleAndRefreshLeg` Tail, Bankruptcy, Healthy & Other-Leg Facts -/

private theorem realizeWinnerPnl_sp {d m p posPnl ret : UInt64} {s t : SvmState}
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p posPnl s = .ok ret t) :
    StackStep s t 8 :=
  (realizeWinnerPnl_foot hSp.1 h).2

private theorem settleFirewallLoss_sp {d m p lp posPnl loss : UInt64} {ab : Bool}
    {ret : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret t) :
    t.stackSp = s.stackSp :=
  UInt64.toNat_inj.mp (Nat.le_antisymm (settleFirewallLoss_foot h).2.2 (settleFirewallLoss_foot h).2.1)

private theorem settle_tail_facts {d m p : Ptr} (pf : PFrame d m p) {slotIdx curSlot pp sf : UInt64}
    (hi : slotIdx < MAX_LEGS) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L)
    (hSide : L.side ≠ SIDE_FLAT) (hRaw : 0 < L.rawBasis) (hSp : StackRoom s 64)
    (h :
      (do
        let pp' ← realizeWinnerPnl d m p pp
        Leg.set_posPnl (legPtrAt p slotIdx) pp'
        syncLegMargins m p slotIdx curSlot
        return sf) s = .ok sf t) :
    ∃ D' M' H' L',
      Ctx s t d m p (legPtrAt p slotIdx) D' M' H' L' ∧
      M'.oiLong = M.oiLong ∧ M'.oiShort = M.oiShort ∧
      M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
      M'.status = M.status ∧ M'.lastOracleSlot = M.lastOracleSlot ∧ M'.maxStaleness = M.maxStaleness ∧
      L'.active = L.active ∧ L'.market = L.market ∧ L'.bankruptMark = 0 ∧
      H'.capital.toNat + L'.lockedMm.toNat + L'.posPnl.toNat =
        H.capital.toNat + L.lockedMm.toNat + pp.toNat ∧
      L'.cachedMm.toNat = liqLegMmNat M L.side L.rawBasis ∧
      (H.capital = 0 ∧ L.lockedMm = 0 ∧ pp = 0 →
        H'.capital = 0 ∧ L'.lockedMm = 0 ∧ L'.posPnl = 0 ∧
        M'.buffer = M.buffer ∧ M'.insurance = M.insurance) := by
  have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have f := pf.leg hi8
  obtain ⟨pp', s1, hRw, h⟩ := (bind_ok_iff ..).mp h
  have hWin := realizeWinnerPnl_spec f pp pp' s s1 hD hM hH hL (hSp.mono (by omega)) hRw
  have hRwSt := realizeWinnerPnl_sp (hSp.mono (by omega)) hRw
  obtain ⟨_, s2, hSetP, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hSync, hRet⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hT3⟩ := (pure_ok_iff ..).mp hRet
  subst hT3
  have hWinSum : ∃ D1 M1 H1, Ctx s s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L ∧
      H1.capital.toNat + pp'.toNat = H.capital.toNat + pp.toNat ∧
      M1.oiLong = M.oiLong ∧ M1.oiShort = M.oiShort ∧
      M1.rawBasisLong = M.rawBasisLong ∧ M1.rawBasisShort = M.rawBasisShort ∧
      M1.markPrice = M.markPrice ∧ M1.mmBps = M.mmBps ∧ M1.minMm = M.minMm ∧
      M1.status = M.status ∧ M1.lastOracleSlot = M.lastOracleSlot ∧ M1.maxStaleness = M.maxStaleness ∧
      (H.capital = 0 ∧ pp = 0 → H1.capital = 0 ∧ pp' = 0) := by
    rcases hWin with ⟨rfl, c1⟩ | ⟨rfl, _, D1, M1, H1, c1, hCap1, _, _, _, hM1⟩
    · exact ⟨D, M, H, c1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h0 => h0⟩
    · rcases hM1 with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _, _⟩
      · exact ⟨D1, _, H1, c1,
          by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            omega,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨hC, hP⟩ =>
          ⟨UInt64.toNat_inj.mp (by
            rw [hCap1, hC, hP]
            rfl), rfl⟩⟩
      · exact ⟨D1, _, H1, c1,
          by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            omega,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨hC, hP⟩ =>
          ⟨UInt64.toNat_inj.mp (by
            rw [hCap1, hC, hP]
            rfl), rfl⟩⟩
  obtain ⟨D1, M1, H1, c1, hCapPp, hOiL, hOiS, hRawL, hRawS, hMark, hMmBps, hMinMm,
    hSt1, hSlot1, hStale1, hZ1⟩ := hWinSum
  have hWinBufIns : pp = 0 → M1.buffer = M.buffer ∧ M1.insurance = M.insurance := fun hP0 => by
    subst hP0
    have hEq : s1 = s := by
      unfold realizeWinnerPnl at hRw
      simp only [beq_self_eq_true, ↓reduceIte] at hRw
      exact ((pure_ok_iff ..).mp hRw).2
    have hMeq : M1 = M := by
      rw [← c1.rm, hEq, hM]
    rw [hMeq]
    exact ⟨rfl, rfl⟩
  obtain ⟨rP, wP⟩ := Leg.read_after_set_posPnl (legPtrAt p slotIdx) pp' s1 s2 f.vl hSetP
  have c2 : Ctx s s2 d m p (legPtrAt p slotIdx) D1 M1 H1 { L with posPnl := pp' } :=
    c1.wL f (by decide) (by decide) (by rw [rP, c1.rl]) wP
  have hRoom2 : StackRoom s2 40 := by
    have hSp2 : s2.stackSp = s1.stackSp := storeU64_sp hSetP
    exact ⟨by
      rw [hSp2]
      have := hRwSt.1
      have := hSp.1
      omega,
     by
      rw [hSp2]
      exact Nat.le_trans hRwSt.2 hSp.2⟩
  obtain ⟨newMm, newIm, hNm, _, c3, hLock, _, _, _⟩ :=
    syncLegMargins_spec pf hi8 curSlot s2 t c2.rd c2.rm c2.rh c2.rl hRoom2 hSync
  have hMmEq : newMm.toNat = liqLegMmNat M L.side L.rawBasis := by
    rw [hNm, newMarginNat_eq_liqLegMmNat { L with posPnl := pp' } M1 hSide hRaw]
    unfold liqLegMmNat liqEffQtyCeilNat
    rw [hOiL, hOiS, hRawL, hRawS, hMark, hMmBps, hMinMm]
  have hCapLkSum :
      (lockRebal L.lockedMm newMm H1.capital H1.totalLockedMm).2.1.toNat +
      (lockRebal L.lockedMm newMm H1.capital H1.totalLockedMm).1.toNat =
      H1.capital.toNat + L.lockedMm.toNat := by
    have hL1 := hLock.1
    have hL2 := hLock.2
    dsimp only at hL1 hL2
    omega
  refine ⟨D1, M1,
    { H1 with
      totalMm := (if H1.totalMm ≥ L.cachedMm then H1.totalMm - L.cachedMm else 0) + newMm,
      totalIm := (if H1.totalIm ≥ L.cachedIm then H1.totalIm - L.cachedIm else 0) + newIm,
      capital := (lockRebal L.lockedMm newMm H1.capital H1.totalLockedMm).2.1,
      totalLockedMm := (lockRebal L.lockedMm newMm H1.capital H1.totalLockedMm).2.2 },
    { L with
      posPnl := pp', cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot,
      bankruptMark := 0, postOracle := (if (M1.lastOracleSlot == curSlot) = true then 1 else 0),
      lockedMm := (lockRebal L.lockedMm newMm H1.capital H1.totalLockedMm).1 },
    c2.trans c3,
    hOiL, hOiS, hRawL, hRawS, hSt1, hSlot1, hStale1, rfl, rfl, rfl,
    by
      dsimp only
      omega,
    hMmEq, fun ⟨hC0, hL0, hP0⟩ => ?_⟩
  obtain ⟨hH10, hPp0⟩ := hZ1 ⟨hC0, hP0⟩
  obtain ⟨hBuf0, hIns0⟩ := hWinBufIns hP0
  dsimp only
  rw [hH10, hL0, hPp0, hBuf0, hIns0]
  unfold lockRebal minU
  have hNotGt : ¬ ((0 : UInt64) > newMm) := UInt64.not_lt.mpr UInt64.zero_le
  simp only [hNotGt, ↓reduceIte]
  by_cases hGt2 : newMm > 0
  · simp only [hGt2, ↓reduceIte]
    simp
  · simp [hGt2]

theorem settleAndRefreshLeg_liq_facts {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx curSlot sf : UInt64} {ab : Bool} {s t : SvmState}
    (hi : slotIdx < MAX_LEGS)
    (hSide : (Leg.read s (legPtrAt p slotIdx)).side ≠ SIDE_FLAT)
    (hRaw : 0 < (Leg.read s (legPtrAt p slotIdx)).rawBasis)
    (hSp : StackRoom s 128)
    (hSet : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok sf t) :
    let M0 := Market.read s m
    let H0 := PortfolioHeader.read s p
    let L0 := Leg.read s (legPtrAt p slotIdx)
    let kSide := if L0.side = SIDE_LONG then M0.kLong else M0.kShort
    let rawLoss := ceilDiv (L0.rawBasis.toNat * (L0.entryK - kSide).toNat)
      (POS_SCALE.toNat * K_SCALE.toNat)
    let sfNat := Nat.min rawLoss (2 ^ 64 - 1) -
      (H0.capital.toNat + L0.lockedMm.toNat + L0.posPnl.toNat)
    (∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
      Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k)) ∧
    (Leg.read t (legPtrAt p slotIdx)).cachedMm.toNat = liqLegMmNat M0 L0.side L0.rawBasis ∧
    (0 < sf →
      kSide < L0.entryK ∧
      0 < sfNat ∧
      (Market.read t m).buffer.toNat = M0.buffer.toNat - Nat.min sfNat M0.buffer.toNat ∧
      M0.insurance ≤ (Market.read t m).insurance ∧
      (M0.insFronted = 0 → (Market.read t m).insurance = M0.insurance) ∧
      (PortfolioHeader.read t p).capital = 0 ∧
      (Leg.read t (legPtrAt p slotIdx)).lockedMm = 0 ∧
      (Leg.read t (legPtrAt p slotIdx)).posPnl = 0) ∧
    (L0.entryK ≤ kSide →
      sf = 0 ∧
      H0.capital.toNat + L0.lockedMm.toNat + L0.posPnl.toNat ≤
        (PortfolioHeader.read t p).capital.toNat +
        (Leg.read t (legPtrAt p slotIdx)).lockedMm.toNat +
        (Leg.read t (legPtrAt p slotIdx)).posPnl.toNat) ∧
    (sf = 0 →
      liqSettledEquityMinNat M0 H0 L0 ≤
        (PortfolioHeader.read t p).capital.toNat +
        (Leg.read t (legPtrAt p slotIdx)).lockedMm.toNat +
        (Leg.read t (legPtrAt p slotIdx)).posPnl.toNat ∧
      (Market.read t m).status = M0.status ∧
      (Market.read t m).lastOracleSlot = M0.lastOracleSlot ∧
      (Market.read t m).maxStaleness = M0.maxStaleness ∧
      (Leg.read t (legPtrAt p slotIdx)).active = L0.active ∧
      (Leg.read t (legPtrAt p slotIdx)).market = L0.market ∧
      (Leg.read t (legPtrAt p slotIdx)).bankruptMark = 0) := by
  have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have f := pf.leg hi8
  have hTOi :
      (Market.read t m).oiLong = (Market.read s m).oiLong ∧
      (Market.read t m).oiShort = (Market.read s m).oiShort ∧
      (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
      (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort := by
    have hNoOi := (settleAndRefreshLeg_noOiSR hi (by
      have := hSp.1
      omega) hSet).1
    have hMso := hNoOi.mem.to_memStackOr hSp.2
    have hRdOi (off : UInt64) (hLo : 208 ≤ off.toNat) (hHi : off.toNat + 8 ≤ 256) :
        t.readU64 (m + off) = s.readU64 (m + off) := by
      have hMkt : Market.size.toNat = 464 := by decide
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hSpO : SpanValid (m + off) 8 := sub_span_valid pf.vm (by omega)
      refine rd64_of_mso hSpO hMso fun x hx hW => ?_
      have hInM : inSpan m Market.size x := by
        have hM2 := pf.vm.2
        have hAdd : (m + off).toNat = m.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        unfold inSpan at hx ⊢
        omega
      rcases hW with hD | hM | hP
      · have hInD : inSpan d Dex.size x := by
          have hSub := TxCpiFrameAuto.Rec.iff_sub.mp hD
          have h2 := pf.vd.2
          have hDx : Dex.size.toNat = 136 := by decide
          have hxN := x.toNat_lt
          have hdN := d.toNat_lt
          rw [UInt64.toNat_sub] at hSub
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint pf.dm hInM hInD
      · have hWoff := (Percolator.Verify.PromiseCoreKernelFootprints.wspan_off
            (m := m) (c := off) (k := 8) (x := x) (by omega)).mp
          (inSpan_to_wspan hSpO.2 hx)
        simp only [NoOiM] at hM
        exact hM.2 ⟨by omega, by omega⟩
      · simp only [NoLegSRP] at hP
        have hInP : inSpan p PflOff.size x := by
          have hSub := TxCpiFrameAuto.Rec.iff_sub.mp hP.1
          have h2 := pf.vp.2
          have hPf : PflOff.size.toNat = 976 := by decide
          have hxN := x.toNat_lt
          have hpN := p.toNat_lt
          rw [UInt64.toNat_sub] at hSub
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint pf.mp hInP hInM
    exact ⟨hRdOi Market.oiLongOff (by decide) (by decide),
      hRdOi Market.oiShortOff (by decide) (by decide),
      hRdOi Market.rawBasisLongOff (by decide) (by decide),
      hRdOi Market.rawBasisShortOff (by decide) (by decide)⟩
  let D0 := Dex.read s d
  let M0 := Market.read s m
  let H0 := PortfolioHeader.read s p
  let L0 := Leg.read s (legPtrAt p slotIdx)
  have hAct : (L0.side != SIDE_FLAT && decide (L0.rawBasis > 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    exact ⟨hSide, hRaw⟩
  unfold settleAndRefreshLeg at hSet
  obtain ⟨sideR, s1, h1, hSet⟩ := (bind_ok_iff ..).mp hSet
  obtain ⟨hSideEq, hS1⟩ := (loadU8_ok_iff ..).mp h1
  subst s1
  obtain ⟨rawR, s2, h2, hSet⟩ := (bind_ok_iff ..).mp hSet
  obtain ⟨hRawEq, hS2⟩ := (loadU64_ok_iff ..).mp h2
  subst s2
  obtain ⟨pnlR, s3, h3, hSet⟩ := (bind_ok_iff ..).mp hSet
  obtain ⟨hPnlEq, hS3⟩ := (loadU64_ok_iff ..).mp h3
  subst s3
  change sideR = L0.side at hSideEq
  change rawR = L0.rawBasis at hRawEq
  change pnlR = L0.posPnl at hPnlEq
  subst hSideEq hRawEq hPnlEq
  simp only [hAct, ↓reduceIte] at hSet
  obtain ⟨kS, s4, h4, hSet⟩ := (bind_ok_iff ..).mp hSet
  obtain ⟨hKsRaw, hS4⟩ := (loadU64_ok_iff ..).mp h4
  subst s4
  have hKsEq : kS = if L0.side = SIDE_LONG then M0.kLong else M0.kShort := by
    by_cases hL : L0.side = SIDE_LONG
    · simp only [hL, beq_self_eq_true, ↓reduceIte] at hKsRaw ⊢
      exact hKsRaw
    · have hBf : (L0.side == SIDE_LONG) = false := beq_false_of_ne hL
      simp only [hL, hBf, ↓reduceIte, Bool.false_eq_true] at hKsRaw ⊢
      exact hKsRaw
  obtain ⟨entryR, s5, h5, hSet⟩ := (bind_ok_iff ..).mp hSet
  obtain ⟨hEntEq, hS5⟩ := (loadU64_ok_iff ..).mp h5
  subst s5
  change entryR = L0.entryK at hEntEq
  subst hEntEq
  have hFinishWith {sA : SvmState} {D1 : Dex} {M1 : Market} {H1 : PortfolioHeader} {L1 : Leg}
      {pp1 sf1 : UInt64}
      (cA : Ctx s sA d m p (legPtrAt p slotIdx) D1 M1 H1 L1)
      (hL1SR : L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis)
      (hM1K : M1.markPrice = M0.markPrice ∧ M1.mmBps = M0.mmBps ∧ M1.minMm = M0.minMm)
      (hSpA : StackRoom sA 64)
      (hTail :
        (do
          Leg.set_entryK (legPtrAt p slotIdx) kS
          let pp' ← realizeWinnerPnl d m p pp1
          Leg.set_posPnl (legPtrAt p slotIdx) pp'
          syncLegMargins m p slotIdx curSlot
          return sf1) sA = .ok sf t) :
      sf = sf1 ∧
      (∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
        Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k)) ∧
      (Leg.read t (legPtrAt p slotIdx)).cachedMm.toNat = liqLegMmNat M0 L0.side L0.rawBasis ∧
      (PortfolioHeader.read t p).capital.toNat +
        (Leg.read t (legPtrAt p slotIdx)).lockedMm.toNat +
        (Leg.read t (legPtrAt p slotIdx)).posPnl.toNat =
        H1.capital.toNat + L1.lockedMm.toNat + pp1.toNat ∧
      (H1.capital = 0 ∧ L1.lockedMm = 0 ∧ pp1 = 0 →
        (PortfolioHeader.read t p).capital = 0 ∧
        (Leg.read t (legPtrAt p slotIdx)).lockedMm = 0 ∧
        (Leg.read t (legPtrAt p slotIdx)).posPnl = 0 ∧
        (Market.read t m).buffer = M1.buffer ∧
        (Market.read t m).insurance = M1.insurance) ∧
      ((Market.read t m).status = M1.status ∧
       (Market.read t m).lastOracleSlot = M1.lastOracleSlot ∧
       (Market.read t m).maxStaleness = M1.maxStaleness ∧
       (Leg.read t (legPtrAt p slotIdx)).active = L1.active ∧
       (Leg.read t (legPtrAt p slotIdx)).market = L1.market ∧
       (Leg.read t (legPtrAt p slotIdx)).bankruptMark = 0) := by
    obtain ⟨_, sE, hSetE, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨rE, wE⟩ := Leg.read_after_set_entryK (legPtrAt p slotIdx) kS sA sE f.vl hSetE
    have cE : Ctx s sE d m p (legPtrAt p slotIdx) D1 M1 H1 { L1 with entryK := kS } :=
      cA.wL f (by decide) (by decide) (by rw [rE, cA.rl]) wE
    have hSpE : StackRoom sE 64 := by
      have hEq := storeU64_sp hSetE
      exact ⟨by
        rw [hEq]
        exact hSpA.1,
       by
        rw [hEq]
        exact hSpA.2⟩
    have hSfEq : sf = sf1 := by
      obtain ⟨_, _, _, h1⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨_, _, _, h2⟩ := (bind_ok_iff ..).mp h1
      obtain ⟨_, _, _, h3⟩ := (bind_ok_iff ..).mp h2
      exact ((pure_ok_iff ..).mp h3).1
    subst hSfEq
    obtain ⟨D', M', H', L', cT, hOiLT, hOiST, hRawLT, hRawST,
      hStT, hSlotT, hStaleT, hActT, hMktT, hBkT, hSum, hMm, hZ⟩ :=
      settle_tail_facts pf hi cE.rd cE.rm cE.rh cE.rl (hL1SR.1 ▸ hSide) (hL1SR.2 ▸ hRaw) hSpE hTail
    have cAll := cE.trans cT
    have hOiL1 : M1.oiLong = M0.oiLong := hOiLT.symm.trans ((congrArg Market.oiLong cAll.rm).symm.trans hTOi.1)
    have hOiS1 : M1.oiShort = M0.oiShort := hOiST.symm.trans ((congrArg Market.oiShort cAll.rm).symm.trans hTOi.2.1)
    have hRawL1 : M1.rawBasisLong = M0.rawBasisLong :=
      hRawLT.symm.trans ((congrArg Market.rawBasisLong cAll.rm).symm.trans hTOi.2.2.1)
    have hRawS1 : M1.rawBasisShort = M0.rawBasisShort :=
      hRawST.symm.trans ((congrArg Market.rawBasisShort cAll.rm).symm.trans hTOi.2.2.2)
    have hMm0 : L'.cachedMm.toNat = liqLegMmNat M0 L0.side L0.rawBasis := by
      rw [hMm, hL1SR.1, hL1SR.2]
      unfold liqLegMmNat liqEffQtyCeilNat
      rw [hOiL1, hOiS1, hRawL1, hRawS1, hM1K.1, hM1K.2.1, hM1K.2.2]
    exact ⟨rfl, fun k hk hne => Ctx.other_leg pf hi8 hk hne.symm cAll,
      cAll.rl ▸ hMm0,
      by
        rw [cAll.rh, cAll.rl]
        exact hSum,
      fun h0 => by
        rw [cAll.rh, cAll.rl, cAll.rm]
        exact hZ h0,
      by
        rw [cAll.rm, cAll.rl]
        exact ⟨hStT, hSlotT, hStaleT, hActT, hMktT, hBkT⟩⟩
  by_cases hGain : kS > L0.entryK
  · simp only [hGain, ↓reduceIte] at hSet
    obtain ⟨rawG, sG1, hG1, hSet⟩ := (bind_ok_iff ..).mp hSet
    obtain ⟨_, hStG1⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by omega)) hG1
    obtain ⟨ppG, sG2, hG2, hSet⟩ := (bind_ok_iff ..).mp hSet
    have cG1 : Ctx s sG1 d m p (legPtrAt p slotIdx) D0 M0 H0 L0 :=
      (Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)).stackOnly f hStG1.2.1
    obtain ⟨hPpG, hSpG2, _, cG2⟩ := creditSatGain_spec f L0.posPnl rawG ppG sG1 sG2
      cG1.rd cG1.rm cG1.rh cG1.rl hG2
    have hSpA : StackRoom sG2 64 := ⟨by
        rw [hSpG2]
        have := hStG1.1.1
        have := hSp.1
        omega,
      by
        rw [hSpG2]
        exact Nat.le_trans hStG1.1.2 hSp.2⟩
    obtain ⟨hSf0, hOth, hMm, hSum, _, hMeta⟩ := hFinishWith (cG1.trans cG2) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hSpA hSet
    have hPpGe : L0.posPnl.toNat ≤ ppG.toNat := by
      rw [hPpG]
      have hLe : (satAddGain rawG L0.posPnl M0.totalPosPnl).toNat ≤ (0xFFFFFFFFFFFFFFFF - L0.posPnl).toNat := by
        grind [satAddGain]
      have hPnlLt := L0.posPnl.toNat_lt
      have hSub : (0xFFFFFFFFFFFFFFFF - L0.posPnl).toNat = 2 ^ 64 - 1 - L0.posPnl.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          change L0.posPnl.toNat ≤ 2 ^ 64 - 1
          omega))]
        rfl
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨hOth, hMm, fun hPos => absurd (hSf0 ▸ hPos) (by decide),
      fun _ => ⟨hSf0, by
        dsimp only [H0, L0] at hSum hPpGe
        omega⟩,
      fun _ => by
        unfold liqSettledEquityMinNat liqRawLossNat liqKSide
        have hNotLt : ¬ ((if (Leg.read s (legPtrAt p slotIdx)).side = SIDE_LONG then
            (Market.read s m).kLong else (Market.read s m).kShort) <
            (Leg.read s (legPtrAt p slotIdx)).entryK) :=
          UInt64.not_lt.mpr (UInt64.le_of_lt (hKsEq ▸ hGain))
        simp only [hNotLt, ↓reduceIte]
        dsimp only [H0, L0] at hSum hPpGe
        exact ⟨by omega, hMeta⟩⟩
  · simp only [hGain, ↓reduceIte] at hSet
    by_cases hLoss : L0.entryK > kS
    · simp only [hLoss, ↓reduceIte] at hSet
      obtain ⟨loss, sL1, hL1, hSet⟩ := (bind_ok_iff ..).mp hSet
      obtain ⟨hLossNat, hStL1⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hL1
      obtain ⟨⟨pp1, sf1⟩, sL2, hL2, hSet⟩ := (bind_ok_iff ..).mp hSet
      have cL1 : Ctx s sL1 d m p (legPtrAt p slotIdx) D0 M0 H0 L0 :=
        (Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)).stackOnly f hStL1.2.1
      obtain ⟨hPp1Eq, hSf1Eq, _, _, D1, M1, H1, L1, cL2, hH1Eq, hL1Eq, _, _, _, _, _, _, _, hSfZ⟩ :=
        settleFirewallLoss_spec f L0.posPnl loss ab sL1 sL2 (pp1, sf1) cL1.rd cL1.rm cL1.rh cL1.rl hL2
      have hBufIns1 := settleFirewallLoss_buf_ins f hL2
      rw [cL1.rm, cL2.rm] at hBufIns1
      have hSpL2 : sL2.stackSp = sL1.stackSp := settleFirewallLoss_sp hL2
      have hM1K : M1.markPrice = M0.markPrice ∧ M1.mmBps = M0.mmBps ∧ M1.minMm = M0.minMm ∧
          M1.lastOracleSlot = M0.lastOracleSlot ∧ M1.maxStaleness = M0.maxStaleness ∧
          (sf1 = 0 → M1.status = M0.status) := by
        have hRel := Percolator.Core.Kernels.Specs.settleFirewallLoss_mktRel f L0.posPnl loss ab
          sL1 sL2 (pp1, sf1) cL1.rd cL1.rm cL1.rh cL1.rl hL2
        rw [cL2.rm] at hRel
        have hKeys := hRel.keys
        unfold Percolator.Core.Kernels.Specs.settlementKeys Percolator.Verify.TypedChainComposition.mktFrozenFields
          Percolator.Verify.TypedChainComposition.marketRules at hKeys
        exact ⟨congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hKeys,
          congrArg (fun x => x.2.2.2.2.2.2.2.2.1.2.mmBps) hKeys,
          congrArg (fun x => x.2.2.2.2.2.2.2.2.1.2.minMm) hKeys,
          congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.1) hKeys,
          congrArg (fun x => x.2.2.2.2.2.2.2.2.1.2.maxStaleness) hKeys,
          hRel.status⟩
      have hAfterSt : ∃ sA M2, Ctx s sA d m p (legPtrAt p slotIdx) D1 M2 H1 L1 ∧
          M2.markPrice = M0.markPrice ∧ M2.mmBps = M0.mmBps ∧ M2.minMm = M0.minMm ∧
          M2.buffer = M1.buffer ∧ M2.insurance = M1.insurance ∧
          M2.lastOracleSlot = M0.lastOracleSlot ∧ M2.maxStaleness = M0.maxStaleness ∧
          (sf1 = 0 → M2.status = M0.status) ∧
          StackRoom sA 64 ∧
          (do
            Leg.set_entryK (legPtrAt p slotIdx) kS
            let pp' ← realizeWinnerPnl d m p pp1
            Leg.set_posPnl (legPtrAt p slotIdx) pp'
            syncLegMargins m p slotIdx curSlot
            return sf1) sA = .ok sf t := by
        have hSp2Room : StackRoom sL2 64 := ⟨by
            rw [hSpL2]
            have := hStL1.1.1
            have := hSp.1
            omega,
          by
            rw [hSpL2]
            exact Nat.le_trans hStL1.1.2 hSp.2⟩
        by_cases hSfPos : sf1 > 0
        · simp only [hSfPos, ↓reduceIte] at hSet
          obtain ⟨stV, sB1, hB1, hSet⟩ := (bind_ok_iff ..).mp hSet
          obtain ⟨_, hSB1⟩ := (loadU8_ok_iff ..).mp hB1
          subst sB1
          by_cases hStAct : (stV == STATUS_ACTIVE) = true
          · simp only [hStAct, Bool.true_and] at hSet
            obtain ⟨bufV, sB2, hB2, hSet⟩ := (bind_ok_iff ..).mp hSet
            obtain ⟨_, hSB2⟩ := (loadU64_ok_iff ..).mp hB2
            subst sB2
            by_cases hBuf0 : (bufV == 0) = true
            · simp only [hBuf0, ↓reduceIte] at hSet
              obtain ⟨_, sB3, hB3, hSet⟩ := (bind_ok_iff ..).mp hSet
              obtain ⟨rSt, wSt⟩ := Market.read_after_set_status m STATUS_WINDDOWN sL2 sB3 pf.vm hB3
              have cB3 := (cL1.trans cL2).wM f (by decide) (by decide) (by rw [rSt, cL2.rm]) wSt
              have hSp3 : sB3.stackSp = sL2.stackSp := storeU8_sp hB3
              exact ⟨sB3, { M1 with status := STATUS_WINDDOWN }, cB3,
                hM1K.1, hM1K.2.1, hM1K.2.2.1, rfl, rfl, hM1K.2.2.2.1, hM1K.2.2.2.2.1,
                fun h0 => absurd (h0 ▸ hSfPos) (by decide),
                ⟨by
                  rw [hSp3]
                  exact hSp2Room.1,
                 by
                  rw [hSp3]
                  exact hSp2Room.2⟩,
                hSet⟩
            · simp only [hBuf0] at hSet
              exact ⟨sL2, M1, cL1.trans cL2, hM1K.1, hM1K.2.1, hM1K.2.2.1, rfl, rfl,
                hM1K.2.2.2.1, hM1K.2.2.2.2.1, hM1K.2.2.2.2.2, hSp2Room, hSet⟩
          · simp only [hStAct, Bool.false_and] at hSet
            exact ⟨sL2, M1, cL1.trans cL2, hM1K.1, hM1K.2.1, hM1K.2.2.1, rfl, rfl,
              hM1K.2.2.2.1, hM1K.2.2.2.2.1, hM1K.2.2.2.2.2, hSp2Room, hSet⟩
        · simp only [hSfPos, ↓reduceIte] at hSet
          exact ⟨sL2, M1, cL1.trans cL2, hM1K.1, hM1K.2.1, hM1K.2.2.1, rfl, rfl,
            hM1K.2.2.2.1, hM1K.2.2.2.2.1, hM1K.2.2.2.2.2, hSp2Room, hSet⟩
      obtain ⟨sA, M2, cA, hM21, hM22, hM23, hM2Buf, hM2Ins, hM2Slot, hM2Stale, hM2St, hSpA, hTail⟩ := hAfterSt
      obtain ⟨hSfEq, hOth, hMm, hSum, hZ, hMeta⟩ := hFinishWith cA
        ⟨by rw [hL1Eq], by rw [hL1Eq]⟩ ⟨hM21, hM22, hM23⟩ hSpA hTail
      have hDenEq : (POS_SCALE * K_SCALE).toNat = POS_SCALE.toNat * K_SCALE.toNat := by decide
      have hLossMinEq : loss.toNat =
          Nat.min (ceilDiv (L0.rawBasis.toNat * (L0.entryK - kS).toNat)
            (POS_SCALE.toNat * K_SCALE.toNat)) (2 ^ 64 - 1) := by
        rw [hLossNat, hDenEq, ← ceilDiv_eq_div_pos (by decide : 0 < POS_SCALE.toNat * K_SCALE.toNat)]
        exact Nat.min_comm _ _
      refine ⟨hOth, hMm, fun hPos => ?_,
        fun hLe => absurd hLoss (UInt64.not_lt.mpr (hKsEq ▸ hLe)),
        fun hSf0 => ?_⟩
      · dsimp only at hPp1Eq hSf1Eq hSfZ
        have hSf1Pos : (0 : UInt64) < sf1 := hSfEq ▸ hPos
        have hSf1Ne : sf1 ≠ 0 := UInt64.pos_iff_ne_zero.mp hSf1Pos
        obtain ⟨hH1Z, hL1Z⟩ := hSfZ hSf1Ne
        have hLossGt : H0.capital.toNat + L0.lockedMm.toNat + L0.posPnl.toNat < loss.toNat := by
          have hPos1 : 0 < sf1.toNat := UInt64.lt_iff_toNat_lt.mp hSf1Pos
          rw [hSf1Eq] at hPos1
          unfold minU at hPos1
          grind
        have hSf1NatEq : sf1.toNat = loss.toNat - (H0.capital.toNat + L0.lockedMm.toNat + L0.posPnl.toNat) := by
          rw [hSf1Eq]
          unfold minU
          grind
        have hPp1Z : pp1 = 0 := by
          rw [hPp1Eq]
          unfold minU
          have hNotLt : ¬ (loss < L0.posPnl) := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by omega))
          simp [hNotLt]
        obtain ⟨hCapT, hLkT, hPnlT, hBufT, hInsT⟩ := hZ ⟨hH1Z, hL1Z, hPp1Z⟩
        have hBufPostNat : (Market.read t m).buffer.toNat =
            M0.buffer.toNat - Nat.min (Nat.min (ceilDiv (L0.rawBasis.toNat * (L0.entryK - kS).toNat)
              (POS_SCALE.toNat * K_SCALE.toNat)) (2 ^ 64 - 1) -
              (H0.capital.toNat + L0.lockedMm.toNat + L0.posPnl.toNat)) M0.buffer.toNat := by
          rw [hBufT, hM2Buf, hBufIns1.1]
          have hLe : minU sf1 M0.buffer ≤ M0.buffer := by
            unfold minU
            split
            · exact UInt64.le_of_lt ‹_›
            · exact UInt64.le_refl _
          rw [UInt64.toNat_sub_of_le _ _ hLe]
          have hMinEq : (minU sf1 M0.buffer).toNat = Nat.min sf1.toNat M0.buffer.toNat := by
            unfold minU
            split
            · rename_i hLt
              exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt))).symm
            · rename_i hNLt
              exact (Nat.min_eq_right (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hNLt))).symm
          rw [hMinEq, hSf1NatEq, hLossMinEq]
        have hSfNatPos : 0 < Nat.min (ceilDiv (L0.rawBasis.toNat * (L0.entryK - kS).toNat)
            (POS_SCALE.toNat * K_SCALE.toNat)) (2 ^ 64 - 1) -
            (H0.capital.toNat + L0.lockedMm.toNat + L0.posPnl.toNat) := by
          rw [← hLossMinEq]
          omega
        exact ⟨hKsEq ▸ hLoss, hKsEq ▸ hSfNatPos,
          hKsEq ▸ hBufPostNat, hInsT.symm ▸ hM2Ins.symm ▸ hBufIns1.2.1,
          fun hF0 => (hInsT.trans hM2Ins).trans (hBufIns1.2.2 hF0), hCapT, hLkT, hPnlT⟩
      · dsimp only at hPp1Eq hSf1Eq
        have hSf1Zero : sf1 = 0 := hSfEq ▸ hSf0
        have hSumLoss : H1.capital.toNat + L1.lockedMm.toNat + pp1.toNat =
            H0.capital.toNat + L0.lockedMm.toNat + L0.posPnl.toNat - loss.toNat := by
          have hH1Cap := congrArg PortfolioHeader.capital hH1Eq
          have hL1Lk := congrArg Leg.lockedMm hL1Eq
          dsimp only at hH1Cap hL1Lk
          have hSf1ZNat : sf1.toNat = 0 := by
            rw [hSf1Zero]
            rfl
          rw [hSf1Eq] at hSf1ZNat
          rw [hH1Cap, hL1Lk, hPp1Eq]
          unfold minU at hSf1ZNat ⊢
          grind
        unfold liqSettledEquityMinNat liqRawLossNat liqKSide
        have hLtK : (if (Leg.read s (legPtrAt p slotIdx)).side = SIDE_LONG then
            (Market.read s m).kLong else (Market.read s m).kShort) <
            (Leg.read s (legPtrAt p slotIdx)).entryK := hKsEq ▸ hLoss
        simp only [hLtK, ↓reduceIte]
        rw [hSum, hSumLoss, ← hKsEq, hLossMinEq]
        refine ⟨Nat.le_refl _, hMeta.1.trans (hM2St hSf1Zero), hMeta.2.1.trans hM2Slot,
          hMeta.2.2.1.trans hM2Stale, ?_, ?_, hMeta.2.2.2.2.2⟩
        · rw [hMeta.2.2.2.1, hL1Eq]
        · rw [hMeta.2.2.2.2.1, hL1Eq]
    · simp only [hLoss, ↓reduceIte] at hSet
      have c0 : Ctx s s d m p (legPtrAt p slotIdx) D0 M0 H0 L0 := Ctx.init
      obtain ⟨hSf0, hOth, hMm, hSum, _, hMeta⟩ := hFinishWith c0 ⟨rfl, rfl⟩
        ⟨rfl, rfl, rfl⟩ (hSp.mono (by omega)) hSet
      exact ⟨hOth, hMm, fun hPos => absurd (hSf0 ▸ hPos) (by decide),
        fun _ => ⟨hSf0, Nat.le_of_eq hSum.symm⟩,
        fun _ => by
          unfold liqSettledEquityMinNat liqRawLossNat liqKSide
          have hNotLt : ¬ ((if (Leg.read s (legPtrAt p slotIdx)).side = SIDE_LONG then
              (Market.read s m).kLong else (Market.read s m).kShort) <
              (Leg.read s (legPtrAt p slotIdx)).entryK) :=
            hKsEq ▸ hLoss
          simp only [hNotLt, ↓reduceIte]
          exact ⟨Nat.le_of_eq hSum.symm, hMeta⟩⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
