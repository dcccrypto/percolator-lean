import Percolator.Core.Impl.LiquidateDsl
import LeanSVM.Verify.ExecAuto
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslNVPortFwd

Forward evaluation helpers for Op 12's portfolio-health loops (`sumPortfolioMmLoop`,
`sumPortfolioEqLoop`, `creditedLegPnl`) used by the concrete NV witnesses.
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Kernels

private theorem checkedAdd64_eq_ok {a b : UInt64} (s : SvmState)
    (h : a.toNat + b.toNat < 2 ^ 64) :
    checkedAdd64 a b s = .ok (a + b) s := by
  unfold checkedAdd64
  have hNoWrap : ¬ (a + b < a) := by
    intro hLt
    have hN := UInt64.lt_iff_toNat_lt.mp hLt
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt h] at hN
    omega
  rw [bind_ok (require_succeeds _ _ s (by
    have hGe : a ≤ a + b := UInt64.not_lt.mp hNoWrap
    simp [hGe]))]
  rfl

theorem sumPortfolioMmLoop_inactive_fwd (p : Ptr) (s : SvmState)
    (idx acc : UInt64)
    (hInact : ∀ j : UInt64, idx ≤ j → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0) :
    sumPortfolioMmLoop p idx acc s = .ok acc s := by
  rw [sumPortfolioMmLoop]
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe]
    rfl
  · rw [dite_eq_right hGe]
    have hLt : idx.toNat < 8 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have : ¬ (MAX_LEGS.toNat ≤ idx.toNat) := fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
      omega
    have gA : Leg.get_active (legPtrAt p idx) s = .ok 0 s := by
      change SvmStep.ok (Leg.read s (legPtrAt p idx)).active s = _
      rw [hInact idx (UInt64.le_refl idx) hLt]
    rw [bind_ok gA, ite_eq_right (by decide)]
    exact sumPortfolioMmLoop_inactive_fwd p s (idx + 1) acc (fun j hLe hj =>
      hInact j (UInt64.le_iff_toNat_le.mpr (by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hAdd : (idx + 1).toNat = idx.toNat + 1 := by
          rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        have := UInt64.le_iff_toNat_le.mp hLe
        omega)) hj)
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAdd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem sumPortfolioMmLoop_step_open_fwd {p : Ptr} {s : SvmState} {idx acc mm res : UInt64}
    (hLt : idx.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p idx)).active ≠ 0)
    (hSide : (Leg.read s (legPtrAt p idx)).side ≠ SIDE_FLAT)
    (hMm : (Leg.read s (legPtrAt p idx)).cachedMm = mm)
    (hNoOv : acc.toNat + mm.toNat < 2 ^ 64)
    (hRest : sumPortfolioMmLoop p (idx + 1) (acc + mm) s = .ok res s) :
    sumPortfolioMmLoop p idx acc s = .ok res s := by
  have hNotGe : ¬ (idx ≥ MAX_LEGS) := fun hGe => by
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have := UInt64.le_iff_toNat_le.mp hGe
    omega
  rw [sumPortfolioMmLoop, dite_eq_right hNotGe]
  have gA : Leg.get_active (legPtrAt p idx) s = .ok (Leg.read s (legPtrAt p idx)).active s := rfl
  have gS : Leg.get_side (legPtrAt p idx) s = .ok (Leg.read s (legPtrAt p idx)).side s := rfl
  have gM : Leg.get_cachedMm (legPtrAt p idx) s = .ok mm s := by
    change SvmStep.ok (Leg.read s (legPtrAt p idx)).cachedMm s = _
    rw [hMm]
  rw [bind_ok gA, ite_eq_left (bne_iff_ne.mpr hAct), bind_ok gS,
    ite_eq_left (bne_iff_ne.mpr hSide), bind_ok gM,
    bind_ok (checkedAdd64_eq_ok s hNoOv)]
  exact hRest

theorem sumPortfolioMmLoop_one_fwd {p : Ptr} {s : SvmState} {mm0 : UInt64}
    (hAct0 : (Leg.read s (legPtrAt p 0)).active ≠ 0)
    (hSide0 : (Leg.read s (legPtrAt p 0)).side ≠ SIDE_FLAT)
    (hMm0 : (Leg.read s (legPtrAt p 0)).cachedMm = mm0)
    (hRest : ∀ j : UInt64, (1 : UInt64) ≤ j → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0) :
    sumPortfolioMmLoop p 0 0 s = .ok mm0 s := by
  refine sumPortfolioMmLoop_step_open_fwd (by decide) hAct0 hSide0 hMm0
    (by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have := mm0.toNat_lt
      omega) ?_
  have h0m : (0 : UInt64) + mm0 = mm0 := UInt64.zero_add mm0
  rw [h0m]
  exact sumPortfolioMmLoop_inactive_fwd p s 1 mm0 hRest

theorem sumPortfolioMmLoop_two_fwd {p : Ptr} {s : SvmState} {mm0 mm1 : UInt64}
    (hAct0 : (Leg.read s (legPtrAt p 0)).active ≠ 0)
    (hSide0 : (Leg.read s (legPtrAt p 0)).side ≠ SIDE_FLAT)
    (hMm0 : (Leg.read s (legPtrAt p 0)).cachedMm = mm0)
    (hAct1 : (Leg.read s (legPtrAt p 1)).active ≠ 0)
    (hSide1 : (Leg.read s (legPtrAt p 1)).side ≠ SIDE_FLAT)
    (hMm1 : (Leg.read s (legPtrAt p 1)).cachedMm = mm1)
    (hNoOv : mm0.toNat + mm1.toNat < 2 ^ 64)
    (hRest : ∀ j : UInt64, (2 : UInt64) ≤ j → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0) :
    sumPortfolioMmLoop p 0 0 s = .ok (mm0 + mm1) s := by
  refine sumPortfolioMmLoop_step_open_fwd (by decide) hAct0 hSide0 hMm0
    (by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have := mm0.toNat_lt
      omega) ?_
  have h0m : (0 : UInt64) + mm0 = mm0 := UInt64.zero_add mm0
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  rw [h0m, h01]
  refine sumPortfolioMmLoop_step_open_fwd (by decide) hAct1 hSide1 hMm1 hNoOv ?_
  rw [h11]
  exact sumPortfolioMmLoop_inactive_fwd p s 2 (mm0 + mm1) hRest

theorem creditedLegPnl_active_fresh_fwd {mData posPnl curSlot : UInt64} {s : SvmState}
    (hPos : posPnl ≠ 0)
    (hAct : (Market.read s mData).status = STATUS_ACTIVE)
    (hSlotGe : (Market.read s mData).lastOracleSlot ≤ curSlot)
    (hAgeLe : curSlot - (Market.read s mData).lastOracleSlot ≤ (Market.read s mData).maxStaleness) :
    creditedLegPnl mData posPnl curSlot s = .ok posPnl s := by
  unfold creditedLegPnl
  rw [ite_eq_right (by simp [hPos])]
  have gSt : Market.get_status mData s = .ok STATUS_ACTIVE s := by
    change SvmStep.ok (Market.read s mData).status s = _
    rw [hAct]
  have gLs : Market.get_lastOracleSlot mData s = .ok (Market.read s mData).lastOracleSlot s := rfl
  have gMs : Market.get_maxStaleness mData s = .ok (Market.read s mData).maxStaleness s := rfl
  have hCond : (STATUS_ACTIVE == STATUS_ACTIVE &&
      decide ((if curSlot >= (Market.read s mData).lastOracleSlot then
        curSlot - (Market.read s mData).lastOracleSlot else 0) <=
        (Market.read s mData).maxStaleness)) = true := by
    simp [hSlotGe, hAgeLe]
  rw [bind_ok gSt, bind_ok gLs, bind_ok gMs, ite_eq_left hCond]
  rfl

theorem sumPortfolioEqLoop_inactive_fwd (p fc curSlot : Ptr) (s : SvmState)
    (idx acc : UInt64)
    (hInact : ∀ j : UInt64, idx ≤ j → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0) :
    sumPortfolioEqLoop p fc curSlot idx acc s = .ok acc s := by
  rw [sumPortfolioEqLoop]
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe]
    rfl
  · rw [dite_eq_right hGe]
    have hLt : idx.toNat < 8 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have : ¬ (MAX_LEGS.toNat ≤ idx.toNat) := fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
      omega
    have gA : Leg.get_active (legPtrAt p idx) s = .ok 0 s := by
      change SvmStep.ok (Leg.read s (legPtrAt p idx)).active s = _
      rw [hInact idx (UInt64.le_refl idx) hLt]
    rw [bind_ok gA, ite_eq_right (by decide)]
    exact sumPortfolioEqLoop_inactive_fwd p fc curSlot s (idx + 1) acc (fun j hLe hj =>
      hInact j (UInt64.le_iff_toNat_le.mpr (by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hAdd : (idx + 1).toNat = idx.toNat + 1 := by
          rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        have := UInt64.le_iff_toNat_le.mp hLe
        omega)) hj)
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAdd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem sumPortfolioEqLoop_step_open_zeroPnl_fwd {p fc curSlot : Ptr} {s : SvmState}
    {idx acc lk res : UInt64}
    (hLt : idx.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p idx)).active ≠ 0)
    (hSide : (Leg.read s (legPtrAt p idx)).side ≠ SIDE_FLAT)
    (hBk : (Leg.read s (legPtrAt p idx)).bankruptMark = 0)
    (hLk : (Leg.read s (legPtrAt p idx)).lockedMm = lk)
    (hPnl : (Leg.read s (legPtrAt p idx)).posPnl = 0)
    (hRest : sumPortfolioEqLoop p fc curSlot (idx + 1) (Kernels.satAdd64 acc lk) s = .ok res s) :
    sumPortfolioEqLoop p fc curSlot idx acc s = .ok res s := by
  have hNotGe : ¬ (idx ≥ MAX_LEGS) := fun hGe => by
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have := UInt64.le_iff_toNat_le.mp hGe
    omega
  rw [sumPortfolioEqLoop, dite_eq_right hNotGe]
  have gA : Leg.get_active (legPtrAt p idx) s = .ok (Leg.read s (legPtrAt p idx)).active s := rfl
  have gS : Leg.get_side (legPtrAt p idx) s = .ok (Leg.read s (legPtrAt p idx)).side s := rfl
  have gB : Leg.get_bankruptMark (legPtrAt p idx) s = .ok 0 s := by
    change SvmStep.ok (Leg.read s (legPtrAt p idx)).bankruptMark s = _
    rw [hBk]
  have gL : Leg.get_lockedMm (legPtrAt p idx) s = .ok lk s := by
    change SvmStep.ok (Leg.read s (legPtrAt p idx)).lockedMm s = _
    rw [hLk]
  have gP : Leg.get_posPnl (legPtrAt p idx) s = .ok 0 s := by
    change SvmStep.ok (Leg.read s (legPtrAt p idx)).posPnl s = _
    rw [hPnl]
  rw [bind_ok gA, ite_eq_left (bne_iff_ne.mpr hAct), bind_ok gS,
    ite_eq_left (bne_iff_ne.mpr hSide), bind_ok gB, ite_eq_left (by decide),
    bind_ok gL, bind_ok gP, ite_eq_right (by decide)]
  exact hRest

theorem sumPortfolioEqLoop_step_open_posPnl_fwd {p fc curSlot : Ptr} {s : SvmState}
    {idx acc lk pnl mSlot cred res : UInt64}
    (hLt : idx.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p idx)).active ≠ 0)
    (hSide : (Leg.read s (legPtrAt p idx)).side ≠ SIDE_FLAT)
    (hBk : (Leg.read s (legPtrAt p idx)).bankruptMark = 0)
    (hLk : (Leg.read s (legPtrAt p idx)).lockedMm = lk)
    (hPnl : (Leg.read s (legPtrAt p idx)).posPnl = pnl)
    (hPnlPos : pnl > 0)
    (hRes : resolveLegMkt (legPtrAt p idx) fc s = .ok mSlot s)
    (hCred : creditedLegPnl (AccountView.dataPtr mSlot) pnl curSlot s = .ok cred s)
    (hRest : sumPortfolioEqLoop p fc curSlot (idx + 1)
      (Kernels.satAdd64 (Kernels.satAdd64 acc lk) cred) s = .ok res s) :
    sumPortfolioEqLoop p fc curSlot idx acc s = .ok res s := by
  have hNotGe : ¬ (idx ≥ MAX_LEGS) := fun hGe => by
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have := UInt64.le_iff_toNat_le.mp hGe
    omega
  rw [sumPortfolioEqLoop, dite_eq_right hNotGe]
  have gA : Leg.get_active (legPtrAt p idx) s = .ok (Leg.read s (legPtrAt p idx)).active s := rfl
  have gS : Leg.get_side (legPtrAt p idx) s = .ok (Leg.read s (legPtrAt p idx)).side s := rfl
  have gB : Leg.get_bankruptMark (legPtrAt p idx) s = .ok 0 s := by
    change SvmStep.ok (Leg.read s (legPtrAt p idx)).bankruptMark s = _
    rw [hBk]
  have gL : Leg.get_lockedMm (legPtrAt p idx) s = .ok lk s := by
    change SvmStep.ok (Leg.read s (legPtrAt p idx)).lockedMm s = _
    rw [hLk]
  have gP : Leg.get_posPnl (legPtrAt p idx) s = .ok pnl s := by
    change SvmStep.ok (Leg.read s (legPtrAt p idx)).posPnl s = _
    rw [hPnl]
  rw [bind_ok gA, ite_eq_left (bne_iff_ne.mpr hAct), bind_ok gS,
    ite_eq_left (bne_iff_ne.mpr hSide), bind_ok gB, ite_eq_left (by decide),
    bind_ok gL, bind_ok gP, ite_eq_left hPnlPos, bind_ok hRes, bind_ok hCred]
  exact hRest

theorem sumPortfolioEqLoop_one_zeroPnl_fwd {p fc curSlot : Ptr} {s : SvmState} {acc lk0 : UInt64}
    (hAct0 : (Leg.read s (legPtrAt p 0)).active ≠ 0)
    (hSide0 : (Leg.read s (legPtrAt p 0)).side ≠ SIDE_FLAT)
    (hBk0 : (Leg.read s (legPtrAt p 0)).bankruptMark = 0)
    (hLk0 : (Leg.read s (legPtrAt p 0)).lockedMm = lk0)
    (hPnl0 : (Leg.read s (legPtrAt p 0)).posPnl = 0)
    (hRest : ∀ j : UInt64, (1 : UInt64) ≤ j → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0) :
    sumPortfolioEqLoop p fc curSlot 0 acc s = .ok (Kernels.satAdd64 acc lk0) s := by
  refine sumPortfolioEqLoop_step_open_zeroPnl_fwd (by decide) hAct0 hSide0 hBk0 hLk0 hPnl0 ?_
  exact sumPortfolioEqLoop_inactive_fwd p fc curSlot s 1 (Kernels.satAdd64 acc lk0) hRest

theorem sumPortfolioEqLoop_two_zeroPnl_fwd {p fc curSlot : Ptr} {s : SvmState}
    {acc lk0 lk1 : UInt64}
    (hAct0 : (Leg.read s (legPtrAt p 0)).active ≠ 0)
    (hSide0 : (Leg.read s (legPtrAt p 0)).side ≠ SIDE_FLAT)
    (hBk0 : (Leg.read s (legPtrAt p 0)).bankruptMark = 0)
    (hLk0 : (Leg.read s (legPtrAt p 0)).lockedMm = lk0)
    (hPnl0 : (Leg.read s (legPtrAt p 0)).posPnl = 0)
    (hAct1 : (Leg.read s (legPtrAt p 1)).active ≠ 0)
    (hSide1 : (Leg.read s (legPtrAt p 1)).side ≠ SIDE_FLAT)
    (hBk1 : (Leg.read s (legPtrAt p 1)).bankruptMark = 0)
    (hLk1 : (Leg.read s (legPtrAt p 1)).lockedMm = lk1)
    (hPnl1 : (Leg.read s (legPtrAt p 1)).posPnl = 0)
    (hRest : ∀ j : UInt64, (2 : UInt64) ≤ j → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0) :
    sumPortfolioEqLoop p fc curSlot 0 acc s =
      .ok (Kernels.satAdd64 (Kernels.satAdd64 acc lk0) lk1) s := by
  refine sumPortfolioEqLoop_step_open_zeroPnl_fwd (by decide) hAct0 hSide0 hBk0 hLk0 hPnl0 ?_
  refine sumPortfolioEqLoop_step_open_zeroPnl_fwd (by decide) hAct1 hSide1 hBk1 hLk1 hPnl1 ?_
  exact sumPortfolioEqLoop_inactive_fwd p fc curSlot s 2
    (Kernels.satAdd64 (Kernels.satAdd64 acc lk0) lk1) hRest

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
