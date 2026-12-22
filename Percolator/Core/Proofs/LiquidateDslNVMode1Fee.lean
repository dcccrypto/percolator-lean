import Percolator.Core.Proofs.LiquidateDslNVMode0
import Percolator.Core.Proofs.LiquidateDslNVMode1FeeAux
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.SplExitAuto

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.SplExitAuto
open LeanSVM.Verify.ConstructiveAuto (tokenTransferCheckedSigned_succeeds_general)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_iff_spanValid)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx Wall legLayout legLayout_ptr inFieldSpans_inSpan)
open Percolator.Verify.PromiseCoreKernelFootprints (Rec)
open Percolator.Verify.PromiseCoreKernelFwd
  (leg_in_pfl wall_sub)
open Percolator.Verify.TypedChainComposition (concreteTypedWorld)
open Percolator.Core.Proofs.LiqHelpers

/-! ### Mode 1 Positive-Fee Stage (`PlainEq` + SPL Fee CPI Forward Execution) -/

/-- State `t` differs from `s` only in `mem` and `stackSp`. -/
def PlainEq (s t : SvmState) : Prop :=
  t = { s with mem := t.mem, stackSp := t.stackSp }

theorem PlainEq.refl (s : SvmState) : PlainEq s s := by
  cases s
  rfl

theorem PlainEq.trans {s u t : SvmState} (h1 : PlainEq s u) (h2 : PlainEq u t) : PlainEq s t := by
  unfold PlainEq at h1 h2 ⊢
  rw [h2, h1]

theorem PlainEq.writeU8 {s u : SvmState} (h : PlainEq s u) (p : Ptr) (v : UInt8) :
    PlainEq s (u.writeU8 p v) := by
  change u.writeU8 p v = { s with mem := (u.writeU8 p v).mem, stackSp := (u.writeU8 p v).stackSp }
  unfold SvmState.writeU8
  rw [h]

theorem PlainEq.writeU64 {s u : SvmState} (h : PlainEq s u) (p : Ptr) (v : UInt64) :
    PlainEq s (u.writeU64 p v) := by
  change u.writeU64 p v = { s with mem := (u.writeU64 p v).mem, stackSp := (u.writeU64 p v).stackSp }
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  rw [h]

theorem PlainEq.withStackSp {s u : SvmState} (h : PlainEq s u) (sp : UInt64) :
    PlainEq s { u with stackSp := sp } := by
  change ({ u with stackSp := sp } : SvmState) =
    { s with mem := ({ u with stackSp := sp } : SvmState).mem, stackSp := sp }
  rw [h]

private theorem subU64At_fwd {p off v val err : UInt64} {s : SvmState}
    (hRd : s.readU64 (p + off) = val) (hLe : v ≤ val) :
    subU64At p off v err s = .ok (val - v) (s.writeU64 (p + off) (val - v)) :=
  (subU64At_ok_iff p off v err (val - v) s (s.writeU64 (p + off) (val - v))).mpr
    ⟨hRd.symm ▸ UInt64.le_iff_toNat_le.mp hLe, hRd ▸ rfl, by
      rw [UInt64.toNat_sub_of_le _ _ hLe, hRd], hRd ▸ rfl⟩

private theorem plainEq_of_subU64At {p off v err r : UInt64} {s t : SvmState}
    (h : subU64At p off v err s = .ok r t) : PlainEq s t := by
  have hEq := ((subU64At_ok_iff ..).mp h).2.2.2
  rw [hEq]
  exact PlainEq.writeU64 (PlainEq.refl s) _ _

private theorem plainEq_of_addU64At {p off v r : UInt64} {s t : SvmState}
    (h : addU64At p off v s = .ok r t) : PlainEq s t := by
  have hEq := ((addU64At_ok_iff ..).mp h).2.2.2
  rw [hEq]
  exact PlainEq.writeU64 (PlainEq.refl s) _ _

theorem plainEq_of_getClockSlot {s t : SvmState} {slot : UInt64}
    (h : Kernels.getClockSlot s = .ok slot t) : PlainEq s t := by
  unfold Kernels.getClockSlot at h
  obtain ⟨buf, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h4⟩ := (bind_ok_iff ..).mp h
  have hS1 : PlainEq s s1 := by
    unfold stackAlloc rawStackAlloc at h1
    cases h1
    exact PlainEq.withStackSp (PlainEq.refl s) _
  have hS2 : PlainEq s1 s2 := by
    unfold sysGetClock at h2
    split at h2
    · cases h2
      exact PlainEq.refl s1
    · split at h2
      · cases h2
      · cases h2
        change { s1 with mem := _ } = { s1 with mem := _, stackSp := s1.stackSp }
        rfl
  obtain ⟨_, hS3⟩ := (require_ok_iff ..).mp h3
  subst hS3
  obtain ⟨_, hS4⟩ := (loadU64_ok_iff ..).mp h4
  subst hS4
  exact hS1.trans hS2

private theorem plainEq_of_mulDiv64 {a b c r : UInt64} {s t : SvmState}
    (h : Math.mulDiv64 a b c s = .ok r t) : t = s :=
  ((Math.mulDiv64_ok_iff a b c r s t).mp h).2.2

private theorem plainEq_of_mulDiv64Ceil {a b c r : UInt64} {s t : SvmState}
    (h : Math.mulDiv64Ceil a b c s = .ok r t) : t = s := by
  unfold Math.mulDiv64Ceil at h
  obtain ⟨_, h⟩ := bind_require_ok h
  by_cases h0 : (a == 0 || b == 0) = true
  · simp only [h0, ↓reduceIte] at h
    exact ((pure_ok_iff ..).mp h).2
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨q, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    have hS1 := plainEq_of_mulDiv64 h1
    subst s1
    split at h
    · split at h
      · exact ((pure_ok_iff ..).mp h).2
      · exact ((checkedAdd64_ok_iff ..).mp h).2.2.2
    · split at h
      · exact ((pure_ok_iff ..).mp h).2
      · exact ((checkedAdd64_ok_iff ..).mp h).2.2.2

private theorem plainEq_of_effQtyCeil {rawB oi raw r : UInt64} {s t : SvmState}
    (h : effQtyCeil rawB oi raw s = .ok r t) : t = s := by
  unfold effQtyCeil at h
  split at h
  · exact ((pure_ok_iff ..).mp h).2
  · split at h
    · exact ((pure_ok_iff ..).mp h).2
    · exact plainEq_of_mulDiv64Ceil h

private theorem plainEq_of_activeEffQty {act : Bool} {rawB oi raw r : UInt64} {s t : SvmState}
    (h : activeEffQty act rawB oi raw s = .ok r t) : t = s := by
  unfold activeEffQty at h
  cases act
  · exact ((pure_ok_iff ..).mp h).2
  · exact plainEq_of_effQtyCeil h

private theorem plainEq_of_computeMarginWithAdlFloor {eff oi raw mark bps floor r : UInt64}
    {s t : SvmState} (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t) :
    t = s := by
  unfold computeMarginWithAdlFloor at h
  split at h
  · exact ((pure_ok_iff ..).mp h).2
  · obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    have hS1 : s1 = s := by
      unfold computeMarginReq at h1
      split at h1
      · exact ((pure_ok_iff ..).mp h1).2
      · obtain ⟨_, s0, h0', h1⟩ := (bind_ok_iff ..).mp h1
        have hS0 := plainEq_of_mulDiv64Ceil h0'
        subst s0
        exact plainEq_of_mulDiv64Ceil h1
    subst s1
    obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
    have hS2 : s2 = s := ((checkedAdd64_ok_iff ..).mp h2).2.2.2
    subst s2
    exact ((pure_ok_iff ..).mp h).2

private theorem plainEq_of_syncLegMargins {m p i cur : UInt64} {s t : SvmState}
    (h : syncLegMargins m p i cur s = .ok () t) : PlainEq s t := by
  unfold syncLegMargins at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨side, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨rawB, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hS1 := plainEq_of_activeEffQty h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨minMm, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨newMm0, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hS1 := plainEq_of_computeMarginWithAdlFloor h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hS1 := plainEq_of_computeMarginWithAdlFloor h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hE : s1 = s := by
    cases h1
    rfl
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hS1 : s1 = s := ((checkedAdd64_ok_iff ..).mp h1).2.2.2
  subst s1
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have hS1 : s1 = s := ((checkedAdd64_ok_iff ..).mp h1).2.2.2
  subst s1
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  have hP2 : PlainEq s s2 := by
    cases h2
    exact PlainEq.writeU64 (PlainEq.refl s) _ _
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  have hP3 : PlainEq s s3 := by
    cases h3
    exact hP2.writeU64 _ _
  obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  have hP4 : PlainEq s s4 := by
    cases h4
    exact hP3.writeU64 _ _
  obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  have hP5 : PlainEq s s5 := by
    cases h5
    exact hP4.writeU64 _ _
  obtain ⟨_, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  have hP6 : PlainEq s s6 := by
    cases h6
    exact hP5.writeU64 _ _
  obtain ⟨_, s7, h7, h⟩ := (bind_ok_iff ..).mp h
  have hP7 : PlainEq s s7 := by
    cases h7
    exact hP6.writeU8 _ _
  obtain ⟨_, s8, h8, h⟩ := (bind_ok_iff ..).mp h
  have hE8 : s8 = s7 := by
    cases h8
    rfl
  subst s8
  obtain ⟨_, s9, h9, h⟩ := (bind_ok_iff ..).mp h
  have hP9 : PlainEq s s9 := by
    cases h9
    exact hP7.writeU8 _ _
  obtain ⟨oldLock, s10, h10, h⟩ := (bind_ok_iff ..).mp h
  have hE10 : s10 = s9 := by
    cases h10
    rfl
  subst s10
  let newMm : UInt64 := if (side != SIDE_FLAT && decide (rawB > 0) && decide (newMm0 < minMm)) = true
    then minMm else newMm0
  by_cases hGt : oldLock > newMm
  · simp only [newMm] at hGt
    simp only [hGt, ↓reduceIte] at h
    obtain ⟨_, s11, h11, h⟩ := (bind_ok_iff ..).mp h
    have hP11 : PlainEq s s11 := by
      cases h11
      exact hP9.writeU64 _ _
    obtain ⟨_, s12, h12, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s13, h13, h⟩ := (bind_ok_iff ..).mp h
    have hS13 : t = s13 := ((pure_ok_iff ..).mp h).2
    subst t
    exact (hP11.trans (plainEq_of_subU64At h12)).trans (plainEq_of_addU64At h13)
  · simp only [newMm] at hGt
    simp only [hGt, ↓reduceIte] at h
    by_cases hLt : newMm > oldLock
    · simp only [newMm] at hLt
      simp only [hLt, ↓reduceIte] at h
      obtain ⟨freeCap, s11, h11, h⟩ := (bind_ok_iff ..).mp h
      have hE11 : s11 = s9 := by
        cases h11
        rfl
      subst s11
      let topUp : UInt64 := if newMm - oldLock < freeCap then newMm - oldLock else freeCap
      by_cases hTop : topUp > 0
      · simp only [topUp, newMm] at hTop
        simp only [hTop, ↓reduceIte] at h
        obtain ⟨_, s12, h12, h⟩ := (bind_ok_iff ..).mp h
        have hP12 : PlainEq s s12 := by
          cases h12
          exact hP9.writeU64 _ _
        obtain ⟨_, s13, h13, h⟩ := (bind_ok_iff ..).mp h
        have hP13 : PlainEq s s13 := hP12.trans (plainEq_of_addU64At h13)
        cases h
        exact hP13.writeU64 _ _
      · simp only [topUp, newMm] at hTop
        simp only [hTop, ↓reduceIte] at h
        rw [((pure_ok_iff ..).mp h).2]
        exact hP9
    · simp only [newMm] at hLt
      simp only [hLt, ↓reduceIte] at h
      rw [((pure_ok_iff ..).mp h).2]
      exact hP9

theorem plainEq_of_settleAndRefreshLeg_noPnl {d m p i cur : UInt64} {s t : SvmState}
    (hSide : (Leg.read s (legPtrAt p i)).side = SIDE_LONG)
    (hRaw : (Leg.read s (legPtrAt p i)).rawBasis = 2_000_000)
    (hPnl : (Leg.read s (legPtrAt p i)).posPnl = 0)
    (hEk : (Leg.read s (legPtrAt p i)).entryK = (Market.read s m).kLong)
    (h : settleAndRefreshLeg d m p i cur false s = .ok 0 t) : PlainEq s t := by
  unfold settleAndRefreshLeg at h
  obtain ⟨side, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have h1' : side = s.readU8 (legPtrAt p i + Leg.sideOff) ∧ s1 = s := by
    cases h1
    exact ⟨rfl, rfl⟩
  obtain ⟨hS1, hEq1⟩ := h1'
  subst s1
  obtain ⟨rawB, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  have h2' : rawB = s.readU64 (legPtrAt p i + Leg.rawBasisOff) ∧ s2 = s := by
    cases h2
    exact ⟨rfl, rfl⟩
  obtain ⟨hR1, hEq2⟩ := h2'
  subst s2
  obtain ⟨pnl, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  have h3' : pnl = s.readU64 (legPtrAt p i + Leg.posPnlOff) ∧ s3 = s := by
    cases h3
    exact ⟨rfl, rfl⟩
  obtain ⟨hP1, hEq3⟩ := h3'
  subst s3
  have hS : side = SIDE_LONG := hS1.trans hSide
  have hR : rawB = 2_000_000 := hR1.trans hRaw
  have hP : pnl = 0 := hP1.trans hPnl
  subst hS
  subst hR
  subst hP
  simp only [show ((SIDE_LONG != SIDE_FLAT) && decide ((2_000_000 : UInt64) > 0)) = true by decide,
    show (SIDE_LONG == SIDE_LONG) = true by decide, ↓reduceIte] at h
  obtain ⟨kSide, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  have h4' : kSide = s.readU64 (m + Market.kLongOff) ∧ s4 = s := by
    cases h4
    exact ⟨rfl, rfl⟩
  obtain ⟨hK1, hEq4⟩ := h4'
  subst s4
  obtain ⟨ek, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  have h5' : ek = s.readU64 (legPtrAt p i + Leg.entryKOff) ∧ s5 = s := by
    cases h5
    exact ⟨rfl, rfl⟩
  obtain ⟨hEk1, hEq5⟩ := h5'
  subst s5
  have hEqK : ek = kSide := (hEk1.trans hEk).trans hK1.symm
  subst hEqK
  have hNotGt : ¬ (ek > ek) := by
    intro hGt
    have := UInt64.lt_iff_toNat_lt.mp hGt
    omega
  simp only [hNotGt, ↓reduceIte] at h
  obtain ⟨_, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  have hP6 : PlainEq s s6 := by
    cases h6
    exact PlainEq.writeU64 (PlainEq.refl s) _ _
  obtain ⟨_, s7, h7, h⟩ := (bind_ok_iff ..).mp h
  have hS7 : s7 = s6 := by
    unfold realizeWinnerPnl at h7
    simp only [beq_self_eq_true, ↓reduceIte] at h7
    exact ((pure_ok_iff ..).mp h7).2
  subst s7
  obtain ⟨_, s8, h8, h⟩ := (bind_ok_iff ..).mp h
  have hP8 : PlainEq s s8 := by
    cases h8
    exact hP6.writeU64 _ _
  obtain ⟨_, s9, h9, h⟩ := (bind_ok_iff ..).mp h
  have hP9 : PlainEq s8 s9 := plainEq_of_syncLegMargins h9
  have hS9 : t = s9 := ((pure_ok_iff ..).mp h).2
  subst t
  exact hP8.trans hP9

private theorem liq1DFee_dec (q : UInt64) : (liq1DFee q).decimals = 6 := by
  have h : (liq1DFee q).decimals = liq1D0.decimals := by
    unfold liq1DFee
    generalize liq1D0 = D
    rfl
  exact h.trans liq1_dex_fee_props.2.2.1

private theorem liq1DFee_bump (q : UInt64) : (liq1DFee q).vaultBump = 255 := by
  have h : (liq1DFee q).vaultBump = liq1D0.vaultBump := by
    unfold liq1DFee
    generalize liq1D0 = D
    rfl
  exact h.trans liq1_dex_fee_props.2.2.2

private theorem dex_get_decimals_of_read {d : Ptr} {s : SvmState} {D : Dex} {v : UInt8}
    (hR : Dex.read s d = D) (hV : D.decimals = v) : Dex.get_decimals d s = .ok v s := by
  have h1 : s.readU8 (d + Dex.decimalsOff) = v := (congrArg Dex.decimals hR).trans hV
  exact (loadU8_ok_iff ..).mpr ⟨h1.symm, rfl⟩

private theorem dex_get_vaultBump_of_read {d : Ptr} {s : SvmState} {D : Dex} {v : UInt8}
    (hR : Dex.read s d = D) (hV : D.vaultBump = v) : Dex.get_vaultBump d s = .ok v s := by
  have h1 : s.readU8 (d + Dex.vaultBumpOff) = v := (congrArg Dex.vaultBump hR).trans hV
  exact (loadU8_ok_iff ..).mpr ⟨h1.symm, rfl⟩

private theorem tbw_in_slot {p x : Ptr} {sz : Nat}
    (hNW : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hSz : sz = 165) (hIn : inSpan (AccountView.dataPtr p + 64) 8 x) :
    inSlotFull p sz x := by
  have hD := dataPtr_toNat_of_lt (a := p) (by omega)
  have h64n : (64 : UInt64).toNat = 64 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 88 + 64 := by
    rw [u64_add_toNat_noWrap (by omega), hD, h64n]
  unfold inSpan at hIn
  unfold inSlotFull inSpanNat
  omega

theorem liq1_stage_fee (reqQty q : UInt64)
    (hCase : (reqQty = 0 ∧ q = 2_000_000) ∨ (reqQty = 500_000 ∧ q = 500_000))
    (S : LocalTxSetup liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid)
    {sSet sFc : SvmState}
    (hSpSet : sSet.stackSp.toNat ≥ 2000 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCtxFc :
      let b := S.slots
      Ctx b.sPre sFc (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        liq1D0 liq1M0 liq1H1 liq1L1)
    (hPlainFc : PlainEq S.slots.sPre sFc)
    (hSpFc : sFc.stackSp = (sSet.stackSp - 8) - 40)
    (hFc0 : sFc.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.progIdOff) = S.slots.progIdPtr)
    (hFc1 : sFc.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.mktArrOff) =
      (sSet.stackSp - 8) - 40 + 40)
    (hFc2 : sFc.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.nArrOff) = 1)
    (hArr0 : sFc.readU64 ((sSet.stackSp - 8) - 40 + 40) = S.slots.slotPtr 1)
    (hFcMso0127 : MemStackOr S.slots.sPre sFc (S.slots.inDirtyDataSlots [0, 1, 2, 7])) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let lData := b.dataPtr 7
    let fc := (sSet.stackSp - 8) - 40
    let fee := liq1Fee q
    ∃ sF1 sF2 sF3 sF4 sFee,
      Leg.set_lockedMm (legPtrAt fData 0) (900_000 - fee) sFc = .ok () sF1 ∧
      (PortfolioHeader.sub_totalLockedMm fData fee) sF1 = .ok (900_000 - fee) sF2 ∧
      (Dex.sub_totalCapital dData fee) sF2 = .ok (5_900_000 - fee) sF3 ∧
      (Dex.sub_vaultBalance dData fee) sF3 = .ok (5_900_000 - fee) sF4 ∧
      Dex.get_decimals dData sF4 = .ok 6 sF4 ∧
      Dex.get_vaultBump dData sF4 = .ok 255 sF4 ∧
      runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        6 255 fee sF4 = .ok () sFee ∧
      Dex.read sFee dData = liq1DFee q ∧
      Market.read sFee mData = liq1M0 ∧
      PortfolioHeader.read sFee fData = liq1HFee q ∧
      Leg.read sFee (legPtrAt fData 0) = liq1LFee q ∧
      PortfolioHeader.read sFee lData = liq1HT0 ∧
      Leg.read sFee (legPtrAt lData 0) = liq1LT0 ∧
      (∀ j : UInt64, j.toNat < 8 → (Leg.read sFee (legPtrAt lData j)).active = 0) ∧
      sFee.stackSp = fc - 448 ∧
      sFee.readU64 (fc + FreshCtx.progIdOff) = b.progIdPtr ∧
      sFee.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 ∧
      sFee.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
      sFee.readU64 (fc + 40) = b.slotPtr 1 ∧
      MemStackOr b.sPre sFee (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) := by
  let b := S.slots
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let lData := b.dataPtr 7
  let fc := (sSet.stackSp - 8) - 40
  let fee := liq1Fee q
  have hQCase : q = 2_000_000 ∨ q = 500_000 := hCase.elim (fun h => .inl h.2) (fun h => .inr h.2)
  have hFeeLe900 : fee ≤ 900_000 := by
    rcases hQCase with rfl | rfl
    all_goals decide
  have hFeeLe5900 : fee ≤ 5_900_000 := by
    rcases hQCase with rfl | rfl
    all_goals decide
  obtain ⟨hSzD, hSzM, hSzP, hSzL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hTakTail⟩ := liq1_data_props
  obtain ⟨hDCap, hDVb, hDDec, hDBump⟩ := liq1_dex_fee_props
  obtain ⟨_, _, _, _, _, _, _, hL1Lk, _, _, _, hH1TotLk⟩ := liq1_vic_props
  have hPf : PFrame dData mData fData := bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  have hVl : SpanValid lData PflOff.size :=
    (S.facts 7 (by decide)).spanValid (w := PflOff.size) (by
      change PflOff.size.toNat ≤ liqTakPflAcct.data.size
      omega)
  have hDisjDL : spansDisjoint dData Dex.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨0, by decide⟩) (j := ⟨7, by decide⟩) (by decide) rfl rfl
      (by change Dex.size.toNat ≤ liq1DexAcct.data.size
          omega)
      (by change PflOff.size.toNat ≤ liqTakPflAcct.data.size
          omega)
  have hDisjML : spansDisjoint mData Market.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨1, by decide⟩) (j := ⟨7, by decide⟩) (by decide) rfl rfl
      (by change Market.size.toNat ≤ mkLiq1MktAcct.data.size
          omega)
      (by change PflOff.size.toNat ≤ liqTakPflAcct.data.size
          omega)
  have hDisjPL : spansDisjoint fData PflOff.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨2, by decide⟩) (j := ⟨7, by decide⟩) (by decide) rfl rfl
      (by change PflOff.size.toNat ≤ liq1PflAcct.data.size
          omega)
      (by change PflOff.size.toNat ≤ liqTakPflAcct.data.size
          omega)
  have hVl0 := legSpanValid hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
  have hSpLk := sub_span_valid hVl0 (off := Leg.lockedMmOff) (len := 8) (by decide)
  have hSpTotLk := sub_span_valid hPf.vp (off := PortfolioHeader.totalLockedMmOff) (len := 8) (by decide)
  have hSpCap := sub_span_valid hPf.vd (off := Dex.totalCapitalOff) (len := 8) (by decide)
  have hSpVb := sub_span_valid hPf.vd (off := Dex.vaultBalanceOff) (len := 8) (by decide)
  -- Step 1..4: memory updates sFc -> sF1 -> sF2 -> sF3 -> sF4
  let sF1 := sFc.writeU64 (legPtrAt fData 0 + Leg.lockedMmOff) (900_000 - fee)
  have hF1 : Leg.set_lockedMm (legPtrAt fData 0) (900_000 - fee) sFc = .ok () sF1 := rfl
  have hDisjLkTot : spansDisjoint (legPtrAt fData 0 + Leg.lockedMmOff) 8
      (fData + PortfolioHeader.totalLockedMmOff) 8 := by
    have hLp := legPtrAt_toNat hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h96 : Leg.lockedMmOff.toNat = 96 := rfl
    have h16 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
    have hP2 := hPf.vp.2
    have hL2 := hVl0.2
    have hPfl : PflOff.size.toNat = 976 := by decide
    have hLeg : Leg.size.toNat = 104 := by decide
    have hA1 : (legPtrAt fData 0 + Leg.lockedMmOff).toNat = (legPtrAt fData 0).toNat + 96 :=
      u64_add_toNat_noWrap (by omega)
    have hA2 : (fData + PortfolioHeader.totalLockedMmOff).toNat = fData.toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    right
    omega
  have hTotLkF1 : sF1.readU64 (fData + PortfolioHeader.totalLockedMmOff) = 900_000 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpLk.2) (Nat.le_of_lt hSpTotLk.2) hDisjLkTot]
    change (PortfolioHeader.read sFc fData).totalLockedMm = 900_000
    rw [hCtxFc.rh, hH1TotLk]
  let sF2 := sF1.writeU64 (fData + PortfolioHeader.totalLockedMmOff) (900_000 - fee)
  have hF2 : (PortfolioHeader.sub_totalLockedMm fData fee) sF1 = .ok (900_000 - fee) sF2 :=
    subU64At_fwd hTotLkF1 hFeeLe900
  have hDisjLkCap : spansDisjoint (legPtrAt fData 0 + Leg.lockedMmOff) 8 (dData + Dex.totalCapitalOff) 8 := by
    have hLp := legPtrAt_toNat hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h96 : Leg.lockedMmOff.toNat = 96 := rfl
    have hPfl : PflOff.size.toNat = 976 := by decide
    have hLeg : Leg.size.toNat = 104 := by decide
    have hL2 := hVl0.2
    have hD2 := hPf.vd.2
    have hFit : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat := by decide
    have hA1 := u64_add_toNat_noWrap (a := legPtrAt fData 0) (b := Leg.lockedMmOff) (by omega)
    have hA2 := u64_add_toNat_noWrap (a := dData) (b := Dex.totalCapitalOff) (by omega)
    rcases hPf.dp with h | h
    · right
      omega
    · left
      omega
  have hDisjTotCap : spansDisjoint (fData + PortfolioHeader.totalLockedMmOff) 8 (dData + Dex.totalCapitalOff) 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hP2 := hPf.vp.2
    have hD2 := hPf.vd.2
    have hFitP : PortfolioHeader.totalLockedMmOff.toNat + 8 ≤ PflOff.size.toNat := by decide
    have hFitD : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat := by decide
    have hA1 := u64_add_toNat_noWrap (a := fData) (b := PortfolioHeader.totalLockedMmOff) (by omega)
    have hA2 := u64_add_toNat_noWrap (a := dData) (b := Dex.totalCapitalOff) (by omega)
    rcases hPf.dp with h | h
    · right
      omega
    · left
      omega
  have hCapF2 : sF2.readU64 (dData + Dex.totalCapitalOff) = 5_900_000 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpTotLk.2) (Nat.le_of_lt hSpCap.2) hDisjTotCap]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpLk.2) (Nat.le_of_lt hSpCap.2) hDisjLkCap]
    change (Dex.read sFc dData).totalCapital = 5_900_000
    exact (congrArg Dex.totalCapital hCtxFc.rd).trans hDCap
  let sF3 := sF2.writeU64 (dData + Dex.totalCapitalOff) (5_900_000 - fee)
  have hF3 : (Dex.sub_totalCapital dData fee) sF2 = .ok (5_900_000 - fee) sF3 :=
    subU64At_fwd hCapF2 hFeeLe5900
  have hDisjCapVb : spansDisjoint (dData + Dex.totalCapitalOff) 8 (dData + Dex.vaultBalanceOff) 8 :=
    off_disj Dex.totalCapitalOff 8 Dex.vaultBalanceOff 8 hPf.vd (by decide) (by decide) (by decide)
  have hDisjLkVb : spansDisjoint (legPtrAt fData 0 + Leg.lockedMmOff) 8 (dData + Dex.vaultBalanceOff) 8 := by
    have hLp := legPtrAt_toNat hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h96 : Leg.lockedMmOff.toNat = 96 := rfl
    have hPfl : PflOff.size.toNat = 976 := by decide
    have hLeg : Leg.size.toNat = 104 := by decide
    have hL2 := hVl0.2
    have hD2 := hPf.vd.2
    have hFit : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
    have hA1 := u64_add_toNat_noWrap (a := legPtrAt fData 0) (b := Leg.lockedMmOff) (by omega)
    have hA2 := u64_add_toNat_noWrap (a := dData) (b := Dex.vaultBalanceOff) (by omega)
    rcases hPf.dp with h | h
    · right
      omega
    · left
      omega
  have hDisjTotVb : spansDisjoint (fData + PortfolioHeader.totalLockedMmOff) 8 (dData + Dex.vaultBalanceOff) 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hP2 := hPf.vp.2
    have hD2 := hPf.vd.2
    have hFitP : PortfolioHeader.totalLockedMmOff.toNat + 8 ≤ PflOff.size.toNat := by decide
    have hFitD : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
    have hA1 := u64_add_toNat_noWrap (a := fData) (b := PortfolioHeader.totalLockedMmOff) (by omega)
    have hA2 := u64_add_toNat_noWrap (a := dData) (b := Dex.vaultBalanceOff) (by omega)
    rcases hPf.dp with h | h
    · right
      omega
    · left
      omega
  have hVbF3 : sF3.readU64 (dData + Dex.vaultBalanceOff) = 5_900_000 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpCap.2) (Nat.le_of_lt hSpVb.2) hDisjCapVb]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpTotLk.2) (Nat.le_of_lt hSpVb.2) hDisjTotVb]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpLk.2) (Nat.le_of_lt hSpVb.2) hDisjLkVb]
    change (Dex.read sFc dData).vaultBalance = 5_900_000
    exact (congrArg Dex.vaultBalance hCtxFc.rd).trans hDVb
  let sF4 := sF3.writeU64 (dData + Dex.vaultBalanceOff) (5_900_000 - fee)
  have hF4 : (Dex.sub_vaultBalance dData fee) sF3 = .ok (5_900_000 - fee) sF4 :=
    subU64At_fwd hVbF3 hFeeLe5900
  -- MemStackOr and PlainEq at sF4
  have hPlainF4 : PlainEq b.sPre sF4 :=
    (((hPlainFc.writeU64 _ _).writeU64 _ _).writeU64 _ _).writeU64 _ _
  have hSpF4 : sF4.stackSp = fc := hSpFc
  have hWspan8 (a : Ptr) (hEnd : a.toNat + 8 < 2 ^ 64) : ∀ x, WSpan a 8 x → inSpanNat a 8 x := by
    intro x hx
    unfold WSpan at hx
    have hxN := x.toNat_lt
    have haN := a.toNat_lt
    unfold inSpanNat
    omega
  have hFc4Frame : SymFrame (fun x => inSpanNat (legPtrAt fData 0 + Leg.lockedMmOff) 8 x ∨
      inSpanNat (fData + PortfolioHeader.totalLockedMmOff) 8 x ∨
      inSpanNat (dData + Dex.totalCapitalOff) 8 x ∨
      inSpanNat (dData + Dex.vaultBalanceOff) 8 x) sFc sF4 :=
    sf_trans
      (sf_trans
        (SymFrame.weaken (SymFrame.of_writeU64 ..) fun x h => .inl (hWspan8 _ hSpLk.2 x h))
        (SymFrame.weaken (SymFrame.of_writeU64 ..) fun x h => .inr (.inl (hWspan8 _ hSpTotLk.2 x h))))
      (sf_trans
        (SymFrame.weaken (SymFrame.of_writeU64 ..) fun x h => .inr (.inr (.inl (hWspan8 _ hSpCap.2 x h))))
        (SymFrame.weaken (SymFrame.of_writeU64 ..) fun x h => .inr (.inr (.inr (hWspan8 _ hSpVb.2 x h)))))
  have hW4Sub0127 : ∀ x,
      (inSpanNat (legPtrAt fData 0 + Leg.lockedMmOff) 8 x ∨
       inSpanNat (fData + PortfolioHeader.totalLockedMmOff) 8 x ∨
       inSpanNat (dData + Dex.totalCapitalOff) 8 x ∨
       inSpanNat (dData + Dex.vaultBalanceOff) 8 x) →
      b.inDirtyDataSlots [0, 1, 2, 7] x := by
    intro x hx
    rcases hx with h1 | h2 | h3 | h4
    · refine ⟨⟨2, by decide⟩, by simp, rfl, ?_⟩
      have hLp := legPtrAt_toNat hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have h96 : Leg.lockedMmOff.toNat = 96 := rfl
      have hPfl : PflOff.size.toNat = 976 := by decide
      have hLeg : Leg.size.toNat = 104 := by decide
      have hL2 := hVl0.2
      have hA := u64_add_toNat_noWrap (a := legPtrAt fData 0) (b := Leg.lockedMmOff) (by omega)
      unfold inSpanNat at h1 ⊢
      change fData.toNat ≤ x.toNat ∧
        x.toNat < fData.toNat + (liq1PflAcct.data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
    · refine ⟨⟨2, by decide⟩, by simp, rfl, ?_⟩
      have h16 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
      have hPfl : PflOff.size.toNat = 976 := by decide
      have hP2 := hPf.vp.2
      have hA := u64_add_toNat_noWrap (a := fData) (b := PortfolioHeader.totalLockedMmOff) (by omega)
      unfold inSpanNat at h2 ⊢
      change fData.toNat ≤ x.toNat ∧
        x.toNat < fData.toNat + (liq1PflAcct.data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
    · refine ⟨⟨0, by decide⟩, by simp, rfl, ?_⟩
      have hFit : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat := by decide
      have hD2 := hPf.vd.2
      have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.totalCapitalOff) (by omega)
      unfold inSpanNat at h3 ⊢
      change dData.toNat ≤ x.toNat ∧
        x.toNat < dData.toNat + (liq1DexAcct.data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
    · refine ⟨⟨0, by decide⟩, by simp, rfl, ?_⟩
      have hFit : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
      have hD2 := hPf.vd.2
      have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.vaultBalanceOff) (by omega)
      unfold inSpanNat at h4 ⊢
      change dData.toNat ≤ x.toNat ∧
        x.toNat < dData.toNat + (liq1DexAcct.data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
  have hFcSpLeHi : sFc.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSpFc]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h1 : (sSet.stackSp - 8).toNat = sSet.stackSp.toNat - 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
    have h2 : ((sSet.stackSp - 8) - 40).toNat = sSet.stackSp.toNat - 48 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1, h40]
      omega
    omega
  have hF4Mso0127 : MemStackOr b.sPre sF4 (b.inDirtyDataSlots [0, 1, 2, 7]) :=
    hFcMso0127.trans_same ((hFc4Frame.mem.to_memStackOr hFcSpLeHi).weaken hW4Sub0127)
  have hF4DirtyData : MemStackOr b.sPre sF4
      (dirtyData b [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩]) :=
    hF4Mso0127
  -- Readback of Dex/Market/Pfl/Leg at sF4
  have hDexF4 : Dex.read sF4 dData = liq1DFee q := by
    have hDexF2 : Dex.read sF2 dData = liq1D0 := by
      rw [← hCtxFc.rd]
      refine Dex.read_eq_of_mem_agree hPf.vd fun x hx => ?_
      have hNot1 : ¬ inSpanNat (legPtrAt fData 0 + Leg.lockedMmOff) 8 x := fun hR => by
        have hInP : inSpan fData PflOff.size x := by
          have hLp := legPtrAt_toNat hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
          have h0 : (0 : UInt64).toNat = 0 := rfl
          have h96 : Leg.lockedMmOff.toNat = 96 := rfl
          have hPfl : PflOff.size.toNat = 976 := by decide
          have hLeg : Leg.size.toNat = 104 := by decide
          have hL2 := hVl0.2
          have hA := u64_add_toNat_noWrap (a := legPtrAt fData 0) (b := Leg.lockedMmOff) (by omega)
          unfold inSpanNat at hR
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint hPf.dp hInP hx
      have hNot2 : ¬ inSpanNat (fData + PortfolioHeader.totalLockedMmOff) 8 x := fun hR => by
        have hInP : inSpan fData PflOff.size x := by
          have h16 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
          have hPfl : PflOff.size.toNat = 976 := by decide
          have hP2 := hPf.vp.2
          have hA := u64_add_toNat_noWrap (a := fData) (b := PortfolioHeader.totalLockedMmOff) (by omega)
          unfold inSpanNat at hR
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint hPf.dp hInP hx
      symm
      change sF2.readU8 x = sFc.readU8 x
      rw [readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpTotLk.2) (by
        unfold inSpanNat at hNot2
        omega)]
      exact readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpLk.2) (by
        unfold inSpanNat at hNot1
        omega)
    have hDexF3 := Dex.read_after_set_totalCapital dData (5_900_000 - fee) sF2 sF3 hPf.vd rfl
    have hDexF4' := Dex.read_after_set_vaultBalance dData (5_900_000 - fee) sF3 sF4 hPf.vd rfl
    have hDCap' : liq1D0.totalCapital = 5_900_000 := hDCap
    have hDVb' : liq1D0.vaultBalance = 5_900_000 := hDVb
    rw [hDexF4'.1, hDexF3.1, hDexF2]
    unfold liq1DFee
    generalize liq1D0 = D0 at hDCap' hDVb' ⊢
    rw [hDCap', hDVb']
  have hDecF4 : Dex.get_decimals dData sF4 = .ok 6 sF4 :=
    dex_get_decimals_of_read hDexF4 (liq1DFee_dec q)
  have hBumpF4 : Dex.get_vaultBump dData sF4 = .ok 255 sF4 :=
    dex_get_vaultBump_of_read hDexF4 (liq1DFee_bump q)
  -- Step 5: SPL Fee CPI via tokenTransferCheckedSigned_succeeds_general
  have hSplFacts : SplTransferFacts liq1VaultAcct Core.Abi.abiMintAcct liq0DestAcct
      liqMintK liqVaultK fee 6 := by
    rcases hQCase with rfl | rfl
    · exact liq1_spl_facts_full
    · exact liq1_spl_facts_part
  have hI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨5, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨3, by decide⟩) (auth := ⟨5, by decide⟩)
    (by simp) (S.metaWritable ⟨5, by decide⟩ rfl) (S.metaWritable ⟨3, by decide⟩ rfl) hSplFacts
  have hJ := transferInputs_after S hI rfl rfl hPlainF4 hF4DirtyData (by simp)
  have hF0 := S.facts 0 (by decide)
  have hSeed : readPubkey sF4 (AccountView.keyPtr (b.slotPtr 0)) = liqDexK :=
    ((b.hdr_unchanged_of_inDirtyDataSlots hF4DirtyData (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid b (S.nonDup ⟨0, by decide⟩))
      (off := ABI.accKeyOffset) (by decide)).symm.trans hF0.key
  have hAuth : accKey sF4 (b.slotPtr 5) = liqVaultK :=
    key_after S hF4DirtyData (i := ⟨5, by decide⟩) (by simp)
  have hCaller : sF4.callerProgramId = pubkeyToBytes liqPid := congrArg SvmState.callerProgramId hPlainF4
  have hFcNat : fc.toNat = sSet.stackSp.toNat - 48 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h1 : (sSet.stackSp - 8).toNat = sSet.stackSp.toNat - 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1, h40]
    omega
  have hRoomF4 : StackRoom sF4 449 := ⟨by rw [hSpF4, hFcNat]
                                          omega, hSpF4 ▸ hFcSpLeHi⟩
  obtain ⟨⟨⟩, sFee, hCpiExec, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ hRoomF4 (inAccMem_iff_spanValid.mpr hF0.keySpan)
    (hCaller ▸ (rfl : (pubkeyToBytes liqPid).length = 32))
    (by rw [hSeed, hCaller, hAuth]
        exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  have hCpiRun : runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      6 255 fee sF4 = .ok () sFee := hCpiExec.run
  -- Stack preservation above fc & stackSp = fc - 448, plus slot frame via hCpiExec.mem
  have hInfo6 := b.slot_info (i := ⟨6, by decide⟩) rfl
  have hInfo5 := b.slot_info (i := ⟨5, by decide⟩) rfl
  have hInfo3 := b.slot_info (i := ⟨3, by decide⟩) rfl
  have hSz5 : (b.acct ⟨5, by decide⟩).data.size = 165 := by
    change (liq1Chain.acctOrEmpty liqVaultK).data.size = 165
    decide +kernel
  have hSz3 : (b.acct ⟨3, by decide⟩).data.size = 165 := by
    change (liq1Chain.acctOrEmpty liqDestK).data.size = 165
    decide +kernel
  have ⟨hFeeSpRaw, hFeeStackAbove⟩ := tokenTransferCheckedSigned_stackAbove_and_sp
    (defaultCpiHandler_satisfies_cpiPolicyAgave liqPid) hJ.handler
    (by rw [hSpF4, hFcNat]
        omega) (hSpF4 ▸ hFcSpLeHi) hInfo6.1 (by have := hInfo6.2.1
                                                omega) hJ.tokenKey
    ⟨hInfo5.1, by rw [hJ.sourceSize]
                  have : (165 : UInt64).toNat = 165 := rfl
                  have := hInfo5.2.1
                  omega⟩
    ⟨hInfo3.1, by rw [hJ.destSize]
                  have : (165 : UInt64).toNat = 165 := rfl
                  have := hInfo3.2.1
                  omega⟩ hCpiRun
  have hFeeSp : sFee.stackSp = fc - 448 := hFeeSpRaw.trans (by rw [hSpF4])
  have hTbwSub53 : ∀ x, ConstructiveAuto.transferBalanceWrites (b.slotPtr 5) (b.slotPtr 3) x →
      b.inDirtySlots [5, 3] x := fun x hx => by
    rcases hx with h5 | h3
    · exact ⟨⟨5, by decide⟩, by simp, rfl, tbw_in_slot hInfo5.2.1 hSz5 h5⟩
    · exact ⟨⟨3, by decide⟩, by simp, rfl, tbw_in_slot hInfo3.2.1 hSz3 h3⟩
  have hCpiSlotDisj (i : Fin liq1Metas.length) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3)
      (x : Ptr) (hx : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x) :
      sFee.mem x = sF4.mem x := by
    have hInfoI := b.slot_info (i := i) rfl
    refine hCpiExec.mem x fun hW => hW.elim
      (fun hSt => by
        have := hInfoI.1
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        unfold inSlotFull inSpanNat at hx
        omega)
      (fun hTw => by
        obtain ⟨j, hj, hNdJ, hInJ⟩ := hTbwSub53 x hTw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        have hNeIJ : j.val ≠ i.val := by omega
        exact inSlotFull_disjoint_of_ne liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty)
          liqPid b.hB j.isLt i.isLt hNeIJ (b.hNonDup j hNdJ) (b.hNonDup i rfl) hx hInJ)
  have hSlotDataAgree (i : Fin liq1Metas.length) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3)
      (w : UInt64) (hW : w.toNat ≤ (b.acct i).data.size) :
      ∀ x, inSpan (b.dataPtr i.val) w x → sFee.mem x = sF4.mem x := fun x hx => by
    have hInfoI := b.slot_info (i := i) rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hD : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
      change (b.slotPtr i.val + 88).toNat = _
      exact u64_add_toNat_noWrap (by
        have := hInfoI.2.1
        omega)
    exact hCpiSlotDisj i hNe5 hNe3 x (by
      unfold inSpan at hx
      unfold inSlotFull inSpanNat
      omega)
  -- Final readbacks at sFee
  have hDexFee : Dex.read sFee dData = liq1DFee q := by
    rw [← hDexF4]
    exact Dex.read_eq_of_mem_agree hPf.vd fun x hx =>
      (hSlotDataAgree ⟨0, by decide⟩ (by decide) (by decide) Dex.size (by
        change Dex.size.toNat ≤ liq1DexAcct.data.size
        omega) x hx).symm
  have hMktFee : Market.read sFee mData = liq1M0 := by
    have hMktF4 : Market.read sF4 mData = liq1M0 := by
      rw [← hCtxFc.rm]
      refine Market.read_eq_of_mem_agree hPf.vm fun x hx => ?_
      have h := hFc4Frame.mem.to_memStackOr hFcSpLeHi x fun hW => hW.elim
        (fun hSt => by
          have := hPf.vm.1
          unfold inSpan at hx
          omega)
        (fun hIn => by
          -- all 4 writes are in slots 0 and 2, disjoint from slot 1 (mData)
          rcases hIn with ha | hb | hc | hd
          · have hInP : inSpan fData PflOff.size x := by
              have hLp := legPtrAt_toNat hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
              have h0 : (0 : UInt64).toNat = 0 := rfl
              have h96 : Leg.lockedMmOff.toNat = 96 := rfl
              have hPfl : PflOff.size.toNat = 976 := by decide
              have hLeg : Leg.size.toNat = 104 := by decide
              have hL2 := hVl0.2
              have hA := u64_add_toNat_noWrap (a := legPtrAt fData 0) (b := Leg.lockedMmOff) (by omega)
              unfold inSpanNat at ha
              unfold inSpan
              omega
            exact not_inSpan_of_spansDisjoint hPf.mp hInP hx
          · have hInP : inSpan fData PflOff.size x := by
              have h16 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
              have hPfl : PflOff.size.toNat = 976 := by decide
              have hP2 := hPf.vp.2
              have hA := u64_add_toNat_noWrap (a := fData) (b := PortfolioHeader.totalLockedMmOff) (by omega)
              unfold inSpanNat at hb
              unfold inSpan
              omega
            exact not_inSpan_of_spansDisjoint hPf.mp hInP hx
          · have hInD : inSpan dData Dex.size x := by
              have hFit : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat := by decide
              have hD2 := hPf.vd.2
              have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.totalCapitalOff) (by omega)
              unfold inSpanNat at hc
              unfold inSpan
              omega
            exact not_inSpan_of_spansDisjoint hPf.dm hx hInD
          · have hInD : inSpan dData Dex.size x := by
              have hFit : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
              have hD2 := hPf.vd.2
              have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.vaultBalanceOff) (by omega)
              unfold inSpanNat at hd
              unfold inSpan
              omega
            exact not_inSpan_of_spansDisjoint hPf.dm hx hInD)
      exact h.symm
    rw [← hMktF4]
    exact Market.read_eq_of_mem_agree hPf.vm fun x hx =>
      (hSlotDataAgree ⟨1, by decide⟩ (by decide) (by decide) Market.size (by
        change Market.size.toNat ≤ mkLiq1MktAcct.data.size
        omega) x hx).symm
  have hPflFee : PortfolioHeader.read sFee fData = liq1HFee q := by
    have hPflF1 : PortfolioHeader.read sF1 fData = liq1H1 := by
      rw [← hCtxFc.rh]
      refine PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hPf.vp) fun x hx => ?_
      have hLp := legPtrAt_toNat hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have h96 : Leg.lockedMmOff.toNat = 96 := rfl
      have hHdr : PortfolioHeader.size.toNat = 144 := by decide
      have hLeg : Leg.size.toNat = 104 := by decide
      have hL2 := hVl0.2
      have hA := u64_add_toNat_noWrap (a := legPtrAt fData 0) (b := Leg.lockedMmOff) (by omega)
      symm
      change sF1.readU8 x = sFc.readU8 x
      exact readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpLk.2) (by
        unfold inSpan at hx
        omega)
    have hPflF2 := PortfolioHeader.read_after_set_totalLockedMm fData (900_000 - fee) sF1 sF2
      (legLayout.hdrSpan_valid hPf.vp) rfl
    have hPflF4 : PortfolioHeader.read sF4 fData = PortfolioHeader.read sF2 fData := by
      refine PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hPf.vp) fun x hx => ?_
      have hInP : inSpan fData PflOff.size x := by
        have hHdr : PortfolioHeader.size.toNat = 144 := by decide
        have hPfl : PflOff.size.toNat = 976 := by decide
        unfold inSpan at hx ⊢
        omega
      have hNotCap : ¬ inSpanNat (dData + Dex.totalCapitalOff) 8 x := fun hR => by
        have hInD : inSpan dData Dex.size x := by
          have hFit : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat := by decide
          have hD2 := hPf.vd.2
          have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.totalCapitalOff) (by omega)
          unfold inSpanNat at hR
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint hPf.dp hInP hInD
      have hNotVb : ¬ inSpanNat (dData + Dex.vaultBalanceOff) 8 x := fun hR => by
        have hInD : inSpan dData Dex.size x := by
          have hFit : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
          have hD2 := hPf.vd.2
          have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.vaultBalanceOff) (by omega)
          unfold inSpanNat at hR
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint hPf.dp hInP hInD
      symm
      change sF4.readU8 x = sF2.readU8 x
      rw [readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpVb.2) (by
        unfold inSpanNat at hNotVb
        omega)]
      exact readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpCap.2) (by
        unfold inSpanNat at hNotCap
        omega)
    have hPflFeeF4 : PortfolioHeader.read sFee fData = PortfolioHeader.read sF4 fData :=
      PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hPf.vp) fun x hx =>
        (hSlotDataAgree ⟨2, by decide⟩ (by decide) (by decide) PortfolioHeader.size (by
          change PortfolioHeader.size.toNat ≤ liq1PflAcct.data.size
          have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
          omega) x hx).symm
    rw [hPflFeeF4, hPflF4, hPflF2.1, hPflF1]
    unfold liq1HFee
    generalize liq1H1 = H1 at hH1TotLk ⊢
    rw [hH1TotLk]
  have hLegFee : Leg.read sFee (legPtrAt fData 0) = liq1LFee q := by
    have hLegF1 := Leg.read_after_set_lockedMm (legPtrAt fData 0) (900_000 - fee) sFc sF1 hVl0 rfl
    have hLegF4 : Leg.read sF4 (legPtrAt fData 0) = Leg.read sF1 (legPtrAt fData 0) := by
      refine Leg.read_eq_of_mem_agree hVl0 fun x hx => ?_
      have hInP := leg_in_pfl hPf (by decide : (0 : UInt64).toNat < 8) hx
      have hNotTot : ¬ inSpanNat (fData + PortfolioHeader.totalLockedMmOff) 8 x := fun hR => by
        have hLp := legPtrAt_toNat hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have h16 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
        have hPfl : PflOff.size.toNat = 976 := by decide
        have hP2 := hPf.vp.2
        have hA := u64_add_toNat_noWrap (a := fData) (b := PortfolioHeader.totalLockedMmOff) (by omega)
        unfold inSpanNat at hR
        unfold inSpan at hx
        omega
      have hNotCap : ¬ inSpanNat (dData + Dex.totalCapitalOff) 8 x := fun hR => by
        have hInD : inSpan dData Dex.size x := by
          have hFit : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat := by decide
          have hD2 := hPf.vd.2
          have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.totalCapitalOff) (by omega)
          unfold inSpanNat at hR
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint hPf.dp hInP hInD
      have hNotVb : ¬ inSpanNat (dData + Dex.vaultBalanceOff) 8 x := fun hR => by
        have hInD : inSpan dData Dex.size x := by
          have hFit : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
          have hD2 := hPf.vd.2
          have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.vaultBalanceOff) (by omega)
          unfold inSpanNat at hR
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint hPf.dp hInP hInD
      symm
      change sF4.readU8 x = sF1.readU8 x
      rw [readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpVb.2) (by
        unfold inSpanNat at hNotVb
        omega)]
      rw [readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpCap.2) (by
        unfold inSpanNat at hNotCap
        omega)]
      exact readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpTotLk.2) (by
        unfold inSpanNat at hNotTot
        omega)
    have hLegFeeF4 : Leg.read sFee (legPtrAt fData 0) = Leg.read sF4 (legPtrAt fData 0) :=
      Leg.read_eq_of_mem_agree hVl0 fun x hx =>
        (hSlotDataAgree ⟨2, by decide⟩ (by decide) (by decide) PflOff.size (by
          change PflOff.size.toNat ≤ liq1PflAcct.data.size
          omega) x (leg_in_pfl hPf (by decide : (0 : UInt64).toNat < 8) hx)).symm
    rw [hLegFeeF4, hLegF4, hLegF1.1, hCtxFc.rl]
    unfold liq1LFee
    generalize liq1L1 = L1 at hL1Lk ⊢
    rw [hL1Lk]
  have hFeeMso : MemStackOr b.sPre sFee
      (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) :=
    (hF4Mso0127.weaken fun _ h => .inl h).trans_same
      (hCpiExec.mem.weaken fun _ h => .inr (hTbwSub53 _ h))
  -- Taker slot 7 unchanged from b.sPre to sFee
  have hSlot7FeePre : ∀ x, inSpan lData PflOff.size x → sFee.mem x = b.sPre.mem x := fun x hx => by
    have hF4Pre : sF4.mem x = b.sPre.mem x := by
      have hFcPre : sFc.mem x = b.sPre.mem x :=
        hCtxFc.w x fun hW => hW.elim
          (fun hSt => by
            have := hVl.1
            unfold inSpan at hx
            omega)
          (fun hWall => by
            rcases wall_sub hPf (i := 0) (by decide) hWall with hD | hM | hP
            · exact not_inSpan_of_spansDisjoint hDisjDL hx hD
            · exact not_inSpan_of_spansDisjoint hDisjML hx hM
            · exact not_inSpan_of_spansDisjoint hDisjPL hx hP)
      have hF4Fc : sF4.mem x = sFc.mem x :=
        hFc4Frame.mem.to_memStackOr hFcSpLeHi x fun hW => hW.elim
          (fun hSt => by
            have := hVl.1
            unfold inSpan at hx
            omega)
          (fun hIn => by
            rcases hIn with ha | hb | hc | hd
            · have hInP : inSpan fData PflOff.size x := by
                have hLp := legPtrAt_toNat hPf.vp (by decide : (0 : UInt64) < MAX_LEGS)
                have h0 : (0 : UInt64).toNat = 0 := rfl
                have h96 : Leg.lockedMmOff.toNat = 96 := rfl
                have hPfl : PflOff.size.toNat = 976 := by decide
                have hLeg : Leg.size.toNat = 104 := by decide
                have hL2 := hVl0.2
                have hA := u64_add_toNat_noWrap (a := legPtrAt fData 0) (b := Leg.lockedMmOff) (by omega)
                unfold inSpanNat at ha
                unfold inSpan
                omega
              exact not_inSpan_of_spansDisjoint hDisjPL hx hInP
            · have hInP : inSpan fData PflOff.size x := by
                have h16 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
                have hPfl : PflOff.size.toNat = 976 := by decide
                have hP2 := hPf.vp.2
                have hA := u64_add_toNat_noWrap (a := fData) (b := PortfolioHeader.totalLockedMmOff) (by omega)
                unfold inSpanNat at hb
                unfold inSpan
                omega
              exact not_inSpan_of_spansDisjoint hDisjPL hx hInP
            · have hInD : inSpan dData Dex.size x := by
                have hFit : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat := by decide
                have hD2 := hPf.vd.2
                have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.totalCapitalOff) (by omega)
                unfold inSpanNat at hc
                unfold inSpan
                omega
              exact not_inSpan_of_spansDisjoint hDisjDL hx hInD
            · have hInD : inSpan dData Dex.size x := by
                have hFit : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
                have hD2 := hPf.vd.2
                have hA := u64_add_toNat_noWrap (a := dData) (b := Dex.vaultBalanceOff) (by omega)
                unfold inSpanNat at hd
                unfold inSpan
                omega
              exact not_inSpan_of_spansDisjoint hDisjDL hx hInD)
      exact hF4Fc.trans hFcPre
    exact (hSlotDataAgree ⟨7, by decide⟩ (by decide) (by decide) PflOff.size (by
      change PflOff.size.toNat ≤ liqTakPflAcct.data.size
      omega) x hx).trans hF4Pre
  have hHTFee : PortfolioHeader.read sFee lData = liq1HT0 := by
    have hRdHT0 : PortfolioHeader.read b.sPre lData = liq1HT0 :=
      (PortfolioHeader.readBytes_eq_read_pre b (rfl : b.nonDup ⟨7, by decide⟩ = true) (by
        change PortfolioHeader.size.toNat ≤ liqTakPflAcct.data.size
        have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
        omega)).symm
    rw [← hRdHT0]
    exact PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hVl) fun x hx =>
      (hSlot7FeePre x (by
        unfold inSpan at hx ⊢
        have : PortfolioHeader.size.toNat = 144 := by decide
        have : PflOff.size.toNat = 976 := by decide
        omega)).symm
  have hLTFee : Leg.read sFee (legPtrAt lData 0) = liq1LT0 := by
    have hPfL : PFrame dData mData lData := ⟨hPf.vd, hPf.vm, hVl, hPf.dm, hDisjDL, hDisjML⟩
    have hRdLT0 : Leg.read b.sPre (legPtrAt lData 0) = liq1LT0 :=
      (legAt_eq_read_pre b (i := ⟨7, by decide⟩) rfl hVl hSzL (by decide : 0 < 8)).symm
    rw [← hRdLT0]
    exact Leg.read_eq_of_mem_agree (legSpanValid hVl (by decide)) fun x hx =>
      (hSlot7FeePre x (leg_in_pfl hPfL (by decide) hx)).symm
  have hTakZeroFee : ∀ j : UInt64, j.toNat < 8 → (Leg.read sFee (legPtrAt lData j)).active = 0 := by
    intro j hj
    have hPfL : PFrame dData mData lData := ⟨hPf.vd, hPf.vm, hVl, hPf.dm, hDisjDL, hDisjML⟩
    have hVlj := legSpanValid hVl (UInt64.lt_iff_toNat_lt.mpr hj)
    have hInL : inSpan lData PflOff.size (legPtrAt lData j + Leg.activeOff) :=
      leg_in_pfl hPfL hj (by
        have h0 : Leg.activeOff = 0 := rfl
        have hLeg : Leg.size.toNat = 104 := by decide
        unfold inSpan
        rw [h0, UInt64.add_zero]
        omega)
    have hEq := hSlot7FeePre (legPtrAt lData j + Leg.activeOff) hInL
    have hRdLT0 := (legAt_eq_read_pre b (i := ⟨7, by decide⟩) rfl hVl hSzL hj).symm
    have hJ : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    rw [hJ] at hRdLT0
    change sFee.mem (legPtrAt lData j + Leg.activeOff) = 0
    rw [hEq]
    change (Leg.read b.sPre (legPtrAt lData j)).active = 0
    rw [hRdLT0]
    exact hTakTail ⟨j.toNat, hj⟩
  -- Stack cells fc + 0, 8, 16, 40 preserved across sFc -> sF4 -> sFee
  have hFcCellPres (off : UInt64) (hOff : off.toNat + 8 ≤ 48) :
      sFee.readU64 (fc + off) = sFc.readU64 (fc + off) := by
    have hAdd : (fc + off).toNat = fc.toNat + off.toNat := u64_add_toNat_noWrap (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega)
    refine readU64_eq_of_mem_agree (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega) fun x hx => ?_
    unfold inSpanNat at hx
    have hHiX : x.toNat < STACK_MEM_HI.toNat := by omega
    have hLoX : fc.toNat ≤ x.toNat := by omega
    have hF4Fc : sF4.mem x = sFc.mem x :=
      hFc4Frame.mem x fun hW => hW.elim
        (fun hSt => by
          rw [hSpFc] at hSt
          change x.toNat < fc.toNat at hSt
          omega)
        (fun hIn => by
          obtain ⟨j, _, hNdJ, hInJ⟩ := hW4Sub0127 x hIn
          have hInfoJ := b.slot_info (i := j) hNdJ
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          have h88 : ABI.accDataOffset.toNat = 88 := rfl
          have hD : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := by
            change (b.slotPtr j.val + ABI.accDataOffset).toNat = _
            have := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accDataOffset) (by
              have := hInfoJ.2.1
              omega)
            omega
          unfold inSpanNat at hInJ
          omega)
    have hFeeF4 : sFee.mem x = sF4.mem x :=
      hFeeStackAbove x (by rw [hSpF4]
                           exact hLoX) hHiX
    exact hFeeF4.trans hF4Fc
  exact ⟨sF1, sF2, sF3, sF4, sFee, hF1, hF2, hF3, hF4, hDecF4, hBumpF4, hCpiRun,
    hDexFee, hMktFee, hPflFee, hLegFee, hHTFee, hLTFee, hTakZeroFee, hFeeSp,
    (hFcCellPres FreshCtx.progIdOff (by decide)).trans hFc0,
    (hFcCellPres FreshCtx.mktArrOff (by decide)).trans hFc1,
    (hFcCellPres FreshCtx.nArrOff (by decide)).trans hFc2,
    (hFcCellPres 40 (by decide)).trans hArr0, hFeeMso⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
