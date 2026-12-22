import Percolator.Core.Proofs.LiquidateDslModes

/-!
# Op 12 (`Liquidate`) Mode 1 Kernel Accounting Helpers

Small kernel-pure lemmas for Mode 1 takeover and partial-liquidation accounting:
- `findOrAllocLegSlot_facts`: active flag and pre-vs-post `rawBasis` (`0` when newly allocated, preserved when found)
- `creditLegRaw_facts`: taker leg `active`, `side`, and exact `rawBasis` addition via `syncLegMargins_spec`
- `debitLegRaw_facts`: victim `capital + lockedMm` conservation, `posPnl` preservation, and exact `cachedMm` formula
- `freeLegIfEmpty_cap_lock_eq`: victim `capital + lockedMm` conservation across `freeLegIfEmpty`
-/

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx findLegLoop_spec FirstRes syncLegMargins_spec newMarginNat effNat marginAdlFloorNat legLayout)
open Percolator.Verify.PromiseCoreKernelFootprints (wspan_off Rec)
open Percolator.Core.Proofs.LiqHelpers

private theorem zeroWordsLoop_readU64_disj_aux {base off nWords q : UInt64} {s t : SvmState}
    (hNoWrap : base.toNat + off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (hQ : q.toNat + 8 < 2 ^ 64) (hDisj : q.toNat + 8 ≤ base.toNat + off.toNat)
    (h : zeroWordsLoop base off nWords s = .ok () t) :
    t.readU64 q = s.readU64 q := by
  unfold zeroWordsLoop at h
  split at h
  · rw [((pure_ok_iff ..).mp h).2]
  · rename_i hNe
    have hPos : 0 < nWords.toNat := by
      have : nWords ≠ 0 := fun e => hNe (by rw [e]
                                            rfl)
      have : nWords.toNat ≠ 0 := fun e => this (UInt64.toNat_inj.mp e)
      omega
    obtain ⟨_, s1, hW, hRec⟩ := (bind_ok_iff ..).mp h
    have hS1 := (storeU64_ok_iff ..).mp hW
    rw [hS1] at hRec
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hOff8 : (off + 8).toNat = off.toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hSub1 : (nWords - 1).toNat = nWords.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
    have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hRecEq := zeroWordsLoop_readU64_disj_aux (by
      rw [hOff8, hSub1]
      omega) hQ (by
      rw [hOff8]
      omega) hRec
    rw [hRecEq]
    exact readU64_writeU64_disjoint_span _ _ _ _ (by
      rw [hAdd]
      omega) (Nat.le_of_lt hQ) (Or.inr (by
      rw [hAdd]
      omega))
termination_by nWords.toNat
decreasing_by
  have : 0 < nWords.toNat := by
    have : nWords ≠ 0 := fun e => ‹¬ (nWords == 0) = true› (by rw [e]
                                                               rfl)
    have : nWords.toNat ≠ 0 := fun e => this (UInt64.toNat_inj.mp e)
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

private theorem zeroWordsLoop_readU64_zero_aux {base off nWords k : UInt64} {s t : SvmState}
    (hNoWrap : base.toNat + off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (hLo : off.toNat ≤ k.toNat) (hHi : k.toNat < off.toNat + nWords.toNat * 8)
    (hMod : (k.toNat - off.toNat) % 8 = 0)
    (h : zeroWordsLoop base off nWords s = .ok () t) :
    t.readU64 (base + k) = 0 := by
  unfold zeroWordsLoop at h
  split at h
  · rename_i hEq0
    have hZ : nWords.toNat = 0 := by
      have : nWords = 0 := beq_iff_eq.mp hEq0
      rw [this]
      rfl
    omega
  · rename_i hNe
    have hPos : 0 < nWords.toNat := by
      have : nWords ≠ 0 := fun e => hNe (by rw [e]
                                            rfl)
      have : nWords.toNat ≠ 0 := fun e => this (UInt64.toNat_inj.mp e)
      omega
    obtain ⟨_, s1, hW, hRec⟩ := (bind_ok_iff ..).mp h
    have hS1 := (storeU64_ok_iff ..).mp hW
    rw [hS1] at hRec
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hOff8 : (off + 8).toNat = off.toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hSub1 : (nWords - 1).toNat = nWords.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
    by_cases hEq : k = off
    · subst hEq
      have hAdd : (base + k).toNat = base.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
      have hRecEq := zeroWordsLoop_readU64_disj_aux (q := base + k) (by
        rw [hOff8, hSub1]
        omega) (by
        rw [hAdd]
        omega) (by
        rw [hAdd, hOff8]
        omega) hRec
      rw [hRecEq, readU64_writeU64_same']
    · have hNeNat : k.toNat ≠ off.toNat := fun e => hEq (UInt64.toNat_inj.mp e)
      exact zeroWordsLoop_readU64_zero_aux (by
        rw [hOff8, hSub1]
        omega) (by
        rw [hOff8]
        omega) (by
        rw [hOff8, hSub1]
        omega) (by
        rw [hOff8]
        omega) hRec
termination_by nWords.toNat
decreasing_by
  have : 0 < nWords.toNat := by
    have : nWords ≠ 0 := fun e => ‹¬ (nWords == 0) = true› (by rw [e]
                                                               rfl)
    have : nWords.toNat ≠ 0 := fun e => this (UInt64.toNat_inj.mp e)
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

theorem findOrAllocLegSlot_raw_facts {p key mid r : UInt64} {s t : SvmState}
    (hVp : SpanValid p PflOff.size) (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : findOrAllocLegSlot p key mid s = .ok r t) :
    (Leg.read t (legPtrAt p r)).rawBasis.toNat =
      if (Leg.read s (legPtrAt p r)).active = 0 then 0
      else (Leg.read s (legPtrAt p r)).rawBasis.toNat := by
  unfold findOrAllocLegSlot at h
  obtain ⟨ex, s1, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hS1, hFSpec⟩ := findLegLoop_spec p mid 0 ex s s1 hFind
  subst s1
  by_cases hLt : ex < MAX_LEGS
  · simp only [hLt, ↓reduceIte] at h
    obtain ⟨_, s2, hReq, hRet⟩ := (bind_ok_iff ..).mp h
    have hS2 : s2 = s := by
      unfold Leg.require_market at hReq
      exact ((requireKeyEq_ok_iff ..).mp hReq).2
    subst s2
    obtain ⟨hR, hT⟩ := (pure_ok_iff ..).mp hRet
    subst hR
    subst hT
    have hExLt : r.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt
    rcases hFSpec with ⟨_, _, hMat, _⟩ | ⟨hEq, _⟩
    · have hActNe : (Leg.read t (legPtrAt p r)).active ≠ 0 := hMat.1
      simp [hActNe]
    · rw [hEq] at hExLt
      exact absurd hExLt (Nat.lt_irrefl _)
  · simp only [hLt, ↓reduceIte] at h
    obtain ⟨em, s2, hEmpty, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hS2, hESpec⟩ := Percolator.Core.Kernels.Specs.findEmptySlotLoop_spec p 0 em s s2 hEmpty
    subst s2
    obtain ⟨hEmLt, h⟩ := bind_require_ok h
    have hEmHi : em < MAX_LEGS := of_decide_eq_true hEmLt
    have hEmAct0 : (Leg.read s (legPtrAt p em)).active = 0 := by
      have hEmN : em.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hEmHi
      rcases hESpec with ⟨_, _, hEq0, _⟩ | ⟨hEq, _⟩
      · exact hEq0
      · rw [hEq] at hEmN
        exact absurd hEmN (Nat.lt_irrefl _)
    obtain ⟨_, s3, hW1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s4, hW2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s5, hW3, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s6, hW4, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s7, hW5, h⟩ := (bind_ok_iff ..).mp h
    have hS7 := (storeU64_ok_iff ..).mp hW5
    obtain ⟨_, s8, hW6, h⟩ := (bind_ok_iff ..).mp h
    have hS8 := (storeU64_ok_iff ..).mp hW6
    obtain ⟨_, s9, hW7, h⟩ := (bind_ok_iff ..).mp h
    have hS9 := (storeU64_ok_iff ..).mp hW7
    obtain ⟨_, s10, hW8, h⟩ := (bind_ok_iff ..).mp h
    have hS10 := (storeU64_ok_iff ..).mp hW8
    obtain ⟨_, s11, hW9, h⟩ := (bind_ok_iff ..).mp h
    have hS11 := (storeU64_ok_iff ..).mp hW9
    obtain ⟨_, s12, hW10, h⟩ := (bind_ok_iff ..).mp h
    have hS12 := (storeU64_ok_iff ..).mp hW10
    obtain ⟨_, s13, hW11, hRet⟩ := (bind_ok_iff ..).mp h
    have hS13 := (storeU64_ok_iff ..).mp hW11
    obtain ⟨hR, hT⟩ := (pure_ok_iff ..).mp hRet
    subst hT
    rw [hR, hEmAct0]
    simp only [↓reduceIte]
    have hVl := legSpanValid hVp hEmHi
    have hSpRaw := sub_span_valid hVl (off := Leg.rawBasisOff) (len := 8) (by decide)
    have hSpEk := sub_span_valid hVl (off := Leg.entryKOff) (len := 8) (by decide)
    have hSpPnl := sub_span_valid hVl (off := Leg.posPnlOff) (len := 8) (by decide)
    have hSpMm := sub_span_valid hVl (off := Leg.cachedMmOff) (len := 8) (by decide)
    have hSpIm := sub_span_valid hVl (off := Leg.cachedImOff) (len := 8) (by decide)
    have hSpSl := sub_span_valid hVl (off := Leg.lastRefreshSlotOff) (len := 8) (by decide)
    have hSpLk := sub_span_valid hVl (off := Leg.lockedMmOff) (len := 8) (by decide)
    have hRawT : t.readU64 (legPtrAt p em + Leg.rawBasisOff) = 0 := by
      rw [hS13, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpLk.2) (Nat.le_of_lt hSpRaw.2)
        (off_disj Leg.lockedMmOff 8 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide))]
      rw [hS12, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpSl.2) (Nat.le_of_lt hSpRaw.2)
        (off_disj Leg.lastRefreshSlotOff 8 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide))]
      rw [hS11, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpIm.2) (Nat.le_of_lt hSpRaw.2)
        (off_disj Leg.cachedImOff 8 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide))]
      rw [hS10, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpMm.2) (Nat.le_of_lt hSpRaw.2)
        (off_disj Leg.cachedMmOff 8 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide))]
      rw [hS9, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpPnl.2) (Nat.le_of_lt hSpRaw.2)
        (off_disj Leg.posPnlOff 8 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide))]
      rw [hS8, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpEk.2) (Nat.le_of_lt hSpRaw.2)
        (off_disj Leg.entryKOff 8 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide))]
      rw [hS7, readU64_writeU64_same']
    change (t.readU64 (legPtrAt p em + Leg.rawBasisOff)).toNat = 0
    rw [hRawT]
    rfl

theorem creditLegRaw_post_facts {dData mData lData liqSlot rawAdd curSlot : UInt64} {side : UInt8}
    {s t : SvmState} (pfL : PFrame dData mData lData) (hi : liqSlot < MAX_LEGS)
    (hRoom : StackRoom s 64)
    (hSideOk : (Leg.read s (legPtrAt lData liqSlot)).side = SIDE_FLAT ∨
      (Leg.read s (legPtrAt lData liqSlot)).side = side)
    (hCr : creditLegRaw mData lData liqSlot side rawAdd curSlot s = .ok () t) :
    (Leg.read t (legPtrAt lData liqSlot)).active = (Leg.read s (legPtrAt lData liqSlot)).active ∧
    (Leg.read t (legPtrAt lData liqSlot)).side = side ∧
    (Leg.read t (legPtrAt lData liqSlot)).rawBasis.toNat =
      (Leg.read s (legPtrAt lData liqSlot)).rawBasis.toNat + rawAdd.toNat := by
  have hi8 : liqSlot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have hVl := legSpanValid pfL.vp hi
  have hSpAct := sub_span_valid hVl (off := Leg.activeOff) (len := 1) (by decide)
  have hSpSide := sub_span_valid hVl (off := Leg.sideOff) (len := 1) (by decide)
  have hSpRaw := sub_span_valid hVl (off := Leg.rawBasisOff) (len := 8) (by decide)
  have hSpEk := sub_span_valid hVl (off := Leg.entryKOff) (len := 8) (by decide)
  have hSpMktAct := sub_span_valid pfL.vm (off := Market.activeLegsOff) (len := 8) (by decide)
  unfold creditLegRaw at hCr
  obtain ⟨curSide, s1, h1, hCr⟩ := (bind_ok_iff ..).mp hCr
  obtain ⟨hCurSide, hS1⟩ := (loadU8_ok_iff ..).mp h1
  subst s1
  have hAfterFlat : ∃ sF,
      ((Leg.add_rawBasis (legPtrAt lData liqSlot) rawAdd >>= fun _ =>
        syncLegMargins mData lData liqSlot curSlot) sF = .ok () t) ∧
      sF.stackSp = s.stackSp ∧
      (Leg.read sF (legPtrAt lData liqSlot)).active = (Leg.read s (legPtrAt lData liqSlot)).active ∧
      (Leg.read sF (legPtrAt lData liqSlot)).side = side ∧
      (Leg.read sF (legPtrAt lData liqSlot)).rawBasis =
        (Leg.read s (legPtrAt lData liqSlot)).rawBasis := by
    by_cases hFl : (curSide == SIDE_FLAT) = true
    · simp only [hFl, ↓reduceIte] at hCr
      obtain ⟨_, s2, h2, hCr⟩ := (bind_ok_iff ..).mp hCr
      have hS2 := (storeU8_ok_iff ..).mp h2
      obtain ⟨kVal, s3, h3, hCr⟩ := (bind_ok_iff ..).mp hCr
      obtain ⟨_, hS3⟩ := (loadU64_ok_iff ..).mp h3
      subst s3
      obtain ⟨_, s4, h4, hCr⟩ := (bind_ok_iff ..).mp hCr
      have hS4 := (storeU64_ok_iff ..).mp h4
      obtain ⟨_, s5, h5, hCr⟩ := (bind_ok_iff ..).mp hCr
      obtain ⟨_, _, _, hS5⟩ := (addU64At_ok_iff ..).mp h5
      have hInL_notM (x : Ptr) (hx : inSpan (legPtrAt lData liqSlot) Leg.size x) :
          ¬ inSpanNat (mData + Market.activeLegsOff) 8 x := fun hM => by
        have hInL : inSpan lData PflOff.size x := by
          have hLp := legPtrAt_toNat pfL.vp hi
          have hPfl : PflOff.size.toNat = 976 := by decide
          have hLeg : Leg.size.toNat = 104 := by decide
          unfold inSpan at hx ⊢
          omega
        have hInM : inSpan mData Market.size x := by
          have h2 := pfL.vm.2
          have hFit : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat := by decide
          have hA : (mData + Market.activeLegsOff).toNat = mData.toNat + Market.activeLegsOff.toNat :=
            u64_add_toNat_noWrap (by omega)
          unfold inSpanNat at hM
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint pfL.mp hInL hInM
      have hDisjEkAct : (legPtrAt lData liqSlot + Leg.activeOff).toNat <
          (legPtrAt lData liqSlot + Leg.entryKOff).toNat ∨
          (legPtrAt lData liqSlot + Leg.entryKOff).toNat + 8 ≤
          (legPtrAt lData liqSlot + Leg.activeOff).toNat := by
        have hD := off_disj Leg.activeOff 1 Leg.entryKOff 8 hVl (by decide) (by decide) (by decide)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega
      have hDisjEkSide : (legPtrAt lData liqSlot + Leg.sideOff).toNat <
          (legPtrAt lData liqSlot + Leg.entryKOff).toNat ∨
          (legPtrAt lData liqSlot + Leg.entryKOff).toNat + 8 ≤
          (legPtrAt lData liqSlot + Leg.sideOff).toNat := by
        have hD := off_disj Leg.sideOff 1 Leg.entryKOff 8 hVl (by decide) (by decide) (by decide)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega
      have hActNeSide : legPtrAt lData liqSlot + Leg.activeOff ≠ legPtrAt lData liqSlot + Leg.sideOff := by
        intro hEq
        have hD := off_disj Leg.activeOff 1 Leg.sideOff 1 hVl (by decide) (by decide) (by decide)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hN := congrArg UInt64.toNat hEq
        omega
      have hAct5 : (Leg.read s5 (legPtrAt lData liqSlot)).active =
          (Leg.read s (legPtrAt lData liqSlot)).active := by
        change s5.readU8 (legPtrAt lData liqSlot + Leg.activeOff) = _
        have hNotM : ¬ inSpanNat (mData + Market.activeLegsOff) 8 (legPtrAt lData liqSlot + Leg.activeOff) :=
          hInL_notM _ (by
            have h0 : Leg.activeOff.toNat = 0 := rfl
            have hLeg : Leg.size.toNat = 104 := by decide
            unfold inSpan
            rw [UInt64.add_zero]
            omega)
        rw [hS5, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpMktAct.2) (by
          unfold inSpanNat at hNotM
          omega)]
        rw [hS4, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpEk.2) hDisjEkAct]
        rw [hS2, readU8_writeU8_ne _ _ _ _ hActNeSide]
        rfl
      have hSide5 : (Leg.read s5 (legPtrAt lData liqSlot)).side = side := by
        change s5.readU8 (legPtrAt lData liqSlot + Leg.sideOff) = _
        have hNotM : ¬ inSpanNat (mData + Market.activeLegsOff) 8 (legPtrAt lData liqSlot + Leg.sideOff) :=
          hInL_notM _ (by
            have h1 : Leg.sideOff.toNat = 1 := rfl
            have hLeg : Leg.size.toNat = 104 := by decide
            have h2 := hVl.2
            have hA : (legPtrAt lData liqSlot + Leg.sideOff).toNat = (legPtrAt lData liqSlot).toNat + 1 :=
              u64_add_toNat_noWrap (by omega)
            unfold inSpan
            omega)
        rw [hS5, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpMktAct.2) (by
          unfold inSpanNat at hNotM
          omega)]
        rw [hS4, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpEk.2) hDisjEkSide]
        rw [hS2, readU8_writeU8_same]
      have hRaw5 : (Leg.read s5 (legPtrAt lData liqSlot)).rawBasis =
          (Leg.read s (legPtrAt lData liqSlot)).rawBasis := by
        change s5.readU64 (legPtrAt lData liqSlot + Leg.rawBasisOff) = _
        have hMktDisjRaw : spansDisjoint (mData + Market.activeLegsOff) 8
            (legPtrAt lData liqSlot + Leg.rawBasisOff) 8 := by
          have hSpL : inSpan lData PflOff.size (legPtrAt lData liqSlot + Leg.rawBasisOff) := by
            have hLp := legPtrAt_toNat pfL.vp hi
            have hPfl : PflOff.size.toNat = 976 := by decide
            have h48 : Leg.rawBasisOff.toNat = 48 := rfl
            have hLeg : Leg.size.toNat = 104 := by decide
            have h2 := hVl.2
            have hA : (legPtrAt lData liqSlot + Leg.rawBasisOff).toNat = (legPtrAt lData liqSlot).toNat + 48 :=
              u64_add_toNat_noWrap (by omega)
            unfold inSpan
            omega
          have hDisjML := pfL.mp
          have hFitM : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat := by decide
          have hA : (mData + Market.activeLegsOff).toNat = mData.toNat + Market.activeLegsOff.toNat :=
            u64_add_toNat_noWrap (by
              have := pfL.vm.2
              omega)
          have hLp := legPtrAt_toNat pfL.vp hi
          have h48 : Leg.rawBasisOff.toNat = 48 := rfl
          have hLeg : Leg.size.toNat = 104 := by decide
          have hPfl : PflOff.size.toNat = 976 := by decide
          have hA2 : (legPtrAt lData liqSlot + Leg.rawBasisOff).toNat = (legPtrAt lData liqSlot).toNat + 48 :=
            u64_add_toNat_noWrap (by
              have := hVl.2
              omega)
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rcases hDisjML with h1 | h2
          · left
            omega
          · right
            omega
        rw [hS5, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpMktAct.2)
          (Nat.le_of_lt hSpRaw.2) hMktDisjRaw]
        rw [hS4, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpEk.2)
          (Nat.le_of_lt hSpRaw.2) (off_disj Leg.entryKOff 8 Leg.rawBasisOff 8 hVl
            (by decide) (by decide) (by decide))]
        rw [hS2]
        exact readU64_eq_of_mem_agree (Nat.le_of_lt hSpRaw.2) fun x hx =>
          readU8_writeU8_ne _ _ _ _ fun hEq => by
            have hD := off_disj Leg.sideOff 1 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide)
            have h1 : (1 : UInt64).toNat = 1 := rfl
            have h8 : (8 : UInt64).toNat = 8 := rfl
            unfold inSpanNat at hx
            rw [hEq] at hx
            omega
      exact ⟨s5, hCr, by
        rw [hS5, hS4, hS2]
        rfl, hAct5, hSide5, hRaw5⟩
    · simp only [hFl] at hCr
      have hNotFlat : (Leg.read s (legPtrAt lData liqSlot)).side ≠ SIDE_FLAT := by
        intro hEq
        rw [hCurSide] at hFl
        exact hFl (beq_iff_eq.mpr hEq)
      exact ⟨s, hCr, rfl, rfl, hSideOk.resolve_left hNotFlat, rfl⟩
  obtain ⟨sF, hCr, hSpF, hActF, hSideF, hRawF⟩ := hAfterFlat
  obtain ⟨rNew, sAdd, hAdd, hSync⟩ := (bind_ok_iff ..).mp hCr
  obtain ⟨hNoWrap, hREq, hRNat, hSAdd⟩ := (addU64At_ok_iff ..).mp hAdd
  have hActAdd : (Leg.read sAdd (legPtrAt lData liqSlot)).active =
      (Leg.read s (legPtrAt lData liqSlot)).active := by
    rw [← hActF]
    change sAdd.readU8 (legPtrAt lData liqSlot + Leg.activeOff) = _
    have hD := off_disj Leg.activeOff 1 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hSAdd, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpRaw.2) (by omega)]
    rfl
  have hSideAdd : (Leg.read sAdd (legPtrAt lData liqSlot)).side = side := by
    rw [← hSideF]
    change sAdd.readU8 (legPtrAt lData liqSlot + Leg.sideOff) = _
    have hD := off_disj Leg.sideOff 1 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hSAdd, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpRaw.2) (by omega)]
    rfl
  have hRawAdd : (Leg.read sAdd (legPtrAt lData liqSlot)).rawBasis.toNat =
      (Leg.read s (legPtrAt lData liqSlot)).rawBasis.toNat + rawAdd.toNat := by
    change (sAdd.readU64 (legPtrAt lData liqSlot + Leg.rawBasisOff)).toNat = _
    rw [hSAdd, readU64_writeU64_same', hRNat]
    change (Leg.read sF (legPtrAt lData liqSlot)).rawBasis.toNat + rawAdd.toNat = _
    rw [hRawF]
  have hRoomAdd : StackRoom sAdd 40 := by
    have hSp : sAdd.stackSp = s.stackSp := by
      rw [hSAdd]
      exact hSpF
    exact ⟨by rw [hSp]
              have := hRoom.1
              omega,
           by rw [hSp]
              exact hRoom.2⟩
  obtain ⟨_, _, _, _, hCtxSync, _, _, _, _⟩ :=
    syncLegMargins_spec pfL hi8 curSlot sAdd t rfl rfl rfl rfl hRoomAdd hSync
  rw [hCtxSync.rl]
  exact ⟨hActAdd, hSideAdd, hRawAdd⟩

theorem debitLegRaw_cap_pnl_mm {dData mData fData slotIdx rawSub curSlot : UInt64}
    {s t : SvmState} (pf : PFrame dData mData fData) (hi : slotIdx < MAX_LEGS)
    (hRoom : StackRoom s 64)
    (hDeb : debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () t) :
    (PortfolioHeader.read t fData).capital.toNat +
      (Leg.read t (legPtrAt fData slotIdx)).lockedMm.toNat =
      (PortfolioHeader.read s fData).capital.toNat +
      (Leg.read s (legPtrAt fData slotIdx)).lockedMm.toNat ∧
    (Leg.read t (legPtrAt fData slotIdx)).posPnl =
      (Leg.read s (legPtrAt fData slotIdx)).posPnl ∧
    (0 < (Leg.read t (legPtrAt fData slotIdx)).rawBasis →
      (Leg.read t (legPtrAt fData slotIdx)).cachedMm.toNat =
        newMarginNat { Leg.read s (legPtrAt fData slotIdx) with
          rawBasis := (Leg.read s (legPtrAt fData slotIdx)).rawBasis - rawSub }
          (Market.read s mData) (Market.read s mData).mmBps) := by
  have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have hVl := legSpanValid pf.vp hi
  unfold debitLegRaw at hDeb
  obtain ⟨r0, s1, h1, hDeb⟩ := (bind_ok_iff ..).mp hDeb
  obtain ⟨hR0, hS1⟩ := (loadU64_ok_iff ..).mp h1
  subst s1
  obtain ⟨_, s2, h2, hDeb⟩ := (bind_ok_iff ..).mp hDeb
  have hS2 := (storeU64_ok_iff ..).mp h2
  have hAfterFlat : ∃ sF,
      syncLegMargins mData fData slotIdx curSlot sF = .ok () t ∧
      sF.stackSp = s.stackSp ∧
      (PortfolioHeader.read sF fData) = PortfolioHeader.read s fData ∧
      (Leg.read sF (legPtrAt fData slotIdx)).lockedMm =
        (Leg.read s (legPtrAt fData slotIdx)).lockedMm ∧
      (Leg.read sF (legPtrAt fData slotIdx)).posPnl =
        (Leg.read s (legPtrAt fData slotIdx)).posPnl ∧
      (Leg.read sF (legPtrAt fData slotIdx)).rawBasis = r0 - rawSub ∧
      (r0 - rawSub ≠ 0 →
        Leg.read sF (legPtrAt fData slotIdx) =
          { Leg.read s (legPtrAt fData slotIdx) with rawBasis := r0 - rawSub } ∧
        Market.read sF mData = Market.read s mData) := by
    have hLeg2 := Leg.read_after_set_rawBasis (legPtrAt fData slotIdx) (r0 - rawSub) s s2 hVl h2
    have hPfl2 : PortfolioHeader.read s2 fData = PortfolioHeader.read s fData := by
      refine PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid pf.vp) fun x hx => ?_
      have hInL : inSpan (legPtrAt fData slotIdx) Leg.size (legPtrAt fData slotIdx + Leg.rawBasisOff) := by
        have h48 : Leg.rawBasisOff.toNat = 48 := rfl
        have hLeg : Leg.size.toNat = 104 := by decide
        have h2 := hVl.2
        have hA : (legPtrAt fData slotIdx + Leg.rawBasisOff).toNat = (legPtrAt fData slotIdx).toNat + 48 :=
          u64_add_toNat_noWrap (by omega)
        unfold inSpan
        omega
      have hLp := legPtrAt_toNat pf.vp hi
      have h48 : Leg.rawBasisOff.toNat = 48 := rfl
      have hLeg : Leg.size.toNat = 104 := by decide
      have hHdr : PortfolioHeader.size.toNat = 144 := by decide
      have h2 := hVl.2
      have hA : (legPtrAt fData slotIdx + Leg.rawBasisOff).toNat = (legPtrAt fData slotIdx).toNat + 48 :=
        u64_add_toNat_noWrap (by omega)
      have hSpRaw := sub_span_valid hVl (off := Leg.rawBasisOff) (len := 8) (by decide)
      symm
      change s2.readU8 x = s.readU8 x
      rw [hS2, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpRaw.2) (by
        unfold inSpan at hx
        omega)]
    have hMkt2 : Market.read s2 mData = Market.read s mData := by
      refine Market.read_eq_of_mem_agree pf.vm fun x hx => ?_
      have hSpRaw := sub_span_valid hVl (off := Leg.rawBasisOff) (len := 8) (by decide)
      have hNotM : ¬ inSpanNat (legPtrAt fData slotIdx + Leg.rawBasisOff) 8 x := fun hR => by
        have hInP : inSpan fData PflOff.size x := by
          have hLp := legPtrAt_toNat pf.vp hi
          have hPfl : PflOff.size.toNat = 976 := by decide
          have h48 : Leg.rawBasisOff.toNat = 48 := rfl
          have hLeg : Leg.size.toNat = 104 := by decide
          have h2 := hVl.2
          have hA : (legPtrAt fData slotIdx + Leg.rawBasisOff).toNat = (legPtrAt fData slotIdx).toNat + 48 :=
            u64_add_toNat_noWrap (by omega)
          unfold inSpanNat at hR
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint pf.mp hInP hx
      symm
      change s2.readU8 x = s.readU8 x
      rw [hS2, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpRaw.2) (by
        unfold inSpanNat at hNotM
        omega)]
    by_cases hZ : (r0 - rawSub == 0) = true
    · simp only [hZ, ↓reduceIte] at hDeb
      obtain ⟨_, s3, h3, hDeb⟩ := (bind_ok_iff ..).mp hDeb
      have hS3 := (storeU8_ok_iff ..).mp h3
      obtain ⟨_, s4, h4, hDeb⟩ := (bind_ok_iff ..).mp hDeb
      obtain ⟨_, _, _, hS4⟩ := (subU64At_ok_iff ..).mp h4
      have hLeg3 := Leg.read_after_set_side (legPtrAt fData slotIdx) SIDE_FLAT s2 s3 hVl h3
      have hPfl3 : PortfolioHeader.read s3 fData = PortfolioHeader.read s2 fData := by
        refine PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid pf.vp) fun x hx => ?_
        have hLp := legPtrAt_toNat pf.vp hi
        have h1 : Leg.sideOff.toNat = 1 := rfl
        have hLeg : Leg.size.toNat = 104 := by decide
        have hHdr : PortfolioHeader.size.toNat = 144 := by decide
        have h2 := hVl.2
        have hA : (legPtrAt fData slotIdx + Leg.sideOff).toNat = (legPtrAt fData slotIdx).toNat + 1 :=
          u64_add_toNat_noWrap (by omega)
        symm
        change s3.readU8 x = s2.readU8 x
        rw [hS3, readU8_writeU8_ne _ _ _ _ (by
          intro hEq
          unfold inSpan at hx
          have hN := congrArg UInt64.toNat hEq
          omega)]
      have hSpMktAct := sub_span_valid pf.vm (off := Market.activeLegsOff) (len := 8) (by decide)
      have hPfl4 : PortfolioHeader.read s4 fData = PortfolioHeader.read s3 fData := by
        refine PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid pf.vp) fun x hx => ?_
        have hInP : inSpan fData PflOff.size x := by
          unfold inSpan at hx ⊢
          have : PortfolioHeader.size.toNat = 144 := by decide
          have : PflOff.size.toNat = 976 := by decide
          omega
        have hNotM : ¬ inSpanNat (mData + Market.activeLegsOff) 8 x := fun hM => by
          have hInM : inSpan mData Market.size x := by
            have h2 := pf.vm.2
            have hFit : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat := by decide
            have hA : (mData + Market.activeLegsOff).toNat = mData.toNat + Market.activeLegsOff.toNat :=
              u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hM
            unfold inSpan
            omega
          exact not_inSpan_of_spansDisjoint pf.mp hInP hInM
        symm
        change s4.readU8 x = s3.readU8 x
        rw [hS4, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpMktAct.2) (by
          unfold inSpanNat at hNotM
          omega)]
      have hLeg4 : Leg.read s4 (legPtrAt fData slotIdx) = Leg.read s3 (legPtrAt fData slotIdx) := by
        refine Leg.read_eq_of_mem_agree hVl fun x hx => ?_
        have hInP : inSpan fData PflOff.size x := by
          have hLp := legPtrAt_toNat pf.vp hi
          have hPfl : PflOff.size.toNat = 976 := by decide
          have hLeg : Leg.size.toNat = 104 := by decide
          unfold inSpan at hx ⊢
          omega
        have hNotM : ¬ inSpanNat (mData + Market.activeLegsOff) 8 x := fun hM => by
          have hInM : inSpan mData Market.size x := by
            have h2 := pf.vm.2
            have hFit : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat := by decide
            have hA : (mData + Market.activeLegsOff).toNat = mData.toNat + Market.activeLegsOff.toNat :=
              u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hM
            unfold inSpan
            omega
          exact not_inSpan_of_spansDisjoint pf.mp hInP hInM
        symm
        change s4.readU8 x = s3.readU8 x
        rw [hS4, readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpMktAct.2) (by
          unfold inSpanNat at hNotM
          omega)]
      have hEq0 : r0 - rawSub = 0 := beq_iff_eq.mp hZ
      refine ⟨s4, hDeb, by
        rw [hS4, hS3, hS2]
        rfl, hPfl4.trans (hPfl3.trans hPfl2), ?_, ?_, ?_,
        fun hNe => absurd hEq0 hNe⟩
      · rw [hLeg4, hLeg3.1, hLeg2.1]
      · rw [hLeg4, hLeg3.1, hLeg2.1]
      · rw [hLeg4, hLeg3.1, hLeg2.1]
    · simp only [hZ] at hDeb
      refine ⟨s2, hDeb, by
        rw [hS2]
        rfl, hPfl2, by rw [hLeg2.1], by rw [hLeg2.1], by rw [hLeg2.1],
        fun _ => ⟨hLeg2.1, hMkt2⟩⟩
  obtain ⟨sF, hSync, hSpF, hPflF, hLkF, hPnlF, hRawF, hNzF⟩ := hAfterFlat
  have hRoomF : StackRoom sF 40 := ⟨by rw [hSpF]
                                       have := hRoom.1
                                       omega,
                                    by rw [hSpF]
                                       exact hRoom.2⟩
  obtain ⟨newMm, _, hNm, _, hCtxSync, hLockFacts, _, _, _⟩ :=
    syncLegMargins_spec pf hi8 curSlot sF t rfl rfl rfl rfl hRoomF hSync
  rw [hCtxSync.rh, hCtxSync.rl]
  refine ⟨?_, hPnlF, ?_⟩
  · dsimp only
    have h1 := hLockFacts.1
    have h2 := hLockFacts.2
    rw [hPflF, hLkF] at h1 h2 ⊢
    omega
  · intro hPos
    dsimp only at hPos ⊢
    have hNe : r0 - rawSub ≠ 0 := by
      intro h0
      rw [hRawF, h0] at hPos
      exact absurd hPos (by decide)
    obtain ⟨hLegF, hMktF⟩ := hNzF hNe
    rw [hNm, hLegF, hMktF]
    change newMarginNat { Leg.read s (legPtrAt fData slotIdx) with rawBasis := r0 - rawSub }
      (Market.read s mData) (Market.read s mData).mmBps =
      newMarginNat { Leg.read s (legPtrAt fData slotIdx) with
        rawBasis := (Leg.read s (legPtrAt fData slotIdx)).rawBasis - rawSub }
      (Market.read s mData) (Market.read s mData).mmBps
    rw [hR0]
    rfl

theorem freeLegIfEmpty_cap_lock_eq {fData slotIdx : UInt64} {s t : SvmState}
    (hVp : SpanValid fData PflOff.size) (hi : slotIdx < MAX_LEGS)
    (hFree : freeLegIfEmpty fData slotIdx s = .ok () t) :
    (PortfolioHeader.read t fData).capital = (PortfolioHeader.read s fData).capital ∧
    (Leg.read t (legPtrAt fData slotIdx)).lockedMm =
      (Leg.read s (legPtrAt fData slotIdx)).lockedMm := by
  unfold freeLegIfEmpty at hFree
  obtain ⟨act, s1, h1, hFree⟩ := (bind_ok_iff ..).mp hFree
  obtain ⟨_, hS1⟩ := (loadU8_ok_iff ..).mp h1
  subst s1
  by_cases hAct : (act != 0) = true
  · simp only [hAct, ↓reduceIte] at hFree
    obtain ⟨_, s2, h2, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨_, hS2⟩ := (loadU8_ok_iff ..).mp h2
    subst s2
    obtain ⟨_, s3, h3, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨_, hS3⟩ := (loadU64_ok_iff ..).mp h3
    subst s3
    obtain ⟨_, s4, h4, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨_, hS4⟩ := (loadU64_ok_iff ..).mp h4
    subst s4
    obtain ⟨lk, s5, h5, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨hLkEq, hS5⟩ := (loadU64_ok_iff ..).mp h5
    subst s5
    split at hFree
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      have hLk0 : (Leg.read s (legPtrAt fData slotIdx)).lockedMm = 0 := hLkEq.symm.trans hCond.2
      have hVl := legSpanValid hVp hi
      have hNW : (legPtrAt fData slotIdx).toNat + (0 : UInt64).toNat + (Leg.size >>> 3).toNat * 8 < 2 ^ 64 := by
        have hEnd := hVl.2
        have hLeg : Leg.size.toNat = 104 := by decide
        have hShr : (Leg.size >>> 3).toNat = 13 := by decide
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega
      have hLp := legPtrAt_toNat hVp hi
      have hCapEq : (PortfolioHeader.read t fData).capital = (PortfolioHeader.read s fData).capital := by
        change t.readU64 (fData + PortfolioHeader.capitalOff) = s.readU64 (fData + PortfolioHeader.capitalOff)
        have h88 : PortfolioHeader.capitalOff.toNat = 88 := rfl
        have hPfl : PflOff.size.toNat = 976 := by decide
        have h2 := hVp.2
        have hA : (fData + PortfolioHeader.capitalOff).toNat = fData.toNat + 88 :=
          u64_add_toNat_noWrap (by omega)
        exact zeroWordsLoop_readU64_disj_aux hNW (by omega) (by
          have h0 : (0 : UInt64).toNat = 0 := rfl
          omega) hFree
      have hLkT : (Leg.read t (legPtrAt fData slotIdx)).lockedMm = 0 :=
        zeroWordsLoop_readU64_zero_aux hNW (by decide) (by decide) (by decide) hFree
      exact ⟨hCapEq, hLkT.trans hLk0.symm⟩
    · rw [((pure_ok_iff ..).mp hFree).2]
      exact ⟨rfl, rfl⟩
  · simp only [hAct] at hFree
    rw [((pure_ok_iff ..).mp hFree).2]
    exact ⟨rfl, rfl⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
