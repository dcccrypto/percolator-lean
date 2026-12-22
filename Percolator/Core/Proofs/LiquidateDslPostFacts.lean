import Percolator.Core.Proofs.LiquidateDslSettleFacts
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslPostFacts

Post-debit and `freeLegIfEmpty` leg/header preservation, Mode 0 closed-leg zeroing,
and `legAt` byte-readback helpers for Op 12 (`IxOp.liquidate`, `Impl.handleLiquidateDsl`).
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
  (PFrame Ctx legLayout syncLegMargins_spec lockRebal minU
   storeU64_sp storeU8_sp zeroWordsLoop_eq newMarginNat effNat)
open Percolator.Core.Proofs.LiqHelpers

/-! ### 1. `legAt` Byte-Readback Helper -/

theorem legAt_eq_legRead {s : SvmState} {p : Ptr} {d : ByteArray}
    (hVp : SpanValid p PflOff.size) (hSz : d.size = PflOff.size.toNat)
    (h1 : ∀ i < d.size, byteArrayRead d i = s.mem (p + UInt64.ofNat i))
    {j : Nat} (hj : j < 8) :
    legAt d j = Leg.read s (legPtrAt p (UInt64.ofNat j)) := by
  let codec : TypedStructCodec Leg := svm_codec Leg
  have hPfl : PflOff.size.toNat = 976 := by decide
  have hLeg : codec.size.toNat = 104 := by decide
  have hEnd : p.toNat + PflOff.size.toNat < 2 ^ 64 := hVp.2
  have hPtrEq : legPtrAt p (UInt64.ofNat j) = p + UInt64.ofNat (144 + j * 104) := by
    have hjN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
      change j < 2 ^ 64
      omega)
    change p + (144 : UInt64) + UInt64.ofNat j * (104 : UInt64) = p + UInt64.ofNat (144 + j * 104)
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have hMul : (UInt64.ofNat j * (104 : UInt64)).toNat = j * 104 := by
      rw [UInt64.toNat_mul, hjN, h104, Nat.mod_eq_of_lt (by
        change j * 104 < 2 ^ 64
        omega)]
    rw [UInt64.toNat_add, h144, hMul, Nat.mod_eq_of_lt (by
      change 144 + j * 104 < 2 ^ 64
      omega), UInt64.toNat_ofNat_of_lt' (by
      change 144 + j * 104 < 2 ^ 64
      omega)]
  have hPtr := u64_add_ofNat_toNat_noWrap (a := p) (k := 144 + j * 104) (by omega)
  change Leg.readBytes (sliceBytes d (144 + j * 104) Leg.size.toNat) =
    Leg.read s (legPtrAt p (UInt64.ofNat j))
  rw [hPtrEq]
  have hLegSpan : SpanValid (p + UInt64.ofNat (144 + j * 104)) codec.size := by
    refine ⟨?_, ?_⟩
    · rw [hPtr]
      have := hVp.1
      omega
    · rw [hPtr]
      omega
  apply codec.readBytes_eq hLegSpan
  intro k hk
  have hIdx : 144 + j * 104 + k < d.size := by omega
  rw [byteArrayRead_sliceBytes _ _ _ _ hk, h1 _ hIdx]
  congr 1
  apply UInt64.toNat_inj.mp
  have hK := u64_add_ofNat_toNat_noWrap (a := p + UInt64.ofNat (144 + j * 104)) (k := k) (by omega)
  have hAll := u64_add_ofNat_toNat_noWrap (a := p) (k := 144 + j * 104 + k) (by omega)
  omega

/-! ### 2. `zeroWordsLoop` & `freeLegIfEmpty` Exact Leg/Header Preservation -/

private theorem writeU64_zero_mem {s : SvmState} {p x : Ptr}
    (hNoWrap : p.toNat + 8 < 2 ^ 64)
    (hLo : p.toNat ≤ x.toNat) (hHi : x.toNat < p.toNat + 8) :
    (s.writeU64 p 0).mem x = 0 := by
  have hEq : x = p ∨ x = p + 1 ∨ x = p + 2 ∨ x = p + 3 ∨
      x = p + 4 ∨ x = p + 4 + 1 ∨ x = p + 4 + 2 ∨ x = p + 4 + 3 := by
    have hd : x.toNat - p.toNat < 8 := by omega
    have hK (k : Nat) (hk : x.toNat = p.toNat + k) (hk8 : k < 8) :
        x = p + UInt64.ofNat k := by
      apply UInt64.toNat_inj.mp
      have hKn : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by
        change k < 2 ^ 64
        omega)
      rw [UInt64.toNat_add, hKn, Nat.mod_eq_of_lt (by omega)]
      exact hk
    have hD0 : x.toNat = p.toNat ∨ x.toNat = p.toNat + 1 ∨ x.toNat = p.toNat + 2 ∨
        x.toNat = p.toNat + 3 ∨ x.toNat = p.toNat + 4 ∨ x.toNat = p.toNat + 5 ∨
        x.toNat = p.toNat + 6 ∨ x.toNat = p.toNat + 7 := by omega
    rcases hD0 with h | h | h | h | h | h | h | h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (Or.inl (hK 1 h (by decide)))
    · exact Or.inr (Or.inr (Or.inl (hK 2 h (by decide))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hK 3 h (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hK 4 h (by decide))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [UInt64.add_assoc]
        exact hK 5 h (by decide)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [UInt64.add_assoc]
        exact hK 6 h (by decide))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        rw [UInt64.add_assoc]
        exact hK 7 h (by decide))))))))
  have hWr : (s.writeU64 p 0).mem x =
      if x = p + 4 + 3 then 0 else if x = p + 4 + 2 then 0 else if x = p + 4 + 1 then 0 else
      if x = p + 4 then 0 else if x = p + 3 then 0 else if x = p + 2 then 0 else
      if x = p + 1 then 0 else if x = p then 0 else s.mem x := by
    simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    simp [UInt64.add_assoc]
  rw [hWr]
  have hIf0 {P : Prop} [Decidable P] {a : UInt8} (ha : a = 0) : (if P then (0 : UInt8) else a) = 0 := by
    by_cases hP : P
    · simp [hP]
    · simp [hP, ha]
  rcases hEq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hIf0 (hIf0 (hIf0 (hIf0 (hIf0 (hIf0 (hIf0 (by simp)))))))
  · exact hIf0 (hIf0 (hIf0 (hIf0 (hIf0 (hIf0 (by simp))))))
  · exact hIf0 (hIf0 (hIf0 (hIf0 (hIf0 (by simp)))))
  · exact hIf0 (hIf0 (hIf0 (hIf0 (by simp))))
  · exact hIf0 (hIf0 (hIf0 (by simp)))
  · exact hIf0 (hIf0 (by simp))
  · exact hIf0 (by simp)
  · simp

private theorem zeroWordsLoop_mem {base : Ptr} {off n : UInt64} {s t : SvmState}
    (hFit : base.toNat + off.toNat + n.toNat * 8 < 2 ^ 64)
    (h : zeroWordsLoop base off n s = .ok () t) :
    (∀ x, ¬ (base.toNat + off.toNat ≤ x.toNat ∧ x.toNat < base.toNat + off.toNat + n.toNat * 8) →
      t.mem x = s.mem x) ∧
    (∀ x, base.toNat + off.toNat ≤ x.toNat → x.toNat < base.toNat + off.toNat + n.toNat * 8 →
      t.mem x = 0) := by
  induction hn : n.toNat generalizing off n s with
  | zero =>
    have hN0 : n = 0 := UInt64.toNat_inj.mp hn
    subst hN0
    rw [zeroWordsLoop] at h
    simp only [beq_self_eq_true, ↓reduceDIte] at h
    obtain ⟨_, hEq⟩ := (pure_ok_iff ..).mp h
    subst hEq
    exact ⟨fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ m ih =>
    have hNe0 : (n == 0) = false := by
      apply beq_false_of_ne
      intro h0
      rw [h0] at hn
      exact Nat.noConfusion hn
    rw [zeroWordsLoop] at h
    simp only [hNe0, Bool.false_eq_true, ↓reduceDIte] at h
    obtain ⟨_, s1, hWr, hRest⟩ := (bind_ok_iff ..).mp h
    have hS1 : s1 = s.writeU64 (base + off) 0 := (storeU64_ok_iff ..).mp hWr
    subst hS1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hOff8 : (off + 8).toNat = off.toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hNm1 : (n - 1).toNat = m := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hn, h1]
      omega
    have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    obtain ⟨hOut, hIn⟩ := ih (off := off + 8) (n := n - 1) (s := s.writeU64 (base + off) 0)
      (by omega) hRest hNm1
    constructor
    · intro x hNot
      have hRestEq := hOut x (by omega)
      rw [hRestEq]
      exact readU8_writeU64_disj s (base + off) x 0 (by omega) (by omega)
    · intro x hLo hHi
      by_cases hLt8 : x.toNat < base.toNat + off.toNat + 8
      · have hRestEq := hOut x (by omega)
        rw [hRestEq]
        exact writeU64_zero_mem (by omega) (by omega) (by omega)
      · exact hIn x (by omega) (by omega)

theorem freeLegIfEmpty_liq_post {p : Ptr} {slotIdx : UInt64} {s t : SvmState}
    (hVp : SpanValid p PflOff.size) (hi : slotIdx < MAX_LEGS)
    (hFree : freeLegIfEmpty p slotIdx s = .ok () t) :
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    (∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
      Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k)) ∧
    ((Leg.read s (legPtrAt p slotIdx)).side = SIDE_FLAT →
      (Leg.read s (legPtrAt p slotIdx)).rawBasis = 0 →
      (Leg.read s (legPtrAt p slotIdx)).posPnl = 0 →
      (Leg.read s (legPtrAt p slotIdx)).lockedMm = 0 →
      (Leg.read t (legPtrAt p slotIdx)).active = 0 ∧
      (Leg.read t (legPtrAt p slotIdx)).side = SIDE_FLAT ∧
      (Leg.read t (legPtrAt p slotIdx)).rawBasis = 0) ∧
    ((Leg.read t (legPtrAt p slotIdx)).active ≠ 0 →
      (Leg.read t (legPtrAt p slotIdx)).side ≠ SIDE_FLAT →
      Leg.read t (legPtrAt p slotIdx) = Leg.read s (legPtrAt p slotIdx)) := by
  have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have hVl := legSpanValid hVp hi
  have hLp := legPtrAt_toNat hVp hi
  have hPfl : PflOff.size.toNat = 976 := by decide
  have hLeg : Leg.size.toNat = 104 := by decide
  have hHdr : PortfolioHeader.size.toNat = 144 := by decide
  unfold freeLegIfEmpty at hFree
  obtain ⟨act, s1, h1, hFree⟩ := (bind_ok_iff ..).mp hFree
  obtain ⟨hAct, hS1⟩ := (loadU8_ok_iff ..).mp h1
  subst s1
  by_cases hActNz : (act != 0) = true
  · simp only [hActNz, ↓reduceIte] at hFree
    obtain ⟨sd, s2, h2, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨hSd, hS2⟩ := (loadU8_ok_iff ..).mp h2
    subst s2
    obtain ⟨rb, s3, h3, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨hRb, hS3⟩ := (loadU64_ok_iff ..).mp h3
    subst s3
    obtain ⟨pn, s4, h4, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨hPn, hS4⟩ := (loadU64_ok_iff ..).mp h4
    subst s4
    obtain ⟨lk, s5, h5, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨hLk, hS5⟩ := (loadU64_ok_iff ..).mp h5
    subst s5
    by_cases hCond : (sd == SIDE_FLAT && rb == 0 && pn == 0 && lk == 0) = true
    · simp only [hCond, ↓reduceIte] at hFree
      have h13 : (Leg.size >>> 3).toNat = 13 := by decide
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hFit : (legPtrAt p slotIdx).toNat + (0 : UInt64).toNat + (Leg.size >>> 3).toNat * 8 < 2 ^ 64 := by
        have := hVl.2
        omega
      obtain ⟨hOut, hIn⟩ := zeroWordsLoop_mem hFit hFree
      have hHdrEq : PortfolioHeader.read t p = PortfolioHeader.read s p :=
        PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hVp) fun x hx => by
          unfold inSpan at hx
          exact (hOut x (by omega)).symm
      have hOthEq : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
          Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k) := fun k hk hNe => by
        have hkLt : k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hk
        have hLkP := legPtrAt_toNat hVp hkLt
        have hNeN : k.toNat ≠ slotIdx.toNat := fun e => hNe (UInt64.toNat_inj.mp e)
        exact Leg.read_eq_of_mem_agree (legSpanValid hVp hkLt) fun x hx => by
          unfold inSpan at hx
          exact (hOut x (by omega)).symm
      have hAct0 : (Leg.read t (legPtrAt p slotIdx)).active = 0 := by
        change t.mem (legPtrAt p slotIdx + Leg.activeOff) = 0
        have hOff0 : Leg.activeOff = 0 := rfl
        rw [hOff0, UInt64.add_zero]
        exact hIn (legPtrAt p slotIdx) (by omega) (by omega)
      have hSide0 : (Leg.read t (legPtrAt p slotIdx)).side = SIDE_FLAT := by
        change t.mem (legPtrAt p slotIdx + Leg.sideOff) = 0
        have hOff1 : Leg.sideOff.toNat = 1 := rfl
        have hA1 : (legPtrAt p slotIdx + Leg.sideOff).toNat = (legPtrAt p slotIdx).toNat + 1 :=
          u64_add_toNat_noWrap (by omega)
        exact hIn _ (by omega) (by omega)
      have hRaw0 : (Leg.read t (legPtrAt p slotIdx)).rawBasis = 0 := by
        change t.readU64 (legPtrAt p slotIdx + Leg.rawBasisOff) = 0
        have h48 : Leg.rawBasisOff.toNat = 48 := rfl
        have hA48 : (legPtrAt p slotIdx + Leg.rawBasisOff).toNat = (legPtrAt p slotIdx).toNat + 48 :=
          u64_add_toNat_noWrap (by omega)
        have hZ : ∀ i : Nat, i < 8 → t.mem (legPtrAt p slotIdx + Leg.rawBasisOff + UInt64.ofNat i) = 0 := by
          intro i hi8'
          have hAi : (legPtrAt p slotIdx + Leg.rawBasisOff + UInt64.ofNat i).toNat =
              (legPtrAt p slotIdx).toNat + 48 + i := by
            have hIn : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by
              change i < 2 ^ 64
              omega)
            rw [UInt64.toNat_add, hA48, hIn, Nat.mod_eq_of_lt (by omega)]
          exact hIn _ (by omega) (by omega)
        have h0' : t.mem (legPtrAt p slotIdx + Leg.rawBasisOff) = 0 := by
          have := hZ 0 (by decide)
          change t.mem (legPtrAt p slotIdx + Leg.rawBasisOff + 0) = 0 at this
          rwa [UInt64.add_zero] at this
        have h1' : t.mem (legPtrAt p slotIdx + Leg.rawBasisOff + 1) = 0 := hZ 1 (by decide)
        have h2' : t.mem (legPtrAt p slotIdx + Leg.rawBasisOff + 2) = 0 := hZ 2 (by decide)
        have h3' : t.mem (legPtrAt p slotIdx + Leg.rawBasisOff + 3) = 0 := hZ 3 (by decide)
        have h4' : t.mem (legPtrAt p slotIdx + Leg.rawBasisOff + 4) = 0 := hZ 4 (by decide)
        have h5' : t.mem (legPtrAt p slotIdx + Leg.rawBasisOff + 4 + 1) = 0 := by
          rw [UInt64.add_assoc]
          exact hZ 5 (by decide)
        have h6' : t.mem (legPtrAt p slotIdx + Leg.rawBasisOff + 4 + 2) = 0 := by
          rw [UInt64.add_assoc]
          exact hZ 6 (by decide)
        have h7' : t.mem (legPtrAt p slotIdx + Leg.rawBasisOff + 4 + 3) = 0 := by
          rw [UInt64.add_assoc]
          exact hZ 7 (by decide)
        simp only [SvmState.readU64, SvmState.readU32, h0', h1', h2', h3', h4', h5', h6', h7']
        decide
      exact ⟨hHdrEq, hOthEq, fun _ _ _ _ => ⟨hAct0, hSide0, hRaw0⟩, fun hA _ => absurd hAct0 hA⟩
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hFree
      obtain ⟨_, hEq⟩ := (pure_ok_iff ..).mp hFree
      subst hEq
      refine ⟨rfl, fun _ _ _ => rfl, fun hS hR hP hL => ?_, fun _ _ => rfl⟩
      exfalso
      apply hCond
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨hSd.trans hS, hRb.trans hR⟩, hPn.trans hP⟩, hLk.trans hL⟩
  · simp only [hActNz, Bool.false_eq_true, ↓reduceIte] at hFree
    obtain ⟨_, hEq⟩ := (pure_ok_iff ..).mp hFree
    subst hEq
    have hAct0 : (Leg.read t (legPtrAt p slotIdx)).active = 0 := by
      have : act = 0 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hActNz
        exact hActNz
      exact hAct.symm.trans this
    exact ⟨rfl, fun _ _ _ => rfl, fun hS hR _ _ => ⟨hAct0, hS, hR⟩, fun _ _ => rfl⟩

/-! ### 3. `debitLegRaw` + `freeLegIfEmpty` Combined Post-State Theorem -/

theorem debit_free_liq_post {d m p : Ptr} (pf : PFrame d m p) {slotIdx rawSub curSlot : UInt64}
    {s1 s2 s3 : SvmState} (hi : slotIdx < MAX_LEGS) (hRoom : StackRoom s1 64)
    (hDeb : debitLegRaw m p slotIdx rawSub curSlot s1 = .ok () s2)
    (hFree : freeLegIfEmpty p slotIdx s2 = .ok () s3) :
    (∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
      Leg.read s3 (legPtrAt p k) = Leg.read s1 (legPtrAt p k)) ∧
    ((Leg.read s3 (legPtrAt p slotIdx)).active ≠ 0 →
      (Leg.read s3 (legPtrAt p slotIdx)).side ≠ SIDE_FLAT →
      (Leg.read s3 (legPtrAt p slotIdx)).lastRefreshSlot = curSlot) ∧
    (rawSub = (Leg.read s1 (legPtrAt p slotIdx)).rawBasis →
      (PortfolioHeader.read s1 p).capital = 0 →
      (Leg.read s1 (legPtrAt p slotIdx)).lockedMm = 0 →
      (Leg.read s1 (legPtrAt p slotIdx)).posPnl = 0 →
      (PortfolioHeader.read s3 p).capital = 0 ∧
      (Leg.read s3 (legPtrAt p slotIdx)).rawBasis = 0 ∧
      (Leg.read s3 (legPtrAt p slotIdx)).active = 0 ∧
      (Leg.read s3 (legPtrAt p slotIdx)).side = SIDE_FLAT) := by
  have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have f := pf.leg hi8
  obtain ⟨hFrHdr, hFrOth, hFrZero, hFrKeep⟩ := freeLegIfEmpty_liq_post pf.vp hi hFree
  unfold debitLegRaw at hDeb
  obtain ⟨r0, sA, h1, hDeb⟩ := (bind_ok_iff ..).mp hDeb
  obtain ⟨hR0, hSA⟩ := (loadU64_ok_iff ..).mp h1
  subst sA
  obtain ⟨_, sB, h2, hDeb⟩ := (bind_ok_iff ..).mp hDeb
  obtain ⟨rRaw, wRaw⟩ := Leg.read_after_set_rawBasis (legPtrAt p slotIdx) (r0 - rawSub) s1 sB f.vl h2
  have cB : Ctx s1 sB d m p (legPtrAt p slotIdx) (Dex.read s1 d) (Market.read s1 m)
      (PortfolioHeader.read s1 p) { Leg.read s1 (legPtrAt p slotIdx) with rawBasis := r0 - rawSub } :=
    (Ctx.init).wL f (by decide) (by decide) rRaw wRaw
  have hSpB : sB.stackSp = s1.stackSp := storeU64_sp h2
  have hAfterFlat : ∃ sF M2 L2,
      syncLegMargins m p slotIdx curSlot sF = .ok () s2 ∧
      Ctx s1 sF d m p (legPtrAt p slotIdx) (Dex.read s1 d) M2 (PortfolioHeader.read s1 p) L2 ∧
      L2.rawBasis = r0 - rawSub ∧
      L2.posPnl = (Leg.read s1 (legPtrAt p slotIdx)).posPnl ∧
      L2.lockedMm = (Leg.read s1 (legPtrAt p slotIdx)).lockedMm ∧
      (r0 - rawSub = 0 → L2.side = SIDE_FLAT) ∧
      StackRoom sF 40 := by
    by_cases hRem0 : (r0 - rawSub == 0) = true
    · simp only [hRem0, ↓reduceIte] at hDeb
      obtain ⟨_, sC, h3, hDeb⟩ := (bind_ok_iff ..).mp hDeb
      obtain ⟨rSd, wSd⟩ := Leg.read_after_set_side (legPtrAt p slotIdx) SIDE_FLAT sB sC f.vl h3
      have cC := cB.wL f (by decide) (by decide) (by rw [rSd, cB.rl]) wSd
      have hSpC : sC.stackSp = sB.stackSp := storeU8_sp h3
      obtain ⟨wAct, sD, h4, hSync⟩ := (bind_ok_iff ..).mp hDeb
      obtain ⟨_, _, _, hSD⟩ := (subU64At_ok_iff ..).mp h4
      have hActWr : storeU64 m Market.activeLegsOff wAct sC = .ok () sD := by
        unfold storeU64
        rw [hSD]
        rfl
      obtain ⟨rAct, wActM⟩ := Market.read_after_set_activeLegs m wAct sC sD pf.vm hActWr
      have cD := cC.wM f (by decide) (by decide) (by rw [rAct, cC.rm]) wActM
      have hSpD : sD.stackSp = sC.stackSp := storeU64_sp hActWr
      exact ⟨sD, _, _, hSync, cD, rfl, rfl, rfl, fun _ => rfl,
        ⟨by
          rw [hSpD, hSpC, hSpB]
          have := hRoom.1
          omega,
         by
          rw [hSpD, hSpC, hSpB]
          exact hRoom.2⟩⟩
    · simp only [hRem0, Bool.false_eq_true, ↓reduceIte] at hDeb
      exact ⟨sB, _, _, hDeb, cB, rfl, rfl, rfl,
        fun hz => absurd (beq_iff_eq.mpr hz) hRem0,
        ⟨by
          rw [hSpB]
          have := hRoom.1
          omega,
         by
          rw [hSpB]
          exact hRoom.2⟩⟩
  obtain ⟨sF, M2, L2, hSync, cF, hL2Raw, hL2Pnl, hL2Lk, hL2Flat, hRoomF⟩ := hAfterFlat
  obtain ⟨newMm, _, hNm, _, cSync, _, _, _, _⟩ :=
    syncLegMargins_spec pf hi8 curSlot sF s2 cF.rd cF.rm cF.rh cF.rl hRoomF hSync
  have cAll := cF.trans cSync
  refine ⟨fun k hk hNe => (hFrOth k hk hNe).trans (Ctx.other_leg pf hi8 hk hNe.symm cAll),
    fun hAct3 hSide3 => ?_, fun hSubEq hCap0 hLk0 hPnl0 => ?_⟩
  · rw [hFrKeep hAct3 hSide3, cAll.rl]
  · have hRemZ : r0 - rawSub = 0 := by
      have hR0Eq : r0 = (Leg.read s1 (legPtrAt p slotIdx)).rawBasis := hR0
      rw [hSubEq, hR0Eq, UInt64.sub_self]
    have hSide2 : (Leg.read s2 (legPtrAt p slotIdx)).side = SIDE_FLAT := by
      rw [cAll.rl]
      exact hL2Flat hRemZ
    have hRaw2 : (Leg.read s2 (legPtrAt p slotIdx)).rawBasis = 0 := by
      rw [cAll.rl]
      exact hL2Raw.trans hRemZ
    have hPnl2 : (Leg.read s2 (legPtrAt p slotIdx)).posPnl = 0 := by
      rw [cAll.rl]
      exact hL2Pnl.trans hPnl0
    have hNewMm0 : newMm = 0 := by
      apply UInt64.toNat_inj.mp
      rw [hNm]
      unfold newMarginNat effNat Percolator.Core.Kernels.Specs.marginAdlFloorNat
      have hSideF : L2.side = SIDE_FLAT := hL2Flat hRemZ
      simp [hSideF]
    have hCapLk2 : (PortfolioHeader.read s2 p).capital = 0 ∧
        (Leg.read s2 (legPtrAt p slotIdx)).lockedMm = 0 := by
      rw [cAll.rh, cAll.rl]
      dsimp only
      rw [hCap0, hL2Lk, hLk0, hNewMm0]
      unfold lockRebal minU
      simp
    obtain ⟨hA3, hS3, hR3⟩ := hFrZero hSide2 hRaw2 hPnl2 hCapLk2.2
    exact ⟨by
      rw [hFrHdr]
      exact hCapLk2.1, hR3, hA3, hS3⟩

/-! ### 4. Taker Other-Legs Frame (`findOrAllocLegSlot`, `creditLegRaw`) -/

theorem findOrAllocLegSlot_other_leg {p key mid r : UInt64} {s t : SvmState}
    (hVp : SpanValid p PflOff.size) (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : findOrAllocLegSlot p key mid s = .ok r t) :
    ∀ k : UInt64, k.toNat < 8 → k ≠ r →
      Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k) := by
  intro k hk hNe
  unfold findOrAllocLegSlot at h
  obtain ⟨ex, s1, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hS1, _⟩ := Percolator.Core.Kernels.Specs.findLegLoop_spec p mid 0 ex s s1 hFind
  subst s1
  by_cases hLt : ex < MAX_LEGS
  · simp only [hLt, ↓reduceIte] at h
    obtain ⟨_, s2, hReq, hRet⟩ := (bind_ok_iff ..).mp h
    have hS2 : s2 = s := by
      unfold Leg.require_market at hReq
      exact ((requireKeyEq_ok_iff ..).mp hReq).2
    subst s2
    obtain ⟨_, hT⟩ := (pure_ok_iff ..).mp hRet
    subst hT
    rfl
  · simp only [hLt, ↓reduceIte] at h
    obtain ⟨em, s2, hEmpty, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hS2, _⟩ := Percolator.Core.Kernels.Specs.findEmptySlotLoop_spec p 0 em s s2 hEmpty
    subst s2
    obtain ⟨hEmLt, h⟩ := bind_require_ok h
    have hEmHi : em < MAX_LEGS := of_decide_eq_true hEmLt
    have hSub (off : UInt64) (len : Nat) (h1 : off.toNat + len < 2 ^ 64)
        (hHi : off.toNat + len ≤ 104) :
        ∀ x, WSpan (legPtrAt p em + off) len x → WSpan (legPtrAt p em) 104 x := fun x hx => by
      have hOff := (Percolator.Verify.PromiseCoreKernelFootprints.wspan_off
        (m := legPtrAt p em) (c := off) (k := len) (x := x) (Nat.le_of_lt h1)).mp hx
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hZero := (Percolator.Verify.PromiseCoreKernelFootprints.wspan_off
        (m := legPtrAt p em) (c := 0) (k := 104) (x := x) (by decide)).mpr ⟨by omega, by omega⟩
      rwa [UInt64.add_zero] at hZero
    obtain ⟨_, s3, hW1, h⟩ := (bind_ok_iff ..).mp h
    have hS3 := (storeU8_ok_iff ..).mp hW1
    obtain ⟨_, s4, hW2, h⟩ := (bind_ok_iff ..).mp h
    have hS4 := (storeU8_ok_iff ..).mp hW2
    obtain ⟨_, s5, hW3, h⟩ := (bind_ok_iff ..).mp h
    have hS5 := (storeU64_ok_iff ..).mp hW3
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
    have f1 : SymFrame (WSpan (legPtrAt p em) 104) s s3 :=
      SymFrame.weaken (by rw [hS3]
                          exact SymFrame.of_writeU8 ..) (hSub Leg.activeOff 1 (by decide) (by decide))
    have f2 : SymFrame (WSpan (legPtrAt p em) 104) s3 s4 :=
      SymFrame.weaken (by rw [hS4]
                          exact SymFrame.of_writeU8 ..) (hSub Leg.sideOff 1 (by decide) (by decide))
    have f3 : SymFrame (WSpan (legPtrAt p em) 104) s4 s5 :=
      SymFrame.weaken (by rw [hS5]
                          exact SymFrame.of_writeU64 ..) (hSub Leg.marketIdOff 8 (by decide) (by decide))
    have f4 : SymFrame (WSpan (legPtrAt p em) 104) s5 s6 :=
      SymFrame.weaken (SymFrame.of_pubkeyCopy hW4) (hSub Leg.marketOff 32 (by decide) (by decide))
    have f5 : SymFrame (WSpan (legPtrAt p em) 104) s6 s7 :=
      SymFrame.weaken (by rw [hS7]
                          exact SymFrame.of_writeU64 ..) (hSub Leg.rawBasisOff 8 (by decide) (by decide))
    have f6 : SymFrame (WSpan (legPtrAt p em) 104) s7 s8 :=
      SymFrame.weaken (by rw [hS8]
                          exact SymFrame.of_writeU64 ..) (hSub Leg.entryKOff 8 (by decide) (by decide))
    have f7 : SymFrame (WSpan (legPtrAt p em) 104) s8 s9 :=
      SymFrame.weaken (by rw [hS9]
                          exact SymFrame.of_writeU64 ..) (hSub Leg.posPnlOff 8 (by decide) (by decide))
    have f8 : SymFrame (WSpan (legPtrAt p em) 104) s9 s10 :=
      SymFrame.weaken (by rw [hS10]
                          exact SymFrame.of_writeU64 ..) (hSub Leg.cachedMmOff 8 (by decide) (by decide))
    have f9 : SymFrame (WSpan (legPtrAt p em) 104) s10 s11 :=
      SymFrame.weaken (by rw [hS11]
                          exact SymFrame.of_writeU64 ..) (hSub Leg.cachedImOff 8 (by decide) (by decide))
    have f10 : SymFrame (WSpan (legPtrAt p em) 104) s11 s12 :=
      SymFrame.weaken (by rw [hS12]
                          exact SymFrame.of_writeU64 ..) (hSub Leg.lastRefreshSlotOff 8 (by decide) (by decide))
    have f11 : SymFrame (WSpan (legPtrAt p em) 104) s12 t :=
      SymFrame.weaken (by rw [hS13]
                          exact SymFrame.of_writeU64 ..) (hSub Leg.lockedMmOff 8 (by decide) (by decide))
    have tr {a b c : SvmState} (f : SymFrame (WSpan (legPtrAt p em) 104) a b)
        (g : SymFrame (WSpan (legPtrAt p em) 104) b c) : SymFrame (WSpan (legPtrAt p em) 104) a c :=
      SymFrame.weaken (f.trans g) fun _ h => h.elim id id
    have fAll : SymFrame (WSpan (legPtrAt p em) 104) s t :=
      tr f1 (tr f2 (tr f3 (tr f4 (tr f5 (tr f6 (tr f7 (tr f8 (tr f9 (tr f10 f11)))))))))
    have hkLt : k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hk
    have hVk := legSpanValid hVp hkLt
    have hVe := legSpanValid hVp hEmHi
    have hLk := legPtrAt_toNat hVp hkLt
    have hLe := legPtrAt_toNat hVp hEmHi
    have hNeNat : k.toNat ≠ em.toNat := fun e => hNe (by
      rw [hR]
      exact UInt64.toNat_inj.mp e)
    refine Leg.read_eq_of_memStackOr hVk (fAll.mem.to_memStackOr hTop) fun x hx hW => ?_
    have hLeg : Leg.size.toNat = 104 := by decide
    unfold inSpan at hx
    have hSub2 : (x - legPtrAt p em).toNat < 104 := by
      have hW0 : WSpan (legPtrAt p em + 0) 104 x := by rwa [UInt64.add_zero]
      exact ((Percolator.Verify.PromiseCoreKernelFootprints.wspan_off
        (m := legPtrAt p em) (c := 0) (k := 104) (x := x) (by decide)).mp hW0).2
    rw [UInt64.toNat_sub] at hSub2
    have hxN := x.toNat_lt
    have heN := (legPtrAt p em).toNat_lt
    have he2 := hVe.2
    omega

theorem creditLegRaw_other_leg {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} {targetSide : UInt8} {rawAdd curSlot : UInt64} {s t : SvmState}
    (hi : slotIdx < MAX_LEGS) (hRoom : StackRoom s 64)
    (hCr : creditLegRaw m p slotIdx targetSide rawAdd curSlot s = .ok () t) :
    ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
      Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k) := by
  have hi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have f := pf.leg hi8
  unfold creditLegRaw at hCr
  obtain ⟨curSide, s1, h1, hCr⟩ := (bind_ok_iff ..).mp hCr
  obtain ⟨_, hS1⟩ := (loadU8_ok_iff ..).mp h1
  subst s1
  have hAfterFlat : ∃ sF M1 L1,
      Ctx s sF d m p (legPtrAt p slotIdx) (Dex.read s d) M1 (PortfolioHeader.read s p) L1 ∧
      sF.stackSp = s.stackSp ∧
      (do
        let _ ← Leg.add_rawBasis (legPtrAt p slotIdx) rawAdd
        syncLegMargins m p slotIdx curSlot) sF = .ok () t := by
    by_cases hFl : (curSide == SIDE_FLAT) = true
    · simp only [hFl, ↓reduceIte] at hCr
      obtain ⟨_, s2, h2, hCr⟩ := (bind_ok_iff ..).mp hCr
      obtain ⟨rSd, wSd⟩ := Leg.read_after_set_side (legPtrAt p slotIdx) targetSide s s2 f.vl h2
      have c2 := Ctx.init.wL f (by decide) (by decide) rSd wSd
      have hSp2 : s2.stackSp = s.stackSp := storeU8_sp h2
      obtain ⟨kV, s3, h3, hCr⟩ := (bind_ok_iff ..).mp hCr
      obtain ⟨_, hS3⟩ := (loadU64_ok_iff ..).mp h3
      subst s3
      obtain ⟨_, s4, h4, hCr⟩ := (bind_ok_iff ..).mp hCr
      obtain ⟨rEk, wEk⟩ := Leg.read_after_set_entryK (legPtrAt p slotIdx) kV s2 s4 f.vl h4
      have c4 := c2.wL f (by decide) (by decide) (by rw [rEk, c2.rl]) wEk
      have hSp4 : s4.stackSp = s2.stackSp := storeU64_sp h4
      obtain ⟨vA, s5, h5, hCr⟩ := (bind_ok_iff ..).mp hCr
      obtain ⟨_, _, _, hS5⟩ := (addU64At_ok_iff ..).mp h5
      have hWrA : storeU64 m Market.activeLegsOff vA s4 = .ok () s5 := by
        unfold storeU64
        rw [hS5]
        rfl
      obtain ⟨rA, wA⟩ := Market.read_after_set_activeLegs m vA s4 s5 pf.vm hWrA
      have c5 := c4.wM f (by decide) (by decide) (by rw [rA, c4.rm]) wA
      have hSp5 : s5.stackSp = s4.stackSp := storeU64_sp hWrA
      exact ⟨s5, _, _, c5, hSp5.trans (hSp4.trans hSp2), hCr⟩
    · simp only [hFl, Bool.false_eq_true, ↓reduceIte] at hCr
      exact ⟨s, _, _, Ctx.init, rfl, hCr⟩
  obtain ⟨sF, M1, L1, cF, hSpF, hTail⟩ := hAfterFlat
  obtain ⟨vR, sR, hR, hSync⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨_, _, _, hSR⟩ := (addU64At_ok_iff ..).mp hR
  have hWrR : storeU64 (legPtrAt p slotIdx) Leg.rawBasisOff vR sF = .ok () sR := by
    unfold storeU64
    rw [hSR]
    rfl
  obtain ⟨rR, wR⟩ := Leg.read_after_set_rawBasis (legPtrAt p slotIdx) vR sF sR f.vl hWrR
  have cR := cF.wL f (by decide) (by decide) (by rw [rR, cF.rl]) wR
  have hSpR : sR.stackSp = s.stackSp := (storeU64_sp hWrR).trans hSpF
  obtain ⟨_, _, _, _, cSync, _, _, _, _⟩ :=
    syncLegMargins_spec pf hi8 curSlot sR t cR.rd cR.rm cR.rh cR.rl ⟨by
      rw [hSpR]
      have := hRoom.1
      omega, by
      rw [hSpR]
      exact hRoom.2⟩ hSync
  exact fun k hk hNe => Ctx.other_leg pf hi8 hk hNe.symm (cR.trans cSync)

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
