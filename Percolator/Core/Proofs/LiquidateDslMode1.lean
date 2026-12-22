import Percolator.Core.Proofs.LiquidateDslMode1Aux

/-!
# Op 12 (`Liquidate`) Mode 1 Proof — Takeover, Partial Remainder (#107), Solvency & Frame

Proves `LiquidateMode1TakeoverAndPartial` directly from `LiquidateDslModes` shared helpers,
`peel_to_mode`, `settle_dm`, `settleAndRefreshLeg_noOiSR`, `creditLegRaw_noOi`,
`requirePortfolioIm_im_le`, and `debitLegRaw_post`.
-/

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.DslLedger
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout findLegLoop_spec FirstRes
   newMarginNat effNat marginAdlFloorNat)
open Percolator.Verify.PromiseCoreKernelFootprints
  (freeLegIfEmpty_foot findOrAllocLegSlot_foot requirePortfolioIm_foot wspan_off wspan_leg Rec BankruptW)
open Percolator.Verify.PromiseCoreWaveHandlersTrade (DM settle_dm)
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee (others)
open Percolator.Core.Proofs.LiqHelpers

/-! ### 1. Mode 1 Small Kernel Helpers -/

private theorem legAt_eq_read_of_bytes {s : SvmState} {p : Ptr} {d : ByteArray}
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
  change Leg.readBytes (sliceBytes d (144 + j * 104) Leg.size.toNat) = Leg.read s (legPtrAt p (UInt64.ofNat j))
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

private theorem zeroWordsLoop_readU64_disj {base off nWords q : UInt64} {s t : SvmState}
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
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hNeNat : nWords.toNat ≠ 0 := fun e => this (UInt64.toNat_inj.mp e)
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
    have hRecEq := zeroWordsLoop_readU64_disj (by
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

private theorem zeroWordsLoop_readU64_zero {base off nWords k : UInt64} {s t : SvmState}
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
      have hNeNat : nWords.toNat ≠ 0 := fun e => this (UInt64.toNat_inj.mp e)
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
      have hRecEq := zeroWordsLoop_readU64_disj (q := base + k) (by
        rw [hOff8, hSub1]
        omega) (by
        rw [hAdd]
        omega) (by
        rw [hAdd, hOff8]
        omega) hRec
      rw [hRecEq, readU64_writeU64_same']
    · have hNeNat : k.toNat ≠ off.toNat := fun e => hEq (UInt64.toNat_inj.mp e)
      exact zeroWordsLoop_readU64_zero (by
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

private theorem freeLegIfEmpty_rawBasis_zero {fData slotIdx : UInt64} {s t : SvmState}
    (hVp : SpanValid fData PflOff.size) (hi : slotIdx < MAX_LEGS)
    (hZero : s.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = 0)
    (hFree : freeLegIfEmpty fData slotIdx s = .ok () t) :
    t.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = 0 := by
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
    obtain ⟨_, s5, h5, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨_, hS5⟩ := (loadU64_ok_iff ..).mp h5
    subst s5
    split at hFree
    · have hVl := legSpanValid hVp hi
      have hNW : (legPtrAt fData slotIdx).toNat + (0 : UInt64).toNat + (Leg.size >>> 3).toNat * 8 < 2 ^ 64 := by
        have hEnd := hVl.2
        have hLeg : Leg.size.toNat = 104 := by decide
        have hShr : (Leg.size >>> 3).toNat = 13 := by decide
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega
      exact zeroWordsLoop_readU64_zero hNW (by decide) (by decide) (by decide) hFree
    · have hEq := ((pure_ok_iff ..).mp hFree).2
      rw [hEq]
      exact hZero
  · simp only [hAct] at hFree
    have hEq := ((pure_ok_iff ..).mp hFree).2
    rw [hEq]
    exact hZero

private theorem findOrAllocLegSlot_active {p key mid r : UInt64} {s t : SvmState}
    (hVp : SpanValid p PflOff.size) (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : findOrAllocLegSlot p key mid s = .ok r t) :
    (Leg.read t (legPtrAt p r)).active ≠ 0 := by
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
    · exact hMat.1
    · rw [hEq] at hExLt
      exact absurd hExLt (Nat.lt_irrefl _)
  · simp only [hLt, ↓reduceIte] at h
    obtain ⟨em, s2, hEmpty, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hS2, _⟩ := Percolator.Core.Kernels.Specs.findEmptySlotLoop_spec p 0 em s s2 hEmpty
    subst s2
    obtain ⟨hEmLt, h⟩ := bind_require_ok h
    have hEmHi : em < MAX_LEGS := of_decide_eq_true hEmLt
    obtain ⟨_, s3, hW1, h⟩ := (bind_ok_iff ..).mp h
    have hS3 := (storeU8_ok_iff ..).mp hW1
    have hRestFoot : SymFrame (fun x => WSpan (legPtrAt p em + 1) 103 x) s3 t ∧ r = em := by
      have hVl := legSpanValid hVp hEmHi
      have hSub (off : UInt64) (len : Nat) (h1 : off.toNat + len < 2 ^ 64)
          (hLo : 1 ≤ off.toNat) (hHi : off.toNat + len ≤ 104) :
          ∀ x, WSpan (legPtrAt p em + off) len x → WSpan (legPtrAt p em + 1) 103 x :=
        fun _ hx => wspan_sub_off h1 (by decide) hLo hHi hx
      obtain ⟨_, s4, hW2, h⟩ := (bind_ok_iff ..).mp h
      have hS4 := (storeU8_ok_iff ..).mp hW2
      obtain ⟨_, s5, hW3, h⟩ := (bind_ok_iff ..).mp h
      have hS5 := (storeU64_ok_iff ..).mp hW3
      obtain ⟨_, s6, hW4, h⟩ := (bind_ok_iff ..).mp h
      have hF4 : SymFrame (WSpan (legPtrAt p em + 1) 103) s5 s6 :=
        SymFrame.weaken (SymFrame.of_pubkeyCopy hW4)
          (hSub Leg.marketOff 32 (by decide) (by decide) (by decide))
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
      have f2 : SymFrame (WSpan (legPtrAt p em + 1) 103) s3 s4 :=
        SymFrame.weaken (by rw [hS4]
                            exact SymFrame.of_writeU8 ..)
          (hSub Leg.sideOff 1 (by decide) (by decide) (by decide))
      have f3 : SymFrame (WSpan (legPtrAt p em + 1) 103) s4 s5 :=
        SymFrame.weaken (by rw [hS5]
                            exact SymFrame.of_writeU64 ..)
          (hSub Leg.marketIdOff 8 (by decide) (by decide) (by decide))
      have f5 : SymFrame (WSpan (legPtrAt p em + 1) 103) s6 s7 :=
        SymFrame.weaken (by rw [hS7]
                            exact SymFrame.of_writeU64 ..)
          (hSub Leg.rawBasisOff 8 (by decide) (by decide) (by decide))
      have f6 : SymFrame (WSpan (legPtrAt p em + 1) 103) s7 s8 :=
        SymFrame.weaken (by rw [hS8]
                            exact SymFrame.of_writeU64 ..)
          (hSub Leg.entryKOff 8 (by decide) (by decide) (by decide))
      have f7 : SymFrame (WSpan (legPtrAt p em + 1) 103) s8 s9 :=
        SymFrame.weaken (by rw [hS9]
                            exact SymFrame.of_writeU64 ..)
          (hSub Leg.posPnlOff 8 (by decide) (by decide) (by decide))
      have f8 : SymFrame (WSpan (legPtrAt p em + 1) 103) s9 s10 :=
        SymFrame.weaken (by rw [hS10]
                            exact SymFrame.of_writeU64 ..)
          (hSub Leg.cachedMmOff 8 (by decide) (by decide) (by decide))
      have f9 : SymFrame (WSpan (legPtrAt p em + 1) 103) s10 s11 :=
        SymFrame.weaken (by rw [hS11]
                            exact SymFrame.of_writeU64 ..)
          (hSub Leg.cachedImOff 8 (by decide) (by decide) (by decide))
      have f10 : SymFrame (WSpan (legPtrAt p em + 1) 103) s11 s12 :=
        SymFrame.weaken (by rw [hS12]
                            exact SymFrame.of_writeU64 ..)
          (hSub Leg.lastRefreshSlotOff 8 (by decide) (by decide) (by decide))
      have f11 : SymFrame (WSpan (legPtrAt p em + 1) 103) s12 t :=
        SymFrame.weaken (by rw [hS13]
                            exact SymFrame.of_writeU64 ..)
          (hSub Leg.lockedMmOff 8 (by decide) (by decide) (by decide))
      exact ⟨sf_trans (sf_trans (sf_trans f2 f3) (sf_trans hF4 f5))
        (sf_trans (sf_trans f6 f7) (sf_trans (sf_trans f8 f9) (sf_trans f10 f11))), hR⟩
    obtain ⟨hRF, hEqR⟩ := hRestFoot
    rw [hEqR]
    have hActEq : t.readU8 (legPtrAt p em + Leg.activeOff) = s3.readU8 (legPtrAt p em + Leg.activeOff) := by
      have hVl := legSpanValid hVp hEmHi
      have hSp0 := sub_span_valid hVl (off := Leg.activeOff) (len := 1) (by decide)
      have hTop3 : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        rw [hS3]
        exact hTop
      refine hRF.mem.to_memStackOr hTop3 (legPtrAt p em + Leg.activeOff) fun hW => hW.elim
        (fun hSt => by
          have := hSp0.1
          omega)
        (fun hW => by
          have hW0 := (wspan_off (m := legPtrAt p em) (c := Leg.activeOff) (k := 1)
            (x := legPtrAt p em + Leg.activeOff) (by decide)).mp
            (inSpan_to_wspan hSp0.2 (by
              unfold inSpanNat
              have : (1 : UInt64).toNat = 1 := rfl
              omega))
          have hW1 := (wspan_off (m := legPtrAt p em) (c := 1) (k := 103)
            (x := legPtrAt p em + Leg.activeOff) (by decide)).mp hW
          have h0 : Leg.activeOff.toNat = 0 := rfl
          have h1 : (1 : UInt64).toNat = 1 := rfl
          omega)
    have hAct3 : s3.readU8 (legPtrAt p em + Leg.activeOff) = 1 := by
      rw [hS3]
      exact readU8_writeU8_same ..
    change t.readU8 (legPtrAt p em + Leg.activeOff) ≠ 0
    rw [hActEq, hAct3]
    decide

/-! ### 2. Mode 1 Body Helper (Takeover, Taker IM & Victim Debit/Free) -/

private theorem mode1_body_spec {dData mData fData lData mktKey freshCtx : Ptr}
    {mid slotIdx rawB rawClose curSlot : UInt64} {side : UInt8} {sM sPost : SvmState}
    (pf : PFrame dData mData fData) (pfL : PFrame dData mData lData)
    (hDisjPL : spansDisjoint fData PflOff.size lData PflOff.size)
    (hi : slotIdx < MAX_LEGS) (hSideNe : side ≠ SIDE_FLAT)
    (hRoom : StackRoom sM 700)
    (hLegM : sM.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = rawB ∧
      sM.readU8 (legPtrAt fData slotIdx + Leg.sideOff) = side)
    (hTail1 : (do
      let liqSlot ← findOrAllocLegSlot lData mktKey mid
      let liqSide ← Leg.get_side (legPtrAt lData liqSlot)
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false
      creditLegRaw mData lData liqSlot side rawClose curSlot
      requirePortfolioIm lData freshCtx curSlot
      debitLegRaw mData fData slotIdx rawClose curSlot
      freeLegIfEmpty fData slotIdx) sM = .ok () sPost) :
    SymFrame (fun x => Rec dData 136 x ∨ NoOiM mData x ∨ WSpan (mData + Market.activeLegsOff) 8 x ∨
      Rec fData 976 x ∨ Rec lData 976 x) sM sPost ∧
    (Dex.read sPost dData).vaultBalance = (Dex.read sM dData).vaultBalance ∧
    dexBucketSum (Dex.read sPost dData) ≤ dexBucketSum (Dex.read sM dData) ∧
    (let mM := Market.read sM mData
     let m1 := Market.read sPost mData
     m1.oiLong = mM.oiLong ∧ m1.oiShort = mM.oiShort ∧
     m1.rawBasisLong = mM.rawBasisLong ∧ m1.rawBasisShort = mM.rawBasisShort ∧
     m1.adlLong = mM.adlLong ∧ m1.adlShort = mM.adlShort ∧ mktRulesFrozen mM m1) ∧
    (PortfolioHeader.read sPost lData).totalIm.toNat ≤
      (PortfolioHeader.read sPost lData).capital.toNat +
      (PortfolioHeader.read sPost lData).totalLockedMm.toNat ∧
    (∃ liqSlot < MAX_LEGS,
      let tl0 := Leg.read sM (legPtrAt lData liqSlot)
      let tl1 := Leg.read sPost (legPtrAt lData liqSlot)
      tl1.active ≠ 0 ∧ tl1.side = side ∧
      tl1.rawBasis.toNat = (if tl0.active = 0 then 0 else tl0.rawBasis.toNat) + rawClose.toNat ∧
      (∀ k : UInt64, k.toNat < 8 → k ≠ liqSlot →
        Leg.read sPost (legPtrAt lData k) = Leg.read sM (legPtrAt lData k))) ∧
    (PortfolioHeader.read sPost fData).capital.toNat +
      (Leg.read sPost (legPtrAt fData slotIdx)).lockedMm.toNat =
      (PortfolioHeader.read sM fData).capital.toNat +
      (Leg.read sM (legPtrAt fData slotIdx)).lockedMm.toNat ∧
    (Leg.read sPost (legPtrAt fData slotIdx)).rawBasis = rawB - rawClose ∧
    (0 < (Leg.read sPost (legPtrAt fData slotIdx)).rawBasis →
      rawClose ≠ rawB ∧
      (Leg.read sPost (legPtrAt fData slotIdx)).posPnl =
        (Leg.read sM (legPtrAt fData slotIdx)).posPnl ∧
      (Leg.read sPost (legPtrAt fData slotIdx)).cachedMm.toNat =
        newMarginNat { Leg.read sM (legPtrAt fData slotIdx) with rawBasis := rawB - rawClose }
          (Market.read sM mData) (Market.read sM mData).mmBps ∧
      (Market.read sM mData).minMm ≤ (Leg.read sPost (legPtrAt fData slotIdx)).cachedMm) ∧
    (∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
      Leg.read sPost (legPtrAt fData k) = Leg.read sM (legPtrAt fData k)) ∧
    ((Leg.read sPost (legPtrAt fData slotIdx)).active ≠ 0 →
      (Leg.read sPost (legPtrAt fData slotIdx)).side ≠ SIDE_FLAT →
      (Leg.read sPost (legPtrAt fData slotIdx)).lastRefreshSlot = curSlot) := by
  have hVd : SpanValid dData Dex.size := pf.vd
  have hVm : SpanValid mData Market.size := pf.vm
  have hVp : SpanValid fData PflOff.size := pf.vp
  have hVl : SpanValid lData PflOff.size := pfL.vp
  have hDisjDL : spansDisjoint dData Dex.size lData PflOff.size := pfL.dp
  have hDisjML : spansDisjoint mData Market.size lData PflOff.size := pfL.mp
  obtain ⟨liqSlot, sA, hAlloc, hTail1⟩ := (bind_ok_iff ..).mp hTail1
  obtain ⟨hLiqHi, hFAlloc, hSAlloc⟩ := findOrAllocLegSlot_foot hAlloc
  have hLiqAct := findOrAllocLegSlot_active hVl hRoom.2 hAlloc
  have hLiqRawA := findOrAllocLegSlot_raw_facts hVl hRoom.2 hAlloc
  have hLiqOthAlloc := findOrAllocLegSlot_other_leg hVl hRoom.2 hAlloc
  have hRA : StackRoom sA 700 := ⟨by have := hSAlloc.1
                                     have := hRoom.1
                                     omega, Nat.le_trans hSAlloc.2 hRoom.2⟩
  obtain ⟨liqSide, sLS, hLS, hTail1⟩ := (bind_ok_iff ..).mp hTail1
  obtain ⟨hLiqSideVal, hSLS⟩ := (loadU8_ok_iff ..).mp hLS
  subst sLS
  obtain ⟨hLiqSideReq, hTail1⟩ := bind_require_ok hTail1
  have hLiqSideA : (Leg.read sA (legPtrAt lData liqSlot)).side = SIDE_FLAT ∨
      (Leg.read sA (legPtrAt lData liqSlot)).side = side := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hLiqSideReq
    change sA.readU8 (legPtrAt lData liqSlot + Leg.sideOff) = SIDE_FLAT ∨
      sA.readU8 (legPtrAt lData liqSlot + Leg.sideOff) = side
    rw [← hLiqSideVal]
    exact hLiqSideReq
  obtain ⟨_, sSet, hSet, hTail1⟩ := (bind_ok_iff ..).mp hTail1
  obtain ⟨hFSet, hSSet⟩ := settleAndRefreshLeg_noOiSR hLiqHi (by
    have := hRA.1
    omega) hSet
  have hRSet : StackRoom sSet 600 := ⟨by have := hSSet.1
                                         have := hRA.1
                                         omega, Nat.le_trans hSSet.2 hRA.2⟩
  have hCtxA : Ctx sA sA dData mData lData (legPtrAt lData liqSlot)
      (Dex.read sA dData) (Market.read sA mData) (PortfolioHeader.read sA lData)
      (Leg.read sA (legPtrAt lData liqSlot)) :=
    Ctx.init (s := sA) (d := dData) (m := mData) (p := lData) (lp := legPtrAt lData liqSlot)
  have hSetDm :
      (Dex.read sSet dData).vaultBalance = (Dex.read sA dData).vaultBalance ∧
      dexBucketSum (Dex.read sSet dData) ≤ dexBucketSum (Dex.read sA dData) ∧
      mktRulesFrozen (Market.read sA mData) (Market.read sSet mData) ∧
      (Market.read sSet mData).markPrice = (Market.read sA mData).markPrice ∧
      (Leg.read sSet (legPtrAt lData liqSlot)).active = (Leg.read sA (legPtrAt lData liqSlot)).active ∧
      (∀ k : UInt64, k.toNat < 8 → k ≠ liqSlot →
        Leg.read sSet (legPtrAt lData k) = Leg.read sA (legPtrAt lData k)) := by
    obtain ⟨D', M', H', L', hCtxSet, hDM, _, hActSet, _⟩ :=
      settle_dm (ok := fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) (bad := false) (buf := false) pfL
        (UInt64.lt_iff_toNat_lt.mp hLiqHi) hCtxA hLiqAct (hRA.mono (by decide)) hSet
        (fun h => by cases h) (.inr rfl) (.inl rfl) (.inr (.inl rfl)) (fun _ => .inr (.inr rfl))
    rw [hCtxSet.rd, hCtxSet.rm, hCtxSet.rl]
    have hVB : D'.vaultBalance = (Dex.read sA dData).vaultBalance :=
      congrArg (fun t => t.2.2.2) hDM.dex
    have hBkt : dexBucketSum D' = dexBucketSum (Dex.read sA dData) :=
      dexTrace_bucketSum_eq hDM.dexStep (fun _ hk => hk)
    have hMarkSet : M'.markPrice = (Market.read sA mData).markPrice := by
      have hK := congrArg (fun t => t.2.2.2.1) hDM.mkt
      simp only [Percolator.Verify.PromiseCoreWaveHandlers.keptOf, ↓reduceIte, Option.some.injEq] at hK
      exact congrArg Prod.fst hK
    exact ⟨hVB, Nat.le_of_eq hBkt, dm_to_mktRulesFrozen hDM, hMarkSet, hActSet,
      fun k hk hNe => Ctx.other_leg pfL (UInt64.lt_iff_toNat_lt.mp hLiqHi) hk hNe.symm hCtxSet⟩
  have hLiqSrSet := leg_sr_eq_of_noOi pfL hLiqHi hRA.2 hFSet
  have hLiqSideSet : (Leg.read sSet (legPtrAt lData liqSlot)).side = SIDE_FLAT ∨
      (Leg.read sSet (legPtrAt lData liqSlot)).side = side := by
    change sSet.readU8 (legPtrAt lData liqSlot + Leg.sideOff) = SIDE_FLAT ∨
      sSet.readU8 (legPtrAt lData liqSlot + Leg.sideOff) = side
    rw [hLiqSrSet.1]
    exact hLiqSideA
  obtain ⟨_, sCr, hCr, hTail1⟩ := (bind_ok_iff ..).mp hTail1
  obtain ⟨hFCr, hSCr⟩ := creditLegRaw_noOi hLiqHi (by
    have := hRSet.1
    omega) hCr
  have hCrPost := creditLegRaw_post_facts pfL hLiqHi (hRSet.mono (by decide)) hLiqSideSet hCr
  have hCrOth := creditLegRaw_other_leg pfL hLiqHi (hRSet.mono (by decide)) hCr
  have hRCr : StackRoom sCr 530 := ⟨by have := hSCr.1
                                       have := hRSet.1
                                       omega, Nat.le_trans hSCr.2 hRSet.2⟩
  obtain ⟨_, sIm, hIm, hTail1⟩ := (bind_ok_iff ..).mp hTail1
  obtain ⟨hFIm, hSIm, hImLe⟩ := requirePortfolioIm_im_le (by
    have := hRCr.1
    omega) hIm
  have hRIm : StackRoom sIm 140 := ⟨by have := hSIm.1
                                       have := hRCr.1
                                       omega, Nat.le_trans hSIm.2 hRCr.2⟩
  obtain ⟨_, sDeb, hDeb, hFree⟩ := (bind_ok_iff ..).mp hTail1
  obtain ⟨hFDeb, hSDeb, hDebRaw, hDebMin⟩ :=
    debitLegRaw_post hi (by
      have := hRIm.1
      omega) hRIm.2 hVm hVp pf.mp hDeb
  have hDebAux := debitLegRaw_cap_pnl_mm pf hi (hRIm.mono (by decide)) hDeb
  obtain ⟨hFFree, _⟩ := freeLegIfEmpty_foot hi hFree
  have hFreeCapLk := freeLegIfEmpty_cap_lock_eq hVp hi hFree
  let PM1 : Ptr → Prop := fun x =>
    Rec dData 136 x ∨ NoOiM mData x ∨ WSpan (mData + Market.activeLegsOff) 8 x ∨
    Rec fData 976 x ∨ Rec lData 976 x
  have hNoLegSubL : ∀ x, NoLegSRP lData liqSlot x → Rec lData 976 x := fun _ h => by
    simp only [NoLegSRP] at h
    exact h.1
  have hFPost : SymFrame PM1 sM sPost :=
    sf_trans
      (sf_trans
        (sf_trans (SymFrame.weaken hFAlloc fun _ h => .inr (.inr (.inr (.inr h))))
          (SymFrame.weaken hFSet fun _ h => h.elim .inl (fun h => h.elim (.inr ∘ .inl)
            (fun hL => .inr (.inr (.inr (.inr (hNoLegSubL _ hL))))))))
        (sf_trans (SymFrame.weaken hFCr fun _ h => h.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inr))
          (SymFrame.weaken hFIm fun _ h => False.elim h)))
      (sf_trans (SymFrame.weaken hFDeb fun _ h => h.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inl))
        (SymFrame.weaken hFFree fun _ h => .inr (.inr (.inr (.inl h)))))
  have hInMktAct (x : Ptr) (hW : WSpan (mData + Market.activeLegsOff) 8 x) : inSpan mData Market.size x := by
    have hOff := (wspan_off (m := mData) (c := Market.activeLegsOff) (k := 8) (x := x) (by decide)).mp hW
    have h1 : mData.toNat + Market.size.toNat < 2 ^ 64 := hVm.2
    have hFitAct : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat := by decide
    have hxN := x.toNat_lt
    have hmN := mData.toNat_lt
    rw [UInt64.toNat_sub] at hOff
    unfold inSpan
    omega
  have hDexMA : Dex.read sA dData = Dex.read sM dData :=
    Dex.read_eq_of_memStackOr hVd (hFAlloc.mem.to_memStackOr hRoom.2) fun x hx hW =>
      not_inSpan_of_spansDisjoint hDisjDL (rec_inSpan hVl (by decide) hW) hx
  have hF_SetPost : SymFrame (fun x => WSpan (mData + Market.activeLegsOff) 8 x ∨
      Rec fData 976 x ∨ Rec lData 976 x) sSet sPost :=
    sf_trans (sf_trans
        (SymFrame.weaken hFCr fun _ h => h.elim .inl (.inr ∘ .inr))
        (SymFrame.weaken hFIm fun _ h => False.elim h))
      (sf_trans
        (SymFrame.weaken hFDeb fun _ h => h.elim .inl (.inr ∘ .inl))
        (SymFrame.weaken hFFree fun _ h => .inr (.inl h)))
  have hDexSetPost : Dex.read sPost dData = Dex.read sSet dData :=
    Dex.read_eq_of_memStackOr hVd (hF_SetPost.mem.to_memStackOr hRSet.2) fun x hx hW => by
      rcases hW with hAct | hP | hL
      · exact not_inSpan_of_spansDisjoint pf.dm (hInMktAct x hAct) hx
      · exact not_inSpan_of_spansDisjoint pf.dp (rec_inSpan hVp (by decide) hP) hx
      · exact not_inSpan_of_spansDisjoint hDisjDL (rec_inSpan hVl (by decide) hL) hx
  have hMktMA : Market.read sA mData = Market.read sM mData :=
    Market.read_eq_of_memStackOr hVm (hFAlloc.mem.to_memStackOr hRoom.2) fun x hx hW =>
      not_inSpan_of_spansDisjoint hDisjML (rec_inSpan hVl (by decide) hW) hx
  have hMktSetOi := mkt_oi_eq_of_noOi pfL hRA.2 hFSet
  have hSetPostMktRd (off len : UInt64) (hFit : off.toNat + len.toNat ≤ Market.size.toNat)
      (hNoAct : off.toNat + len.toNat ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
      ∀ x, inSpanNat (mData + off) len.toNat x → sPost.mem x = sSet.mem x := fun x hx => by
    have hSp := sub_span_valid hVm hFit
    refine hF_SetPost.mem.to_memStackOr hRSet.2 x fun hW => hW.elim
      (fun hSt => by
        have := hSp.1
        unfold inSpanNat at hx
        omega)
      (fun hIn => by
        rcases hIn with hAct | hP | hL
        · have hWx := (wspan_off (m := mData) (c := off) (k := len.toNat) (x := x)
              (Nat.le_trans hFit (by decide))).mp (inSpan_to_wspan hSp.2 hx)
          have := (wspan_off (m := mData) (c := Market.activeLegsOff) (k := 8) (x := x) (by decide)).mp hAct
          omega
        · have hInM : inSpan mData Market.size x := by
            have h2 := hVm.2
            have hAdd : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hx
            unfold inSpan
            omega
          exact not_inSpan_of_spansDisjoint pf.mp (rec_inSpan hVp (by decide) hP) hInM
        · have hInM : inSpan mData Market.size x := by
            have h2 := hVm.2
            have hAdd : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hx
            unfold inSpan
            omega
          exact not_inSpan_of_spansDisjoint hDisjML (rec_inSpan hVl (by decide) hL) hInM)
  have hMktSetPost64 (off : UInt64) (hFit : off.toNat + 8 ≤ Market.size.toNat)
      (hNoAct : off.toNat + 8 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
      sPost.readU64 (mData + off) = sSet.readU64 (mData + off) :=
    readU64_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid hVm (off := off) (len := 8) hFit).2)
      (hSetPostMktRd off 8 hFit hNoAct)
  have hMktSetPostRules : mktRulesFrozen (Market.read sSet mData) (Market.read sPost mData) := by
    have hU16 (off : UInt64) (hFit : off.toNat + 2 ≤ Market.size.toNat)
        (hNoAct : off.toNat + 2 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
        sPost.readU16 (mData + off) = sSet.readU16 (mData + off) :=
      readU16_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid hVm (off := off) (len := 2) hFit).2)
        (hSetPostMktRd off 2 hFit hNoAct)
    have hU32 (off : UInt64) (hFit : off.toNat + 4 ≤ Market.size.toNat)
        (hNoAct : off.toNat + 4 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
        sPost.readU32 (mData + off) = sSet.readU32 (mData + off) :=
      readU32_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid hVm (off := off) (len := 4) hFit).2)
        (hSetPostMktRd off 4 hFit hNoAct)
    have hU64 (off : UInt64) (hFit : off.toNat + 8 ≤ Market.size.toNat)
        (hNoAct : off.toNat + 8 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
        sPost.readU64 (mData + off) = sSet.readU64 (mData + off) := hMktSetPost64 off hFit hNoAct
    have hPk (off : UInt64) (hFit : off.toNat + 32 ≤ Market.size.toNat)
        (hNoAct : off.toNat + 32 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
        readPubkey sPost (mData + off) = readPubkey sSet (mData + off) :=
      readPubkey_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid hVm (off := off) (len := 32) hFit).2)
        (hSetPostMktRd off 32 hFit hNoAct)
    exact ⟨hU32 Market.magicOff (by decide) (by decide),
      hPk Market.dexOff (by decide) (by decide),
      hPk Market.oracleAuthOff (by decide) (by decide),
      hPk Market.insuranceAuthOff (by decide) (by decide),
      hPk Market.bufferAuthOff (by decide) (by decide),
      hPk Market.rewardRecipientOff (by decide) (by decide),
      hU64 Market.marketIdOff (by decide) (by decide),
      hU64 Market.imBpsOff (by decide) (by decide),
      hU64 Market.mmBpsOff (by decide) (by decide),
      hU64 Market.liqFeeBpsOff (by decide) (by decide),
      hU64 Market.tradeFeeBpsOff (by decide) (by decide),
      hU64 Market.maxMoveBpsOff (by decide) (by decide),
      hU64 Market.maxOiOff (by decide) (by decide),
      hU64 Market.minMmOff (by decide) (by decide),
      hU64 Market.fundingCfgOff (by decide) (by decide),
      hU64 Market.maxStalenessOff (by decide) (by decide),
      hU16 Market.maxFrontBpsOff (by decide) (by decide)⟩
  have hF_ImPost : SymFrame (fun x => WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec fData 976 x) sIm sPost :=
    sf_trans hFDeb (SymFrame.weaken hFFree fun _ h => .inr h)
  have hLpImPost : PortfolioHeader.read sPost lData = PortfolioHeader.read sIm lData :=
    PortfolioHeader.read_eq_of_memStackOr (legLayout.hdrSpan_valid hVl)
      (hF_ImPost.mem.to_memStackOr hRIm.2) fun x hx hW => by
        have hInL : inSpan lData PflOff.size x := by
          unfold inSpan at hx ⊢
          have : PortfolioHeader.size.toNat = 144 := by decide
          have : PflOff.size.toNat = 976 := by decide
          omega
        rcases hW with hAct | hP
        · exact not_inSpan_of_spansDisjoint hDisjML hInL (hInMktAct x hAct)
        · exact not_inSpan_of_spansDisjoint hDisjPL hInL (rec_inSpan hVp (by decide) hP)
  have hF_MIm : SymFrame (fun x => Rec dData 136 x ∨ NoOiM mData x ∨
      WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec lData 976 x) sM sIm :=
    sf_trans (sf_trans
        (SymFrame.weaken hFAlloc fun _ h => .inr (.inr (.inr h)))
        (SymFrame.weaken hFSet fun _ h => h.elim .inl (fun h => h.elim (.inr ∘ .inl)
          (fun hL => .inr (.inr (.inr (hNoLegSubL _ hL)))))))
      (sf_trans
        (SymFrame.weaken hFCr fun _ h => h.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr))
        (SymFrame.weaken hFIm fun _ h => False.elim h))
  have hPflMIm : ∀ x, inSpan fData PflOff.size x → sIm.mem x = sM.mem x := fun x hx =>
    hF_MIm.mem.to_memStackOr hRoom.2 x fun hW => hW.elim
      (fun hSt => by
        have := hVp.1
        unfold inSpan at hx
        omega)
      (fun hIn => by
        rcases hIn with hD | hM | hAct | hL
        · exact not_inSpan_of_spansDisjoint pf.dp hx (rec_inSpan hVd (by decide) hD)
        · have hInM : inSpan mData Market.size x := by
            have h1 : mData.toNat + Market.size.toNat < 2 ^ 64 := hVm.2
            have hMkt : Market.size.toNat = 464 := by decide
            simp only [NoOiM, BankruptW] at hM
            have hSub : (x - mData).toNat < 464 := hM.1.2.1
            have hxN := x.toNat_lt
            have hmN := mData.toNat_lt
            rw [UInt64.toNat_sub] at hSub
            unfold inSpan
            omega
          exact not_inSpan_of_spansDisjoint pf.mp hx hInM
        · exact not_inSpan_of_spansDisjoint pf.mp hx (hInMktAct x hAct)
        · exact not_inSpan_of_spansDisjoint hDisjPL (rec_inSpan hVl (by decide) hL) hx)
  have hMktSetIm64 (off : UInt64) (hFit : off.toNat + 8 ≤ Market.size.toNat)
      (hNoAct : off.toNat + 8 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
      sIm.readU64 (mData + off) = sSet.readU64 (mData + off) := by
    have hF_SetIm : SymFrame (fun x => WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec lData 976 x) sSet sIm :=
      sf_trans hFCr (SymFrame.weaken hFIm fun _ h => False.elim h)
    have hSp := sub_span_valid hVm (off := off) (len := 8) hFit
    refine readU64_eq_of_mem_agree (Nat.le_of_lt hSp.2) fun x hx =>
      hF_SetIm.mem.to_memStackOr hRSet.2 x fun hW => hW.elim
        (fun hSt => by
          have := hSp.1
          unfold inSpanNat at hx
          omega)
        (fun hIn => by
          rcases hIn with hAct | hL
          · have hWx := (wspan_off (m := mData) (c := off) (k := 8) (x := x)
                (Nat.le_trans hFit (by decide))).mp (inSpan_to_wspan hSp.2 hx)
            have := (wspan_off (m := mData) (c := Market.activeLegsOff) (k := 8) (x := x) (by decide)).mp hAct
            omega
          · have hInM : inSpan mData Market.size x := by
              have h2 := hVm.2
              have hAdd : (mData + off).toNat = mData.toNat + off.toNat :=
                u64_add_toNat_noWrap (by omega)
              unfold inSpanNat at hx
              unfold inSpan
              omega
            exact not_inSpan_of_spansDisjoint hDisjML (rec_inSpan hVl (by decide) hL) hInM)
  have hMinMmIm : sIm.readU64 (mData + Market.minMmOff) = (Market.read sM mData).minMm := by
    have hMinSetA : (Market.read sSet mData).minMm = (Market.read sA mData).minMm :=
      hSetDm.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hMinAM : (Market.read sA mData).minMm = (Market.read sM mData).minMm :=
      congrArg Market.minMm hMktMA
    change (Market.read sIm mData).minMm = (Market.read sM mData).minMm
    exact (hMktSetIm64 Market.minMmOff (by decide) (by decide)).trans (hMinSetA.trans hMinAM)
  have hLegLPostCr : Leg.read sPost (legPtrAt lData liqSlot) = Leg.read sCr (legPtrAt lData liqSlot) := by
    have hF_CrPost : SymFrame (fun x => WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec fData 976 x) sCr sPost :=
      sf_trans (SymFrame.weaken hFIm fun _ h => False.elim h) hF_ImPost
    have hVlLiq := legSpanValid hVl hLiqHi
    have hInL_of_leg (x : Ptr) (hx : inSpan (legPtrAt lData liqSlot) Leg.size x) :
        inSpan lData PflOff.size x := by
      have hL := legPtrAt_toNat hVl hLiqHi
      have hPfl : PflOff.size.toNat = 976 := by decide
      have hLeg : Leg.size.toNat = 104 := by decide
      have hHi8 : liqSlot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLiqHi
      unfold inSpan at hx ⊢
      omega
    exact Leg.read_eq_of_memStackOr hVlLiq (hF_CrPost.mem.to_memStackOr hRCr.2) fun x hx hW => by
      rcases hW with hAct | hP
      · exact not_inSpan_of_spansDisjoint hDisjML (hInL_of_leg x hx) (hInMktAct x hAct)
      · exact not_inSpan_of_spansDisjoint hDisjPL (hInL_of_leg x hx) (rec_inSpan hVp (by decide) hP)
  have hPflHdrMIm : PortfolioHeader.read sIm fData = PortfolioHeader.read sM fData :=
    PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hVp) fun x hx =>
      (hPflMIm x (by
        unfold inSpan at hx ⊢
        have : PortfolioHeader.size.toNat = 144 := by decide
        have : PflOff.size.toNat = 976 := by decide
        omega)).symm
  have hLegMIm : Leg.read sIm (legPtrAt fData slotIdx) = Leg.read sM (legPtrAt fData slotIdx) := by
    have hVlVic := legSpanValid hVp hi
    refine Leg.read_eq_of_mem_agree hVlVic fun x hx => (hPflMIm x ?_).symm
    have hL := legPtrAt_toNat hVp hi
    have hPfl : PflOff.size.toNat = 976 := by decide
    have hLeg : Leg.size.toNat = 104 := by decide
    have hHi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    unfold inSpan at hx ⊢
    omega
  have hImRaw : sIm.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = rawB := by
    change (Leg.read sIm (legPtrAt fData slotIdx)).rawBasis = rawB
    rw [hLegMIm]
    exact hLegM.1
  have hImSide : sIm.readU8 (legPtrAt fData slotIdx + Leg.sideOff) = side := by
    change (Leg.read sIm (legPtrAt fData slotIdx)).side = side
    rw [hLegMIm]
    exact hLegM.2
  have hDebEq : sDeb.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = rawB - rawClose := by
    rw [hDebRaw, hImRaw]
  have hRawPost : (Leg.read sPost (legPtrAt fData slotIdx)).rawBasis = rawB - rawClose := by
    rcases Classical.em (0 < sDeb.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff)) with hPos | hLe
    · rw [freeLegIfEmpty_no_change hPos hFree]
      exact hDebEq
    · have hZero : sDeb.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = 0 := by
        apply UInt64.toNat_inj.mp
        have hNotLt : ¬ (0 < (sDeb.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff)).toNat) :=
          fun h => hLe (UInt64.lt_iff_toNat_lt.mpr h)
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega
      have hPostZero := freeLegIfEmpty_rawBasis_zero hVp hi hZero hFree
      change sPost.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = rawB - rawClose
      rw [hPostZero, ← hZero, hDebEq]
  have hRIm64 : StackRoom sIm 64 := ⟨by
    have := hRIm.1
    omega, hRIm.2⟩
  obtain ⟨hPostOthIm, hPostFreshSlot, _⟩ := debit_free_liq_post pf hi hRIm64 hDeb hFree
  have hPostOthM : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
      Leg.read sPost (legPtrAt fData k) = Leg.read sM (legPtrAt fData k) := fun k hk hNe => by
    rw [hPostOthIm k hk hNe]
    have hkLt : k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hk
    have hL := legPtrAt_toNat hVp hkLt
    have hPfl : PflOff.size.toNat = 976 := by decide
    have hLeg : Leg.size.toNat = 104 := by decide
    exact Leg.read_eq_of_mem_agree (legSpanValid hVp hkLt) fun x hx =>
      (hPflMIm x (by
        unfold inSpan at hx ⊢
        omega)).symm
  refine ⟨hFPost, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hRawPost, ?_, hPostOthM, hPostFreshSlot⟩
  · rw [hDexSetPost, hSetDm.1, hDexMA]
  · rw [hDexSetPost, ← hDexMA]
    exact hSetDm.2.1
  · change sPost.readU64 (mData + Market.oiLongOff) = (Market.read sM mData).oiLong
    rw [hMktSetPost64 Market.oiLongOff (by decide) (by decide)]
    exact hMktSetOi.1.trans (congrArg Market.oiLong hMktMA)
  · change sPost.readU64 (mData + Market.oiShortOff) = (Market.read sM mData).oiShort
    rw [hMktSetPost64 Market.oiShortOff (by decide) (by decide)]
    exact hMktSetOi.2.1.trans (congrArg Market.oiShort hMktMA)
  · change sPost.readU64 (mData + Market.rawBasisLongOff) = (Market.read sM mData).rawBasisLong
    rw [hMktSetPost64 Market.rawBasisLongOff (by decide) (by decide)]
    exact hMktSetOi.2.2.1.trans (congrArg Market.rawBasisLong hMktMA)
  · change sPost.readU64 (mData + Market.rawBasisShortOff) = (Market.read sM mData).rawBasisShort
    rw [hMktSetPost64 Market.rawBasisShortOff (by decide) (by decide)]
    exact hMktSetOi.2.2.2.1.trans (congrArg Market.rawBasisShort hMktMA)
  · change sPost.readU64 (mData + Market.adlLongOff) = (Market.read sM mData).adlLong
    rw [hMktSetPost64 Market.adlLongOff (by decide) (by decide)]
    exact hMktSetOi.2.2.2.2.1.trans (congrArg Market.adlLong hMktMA)
  · change sPost.readU64 (mData + Market.adlShortOff) = (Market.read sM mData).adlShort
    rw [hMktSetPost64 Market.adlShortOff (by decide) (by decide)]
    exact hMktSetOi.2.2.2.2.2.trans (congrArg Market.adlShort hMktMA)
  · exact mktRulesFrozen_trans (hMktMA ▸ hSetDm.2.2.1) hMktSetPostRules
  · rw [hLpImPost]
    exact hImLe
  · refine ⟨liqSlot, hLiqHi, ?_, ?_, ?_, ?_⟩
    · rw [hLegLPostCr, hCrPost.1, hSetDm.2.2.2.2.1]
      exact hLiqAct
    · rw [hLegLPostCr]
      exact hCrPost.2.1
    · rw [hLegLPostCr, hCrPost.2.2]
      have hSrRaw : (Leg.read sSet (legPtrAt lData liqSlot)).rawBasis =
          (Leg.read sA (legPtrAt lData liqSlot)).rawBasis := hLiqSrSet.2
      rw [hSrRaw, hLiqRawA]
    · intro k hk hNe
      have hkLt : k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hk
      have hF_CrPost : SymFrame (fun x => WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec fData 976 x) sCr sPost :=
        sf_trans (SymFrame.weaken hFIm fun _ h => False.elim h) hF_ImPost
      have hInL_of_leg (x : Ptr) (hx : inSpan (legPtrAt lData k) Leg.size x) : inSpan lData PflOff.size x := by
        have hL := legPtrAt_toNat hVl hkLt
        have hPfl : PflOff.size.toNat = 976 := by decide
        have hLeg : Leg.size.toNat = 104 := by decide
        unfold inSpan at hx ⊢
        omega
      have hPostCrK : Leg.read sPost (legPtrAt lData k) = Leg.read sCr (legPtrAt lData k) :=
        Leg.read_eq_of_memStackOr (legSpanValid hVl hkLt) (hF_CrPost.mem.to_memStackOr hRCr.2) fun x hx hW => by
          rcases hW with hAct | hP
          · exact not_inSpan_of_spansDisjoint hDisjML (hInL_of_leg x hx) (hInMktAct x hAct)
          · exact not_inSpan_of_spansDisjoint hDisjPL (hInL_of_leg x hx) (rec_inSpan hVp (by decide) hP)
      exact hPostCrK.trans ((hCrOth k hk hNe).trans ((hSetDm.2.2.2.2.2 k hk hNe).trans (hLiqOthAlloc k hk hNe)))
  · rw [hFreeCapLk.1, hFreeCapLk.2, hDebAux.1, hPflHdrMIm, hLegMIm]
  · intro hL1Pos
    have hDebPos : 0 < sDeb.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) := by
      rcases Classical.em (0 < sDeb.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff)) with hPos | hLe
      · exact hPos
      · have hZero : sDeb.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) = 0 := by
          apply UInt64.toNat_inj.mp
          have hNotLt : ¬ (0 < (sDeb.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff)).toNat) :=
            fun h => hLe (UInt64.lt_iff_toNat_lt.mpr h)
          have h0 : (0 : UInt64).toNat = 0 := rfl
          omega
        have hPostZero := freeLegIfEmpty_rawBasis_zero hVp hi hZero hFree
        change 0 < sPost.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) at hL1Pos
        rw [hPostZero] at hL1Pos
        exact absurd hL1Pos (by decide)
    have hPostEqDeb : sPost = sDeb := freeLegIfEmpty_no_change hDebPos hFree
    have hNeRawB : rawClose ≠ rawB := by
      intro hEq
      rw [hEq, UInt64.sub_self] at hDebEq
      rw [hDebEq] at hDebPos
      exact absurd hDebPos (by decide)
    have hMinLe : (Market.read sM mData).minMm ≤ sDeb.readU64 (legPtrAt fData slotIdx + Leg.cachedMmOff) := by
      rw [← hMinMmIm]
      exact hDebMin hDebPos (hImSide ▸ hSideNe)
    have hOiLIm : (Market.read sIm mData).oiLong = (Market.read sM mData).oiLong :=
      (hMktSetIm64 Market.oiLongOff (by decide) (by decide)).trans
        (hMktSetOi.1.trans (congrArg Market.oiLong hMktMA))
    have hOiSIm : (Market.read sIm mData).oiShort = (Market.read sM mData).oiShort :=
      (hMktSetIm64 Market.oiShortOff (by decide) (by decide)).trans
        (hMktSetOi.2.1.trans (congrArg Market.oiShort hMktMA))
    have hRbLIm : (Market.read sIm mData).rawBasisLong = (Market.read sM mData).rawBasisLong :=
      (hMktSetIm64 Market.rawBasisLongOff (by decide) (by decide)).trans
        (hMktSetOi.2.2.1.trans (congrArg Market.rawBasisLong hMktMA))
    have hRbSIm : (Market.read sIm mData).rawBasisShort = (Market.read sM mData).rawBasisShort :=
      (hMktSetIm64 Market.rawBasisShortOff (by decide) (by decide)).trans
        (hMktSetOi.2.2.2.1.trans (congrArg Market.rawBasisShort hMktMA))
    have hMarkIm : (Market.read sIm mData).markPrice = (Market.read sM mData).markPrice :=
      (hMktSetIm64 Market.markPriceOff (by decide) (by decide)).trans
        (hSetDm.2.2.2.1.trans (congrArg Market.markPrice hMktMA))
    have hMmBpsIm : (Market.read sIm mData).mmBps = (Market.read sM mData).mmBps :=
      (hMktSetIm64 Market.mmBpsOff (by decide) (by decide)).trans
        (hSetDm.2.2.1.2.2.2.2.2.2.2.2.1.trans (congrArg Market.mmBps hMktMA))
    have hCachedEq : (Leg.read sDeb (legPtrAt fData slotIdx)).cachedMm.toNat =
        newMarginNat { Leg.read sM (legPtrAt fData slotIdx) with rawBasis := rawB - rawClose }
          (Market.read sM mData) (Market.read sM mData).mmBps := by
      have h1 := hDebAux.2.2 hDebPos
      rw [h1, hLegMIm]
      have hR : (Leg.read sM (legPtrAt fData slotIdx)).rawBasis = rawB := hLegM.1
      rw [hR]
      unfold newMarginNat effNat
      have hMinMmIm' : (Market.read sIm mData).minMm = (Market.read sM mData).minMm := hMinMmIm
      rw [hOiLIm, hOiSIm, hRbLIm, hRbSIm, hMarkIm, hMmBpsIm, hMinMmIm']
    rw [hPostEqDeb]
    exact ⟨hNeRawB, hDebAux.2.1.trans (congrArg Leg.posPnl hLegMIm), hCachedEq, hMinLe⟩

/-! ### 3. Mode 1 Takeover, Partial Remainder, Solvency & Frame (`LiquidateMode1TakeoverAndPartial`) -/

theorem liquidateMode1TakeoverAndPartial_proved : LiquidateMode1TakeoverAndPartial := by
  intro c pid ms sg ix S hLive _ hIx2 hOp hMode1 hOk
  obtain ⟨sPost, hRun⟩ := coreOk_true_iff_op12.mp hOk
  have hH := dispatch_op12 S.bounds hOp hRun
  obtain ⟨M⟩ := peel_to_mode S.bounds hH
  have hTail := M.hTail
  unfold liqModeTail at hTail
  simp only [hMode1, beq_self_eq_true, ↓reduceIte] at hTail
  obtain ⟨hSf0Raw, hTail⟩ := bind_require_ok hTail
  have hSf0 : M.shortfall = 0 := beq_iff_eq.mp hSf0Raw
  obtain ⟨hGe9, hTail⟩ := bind_require_ok hTail
  have hLenGe9 : 9 ≤ ms.length := by
    have hBnd : ms.length ≤ MAX_TX_ACCOUNTS := S.count
    have hN : (UInt64.ofNat ms.length).toNat = ms.length :=
      UInt64.toNat_ofNat_of_lt' (by
        have : MAX_TX_ACCOUNTS < UInt64.size := by decide
        omega)
    have h9 : (9 : UInt64).toNat = 9 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp (by simpa using hGe9)
    omega
  cases hRest : M.P.rest with
  | nil =>
    have hMs := M.P.hMs
    rw [hRest] at hMs
    simp [hMs] at hLenGe9
  | cons liqPfl r1 =>
    cases r1 with
    | nil =>
      have hMs := M.P.hMs
      rw [hRest] at hMs
      simp [hMs] at hLenGe9
    | cons liqOwner tail =>
      have hMs9 : ms = M.P.dex :: M.P.mkt :: M.P.pfl :: M.P.liqTok :: M.P.mint :: M.P.vault ::
          M.P.tok :: liqPfl :: liqOwner :: tail :=
        M.P.hMs.trans (by rw [hRest])
      let b9 : TxSlotBundle c ms sg ix pid 9 :=
        mkStrictBundle M.P.b.hB hLenGe9 (fun i => nodup_isDup_false S.keys (Nat.lt_of_lt_of_le i.isLt hLenGe9))
      have hKey0 : b9.key 0 = M.P.dex.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [hMs9]
        rfl
      have hKey1 : b9.key 1 = M.P.mkt.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [hMs9]
        rfl
      have hKey2 : b9.key 2 = M.P.pfl.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [hMs9]
        rfl
      have hKey3 : b9.key 3 = M.P.liqTok.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [hMs9]
        rfl
      have hKey5 : b9.key 5 = M.P.vault.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [hMs9]
        rfl
      have hKey7 : b9.key ⟨7, by decide⟩ = liqPfl.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [hMs9]
        rfl
      have hKey8 : b9.key ⟨8, by decide⟩ = liqOwner.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [hMs9]
        rfl
      have hUnch7 : ∀ x, inSlotFull (b9.slotPtr 7) (b9.acct ⟨7, by decide⟩).data.size x →
          M.sM.mem x = b9.sPre.mem x := mode1_slot_unch M S.keys hLenGe9 ⟨7, by decide⟩ (by decide)
      have hUnch8 : ∀ x, inSlotFull (b9.slotPtr 8) (b9.acct ⟨8, by decide⟩).data.size x →
          M.sM.mem x = b9.sPre.mem x := mode1_slot_unch M S.keys hLenGe9 ⟨8, by decide⟩ (by decide)
      have hN6 := mode1_nextCursor_eq M S.keys hLenGe9 ⟨6, by decide⟩ (by decide) (by decide)
      have hN7 := mode1_nextCursor_eq M S.keys hLenGe9 ⟨7, by decide⟩ (by decide) (by decide)
      obtain ⟨liqPflV, sN1, hC1, hTail⟩ := (bind_ok_iff ..).mp hTail
      have hEq1 := hC1.symm.trans hN6
      injection hEq1 with hP7 hS1
      subst hP7
      subst sN1
      obtain ⟨liqOwnV, sN2, hC2, hTail⟩ := (bind_ok_iff ..).mp hTail
      have hEq2 := hC2.symm.trans hN7
      injection hEq2 with hP8 hS2
      subst hP8
      subst sN2
      obtain ⟨_, sND1, hND1, hTail⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨_, hS3⟩ := (requireNonDup_ok_iff ..).mp hND1
      subst sND1
      obtain ⟨_, sND2, hND2, hTail⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨_, hS4⟩ := (requireNonDup_ok_iff ..).mp hND2
      subst sND2
      obtain ⟨_, sSg, hSg, hTail⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨hSig8Raw, hS5⟩ := (requireSigner_ok_iff ..).mp hSg
      subst sSg
      obtain ⟨_, sWr, hWr, hTail⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨hWr7Raw, hS6⟩ := (requireWritable_ok_iff ..).mp hWr
      subst sWr
      obtain ⟨_, hTail⟩ := PeelFrameAuto.bind_requireKeyNe_ok hTail
      obtain ⟨⟨_, hLen7M, _⟩, hTail⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hTail
      obtain ⟨_, sRDex, hRDex, hTail⟩ := (bind_ok_iff ..).mp hTail
      unfold PortfolioHeader.require_dex at hRDex
      obtain ⟨hDexEqM, hS7⟩ := (requireKeyEq_ok_iff ..).mp hRDex
      subst sRDex
      obtain ⟨_, sROwn, hROwn, hTail⟩ := (bind_ok_iff ..).mp hTail
      unfold PortfolioHeader.require_owner at hROwn
      obtain ⟨hOwnEqM, hS8⟩ := (requireKeyEq_ok_iff ..).mp hROwn
      subst sROwn
      have hInfo7 := b9.slot_info (i := ⟨7, by decide⟩) rfl
      have hInfo8 := b9.slot_info (i := ⟨8, by decide⟩) rfl
      have h8Lo : (b9.slotPtr 8).toNat + 88 + (b9.acct ⟨8, by decide⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo8.2.1
      have h7Lo : (b9.slotPtr 7).toNat + 88 + (b9.acct ⟨7, by decide⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo7.2.1
      have hInSg : liqOwner.key ∈ sg := by
        have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
        have hAdd : (b9.slotPtr 8 + ABI.accIsSignerOffset).toNat = (b9.slotPtr 8).toNat + 1 :=
          u64_add_toNat_noWrap (by omega)
        have hSigEq := hUnch8 (b9.slotPtr 8 + ABI.accIsSignerOffset) (by
          unfold inSlotFull inSpanNat
          exact ⟨by omega, by omega⟩)
        have hSigPre : b9.sPre.readU8 (b9.slotPtr 8 + ABI.accIsSignerOffset) ≠ 0 := by
          change M.sM.mem (b9.slotPtr 8 + ABI.accIsSignerOffset) ≠ 0 at hSig8Raw
          change b9.sPre.mem (b9.slotPtr 8 + ABI.accIsSignerOffset) ≠ 0
          rwa [← hSigEq]
        rw [← hKey8]
        exact hInfo8.2.2.2.2.2.2.2.1.mp hSigPre
      have hWrt7 : metaIsWritable ms (b9.key ⟨7, by decide⟩) = true := by
        have h2 : ABI.accIsWritableOffset.toNat = 2 := rfl
        have hAdd : (b9.slotPtr 7 + ABI.accIsWritableOffset).toNat = (b9.slotPtr 7).toNat + 2 :=
          u64_add_toNat_noWrap (by omega)
        have hWrEq := hUnch7 (b9.slotPtr 7 + ABI.accIsWritableOffset) (by
          unfold inSlotFull inSpanNat
          exact ⟨by omega, by omega⟩)
        have hWrPre : b9.sPre.readU8 (b9.slotPtr 7 + ABI.accIsWritableOffset) ≠ 0 := by
          change M.sM.mem (b9.slotPtr 7 + ABI.accIsWritableOffset) ≠ 0 at hWr7Raw
          change b9.sPre.mem (b9.slotPtr 7 + ABI.accIsWritableOffset) ≠ 0
          rwa [← hWrEq]
        exact hInfo7.2.2.2.2.2.2.2.2.1.mp hWrPre
      have hSz7 : (b9.acct ⟨7, by decide⟩).data.size = PflOff.size.toNat := by
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hAdd : (b9.slotPtr 7 + ABI.accDataLenOffset).toNat = (b9.slotPtr 7).toNat + 80 :=
          u64_add_toNat_noWrap (by omega)
        have hLenEq : M.sM.readU64 (b9.slotPtr 7 + ABI.accDataLenOffset) =
            b9.sPre.readU64 (b9.slotPtr 7 + ABI.accDataLenOffset) :=
          readU64_eq_of_mem_agree (by omega) fun x hx => hUnch7 x (by
            unfold inSpanNat at hx
            unfold inSlotFull inSpanNat
            exact ⟨by omega, by omega⟩)
        have hPreLen : b9.sPre.readU64 (b9.slotPtr 7 + ABI.accDataLenOffset) = PflOff.size :=
          hLenEq.symm.trans hLen7M
        have hRaw := hInfo7.2.2.2.2.2.2.1
        have hEqNat : (UInt64.ofNat (b9.acct ⟨7, by decide⟩).data.size).toNat = PflOff.size.toNat :=
          congrArg UInt64.toNat (hRaw.symm.trans hPreLen)
        have hMod := UInt64.toNat_ofNat_of_lt' (by
          have : (b9.acct ⟨7, by decide⟩).data.size < 2 ^ 64 := by omega
          exact this)
        omega
      have hNe72 : liqPfl.key ≠ M.P.pfl.key := by
        have hNd := S.keys
        rw [hMs9] at hNd
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
        exact Ne.symm hNd.2.2.1.2.2.2.2.1
      have hPfl7Pre : PortfolioHeader.read b9.sPre (b9.dataPtr 7) =
          PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data := by
        have hFit : PortfolioHeader.size.toNat ≤ (b9.acct ⟨7, by decide⟩).data.size := by
          have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
          omega
        have hEq : PortfolioHeader.readBytes (c.acctOrEmpty (b9.key ⟨7, by decide⟩)).data =
            PortfolioHeader.read b9.sPre (b9.dataPtr 7) :=
          PortfolioHeader.readBytes_eq_read_pre b9 rfl hFit
        rw [hKey7] at hEq
        exact hEq.symm
      have hData7Eq : ∀ x, inSpanNat (b9.dataPtr 7) PflOff.size.toNat x → M.sM.mem x = b9.sPre.mem x := by
        intro x hx
        have hDP7 : b9.dataPtr 7 = b9.slotPtr 7 + 88 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hD : (b9.dataPtr 7).toNat = (b9.slotPtr 7).toNat + 88 := by
          rw [hDP7]
          exact u64_add_toNat_noWrap (by omega)
        exact hUnch7 x (by
          unfold inSpanNat at hx
          unfold inSlotFull inSpanNat
          omega)
      have hVl : SpanValid (b9.dataPtr 7) PflOff.size := by
        have h1 : ACC_MEM_LO.toNat ≤ (b9.slotPtr 7).toNat := hInfo7.1
        have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hDP7 : b9.dataPtr 7 = b9.slotPtr 7 + 88 := rfl
        have hAdd : (b9.dataPtr 7).toNat = (b9.slotPtr 7).toNat + 88 := by
          rw [hDP7]
          exact u64_add_toNat_noWrap (by omega)
        exact ⟨by omega, by omega⟩
      have hDexEqM' : readPubkey M.sM (b9.dataPtr 7 + PortfolioHeader.dexOff) =
          readPubkey M.sM (AccountView.keyPtr (b9.slotPtr 0)) := hDexEqM
      have hOwnEqM' : readPubkey M.sM (b9.dataPtr 7 + PortfolioHeader.ownerOff) =
          readPubkey M.sM (AccountView.keyPtr (b9.slotPtr 8)) := hOwnEqM
      have hLiqDexEq : (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).dex = M.P.dex.key := by
        rw [← hPfl7Pre]
        have hRdDex : readPubkey M.sM (b9.dataPtr 7 + PortfolioHeader.dexOff) =
            readPubkey b9.sPre (b9.dataPtr 7 + PortfolioHeader.dexOff) := by
          have hSp := sub_span_valid hVl (off := PortfolioHeader.dexOff) (len := 32) (by decide)
          have h32 : (32 : UInt64).toNat = 32 := rfl
          refine readPubkey_eq_of_mem_agree (by
            have := hSp.2
            omega) fun x hx => hData7Eq x (by
              have hFit : PortfolioHeader.dexOff.toNat + 32 ≤ PflOff.size.toNat := by decide
              have hAdd : (b9.dataPtr 7 + PortfolioHeader.dexOff).toNat =
                  (b9.dataPtr 7).toNat + PortfolioHeader.dexOff.toNat :=
                u64_add_toNat_noWrap (by
                  have := hVl.2
                  omega)
              unfold inSpanNat at hx ⊢
              omega)
        have hKey0M : readPubkey M.sM (AccountView.keyPtr (b9.slotPtr 0)) =
            readPubkey b9.sPre (AccountView.keyPtr (b9.slotPtr 0)) := by
          have hInfo0 := b9.slot_info (i := 0) rfl
          have h0Lo : (b9.slotPtr 0).toNat + 88 + (b9.acct 0).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
          have h0Acc : ACC_MEM_LO.toNat ≤ (b9.slotPtr 0).toNat := hInfo0.1
          have hKp0 : AccountView.keyPtr (b9.slotPtr 0) = b9.slotPtr 0 + ABI.accKeyOffset := rfl
          have h8 : ABI.accKeyOffset.toNat = 8 := rfl
          have hAdd : (b9.slotPtr 0 + ABI.accKeyOffset).toNat = (b9.slotPtr 0).toNat + 8 :=
            u64_add_toNat_noWrap (by omega)
          refine readPubkey_eq_of_mem_agree (by
            rw [hKp0]
            omega) fun x hx => by
              rw [hKp0] at hx
              unfold inSpanNat at hx
              have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by omega
              have hInFull0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
                  (c.acctOrEmpty (ms[0]'(by omega)).key).data.size x := by
                have hEqS : accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 = b9.slotPtr 0 := rfl
                have hEqSz : (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = (b9.acct 0).data.size := rfl
                unfold inSlotFull inSpanNat
                rw [hEqS, hEqSz]
                omega
              refine M.hFrame x hLo ?_ ?_
              · rintro ⟨i, _, hNdI, hInData⟩
                by_cases hI0 : i.val = 0
                · have hD : M.P.b.dataPtr i.val = b9.slotPtr 0 + 88 := by
                    rw [hI0]
                    rfl
                  have h88 : (88 : UInt64).toNat = 88 := rfl
                  have hP88 : (b9.slotPtr 0 + 88).toNat = (b9.slotPtr 0).toNat + 88 :=
                    u64_add_toNat_noWrap (by omega)
                  unfold inSpanNat at hInData
                  rw [hD, hP88] at hInData
                  omega
                · have hiLt : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt M.P.b.hLen
                  have hInfoI := M.P.b.slot_info hNdI
                  have hP88I : (M.P.b.slotPtr i.val + 88).toNat = (M.P.b.slotPtr i.val).toNat + 88 := by
                    have h88 : (88 : UInt64).toNat = 88 := rfl
                    have := hInfoI.2.1
                    exact u64_add_toNat_noWrap (by omega)
                  have hInFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val)
                      (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size x := by
                    have hEqS : accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val = M.P.b.slotPtr i.val := rfl
                    have hEqSz : (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size = (M.P.b.acct i).data.size := rfl
                    have hD : M.P.b.dataPtr i.val = M.P.b.slotPtr i.val + 88 := rfl
                    unfold inSlotFull inSpanNat
                    rw [hEqS, hEqSz]
                    unfold inSpanNat at hInData
                    rw [hD, hP88I] at hInData
                    omega
                  exact inSlotFull_disjoint_of_ne c ms sg ix pid M.P.b.hB hiLt (by omega)
                    hI0 (M.P.b.hNonDup i hNdI) (b9.hNonDup 0 rfl) hInFull0 hInFullI
              · rintro ⟨i, hiM, hNdI, hInSlot⟩
                have hiLt : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt M.P.b.hLen
                have hNe : i.val ≠ 0 := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hiM
                  omega
                exact inSlotFull_disjoint_of_ne c ms sg ix pid M.P.b.hB hiLt (by omega)
                  hNe (M.P.b.hNonDup i hNdI) (b9.hNonDup 0 rfl) hInFull0 hInSlot
        have hKey0Pre : readPubkey b9.sPre (AccountView.keyPtr (b9.slotPtr 0)) = M.P.dex.key := by
          rw [← hKey0]
          exact (b9.slot_info (i := 0) rfl).2.2.2.1
        change readPubkey b9.sPre (b9.dataPtr 7 + PortfolioHeader.dexOff) = M.P.dex.key
        rw [← hRdDex, hDexEqM', hKey0M, hKey0Pre]
      have hLiqOwnEq : (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).owner = liqOwner.key := by
        rw [← hPfl7Pre]
        have hRdOwn : readPubkey M.sM (b9.dataPtr 7 + PortfolioHeader.ownerOff) =
            readPubkey b9.sPre (b9.dataPtr 7 + PortfolioHeader.ownerOff) := by
          have hSp := sub_span_valid hVl (off := PortfolioHeader.ownerOff) (len := 32) (by decide)
          have h32 : (32 : UInt64).toNat = 32 := rfl
          refine readPubkey_eq_of_mem_agree (by
            have := hSp.2
            omega) fun x hx => hData7Eq x (by
              have hFit : PortfolioHeader.ownerOff.toNat + 32 ≤ PflOff.size.toNat := by decide
              have hAdd : (b9.dataPtr 7 + PortfolioHeader.ownerOff).toNat =
                  (b9.dataPtr 7).toNat + PortfolioHeader.ownerOff.toNat :=
                u64_add_toNat_noWrap (by
                  have := hVl.2
                  omega)
              unfold inSpanNat at hx ⊢
              omega)
        have hKey8M : readPubkey M.sM (AccountView.keyPtr (b9.slotPtr 8)) =
            readPubkey b9.sPre (AccountView.keyPtr (b9.slotPtr 8)) := by
          have hKp8 : AccountView.keyPtr (b9.slotPtr 8) = b9.slotPtr 8 + ABI.accKeyOffset := rfl
          have h8 : ABI.accKeyOffset.toNat = 8 := rfl
          have hAdd : (b9.slotPtr 8 + ABI.accKeyOffset).toNat = (b9.slotPtr 8).toNat + 8 :=
            u64_add_toNat_noWrap (by omega)
          refine readPubkey_eq_of_mem_agree (by
            rw [hKp8]
            omega) fun x hx => hUnch8 x (by
              rw [hKp8] at hx
              unfold inSpanNat at hx
              unfold inSlotFull inSpanNat
              omega)
        have hKey8Pre : readPubkey b9.sPre (AccountView.keyPtr (b9.slotPtr 8)) = liqOwner.key := by
          rw [← hKey8]
          exact hInfo8.2.2.2.1
        change readPubkey b9.sPre (b9.dataPtr 7 + PortfolioHeader.ownerOff) = liqOwner.key
        rw [← hRdOwn, hOwnEqM', hKey8M, hKey8Pre]
      -- Peel oiSide > 0
      have hTailAfterOi : (do
          let liqSlot ← findOrAllocLegSlot (b9.dataPtr 7) (AccountView.keyPtr (b9.slotPtr 1))
            (M.P.b.sPre.readU64 (M.P.b.dataPtr 1 + Market.marketIdOff))
          let liqSide ← Leg.get_side (legPtrAt (b9.dataPtr 7) liqSlot)
          SolanaM.require (liqSide == SIDE_FLAT || liqSide == M.side) PErr.invalidSide
          let _ ← settleAndRefreshLeg (b9.dataPtr 0) (b9.dataPtr 1) (b9.dataPtr 7) liqSlot M.curSlot false
          creditLegRaw (b9.dataPtr 1) (b9.dataPtr 7) liqSlot M.side M.rawClose M.curSlot
          requirePortfolioIm (b9.dataPtr 7) M.freshCtx M.curSlot
          debitLegRaw (b9.dataPtr 1) (b9.dataPtr 2) M.slotIdx M.rawClose M.curSlot
          freeLegIfEmpty (b9.dataPtr 2) M.slotIdx) M.sM = .ok () sPost := by
        by_cases hL : (M.side == SIDE_LONG) = true
        · simp only [hL, ↓reduceIte] at hTail
          obtain ⟨_, sOi, hOi, hTail⟩ := (bind_ok_iff ..).mp hTail
          obtain ⟨_, hSOi⟩ := (loadU64_ok_iff ..).mp hOi
          subst sOi
          exact (bind_require_ok hTail).2
        · simp only [hL] at hTail
          obtain ⟨_, sOi, hOi, hTail⟩ := (bind_ok_iff ..).mp hTail
          obtain ⟨_, hSOi⟩ := (loadU64_ok_iff ..).mp hOi
          subst sOi
          exact (bind_require_ok hTail).2
      -- Build PFrame for taker (dData, mData, lData) and disjointness lData vs fData
      let dData := b9.dataPtr 0
      let mData := b9.dataPtr 1
      let fData := b9.dataPtr 2
      let lData := b9.dataPtr 7
      have hVd : SpanValid dData Dex.size := M.pf.vd
      have hVm : SpanValid mData Market.size := M.pf.vm
      have hVp : SpanValid fData PflOff.size := M.pf.vp
      have hDisjDL : spansDisjoint dData Dex.size lData PflOff.size :=
        b9.lift_disj_data (i := 0) (j := ⟨7, by decide⟩) (by decide) rfl rfl
          (by have : (b9.acct 0).data.size = Dex.size.toNat := M.P.hSz0
              omega) (by omega)
      have hDisjML : spansDisjoint mData Market.size lData PflOff.size :=
        b9.lift_disj_data (i := 1) (j := ⟨7, by decide⟩) (by decide) rfl rfl
          (by have : (b9.acct 1).data.size = Market.size.toNat := M.P.hSz1
              omega) (by omega)
      have hDisjPL : spansDisjoint fData PflOff.size lData PflOff.size :=
        b9.lift_disj_data (i := 2) (j := ⟨7, by decide⟩) (by decide) rfl rfl
          (by have : (b9.acct 2).data.size = PflOff.size.toNat := M.P.hSz2
              omega) (by omega)
      have pfL : PFrame dData mData lData := ⟨hVd, hVm, hVl, M.pf.dm, hDisjDL, hDisjML⟩
      obtain ⟨hFPost, hDexVbPost, hDexBktPost, hMktBody, hLpImPost, hTakerLeg, hCapLkPost,
          hRawPost, hRemPost, hPostOthM, hPostFreshSlot⟩ :=
        mode1_body_spec M.pf pfL hDisjPL M.hi M.hSideNe M.hRoom M.hLegM hTailAfterOi
      let PM1 : Ptr → Prop := fun x =>
        Rec dData 136 x ∨ NoOiM mData x ∨ WSpan (mData + Market.activeLegsOff) 8 x ∨
        Rec fData 976 x ∨ Rec lData 976 x
      have hPostMso : MemStackOr M.sM sPost PM1 := hFPost.mem.to_memStackOr M.hRoom.2
      have hInMktAct (x : Ptr) (hW : WSpan (mData + Market.activeLegsOff) 8 x) : inSpan mData Market.size x := by
        have hOff := (wspan_off (m := mData) (c := Market.activeLegsOff) (k := 8) (x := x) (by decide)).mp hW
        have h1 : mData.toNat + Market.size.toNat < 2 ^ 64 := hVm.2
        have hFitAct : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat := by decide
        have hxN := x.toNat_lt
        have hmN := mData.toNat_lt
        rw [UInt64.toNat_sub] at hOff
        unfold inSpan
        omega
      have hVl' : SpanValid lData PflOff.size := hVl
      have hIn0127 : ∀ x, PM1 x → b9.inDirtyDataSlots [0, 1, 2, 7] x := by
        intro x hx
        rcases hx with hD | hM | hAct | hP | hL
        · refine ⟨0, by simp, rfl, ?_⟩
          have hIn := rec_inSpan hVd (by decide) hD
          unfold inSpan at hIn
          unfold inSpanNat
          have hSz0 : (b9.acct 0).data.size = Dex.size.toNat := M.P.hSz0
          change dData.toNat ≤ x.toNat ∧
            x.toNat < dData.toNat + ((b9.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat)
          omega
        · refine ⟨1, by simp, rfl, ?_⟩
          have h1 : mData.toNat + Market.size.toNat < 2 ^ 64 := hVm.2
          have hMkt : Market.size.toNat = 464 := by decide
          simp only [NoOiM, BankruptW] at hM
          have hSub : (x - mData).toNat < 464 := hM.1.2.1
          have hxN := x.toNat_lt
          have hmN := mData.toNat_lt
          rw [UInt64.toNat_sub] at hSub
          unfold inSpanNat
          have hSz1 : (b9.acct 1).data.size = Market.size.toNat := M.P.hSz1
          change mData.toNat ≤ x.toNat ∧
            x.toNat < mData.toNat + ((b9.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat)
          omega
        · refine ⟨1, by simp, rfl, ?_⟩
          have hIn := hInMktAct x hAct
          unfold inSpan at hIn
          unfold inSpanNat
          have hSz1 : (b9.acct 1).data.size = Market.size.toNat := M.P.hSz1
          change mData.toNat ≤ x.toNat ∧
            x.toNat < mData.toNat + ((b9.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat)
          omega
        · refine ⟨2, by simp, rfl, ?_⟩
          have hIn := rec_inSpan hVp (by decide) hP
          unfold inSpan at hIn
          unfold inSpanNat
          have hSz2 : (b9.acct 2).data.size = PflOff.size.toNat := M.P.hSz2
          change fData.toNat ≤ x.toNat ∧
            x.toNat < fData.toNat + ((b9.acct 2).data.size + ABI.maxPermittedDataIncrease.toNat)
          omega
        · refine ⟨⟨7, by decide⟩, by simp, rfl, ?_⟩
          have hIn := rec_inSpan hVl' (by decide) hL
          unfold inSpan at hIn
          unfold inSpanNat
          change lData.toNat ≤ x.toNat ∧
            x.toNat < lData.toNat + ((b9.acct ⟨7, by decide⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
          omega
      have hFramePost : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ b9.inDirtyDataSlots [0, 1, 2, 7] x → ¬ b9.inDirtySlots [5, 3] x →
          sPost.mem x = b9.sPre.mem x := fun x hLo hN0127 hN53 => by
        have hN012 : ¬ M.P.b.inDirtyDataSlots [0, 1, 2] x := by
          rintro ⟨i, hi, _, hIn⟩
          refine hN0127 ⟨⟨i.val, by omega⟩, ?_, rfl, hIn⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
          omega
        have hN53_7 : ¬ M.P.b.inDirtySlots [5, 3] x := by
          rintro ⟨i, hi, _, hIn⟩
          refine hN53 ⟨⟨i.val, by omega⟩, ?_, rfl, hIn⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
          omega
        exact (hPostMso x fun hW => hW.elim
          (fun hSt => by
            have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            omega)
          (fun hIn => hN0127 (hIn0127 x hIn))).trans (M.hFrame x hLo hN012 hN53_7)
      have hFrameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ b9.inDirtySlots [0, 1, 2, 7, 5, 3] x → sPost.mem x = b9.sPre.mem x := fun x hLo hN =>
        hFramePost x hLo
          (fun hD => hN (b9.inDirtyDataSlots_sub_inDirtySlots (by
            obtain ⟨i, hi, hNd, hIn⟩ := hD
            exact ⟨i, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
                         omega, hNd, hIn⟩)))
          (fun ⟨i, hi, hNd, hIn⟩ => hN ⟨i, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
                                              omega, hNd, hIn⟩)
      -- Commit readback for slots 0, 1, 2, 7 on b9
      have hWrt0 : metaIsWritable ms (b9.key 0) = true := by
        rw [hKey0]
        exact M.P.hWr0
      have hWrt1 : metaIsWritable ms (b9.key 1) = true := by
        rw [hKey1]
        exact M.P.hWr1
      have hWrt2 : metaIsWritable ms (b9.key 2) = true := by
        rw [hKey2]
        exact M.P.hWr2
      obtain ⟨d', hD'Acc, hD'Sz, hD'1, _, hD'4, hD'8, hD'32⟩ :=
        commit_slot_readback b9 (j := 0) rfl (by decide) hWrt0 hLive.1 (by
          have : (b9.acct 0).data.size = Dex.size.toNat := M.P.hSz0
          rw [this]
          decide) hFramePost
      obtain ⟨m', hM'Acc, hM'Sz, hM'1, hM'2, hM'4, hM'8, hM'32⟩ :=
        commit_slot_readback b9 (j := 1) rfl (by decide) hWrt1 hLive.1 (by
          have : (b9.acct 1).data.size = Market.size.toNat := M.P.hSz1
          rw [this]
          decide) hFramePost
      obtain ⟨p', hP'Acc, hP'Sz, hP'1, _, hP'4, hP'8, hP'32⟩ :=
        commit_slot_readback b9 (j := 2) rfl (by decide) hWrt2 hLive.1 (by
          have : (b9.acct 2).data.size = PflOff.size.toNat := M.P.hSz2
          rw [this]
          decide) hFramePost
      obtain ⟨lp', hLp'Acc, hLp'Sz, hLp'1, _, hLp'4, hLp'8, hLp'32⟩ :=
        commit_slot_readback b9 (j := ⟨7, by decide⟩) rfl (by decide) hWrt7 hLive.1 (by
          rw [hSz7]
          decide) hFramePost
      have hD'Read : Dex.readBytes d'.data = Dex.read sPost dData :=
        dex_readBytes_eq_read (hD'Sz.trans M.P.hSz0)
          (fun i hi => hD'1 i (hD'Sz ▸ hi)) (fun off ho => hD'4 off (hD'Sz ▸ ho))
          (fun off ho => hD'8 off (hD'Sz ▸ ho)) (fun off ho => hD'32 off (hD'Sz ▸ ho))
      have hM'Read : Market.readBytes m'.data = Market.read sPost mData :=
        mkt_readBytes_eq_read (hM'Sz.trans M.P.hSz1)
          (fun i hi => hM'1 i (hM'Sz ▸ hi)) (fun off ho => hM'2 off (hM'Sz ▸ ho))
          (fun off ho => hM'4 off (hM'Sz ▸ ho)) (fun off ho => hM'8 off (hM'Sz ▸ ho))
          (fun off ho => hM'32 off (hM'Sz ▸ ho))
      have hP'Read : PortfolioHeader.readBytes p'.data = PortfolioHeader.read sPost fData :=
        pfl_readBytes_eq_read (hP'Sz.trans M.P.hSz2)
          (fun i hi => hP'1 i (hP'Sz ▸ hi)) (fun off ho => hP'4 off (hP'Sz ▸ ho))
          (fun off ho => hP'8 off (hP'Sz ▸ ho)) (fun off ho => hP'32 off (hP'Sz ▸ ho))
      have hLp'Read : PortfolioHeader.readBytes lp'.data = PortfolioHeader.read sPost lData :=
        pfl_readBytes_eq_read (hLp'Sz.trans hSz7)
          (fun i hi => hLp'1 i (hLp'Sz ▸ hi)) (fun off ho => hLp'4 off (hLp'Sz ▸ ho))
          (fun off ho => hLp'8 off (hLp'Sz ▸ ho)) (fun off ho => hLp'32 off (hLp'Sz ▸ ho))
      have hD0Read : Dex.read b9.sPre dData = Dex.readBytes (c.acctOrEmpty (b9.key 0)).data :=
        read_dex_pre M.P.b (M.P.nd 0) M.P.hSz0
      have hM0Read : Market.read b9.sPre mData = Market.readBytes (c.acctOrEmpty (b9.key 1)).data :=
        read_mkt_pre M.P.b (M.P.nd 1) M.P.hSz1
      have hP0Read : PortfolioHeader.read b9.sPre fData =
          PortfolioHeader.readBytes (c.acctOrEmpty (b9.key 2)).data :=
        (PortfolioHeader.readBytes_eq_read_pre M.P.b (M.P.nd 2) (by
          rw [M.P.hSz2]
          decide)).symm
      have hRunCommit : runCore c pid ms sg ix = commitTx c ms sg sPost := by
        unfold runCore executeChainTxn
        dsimp only
        rw [hRun]
      have hD'AccKey : (commitTx c ms sg sPost).accts M.P.dex.key = some d' := by
        rwa [← hKey0]
      have hDexVbPost' : (Dex.read sPost dData).vaultBalance = (Dex.read M.sM dData).vaultBalance := hDexVbPost
      have hDexBktPost' : dexBucketSum (Dex.read sPost dData) ≤ dexBucketSum (Dex.read M.sM dData) := hDexBktPost
      have hFeeEqM : (Dex.read b9.sPre dData).vaultBalance - (Dex.read sPost dData).vaultBalance = M.liqFee := by
        have h1 : (Dex.read M.sM dData).vaultBalance = (Dex.read b9.sPre dData).vaultBalance - M.liqFee := M.hFeePost.1
        have h2 : M.liqFee ≤ (Dex.read b9.sPre dData).vaultBalance := M.hFeePost.2.1
        rw [hDexVbPost', h1]
        apply UInt64.toNat_inj.mp
        have hLe := UInt64.le_iff_toNat_le.mp h2
        have hSub1 : ((Dex.read b9.sPre dData).vaultBalance - M.liqFee).toNat =
            (Dex.read b9.sPre dData).vaultBalance.toNat - M.liqFee.toNat :=
          UInt64.toNat_sub_of_le _ _ h2
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hSub1]
        omega
      have hTailNoSpl : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → M.P.b.inDirtySlots [5, 3] x →
          sPost.mem x = M.sM.mem x := fun x hLo hIn53 =>
        hPostMso x fun hW => hW.elim
          (fun hSt => by
            have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            omega)
          (fun hIn => by
            obtain ⟨i, hi, hNdI, hDataI⟩ := hIn0127 x hIn
            obtain ⟨j, hj, hNdJ, hFullJ⟩ := hIn53
            have hNe : i.val ≠ j.val := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
              omega
            have hInfoI := b9.slot_info hNdI
            have h88 : (88 : UInt64).toNat = 88 := rfl
            have hP88 : (b9.slotPtr i.val + 88).toNat = (b9.slotPtr i.val).toNat + 88 :=
              u64_add_toNat_noWrap (by
                have := hInfoI.2.1
                omega)
            have hFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val)
                (c.acctOrEmpty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b9.hLen)).key).data.size x := by
              have hEqSlot : accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val = b9.slotPtr i.val := rfl
              have hEqSz : (c.acctOrEmpty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b9.hLen)).key).data.size =
                  (b9.acct i).data.size := rfl
              have hD1 : (b9.slotPtr i.val + 88).toNat ≤ x.toNat := hDataI.1
              have hD2 : x.toNat < (b9.slotPtr i.val + 88).toNat +
                  ((b9.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) := hDataI.2
              unfold inSlotFull
              rw [hEqSlot, hEqSz]
              exact ⟨by omega, by omega⟩
            exact inSlotFull_disjoint_of_ne c ms sg ix pid b9.hB
              (Nat.lt_of_lt_of_le i.isLt b9.hLen) (Nat.lt_of_lt_of_le j.isLt M.P.b.hLen) hNe
              (b9.hNonDup i hNdI) (M.P.b.hNonDup j hNdJ) hFullJ hFullI)
      have hSplFlow : liqSplFlow c (commitTx c ms sg sPost) (M.P.b.key 5) (M.P.b.key 3) M.liqFee :=
        liqSplFlow_of_mem M.P.b b9 M.P.nd hLive M.hSplMem hTailNoSpl [0, 1, 2, 7] (by decide) (by decide) S.keys
          (fun x hLo hN0127 hN53 => hFramePost x hLo
            (fun hD => hN0127 (b9.inDirtyDataSlots_sub_inDirtySlots hD))
            (fun ⟨i, hi, _, hIn⟩ => by
              have hiLt7 : i.val < 7 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                omega
              exact hN53 ⟨⟨i.val, hiLt7⟩, hi, M.P.nd ⟨i.val, hiLt7⟩, hIn⟩))
      have hKey5_7 : M.P.b.key 5 = M.P.vault.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [M.P.hMs]
        rfl
      have hKey3_7 : M.P.b.key 3 = M.P.liqTok.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [M.P.hMs]
        rfl
      have hSz2' : (b9.acct 2).data.size = PflOff.size.toNat := by
        have h1 : b9.acct 2 = c.acctOrEmpty M.P.pfl.key := by
          unfold TxSlotBundle.acct
          rw [hKey2]
        have h2 : M.P.b.acct 2 = c.acctOrEmpty M.P.pfl.key := by
          unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta
          simp only [M.P.hMs]
          rfl
        rw [h1, ← h2]
        exact M.P.hSz2
      have hData2Pre : ∀ i < (b9.acct 2).data.size,
          byteArrayRead (b9.acct 2).data i = b9.sPre.mem (fData + UInt64.ofNat i) :=
        fun i hi => ((b9.slot_info (i := 2) rfl).2.2.2.2.2.2.2.2.2 i hi).symm
      have hData2Post : ∀ i < p'.data.size,
          byteArrayRead p'.data i = sPost.mem (fData + UInt64.ofNat i) :=
        fun i hi => hP'1 i (hP'Sz ▸ hi)
      have hLegPreRead (k : Nat) (hk : k < 8) :
          legAt (c.acctOrEmpty M.P.pfl.key).data k = Leg.read b9.sPre (legPtrAt fData (UInt64.ofNat k)) := by
        have hAc2 : c.acctOrEmpty M.P.pfl.key = b9.acct 2 := by
          unfold TxSlotBundle.acct
          rw [hKey2]
        rw [hAc2]
        exact legAt_eq_read_of_bytes hVp hSz2' hData2Pre hk
      have hLegPostRead (k : Nat) (hk : k < 8) :
          legAt p'.data k = Leg.read sPost (legPtrAt fData (UInt64.ofNat k)) :=
        legAt_eq_read_of_bytes hVp (hP'Sz.trans hSz2') hData2Post hk
      refine ⟨M.P.dex, M.P.mkt, M.P.pfl, M.P.liqTok, M.P.mint, M.P.vault, M.P.tok, liqPfl, liqOwner, tail,
        d', m', p', lp', hMs9, M.P.hLink, hNe72, hKey7 ▸ hWrt7, hInSg, hLiqDexEq, hLiqOwnEq,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hKey1, ← hM0Read]
        exact Nat.le_trans (Nat.sub_le_iff_le_add.mp M.hOracleFresh) (Nat.le_of_eq (Nat.add_comm _ _))
      · rw [hRunCommit]
        exact hD'AccKey
      · rw [hD'Read, hDexVbPost', ← hKey0, ← hD0Read]
        exact M.hDexM.1
      · rw [hRunCommit, hD'Read, ← hKey0, ← hD0Read, hFeeEqM, ← hKey5_7, ← hKey3_7]
        exact hSplFlow
      · intro hSol
        rw [hRunCommit, dexLiabilityLedger_total_eq M.P.dex.key _ hD'AccKey, hD'Read, hDexVbPost']
        have hBkt2 : dexBucketSum (Dex.read M.sM dData) ≤ (Dex.read M.sM dData).vaultBalance.toNat :=
          M.hDexM.2 (by
            change dexSolvent (Dex.read b9.sPre dData)
            rwa [hD0Read, hKey0])
        exact Nat.le_trans hDexBktPost' hBkt2
      · rw [hRunCommit, ← hKey1]
        exact hM'Acc
      · rw [hM'Read, ← hKey1, ← hM0Read]
        exact hMktBody.1.trans M.hMktM.2.2.1
      · rw [hM'Read, ← hKey1, ← hM0Read]
        exact hMktBody.2.1.trans M.hMktM.2.2.2.1
      · rw [hM'Read, ← hKey1, ← hM0Read]
        exact hMktBody.2.2.1.trans M.hMktM.2.2.2.2.1
      · rw [hM'Read, ← hKey1, ← hM0Read]
        exact hMktBody.2.2.2.1.trans M.hMktM.2.2.2.2.2.1
      · rw [hM'Read, ← hKey1, ← hM0Read]
        exact hMktBody.2.2.2.2.1.trans M.hMktM.2.2.2.2.2.2.1
      · rw [hM'Read, ← hKey1, ← hM0Read]
        exact hMktBody.2.2.2.2.2.1.trans M.hMktM.2.2.2.2.2.2.2
      · rw [hM'Read, ← hKey1, ← hM0Read]
        exact mktRulesFrozen_trans M.hMktM.1 hMktBody.2.2.2.2.2.2
      · rw [hRunCommit, ← hKey2]
        exact hP'Acc
      · rw [hRunCommit, ← hKey7]
        exact hLp'Acc
      · intro k hk
        dsimp only
        intro hAct hSd
        have hMl : MAX_LEGS.toNat = 8 := by decide
        rw [hLegPostRead k (by omega)] at hAct hSd ⊢
        have hkU : (UInt64.ofNat k).toNat < 8 := by
          rw [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                            omega)]
          omega
        by_cases hEq : UInt64.ofNat k = M.slotIdx
        · rw [hEq] at hAct hSd ⊢
          exact (hPostFreshSlot hAct hSd).trans M.hCurSlot
        · have hPostM : Leg.read sPost (legPtrAt fData (UInt64.ofNat k)) =
              Leg.read M.sM (legPtrAt fData (UInt64.ofNat k)) :=
            hPostOthM (UInt64.ofNat k) hkU hEq
          rw [hPostM] at hAct hSd ⊢
          exact (M.hFreshM (UInt64.ofNat k) hkU hEq hAct hSd).trans M.hCurSlot
      · rw [hLp'Read]
        exact hLpImPost
      · obtain ⟨liqSlot, hLiqHi, hTl1Act, hTl1Side, hTl1Raw, hTlOthM⟩ := hTakerLeg
        refine ⟨M.slotIdx.toNat, UInt64.lt_iff_toNat_lt.mp M.hi,
          liqSlot.toNat, UInt64.lt_iff_toNat_lt.mp hLiqHi, M.rawClose, ?_⟩
        have hj8 : M.slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp M.hi
        have ht8 : liqSlot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLiqHi
        have hSlotEq : UInt64.ofNat M.slotIdx.toNat = M.slotIdx := UInt64.ofNat_toNat
        have hTSlotEq : UInt64.ofNat liqSlot.toNat = liqSlot := UInt64.ofNat_toNat
        have hData7Pre : ∀ i < (b9.acct ⟨7, by decide⟩).data.size,
            byteArrayRead (b9.acct ⟨7, by decide⟩).data i = b9.sPre.mem (lData + UInt64.ofNat i) :=
          fun i hi => ((b9.slot_info (i := ⟨7, by decide⟩) rfl).2.2.2.2.2.2.2.2.2 i hi).symm
        have hData7Post : ∀ i < lp'.data.size,
            byteArrayRead lp'.data i = sPost.mem (lData + UInt64.ofNat i) :=
          fun i hi => hLp'1 i (hLp'Sz ▸ hi)
        have hL0Read : legAt (c.acctOrEmpty M.P.pfl.key).data M.slotIdx.toNat =
            Leg.read b9.sPre (legPtrAt fData M.slotIdx) := by
          have h0 := hLegPreRead M.slotIdx.toNat hj8
          rwa [hSlotEq] at h0
        have hL1Read : legAt p'.data M.slotIdx.toNat = Leg.read sPost (legPtrAt fData M.slotIdx) := by
          have h1 := hLegPostRead M.slotIdx.toNat hj8
          rwa [hSlotEq] at h1
        have hTl0Read : legAt (c.acctOrEmpty liqPfl.key).data liqSlot.toNat =
            Leg.read M.sM (legPtrAt lData liqSlot) := by
          have hAc7 : c.acctOrEmpty liqPfl.key = b9.acct ⟨7, by decide⟩ := by
            unfold TxSlotBundle.acct
            rw [hKey7]
          rw [hAc7]
          have h0 := legAt_eq_read_of_bytes hVl hSz7 hData7Pre ht8
          rw [hTSlotEq] at h0
          rw [h0]
          have hVlLiq := legSpanValid hVl hLiqHi
          refine Leg.read_eq_of_mem_agree hVlLiq fun x hx => hData7Eq x ?_
          have hL := legPtrAt_toNat hVl hLiqHi
          have hPfl : PflOff.size.toNat = 976 := by decide
          have hLeg : Leg.size.toNat = 104 := by decide
          unfold inSpan at hx
          unfold inSpanNat
          omega
        have hTl1Read : legAt lp'.data liqSlot.toNat = Leg.read sPost (legPtrAt lData liqSlot) := by
          have h1 := legAt_eq_read_of_bytes hVl (hLp'Sz.trans hSz7) hData7Post ht8
          rwa [hTSlotEq] at h1
        dsimp only
        rw [hL0Read, hL1Read, hTl0Read, hTl1Read, hP'Read, hD'Read, ← hKey0, ← hD0Read, ← hKey1, ← hM0Read]
        have hFee1 : (Dex.read M.sM dData).vaultBalance =
            (Dex.read b9.sPre dData).vaultBalance - M.liqFee := M.hFeePost.1
        have hFee2 : M.liqFee ≤ (Dex.read b9.sPre dData).vaultBalance := M.hFeePost.2.1
        have hFee3 : M.liqFee.toNat =
            Nat.min (liqMaxFeeNat (Market.read b9.sPre mData) M.side M.rawClose) M.availCap.toNat :=
          M.hFeePost.2.2.1
        have hFee4 : (PortfolioHeader.read M.sM fData).capital.toNat +
            (Leg.read M.sM (legPtrAt fData M.slotIdx)).lockedMm.toNat =
            M.availCap.toNat - M.liqFee.toNat := M.hFeePost.2.2.2.1
        have hFee5 : (Leg.read M.sM (legPtrAt fData M.slotIdx)).posPnl = M.posPnl := M.hFeePost.2.2.2.2
        have hFeeEq : (Dex.read b9.sPre dData).vaultBalance - (Dex.read sPost dData).vaultBalance = M.liqFee := by
          rw [hDexVbPost', hFee1]
          apply UInt64.toNat_inj.mp
          have hLe := UInt64.le_iff_toNat_le.mp hFee2
          have hSub1 : ((Dex.read b9.sPre dData).vaultBalance - M.liqFee).toNat =
              (Dex.read b9.sPre dData).vaultBalance.toNat - M.liqFee.toNat :=
            UInt64.toNat_sub_of_le _ _ hFee2
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hSub1]
          omega
        have hPostAvailEq : (PortfolioHeader.read sPost fData).capital.toNat +
            (Leg.read sPost (legPtrAt fData M.slotIdx)).lockedMm.toNat =
            M.availCap.toNat - M.liqFee.toNat :=
          hCapLkPost.trans hFee4
        have hFeeLeAvail : M.liqFee.toNat ≤ M.availCap.toNat := by
          rw [hFee3]
          exact Nat.min_le_right _ _
        have hRawPreEq : (Leg.read b9.sPre (legPtrAt fData M.slotIdx)).rawBasis = M.rawB := M.hLegPre.2.2.1
        have hSidePreEq : (Leg.read b9.sPre (legPtrAt fData M.slotIdx)).side = M.side := M.hLegPre.2.2.2
        have hP0Key : PortfolioHeader.readBytes (c.acctOrEmpty M.P.pfl.key).data =
            PortfolioHeader.read b9.sPre fData := by
          rw [← hKey2]
          exact hP0Read.symm
        obtain ⟨hHealthM1, hHealthPre⟩ := M.hHealth.2.2 hSf0
        refine ⟨M.hLegPre.1, M.hLegPre.2.1, M.hRawCloseBounds.1, hRawPreEq ▸ M.hRawCloseBounds.2,
          ?_, ?_, hRawPreEq ▸ hRawPost, ?_, ?_, hTl1Act, hSidePreEq ▸ hTl1Side, hTl1Raw, ?_, ?_, ?_⟩
        · rw [hP0Key, hSidePreEq, hRawPreEq]
          exact hHealthPre
        · rw [hFeeEq, hPostAvailEq, hSidePreEq, hRawPreEq]
          have hSum : M.availCap.toNat - M.liqFee.toNat + M.liqFee.toNat = M.availCap.toNat := by omega
          rw [hSum]
          by_cases hPosL1 : 0 < (Leg.read sPost (legPtrAt fData M.slotIdx)).rawBasis
          · simp only [hPosL1, ↓reduceIte]
            have hPnlEq : (Leg.read sPost (legPtrAt fData M.slotIdx)).posPnl = M.posPnl :=
              (hRemPost hPosL1).2.1.trans hFee5
            rw [hPnlEq]
            exact hHealthM1
          · simp only [hPosL1, ↓reduceIte, Nat.add_zero]
            exact Nat.lt_of_le_of_lt
              (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) hHealthM1
        · intro k hk hNeK
          have hMl : MAX_LEGS.toNat = 8 := by decide
          rw [hLegPostRead k (by omega), hLegPreRead k (by omega)]
          have hkU : (UInt64.ofNat k).toNat < 8 := by
            rw [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                              omega)]
            omega
          have hNeU : UInt64.ofNat k ≠ M.slotIdx := fun e => hNeK (by
            have := congrArg UInt64.toNat e
            rwa [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                               omega)] at this)
          exact (hPostOthM (UInt64.ofNat k) hkU hNeU).trans (M.hOtherLegsM (UInt64.ofNat k) hkU hNeU)
        · intro k hk hNeK
          have hMl : MAX_LEGS.toNat = 8 := by decide
          have hk8 : k < 8 := by omega
          have hkU : (UInt64.ofNat k).toNat < 8 := by
            rw [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                              omega)]
            omega
          have hNeU : UInt64.ofNat k ≠ liqSlot := fun e => hNeK (by
            have := congrArg UInt64.toNat e
            rwa [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                               omega)] at this)
          have hAc7 : c.acctOrEmpty liqPfl.key = b9.acct ⟨7, by decide⟩ := by
            unfold TxSlotBundle.acct
            rw [hKey7]
          rw [legAt_eq_read_of_bytes hVl (hLp'Sz.trans hSz7) hData7Post hk8,
            hAc7, legAt_eq_read_of_bytes hVl hSz7 hData7Pre hk8,
            hTlOthM (UInt64.ofNat k) hkU hNeU]
          have hkLt : UInt64.ofNat k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hkU
          refine Leg.read_eq_of_mem_agree (legSpanValid hVl hkLt) fun x hx => (hData7Eq x ?_).symm
          have hL : (legPtrAt lData (UInt64.ofNat k)).toNat =
              (b9.dataPtr 7).toNat + 144 + (UInt64.ofNat k).toNat * 104 := legPtrAt_toNat hVl hkLt
          have hPfl : PflOff.size.toNat = 976 := by decide
          have hLeg : Leg.size.toNat = 104 := by decide
          unfold inSpan at hx
          unfold inSpanNat
          omega
        · rw [hFeeEq, hPostAvailEq, hSidePreEq]
          have hSum : M.availCap.toNat - M.liqFee.toNat + M.liqFee.toNat = M.availCap.toNat := by omega
          rw [hSum]
          exact hFee3
        · intro hIx10 hReqPos hL1Pos
          obtain ⟨hNeRawB, _, _, _⟩ := hRemPost hL1Pos
          exact M.hRawCloseEq hIx10 hReqPos hNeRawB
        · intro hL1Pos
          obtain ⟨hNeRawB, hPnlPost, hCachedPost, hMinLe⟩ := hRemPost hL1Pos
          have hRawPost' : (Leg.read sPost (legPtrAt fData M.slotIdx)).rawBasis = M.rawB - M.rawClose := hRawPost
          have hRemPos : 0 < M.rawB - M.rawClose := by
            have h1 : 0 < (Leg.read sPost (legPtrAt fData M.slotIdx)).rawBasis := hL1Pos
            rwa [hRawPost'] at h1
          obtain ⟨hCapPos, hEffPos, hAvailPos, remEff, remMm, hRemEffEq, hRemMmLe, hMinRem, hRemMmEq⟩ :=
            M.hRemGuard hRemPos
          have hMinM0 : (Market.read M.sM mData).minMm = (Market.read b9.sPre mData).minMm :=
            M.hMktM.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hMmBpsM0 : (Market.read M.sM mData).mmBps = (Market.read b9.sPre mData).mmBps :=
            M.hMktM.1.2.2.2.2.2.2.2.2.1
          have hOiLM0 : (Market.read M.sM mData).oiLong = (Market.read b9.sPre mData).oiLong :=
            M.hMktM.2.2.1
          have hOiSM0 : (Market.read M.sM mData).oiShort = (Market.read b9.sPre mData).oiShort :=
            M.hMktM.2.2.2.1
          have hRbLM0 : (Market.read M.sM mData).rawBasisLong = (Market.read b9.sPre mData).rawBasisLong :=
            M.hMktM.2.2.2.2.1
          have hRbSM0 : (Market.read M.sM mData).rawBasisShort = (Market.read b9.sPre mData).rawBasisShort :=
            M.hMktM.2.2.2.2.2.1
          have hMarkM0 : (Market.read M.sM mData).markPrice = (Market.read b9.sPre mData).markPrice :=
            M.hMarkM
          have hNewMmEq : (Leg.read sPost (legPtrAt fData M.slotIdx)).cachedMm.toNat = remMm.toNat := by
            have hRemMmEq' : remMm.toNat = marginAdlFloorNat remEff.toNat
                (if M.side = SIDE_LONG then (Market.read b9.sPre mData).oiLong
                 else (Market.read b9.sPre mData).oiShort).toNat
                (if M.side = SIDE_LONG then (Market.read b9.sPre mData).rawBasisLong
                 else (Market.read b9.sPre mData).rawBasisShort).toNat
                (Market.read b9.sPre mData).markPrice.toNat
                (Market.read b9.sPre mData).mmBps.toNat
                (Market.read b9.sPre mData).minMm.toNat := hRemMmEq
            have hCachedPost' : (Leg.read sPost (legPtrAt fData M.slotIdx)).cachedMm.toNat =
                newMarginNat { Leg.read M.sM (legPtrAt fData M.slotIdx) with rawBasis := M.rawB - M.rawClose }
                  (Market.read M.sM mData) (Market.read M.sM mData).mmBps := hCachedPost
            rw [hCachedPost', hRemMmEq']
            have hEffMatch : effNat { Leg.read M.sM (legPtrAt fData M.slotIdx) with rawBasis := M.rawB - M.rawClose }
                (Market.read M.sM mData) = remEff.toNat := by
              have hRemEffEq' : remEff.toNat =
                  liqEffQtyCeilNat (Market.read b9.sPre mData) M.side (M.rawB - M.rawClose) := hRemEffEq
              rw [hRemEffEq']
              have hNe0 : M.rawB - M.rawClose ≠ 0 := fun h0 => by
                rw [h0] at hRemPos
                exact absurd hRemPos (by decide)
              have hSideM : (Leg.read M.sM (legPtrAt fData M.slotIdx)).side = M.side := M.hLegM.2
              unfold effNat liqEffQtyCeilNat ceilDiv
              dsimp only
              rw [hSideM, hOiLM0, hOiSM0, hRbLM0, hRbSM0]
              have hNotOr : ¬ (M.side = SIDE_FLAT ∨ M.rawB - M.rawClose = 0) :=
                fun h => h.elim M.hSideNe hNe0
              simp only [hNotOr, ↓reduceIte]
              let oiU := if M.side = SIDE_LONG then (Market.read b9.sPre mData).oiLong
                else (Market.read b9.sPre mData).oiShort
              let rawU := if M.side = SIDE_LONG then (Market.read b9.sPre mData).rawBasisLong
                else (Market.read b9.sPre mData).rawBasisShort
              have hOiNat : (if M.side = SIDE_LONG then (Market.read b9.sPre mData).oiLong.toNat
                  else (Market.read b9.sPre mData).oiShort.toNat) = oiU.toNat := by
                by_cases hS : M.side = SIDE_LONG
                · simp [oiU, hS]
                · simp [oiU, hS]
              have hRawNat : (if M.side = SIDE_LONG then (Market.read b9.sPre mData).rawBasisLong.toNat
                  else (Market.read b9.sPre mData).rawBasisShort.toNat) = rawU.toNat := by
                by_cases hS : M.side = SIDE_LONG
                · simp [rawU, hS]
                · simp [rawU, hS]
              rw [hOiNat, hRawNat]
              change (if rawU = 0 then 0 else if oiU ≥ rawU then (M.rawB - M.rawClose).toNat
                else ((M.rawB - M.rawClose).toNat * oiU.toNat + rawU.toNat - 1) / rawU.toNat) =
                (if rawU.toNat = 0 then 0 else if oiU.toNat ≥ rawU.toNat then (M.rawB - M.rawClose).toNat
                 else if (M.rawB - M.rawClose).toNat * oiU.toNat = 0 ∨ rawU.toNat = 0 then 0
                 else ((M.rawB - M.rawClose).toNat * oiU.toNat + rawU.toNat - 1) / rawU.toNat)
              by_cases hR0 : rawU = 0
              · simp [hR0]
              · have hR0N : rawU.toNat ≠ 0 := fun e => hR0 (UInt64.toNat_inj.mp e)
                simp only [hR0, hR0N, ↓reduceIte]
                by_cases hGe : rawU ≤ oiU
                · have hGeN : rawU.toNat ≤ oiU.toNat := UInt64.le_iff_toNat_le.mp hGe
                  simp [hGe, hGeN]
                · have hGeN : ¬ (rawU.toNat ≤ oiU.toNat) := fun h => hGe (UInt64.le_iff_toNat_le.mpr h)
                  simp only [hGe, hGeN, ↓reduceIte]
                  by_cases hProd0 : (M.rawB - M.rawClose).toNat * oiU.toNat = 0
                  · simp only [hProd0, true_or, ↓reduceIte]
                    exact Nat.div_eq_of_lt (by omega)
                  · simp only [hProd0, or_self, ↓reduceIte]
            unfold newMarginNat
            dsimp only
            rw [hEffMatch]
            have hSideM : (Leg.read M.sM (legPtrAt fData M.slotIdx)).side = M.side := M.hLegM.2
            rw [hSideM, hOiLM0, hOiSM0, hRbLM0, hRbSM0, hMarkM0, hMmBpsM0, hMinM0]
            have hGeMin : (Market.read b9.sPre mData).minMm.toNat ≤
                marginAdlFloorNat remEff.toNat
                  (if M.side = SIDE_LONG then (Market.read b9.sPre mData).oiLong
                   else (Market.read b9.sPre mData).oiShort).toNat
                  (if M.side = SIDE_LONG then (Market.read b9.sPre mData).rawBasisLong
                   else (Market.read b9.sPre mData).rawBasisShort).toNat
                  (Market.read b9.sPre mData).markPrice.toNat
                  (Market.read b9.sPre mData).mmBps.toNat
                  (Market.read b9.sPre mData).minMm.toNat := by
              rw [← hRemMmEq']
              exact UInt64.le_iff_toNat_le.mp hMinRem
            have hNotLt : ¬ ((M.side ≠ SIDE_FLAT ∧ 0 < (M.rawB - M.rawClose).toNat) ∧
                marginAdlFloorNat remEff.toNat
                  (if M.side = SIDE_LONG then (Market.read b9.sPre mData).oiLong
                   else (Market.read b9.sPre mData).oiShort).toNat
                  (if M.side = SIDE_LONG then (Market.read b9.sPre mData).rawBasisLong
                   else (Market.read b9.sPre mData).rawBasisShort).toNat
                  (Market.read b9.sPre mData).markPrice.toNat
                  (Market.read b9.sPre mData).mmBps.toNat
                  (Market.read b9.sPre mData).minMm.toNat <
                (Market.read b9.sPre mData).minMm.toNat) := fun h => by omega
            simp only [hNotLt, ↓reduceIte]
          have hPnlPost' : (Leg.read sPost (legPtrAt fData M.slotIdx)).posPnl =
              (Leg.read M.sM (legPtrAt fData M.slotIdx)).posPnl := hPnlPost
          rw [hSidePreEq, hRawPost', hPostAvailEq, hNewMmEq, hPnlPost', hFee5]
          exact ⟨hCapPos, hEffPos, hAvailPos, hRemMmLe, hMinM0 ▸ hMinLe⟩
      · intro k a h0 h1 h2 h3 h5 h7 hLk
        rw [hRunCommit]
        have hNotDirty : ∀ i : Fin 9, i.val ∈ ([0, 1, 2, 7, 5, 3] : List Nat) → k ≠ b9.key i := by
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with e | e | e | e | e | e
          · have : i = 0 := Fin.ext e
            subst this
            rwa [hKey0]
          · have : i = 1 := Fin.ext e
            subst this
            rwa [hKey1]
          · have : i = 2 := Fin.ext e
            subst this
            rwa [hKey2]
          · have : i = ⟨7, by decide⟩ := Fin.ext e
            subst this
            rwa [hKey7]
          · have : i = 5 := Fin.ext e
            subst this
            rwa [hKey5]
          · have : i = 3 := Fin.ext e
            subst this
            rwa [hKey3]
        exact ⟨a, (others hLive.1 (by decide) hFrameSlots hNotDirty).1 a hLk, rfl, rfl⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
