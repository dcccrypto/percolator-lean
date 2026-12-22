import Percolator.Verify.TypedChainComposition
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Core.Kernels

/-!
# Percolator.Verify.TypedRefreshDslBridge

Exact semantic equivalence on valid serialized Agave inputs between the deployed `#128` DSL
handlers (`Impl.handleRefreshLegDsl`, `Impl.handleTradeDsl`) and the legacy `TradeAndLiqOps`
specifications (`handleRefreshLeg`, `handleTrade`).
-/
namespace Percolator.Verify.TypedRefreshDslBridge

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslLoop LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps

/-! ### 1. Bit-Level Read/Write Identities -/

private theorem readU8_bit_ge (b : UInt8) {i : Nat} (hi : 8 ≤ i) :
    b.toBitVec.getLsbD i = false :=
  BitVec.getLsbD_of_ge b.toBitVec i hi

theorem readU64_getLsbD (s : SvmState) (p : Ptr) (i : Nat) (hi : i < 64) :
    (s.readU64 p).toBitVec.getLsbD i =
      (s.readU8 (p + UInt64.ofNat (i / 8))).toBitVec.getLsbD (i % 8) := by
  have h8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false := fun b k hk =>
    readU8_bit_ge b hk
  simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have hSplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hSplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [show i / 8 = 0 by omega, show i % 8 = i by omega, h,
      show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · simp [show i / 8 = 1 by omega, show i % 8 = i - 8 by omega,
      show ¬ (i < 8) by omega, h2, show i < 24 by omega, show i < 32 by omega, h8 _ i h1]
  · simp [show i / 8 = 2 by omega, show i % 8 = i - 16 by omega,
      show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, h2, show i < 32 by omega,
      h8 _ i (by omega), h8 _ (i - 8) (by omega)]
  · simp [show i / 8 = 3 by omega, show i % 8 = i - 24 by omega,
      show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, h2,
      h8 _ i (by omega), h8 _ (i - 8) (by omega), h8 _ (i - 16) (by omega), UInt64.add_assoc]
  · simp [show i / 8 = 4 by omega, show i % 8 = i - 32 by omega, hi,
      show ¬ (i < 32) by omega, show i - 32 < 8 by omega, show i - 32 < 16 by omega,
      show i - 32 < 24 by omega]
  · simp [show i / 8 = 5 by omega, show i % 8 = i - 40 by omega, hi,
      show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show i - 32 < 16 by omega,
      show i - 32 < 24 by omega, show i - 32 < 32 by omega, show i - 32 - 8 = i - 40 by omega,
      h8 _ (i - 32) (by omega), UInt64.add_assoc]
  · simp [show i / 8 = 6 by omega, show i % 8 = i - 48 by omega, hi,
      show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 < 16) by omega,
      show i - 32 < 24 by omega, show i - 32 < 32 by omega, show i - 32 - 16 = i - 48 by omega,
      h8 _ (i - 32) (by omega), h8 _ (i - 32 - 8) (by omega), UInt64.add_assoc]
  · simp [show i / 8 = 7 by omega, show i % 8 = i - 56 by omega, hi,
      show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 < 16) by omega,
      show ¬ (i - 32 < 24) by omega, show i - 32 < 32 by omega, show i - 32 - 24 = i - 56 by omega,
      h8 _ (i - 32) (by omega), h8 _ (i - 32 - 8) (by omega),
      h8 _ (i - 32 - 16) (by omega), UInt64.add_assoc]

theorem readU64_byte1_eq_readU8 (s : SvmState) (p : Ptr) :
    ((s.readU64 p >>> 8) &&& 0xFF) = (s.readU8 (p + 1)).toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h8 : i < 8
  · have hFF : ((0xFF : UInt64).toBitVec).getLsbD i = true :=
      (show ∀ j : Fin 8, ((0xFF : UInt64).toBitVec).getLsbD j.val = true by decide) ⟨i, h8⟩
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, hFF, Bool.and_true]
    have hSh : ((s.readU64 p).toBitVec >>> (UInt64.toBitVec 8 % 64)).getLsbD i =
        (s.readU64 p).toBitVec.getLsbD (8 + i) := by
      simp [hi, show 8 + i < 64 by omega]
    rw [hSh, readU64_getLsbD s p (8 + i) (by omega)]
    simp [show (8 + i) / 8 = 1 by omega, show (8 + i) % 8 = i by omega]
  · have hFF : ((0xFF : UInt64).toBitVec).getLsbD i = false :=
      (show ∀ j : Fin 64, 8 ≤ j.val → ((0xFF : UInt64).toBitVec).getLsbD j.val = false by decide)
        ⟨i, hi⟩ (Nat.le_of_not_lt h8)
    simp only [UInt64.toBitVec_and, UInt8.toBitVec_toUInt64, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, hFF, Bool.and_false]
    exact (readU8_bit_ge _ (Nat.le_of_not_lt h8)).symm

theorem readU64_byte4_eq_readU8 (s : SvmState) (p : Ptr) :
    ((s.readU64 p >>> 32) &&& 0xFF) = (s.readU8 (p + 4)).toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h8 : i < 8
  · have hFF : ((0xFF : UInt64).toBitVec).getLsbD i = true :=
      (show ∀ j : Fin 8, ((0xFF : UInt64).toBitVec).getLsbD j.val = true by decide) ⟨i, h8⟩
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, hFF, Bool.and_true]
    have hSh : ((s.readU64 p).toBitVec >>> (UInt64.toBitVec 32 % 64)).getLsbD i =
        (s.readU64 p).toBitVec.getLsbD (32 + i) := by
      simp [hi, show 32 + i < 64 by omega]
    rw [hSh, readU64_getLsbD s p (32 + i) (by omega)]
    simp [show (32 + i) / 8 = 4 by omega, show (32 + i) % 8 = i by omega]
  · have hFF : ((0xFF : UInt64).toBitVec).getLsbD i = false :=
      (show ∀ j : Fin 64, 8 ≤ j.val → ((0xFF : UInt64).toBitVec).getLsbD j.val = false by decide)
        ⟨i, hi⟩ (Nat.le_of_not_lt h8)
    simp only [UInt64.toBitVec_and, UInt8.toBitVec_toUInt64, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, hFF, Bool.and_false]
    exact (readU8_bit_ge _ (Nat.le_of_not_lt h8)).symm

private theorem u64_write_byte2_bit (u : UInt64) (k : Fin 8) (i : Fin 8) :
    let v : UInt64 := (u &&& ~~~((0xFF : UInt64) <<< 16)) ||| ((1 : UInt64) <<< 16)
    v.toBitVec.getLsbD (k.val * 8 + i.val) =
      if k.val = 2 then (1 : UInt8).toBitVec.getLsbD i.val
      else u.toBitVec.getLsbD (k.val * 8 + i.val) := by
  dsimp only
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    show k.val * 8 + i.val < 64 by omega, decide_true, Bool.true_and]
  have hMask : ∀ (k : Fin 8) (i : Fin 8),
      let idx := k.val * 8 + i.val
      ((!((0xFF : UInt64) <<< 16).toBitVec.getLsbD idx) = decide (k.val ≠ 2)) ∧
      (((1 : UInt64) <<< 16).toBitVec.getLsbD idx =
        (decide (k.val = 2) && (1 : UInt8).toBitVec.getLsbD i.val)) := by
    decide
  obtain ⟨hM, hO⟩ := hMask k i
  rw [hM, hO]
  by_cases hk : k.val = 2
  · simp [hk]
  · simp [hk]

private theorem u64_ushr_byte_bit (v : UInt64) (k : Fin 8) (i : Nat) (hi : i < 8) :
    (v >>> UInt64.ofNat (k.val * 8)).toBitVec.getLsbD i = v.toBitVec.getLsbD (k.val * 8 + i) := by
  have hMod : ∀ j : Fin 8, (UInt64.toBitVec (UInt64.ofNat (j.val * 8)) % 64) =
      BitVec.ofNat 64 (j.val * 8) := by decide
  rw [UInt64.toBitVec_shiftRight, hMod k]
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, hk⟩
  · simp [show i < 64 by omega]
  · simp [show 8 + i < 64 by omega]
  · simp [show 16 + i < 64 by omega]
  · simp [show 24 + i < 64 by omega]
  · simp [show 32 + i < 64 by omega]
  · simp [show 40 + i < 64 by omega]
  · simp [show 48 + i < 64 by omega]
  · simp [show 56 + i < 64 by omega]
  · omega

private theorem u64_byte_sh_eq (v : UInt64) (s : SvmState) (p : Ptr)
    (hByte : ∀ k : Fin 8, (v >>> UInt64.ofNat (k.val * 8)).toUInt8 =
      if k.val = 2 then 1 else s.readU8 (p + UInt64.ofNat k.val)) :
    v.toUInt32.toUInt16.toUInt8 = s.readU8 p ∧
    (v.toUInt32.toUInt16 >>> 8).toUInt8 = s.readU8 (p + 1) ∧
    (v.toUInt32 >>> 16).toUInt16.toUInt8 = 1 ∧
    ((v.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = s.readU8 (p + 3) ∧
    (v >>> 32).toUInt32.toUInt16.toUInt8 = s.readU8 (p + 4) ∧
    ((v >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = s.readU8 (p + 5) ∧
    ((v >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 = s.readU8 (p + 6) ∧
    (((v >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = s.readU8 (p + 7) := by
  have bitEq : ∀ (k : Fin 8) (a : UInt8),
      (∀ i : Nat, i < 8 → a.toBitVec.getLsbD i = v.toBitVec.getLsbD (k.val * 8 + i)) →
      a = if k.val = 2 then 1 else s.readU8 (p + UInt64.ofNat k.val) := by
    intro k a h
    rw [← hByte k]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [h i hi, UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and]
    exact (u64_ushr_byte_bit v k i hi).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using bitEq ⟨0, by decide⟩ _ fun i hi => by simp [hi]
  · simpa using bitEq ⟨1, by decide⟩ _ fun i hi => by simp [hi, show 8 + i < 16 by omega]
  · simpa using bitEq ⟨2, by decide⟩ _ fun i hi => by simp [hi, show 16 + i < 32 by omega]
  · simpa using bitEq ⟨3, by decide⟩ _ fun i hi => by
      simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) = 24 + i by omega,
        show 24 + i < 32 by omega]
  · simpa using bitEq ⟨4, by decide⟩ _ fun i hi => by simp [hi]
  · simpa using bitEq ⟨5, by decide⟩ _ fun i hi => by
      simp [hi, show 8 + i < 16 by omega, show 32 + (8 + i) = 40 + i by omega]
  · simpa using bitEq ⟨6, by decide⟩ _ fun i hi => by
      simp [hi, show 16 + i < 32 by omega, show 32 + (16 + i) = 48 + i by omega]
  · simpa using bitEq ⟨7, by decide⟩ _ fun i hi => by
      simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) < 32 by omega,
        show 32 + (16 + (8 + i)) = 56 + i by omega]

theorem writeU64_setByte2_eq_writeU8 (s : SvmState) (p : Ptr) :
    s.writeU64 p ((s.readU64 p &&& ~~~((0xFF : UInt64) <<< 16)) ||| ((1 : UInt64) <<< 16)) =
      s.writeU8 (p + 2) 1 := by
  let v : UInt64 := (s.readU64 p &&& ~~~((0xFF : UInt64) <<< 16)) ||| ((1 : UInt64) <<< 16)
  have hByte : ∀ k : Fin 8,
      (v >>> UInt64.ofNat (k.val * 8)).toUInt8 =
        if k.val = 2 then 1 else s.readU8 (p + UInt64.ofNat k.val) := by
    intro k
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and, u64_ushr_byte_bit v k i hi]
    have hBit := u64_write_byte2_bit (s.readU64 p) k ⟨i, hi⟩
    dsimp only at hBit
    rw [hBit]
    by_cases hk : k.val = 2
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [readU64_getLsbD s p (k.val * 8 + i) (by omega)]
      simp [show (k.val * 8 + i) / 8 = k.val by omega, show (k.val * 8 + i) % 8 = i by omega]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := u64_byte_sh_eq v s p hByte
  change s.writeU64 p v = s.writeU8 (p + 2) 1
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    UInt64.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]
  congr 1
  funext a
  by_cases ha7 : a = p + 7
  · subst ha7
    simp [SvmState.readU8]
  · by_cases ha6 : a = p + 6
    · subst ha6
      simp [SvmState.readU8, ha7]
    · by_cases ha5 : a = p + 5
      · subst ha5
        simp [SvmState.readU8, ha7, ha6]
      · by_cases ha4 : a = p + 4
        · subst ha4
          simp [SvmState.readU8, ha7, ha6, ha5]
        · by_cases ha3 : a = p + 3
          · subst ha3
            simp [SvmState.readU8, ha7, ha6, ha5, ha4]
          · by_cases ha2 : a = p + 2
            · subst ha2
              simp [ha7, ha6, ha5, ha4, ha3]
            · by_cases ha1 : a = p + 1
              · subst ha1
                simp [SvmState.readU8, ha7, ha6, ha5, ha4, ha3, ha2]
              · by_cases ha0 : a = p
                · subst ha0
                  simp [SvmState.readU8, ha7, ha6, ha5, ha4, ha3, ha2, ha1]
                · simp [ha7, ha6, ha5, ha4, ha3, ha2, ha1, ha0]

private theorem u8_toUInt64_beq (a b : UInt8) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  by_cases h : a = b
  · subst h
    simp
  · have hne : a.toUInt64 ≠ b.toUInt64 := fun heq => h (UInt8.toNat_inj.mp (by
      have hn := congrArg UInt64.toNat heq
      simpa [UInt8.toNat_toUInt64] using hn))
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem u8_toUInt64_bne (a b : UInt8) : (a.toUInt64 != b.toUInt64) = (a != b) := by
  simp [bne, u8_toUInt64_beq]

/-! ### 2. Op 10 (`RefreshLeg`) Helpers & Exact Equivalence -/

theorem handleRefreshLegDsl_eq_spec (input : Ptr) :
    Impl.handleRefreshLegDsl input = Impl.refreshLegSpec input :=
  verifiedBody_eq ..

private theorem refreshSlotOff_eq (fData idx off : UInt64) :
    fData + refreshLegsTable.fieldOffAt idx off.toNat = legPtrAt fData idx + off := by
  have h144 : (UInt64.ofNat 144) = PortfolioHeader.size := rfl
  have h104 : (UInt64.ofNat 104) = Leg.size := rfl
  simp only [refreshLegsTable, pflLegsTable, SlotTable.mk', SlotTable.fieldOffAt, SlotTable.base,
    SlotTable.stride, h144, h104, legPtrAt, slotAddr, UInt64.ofNat_toNat, UInt64.add_assoc]

private theorem findSlotStep (fData mid : UInt64) (s : SvmState) (cur : Query.Cursor (Fin 3))
    (hSlot : AccountView.dataPtr (cur.slot 2) = fData)
    (i : Fin refreshLegsTable.count) (onMiss : Query (Fin 3) 1 UInt64)
    (rest : List (Fin refreshLegsTable.count)) :
    (findMapList (matchLegMarket refreshLegsTable mid) (fun j => UInt64.ofNat j.val)
      onMiss (i :: rest)).run cur s =
    if s.readU8 (legPtrAt fData (UInt64.ofNat i.val) + Leg.activeOff) != 0 &&
       s.readU64 (legPtrAt fData (UInt64.ofNat i.val) + Leg.marketIdOff) == mid then
      .ok (UInt64.ofNat i.val) s
    else
      (findMapList (matchLegMarket refreshLegsTable mid) (fun j => UInt64.ofNat j.val)
        onMiss rest).run cur s := by
  have hOffAct : fData + refreshLegsTable.fieldOff i.val Leg.activeOff.toNat =
      legPtrAt fData (UInt64.ofNat i.val) + Leg.activeOff := by
    rw [← SlotTable.fieldOffAt_eq_fieldOff refreshLegsTable i Leg.activeOff.toNat]
    exact refreshSlotOff_eq fData (UInt64.ofNat i.val) Leg.activeOff
  have hOffMid : fData + refreshLegsTable.fieldOff i.val Leg.marketIdOff.toNat =
      legPtrAt fData (UInt64.ofNat i.val) + Leg.marketIdOff := by
    rw [← SlotTable.fieldOffAt_eq_fieldOff refreshLegsTable i Leg.marketIdOff.toNat]
    exact refreshSlotOff_eq fData (UInt64.ofNat i.val) Leg.marketIdOff
  have hAcct : refreshLegsTable.acct = 2 := rfl
  have hZero : (0 : UInt64) = (0 : UInt8).toUInt64 := rfl
  simp only [findMapList, matchLegMarket, SlotTable.byte, SlotTable.word, Query.byte, Query.word,
    Query.bind, Query.branch, Query.pure, Bind.bind, SolanaM.bind, Pure.pure,
    loadU8, rawLoadU8, loadU64, hAcct, hSlot, hOffAct, hOffMid]
  rw [hZero, u8_toUInt64_beq _ 0]
  cases ha : (s.readU8 (legPtrAt fData (UInt64.ofNat i.val) + Leg.activeOff) == 0)
  · have hbne : (s.readU8 (legPtrAt fData (UInt64.ofNat i.val) + Leg.activeOff) != 0) = true := by
      simp only [bne, ha, Bool.not_false]
    simp only [Bool.false_eq_true, ↓reduceIte, hbne, Bool.true_and, SolanaM.bind, rawLoadU64, SolanaM.pure]
    cases (s.readU64 (legPtrAt fData (UInt64.ofNat i.val) + Leg.marketIdOff) == mid)
    · rfl
    · rfl
  · have hbne : (s.readU8 (legPtrAt fData (UInt64.ofNat i.val) + Leg.activeOff) != 0) = false := by
      simp only [bne, ha, Bool.not_true]
    simp only [↓reduceIte, hbne, Bool.false_and, Bool.false_eq_true, SolanaM.pure]

private theorem findLegLoop_step (fData mid : UInt64) (s : SvmState) (i : Nat) (hi : i < 8) :
    findLegLoop fData mid (UInt64.ofNat i) s =
      if s.readU8 (legPtrAt fData (UInt64.ofNat i) + Leg.activeOff) != 0 &&
         s.readU64 (legPtrAt fData (UInt64.ofNat i) + Leg.marketIdOff) == mid then
        .ok (UInt64.ofNat i) s
      else findLegLoop fData mid (UInt64.ofNat (i + 1)) s := by
  rw [findLegLoop.eq_def]
  have hLt : ¬ (UInt64.ofNat i ≥ MAX_LEGS) := by
    intro hge
    have hle := UInt64.le_iff_toNat_le.mp hge
    have hmax : MAX_LEGS.toNat = 8 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hle
    omega
  have hNext : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
    simp [UInt64.ofNat_add]
  simp only [hLt, ↓reduceDIte, Leg.get_active, Leg.get_marketId, loadU8, rawLoadU8,
    loadU64, Bind.bind, SolanaM.bind, Pure.pure, hNext]
  cases ha : (s.readU8 (legPtrAt fData (UInt64.ofNat i) + Leg.activeOff) != 0)
  · simp
  · simp only [↓reduceIte, Bool.true_and, SolanaM.bind, rawLoadU64]
    cases (s.readU64 (legPtrAt fData (UInt64.ofNat i) + Leg.marketIdOff) == mid)
    · rfl
    · rfl

theorem findSlotIdxOrFail_eq_findLegLoop (fData mid : UInt64) (s : SvmState)
    (cur : Query.Cursor (Fin 3)) (hSlot : AccountView.dataPtr (cur.slot 2) = fData) :
    (refreshLegsTable.findSlotIdxOrFail (l := 1) (matchLegMarket refreshLegsTable mid) PErr.legNotFound).run cur s =
      (findLegLoop fData mid 0 >>= fun slotIdx =>
        SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure slotIdx) s := by
  have hEnd : findLegLoop fData mid (UInt64.ofNat 8) s = .ok MAX_LEGS s := by
    rw [findLegLoop.eq_def]
    have hGe : MAX_LEGS ≤ UInt64.ofNat 8 := by decide
    simp only [ge_iff_le, hGe, ↓reduceDIte]
    rfl
  have hFinRange : List.finRange 8 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
      ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := rfl
  have hStep : ∀ (i : Fin refreshLegsTable.count) (rest : List (Fin refreshLegsTable.count)),
      (findMapList (l := 1) (matchLegMarket refreshLegsTable mid) (fun j => UInt64.ofNat j.val)
          (queryFail PErr.legNotFound) rest).run cur s =
        (findLegLoop fData mid (UInt64.ofNat (i.val + 1)) >>= fun slotIdx =>
          SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure slotIdx) s →
      (findMapList (l := 1) (matchLegMarket refreshLegsTable mid) (fun j => UInt64.ofNat j.val)
          (queryFail PErr.legNotFound) (i :: rest)).run cur s =
        (findLegLoop fData mid (UInt64.ofNat i.val) >>= fun slotIdx =>
          SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure slotIdx) s := by
    intro i rest ih
    rw [findSlotStep fData mid s cur hSlot i (queryFail PErr.legNotFound) rest]
    simp only [Bind.bind, SolanaM.bind]
    rw [findLegLoop_step fData mid s i.val i.isLt]
    cases (s.readU8 (legPtrAt fData (UInt64.ofNat i.val) + Leg.activeOff) != 0 &&
        s.readU64 (legPtrAt fData (UInt64.ofNat i.val) + Leg.marketIdOff) == mid)
    · simpa only [Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind] using ih
    · have hLt : decide (UInt64.ofNat i.val < MAX_LEGS) = true := by
        have hi : i.val < 8 := i.isLt
        have hmax : MAX_LEGS.toNat = 8 := rfl
        rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), hmax]
        exact hi
      simp [↓reduceIte, SolanaM.require, hLt, Pure.pure, SolanaM.pure]
  have hBase : (findMapList (l := 1) (matchLegMarket refreshLegsTable mid) (fun j => UInt64.ofNat j.val)
      (queryFail PErr.legNotFound) []).run cur s =
    (findLegLoop fData mid (UInt64.ofNat 8) >>= fun slotIdx =>
      SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure slotIdx) s := by
    simp only [findMapList, queryFail, Bind.bind, SolanaM.bind, hEnd, SolanaM.require, SolanaM.fail]
    have hGe : decide (MAX_LEGS < MAX_LEGS) = false := by decide
    simp only [hGe, Bool.false_eq_true, ↓reduceIte]
    rfl
  unfold SlotTable.findSlotIdxOrFail
  change (findMapList (l := 1) (matchLegMarket refreshLegsTable mid) (fun j => UInt64.ofNat j.val)
      (queryFail PErr.legNotFound) (List.finRange 8)).run cur s = _
  rw [hFinRange]
  exact hStep ⟨0, by decide⟩ _ (hStep ⟨1, by decide⟩ _ (hStep ⟨2, by decide⟩ _
    (hStep ⟨3, by decide⟩ _ (hStep ⟨4, by decide⟩ _ (hStep ⟨5, by decide⟩ _
      (hStep ⟨6, by decide⟩ _ (hStep ⟨7, by decide⟩ _ hBase)))))))

theorem mulDivCeilSatScalar_run_eq (a b d : UInt64) :
    (mulDivCeilSatScalar a b d).run = Kernels.mulDiv64CeilSat a b d := by
  funext s
  unfold mulDivCeilSatScalar Kernels.mulDiv64CeilSat
  simp only [Scalar.ite, Scalar.pure, Scalar.bind, Scalar.mulDiv, Bind.bind, Pure.pure]
  by_cases hhi : Kernels.mulHi64 a b ≥ d
  · simp [hhi]
  · simp only [hhi, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hTail : ∀ q : UInt64,
        SolanaM.pure (if q == 0xFFFFFFFFFFFFFFFF then 0xFFFFFFFFFFFFFFFF
          else if (a ||| b) ≤ 0xFFFFFFFF then if a * b % d == 0 then q else q + 1
          else if q * d == a * b then q else q + 1) =
        (if (q == 0xFFFFFFFFFFFFFFFF) = true then SolanaM.pure 0xFFFFFFFFFFFFFFFF
          else if (a ||| b) ≤ 0xFFFFFFFF then
            if (a * b % d == 0) = true then SolanaM.pure q else SolanaM.pure (q + 1)
          else if (q * d == a * b) = true then SolanaM.pure q else SolanaM.pure (q + 1)) := by
      intro q
      cases (q == 0xFFFFFFFFFFFFFFFF)
      · by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
        · simp only [Bool.false_eq_true, ↓reduceIte, hsm]
          cases (a * b % d == 0)
          · rfl
          · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, hsm]
          cases (q * d == a * b)
          · rfl
          · rfl
      · rfl
    exact congrFun (congrArg (SolanaM.bind (Math.mulDiv64 a b d)) (funext hTail)) s

private theorem probeTail_eq (s : SvmState) (lp fData curSlot kSide : UInt64) :
    ((do
      SolanaM.require (s.readU64 (lp + Leg.entryKOff) > kSide) PErr.positionHealthy
      let loss ← mulDiv64CeilSat (s.readU64 (lp + Leg.rawBasisOff))
        (s.readU64 (lp + Leg.entryKOff) - kSide) (POS_SCALE * K_SCALE)
      let a1 ← checkedAdd64 (s.readU64 (lp + Leg.posPnlOff))
        (s.readU64 (fData + PortfolioHeader.capitalOff))
      let a2 ← checkedAdd64 a1 (s.readU64 (lp + Leg.lockedMmOff))
      SolanaM.require (loss > a2) PErr.positionHealthy
      Pure.pure ((s.readU64 lp &&& ~~~((0xFF : UInt64) <<< 16)) ||| ((1 : UInt64) <<< 16))) >>=
      fun legW0' => do
        rawStoreU64 lp legW0'
        rawStoreU64 (lp + Leg.lastRefreshSlotOff) curSlot) s =
    (do
      SolanaM.require (s.readU64 (lp + Leg.entryKOff) > kSide) PErr.positionHealthy
      let loss ← mulDiv64CeilSat (s.readU64 (lp + Leg.rawBasisOff))
        (s.readU64 (lp + Leg.entryKOff) - kSide) (POS_SCALE * K_SCALE)
      let a1 ← checkedAdd64 (← loadU64 lp Leg.posPnlOff)
        (← loadU64 fData PortfolioHeader.capitalOff)
      let a2 ← checkedAdd64 a1 (← loadU64 lp Leg.lockedMmOff)
      SolanaM.require (loss > a2) PErr.positionHealthy
      storeU8 lp 2 1
      storeU64 lp Leg.lastRefreshSlotOff curSlot) s := by
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU64, rawLoadU64, storeU8, rawStoreU8, storeU64, rawStoreU64]
  cases hC2 : decide (s.readU64 (lp + Leg.entryKOff) > kSide)
  · rfl
  · simp only [↓reduceIte, SolanaM.pure]
    cases hMd : mulDiv64CeilSat (s.readU64 (lp + Leg.rawBasisOff))
        (s.readU64 (lp + Leg.entryKOff) - kSide) (POS_SCALE * K_SCALE) s with
    | err c t => rfl
    | ok loss t =>
      have hMdEq : t = s := by
        have hValid := (mulDivCeilSatScalar (s.readU64 (lp + Leg.rawBasisOff))
          (s.readU64 (lp + Leg.entryKOff) - kSide) (POS_SCALE * K_SCALE)).valid s
        rw [mulDivCeilSatScalar_run_eq, hMd] at hValid
        cases hEv : (mulDivCeilSatScalar _ _ _).eval with
        | error _ =>
          rw [hEv] at hValid
          cases hValid
        | ok _ =>
          rw [hEv] at hValid
          exact (SvmStep.ok.inj hValid).2
      rcases hMdEq.symm with rfl
      simp only
      cases hA1 : checkedAdd64 (s.readU64 (lp + Leg.posPnlOff))
          (s.readU64 (fData + PortfolioHeader.capitalOff)) s with
      | err c u => rfl
      | ok a1 u =>
        have hA1Eq : u = s := by
          have hValid := (Scalar.add (s.readU64 (lp + Leg.posPnlOff))
            (s.readU64 (fData + PortfolioHeader.capitalOff))).valid s
          change checkedAdd64 _ _ s = _ at hValid
          rw [hA1] at hValid
          cases hEv : (Scalar.add _ _).eval with
          | error _ =>
            rw [hEv] at hValid
            cases hValid
          | ok _ =>
            rw [hEv] at hValid
            exact (SvmStep.ok.inj hValid).2
        rcases hA1Eq.symm with rfl
        simp only
        cases hA2 : checkedAdd64 a1 (s.readU64 (lp + Leg.lockedMmOff)) s with
        | err c v => rfl
        | ok a2 v =>
          have hA2Eq : v = s := by
            have hValid := (Scalar.add a1 (s.readU64 (lp + Leg.lockedMmOff))).valid s
            change checkedAdd64 _ _ s = _ at hValid
            rw [hA2] at hValid
            cases hEv : (Scalar.add _ _).eval with
            | error _ =>
              rw [hEv] at hValid
              cases hValid
            | ok _ =>
              rw [hEv] at hValid
              exact (SvmStep.ok.inj hValid).2
          rcases hA2Eq.symm with rfl
          simp only
          cases hC3 : decide (loss > a2)
          · rfl
          · simp only [↓reduceIte, SolanaM.pure]
            rw [writeU64_setByte2_eq_writeU8 s lp]

theorem refreshProbeBranch_eq_legacy (slotIdx curSlot : UInt64) (cur : Query.Cursor (Fin 3))
    (mData fData : Ptr) (hm : AccountView.dataPtr (cur.slot 1) = mData)
    (hf : AccountView.dataPtr (cur.slot 2) = fData) (s : SvmState) :
    refreshProbeBranch slotIdx curSlot cur s =
      (do
        let lp := legPtrAt fData slotIdx
        let side ← Leg.get_side lp
        let rawB ← Leg.get_rawBasis lp
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
        let kSide ← if side == SIDE_LONG then Market.get_kLong mData else Market.get_kShort mData
        let entryK ← Leg.get_entryK lp
        SolanaM.require (entryK > kSide) PErr.positionHealthy
        let loss ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
        let avail1 ← checkedAdd64 (← Leg.get_posPnl lp) (← PortfolioHeader.get_capital fData)
        let availTot ← checkedAdd64 avail1 (← Leg.get_lockedMm lp)
        SolanaM.require (loss > availTot) PErr.positionHealthy
        Leg.set_bankruptMark lp 1
        Leg.set_lastRefreshSlot lp curSlot) s := by
  have h0 : fData + refreshLegsTable.fieldOffAt slotIdx 0 = legPtrAt fData slotIdx := by
    simpa [UInt64.add_zero] using refreshSlotOff_eq fData slotIdx 0
  have hRaw : fData + refreshLegsTable.fieldOffAt slotIdx Leg.rawBasisOff.toNat =
      legPtrAt fData slotIdx + Leg.rawBasisOff := refreshSlotOff_eq fData slotIdx Leg.rawBasisOff
  have hEnt : fData + refreshLegsTable.fieldOffAt slotIdx Leg.entryKOff.toNat =
      legPtrAt fData slotIdx + Leg.entryKOff := refreshSlotOff_eq fData slotIdx Leg.entryKOff
  have hPnl : fData + refreshLegsTable.fieldOffAt slotIdx Leg.posPnlOff.toNat =
      legPtrAt fData slotIdx + Leg.posPnlOff := refreshSlotOff_eq fData slotIdx Leg.posPnlOff
  have hLck : fData + refreshLegsTable.fieldOffAt slotIdx Leg.lockedMmOff.toNat =
      legPtrAt fData slotIdx + Leg.lockedMmOff := refreshSlotOff_eq fData slotIdx Leg.lockedMmOff
  have hSlot : fData + refreshLegsTable.fieldOffAt slotIdx Leg.lastRefreshSlotOff.toNat =
      legPtrAt fData slotIdx + Leg.lastRefreshSlotOff :=
    refreshSlotOff_eq fData slotIdx Leg.lastRefreshSlotOff
  unfold refreshProbeBranch refreshProbeRead refreshProbeCompute refreshProbeWrites
  dsimp only [SlotTable.writeSlotAt, Writes.emit, Writes.put, Writes.nil, Query.bind, Query.pure,
    Query.word, Scalar.bind, Scalar.pure, Scalar.require, Scalar.add,
    Leg.get_side, Leg.get_rawBasis, Leg.get_entryK, Leg.get_posPnl, Leg.get_lockedMm,
    Leg.set_bankruptMark, Leg.set_lastRefreshSlot, Market.get_kLong, Market.get_kShort,
    PortfolioHeader.get_capital, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    loadU64, rawLoadU64, loadU8, rawLoadU8, storeU64, rawStoreU64, storeU8, rawStoreU8]
  rw [hm, hf, h0, hRaw, hEnt, hPnl, hLck, hSlot, mulDivCeilSatScalar_run_eq,
    readU64_byte1_eq_readU8 s (legPtrAt fData slotIdx)]
  have hSideL : ((s.readU8 (legPtrAt fData slotIdx + 1)).toUInt64 == SIDE_LONG.toUInt64) =
      (s.readU8 (legPtrAt fData slotIdx + 1) == SIDE_LONG) := u8_toUInt64_beq _ _
  have hSideF : ((s.readU8 (legPtrAt fData slotIdx + 1)).toUInt64 != SIDE_FLAT.toUInt64) =
      (s.readU8 (legPtrAt fData slotIdx + 1) != SIDE_FLAT) := u8_toUInt64_bne _ _
  have h1Off : (Leg.sideOff : UInt64) = 1 := rfl
  have h2Off : (Leg.bankruptMarkOff : UInt64) = 2 := rfl
  rw [hSideL, hSideF, h1Off, h2Off]
  cases hC1 : (s.readU8 (legPtrAt fData slotIdx + 1) != SIDE_FLAT &&
      decide (s.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) > 0))
  · simp [SolanaM.require, SolanaM.fail]
  · simp only [SolanaM.require, ↓reduceIte, SolanaM.pure]
    cases hIsL : (s.readU8 (legPtrAt fData slotIdx + 1) == SIDE_LONG)
    · simpa only [Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
        SolanaM.require, SolanaM.fail, loadU64, rawLoadU64, storeU8, rawStoreU8, storeU64, rawStoreU64]
        using probeTail_eq s (legPtrAt fData slotIdx) fData curSlot (s.readU64 (mData + Market.kShortOff))
    · simpa only [↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
        SolanaM.require, SolanaM.fail, loadU64, rawLoadU64, storeU8, rawStoreU8, storeU64, rawStoreU64]
        using probeTail_eq s (legPtrAt fData slotIdx) fData curSlot (s.readU64 (mData + Market.kLongOff))


/-! ### 3. Read-Only Check Equivalences & Clock-Commutation Helpers -/

/-- Shared writable program-owned magic-tagged `AccountSpec` carrier matching
    `dexSpec`, `marketSpec`, and `portfolioSpec` by `rfl`. -/
def ownedAccSpec {ι : Type} (sz : UInt64) (mag : UInt32) : AccountSpec ι :=
  { writable := true, owner := .program, minSize := sz,
    tag := some (0, mag), errTag := PErr.invalidMagic }

private theorem getClockSlot_exec_of_stackHi {s : SvmState} (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ sClock, Kernels.getClockSlot s = .ok s.slot sClock ∧
      ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → sClock.mem a = s.mem a := by
  have hBufNe : (STACK_MEM_HI - 40 == 0) = false := by decide
  have hBufOk : (decide ((STACK_MEM_HI - 40).toNat ≥ ACC_MEM_LO.toNat) ||
      ((STACK_MEM_HI - 40).toNat % 8 != 0)) = false := by decide
  have hSpGe : 40 ≤ s.stackSp.toNat := by
    rw [hSp]
    decide
  have hAlloc : stackAlloc 40 s = .ok (STACK_MEM_HI - 40) { s with stackSp := STACK_MEM_HI - 40 } := by
    unfold stackAlloc rawStackAlloc
    rw [hSp]
    rfl
  have hClock : ∃ sClock, Kernels.getClockSlot s = .ok s.slot sClock := by
    unfold Kernels.getClockSlot
    simp only [Bind.bind, SolanaM.bind, hAlloc, sysGetClock, hBufNe, hBufOk,
      Bool.false_eq_true, ↓reduceIte, SolanaM.require, beq_self_eq_true, SolanaM.pure,
      loadU64, rawLoadU64, UInt64.add_zero]
    refine ⟨_, congrArg (fun v => SvmStep.ok v _) ?_⟩
    have hDisj : ∀ (v : UInt64) (st : SvmState) (off : UInt64),
        off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 →
        (st.writeU64 (STACK_MEM_HI - 40 + off) v).readU64 (STACK_MEM_HI - 40) =
          st.readU64 (STACK_MEM_HI - 40) := by
      intro v st off hoff
      have hne : ∀ k j : Fin 8,
          (STACK_MEM_HI - 40) + UInt64.ofNat k.val ≠ (STACK_MEM_HI - 40) + off + UInt64.ofNat j.val := by
        rcases hoff with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
      have hmem : ∀ k : Fin 8,
          (st.writeU64 (STACK_MEM_HI - 40 + off) v).mem ((STACK_MEM_HI - 40) + UInt64.ofNat k.val) =
            st.mem ((STACK_MEM_HI - 40) + UInt64.ofNat k.val) := by
        intro k
        simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
          UInt64.add_assoc]
        have hk7 : (STACK_MEM_HI - 40) + UInt64.ofNat k.val ≠ (STACK_MEM_HI - 40) + (off + 7) := by
          simpa [UInt64.add_assoc] using hne k ⟨7, by decide⟩
        have hk6 : (STACK_MEM_HI - 40) + UInt64.ofNat k.val ≠ (STACK_MEM_HI - 40) + (off + 6) := by
          simpa [UInt64.add_assoc] using hne k ⟨6, by decide⟩
        have hk5 : (STACK_MEM_HI - 40) + UInt64.ofNat k.val ≠ (STACK_MEM_HI - 40) + (off + 5) := by
          simpa [UInt64.add_assoc] using hne k ⟨5, by decide⟩
        have hk4 : (STACK_MEM_HI - 40) + UInt64.ofNat k.val ≠ (STACK_MEM_HI - 40) + (off + 4) := by
          simpa [UInt64.add_assoc] using hne k ⟨4, by decide⟩
        have hk3 : (STACK_MEM_HI - 40) + UInt64.ofNat k.val ≠ (STACK_MEM_HI - 40) + (off + 3) := by
          simpa [UInt64.add_assoc] using hne k ⟨3, by decide⟩
        have hk2 : (STACK_MEM_HI - 40) + UInt64.ofNat k.val ≠ (STACK_MEM_HI - 40) + (off + 2) := by
          simpa [UInt64.add_assoc] using hne k ⟨2, by decide⟩
        have hk1 : (STACK_MEM_HI - 40) + UInt64.ofNat k.val ≠ (STACK_MEM_HI - 40) + (off + 1) := by
          simpa [UInt64.add_assoc] using hne k ⟨1, by decide⟩
        have hk0 : (STACK_MEM_HI - 40) + UInt64.ofNat k.val ≠ (STACK_MEM_HI - 40) + off := by
          simpa [UInt64.add_zero] using hne k ⟨0, by decide⟩
        simp [hk7, hk6, hk5, hk4, hk3, hk2, hk1, hk0]
      simp only [SvmState.readU64, SvmState.readU32]
      have h0 : (st.writeU64 (STACK_MEM_HI - 40 + off) v).mem (STACK_MEM_HI - 40) =
          st.mem (STACK_MEM_HI - 40) := by
        simpa [UInt64.add_zero] using hmem ⟨0, by decide⟩
      have h1 : (st.writeU64 (STACK_MEM_HI - 40 + off) v).mem (STACK_MEM_HI - 40 + 1) =
          st.mem (STACK_MEM_HI - 40 + 1) := hmem ⟨1, by decide⟩
      have h2 : (st.writeU64 (STACK_MEM_HI - 40 + off) v).mem (STACK_MEM_HI - 40 + 2) =
          st.mem (STACK_MEM_HI - 40 + 2) := hmem ⟨2, by decide⟩
      have h3 : (st.writeU64 (STACK_MEM_HI - 40 + off) v).mem (STACK_MEM_HI - 40 + 3) =
          st.mem (STACK_MEM_HI - 40 + 3) := hmem ⟨3, by decide⟩
      have h4 : (st.writeU64 (STACK_MEM_HI - 40 + off) v).mem (STACK_MEM_HI - 40 + 4) =
          st.mem (STACK_MEM_HI - 40 + 4) := hmem ⟨4, by decide⟩
      have h5 : (st.writeU64 (STACK_MEM_HI - 40 + off) v).mem (STACK_MEM_HI - 40 + 4 + 1) =
          st.mem (STACK_MEM_HI - 40 + 4 + 1) := by
        simpa [UInt64.add_assoc] using hmem ⟨5, by decide⟩
      have h6 : (st.writeU64 (STACK_MEM_HI - 40 + off) v).mem (STACK_MEM_HI - 40 + 4 + 2) =
          st.mem (STACK_MEM_HI - 40 + 4 + 2) := by
        simpa [UInt64.add_assoc] using hmem ⟨6, by decide⟩
      have h7 : (st.writeU64 (STACK_MEM_HI - 40 + off) v).mem (STACK_MEM_HI - 40 + 4 + 3) =
          st.mem (STACK_MEM_HI - 40 + 4 + 3) := by
        simpa [UInt64.add_assoc] using hmem ⟨7, by decide⟩
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [hDisj _ _ 32 (Or.inr (Or.inr (Or.inr rfl))),
      hDisj _ _ 24 (Or.inr (Or.inr (Or.inl rfl))),
      hDisj _ _ 16 (Or.inr (Or.inl rfl)),
      hDisj _ _ 8 (Or.inl rfl),
      SvmState.readU64_writeU64_same]
  obtain ⟨sClock, hOk⟩ := hClock
  have hFoot := (PromiseCoreKernelFootprints.getClockSlot_foot hSpGe hOk).1
  refine ⟨sClock, hOk, fun a ha => hFoot.mem a ?_⟩
  intro hBad
  rcases hBad with hLt | hFalse
  · have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    rw [hSp] at hLt
    omega
  · exact False.elim hFalse

private theorem readU64_eq_of_mem_ge {s1 s2 : SvmState} {p : Ptr}
    (hAgree : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s2.mem a)
    (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hNoWrap : p.toNat + 8 ≤ 2 ^ 64) :
    s1.readU64 p = s2.readU64 p := by
  have hk : ∀ k : Nat, k < 8 → ACC_MEM_LO.toNat ≤ (p + UInt64.ofNat k).toNat := by
    intro k hk
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h5 : p + 4 + 1 = p + 5 := by
    rw [UInt64.add_assoc]
    rfl
  have h6 : p + 4 + 2 = p + 6 := by
    rw [UInt64.add_assoc]
    rfl
  have h7 : p + 4 + 3 = p + 7 := by
    rw [UInt64.add_assoc]
    rfl
  simp only [SvmState.readU64, SvmState.readU32, h5, h6, h7]
  rw [hAgree p hp, hAgree (p + 1) (hk 1 (by decide)), hAgree (p + 2) (hk 2 (by decide)),
    hAgree (p + 3) (hk 3 (by decide)), hAgree (p + 4) (hk 4 (by decide)),
    hAgree (p + 5) (hk 5 (by decide)), hAgree (p + 6) (hk 6 (by decide)),
    hAgree (p + 7) (hk 7 (by decide))]

private theorem readPubkey_eq_of_mem_ge {s1 s2 : SvmState} {p : Ptr}
    (hAgree : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s2.mem a)
    (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hNoWrap : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey s1 p = readPubkey s2 p := by
  have hOff : ∀ k : Nat, k ≤ 24 →
      ACC_MEM_LO.toNat ≤ (p + UInt64.ofNat k).toNat ∧
      (p + UInt64.ofNat k).toNat + 8 ≤ 2 ^ 64 := by
    intro k hk
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h8 : ACC_MEM_LO.toNat ≤ (p + 8).toNat ∧ (p + 8).toNat + 8 ≤ 2 ^ 64 := hOff 8 (by decide)
  have h16 : ACC_MEM_LO.toNat ≤ (p + 16).toNat ∧ (p + 16).toNat + 8 ≤ 2 ^ 64 := hOff 16 (by decide)
  have h24 : ACC_MEM_LO.toNat ≤ (p + 24).toNat ∧ (p + 24).toNat + 8 ≤ 2 ^ 64 := hOff 24 (by decide)
  simp only [readPubkey]
  rw [readU64_eq_of_mem_ge hAgree hp (by omega),
    readU64_eq_of_mem_ge hAgree h8.1 h8.2,
    readU64_eq_of_mem_ge hAgree h16.1 h16.2,
    readU64_eq_of_mem_ge hAgree h24.1 h24.2]

private theorem findLegLoop_ro (fData mid : UInt64) (s : SvmState) :
    ∀ (k : Nat) (_hk : k ≤ 8) (r : UInt64) (t : SvmState),
      findLegLoop fData mid (UInt64.ofNat k) s = .ok r t → t = s := by
  intro k
  induction hr : (8 - k) generalizing k with
  | zero =>
    intro _ r t hl
    have hk8 : k = 8 := by omega
    subst hk8
    rw [findLegLoop.eq_def] at hl
    have hge : MAX_LEGS ≤ UInt64.ofNat 8 := by decide
    simp only [ge_iff_le, hge, ↓reduceDIte] at hl
    exact (SvmStep.ok.inj hl).2.symm
  | succ rem ih =>
    intro _ r t hl
    rw [findLegLoop_step fData mid s k (by omega)] at hl
    cases hM : (s.readU8 (legPtrAt fData (UInt64.ofNat k) + Leg.activeOff) != 0 &&
        s.readU64 (legPtrAt fData (UInt64.ofNat k) + Leg.marketIdOff) == mid)
    · rw [hM] at hl
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      exact ih (k + 1) (by omega) (by omega) r t hl
    · rw [hM] at hl
      simp only [↓reduceIte] at hl
      exact (SvmStep.ok.inj hl).2.symm

private theorem findLegLoop_eq_of_mem_ge {s1 s2 : SvmState} {fData mid : UInt64}
    (hAgree : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s2.mem a)
    (hLo : ACC_MEM_LO.toNat ≤ fData.toNat) (hHi : fData.toNat + 976 ≤ 2 ^ 64) :
    ∀ (i : Nat) (_hi : i ≤ 8),
      (findLegLoop fData mid (UInt64.ofNat i) s1 =
        match findLegLoop fData mid (UInt64.ofNat i) s2 with
        | .ok v _ => .ok v s1
        | .err c _ => .err c s1) := by
  intro i
  induction hRem : (8 - i) generalizing i with
  | zero =>
    intro _
    have hi8 : i = 8 := by omega
    subst hi8
    have hGe : MAX_LEGS ≤ UInt64.ofNat 8 := by decide
    rw [findLegLoop.eq_def, findLegLoop.eq_def]
    simp only [ge_iff_le, hGe, ↓reduceDIte]
    rfl
  | succ r ih =>
    intro _
    have hlt : i < 8 := by omega
    rw [findLegLoop_step fData mid s1 i hlt, findLegLoop_step fData mid s2 i hlt]
    have hLegLo : ACC_MEM_LO.toNat ≤ (legPtrAt fData (UInt64.ofNat i)).toNat ∧
        (legPtrAt fData (UInt64.ofNat i)).toNat + 104 ≤ 2 ^ 64 := by
      have h144 : PortfolioHeader.size.toNat = 144 := rfl
      have h104 : Leg.size.toNat = 104 := rfl
      have hI : (UInt64.ofNat i).toNat = i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hMul : (UInt64.ofNat i * Leg.size).toNat = i * 104 := by
        rw [UInt64.toNat_mul, hI, h104, Nat.mod_eq_of_lt (by omega)]
      have hHdr : (fData + PortfolioHeader.size).toNat = fData.toNat + 144 := by
        rw [UInt64.toNat_add, h144, Nat.mod_eq_of_lt (by omega)]
      simp only [legPtrAt, slotAddr]
      rw [UInt64.toNat_add, hHdr, hMul, Nat.mod_eq_of_lt (by omega)]
      omega
    have hAct : s1.readU8 (legPtrAt fData (UInt64.ofNat i) + Leg.activeOff) =
        s2.readU8 (legPtrAt fData (UInt64.ofNat i) + Leg.activeOff) := by
      have h0 : Leg.activeOff = 0 := rfl
      rw [h0, UInt64.add_zero]
      exact hAgree _ hLegLo.1
    have hMid : s1.readU64 (legPtrAt fData (UInt64.ofNat i) + Leg.marketIdOff) =
        s2.readU64 (legPtrAt fData (UInt64.ofNat i) + Leg.marketIdOff) := by
      have hOff : Leg.marketIdOff.toNat = 8 := rfl
      apply readU64_eq_of_mem_ge hAgree
      · rw [UInt64.toNat_add, hOff, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [UInt64.toNat_add, hOff, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [hAct, hMid]
    cases (s2.readU8 (legPtrAt fData (UInt64.ofNat i) + Leg.activeOff) != 0 &&
        s2.readU64 (legPtrAt fData (UInt64.ofNat i) + Leg.marketIdOff) == mid)
    · simpa only [Bool.false_eq_true, ↓reduceIte] using ih (i + 1) (by omega) (by omega)
    · rfl

theorem ro_check_ok_iff {α : Type} {m : SolanaM Unit} {k : SolanaM α} {s s' : SvmState} {r : α}
    (hRo : ∀ t, m s = .ok () t → t = s) :
    (m >>= fun _ => k) s = .ok r s' ↔ m s = .ok () s ∧ k s = .ok r s' := by
  constructor
  · intro h
    rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, t, hm, hk⟩
    rcases hRo t hm with rfl
    exact ⟨hm, hk⟩
  · intro ⟨hm, hk⟩
    exact (bind_ok_iff ..).mpr ⟨(), s, hm, hk⟩

theorem ro_qbind_ok_iff {ι : Type} {l : Nat} {α : Type} {q : Query ι l Unit} {k : Unit → Query ι l α}
    {cur : Query.Cursor ι} {s s' : SvmState} {r : α}
    (hRo : ∀ t, q.run cur s = .ok () t → t = s) :
    (q >>= k).run cur s = .ok r s' ↔ q.run cur s = .ok () s ∧ (k ()).run cur s = .ok r s' := by
  constructor
  · intro h
    rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, t, hm, hk⟩
    cases hRo t hm
    exact ⟨hm, hk⟩
  · intro ⟨hm, hk⟩
    exact (bind_ok_iff ..).mpr ⟨(), s, hm, hk⟩

theorem requireWritable_ro (a : AccountView) (s t : SvmState)
    (h : (requireWritable a) s = .ok () t) : t = s := by
  dsimp only [requireWritable, AccountView.requireWritable, AccountView.isWritable,
    Bind.bind, SolanaM.bind, loadU8, rawLoadU8, SolanaM.require, SolanaM.pure, SolanaM.fail] at h
  cases hC : (s.readU8 (a + ABI.accIsWritableOffset) != 0)
  · rw [hC] at h
    cases h
  · rw [hC] at h
    exact (SvmStep.ok.inj h).2.symm

theorem requireSigner_ro (a : AccountView) (s t : SvmState)
    (h : (requireSigner a) s = .ok () t) : t = s := by
  dsimp only [requireSigner, AccountView.requireSigner, AccountView.isSigner,
    Bind.bind, SolanaM.bind, loadU8, rawLoadU8, SolanaM.require, SolanaM.pure, SolanaM.fail] at h
  cases hC : (s.readU8 (a + ABI.accIsSignerOffset) != 0)
  · rw [hC] at h
    cases h
  · rw [hC] at h
    exact (SvmStep.ok.inj h).2.symm

theorem requireKeyEq_ro (a b : Ptr) (err : UInt64) (s t : SvmState)
    (h : requireKeyEq a b err s = .ok () t) : t = s := by
  dsimp only [requireKeyEq, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail] at h
  have hPk := (pubkeyEq_ok_iff a b (decide (readPubkey s a = readPubkey s b)) s s).mpr ⟨rfl, rfl⟩
  rw [hPk] at h
  cases hC : decide (readPubkey s a = readPubkey s b)
  · rw [hC] at h
    cases h
  · rw [hC] at h
    exact (SvmStep.ok.inj h).2.symm

theorem requireKeyNe_ro (a b : Ptr) (err : UInt64) (s t : SvmState)
    (h : requireKeyNe a b err s = .ok () t) : t = s := by
  dsimp only [requireKeyNe, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail] at h
  have hPk := (pubkeyEq_ok_iff a b (decide (readPubkey s a = readPubkey s b)) s s).mpr ⟨rfl, rfl⟩
  rw [hPk] at h
  cases hC : decide (readPubkey s a = readPubkey s b)
  · rw [hC] at h
    exact (SvmStep.ok.inj h).2.symm
  · rw [hC] at h
    cases h

theorem checkOwnedMagic_ro (a : AccountView) (pid sz : UInt64) (mag : UInt32) (err : UInt64)
    (s t : SvmState) (h : checkOwnedMagic a pid sz mag err s = .ok () t) : t = s := by
  dsimp only [checkOwnedMagic, checkOwned, checkMagic, requireKeyEq, AccountView.dataLen,
    AccountView.readDataU32, Bind.bind, SolanaM.bind, loadU64, rawLoadU64, loadU32, rawLoadU32,
    SolanaM.require, SolanaM.pure, SolanaM.fail] at h
  have hPk := (pubkeyEq_ok_iff (AccountView.ownerPtr a) pid
    (decide (readPubkey s (AccountView.ownerPtr a) = readPubkey s pid)) s s).mpr ⟨rfl, rfl⟩
  rw [hPk] at h
  cases hO : decide (readPubkey s (AccountView.ownerPtr a) = readPubkey s pid)
  · rw [hO] at h
    cases h
  · rw [hO] at h
    simp only [↓reduceIte, SolanaM.pure] at h
    cases hL : (s.readU64 (a + ABI.accDataLenOffset) == sz)
    · rw [hL] at h
      cases h
    · rw [hL] at h
      simp only [↓reduceIte, SolanaM.pure] at h
      cases hM : (s.readU32 (a + (ABI.accDataOffset + 0)) == mag)
      · rw [hM] at h
        cases h
      · rw [hM] at h
        exact (SvmStep.ok.inj h).2.symm

theorem ownedSpec_ro {ι : Type} {l : Nat} (i : ι) (sz : UInt64) (mag : UInt32) (hSz : sz > 0)
    (cur : Query.Cursor ι) (s t : SvmState)
    (h : ((ownedAccSpec sz mag).check (l := l) i).run cur s = .ok () t) : t = s := by
  dsimp only [ownedAccSpec, AccountSpec.check] at h
  simp only [↓reduceIte, Bool.false_eq_true, hSz, Query.bind, Query.pure, Query.writable, Query.same,
    Query.Key.ptr, Query.size, Query.tag, Query.check, Bind.bind, SolanaM.bind, Pure.pure,
    SolanaM.pure, SolanaM.require, AccountView.isWritable, AccountView.dataLen,
    AccountView.dataPtr, rawLoadU8, loadU32, rawLoadU32, rawLoadU64] at h
  have hPk := (pubkeyEq_ok_iff (AccountView.ownerPtr (cur.slot i)) cur.pid
    (decide (readPubkey s (AccountView.ownerPtr (cur.slot i)) = readPubkey s cur.pid)) s s).mpr ⟨rfl, rfl⟩
  cases h1 : (s.readU8 (cur.slot i + ABI.accIsWritableOffset) != 0)
  · rw [h1] at h
    cases h
  · rw [h1] at h
    simp only [↓reduceIte, SolanaM.pure, hPk] at h
    cases h2 : decide (readPubkey s (AccountView.ownerPtr (cur.slot i)) = readPubkey s cur.pid)
    · rw [h2] at h
      cases h
    · rw [h2] at h
      simp only [↓reduceIte, SolanaM.pure] at h
      cases h3 : decide (s.readU64 (cur.slot i + ABI.accDataLenOffset) ≥ sz)
      · rw [h3] at h
        cases h
      · rw [h3] at h
        simp only [↓reduceIte, SolanaM.pure] at h
        cases h4 : (s.readU32 (cur.slot i + ABI.accDataOffset + 0) == mag)
        · rw [h4] at h
          cases h
        · rw [h4] at h
          exact (SvmStep.ok.inj h).2.symm

theorem acctSpec_owned_ok_iff {ι : Type} {l : Nat} (i : ι) (sz : UInt64) (mag : UInt32) (hSz : sz > 0)
    (cur : Query.Cursor ι) (s : SvmState) :
    (((ownedAccSpec sz mag).check (l := l) i).run cur s = .ok () s ∧
      (Query.check (ι := ι) (l := l) (s.readU64 (cur.slot i + ABI.accDataLenOffset) == sz)
        Err.invalidAccountData).run cur s = .ok () s) ↔
    ((requireWritable (cur.slot i)) s = .ok () s ∧
      checkOwnedMagic (cur.slot i) cur.pid sz mag PErr.invalidMagic s = .ok () s) := by
  dsimp only [ownedAccSpec, AccountSpec.check, checkOwnedMagic, checkOwned, checkMagic,
    requireWritable, AccountView.requireWritable, requireKeyEq]
  simp only [↓reduceIte, Bool.false_eq_true, hSz, Query.bind, Query.pure, Query.writable, Query.same,
    Query.Key.ptr, Query.size, Query.tag, Query.check, AccountView.isWritable, AccountView.dataLen,
    AccountView.readDataU32, AccountView.dataPtr, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    SolanaM.require, rawLoadU8, loadU32, rawLoadU32, rawLoadU64]
  have hPk := (pubkeyEq_ok_iff (AccountView.ownerPtr (cur.slot i)) cur.pid
    (decide (readPubkey s (AccountView.ownerPtr (cur.slot i)) = readPubkey s cur.pid)) s s).mpr ⟨rfl, rfl⟩
  have hAdd0 : cur.slot i + (ABI.accDataOffset + 0) = cur.slot i + ABI.accDataOffset + 0 := by
    rw [UInt64.add_assoc]
  rw [hAdd0]
  cases hW : (s.readU8 (cur.slot i + ABI.accIsWritableOffset) != 0)
  · simp [SolanaM.fail]
  · simp only [↓reduceIte, SolanaM.pure, hPk]
    cases hO : decide (readPubkey s (AccountView.ownerPtr (cur.slot i)) = readPubkey s cur.pid)
    · simp [SolanaM.fail]
    · simp only [↓reduceIte, SolanaM.pure]
      by_cases hEq : s.readU64 (cur.slot i + ABI.accDataLenOffset) = sz
      · have hGe : decide (s.readU64 (cur.slot i + ABI.accDataLenOffset) ≥ sz) = true := by
          rw [hEq]
          exact decide_eq_true (UInt64.le_refl _)
        have hBeq : (s.readU64 (cur.slot i + ABI.accDataLenOffset) == sz) = true := by
          simp [hEq]
        simp only [hGe, hBeq, ↓reduceIte, SolanaM.pure]
        cases (s.readU32 (cur.slot i + ABI.accDataOffset + 0) == mag)
        · simp [SolanaM.fail]
        · simp
      · have hBeq : (s.readU64 (cur.slot i + ABI.accDataLenOffset) == sz) = false :=
          beq_false_of_ne hEq
        simp [hBeq, SolanaM.fail]

theorem signerSpec_ok_iff {ι : Type} {l : Nat} (i : ι) (cur : Query.Cursor ι) (s s' : SvmState) :
    (signerSpec.check (l := l) i).run cur s = .ok () s' ↔
      (requireSigner (cur.slot i)) s = .ok () s' := by
  dsimp only [signerSpec, AccountSpec.check, requireSigner, AccountView.requireSigner]
  have h0not : ¬ ((0 : UInt64) > 0) := by decide
  simp only [↓reduceIte, Bool.false_eq_true, h0not, Query.bind, Query.pure, Query.signer,
    Query.check, AccountView.isSigner, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    SolanaM.require, rawLoadU8]
  cases (s.readU8 (cur.slot i + ABI.accIsSignerOffset) != 0)
  · simp [SolanaM.fail]
  · simp [SolanaM.pure]

theorem queryCheck_ro {ι : Type} {l : Nat} (c : Bool) (err : UInt64)
    (cur : Query.Cursor ι) (s t : SvmState)
    (h : (Query.check (ι := ι) (l := l) c err).run cur s = .ok () t) : t = s := by
  dsimp only [Query.check, SolanaM.require, SolanaM.pure, SolanaM.fail] at h
  cases c
  · cases h
  · exact (SvmStep.ok.inj h).2.symm

theorem querySame_ok_iff {ι : Type} {l : Nat} (a b : Query.Key ι) (err : UInt64)
    (cur : Query.Cursor ι) (s s' : SvmState) :
    (Query.bind (Query.same (l := l) a b) fun eq => Query.check eq err).run cur s = .ok () s' ↔
      requireKeyEq (a.ptr cur) (b.ptr cur) err s = .ok () s' := by
  dsimp only [Query.bind, Query.same, Query.check, requireKeyEq, Bind.bind, SolanaM.bind,
    SolanaM.require, SolanaM.pure, SolanaM.fail]
  rfl

theorem queryNotSame_ok_iff {ι : Type} {l : Nat} (i j : ι) (err : UInt64)
    (cur : Query.Cursor ι) (s s' : SvmState) :
    (Query.bind (Query.same (l := l) (.account i) (.account j)) fun eq => Query.check (!eq) err).run cur s =
        .ok () s' ↔
      requireKeyNe (AccountView.keyPtr (cur.slot i)) (AccountView.keyPtr (cur.slot j)) err s = .ok () s' := by
  dsimp only [Query.bind, Query.same, Query.check, Query.Key.ptr, requireKeyNe, Bind.bind, SolanaM.bind,
    SolanaM.require, SolanaM.pure, SolanaM.fail]
  rfl

/-! ### 4. Op 10 (`RefreshLeg`) Exact Equivalence -/

private theorem parseStrict3_iff_valid {s : SvmState} {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (r : AccountView × AccountView × AccountView × IxData × Ptr) (t : SvmState) :
    Input.parseStrict3 ACC_MEM_LO dupErr s = .ok r t ↔
      (t = s ∧ ∃ h3 : 3 ≤ specs.length,
        (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
        (specs[2]'(by omega)).isDup = false ∧
        r = (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
          { ptr := afterAccsPtr ACC_MEM_LO specs + 8, len := ixLen },
          afterAccsPtr ACC_MEM_LO specs + 8 + ixLen)) := by
  rcases r with ⟨a0, a1, a2, ixSl, pid⟩
  constructor
  · intro h
    obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, h0, h1, h2⟩ := hv.parseStrict3_ok h
    exact ⟨rfl, h3, h0, h1, h2, rfl⟩
  · intro ⟨ht, h3, h0, h1, h2, hEq⟩
    cases ht
    cases hEq
    unfold Input.parseStrict3
    have hNdOk : ∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
        AccountView.requireNonDup (accPtr ACC_MEM_LO specs k) dupErr s = .ok () s := by
      intro k hk hnd
      have hS := hv.slotsValid k hk
      simp only [ValidAccSlot, hnd, Bool.false_eq_true, ↓reduceIte] at hS
      exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hS.1, rfl⟩
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hv.parse3_valid h3,
      hNdOk 0 (by omega) h0, hNdOk 1 (by omega) h1, hNdOk 2 (by omega) h2]

private theorem parsePrefixStrict3_iff_valid {s : SvmState} {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) (cur : Query.Cursor (Fin 3)) (t : SvmState) :
    parsePrefixStrict 3 ACC_MEM_LO dupErr s = .ok cur t ↔
      (t = s ∧ ∃ h3 : 3 ≤ specs.length,
        (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
        (specs[2]'(by omega)).isDup = false ∧
        cur = ⟨Fin.cases (accPtr ACC_MEM_LO specs 0)
          (Fin.cases (accPtr ACC_MEM_LO specs 1) (Fin.cases (accPtr ACC_MEM_LO specs 2) Fin.elim0)),
          { ptr := afterAccsPtr ACC_MEM_LO specs + 8, len := ixLen },
          afterAccsPtr ACC_MEM_LO specs + 8 + ixLen⟩) := by
  constructor
  · intro h
    unfold parsePrefixStrict at h
    have hNum : Input.numAccounts ACC_MEM_LO s = .ok (UInt64.ofNat specs.length) s :=
      congrArg (fun v => SvmStep.ok v s) hv.numAccsEq
    have hFirst : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO specs 0 := by
      cases specs
      · exact (UInt64.add_zero _).symm
      · exact (UInt64.add_zero _).symm
    rcases (bind_ok_iff ..).mp h with ⟨n, s0, hN, hRest⟩
    rw [hNum] at hN
    obtain ⟨hn, hs0⟩ := SvmStep.ok.inj hN
    subst hn
    cases hs0
    rcases (bind_ok_iff ..).mp hRest with ⟨⟨⟩, s1, hGeR, hRest⟩
    obtain ⟨hGe, hs1⟩ := (require_ok_iff ..).mp hGeR
    cases hs1
    have hLenLt := hv.lenLt64
    have h3 : 3 ≤ specs.length := by
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt] using
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    have hSub : UInt64.ofNat specs.length - UInt64.ofNat 3 = UInt64.ofNat (specs.length - 3) :=
      UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_sub_of_le _ _ (of_decide_eq_true hGe)]
        simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt,
          Nat.mod_eq_of_lt (by omega : specs.length - 3 < 2 ^ 64)])
    rw [hFirst] at hRest
    rcases (bind_ok_iff ..).mp hRest with ⟨⟨slots, after0⟩, sS, hS, hTail⟩
    change (AccountView.requireNonDup (accPtr ACC_MEM_LO specs 0) dupErr >>= _) s = .ok (slots, after0) sS at hS
    rcases (bind_ok_iff ..).mp hS with ⟨⟨⟩, u0, h0, hS⟩
    obtain ⟨m0, hu0⟩ := (AccountView.requireNonDup_ok_iff ..).mp h0
    cases hu0
    rcases (bind_ok_iff ..).mp hS with ⟨p1, u1, hN0, hS⟩
    rw [hv.nextCursor_at (k := 0) (by omega)] at hN0
    obtain ⟨hp1, hu1⟩ := SvmStep.ok.inj hN0
    cases hp1
    cases hu1
    rcases (bind_ok_iff ..).mp hS with ⟨⟨rest1, a1⟩, u2, hS1, hRet0⟩
    change (AccountView.requireNonDup (accPtr ACC_MEM_LO specs 1) dupErr >>= _) s = .ok (rest1, a1) u2 at hS1
    rcases (bind_ok_iff ..).mp hS1 with ⟨⟨⟩, u3, h1, hS1⟩
    obtain ⟨m1, hu3⟩ := (AccountView.requireNonDup_ok_iff ..).mp h1
    cases hu3
    rcases (bind_ok_iff ..).mp hS1 with ⟨p2, u4, hN1, hS1⟩
    rw [hv.nextCursor_at (k := 1) (by omega)] at hN1
    obtain ⟨hp2, hu4⟩ := SvmStep.ok.inj hN1
    cases hp2
    cases hu4
    rcases (bind_ok_iff ..).mp hS1 with ⟨⟨rest2, a2⟩, u5, hS2, hRet1⟩
    change (AccountView.requireNonDup (accPtr ACC_MEM_LO specs 2) dupErr >>= _) s = .ok (rest2, a2) u5 at hS2
    rcases (bind_ok_iff ..).mp hS2 with ⟨⟨⟩, u6, h2, hS2⟩
    obtain ⟨m2, hu6⟩ := (AccountView.requireNonDup_ok_iff ..).mp h2
    cases hu6
    rcases (bind_ok_iff ..).mp hS2 with ⟨p3, u7, hN2, hS2⟩
    rw [hv.nextCursor_at (k := 2) (by omega)] at hN2
    obtain ⟨hp3, hu7⟩ := SvmStep.ok.inj hN2
    cases hp3
    cases hu7
    rcases (bind_ok_iff ..).mp hS2 with ⟨⟨rest3, a3⟩, u8, hS3, hRet2⟩
    obtain ⟨hR3, hu8⟩ := (pure_ok_iff ..).mp hS3
    cases hR3
    cases hu8
    obtain ⟨hR2, hu5⟩ := (pure_ok_iff ..).mp hRet2
    cases hR2
    cases hu5
    obtain ⟨hR1, hu2⟩ := (pure_ok_iff ..).mp hRet1
    cases hR1
    cases hu2
    obtain ⟨hR0, hsS⟩ := (pure_ok_iff ..).mp hRet0
    cases hR0
    cases hsS
    have hIxRd : rawLoadU64 (afterAccsPtr ACC_MEM_LO specs) s = .ok ixLen s :=
      congrArg (fun v => SvmStep.ok v s) hv.ixLenEq
    rcases (bind_ok_iff ..).mp hTail with ⟨after, u9, hSkip, hTail⟩
    rw [hSub, hv.skipAccounts_valid 3 h3] at hSkip
    obtain ⟨hAft, hu9⟩ := SvmStep.ok.inj hSkip
    cases hAft
    cases hu9
    rcases (bind_ok_iff ..).mp hTail with ⟨il, u10, hIl, hTail⟩
    rw [hIxRd] at hIl
    obtain ⟨hIlEq, hu10⟩ := SvmStep.ok.inj hIl
    cases hIlEq
    cases hu10
    obtain ⟨hCurEq, htEq⟩ := (pure_ok_iff ..).mp hTail
    cases hCurEq
    cases htEq
    exact ⟨rfl, h3, nonDup_of_marker_on_validInput hv (by omega) m0,
      nonDup_of_marker_on_validInput hv (by omega) m1,
      nonDup_of_marker_on_validInput hv (by omega) m2, rfl⟩
  · intro ⟨ht, h3, h0, h1, h2, hCur⟩
    cases ht
    subst hCur
    have hNd : ∀ i : Fin 3, (specs[i.val]'(by omega)).isDup = false := by
      intro i
      rcases i with ⟨_ | _ | _ | i, hi⟩
      · exact h0
      · exact h1
      · exact h2
      · omega
    have hOk := parsePrefixStrict_valid_specs 3 dupErr hv h3 hNd
    have hSlotsEq : (fun i : Fin 3 => accPtr ACC_MEM_LO specs i.val) =
        Fin.cases (accPtr ACC_MEM_LO specs 0)
          (Fin.cases (accPtr ACC_MEM_LO specs 1) (Fin.cases (accPtr ACC_MEM_LO specs 2) Fin.elim0)) := by
      funext i
      rcases i with ⟨_ | _ | _ | i, hi⟩
      · rfl
      · rfl
      · rfl
      · omega
    simpa only [hSlotsEq] using hOk

private theorem slot_addr_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {s : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (hMem : s.mem = (serializeTx c ms sg ix p).mem)
    (k : Nat) (hk : k < ms.length)
    (hnd : ((txAccSpecs c ms sg)[k]'(txAccSpecs_length c ms sg ▸ hk)).isDup = false) :
    let a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) k
    ACC_MEM_LO.toNat ≤ (AccountView.keyPtr a).toNat ∧
    (AccountView.keyPtr a).toNat + 32 ≤ 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ (AccountView.dataPtr a).toNat ∧
    (AccountView.dataPtr a).toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64 := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c ms sg ix p hB)
  have hkS : k < (txAccSpecs c ms sg).length := txAccSpecs_length c ms sg ▸ hk
  have hS := hv.slotsValid k hkS
  simp only [ValidAccSlot, hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hW := hv.noWrap
  have hMono : accOffsetNat (txAccSpecs c ms sg) (k + 1) ≤ totalAccsBytes (txAccSpecs c ms sg) :=
    accOffsetNat_mono (Nat.succ_le_of_lt hkS) (Nat.le_refl _)
  have hSucc : accOffsetNat (txAccSpecs c ms sg) (k + 1) =
      accOffsetNat (txAccSpecs c ms sg) k + ((txAccSpecs c ms sg)[k]'hkS).stride.toNat :=
    accOffsetNat_succ hkS
  have hStride : 88 + ((txAccSpecs c ms sg)[k]'hkS).dataLen.toNat ≤
      ((txAccSpecs c ms sg)[k]'hkS).stride.toNat := by
    have hDl := hS.2.2.2.2.2.2.2.2
    have hSb := (accStride_bounds ((txAccSpecs c ms sg)[k]'hkS).dataLen hDl).1
    unfold SerializedAccSpec.stride
    simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    omega
  have hAccToNat : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) k := by
    unfold accPtr
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.toNat_add, UInt64.toNat_add, h8, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
  have hDatOff : ABI.accDataOffset.toNat = 88 := rfl
  have hSzEq := hS.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [AccountView.keyPtr]
    rw [UInt64.toNat_add, hAccToNat, hKeyOff, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [AccountView.keyPtr]
    rw [UInt64.toNat_add, hAccToNat, hKeyOff, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [AccountView.dataPtr]
    rw [UInt64.toNat_add, hAccToNat, hDatOff, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [AccountView.dataPtr]
    rw [hSzEq, UInt64.toNat_add, hAccToNat, hDatOff, Nat.mod_eq_of_lt (by omega)]
    omega

open Lean in
local elab "ta_priv% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))

private theorem checkDmp_def (x y z : AccountView) (pr : Ptr) :
    (ta_priv% checkDexMarketPortfolio) x y z pr =
      (do
        requireWritable x
        requireWritable y
        requireWritable z
        checkOwnedMagic x pr Dex.size MAGIC_DEX PErr.invalidMagic
        checkOwnedMagic y pr Market.size MAGIC_MARKET PErr.invalidMagic
        checkOwnedMagic z pr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic) :=
  rfl

private theorem checkDmp_ro (a0 a1 a2 : AccountView) (pid : Ptr) (s t : SvmState)
    (h : (ta_priv% checkDexMarketPortfolio) a0 a1 a2 pid s = .ok () t) : t = s := by
  rw [checkDmp_def] at h
  rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, u1, hu1, h⟩
  cases requireWritable_ro a0 s u1 hu1
  rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, u2, hu2, h⟩
  cases requireWritable_ro a1 s u2 hu2
  rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, u3, hu3, h⟩
  cases requireWritable_ro a2 s u3 hu3
  rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, u4, hu4, h⟩
  cases checkOwnedMagic_ro a0 pid Dex.size MAGIC_DEX PErr.invalidMagic s u4 hu4
  rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, u5, hu5, h⟩
  cases checkOwnedMagic_ro a1 pid Market.size MAGIC_MARKET PErr.invalidMagic s u5 hu5
  exact checkOwnedMagic_ro a2 pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s t h

private theorem checkDmp_sizes (a0 a1 a2 : AccountView) (pid : Ptr) (s : SvmState)
    (hDmp : (ta_priv% checkDexMarketPortfolio) a0 a1 a2 pid s = .ok () s) :
    s.readU64 (a1 + ABI.accDataLenOffset) = Market.size ∧
    s.readU64 (a2 + ABI.accDataLenOffset) = PflOff.size := by
  rw [checkDmp_def] at hDmp
  rw [ro_check_ok_iff (requireWritable_ro a0 s), ro_check_ok_iff (requireWritable_ro a1 s),
    ro_check_ok_iff (requireWritable_ro a2 s),
    ro_check_ok_iff (checkOwnedMagic_ro a0 pid Dex.size MAGIC_DEX PErr.invalidMagic s),
    ro_check_ok_iff (checkOwnedMagic_ro a1 pid Market.size MAGIC_MARKET PErr.invalidMagic s)] at hDmp
  have hOf : ∀ a sz mag, checkOwnedMagic a pid sz mag PErr.invalidMagic s = .ok () s →
      s.readU64 (a + ABI.accDataLenOffset) = sz := by
    intro a sz mag h
    dsimp only [checkOwnedMagic, checkOwned, checkMagic, requireKeyEq, AccountView.dataLen,
      AccountView.readDataU32, Bind.bind, SolanaM.bind, loadU64, rawLoadU64, loadU32, rawLoadU32,
      SolanaM.require, SolanaM.pure, SolanaM.fail] at h
    have hPk := (pubkeyEq_ok_iff (AccountView.ownerPtr a) pid
      (decide (readPubkey s (AccountView.ownerPtr a) = readPubkey s pid)) s s).mpr ⟨rfl, rfl⟩
    rw [hPk] at h
    cases hO : decide (readPubkey s (AccountView.ownerPtr a) = readPubkey s pid)
    · rw [hO] at h
      cases h
    · rw [hO] at h
      simp only [↓reduceIte, SolanaM.pure] at h
      cases hL : (s.readU64 (a + ABI.accDataLenOffset) == sz)
      · rw [hL] at h
        cases h
      · exact eq_of_beq hL
  exact ⟨hOf a1 Market.size MAGIC_MARKET hDmp.2.2.2.2.1,
    hOf a2 PflOff.size MAGIC_PORTFOLIO hDmp.2.2.2.2.2⟩

private theorem refreshHdr_iff (a0 a1 a2 : AccountView) (ixSl : IxData) (pid : Ptr) (s : SvmState)
    (hNe01 : readPubkey s (AccountView.keyPtr a0) ≠ readPubkey s (AccountView.keyPtr a1))
    (hNe02 : readPubkey s (AccountView.keyPtr a0) ≠ readPubkey s (AccountView.keyPtr a2))
    (hNe12 : readPubkey s (AccountView.keyPtr a1) ≠ readPubkey s (AccountView.keyPtr a2))
    (slotIdx : UInt64) (t : SvmState) :
    let cur : Query.Cursor (Fin 3) := ⟨Fin.cases a0 (Fin.cases a1 (Fin.cases a2 Fin.elim0)), ixSl, pid⟩
    refreshHeaderQuery.run cur s = .ok slotIdx t ↔
      (t = s ∧
        (ta_priv% checkDexMarketPortfolio) a0 a1 a2 pid s = .ok () s ∧
        Market.require_dex (AccountView.dataPtr a1) (AccountView.keyPtr a0) PErr.dexMismatch s = .ok () s ∧
        PortfolioHeader.require_dex (AccountView.dataPtr a2) (AccountView.keyPtr a0) PErr.dexMismatch s = .ok () s ∧
        ((s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_ACTIVE ||
          s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_WINDDOWN) = true) ∧
        (findLegLoop (AccountView.dataPtr a2) (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>=
          fun idx => SolanaM.require (idx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure idx) s =
          .ok slotIdx s ∧
        Leg.require_market (legPtrAt (AccountView.dataPtr a2) slotIdx) (AccountView.keyPtr a1)
          PErr.marketMismatch s = .ok () s) := by
  intro cur
  have hc0 : cur.slot 0 = a0 := rfl
  have hc1 : cur.slot 1 = a1 := rfl
  have hc2 : cur.slot 2 = a2 := rfl
  have hDisjOk : (checkDistinct (l := 1) PErr.aliasedAccounts [(0, 1), (0, 2), (1, 2)]).run cur s = .ok () s := by
    simp only [checkDistinct, Query.bind, Query.same, Query.check, Query.pure, Pure.pure,
      Query.Key.ptr, hc0, hc1, hc2, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure]
    have h01 := (pubkeyEq_ok_iff (AccountView.keyPtr a0) (AccountView.keyPtr a1) false s s).mpr
      ⟨(decide_eq_false hNe01).symm, rfl⟩
    have h02 := (pubkeyEq_ok_iff (AccountView.keyPtr a0) (AccountView.keyPtr a2) false s s).mpr
      ⟨(decide_eq_false hNe02).symm, rfl⟩
    have h12 := (pubkeyEq_ok_iff (AccountView.keyPtr a1) (AccountView.keyPtr a2) false s s).mpr
      ⟨(decide_eq_false hNe12).symm, rfl⟩
    simp [h01, h02, h12, SolanaM.pure]
  have hStEq : (((s.readU64 (AccountView.dataPtr a1 + 0) >>> 32) &&& 0xFF) == STATUS_ACTIVE.toUInt64 ||
      ((s.readU64 (AccountView.dataPtr a1 + 0) >>> 32) &&& 0xFF) == STATUS_WINDDOWN.toUInt64) =
      (s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_ACTIVE ||
      s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_WINDDOWN) := by
    have h4 : (Market.statusOff : UInt64) = 4 := rfl
    rw [UInt64.add_zero, readU64_byte4_eq_readU8, h4, u8_toUInt64_beq, u8_toUInt64_beq]
  have hSpec0 := acctSpec_owned_ok_iff (l := 1) (0 : Fin 3) Dex.size MAGIC_DEX (by decide) cur s
  have hSpec1 := acctSpec_owned_ok_iff (l := 1) (1 : Fin 3) Market.size MAGIC_MARKET (by decide) cur s
  have hSpec2 := acctSpec_owned_ok_iff (l := 1) (2 : Fin 3) PflOff.size MAGIC_PORTFOLIO (by decide) cur s
  have hCkDmp : (ta_priv% checkDexMarketPortfolio) a0 a1 a2 pid s = .ok () s ↔
      ((requireWritable a0) s = .ok () s ∧ (requireWritable a1) s = .ok () s ∧
       (requireWritable a2) s = .ok () s ∧
       checkOwnedMagic a0 pid Dex.size MAGIC_DEX PErr.invalidMagic s = .ok () s ∧
       checkOwnedMagic a1 pid Market.size MAGIC_MARKET PErr.invalidMagic s = .ok () s ∧
       checkOwnedMagic a2 pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s = .ok () s) := by
    rw [checkDmp_def]
    rw [ro_check_ok_iff (requireWritable_ro a0 s), ro_check_ok_iff (requireWritable_ro a1 s),
      ro_check_ok_iff (requireWritable_ro a2 s),
      ro_check_ok_iff (checkOwnedMagic_ro a0 pid Dex.size MAGIC_DEX PErr.invalidMagic s),
      ro_check_ok_iff (checkOwnedMagic_ro a1 pid Market.size MAGIC_MARKET PErr.invalidMagic s)]
  have hRoCheckSpecs3 : ∀ u, (checkSpecs (l := 1) refreshPrefixSpecs).run cur s = .ok () u → u = s := by
    intro u h
    unfold refreshPrefixSpecs checkSpecs at h
    rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s1, h1, h⟩
    cases ownedSpec_ro (l := 1) 0 Dex.size MAGIC_DEX (by decide) cur s s1 h1
    rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s2, h2, h⟩
    cases ownedSpec_ro (l := 1) 1 Market.size MAGIC_MARKET (by decide) cur s s2 h2
    rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s3, h3, h⟩
    cases ownedSpec_ro (l := 1) 2 PflOff.size MAGIC_PORTFOLIO (by decide) cur s s3 h3
    exact (SvmStep.ok.inj h).2.symm
  have hCheckSpecsIff : (checkSpecs (l := 1) refreshPrefixSpecs).run cur s = .ok () s ↔
      (((ownedAccSpec Dex.size MAGIC_DEX).check (l := 1) 0).run cur s = .ok () s ∧
       ((ownedAccSpec Market.size MAGIC_MARKET).check (l := 1) 1).run cur s = .ok () s ∧
       ((ownedAccSpec PflOff.size MAGIC_PORTFOLIO).check (l := 1) 2).run cur s = .ok () s) := by
    have hds : (dexSpec : AccountSpec (Fin 3)) = ownedAccSpec Dex.size MAGIC_DEX := rfl
    have hms : (marketSpec : AccountSpec (Fin 3)) = ownedAccSpec Market.size MAGIC_MARKET := rfl
    have hps : (portfolioSpec : AccountSpec (Fin 3)) = ownedAccSpec PflOff.size MAGIC_PORTFOLIO := rfl
    simp only [refreshPrefixSpecs, checkSpecs, hds, hms, hps]
    rw [ro_qbind_ok_iff (ownedSpec_ro (l := 1) 0 Dex.size MAGIC_DEX (by decide) cur s),
      ro_qbind_ok_iff (ownedSpec_ro (l := 1) 1 Market.size MAGIC_MARKET (by decide) cur s),
      ro_qbind_ok_iff (ownedSpec_ro (l := 1) 2 PflOff.size MAGIC_PORTFOLIO (by decide) cur s)]
    simp [Pure.pure, Query.pure, SolanaM.pure]
  have hLoadBind : ∀ {α : Type} (p : Ptr) (k : UInt64 → SolanaM α),
      (rawLoadU64 p >>= k) s = k (s.readU64 p) s := fun _ _ => rfl
  have hRoSame : ∀ (x y : Query.Key (Fin 3)) (err : UInt64) (u : SvmState),
      (Query.same (l := 1) x y >>= fun eq => Query.check eq err).run cur s = .ok () u → u = s :=
    fun x y err u h => requireKeyEq_ro _ _ _ s u ((querySame_ok_iff x y err cur s u).mp h)
  unfold refreshHeaderQuery guardedRead
  rw [ro_qbind_ok_iff hRoCheckSpecs3, hCheckSpecsIff,
    ro_qbind_ok_iff (fun u h => by
      rw [hDisjOk] at h
      exact (SvmStep.ok.inj h).2.symm)]
  have hBodyStep :
      ((do
          Query.check (l := 1) ((← Query.size (ι := Fin 3) 0) == Dex.size) Err.invalidAccountData
          Query.check (l := 1) ((← Query.size (ι := Fin 3) 1) == Market.size) Err.invalidAccountData
          Query.check (l := 1) ((← Query.size (ι := Fin 3) 2) == PflOff.size) Err.invalidAccountData
          Query.check (l := 1) (← Query.same (.field 1 Market.dexOff) (.account 0)) PErr.dexMismatch
          Query.check (l := 1) (← Query.same (.field 2 PortfolioHeader.dexOff) (.account 0)) PErr.dexMismatch
          let mktW0 ← Query.word (ι := Fin 3) 1 0
          let st := (mktW0 >>> 32) &&& 0xFF
          Query.check (l := 1) (st == STATUS_ACTIVE.toUInt64 || st == STATUS_WINDDOWN.toUInt64) PErr.invalidStatus
          let mid ← Query.word (ι := Fin 3) 1 Market.marketIdOff
          let slotIdx ← refreshLegsTable.findSlotIdxOrFail (matchLegMarket refreshLegsTable mid) PErr.legNotFound
          Query.check (l := 1) (← Query.same (.field 2 (refreshLegsTable.fieldOffAt slotIdx Leg.marketOff.toNat))
            (.account 1)) PErr.marketMismatch
          return slotIdx).run cur s = .ok slotIdx t) ↔
      ((Query.check (ι := Fin 3) (l := 1) (s.readU64 (a0 + ABI.accDataLenOffset) == Dex.size)
          Err.invalidAccountData).run cur s = .ok () s ∧
       (Query.check (ι := Fin 3) (l := 1) (s.readU64 (a1 + ABI.accDataLenOffset) == Market.size)
          Err.invalidAccountData).run cur s = .ok () s ∧
       (Query.check (ι := Fin 3) (l := 1) (s.readU64 (a2 + ABI.accDataLenOffset) == PflOff.size)
          Err.invalidAccountData).run cur s = .ok () s ∧
       Market.require_dex (AccountView.dataPtr a1) (AccountView.keyPtr a0) PErr.dexMismatch s = .ok () s ∧
       PortfolioHeader.require_dex (AccountView.dataPtr a2) (AccountView.keyPtr a0) PErr.dexMismatch s = .ok () s ∧
       ((s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_ACTIVE ||
         s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_WINDDOWN) = true) ∧
       t = s ∧
       (findLegLoop (AccountView.dataPtr a2) (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>=
         fun idx => SolanaM.require (idx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure idx) s =
         .ok slotIdx s ∧
       Leg.require_market (legPtrAt (AccountView.dataPtr a2) slotIdx) (AccountView.keyPtr a1)
         PErr.marketMismatch s = .ok () s) := by
    have hSzStep : ∀ (i : Fin 3) (sz : UInt64) (k : Unit → Query (Fin 3) 1 UInt64),
        (Query.size (ι := Fin 3) (l := 1) i >>= fun v =>
          Query.check (v == sz) Err.invalidAccountData >>= k).run cur s =
          .ok slotIdx t ↔
        ((Query.check (ι := Fin 3) (l := 1) (s.readU64 (cur.slot i + ABI.accDataLenOffset) == sz)
            Err.invalidAccountData).run cur s = .ok () s ∧ (k ()).run cur s = .ok slotIdx t) := by
      intro i sz k
      exact ro_qbind_ok_iff (queryCheck_ro _ _ cur s)
    have hSameStep : ∀ (x y : Query.Key (Fin 3)) (err : UInt64) (k : Unit → Query (Fin 3) 1 UInt64),
        (Query.same (l := 1) x y >>= fun eq => Query.check eq err >>= k).run cur s = .ok slotIdx t ↔
        ((Query.bind (Query.same (l := 1) x y) fun eq => Query.check eq err).run cur s = .ok () s ∧
          (k ()).run cur s = .ok slotIdx t) := by
      intro x y err k
      have hAssoc : (Query.same (l := 1) x y >>= fun eq => Query.check eq err >>= k).run cur s =
          ((Query.same (l := 1) x y >>= fun eq => Query.check eq err) >>= k).run cur s := by
        simp only [Bind.bind, Query.bind, SolanaM.bind]
        cases (Query.same (l := 1) x y).run cur s
        · rfl
        · rfl
      rw [hAssoc]
      exact ro_qbind_ok_iff (hRoSame x y err)
    have hWordStep : ∀ (i : Fin 3) (off : UInt64) (k : UInt64 → Query (Fin 3) 1 UInt64),
        (Query.word (ι := Fin 3) (l := 1) i off >>= k).run cur s =
          (k (s.readU64 (AccountView.dataPtr (cur.slot i) + off))).run cur s := fun _ _ _ => rfl
    rw [hSzStep 0 Dex.size, hSzStep 1 Market.size, hSzStep 2 PflOff.size,
      hSameStep _ _ _, hSameStep _ _ _]
    rw [querySame_ok_iff, querySame_ok_iff]
    rw [hWordStep 1 0, ro_qbind_ok_iff (queryCheck_ro _ _ cur s), hWordStep 1 Market.marketIdOff]
    simp only [Query.Key.ptr, hc0, hc1, hc2, hStEq]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      ((refreshLegsTable.findSlotIdxOrFail (l := 1)
          (matchLegMarket refreshLegsTable (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)))
          PErr.legNotFound).run cur >>= fun idx =>
        (Query.same (l := 1) (.field 2 (refreshLegsTable.fieldOffAt idx Leg.marketOff.toNat))
          (.account 1) >>= fun eq => Query.check eq PErr.marketMismatch >>= fun _ =>
            Pure.pure idx).run cur) s = .ok slotIdx t ↔ _
    rw [bind_ok_iff, findSlotIdxOrFail_eq_findLegLoop (AccountView.dataPtr a2) _ s cur rfl]
    have hMid : (∃ a u, (findLegLoop (AccountView.dataPtr a2)
          (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>= fun idx =>
            SolanaM.require (decide (idx < MAX_LEGS)) PErr.legNotFound >>= fun _ => Pure.pure idx) s = .ok a u ∧
          (Query.same (l := 1) (.field 2 (refreshLegsTable.fieldOffAt a Leg.marketOff.toNat))
            (.account 1) >>= fun eq => Query.check eq PErr.marketMismatch >>= fun _ =>
              Pure.pure a).run cur u = .ok slotIdx t) ↔
        (t = s ∧
         (findLegLoop (AccountView.dataPtr a2)
          (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>= fun idx =>
            SolanaM.require (decide (idx < MAX_LEGS)) PErr.legNotFound >>= fun _ => Pure.pure idx) s =
          .ok slotIdx s ∧
         Leg.require_market (legPtrAt (AccountView.dataPtr a2) slotIdx) (AccountView.keyPtr a1)
          PErr.marketMismatch s = .ok () s) := by
      constructor
      · intro ⟨a, u, hF, hRest⟩
        rcases (bind_ok_iff ..).mp hF with ⟨i0, u0, hL, hR⟩
        cases findLegLoop_ro _ _ s 0 (by decide) i0 u0 hL
        rcases (bind_ok_iff ..).mp hR with ⟨⟨⟩, u1, hRq, hPr⟩
        obtain ⟨_, hu1⟩ := (require_ok_iff ..).mp hRq
        cases hu1
        obtain ⟨haEq, hu⟩ := (pure_ok_iff ..).mp hPr
        cases haEq
        cases hu
        obtain ⟨hM, hRet⟩ := (hSameStep _ _ _ _).mp hRest
        rw [querySame_ok_iff] at hM
        obtain ⟨hIdxEq, htEq⟩ := (pure_ok_iff ..).mp hRet
        cases hIdxEq
        cases htEq
        simp only [Query.Key.ptr, hc1, hc2, refreshSlotOff_eq] at hM
        exact ⟨rfl, hF, hM⟩
      · intro ⟨ht, hF, hM⟩
        cases ht
        refine ⟨slotIdx, s, hF, (hSameStep _ _ _ _).mpr ⟨?_, rfl⟩⟩
        rw [querySame_ok_iff]
        simp only [Query.Key.ptr, hc1, hc2, refreshSlotOff_eq]
        exact hM
    have hReqSt : (Query.check (ι := Fin 3) (l := 1)
        (s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_ACTIVE ||
         s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_WINDDOWN)
        PErr.invalidStatus).run cur s = .ok () s ↔
        (s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_ACTIVE ||
         s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_WINDDOWN) = true := by
      dsimp only [Query.check, SolanaM.require]
      cases (s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_ACTIVE ||
          s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_WINDDOWN)
      · simp [SolanaM.fail]
      · simp [SolanaM.pure]
    rw [hMid, hReqSt]
    rfl
  rw [hBodyStep, hCkDmp]
  simp only [hDisjOk, true_and]
  constructor
  · intro ⟨⟨h0, h1, h2⟩, hSz0, hSz1, hSz2, hD1, hD2, hSt, ht, hF, hM⟩
    have ⟨hW0, hC0⟩ := hSpec0.mp ⟨h0, hSz0⟩
    have ⟨hW1, hC1⟩ := hSpec1.mp ⟨h1, hSz1⟩
    have ⟨hW2, hC2⟩ := hSpec2.mp ⟨h2, hSz2⟩
    exact ⟨ht, ⟨hW0, hW1, hW2, hC0, hC1, hC2⟩, hD1, hD2, hSt, hF, hM⟩
  · intro ⟨ht, ⟨hW0, hW1, hW2, hC0, hC1, hC2⟩, hD1, hD2, hSt, hF, hM⟩
    have ⟨h0, hSz0⟩ := hSpec0.mpr ⟨hW0, hC0⟩
    have ⟨h1, hSz1⟩ := hSpec1.mpr ⟨hW1, hC1⟩
    have ⟨h2, hSz2⟩ := hSpec2.mpr ⟨hW2, hC2⟩
    exact ⟨⟨h0, h1, h2⟩, hSz0, hSz1, hSz2, hD1, hD2, hSt, ht, hF, hM⟩

private theorem refreshCommute_iff (a1 a2 : AccountView) (s sClock : SvmState)
    (hAgree : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → sClock.mem a = s.mem a)
    (hKey1Lo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr a1).toNat)
    (hKey1Hi : (AccountView.keyPtr a1).toNat + 32 ≤ 2 ^ 64)
    (hDat1Lo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr a1).toNat)
    (hM1Hi : (AccountView.dataPtr a1).toNat + Market.size.toNat ≤ 2 ^ 64)
    (hDat2Lo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr a2).toNat)
    (hF2Hi : (AccountView.dataPtr a2).toNat + 976 ≤ 2 ^ 64)
    (slotIdx : UInt64) :
    ((findLegLoop (AccountView.dataPtr a2)
        (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>= fun idx =>
          SolanaM.require (idx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure idx) s = .ok slotIdx s ∧
     Leg.require_market (legPtrAt (AccountView.dataPtr a2) slotIdx) (AccountView.keyPtr a1)
        PErr.marketMismatch s = .ok () s) ↔
    ((findLegLoop (AccountView.dataPtr a2)
        (sClock.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>= fun idx =>
          SolanaM.require (idx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure idx) sClock =
        .ok slotIdx sClock ∧
     Leg.require_market (legPtrAt (AccountView.dataPtr a2) slotIdx) (AccountView.keyPtr a1)
        PErr.marketMismatch sClock = .ok () sClock) := by
  have hMidEq : sClock.readU64 (AccountView.dataPtr a1 + Market.marketIdOff) =
      s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff) := by
    have hOffLt : Market.marketIdOff.toNat + 8 ≤ Market.size.toNat := by decide
    have hNoW : (AccountView.dataPtr a1).toNat + Market.marketIdOff.toNat < 2 ^ 64 := by omega
    apply readU64_eq_of_mem_ge hAgree
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNoW]
      omega
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNoW]
      omega
  have hFindEq : findLegLoop (AccountView.dataPtr a2)
      (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 sClock =
      match findLegLoop (AccountView.dataPtr a2)
        (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 s with
      | .ok v _ => .ok v sClock
      | .err c _ => .err c sClock :=
    findLegLoop_eq_of_mem_ge (fData := AccountView.dataPtr a2)
      (mid := s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff))
      hAgree hDat2Lo hF2Hi 0 (by decide)
  rw [hMidEq]
  have hFindIff :
      (findLegLoop (AccountView.dataPtr a2) (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>=
        fun idx => SolanaM.require (idx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure idx) sClock =
          .ok slotIdx sClock ↔
      (findLegLoop (AccountView.dataPtr a2) (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>=
        fun idx => SolanaM.require (idx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure idx) s =
          .ok slotIdx s := by
    simp only [Bind.bind, SolanaM.bind]
    rw [hFindEq]
    cases hF0 : findLegLoop (AccountView.dataPtr a2)
        (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 s with
    | err _ _ => simp
    | ok idx st =>
      cases findLegLoop_ro _ _ s 0 (by decide) idx st hF0
      simp only [SolanaM.require, Pure.pure]
      cases decide (idx < MAX_LEGS)
      · simp [SolanaM.fail]
      · simp [SolanaM.pure]
  have hMktIff : slotIdx.toNat < 8 →
      (Leg.require_market (legPtrAt (AccountView.dataPtr a2) slotIdx) (AccountView.keyPtr a1)
        PErr.marketMismatch s = .ok () s ↔
      Leg.require_market (legPtrAt (AccountView.dataPtr a2) slotIdx) (AccountView.keyPtr a1)
        PErr.marketMismatch sClock = .ok () sClock) := by
    intro hSlotLt
    have hMktOff : Leg.marketOff.toNat = 16 := rfl
    have h144 : PortfolioHeader.size.toNat = 144 := rfl
    have h104 : Leg.size.toNat = 104 := rfl
    have hMul : (slotIdx * Leg.size).toNat = slotIdx.toNat * 104 := by
      rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    have hHdr : (AccountView.dataPtr a2 + PortfolioHeader.size).toNat =
        (AccountView.dataPtr a2).toNat + 144 := by
      rw [UInt64.toNat_add, h144, Nat.mod_eq_of_lt (by omega)]
    have hLp : (legPtrAt (AccountView.dataPtr a2) slotIdx).toNat =
        (AccountView.dataPtr a2).toNat + 144 + slotIdx.toNat * 104 := by
      simp only [legPtrAt, slotAddr]
      rw [UInt64.toNat_add, hHdr, hMul, Nat.mod_eq_of_lt (by omega)]
    have hLpLo : ACC_MEM_LO.toNat ≤ (legPtrAt (AccountView.dataPtr a2) slotIdx + Leg.marketOff).toNat ∧
        (legPtrAt (AccountView.dataPtr a2) slotIdx + Leg.marketOff).toNat + 32 ≤ 2 ^ 64 := by
      rw [UInt64.toNat_add, hLp, hMktOff, Nat.mod_eq_of_lt (by omega)]
      omega
    dsimp only [Leg.require_market, requireKeyEq, Bind.bind, SolanaM.bind,
      SolanaM.require, SolanaM.pure, SolanaM.fail]
    have hPk1 := (pubkeyEq_ok_iff (legPtrAt (AccountView.dataPtr a2) slotIdx + Leg.marketOff)
      (AccountView.keyPtr a1)
      (decide (readPubkey s (legPtrAt (AccountView.dataPtr a2) slotIdx + Leg.marketOff) =
        readPubkey s (AccountView.keyPtr a1))) s s).mpr ⟨rfl, rfl⟩
    have hPk2 := (pubkeyEq_ok_iff (legPtrAt (AccountView.dataPtr a2) slotIdx + Leg.marketOff)
      (AccountView.keyPtr a1)
      (decide (readPubkey sClock (legPtrAt (AccountView.dataPtr a2) slotIdx + Leg.marketOff) =
        readPubkey sClock (AccountView.keyPtr a1))) sClock sClock).mpr ⟨rfl, rfl⟩
    rw [hPk1, hPk2, readPubkey_eq_of_mem_ge hAgree hLpLo.1 hLpLo.2,
      readPubkey_eq_of_mem_ge hAgree hKey1Lo hKey1Hi]
    cases decide (readPubkey s (legPtrAt (AccountView.dataPtr a2) slotIdx + Leg.marketOff) =
        readPubkey s (AccountView.keyPtr a1))
    · simp [SolanaM.fail]
    · simp [SolanaM.pure]
  have hLt8 : (findLegLoop (AccountView.dataPtr a2)
        (s.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>=
        fun idx => SolanaM.require (idx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure idx) s =
        .ok slotIdx s → slotIdx.toNat < 8 := by
    intro h
    rcases (bind_ok_iff ..).mp h with ⟨idx, _, _, hR⟩
    rcases (bind_ok_iff ..).mp hR with ⟨⟨⟩, _, hReq, hRet⟩
    obtain ⟨hLt, _⟩ := (require_ok_iff ..).mp hReq
    obtain ⟨hEq, _⟩ := (pure_ok_iff ..).mp hRet
    cases hEq
    exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLt)
  constructor
  · intro ⟨hF, hM⟩
    exact ⟨hFindIff.mpr hF, (hMktIff (hLt8 hF)).mp hM⟩
  · intro ⟨hF, hM⟩
    have hF' := hFindIff.mp hF
    exact ⟨hF', (hMktIff (hLt8 hF')).mpr hM⟩

private theorem refreshTail_iff (a0 a1 a2 : AccountView) (ixSl : IxData) (pid : Ptr)
    (slotIdx curSlot : UInt64) (sClock sPost : SvmState) :
    let cur : Query.Cursor (Fin 3) := ⟨Fin.cases a0 (Fin.cases a1 (Fin.cases a2 Fin.elim0)), ixSl, pid⟩
    ((do
      let optFlag ←
        if ixSl.len >= 2 then do
          let b ← loadU8 ixSl.ptr 1
          Pure.pure b.toUInt64
        else Pure.pure 0
      if optFlag == 2 then refreshProbeBranch slotIdx curSlot cur
      else do
        SolanaM.require (optFlag == 0) PErr.invalidParams
        let _ ← settleAndRefreshLeg (AccountView.dataPtr a0) (AccountView.dataPtr a1)
          (AccountView.dataPtr a2) slotIdx curSlot false
        freeLegIfEmpty (AccountView.dataPtr a2) slotIdx) sClock = .ok () sPost) ↔
    ((do
      let optFlag ← if ixSl.len >= 2 then loadU8 ixSl.ptr 1 else Pure.pure 0
      if optFlag == 2 then
        let lp := legPtrAt (AccountView.dataPtr a2) slotIdx
        let side ← Leg.get_side lp
        let rawB ← Leg.get_rawBasis lp
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
        let kSide ← if side == SIDE_LONG then Market.get_kLong (AccountView.dataPtr a1)
          else Market.get_kShort (AccountView.dataPtr a1)
        let entryK ← Leg.get_entryK lp
        SolanaM.require (entryK > kSide) PErr.positionHealthy
        let loss ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
        let avail1 ← checkedAdd64 (← Leg.get_posPnl lp)
          (← PortfolioHeader.get_capital (AccountView.dataPtr a2))
        let availTot ← checkedAdd64 avail1 (← Leg.get_lockedMm lp)
        SolanaM.require (loss > availTot) PErr.positionHealthy
        Leg.set_bankruptMark lp 1
        Leg.set_lastRefreshSlot lp curSlot
      else
        SolanaM.require (optFlag == 0) PErr.invalidParams
        let _ ← settleAndRefreshLeg (AccountView.dataPtr a0) (AccountView.dataPtr a1)
          (AccountView.dataPtr a2) slotIdx curSlot false
        freeLegIfEmpty (AccountView.dataPtr a2) slotIdx) sClock = .ok () sPost) := by
  let cur : Query.Cursor (Fin 3) := ⟨Fin.cases a0 (Fin.cases a1 (Fin.cases a2 Fin.elim0)), ixSl, pid⟩
  have hProbe := refreshProbeBranch_eq_legacy slotIdx curSlot cur (AccountView.dataPtr a1)
    (AccountView.dataPtr a2) rfl rfl sClock
  by_cases h2 : ixSl.len ≥ 2
  · simp only [h2, ↓reduceIte, loadU8, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
    have hEq2 : ((sClock.readU8 (ixSl.ptr + 1)).toUInt64 == 2) =
        (sClock.readU8 (ixSl.ptr + 1) == 2) := u8_toUInt64_beq _ 2
    have hEq0 : ((sClock.readU8 (ixSl.ptr + 1)).toUInt64 == 0) =
        (sClock.readU8 (ixSl.ptr + 1) == 0) := u8_toUInt64_beq _ 0
    rw [hEq2, hEq0]
    cases (sClock.readU8 (ixSl.ptr + 1) == 2)
    · rfl
    · simp only [↓reduceIte]
      exact Eq.to_iff (congrArg (· = .ok () sPost) hProbe)
  · simp only [h2, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
    have h2f : ((0 : UInt64) == 2) = false := by decide
    have h2f8 : ((0 : UInt8) == 2) = false := by decide
    have h0t : ((0 : UInt64) == 0) = true := by decide
    have h0t8 : ((0 : UInt8) == 0) = true := by decide
    simp only [h2f, h2f8, h0t, h0t8, Bool.false_eq_true, ↓reduceIte, SolanaM.require]

/-- **Op 10 (`RefreshLeg`) Exact Equivalence** on valid serialized Agave inputs (`1 ≤ ix.size`). -/
theorem handleRefreshLegDsl_iff_old {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {s sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (hIx : 1 ≤ ix.size)
    (hMem : s.mem = (serializeTx c ms sg ix p).mem) (hSp : s.stackSp = STACK_MEM_HI) :
    Impl.handleRefreshLegDsl ACC_MEM_LO s = .ok () sPost ↔
      handleRefreshLeg ACC_MEM_LO s = .ok () sPost := by
  rw [handleRefreshLegDsl_eq_spec]
  unfold refreshLegSpec handleRefreshLeg
  rw [withPrefixFlat_eq_parsePrefixStrict]
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind]
  change (parsePrefixStrict 3 ACC_MEM_LO PErr.aliasedAccounts >>= _) s = .ok () sPost ↔
    (Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts >>= _) s = .ok () sPost
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c ms sg ix p hB)
  rw [bind_ok_iff, bind_ok_iff]
  simp only [parsePrefixStrict3_iff_valid hv, parseStrict3_iff_valid hv]
  have hBody : ∀ (h3 : 3 ≤ (txAccSpecs c ms sg).length)
      (hNd0 : ((txAccSpecs c ms sg)[0]'(by omega)).isDup = false)
      (hNd1 : ((txAccSpecs c ms sg)[1]'(by omega)).isDup = false)
      (hNd2 : ((txAccSpecs c ms sg)[2]'(by omega)).isDup = false),
      let a0 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
      let a1 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
      let a2 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2
      let ixSl : IxData := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, UInt64.ofNat ix.size⟩
      let pid := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size
      let cur : Query.Cursor (Fin 3) := ⟨Fin.cases a0 (Fin.cases a1 (Fin.cases a2 Fin.elim0)), ixSl, pid⟩
      ((do
        SolanaM.require (cur.ix.len >= 1) Err.invalidInstructionData
        let slotIdx ← refreshHeaderQuery.run cur
        let curSlot ← Kernels.getClockSlot
        let optFlag ←
          if cur.ix.len >= 2 then do
            let b ← loadU8 cur.ix.ptr 1
            Pure.pure b.toUInt64
          else Pure.pure 0
        if optFlag == 2 then refreshProbeBranch slotIdx curSlot cur
        else do
          SolanaM.require (optFlag == 0) PErr.invalidParams
          let _ ← settleAndRefreshLeg (AccountView.dataPtr (cur.slot 0))
            (AccountView.dataPtr (cur.slot 1)) (AccountView.dataPtr (cur.slot 2)) slotIdx curSlot false
          freeLegIfEmpty (AccountView.dataPtr (cur.slot 2)) slotIdx) s = .ok () sPost) ↔
      ((do
        (ta_priv% checkDexMarketPortfolio) a0 a1 a2 pid
        Market.require_dex (AccountView.dataPtr a1) (AccountView.keyPtr a0) PErr.dexMismatch
        PortfolioHeader.require_dex (AccountView.dataPtr a2) (AccountView.keyPtr a0) PErr.dexMismatch
        let st ← Market.get_status (AccountView.dataPtr a1)
        SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
        let curSlot ← Kernels.getClockSlot
        let mid ← Market.get_marketId (AccountView.dataPtr a1)
        let slotIdx ← findLegLoop (AccountView.dataPtr a2) mid 0
        SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
        let lp := legPtrAt (AccountView.dataPtr a2) slotIdx
        Leg.require_market lp (AccountView.keyPtr a1) PErr.marketMismatch
        let optFlag ← if ixSl.len >= 2 then loadU8 ixSl.ptr 1 else Pure.pure 0
        if optFlag == 2 then
          let side ← Leg.get_side lp
          let rawB ← Leg.get_rawBasis lp
          SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
          let kSide ← if side == SIDE_LONG then Market.get_kLong (AccountView.dataPtr a1)
            else Market.get_kShort (AccountView.dataPtr a1)
          let entryK ← Leg.get_entryK lp
          SolanaM.require (entryK > kSide) PErr.positionHealthy
          let loss ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
          let avail1 ← checkedAdd64 (← Leg.get_posPnl lp)
            (← PortfolioHeader.get_capital (AccountView.dataPtr a2))
          let availTot ← checkedAdd64 avail1 (← Leg.get_lockedMm lp)
          SolanaM.require (loss > availTot) PErr.positionHealthy
          Leg.set_bankruptMark lp 1
          Leg.set_lastRefreshSlot lp curSlot
        else
          SolanaM.require (optFlag == 0) PErr.invalidParams
          let _ ← settleAndRefreshLeg (AccountView.dataPtr a0) (AccountView.dataPtr a1)
            (AccountView.dataPtr a2) slotIdx curSlot false
          freeLegIfEmpty (AccountView.dataPtr a2) slotIdx) s = .ok () sPost) := by
    intro h3 hNd0 hNd1 hNd2
    have h3M : 3 ≤ ms.length := by rwa [txAccSpecs_length] at h3
    let a0 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
    let a1 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
    let a2 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2
    let ixSl : IxData := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, UInt64.ofNat ix.size⟩
    let pid := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size
    have hRk : ∀ k (hk : k < ms.length),
        ((txAccSpecs c ms sg)[k]'(txAccSpecs_length c ms sg ▸ hk)).isDup = false →
        readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)) = (ms[k]'hk).key := by
      intro k hk hnd
      have h0 := (serializeTx_slot_info c ms sg ix p hB hk hnd).2.2.2.1
      rw [← h0, ← memReadPubkey_eq_readPubkey, ← memReadPubkey_eq_readPubkey, hMem]
    have hNe : ∀ i j (hi : i < ms.length) (hj : j < ms.length), i ≠ j →
        ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = false →
        ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false →
        readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)) ≠
          readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) := by
      intro i j hi hj hij hni hnj
      rw [hRk i hi hni, hRk j hj hnj]
      exact (commitTx_committed_slot_disjoint c ms sg ix p hB hj hi hij hnj hni).1
    have hNe01 := hNe 0 1 (by omega) (by omega) (by decide) hNd0 hNd1
    have hNe02 := hNe 0 2 (by omega) (by omega) (by decide) hNd0 hNd2
    have hNe12 := hNe 1 2 (by omega) (by omega) (by decide) hNd1 hNd2
    have hIxGe1 : decide (ixSl.len ≥ 1) = true := by
      dsimp only [ixSl]
      rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by
          have := hB.2.2
          omega)]
      exact hIx
    obtain ⟨sClock, hClock, hAgree⟩ := getClockSlot_exec_of_stackHi hSp
    obtain ⟨hKey1Lo, hKey1Hi, hDat1Lo, hDat1Hi⟩ := slot_addr_bounds hB hMem 1 (by omega) hNd1
    obtain ⟨_, _, hDat2Lo, hDat2Hi⟩ := slot_addr_bounds hB hMem 2 (by omega) hNd2
    constructor
    · intro hL
      rcases (bind_ok_iff ..).mp hL with ⟨⟨⟩, s0, hReq0, hL⟩
      obtain ⟨_, hs0⟩ := (require_ok_iff ..).mp hReq0
      cases hs0
      rcases (bind_ok_iff ..).mp hL with ⟨slotIdx, tQ, hQ, hRest⟩
      obtain ⟨htQ, hDmp, hD1, hD2, hSt, hF, hM⟩ :=
        (refreshHdr_iff a0 a1 a2 ixSl pid s hNe01 hNe02 hNe12 slotIdx tQ).mp hQ
      cases htQ
      obtain ⟨hSz1, hSz2⟩ := checkDmp_sizes a0 a1 a2 pid s hDmp
      have hM1Hi : (AccountView.dataPtr a1).toNat + Market.size.toNat ≤ 2 ^ 64 := by
        rw [← hSz1]
        exact hDat1Hi
      have hF2Hi : (AccountView.dataPtr a2).toNat + 976 ≤ 2 ^ 64 := by
        have hPsz : PflOff.size.toNat = 976 := rfl
        rw [← hPsz, ← hSz2]
        exact hDat2Hi
      obtain ⟨hFc, hMc⟩ :=
        (refreshCommute_iff a1 a2 s sClock hAgree hKey1Lo hKey1Hi hDat1Lo hM1Hi hDat2Lo hF2Hi slotIdx).mp ⟨hF, hM⟩
      rcases (bind_ok_iff ..).mp hRest with ⟨curSlot, sC, hClk, hRest⟩
      rw [hClock] at hClk
      obtain ⟨hCs, hsC⟩ := SvmStep.ok.inj hClk
      cases hCs
      cases hsC
      rcases (bind_ok_iff ..).mp hFc with ⟨idx, t1, hFind1, hReq1⟩
      cases findLegLoop_ro _ _ sClock 0 (by decide) idx t1 hFind1
      rcases (bind_ok_iff ..).mp hReq1 with ⟨⟨⟩, t2, hReq2, hPure2⟩
      obtain ⟨hLt2, ht2⟩ := (require_ok_iff ..).mp hReq2
      cases ht2
      obtain ⟨hIdxEq, _⟩ := (pure_ok_iff ..).mp hPure2
      cases hIdxEq
      have hStOk : SolanaM.require (s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_ACTIVE ||
          s.readU8 (AccountView.dataPtr a1 + Market.statusOff) == STATUS_WINDDOWN) PErr.invalidStatus s = .ok () s := by
        simp [SolanaM.require, hSt, SolanaM.pure]
      have hLtOk : SolanaM.require (decide (slotIdx < MAX_LEGS)) PErr.legNotFound sClock = .ok () sClock := by
        simp [SolanaM.require, hLt2, SolanaM.pure]
      refine (bind_ok_iff ..).mpr ⟨(), s, hDmp,
        (bind_ok_iff ..).mpr ⟨(), s, hD1,
          (bind_ok_iff ..).mpr ⟨(), s, hD2,
            (bind_ok_iff ..).mpr ⟨_, s, rfl,
              (bind_ok_iff ..).mpr ⟨(), s, hStOk,
                (bind_ok_iff ..).mpr ⟨s.slot, sClock, hClock,
                  (bind_ok_iff ..).mpr ⟨_, sClock, rfl,
                    (bind_ok_iff ..).mpr ⟨slotIdx, sClock, hFind1,
                      (bind_ok_iff ..).mpr ⟨(), sClock, hLtOk,
                        (bind_ok_iff ..).mpr ⟨(), sClock, hMc,
                          (refreshTail_iff a0 a1 a2 ixSl pid slotIdx s.slot sClock sPost).mp hRest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · intro hR
      rcases (bind_ok_iff ..).mp hR with ⟨⟨⟩, s1, hDmp, hR⟩
      cases checkDmp_ro a0 a1 a2 pid s s1 hDmp
      rcases (bind_ok_iff ..).mp hR with ⟨⟨⟩, s2, hD1, hR⟩
      cases requireKeyEq_ro _ _ _ s s2 hD1
      rcases (bind_ok_iff ..).mp hR with ⟨⟨⟩, s3, hD2, hR⟩
      cases requireKeyEq_ro _ _ _ s s3 hD2
      rcases (bind_ok_iff ..).mp hR with ⟨st, u1, hStRd, hR⟩
      obtain ⟨hst, hu1⟩ := SvmStep.ok.inj hStRd
      cases hst
      cases hu1
      rcases (bind_ok_iff ..).mp hR with ⟨⟨⟩, s4, hStReq, hR⟩
      obtain ⟨hSt, hs4⟩ := (require_ok_iff ..).mp hStReq
      cases hs4
      rcases (bind_ok_iff ..).mp hR with ⟨curSlot, sC, hClk, hR⟩
      rw [hClock] at hClk
      obtain ⟨hCs, hsC⟩ := SvmStep.ok.inj hClk
      cases hCs
      cases hsC
      rcases (bind_ok_iff ..).mp hR with ⟨mid, u2, hMidRd, hR⟩
      obtain ⟨hmid, hu2⟩ := SvmStep.ok.inj hMidRd
      cases hmid
      cases hu2
      rcases (bind_ok_iff ..).mp hR with ⟨slotIdx, s5, hFind, hR⟩
      cases findLegLoop_ro _ _ sClock 0 (by decide) slotIdx s5 hFind
      rcases (bind_ok_iff ..).mp hR with ⟨⟨⟩, s6, hLtReq, hR⟩
      obtain ⟨hLt, hs6⟩ := (require_ok_iff ..).mp hLtReq
      cases hs6
      rcases (bind_ok_iff ..).mp hR with ⟨⟨⟩, s7, hMc, hR⟩
      cases requireKeyEq_ro _ _ _ sClock s7 hMc
      obtain ⟨hSz1, hSz2⟩ := checkDmp_sizes a0 a1 a2 pid s hDmp
      have hM1Hi : (AccountView.dataPtr a1).toNat + Market.size.toNat ≤ 2 ^ 64 := by
        rw [← hSz1]
        exact hDat1Hi
      have hF2Hi : (AccountView.dataPtr a2).toNat + 976 ≤ 2 ^ 64 := by
        have hPsz : PflOff.size.toNat = 976 := rfl
        rw [← hPsz, ← hSz2]
        exact hDat2Hi
      have hFc : (findLegLoop (AccountView.dataPtr a2)
          (sClock.readU64 (AccountView.dataPtr a1 + Market.marketIdOff)) 0 >>= fun idx =>
            SolanaM.require (idx < MAX_LEGS) PErr.legNotFound >>= fun _ => pure idx) sClock =
          .ok slotIdx sClock := by
        dsimp only [a1, a2]
        simp only [Bind.bind, SolanaM.bind, hFind, SolanaM.require, hLt, ↓reduceIte,
          Pure.pure, SolanaM.pure]
      obtain ⟨hF, hM⟩ :=
        (refreshCommute_iff a1 a2 s sClock hAgree hKey1Lo hKey1Hi hDat1Lo hM1Hi hDat2Lo hF2Hi slotIdx).mpr ⟨hFc, hMc⟩
      have hQ := (refreshHdr_iff a0 a1 a2 ixSl pid s hNe01 hNe02 hNe12 slotIdx s).mpr
        ⟨rfl, hDmp, hD1, hD2, hSt, hF, hM⟩
      have hIxOk : SolanaM.require (decide (ixSl.len ≥ 1)) Err.invalidInstructionData s = .ok () s := by
        simp [SolanaM.require, hIxGe1, SolanaM.pure]
      refine (bind_ok_iff ..).mpr ⟨(), s, hIxOk,
        (bind_ok_iff ..).mpr ⟨slotIdx, s, hQ,
          (bind_ok_iff ..).mpr ⟨s.slot, sClock, hClock,
            (refreshTail_iff a0 a1 a2 ixSl pid slotIdx s.slot sClock sPost).mpr hR⟩⟩⟩
  constructor
  · intro ⟨cur, t, ⟨ht, h3, h0, h1, h2, hCur⟩, hCont⟩
    cases ht
    cases hCur
    exact ⟨_, s, ⟨rfl, h3, h0, h1, h2, rfl⟩, (hBody h3 h0 h1 h2).mp hCont⟩
  · intro ⟨r, t, ⟨ht, h3, h0, h1, h2, hR⟩, hCont⟩
    cases ht
    cases hR
    exact ⟨_, s, ⟨rfl, h3, h0, h1, h2, rfl⟩, (hBody h3 h0 h1 h2).mpr hCont⟩

/-- Forward-only corollary for Op 10 (`RefreshLeg`) requiring NO `1 ≤ ix.size` hypothesis. -/
theorem handleRefreshLegDsl_ok_imp_old {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {s sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hMem : s.mem = (serializeTx c ms sg ix p).mem) (hSp : s.stackSp = STACK_MEM_HI)
    (h : Impl.handleRefreshLegDsl ACC_MEM_LO s = .ok () sPost) :
    handleRefreshLeg ACC_MEM_LO s = .ok () sPost := by
  have hIx : 1 ≤ ix.size := by
    rw [handleRefreshLegDsl_eq_spec] at h
    unfold refreshLegSpec at h
    rw [withPrefixFlat_eq_parsePrefixStrict] at h
    rcases (bind_ok_iff ..).mp h with ⟨cur, t, hP, hCont⟩
    have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c ms sg ix p hB)
    obtain ⟨rfl, _, _, _, _, rfl⟩ := (parsePrefixStrict3_iff_valid hv cur t).mp hP
    rcases (bind_ok_iff ..).mp hCont with ⟨⟨⟩, _, hReq, _⟩
    obtain ⟨hGe, _⟩ := (require_ok_iff ..).mp hReq
    have hNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := hB.2.2
      omega)] at hNat
    exact hNat
  exact (handleRefreshLegDsl_iff_old hB hIx hMem hSp).mp h

end Percolator.Verify.TypedRefreshDslBridge
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRefreshDslBridge."
