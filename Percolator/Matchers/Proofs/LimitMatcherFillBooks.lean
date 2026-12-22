import Percolator.Matchers.Proofs.LimitMatcherSvm

/-!
# Percolator.Matchers.Proofs.LimitMatcherFillBooks

Maker-side orderbook invariants (`limitPrice`, `remainingQty` books, `#97` stop-limit latch)
and decoded `Sysvar1nstructions` caller-authentication proofs for `Percolator.LimitMatcher`
Op 2 (`handleFillOrders`), lifting into Promise L3 (`LimitFillCallerAuthReturnAndFrame`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 1. Full Decoded `Sysvar1nstructions` Caller-Auth Spec (`checkCaller_full_spec`) -/

theorem checkCaller_full_spec {ctx sysvarAcc lpPfl pProg dex : Ptr} {s post : SvmState}
    (hRun : checkCallerIsPercolatorTradeWithMatcher ctx sysvarAcc lpPfl pProg dex s = .ok () post) :
    let sysLen := s.readU64 (sysvarAcc + ABI.accDataLenOffset)
    let sysData := dataPtr sysvarAcc
    let numIxs := (s.readU16 sysData).toNat
    let curIdx := (s.readU16 (sysData + (sysLen - 2))).toNat
    let ixStart := (s.readU16 (sysData + (2 + UInt64.ofNat curIdx * 2))).toNat
    let p := sysData + UInt64.ofNat ixStart
    let numAccs := (s.readU16 p).toNat
    let accBytes := numAccs * 33
    post = s ∧
    readPubkey s (keyPtr sysvarAcc) = sysvarIxPubkey ∧
    6 ≤ sysLen.toNat ∧
    curIdx < numIxs ∧ 2 + curIdx * 2 + 2 ≤ sysLen.toNat ∧
    ixStart + 2 ≤ sysLen.toNat ∧
    8 ≤ numAccs ∧ numAccs ≤ 64 ∧
    ixStart + 37 + accBytes ≤ sysLen.toNat ∧
    readPubkey s (p + 3) = readPubkey s dex ∧
    readPubkey s (p + 102) = readPubkey s (keyPtr lpPfl) ∧
    readPubkey s (p + 168) = readPubkey s (keyPtr ctx) ∧
    readPubkey s (p + 2 + UInt64.ofNat accBytes) = readPubkey s pProg ∧
    20 ≤ (s.readU16 (p + (34 + UInt64.ofNat accBytes))).toNat ∧
    s.readU8 (p + (36 + UInt64.ofNat accBytes)) = IxOp.tradeWithMatcher := by
  have ⟨hPost, hSysKey⟩ := checkCaller_spec hRun
  dsimp only
  refine ⟨hPost, hSysKey, ?_⟩
  unfold checkCallerIsPercolatorTradeWithMatcher at hRun
  svm_symexec hRun
  have hLen6 : 6 ≤ (s.readU64 (sysvarAcc + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp hreq_1
  have hNumLt : (s.readU16 (dataPtr sysvarAcc + 0)).toUInt64.toNat =
      (s.readU16 (dataPtr sysvarAcc)).toNat := by
    simp [UInt64.add_zero, UInt16.toNat_toUInt64]
  have hCurToNat :
      (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toUInt64.toNat =
      (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat :=
    UInt16.toNat_toUInt64 _
  have hCurU64 :
      (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toUInt64 =
      UInt64.ofNat (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat := by
    apply UInt64.toNat_inj.mp
    rw [hCurToNat, u64_ofNat_small_toNat (by
      have := (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat_lt
      omega)]
  have hCurLt : (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat <
      (s.readU16 (dataPtr sysvarAcc)).toNat := by
    have h := UInt64.lt_iff_toNat_lt.mp hreq_2.1
    rw [hCurToNat, hNumLt] at h
    exact h
  have hCurBnd :
      2 + (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat * 2 + 2 ≤
      (s.readU64 (sysvarAcc + ABI.accDataLenOffset)).toNat := by
    have h := UInt64.le_iff_toNat_le.mp hreq_2.2
    have hcLt := (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat_lt
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hM : ((s.readU16 (dataPtr sysvarAcc +
        (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toUInt64 * 2).toNat =
        (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat * 2 :=
      MathAuto.toNat_mul_eq (by
        rw [hCurToNat, h2]
        omega)
    have hA1 : (2 + (s.readU16 (dataPtr sysvarAcc +
        (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toUInt64 * 2).toNat =
        2 + (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat * 2 := by
      rw [u64_add_toNat_noWrap (by
        rw [h2, hM]
        omega), h2, hM]
    have hA2 : (2 + (s.readU16 (dataPtr sysvarAcc +
        (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toUInt64 * 2 + 2).toNat =
        2 + (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat * 2 + 2 := by
      rw [u64_add_toNat_noWrap (by
        rw [hA1, h2]
        omega), hA1, h2]
    rw [hA2] at h
    exact h
  rw [hCurU64] at hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11
  let curIdx := (s.readU16 (dataPtr sysvarAcc + (s.readU64 (sysvarAcc + ABI.accDataLenOffset) - 2))).toNat
  let ixStartU := (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toUInt64
  have hIxToNat : ixStartU.toNat = (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat :=
    UInt16.toNat_toUInt64 _
  have hIxU64 : ixStartU = UInt64.ofNat (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat := by
    apply UInt64.toNat_inj.mp
    rw [hIxToNat, u64_ofNat_small_toNat (by
      have := (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat_lt
      omega)]
  have hIx2 : (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat + 2 ≤
      (s.readU64 (sysvarAcc + ABI.accDataLenOffset)).toNat := by
    have h := UInt64.le_iff_toNat_le.mp hreq_3
    have hiLt := (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat_lt
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hA : (ixStartU + 2).toNat = ixStartU.toNat + 2 :=
      u64_add_toNat_noWrap (by
        rw [hIxToNat, h2]
        omega)
    change (ixStartU + 2).toNat ≤ _ at h
    rw [hA, hIxToNat] at h
    exact h
  dsimp only [ixStartU] at hIxU64
  rw [hIxU64] at hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11
  let p := dataPtr sysvarAcc + UInt64.ofNat (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat
  have hNumAccsToNat : (s.readU16 (p + 0)).toUInt64.toNat = (s.readU16 p).toNat := by
    simp [UInt64.add_zero, UInt16.toNat_toUInt64]
  have hNA8 : 8 ≤ (s.readU16 p).toNat := by
    have h := UInt64.le_iff_toNat_le.mp hreq_4.1
    rw [hNumAccsToNat] at h
    exact h
  have hNA64 : (s.readU16 p).toNat ≤ 64 := by
    have h := UInt64.le_iff_toNat_le.mp hreq_4.2
    rw [hNumAccsToNat] at h
    exact h
  have hAccBytesU64 : (s.readU16 (p + 0)).toUInt64 * 33 = UInt64.ofNat ((s.readU16 p).toNat * 33) := by
    apply UInt64.toNat_inj.mp
    have h33 : (33 : UInt64).toNat = 33 := rfl
    rw [MathAuto.toNat_mul_eq (by
      rw [hNumAccsToNat, h33]
      omega), hNumAccsToNat, h33, u64_ofNat_small_toNat (by omega)]
  have hAccFit : (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat + 37 +
      (s.readU16 p).toNat * 33 ≤ (s.readU64 (sysvarAcc + ABI.accDataLenOffset)).toNat := by
    have h := UInt64.le_iff_toNat_le.mp hreq_5
    rw [hAccBytesU64] at h
    have hiLt := (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat_lt
    have h37 : (37 : UInt64).toNat = 37 := rfl
    have hA1 : (UInt64.ofNat (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat + 37).toNat =
        (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat + 37 := by
      rw [u64_add_toNat_noWrap (by
        rw [u64_ofNat_small_toNat (by omega), h37]
        omega), u64_ofNat_small_toNat (by omega), h37]
    have hA2 : (UInt64.ofNat (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat + 37 +
        UInt64.ofNat ((s.readU16 p).toNat * 33)).toNat =
        (s.readU16 (dataPtr sysvarAcc + (2 + UInt64.ofNat curIdx * 2))).toNat + 37 + (s.readU16 p).toNat * 33 := by
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [hA1]
        omega), hA1]
    rw [hA2] at h
    exact h
  rw [hAccBytesU64] at hreq_9 hreq_10 hreq_11
  have hTopLen : 20 ≤ (s.readU16 (p + (34 + UInt64.ofNat ((s.readU16 p).toNat * 33)))).toNat := by
    have h := UInt64.le_iff_toNat_le.mp hreq_10
    rw [UInt16.toNat_toUInt64] at h
    exact h
  exact ⟨hLen6, hCurLt, hCurBnd, hIx2, hNA8, hNA64, hAccFit,
    hreq_6, hreq_7, hreq_8, hreq_9, hTopLen, hreq_11⟩

/-! ### 2. Orderbook Slot Invariants & Remaining-Quantity Accounting -/

/-- Memory agreement on all addresses `≥ STACK_MEM_HI`. -/
def MemGeEq (s0 s1 : SvmState) : Prop :=
  ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s0.mem x

theorem MemGeEq.refl (s : SvmState) : MemGeEq s s := fun _ _ => rfl

theorem MemGeEq.trans {s0 s1 s2 : SvmState} (h1 : MemGeEq s0 s1) (h2 : MemGeEq s1 s2) :
    MemGeEq s0 s2 := fun x hx => (h2 x hx).trans (h1 x hx)

theorem MemGeEq.readU8 {s0 s1 : SvmState} (h : MemGeEq s0 s1) {p : Ptr}
    (hp : STACK_MEM_HI.toNat ≤ p.toNat) : s1.readU8 p = s0.readU8 p :=
  h p hp

theorem MemGeEq.readU64 {s0 s1 : SvmState} (h : MemGeEq s0 s1) {p : Ptr}
    (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    s1.readU64 p = s0.readU64 p := by
  apply readU64_eq_of_mem_eq
  intro k hk
  have hX := u64_add_ofNat_toNat_noWrap (a := p) (k := k) (by omega)
  exact h _ (by omega)

/-- Per-slot & book-wide orderbook invariants across `FillOrders` legs at `SvmState` level. -/
def SlotInvariants (d : Ptr) (s0 s1 : SvmState) : Prop :=
  ∀ i : Nat, i < 8 →
    let p := orderPtrAt d (UInt64.ofNat i)
    s1.readU8 (p + OrdOff.orderType) = s0.readU8 (p + OrdOff.orderType) ∧
    s1.readU8 (p + OrdOff.makerIsBuy) = s0.readU8 (p + OrdOff.makerIsBuy) ∧
    s1.readU64 (p + OrdOff.marketId) = s0.readU64 (p + OrdOff.marketId) ∧
    s1.readU64 (p + OrdOff.limitPrice) = s0.readU64 (p + OrdOff.limitPrice) ∧
    s1.readU64 (p + OrdOff.triggerPrice) = s0.readU64 (p + OrdOff.triggerPrice) ∧
    s1.readU64 (p + OrdOff.expirySlot) = s0.readU64 (p + OrdOff.expirySlot) ∧
    s1.readU64 (p + OrdOff.paramA) = s0.readU64 (p + OrdOff.paramA) ∧
    (s1.readU8 (p + OrdOff.ocoLink) = s0.readU8 (p + OrdOff.ocoLink) ∨
      s1.readU8 (p + OrdOff.ocoLink) = OCO_NONE) ∧
    s1.readU64 (p + OrdOff.remainingQty) ≤ s0.readU64 (p + OrdOff.remainingQty) ∧
    (s0.readU8 (p + OrdOff.active) = 0 → s1.readU8 (p + OrdOff.active) = 0) ∧
    (0 < s0.readU64 (p + OrdOff.remainingQty) →
      s1.readU64 (p + OrdOff.remainingQty) = 0 → s1.readU8 (p + OrdOff.active) = 0) ∧
    ((s0.readU8 (p + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0 →
      (s1.readU8 (p + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0) ∧
    (s1.readU8 (p + OrdOff.flags) &&& 0x1F) = (s0.readU8 (p + OrdOff.flags) &&& 0x1F)

private theorem u8_or_triggered_and_1f (b : UInt8) :
    ((b ||| OrdFlag.triggered) &&& 0x1F) = (b &&& 0x1F) := by
  apply UInt8.toBitVec_inj.mp
  change ((b.toBitVec ||| (0x20 : BitVec 8)) &&& (0x1F : BitVec 8)) = (b.toBitVec &&& (0x1F : BitVec 8))
  rw [BitVec.and_or_distrib_right]
  have hZ : ((0x20 : BitVec 8) &&& (0x1F : BitVec 8)) = 0 := by decide
  rw [hZ]
  simp

theorem SlotInvariants.refl (d : Ptr) (s : SvmState) : SlotInvariants d s s := by
  intro i _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, UInt64.le_refl _, id, ?_, id, rfl⟩
  intro hPos hZ
  rw [hZ] at hPos
  exact absurd hPos (by decide)

theorem SlotInvariants.trans {d : Ptr} {s0 s1 s2 : SvmState}
    (h1 : SlotInvariants d s0 s1) (h2 : SlotInvariants d s1 s2) :
    SlotInvariants d s0 s2 := by
  intro i hi
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, aOco, a8, a9, a10, a11, a12⟩ := h1 i hi
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, bOco, b8, b9, b10, b11, b12⟩ := h2 i hi
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, ?_, UInt64.le_trans b8 a8, fun h => b9 (a9 h), ?_, fun h => b11 (a11 h),
    b12.trans a12⟩
  · rcases bOco with hE | hN
    · rcases aOco with hE0 | hN0
      · exact Or.inl (hE.trans hE0)
      · exact Or.inr (hE.trans hN0)
    · exact Or.inr hN
  · intro hPos hZ2
    by_cases hZ1 : s1.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) = 0
    · exact b9 (a10 hPos hZ1)
    · have hPos1 : 0 < s1.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) :=
        UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun e => hZ1 (UInt64.toNat_inj.mp e)))
      exact b10 hPos1 hZ2

theorem SlotInvariants.of_orders_eq {d : Ptr} {s0 s1 : SvmState}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hEq : ∀ x : Ptr, d.toNat + 256 ≤ x.toNat → x.toNat < d.toNat + 896 → s1.mem x = s0.mem x) :
    SlotInvariants d s0 s1 := by
  have hSlotEq : ∀ (i : Nat), i < 8 → ∀ (off : UInt64), off.toNat + 8 ≤ 80 →
      s1.readU8 (orderPtrAt d (UInt64.ofNat i) + off) = s0.readU8 (orderPtrAt d (UInt64.ofNat i) + off) ∧
      s1.readU64 (orderPtrAt d (UInt64.ofNat i) + off) = s0.readU64 (orderPtrAt d (UInt64.ofNat i) + off) := by
    intro i hi off hoff
    have hP := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hP
    have hPO : (orderPtrAt d (UInt64.ofNat i) + off).toNat = d.toNat + 256 + i * 80 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hP]
    refine ⟨hEq _ (by omega) (by omega), ?_⟩
    apply readU64_eq_of_mem_eq
    intro k hk
    have hX := u64_add_ofNat_toNat_noWrap (a := orderPtrAt d (UInt64.ofNat i) + off) (k := k) (by omega)
    exact hEq _ (by omega) (by omega)
  intro i hi
  have hA := (hSlotEq i hi OrdOff.active (by decide)).1
  have hO := (hSlotEq i hi OrdOff.orderType (by decide)).1
  have hM := (hSlotEq i hi OrdOff.makerIsBuy (by decide)).1
  have hF := (hSlotEq i hi OrdOff.flags (by decide)).1
  have hOc := (hSlotEq i hi OrdOff.ocoLink (by decide)).1
  have hId := (hSlotEq i hi OrdOff.marketId (by decide)).2
  have hLp := (hSlotEq i hi OrdOff.limitPrice (by decide)).2
  have hTp := (hSlotEq i hi OrdOff.triggerPrice (by decide)).2
  have hRm := (hSlotEq i hi OrdOff.remainingQty (by decide)).2
  have hEx := (hSlotEq i hi OrdOff.expirySlot (by decide)).2
  have hPa := (hSlotEq i hi OrdOff.paramA (by decide)).2
  refine ⟨hO, hM, hId, hLp, hTp, hEx, hPa, Or.inl hOc, hRm ▸ UInt64.le_refl _, fun h => hA.trans h, ?_,
    fun h => hF.symm ▸ h, by rw [hF]⟩
  intro hPos hZ
  rw [hRm] at hZ
  rw [hZ] at hPos
  exact absurd hPos (by decide)

def totalRemDrop (d : Ptr) (s0 s1 : SvmState) : Nat :=
  (List.range 8).foldl
    (fun acc i =>
      let p := orderPtrAt d (UInt64.ofNat i)
      acc + ((s0.readU64 (p + OrdOff.remainingQty)).toNat -
             (s1.readU64 (p + OrdOff.remainingQty)).toNat)) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f hd), ih (f hd)]
    omega

theorem foldl_range_add_le {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) :
    (List.range n).foldl (fun acc i => acc + f i) 0 ≤
      (List.range n).foldl (fun acc i => acc + g i) 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem foldl_range_add_eq {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) :
    (List.range n).foldl (fun acc i => acc + f i) 0 =
      (List.range n).foldl (fun acc i => acc + g i) 0 :=
  Nat.le_antisymm (foldl_range_add_le fun i hi => Nat.le_of_eq (h i hi))
    (foldl_range_add_le fun i hi => Nat.le_of_eq (h i hi).symm)

theorem totalRemDrop_trans {d : Ptr} {s0 s1 s2 : SvmState}
    (h1 : SlotInvariants d s0 s1) (h2 : SlotInvariants d s1 s2) :
    totalRemDrop d s0 s2 = totalRemDrop d s0 s1 + totalRemDrop d s1 s2 := by
  unfold totalRemDrop
  suffices ∀ m, m ≤ 8 →
      (List.range m).foldl (fun acc i =>
        acc + ((s0.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)).toNat -
               (s2.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)).toNat)) 0 =
      (List.range m).foldl (fun acc i =>
        acc + ((s0.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)).toNat -
               (s1.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)).toNat)) 0 +
      (List.range m).foldl (fun acc i =>
        acc + ((s1.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)).toNat -
               (s2.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)).toNat)) 0 from
    this 8 (Nat.le_refl 8)
  intro m hm
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hIH := ih (by omega)
    have hLe1 := UInt64.le_iff_toNat_le.mp (h1 k (by omega)).2.2.2.2.2.2.2.2.1
    have hLe2 := UInt64.le_iff_toNat_le.mp (h2 k (by omega)).2.2.2.2.2.2.2.2.1
    omega

theorem foldl_range_ge_elem {n k : Nat} (hk : k < n) (f : Nat → Nat) :
    f k ≤ (List.range n).foldl (fun acc i => acc + f i) 0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hEq : k = m
    · subst hEq
      omega
    · have := ih (by omega)
      omega

/-! ### 3. Pure Helper Bounds (`computeTriggerExecPrice`) & Commit-Tail Books -/

theorem computeTriggerExecPrice_spec
    {makerIsBuy : Bool} {markP maxDelta limitP slipBps execP : UInt64} {s t : SvmState}
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : computeTriggerExecPrice makerIsBuy markP maxDelta limitP slipBps s = .ok execP t) :
    MemGeEq s t ∧
    (execP ≠ 0 → limitP ≠ 0 →
      (makerIsBuy = true → execP ≤ limitP) ∧
      (makerIsBuy = false → limitP ≤ execP)) := by
  have hGe : MemGeEq s t := by
    have ⟨hFr, _⟩ := of_act (computeTrig_Foot (W := fun _ => False)) hLo hRun
    intro x hx
    exact hFr.mem x (fun h => by
      rcases h with hLt | hF
      · exact absurd hLt (Nat.not_lt.mpr (Nat.le_trans hHi hx))
      · exact False.elim hF)
  refine ⟨hGe, fun hPos hLim => ?_⟩
  unfold computeTriggerExecPrice at hRun
  svm_symexec +split hRun
  all_goals first
    | exact absurd (by assumption : limitP = 0) hLim
    | (try subst hret
       exact absurd rfl hPos)
    | (try subst hret
       constructor
       · intro hb
         first
           | exact absurd hb (by assumption)
           | exact UInt64.le_refl _
           | exact (by assumption)
       · intro hb
         first
           | exact absurd hb (by assumption)
           | exact absurd (hb.symm.trans (by assumption : makerIsBuy = true)) (by decide)
           | exact UInt64.le_refl _
           | exact (by assumption))

private theorem u8_or_triggered_ne_zero (f : UInt8) :
    ((f ||| OrdFlag.triggered) &&& OrdFlag.triggered) ≠ 0 := by
  intro h
  have h1 := congrArg UInt8.toBitVec h
  change ((f.toBitVec ||| (32 : BitVec 8)) &&& (32 : BitVec 8)) = (0 : BitVec 8) at h1
  have h5 := congrArg (fun x : BitVec 8 => x.getLsbD 5) h1
  simp at h5

private theorem orderSlot_disj {d : Ptr} {i j : Nat} (hd : d.toNat + 896 < 2 ^ 64)
    (hi : i < 8) (hj : j < 8) (hne : i ≠ j) {oi oj : UInt64} {wi wj : Nat}
    (hoi : oi.toNat + wi ≤ 80) (hoj : oj.toNat + wj ≤ 80) :
    let pi := orderPtrAt d (UInt64.ofNat i) + oi
    let pj := orderPtrAt d (UInt64.ofNat j) + oj
    pi.toNat + wi ≤ pj.toNat ∨ pj.toNat + wj ≤ pi.toNat := by
  have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  have hPj := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat j) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPi hPj
  have h1 : (orderPtrAt d (UInt64.ofNat i) + oi).toNat = d.toNat + 256 + i * 80 + oi.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hPi]
  have h2 : (orderPtrAt d (UInt64.ofNat j) + oj).toNat = d.toNat + 256 + j * 80 + oj.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hPj]
  dsimp only
  omega

theorem orderField_disj {d : Ptr} {i : Nat} (hd : d.toNat + 896 < 2 ^ 64) (hi : i < 8)
    {o1 o2 : UInt64} {w1 w2 : Nat} (h1 : o1.toNat + w1 ≤ 80) (h2 : o2.toNat + w2 ≤ 80)
    (hSep : o1.toNat + w1 ≤ o2.toNat ∨ o2.toNat + w2 ≤ o1.toNat) :
    let p := orderPtrAt d (UInt64.ofNat i)
    (p + o1).toNat + w1 ≤ (p + o2).toNat ∨ (p + o2).toNat + w2 ≤ (p + o1).toNat := by
  have hP := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hP
  have hA : (orderPtrAt d (UInt64.ofNat i) + o1).toNat = d.toNat + 256 + i * 80 + o1.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hP]
  have hB : (orderPtrAt d (UInt64.ofNat i) + o2).toNat = d.toNat + 256 + i * 80 + o2.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hP]
  dsimp only
  omega

private theorem readU8_writeU8_disj {s : SvmState} {p q : Ptr} {v : UInt8}
    (h : q.toNat + 1 ≤ p.toNat ∨ p.toNat + 1 ≤ q.toNat) :
    (s.writeU8 q v).readU8 p = s.readU8 p := by
  apply readU8_writeU8_other
  intro heq
  subst heq
  omega

theorem readU64_writeU8_disj {s : SvmState} {p q : Ptr} {v : UInt8}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (h : q.toNat + 1 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (s.writeU8 q v).readU64 p = s.readU64 p :=
  readU64_writeU8_outside hNW (by omega)

private theorem readU8_writeU64_disj {s : SvmState} {p q : Ptr} {v : UInt64}
    (hNW : q.toNat + 8 ≤ 2 ^ 64) (h : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 1 ≤ q.toNat) :
    (s.writeU64 q v).readU8 p = s.readU8 p :=
  writeU64_mem_outside hNW (by omega)

theorem readU64_writeU64_disj {s : SvmState} {p q : Ptr} {v : UInt64}
    (hP : p.toNat + 8 ≤ 2 ^ 64) (hQ : q.toNat + 8 ≤ 2 ^ 64)
    (h : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (s.writeU64 q v).readU64 p = s.readU64 p := by
  apply readU64_eq_of_mem_eq
  intro k hk
  have hX := u64_add_ofNat_toNat_noWrap (a := p) (k := k) (by omega)
  exact writeU64_mem_outside hQ (by omega)

theorem slot_writeU8_oco_inv {d : Ptr} {s : SvmState} {k : Nat}
    (hd : d.toNat + 896 < 2 ^ 64) (hk : k < 8) :
    SlotInvariants d s (s.writeU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.ocoLink) OCO_NONE) ∧
    (∀ i, i < 8 →
      (s.writeU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.ocoLink) OCO_NONE).readU64
        (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
      s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)) := by
  have hPres : ∀ i, i < 8 →
      let p := orderPtrAt d (UInt64.ofNat i)
      let q := orderPtrAt d (UInt64.ofNat k) + OrdOff.ocoLink
      let s' := s.writeU8 q OCO_NONE
      s'.readU8 (p + OrdOff.active) = s.readU8 (p + OrdOff.active) ∧
      s'.readU8 (p + OrdOff.orderType) = s.readU8 (p + OrdOff.orderType) ∧
      s'.readU8 (p + OrdOff.makerIsBuy) = s.readU8 (p + OrdOff.makerIsBuy) ∧
      s'.readU8 (p + OrdOff.flags) = s.readU8 (p + OrdOff.flags) ∧
      s'.readU64 (p + OrdOff.marketId) = s.readU64 (p + OrdOff.marketId) ∧
      s'.readU64 (p + OrdOff.limitPrice) = s.readU64 (p + OrdOff.limitPrice) ∧
      s'.readU64 (p + OrdOff.triggerPrice) = s.readU64 (p + OrdOff.triggerPrice) ∧
      s'.readU64 (p + OrdOff.remainingQty) = s.readU64 (p + OrdOff.remainingQty) ∧
      s'.readU64 (p + OrdOff.expirySlot) = s.readU64 (p + OrdOff.expirySlot) ∧
      s'.readU64 (p + OrdOff.paramA) = s.readU64 (p + OrdOff.paramA) := by
    intro i hi
    have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hPi
    have h8 (o : UInt64) (ho : o.toNat + 1 ≤ 80) (hNe : i ≠ k ∨ o.toNat + 1 ≤ 4 ∨ 5 ≤ o.toNat) :
        (s.writeU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.ocoLink) OCO_NONE).readU8
          (orderPtrAt d (UInt64.ofNat i) + o) = s.readU8 (orderPtrAt d (UInt64.ofNat i) + o) := by
      apply readU8_writeU8_disj
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) ho (by
          rcases hNe with h | h | h
          · exact absurd rfl h
          · exact Or.inr h
          · exact Or.inl h)
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) ho
    have h64 (o : UInt64) (ho : o.toNat + 8 ≤ 80) (hSep : 5 ≤ o.toNat) :
        (s.writeU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.ocoLink) OCO_NONE).readU64
          (orderPtrAt d (UInt64.ofNat i) + o) = s.readU64 (orderPtrAt d (UInt64.ofNat i) + o) := by
      have hNW : (orderPtrAt d (UInt64.ofNat i) + o).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega), hPi]
        omega
      apply readU64_writeU8_disj hNW
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) ho (Or.inl hSep)
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) ho
    exact ⟨h8 OrdOff.active (by decide) (Or.inr (Or.inl (by decide))),
      h8 OrdOff.orderType (by decide) (Or.inr (Or.inl (by decide))),
      h8 OrdOff.makerIsBuy (by decide) (Or.inr (Or.inl (by decide))),
      h8 OrdOff.flags (by decide) (Or.inr (Or.inl (by decide))),
      h64 OrdOff.marketId (by decide) (by decide),
      h64 OrdOff.limitPrice (by decide) (by decide),
      h64 OrdOff.triggerPrice (by decide) (by decide),
      h64 OrdOff.remainingQty (by decide) (by decide),
      h64 OrdOff.expirySlot (by decide) (by decide),
      h64 OrdOff.paramA (by decide) (by decide)⟩
  refine ⟨fun i hi => ?_, fun i hi => (hPres i hi).2.2.2.2.2.2.2.1⟩
  obtain ⟨hA, hO, hM, hF, hId, hLp, hTp, hRm, hEx, hPa⟩ := hPres i hi
  refine ⟨hO, hM, hId, hLp, hTp, hEx, hPa, ?_, hRm ▸ UInt64.le_refl _, fun h => hA.trans h, ?_,
    fun h => hF.symm ▸ h, by rw [hF]⟩
  · by_cases hEq : i = k
    · subst hEq
      exact Or.inr (readU8_writeU8_same ..)
    · exact Or.inl (readU8_writeU8_disj (orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)))
  · intro hPos hZ
    rw [hRm] at hZ
    rw [hZ] at hPos
    exact absurd hPos (by decide)

theorem slot_writeU64_lastFill_inv {d : Ptr} {s : SvmState} {k : Nat} {v : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64) (hk : k < 8) :
    SlotInvariants d s (s.writeU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.lastFillSlot) v) ∧
    (∀ i, i < 8 →
      (s.writeU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.lastFillSlot) v).readU64
        (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
      s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)) := by
  have hPk := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat k) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPk
  have hQNW : (orderPtrAt d (UInt64.ofNat k) + OrdOff.lastFillSlot).toNat + 8 ≤ 2 ^ 64 := by
    have : OrdOff.lastFillSlot.toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPk]
    omega
  have hPres : ∀ i, i < 8 →
      let p := orderPtrAt d (UInt64.ofNat i)
      let s' := s.writeU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.lastFillSlot) v
      s'.readU8 (p + OrdOff.active) = s.readU8 (p + OrdOff.active) ∧
      s'.readU8 (p + OrdOff.orderType) = s.readU8 (p + OrdOff.orderType) ∧
      s'.readU8 (p + OrdOff.makerIsBuy) = s.readU8 (p + OrdOff.makerIsBuy) ∧
      s'.readU8 (p + OrdOff.flags) = s.readU8 (p + OrdOff.flags) ∧
      s'.readU8 (p + OrdOff.ocoLink) = s.readU8 (p + OrdOff.ocoLink) ∧
      s'.readU64 (p + OrdOff.marketId) = s.readU64 (p + OrdOff.marketId) ∧
      s'.readU64 (p + OrdOff.limitPrice) = s.readU64 (p + OrdOff.limitPrice) ∧
      s'.readU64 (p + OrdOff.triggerPrice) = s.readU64 (p + OrdOff.triggerPrice) ∧
      s'.readU64 (p + OrdOff.remainingQty) = s.readU64 (p + OrdOff.remainingQty) ∧
      s'.readU64 (p + OrdOff.expirySlot) = s.readU64 (p + OrdOff.expirySlot) ∧
      s'.readU64 (p + OrdOff.paramA) = s.readU64 (p + OrdOff.paramA) := by
    intro i hi
    have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hPi
    have h8 (o : UInt64) (ho : o.toNat + 1 ≤ 56) :
        (s.writeU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.lastFillSlot) v).readU8
          (orderPtrAt d (UInt64.ofNat i) + o) = s.readU8 (orderPtrAt d (UInt64.ofNat i) + o) := by
      apply readU8_writeU64_disj hQNW
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) (by omega) (Or.inr ho)
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by omega)
    have h64 (o : UInt64) (ho : o.toNat + 8 ≤ 56) :
        (s.writeU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.lastFillSlot) v).readU64
          (orderPtrAt d (UInt64.ofNat i) + o) = s.readU64 (orderPtrAt d (UInt64.ofNat i) + o) := by
      have hPNW : (orderPtrAt d (UInt64.ofNat i) + o).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega), hPi]
        omega
      apply readU64_writeU64_disj hPNW hQNW
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) (by omega) (Or.inr ho)
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by omega)
    exact ⟨h8 OrdOff.active (by decide), h8 OrdOff.orderType (by decide),
      h8 OrdOff.makerIsBuy (by decide), h8 OrdOff.flags (by decide),
      h8 OrdOff.ocoLink (by decide),
      h64 OrdOff.marketId (by decide), h64 OrdOff.limitPrice (by decide),
      h64 OrdOff.triggerPrice (by decide), h64 OrdOff.remainingQty (by decide),
      h64 OrdOff.expirySlot (by decide), h64 OrdOff.paramA (by decide)⟩
  refine ⟨fun i hi => ?_, fun i hi => (hPres i hi).2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hA, hO, hM, hF, hOc, hId, hLp, hTp, hRm, hEx, hPa⟩ := hPres i hi
  refine ⟨hO, hM, hId, hLp, hTp, hEx, hPa, Or.inl hOc, hRm ▸ UInt64.le_refl _, fun h => hA.trans h, ?_,
    fun h => hF.symm ▸ h, by rw [hF]⟩
  intro hPos hZ
  rw [hRm] at hZ
  rw [hZ] at hPos
  exact absurd hPos (by decide)

theorem slot_writeU8_latch_inv {d : Ptr} {s : SvmState} {k : Nat}
    (hd : d.toNat + 896 < 2 ^ 64) (hk : k < 8) :
    let q := orderPtrAt d (UInt64.ofNat k) + OrdOff.flags
    let s' := s.writeU8 q (s.readU8 q ||| OrdFlag.triggered)
    SlotInvariants d s s' ∧
    (∀ i, i < 8 →
      s'.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
      s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)) ∧
    (s'.readU8 q &&& OrdFlag.triggered) ≠ 0 := by
  have hPres : ∀ i, i < 8 →
      let p := orderPtrAt d (UInt64.ofNat i)
      let q := orderPtrAt d (UInt64.ofNat k) + OrdOff.flags
      let s' := s.writeU8 q (s.readU8 q ||| OrdFlag.triggered)
      s'.readU8 (p + OrdOff.active) = s.readU8 (p + OrdOff.active) ∧
      s'.readU8 (p + OrdOff.orderType) = s.readU8 (p + OrdOff.orderType) ∧
      s'.readU8 (p + OrdOff.makerIsBuy) = s.readU8 (p + OrdOff.makerIsBuy) ∧
      s'.readU64 (p + OrdOff.marketId) = s.readU64 (p + OrdOff.marketId) ∧
      s'.readU64 (p + OrdOff.limitPrice) = s.readU64 (p + OrdOff.limitPrice) ∧
      s'.readU64 (p + OrdOff.triggerPrice) = s.readU64 (p + OrdOff.triggerPrice) ∧
      s'.readU64 (p + OrdOff.remainingQty) = s.readU64 (p + OrdOff.remainingQty) ∧
      s'.readU64 (p + OrdOff.expirySlot) = s.readU64 (p + OrdOff.expirySlot) ∧
      s'.readU64 (p + OrdOff.paramA) = s.readU64 (p + OrdOff.paramA) := by
    intro i hi
    have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hPi
    have h8 (o : UInt64) (ho : o.toNat + 1 ≤ 3) :
        (s.writeU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.flags)
          (s.readU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.flags) ||| OrdFlag.triggered)).readU8
          (orderPtrAt d (UInt64.ofNat i) + o) = s.readU8 (orderPtrAt d (UInt64.ofNat i) + o) := by
      apply readU8_writeU8_disj
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) (by omega) (Or.inr ho)
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by omega)
    have h64 (o : UInt64) (ho : o.toNat + 8 ≤ 80) (hSep : 4 ≤ o.toNat) :
        (s.writeU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.flags)
          (s.readU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.flags) ||| OrdFlag.triggered)).readU64
          (orderPtrAt d (UInt64.ofNat i) + o) = s.readU64 (orderPtrAt d (UInt64.ofNat i) + o) := by
      have hNW : (orderPtrAt d (UInt64.ofNat i) + o).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega), hPi]
        omega
      apply readU64_writeU8_disj hNW
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) ho (Or.inl hSep)
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) ho
    exact ⟨h8 OrdOff.active (by decide), h8 OrdOff.orderType (by decide),
      h8 OrdOff.makerIsBuy (by decide),
      h64 OrdOff.marketId (by decide) (by decide),
      h64 OrdOff.limitPrice (by decide) (by decide),
      h64 OrdOff.triggerPrice (by decide) (by decide),
      h64 OrdOff.remainingQty (by decide) (by decide),
      h64 OrdOff.expirySlot (by decide) (by decide),
      h64 OrdOff.paramA (by decide) (by decide)⟩
  dsimp only
  refine ⟨fun i hi => ?_, fun i hi => (hPres i hi).2.2.2.2.2.2.1, ?_⟩
  · obtain ⟨hA, hO, hM, hId, hLp, hTp, hRm, hEx, hPa⟩ := hPres i hi
    have hOc : (s.writeU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.flags)
        (s.readU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.flags) ||| OrdFlag.triggered)).readU8
        (orderPtrAt d (UInt64.ofNat i) + OrdOff.ocoLink) =
        s.readU8 (orderPtrAt d (UInt64.ofNat i) + OrdOff.ocoLink) := by
      apply readU8_writeU8_disj
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) (by decide) (Or.inl (by decide))
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)
    refine ⟨hO, hM, hId, hLp, hTp, hEx, hPa, Or.inl hOc, hRm ▸ UInt64.le_refl _, fun h => hA.trans h, ?_, ?_, ?_⟩
    · intro hPos hZ
      rw [hRm] at hZ
      rw [hZ] at hPos
      exact absurd hPos (by decide)
    · intro hTrig
      by_cases hEq : i = k
      · subst hEq
        rw [readU8_writeU8_same]
        exact u8_or_triggered_ne_zero _
      · have hF := readU8_writeU8_disj (s := s)
          (v := s.readU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.flags) ||| OrdFlag.triggered)
          (orderSlot_disj hd hk hi (Ne.symm hEq) (oi := OrdOff.flags) (oj := OrdOff.flags)
            (wi := 1) (wj := 1) (by decide) (by decide))
        rwa [hF]
    · by_cases hEq : i = k
      · subst hEq
        rw [readU8_writeU8_same]
        exact u8_or_triggered_and_1f _
      · have hF := readU8_writeU8_disj (s := s)
          (v := s.readU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.flags) ||| OrdFlag.triggered)
          (orderSlot_disj hd hk hi (Ne.symm hEq) (oi := OrdOff.flags) (oj := OrdOff.flags)
            (wi := 1) (wj := 1) (by decide) (by decide))
        rw [hF]
  · rw [readU8_writeU8_same]
    exact u8_or_triggered_ne_zero _

theorem slot_dec_rem_inv {d : Ptr} {s : SvmState} {k : Nat} {dec : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64) (hk : k < 8)
    (hDecLe : dec ≤ s.readU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty)) :
    let pk := orderPtrAt d (UInt64.ofNat k)
    let rem' := s.readU64 (pk + OrdOff.remainingQty) - dec
    let s1 := s.writeU64 (pk + OrdOff.remainingQty) rem'
    let s2 := if rem' = 0 then s1.writeU8 (pk + OrdOff.active) 0 else s1
    SlotInvariants d s s2 ∧
    (∀ i, i < 8 →
      let pi := orderPtrAt d (UInt64.ofNat i)
      (s.readU64 (pi + OrdOff.remainingQty)).toNat - (s2.readU64 (pi + OrdOff.remainingQty)).toNat =
        if i = k then dec.toNat else 0) ∧
    s2.readU64 (pk + OrdOff.remainingQty) = rem' := by
  have hPk := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat k) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPk
  have hQNW : (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty).toNat + 8 ≤ 2 ^ 64 := by
    have : OrdOff.remainingQty.toNat = 32 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPk]
    omega
  have hRemSub : (s.readU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty) - dec).toNat =
      (s.readU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty)).toNat - dec.toNat := by
    have := UInt64.le_iff_toNat_le.mp hDecLe
    svm_u64_arith
  have hRemLe : s.readU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty) - dec ≤
      s.readU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty) :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  let pk := orderPtrAt d (UInt64.ofNat k)
  let rem' := s.readU64 (pk + OrdOff.remainingQty) - dec
  let s1 := s.writeU64 (pk + OrdOff.remainingQty) rem'
  let s2 := if rem' = 0 then s1.writeU8 (pk + OrdOff.active) 0 else s1
  have hS2Rem : ∀ i, i < 8 →
      s2.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
        s1.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) := by
    intro i hi
    dsimp only [s2]
    split
    · have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
        rw [u64_ofNat_small_toNat (by omega)]
        omega)
      rw [u64_ofNat_small_toNat (by omega)] at hPi
      have hPNW : (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty).toNat + 8 ≤ 2 ^ 64 := by
        have : OrdOff.remainingQty.toNat = 32 := rfl
        rw [u64_add_toNat_noWrap (by omega), hPi]
        omega
      apply readU64_writeU8_disj hPNW
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) (by decide) (Or.inl (by decide))
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)
    · rfl
  have hS1RemK : s1.readU64 (pk + OrdOff.remainingQty) = rem' :=
    SvmState.readU64_writeU64_same ..
  have hS2RemK : s2.readU64 (pk + OrdOff.remainingQty) = rem' :=
    (hS2Rem k hk).trans hS1RemK
  have hInv : SlotInvariants d s s2 := by
    intro i hi
    have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hPi
    have hU8Pres (o : UInt64) (ho : o.toNat + 1 ≤ 32) (hNeA : 1 ≤ o.toNat) :
        s2.readU8 (orderPtrAt d (UInt64.ofNat i) + o) = s.readU8 (orderPtrAt d (UInt64.ofNat i) + o) := by
      have h1 : s1.readU8 (orderPtrAt d (UInt64.ofNat i) + o) =
          s.readU8 (orderPtrAt d (UInt64.ofNat i) + o) := by
        apply readU8_writeU64_disj hQNW
        by_cases hEq : i = k
        · subst hEq
          exact orderField_disj hd hi (by decide) (by omega) (Or.inr ho)
        · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by omega)
      dsimp only [s2]
      split
      · have h2 : (s1.writeU8 (pk + OrdOff.active) 0).readU8 (orderPtrAt d (UInt64.ofNat i) + o) =
            s1.readU8 (orderPtrAt d (UInt64.ofNat i) + o) := by
          apply readU8_writeU8_disj
          by_cases hEq : i = k
          · subst hEq
            exact orderField_disj hd hi (by decide) (by omega) (Or.inl hNeA)
          · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by omega)
        exact h2.trans h1
      · exact h1
    have hU64Pres (o : UInt64) (ho : o.toNat + 8 ≤ 80) (hNeR : o.toNat + 8 ≤ 32 ∨ 40 ≤ o.toNat)
        (hNeA : 1 ≤ o.toNat) :
        s2.readU64 (orderPtrAt d (UInt64.ofNat i) + o) = s.readU64 (orderPtrAt d (UInt64.ofNat i) + o) := by
      have hPNW : (orderPtrAt d (UInt64.ofNat i) + o).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by omega), hPi]
        omega
      have h1 : s1.readU64 (orderPtrAt d (UInt64.ofNat i) + o) =
          s.readU64 (orderPtrAt d (UInt64.ofNat i) + o) := by
        apply readU64_writeU64_disj hPNW hQNW
        by_cases hEq : i = k
        · subst hEq
          exact orderField_disj hd hi (by decide) ho (by
            rcases hNeR with h | h
            · exact Or.inr h
            · exact Or.inl h)
        · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) ho
      dsimp only [s2]
      split
      · have h2 : (s1.writeU8 (pk + OrdOff.active) 0).readU64 (orderPtrAt d (UInt64.ofNat i) + o) =
            s1.readU64 (orderPtrAt d (UInt64.ofNat i) + o) := by
          apply readU64_writeU8_disj hPNW
          by_cases hEq : i = k
          · subst hEq
            exact orderField_disj hd hi (by decide) ho (Or.inl hNeA)
          · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) ho
        exact h2.trans h1
      · exact h1
    have hActS1 : s1.readU8 (orderPtrAt d (UInt64.ofNat i) + OrdOff.active) =
        s.readU8 (orderPtrAt d (UInt64.ofNat i) + OrdOff.active) := by
      apply readU8_writeU64_disj hQNW
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) (by decide) (Or.inr (by decide))
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)
    refine ⟨hU8Pres OrdOff.orderType (by decide) (by decide),
      hU8Pres OrdOff.makerIsBuy (by decide) (by decide),
      hU64Pres OrdOff.marketId (by decide) (Or.inl (by decide)) (by decide),
      hU64Pres OrdOff.limitPrice (by decide) (Or.inl (by decide)) (by decide),
      hU64Pres OrdOff.triggerPrice (by decide) (Or.inl (by decide)) (by decide),
      hU64Pres OrdOff.expirySlot (by decide) (Or.inr (by decide)) (by decide),
      hU64Pres OrdOff.paramA (by decide) (Or.inr (by decide)) (by decide),
      Or.inl (hU8Pres OrdOff.ocoLink (by decide) (by decide)),
      ?_, ?_, ?_, fun h => (hU8Pres OrdOff.flags (by decide) (by decide)).symm ▸ h,
      by rw [hU8Pres OrdOff.flags (by decide) (by decide)]⟩
    · rw [hS2Rem i hi]
      by_cases hEq : i = k
      · subst hEq
        rw [hS1RemK]
        exact hRemLe
      · have hPNW : (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty).toNat + 8 ≤ 2 ^ 64 := by
          have : OrdOff.remainingQty.toNat = 32 := rfl
          rw [u64_add_toNat_noWrap (by omega), hPi]
          omega
        have hEqR : s1.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
            s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) :=
          readU64_writeU64_disj hPNW hQNW (orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide))
        rw [hEqR]
        exact UInt64.le_refl _
    · intro hA0
      dsimp only [s2]
      split
      · by_cases hEq : i = k
        · subst hEq
          exact readU8_writeU8_same ..
        · rw [readU8_writeU8_disj (orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)), hActS1]
          exact hA0
      · exact hActS1.trans hA0
    · intro hPos hZ
      rw [hS2Rem i hi] at hZ
      by_cases hEq : i = k
      · subst hEq
        rw [hS1RemK] at hZ
        dsimp only [s2]
        rw [ite_eq_left hZ]
        exact readU8_writeU8_same ..
      · have hPNW : (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty).toNat + 8 ≤ 2 ^ 64 := by
          have : OrdOff.remainingQty.toNat = 32 := rfl
          rw [u64_add_toNat_noWrap (by omega), hPi]
          omega
        have hEqR : s1.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
            s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) :=
          readU64_writeU64_disj hPNW hQNW (orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide))
        rw [hEqR] at hZ
        rw [hZ] at hPos
        exact absurd hPos (by decide)
  refine ⟨hInv, fun i hi => ?_, hS2RemK⟩
  dsimp only
  by_cases hEq : i = k
  · subst hEq
    simp only [↓reduceIte]
    rw [hS2RemK]
    change (s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)).toNat -
      (s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) - dec).toNat = dec.toNat
    rw [hRemSub]
    have := UInt64.le_iff_toNat_le.mp hDecLe
    omega
  · simp only [hEq, ↓reduceIte]
    rw [hS2Rem i hi]
    have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hPi
    have hPNW : (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty).toNat + 8 ≤ 2 ^ 64 := by
      have : OrdOff.remainingQty.toNat = 32 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPi]
      omega
    have hEqR : s1.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
        s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) :=
      readU64_writeU64_disj hPNW hQNW (orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide))
    rw [hEqR, Nat.sub_self]

def NonMatchedPres (d : Ptr) (mSlot : Nat) (s0 s1 : SvmState) : Prop :=
  ∀ i, i < 8 → i ≠ mSlot →
    let p := orderPtrAt d (UInt64.ofNat i)
    s1.readU8 (p + OrdOff.flags) = s0.readU8 (p + OrdOff.flags) ∧
    s1.readU64 (p + OrdOff.lastFillSlot) = s0.readU64 (p + OrdOff.lastFillSlot)

theorem NonMatchedPres.refl (d : Ptr) (mSlot : Nat) (s : SvmState) : NonMatchedPres d mSlot s s :=
  fun _ _ _ => ⟨rfl, rfl⟩

theorem NonMatchedPres.trans {d : Ptr} {mSlot : Nat} {s0 s1 s2 : SvmState}
    (h1 : NonMatchedPres d mSlot s0 s1) (h2 : NonMatchedPres d mSlot s1 s2) :
    NonMatchedPres d mSlot s0 s2 :=
  fun i hi hne => ⟨(h2 i hi hne).1.trans (h1 i hi hne).1, (h2 i hi hne).2.trans (h1 i hi hne).2⟩

theorem NonMatchedPres.of_orders_eq {d : Ptr} {mSlot : Nat} {s0 s1 : SvmState}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hEq : ∀ x : Ptr, d.toNat + 256 ≤ x.toNat → x.toNat < d.toNat + 896 → s1.mem x = s0.mem x) :
    NonMatchedPres d mSlot s0 s1 := by
  intro i hi _
  have hP := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hP
  have hF : (orderPtrAt d (UInt64.ofNat i) + OrdOff.flags).toNat = d.toNat + 256 + i * 80 + 3 := by
    have : OrdOff.flags.toNat = 3 := rfl
    rw [u64_add_toNat_noWrap (by omega), hP, this]
  have hL : (orderPtrAt d (UInt64.ofNat i) + OrdOff.lastFillSlot).toNat = d.toNat + 256 + i * 80 + 56 := by
    have : OrdOff.lastFillSlot.toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), hP, this]
  refine ⟨hEq _ (by omega) (by omega), ?_⟩
  apply readU64_eq_of_mem_eq
  intro k hk
  have hX := u64_add_ofNat_toNat_noWrap (a := orderPtrAt d (UInt64.ofNat i) + OrdOff.lastFillSlot) (k := k) (by omega)
  exact hEq _ (by omega) (by omega)

theorem slot_writeU8_oco_nonMatched {d : Ptr} {s : SvmState} {mSlot k : Nat}
    (hd : d.toNat + 896 < 2 ^ 64) (hk : k < 8) :
    NonMatchedPres d mSlot s (s.writeU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.ocoLink) OCO_NONE) := by
  intro i hi _
  have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPi
  have hLNW : (orderPtrAt d (UInt64.ofNat i) + OrdOff.lastFillSlot).toNat + 8 ≤ 2 ^ 64 := by
    have : OrdOff.lastFillSlot.toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPi]
    omega
  constructor
  · apply readU8_writeU8_disj
    by_cases hEq : i = k
    · subst hEq
      exact orderField_disj hd hi (by decide) (by decide) (Or.inr (by decide))
    · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)
  · apply readU64_writeU8_disj hLNW
    by_cases hEq : i = k
    · subst hEq
      exact orderField_disj hd hi (by decide) (by decide) (Or.inl (by decide))
    · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)

theorem slot_writeU64_lastFill_nonMatched {d : Ptr} {s : SvmState} {k : Nat} {v : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64) (hk : k < 8) :
    NonMatchedPres d k s (s.writeU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.lastFillSlot) v) := by
  intro i hi hne
  have hPk := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat k) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPk
  have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPi
  have hQNW : (orderPtrAt d (UInt64.ofNat k) + OrdOff.lastFillSlot).toNat + 8 ≤ 2 ^ 64 := by
    have : OrdOff.lastFillSlot.toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPk]
    omega
  have hPNW : (orderPtrAt d (UInt64.ofNat i) + OrdOff.lastFillSlot).toNat + 8 ≤ 2 ^ 64 := by
    have : OrdOff.lastFillSlot.toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPi]
    omega
  exact ⟨readU8_writeU64_disj hQNW (orderSlot_disj hd hk hi (Ne.symm hne) (by decide) (by decide)),
    readU64_writeU64_disj hPNW hQNW (orderSlot_disj hd hk hi (Ne.symm hne) (by decide) (by decide))⟩

theorem slot_writeU8_latch_nonMatched {d : Ptr} {s : SvmState} {k : Nat}
    (hd : d.toNat + 896 < 2 ^ 64) (hk : k < 8) :
    let q := orderPtrAt d (UInt64.ofNat k) + OrdOff.flags
    NonMatchedPres d k s (s.writeU8 q (s.readU8 q ||| OrdFlag.triggered)) := by
  dsimp only
  intro i hi hne
  have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPi
  have hLNW : (orderPtrAt d (UInt64.ofNat i) + OrdOff.lastFillSlot).toNat + 8 ≤ 2 ^ 64 := by
    have : OrdOff.lastFillSlot.toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPi]
    omega
  exact ⟨readU8_writeU8_disj (orderSlot_disj hd hk hi (Ne.symm hne) (by decide) (by decide)),
    readU64_writeU8_disj hLNW (orderSlot_disj hd hk hi (Ne.symm hne) (by decide) (by decide))⟩

theorem slot_dec_rem_nonMatched {d : Ptr} {s : SvmState} {mSlot k : Nat} {dec : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64) (hk : k < 8) :
    let pk := orderPtrAt d (UInt64.ofNat k)
    let rem' := s.readU64 (pk + OrdOff.remainingQty) - dec
    let s1 := s.writeU64 (pk + OrdOff.remainingQty) rem'
    let s2 := if rem' = 0 then s1.writeU8 (pk + OrdOff.active) 0 else s1
    NonMatchedPres d mSlot s s2 := by
  dsimp only
  intro i hi _
  have hPk := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat k) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPk
  have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPi
  have hQNW : (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty).toNat + 8 ≤ 2 ^ 64 := by
    have : OrdOff.remainingQty.toNat = 32 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPk]
    omega
  have hLNW : (orderPtrAt d (UInt64.ofNat i) + OrdOff.lastFillSlot).toNat + 8 ≤ 2 ^ 64 := by
    have : OrdOff.lastFillSlot.toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPi]
    omega
  have hF1 : (s.writeU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty)
      (s.readU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty) - dec)).readU8
      (orderPtrAt d (UInt64.ofNat i) + OrdOff.flags) =
      s.readU8 (orderPtrAt d (UInt64.ofNat i) + OrdOff.flags) := by
    apply readU8_writeU64_disj hQNW
    by_cases hEq : i = k
    · subst hEq
      exact orderField_disj hd hi (by decide) (by decide) (Or.inr (by decide))
    · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)
  have hL1 : (s.writeU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty)
      (s.readU64 (orderPtrAt d (UInt64.ofNat k) + OrdOff.remainingQty) - dec)).readU64
      (orderPtrAt d (UInt64.ofNat i) + OrdOff.lastFillSlot) =
      s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.lastFillSlot) := by
    apply readU64_writeU64_disj hLNW hQNW
    by_cases hEq : i = k
    · subst hEq
      exact orderField_disj hd hi (by decide) (by decide) (Or.inl (by decide))
    · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)
  dsimp only
  split
  · constructor
    · refine (readU8_writeU8_disj ?_).trans hF1
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) (by decide) (Or.inl (by decide))
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)
    · refine (readU64_writeU8_disj hLNW ?_).trans hL1
      by_cases hEq : i = k
      · subst hEq
        exact orderField_disj hd hi (by decide) (by decide) (Or.inl (by decide))
      · exact orderSlot_disj hd hk hi (Ne.symm hEq) (by decide) (by decide)
  · exact ⟨hF1, hL1⟩

end Percolator.Matchers.Proofs
