import Percolator.Matchers.Proofs.LimitMatcherFillBooks

/-!
# Percolator.Matchers.Proofs.LimitMatcherFokTwap

Pure arithmetic, intra-batch slot-uniqueness, FOK per-leg atomicity, and TWAP `lastFillSlot`
preservation lemmas supporting `LimitMatcherFillLoop` and `LimitMatcherFillL3`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.UInt64ArithAuto
open Percolator Percolator.LimitMatcher Percolator.Matchers.Impl

theorem twap_same_slot_blocked (curSlot interval : UInt64)
    (hInt : 0 < interval) (hCur : curSlot ≠ 0) :
    twapReadyU64 curSlot curSlot interval = false := by
  apply Bool.eq_false_iff.mpr
  intro hT
  have hNat := (twapReadyU64_iff_exact_nat curSlot curSlot interval).mp hT
  have hIntN : 0 < interval.toNat := UInt64.lt_iff_toNat_lt.mp hInt
  have hCurN : curSlot.toNat ≠ 0 := fun h => hCur (UInt64.toNat_inj.mp h)
  omega

theorem twap_not_ready_same_slot {curSlot interval : UInt64}
    (hInt : 0 < interval) (hCur : curSlot ≠ 0)
    (hReady : twapReadyU64 curSlot curSlot interval = true) : False := by
  have hF := twap_same_slot_blocked curSlot interval hInt hCur
  rw [hF] at hReady
  exact absurd hReady (by decide)

theorem fok_nonTwap_unique_step {i j mSlotI : Nat} {slotOfT : Nat → Nat}
    (_hij : i < j)
    (hNeI : slotOfT j ≠ mSlotI)
    (hTail : ∀ j', i + 1 ≤ j' → j' < j → slotOfT j' ≠ slotOfT j) :
    ∀ j', i ≤ j' → j' < j → (if j' = i then mSlotI else slotOfT j') ≠ slotOfT j := by
  intro j' hlo hlt
  by_cases hEq : j' = i
  · rw [ite_eq_left hEq]
    exact fun h => hNeI h.symm
  · rw [ite_eq_right hEq]
    exact hTail j' (by omega) hlt

theorem twap_unique_step {i j mSlotI : Nat} {slotOfT : Nat → Nat} {curSlot interval lastSl : UInt64}
    (hij : i < j)
    (hInt : 0 < interval) (hCur : curSlot ≠ 0)
    (hReady : twapReadyU64 curSlot lastSl interval = true)
    (hSameEq : slotOfT j = mSlotI → lastSl = curSlot)
    (hTail : ∀ j', i + 1 ≤ j' → j' < j → slotOfT j' ≠ slotOfT j) :
    ∀ j', i ≤ j' → j' < j → (if j' = i then mSlotI else slotOfT j') ≠ slotOfT j := by
  have hNeI : slotOfT j ≠ mSlotI := by
    intro hEq
    have hL := hSameEq hEq
    rw [hL] at hReady
    exact twap_not_ready_same_slot hInt hCur hReady
  exact fok_nonTwap_unique_step hij hNeI hTail

theorem fok_nonTwap_deactivates {d : Ptr} {s0 s1 : SvmState} {mSlot : Nat} {fillQ : UInt64}
    (hm8 : mSlot < 8)
    (hInv : SlotInvariants d s0 s1)
    (hFillPos : 0 < fillQ)
    (hFillLe : fillQ ≤ s0.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.remainingQty))
    (hRemZ : s1.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.remainingQty) = 0) :
    s1.readU8 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.active) = 0 := by
  have hPos : 0 < s0.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.remainingQty) :=
    UInt64.lt_of_lt_of_le hFillPos hFillLe
  exact (hInv mSlot hm8).2.2.2.2.2.2.2.2.2.2.1 hPos hRemZ

theorem fok_rem_zero_monotone {d : Ptr} {s1 s2 : SvmState} {mSlot : Nat}
    (hm8 : mSlot < 8)
    (hInv : SlotInvariants d s1 s2)
    (hRemZ : s1.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.remainingQty) = 0) :
    s2.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.remainingQty) = 0 := by
  have hLe := UInt64.le_iff_toNat_le.mp (hInv mSlot hm8).2.2.2.2.2.2.2.2.1
  rw [hRemZ] at hLe
  exact UInt64.toNat_inj.mp (by
    have : (0 : UInt64).toNat = 0 := rfl
    omega)

theorem slot_writeU8_oco_pres_lastFill {d : Ptr} {s : SvmState} {mSlot k : Nat}
    (hd : d.toNat + 896 < 2 ^ 64) (hm8 : mSlot < 8) (hk : k < 8) :
    (s.writeU8 (orderPtrAt d (UInt64.ofNat k) + OrdOff.ocoLink) OCO_NONE).readU64
      (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot) =
    s.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot) := by
  by_cases hEq : mSlot = k
  · subst hEq
    have hPm := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat mSlot) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hPm
    have hLNW : (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot).toNat + 8 ≤ 2 ^ 64 := by
      have : OrdOff.lastFillSlot.toNat = 56 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPm]
      omega
    exact readU64_writeU8_disj hLNW (orderField_disj hd hm8 (by decide) (by decide) (Or.inl (by decide)))
  · exact (slot_writeU8_oco_nonMatched (mSlot := k) hd hk mSlot hm8 hEq).2

theorem slot_dec_rem_pres_lastFill {d : Ptr} {s : SvmState} {mSlot k : Nat} {dec : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64) (hm8 : mSlot < 8) (hk : k < 8) :
    let pk := orderPtrAt d (UInt64.ofNat k)
    let rem' := s.readU64 (pk + OrdOff.remainingQty) - dec
    let s1 := s.writeU64 (pk + OrdOff.remainingQty) rem'
    let s2 := if rem' = 0 then s1.writeU8 (pk + OrdOff.active) 0 else s1
    s2.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot) =
    s.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot) := by
  dsimp only
  by_cases hEq : mSlot = k
  · subst hEq
    have hPm := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat mSlot) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hPm
    have hQNW : (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.remainingQty).toNat + 8 ≤ 2 ^ 64 := by
      have : OrdOff.remainingQty.toNat = 32 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPm]
      omega
    have hLNW : (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot).toNat + 8 ≤ 2 ^ 64 := by
      have : OrdOff.lastFillSlot.toNat = 56 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPm]
      omega
    have hL1 : (s.writeU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.remainingQty)
        (s.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.remainingQty) - dec)).readU64
        (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot) =
        s.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot) :=
      readU64_writeU64_disj hLNW hQNW (orderField_disj hd hm8 (by decide) (by decide) (Or.inl (by decide)))
    split
    · exact (readU64_writeU8_disj hLNW (orderField_disj hd hm8 (by decide) (by decide) (Or.inl (by decide)))).trans hL1
    · exact hL1
  · exact (slot_dec_rem_nonMatched (mSlot := k) (dec := dec) hd hk mSlot hm8 hEq).2

theorem quote_write_pres_lastFill {d qOff v : Ptr} {mSlot : Nat} {s : SvmState}
    (hd : d.toNat + 896 < 2 ^ 64) (hm8 : mSlot < 8)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 8 ≤ 144) :
    (s.writeU64 (d + qOff) v).readU64
      (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot) =
    s.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot) := by
  have hPm := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat mSlot) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPm
  have hQNW : (d + qOff).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hDQ : (d + qOff).toNat = d.toNat + qOff.toNat := u64_add_toNat_noWrap (by omega)
  have hO : OrdOff.lastFillSlot.toNat = 56 := rfl
  have hB : (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot).toNat =
      d.toNat + 256 + mSlot * 80 + 56 := by
    rw [u64_add_toNat_noWrap (by omega), hPm, hO]
  apply readU64_eq_of_mem_eq
  intro k hk
  have hX := u64_add_ofNat_toNat_noWrap
    (a := orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.lastFillSlot) (k := k) (by omega)
  exact writeU64_mem_outside hQNW (by omega)

end Percolator.Matchers.Proofs
