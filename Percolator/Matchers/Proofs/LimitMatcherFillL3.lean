import Percolator.Matchers.Proofs.LimitMatcherFillLoop

/-!
# Percolator.Matchers.Proofs.LimitMatcherFillL3

Lifts `tryFillOrderSlot_books` and `checkCaller_full_spec` across `scanAndFillSlotLoop`,
`fillBatchOffersLoop`, and `handleFillOrders` to discharge the strengthened Promise L3
(maker-side `limitPrice`, `remainingQty` books, `#97` stop-limit latch, and full decoded
`Sysvar1nstructions` caller authentication).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.UInt64ArithAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TxBuilderAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher Percolator.Matchers.Impl Percolator.Matchers.Audit

private theorem u8_and_mask_eq {a b m : UInt8} (h : (a &&& 0x1F) = (b &&& 0x1F))
    (hm : (0x1F &&& m) = m) : (a &&& m) = (b &&& m) := by
  have h1 : a &&& m = (a &&& 0x1F) &&& m := by
    apply UInt8.toBitVec_inj.mp
    have hm' : ((0x1F : BitVec 8) &&& m.toBitVec) = m.toBitVec := congrArg UInt8.toBitVec hm
    calc a.toBitVec &&& m.toBitVec
        = a.toBitVec &&& ((0x1F : BitVec 8) &&& m.toBitVec) := by rw [hm']
      _ = (a.toBitVec &&& (0x1F : BitVec 8)) &&& m.toBitVec := (BitVec.and_assoc ..).symm
  have h2 : b &&& m = (b &&& 0x1F) &&& m := by
    apply UInt8.toBitVec_inj.mp
    have hm' : ((0x1F : BitVec 8) &&& m.toBitVec) = m.toBitVec := congrArg UInt8.toBitVec hm
    calc b.toBitVec &&& m.toBitVec
        = b.toBitVec &&& ((0x1F : BitVec 8) &&& m.toBitVec) := by rw [hm']
      _ = (b.toBitVec &&& (0x1F : BitVec 8)) &&& m.toBitVec := (BitVec.and_assoc ..).symm
  rw [h1, h2, h]

def BatchLegElig (d ixPtr curSlot i : Ptr) (slotOf : Nat → Nat) (j : UInt64)
    (s post : SvmState) : Prop :=
  let o := ixPtr + 32 + j * 48
  let mode := s.readU8 o
  let rFlags := s.readU8 (o + 2)
  let takerLim := s.readU64 (o + 24)
  let markP := s.readU64 (o + 32)
  let maxMove := s.readU64 (o + 40)
  let execP := post.readU64 (d + (BookOff.quotesBase + j * 16))
  let fillQ := post.readU64 (d + ((BookOff.quotesBase + j * 16) + 8))
  let mSlot := slotOf j.toNat
  let op := orderPtrAt d (UInt64.ofNat mSlot)
  let otype := s.readU8 (op + OrdOff.orderType)
  let mkBuy := s.readU8 (op + OrdOff.makerIsBuy)
  let flags := s.readU8 (op + OrdOff.flags)
  let limP := s.readU64 (op + OrdOff.limitPrice)
  let trigP := s.readU64 (op + OrdOff.triggerPrice)
  let expSlot := s.readU64 (op + OrdOff.expirySlot)
  let paramA := s.readU64 (op + OrdOff.paramA)
  let lastSl := s.readU64 (op + OrdOff.lastFillSlot)
  (expSlot = 0 ∨ curSlot ≤ expSlot) ∧
  (¬ ((mode = 1 ∨ mode = 4) ∧ takerLim ≠ 0) →
    (if markP ≤ execP then execP.toNat - markP.toNat else markP.toNat - execP.toNat) ≤
      markP.toNat * maxMove.toNat / BPS_DEN.toNat) ∧
  ((flags &&& OrdFlag.reduceOnly) ≠ 0 → mode = 1) ∧
  ((flags &&& OrdFlag.pauseOnRamp) ≠ 0 → (rFlags &&& 3) = 0) ∧
  ((flags &&& OrdFlag.postOnly) ≠ 0 →
    limP ≠ 0 ∧ (mkBuy ≠ 0 → limP ≤ markP) ∧ (mkBuy = 0 → markP ≤ limP)) ∧
  ((flags &&& OrdFlag.fillOrKill) ≠ 0 →
    (otype ≠ OrdType.twap →
      post.readU64 (op + OrdOff.remainingQty) = 0 ∧
      ∀ j', i.toNat ≤ j' → j' < j.toNat → slotOf j' ≠ mSlot) ∧
    (otype = OrdType.twap →
      post.readU64 (op + OrdOff.remainingQty) = 0 ∨ fillQ = trigP)) ∧
  otype ≤ OrdType.twap ∧
  (otype = OrdType.limit → limP ≠ 0) ∧
  ((otype = OrdType.stopLoss ∨ otype = OrdType.takeProfit ∨ otype = OrdType.trailingStop) →
    (otype = OrdType.trailingStop → trigP ≠ 0 ∧ paramA ≠ 0) ∧
    ((flags &&& OrdFlag.triggered) ≠ 0 ∨
      ∃ j', i.toNat ≤ j' ∧ j' ≤ j.toNat ∧ slotOf j' = mSlot ∧
        let mP' := s.readU64 (ixPtr + 32 + UInt64.ofNat j' * 48 + 32)
        (otype = OrdType.stopLoss → if mkBuy ≠ 0 then trigP ≤ mP' else mP' ≤ trigP) ∧
        (otype = OrdType.takeProfit → if mkBuy ≠ 0 then mP' ≤ trigP else trigP ≤ mP') ∧
        (otype = OrdType.trailingStop →
          let td := UInt64.ofNat ((trigP.toNat * paramA.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat)
          if mkBuy ≠ 0 then trigP + td ≤ mP' else td < trigP ∧ mP' ≤ trigP - td))) ∧
  (otype = OrdType.twap →
    trigP ≠ 0 ∧ fillQ ≤ trigP ∧ twapReadyU64 curSlot lastSl paramA = true ∧
    (0 < paramA → curSlot ≠ 0 → ∀ j', i.toNat ≤ j' → j' < j.toNat → slotOf j' ≠ mSlot))

/-! ### 1. `scanAndFillSlotLoop_books` & `fillBatchOffersLoop_books` -/

theorem scanAndFillSlotLoop_books {d oPtr : Ptr} {qOff curSlot : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 16 ≤ 144)
    (hOlo : ACC_MEM_LO.toNat ≤ oPtr.toNat) (hOFit : oPtr.toNat + 48 ≤ 2 ^ 64) :
    ∀ {slotIdx : UInt64} {s post : SvmState},
    24 * (8 - slotIdx.toNat) ≤ s.stackSp.toNat →
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    scanAndFillSlotLoop d oPtr qOff curSlot slotIdx s = .ok () post →
    let mode := s.readU8 oPtr
    let side := s.readU8 (oPtr + 1)
    let tb := (mode != 1 && side != 0) || (mode == 1 && side == 0)
    let execP := post.readU64 (d + qOff)
    let fillQ := post.readU64 (d + (qOff + 8))
    SlotInvariants d s post ∧
    ∃ mSlot : Nat, mSlot < 8 ∧
      let op := orderPtrAt d (UInt64.ofNat mSlot)
      s.readU8 (op + OrdOff.active) ≠ 0 ∧
      s.readU64 (op + OrdOff.marketId) = s.readU64 (oPtr + 8) ∧
      ((s.readU8 (op + OrdOff.makerIsBuy) != 0) = !tb) ∧
      fillQ ≤ s.readU64 (op + OrdOff.remainingQty) ∧
      (s.readU64 (op + OrdOff.limitPrice) ≠ 0 →
        (s.readU8 (op + OrdOff.makerIsBuy) ≠ 0 → execP ≤ s.readU64 (op + OrdOff.limitPrice)) ∧
        (s.readU8 (op + OrdOff.makerIsBuy) = 0 → s.readU64 (op + OrdOff.limitPrice) ≤ execP)) ∧
      ((s.readU8 (op + OrdOff.orderType) = OrdType.stopLoss ∨
        s.readU8 (op + OrdOff.orderType) = OrdType.takeProfit ∨
        s.readU8 (op + OrdOff.orderType) = OrdType.trailingStop) →
        0 < post.readU64 (op + OrdOff.remainingQty) →
        (post.readU8 (op + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0) ∧
      SlotStepDrop d s post mSlot fillQ.toNat ∧
      NonMatchedPres d mSlot s post ∧
      TryLegElig d oPtr qOff (UInt64.ofNat mSlot) curSlot s post := by
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  intro slotIdx
  induction slotIdx using scanAndFillSlotLoop.induct with
  | case1 i hi ih =>
    intro s post hSpLo hSpHi hRun
    rw [scanAndFillSlotLoop] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    obtain ⟨matched, mid, hTry, hRest⟩ := step_bind hRun
    have hi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    have hTB := tryFillOrderSlot_books hd hAcc hi8 hQlo hQhi (by omega) hSpHi hTry
    cases matched with
    | true =>
      simp only [↓reduceIte] at hRest
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRest
      obtain ⟨hInv, hAct, hMid, hSide, hFLe, hML, hLat, hDrop, hNM, hElig⟩ := hTB.2 rfl
      have hIEq : UInt64.ofNat i.toNat = i := by
        apply UInt64.toNat_inj.mp
        exact u64_ofNat_small_toNat i.toNat_lt
      refine ⟨hInv, i.toNat, hi8, ?_⟩
      simpa only [hIEq] using And.intro hAct (And.intro hMid (And.intro hSide
        (And.intro hFLe (And.intro hML (And.intro hLat (And.intro hDrop (And.intro hNM hElig)))))))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hRest
      have hGe := hTB.1 rfl
      have ⟨_, hSt⟩ := of_act (tryFill_Foot hi) (by omega) hTry
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by
          rw [h1]
          omega), h1]
      obtain ⟨hInvM, mSlot, hm8, hActM, hMidM, hSideM, hFLeM, hMLM, hLatM, hDropM, hNMM, hEligM⟩ :=
        ih (by
          have := hSt.1
          omega) (Nat.le_trans hSt.2 hSpHi) hRest
      have hInv0 : SlotInvariants d s mid :=
        SlotInvariants.of_orders_eq hd fun x hx1 _ => hGe x (by omega)
      have hNM0 : NonMatchedPres d mSlot s mid :=
        NonMatchedPres.of_orders_eq hd fun x hx1 _ => hGe x (by omega)
      have hO0 : mid.readU8 oPtr = s.readU8 oPtr := hGe.readU8 (by omega)
      have hO1 : mid.readU8 (oPtr + 1) = s.readU8 (oPtr + 1) := by
        have h1n : (1 : UInt64).toNat = 1 := rfl
        exact hGe.readU8 (by
          rw [u64_add_toNat_noWrap (by
            rw [h1n]
            omega), h1n]
          omega)
      have hO2 : mid.readU8 (oPtr + 2) = s.readU8 (oPtr + 2) := by
        have h2n : (2 : UInt64).toNat = 2 := rfl
        exact hGe.readU8 (by
          rw [u64_add_toNat_noWrap (by
            rw [h2n]
            omega), h2n]
          omega)
      have hO8 : mid.readU64 (oPtr + 8) = s.readU64 (oPtr + 8) := by
        have h8n : (8 : UInt64).toNat = 8 := rfl
        exact hGe.readU64 (by
          rw [u64_add_toNat_noWrap (by
            rw [h8n]
            omega), h8n]
          omega) (by
          rw [u64_add_toNat_noWrap (by
            rw [h8n]
            omega), h8n]
          omega)
      have hO24 : mid.readU64 (oPtr + 24) = s.readU64 (oPtr + 24) := by
        have h24n : (24 : UInt64).toNat = 24 := rfl
        exact hGe.readU64 (by
          rw [u64_add_toNat_noWrap (by
            rw [h24n]
            omega), h24n]
          omega) (by
          rw [u64_add_toNat_noWrap (by
            rw [h24n]
            omega), h24n]
          omega)
      have hO32 : mid.readU64 (oPtr + 32) = s.readU64 (oPtr + 32) := by
        have h32n : (32 : UInt64).toNat = 32 := rfl
        exact hGe.readU64 (by
          rw [u64_add_toNat_noWrap (by
            rw [h32n]
            omega), h32n]
          omega) (by
          rw [u64_add_toNat_noWrap (by
            rw [h32n]
            omega), h32n]
          omega)
      have hO40 : mid.readU64 (oPtr + 40) = s.readU64 (oPtr + 40) := by
        have h40n : (40 : UInt64).toNat = 40 := rfl
        exact hGe.readU64 (by
          rw [u64_add_toNat_noWrap (by
            rw [h40n]
            omega), h40n]
          omega) (by
          rw [u64_add_toNat_noWrap (by
            rw [h40n]
            omega), h40n]
          omega)
      have hAnySlot8 (k : Nat) (hk : k < 8) (o : UInt64) (ho : o.toNat + 1 ≤ 80) :
          mid.readU8 (orderPtrAt d (UInt64.ofNat k) + o) =
          s.readU8 (orderPtrAt d (UInt64.ofNat k) + o) := by
        have hPk := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat k) (by
          rw [u64_ofNat_small_toNat (by omega)]
          omega)
        rw [u64_ofNat_small_toNat (by omega)] at hPk
        exact hGe.readU8 (by
          rw [u64_add_toNat_noWrap (by omega), hPk]
          omega)
      have hAnySlot64 (k : Nat) (hk : k < 8) (o : UInt64) (ho : o.toNat + 8 ≤ 80) :
          mid.readU64 (orderPtrAt d (UInt64.ofNat k) + o) =
          s.readU64 (orderPtrAt d (UInt64.ofNat k) + o) := by
        have hPk := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat k) (by
          rw [u64_ofNat_small_toNat (by omega)]
          omega)
        rw [u64_ofNat_small_toNat (by omega)] at hPk
        exact hGe.readU64 (by
          rw [u64_add_toNat_noWrap (by omega), hPk]
          omega) (by
          rw [u64_add_toNat_noWrap (by omega), hPk]
          omega)
      rw [hAnySlot8 mSlot hm8 OrdOff.active (by decide)] at hActM
      rw [hAnySlot64 mSlot hm8 OrdOff.marketId (by decide), hO8] at hMidM
      rw [hAnySlot8 mSlot hm8 OrdOff.makerIsBuy (by decide), hO0, hO1] at hSideM
      rw [hAnySlot64 mSlot hm8 OrdOff.remainingQty (by decide)] at hFLeM
      rw [hAnySlot64 mSlot hm8 OrdOff.limitPrice (by decide),
          hAnySlot8 mSlot hm8 OrdOff.makerIsBuy (by decide)] at hMLM
      rw [hAnySlot8 mSlot hm8 OrdOff.orderType (by decide)] at hLatM
      have hDropS : SlotStepDrop d s post mSlot (post.readU64 (d + (qOff + 8))).toNat := by
        unfold SlotStepDrop at hDropM ⊢
        dsimp only at hDropM ⊢
        rw [hAnySlot8 mSlot hm8 OrdOff.ocoLink (by decide)] at hDropM
        have hDecEq :
            (if (s.readU8 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.ocoLink)).toNat < 8 ∧
                (s.readU8 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.ocoLink)).toNat ≠ mSlot then
              (mid.readU64 (orderPtrAt d (UInt64.ofNat (s.readU8 (orderPtrAt d (UInt64.ofNat mSlot) +
                OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat -
              (post.readU64 (orderPtrAt d (UInt64.ofNat (s.readU8 (orderPtrAt d (UInt64.ofNat mSlot) +
                OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat
            else 0) =
            (if (s.readU8 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.ocoLink)).toNat < 8 ∧
                (s.readU8 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.ocoLink)).toNat ≠ mSlot then
              (s.readU64 (orderPtrAt d (UInt64.ofNat (s.readU8 (orderPtrAt d (UInt64.ofNat mSlot) +
                OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat -
              (post.readU64 (orderPtrAt d (UInt64.ofNat (s.readU8 (orderPtrAt d (UInt64.ofNat mSlot) +
                OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat
            else 0) := by
          split
          · rename_i hC
            rw [hAnySlot64 _ hC.1 OrdOff.remainingQty (by decide)]
          · rfl
        rw [hDecEq] at hDropM
        obtain ⟨hLe, hProv, hEq⟩ := hDropM
        refine ⟨hLe, ?_, fun k hk => ?_⟩
        · intro hPos
          obtain ⟨hLt, hNe, hOco, hMidEq⟩ := hProv hPos
          rw [hAnySlot64 _ hLt OrdOff.marketId (by decide),
              hAnySlot64 mSlot hm8 OrdOff.marketId (by decide)] at hMidEq
          exact ⟨hLt, hNe, hOco, hMidEq⟩
        · have h := hEq k hk
          rwa [hAnySlot64 k hk OrdOff.remainingQty (by decide)] at h
      unfold TryLegElig at hEligM ⊢
      dsimp only at hEligM ⊢
      rw [hO0, hO2, hO24, hO32, hO40,
          hAnySlot8 mSlot hm8 OrdOff.orderType (by decide),
          hAnySlot8 mSlot hm8 OrdOff.makerIsBuy (by decide),
          hAnySlot8 mSlot hm8 OrdOff.flags (by decide),
          hAnySlot64 mSlot hm8 OrdOff.limitPrice (by decide),
          hAnySlot64 mSlot hm8 OrdOff.triggerPrice (by decide),
          hAnySlot64 mSlot hm8 OrdOff.expirySlot (by decide),
          hAnySlot64 mSlot hm8 OrdOff.paramA (by decide),
          hAnySlot64 mSlot hm8 OrdOff.lastFillSlot (by decide)] at hEligM
      exact ⟨hInv0.trans hInvM, mSlot, hm8, hActM, hMidM, hSideM, hFLeM, hMLM, hLatM, hDropS,
        hNM0.trans hNMM, hEligM⟩
  | case2 i hi =>
    intro s post _ _ hRun
    rw [scanAndFillSlotLoop] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    cases hRun

private theorem foldl_range_add_succ_left (f : Nat → Nat) (len : Nat) :
    (List.range (len + 1)).foldl (fun acc j => acc + f j) 0 =
      f 0 + (List.range len).foldl (fun acc j => acc + f (j + 1)) 0 := by
  induction len generalizing f with
  | zero => simp
  | succ m ih =>
    have hL : (List.range (m + 1 + 1)).foldl (fun acc j => acc + f j) 0 =
        (List.range (m + 1)).foldl (fun acc j => acc + f j) 0 + f (m + 1) := by
      rw [List.range_succ, List.foldl_append]
      simp
    have hR : (List.range (m + 1)).foldl (fun acc j => acc + f (j + 1)) 0 =
        (List.range m).foldl (fun acc j => acc + f (j + 1)) 0 + f (m + 1) := by
      rw [List.range_succ, List.foldl_append]
      simp
    rw [hL, hR, ih f]
    omega

private theorem foldl_range_add_split (n : Nat) (f g : Nat → Nat) :
    (List.range n).foldl (fun acc i => acc + (f i + g i)) 0 =
      (List.range n).foldl (fun acc i => acc + f i) 0 +
      (List.range n).foldl (fun acc i => acc + g i) 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    omega

private theorem foldl_range_zero (n : Nat) :
    (List.range n).foldl (fun acc _ => acc + 0) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero]
    exact ih

private theorem foldl_range_ite_singleton (n k v : Nat) (hk : k < n) :
    (List.range n).foldl (fun acc i => acc + if i = k then v else 0) 0 = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hEq : m = k
    · subst hEq
      have hZ : (List.range m).foldl (fun acc i => acc + if i = m then v else 0) 0 =
          (List.range m).foldl (fun acc _ => acc + 0) 0 :=
        foldl_range_add_eq fun i hi => by
          have : i ≠ m := by omega
          simp [this]
      rw [hZ, foldl_range_zero]
      simp
    · have hLt : k < m := by omega
      rw [ih hLt]
      simp [hEq]

private theorem foldl_range_ite_singleton_le (n k v : Nat) :
    (List.range n).foldl (fun acc i => acc + if i = k then v else 0) 0 ≤ v := by
  by_cases hk : k < n
  · rw [foldl_range_ite_singleton n k v hk]
    exact Nat.le_refl _
  · have hZ : (List.range n).foldl (fun acc i => acc + if i = k then v else 0) 0 =
        (List.range n).foldl (fun acc _ => acc + 0) 0 :=
      foldl_range_add_eq fun i hi => by
        have : i ≠ k := by omega
        simp [this]
    rw [hZ, foldl_range_zero]
    exact Nat.zero_le _

def legFillsSum (d : Ptr) (s : SvmState) (lo len : Nat) : Nat :=
  (List.range len).foldl
    (fun acc j =>
      let qOff := BookOff.quotesBase + UInt64.ofNat (lo + j) * 16
      acc + (s.readU64 (d + (qOff + 8))).toNat) 0

def slotFillRange (d : Ptr) (s : SvmState) (lo len : Nat) (slotOf : Nat → Nat) (idx : Nat) : Nat :=
  (List.range len).foldl
    (fun acc j =>
      acc + if slotOf (lo + j) = idx then
        (s.readU64 (d + (BookOff.quotesBase + UInt64.ofNat (lo + j) * 16 + 8))).toNat
      else 0) 0

private theorem legFillsSum_succ_left (d : Ptr) (s : SvmState) (lo len : Nat) :
    legFillsSum d s lo (len + 1) =
      (s.readU64 (d + (BookOff.quotesBase + UInt64.ofNat lo * 16 + 8))).toNat +
      legFillsSum d s (lo + 1) len := by
  unfold legFillsSum
  have h := foldl_range_add_succ_left
    (fun j => (s.readU64 (d + (BookOff.quotesBase + UInt64.ofNat (lo + j) * 16 + 8))).toNat) len
  simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using h

private theorem slotFillRange_succ_left (d : Ptr) (s : SvmState) (lo len : Nat)
    (slotOf : Nat → Nat) (idx : Nat) :
    slotFillRange d s lo (len + 1) slotOf idx =
      (if slotOf lo = idx then
        (s.readU64 (d + (BookOff.quotesBase + UInt64.ofNat lo * 16 + 8))).toNat else 0) +
      slotFillRange d s (lo + 1) len slotOf idx := by
  unfold slotFillRange
  have h := foldl_range_add_succ_left
    (fun j => if slotOf (lo + j) = idx then
      (s.readU64 (d + (BookOff.quotesBase + UInt64.ofNat (lo + j) * 16 + 8))).toNat else 0) len
  simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using h

private theorem fillBatch_preserves_quote {d ixPtr : Ptr} {curSlot k j : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64) (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hk : k.toNat ≤ 8) :
    ∀ {r : UInt64} {a b : SvmState},
      j < r → 192 * (k.toNat - r.toNat) ≤ a.stackSp.toNat → a.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      fillBatchOffersLoop d ixPtr curSlot r k a = .ok () b →
      ∀ x : Ptr, inSpanNat (d + (BookOff.quotesBase + j * 16)) 16 x → b.mem x = a.mem x := by
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  intro r
  induction r using fillBatchOffersLoop.induct ixPtr k with
  | case1 r hr ihr =>
    intro a b hjr haLo haHi hR x hx
    rw [fillBatchOffersLoop, dite_eq_left hr] at hR
    obtain ⟨_, _, h1, hR⟩ := step_bind hR
    cases h1
    obtain ⟨_, _, h2, hR⟩ := step_bind hR
    cases h2
    obtain ⟨_, _, h3, hR⟩ := step_bind hR
    cases h3
    obtain ⟨_, sR, hReq, hR⟩ := step_bind hR
    rw [ReadOnly.require _ _ hReq] at hR
    obtain ⟨_, mid, hScan, hRest⟩ := step_bind hR
    have hrK : r.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hr
    have ⟨hFr, hSt⟩ := of_act (scan_Foot (d := d) (o := ixPtr + 32 + r * 48)
      (qOff := BookOff.quotesBase + r * 16) (c := curSlot) 0) (by
        change 24 * (8 - 0) ≤ _
        omega) hScan
    have hrn : r.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hr) hk
    have hjn : j.toNat < r.toNat := UInt64.lt_iff_toNat_lt.mp hjr
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hR1 : (r + 1).toNat = r.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by
        rw [h1n]
        omega), h1n]
    have hRestEq := ihr (UInt64.lt_iff_toNat_lt.mpr (by omega))
      (by
        have := hSt.1
        omega) (Nat.le_trans hSt.2 haHi) hRest x hx
    have hScanEq : mid.mem x = a.mem x := by
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have hB16 : BookOff.quotesBase.toNat = 16 := rfl
      have hMJ : (j * 16).toNat = j.toNat * 16 := MathAuto.toNat_mul_eq (by
        rw [h16]
        omega)
      have hMR : (r * 16).toNat = r.toNat * 16 := MathAuto.toNat_mul_eq (by
        rw [h16]
        omega)
      have hQJ : (BookOff.quotesBase + j * 16).toNat = 16 + j.toNat * 16 := by
        rw [u64_add_toNat_noWrap (by
          rw [hB16, hMJ]
          omega), hB16, hMJ]
      have hQR : (BookOff.quotesBase + r * 16).toNat = 16 + r.toNat * 16 := by
        rw [u64_add_toNat_noWrap (by
          rw [hB16, hMR]
          omega), hB16, hMR]
      have hDQJ : (d + (BookOff.quotesBase + j * 16)).toNat = d.toNat + 16 + j.toNat * 16 := by
        rw [u64_add_toNat_noWrap (by omega), hQJ]
        omega
      have hDQR : (d + (BookOff.quotesBase + r * 16)).toNat = d.toNat + 16 + r.toNat * 16 := by
        rw [u64_add_toNat_noWrap (by omega), hQR]
        omega
      have hD256 : (d + 256).toNat = d.toNat + 256 := u64_add_toNat_noWrap (by
        have : (256 : UInt64).toNat = 256 := rfl
        omega)
      obtain ⟨hx1, hx2⟩ := hx
      apply hFr.mem
      intro hBad
      rcases hBad with hLt | hIn
      · omega
      · rcases hIn with hQ | hO
        · have ⟨h1', h2'⟩ := rec_imp_inSpanNat (by omega) hQ
          omega
        · have ⟨h1', h2'⟩ := rec_imp_inSpanNat (by omega) hO
          omega
    exact hRestEq.trans hScanEq
  | case2 r hr =>
    intro a b _ _ _ hR _ _
    rw [fillBatchOffersLoop, dite_eq_right hr] at hR
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hR
    rfl

theorem fillBatchOffersLoop_books {d ixPtr : Ptr} {curSlot k : UInt64}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat)
    (hk : k.toNat ≤ 8)
    (_hIxA : ACC_MEM_LO.toNat ≤ ixPtr.toNat)
    (hIxDisj : d.toNat + 896 ≤ ixPtr.toNat)
    (hIxFits : ixPtr.toNat + 32 + k.toNat * 48 ≤ 2 ^ 64) :
    ∀ {i : UInt64} {s post : SvmState},
    i ≤ k →
    192 * (k.toNat - i.toNat) ≤ s.stackSp.toNat →
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    fillBatchOffersLoop d ixPtr curSlot i k s = .ok () post →
    ∃ slotOf : Nat → Nat,
      SlotInvariants d s post ∧
      (∀ j : UInt64, i ≤ j → j < k →
        let o := ixPtr + 32 + j * 48
        let mode := s.readU8 o
        let side := s.readU8 (o + 1)
        let tb := (mode != 1 && side != 0) || (mode == 1 && side == 0)
        let execP := post.readU64 (d + (BookOff.quotesBase + j * 16))
        let fillQ := post.readU64 (d + ((BookOff.quotesBase + j * 16) + 8))
        let mSlot := slotOf j.toNat
        mSlot < 8 ∧
        let op := orderPtrAt d (UInt64.ofNat mSlot)
        s.readU8 (op + OrdOff.active) ≠ 0 ∧
        s.readU64 (op + OrdOff.marketId) = s.readU64 (o + 8) ∧
        ((s.readU8 (op + OrdOff.makerIsBuy) != 0) = !tb) ∧
        fillQ ≤ s.readU64 (op + OrdOff.remainingQty) ∧
        (s.readU64 (op + OrdOff.limitPrice) ≠ 0 →
          (s.readU8 (op + OrdOff.makerIsBuy) ≠ 0 → execP ≤ s.readU64 (op + OrdOff.limitPrice)) ∧
          (s.readU8 (op + OrdOff.makerIsBuy) = 0 → s.readU64 (op + OrdOff.limitPrice) ≤ execP)) ∧
        ((s.readU8 (op + OrdOff.orderType) = OrdType.stopLoss ∨
          s.readU8 (op + OrdOff.orderType) = OrdType.takeProfit ∨
          s.readU8 (op + OrdOff.orderType) = OrdType.trailingStop) →
          0 < post.readU64 (op + OrdOff.remainingQty) →
          (post.readU8 (op + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0) ∧
        BatchLegElig d ixPtr curSlot i slotOf j s post) ∧
      (∀ idx, idx < 8 →
        let p := orderPtrAt d (UInt64.ofNat idx)
        slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf idx ≤
          (s.readU64 (p + OrdOff.remainingQty)).toNat -
          (post.readU64 (p + OrdOff.remainingQty)).toNat) ∧
      (List.range 8).foldl
        (fun acc idx => acc + slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf idx) 0 =
        legFillsSum d post i.toNat (k.toNat - i.toNat) ∧
      (List.range 8).foldl
        (fun acc idx =>
          let p := orderPtrAt d (UInt64.ofNat idx)
          acc + (((s.readU64 (p + OrdOff.remainingQty)).toNat -
                  (post.readU64 (p + OrdOff.remainingQty)).toNat) -
                 slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf idx)) 0 ≤
        legFillsSum d post i.toNat (k.toNat - i.toNat) ∧
      (∀ idx, idx < 8 →
        let p := orderPtrAt d (UInt64.ofNat idx)
        0 < ((s.readU64 (p + OrdOff.remainingQty)).toNat -
             (post.readU64 (p + OrdOff.remainingQty)).toNat) -
            slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf idx →
        ∃ m, m < 8 ∧ m ≠ idx ∧
          0 < slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf m ∧
          (s.readU8 (orderPtrAt d (UInt64.ofNat m) + OrdOff.ocoLink)).toNat = idx ∧
          s.readU64 (orderPtrAt d (UInt64.ofNat m) + OrdOff.marketId) =
            s.readU64 (p + OrdOff.marketId)) := by
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hkLe : k ≤ MAX_LEGS := UInt64.le_iff_toNat_le.mpr hk
  intro i
  induction i using fillBatchOffersLoop.induct ixPtr k with
  | case1 i hi ih =>
    intro s post hik hSpLo hSpHi hRun
    rw [fillBatchOffersLoop, dite_eq_left hi] at hRun
    have hi8 : i.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hi) hk
    have hiK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hi
    obtain ⟨_, _, h1, hRun⟩ := step_bind hRun
    cases h1
    obtain ⟨_, _, h2, hRun⟩ := step_bind hRun
    cases h2
    obtain ⟨_, _, h3, hRun⟩ := step_bind hRun
    cases h3
    obtain ⟨_, sR, hR, hRun⟩ := step_bind hRun
    have hSR := ReadOnly.require _ _ hR
    rw [hSR] at hRun
    obtain ⟨_, mid, hScan, hTail⟩ := step_bind hRun
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hMul16 : (i * 16).toNat = i.toNat * 16 := MathAuto.toNat_mul_eq (by
      rw [h16]
      omega)
    have hQOff : (BookOff.quotesBase + i * 16).toNat = 16 + i.toNat * 16 := by
      have hB16 : BookOff.quotesBase.toNat = 16 := rfl
      rw [u64_add_toNat_noWrap (by
        rw [hB16, hMul16]
        omega), hB16, hMul16]
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have hIx32 : (ixPtr + 32).toNat = ixPtr.toNat + 32 := u64_add_toNat_noWrap (by
      rw [h32]
      omega)
    have hMul48 : (i * 48).toNat = i.toNat * 48 := MathAuto.toNat_mul_eq (by
      rw [h48]
      omega)
    have hOToNat : (ixPtr + 32 + i * 48).toNat = ixPtr.toNat + 32 + i.toNat * 48 := by
      have hLe : (i.toNat + 1) * 48 ≤ k.toNat * 48 := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hiK)
      rw [u64_add_toNat_noWrap (by
        rw [hIx32, hMul48]
        omega), hIx32, hMul48]
    have hOFit : (ixPtr + 32 + i * 48).toNat + 48 ≤ 2 ^ 64 := by
      have hLe : (i.toNat + 1) * 48 ≤ k.toNat * 48 := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hiK)
      rw [hOToNat]
      omega
    obtain ⟨hInvS, mSlotI, hmI8, hActI, hMidI, hSideI, hFLeI, hMLI, hLatI, hDropS, hNMI, hEligI⟩ :=
      scanAndFillSlotLoop_books hd hAcc (by omega) (by omega) (by omega) hOFit
        (slotIdx := 0) (by
          change 24 * (8 - 0) ≤ _
          omega) hSpHi hScan
    have ⟨hFrScan, hStScan⟩ := of_act (scan_Foot (d := d) (o := ixPtr + 32 + i * 48)
      (qOff := BookOff.quotesBase + i * 16) (c := curSlot) 0) (by
        change 24 * (8 - 0) ≤ _
        omega) hScan
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hI1 : (i + 1).toNat = i.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by
        rw [h1n]
        omega), h1n]
    obtain ⟨slotOfT, hInvT, hLegsT, hFillLeT, hSumEqT, hOcoLeT, hProvT⟩ :=
      ih (UInt64.le_iff_toNat_le.mpr (by omega))
        (by
          have := hStScan.1
          omega) (Nat.le_trans hStScan.2 hSpHi) hTail
    have hQPresI : ∀ (off : UInt64), off.toNat + 8 ≤ 16 →
        post.readU64 (d + (BookOff.quotesBase + i * 16 + off)) =
        mid.readU64 (d + (BookOff.quotesBase + i * 16 + off)) := by
      intro off hoff
      apply readU64_eq_of_mem_eq
      intro m hm
      have hQO : (BookOff.quotesBase + i * 16 + off).toNat = 16 + i.toNat * 16 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hQOff]
      have hDQ : (d + (BookOff.quotesBase + i * 16)).toNat = d.toNat + 16 + i.toNat * 16 := by
        rw [u64_add_toNat_noWrap (by omega), hQOff]
        omega
      have hBase : (d + (BookOff.quotesBase + i * 16 + off)).toNat =
          d.toNat + 16 + i.toNat * 16 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hQO]
        omega
      have hX := u64_add_ofNat_toNat_noWrap (a := d + (BookOff.quotesBase + i * 16 + off))
        (k := m) (by omega)
      exact fillBatch_preserves_quote (j := i) hd hAcc hk (UInt64.lt_iff_toNat_lt.mpr (by omega))
        (by
          have := hStScan.1
          omega) (Nat.le_trans hStScan.2 hSpHi) hTail _ ⟨by omega, by omega⟩
    have hExecIEq : post.readU64 (d + (BookOff.quotesBase + i * 16)) =
        mid.readU64 (d + (BookOff.quotesBase + i * 16)) := by
      simpa [UInt64.add_zero] using hQPresI 0 (by decide)
    have hFillIEq : post.readU64 (d + ((BookOff.quotesBase + i * 16) + 8)) =
        mid.readU64 (d + ((BookOff.quotesBase + i * 16) + 8)) := hQPresI 8 (by decide)
    let slotOf : Nat → Nat := fun j => if j = i.toNat then mSlotI else slotOfT j
    have hIEq : UInt64.ofNat i.toNat = i := by
      apply UInt64.toNat_inj.mp
      exact u64_ofNat_small_toNat i.toNat_lt
    have hLen : k.toNat - i.toNat = (k.toNat - (i + 1).toNat) + 1 := by omega
    let fillI := (mid.readU64 (d + ((BookOff.quotesBase + i * 16) + 8))).toNat
    have hRangeEq : ∀ idx,
        slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf idx =
          (if idx = mSlotI then fillI else 0) +
          slotFillRange d post (i + 1).toNat (k.toNat - (i + 1).toNat) slotOfT idx := by
      intro idx
      rw [hLen, slotFillRange_succ_left]
      have hHead : (if slotOf i.toNat = idx then
          (post.readU64 (d + (BookOff.quotesBase + UInt64.ofNat i.toNat * 16 + 8))).toNat else 0) =
          if idx = mSlotI then fillI else 0 := by
        dsimp only [slotOf, fillI]
        simp only [↓reduceIte, hIEq, hFillIEq]
        by_cases hE : idx = mSlotI
        · simp [hE]
        · have hNe : mSlotI ≠ idx := fun h => hE h.symm
          simp [hE, hNe]
      have hTailEq : slotFillRange d post (i.toNat + 1) (k.toNat - (i + 1).toNat) slotOf idx =
          slotFillRange d post (i + 1).toNat (k.toNat - (i + 1).toNat) slotOfT idx := by
        rw [hI1]
        unfold slotFillRange
        refine foldl_range_add_eq fun t _ => ?_
        dsimp only [slotOf]
        have hNe : i.toNat + 1 + t ≠ i.toNat := by omega
        simp [hNe]
      rw [hHead, hTailEq]
    let oSlI := (s.readU8 (orderPtrAt d (UInt64.ofNat mSlotI) + OrdOff.ocoLink)).toNat
    let oDecI :=
      if oSlI < 8 ∧ oSlI ≠ mSlotI then
        (s.readU64 (orderPtrAt d (UInt64.ofNat oSlI) + OrdOff.remainingQty)).toNat -
        (mid.readU64 (orderPtrAt d (UInt64.ofNat oSlI) + OrdOff.remainingQty)).toNat
      else 0
    have hDropS' :
        oDecI ≤ fillI ∧
        (0 < oDecI → oSlI < 8 ∧ oSlI ≠ mSlotI ∧
          (s.readU8 (orderPtrAt d (UInt64.ofNat mSlotI) + OrdOff.ocoLink)).toNat = oSlI ∧
          s.readU64 (orderPtrAt d (UInt64.ofNat oSlI) + OrdOff.marketId) =
            s.readU64 (orderPtrAt d (UInt64.ofNat mSlotI) + OrdOff.marketId)) ∧
        ∀ idx, idx < 8 →
          let p := orderPtrAt d (UInt64.ofNat idx)
          (s.readU64 (p + OrdOff.remainingQty)).toNat - (mid.readU64 (p + OrdOff.remainingQty)).toNat =
            (if idx = mSlotI then fillI else 0) + (if idx = oSlI then oDecI else 0) := hDropS
    obtain ⟨hOLeI, hOProvI, hODropI⟩ := hDropS'
    have hPerSlot : ∀ idx, idx < 8 →
        let p := orderPtrAt d (UInt64.ofNat idx)
        slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf idx ≤
          (s.readU64 (p + OrdOff.remainingQty)).toNat -
          (post.readU64 (p + OrdOff.remainingQty)).toNat ∧
        ((s.readU64 (p + OrdOff.remainingQty)).toNat -
         (post.readU64 (p + OrdOff.remainingQty)).toNat) -
          slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf idx =
          (if idx = oSlI then oDecI else 0) +
          (((mid.readU64 (p + OrdOff.remainingQty)).toNat -
            (post.readU64 (p + OrdOff.remainingQty)).toNat) -
           slotFillRange d post (i + 1).toNat (k.toNat - (i + 1).toNat) slotOfT idx) := by
      intro idx hidx
      have hLeS := UInt64.le_iff_toNat_le.mp (hInvS idx hidx).2.2.2.2.2.2.2.2.1
      have hLeT := UInt64.le_iff_toNat_le.mp (hInvT idx hidx).2.2.2.2.2.2.2.2.1
      have hD1 := hODropI idx hidx
      have hFT := hFillLeT idx hidx
      have hR := hRangeEq idx
      dsimp only [fillI] at hD1 hFT hR ⊢
      omega
    have hLegSplit : legFillsSum d post i.toNat (k.toNat - i.toNat) =
        fillI + legFillsSum d post (i + 1).toNat (k.toNat - (i + 1).toNat) := by
      rw [hLen, legFillsSum_succ_left, hIEq, hFillIEq, hI1]
    refine ⟨slotOf, hInvS.trans hInvT, ?_, fun idx hidx => (hPerSlot idx hidx).1, ?_, ?_, ?_⟩
    · intro j hij hjk
      by_cases hEq : j = i
      · subst hEq
        dsimp only [slotOf]
        simp only [↓reduceIte, hExecIEq, hFillIEq]
        refine ⟨hmI8, hActI, hMidI, hSideI, hFLeI, hMLI, ?_, ?_⟩
        · intro hOt hPostPos
          have hSlot := hInvT mSlotI hmI8
          have hMidPos : 0 < mid.readU64 (orderPtrAt d (UInt64.ofNat mSlotI) + OrdOff.remainingQty) :=
            UInt64.lt_of_lt_of_le hPostPos hSlot.2.2.2.2.2.2.2.2.1
          exact hSlot.2.2.2.2.2.2.2.2.2.2.2.1 (hLatI hOt hMidPos)
        · unfold BatchLegElig
          dsimp only [slotOf]
          simp only [↓reduceIte, hExecIEq, hFillIEq]
          obtain ⟨e1, e2, e3, e4, e5, eFok, e7, e8, e9, e10, _⟩ := hEligI
          refine ⟨e1, e2, e3, e4, e5, ?_, e7, e8, ?_, ?_⟩
          · intro hF
            obtain ⟨hNonTw, hTw⟩ := eFok hF
            refine ⟨fun hNeTw => ⟨fok_rem_zero_monotone hmI8 hInvT (hNonTw hNeTw),
              fun _ hlo hlt => absurd hlt (Nat.not_lt.mpr hlo)⟩, fun hEqTw => ?_⟩
            rcases hTw hEqTw with hZ | hFq
            · exact Or.inl (fok_rem_zero_monotone hmI8 hInvT hZ)
            · exact Or.inr hFq
          · intro hOt
            obtain ⟨hTrNz, hTrig⟩ := e9 hOt
            refine ⟨hTrNz, ?_⟩
            rcases hTrig with hLat | hFire
            · exact Or.inl hLat
            · right
              refine ⟨j.toNat, Nat.le_refl _, Nat.le_refl _, by simp, ?_⟩
              simpa only [hIEq] using hFire
          · intro hTw
            obtain ⟨t1, t2, t3, _⟩ := e10 hTw
            exact ⟨t1, t2, t3, fun _ _ _ hlo hlt => absurd hlt (Nat.not_lt.mpr hlo)⟩
      · have hij' : i + 1 ≤ j := by
          have h1' := UInt64.le_iff_toNat_le.mp hij
          have hne : j.toNat ≠ i.toNat := fun e => hEq (UInt64.toNat_inj.mp e)
          exact UInt64.le_iff_toNat_le.mpr (by omega)
        have hJNe : j.toNat ≠ i.toNat := fun e => hEq (UInt64.toNat_inj.mp e)
        obtain ⟨hmJ8, hActJ, hMidJ, hSideJ, hFLeJ, hMLJ, hLatJ, hEligJ⟩ := hLegsT j hij' hjk
        have hSlotS := hInvS (slotOfT j.toNat) hmJ8
        have hIxOut (x : Ptr) (hx : d.toNat + 896 ≤ x.toNat) : mid.mem x = s.mem x := by
          apply hFrScan.mem
          intro hBad
          rcases hBad with hLt | hIn
          · omega
          · rcases hIn with hQ | hO
            · have hD := u64_add_toNat_noWrap (a := d) (b := BookOff.quotesBase + i * 16) (by omega)
              have ⟨h1', h2'⟩ := rec_imp_inSpanNat (by omega) hQ
              omega
            · have hD256 : (d + 256).toNat = d.toNat + 256 := u64_add_toNat_noWrap (by
                have : (256 : UInt64).toNat = 256 := rfl
                omega)
              have ⟨h1', h2'⟩ := rec_imp_inSpanNat (by omega) hO
              omega
        have hIxPresAny : ∀ (l : UInt64), l < k → ∀ (off : UInt64), off.toNat + 8 ≤ 48 →
            mid.readU8 (ixPtr + 32 + l * 48 + off) = s.readU8 (ixPtr + 32 + l * 48 + off) ∧
            mid.readU64 (ixPtr + 32 + l * 48 + off) = s.readU64 (ixPtr + 32 + l * 48 + off) := by
          intro l hlk off hoff
          have hLn := UInt64.lt_iff_toNat_lt.mp hlk
          have hMulL : (l * 48).toNat = l.toNat * 48 := MathAuto.toNat_mul_eq (by
            rw [h48]
            omega)
          have hLeL : (l.toNat + 1) * 48 ≤ k.toNat * 48 := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hLn)
          have hBaseL : (ixPtr + 32 + l * 48).toNat = ixPtr.toNat + 32 + l.toNat * 48 := by
            rw [u64_add_toNat_noWrap (by
              rw [hIx32, hMulL]
              omega), hIx32, hMulL]
          have hOffL : (ixPtr + 32 + l * 48 + off).toNat = ixPtr.toNat + 32 + l.toNat * 48 + off.toNat := by
            rw [u64_add_toNat_noWrap (by omega), hBaseL]
          refine ⟨hIxOut _ (by omega), ?_⟩
          apply readU64_eq_of_mem_eq
          intro m hm
          have hX := u64_add_ofNat_toNat_noWrap (a := ixPtr + 32 + l * 48 + off) (k := m) (by omega)
          exact hIxOut _ (by omega)
        have hIx0 : mid.readU8 (ixPtr + 32 + j * 48) = s.readU8 (ixPtr + 32 + j * 48) := by
          simpa [UInt64.add_zero] using (hIxPresAny j hjk 0 (by decide)).1
        have hIx1 := (hIxPresAny j hjk 1 (by decide)).1
        have hIx2 := (hIxPresAny j hjk 2 (by decide)).1
        have hIx8 := (hIxPresAny j hjk 8 (by decide)).2
        have hIx24 := (hIxPresAny j hjk 24 (by decide)).2
        have hIx32' := (hIxPresAny j hjk 32 (by decide)).2
        have hIx40 := (hIxPresAny j hjk 40 (by decide)).2
        dsimp only [slotOf] at hMidJ hSideJ ⊢
        simp only [hJNe, ↓reduceIte]
        rw [hIx8] at hMidJ
        rw [hIx0, hIx1] at hSideJ
        refine ⟨hmJ8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hA0
          exact hActJ (hSlotS.2.2.2.2.2.2.2.2.2.1 hA0)
        · exact hSlotS.2.2.1.symm.trans hMidJ
        · rw [← hSlotS.2.1]
          exact hSideJ
        · exact UInt64.le_trans hFLeJ hSlotS.2.2.2.2.2.2.2.2.1
        · rw [← hSlotS.2.2.2.1, ← hSlotS.2.1]
          exact hMLJ
        · rw [← hSlotS.1]
          exact hLatJ
        · unfold BatchLegElig at hEligJ ⊢
          dsimp only [slotOf] at hEligJ ⊢
          simp only [hJNe, ↓reduceIte]
          have hFlRo := u8_and_mask_eq (m := OrdFlag.reduceOnly) hSlotS.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
          have hFlPR := u8_and_mask_eq (m := OrdFlag.pauseOnRamp) hSlotS.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
          have hFlPO := u8_and_mask_eq (m := OrdFlag.postOnly) hSlotS.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
          have hFlFok := u8_and_mask_eq (m := OrdFlag.fillOrKill) hSlotS.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
          rw [hIx0, hIx2, hIx24, hIx32', hIx40, hSlotS.1, hSlotS.2.1, hSlotS.2.2.2.1,
              hSlotS.2.2.2.2.1, hSlotS.2.2.2.2.2.1, hSlotS.2.2.2.2.2.2.1,
              hFlRo, hFlPR, hFlPO, hFlFok] at hEligJ
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hEligJ
          have hILtJ : i.toNat < j.toNat := by
            have := UInt64.le_iff_toNat_le.mp hij'
            omega
          refine ⟨e1, e2, e3, e4, e5, ?_, e7, e8, ?_, ?_⟩
          · intro hF
            obtain ⟨hNonTw, hTw⟩ := e6 hF
            refine ⟨fun hNeTw => ?_, hTw⟩
            obtain ⟨hRemZ, hTailUniq⟩ := hNonTw hNeTw
            have hNeSlot : slotOfT j.toNat ≠ mSlotI := by
              intro hSame
              obtain ⟨_, _, _, _, _, eFokI, _, _, _, _, eFillPosI⟩ := hEligI
              rw [← hSame] at eFokI hFLeI
              have hMidRemZ := (eFokI hF).1 hNeTw
              have hActZ := fok_nonTwap_deactivates hmJ8 hInvS eFillPosI hFLeI hMidRemZ
              exact hActJ hActZ
            exact ⟨hRemZ, fok_nonTwap_unique_step hILtJ hNeSlot (fun j' hlo hlt => hTailUniq j' (by omega) hlt)⟩
          · intro hOt
            obtain ⟨hTrNz, hTrig⟩ := e9 hOt
            refine ⟨hTrNz, ?_⟩
            by_cases hSameSlot : slotOfT j.toNat = mSlotI
            · obtain ⟨_, _, _, _, _, _, _, _, hEligI9, _, _⟩ := hEligI
              rw [← hSameSlot] at hEligI9
              obtain ⟨_, hTrigI⟩ := hEligI9 hOt
              rcases hTrigI with hLatI' | hFireI
              · exact Or.inl hLatI'
              · right
                have hILeJ : i.toNat ≤ j.toNat := UInt64.le_iff_toNat_le.mp hij
                refine ⟨i.toNat, Nat.le_refl _, hILeJ, by simp [hSameSlot], ?_⟩
                simpa only [hIEq] using hFireI
            · have hFlEq := (hNMI (slotOfT j.toNat) hmJ8 hSameSlot).1
              rcases hTrig with hLatM | ⟨j', hjLo, hjHi, hjSl, hFireM⟩
              · rw [hFlEq] at hLatM
                exact Or.inl hLatM
              · right
                have hj'Ne : j' ≠ i.toNat := by omega
                have hj'LtK : UInt64.ofNat j' < k := UInt64.lt_iff_toNat_lt.mpr (by
                  have hJn := UInt64.lt_iff_toNat_lt.mp hjk
                  rw [u64_ofNat_small_toNat (by omega)]
                  omega)
                have hMP' := (hIxPresAny (UInt64.ofNat j') hj'LtK 32 (by decide)).2
                rw [hMP'] at hFireM
                exact ⟨j', by omega, hjHi, by simp [hj'Ne, hjSl], hFireM⟩
          · intro hTw
            obtain ⟨hTpNz, hFqLe, hReadyM, hTailTw⟩ := e10 hTw
            refine ⟨hTpNz, hFqLe, ?_, ?_⟩
            · by_cases hSameSlot : slotOfT j.toNat = mSlotI
              · obtain ⟨_, _, _, _, _, _, _, _, _, hEligI10, _⟩ := hEligI
                rw [← hSameSlot] at hEligI10
                exact (hEligI10 hTw).2.2.1
              · have hLsEq := (hNMI (slotOfT j.toNat) hmJ8 hSameSlot).2
                rwa [hLsEq] at hReadyM
            · intro hInt hCur
              refine twap_unique_step hILtJ hInt hCur hReadyM ?_
                (fun j' hlo hlt => hTailTw hInt hCur j' (by omega) hlt)
              intro hSame
              obtain ⟨_, _, _, _, _, _, _, _, _, hEligI10, _⟩ := hEligI
              rw [← hSame] at hEligI10
              exact (hEligI10 hTw).2.2.2
    · have hS1 : (List.range 8).foldl
          (fun acc idx => acc + slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf idx) 0 =
          (List.range 8).foldl (fun acc idx =>
            acc + ((if idx = mSlotI then fillI else 0) +
              slotFillRange d post (i + 1).toNat (k.toNat - (i + 1).toNat) slotOfT idx)) 0 :=
        foldl_range_add_eq fun idx _ => hRangeEq idx
      rw [hS1, foldl_range_add_split, foldl_range_ite_singleton 8 mSlotI fillI hmI8, hSumEqT, hLegSplit]
    · have hO1 : (List.range 8).foldl
          (fun acc idx =>
            let p := orderPtrAt d (UInt64.ofNat idx)
            acc + (((s.readU64 (p + OrdOff.remainingQty)).toNat -
                    (post.readU64 (p + OrdOff.remainingQty)).toNat) -
                   slotFillRange d post i.toNat (k.toNat - i.toNat) slotOf idx)) 0 =
          (List.range 8).foldl (fun acc idx =>
            let p := orderPtrAt d (UInt64.ofNat idx)
            acc + ((if idx = oSlI then oDecI else 0) +
              (((mid.readU64 (p + OrdOff.remainingQty)).toNat -
                (post.readU64 (p + OrdOff.remainingQty)).toNat) -
               slotFillRange d post (i + 1).toNat (k.toNat - (i + 1).toNat) slotOfT idx))) 0 :=
        foldl_range_add_eq fun idx hidx => (hPerSlot idx hidx).2
      rw [hO1, foldl_range_add_split, hLegSplit]
      have hS := foldl_range_ite_singleton_le 8 oSlI oDecI
      dsimp only at hOcoLeT
      omega
    · intro idx hidx
      dsimp only
      intro hPos
      have hEq := (hPerSlot idx hidx).2
      rw [hEq] at hPos
      by_cases hIdxEq : idx = oSlI ∧ 0 < oDecI
      · obtain ⟨hE, hDecPos⟩ := hIdxEq
        subst hE
        obtain ⟨_, hNe, hOco, hMidEq⟩ := hOProvI hDecPos
        refine ⟨mSlotI, hmI8, fun h => hNe h.symm, ?_, hOco, hMidEq.symm⟩
        rw [hRangeEq mSlotI]
        simp only [↓reduceIte]
        omega
      · have hIte0 : (if idx = oSlI then oDecI else 0) = 0 := by
          split
          · rename_i hE
            have : ¬ 0 < oDecI := fun hP => hIdxEq ⟨hE, hP⟩
            omega
          · rfl
        have hTPos : 0 < ((mid.readU64 (orderPtrAt d (UInt64.ofNat idx) + OrdOff.remainingQty)).toNat -
            (post.readU64 (orderPtrAt d (UInt64.ofNat idx) + OrdOff.remainingQty)).toNat) -
            slotFillRange d post (i + 1).toNat (k.toNat - (i + 1).toNat) slotOfT idx := by
          rw [hIte0, Nat.zero_add] at hPos
          exact hPos
        obtain ⟨m, hm8, hmNe, hFillM, hOcoM, hMidM⟩ := hProvT idx hidx hTPos
        have hSlotM := hInvS m hm8
        have hSlotIdx := hInvS idx hidx
        have hOco0 : (s.readU8 (orderPtrAt d (UInt64.ofNat m) + OrdOff.ocoLink)).toNat = idx := by
          rcases hSlotM.2.2.2.2.2.2.2.1 with hEqO | hNone
          · rw [hEqO] at hOcoM
            exact hOcoM
          · rw [hNone] at hOcoM
            have h255 : OCO_NONE.toNat = 255 := rfl
            omega
        refine ⟨m, hm8, hmNe, ?_, hOco0, ?_⟩
        · rw [hRangeEq m]
          omega
        · rw [← hSlotM.2.2.1, ← hSlotIdx.2.2.1]
          exact hMidM
  | case2 i hi =>
    intro s post hik _ _ hRun
    rw [fillBatchOffersLoop, dite_eq_right hi] at hRun
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
    have hEqK : i = k := UInt64.le_antisymm hik (UInt64.not_lt.mp hi)
    subst hEqK
    refine ⟨fun _ => 0, SlotInvariants.refl d post,
      fun j hij hjk => absurd (UInt64.lt_of_le_of_lt hij hjk) (UInt64.lt_irrefl _),
      fun _ _ => by simp [slotFillRange],
      by
        simp [slotFillRange, legFillsSum]
        decide,
      by
        simp [slotFillRange, legFillsSum]
        decide,
      fun _ _ h => by simp [slotFillRange] at h⟩

/-! ### 2. `fillOrders_books_svm`: Combined Sysvar + Maker Books Lift for `handleFillOrders` -/

theorem fillOrders_books_svm
    {input : Ptr} {s post : SvmState} {ctx sysvarIx lpPfl : Ptr}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict3 input PErr.aliasedAccounts s =
      .ok (ctx, sysvarIx, lpPfl, ix, progId) s)
    (hOk : handleFillOrders input s = .ok () post)
    (hCtx : ctx.toNat + 88 + 896 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hIxA : ACC_MEM_LO.toNat ≤ ix.ptr.toNat)
    (hIxW : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64)
    (hIxDisj : (dataPtr ctx).toNat + 896 ≤ ix.ptr.toNat)
    (hLo : 1536 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    let d := dataPtr ctx
    let sysLen := s.readU64 (sysvarIx + ABI.accDataLenOffset)
    let sysData := dataPtr sysvarIx
    let numIxs := (s.readU16 sysData).toNat
    let curIdx := (s.readU16 (sysData + (sysLen - 2))).toNat
    let ixStart := (s.readU16 (sysData + (2 + UInt64.ofNat curIdx * 2))).toNat
    let p := sysData + UInt64.ofNat ixStart
    let numAccs := (s.readU16 p).toNat
    let accBytes := numAccs * 33
    let k := (s.readU8 (ix.ptr + 1)).toUInt64
    6 ≤ sysLen.toNat ∧
    curIdx < numIxs ∧ 2 + curIdx * 2 + 2 ≤ sysLen.toNat ∧
    ixStart + 2 ≤ sysLen.toNat ∧
    8 ≤ numAccs ∧ numAccs ≤ 64 ∧
    ixStart + 37 + accBytes ≤ sysLen.toNat ∧
    readPubkey s (p + 3) = readPubkey s (d + BookOff.dex) ∧
    readPubkey s (p + 102) = readPubkey s (keyPtr lpPfl) ∧
    readPubkey s (p + 168) = readPubkey s (keyPtr ctx) ∧
    readPubkey s (p + 2 + UInt64.ofNat accBytes) = readPubkey s (d + BookOff.percolatorProg) ∧
    20 ≤ (s.readU16 (p + (34 + UInt64.ofNat accBytes))).toNat ∧
    s.readU8 (p + (36 + UInt64.ofNat accBytes)) = IxOp.tradeWithMatcher ∧
    SlotInvariants d s post ∧
    ∃ slotOf : Nat → Nat,
      (∀ j : UInt64, j < k →
        let o := ix.ptr + 32 + j * 48
        let mode := s.readU8 o
        let side := s.readU8 (o + 1)
        let tb := (mode != 1 && side != 0) || (mode == 1 && side == 0)
        let execP := post.readU64 (d + (BookOff.quotesBase + j * 16))
        let fillQ := post.readU64 (d + ((BookOff.quotesBase + j * 16) + 8))
        let mSlot := slotOf j.toNat
        mSlot < 8 ∧
        let op := orderPtrAt d (UInt64.ofNat mSlot)
        s.readU8 (op + OrdOff.active) ≠ 0 ∧
        s.readU64 (op + OrdOff.marketId) = s.readU64 (o + 8) ∧
        ((s.readU8 (op + OrdOff.makerIsBuy) != 0) = !tb) ∧
        fillQ ≤ s.readU64 (op + OrdOff.remainingQty) ∧
        (s.readU64 (op + OrdOff.limitPrice) ≠ 0 →
          (s.readU8 (op + OrdOff.makerIsBuy) ≠ 0 → execP ≤ s.readU64 (op + OrdOff.limitPrice)) ∧
          (s.readU8 (op + OrdOff.makerIsBuy) = 0 → s.readU64 (op + OrdOff.limitPrice) ≤ execP)) ∧
        ((s.readU8 (op + OrdOff.orderType) = OrdType.stopLoss ∨
          s.readU8 (op + OrdOff.orderType) = OrdType.takeProfit ∨
          s.readU8 (op + OrdOff.orderType) = OrdType.trailingStop) →
          0 < post.readU64 (op + OrdOff.remainingQty) →
          (post.readU8 (op + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0) ∧
        BatchLegElig d ix.ptr (s.readU64 (ix.ptr + 16)) 0 slotOf j s post) ∧
      (∀ idx, idx < 8 →
        let p := orderPtrAt d (UInt64.ofNat idx)
        slotFillRange d post 0 k.toNat slotOf idx ≤
          (s.readU64 (p + OrdOff.remainingQty)).toNat -
          (post.readU64 (p + OrdOff.remainingQty)).toNat) ∧
      (List.range 8).foldl (fun acc idx => acc + slotFillRange d post 0 k.toNat slotOf idx) 0 =
        legFillsSum d post 0 k.toNat ∧
      (List.range 8).foldl
        (fun acc idx =>
          let p := orderPtrAt d (UInt64.ofNat idx)
          acc + (((s.readU64 (p + OrdOff.remainingQty)).toNat -
                  (post.readU64 (p + OrdOff.remainingQty)).toNat) -
                 slotFillRange d post 0 k.toNat slotOf idx)) 0 ≤
        legFillsSum d post 0 k.toNat ∧
      (∀ idx, idx < 8 →
        let p := orderPtrAt d (UInt64.ofNat idx)
        0 < ((s.readU64 (p + OrdOff.remainingQty)).toNat -
             (post.readU64 (p + OrdOff.remainingQty)).toNat) -
            slotFillRange d post 0 k.toNat slotOf idx →
        ∃ m, m < 8 ∧ m ≠ idx ∧
          0 < slotFillRange d post 0 k.toNat slotOf m ∧
          (s.readU8 (orderPtrAt d (UInt64.ofNat m) + OrdOff.ocoLink)).toNat = idx ∧
          s.readU64 (orderPtrAt d (UInt64.ofNat m) + OrdOff.marketId) =
            s.readU64 (p + OrdOff.marketId)) := by
  let d := dataPtr ctx
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : d.toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  unfold handleFillOrders at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  obtain ⟨_, s1, hCall, hOk⟩ := step_bind hOk
  have hCaller := checkCaller_full_spec hCall
  obtain ⟨hS1, _, hSL6, hCurLt, hCurB, hIx2, hNA8, hNA64, hAccFit,
    hP3, hP102, hP168, hPProg, hTopL, hTopOp⟩ := hCaller
  rw [hS1] at hOk
  svm_symexec hOk
  obtain ⟨_, q, hLoop, hTail⟩ := step_bind hOk
  let k := (s.readU8 (ix.ptr + 1)).toUInt64
  have hKn : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_12.1.2
  have hFits : 32 + k.toNat * 48 ≤ ix.len.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hreq_12.2
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hMul : (k * 48).toNat = k.toNat * 48 := MathAuto.toNat_mul_eq (by
      rw [h48]
      omega)
    rw [u64_add_toNat_noWrap (by
      rw [h32, hMul]
      omega), h32, hMul] at h
    exact h
  obtain ⟨slotOf, hInvL, hLegsL, hFillLeL, hSumEqL, hOcoLeL, hProvL⟩ :=
    fillBatchOffersLoop_books (d := d) (by omega) (by omega) hKn
      hIxA hIxDisj (by omega) (i := 0) UInt64.zero_le (by
        change 192 * (k.toNat - 0) ≤ _
        omega) hHi hLoop
  simp only [Bind.bind, SolanaM.bind, storeU32, storeU64, rawStoreU32, rawStoreU64] at hTail
  cases hTail
  let q1 := q.writeU32 (d + BookOff.magic) MAGIC_MRET
  let q2 := q1.writeU32 (d + BookOff.status) 0
  let post' := q2.writeU64 (d + BookOff.seq) (s.readU64 (ix.ptr + 24))
  have hOff0 : (d + BookOff.magic).toNat = d.toNat := by simp [BookOff.magic]
  have hOff4 : (d + BookOff.status).toNat = d.toNat + 4 := by
    have : BookOff.status.toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff8 : (d + BookOff.seq).toNat = d.toNat + 8 := by
    have : BookOff.seq.toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hHdrOut : ∀ x : Ptr, d.toNat + 16 ≤ x.toNat → x.toNat < d.toNat + 896 → post'.mem x = q.mem x := by
    intro x hx1 _
    dsimp only [post', q2, q1]
    rw [writeU64_mem_outside (by omega) (by omega),
        writeU32_mem_outside' (by omega) (by omega),
        writeU32_mem_outside' (by omega) (by omega)]
  have hInvH : SlotInvariants d q post' :=
    SlotInvariants.of_orders_eq (by omega) fun x hx1 hx2 => hHdrOut x (by omega) hx2
  have hRemEqH : ∀ i, i < 8 →
      post'.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
      q.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) := by
    intro i hi
    have hPi := orderPtrAt_toNat (d := d) (by omega) (slotIdx := UInt64.ofNat i) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hPi
    have hO : OrdOff.remainingQty.toNat = 32 := rfl
    apply readU64_eq_of_mem_eq
    intro m hm
    have hB : (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty).toNat = d.toNat + 256 + i * 80 + 32 := by
      rw [u64_add_toNat_noWrap (by omega), hPi, hO]
    have hX := u64_add_ofNat_toNat_noWrap (a := orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)
      (k := m) (by omega)
    exact hHdrOut _ (by omega) (by omega)
  have hQPres : ∀ (j : UInt64), j < k →
      post'.readU64 (d + (BookOff.quotesBase + j * 16)) = q.readU64 (d + (BookOff.quotesBase + j * 16)) ∧
      post'.readU64 (d + ((BookOff.quotesBase + j * 16) + 8)) =
        q.readU64 (d + ((BookOff.quotesBase + j * 16) + 8)) := by
    intro j hj
    have hjn : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) hKn
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hMul : (j * 16).toNat = j.toNat * 16 := MathAuto.toNat_mul_eq (by
      rw [h16]
      omega)
    have hQ : (BookOff.quotesBase + j * 16).toNat = 16 + j.toNat * 16 := by
      have : BookOff.quotesBase.toNat = 16 := rfl
      rw [u64_add_toNat_noWrap (by omega), this, hMul]
    have hQ8 : ((BookOff.quotesBase + j * 16) + 8).toNat = 16 + j.toNat * 16 + 8 := by
      rw [u64_add_toNat_noWrap (by omega), hQ, h8n]
    constructor
    · apply readU64_eq_of_mem_eq
      intro m hm
      have hB : (d + (BookOff.quotesBase + j * 16)).toNat = d.toNat + 16 + j.toNat * 16 := by
        rw [u64_add_toNat_noWrap (by omega), hQ]
        omega
      have hX := u64_add_ofNat_toNat_noWrap (a := d + (BookOff.quotesBase + j * 16)) (k := m) (by omega)
      exact hHdrOut _ (by omega) (by omega)
    · apply readU64_eq_of_mem_eq
      intro m hm
      have hB : (d + ((BookOff.quotesBase + j * 16) + 8)).toNat = d.toNat + 16 + j.toNat * 16 + 8 := by
        rw [u64_add_toNat_noWrap (by omega), hQ8]
        omega
      have hX := u64_add_ofNat_toNat_noWrap (a := d + ((BookOff.quotesBase + j * 16) + 8)) (k := m) (by omega)
      exact hHdrOut _ (by omega) (by omega)
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have hSfrEq : ∀ idx,
      slotFillRange d post' 0 k.toNat slotOf idx =
      slotFillRange d q (0 : UInt64).toNat (k.toNat - (0 : UInt64).toNat) slotOf idx := by
    intro idx
    rw [h0n, Nat.sub_zero]
    unfold slotFillRange
    refine foldl_range_add_eq fun j hj => ?_
    rw [Nat.zero_add]
    have hJlt : UInt64.ofNat j < k := UInt64.lt_iff_toNat_lt.mpr (by
      rw [u64_ofNat_small_toNat (by omega)]
      exact hj)
    rw [(hQPres (UInt64.ofNat j) hJlt).2]
  have hLegEq : legFillsSum d post' 0 k.toNat =
      legFillsSum d q (0 : UInt64).toNat (k.toNat - (0 : UInt64).toNat) := by
    rw [h0n, Nat.sub_zero]
    unfold legFillsSum
    refine foldl_range_add_eq fun j hj => ?_
    rw [Nat.zero_add]
    have hJlt : UInt64.ofNat j < k := UInt64.lt_iff_toNat_lt.mpr (by
      rw [u64_ofNat_small_toNat (by omega)]
      exact hj)
    rw [(hQPres (UInt64.ofNat j) hJlt).2]
  refine ⟨hSL6, hCurLt, hCurB, hIx2, hNA8, hNA64, hAccFit, hP3, hP102, hP168, hPProg, hTopL, hTopOp,
    hInvL.trans hInvH, slotOf, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hm8, hAct, hMid, hSide, hFLe, hML, hLat, hElig⟩ := hLegsL j UInt64.zero_le hj
    have ⟨hEP, hFQ⟩ := hQPres j hj
    dsimp only at hEP hFQ ⊢
    rw [hEP, hFQ]
    refine ⟨hm8, hAct, hMid, hSide, hFLe, hML, ?_, ?_⟩
    · intro hOt hPostPos
      have hSlot := hInvH (slotOf j.toNat) hm8
      have hQPos : 0 < q.readU64 (orderPtrAt d (UInt64.ofNat (slotOf j.toNat)) + OrdOff.remainingQty) :=
        UInt64.lt_of_lt_of_le hPostPos hSlot.2.2.2.2.2.2.2.2.1
      exact hSlot.2.2.2.2.2.2.2.2.2.2.2.1 (hLat hOt hQPos)
    · unfold BatchLegElig at hElig ⊢
      dsimp only at hElig ⊢
      rw [hEP, hFQ, hRemEqH (slotOf j.toNat) hm8]
      exact hElig
  · intro idx hidx
    dsimp only
    rw [hSfrEq idx, hRemEqH idx hidx]
    exact hFillLeL idx hidx
  · rw [hLegEq, ← hSumEqL]
    exact foldl_range_add_eq fun idx _ => hSfrEq idx
  · rw [hLegEq]
    have hEq : (List.range 8).foldl
        (fun acc idx =>
          let p := orderPtrAt d (UInt64.ofNat idx)
          acc + (((s.readU64 (p + OrdOff.remainingQty)).toNat -
                  (post'.readU64 (p + OrdOff.remainingQty)).toNat) -
                 slotFillRange d post' 0 k.toNat slotOf idx)) 0 =
        (List.range 8).foldl
          (fun acc idx =>
            let p := orderPtrAt d (UInt64.ofNat idx)
            acc + (((s.readU64 (p + OrdOff.remainingQty)).toNat -
                    (q.readU64 (p + OrdOff.remainingQty)).toNat) -
                   slotFillRange d q (0 : UInt64).toNat (k.toNat - (0 : UInt64).toNat) slotOf idx)) 0 :=
      foldl_range_add_eq fun idx hidx => by
        rw [hRemEqH idx hidx, hSfrEq idx]
    rw [hEq]
    exact hOcoLeL
  · intro idx hidx
    dsimp only
    intro hPos
    rw [hRemEqH idx hidx, hSfrEq idx] at hPos
    obtain ⟨m, hm8, hmNe, hFm, hOco, hMidEq⟩ := hProvL idx hidx hPos
    exact ⟨m, hm8, hmNe, by rwa [hSfrEq m], hOco, hMidEq⟩

/-! ### 3. `TxSlotBundle` Readback Bridges into `Audit.LimitMatcher` -/

private theorem slot_ptr_add_eq {d : Ptr} (hd : d.toNat + 896 < 2 ^ 64) {i : Nat} (hi : i < 8)
    {off : UInt64} (hoff : off.toNat < 80) :
    orderPtrAt d (UInt64.ofNat i) + off =
      d + UInt64.ofNat (BookOff.ordersBase.toNat + i * BookOff.orderStride.toNat + off.toNat) := by
  have hP := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hP
  apply UInt64.toNat_inj.mp
  have hB : BookOff.ordersBase.toNat = 256 := rfl
  have hS : BookOff.orderStride.toNat = 80 := rfl
  rw [hB, hS, u64_add_toNat_noWrap (by omega), hP, u64_add_ofNat_toNat_noWrap (by omega)]
  omega

private theorem sPre_readU16_data {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ixData : ByteArray} {n : Nat}
    (b : TxSlotBundle c ms sg ixData pid n) {i : Fin n} (hNd : b.nonDup i = true)
    {off : Nat} (hOff : off + 2 ≤ (b.acct i).data.size) :
    b.sPre.readU16 (b.dataPtr i.val + UInt64.ofNat off) = byteArrayReadU16 (b.acct i).data off := by
  have hInfo := b.slot_info hNd
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
    change (b.slotPtr i.val + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  have h0 := sPre_readU8_data b hNd (off := off) (by omega)
  have h1' := sPre_readU8_data b hNd (off := off + 1) (by omega)
  have hAdd1 : b.dataPtr i.val + UInt64.ofNat off + 1 = b.dataPtr i.val + UInt64.ofNat (off + 1) := by
    apply UInt64.toNat_inj.mp
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hA := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := off) (by omega)
    rw [u64_add_toNat_noWrap (by omega), hA, h1n, u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  unfold SvmState.readU16 byteArrayReadU16
  change (b.sPre.readU8 (b.dataPtr i.val + UInt64.ofNat off)).toUInt16 |||
    (b.sPre.readU8 (b.dataPtr i.val + UInt64.ofNat off + 1)).toUInt16 <<< 8 = _
  rw [hAdd1, h0, h1']

theorem sysvarCaller_of_svm {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ixData : ByteArray} {n : Nat}
    (b : TxSlotBundle c ms sg ixData pid n) (h0 : 0 < n) (h1 : 1 < n) (h2 : 2 < n)
    (hNd0 : b.nonDup ⟨0, h0⟩ = true) (hNd1 : b.nonDup ⟨1, h1⟩ = true)
    (hNd2 : b.nonDup ⟨2, h2⟩ = true)
    (hSz0 : (b.acct ⟨0, h0⟩).data.size = BookOff.size.toNat)
    (hSz1Lt : (b.acct ⟨1, h1⟩).data.size < 2 ^ 64)
    (hSysFit : (b.dataPtr 1).toNat + (b.acct ⟨1, h1⟩).data.size < 2 ^ 64)
    (hSvm :
      let d := b.dataPtr 0
      let sysLen := b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)
      let sysData := b.dataPtr 1
      let numIxs := (b.sPre.readU16 sysData).toNat
      let curIdx := (b.sPre.readU16 (sysData + (sysLen - 2))).toNat
      let ixStart := (b.sPre.readU16 (sysData + (2 + UInt64.ofNat curIdx * 2))).toNat
      let p := sysData + UInt64.ofNat ixStart
      let numAccs := (b.sPre.readU16 p).toNat
      let accBytes := numAccs * 33
      6 ≤ sysLen.toNat ∧
      curIdx < numIxs ∧ 2 + curIdx * 2 + 2 ≤ sysLen.toNat ∧
      ixStart + 2 ≤ sysLen.toNat ∧
      8 ≤ numAccs ∧ numAccs ≤ 64 ∧
      ixStart + 37 + accBytes ≤ sysLen.toNat ∧
      readPubkey b.sPre (p + 3) = readPubkey b.sPre (d + BookOff.dex) ∧
      readPubkey b.sPre (p + 102) = readPubkey b.sPre (keyPtr (b.slotPtr 2)) ∧
      readPubkey b.sPre (p + 168) = readPubkey b.sPre (keyPtr (b.slotPtr 0)) ∧
      readPubkey b.sPre (p + 2 + UInt64.ofNat accBytes) =
        readPubkey b.sPre (d + BookOff.percolatorProg) ∧
      20 ≤ (b.sPre.readU16 (p + (34 + UInt64.ofNat accBytes))).toNat ∧
      b.sPre.readU8 (p + (36 + UInt64.ofNat accBytes)) = IxOp.tradeWithMatcher) :
    SysvarCallerIsTradeWithMatcher (b.acct ⟨1, h1⟩).data
      (readLimitBook (b.acct ⟨0, h0⟩).data).dex (b.key ⟨2, h2⟩) (b.key ⟨0, h0⟩)
      (readLimitBook (b.acct ⟨0, h0⟩).data).percolatorProg := by
  have hInfo0 := b.slot_info hNd0
  have hInfo1 := b.slot_info hNd1
  have hInfo2 := b.slot_info hNd2
  have hLenEq : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
      UInt64.ofNat (b.acct ⟨1, h1⟩).data.size := hInfo1.2.2.2.2.2.2.1
  have hLenNat : (b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)).toNat =
      (b.acct ⟨1, h1⟩).data.size := by
    rw [hLenEq, u64_ofNat_small_toNat hSz1Lt]
  obtain ⟨hSL6, hCurLt, hCurB, hIx2, hNA8, hNA64, hAccFit,
    hP3, hP102, hP168, hPProg, hTopL, hTopOp⟩ := hSvm
  rw [hLenNat] at hSL6 hCurB hIx2 hAccFit
  have hNumIxs : b.sPre.readU16 (b.dataPtr 1) = byteArrayReadU16 (b.acct ⟨1, h1⟩).data 0 := by
    simpa [UInt64.add_zero] using sPre_readU16_data b hNd1 (off := 0) (by omega)
  have hSub2 : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) - 2 =
      UInt64.ofNat ((b.acct ⟨1, h1⟩).data.size - 2) := by
    apply UInt64.toNat_inj.mp
    rw [hLenEq]
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hS := u64_ofNat_small_toNat hSz1Lt
    have hS2 := u64_ofNat_small_toNat (n := (b.acct ⟨1, h1⟩).data.size - 2) (by omega)
    svm_u64_arith
  have hCurIdx : b.sPre.readU16 (b.dataPtr 1 +
      (b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) - 2)) =
      byteArrayReadU16 (b.acct ⟨1, h1⟩).data ((b.acct ⟨1, h1⟩).data.size - 2) := by
    rw [hSub2]
    exact sPre_readU16_data b hNd1 (by omega)
  rw [hNumIxs] at hCurLt
  rw [hCurIdx] at hCurLt hCurB hIx2 hNA8 hNA64 hAccFit hP3 hP102 hP168 hPProg hTopL hTopOp
  let curIdx := (byteArrayReadU16 (b.acct ⟨1, h1⟩).data ((b.acct ⟨1, h1⟩).data.size - 2)).toNat
  have hOffCur : (2 : UInt64) + UInt64.ofNat curIdx * 2 = UInt64.ofNat (2 + curIdx * 2) := by
    apply UInt64.toNat_inj.mp
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hC := (byteArrayReadU16 (b.acct ⟨1, h1⟩).data ((b.acct ⟨1, h1⟩).data.size - 2)).toNat_lt
    have hM : (UInt64.ofNat curIdx * 2).toNat = curIdx * 2 := by
      rw [MathAuto.toNat_mul_eq (by
        rw [u64_ofNat_small_toNat (by omega), h2]
        omega), u64_ofNat_small_toNat (by omega), h2]
    rw [u64_add_toNat_noWrap (by
      rw [h2, hM]
      omega), h2, hM, u64_ofNat_small_toNat (by omega)]
  have hIxStart : b.sPre.readU16 (b.dataPtr 1 + (2 + UInt64.ofNat curIdx * 2)) =
      byteArrayReadU16 (b.acct ⟨1, h1⟩).data (2 + curIdx * 2) := by
    rw [hOffCur]
    exact sPre_readU16_data b hNd1 (by omega)
  change _ at hIxStart
  rw [hIxStart] at hIx2 hNA8 hNA64 hAccFit hP3 hP102 hP168 hPProg hTopL hTopOp
  let ixStart := (byteArrayReadU16 (b.acct ⟨1, h1⟩).data (2 + curIdx * 2)).toNat
  have hNumAccs : b.sPre.readU16 (b.dataPtr 1 + UInt64.ofNat ixStart) =
      byteArrayReadU16 (b.acct ⟨1, h1⟩).data ixStart :=
    sPre_readU16_data b hNd1 (by omega)
  rw [hNumAccs] at hNA8 hNA64 hAccFit hPProg hTopL hTopOp
  let numAccs := (byteArrayReadU16 (b.acct ⟨1, h1⟩).data ixStart).toNat
  let accBytes := numAccs * 33
  have hAddNat : ∀ (k : Nat), ixStart + k ≤ (b.acct ⟨1, h1⟩).data.size →
      b.dataPtr 1 + UInt64.ofNat ixStart + UInt64.ofNat k =
      b.dataPtr 1 + UInt64.ofNat (ixStart + k) := by
    intro k hk
    apply UInt64.toNat_inj.mp
    have h1' : (b.dataPtr 1 + UInt64.ofNat ixStart).toNat = (b.dataPtr 1).toNat + ixStart :=
      u64_add_ofNat_toNat_noWrap (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega), h1', u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hP2Acc : b.dataPtr 1 + UInt64.ofNat ixStart + 2 + UInt64.ofNat accBytes =
      b.dataPtr 1 + UInt64.ofNat (ixStart + 2 + accBytes) := by
    have h2 : (2 : UInt64) = UInt64.ofNat 2 := rfl
    rw [h2, hAddNat 2 (by omega)]
    apply UInt64.toNat_inj.mp
    have h1' := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 1) (k := ixStart + 2) (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega), h1', u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hP34 : b.dataPtr 1 + UInt64.ofNat ixStart + (34 + UInt64.ofNat accBytes) =
      b.dataPtr 1 + UInt64.ofNat (ixStart + 34 + accBytes) := by
    apply UInt64.toNat_inj.mp
    have h34 : (34 : UInt64).toNat = 34 := rfl
    have hA : (34 + UInt64.ofNat accBytes).toNat = 34 + accBytes := by
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [h34]
        omega), h34]
    have hB' := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 1) (k := ixStart) (by omega)
    rw [u64_add_toNat_noWrap (by omega), hB', hA, u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hP36 : b.dataPtr 1 + UInt64.ofNat ixStart + (36 + UInt64.ofNat accBytes) =
      b.dataPtr 1 + UInt64.ofNat (ixStart + 36 + accBytes) := by
    apply UInt64.toNat_inj.mp
    have h36 : (36 : UInt64).toNat = 36 := rfl
    have hA : (36 + UInt64.ofNat accBytes).toNat = 36 + accBytes := by
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [h36]
        omega), h36]
    have hB' := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 1) (k := ixStart) (by omega)
    rw [u64_add_toNat_noWrap (by omega), hB', hA, u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  unfold SysvarCallerIsTradeWithMatcher
  dsimp only [curIdx, ixStart, numAccs, accBytes] at hIx2 hNA8 hNA64 hAccFit hP3 hP102 hP168 hPProg
  dsimp only [curIdx, ixStart, numAccs, accBytes] at hTopL hTopOp hAddNat hP2Acc hP34 hP36 ⊢
  refine ⟨hSL6, hCurLt, hCurB, hIx2, hNA8, hNA64, hAccFit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : (3 : UInt64) = UInt64.ofNat 3 := rfl
    rw [h3, hAddNat 3 (by omega)] at hP3
    exact (sPre_readPubkey_data b hNd1 (by omega)).symm.trans
      (hP3.trans (sPre_readPubkey_u64 b hNd0 (off := BookOff.dex) (by
        rw [hSz0]
        decide)))
  · have h102 : (102 : UInt64) = UInt64.ofNat 102 := rfl
    rw [h102, hAddNat 102 (by omega)] at hP102
    exact (sPre_readPubkey_data b hNd1 (by omega)).symm.trans (hP102.trans hInfo2.2.2.2.1)
  · have h168 : (168 : UInt64) = UInt64.ofNat 168 := rfl
    rw [h168, hAddNat 168 (by omega)] at hP168
    exact (sPre_readPubkey_data b hNd1 (by omega)).symm.trans (hP168.trans hInfo0.2.2.2.1)
  · rw [hP2Acc] at hPProg
    exact (sPre_readPubkey_data b hNd1 (by omega)).symm.trans
      (hPProg.trans (sPre_readPubkey_u64 b hNd0 (off := BookOff.percolatorProg) (by
        rw [hSz0]
        decide)))
  · rw [hP34] at hTopL
    rwa [sPre_readU16_data b hNd1 (by omega)] at hTopL
  · rw [hP36] at hTopOp
    rwa [sPre_readU8_data b hNd1 (by omega)] at hTopOp

theorem limitFillBook_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ixData : ByteArray} {n : Nat}
    (b : TxSlotBundle c ms sg ixData pid n) (h0 : 0 < n) {post : SvmState}
    (hNd0 : b.nonDup ⟨0, h0⟩ = true)
    (hSz0 : (b.acct ⟨0, h0⟩).data.size = BookOff.size.toNat)
    (hd : (b.dataPtr 0).toNat + 896 < 2 ^ 64)
    (rb : SlotReadback b post ⟨0, h0⟩) {k : Nat} (hk : k ≤ 8) (slotOf : Nat → Nat)
    (hInv : SlotInvariants (b.dataPtr 0) b.sPre post)
    (hFillLe : ∀ idx, idx < 8 →
      let p := orderPtrAt (b.dataPtr 0) (UInt64.ofNat idx)
      slotFillRange (b.dataPtr 0) post 0 k slotOf idx ≤
        (b.sPre.readU64 (p + OrdOff.remainingQty)).toNat -
        (post.readU64 (p + OrdOff.remainingQty)).toNat)
    (hSumEq : (List.range 8).foldl
      (fun acc idx => acc + slotFillRange (b.dataPtr 0) post 0 k slotOf idx) 0 =
      legFillsSum (b.dataPtr 0) post 0 k)
    (hOcoLe : (List.range 8).foldl
      (fun acc idx =>
        let p := orderPtrAt (b.dataPtr 0) (UInt64.ofNat idx)
        acc + (((b.sPre.readU64 (p + OrdOff.remainingQty)).toNat -
                (post.readU64 (p + OrdOff.remainingQty)).toNat) -
               slotFillRange (b.dataPtr 0) post 0 k slotOf idx)) 0 ≤
      legFillsSum (b.dataPtr 0) post 0 k)
    (hProv : ∀ idx, idx < 8 →
      let p := orderPtrAt (b.dataPtr 0) (UInt64.ofNat idx)
      0 < ((b.sPre.readU64 (p + OrdOff.remainingQty)).toNat -
           (post.readU64 (p + OrdOff.remainingQty)).toNat) -
          slotFillRange (b.dataPtr 0) post 0 k slotOf idx →
      ∃ m, m < 8 ∧ m ≠ idx ∧
        0 < slotFillRange (b.dataPtr 0) post 0 k slotOf m ∧
        (b.sPre.readU8 (orderPtrAt (b.dataPtr 0) (UInt64.ofNat m) + OrdOff.ocoLink)).toNat = idx ∧
        b.sPre.readU64 (orderPtrAt (b.dataPtr 0) (UInt64.ofNat m) + OrdOff.marketId) =
          b.sPre.readU64 (p + OrdOff.marketId)) :
    let ctx' := (commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)
    LimitFillBookInvariants (b.acct ⟨0, h0⟩).data ctx'.data k slotOf ∧
    (∀ i, i < 8 →
      let s0 := readOrderSlot (b.acct ⟨0, h0⟩).data i
      let s' := readOrderSlot ctx'.data i
      let op := orderPtrAt (b.dataPtr 0) (UInt64.ofNat i)
      s0.active = b.sPre.readU8 (op + OrdOff.active) ∧
      s0.orderType = b.sPre.readU8 (op + OrdOff.orderType) ∧
      s0.makerIsBuy = b.sPre.readU8 (op + OrdOff.makerIsBuy) ∧
      s0.flags = b.sPre.readU8 (op + OrdOff.flags) ∧
      s0.marketId = b.sPre.readU64 (op + OrdOff.marketId) ∧
      s0.limitPrice = b.sPre.readU64 (op + OrdOff.limitPrice) ∧
      s0.triggerPrice = b.sPre.readU64 (op + OrdOff.triggerPrice) ∧
      s0.remainingQty = b.sPre.readU64 (op + OrdOff.remainingQty) ∧
      s0.expirySlot = b.sPre.readU64 (op + OrdOff.expirySlot) ∧
      s0.paramA = b.sPre.readU64 (op + OrdOff.paramA) ∧
      s0.lastFillSlot = b.sPre.readU64 (op + OrdOff.lastFillSlot) ∧
      s'.remainingQty = post.readU64 (op + OrdOff.remainingQty) ∧
      s'.flags = post.readU8 (op + OrdOff.flags)) := by
  have hB896 : BookOff.size.toNat = 896 := rfl
  have hRB : ∀ i, i < 8 →
      let ctx' := (commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)
      let s0 := readOrderSlot (b.acct ⟨0, h0⟩).data i
      let s' := readOrderSlot ctx'.data i
      let op := orderPtrAt (b.dataPtr 0) (UInt64.ofNat i)
      (s0.active = b.sPre.readU8 (op + OrdOff.active) ∧
       s'.active = post.readU8 (op + OrdOff.active)) ∧
      (s0.orderType = b.sPre.readU8 (op + OrdOff.orderType) ∧
       s'.orderType = post.readU8 (op + OrdOff.orderType)) ∧
      (s0.makerIsBuy = b.sPre.readU8 (op + OrdOff.makerIsBuy) ∧
       s'.makerIsBuy = post.readU8 (op + OrdOff.makerIsBuy)) ∧
      (s0.flags = b.sPre.readU8 (op + OrdOff.flags) ∧
       s'.flags = post.readU8 (op + OrdOff.flags)) ∧
      (s0.ocoLink = b.sPre.readU8 (op + OrdOff.ocoLink) ∧
       s'.ocoLink = post.readU8 (op + OrdOff.ocoLink)) ∧
      (s0.marketId = b.sPre.readU64 (op + OrdOff.marketId) ∧
       s'.marketId = post.readU64 (op + OrdOff.marketId)) ∧
      (s0.limitPrice = b.sPre.readU64 (op + OrdOff.limitPrice) ∧
       s'.limitPrice = post.readU64 (op + OrdOff.limitPrice)) ∧
      (s0.triggerPrice = b.sPre.readU64 (op + OrdOff.triggerPrice) ∧
       s'.triggerPrice = post.readU64 (op + OrdOff.triggerPrice)) ∧
      (s0.remainingQty = b.sPre.readU64 (op + OrdOff.remainingQty) ∧
       s'.remainingQty = post.readU64 (op + OrdOff.remainingQty)) ∧
      (s0.expirySlot = b.sPre.readU64 (op + OrdOff.expirySlot) ∧
       s'.expirySlot = post.readU64 (op + OrdOff.expirySlot)) ∧
      (s0.paramA = b.sPre.readU64 (op + OrdOff.paramA) ∧
       s'.paramA = post.readU64 (op + OrdOff.paramA)) ∧
      (s0.lastFillSlot = b.sPre.readU64 (op + OrdOff.lastFillSlot) ∧
       s'.lastFillSlot = post.readU64 (op + OrdOff.lastFillSlot)) := by
    intro i hi
    have hU8 (o : UInt64) (ho : o.toNat < 80) :
        byteArrayRead (b.acct ⟨0, h0⟩).data
            (BookOff.ordersBase.toNat + i * BookOff.orderStride.toNat + o.toNat) =
          b.sPre.readU8 (orderPtrAt (b.dataPtr 0) (UInt64.ofNat i) + o) ∧
        byteArrayRead ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data
            (BookOff.ordersBase.toNat + i * BookOff.orderStride.toNat + o.toNat) =
          post.readU8 (orderPtrAt (b.dataPtr 0) (UInt64.ofNat i) + o) := by
      rw [slot_ptr_add_eq hd hi ho]
      exact ⟨(sPre_readU8_data b hNd0 (by
        have h1' : BookOff.ordersBase.toNat = 256 := rfl
        have h2' : BookOff.orderStride.toNat = 80 := rfl
        rw [h1', h2']
        omega)).symm, slotReadback_readU8 rb (by
        have h1' : BookOff.ordersBase.toNat = 256 := rfl
        have h2' : BookOff.orderStride.toNat = 80 := rfl
        rw [h1', h2']
        omega)⟩
    have hU64 (o : UInt64) (ho : o.toNat + 8 ≤ 80) :
        byteArrayReadU64 (b.acct ⟨0, h0⟩).data
            (BookOff.ordersBase.toNat + i * BookOff.orderStride.toNat + o.toNat) =
          b.sPre.readU64 (orderPtrAt (b.dataPtr 0) (UInt64.ofNat i) + o) ∧
        byteArrayReadU64 ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data
            (BookOff.ordersBase.toNat + i * BookOff.orderStride.toNat + o.toNat) =
          post.readU64 (orderPtrAt (b.dataPtr 0) (UInt64.ofNat i) + o) := by
      rw [slot_ptr_add_eq hd hi (by omega)]
      exact ⟨(sPre_readU64_data b hNd0 (by
        have h1' : BookOff.ordersBase.toNat = 256 := rfl
        have h2' : BookOff.orderStride.toNat = 80 := rfl
        rw [h1', h2']
        omega)).symm, slotReadback_readU64 rb (by
        have h1' : BookOff.ordersBase.toNat = 256 := rfl
        have h2' : BookOff.orderStride.toNat = 80 := rfl
        rw [h1', h2']
        omega)⟩
    exact ⟨hU8 OrdOff.active (by decide), hU8 OrdOff.orderType (by decide),
      hU8 OrdOff.makerIsBuy (by decide), hU8 OrdOff.flags (by decide),
      hU8 OrdOff.ocoLink (by decide),
      hU64 OrdOff.marketId (by decide), hU64 OrdOff.limitPrice (by decide),
      hU64 OrdOff.triggerPrice (by decide), hU64 OrdOff.remainingQty (by decide),
      hU64 OrdOff.expirySlot (by decide), hU64 OrdOff.paramA (by decide),
      hU64 OrdOff.lastFillSlot (by decide)⟩
  have hQRead : ∀ j, j < k →
      readQuoteQty ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data j =
        post.readU64 (b.dataPtr 0 + (BookOff.quotesBase + UInt64.ofNat j * 16 + 8)) := by
    intro j hj
    have hj8 : j < 8 := by omega
    have hQ2 : b.dataPtr 0 + UInt64.ofNat (16 + j * 16 + 8) =
        b.dataPtr 0 + (BookOff.quotesBase + UInt64.ofNat j * 16 + 8) := by
      apply UInt64.toNat_inj.mp
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hB : BookOff.quotesBase.toNat = 16 := rfl
      have hM : (UInt64.ofNat j * 16).toNat = j * 16 := by
        rw [MathAuto.toNat_mul_eq (by
          rw [u64_ofNat_small_toNat (by omega), h16]
          omega), u64_ofNat_small_toNat (by omega), h16]
      have hP1 : (BookOff.quotesBase + UInt64.ofNat j * 16).toNat = 16 + j * 16 := by
        rw [u64_add_toNat_noWrap (by omega), hB, hM]
      have hP : (BookOff.quotesBase + UInt64.ofNat j * 16 + 8).toNat = 16 + j * 16 + 8 := by
        rw [u64_add_toNat_noWrap (by omega), hP1, h8]
      rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), hP]
    rw [readQuoteQty, slotReadback_readU64 rb (by omega), hQ2]
  have hSlotFillEq : ∀ idx,
      slotFillSum ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data k slotOf idx =
      slotFillRange (b.dataPtr 0) post 0 k slotOf idx := by
    intro idx
    unfold slotFillSum slotFillRange
    have hStep : (List.range k).foldl
        (fun acc j => if slotOf j = idx then
          acc + (readQuoteQty ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data j).toNat
        else acc) 0 =
        (List.range k).foldl
          (fun acc j => acc + if slotOf j = idx then
            (readQuoteQty ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data j).toNat
          else 0) 0 := by
      congr 1
      funext acc j
      split
      · rfl
      · simp
    rw [hStep]
    refine foldl_range_add_eq fun j hj => ?_
    rw [Nat.zero_add, hQRead j hj]
  have hFillsEq : (List.range k).foldl
      (fun acc j => acc + (readQuoteQty ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data j).toNat) 0 =
      legFillsSum (b.dataPtr 0) post 0 k := by
    unfold legFillsSum
    refine foldl_range_add_eq fun j hj => ?_
    rw [Nat.zero_add, hQRead j hj]
  have hSumSlotEq :
      (List.range MAX_ORDERS.toNat).foldl
        (fun acc i => acc + slotFillSum ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data k slotOf i) 0 =
      (List.range k).foldl
        (fun acc j => acc + (readQuoteQty ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data j).toNat) 0 := by
    rw [hFillsEq, ← hSumEq]
    change (List.range 8).foldl _ 0 = (List.range 8).foldl _ 0
    exact foldl_range_add_eq fun idx _ => hSlotFillEq idx
  have hOcoEq : ∀ i, i < 8 →
      slotOcoCancel (b.acct ⟨0, h0⟩).data ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data k slotOf i =
      ((b.sPre.readU64 (orderPtrAt (b.dataPtr 0) (UInt64.ofNat i) + OrdOff.remainingQty)).toNat -
       (post.readU64 (orderPtrAt (b.dataPtr 0) (UInt64.ofNat i) + OrdOff.remainingQty)).toNat) -
      slotFillRange (b.dataPtr 0) post 0 k slotOf i := by
    intro i hi
    unfold slotOcoCancel
    have hRm := (hRB i hi).2.2.2.2.2.2.2.2.1
    rw [hRm.1, hRm.2, hSlotFillEq i]
  refine ⟨⟨fun i hi => ?_, hSumSlotEq, ?_, ?_, ?_⟩, fun i hi => ?_⟩
  · have hi8 : i < 8 := hi
    obtain ⟨hA, hO, hM, hF, hOc, hId, hLp, hTp, hRm, hEx, hPa, _⟩ := hRB i hi8
    obtain ⟨iO, iM, iId, iLp, iTp, iEx, iPa, iOc, iRm, iA0, iAZ, iFl, _⟩ := hInv i hi8
    refine ⟨hO.2.trans (iO.trans hO.1.symm), hM.2.trans (iM.trans hM.1.symm),
      hId.2.trans (iId.trans hId.1.symm), hLp.2.trans (iLp.trans hLp.1.symm),
      hTp.2.trans (iTp.trans hTp.1.symm), hEx.2.trans (iEx.trans hEx.1.symm),
      hPa.2.trans (iPa.trans hPa.1.symm), ?_,
      hRm.2 ▸ hRm.1 ▸ iRm,
      fun h => hA.2.trans (iA0 (hA.1.symm.trans h)),
      fun hPos hZ => hA.2.trans (iAZ (hRm.1 ▸ hPos) (hRm.2.symm.trans hZ)),
      fun h => hF.2.symm ▸ iFl (hF.1 ▸ h), ?_⟩
    · rcases iOc with hEq | hNone
      · exact Or.inl (hOc.2.trans (hEq.trans hOc.1.symm))
      · exact Or.inr (hOc.2.trans hNone)
    · rw [hSlotFillEq i, hRm.1, hRm.2]
      exact hFillLe i hi8
  · rw [← hSumSlotEq]
    change (List.range 8).foldl _ 0 + (List.range 8).foldl _ 0 + (List.range 8).foldl _ 0 =
      (List.range 8).foldl _ 0
    rw [← foldl_range_add_split, ← foldl_range_add_split]
    refine foldl_range_add_eq fun i hi => ?_
    have hRm := (hRB i hi).2.2.2.2.2.2.2.2.1
    have hLe := UInt64.le_iff_toNat_le.mp (hInv i hi).2.2.2.2.2.2.2.2.1
    have hFl := hFillLe i hi
    have hOc := hOcoEq i hi
    rw [hSlotFillEq i, hOc, hRm.1, hRm.2]
    dsimp only at hFl
    omega
  · rw [hFillsEq]
    have hSumOco : (List.range MAX_ORDERS.toNat).foldl
        (fun acc i => acc + slotOcoCancel (b.acct ⟨0, h0⟩).data
          ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data k slotOf i) 0 =
        (List.range 8).foldl
          (fun acc idx =>
            let p := orderPtrAt (b.dataPtr 0) (UInt64.ofNat idx)
            acc + (((b.sPre.readU64 (p + OrdOff.remainingQty)).toNat -
                    (post.readU64 (p + OrdOff.remainingQty)).toNat) -
                   slotFillRange (b.dataPtr 0) post 0 k slotOf idx)) 0 := by
      change (List.range 8).foldl _ 0 = (List.range 8).foldl _ 0
      exact foldl_range_add_eq fun i hi => hOcoEq i hi
    rw [hSumOco]
    exact hOcoLe
  · intro i hi hPos
    have hi8 : i < 8 := hi
    rw [hOcoEq i hi8] at hPos
    obtain ⟨m, hm8, hmNe, hFm, hOcoM, hMidM⟩ := hProv i hi8 hPos
    have hOcM := (hRB m hm8).2.2.2.2.1
    have hIdM := (hRB m hm8).2.2.2.2.2.1
    have hIdI := (hRB i hi8).2.2.2.2.2.1
    refine ⟨m, hm8, hmNe, ?_, ?_, ?_⟩
    · rwa [hSlotFillEq m]
    · rwa [hOcM.1]
    · rw [hIdM.1, hIdI.1]
      exact hMidM
  · obtain ⟨hA, hO, hM, hF, _, hId, hLp, hTp, hRm, hEx, hPa, hLs⟩ := hRB i hi
    exact ⟨hA.1, hO.1, hM.1, hF.1, hId.1, hLp.1, hTp.1, hRm.1, hEx.1, hPa.1, hLs.1, hRm.2, hF.2⟩

end Percolator.Matchers.Proofs
