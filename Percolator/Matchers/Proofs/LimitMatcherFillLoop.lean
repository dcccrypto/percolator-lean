import Percolator.Matchers.Proofs.LimitMatcherFokTwap

/-!
# Percolator.Matchers.Proofs.LimitMatcherFillLoop

Completes maker-side `limitPrice`, `remainingQty` books, and `#97` stop-limit latch proofs
across `tryFillOrderSlot`, `scanAndFillSlotLoop`, `fillBatchOffersLoop`, and
`handleFillOrders` (`fillOrders_books_svm`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 1. Commit-Tail Phase Lemmas for `tryFillOrderSlot` -/

/-- Exact per-slot remaining-quantity decrement across one matched `tryFillOrderSlot`:
    slot `mSlot` drops by `fillQty`, optional OCO partner `ocoSlot ≠ mSlot` (matching `mSlot`'s
    pre-step `ocoLink` and `marketId`) drops by `ocoDec ≤ fillQty`, and all other slots are unchanged. -/
def SlotStepDrop (d : Ptr) (s0 s1 : SvmState) (mSlot fillQty : Nat) : Prop :=
  let ocoSlot := (s0.readU8 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.ocoLink)).toNat
  let ocoDec :=
    if ocoSlot < 8 ∧ ocoSlot ≠ mSlot then
      (s0.readU64 (orderPtrAt d (UInt64.ofNat ocoSlot) + OrdOff.remainingQty)).toNat -
      (s1.readU64 (orderPtrAt d (UInt64.ofNat ocoSlot) + OrdOff.remainingQty)).toNat
    else 0
  ocoDec ≤ fillQty ∧
  (0 < ocoDec → ocoSlot < 8 ∧ ocoSlot ≠ mSlot ∧
    (s0.readU8 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.ocoLink)).toNat = ocoSlot ∧
    s0.readU64 (orderPtrAt d (UInt64.ofNat ocoSlot) + OrdOff.marketId) =
      s0.readU64 (orderPtrAt d (UInt64.ofNat mSlot) + OrdOff.marketId)) ∧
  ∀ i, i < 8 →
    let p := orderPtrAt d (UInt64.ofNat i)
    (s0.readU64 (p + OrdOff.remainingQty)).toNat - (s1.readU64 (p + OrdOff.remainingQty)).toNat =
      (if i = mSlot then fillQty else 0) + (if i = ocoSlot then ocoDec else 0)

def TryLegElig (d oPtr qOff slotIdx curSlot : Ptr) (s0 post : SvmState) : Prop :=
  let op := orderPtrAt d slotIdx
  let mode := s0.readU8 oPtr
  let rFlags := s0.readU8 (oPtr + 2)
  let takerLim := s0.readU64 (oPtr + 24)
  let markP := s0.readU64 (oPtr + 32)
  let maxMove := s0.readU64 (oPtr + 40)
  let execP := post.readU64 (d + qOff)
  let fillQ := post.readU64 (d + (qOff + 8))
  let otype := s0.readU8 (op + OrdOff.orderType)
  let mkBuy := s0.readU8 (op + OrdOff.makerIsBuy)
  let flags := s0.readU8 (op + OrdOff.flags)
  let limP := s0.readU64 (op + OrdOff.limitPrice)
  let trigP := s0.readU64 (op + OrdOff.triggerPrice)
  let expSlot := s0.readU64 (op + OrdOff.expirySlot)
  let paramA := s0.readU64 (op + OrdOff.paramA)
  let lastSl := s0.readU64 (op + OrdOff.lastFillSlot)
  (expSlot = 0 ∨ curSlot ≤ expSlot) ∧
  (¬ ((mode = 1 ∨ mode = 4) ∧ takerLim ≠ 0) →
    (if markP ≤ execP then execP.toNat - markP.toNat else markP.toNat - execP.toNat) ≤
      markP.toNat * maxMove.toNat / BPS_DEN.toNat) ∧
  ((flags &&& OrdFlag.reduceOnly) ≠ 0 → mode = 1) ∧
  ((flags &&& OrdFlag.pauseOnRamp) ≠ 0 → (rFlags &&& 3) = 0) ∧
  ((flags &&& OrdFlag.postOnly) ≠ 0 →
    limP ≠ 0 ∧ (mkBuy ≠ 0 → limP ≤ markP) ∧ (mkBuy = 0 → markP ≤ limP)) ∧
  ((flags &&& OrdFlag.fillOrKill) ≠ 0 →
    (otype ≠ OrdType.twap → post.readU64 (op + OrdOff.remainingQty) = 0) ∧
    (otype = OrdType.twap → post.readU64 (op + OrdOff.remainingQty) = 0 ∨ fillQ = trigP)) ∧
  otype ≤ OrdType.twap ∧
  (otype = OrdType.limit → limP ≠ 0) ∧
  ((otype = OrdType.stopLoss ∨ otype = OrdType.takeProfit ∨ otype = OrdType.trailingStop) →
    (otype = OrdType.trailingStop → trigP ≠ 0 ∧ paramA ≠ 0) ∧
    ((flags &&& OrdFlag.triggered) ≠ 0 ∨
      (otype = OrdType.stopLoss → if mkBuy ≠ 0 then trigP ≤ markP else markP ≤ trigP) ∧
      (otype = OrdType.takeProfit → if mkBuy ≠ 0 then markP ≤ trigP else trigP ≤ markP) ∧
      (otype = OrdType.trailingStop →
        let td := UInt64.ofNat ((trigP.toNat * paramA.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat)
        if mkBuy ≠ 0 then trigP + td ≤ markP else td < trigP ∧ markP ≤ trigP - td))) ∧
  (otype = OrdType.twap →
    trigP ≠ 0 ∧ fillQ ≤ trigP ∧ twapReadyU64 curSlot lastSl paramA = true ∧
    post.readU64 (op + OrdOff.lastFillSlot) = curSlot) ∧
  0 < fillQ

private def PreElig (d oPtr slotIdx curSlot execP fillQty : Ptr) (s0 : SvmState) : Prop :=
  let op := orderPtrAt d slotIdx
  let mode := s0.readU8 oPtr
  let rFlags := s0.readU8 (oPtr + 2)
  let takerLim := s0.readU64 (oPtr + 24)
  let markP := s0.readU64 (oPtr + 32)
  let maxMove := s0.readU64 (oPtr + 40)
  let otype := s0.readU8 (op + OrdOff.orderType)
  let mkBuy := s0.readU8 (op + OrdOff.makerIsBuy)
  let flags := s0.readU8 (op + OrdOff.flags)
  let limP := s0.readU64 (op + OrdOff.limitPrice)
  let trigP := s0.readU64 (op + OrdOff.triggerPrice)
  let rem := s0.readU64 (op + OrdOff.remainingQty)
  let expSlot := s0.readU64 (op + OrdOff.expirySlot)
  let paramA := s0.readU64 (op + OrdOff.paramA)
  let lastSl := s0.readU64 (op + OrdOff.lastFillSlot)
  (expSlot = 0 ∨ curSlot ≤ expSlot) ∧
  (¬ ((mode = 1 ∨ mode = 4) ∧ takerLim ≠ 0) →
    (if markP ≤ execP then execP.toNat - markP.toNat else markP.toNat - execP.toNat) ≤
      markP.toNat * maxMove.toNat / BPS_DEN.toNat) ∧
  ((flags &&& OrdFlag.reduceOnly) ≠ 0 → mode = 1) ∧
  ((flags &&& OrdFlag.pauseOnRamp) ≠ 0 → (rFlags &&& 3) = 0) ∧
  ((flags &&& OrdFlag.postOnly) ≠ 0 →
    limP ≠ 0 ∧ (mkBuy ≠ 0 → limP ≤ markP) ∧ (mkBuy = 0 → markP ≤ limP)) ∧
  ((flags &&& OrdFlag.fillOrKill) ≠ 0 → fillQty = rem ∨ (otype = OrdType.twap ∧ fillQty = trigP)) ∧
  otype ≤ OrdType.twap ∧
  (otype = OrdType.limit → limP ≠ 0) ∧
  ((otype = OrdType.stopLoss ∨ otype = OrdType.takeProfit ∨ otype = OrdType.trailingStop) →
    (otype = OrdType.trailingStop → trigP ≠ 0 ∧ paramA ≠ 0) ∧
    ((flags &&& OrdFlag.triggered) ≠ 0 ∨
      (otype = OrdType.stopLoss → if mkBuy ≠ 0 then trigP ≤ markP else markP ≤ trigP) ∧
      (otype = OrdType.takeProfit → if mkBuy ≠ 0 then markP ≤ trigP else trigP ≤ markP) ∧
      (otype = OrdType.trailingStop →
        let td := UInt64.ofNat ((trigP.toNat * paramA.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat)
        if mkBuy ≠ 0 then trigP + td ≤ markP else td < trigP ∧ markP ≤ trigP - td))) ∧
  (otype = OrdType.twap →
    trigP ≠ 0 ∧ fillQty ≤ trigP ∧ twapReadyU64 curSlot lastSl paramA = true) ∧
  0 < fillQty

def TryBooksGoal (d oPtr qOff slotIdx curSlot : Ptr) (s0 post : SvmState) (matched : Bool) : Prop :=
  (matched = false → MemGeEq s0 post) ∧
  (matched = true →
    let op := orderPtrAt d slotIdx
    let mode := s0.readU8 oPtr
    let side := s0.readU8 (oPtr + 1)
    let tb := (mode != 1 && side != 0) || (mode == 1 && side == 0)
    let execP := post.readU64 (d + qOff)
    let fillQ := post.readU64 (d + (qOff + 8))
    SlotInvariants d s0 post ∧
    s0.readU8 (op + OrdOff.active) ≠ 0 ∧
    s0.readU64 (op + OrdOff.marketId) = s0.readU64 (oPtr + 8) ∧
    ((s0.readU8 (op + OrdOff.makerIsBuy) != 0) = !tb) ∧
    fillQ ≤ s0.readU64 (op + OrdOff.remainingQty) ∧
    (s0.readU64 (op + OrdOff.limitPrice) ≠ 0 →
      (s0.readU8 (op + OrdOff.makerIsBuy) ≠ 0 → execP ≤ s0.readU64 (op + OrdOff.limitPrice)) ∧
      (s0.readU8 (op + OrdOff.makerIsBuy) = 0 → s0.readU64 (op + OrdOff.limitPrice) ≤ execP)) ∧
    ((s0.readU8 (op + OrdOff.orderType) = OrdType.stopLoss ∨
      s0.readU8 (op + OrdOff.orderType) = OrdType.takeProfit ∨
      s0.readU8 (op + OrdOff.orderType) = OrdType.trailingStop) →
      0 < post.readU64 (op + OrdOff.remainingQty) →
      (post.readU8 (op + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0) ∧
    SlotStepDrop d s0 post slotIdx.toNat fillQ.toNat ∧
    NonMatchedPres d slotIdx.toNat s0 post ∧
    TryLegElig d oPtr qOff slotIdx curSlot s0 post)

private theorem u64_ofNat_toNat_eq (x : UInt64) : UInt64.ofNat x.toNat = x := by
  apply UInt64.toNat_inj.mp
  exact u64_ofNat_small_toNat x.toNat_lt

private theorem quote_write_inv {d qOff v : Ptr} {mSlot : Nat} {s : SvmState}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 8 ≤ 144) :
    SlotInvariants d s (s.writeU64 (d + qOff) v) ∧
    NonMatchedPres d mSlot s (s.writeU64 (d + qOff) v) ∧
    (∀ i, i < 8 →
      (s.writeU64 (d + qOff) v).readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
      s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)) := by
  have hQNW : (d + qOff).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hOut : ∀ x : Ptr, d.toNat + 256 ≤ x.toNat → x.toNat < d.toNat + 896 →
      (s.writeU64 (d + qOff) v).mem x = s.mem x := by
    intro x hx1 hx2
    have hDQ : (d + qOff).toNat = d.toNat + qOff.toNat := u64_add_toNat_noWrap (by omega)
    exact writeU64_mem_outside hQNW (by omega)
  refine ⟨SlotInvariants.of_orders_eq hd hOut, NonMatchedPres.of_orders_eq hd hOut, fun i hi => ?_⟩
  have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
    rw [u64_ofNat_small_toNat (by omega)]
    omega)
  rw [u64_ofNat_small_toNat (by omega)] at hPi
  apply readU64_eq_of_mem_eq
  intro k hk
  have hO : OrdOff.remainingQty.toNat = 32 := rfl
  have hB : (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty).toNat = d.toNat + 256 + i * 80 + 32 := by
    rw [u64_add_toNat_noWrap (by omega), hPi, hO]
  have hX := u64_add_ofNat_toNat_noWrap (a := orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)
    (k := k) (by omega)
  exact hOut _ (by omega) (by omega)

private def PostDecInv (d slotIdx fillQty : Ptr) (s0 s : SvmState) : Prop :=
  let op := orderPtrAt d slotIdx
  SlotInvariants d s0 s ∧
  SlotStepDrop d s0 s slotIdx.toNat fillQty.toNat ∧
  ((s0.readU8 (op + OrdOff.orderType) = OrdType.stopLoss ∨
    s0.readU8 (op + OrdOff.orderType) = OrdType.takeProfit ∨
    s0.readU8 (op + OrdOff.orderType) = OrdType.trailingStop) →
    0 < s.readU64 (op + OrdOff.remainingQty) →
    (s.readU8 (op + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0) ∧
  NonMatchedPres d slotIdx.toNat s0 s

private theorem PostDecInv.step_remEq {d slotIdx fillQty : Ptr} {s0 s1 s2 : SvmState}
    (hs8 : slotIdx.toNat < 8)
    (h1 : PostDecInv d slotIdx fillQty s0 s1)
    (hInv : SlotInvariants d s1 s2)
    (hNM : NonMatchedPres d slotIdx.toNat s1 s2)
    (hRemEq : ∀ i, i < 8 →
      s2.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
      s1.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)) :
    PostDecInv d slotIdx fillQty s0 s2 := by
  obtain ⟨hI1, ⟨hLe, hProv, hDrop⟩, hL1, hNM1⟩ := h1
  have hOpEq : orderPtrAt d (UInt64.ofNat slotIdx.toNat) = orderPtrAt d slotIdx := by
    rw [u64_ofNat_toNat_eq]
  have hDecEq :
      (if (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat < 8 ∧
          (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat ≠ slotIdx.toNat then
        (s0.readU64 (orderPtrAt d (UInt64.ofNat (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) +
          OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat -
        (s2.readU64 (orderPtrAt d (UInt64.ofNat (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) +
          OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat
      else 0) =
      (if (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat < 8 ∧
          (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat ≠ slotIdx.toNat then
        (s0.readU64 (orderPtrAt d (UInt64.ofNat (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) +
          OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat -
        (s1.readU64 (orderPtrAt d (UInt64.ofNat (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) +
          OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat
      else 0) := by
    split
    · rename_i hC
      rw [hRemEq _ hC.1]
    · rfl
  refine ⟨hI1.trans hInv, ⟨by rwa [hDecEq], fun hPos => hProv (by rwa [← hDecEq]), fun i hi => ?_⟩, ?_,
    hNM1.trans hNM⟩
  · dsimp only
    rw [hRemEq i hi, hDecEq]
    exact hDrop i hi
  · intro hOt hPos2
    have hSlot := hInv slotIdx.toNat hs8
    rw [hOpEq] at hSlot
    have hPos1 : 0 < s1.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty) :=
      UInt64.lt_of_lt_of_le hPos2 hSlot.2.2.2.2.2.2.2.2.1
    exact hSlot.2.2.2.2.2.2.2.2.2.2.2.1 (hL1 hOt hPos1)

private theorem phase5_quote_commit
    {d oPtr qOff slotIdx curSlot execP fillQty : Ptr} {s0 s post : SvmState} {b : Bool}
    (hd : d.toNat + 896 < 2 ^ 64) (hs8 : slotIdx.toNat < 8)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 16 ≤ 144)
    (hAct : s0.readU8 (orderPtrAt d slotIdx + OrdOff.active) ≠ 0)
    (hMid : s0.readU64 (orderPtrAt d slotIdx + OrdOff.marketId) = s0.readU64 (oPtr + 8))
    (hSide : ((s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) != 0) =
      !((s0.readU8 oPtr != 1 && s0.readU8 (oPtr + 1) != 0) ||
        (s0.readU8 oPtr == 1 && s0.readU8 (oPtr + 1) == 0))))
    (hFillLe : fillQty ≤ s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty))
    (hMakerLim : s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≠ 0 →
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0 →
        execP ≤ s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice)) ∧
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) = 0 →
        s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≤ execP))
    (hElig : PreElig d oPtr slotIdx curSlot execP fillQty s0)
    (hLastSl : s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.twap →
      s.readU64 (orderPtrAt d slotIdx + OrdOff.lastFillSlot) = curSlot)
    (hPD : PostDecInv d slotIdx fillQty s0 s)
    (hRun : (do
      storeU64 d qOff execP
      storeU64 d (qOff + 8) fillQty
      return true) s = .ok b post) :
    TryBooksGoal d oPtr qOff slotIdx curSlot s0 post b := by
  simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, Pure.pure, SolanaM.pure] at hRun
  cases hRun
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hQ8 : (qOff + 8).toNat = qOff.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by
      rw [h8]
      omega), h8]
  have hDQ : (d + qOff).toNat = d.toNat + qOff.toNat := u64_add_toNat_noWrap (by omega)
  have hDQ8 : (d + (qOff + 8)).toNat = d.toNat + qOff.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), hQ8]
    omega
  have ⟨hI1, hNM1, hR1⟩ := quote_write_inv (d := d) (qOff := qOff) (v := execP)
    (mSlot := slotIdx.toNat) (s := s) hd hQlo (by omega)
  have ⟨hI2, hNM2, hR2⟩ := quote_write_inv (d := d) (qOff := qOff + 8) (v := fillQty)
    (mSlot := slotIdx.toNat) (s := s.writeU64 (d + qOff) execP) hd (by omega) (by omega)
  have hPD' := hPD.step_remEq hs8 (hI1.trans hI2) (hNM1.trans hNM2) fun i hi => (hR2 i hi).trans (hR1 i hi)
  have hExecEq : ((s.writeU64 (d + qOff) execP).writeU64 (d + (qOff + 8)) fillQty).readU64 (d + qOff) = execP := by
    have h1 := readU64_writeU64_disj (s := s.writeU64 (d + qOff) execP)
      (p := d + qOff) (q := d + (qOff + 8)) (v := fillQty) (by omega) (by omega) (Or.inr (by omega))
    rw [h1, SvmState.readU64_writeU64_same]
  have hFillEq : ((s.writeU64 (d + qOff) execP).writeU64 (d + (qOff + 8)) fillQty).readU64 (d + (qOff + 8)) = fillQty :=
    SvmState.readU64_writeU64_same ..
  have hOpEq : orderPtrAt d (UInt64.ofNat slotIdx.toNat) = orderPtrAt d slotIdx := by
    rw [u64_ofNat_toNat_eq]
  have hLastSl' : s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.twap →
      ((s.writeU64 (d + qOff) execP).writeU64 (d + (qOff + 8)) fillQty).readU64
        (orderPtrAt d slotIdx + OrdOff.lastFillSlot) = curSlot := by
    intro hTw
    have hP2 := quote_write_pres_lastFill (d := d) (qOff := qOff + 8) (v := fillQty)
      (mSlot := slotIdx.toNat) (s := s.writeU64 (d + qOff) execP) hd hs8 (by omega) (by omega)
    have hP1 := quote_write_pres_lastFill (d := d) (qOff := qOff) (v := execP)
      (mSlot := slotIdx.toNat) (s := s) hd hs8 hQlo (by omega)
    rw [hOpEq] at hP2 hP1
    exact (hP2.trans hP1).trans (hLastSl hTw)
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  dsimp only
  rw [hExecEq, hFillEq]
  refine ⟨hPD'.1, hAct, hMid, hSide, hFillLe, hMakerLim, hPD'.2.2.1, hPD'.2.1, hPD'.2.2.2, ?_⟩
  unfold TryLegElig
  dsimp only
  rw [hExecEq, hFillEq]
  obtain ⟨e1, e2, e3, e4, e5, eFok, e7, e8, e9, e10, eFillPos⟩ := hElig
  have hFullRemZ : fillQty = s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty) →
      ((s.writeU64 (d + qOff) execP).writeU64 (d + (qOff + 8)) fillQty).readU64
        (orderPtrAt d slotIdx + OrdOff.remainingQty) = 0 := by
    intro hFull
    have hDrop := hPD'.2.1.2.2 slotIdx.toNat hs8
    dsimp only at hDrop
    rw [hOpEq] at hDrop
    have hLe := UInt64.le_iff_toNat_le.mp (hPD'.1 slotIdx.toNat hs8).2.2.2.2.2.2.2.2.1
    rw [hOpEq] at hLe
    have hFullNat : fillQty.toNat =
        (s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty)).toNat := congrArg UInt64.toNat hFull
    have hZ : (((s.writeU64 (d + qOff) execP).writeU64 (d + (qOff + 8)) fillQty).readU64
        (orderPtrAt d slotIdx + OrdOff.remainingQty)).toNat = 0 := by
      rw [hFullNat] at hDrop
      simp only [↓reduceIte] at hDrop
      split at hDrop
      · omega
      · omega
    exact UInt64.toNat_inj.mp hZ
  refine ⟨e1, e2, e3, e4, e5, ?_, e7, e8, e9, ?_, eFillPos⟩
  · intro hF
    constructor
    · intro hNeTw
      rcases eFok hF with hFull | ⟨hTw, _⟩
      · exact hFullRemZ hFull
      · exact absurd hTw hNeTw
    · intro _
      rcases eFok hF with hFull | ⟨_, hEqT⟩
      · exact Or.inl (hFullRemZ hFull)
      · exact Or.inr hEqT
  · intro hTw
    obtain ⟨t1, t2, t3⟩ := e10 hTw
    exact ⟨t1, t2, t3, hLastSl' hTw⟩

private abbrev commitTailProg (d qOff slotIdx curSlot mid execP fillQty : UInt64)
    (rem : UInt64) (flags otype : UInt8) : SolanaM Bool := do
  let op := orderPtrAt d slotIdx
  let isTriggered : Bool := (flags &&& OrdFlag.triggered) != 0
  let rem' := rem - fillQty
  if rem' > 0 && !isTriggered &&
      (otype == OrdType.stopLoss || otype == OrdType.takeProfit || otype == OrdType.trailingStop) then
    storeU8 op OrdOff.flags (flags ||| OrdFlag.triggered)
  let oco8 ← loadU8 op OrdOff.ocoLink
  storeU64 op OrdOff.remainingQty rem'
  if rem' == 0 then
    storeU8 op OrdOff.active 0
    storeU8 op OrdOff.ocoLink OCO_NONE
  if otype == OrdType.twap then
    storeU64 op OrdOff.lastFillSlot curSlot
  let ocoSlot := oco8.toUInt64
  if ocoSlot < MAX_ORDERS && ocoSlot != slotIdx then
    let ocoPtr := orderPtrAt d ocoSlot
    if (← loadU8 ocoPtr OrdOff.active) != 0 && (← loadU64 ocoPtr OrdOff.marketId) == mid then
      let ocoRem ← loadU64 ocoPtr OrdOff.remainingQty
      let ocoDec := if fillQty < ocoRem then fillQty else ocoRem
      let ocoRem' := ocoRem - ocoDec
      storeU64 ocoPtr OrdOff.remainingQty ocoRem'
      if ocoRem' == 0 then
        storeU8 ocoPtr OrdOff.active 0
        storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
        storeU8 op     OrdOff.ocoLink OCO_NONE
      else if rem' == 0 then
        storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
  storeU64 d qOff       execP
  storeU64 d (qOff + 8) fillQty
  return true

private theorem phase4_oco_step {d oPtr qOff slotIdx curSlot fillQty mid rem' : UInt64} {oco8 : UInt8}
    {s0 s post : SvmState} {b : Bool} {k : PUnit → SolanaM Bool}
    (hd : d.toNat + 896 < 2 ^ 64) (hs8 : slotIdx.toNat < 8)
    (hOco0 : oco8 = s0.readU8 (orderPtrAt d slotIdx + OrdOff.ocoLink))
    (hMid0 : s0.readU64 (orderPtrAt d slotIdx + OrdOff.marketId) = mid)
    (hNoOcoYet : ∀ i, i < 8 →
      let p := orderPtrAt d (UInt64.ofNat i)
      (s0.readU64 (p + OrdOff.remainingQty)).toNat - (s.readU64 (p + OrdOff.remainingQty)).toNat =
        if i = slotIdx.toNat then fillQty.toNat else 0)
    (hPD : PostDecInv d slotIdx fillQty s0 s)
    (hLastSl : s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.twap →
      s.readU64 (orderPtrAt d slotIdx + OrdOff.lastFillSlot) = curSlot)
    (hk : ∀ t, PostDecInv d slotIdx fillQty s0 t →
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.twap →
        t.readU64 (orderPtrAt d slotIdx + OrdOff.lastFillSlot) = curSlot) →
      k () t = .ok b post →
      TryBooksGoal d oPtr qOff slotIdx curSlot s0 post b)
    (hRun :
      (if (decide (oco8.toUInt64 < MAX_ORDERS) && oco8.toUInt64 != slotIdx) = true then
         let ocoPtr := orderPtrAt d oco8.toUInt64
         do
         let b1 ← loadU8 ocoPtr OrdOff.active
         let b2 ← loadU64 ocoPtr OrdOff.marketId
         if (b1 != 0 && b2 == mid) = true then do
           let ocoRem ← loadU64 ocoPtr OrdOff.remainingQty
           let ocoDec := if fillQty < ocoRem then fillQty else ocoRem
           let ocoRem' := ocoRem - ocoDec
           storeU64 ocoPtr OrdOff.remainingQty ocoRem'
           if (ocoRem' == 0) = true then do
             storeU8 ocoPtr OrdOff.active 0
             storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
             let r ← storeU8 (orderPtrAt d slotIdx) OrdOff.ocoLink OCO_NONE
             k r
           else if (rem' == 0) = true then do
             let r ← storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
             k r
           else k ()
         else k ()
       else k ()) s = .ok b post) :
    TryBooksGoal d oPtr qOff slotIdx curSlot s0 post b := by
  have hOpEq : orderPtrAt d (UInt64.ofNat slotIdx.toNat) = orderPtrAt d slotIdx := by
    rw [u64_ofNat_toNat_eq]
  by_cases hOco : (decide (oco8.toUInt64 < MAX_ORDERS) && oco8.toUInt64 != slotIdx) = true
  · rw [ite_eq_left hOco] at hRun
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hOco
    have hOcoLt : oco8.toUInt64.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hOco.1
    have hOcoNe : oco8.toUInt64.toNat ≠ slotIdx.toNat := fun e => hOco.2 (UInt64.toNat_inj.mp e)
    have hOcoEq : orderPtrAt d (UInt64.ofNat oco8.toUInt64.toNat) = orderPtrAt d oco8.toUInt64 := by
      rw [u64_ofNat_toNat_eq]
    obtain ⟨b1, s1, h1, hRun⟩ := step_bind hRun
    cases h1
    obtain ⟨b2, s2, h2, hRun⟩ := step_bind hRun
    cases h2
    by_cases hM : (s.readU8 (orderPtrAt d oco8.toUInt64 + OrdOff.active) != 0 &&
        s.readU64 (orderPtrAt d oco8.toUInt64 + OrdOff.marketId) == mid) = true
    · rw [ite_eq_left hM] at hRun
      have hMidPartner : s0.readU64 (orderPtrAt d (UInt64.ofNat oco8.toUInt64.toNat) + OrdOff.marketId) =
          s0.readU64 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.marketId) := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hM
        have hS := (hPD.1 oco8.toUInt64.toNat hOcoLt).2.2.1
        rw [hOcoEq] at hS
        rw [hOpEq, hOcoEq, ← hS, hM.2, hMid0]
      obtain ⟨ocoRem, s3, h3, hRun⟩ := step_bind hRun
      cases h3
      obtain ⟨_, s4, h4, hRun⟩ := step_bind hRun
      cases h4
      let ocoDec := if fillQty < s.readU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) then
        fillQty else s.readU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty)
      let ocoRem' := s.readU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) - ocoDec
      have hDecLe : ocoDec ≤ s.readU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) := by
        dsimp only [ocoDec]
        split
        · rename_i h
          exact UInt64.le_of_lt h
        · exact UInt64.le_refl _
      have hDecLeFill : ocoDec.toNat ≤ fillQty.toNat := by
        dsimp only [ocoDec]
        split
        · exact Nat.le_refl _
        · rename_i h
          have : ¬ fillQty.toNat < (s.readU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty)).toNat :=
            fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)
          omega
      have ⟨hI0, hD0, _⟩ := slot_dec_rem_inv (d := d) (s := s) (k := oco8.toUInt64.toNat)
        (dec := ocoDec) hd hOcoLt (by rwa [hOcoEq])
      rw [hOcoEq] at hI0
      let sDec := if ocoRem' = 0 then
          (s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.active) 0
         else s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem'
      have hOcoLinkEq : (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat =
          oco8.toUInt64.toNat := by
        rw [hOpEq, ← hOco0, UInt8.toNat_toUInt64]
      have hDropStep : ∀ i, i < 8 →
          let p := orderPtrAt d (UInt64.ofNat i)
          (s0.readU64 (p + OrdOff.remainingQty)).toNat - (sDec.readU64 (p + OrdOff.remainingQty)).toNat =
            (if i = slotIdx.toNat then fillQty.toNat else 0) +
            (if i = oco8.toUInt64.toNat then ocoDec.toNat else 0) := by
        intro i hi
        have hLe1 := UInt64.le_iff_toNat_le.mp (hPD.1 i hi).2.2.2.2.2.2.2.2.1
        have hLe2 := UInt64.le_iff_toNat_le.mp (hI0 i hi).2.2.2.2.2.2.2.2.1
        have h1 := hNoOcoYet i hi
        have h2 := hD0 i hi
        rw [hOcoEq] at h2
        dsimp only [sDec, ocoRem'] at h1 h2 hLe1 hLe2 ⊢
        omega
      have hOcoDecVal : (s0.readU64 (orderPtrAt d (UInt64.ofNat oco8.toUInt64.toNat) +
          OrdOff.remainingQty)).toNat -
          (sDec.readU64 (orderPtrAt d (UInt64.ofNat oco8.toUInt64.toNat) + OrdOff.remainingQty)).toNat =
          ocoDec.toNat := by
        have h := hDropStep oco8.toUInt64.toNat hOcoLt
        dsimp only at h
        simp only [hOcoNe, ↓reduceIte, Nat.zero_add] at h
        exact h
      have hNMDec : NonMatchedPres d slotIdx.toNat s sDec := by
        have h := slot_dec_rem_nonMatched (d := d) (s := s) (mSlot := slotIdx.toNat)
          (k := oco8.toUInt64.toNat) (dec := ocoDec) hd hOcoLt
        rwa [hOcoEq] at h
      have hPDDec : PostDecInv d slotIdx fillQty s0 sDec := by
        refine ⟨hPD.1.trans hI0, ?_, ?_, hPD.2.2.2.trans hNMDec⟩
        · unfold SlotStepDrop
          dsimp only
          have hIte : (if oco8.toUInt64.toNat < 8 ∧ oco8.toUInt64.toNat ≠ slotIdx.toNat then
              (s0.readU64 (orderPtrAt d (UInt64.ofNat oco8.toUInt64.toNat) +
                OrdOff.remainingQty)).toNat -
              (sDec.readU64 (orderPtrAt d (UInt64.ofNat oco8.toUInt64.toNat) +
                OrdOff.remainingQty)).toNat else 0) = ocoDec.toNat := by
            split
            · exact hOcoDecVal
            · rename_i hN
              exact absurd ⟨hOcoLt, hOcoNe⟩ hN
          rw [hOcoLinkEq, hIte]
          exact ⟨hDecLeFill, fun _ => ⟨hOcoLt, hOcoNe, rfl, hMidPartner⟩, hDropStep⟩
        · intro hOt hPos
          have hSlot := hI0 slotIdx.toNat hs8
          rw [hOpEq] at hSlot
          have hPos1 : 0 < s.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty) :=
            UInt64.lt_of_lt_of_le hPos hSlot.2.2.2.2.2.2.2.2.1
          exact hSlot.2.2.2.2.2.2.2.2.2.2.2.1 (hPD.2.2.1 hOt hPos1)
      have hLastDec : s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.twap →
          sDec.readU64 (orderPtrAt d slotIdx + OrdOff.lastFillSlot) = curSlot := by
        intro hTw
        have hP := slot_dec_rem_pres_lastFill (d := d) (s := s) (mSlot := slotIdx.toNat)
          (k := oco8.toUInt64.toNat) (dec := ocoDec) hd hs8 hOcoLt
        dsimp only at hP
        rw [hOpEq, hOcoEq] at hP
        exact hP.trans (hLastSl hTw)
      by_cases hOZ : (ocoRem' == 0) = true
      · rw [ite_eq_left hOZ] at hRun
        have hOZ' : ocoRem' = 0 := beq_iff_eq.mp hOZ
        have hPDDec' : PostDecInv d slotIdx fillQty s0
            ((s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').writeU8
              (orderPtrAt d oco8.toUInt64 + OrdOff.active) 0) := by
          dsimp only [sDec] at hPDDec
          rwa [ite_eq_left hOZ'] at hPDDec
        have hLastDec' : s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.twap →
            ((s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').writeU8
              (orderPtrAt d oco8.toUInt64 + OrdOff.active) 0).readU64
              (orderPtrAt d slotIdx + OrdOff.lastFillSlot) = curSlot := by
          dsimp only [sDec] at hLastDec
          rwa [ite_eq_left hOZ'] at hLastDec
        obtain ⟨_, s5, h5, hRun⟩ := step_bind hRun
        cases h5
        obtain ⟨_, s6, h6, hRun⟩ := step_bind hRun
        cases h6
        obtain ⟨_, s7, h7, hRun⟩ := step_bind hRun
        cases h7
        have ⟨hI1, hR1⟩ := slot_writeU8_oco_inv (d := d) (k := oco8.toUInt64.toNat)
          (s := (s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.active) 0) hd hOcoLt
        rw [hOcoEq] at hI1 hR1
        have hNM1 := slot_writeU8_oco_nonMatched (d := d) (mSlot := slotIdx.toNat) (k := oco8.toUInt64.toNat)
          (s := (s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.active) 0) hd hOcoLt
        rw [hOcoEq] at hNM1
        have ⟨hI2, hR2⟩ := slot_writeU8_oco_inv (d := d) (k := slotIdx.toNat)
          (s := ((s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.active) 0).writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.ocoLink) OCO_NONE) hd hs8
        rw [hOpEq] at hI2 hR2
        have hNM2 := slot_writeU8_oco_nonMatched (d := d) (mSlot := slotIdx.toNat) (k := slotIdx.toNat)
          (s := ((s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.active) 0).writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.ocoLink) OCO_NONE) hd hs8
        rw [hOpEq] at hNM2
        have hL1 := slot_writeU8_oco_pres_lastFill (d := d) (mSlot := slotIdx.toNat) (k := oco8.toUInt64.toNat)
          (s := (s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.active) 0) hd hs8 hOcoLt
        rw [hOpEq, hOcoEq] at hL1
        have hL2 := slot_writeU8_oco_pres_lastFill (d := d) (mSlot := slotIdx.toNat) (k := slotIdx.toNat)
          (s := ((s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.active) 0).writeU8
            (orderPtrAt d oco8.toUInt64 + OrdOff.ocoLink) OCO_NONE) hd hs8 hs8
        rw [hOpEq] at hL2
        exact hk _ (hPDDec'.step_remEq hs8 (hI1.trans hI2) (hNM1.trans hNM2)
          fun i hi => (hR2 i hi).trans (hR1 i hi))
          (fun hTw => (hL2.trans hL1).trans (hLastDec' hTw)) hRun
      · rw [ite_eq_right hOZ] at hRun
        have hONZ' : ocoRem' ≠ 0 := fun e => hOZ (beq_iff_eq.mpr e)
        have hPDDec' : PostDecInv d slotIdx fillQty s0
            (s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem') := by
          dsimp only [sDec] at hPDDec
          rwa [ite_eq_right hONZ'] at hPDDec
        have hLastDec' : s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.twap →
            (s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem').readU64
              (orderPtrAt d slotIdx + OrdOff.lastFillSlot) = curSlot := by
          dsimp only [sDec] at hLastDec
          rwa [ite_eq_right hONZ'] at hLastDec
        by_cases hRZ : (rem' == 0) = true
        · rw [ite_eq_left hRZ] at hRun
          obtain ⟨_, s5, h5, hRun⟩ := step_bind hRun
          cases h5
          have ⟨hI1, hR1⟩ := slot_writeU8_oco_inv (d := d) (k := oco8.toUInt64.toNat)
            (s := s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem')
            hd hOcoLt
          rw [hOcoEq] at hI1 hR1
          have hNM1 := slot_writeU8_oco_nonMatched (d := d) (mSlot := slotIdx.toNat) (k := oco8.toUInt64.toNat)
            (s := s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem')
            hd hOcoLt
          rw [hOcoEq] at hNM1
          have hL1 := slot_writeU8_oco_pres_lastFill (d := d) (mSlot := slotIdx.toNat) (k := oco8.toUInt64.toNat)
            (s := s.writeU64 (orderPtrAt d oco8.toUInt64 + OrdOff.remainingQty) ocoRem')
            hd hs8 hOcoLt
          rw [hOpEq, hOcoEq] at hL1
          exact hk _ (hPDDec'.step_remEq hs8 hI1 hNM1 hR1) (fun hTw => hL1.trans (hLastDec' hTw)) hRun
        · rw [ite_eq_right hRZ] at hRun
          exact hk _ hPDDec' hLastDec' hRun
    · rw [ite_eq_right hM] at hRun
      exact hk _ hPD hLastSl hRun
  · rw [ite_eq_right hOco] at hRun
    exact hk _ hPD hLastSl hRun

private theorem commit_full_tail
    {d oPtr qOff slotIdx curSlot execP fillQty : UInt64} {s0 s post : SvmState} {b : Bool}
    (hd : d.toNat + 896 < 2 ^ 64) (hAcc : ACC_MEM_LO.toNat ≤ d.toNat)
    (hs8 : slotIdx.toNat < 8)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 16 ≤ 144)
    (hGe : MemGeEq s0 s)
    (hAct : s0.readU8 (orderPtrAt d slotIdx + OrdOff.active) ≠ 0)
    (hMid : s0.readU64 (orderPtrAt d slotIdx + OrdOff.marketId) = s0.readU64 (oPtr + 8))
    (hSide : ((s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) != 0) =
      !((s0.readU8 oPtr != 1 && s0.readU8 (oPtr + 1) != 0) ||
        (s0.readU8 oPtr == 1 && s0.readU8 (oPtr + 1) == 0))))
    (hFillLe : fillQty ≤ s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty))
    (hMakerLim : s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≠ 0 →
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0 →
        execP ≤ s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice)) ∧
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) = 0 →
        s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≤ execP))
    (hElig : PreElig d oPtr slotIdx curSlot execP fillQty s0)
    (hRun : commitTailProg d qOff slotIdx curSlot (s0.readU64 (oPtr + 8)) execP fillQty
      (s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty))
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags))
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType)) s = .ok b post) :
    TryBooksGoal d oPtr qOff slotIdx curSlot s0 post b := by
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hInv0 : SlotInvariants d s0 s := SlotInvariants.of_orders_eq hd fun x hx1 _ => hGe x (by omega)
  have hNM0 : NonMatchedPres d slotIdx.toNat s0 s :=
    NonMatchedPres.of_orders_eq hd fun x hx1 _ => hGe x (by omega)
  have hOpEq : orderPtrAt d (UInt64.ofNat slotIdx.toNat) = orderPtrAt d slotIdx := by
    rw [u64_ofNat_toNat_eq]
  have hP := orderPtrAt_toNat hd hs8
  have hRemS : s.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty) =
      s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty) := by
    have hO : OrdOff.remainingQty.toNat = 32 := rfl
    exact hGe.readU64 (by
      rw [u64_add_toNat_noWrap (by omega), hP, hO]
      omega) (by
      rw [u64_add_toNat_noWrap (by omega), hP, hO]
      omega)
  have hFlagsS : s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) =
      s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags) := by
    have hO : OrdOff.flags.toNat = 3 := rfl
    exact hGe.readU8 (by
      rw [u64_add_toNat_noWrap (by omega), hP, hO]
      omega)
  let op := orderPtrAt d slotIdx
  let rem := s0.readU64 (op + OrdOff.remainingQty)
  let flags := s0.readU8 (op + OrdOff.flags)
  let isTriggered : Bool := (flags &&& OrdFlag.triggered) != 0
  let otype := s0.readU8 (op + OrdOff.orderType)
  let rem' := rem - fillQty
  let qTail : PUnit → SolanaM Bool := fun _ => do
    storeU64 d qOff execP
    storeU64 d (qOff + 8) fillQty
    return true
  have hRemAllS : ∀ i, i < 8 →
      s.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
      s0.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) := by
    intro i hi
    have hPi := orderPtrAt_toNat hd (slotIdx := UInt64.ofNat i) (by
      rw [u64_ofNat_small_toNat (by omega)]
      omega)
    rw [u64_ofNat_small_toNat (by omega)] at hPi
    have hO : OrdOff.remainingQty.toNat = 32 := rfl
    exact hGe.readU64 (by
      rw [u64_add_toNat_noWrap (by omega), hPi, hO]
      omega) (by
      rw [u64_add_toNat_noWrap (by omega), hPi, hO]
      omega)
  have hOcoS : s.readU8 (orderPtrAt d slotIdx + OrdOff.ocoLink) =
      s0.readU8 (orderPtrAt d slotIdx + OrdOff.ocoLink) := by
    have hO : OrdOff.ocoLink.toNat = 4 := rfl
    exact hGe.readU8 (by
      rw [u64_add_toNat_noWrap (by omega), hP, hO]
      omega)
  have hContA : ∀ sA,
      SlotInvariants d s0 sA →
      NonMatchedPres d slotIdx.toNat s0 sA →
      (∀ i, i < 8 →
        sA.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty) =
        s0.readU64 (orderPtrAt d (UInt64.ofNat i) + OrdOff.remainingQty)) →
      sA.readU8 (op + OrdOff.ocoLink) = s0.readU8 (op + OrdOff.ocoLink) →
      ((otype = OrdType.stopLoss ∨ otype = OrdType.takeProfit ∨ otype = OrdType.trailingStop) →
        0 < rem' → (sA.readU8 (op + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0) →
      (do
        let oco8 ← loadU8 op OrdOff.ocoLink
        storeU64 op OrdOff.remainingQty rem'
        if rem' == 0 then
          storeU8 op OrdOff.active 0
          storeU8 op OrdOff.ocoLink OCO_NONE
        if otype == OrdType.twap then
          storeU64 op OrdOff.lastFillSlot curSlot
        let ocoSlot := oco8.toUInt64
        if ocoSlot < MAX_ORDERS && ocoSlot != slotIdx then
          let ocoPtr := orderPtrAt d ocoSlot
          if (← loadU8 ocoPtr OrdOff.active) != 0 &&
              (← loadU64 ocoPtr OrdOff.marketId) == s0.readU64 (oPtr + 8) then
            let ocoRem ← loadU64 ocoPtr OrdOff.remainingQty
            let ocoDec := if fillQty < ocoRem then fillQty else ocoRem
            let ocoRem' := ocoRem - ocoDec
            storeU64 ocoPtr OrdOff.remainingQty ocoRem'
            if ocoRem' == 0 then
              storeU8 ocoPtr OrdOff.active 0
              storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
              storeU8 op     OrdOff.ocoLink OCO_NONE
            else if rem' == 0 then
              storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
        qTail ()) sA = .ok b post →
      TryBooksGoal d oPtr qOff slotIdx curSlot s0 post b := by
    intro sA hInvA hNMA hRemAllA hOcoA hLatA hA
    have hRemA : sA.readU64 (op + OrdOff.remainingQty) = rem := by
      have h := hRemAllA slotIdx.toNat hs8
      rwa [hOpEq] at h
    obtain ⟨oco8, sA1, hOco, hA⟩ := step_bind hA
    cases hOco
    let oco8 := sA.readU8 (op + OrdOff.ocoLink)
    obtain ⟨_, sB1, hRemSt, hA⟩ := step_bind hA
    cases hRemSt
    have hContB : ∀ sB, PostDecInv d slotIdx fillQty s0 sB →
        (∀ i, i < 8 →
          let p := orderPtrAt d (UInt64.ofNat i)
          (s0.readU64 (p + OrdOff.remainingQty)).toNat - (sB.readU64 (p + OrdOff.remainingQty)).toNat =
            if i = slotIdx.toNat then fillQty.toNat else 0) →
        (do
          if otype == OrdType.twap then
            storeU64 op OrdOff.lastFillSlot curSlot
          let ocoSlot := oco8.toUInt64
          if ocoSlot < MAX_ORDERS && ocoSlot != slotIdx then
            let ocoPtr := orderPtrAt d ocoSlot
            if (← loadU8 ocoPtr OrdOff.active) != 0 &&
                (← loadU64 ocoPtr OrdOff.marketId) == s0.readU64 (oPtr + 8) then
              let ocoRem ← loadU64 ocoPtr OrdOff.remainingQty
              let ocoDec := if fillQty < ocoRem then fillQty else ocoRem
              let ocoRem' := ocoRem - ocoDec
              storeU64 ocoPtr OrdOff.remainingQty ocoRem'
              if ocoRem' == 0 then
                storeU8 ocoPtr OrdOff.active 0
                storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
                storeU8 op     OrdOff.ocoLink OCO_NONE
              else if rem' == 0 then
                storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
          qTail ()) sB = .ok b post →
        TryBooksGoal d oPtr qOff slotIdx curSlot s0 post b := by
      intro sB hPDB hNoOcoB hB
      by_cases hTw : (otype == OrdType.twap) = true
      · rw [ite_eq_left hTw] at hB
        obtain ⟨_, sC, hC, hB⟩ := step_bind hB
        cases hC
        have ⟨hIC, hRC⟩ := slot_writeU64_lastFill_inv (d := d) (s := sB) (k := slotIdx.toNat) (v := curSlot) hd hs8
        rw [hOpEq] at hIC hRC
        have hNMC := slot_writeU64_lastFill_nonMatched (d := d) (s := sB) (k := slotIdx.toNat) (v := curSlot) hd hs8
        rw [hOpEq] at hNMC
        exact phase4_oco_step (k := qTail) hd hs8 hOcoA hMid
          (fun i hi => by
            dsimp only
            rw [hRC i hi]
            exact hNoOcoB i hi)
          (hPDB.step_remEq hs8 hIC hNMC hRC)
          (fun _ => SvmState.readU64_writeU64_same ..)
          (fun t hPDt hLSt hT =>
            phase5_quote_commit hd hs8 hQlo hQhi hAct hMid hSide hFillLe hMakerLim hElig hLSt hPDt hT) hB
      · rw [ite_eq_right hTw] at hB
        exact phase4_oco_step (k := qTail) hd hs8 hOcoA hMid hNoOcoB hPDB
          (fun hEq => absurd (beq_iff_eq.mpr hEq) hTw)
          (fun t hPDt hLSt hT =>
            phase5_quote_commit hd hs8 hQlo hQhi hAct hMid hSide hFillLe hMakerLim hElig hLSt hPDt hT) hB
    have ⟨hIB, hDB, hRB⟩ := slot_dec_rem_inv (d := d) (s := sA) (k := slotIdx.toNat)
      (dec := fillQty) hd hs8 (by rwa [hOpEq, hRemA])
    rw [hOpEq, hRemA] at hIB hDB hRB
    have hNMB := slot_dec_rem_nonMatched (d := d) (s := sA) (mSlot := slotIdx.toNat)
      (k := slotIdx.toNat) (dec := fillQty) hd hs8
    dsimp only at hNMB
    rw [hOpEq, hRemA] at hNMB
    by_cases hRZ : (rem' == 0) = true
    · rw [ite_eq_left hRZ] at hA
      have hRZ' : rem' = 0 := beq_iff_eq.mp hRZ
      rw [ite_eq_left hRZ'] at hIB hDB hRB hNMB
      obtain ⟨_, sB2, hB2, hA⟩ := step_bind hA
      cases hB2
      obtain ⟨_, sB3, hB3, hA⟩ := step_bind hA
      cases hB3
      have ⟨hIo, hRo⟩ := slot_writeU8_oco_inv (d := d) (k := slotIdx.toNat)
        (s := (sA.writeU64 (op + OrdOff.remainingQty) rem').writeU8 (op + OrdOff.active) 0)
        hd hs8
      rw [hOpEq] at hIo hRo
      have hNMo := slot_writeU8_oco_nonMatched (d := d) (mSlot := slotIdx.toNat) (k := slotIdx.toNat)
        (s := (sA.writeU64 (op + OrdOff.remainingQty) rem').writeU8 (op + OrdOff.active) 0)
        hd hs8
      rw [hOpEq] at hNMo
      have hNoOco : ∀ i, i < 8 →
          let p := orderPtrAt d (UInt64.ofNat i)
          (s0.readU64 (p + OrdOff.remainingQty)).toNat -
            ((((sA.writeU64 (op + OrdOff.remainingQty) rem').writeU8 (op + OrdOff.active) 0).writeU8
              (op + OrdOff.ocoLink) OCO_NONE).readU64 (p + OrdOff.remainingQty)).toNat =
            if i = slotIdx.toNat then fillQty.toNat else 0 := by
        intro i hi
        dsimp only
        rw [hRo i hi, ← hRemAllA i hi]
        exact hDB i hi
      have hRemO : (((sA.writeU64 (op + OrdOff.remainingQty) rem').writeU8 (op + OrdOff.active) 0).writeU8
          (op + OrdOff.ocoLink) OCO_NONE).readU64 (op + OrdOff.remainingQty) = 0 := by
        have h := hRo slotIdx.toNat hs8
        rw [hOpEq] at h
        exact h.trans (hRB.trans hRZ')
      have hDropNoOco : SlotStepDrop d s0
          (((sA.writeU64 (op + OrdOff.remainingQty) rem').writeU8 (op + OrdOff.active) 0).writeU8
            (op + OrdOff.ocoLink) OCO_NONE) slotIdx.toNat fillQty.toNat := by
        unfold SlotStepDrop
        dsimp only
        have hDecZ : (if (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat < 8 ∧
            (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat ≠ slotIdx.toNat then
          (s0.readU64 (orderPtrAt d (UInt64.ofNat (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) +
            OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat -
          ((((sA.writeU64 (op + OrdOff.remainingQty) rem').writeU8 (op + OrdOff.active) 0).writeU8
            (op + OrdOff.ocoLink) OCO_NONE).readU64 (orderPtrAt d (UInt64.ofNat (s0.readU8 (orderPtrAt d
            (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat
        else 0) = 0 := by
          split
          · rename_i hC
            have h := hNoOco _ hC.1
            dsimp only at h
            simp only [hC.2, ↓reduceIte] at h
            exact h
          · rfl
        rw [hDecZ]
        exact ⟨Nat.zero_le _, fun hc => absurd hc (by decide), fun i hi => by
          simp only [ite_self, Nat.add_zero]
          exact hNoOco i hi⟩
      refine hContB _ ⟨hInvA.trans (hIB.trans hIo), hDropNoOco, ?_, hNMA.trans (hNMB.trans hNMo)⟩ hNoOco hA
      · intro _ hPos
        rw [hRemO] at hPos
        exact absurd hPos (by decide)
    · rw [ite_eq_right hRZ] at hA
      have hRNZ' : rem' ≠ 0 := fun e => hRZ (beq_iff_eq.mpr e)
      rw [ite_eq_right hRNZ'] at hIB hDB hRB hNMB
      have hNoOco : ∀ i, i < 8 →
          let p := orderPtrAt d (UInt64.ofNat i)
          (s0.readU64 (p + OrdOff.remainingQty)).toNat -
            ((sA.writeU64 (op + OrdOff.remainingQty) rem').readU64 (p + OrdOff.remainingQty)).toNat =
            if i = slotIdx.toNat then fillQty.toNat else 0 := by
        intro i hi
        dsimp only
        rw [← hRemAllA i hi]
        exact hDB i hi
      have hDropNoOco : SlotStepDrop d s0 (sA.writeU64 (op + OrdOff.remainingQty) rem')
          slotIdx.toNat fillQty.toNat := by
        unfold SlotStepDrop
        dsimp only
        have hDecZ : (if (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat < 8 ∧
            (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat ≠ slotIdx.toNat then
          (s0.readU64 (orderPtrAt d (UInt64.ofNat (s0.readU8 (orderPtrAt d (UInt64.ofNat slotIdx.toNat) +
            OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat -
          ((sA.writeU64 (op + OrdOff.remainingQty) rem').readU64 (orderPtrAt d (UInt64.ofNat (s0.readU8
            (orderPtrAt d (UInt64.ofNat slotIdx.toNat) + OrdOff.ocoLink)).toNat) + OrdOff.remainingQty)).toNat
        else 0) = 0 := by
          split
          · rename_i hC
            have h := hNoOco _ hC.1
            dsimp only at h
            simp only [hC.2, ↓reduceIte] at h
            exact h
          · rfl
        rw [hDecZ]
        exact ⟨Nat.zero_le _, fun hc => absurd hc (by decide), fun i hi => by
          simp only [ite_self, Nat.add_zero]
          exact hNoOco i hi⟩
      refine hContB _ ⟨hInvA.trans hIB, hDropNoOco, ?_, hNMA.trans hNMB⟩ hNoOco hA
      · intro hOt hPos
        rw [hRB] at hPos
        have hLat := hLatA hOt hPos
        have hSlot := hIB slotIdx.toNat hs8
        rw [hOpEq] at hSlot
        exact hSlot.2.2.2.2.2.2.2.2.2.2.2.1 hLat
  unfold commitTailProg at hRun
  by_cases hLat : (decide (rem' > 0) && !isTriggered &&
      (otype == OrdType.stopLoss || otype == OrdType.takeProfit || otype == OrdType.trailingStop)) = true
  · rw [ite_eq_left hLat] at hRun
    obtain ⟨_, sA, hA, hRun⟩ := step_bind hRun
    cases hA
    have ⟨hIA, hRA, hFA⟩ := slot_writeU8_latch_inv (d := d) (s := s) (k := slotIdx.toNat) hd hs8
    rw [hOpEq, hFlagsS] at hIA hRA hFA
    have hNMA := slot_writeU8_latch_nonMatched (d := d) (s := s) (k := slotIdx.toNat) hd hs8
    dsimp only at hNMA
    rw [hOpEq, hFlagsS] at hNMA
    have hOcoA : (s.writeU8 (op + OrdOff.flags) (flags ||| OrdFlag.triggered)).readU8
        (op + OrdOff.ocoLink) = s0.readU8 (op + OrdOff.ocoLink) := by
      have hSep := orderField_disj hd hs8 (o1 := OrdOff.flags) (o2 := OrdOff.ocoLink)
        (w1 := 1) (w2 := 1) (by decide) (by decide) (Or.inl (by decide))
      rw [hOpEq] at hSep
      have hNe : op + OrdOff.ocoLink ≠ op + OrdOff.flags := by
        intro hEq
        dsimp only [op] at hEq
        dsimp only at hSep
        rw [hEq] at hSep
        omega
      simpa [SvmState.readU8, SvmState.writeU8, hNe] using hOcoS
    exact hContA _ (hInv0.trans hIA) (hNM0.trans hNMA)
      (fun i hi => (hRA i hi).trans (hRemAllS i hi)) hOcoA (fun _ _ => hFA) hRun
  · rw [ite_eq_right hLat] at hRun
    refine hContA s hInv0 hNM0 hRemAllS hOcoS ?_ hRun
    intro hOt hPos
    by_cases hTr : (flags &&& OrdFlag.triggered) ≠ 0
    · rwa [hFlagsS]
    · exfalso
      apply hLat
      have hB1 : decide (rem' > 0) = true := decide_eq_true hPos
      have hB2 : isTriggered = false := by
        have hEq0 : (flags &&& OrdFlag.triggered) = 0 := Classical.not_not.mp hTr
        simp [isTriggered, hEq0]
      have hB3 : (otype == OrdType.stopLoss || otype == OrdType.takeProfit ||
          otype == OrdType.trailingStop) = true := by
        rcases hOt with h | h | h
        · simp [h]
        · simp [h]
        · simp [h]
      simp [hB1, hB2, hB3]

/-! ### 2. `tryFillOrderSlot_books`, `scanAndFillSlotLoop_books`, `fillBatchOffersLoop_books` -/

private theorem act_mulDiv_memGe {a b c q : UInt64} {s t : SvmState}
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Math.mulDiv64 a b c s = .ok q t) :
    MemGeEq s t ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat - 8 ≤ t.stackSp.toNat := by
  have ⟨hFr, hSt⟩ := of_act (act_mulDiv (W := fun _ => False)) hLo h
  refine ⟨fun x hx => hFr.mem x (fun hBad => by
    rcases hBad with hLt | hF
    · exact absurd hLt (Nat.not_lt.mpr (Nat.le_trans hHi hx))
    · exact False.elim hF), Nat.le_trans hSt.2 hHi, hSt.1⟩

private theorem act_mulDivCeil_memGe {a b c q : UInt64} {s t : SvmState}
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Math.mulDiv64Ceil a b c s = .ok q t) :
    MemGeEq s t ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat - 8 ≤ t.stackSp.toNat := by
  have ⟨hFr, hSt⟩ := of_act (act_mulDivCeil (W := fun _ => False)) hLo h
  refine ⟨fun x hx => hFr.mem x (fun hBad => by
    rcases hBad with hLt | hF
    · exact absurd hLt (Nat.not_lt.mpr (Nat.le_trans hHi hx))
    · exact False.elim hF), Nat.le_trans hSt.2 hHi, hSt.1⟩

private theorem pure_false_books {d oPtr qOff slotIdx curSlot : Ptr} {s0 s post : SvmState} {b : Bool}
    (hGe : MemGeEq s0 s) (h : (pure false : SolanaM Bool) s = .ok b post) :
    TryBooksGoal d oPtr qOff slotIdx curSlot s0 post b := by
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  exact ⟨fun _ => hGe, fun h => absurd h (by decide)⟩

private theorem not_and_not_imp {a b : Bool} (h : ¬ ((!a && !b) = true)) (ha : a = false) : b = true := by
  cases b
  · exact absurd (by simp [ha]) h
  · rfl

private theorem bne_eq_not {a b : Bool} (h : (a == b) = false) : a = !b := by
  cases a
  · cases b
    · simp at h
    · rfl
  · cases b
    · rfl
    · simp at h

private def BooksPost (d oPtr qOff slotIdx curSlot : Ptr) (s0 : SvmState) (sp : Nat)
    (m : SolanaM Bool) : Prop :=
  ∀ s post b, MemGeEq s0 s → sp ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    m s = .ok b post → TryBooksGoal d oPtr qOff slotIdx curSlot s0 post b

private theorem BooksPost.pure_false {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState} {sp : Nat} :
    BooksPost d oPtr qOff slotIdx curSlot s0 sp (pure false) :=
  fun _ _ _ hGe _ _ h => pure_false_books hGe h

private theorem BooksPost.ite {c : Prop} [Decidable c] {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState}
    {sp : Nat} {a b : SolanaM Bool}
    (ha : c → BooksPost d oPtr qOff slotIdx curSlot s0 sp a)
    (hb : ¬ c → BooksPost d oPtr qOff slotIdx curSlot s0 sp b) :
    BooksPost d oPtr qOff slotIdx curSlot s0 sp (if c then a else b) := by
  intro s post r hGe hLo hHi h
  split at h
  · exact ha (by assumption) s post r hGe hLo hHi h
  · exact hb (by assumption) s post r hGe hLo hHi h

private theorem BooksPost.bind_loadU8 {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState} {sp : Nat}
    {p off : Ptr} {f : UInt8 → SolanaM Bool}
    (hf : ∀ v, BooksPost d oPtr qOff slotIdx curSlot s0 sp (f v)) :
    BooksPost d oPtr qOff slotIdx curSlot s0 sp (loadU8 p off >>= f) := by
  intro s post r hGe hLo hHi h
  obtain ⟨v, mid, h1, h2⟩ := step_bind h
  cases h1
  exact hf _ s post r hGe hLo hHi h2

private theorem BooksPost.bind_loadU64 {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState} {sp : Nat}
    {p off : Ptr} {f : UInt64 → SolanaM Bool}
    (hf : ∀ v, BooksPost d oPtr qOff slotIdx curSlot s0 sp (f v)) :
    BooksPost d oPtr qOff slotIdx curSlot s0 sp (loadU64 p off >>= f) := by
  intro s post r hGe hLo hHi h
  obtain ⟨v, mid, h1, h2⟩ := step_bind h
  cases h1
  exact hf _ s post r hGe hLo hHi h2

private theorem BooksPost.bind_mulDivCeil {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState} {sp : Nat}
    {a b c : UInt64} {f : UInt64 → SolanaM Bool}
    (hf : ∀ q, q.toNat = (a.toNat * b.toNat + c.toNat - 1) / c.toNat →
      BooksPost d oPtr qOff slotIdx curSlot s0 sp (f q)) :
    BooksPost d oPtr qOff slotIdx curSlot s0 (sp + 8) (Math.mulDiv64Ceil a b c >>= f) := by
  intro s post r hGe hLo hHi h
  obtain ⟨q, mid, h1, h2⟩ := step_bind h
  obtain ⟨hGe1, hHi1, hLo1⟩ := act_mulDivCeil_memGe (by omega) hHi h1
  have hQNat := (Math.mulDiv64Ceil_ok_spec a b c q s mid (by omega) h1).2.1
  exact hf q hQNat mid post r (hGe.trans hGe1) (by omega) hHi1 h2

private theorem BooksPost.bind_trig {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState} {sp : Nat}
    {mkBuy : Bool} {markP maxDelta limitP slip : UInt64} {f : UInt64 → SolanaM Bool}
    (hf : ∀ ep, (ep ≠ 0 → limitP ≠ 0 →
      (mkBuy = true → ep ≤ limitP) ∧ (mkBuy = false → limitP ≤ ep)) →
      BooksPost d oPtr qOff slotIdx curSlot s0 sp (f ep)) :
    BooksPost d oPtr qOff slotIdx curSlot s0 (sp + 8)
      (computeTriggerExecPrice mkBuy markP maxDelta limitP slip >>= f) := by
  intro s post r hGe hLo hHi h
  obtain ⟨ep, mid, h1, h2⟩ := step_bind h
  obtain ⟨hGe1, hML⟩ := computeTriggerExecPrice_spec (by omega) hHi h1
  have ⟨_, hSt⟩ := of_act (computeTrig_Foot (W := fun _ => False)) (by omega) h1
  have hSt1 := hSt.1
  exact hf ep hML mid post r (hGe.trans hGe1) (by omega) (Nat.le_trans hSt.2 hHi) h2

private theorem BooksPost.mono {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState} {sp1 sp2 : Nat}
    {m : SolanaM Bool} (hle : sp1 ≤ sp2) (h : BooksPost d oPtr qOff slotIdx curSlot s0 sp1 m) :
    BooksPost d oPtr qOff slotIdx curSlot s0 sp2 m :=
  fun s post r hGe hLo hHi hm => h s post r hGe (Nat.le_trans hle hLo) hHi hm

private theorem tryFill_post_tail
    {d oPtr qOff slotIdx curSlot execP capQty maxQty maxDelta takerLim markP : UInt64}
    {mode side : UInt8} {s0 : SvmState} {sp : Nat}
    (hd : d.toNat + 896 < 2 ^ 64) (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hs8 : slotIdx.toNat < 8)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 16 ≤ 144)
    (hModeEq : mode = s0.readU8 oPtr)
    (hTakerLimEq : takerLim = s0.readU64 (oPtr + 24))
    (hMarkEq : markP = s0.readU64 (oPtr + 32))
    (hMaxDeltaNat : maxDelta.toNat =
      (s0.readU64 (oPtr + 32)).toNat * (s0.readU64 (oPtr + 40)).toNat / BPS_DEN.toNat)
    (hAct : s0.readU8 (orderPtrAt d slotIdx + OrdOff.active) ≠ 0)
    (hMid : s0.readU64 (orderPtrAt d slotIdx + OrdOff.marketId) = s0.readU64 (oPtr + 8))
    (hSide : ((s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) != 0) =
      !((s0.readU8 oPtr != 1 && s0.readU8 (oPtr + 1) != 0) ||
        (s0.readU8 oPtr == 1 && s0.readU8 (oPtr + 1) == 0))))
    (hExp : s0.readU64 (orderPtrAt d slotIdx + OrdOff.expirySlot) = 0 ∨
      curSlot ≤ s0.readU64 (orderPtrAt d slotIdx + OrdOff.expirySlot))
    (hRo : (s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.reduceOnly) ≠ 0 →
      s0.readU8 oPtr = 1)
    (hPR : (s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.pauseOnRamp) ≠ 0 →
      (s0.readU8 (oPtr + 2) &&& 3) = 0)
    (hPO : (s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.postOnly) ≠ 0 →
      s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≠ 0 ∧
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0 →
        s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≤ s0.readU64 (oPtr + 32)) ∧
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) = 0 →
        s0.readU64 (oPtr + 32) ≤ s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice)))
    (hCapInfo :
      let op := orderPtrAt d slotIdx
      let otype := s0.readU8 (op + OrdOff.orderType)
      let mkBuy := s0.readU8 (op + OrdOff.makerIsBuy)
      let flags := s0.readU8 (op + OrdOff.flags)
      let limP := s0.readU64 (op + OrdOff.limitPrice)
      let trigP := s0.readU64 (op + OrdOff.triggerPrice)
      let rem := s0.readU64 (op + OrdOff.remainingQty)
      let paramA := s0.readU64 (op + OrdOff.paramA)
      let lastSl := s0.readU64 (op + OrdOff.lastFillSlot)
      let mP := s0.readU64 (oPtr + 32)
      (capQty = rem ∨ (otype = OrdType.twap ∧ capQty = trigP ∧ capQty ≤ rem)) ∧
      otype ≤ OrdType.twap ∧
      (otype = OrdType.limit → limP ≠ 0) ∧
      ((otype = OrdType.stopLoss ∨ otype = OrdType.takeProfit ∨ otype = OrdType.trailingStop) →
        (otype = OrdType.trailingStop → trigP ≠ 0 ∧ paramA ≠ 0) ∧
        ((flags &&& OrdFlag.triggered) ≠ 0 ∨
          (otype = OrdType.stopLoss → if mkBuy ≠ 0 then trigP ≤ mP else mP ≤ trigP) ∧
          (otype = OrdType.takeProfit → if mkBuy ≠ 0 then mP ≤ trigP else trigP ≤ mP) ∧
          (otype = OrdType.trailingStop →
            let td := UInt64.ofNat ((trigP.toNat * paramA.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat)
            if mkBuy ≠ 0 then trigP + td ≤ mP else td < trigP ∧ mP ≤ trigP - td))) ∧
      (otype = OrdType.twap →
        trigP ≠ 0 ∧ capQty ≤ trigP ∧ twapReadyU64 curSlot lastSl paramA = true))
    (hML : execP ≠ 0 → s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≠ 0 →
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0 →
        execP ≤ s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice)) ∧
      (s0.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) = 0 →
        s0.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≤ execP)) :
    BooksPost d oPtr qOff slotIdx curSlot s0 sp
      (if (execP == 0 || decide (execP > MAX_PRICE)) = true then pure false
       else
         let diff := if execP ≥ markP then execP - markP else markP - execP
         let allowWide := (mode == 1 || mode == 4) && takerLim != 0
         if (!allowWide && decide (diff > maxDelta)) = true then pure false
         else
           let tb := (mode != 1 && side != 0) || (mode == 1 && side == 0)
           have jpLim : PUnit → SolanaM Bool := fun _ =>
             if ((s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.fillOrKill) != 0 &&
                 decide (maxQty < capQty)) = true then pure false
             else
               let fillQty := if maxQty < capQty then maxQty else capQty
               if (fillQty == 0) = true then pure false
               else commitTailProg d qOff slotIdx curSlot (s0.readU64 (oPtr + 8)) execP fillQty
                 (s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty))
                 (s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags))
                 (s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType))
           if (takerLim != 0) = true then
             if (tb && decide (execP > takerLim)) = true then pure false
             else if (!tb && decide (execP < takerLim)) = true then pure false
             else jpLim ()
           else jpLim ()) := by
  obtain ⟨hCapEq, hOtLe, hLimNz, hTrigOk, hTwOk⟩ := hCapInfo
  have hCapLe : capQty ≤ s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty) := by
    rcases hCapEq with rfl | ⟨_, _, hLe⟩
    · exact UInt64.le_refl _
    · exact hLe
  apply BooksPost.ite
  · intro _
    exact BooksPost.pure_false
  · intro hP0
    have hENe0 : execP ≠ 0 := fun e => hP0 (by simp [e])
    apply BooksPost.ite
    · intro _
      exact BooksPost.pure_false
    · intro hBandNot
      have hBand : ¬ ((s0.readU8 oPtr = 1 ∨ s0.readU8 oPtr = 4) ∧ s0.readU64 (oPtr + 24) ≠ 0) →
          (if s0.readU64 (oPtr + 32) ≤ execP then
             execP.toNat - (s0.readU64 (oPtr + 32)).toNat
           else
             (s0.readU64 (oPtr + 32)).toNat - execP.toNat) ≤
          (s0.readU64 (oPtr + 32)).toNat * (s0.readU64 (oPtr + 40)).toNat / BPS_DEN.toNat := by
        intro hNotWide
        have hAwFalse : ((mode == 1 || mode == 4) && takerLim != 0) = false := by
          apply Bool.eq_false_iff.mpr
          intro hT
          apply hNotWide
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hT
          rw [← hModeEq, ← hTakerLimEq]
          exact hT
        have hDiffLe : (if execP ≥ markP then execP - markP else markP - execP) ≤ maxDelta := by
          apply Classical.byContradiction
          intro hGt
          have hGt' : (if execP ≥ markP then execP - markP else markP - execP) > maxDelta :=
            UInt64.not_le.mp hGt
          apply hBandNot
          simp only [hAwFalse, Bool.not_false, Bool.true_and, decide_eq_true_eq]
          exact hGt'
        have hDiffNat := UInt64.le_iff_toNat_le.mp hDiffLe
        rw [hMaxDeltaNat, ← hMarkEq] at hDiffNat
        rw [← hMarkEq]
        by_cases hLe : markP ≤ execP
        · have hGe : execP ≥ markP := hLe
          rw [ite_eq_left hLe]
          rw [ite_eq_left hGe, UInt64.toNat_sub_of_le _ _ hLe] at hDiffNat
          exact hDiffNat
        · have hNotGe : ¬ (execP ≥ markP) := hLe
          rw [ite_eq_right hLe]
          rw [ite_eq_right hNotGe] at hDiffNat
          have hLt : execP ≤ markP := UInt64.le_of_lt (UInt64.not_le.mp hLe)
          rw [UInt64.toNat_sub_of_le _ _ hLt] at hDiffNat
          exact hDiffNat
      have hLim : BooksPost d oPtr qOff slotIdx curSlot s0 sp
          (if ((s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.fillOrKill) != 0 &&
               decide (maxQty < capQty)) = true then pure false
           else
             let fillQty := if maxQty < capQty then maxQty else capQty
             if (fillQty == 0) = true then pure false
             else commitTailProg d qOff slotIdx curSlot (s0.readU64 (oPtr + 8)) execP fillQty
               (s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty))
               (s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags))
               (s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType))) := by
        apply BooksPost.ite
        · intro _
          exact BooksPost.pure_false
        · intro hFokNot
          apply BooksPost.ite
          · intro _
            exact BooksPost.pure_false
          · intro hFillNotZero
            intro s post b hGe _ _ hRun
            have hFillPos : 0 < (if maxQty < capQty then maxQty else capQty) := by
              have hNe : (if maxQty < capQty then maxQty else capQty) ≠ 0 :=
                fun e => hFillNotZero (beq_iff_eq.mpr e)
              exact UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun h => hNe (UInt64.toNat_inj.mp h)))
            have hFillLeCap : (if maxQty < capQty then maxQty else capQty) ≤ capQty := by
              split
              · rename_i h
                exact UInt64.le_of_lt h
              · exact UInt64.le_refl _
            have hFok : (s0.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.fillOrKill) ≠ 0 →
                (if maxQty < capQty then maxQty else capQty) =
                  s0.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty) ∨
                (s0.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.twap ∧
                 (if maxQty < capQty then maxQty else capQty) =
                   s0.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice)) := by
              intro hF
              have hNotLt : ¬ maxQty < capQty := fun hLt => hFokNot (by
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
                exact ⟨hF, hLt⟩)
              rw [ite_eq_right hNotLt]
              rcases hCapEq with hR | ⟨hTw, hT, _⟩
              · exact Or.inl hR
              · exact Or.inr ⟨hTw, hT⟩
            have hElig : PreElig d oPtr slotIdx curSlot execP
                (if maxQty < capQty then maxQty else capQty) s0 :=
              ⟨hExp, hBand, hRo, hPR, hPO, hFok, hOtLe, hLimNz, hTrigOk, fun hTw =>
                let ⟨h1, h2, h3⟩ := hTwOk hTw
                ⟨h1, UInt64.le_trans hFillLeCap h2, h3⟩, hFillPos⟩
            exact commit_full_tail hd hAcc hs8 hQlo hQhi hGe hAct hMid hSide
              (UInt64.le_trans hFillLeCap hCapLe) (hML hENe0) hElig hRun
      apply BooksPost.ite
      · intro _
        apply BooksPost.ite
        · intro _
          exact BooksPost.pure_false
        · intro _
          apply BooksPost.ite
          · intro _
            exact BooksPost.pure_false
          · intro _
            exact hLim
      · intro _
        exact hLim

open Lean Meta Elab Tactic in
local elab "books_inline" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``BooksPost 8 do throwError "books_inline: not a `BooksPost` goal: {tgt}"
  let e := tgt.appArg!.consumeMData
  if let .letE _ _ v b _ := e then
    replaceMainGoal [← g.replaceTargetDefEq (mkApp tgt.appFn! (b.instantiate1 v))]
  else if e.isAppOfArity ``letFun 4 then
    let v := e.getArg! 2
    let f := e.getArg! 3
    replaceMainGoal [← g.replaceTargetDefEq (mkApp tgt.appFn! (f.beta #[v]))]
  else
    throwError "books_inline: no leading binding in {e}"

open Lean Meta Elab Tactic in
local elab "books_let_prop " pStx:term : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``BooksPost 8 do throwError "books_let_prop: not a `BooksPost` goal"
  let e := tgt.appArg!.consumeMData
  let withProg (x : Expr) : Expr := mkApp tgt.appFn! x
  let (n, ty, v, b) ←
    if let .letE n ty v b _ := e then pure (n, ty, v, b)
    else if e.isAppOfArity ``letFun 4 then
      let .lam n ty b _ := e.getArg! 3 | throwError "books_let_prop: letFun body not lam"
      pure (n, ty, e.getArg! 2, b)
    else throwError "books_let_prop: no leading binding in {e}"
  let pTy ← elabTerm pStx none
  let spec (jp : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
    mkForallFVars xs (← mkArrow pTy (withProg (mkAppN jp xs).headBeta))
  let hv ← mkFreshExprSyntheticOpaqueMVar (← spec v)
  let hbTy ← withLocalDeclD n ty fun jp => do
    withLocalDeclD `hjp (← spec jp) fun h => mkForallFVars #[jp, h] (withProg (b.instantiate1 jp))
  let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
  g.assign (mkApp2 (← mkAppM ``id #[hb]) v hv)
  replaceMainGoal [hv.mvarId!, hb.mvarId!]

open Lean Meta Elab Tactic in
local elab "books_let_otype " capStx:term ", " mlStx:term : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``BooksPost 8 do throwError "books_let_otype: not a `BooksPost` goal"
  let e := tgt.appArg!.consumeMData
  let (n, ty, v, b) ←
    if let .letE n ty v b _ := e then pure (n, ty, v, b)
    else if e.isAppOfArity ``letFun 4 then
      let .lam n ty b _ := e.getArg! 3 | throwError "books_let_otype: letFun body not lam"
      pure (n, ty, e.getArg! 2, b)
    else throwError "books_let_otype: no leading binding in {e}"
  let withProg (x : Expr) : Expr := mkApp tgt.appFn! x
  let withProg0 (x : Expr) : Expr := mkApp (mkApp tgt.appFn!.appFn! (mkNatLit 0)) x
  let capFn ← elabTerm capStx none
  let mlFn ← elabTerm mlStx none
  let spec (jp : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
    let execP := xs[1]!
    let capQty := xs[2]!
    let cTy := (mkApp capFn capQty).headBeta
    let mTy := (mkApp mlFn execP).headBeta
    let body := withProg0 (mkAppN jp xs).headBeta
    mkForallFVars xs (← mkArrow cTy (← mkArrow mTy body))
  let hv ← mkFreshExprSyntheticOpaqueMVar (← spec v)
  let hbTy ← withLocalDeclD n ty fun jp => do
    withLocalDeclD `hjp (← spec jp) fun h => mkForallFVars #[jp, h] (withProg (b.instantiate1 jp))
  let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
  g.assign (mkApp2 (← mkAppM ``id #[hb]) v hv)
  replaceMainGoal [hv.mvarId!, hb.mvarId!]

private theorem BooksPost.bind_mulDiv {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState} {sp : Nat}
    {a b c : UInt64} {f : UInt64 → SolanaM Bool}
    (hf : ∀ q, q.toNat = (a.toNat * b.toNat) / c.toNat →
      BooksPost d oPtr qOff slotIdx curSlot s0 sp (f q)) :
    BooksPost d oPtr qOff slotIdx curSlot s0 (sp + 8) (Math.mulDiv64 a b c >>= f) := by
  intro s post r hGe hLo hHi h
  obtain ⟨q, mid, h1, h2⟩ := step_bind h
  obtain ⟨hGe1, hHi1, hLo1⟩ := act_mulDiv_memGe (by omega) hHi h1
  have hQNat := (Math.mulDiv64_ok_spec a b c q s mid (by omega) h1).2.1
  exact hf q hQNat mid post r (hGe.trans hGe1) (by omega) hHi1 h2

private theorem BooksPost.bind_loadU8_s0 {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState} {sp : Nat}
    {p off : Ptr} {f : UInt8 → SolanaM Bool}
    (hp : STACK_MEM_HI.toNat ≤ (p + off).toNat)
    (hf : BooksPost d oPtr qOff slotIdx curSlot s0 sp (f (s0.readU8 (p + off)))) :
    BooksPost d oPtr qOff slotIdx curSlot s0 sp (loadU8 p off >>= f) := by
  intro s post r hGe hLo hHi h
  obtain ⟨v, mid, h1, h2⟩ := step_bind h
  cases h1
  rw [hGe.readU8 hp] at h2
  exact hf s post r hGe hLo hHi h2

private theorem BooksPost.bind_loadU64_s0 {d oPtr qOff slotIdx curSlot : Ptr} {s0 : SvmState} {sp : Nat}
    {p off : Ptr} {f : UInt64 → SolanaM Bool}
    (hp : STACK_MEM_HI.toNat ≤ (p + off).toNat) (hNW : (p + off).toNat + 8 ≤ 2 ^ 64)
    (hf : BooksPost d oPtr qOff slotIdx curSlot s0 sp (f (s0.readU64 (p + off)))) :
    BooksPost d oPtr qOff slotIdx curSlot s0 sp (loadU64 p off >>= f) := by
  intro s post r hGe hLo hHi h
  obtain ⟨v, mid, h1, h2⟩ := step_bind h
  cases h1
  rw [hGe.readU64 hp hNW] at h2
  exact hf s post r hGe hLo hHi h2

theorem tryFillOrderSlot_books {d oPtr : Ptr} {qOff slotIdx curSlot : UInt64}
    {s post : SvmState} {matched : Bool}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat)
    (hs8 : slotIdx.toNat < 8)
    (hQlo : 16 ≤ qOff.toNat) (hQhi : qOff.toNat + 16 ≤ 144)
    (hLo : 24 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : tryFillOrderSlot d oPtr qOff slotIdx curSlot s = .ok matched post) :
    TryBooksGoal d oPtr qOff slotIdx curSlot s post matched := by
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hP := orderPtrAt_toNat hd hs8
  have hOpOff : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 80 →
      STACK_MEM_HI.toNat ≤ (orderPtrAt d slotIdx + o).toNat ∧
      (orderPtrAt d slotIdx + o).toNat + w ≤ 2 ^ 64 := by
    intro o w ho
    rw [u64_add_toNat_noWrap (by omega), hP]
    omega
  unfold tryFillOrderSlot at hRun
  have hFalse (h : (pure false : SolanaM Bool) s = .ok matched post) :=
    pure_false_books (d := d) (oPtr := oPtr) (qOff := qOff) (slotIdx := slotIdx)
      (curSlot := curSlot) (MemGeEq.refl s) h
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  by_cases hAct0 : (s.readU8 (orderPtrAt d slotIdx + OrdOff.active) == 0) = true
  · rw [ite_eq_left hAct0] at hRun
    exact hFalse hRun
  rw [ite_eq_right hAct0] at hRun
  have hAct : s.readU8 (orderPtrAt d slotIdx + OrdOff.active) ≠ 0 := fun e => hAct0 (beq_iff_eq.mpr e)
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  by_cases hMidNe : (s.readU64 (orderPtrAt d slotIdx + OrdOff.marketId) != s.readU64 (oPtr + 8)) = true
  · rw [ite_eq_left hMidNe] at hRun
    exact hFalse hRun
  rw [ite_eq_right hMidNe] at hRun
  have hMid : s.readU64 (orderPtrAt d slotIdx + OrdOff.marketId) = s.readU64 (oPtr + 8) :=
    Classical.byContradiction fun h => hMidNe (bne_iff_ne.mpr h)
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  by_cases hRem0 : (s.readU64 (orderPtrAt d slotIdx + OrdOff.remainingQty) == 0) = true
  · rw [ite_eq_left hRem0] at hRun
    exact hFalse hRun
  rw [ite_eq_right hRem0] at hRun
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  by_cases hExp : (s.readU64 (orderPtrAt d slotIdx + OrdOff.expirySlot) != 0 &&
      decide (curSlot > s.readU64 (orderPtrAt d slotIdx + OrdOff.expirySlot))) = true
  · rw [ite_eq_left hExp] at hRun
    exact hFalse hRun
  rw [ite_eq_right hExp] at hRun
  have hExpOk : s.readU64 (orderPtrAt d slotIdx + OrdOff.expirySlot) = 0 ∨
      curSlot ≤ s.readU64 (orderPtrAt d slotIdx + OrdOff.expirySlot) := by
    by_cases hE0 : s.readU64 (orderPtrAt d slotIdx + OrdOff.expirySlot) = 0
    · exact Or.inl hE0
    · right
      exact Classical.byContradiction fun hGt => hExp (by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        exact ⟨hE0, UInt64.not_le.mp hGt⟩)
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  by_cases hSameSide :
      ((s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) != 0) ==
       ((s.readU8 (oPtr + 0) != 1 && s.readU8 (oPtr + 1) != 0) ||
        (s.readU8 (oPtr + 0) == 1 && s.readU8 (oPtr + 1) == 0))) = true
  · rw [ite_eq_left hSameSide] at hRun
    exact hFalse hRun
  rw [ite_eq_right hSameSide] at hRun
  have hSide : ((s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) != 0) =
      !((s.readU8 oPtr != 1 && s.readU8 (oPtr + 1) != 0) ||
        (s.readU8 oPtr == 1 && s.readU8 (oPtr + 1) == 0))) := by
    have hZ : oPtr + 0 = oPtr := UInt64.add_zero oPtr
    rw [hZ] at hSameSide
    exact bne_eq_not (Bool.eq_false_iff.mpr hSameSide)
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  by_cases hRo : ((s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.reduceOnly) != 0 &&
      s.readU8 (oPtr + 0) != 1) = true
  · rw [ite_eq_left hRo] at hRun
    exact hFalse hRun
  rw [ite_eq_right hRo] at hRun
  have hRoOk : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.reduceOnly) ≠ 0 →
      s.readU8 oPtr = 1 := by
    intro hF
    exact Classical.byContradiction fun hNe => hRo (by
      have hZ : oPtr + 0 = oPtr := UInt64.add_zero oPtr
      rw [hZ]
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨hF, hNe⟩)
  obtain ⟨_, _, hL, hRun⟩ := step_bind hRun
  cases hL
  by_cases hPR : ((s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.pauseOnRamp) != 0 &&
      (s.readU8 (oPtr + 2) &&& 3) != 0) = true
  · rw [ite_eq_left hPR] at hRun
    exact hFalse hRun
  rw [ite_eq_right hPR] at hRun
  have hPROk : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.pauseOnRamp) ≠ 0 →
      (s.readU8 (oPtr + 2) &&& 3) = 0 := by
    intro hF
    exact Classical.byContradiction fun hNe => hPR (by
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨hF, hNe⟩)
  suffices hBP : BooksPost d oPtr qOff slotIdx curSlot s 24 _ from
    hBP s post matched (MemGeEq.refl s) hLo hHi hRun
  apply BooksPost.bind_loadU8_s0 (hOpOff OrdOff.orderType 1 (by decide)).1
  apply BooksPost.bind_loadU64_s0 (hOpOff OrdOff.limitPrice 8 (by decide)).1
    (hOpOff OrdOff.limitPrice 8 (by decide)).2
  apply BooksPost.bind_loadU64_s0 (hOpOff OrdOff.triggerPrice 8 (by decide)).1
    (hOpOff OrdOff.triggerPrice 8 (by decide)).2
  apply BooksPost.bind_loadU64_s0 (hOpOff OrdOff.paramA 8 (by decide)).1
    (hOpOff OrdOff.paramA 8 (by decide)).2
  apply BooksPost.bind_mulDiv (sp := 16)
  intro maxDelta hMaxDeltaNat
  -- Join point 1: `isPostOnly`
  books_let_prop
    ((s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.postOnly) ≠ 0 →
      s.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≠ 0 ∧
      (s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0 →
        s.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≤ s.readU64 (oPtr + 32)) ∧
      (s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) = 0 →
        s.readU64 (oPtr + 32) ≤ s.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice)))
  · intro _ hPO
    books_inline
    books_inline
    -- Join point 2: post-5-otype commit tail
    books_let_otype
      (fun capQty : UInt64 =>
        let op := orderPtrAt d slotIdx
        let otype := s.readU8 (op + OrdOff.orderType)
        let mkBuy := s.readU8 (op + OrdOff.makerIsBuy)
        let flags := s.readU8 (op + OrdOff.flags)
        let limP := s.readU64 (op + OrdOff.limitPrice)
        let trigP := s.readU64 (op + OrdOff.triggerPrice)
        let rem := s.readU64 (op + OrdOff.remainingQty)
        let paramA := s.readU64 (op + OrdOff.paramA)
        let lastSl := s.readU64 (op + OrdOff.lastFillSlot)
        let mP := s.readU64 (oPtr + 32)
        (capQty = rem ∨ (otype = OrdType.twap ∧ capQty = trigP ∧ capQty ≤ rem)) ∧
        otype ≤ OrdType.twap ∧
        (otype = OrdType.limit → limP ≠ 0) ∧
        ((otype = OrdType.stopLoss ∨ otype = OrdType.takeProfit ∨ otype = OrdType.trailingStop) →
          (otype = OrdType.trailingStop → trigP ≠ 0 ∧ paramA ≠ 0) ∧
          ((flags &&& OrdFlag.triggered) ≠ 0 ∨
            (otype = OrdType.stopLoss → if mkBuy ≠ 0 then trigP ≤ mP else mP ≤ trigP) ∧
            (otype = OrdType.takeProfit → if mkBuy ≠ 0 then mP ≤ trigP else trigP ≤ mP) ∧
            (otype = OrdType.trailingStop →
              let td := UInt64.ofNat ((trigP.toNat * paramA.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat)
              if mkBuy ≠ 0 then trigP + td ≤ mP else td < trigP ∧ mP ≤ trigP - td))) ∧
        (otype = OrdType.twap →
          trigP ≠ 0 ∧ capQty ≤ trigP ∧ twapReadyU64 curSlot lastSl paramA = true)),
      (fun execP : UInt64 =>
        execP ≠ 0 → s.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≠ 0 →
          (s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0 →
            execP ≤ s.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice)) ∧
          (s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) = 0 →
            s.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≤ execP))
    · intro _ execP capQty hCapInfo hML
      exact tryFill_post_tail hd hAcc hs8 hQlo hQhi (by simp [UInt64.add_zero]) rfl rfl
        hMaxDeltaNat hAct hMid hSide hExpOk hRoOk hPROk hPO hCapInfo hML
    · intro jp hjp
      apply BooksPost.ite
      · intro hLimOt
        have hOt : s.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.limit :=
          beq_iff_eq.mp hLimOt
        apply BooksPost.ite
        · intro _
          exact BooksPost.pure_false
        · intro hLim0
          have hLimNz : s.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≠ 0 :=
            fun e => hLim0 (beq_iff_eq.mpr e)
          books_inline
          refine BooksPost.mono (by decide : 0 ≤ 16) (hjp () _ _ ?_ (fun _ _ => ?_))
          · refine ⟨Or.inl rfl, by
              rw [hOt]
              decide, fun _ => hLimNz, fun h => by
              rw [hOt] at h
              rcases h with h | h | h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
              · exact absurd h (by decide), fun h => by
              rw [hOt] at h
              exact absurd h (by decide)⟩
          · split
            · split
              · rename_i hBuy
                constructor
                · intro _
                  split
                  · rename_i hLt
                    exact UInt64.le_of_lt hLt
                  · exact UInt64.le_refl _
                · intro h0
                  simp [h0] at hBuy
              · rename_i hSell
                constructor
                · intro hNe
                  exact absurd (bne_iff_ne.mpr hNe) hSell
                · intro _
                  split
                  · rename_i hGt
                    exact UInt64.le_of_lt hGt
                  · exact UInt64.le_refl _
            · exact ⟨fun _ => UInt64.le_refl _, fun _ => UInt64.le_refl _⟩
      · intro _
        apply BooksPost.ite
        · intro hSlOt
          have hOt : s.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.stopLoss :=
            beq_iff_eq.mp hSlOt
          books_inline
          apply BooksPost.ite
          · intro _
            exact BooksPost.pure_false
          · intro hNotFire
            have hTrig : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0 ∨
                if s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0 then
                  s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice) ≤ s.readU64 (oPtr + 32)
                else
                  s.readU64 (oPtr + 32) ≤ s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice) := by
              by_cases hT : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0
              · exact Or.inl hT
              · right
                have hT0 : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.triggered) = 0 :=
                  Classical.not_not.mp hT
                have hFired := not_and_not_imp hNotFire (by simp [hT0])
                by_cases hB : s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0
                · rw [ite_eq_left hB]
                  simpa [hB] using hFired
                · rw [ite_eq_right hB]
                  have hB0 : s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) = 0 := Classical.not_not.mp hB
                  rw [hB0] at hFired
                  simpa using hFired
            apply BooksPost.mono (by decide : 8 ≤ 16)
            apply BooksPost.bind_trig (sp := 0)
            intro ep hML
            refine hjp () ep _ ?_ fun hPos hLim => ?_
            · refine ⟨Or.inl rfl, by
                rw [hOt]
                decide, fun h => by
                rw [hOt] at h
                exact absurd h (by decide), fun _ => ⟨fun h => by
                rw [hOt] at h
                exact absurd h (by decide), ?_⟩, fun h => by
                rw [hOt] at h
                exact absurd h (by decide)⟩
              rcases hTrig with hT | hF
              · exact Or.inl hT
              · exact Or.inr ⟨fun _ => hF, fun h => by
                  rw [hOt] at h
                  exact absurd h (by decide), fun h => by
                  rw [hOt] at h
                  exact absurd h (by decide)⟩
            · have ⟨h1, h2⟩ := hML hPos hLim
              exact ⟨fun hNe => h1 (bne_iff_ne.mpr hNe), fun hEq => h2 (by simp [hEq])⟩
        · intro _
          apply BooksPost.ite
          · intro hTpOt
            have hOt : s.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.takeProfit :=
              beq_iff_eq.mp hTpOt
            books_inline
            apply BooksPost.ite
            · intro _
              exact BooksPost.pure_false
            · intro hNotFire
              have hTrig : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0 ∨
                  if s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0 then
                    s.readU64 (oPtr + 32) ≤ s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice)
                  else
                    s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice) ≤ s.readU64 (oPtr + 32) := by
                by_cases hT : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0
                · exact Or.inl hT
                · right
                  have hT0 : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.triggered) = 0 :=
                    Classical.not_not.mp hT
                  have hFired := not_and_not_imp hNotFire (by simp [hT0])
                  by_cases hB : s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0
                  · rw [ite_eq_left hB]
                    simpa [hB] using hFired
                  · rw [ite_eq_right hB]
                    have hB0 : s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) = 0 := Classical.not_not.mp hB
                    rw [hB0] at hFired
                    simpa using hFired
              apply BooksPost.mono (by decide : 8 ≤ 16)
              apply BooksPost.bind_trig (sp := 0)
              intro ep hML
              refine hjp () ep _ ?_ fun hPos hLim => ?_
              · refine ⟨Or.inl rfl, by
                  rw [hOt]
                  decide, fun h => by
                  rw [hOt] at h
                  exact absurd h (by decide), fun _ => ⟨fun h => by
                  rw [hOt] at h
                  exact absurd h (by decide), ?_⟩, fun h => by
                  rw [hOt] at h
                  exact absurd h (by decide)⟩
                rcases hTrig with hT | hF
                · exact Or.inl hT
                · exact Or.inr ⟨fun h => by
                    rw [hOt] at h
                    exact absurd h (by decide), fun _ => hF, fun h => by
                    rw [hOt] at h
                    exact absurd h (by decide)⟩
              · have ⟨h1, h2⟩ := hML hPos hLim
                exact ⟨fun hNe => h1 (bne_iff_ne.mpr hNe), fun hEq => h2 (by simp [hEq])⟩
          · intro _
            apply BooksPost.ite
            · intro hTrOt
              have hOt : s.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.trailingStop :=
                beq_iff_eq.mp hTrOt
              apply BooksPost.ite
              · intro _
                exact BooksPost.pure_false
              · intro hTpPa
                have hTpNz : s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice) ≠ 0 :=
                  fun e => hTpPa (by simp [e])
                have hPaNz : s.readU64 (orderPtrAt d slotIdx + OrdOff.paramA) ≠ 0 :=
                  fun e => hTpPa (by simp [e])
                apply BooksPost.bind_mulDivCeil (sp := 8)
                intro trailDelta hTdNat
                have hTdEq : trailDelta = UInt64.ofNat
                    (((s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice)).toNat *
                      (s.readU64 (orderPtrAt d slotIdx + OrdOff.paramA)).toNat +
                      BPS_DEN.toNat - 1) / BPS_DEN.toNat) := by
                  rw [← hTdNat]
                  exact (u64_ofNat_toNat_eq trailDelta).symm
                books_inline
                apply BooksPost.ite
                · intro _
                  exact BooksPost.pure_false
                · intro hNotFire
                  have hTrig : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0 ∨
                      let td := UInt64.ofNat
                        (((s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice)).toNat *
                          (s.readU64 (orderPtrAt d slotIdx + OrdOff.paramA)).toNat +
                          BPS_DEN.toNat - 1) / BPS_DEN.toNat)
                      if s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0 then
                        s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice) + td ≤ s.readU64 (oPtr + 32)
                      else
                        td < s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice) ∧
                        s.readU64 (oPtr + 32) ≤ s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice) - td := by
                    by_cases hT : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.triggered) ≠ 0
                    · exact Or.inl hT
                    · right
                      dsimp only
                      rw [← hTdEq]
                      have hT0 : (s.readU8 (orderPtrAt d slotIdx + OrdOff.flags) &&& OrdFlag.triggered) = 0 :=
                        Classical.not_not.mp hT
                      have hFired := not_and_not_imp hNotFire (by simp [hT0])
                      by_cases hB : s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) ≠ 0
                      · rw [ite_eq_left hB]
                        simpa [hB] using hFired
                      · rw [ite_eq_right hB]
                        have hB0 : s.readU8 (orderPtrAt d slotIdx + OrdOff.makerIsBuy) = 0 := Classical.not_not.mp hB
                        rw [hB0] at hFired
                        simpa using hFired
                  apply BooksPost.bind_trig (sp := 0)
                  intro ep hML
                  refine hjp () ep _ ?_ fun hPos hLim => ?_
                  · refine ⟨Or.inl rfl, by
                      rw [hOt]
                      decide, fun h => by
                      rw [hOt] at h
                      exact absurd h (by decide), fun _ => ⟨fun _ => ⟨hTpNz, hPaNz⟩, ?_⟩, fun h => by
                      rw [hOt] at h
                      exact absurd h (by decide)⟩
                    rcases hTrig with hT | hF
                    · exact Or.inl hT
                    · exact Or.inr ⟨fun h => by
                        rw [hOt] at h
                        exact absurd h (by decide), fun h => by
                        rw [hOt] at h
                        exact absurd h (by decide), fun _ => hF⟩
                  · have ⟨h1, h2⟩ := hML hPos hLim
                    exact ⟨fun hNe => h1 (bne_iff_ne.mpr hNe), fun hEq => h2 (by simp [hEq])⟩
            · intro _
              apply BooksPost.ite
              · intro hTwOt
                have hOt : s.readU8 (orderPtrAt d slotIdx + OrdOff.orderType) = OrdType.twap :=
                  beq_iff_eq.mp hTwOt
                apply BooksPost.ite
                · intro _
                  exact BooksPost.pure_false
                · intro hTp0
                  have hTpNz : s.readU64 (orderPtrAt d slotIdx + OrdOff.triggerPrice) ≠ 0 :=
                    fun e => hTp0 (beq_iff_eq.mpr e)
                  apply BooksPost.bind_loadU64_s0 (hOpOff OrdOff.lastFillSlot 8 (by decide)).1
                    (hOpOff OrdOff.lastFillSlot 8 (by decide)).2
                  apply BooksPost.ite
                  · intro _
                    exact BooksPost.pure_false
                  · intro hNotReady
                    have hReady : twapReadyU64 curSlot
                        (s.readU64 (orderPtrAt d slotIdx + OrdOff.lastFillSlot))
                        (s.readU64 (orderPtrAt d slotIdx + OrdOff.paramA)) = true :=
                      Classical.byContradiction fun hF => hNotReady (by
                        have hF' := Bool.eq_false_iff.mpr hF
                        simp [hF'])
                    books_inline
                    apply BooksPost.mono (by decide : 8 ≤ 16)
                    apply BooksPost.bind_trig (sp := 0)
                    intro ep hML
                    refine hjp () ep _ ?_ fun hPos hLim => ?_
                    · refine ⟨?_, by
                        rw [hOt]
                        decide, fun h => by
                        rw [hOt] at h
                        exact absurd h (by decide), fun h => by
                        rw [hOt] at h
                        rcases h with h | h | h
                        · exact absurd h (by decide)
                        · exact absurd h (by decide)
                        · exact absurd h (by decide), fun _ => ⟨hTpNz, ?_, hReady⟩⟩
                      · split
                        · rename_i hLt
                          exact Or.inr ⟨hOt, rfl, UInt64.le_of_lt hLt⟩
                        · exact Or.inl rfl
                      · split
                        · exact UInt64.le_refl _
                        · rename_i hNotLt
                          exact UInt64.not_lt.mp hNotLt
                    · have ⟨h1, h2⟩ := hML hPos hLim
                      exact ⟨fun hNe => h1 (bne_iff_ne.mpr hNe), fun hEq => h2 (by simp [hEq])⟩
              · intro _
                exact BooksPost.pure_false
  · intro jp hjp
    apply BooksPost.ite
    · intro _
      apply BooksPost.ite
      · intro _
        exact BooksPost.pure_false
      · intro hLim0
        have hLimNz : s.readU64 (orderPtrAt d slotIdx + OrdOff.limitPrice) ≠ 0 :=
          fun e => hLim0 (beq_iff_eq.mpr e)
        apply BooksPost.ite
        · intro _
          exact BooksPost.pure_false
        · intro hBuyGt
          apply BooksPost.ite
          · intro _
            exact BooksPost.pure_false
          · intro hSellLt
            refine hjp () fun _ => ⟨hLimNz, fun hBuy => ?_, fun hSell => ?_⟩
            · exact Classical.byContradiction fun hGt => hBuyGt (by
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
                exact ⟨hBuy, UInt64.not_le.mp hGt⟩)
            · exact Classical.byContradiction fun hLt => hSellLt (by
                simp only [hSell, bne_self_eq_false, Bool.not_false,
                  Bool.true_and, decide_eq_true_eq]
                exact UInt64.not_le.mp hLt)
    · intro hNotPO
      exact hjp () fun hF => absurd (bne_iff_ne.mpr hF) hNotPO

end Percolator.Matchers.Proofs
