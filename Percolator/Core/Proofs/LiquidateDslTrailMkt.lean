import Percolator.Core.Proofs.LiquidateDslPortHealth
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslTrailMkt

Links `resolveLegMkt` inside Op 12's `sumPortfolioEqLoop` to the exact pre-state `Market` bytes in
`c : Chain` (`c.acctOrEmpty leg.market`) for both `mktArr[0]` (`slot 1`) and any non-duplicate
trailing market (`slot ≥ 7`).
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels
open Percolator.Core.Proofs.LiqHelpers

private theorem u64_ofNat_small (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

theorem ge_slot3_not_dirty012 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    {x : Ptr} (hx : (accPtr ACC_MEM_LO b.specs 3).toNat ≤ x.toNat) :
    ¬ b.inDirtyDataSlots [0, 1, 2] x := by
  rintro ⟨j, hj, hNdJ, hInJ⟩
  have hj3 : j.val < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have hLen7 : 7 ≤ b.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have hjLt : j.val < b.specs.length := by omega
  have hP3 := b.validInput.accPtr_toNat (k := 3) (by omega)
  have hPj := b.validInput.accPtr_toNat (k := j.val) (by omega)
  have hPj1 := b.validInput.accPtr_toNat (k := j.val + 1) (by omega)
  have hMono := accOffsetNat_mono (accs := b.specs) (i := j.val + 1) (j := 3) (by omega) (by omega)
  have hSucc := accOffsetNat_succ (accs := b.specs) hjLt
  have hInfoJ := b.slot_info hNdJ
  have hSlotVal := b.validInput.slotsValid j.val hjLt
  have hNonDupJ : (b.specs[j.val]'hjLt).isDup = false := by
    have hEq := b.hNonDup j hNdJ
    simpa only [TxSlotBundle.specs] using hEq
  have hSlotNd := hSlotVal
  unfold ValidAccSlot at hSlotNd
  simp only [hNonDupJ, Bool.false_eq_true, ↓reduceIte] at hSlotNd
  have hLenJ : (b.specs[j.val]'hjLt).dataLen.toNat = (b.acct j).data.size := by
    have hEq1 : b.sPre.readU64 (b.slotPtr j.val + 80) = (b.specs[j.val]'hjLt).dataLen :=
      hSlotNd.2.2.2.2.2.2.2.1
    have hEq2 : b.sPre.readU64 (b.slotPtr j.val + 80) = UInt64.ofNat (b.acct j).data.size :=
      hInfoJ.2.2.2.2.2.2.1
    have hToN := congrArg UInt64.toNat (hEq1.symm.trans hEq2)
    have hLtU : (b.acct j).data.size < 2 ^ 64 := by
      have := hInfoJ.2.1
      omega
    rwa [UInt64.toNat_ofNat_of_lt' hLtU] at hToN
  have hStrJ : 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.specs[j.val]'hjLt).stride.toNat := by
    unfold SerializedAccSpec.stride
    simp only [hNonDupJ, Bool.false_eq_true, ↓reduceIte]
    have hb := (accStride_bounds (b.specs[j.val]'hjLt).dataLen hSlotNd.2.2.2.2.2.2.2.2).1
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
    rw [hLenJ] at hb
    omega
  have hDataJ : (b.dataPtr j.val).toNat = (accPtr ACC_MEM_LO b.specs j.val).toNat + 88 := by
    have := hInfoJ.2.1
    have h88 : (88 : UInt64).toNat = 88 := rfl
    change (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88
    exact u64_add_toNat_noWrap (by omega)
  unfold inSpanNat at hInJ
  rw [hDataJ] at hInJ
  omega

theorem mem_eq_ge_slot3 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    {s : SvmState} (hMso : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2]))
    {x : Ptr} (hx : (accPtr ACC_MEM_LO b.specs 3).toNat ≤ x.toNat) :
    s.mem x = b.sPre.mem x := by
  have hLen7 : 7 ≤ b.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have hP3 := b.validInput.accPtr_toNat (k := 3) (by omega)
  have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact hMso x fun hOr => hOr.elim (fun hSt => by omega) (ge_slot3_not_dirty012 b hx)

theorem nextCursor_eq_ge3 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    {s : SvmState} (hMso : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2]))
    {k : Nat} (hk3 : 3 ≤ k) (hkLt : k < b.specs.length) :
    AccountView.nextCursor (nthCursorAt ACC_MEM_LO b.specs k) s =
      .ok (nthCursorAt ACC_MEM_LO b.specs (k + 1)) s := by
  have hPre := b.validInput.nextCursor_at hkLt
  have hP3 := b.validInput.accPtr_toNat (k := 3) (by omega)
  have hPk := b.validInput.accPtr_toNat (k := k) (Nat.le_of_lt hkLt)
  have hMono := accOffsetNat_mono (accs := b.specs) hk3 (Nat.le_of_lt hkLt)
  have hCurGe3 : (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (nthCursorAt ACC_MEM_LO b.specs k).toNat := by
    change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs k).toNat
    omega
  have hB0 : s.mem (nthCursorAt ACC_MEM_LO b.specs k) = b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) :=
    mem_eq_ge_slot3 b hMso hCurGe3
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hPre ⊢
  simp only [bind_ok_iff, SvmState.readU8] at hPre ⊢
  obtain ⟨a, st1, h1, h2⟩ := hPre
  cases h1
  refine ⟨b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k), s, by rw [hB0], ?_⟩
  by_cases hNd : (b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) == ABI.nonDupMarker) = true
  · have hMark : b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) = ABI.nonDupMarker := beq_iff_eq.mp hNd
    have hIsNonDup := nonDup_of_marker_on_validInput b.validInput hkLt hMark
    have hkMs : k < ms.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hkLt
    have hKInfo := serializeTx_slot_info c ms sg ix pid b.hB hkMs hIsNonDup
    have hNW : (nthCursorAt ACC_MEM_LO b.specs k).toNat + 88 < 2 ^ 64 := by
      have := hKInfo.2.1
      change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat + 88 < 2 ^ 64
      omega
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hAdd80 : (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset).toNat =
        (nthCursorAt ACC_MEM_LO b.specs k).toNat + 80 := u64_add_toNat_noWrap (by omega)
    have hLenEq : s.readU64 (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset) =
        b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        mem_eq_ge_slot3 b hMso (by
          obtain ⟨hxLo, _⟩ := hx
          omega)
    simp only [hNd, ↓reduceIte, bind_ok_iff] at h2 ⊢
    obtain ⟨dlen, st2, h3, h4⟩ := h2
    cases h3
    exact ⟨b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset), s,
      by rw [hLenEq], by simpa [pure_ok_iff] using h4⟩
  · simp only [hNd, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    simpa [pure_ok_iff] using h2

theorem findMktInTrailLoop_slot_ge7 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    {s : SvmState} (hMso : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2]))
    {key m : Ptr} (n k : Nat) (hk7 : 7 ≤ k) (hEq : b.specs.length - k = n) (hk : k ≤ b.specs.length)
    (hRun : findMktInTrailLoop (if UInt64.ofNat n > 0 then nthCursorAt ACC_MEM_LO b.specs k else 0)
      key (UInt64.ofNat n) s = .ok m s) (hm : m ≠ 0) :
    ∃ r : Fin b.specs.length, k ≤ r.val ∧ m = nthCursorAt ACC_MEM_LO b.specs r.val ∧
      (b.specs[r.val]).isDup = false := by
  have hBound : b.specs.length ≤ 255 := by
    have h1 : b.specs.length = ms.length := by simp only [TxSlotBundle.specs, txAccSpecs_length]
    have := b.hB.1
    omega
  induction n generalizing k with
  | zero =>
    rw [findMktInTrailLoop] at hRun
    have hNotPos : ¬ (UInt64.ofNat 0 > 0) := by decide
    rw [dite_eq_right hNotPos] at hRun
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hRun
    exact absurd rfl hm
  | succ n' ih =>
    have hkLt : k < b.specs.length := by omega
    have hPos : UInt64.ofNat (n' + 1) > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [u64_ofNat_small (n' + 1) (by omega)]
      change 0 < n' + 1
      omega)
    simp only [hPos, ↓reduceIte] at hRun
    rw [findMktInTrailLoop, dite_eq_left hPos] at hRun
    obtain ⟨b0, s1, hLd, hRun⟩ := (bind_ok_iff ..).mp hRun
    have hb0 : b0 = s.mem (nthCursorAt ACC_MEM_LO b.specs k) ∧ s = s1 := by
      unfold rawLoadU8 at hLd
      cases hLd
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hS1Eq⟩ := hb0
    rw [← hS1Eq] at hRun
    have hCurGe3 : (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (nthCursorAt ACC_MEM_LO b.specs k).toNat := by
      have hP3 := b.validInput.accPtr_toNat (k := 3) (by omega)
      have hPk := b.validInput.accPtr_toNat (k := k) (Nat.le_of_lt hkLt)
      have hMono := accOffsetNat_mono (accs := b.specs) (i := 3) (j := k) (by omega) (Nat.le_of_lt hkLt)
      change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs k).toNat
      omega
    have hStepNext :
        (do
          let nxt ← AccountView.nextCursor (nthCursorAt ACC_MEM_LO b.specs k)
          findMktInTrailLoop nxt key (UInt64.ofNat (n' + 1) - 1)) s = .ok m s →
        ∃ r : Fin b.specs.length, k ≤ r.val ∧ m = nthCursorAt ACC_MEM_LO b.specs r.val ∧
          (b.specs[r.val]).isDup = false := by
      intro hCont
      obtain ⟨nxt, s3, hSkip, hCont⟩ := (bind_ok_iff ..).mp hCont
      rw [nextCursor_eq_ge3 b hMso (by omega) hkLt] at hSkip
      cases hSkip
      have hSub : UInt64.ofNat (n' + 1) - 1 = UInt64.ofNat n' := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [u64_ofNat_small (n' + 1) (by omega)]
          change 1 ≤ n' + 1
          omega)), u64_ofNat_small (n' + 1) (by omega), u64_ofNat_small n' (by omega)]
        change n' + 1 - 1 = n'
        omega)
      rw [hSub] at hCont
      by_cases hn0 : n' = 0
      · subst hn0
        rw [findMktInTrailLoop] at hCont
        have hNotPos0 : ¬ (UInt64.ofNat 0 > 0) := by decide
        rw [dite_eq_right hNotPos0] at hCont
        obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hCont
        exact absurd rfl hm
      · have hPos' : UInt64.ofNat n' > 0 := UInt64.lt_iff_toNat_lt.mpr (by
          rw [u64_ofNat_small n' (by omega)]
          change 0 < n'
          omega)
        have hRun' : findMktInTrailLoop
            (if UInt64.ofNat n' > 0 then nthCursorAt ACC_MEM_LO b.specs (k + 1) else 0)
            key (UInt64.ofNat n') s = .ok m s := by
          simpa only [hPos', ↓reduceIte] using hCont
        obtain ⟨r, hrGe, hmEq, hNd⟩ := ih (k + 1) (by omega) (by omega) (by omega) hRun'
        exact ⟨r, by omega, hmEq, hNd⟩
    by_cases hHit : (s.mem (nthCursorAt ACC_MEM_LO b.specs k) == ABI.nonDupMarker) = true
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hHit hn)] at hRun
      obtain ⟨eqK, s2, hEqK, hRun⟩ := (bind_ok_iff ..).mp hRun
      have hs2 : s2 = s := (pubkeyEq_ok_iff ..).mp hEqK |>.2
      subst hs2
      by_cases hEqB : eqK = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hEqB hn)] at hRun
        obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hRun
        have hMarkPre : b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) = ABI.nonDupMarker :=
          (mem_eq_ge_slot3 b hMso hCurGe3).symm.trans (beq_iff_eq.mp hHit)
        exact ⟨⟨k, hkLt⟩, Nat.le_refl _, rfl, nonDup_of_marker_on_validInput b.validInput hkLt hMarkPre⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hEqB)] at hRun
        exact hStepNext hRun
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hHit)] at hRun
      exact hStepNext hRun

theorem peel_trail_branch_exact {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    {mode : UInt8} {s0 sPost : SvmState} {k : Ptr × UInt64 → SolanaM Unit}
    (hMso : MemStackOr b.sPre s0 (b.inDirtyDataSlots [0, 1, 2]))
    (h : (do
        let p ← if mode == 1 then do
            SolanaM.require (UInt64.ofNat ms.length >= 9) Err.notEnoughAccountKeys
            let lpTmp ← AccountView.nextCursor (b.slotPtr 6)
            let loTmp ← AccountView.nextCursor lpTmp
            let tc := if UInt64.ofNat ms.length > 9 then UInt64.ofNat ms.length - 9 else 0
            let ts ← if tc > 0 then AccountView.nextCursor loTmp else Pure.pure 0
            Pure.pure (ts, tc)
          else do
            let tc := if UInt64.ofNat ms.length > 7 then UInt64.ofNat ms.length - 7 else 0
            let ts ← if tc > 0 then AccountView.nextCursor (b.slotPtr 6) else Pure.pure 0
            Pure.pure (ts, tc)
        k p) s0 = .ok () sPost) :
    ∃ startIdx trailStart trailCnt,
      7 ≤ startIdx ∧ startIdx ≤ b.specs.length ∧
      trailCnt = UInt64.ofNat (b.specs.length - startIdx) ∧
      trailStart = (if trailCnt > 0 then nthCursorAt ACC_MEM_LO b.specs startIdx else 0) ∧
      k (trailStart, trailCnt) s0 = .ok () sPost := by
  have hLenEq : b.specs.length = ms.length := by simp only [TxSlotBundle.specs, txAccSpecs_length]
  have hBound : ms.length ≤ 255 := b.hB.1
  have hLen7 : 7 ≤ b.specs.length := by
    have := b.hLen
    omega
  have hNToNat : (UInt64.ofNat ms.length).toNat = ms.length := u64_ofNat_small ms.length (by omega)
  have hSlot6 : b.slotPtr 6 = nthCursorAt ACC_MEM_LO b.specs 6 := rfl
  by_cases hM1 : (mode == 1) = true
  · simp only [hM1, ↓reduceIte] at h
    obtain ⟨hGe9, h⟩ := bind_require_ok h
    have hGe9N : 9 ≤ ms.length := by
      have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe9)
      rw [hNToNat] at this
      exact this
    obtain ⟨lpTmp, sN1, hN1, h⟩ := (bind_ok_iff ..).mp h
    rw [hSlot6, nextCursor_eq_ge3 b hMso (by omega) (by omega)] at hN1
    cases hN1
    obtain ⟨loTmp, sN2, hN2, h⟩ := (bind_ok_iff ..).mp h
    rw [nextCursor_eq_ge3 b hMso (by omega) (by omega)] at hN2
    cases hN2
    have hTcEq : (if UInt64.ofNat ms.length > 9 then UInt64.ofNat ms.length - 9 else 0) =
        UInt64.ofNat (b.specs.length - 9) := UInt64.toNat_inj.mp (by
      rw [u64_ofNat_small (b.specs.length - 9) (by omega)]
      by_cases hGt9 : 9 < ms.length
      · have hGtU : UInt64.ofNat ms.length > 9 := UInt64.lt_iff_toNat_lt.mpr (by
          rw [hNToNat]
          exact hGt9)
        have hLeU : (9 : UInt64) ≤ UInt64.ofNat ms.length := UInt64.le_iff_toNat_le.mpr (by
          rw [hNToNat]
          exact hGe9N)
        rw [ite_eq_left_iff.mpr (fun hn => absurd hGtU hn),
          UInt64.toNat_sub_of_le _ _ hLeU, hNToNat]
        change ms.length - 9 = b.specs.length - 9
        omega
      · have hNotGt : ¬ (UInt64.ofNat ms.length > 9) := fun hgt => by
          have h1 := UInt64.lt_iff_toNat_lt.mp hgt
          rw [hNToNat] at h1
          exact hGt9 h1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNotGt)]
        change 0 = b.specs.length - 9
        omega)
    by_cases hTc : (if UInt64.ofNat ms.length > 9 then UInt64.ofNat ms.length - 9 else 0) > 0
    · simp only [hTc, ↓reduceIte] at h
      have hGt9 : 9 < b.specs.length := by
        rw [hTcEq] at hTc
        have := UInt64.lt_iff_toNat_lt.mp hTc
        rw [u64_ofNat_small (b.specs.length - 9) (by omega)] at this
        omega
      obtain ⟨ts, sN3, hN3, h⟩ := (bind_ok_iff ..).mp h
      rw [nextCursor_eq_ge3 b hMso (by omega) (by omega)] at hN3
      cases hN3
      obtain ⟨_, sP, hP, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, hSP⟩ := (pure_ok_iff ..).mp hP
      subst sP
      have hTcPos' : UInt64.ofNat (b.specs.length - 9) > 0 := hTcEq ▸ hTc
      refine ⟨9, nthCursorAt ACC_MEM_LO b.specs 9, UInt64.ofNat (b.specs.length - 9),
        by omega, by omega, rfl, (ite_eq_left_iff.mpr fun hn => absurd hTcPos' hn).symm, ?_⟩
      rwa [← hTcEq]
    · simp only [hTc, ↓reduceIte] at h
      obtain ⟨_, sP, hP, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, hSP⟩ := (pure_ok_iff ..).mp hP
      subst sP
      obtain ⟨_, sP2, hP2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, hSP2⟩ := (pure_ok_iff ..).mp hP2
      subst sP2
      have hTcNot' : ¬ (UInt64.ofNat (b.specs.length - 9) > 0) := hTcEq ▸ hTc
      refine ⟨9, 0, UInt64.ofNat (b.specs.length - 9), by omega, by omega, rfl,
        (ite_eq_right_iff.mpr fun h => absurd h hTcNot').symm, ?_⟩
      rwa [← hTcEq]
  · simp only [hM1, Bool.false_eq_true, ↓reduceIte] at h
    have hTcEq : (if UInt64.ofNat ms.length > 7 then UInt64.ofNat ms.length - 7 else 0) =
        UInt64.ofNat (b.specs.length - 7) := UInt64.toNat_inj.mp (by
      rw [u64_ofNat_small (b.specs.length - 7) (by omega)]
      by_cases hGt7 : 7 < ms.length
      · have hGtU : UInt64.ofNat ms.length > 7 := UInt64.lt_iff_toNat_lt.mpr (by
          rw [hNToNat]
          exact hGt7)
        have hLeU : (7 : UInt64) ≤ UInt64.ofNat ms.length := UInt64.le_iff_toNat_le.mpr (by
          have h7 : (7 : UInt64).toNat = 7 := rfl
          rw [hNToNat, h7]
          omega)
        rw [ite_eq_left_iff.mpr (fun hn => absurd hGtU hn),
          UInt64.toNat_sub_of_le _ _ hLeU, hNToNat]
        change ms.length - 7 = b.specs.length - 7
        omega
      · have hNotGt : ¬ (UInt64.ofNat ms.length > 7) := fun hgt => by
          have h1 := UInt64.lt_iff_toNat_lt.mp hgt
          rw [hNToNat] at h1
          exact hGt7 h1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNotGt)]
        change 0 = b.specs.length - 7
        omega)
    by_cases hTc : (if UInt64.ofNat ms.length > 7 then UInt64.ofNat ms.length - 7 else 0) > 0
    · simp only [hTc, ↓reduceIte] at h
      have hGt7 : 7 < b.specs.length := by
        rw [hTcEq] at hTc
        have := UInt64.lt_iff_toNat_lt.mp hTc
        rw [u64_ofNat_small (b.specs.length - 7) (by omega)] at this
        omega
      obtain ⟨ts, sN1, hN1, h⟩ := (bind_ok_iff ..).mp h
      rw [hSlot6, nextCursor_eq_ge3 b hMso (by omega) (by omega)] at hN1
      cases hN1
      obtain ⟨_, sP, hP, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, hSP⟩ := (pure_ok_iff ..).mp hP
      subst sP
      have hTcPos' : UInt64.ofNat (b.specs.length - 7) > 0 := hTcEq ▸ hTc
      refine ⟨7, nthCursorAt ACC_MEM_LO b.specs 7, UInt64.ofNat (b.specs.length - 7),
        by omega, by omega, rfl, (ite_eq_left_iff.mpr fun hn => absurd hTcPos' hn).symm, ?_⟩
      rwa [← hTcEq]
    · simp only [hTc, ↓reduceIte] at h
      obtain ⟨_, sP, hP, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, hSP⟩ := (pure_ok_iff ..).mp hP
      subst sP
      obtain ⟨_, sP2, hP2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, hSP2⟩ := (pure_ok_iff ..).mp hP2
      subst sP2
      have hTcNot' : ¬ (UInt64.ofNat (b.specs.length - 7) > 0) := hTcEq ▸ hTc
      refine ⟨7, 0, UInt64.ofNat (b.specs.length - 7), by omega, by omega, rfl,
        (ite_eq_right_iff.mpr fun h => absurd h hTcNot').symm, ?_⟩
      rwa [← hTcEq]

theorem resolveLegMkt_credited_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    {st : SvmState} {freshCtx lp m curSlot posPnl : UInt64} {startIdx : Nat}
    (hNd1 : b.nonDup 1 = true) (hSz1 : (b.acct 1).data.size = Market.size.toNat)
    (hMso : MemStackOr b.sPre st (b.inDirtyDataSlots [0, 1, 2]))
    (hCurSlot : curSlot = c.slot)
    (hM1Act : (Market.read b.sPre (b.dataPtr 1)).status = STATUS_ACTIVE)
    (hM1Fresh : c.slot.toNat - (Market.read b.sPre (b.dataPtr 1)).lastOracleSlot.toNat ≤
      (Market.read b.sPre (b.dataPtr 1)).maxStaleness.toNat)
    (hM1StEq : (Market.read st (b.dataPtr 1)).status = STATUS_ACTIVE ∧
      (Market.read st (b.dataPtr 1)).lastOracleSlot = (Market.read b.sPre (b.dataPtr 1)).lastOracleSlot ∧
      (Market.read st (b.dataPtr 1)).maxStaleness = (Market.read b.sPre (b.dataPtr 1)).maxStaleness)
    (hStart7 : 7 ≤ startIdx) (hStartLe : startIdx ≤ b.specs.length)
    (hFcMkt : st.readU64 (st.readU64 (freshCtx + 8)) = b.slotPtr 1)
    (hFcN1 : st.readU64 (freshCtx + 16) = 1)
    (hFcTs : st.readU64 (freshCtx + 24) =
      if UInt64.ofNat (b.specs.length - startIdx) > 0 then nthCursorAt ACC_MEM_LO b.specs startIdx else 0)
    (hFcTc : st.readU64 (freshCtx + 32) = UInt64.ofNat (b.specs.length - startIdx))
    (hPos : 0 < posPnl)
    (hRes : resolveLegMkt lp freshCtx st = .ok m st) :
    liqCreditedPnlNat (Market.read st (AccountView.dataPtr m)) posPnl curSlot =
      liqCreditedPnlNat (Market.readBytes (c.acctOrEmpty (Leg.read st lp).market).data) posPnl c.slot := by
  obtain ⟨_, hMne, hMSz, hCase⟩ := resolveLegMkt_pure hFcN1 hRes
  have hPnlNe0 : posPnl ≠ 0 := fun h0 => by
    rw [h0] at hPos
    exact absurd hPos (by decide)
  rcases hCase with ⟨hMEq, hKeyEq⟩ | ⟨hTrail, hKeyEq, _⟩
  · rw [hFcMkt] at hMEq
    subst m
    have hKey1St : accKey st (b.slotPtr 1) = b.key 1 := by
      have hInfo1 := b.slot_info hNd1
      have hNW1 : (b.slotPtr 1).toNat + 88 < 2 ^ 64 := by
        have hI := hInfo1.2.1
        change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hI
        omega
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hK8 : (b.slotPtr 1 + 8).toNat = (b.slotPtr 1).toNat + 8 := u64_add_toNat_noWrap (by omega)
      have hPreKey : accKey b.sPre (b.slotPtr 1) = b.key 1 := hInfo1.2.2.2.1
      rw [← hPreKey]
      unfold accKey AccountView.keyPtr
      refine readPubkey_eq_of_memEqRange (by
        change (b.slotPtr 1 + 8).toNat + 32 ≤ 2 ^ 64
        omega) fun x hx => ?_
      obtain ⟨hxLo, hxHi⟩ := hx
      change (b.slotPtr 1 + 8).toNat ≤ x.toNat at hxLo
      change x.toNat < (b.slotPtr 1 + 8).toNat + 32 at hxHi
      have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hLo1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := hInfo1.1
      refine hMso x fun hOr => hOr.elim (fun hSt => by omega) ?_
      rintro ⟨j, hj, hNdJ, hInJ⟩
      have hInfoJ := b.slot_info hNdJ
      have hDataJ : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := by
        have := hInfoJ.2.1
        change (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88
        exact u64_add_toNat_noWrap (by omega)
      unfold inSpanNat at hInJ
      rw [hDataJ] at hInJ
      by_cases hj1 : j.val = 1
      · rw [hj1] at hInJ
        omega
      · have hDisj := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB
          (Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
          (fun e => hj1 e.symm) (b.hNonDup 1 hNd1) (b.hNonDup j hNdJ)
        change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat ≤
            (b.slotPtr j.val).toNat ∨
          (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
            (b.slotPtr 1).toNat at hDisj
        omega
    have hLegKey : (Leg.read st lp).market = b.key 1 := hKeyEq.symm.trans hKey1St
    have hMktPre := read_mkt_pre b hNd1 hSz1
    have hAgeFresh : mktOracleFresh (Market.read b.sPre (b.dataPtr 1)) c.slot := by
      unfold mktOracleFresh
      omega
    have hLhs : liqCreditedPnlNat (Market.read st (AccountView.dataPtr (b.slotPtr 1))) posPnl curSlot =
        posPnl.toNat := by
      unfold liqCreditedPnlNat
      have hD1 : AccountView.dataPtr (b.slotPtr 1) = b.dataPtr 1 := rfl
      rw [hD1, hCurSlot]
      have hFreshL : mktOracleFresh (Market.read st (b.dataPtr 1)) c.slot := by
        unfold mktOracleFresh
        rw [hM1StEq.2.1, hM1StEq.2.2]
        exact hAgeFresh
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hPnlNe0 h)),
        ite_eq_left_iff.mpr (fun hn => absurd ⟨hM1StEq.1, hFreshL⟩ hn)]
    have hRhs : liqCreditedPnlNat (Market.readBytes (c.acctOrEmpty (Leg.read st lp).market).data)
        posPnl c.slot = posPnl.toNat := by
      rw [hLegKey, ← hMktPre]
      unfold liqCreditedPnlNat
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hPnlNe0 h)),
        ite_eq_left_iff.mpr (fun hn => absurd ⟨hM1Act, hAgeFresh⟩ hn)]
    exact hLhs.trans hRhs.symm
  · rw [hFcTs, hFcTc] at hTrail
    obtain ⟨r, hrGe, hmEq, hNdR⟩ :=
      findMktInTrailLoop_slot_ge7 b hMso (b.specs.length - startIdx) startIdx
        hStart7 rfl hStartLe hTrail hMne
    have hP3 := b.validInput.accPtr_toNat (k := 3) (by
      have : 7 ≤ b.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
      omega)
    have hPr := b.validInput.accPtr_toNat (k := r.val) (Nat.le_of_lt r.isLt)
    have hMono := accOffsetNat_mono (accs := b.specs) (i := 3) (j := r.val) (by omega) (Nat.le_of_lt r.isLt)
    have hSlotGe3 : (accPtr ACC_MEM_LO b.specs 3).toNat ≤ m.toNat := by
      rw [hmEq]
      change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs r.val).toNat
      omega
    have hrMs : r.val < ms.length := by
      simpa only [TxSlotBundle.specs, txAccSpecs_length] using r.isLt
    have hInfoR := serializeTx_slot_info c ms sg ix pid b.hB hrMs hNdR
    have hNWR : m.toNat + 88 + (c.acctOrEmpty (ms[r.val]'hrMs).key).data.size < 2 ^ 64 := by
      rw [hmEq]
      have := hInfoR.2.1
      change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) r.val).toNat + 88 +
        (c.acctOrEmpty (ms[r.val]'hrMs).key).data.size < 2 ^ 64
      omega
    have hSzR : (c.acctOrEmpty (ms[r.val]'hrMs).key).data.size = Market.size.toNat := by
      have h80 : (80 : UInt64).toNat = 80 := rfl
      have hAdd80 : (m + 80).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by omega)
      have hLenSt : st.readU64 (m + 80) = b.sPre.readU64 (m + 80) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => mem_eq_ge_slot3 b hMso (by
          obtain ⟨hxLo, _⟩ := hx
          omega)
      have hLenPre : b.sPre.readU64 (m + 80) = UInt64.ofNat (c.acctOrEmpty (ms[r.val]'hrMs).key).data.size := by
        rw [hmEq]
        exact hInfoR.2.2.2.2.2.2.1
      have hEqU : UInt64.ofNat (c.acctOrEmpty (ms[r.val]'hrMs).key).data.size = Market.size :=
        hLenPre.symm.trans (hLenSt.symm.trans hMSz)
      have hToN := congrArg UInt64.toNat hEqU
      have hU64Sz : UInt64.size = 2 ^ 64 := rfl
      rwa [UInt64.toNat_ofNat_of_lt' (by omega)] at hToN
    have hKeyR : (Leg.read st lp).market = (ms[r.val]'hrMs).key := by
      have hK8 : (m + ABI.accKeyOffset).toNat = m.toNat + 8 := by
        have hOff : ABI.accKeyOffset.toNat = 8 := rfl
        rw [UInt64.toNat_add, hOff, Nat.mod_eq_of_lt (by omega)]
      have hKeyStPre : accKey st m = accKey b.sPre m := by
        unfold accKey AccountView.keyPtr
        exact readPubkey_eq_of_memEqRange (by omega) fun x hx => mem_eq_ge_slot3 b hMso (by
          obtain ⟨hxLo, _⟩ := hx
          omega)
      have hPreK : accKey b.sPre m = (ms[r.val]'hrMs).key := by
        rw [hmEq]
        exact hInfoR.2.2.2.1
      exact hKeyEq.symm.trans (hKeyStPre.trans hPreK)
    have hMktEq : Market.read st (AccountView.dataPtr m) =
        Market.readBytes (c.acctOrEmpty (ms[r.val]'hrMs).key).data := by
      have hD88 : (AccountView.dataPtr m).toNat = m.toNat + 88 := by
        have hOff : ABI.accDataOffset.toNat = 88 := rfl
        change (m + ABI.accDataOffset).toNat = m.toNat + 88
        rw [UInt64.toNat_add, hOff, Nat.mod_eq_of_lt (by omega)]
      have hSpanR : SpanValid (AccountView.dataPtr m) Market.size := by
        have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hLoR : ACC_MEM_LO.toNat ≤ m.toNat := hmEq ▸ hInfoR.1
        refine ⟨by omega, by omega⟩
      have hEqPre : Market.read st (AccountView.dataPtr m) =
          Market.read b.sPre (AccountView.dataPtr m) :=
        Market.read_eq_of_mem_agree hSpanR fun x hx =>
          (mem_eq_ge_slot3 b hMso (by
            unfold inSpan at hx
            omega)).symm
      let bR : TxSlotBundle c ms sg ix pid ms.length :=
        ⟨b.hB, Nat.le_refl _,
          fun i => !((txAccSpecs c ms sg)[i.val]'(by
            rw [txAccSpecs_length]
            exact i.isLt)).isDup,
          fun i hi => by simpa using hi⟩
      have hNdBR : bR.nonDup ⟨r.val, hrMs⟩ = true := by
        show !((txAccSpecs c ms sg)[r.val]'(by
          rw [txAccSpecs_length]
          exact hrMs)).isDup = true
        simpa [TxSlotBundle.specs] using hNdR
      have hPreBytes : Market.readBytes (bR.acct ⟨r.val, hrMs⟩).data =
          Market.read bR.sPre (bR.dataPtr r.val) :=
        Market.readBytes_eq_read_pre bR hNdBR (by
          change Market.size.toNat ≤ (c.acctOrEmpty (ms[r.val]'hrMs).key).data.size
          omega)
      have hPtrEq : AccountView.dataPtr m = bR.dataPtr r.val := by
        rw [hmEq]
        rfl
      rw [hEqPre, hPtrEq]
      exact hPreBytes.symm
    rw [hCurSlot, hKeyR, hMktEq]

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
