import Percolator.Reward.Proofs.RewardInitPeel

/-!
# Percolator.Reward.Proofs.RewardInit

Universal proofs and concrete outer-existential non-vacuity witnesses for Op 0 (`InitReward`)
directly over REAL compiled `Percolator.RewardModule.dispatch`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.Token2022Specs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

theorem initRewardBindsConfigAndPda_proved : InitRewardBindsConfigAndPda := by
  intro c pid ms sg ix hB hLive hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
  have hv := hB.valid_input pid
  let s0 := serializeTx c ms sg ix pid
  let specs := txAccSpecs c ms sg
  let slot (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
  let ixPtr : Ptr := afterAccsPtr ACC_MEM_LO specs + 8
  let pidPtr : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
  have hLenS : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hB2 := hB.2.2
  have hIxLt : ix.size < 2 ^ 64 := by omega
  have hOpMem : s0.readU8 (ixPtr + 0) = 0 := (serializeTx_ix_byte c ms sg ix pid hB2 hPos).trans hOp
  have hPre := initReward_peel_prePda (s0 := s0) (nAccs := specs.length) (ixLen := ix.size)
    (slot := slot) (ixPtr := ixPtr) (pidPtr := pidPtr)
    hv.parseIxOnly_valid (fun h12 k k' hk hkk => by
      subst hkk
      exact hv.nextCursor_at (by
        dsimp only [specs] at h12
        omega)) hPos hIxLt hOpMem hDisp
  have hMs12 : 12 ≤ ms.length := by
    have h := hPre.h12
    dsimp only [specs] at h
    omega
  have hIx28 : 28 ≤ ix.size := hPre.hIx28
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, rest, hMs⟩ := list_ge12 hMs12
  have hNd0 : (specs[0]'(by
    rw [hLenS]
    omega)).isDup = false := nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk0
  have hNd2 : (specs[2]'(by
    rw [hLenS]
    omega)).isDup = false := nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk2
  have hNd3 : (specs[3]'(by
    rw [hLenS]
    omega)).isDup = false := nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk3
  have hNd4 : (specs[4]'(by
    rw [hLenS]
    omega)).isDup = false := nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk4
  have hNd5 : (specs[5]'(by
    rw [hLenS]
    omega)).isDup = false := nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk5
  have hNd6 : (specs[6]'(by
    rw [hLenS]
    omega)).isDup = false := nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk6
  have hNd7 : (specs[7]'(by
    rw [hLenS]
    omega)).isDup = false := nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk7
  have hNd8 : (specs[8]'(by
    rw [hLenS]
    omega)).isDup = false := nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk8
  have hNd10 : (specs[10]'(by
    rw [hLenS]
    omega)).isDup = false := nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk10
  obtain ⟨hTMIdxLt, hNdTM, hKeyTM, hPtrTM⟩ := resolveDup_slot_info hB (k := 9) (prev := 6)
    (by omega) (by omega) hNd6 hPre.hTMintMark
  obtain ⟨hTPIdxLt, hNdTP, hKeyTP, hPtrTP⟩ := resolveDup_slot_info hB (k := 11) (prev := 8)
    (by omega) (by omega) hNd8 hPre.hTProgMark
  let tmIdx := if s0.mem (slot 9) == ABI.nonDupMarker then 9 else 6
  let tpIdx := if s0.mem (slot 11) == ABI.nonDupMarker then 11 else 8
  have hI0 := serializeTx_slot_info c ms sg ix pid hB (j := 0) (by omega) hNd0
  have hI2 := serializeTx_slot_info c ms sg ix pid hB (j := 2) (by omega) hNd2
  have hI3 := serializeTx_slot_info c ms sg ix pid hB (j := 3) (by omega) hNd3
  have hI4 := serializeTx_slot_info c ms sg ix pid hB (j := 4) (by omega) hNd4
  have hI5 := serializeTx_slot_info c ms sg ix pid hB (j := 5) (by omega) hNd5
  have hI6 := serializeTx_slot_info c ms sg ix pid hB (j := 6) (by omega) hNd6
  have hI7 := serializeTx_slot_info c ms sg ix pid hB (j := 7) (by omega) hNd7
  have hI10 := serializeTx_slot_info c ms sg ix pid hB (j := 10) (by omega) hNd10
  have hITM := serializeTx_slot_info c ms sg ix pid hB (j := tmIdx) hTMIdxLt hNdTM
  have hITP := serializeTx_slot_info c ms sg ix pid hB (j := tpIdx) hTPIdxLt hNdTP
  have hPidBounds : ACC_MEM_LO.toNat ≤ pidPtr.toNat ∧ pidPtr.toNat + 32 ≤ 2 ^ 64 := by
    have hAft : (afterAccsPtr ACC_MEM_LO specs).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
      unfold afterAccsPtr
      exact hv.accPtr_toNat (Nat.le_refl _)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hIx8 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [hAft, h8]
        omega), hAft, h8]
    have hP : pidPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size := by
      dsimp only [pidPtr]
      rw [u64_add_ofNat_toNat_noWrap (by omega), hIx8]
    omega
  have h8Eq : (UInt64.ofNat 8 : UInt64) = 8 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hS0Bnd : ACC_MEM_LO.toNat ≤ (slot 0).toNat ∧
      (slot 0).toNat + 88 + (c.acctOrEmpty (ms[0]'(by omega)).key).data.size < 2 ^ 64 := by
    have h1 := hI0.1
    have h2 := hI0.2.1
    dsimp only [slot, specs]
    omega
  have hS5Bnd : ACC_MEM_LO.toNat ≤ (slot 5).toNat ∧ (slot 5).toNat + 88 < 2 ^ 64 := by
    have h1 := hI5.1
    have h2 := hI5.2.1
    dsimp only [slot, specs]
    omega
  obtain ⟨qDec, tDec, tMintLen, hRunPda⟩ := hPre.hRunPda
  obtain ⟨sPda, hAuthNotSg, hPdaEq, hPdaAbove, hBurnLe, hEpSlots, hMinBatch, hRate, hRun⟩ :=
    initReward_peel_postPda (by rfl)
      (by
        have hK := u64_add_ofNat_toNat_noWrap (a := slot 0) (k := 8) (by omega)
        rw [h8Eq] at hK
        change ACC_MEM_LO.toNat ≤ (slot 0 + 8).toNat
        omega)
      (by
        have hK := u64_add_ofNat_toNat_noWrap (a := slot 0) (k := 8) (by omega)
        rw [h8Eq] at hK
        change (slot 0 + 8).toNat + 32 ≤ 2 ^ 64
        omega)
      (by
        have hK := u64_add_ofNat_toNat_noWrap (a := slot 5) (k := 8) (by omega)
        rw [h8Eq] at hK
        change ACC_MEM_LO.toNat ≤ (slot 5 + 8).toNat
        omega)
      (by
        have hK := u64_add_ofNat_toNat_noWrap (a := slot 5) (k := 8) (by omega)
        rw [h8Eq] at hK
        change (slot 5 + 8).toNat + 32 ≤ 2 ^ 64
        omega)
      hPidBounds.1 hPidBounds.2 hRunPda
  have hSg0B := hPre.hSg0B
  have hWr0B := hPre.hWr0B
  have hLen0B := hPre.hLen0B
  have hMag0B := hPre.hMag0B
  have hDexOwnEq := hPre.hDexOwnEq
  have hDexLenB := hPre.hDexLenB
  have hDexMagB := hPre.hDexMagB
  have hMktOwnEq := hPre.hMktOwnEq
  have hMktLenB := hPre.hMktLenB
  have hMktMagB := hPre.hMktMagB
  have hMktDexEq := hPre.hMktDexEq
  have hDexQmEq := hPre.hDexQmEq
  have hMktRecEq := hPre.hMktRecEq
  have hQVLen := hPre.hQVLen
  have hQVMint := hPre.hQVMint
  have hQVOwn := hPre.hQVOwn
  have hTELen := hPre.hTELen
  have hTEMint := hPre.hTEMint
  have hTEOwn := hPre.hTEOwn
  have hQVAmtB := hPre.hQVAmtB
  have hTEAmtB := hPre.hTEAmtB
  have hNe7_10 := hPre.hNe7_10
  let mktId := s0.readU64 (dataPtr (slot 4) + MktOff.marketId)
  have hMktIdDef : mktId = s0.readU64 (dataPtr (slot 4) + MktOff.marketId) := rfl
  have hAt0 : ms[0]'(by omega) = m0 := by simp only [hMs, List.getElem_cons_zero]
  have hAt2 : ms[2]'(by omega) = m2 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hAt3 : ms[3]'(by omega) = m3 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hAt4 : ms[4]'(by omega) = m4 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hAt5 : ms[5]'(by omega) = m5 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hAt6 : ms[6]'(by omega) = m6 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hAt7 : ms[7]'(by omega) = m7 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hAt9 : ms[9]'(by omega) = m9 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hAt10 : ms[10]'(by omega) = m10 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hAt11 : ms[11]'(by omega) = m11 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hSz0 : (c.acctOrEmpty m0.key).data.size = 408 := by
    have hEq := beq_iff_eq.mp hLen0B
    have hN := congrArg UInt64.toNat (hI0.2.2.2.2.2.2.1.symm.trans hEq)
    have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 _ (List.getElem_mem (by omega : 0 < ms.length)))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hAt0] at hN
    exact hN
  have hSz3 : (c.acctOrEmpty m3.key).data.size = DexOff.size.toNat := by
    have hEq := beq_iff_eq.mp hDexLenB
    have hN := congrArg UInt64.toNat (hI3.2.2.2.2.2.2.1.symm.trans hEq)
    have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 _ (List.getElem_mem (by omega : 3 < ms.length)))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hAt3] at hN
    exact hN
  have hSz4 : (c.acctOrEmpty m4.key).data.size = MktOff.size.toNat := by
    have hEq := beq_iff_eq.mp hMktLenB
    have hN := congrArg UInt64.toNat (hI4.2.2.2.2.2.2.1.symm.trans hEq)
    have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 _ (List.getElem_mem (by omega : 4 < ms.length)))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hAt4] at hN
    exact hN
  have hSz7 : 165 ≤ (c.acctOrEmpty m7.key).data.size := by
    have hN := UInt64.le_iff_toNat_le.mp (hI7.2.2.2.2.2.2.1 ▸ hQVLen)
    have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 _ (List.getElem_mem (by omega : 7 < ms.length)))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hAt7] at hN
    exact hN
  have hSz10 : 165 ≤ (c.acctOrEmpty m10.key).data.size := by
    have hN := UInt64.le_iff_toNat_le.mp (hI10.2.2.2.2.2.2.1 ▸ hTELen)
    have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 _ (List.getElem_mem (by omega : 10 < ms.length)))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hAt10] at hN
    exact hN
  have hD0 : (dataPtr (slot 0)).toNat = (slot 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hCfgHi : (dataPtr (slot 0)).toNat + 408 < 2 ^ 64 := by
    have h0' : (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = 408 := by
      rw [hAt0]
      exact hSz0
    omega
  have hS0Stride : (specs[0]'(by
      rw [hLenS]
      omega)).stride.toNat ≥ 88 + 408 := by
    have h := nonDup_stride_ge hB (j := 0) (by omega) hNd0
    have h0' : (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = 408 := by
      rw [hAt0]
      exact hSz0
    dsimp only [specs]
    omega
  have hDisjSlot0 {j : Nat} (hj : j < ms.length) (hne : j ≠ 0)
      (hndj : (specs[j]'(by
        rw [hLenS]
        omega)).isDup = false) :
      spansDisjoint (dataPtr (slot 0)) 408 (keyPtr (slot j)) 32 ∧ (keyPtr (slot j)).toNat + 32 ≤ 2 ^ 64 := by
    have hIj := serializeTx_slot_info c ms sg ix pid hB hj hndj
    have hDisj := (commitTx_committed_slot_disjoint c ms sg ix pid hB (by omega : 0 < ms.length) hj hne hNd0 hndj).2
    have hStrideJ := nonDup_stride_ge hB hj hndj
    have hKJ : (keyPtr (slot j)).toNat = (slot j).toNat + 8 := by
      have h1 := hIj.2.1
      dsimp only [slot, specs]
      exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have h408n : (408 : UInt64).toNat = 408 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    unfold spansDisjoint at hDisj ⊢
    dsimp only [slot, specs] at hD0 hS0Stride hKJ hCfgHi ⊢
    exact ⟨by omega, by omega⟩
  have hDisjAll : ∀ p, (p = keyPtr (slot 2) ∨ p = keyPtr (slot 3) ∨ p = keyPtr (slot 4) ∨
      p = keyPtr (slot 6) ∨ p = keyPtr (slot 7) ∨
      p = keyPtr (if s0.mem (slot 9) == ABI.nonDupMarker then slot 9 else slot 6) ∨
      p = keyPtr (slot 10) ∨
      p = keyPtr (if s0.mem (slot 11) == ABI.nonDupMarker then slot 11 else slot 8)) →
      spansDisjoint (dataPtr (slot 0)) 408 p 32 ∧ p.toNat + 32 ≤ 2 ^ 64 := by
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hDisjSlot0 (j := 2) (by omega) (by decide) hNd2
    · exact hDisjSlot0 (j := 3) (by omega) (by decide) hNd3
    · exact hDisjSlot0 (j := 4) (by omega) (by decide) hNd4
    · exact hDisjSlot0 (j := 6) (by omega) (by decide) hNd6
    · exact hDisjSlot0 (j := 7) (by omega) (by decide) hNd7
    · rw [← hPtrTM]
      exact hDisjSlot0 hTMIdxLt (by
        by_cases h : (s0.mem (slot 9) == ABI.nonDupMarker) = true
        · rw [ite_eq_left h]
          decide
        · rw [ite_eq_right h]
          decide) hNdTM
    · exact hDisjSlot0 (j := 10) (by omega) (by decide) hNd10
    · rw [← hPtrTP]
      exact hDisjSlot0 hTPIdxLt (by
        by_cases h : (s0.mem (slot 11) == ABI.nonDupMarker) = true
        · rw [ite_eq_left h]
          decide
        · rw [ite_eq_right h]
          decide) hNdTP
  have hSinkInfo := initReward_sink_and_writes hB hMs hNd0 hNd7 hNd10 hCfgHi hS0Stride hD0
    hPdaAbove (fun hj hne hnd => hDisjSlot0 hj hne hnd) hDisjAll hRun
  have hPostOut0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (dataPtr (slot 0)) 408 x →
      sPost.mem x = s0.mem x := fun x hx hNot =>
    (hSinkInfo.1 x hNot).trans (hPdaAbove x hx)
  have hWr0M : metaIsWritable ms m0.key = true := by
    have h := (serializeTx_isWritable_iff c ms sg ix pid hB (by omega : 0 < ms.length) hNd0).mp
      (bne_iff_ne.mp hWr0B)
    rw [hAt0] at h
    exact h
  have hOldCfgEx : ∃ oldCfg, c.accts m0.key = some oldCfg := by
    cases hLk : c.accts m0.key with
    | some a => exact ⟨a, rfl⟩
    | none =>
      exfalso
      have h0 : (c.acctOrEmpty m0.key).data.size = 0 := by
        unfold Chain.acctOrEmpty
        rw [hLk]
        rfl
      omega
  obtain ⟨oldCfg, hOldCfg⟩ := hOldCfgEx
  have hOldCfgSz : oldCfg.data.size = 408 := by
    have hE : c.acctOrEmpty m0.key = oldCfg := by
      unfold Chain.acctOrEmpty
      rw [hOldCfg]
    rw [← hE]
    exact hSz0
  have hLam0Nz : oldCfg.lamports ≠ 0 := hLive m0.key hWr0M oldCfg hOldCfg
  have hHdr0Agree : ∀ x : UInt64, inSpanNat (slot 0) 88 x → sPost.mem x = s0.mem x := by
    intro x hx
    unfold inSpanNat at hx
    exact hPostOut0 x (by omega) (fun hin => by
      unfold inSpan at hin
      omega)
  have hLamPostNz : sPost.readU64 (slot 0 + ABI.accLamportsOffset) ≠ 0 := by
    have h72 : (slot 0 + ABI.accLamportsOffset).toNat = (slot 0).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sPost) (s2 := s0) (a := slot 0 + ABI.accLamportsOffset)
      (by omega) (fun x hx => hHdr0Agree x (by
        unfold inSpan at hx
        unfold inSpanNat
        omega))
    rw [hEq, hI0.2.2.2.2.2.1]
    have hOr : c.acctOrEmpty (ms[0]'(by omega)).key = oldCfg := by
      simp only [hMs, List.getElem_cons_zero]
      unfold Chain.acctOrEmpty
      rw [hOldCfg]
    rw [hOr]
    exact hLam0Nz
  obtain ⟨cfg', hCfgLk, _, _, _, hCfgRd8, _, hCfgRd32, hCfgRd64, hCfgRdPk⟩ :=
    commitTx_writable_slot_read c ms sg ix pid sPost m0.key oldCfg hB hOldCfg 0 (by omega)
      (by rw [hAt0]) hNd0 hWr0M hLamPostNz
      (fun x hx => hHdr0Agree x (by
        change inSpanNat (slot 0 + 40) 32 x at hx
        have h40 : (slot 0 + 40).toNat = (slot 0).toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        unfold inSpanNat at hx ⊢
        omega))
      (fun x hx => hHdr0Agree x (by
        change inSpanNat (slot 0 + 80) 8 x at hx
        have h80 : (slot 0 + 80).toNat = (slot 0).toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        unfold inSpanNat at hx ⊢
        omega))
  have hCommitEq := runReward_of_ok hDisp
  have hPdaPk {j : Nat} (hj : j < ms.length) (hndj : (specs[j]'(by
      rw [hLenS]
      omega)).isDup = false) :
      readPubkey sPda (keyPtr (slot j)) = (ms[j]'hj).key := by
    have hIj := serializeTx_slot_info c ms sg ix pid hB hj hndj
    have hKJ : (keyPtr (slot j)).toNat = (slot j).toNat + 8 := by
      have h1 := hIj.2.1
      dsimp only [slot, specs]
      exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hEq := readPubkey_eq_of_mem_agree (s1 := sPda) (s2 := s0) (p := keyPtr (slot j))
      (by
        have h1 := hIj.2.1
        dsimp only [slot, specs] at hKJ ⊢
        omega)
      (fun x hx => hPdaAbove x (by
        have h1 := hIj.1
        unfold inSpanNat at hx
        dsimp only [slot, specs] at hKJ hx
        omega))
    exact hEq.trans hIj.2.2.2.1
  have hIxB1 : s0.readU8 (ixPtr + 1) = byteArrayRead ix 1 :=
    serializeTx_ix_byte c ms sg ix pid hB2 (i := 1) (by omega)
  have hIxB2 : s0.readU8 (ixPtr + 2) = byteArrayRead ix 2 :=
    serializeTx_ix_byte c ms sg ix pid hB2 (i := 2) (by omega)
  have hIxU4 : s0.readU64 (ixPtr + 4) = byteArrayReadU64 ix 4 :=
    serializeTx_ix_readU64 hB (off := 4) (by omega)
  have hIxU12 : s0.readU64 (ixPtr + 12) = byteArrayReadU64 ix 12 :=
    serializeTx_ix_readU64 hB (off := 12) (by omega)
  have hIxU20 : s0.readU64 (ixPtr + 20) = byteArrayReadU64 ix 20 :=
    serializeTx_ix_readU64 hB (off := 20) (by omega)
  have hSg0 : m0.key ∈ sg := by
    have h := (serializeTx_isSigner_iff c ms sg ix pid hB.1 hB.2.1 hB.2.2 (by omega : 0 < ms.length) hNd0).mp
      (bne_iff_ne.mp hSg0B)
    rw [hAt0] at h
    exact h
  have hAuthNotIn : m5.key ∉ sg := by
    intro hIn
    have hNz := (serializeTx_isSigner_iff c ms sg ix pid hB.1 hB.2.1 hB.2.2 (by omega : 5 < ms.length) hNd5).mpr (by
      rw [hAt5]
      exact hIn)
    exact hNz hAuthNotSg
  have hPdaFinal : m5.key = expectedRewAuthPda m0.key (byteArrayRead ix 1) pid := by
    have hK0 : readPubkey s0 (keyPtr (slot 0)) = m0.key := by
      have h := hI0.2.2.2.1
      rw [hAt0] at h
      exact h
    have hK5 : readPubkey s0 (keyPtr (slot 5)) = m5.key := by
      have h := hI5.2.2.2.1
      rw [hAt5] at h
      exact h
    have hPidE : readPubkey s0 pidPtr = pid := serializeTx_progId_eq c ms sg ix pid hB
    rw [hK5, hK0, hPidE, hIxB1] at hPdaEq
    exact hPdaEq
  have hMag0 : rewMagic (c.acctOrEmpty m0.key).data = 0 := by
    have hR := serializeTx_slot_readU32 c ms sg ix pid hB (j := 0) (by omega) hNd0 0 (by
      rw [hAt0]
      omega)
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at hR
    have hEq := beq_iff_eq.mp hMag0B
    rw [show RewOff.magic = 0 from rfl, u64_add_0] at hEq
    have h2 : byteArrayReadU32 (c.acctOrEmpty (ms[0]'(by omega)).key).data 0 = 0 := hR.symm.trans hEq
    rw [hAt0] at h2
    exact h2
  have hNe710K : m7.key ≠ m10.key := by
    have h7K : readPubkey s0 (keyPtr (slot 7)) = m7.key := by
      have h := hI7.2.2.2.1
      rw [hAt7] at h
      exact h
    have h10K : readPubkey s0 (keyPtr (slot 10)) = m10.key := by
      have h := hI10.2.2.2.1
      rw [hAt10] at h
      exact h
    rw [h7K, h10K] at hNe7_10
    exact hNe7_10
  have hMktDex : byteArrayReadPubkey (c.acctOrEmpty m4.key).data MktOff.dex.toNat = m3.key := by
    have hR := serializeTx_slot_readPubkey c ms sg ix pid hB (j := 4) (by omega) hNd4 16 (by
      rw [hAt4, hSz4]
      decide)
    have h3K : readPubkey s0 (keyPtr (slot 3)) = m3.key := by
      have h := hI3.2.2.2.1
      rw [hAt3] at h
      exact h
    rw [h3K] at hMktDexEq
    have h2 := hR.symm.trans hMktDexEq.symm
    rw [hAt4] at h2
    exact h2
  have hDexQm : byteArrayReadPubkey (c.acctOrEmpty m3.key).data DexOff.quoteMint.toNat = m6.key := by
    have hR := serializeTx_slot_readPubkey c ms sg ix pid hB (j := 3) (by omega) hNd3 8 (by
      rw [hAt3, hSz3]
      decide)
    have h6K : readPubkey s0 (keyPtr (slot 6)) = m6.key := by
      have h := hI6.2.2.2.1
      rw [hAt6] at h
      exact h
    rw [h6K] at hDexQmEq
    have h2 := hR.symm.trans hDexQmEq.symm
    rw [hAt3] at h2
    exact h2
  have hMktRec : byteArrayReadPubkey (c.acctOrEmpty m4.key).data MktOff.rewardRecipient.toNat = m5.key := by
    have hR := serializeTx_slot_readPubkey c ms sg ix pid hB (j := 4) (by omega) hNd4 312 (by
      rw [hAt4, hSz4]
      decide)
    have h5K : readPubkey s0 (keyPtr (slot 5)) = m5.key := by
      have h := hI5.2.2.2.1
      rw [hAt5] at h
      exact h
    rw [h5K] at hMktRecEq
    have h2 := hR.symm.trans hMktRecEq.symm
    rw [hAt4] at h2
    exact h2
  have hQVM : (c.acctOrEmpty m7.key).splMint = m6.key := by
    have hR := serializeTx_slot_readPubkey c ms sg ix pid hB (j := 7) (by omega) hNd7 0 (by
      rw [hAt7]
      omega)
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at hR
    rw [u64_add_0] at hQVMint
    have h6K : readPubkey s0 (keyPtr (slot 6)) = m6.key := by
      have h := hI6.2.2.2.1
      rw [hAt6] at h
      exact h
    have h2 := hR.symm.trans (hQVMint.trans h6K)
    rw [hAt7] at h2
    exact h2
  have hQVO : (c.acctOrEmpty m7.key).splOwner = m5.key := by
    have hR := serializeTx_slot_readPubkey c ms sg ix pid hB (j := 7) (by omega) hNd7 32 (by
      rw [hAt7]
      omega)
    have h5K : readPubkey s0 (keyPtr (slot 5)) = m5.key := by
      have h := hI5.2.2.2.1
      rw [hAt5] at h
      exact h
    have h2 := hR.symm.trans (hQVOwn.trans h5K)
    rw [hAt7] at h2
    exact h2
  have hQVA : (c.acctOrEmpty m7.key).splAmount = 0 := by
    have hR := serializeTx_slot_readU64 c ms sg ix pid hB (j := 7) (by omega) hNd7 64 (by
      rw [hAt7]
      omega)
    have h2 := hR.symm.trans (beq_iff_eq.mp hQVAmtB)
    rw [hAt7] at h2
    exact h2
  have hTEM : (c.acctOrEmpty m10.key).splMint = m9.key := by
    have hR := serializeTx_slot_readPubkey c ms sg ix pid hB (j := 10) (by omega) hNd10 0 (by
      rw [hAt10]
      omega)
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at hR
    rw [u64_add_0, ← hPtrTM] at hTEMint
    have hK : readPubkey s0 (keyPtr (slot tmIdx)) = m9.key := by
      have h1 := hITM.2.2.2.1.trans hKeyTM
      rw [hAt9] at h1
      exact h1
    have h2 := hR.symm.trans (hTEMint.trans hK)
    rw [hAt10] at h2
    exact h2
  have hTEO : (c.acctOrEmpty m10.key).splOwner = m5.key := by
    have hR := serializeTx_slot_readPubkey c ms sg ix pid hB (j := 10) (by omega) hNd10 32 (by
      rw [hAt10]
      omega)
    have h5K : readPubkey s0 (keyPtr (slot 5)) = m5.key := by
      have h := hI5.2.2.2.1
      rw [hAt5] at h
      exact h
    have h2 := hR.symm.trans (hTEOwn.trans h5K)
    rw [hAt10] at h2
    exact h2
  have hTEA : (c.acctOrEmpty m10.key).splAmount = 0 := by
    have hR := serializeTx_slot_readU64 c ms sg ix pid hB (j := 10) (by omega) hNd10 64 (by
      rw [hAt10]
      omega)
    have h2 := hR.symm.trans (beq_iff_eq.mp hTEAmtB)
    rw [hAt10] at h2
    exact h2
  have hMktIdEq : mktId =
      byteArrayReadU64 (c.acctOrEmpty m4.key).data MktOff.marketId.toNat := by
    have hR := serializeTx_slot_readU64 c ms sg ix pid hB (j := 4) (by omega) hNd4 8 (by
      rw [hAt4, hSz4]
      decide)
    rw [hAt4] at hR
    exact hMktIdDef.trans hR
  have hDexOwn : (c.acctOrEmpty m3.key).owner = m2.key := by
    have hO3 : readPubkey s0 (ownerPtr (slot 3)) = (c.acctOrEmpty m3.key).owner := by
      have h := hI3.2.2.2.2.1
      rw [hAt3] at h
      exact h
    have hK2 : readPubkey s0 (keyPtr (slot 2)) = m2.key := by
      have h := hI2.2.2.2.1
      rw [hAt2] at h
      exact h
    exact hO3.symm.trans (hDexOwnEq.trans hK2)
  have hDexMag : byteArrayReadU32 (c.acctOrEmpty m3.key).data DexOff.magic.toNat = MAGIC_DEX := by
    have hR := serializeTx_slot_readU32 c ms sg ix pid hB (j := 3) (by omega) hNd3 0 (by
      rw [hAt3, hSz3]
      decide)
    rw [hAt3, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at hR
    have hEq := beq_iff_eq.mp hDexMagB
    rw [show DexOff.magic = 0 from rfl, u64_add_0] at hEq
    rw [show DexOff.magic.toNat = 0 from rfl]
    exact hR.symm.trans hEq
  have hMktOwn : (c.acctOrEmpty m4.key).owner = m2.key := by
    have hO4 : readPubkey s0 (ownerPtr (slot 4)) = (c.acctOrEmpty m4.key).owner := by
      have h := hI4.2.2.2.2.1
      rw [hAt4] at h
      exact h
    have hK2 : readPubkey s0 (keyPtr (slot 2)) = m2.key := by
      have h := hI2.2.2.2.1
      rw [hAt2] at h
      exact h
    exact hO4.symm.trans (hMktOwnEq.trans hK2)
  have hMktMag : byteArrayReadU32 (c.acctOrEmpty m4.key).data MktOff.magic.toNat = MAGIC_MARKET := by
    have hR := serializeTx_slot_readU32 c ms sg ix pid hB (j := 4) (by omega) hNd4 0 (by
      rw [hAt4, hSz4]
      decide)
    rw [hAt4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at hR
    have hEq := beq_iff_eq.mp hMktMagB
    rw [show MktOff.magic = 0 from rfl, u64_add_0] at hEq
    rw [show MktOff.magic.toNat = 0 from rfl]
    exact hR.symm.trans hEq
  have hFrame := initReward_frame_of_postOut0 hB hLive hMs hNd0 hD0 hS0Stride hPostOut0
  refine ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, rest, cfg', hMs, hIx28,
    hSg0, hAuthNotIn, hPdaFinal, hMag0, hNe710K,
    hDexOwn, hSz3, hDexMag, hMktOwn, hSz4, hMktMag, hMktDex, hDexQm, hMktRec,
    hQVM, hQVO, hQVA, hTEM, hTEO, hTEA,
    hIxB2 ▸ hBurnLe, hIxU4 ▸ hEpSlots.1, hIxU4 ▸ hEpSlots.2,
    hIxU12 ▸ hMinBatch.1, hIxU12 ▸ hMinBatch.2,
    hIxU20 ▸ hRate.1, hIxU20 ▸ hRate.2,
    hCommitEq ▸ hCfgLk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun k hk => hCommitEq ▸ hFrame k hk⟩
  · exact (hCfgRd32 0 (by omega)).trans (hSinkInfo.2.1)
  · exact (hCfgRd8 4 (by omega)).trans (hSinkInfo.2.2.1.trans hIxB1)
  · exact (hCfgRd8 5 (by omega)).trans (hSinkInfo.2.2.2.1.trans hIxB2)
  · exact (hCfgRdPk 8 (by omega)).trans (hSinkInfo.2.2.2.2.1.trans (by
      have h := hPdaPk (j := 2) (by omega) hNd2
      rw [hAt2] at h
      exact h))
  · exact (hCfgRdPk 40 (by omega)).trans (hSinkInfo.2.2.2.2.2.1.trans (by
      have h := hPdaPk (j := 3) (by omega) hNd3
      rw [hAt3] at h
      exact h))
  · exact (hCfgRdPk 72 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.1.trans (by
      have h := hPdaPk (j := 4) (by omega) hNd4
      rw [hAt4] at h
      exact h))
  · exact (hCfgRd64 400 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.2.1.trans hMktIdEq)
  · exact (hCfgRdPk 104 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.2.2.1.trans (by
      have h := hPdaPk (j := 6) (by omega) hNd6
      rw [hAt6] at h
      exact h))
  · exact (hCfgRdPk 136 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.2.2.2.1.trans (by
      have h := hPdaPk (j := 7) (by omega) hNd7
      rw [hAt7] at h
      exact h))
  · exact (hCfgRdPk 168 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.2.2.2.2.1.trans (by
      rw [← hPtrTM]
      have h1 := (hPdaPk hTMIdxLt hNdTM).trans hKeyTM
      rw [hAt9] at h1
      exact h1))
  · exact (hCfgRdPk 200 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.1.trans (by
      have h := hPdaPk (j := 10) (by omega) hNd10
      rw [hAt10] at h
      exact h))
  · exact (hCfgRdPk 232 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by
      rw [← hPtrTP]
      have h1 := (hPdaPk hTPIdxLt hNdTP).trans hKeyTP
      rw [hAt11] at h1
      exact h1))
  · exact (hCfgRd64 328 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hIxU4)
  · exact (hCfgRd64 336 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hIxU12)
  · exact (hCfgRd64 344 (by omega)).trans (hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hIxU20)
  · exact (hCfgRd64 352 (by omega)).trans hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (hCfgRd64 360 (by omega)).trans hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (hCfgRd64 368 (by omega)).trans hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (hCfgRd64 376 (by omega)).trans hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro hBm1
    obtain ⟨sink, rest', hRestEq, hNe10, hNe7, hRdSink⟩ :=
      hSinkInfo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hIxB2.trans hBm1)
    exact ⟨sink, rest', hRestEq, hNe10, hNe7, (hCfgRdPk 264 (by omega)).trans hRdSink⟩

/-! ### Op 0 Rejection Corollary (`InitRewardRejectsBadAuthPdaOrReinit`) -/

theorem initRewardRejectsBadAuthPdaOrReinit_proved : InitRewardRejectsBadAuthPdaOrReinit := by
  intro c pid cfg mktAdmin percProg dex mkt auth rest sg ix ms hB hLive hPos hOp hBad
  apply reward_fail_of_not_ok
  intro sPost hDisp
  have hOk : rewardOk c pid ms sg ix = true := rewardOk_iff_ok.mpr ⟨sPost, hDisp⟩
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, rest', cfg', hMs, hIx28,
    hSg0, hAuthNotSg, hPdaEq, hMag0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hMin1, _, hRateLo, hRateHi, -⟩ :=
    initRewardBindsConfigAndPda_proved c pid ms sg ix hB hLive hPos hOp hOk
  simp only [ms, List.cons.injEq] at hMs
  rcases hMs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩
  rcases hBad with hNoSg | hReinit | hAuthSg | hShort | hBadPda | hMin0 | hRLo | hRHi
  · exact hNoSg hSg0
  · exact hReinit hMag0
  · exact hAuthNotSg hAuthSg
  · omega
  · exact hBadPda hPdaEq
  · rw [hMin0] at hMin1
    exact (by decide : ¬ (1 : UInt64) ≤ 0) hMin1
  · exact (UInt64.not_le.mpr hRLo) hRateLo
  · exact (UInt64.not_le.mpr hRHi) hRateHi

/-! ### Concrete Non-Vacuity Witnesses for Op 0 -/

private def initChain : Chain := WitnessAuto.mkChain 1 initRewardAccts
private def initIxGood : ByteArray := initRewardIx rewBump 0 100 1_000 1_000_000
private def initIxBadPda : ByteArray := initRewardIx (rewBump + 1) 0 100 1_000 1_000_000

private theorem init_bounds_good : AgaveTxBounds initChain initRewardMetasAbi [rewCfgKey] initIxGood := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [initRewardMetasAbi, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem init_bounds_bad : AgaveTxBounds initChain initRewardMetasAbi [rewCfgKey] initIxBadPda := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [initRewardMetasAbi, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem init_live : RewardLive initChain initRewardMetasAbi :=
  rewardLive_of_mkChain (by decide)

private theorem init_ok_good : rewardOk initChain rewPid initRewardMetasAbi [rewCfgKey] initIxGood = true := by
  decide +kernel

private theorem init_pda_eq : rewAuthKey = expectedRewAuthPda rewCfgKey rewBump rewPid := by
  decide +kernel

private theorem init_pda_bad : rewAuthKey ≠ expectedRewAuthPda rewCfgKey (rewBump + 1) rewPid := by
  decide +kernel

private theorem init_cfg_mag0 : rewMagic mkFreshCfgAcct.data = 0 := by
  decide +kernel

theorem initRewardBindsConfigAndPdaNV_proved : InitRewardBindsConfigAndPdaNV := by
  have hOk := init_ok_good
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, rest, cfg', hMs, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hLkCfg, hMag', hBump', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAct', hRoll', -⟩ :=
    initRewardBindsConfigAndPda_proved initChain rewPid initRewardMetasAbi [rewCfgKey] initIxGood
      init_bounds_good init_live (by decide) (by decide) hOk
  simp only [initRewardMetasAbi, List.cons.injEq] at hMs
  rcases hMs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨initChain, rewPid, rewCfgKey, rewAdminKey, rewPercProgKey, rewDexKey, rewMktKey, rewAuthKey,
    rewQuoteMintKey, rewQuoteVaultKey, splTokenProgId, rewTargetMintKey, rewTargetEscrowKey,
    splTokenProgId, rewBump, 0, 100, 1_000, 1_000_000, mkFreshCfgAcct, cfg',
    init_bounds_good, init_live, by decide, by decide, rfl, init_cfg_mag0, init_pda_eq,
    hOk, hLkCfg, hMag', hBump', hAct', hRoll'⟩

theorem initRewardRejectsBadAuthPdaOrReinitNV_proved : InitRewardRejectsBadAuthPdaOrReinitNV := by
  have hFail := initRewardRejectsBadAuthPdaOrReinit_proved initChain rewPid
    ⟨rewCfgKey, true⟩ ⟨rewAdminKey, false⟩ ⟨rewPercProgKey, false⟩ ⟨rewDexKey, false⟩
    ⟨rewMktKey, false⟩ ⟨rewAuthKey, false⟩
    [⟨rewQuoteMintKey, false⟩, ⟨rewQuoteVaultKey, false⟩, ⟨splTokenProgId, false⟩,
     ⟨rewTargetMintKey, false⟩, ⟨rewTargetEscrowKey, false⟩, ⟨splTokenProgId, false⟩]
    [rewCfgKey] initIxBadPda init_bounds_bad init_live (by decide) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl init_pda_bad)))))
  exact ⟨initChain, rewPid, rewCfgKey, rewAdminKey, rewPercProgKey, rewDexKey, rewMktKey, rewAuthKey,
    rewQuoteMintKey, rewQuoteVaultKey, splTokenProgId, rewTargetMintKey, rewTargetEscrowKey,
    splTokenProgId, rewBump, rewBump + 1, 0, 100, 1_000, 1_000_000,
    init_bounds_bad, init_bounds_good, init_live, by decide, by decide,
    init_pda_bad, init_pda_eq, hFail.1, hFail.2, init_ok_good⟩

end Percolator.Reward.Proofs
