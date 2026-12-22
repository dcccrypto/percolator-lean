import Percolator.Reward.Proofs.RewardInitCore
import Percolator.Reward.Abi.Reward

/-!
# Percolator.Reward.Proofs.RewardInit

Universal proofs and concrete outer-existential non-vacuity witnesses for Op 0 (`InitReward`)
directly over REAL compiled `Percolator.RewardModule.dispatch` (under `AgaveTxBounds`, WITHOUT
assuming distinct account keys — covering duplicate `targetMint = quoteMint` and
`targetTokProg = quoteTokProg` slots!).
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.Token2022Specs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

private theorem bind_ok_rw {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s₁ : SvmState} {a : α}
    (hm : m s = .ok a s₁) : (m >>= f) s = f a s₁ := by
  show (match m s with | .ok x st => f x st | .err e st => .err e st) = f a s₁
  rw [hm]

private theorem require_ok_rw (c : Bool) (err : UInt64) (s : SvmState) (hc : c = true) :
    SolanaM.require c err s = .ok () s := by
  unfold SolanaM.require
  simp [hc, SolanaM.pure]

private theorem solanaM_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    (SolanaM.pure a >>= f) = f a :=
  funext fun _ => rfl

theorem initReward_sink_and_writes {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    {m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : TxAccMeta} {rest : List TxAccMeta}
    (hB : AgaveTxBounds c ms sg ix)
    (hMs : ms = m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: rest)
    {sPda sPost : SvmState} {qDec tDec : UInt8} {mktId : UInt64}
    (hNd0 : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length, hMs]
      simp)).isDup = false)
    (hNd7 : ((txAccSpecs c ms sg)[7]'(by
      rw [txAccSpecs_length, hMs]
      simp)).isDup = false)
    (hNd10 : ((txAccSpecs c ms sg)[10]'(by
      rw [txAccSpecs_length, hMs]
      simp)).isDup = false)
    (hCfgHi : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat + 408 < 2 ^ 64)
    (hS0Stride : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length, hMs]
      simp)).stride.toNat ≥ 88 + 408)
    (hD0 : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0).toNat + 88)
    (hPdaAbove : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      sPda.mem x = (serializeTx c ms sg ix pid).mem x)
    (hDisjSlot0 : ∀ {j : Nat} (hj : j < ms.length), j ≠ 0 →
      ((txAccSpecs c ms sg)[j]'(by
        rw [txAccSpecs_length]
        exact hj)).isDup = false →
      spansDisjoint (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) 408
        (keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) 32 ∧
      (keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat + 32 ≤ 2 ^ 64)
    (hDisjAll : ∀ p,
      (p = keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) ∨
        p = keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) ∨
        p = keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) ∨
        p = keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6) ∨
        p = keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 7) ∨
        p = keyPtr (if (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 9) ==
            ABI.nonDupMarker then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 9 else
            accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6) ∨
        p = keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 10) ∨
        p = keyPtr (if (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 11) ==
            ABI.nonDupMarker then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 11 else
            accPtr ACC_MEM_LO (txAccSpecs c ms sg) 8)) →
      spansDisjoint (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) 408 p 32 ∧ p.toNat + 32 ≤ 2 ^ 64)
    (hRun :
      let s0 := serializeTx c ms sg ix pid
      let specs := txAccSpecs c ms sg
      let slot (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
      let ixPtr : Ptr := afterAccsPtr ACC_MEM_LO specs + 8
      let cData := dataPtr (slot 0)
      (do
        CPI.zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8 cData RewOff.pdaBump (s0.readU8 (ixPtr + 1))
        storeU8 cData RewOff.burnMode (s0.readU8 (ixPtr + 2))
        storeU8 cData RewOff.quoteDecimals qDec
        storeU8 cData RewOff.targetDecimals tDec
        pubkeyCopy (cData + RewOff.percProg) (keyPtr (slot 2))
        pubkeyCopy (cData + RewOff.dex) (keyPtr (slot 3))
        pubkeyCopy (cData + RewOff.market) (keyPtr (slot 4))
        storeU64 cData RewOff.marketId mktId
        pubkeyCopy (cData + RewOff.quoteMint) (keyPtr (slot 6))
        pubkeyCopy (cData + RewOff.quoteVault) (keyPtr (slot 7))
        pubkeyCopy (cData + RewOff.targetMint)
          (keyPtr (if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6))
        pubkeyCopy (cData + RewOff.targetEscrow) (keyPtr (slot 10))
        pubkeyCopy (cData + RewOff.targetTokProg)
          (keyPtr (if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8))
        if s0.readU8 (ixPtr + 2) == 1 then
          SolanaM.require (UInt64.ofNat specs.length >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← nextCursor (slot 11)
          AccountView.requireNonDup burnSinkTok PErr.aliasedAccounts
          checkInitializedTokAcc burnSinkTok
            (if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8)
            (if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6) (slot 5)
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 10)))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 7)))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots (s0.readU64 (ixPtr + 4))
        storeU64 cData RewOff.minBatchQuote (s0.readU64 (ixPtr + 12))
        storeU64 cData RewOff.reserveRateE6 (s0.readU64 (ixPtr + 20))) sPda = .ok () sPost) :
    let s0 := serializeTx c ms sg ix pid
    let specs := txAccSpecs c ms sg
    let slot (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
    let ixPtr : Ptr := afterAccsPtr ACC_MEM_LO specs + 8
    (∀ x : UInt64, ¬ inSpan (dataPtr (slot 0)) 408 x → sPost.mem x = sPda.mem x) ∧
    sPost.readU32 (dataPtr (slot 0) + RewOff.magic) = MAGIC_REWARD ∧
    sPost.readU8 (dataPtr (slot 0) + RewOff.pdaBump) = s0.readU8 (ixPtr + 1) ∧
    sPost.readU8 (dataPtr (slot 0) + RewOff.burnMode) = s0.readU8 (ixPtr + 2) ∧
    readPubkey sPost (dataPtr (slot 0) + RewOff.percProg) = readPubkey sPda (keyPtr (slot 2)) ∧
    readPubkey sPost (dataPtr (slot 0) + RewOff.dex) = readPubkey sPda (keyPtr (slot 3)) ∧
    readPubkey sPost (dataPtr (slot 0) + RewOff.market) = readPubkey sPda (keyPtr (slot 4)) ∧
    sPost.readU64 (dataPtr (slot 0) + RewOff.marketId) = mktId ∧
    readPubkey sPost (dataPtr (slot 0) + RewOff.quoteMint) = readPubkey sPda (keyPtr (slot 6)) ∧
    readPubkey sPost (dataPtr (slot 0) + RewOff.quoteVault) = readPubkey sPda (keyPtr (slot 7)) ∧
    readPubkey sPost (dataPtr (slot 0) + RewOff.targetMint) =
      readPubkey sPda (keyPtr (if s0.mem (slot 9) == ABI.nonDupMarker then slot 9 else slot 6)) ∧
    readPubkey sPost (dataPtr (slot 0) + RewOff.targetEscrow) = readPubkey sPda (keyPtr (slot 10)) ∧
    readPubkey sPost (dataPtr (slot 0) + RewOff.targetTokProg) =
      readPubkey sPda (keyPtr (if s0.mem (slot 11) == ABI.nonDupMarker then slot 11 else slot 8)) ∧
    sPost.readU64 (dataPtr (slot 0) + RewOff.epochSlots) = s0.readU64 (ixPtr + 4) ∧
    sPost.readU64 (dataPtr (slot 0) + RewOff.minBatchQuote) = s0.readU64 (ixPtr + 12) ∧
    sPost.readU64 (dataPtr (slot 0) + RewOff.reserveRateE6) = s0.readU64 (ixPtr + 20) ∧
    sPost.readU64 (dataPtr (slot 0) + RewOff.activeEpochId) = 0 ∧
    sPost.readU64 (dataPtr (slot 0) + RewOff.activeQuote) = 0 ∧
    sPost.readU64 (dataPtr (slot 0) + RewOff.rolloverQuote) = 0 ∧
    sPost.readU64 (dataPtr (slot 0) + RewOff.pendingClaims) = 0 ∧
    (s0.readU8 (ixPtr + 2) = 1 →
      ∃ sink rest', rest = sink :: rest' ∧ sink.key ≠ m10.key ∧ sink.key ≠ m7.key ∧
        readPubkey sPost (dataPtr (slot 0) + RewOff.burnSinkTok) = sink.key) := by
  have hv := hB.valid_input pid
  have hLenS : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hMs12 : 12 ≤ ms.length := by
    rw [hMs]
    simp
  let s0 := serializeTx c ms sg ix pid
  let specs := txAccSpecs c ms sg
  let slot (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
  let ixPtr : Ptr := afterAccsPtr ACC_MEM_LO specs + 8
  have hCfgHi' : (dataPtr (slot 0)).toNat + 408 < 2 ^ 64 := hCfgHi
  have hD0' : (dataPtr (slot 0)).toNat = (slot 0).toNat + 88 := hD0
  have hS0Stride' : (specs[0]'(by
      rw [hLenS]
      omega)).stride.toNat ≥ 88 + 408 := hS0Stride
  have h408n : (408 : UInt64).toNat = 408 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  dsimp only at hRun
  by_cases hBM1 : (s0.readU8 (ixPtr + 2) == 1) = true
  · rw [ite_eq_left hBM1] at hRun
    have hStep14 : ∀ s14 s15,
        (∀ x, ¬ inSpan (dataPtr (slot 0)) 408 x → s14.mem x = sPda.mem x) →
        (do
          SolanaM.require (UInt64.ofNat specs.length >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← nextCursor (slot 11)
          AccountView.requireNonDup burnSinkTok PErr.aliasedAccounts
          checkInitializedTokAcc burnSinkTok
            (if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8)
            (if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6) (slot 5)
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 10)))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 7)))) PErr.aliasedAccounts
          pubkeyCopy (dataPtr (slot 0) + RewOff.burnSinkTok) (keyPtr burnSinkTok)) s14 = .ok () s15 →
        (∀ x, ¬ inSpan (dataPtr (slot 0) + RewOff.burnSinkTok) 32 x → s15.mem x = s14.mem x) ∧
        (∃ h13 : 13 ≤ ms.length,
          (specs[12]'(by
            rw [hLenS]
            omega)).isDup = false ∧
          ∃ sink rest', rest = sink :: rest' ∧ sink.key ≠ m10.key ∧ sink.key ≠ m7.key ∧
            readPubkey s15 (dataPtr (slot 0) + RewOff.burnSinkTok) = readPubkey sPda (keyPtr (slot 12)) ∧
            readPubkey sPda (keyPtr (slot 12)) = sink.key) := by
      intro s14 s15 hOut14 hSink
      rcases (bind_ok_iff ..).mp hSink with ⟨_, _, hReq13, hSink⟩
      have hMs13 : 13 ≤ ms.length := by
        have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (rew_req_elim hReq13).1)
        rw [UInt64.toNat_ofNat'] at h
        exact Nat.le_trans h (by
          rw [hLenS]
          exact Nat.mod_le _ _)
      rw [(rew_req_elim hReq13).2] at hSink
      have hRestCons : ∃ sink rest', rest = sink :: rest' := by
        cases rest with
        | nil => simp [hMs] at hMs13
        | cons sink rest' => exact ⟨sink, rest', rfl⟩
      obtain ⟨sink, rest', hRestEq⟩ := hRestCons
      have hAt7 : ms[7]'(by omega) = m7 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
      have hAt10 : ms[10]'(by omega) = m10 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
      have hAt12 : ms[12]'(by omega) = sink := by
        simp only [hMs, hRestEq, List.getElem_cons_succ, List.getElem_cons_zero]
      have h11Out : ∀ x, inSpan (slot 11) (specs[11]'(by
          rw [hLenS]
          omega)).stride x →
          s14.mem x = s0.mem x := by
        intro x hx
        have hDisj011 := hv.slots_disjoint (i := 0) (j := 11) (by
          rw [hLenS]
          omega) (by
          rw [hLenS]
          omega) (by decide)
        have h11Lo : ACC_MEM_LO.toNat ≤ (slot 11).toNat := by
          have h := hv.accPtr_toNat (k := 11) (by
            rw [hLenS]
            omega)
          change (slot 11).toNat = _ at h
          omega
        unfold spansDisjoint at hDisj011
        unfold inSpan at hx
        dsimp only [slot, specs] at hDisj011 h11Lo hx hCfgHi' hD0' hS0Stride' ⊢
        exact (hOut14 x (fun hin => by
          unfold inSpan at hin
          dsimp only [slot, specs] at hin
          omega)).trans (hPdaAbove x (by omega))
      have hNc11 : nextCursor (slot 11) s14 = .ok (slot 12) s14 := by
        apply nextCursor_of_mem_agree_slot _ (hv.nextCursor_at (k := 11) (by
          rw [hLenS]
          omega))
        have hSt11 := anySlot_stride_pos hB (j := 11) (by omega)
        refine ⟨h11Out (slot 11) (by
          unfold inSpan
          dsimp only [slot, specs]
          omega), fun hMk => ?_⟩
        have hNd11 : (specs[11]'(by
            rw [hLenS]
            omega)).isDup = false :=
          nonDup_of_marker_on_validInput hv (by
            rw [hLenS]
            omega) hMk
        have hI11 := serializeTx_slot_info c ms sg ix pid hB (j := 11) (by omega) hNd11
        have hSt88 := nonDup_stride_ge hB (j := 11) (by omega) hNd11
        have h11Lt : (slot 11).toNat + 88 < 2 ^ 64 := by
          dsimp only [slot, specs]
          omega
        have h80 : (slot 11 + ABI.accDataLenOffset).toNat = (slot 11).toNat + 80 :=
          u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        dsimp only [slot, specs] at h80
        exact readU64_eq_of_memEqRange (by omega) (fun x hx => h11Out x (by
          unfold inSpan at hx ⊢
          dsimp only [slot, specs] at hx ⊢
          omega))
      rw [bind_ok_rw hNc11] at hSink
      rcases (bind_ok_iff ..).mp hSink with ⟨_, _, hNd12B, hSink⟩
      obtain ⟨hMk12S14, hW12⟩ := (AccountView.requireNonDup_ok_iff ..).mp hNd12B
      rw [hW12] at hSink
      have hDisj012 := hv.slots_disjoint (i := 0) (j := 12) (by
        rw [hLenS]
        omega) (by
        rw [hLenS]
        omega) (by decide)
      have h12Lo : ACC_MEM_LO.toNat ≤ (slot 12).toNat := by
        have h := hv.accPtr_toNat (k := 12) (by
          rw [hLenS]
          omega)
        change (slot 12).toNat = _ at h
        omega
      have hSt12Pos := anySlot_stride_pos hB (j := 12) (by omega)
      have h12MkEq : s14.mem (slot 12) = s0.mem (slot 12) :=
        (hOut14 (slot 12) (fun hin => by
          unfold spansDisjoint at hDisj012
          unfold inSpan at hin
          dsimp only [slot, specs] at hDisj012 h12Lo hin hD0' hS0Stride'
          omega)).trans (hPdaAbove (slot 12) (by omega))
      have hNd12 : (specs[12]'(by
          rw [hLenS]
          omega)).isDup = false :=
        nonDup_of_marker_on_validInput hv (by
          rw [hLenS]
          omega) (h12MkEq.symm.trans hMk12S14)
      have hI12 := serializeTx_slot_info c ms sg ix pid hB (j := 12) (by omega) hNd12
      have hD12 := hDisjSlot0 (j := 12) (by omega) (by decide) hNd12
      rcases (bind_ok_iff ..).mp hSink with ⟨_, _, hChk12, hSink⟩
      rw [(checkInitializedTokAcc_spec hChk12).1] at hSink
      rcases (bind_ok_iff ..).mp hSink with ⟨_, _, hPk1, hSink⟩
      rw [((pubkeyEq_ok_iff ..).mp hPk1).2] at hSink
      rcases (bind_ok_iff ..).mp hSink with ⟨_, _, hR1, hSink⟩
      rw [(rew_req_elim hR1).2] at hSink
      rcases (bind_ok_iff ..).mp hSink with ⟨_, _, hPk2, hSink⟩
      rw [((pubkeyEq_ok_iff ..).mp hPk2).2] at hSink
      rcases (bind_ok_iff ..).mp hSink with ⟨_, _, hR2, hCopy⟩
      rw [(rew_req_elim hR2).2] at hCopy
      have hNe12_10 : sink.key ≠ m10.key := by
        have h := txAccSpecs_nonDup_key_ne c ms sg (by omega : 12 < ms.length) (by omega : 10 < ms.length)
          (by decide) hNd12 hNd10
        rw [hAt12, hAt10] at h
        exact h
      have hNe12_7 : sink.key ≠ m7.key := by
        have h := txAccSpecs_nonDup_key_ne c ms sg (by omega : 12 < ms.length) (by omega : 7 < ms.length)
          (by decide) hNd12 hNd7
        rw [hAt12, hAt7] at h
        exact h
      have h264 : (dataPtr (slot 0) + RewOff.burnSinkTok).toNat = (dataPtr (slot 0)).toNat + 264 :=
        u64_add_toNat_noWrap (by
          change (dataPtr (slot 0)).toNat + 264 < 2 ^ 64
          omega)
      have hSubD12 : spansDisjoint (dataPtr (slot 0) + RewOff.burnSinkTok) 32 (keyPtr (slot 12)) 32 := by
        unfold spansDisjoint at hD12 ⊢
        dsimp only [slot, specs] at h264 ⊢
        have h32n : (32 : UInt64).toNat = 32 := rfl
        omega
      have hCopyEq := (pubkeyCopy_ok_iff _ _ _ _ hSubD12 (by omega) hD12.2).mp hCopy
      have hK12Lo : ACC_MEM_LO.toNat ≤ (keyPtr (slot 12)).toNat := by
        have h12Lt : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 12).toNat + 8 < 2 ^ 64 := by omega
        have h8K := u64_add_ofNat_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 12) (k := 8) h12Lt
        have h8Eq : (UInt64.ofNat 8 : UInt64) = 8 := rfl
        rw [h8Eq] at h8K
        change ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 12 + 8).toNat
        dsimp only [slot, specs] at h12Lo
        omega
      have hKey12Pda : readPubkey sPda (keyPtr (slot 12)) = sink.key := by
        have hEq := readPubkey_eq_of_mem_agree (s1 := sPda) (s2 := s0) (p := keyPtr (slot 12))
          hD12.2 (fun x hx => hPdaAbove x (by
            unfold inSpanNat at hx
            omega))
        have hI12K : readPubkey s0 (keyPtr (slot 12)) = sink.key := by
          have h1 := hI12.2.2.2.1
          rw [hAt12] at h1
          exact h1
        exact hEq.trans hI12K
      have hKey12S14 : readPubkey s14 (keyPtr (slot 12)) = readPubkey sPda (keyPtr (slot 12)) :=
        readPubkey_eq_of_mem_agree (s1 := s14) (s2 := sPda) (p := keyPtr (slot 12))
          hD12.2 (fun x hx => hOut14 x (fun hin => by
            unfold spansDisjoint at hD12
            unfold inSpan at hin
            unfold inSpanNat at hx
            dsimp only [slot, specs] at hin hx
            have h32n : (32 : UInt64).toNat = 32 := rfl
            omega))
      refine ⟨fun x hx => by
        rw [hCopyEq]
        exact mem_writePubkey_outside_span s14 _ x _ (by omega) hx,
        hMs13, hNd12, sink, rest', hRestEq, hNe12_10, hNe12_7, ?_, hKey12Pda⟩
      rw [hCopyEq, readPubkey_writePubkey_same s14 _ _ (by omega), hKey12S14]
    have hRunAssoc :
        (let cData := dataPtr (slot 0)
        do
          CPI.zeroWords cData 0 (RewOff.size >>> 3)
          storeU32 cData RewOff.magic MAGIC_REWARD
          storeU8 cData RewOff.pdaBump (s0.readU8 (ixPtr + 1))
          storeU8 cData RewOff.burnMode (s0.readU8 (ixPtr + 2))
          storeU8 cData RewOff.quoteDecimals qDec
          storeU8 cData RewOff.targetDecimals tDec
          pubkeyCopy (cData + RewOff.percProg) (keyPtr (slot 2))
          pubkeyCopy (cData + RewOff.dex) (keyPtr (slot 3))
          pubkeyCopy (cData + RewOff.market) (keyPtr (slot 4))
          storeU64 cData RewOff.marketId mktId
          pubkeyCopy (cData + RewOff.quoteMint) (keyPtr (slot 6))
          pubkeyCopy (cData + RewOff.quoteVault) (keyPtr (slot 7))
          pubkeyCopy (cData + RewOff.targetMint)
            (keyPtr (if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6))
          pubkeyCopy (cData + RewOff.targetEscrow) (keyPtr (slot 10))
          pubkeyCopy (cData + RewOff.targetTokProg)
            (keyPtr (if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8))
          (do
            SolanaM.require (UInt64.ofNat specs.length >= 13) Err.notEnoughAccountKeys
            let burnSinkTok ← nextCursor (slot 11)
            AccountView.requireNonDup burnSinkTok PErr.aliasedAccounts
            checkInitializedTokAcc burnSinkTok
              (if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8)
              (if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6) (slot 5)
            SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 10)))) PErr.aliasedAccounts
            SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 7)))) PErr.aliasedAccounts
            pubkeyCopy (cData + RewOff.burnSinkTok) (keyPtr burnSinkTok))
          storeU64 cData RewOff.epochSlots (s0.readU64 (ixPtr + 4))
          storeU64 cData RewOff.minBatchQuote (s0.readU64 (ixPtr + 12))
          storeU64 cData RewOff.reserveRateE6 (s0.readU64 (ixPtr + 20))) sPda = .ok () sPost := by
      simpa only [bind_assoc] using hRun
    have hEx := initReward_writes_exact (s0 := sPda) (sPost := sPost) (kSinkOpt := some (keyPtr (slot 12)))
      hCfgHi hDisjAll (fun s14 s15 hOut14 hSink => by
        obtain ⟨hFr, _, _, _, _, _, _, _, hRd, _⟩ := hStep14 s14 s15 hOut14 hSink
        exact ⟨hFr, fun _ hSO => by
          cases hSO
          exact hRd⟩) hRunAssoc
    have hBMPost : ∃ sink rest', rest = sink :: rest' ∧ sink.key ≠ m10.key ∧ sink.key ≠ m7.key ∧
        readPubkey sPost (dataPtr (slot 0) + RewOff.burnSinkTok) = sink.key := by
      rcases (bind_ok_iff ..).mp hRunAssoc with ⟨_, sZ, hZw, hRun1⟩
      have hz := (CPI.zeroWords_exact (dataPtr (slot 0)) 0 (RewOff.size >>> 3) sPda sZ
        (show (dataPtr (slot 0)).toNat + (0 : UInt64).toNat + (RewOff.size >>> 3).toNat * 8 < 2 ^ 64 by
          change (dataPtr (slot 0)).toNat + 0 + 51 * 8 < 2 ^ 64
          omega) hZw).2.2
      have hOutZ : ∀ x, ¬ inSpan (dataPtr (slot 0)) 408 x → sZ.mem x = sPda.mem x := fun x hx =>
        hz x (by
          unfold inSpan at hx
          have h0n : (0 : UInt64).toNat = 0 := rfl
          have h51 : (RewOff.size >>> 3).toNat = 51 := rfl
          rw [h0n, h51]
          omega)
      have hStO (off : UInt64) (ho : off.toNat ≤ 408) :
          (dataPtr (slot 0) + off).toNat = (dataPtr (slot 0)).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      have hPcOut {st st' : SvmState} {off : UInt64} {src : Ptr} (ho : off.toNat + 32 ≤ 408)
          (hSD : spansDisjoint (dataPtr (slot 0)) 408 src 32 ∧ src.toNat + 32 ≤ 2 ^ 64)
          (hPrev : ∀ x, ¬ inSpan (dataPtr (slot 0)) 408 x → st.mem x = sPda.mem x)
          (hPc : pubkeyCopy (dataPtr (slot 0) + off) src st = .ok () st') :
          ∀ x, ¬ inSpan (dataPtr (slot 0)) 408 x → st'.mem x = sPda.mem x := by
        intro x hx
        have hO := hStO off (by omega)
        have h32n : (32 : UInt64).toNat = 32 := rfl
        have hSubD : spansDisjoint (dataPtr (slot 0) + off) 32 src 32 := by
          unfold spansDisjoint at hSD ⊢
          omega
        rw [(pubkeyCopy_ok_iff _ _ _ _ hSubD (by omega) hSD.2).mp hPc,
          mem_writePubkey_outside_span st _ x _ (by omega) (fun hin => hx (by
            unfold inSpan at hin ⊢
            omega))]
        exact hPrev x hx
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s1, h1, hRun1⟩
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s2, h2, hRun1⟩
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s3, h3, hRun1⟩
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s4, h4, hRun1⟩
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s5, h5, hRun1⟩
      have hOut5 : ∀ x, ¬ inSpan (dataPtr (slot 0)) 408 x → s5.mem x = sPda.mem x := by
        intro x hx
        have h4o := hStO RewOff.pdaBump (by decide)
        have h5o := hStO RewOff.burnMode (by decide)
        have h6o := hStO RewOff.quoteDecimals (by decide)
        have h7o := hStO RewOff.targetDecimals (by decide)
        have h4n : RewOff.pdaBump.toNat = 4 := rfl
        have h5n : RewOff.burnMode.toNat = 5 := rfl
        have h6n : RewOff.quoteDecimals.toNat = 6 := rfl
        have h7n : RewOff.targetDecimals.toNat = 7 := rfl
        have h408n : (408 : UInt64).toNat = 408 := rfl
        unfold inSpan at hx
        rw [rew_st8_elim h5, mem_writeU8_ne _ _ _ _ (fun h => hx (by
            rw [h]
            omega)),
          rew_st8_elim h4, mem_writeU8_ne _ _ _ _ (fun h => hx (by
            rw [h]
            omega)),
          rew_st8_elim h3, mem_writeU8_ne _ _ _ _ (fun h => hx (by
            rw [h]
            omega)),
          rew_st8_elim h2, mem_writeU8_ne _ _ _ _ (fun h => hx (by
            rw [h]
            omega)),
          rew_st32_elim h1, show RewOff.magic = 0 from rfl, u64_add_0,
          mem_writeU32_outside_span _ _ _ _ (by omega)
            (fun hin => hx (by
              unfold inSpan at hin
              have h4m : (4 : UInt64).toNat = 4 := rfl
              omega))]
        exact hOutZ x hx
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s6, h6, hRun1⟩
      have hOut6 := hPcOut (off := RewOff.percProg) (by decide) (hDisjAll _ (Or.inl rfl)) hOut5 h6
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s7, h7, hRun1⟩
      have hOut7 := hPcOut (off := RewOff.dex) (by decide) (hDisjAll _ (Or.inr (Or.inl rfl))) hOut6 h7
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s8, h8, hRun1⟩
      have hOut8 := hPcOut (off := RewOff.market) (by decide) (hDisjAll _ (Or.inr (Or.inr (Or.inl rfl)))) hOut7 h8
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s9, h9, hRun1⟩
      have hOut9 : ∀ x, ¬ inSpan (dataPtr (slot 0)) 408 x → s9.mem x = sPda.mem x := by
        intro x hx
        have h400 := hStO RewOff.marketId (by decide)
        have h400n : RewOff.marketId.toNat = 400 := rfl
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have h408n : (408 : UInt64).toNat = 408 := rfl
        rw [rew_st64_elim h9, mem_writeU64_outside_span _ _ _ _ (by omega)
          (fun hin => hx (by
            unfold inSpan at hin ⊢
            omega))]
        exact hOut8 x hx
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s10, h10, hRun1⟩
      have hOut10 := hPcOut (off := RewOff.quoteMint) (by decide)
        (hDisjAll _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hOut9 h10
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s11, h11, hRun1⟩
      have hOut11 := hPcOut (off := RewOff.quoteVault) (by decide)
        (hDisjAll _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hOut10 h11
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s12, h12, hRun1⟩
      have hOut12 := hPcOut (off := RewOff.targetMint) (by decide)
        (hDisjAll _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hOut11 h12
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s13, h13, hRun1⟩
      have hOut13 := hPcOut (off := RewOff.targetEscrow) (by decide)
        (hDisjAll _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hOut12 h13
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s14, h14, hRun1⟩
      have hOut14 := hPcOut (off := RewOff.targetTokProg) (by decide)
        (hDisjAll _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) hOut13 h14
      rcases (bind_ok_iff ..).mp hRun1 with ⟨_, s15, h15, _⟩
      obtain ⟨_, _, _, sink, rest', hRestEq, hNe10, hNe7, _, hKey12Pda⟩ := hStep14 s14 s15 hOut14 h15
      exact ⟨sink, rest', hRestEq, hNe10, hNe7,
        (hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ rfl).trans hKey12Pda⟩
    exact ⟨hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2.1, hEx.2.2.2.2.1, hEx.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ => hBMPost⟩
  · rw [ite_eq_right hBM1] at hRun
    have hRunPure :
        (let cData := dataPtr (slot 0)
        do
          CPI.zeroWords cData 0 (RewOff.size >>> 3)
          storeU32 cData RewOff.magic MAGIC_REWARD
          storeU8 cData RewOff.pdaBump (s0.readU8 (ixPtr + 1))
          storeU8 cData RewOff.burnMode (s0.readU8 (ixPtr + 2))
          storeU8 cData RewOff.quoteDecimals qDec
          storeU8 cData RewOff.targetDecimals tDec
          pubkeyCopy (cData + RewOff.percProg) (keyPtr (slot 2))
          pubkeyCopy (cData + RewOff.dex) (keyPtr (slot 3))
          pubkeyCopy (cData + RewOff.market) (keyPtr (slot 4))
          storeU64 cData RewOff.marketId mktId
          pubkeyCopy (cData + RewOff.quoteMint) (keyPtr (slot 6))
          pubkeyCopy (cData + RewOff.quoteVault) (keyPtr (slot 7))
          pubkeyCopy (cData + RewOff.targetMint)
            (keyPtr (if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6))
          pubkeyCopy (cData + RewOff.targetEscrow) (keyPtr (slot 10))
          pubkeyCopy (cData + RewOff.targetTokProg)
            (keyPtr (if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8))
          SolanaM.pure ()
          storeU64 cData RewOff.epochSlots (s0.readU64 (ixPtr + 4))
          storeU64 cData RewOff.minBatchQuote (s0.readU64 (ixPtr + 12))
          storeU64 cData RewOff.reserveRateE6 (s0.readU64 (ixPtr + 20))) sPda = .ok () sPost := by
      dsimp only
      rw [solanaM_pure_bind]
      exact hRun
    have hPureStep : ∀ (s14 s15 : SvmState),
        (∀ x, ¬ inSpan (dataPtr (slot 0)) 408 x → s14.mem x = sPda.mem x) →
        SolanaM.pure () s14 = .ok () s15 →
        (∀ x, ¬ inSpan (dataPtr (slot 0) + RewOff.burnSinkTok) 32 x → s15.mem x = s14.mem x) ∧
        (∀ kSink : Ptr, (none : Option Ptr) = some kSink →
          readPubkey s15 (dataPtr (slot 0) + RewOff.burnSinkTok) = readPubkey sPda kSink) := by
      intro s14 s15 _ hP
      have hEq : s14 = s15 := (SvmStep.ok.inj hP).2
      rw [← hEq]
      exact ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
    have hEx := initReward_writes_exact (cfg := slot 0) (s0 := sPda) (sPost := sPost)
      (sinkStep := SolanaM.pure ()) (kSinkOpt := none) hCfgHi hDisjAll hPureStep hRunPure
    exact ⟨hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2.1, hEx.2.2.2.2.1, hEx.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun hEq => absurd (beq_iff_eq.mpr hEq) hBM1⟩

theorem initReward_frame_of_postOut0 {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    {m0 : TxAccMeta} {msRest : List TxAccMeta} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (hLive : RewardLive c ms) (hMs : ms = m0 :: msRest)
    (hNd0 : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length, hMs]
      simp)).isDup = false)
    (hD0 : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0).toNat + 88)
    (hS0Stride : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length, hMs]
      simp)).stride.toNat ≥ 88 + 408)
    (hPostOut0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) 408 x →
      sPost.mem x = (serializeTx c ms sg ix pid).mem x) :
    ∀ k, k ≠ m0.key → (commitTx c ms sg sPost).accts k = c.accts k := by
  let s0 := serializeTx c ms sg ix pid
  let specs := txAccSpecs c ms sg
  let slot (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
  have hLenS : specs.length = ms.length := txAccSpecs_length c ms sg
  have hPos0 : 0 < ms.length := by
    rw [hMs]
    simp
  have hD0' : (dataPtr (slot 0)).toNat = (slot 0).toNat + 88 := hD0
  have hS0Stride' : (specs[0]'(by
      rw [hLenS]
      omega)).stride.toNat ≥ 88 + 408 := hS0Stride
  have h408n : (408 : UInt64).toNat = 408 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  intro k hkNe
  cases hCk : c.accts k with
  | some oldA =>
    apply commitTx_acct_unchanged_of_mem_agree c ms sg ix pid sPost k oldA hB hCk
      (fun hW => hLive k hW oldA hCk)
    intro j hj hkj hndj
    dsimp only
    intro x hx
    have hNe0 : j ≠ 0 := by
      intro h0
      subst h0
      simp [hMs] at hkj
      exact hkNe hkj.symm
    have hIj := serializeTx_slot_info c ms sg ix pid hB hj hndj
    have hDisj := (commitTx_committed_slot_disjoint c ms sg ix pid hB hPos0 hj hNe0 hNd0 hndj).2
    have hStrideJ := nonDup_stride_ge hB hj hndj
    have hOr : c.acctOrEmpty (ms[j]'hj).key = oldA := by
      rw [hkj]
      unfold Chain.acctOrEmpty
      rw [hCk]
    rw [hOr] at hStrideJ
    have hJHi : (slot j).toNat + 88 < 2 ^ 64 := by
      dsimp only [slot, specs]
      omega
    have h40 : (slot j + 40).toNat = (slot j).toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    unfold inSpanNat at hx
    unfold spansDisjoint at hDisj
    dsimp only [slot, specs] at h40 hD0' hS0Stride' hx ⊢
    exact hPostOut0 x (by omega) (fun hin => by
      unfold inSpan at hin
      omega)
  | none =>
    by_cases hWrt : metaIsWritable ms k = true
    · obtain ⟨j, hj, hkj, hndj, _⟩ := commitTx_writable_slot c ms sg sPost hWrt
      have hNe0 : j ≠ 0 := by
        intro h0
        subst h0
        simp [hMs] at hkj
        exact hkNe hkj.symm
      have hIj := serializeTx_slot_info c ms sg ix pid hB hj hndj
      have hDisj := (commitTx_committed_slot_disjoint c ms sg ix pid hB hPos0 hj hNe0 hNd0 hndj).2
      have hStrideJ := nonDup_stride_ge hB hj hndj
      have hJHi : (slot j).toNat + 88 < 2 ^ 64 := by
        dsimp only [slot, specs]
        omega
      have h72 : (slot j + ABI.accLamportsOffset).toNat = (slot j).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      have hLam0 : sPost.readU64 (slot j + ABI.accLamportsOffset) = 0 := by
        have hEq := readU64_eq_of_memEqRange (s1 := sPost) (s2 := s0) (a := slot j + ABI.accLamportsOffset)
          (by omega) (fun x hx => hPostOut0 x (by
            unfold inSpan at hx
            dsimp only [slot, specs] at h72 hx
            omega) (fun hin => by
            unfold spansDisjoint at hDisj
            unfold inSpan at hx hin
            dsimp only [slot, specs] at h72 hx hD0' hS0Stride'
            omega))
        rw [hEq, hIj.2.2.2.2.2.1, hkj]
        unfold Chain.acctOrEmpty
        rw [hCk]
      exact commitTx_slot_reaped c ms sg sPost hWrt hj hkj hndj hLam0
    · have hFalse : metaIsWritable ms k = false := by
        cases hW : metaIsWritable ms k
        · rfl
        · exact absurd hW hWrt
      exact (commitTx_readOnly_eq c ms sg sPost hFalse).trans (by rw [hCk])

private theorem peelIfCont {P : Prop} [Decidable P] {k m : SolanaM Unit} {u sPost : SvmState}
    (hm : m u = .ok () sPost → k u = .ok () sPost)
    (h : (if P then m else k) u = .ok () sPost) : k u = .ok () sPost := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h
    exact hm h
  · rw [ite_eq_right hP] at h
    exact h

private theorem peelReq {cnd : Bool} {err : UInt64} {f : Unit → SolanaM Unit} {u sPost : SvmState}
    (h : (SolanaM.require cnd err >>= f) u = .ok () sPost) : cnd = true ∧ f () u = .ok () sPost := by
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hR, hf⟩
  have hE := rew_req_elim hR
  rw [hE.2] at hf
  exact ⟨hE.1, hf⟩

structure InitPrePda (s0 sPost : SvmState) (nAccs ixLen : Nat)
    (slot : Nat → AccountView) (ixPtr pidPtr : Ptr) : Prop where
  h12 : 12 ≤ nAccs
  hIx28 : 28 ≤ ixLen
  hMk0 : s0.mem (slot 0) = ABI.nonDupMarker
  hMk2 : s0.mem (slot 2) = ABI.nonDupMarker
  hMk3 : s0.mem (slot 3) = ABI.nonDupMarker
  hMk4 : s0.mem (slot 4) = ABI.nonDupMarker
  hMk5 : s0.mem (slot 5) = ABI.nonDupMarker
  hMk6 : s0.mem (slot 6) = ABI.nonDupMarker
  hMk7 : s0.mem (slot 7) = ABI.nonDupMarker
  hMk8 : s0.mem (slot 8) = ABI.nonDupMarker
  hMk10 : s0.mem (slot 10) = ABI.nonDupMarker
  hTMintMark : s0.mem (slot 9) = ABI.nonDupMarker ∨ s0.mem (slot 9) = UInt8.ofNat 6
  hTProgMark : s0.mem (slot 11) = ABI.nonDupMarker ∨ s0.mem (slot 11) = UInt8.ofNat 8
  hSg0B : (s0.readU8 (slot 0 + ABI.accIsSignerOffset) != 0) = true
  hWr0B : (s0.readU8 (slot 0 + ABI.accIsWritableOffset) != 0) = true
  hLen0B : (s0.readU64 (slot 0 + ABI.accDataLenOffset) == RewOff.size) = true
  hMag0B : (s0.readU32 (dataPtr (slot 0) + RewOff.magic) == 0) = true
  hDexOwnEq : readPubkey s0 (ownerPtr (slot 3)) = readPubkey s0 (keyPtr (slot 2))
  hDexLenB : (s0.readU64 (slot 3 + ABI.accDataLenOffset) == DexOff.size) = true
  hDexMagB : (s0.readU32 (dataPtr (slot 3) + DexOff.magic) == MAGIC_DEX) = true
  hMktOwnEq : readPubkey s0 (ownerPtr (slot 4)) = readPubkey s0 (keyPtr (slot 2))
  hMktLenB : (s0.readU64 (slot 4 + ABI.accDataLenOffset) == MktOff.size) = true
  hMktMagB : (s0.readU32 (dataPtr (slot 4) + MktOff.magic) == MAGIC_MARKET) = true
  hMktDexEq : readPubkey s0 (keyPtr (slot 3)) = readPubkey s0 (dataPtr (slot 4) + MktOff.dex)
  hDexQmEq : readPubkey s0 (keyPtr (slot 6)) = readPubkey s0 (dataPtr (slot 3) + DexOff.quoteMint)
  hMktRecEq : readPubkey s0 (keyPtr (slot 5)) = readPubkey s0 (dataPtr (slot 4) + MktOff.rewardRecipient)
  hQVLen : 165 ≤ s0.readU64 (slot 7 + ABI.accDataLenOffset)
  hQVMint : readPubkey s0 (dataPtr (slot 7) + 0) = readPubkey s0 (keyPtr (slot 6))
  hQVOwn : readPubkey s0 (dataPtr (slot 7) + 32) = readPubkey s0 (keyPtr (slot 5))
  hTELen : 165 ≤ s0.readU64 (slot 10 + ABI.accDataLenOffset)
  hTEMint : readPubkey s0 (dataPtr (slot 10) + 0) =
    readPubkey s0 (keyPtr (if s0.mem (slot 9) == ABI.nonDupMarker then slot 9 else slot 6))
  hTEOwn : readPubkey s0 (dataPtr (slot 10) + 32) = readPubkey s0 (keyPtr (slot 5))
  hQVAmtB : (s0.readU64 (dataPtr (slot 7) + 64) == 0) = true
  hTEAmtB : (s0.readU64 (dataPtr (slot 10) + 64) == 0) = true
  hNe7_10 : readPubkey s0 (keyPtr (slot 7)) ≠ readPubkey s0 (keyPtr (slot 10))
  hRunPda : ∃ (qDec tDec : UInt8) (tMintLen : UInt64),
    (let mktId := s0.readU64 (dataPtr (slot 4) + MktOff.marketId)
    let bump := s0.readU8 (ixPtr + 1)
    let burnMode := s0.readU8 (ixPtr + 2)
    let epSlots := s0.readU64 (ixPtr + 4)
    let minBatch := s0.readU64 (ixPtr + 12)
    let initRate := s0.readU64 (ixPtr + 20)
    let tMint := if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6
    let tProg := if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8
    do
      verifyRewAuthPda (slot 0) (slot 5) bump pidPtr
      SolanaM.require (burnMode <= 1) RErr.badBurnMode
      SolanaM.require ((← loadU32 (dataPtr tMint) 46) == 0) RErr.mintMismatch
      let tfOff ← LeanSVM.Token2022.findExtensionOffset (dataPtr tMint) tMintLen
        LeanSVM.Token2022.ExtensionType.TransferFeeConfig
      SolanaM.require (burnMode == 0 || tfOff == 0) RErr.mintMismatch
      if burnMode == 0 then
        SolanaM.require (!(← isNativeMint tMint)) RErr.badBurnMode
        SolanaM.require ((← loadU32 (dataPtr (slot 10)) 109) == 0) RErr.badBurnMode
      SolanaM.require (epSlots >= MIN_EPOCH_SLOTS && epSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
      SolanaM.require (minBatch >= 1) PErr.invalidParams
      SolanaM.require (minBatch <= 4_611_686_018_427) PErr.invalidParams
      SolanaM.require (initRate >= MIN_RATE_E6 && initRate <= MAX_RATE_E6) PErr.invalidParams
      let cData := dataPtr (slot 0)
      CPI.zeroWords cData 0 (RewOff.size >>> 3)
      storeU32 cData RewOff.magic MAGIC_REWARD
      storeU8 cData RewOff.pdaBump bump
      storeU8 cData RewOff.burnMode burnMode
      storeU8 cData RewOff.quoteDecimals qDec
      storeU8 cData RewOff.targetDecimals tDec
      pubkeyCopy (cData + RewOff.percProg) (keyPtr (slot 2))
      pubkeyCopy (cData + RewOff.dex) (keyPtr (slot 3))
      pubkeyCopy (cData + RewOff.market) (keyPtr (slot 4))
      storeU64 cData RewOff.marketId mktId
      pubkeyCopy (cData + RewOff.quoteMint) (keyPtr (slot 6))
      pubkeyCopy (cData + RewOff.quoteVault) (keyPtr (slot 7))
      pubkeyCopy (cData + RewOff.targetMint) (keyPtr tMint)
      pubkeyCopy (cData + RewOff.targetEscrow) (keyPtr (slot 10))
      pubkeyCopy (cData + RewOff.targetTokProg) (keyPtr tProg)
      if burnMode == 1 then
        SolanaM.require (UInt64.ofNat nAccs >= 13) Err.notEnoughAccountKeys
        let burnSinkTok ← nextCursor (slot 11)
        AccountView.requireNonDup burnSinkTok PErr.aliasedAccounts
        checkInitializedTokAcc burnSinkTok tProg tMint (slot 5)
        SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 10)))) PErr.aliasedAccounts
        SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 7)))) PErr.aliasedAccounts
        pubkeyCopy (cData + RewOff.burnSinkTok) (keyPtr burnSinkTok)
      storeU64 cData RewOff.epochSlots epSlots
      storeU64 cData RewOff.minBatchQuote minBatch
      storeU64 cData RewOff.reserveRateE6 initRate) s0 = .ok () sPost

private theorem initReward_peel_part2 {s0 sPost : SvmState} {nAccs : Nat}
    {slot : Nat → AccountView} {ixPtr pidPtr : Ptr} {qDec tDec : UInt8} {tMintLen : UInt64}
    (hRun :
      (let tMint := if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6
      let tProg := if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8
      do
        SolanaM.require (← pubkeyEq (ownerPtr (slot 3)) (keyPtr (slot 2))) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen (slot 3)) == DexOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (dataPtr (slot 3)) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (ownerPtr (slot 4)) (keyPtr (slot 2))) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen (slot 4)) == MktOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (dataPtr (slot 4)) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
        let dData := dataPtr (slot 3)
        let mData := dataPtr (slot 4)
        SolanaM.require (← pubkeyEq (keyPtr (slot 3)) (mData + MktOff.dex)) RErr.dexMismatch
        SolanaM.require (← pubkeyEq (keyPtr (slot 6)) (dData + DexOff.quoteMint)) RErr.mintMismatch
        let allowFreeze ← loadU8 dData DexOff.allowFreeze
        LeanSVM.Token2022.requireCollateralMint (slot 6) (slot 8) qDec (allowFreeze == 1)
          RErr.mintMismatch Err.invalidAccountData Err.uninitializedAccount RErr.mintMismatch
        SolanaM.require (← pubkeyEq (keyPtr (slot 5)) (mData + MktOff.rewardRecipient)) RErr.recipientBad
        let mktId ← loadU64 mData MktOff.marketId
        checkInitializedTokAcc (slot 7) (slot 8) (slot 6) (slot 5)
        checkInitializedTokAcc (slot 10) tProg tMint (slot 5)
        SolanaM.require ((← loadU64 (dataPtr (slot 7)) 64) == 0) RErr.vaultMismatch
        SolanaM.require ((← loadU64 (dataPtr (slot 10)) 64) == 0) RErr.vaultMismatch
        SolanaM.require (!(← pubkeyEq (keyPtr (slot 7)) (keyPtr (slot 10)))) PErr.aliasedAccounts
        let bump ← loadU8 ixPtr 1
        let burnMode ← loadU8 ixPtr 2
        let epochSlots ← loadU64 ixPtr 4
        let minBatchQuote ← loadU64 ixPtr 12
        let initReserveRateE6 ← loadU64 ixPtr 20
        verifyRewAuthPda (slot 0) (slot 5) bump pidPtr
        SolanaM.require (burnMode <= 1) RErr.badBurnMode
        SolanaM.require ((← loadU32 (dataPtr tMint) 46) == 0) RErr.mintMismatch
        let tfOff ← LeanSVM.Token2022.findExtensionOffset (dataPtr tMint) tMintLen
          LeanSVM.Token2022.ExtensionType.TransferFeeConfig
        SolanaM.require (burnMode == 0 || tfOff == 0) RErr.mintMismatch
        if burnMode == 0 then
          SolanaM.require (!(← isNativeMint tMint)) RErr.badBurnMode
          SolanaM.require ((← loadU32 (dataPtr (slot 10)) 109) == 0) RErr.badBurnMode
        SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (minBatchQuote <= 4_611_686_018_427) PErr.invalidParams
        SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams
        let cData := dataPtr (slot 0)
        CPI.zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8 cData RewOff.pdaBump bump
        storeU8 cData RewOff.burnMode burnMode
        storeU8 cData RewOff.quoteDecimals qDec
        storeU8 cData RewOff.targetDecimals tDec
        pubkeyCopy (cData + RewOff.percProg) (keyPtr (slot 2))
        pubkeyCopy (cData + RewOff.dex) (keyPtr (slot 3))
        pubkeyCopy (cData + RewOff.market) (keyPtr (slot 4))
        storeU64 cData RewOff.marketId mktId
        pubkeyCopy (cData + RewOff.quoteMint) (keyPtr (slot 6))
        pubkeyCopy (cData + RewOff.quoteVault) (keyPtr (slot 7))
        pubkeyCopy (cData + RewOff.targetMint) (keyPtr tMint)
        pubkeyCopy (cData + RewOff.targetEscrow) (keyPtr (slot 10))
        pubkeyCopy (cData + RewOff.targetTokProg) (keyPtr tProg)
        if burnMode == 1 then
          SolanaM.require (UInt64.ofNat nAccs >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← nextCursor (slot 11)
          AccountView.requireNonDup burnSinkTok PErr.aliasedAccounts
          checkInitializedTokAcc burnSinkTok tProg tMint (slot 5)
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 10)))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 7)))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epochSlots
        storeU64 cData RewOff.minBatchQuote minBatchQuote
        storeU64 cData RewOff.reserveRateE6 initReserveRateE6) s0 = .ok () sPost) :
    readPubkey s0 (ownerPtr (slot 3)) = readPubkey s0 (keyPtr (slot 2)) ∧
    (s0.readU64 (slot 3 + ABI.accDataLenOffset) == DexOff.size) = true ∧
    (s0.readU32 (dataPtr (slot 3) + DexOff.magic) == MAGIC_DEX) = true ∧
    readPubkey s0 (ownerPtr (slot 4)) = readPubkey s0 (keyPtr (slot 2)) ∧
    (s0.readU64 (slot 4 + ABI.accDataLenOffset) == MktOff.size) = true ∧
    (s0.readU32 (dataPtr (slot 4) + MktOff.magic) == MAGIC_MARKET) = true ∧
    readPubkey s0 (keyPtr (slot 3)) = readPubkey s0 (dataPtr (slot 4) + MktOff.dex) ∧
    readPubkey s0 (keyPtr (slot 6)) = readPubkey s0 (dataPtr (slot 3) + DexOff.quoteMint) ∧
    readPubkey s0 (keyPtr (slot 5)) = readPubkey s0 (dataPtr (slot 4) + MktOff.rewardRecipient) ∧
    165 ≤ s0.readU64 (slot 7 + ABI.accDataLenOffset) ∧
    readPubkey s0 (dataPtr (slot 7) + 0) = readPubkey s0 (keyPtr (slot 6)) ∧
    readPubkey s0 (dataPtr (slot 7) + 32) = readPubkey s0 (keyPtr (slot 5)) ∧
    165 ≤ s0.readU64 (slot 10 + ABI.accDataLenOffset) ∧
    readPubkey s0 (dataPtr (slot 10) + 0) =
      readPubkey s0 (keyPtr (if s0.mem (slot 9) == ABI.nonDupMarker then slot 9 else slot 6)) ∧
    readPubkey s0 (dataPtr (slot 10) + 32) = readPubkey s0 (keyPtr (slot 5)) ∧
    (s0.readU64 (dataPtr (slot 7) + 64) == 0) = true ∧
    (s0.readU64 (dataPtr (slot 10) + 64) == 0) = true ∧
    readPubkey s0 (keyPtr (slot 7)) ≠ readPubkey s0 (keyPtr (slot 10)) ∧
    (let mktId := s0.readU64 (dataPtr (slot 4) + MktOff.marketId)
    let bump := s0.readU8 (ixPtr + 1)
    let burnMode := s0.readU8 (ixPtr + 2)
    let epSlots := s0.readU64 (ixPtr + 4)
    let minBatch := s0.readU64 (ixPtr + 12)
    let initRate := s0.readU64 (ixPtr + 20)
    let tMint := if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6
    let tProg := if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8
    do
      verifyRewAuthPda (slot 0) (slot 5) bump pidPtr
      SolanaM.require (burnMode <= 1) RErr.badBurnMode
      SolanaM.require ((← loadU32 (dataPtr tMint) 46) == 0) RErr.mintMismatch
      let tfOff ← LeanSVM.Token2022.findExtensionOffset (dataPtr tMint) tMintLen
        LeanSVM.Token2022.ExtensionType.TransferFeeConfig
      SolanaM.require (burnMode == 0 || tfOff == 0) RErr.mintMismatch
      if burnMode == 0 then
        SolanaM.require (!(← isNativeMint tMint)) RErr.badBurnMode
        SolanaM.require ((← loadU32 (dataPtr (slot 10)) 109) == 0) RErr.badBurnMode
      SolanaM.require (epSlots >= MIN_EPOCH_SLOTS && epSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
      SolanaM.require (minBatch >= 1) PErr.invalidParams
      SolanaM.require (minBatch <= 4_611_686_018_427) PErr.invalidParams
      SolanaM.require (initRate >= MIN_RATE_E6 && initRate <= MAX_RATE_E6) PErr.invalidParams
      let cData := dataPtr (slot 0)
      CPI.zeroWords cData 0 (RewOff.size >>> 3)
      storeU32 cData RewOff.magic MAGIC_REWARD
      storeU8 cData RewOff.pdaBump bump
      storeU8 cData RewOff.burnMode burnMode
      storeU8 cData RewOff.quoteDecimals qDec
      storeU8 cData RewOff.targetDecimals tDec
      pubkeyCopy (cData + RewOff.percProg) (keyPtr (slot 2))
      pubkeyCopy (cData + RewOff.dex) (keyPtr (slot 3))
      pubkeyCopy (cData + RewOff.market) (keyPtr (slot 4))
      storeU64 cData RewOff.marketId mktId
      pubkeyCopy (cData + RewOff.quoteMint) (keyPtr (slot 6))
      pubkeyCopy (cData + RewOff.quoteVault) (keyPtr (slot 7))
      pubkeyCopy (cData + RewOff.targetMint) (keyPtr tMint)
      pubkeyCopy (cData + RewOff.targetEscrow) (keyPtr (slot 10))
      pubkeyCopy (cData + RewOff.targetTokProg) (keyPtr tProg)
      if burnMode == 1 then
        SolanaM.require (UInt64.ofNat nAccs >= 13) Err.notEnoughAccountKeys
        let burnSinkTok ← nextCursor (slot 11)
        AccountView.requireNonDup burnSinkTok PErr.aliasedAccounts
        checkInitializedTokAcc burnSinkTok tProg tMint (slot 5)
        SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 10)))) PErr.aliasedAccounts
        SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 7)))) PErr.aliasedAccounts
        pubkeyCopy (cData + RewOff.burnSinkTok) (keyPtr burnSinkTok)
      storeU64 cData RewOff.epochSlots epSlots
      storeU64 cData RewOff.minBatchQuote minBatch
      storeU64 cData RewOff.reserveRateE6 initRate) s0 = .ok () sPost := by
  dsimp only at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  obtain ⟨hPkB, hPkS⟩ := (pubkeyEq_ok_iff ..).mp hPk
  rw [hPkS] at hRun
  obtain ⟨hPkT, hRun⟩ := peelReq hRun
  have hDexOwnEq : readPubkey s0 (ownerPtr (slot 3)) = readPubkey s0 (keyPtr (slot 2)) :=
    of_decide_eq_true (hPkB.symm.trans hPkT)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hDexLenB, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hDexMagB, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  obtain ⟨hPkB, hPkS⟩ := (pubkeyEq_ok_iff ..).mp hPk
  rw [hPkS] at hRun
  obtain ⟨hPkT, hRun⟩ := peelReq hRun
  have hMktOwnEq : readPubkey s0 (ownerPtr (slot 4)) = readPubkey s0 (keyPtr (slot 2)) :=
    of_decide_eq_true (hPkB.symm.trans hPkT)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hMktLenB, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hMktMagB, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  obtain ⟨hDexEqB, hDexSt⟩ := (pubkeyEq_ok_iff ..).mp hPk
  rw [hDexSt] at hRun
  obtain ⟨hDexEqT, hRun⟩ := peelReq hRun
  have hMktDexEq : readPubkey s0 (keyPtr (slot 3)) = readPubkey s0 (dataPtr (slot 4) + MktOff.dex) :=
    of_decide_eq_true (hDexEqB.symm.trans hDexEqT)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  obtain ⟨hQmEqB, hQmSt⟩ := (pubkeyEq_ok_iff ..).mp hPk
  rw [hQmSt] at hRun
  obtain ⟨hQmEqT, hRun⟩ := peelReq hRun
  have hDexQmEq : readPubkey s0 (keyPtr (slot 6)) = readPubkey s0 (dataPtr (slot 3) + DexOff.quoteMint) :=
    of_decide_eq_true (hQmEqB.symm.trans hQmEqT)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hCol, hRun⟩
  rw [(requireCollateralMint_ok_iff.mp hCol).1] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  obtain ⟨hRecEqB, hRecSt⟩ := (pubkeyEq_ok_iff ..).mp hPk
  rw [hRecSt] at hRun
  obtain ⟨hRecEqT, hRun⟩ := peelReq hRun
  have hMktRecEq : readPubkey s0 (keyPtr (slot 5)) = readPubkey s0 (dataPtr (slot 4) + MktOff.rewardRecipient) :=
    of_decide_eq_true (hRecEqB.symm.trans hRecEqT)
  rcases (bind_ok_iff ..).mp hRun with ⟨mktId, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hQV, hRun⟩
  obtain ⟨hQVS, hQVLen, hQVMint, hQVOwn⟩ := checkInitializedTokAcc_spec hQV
  rw [hQVS] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hTE, hRun⟩
  obtain ⟨hTES, hTELen, hTEMint, hTEOwn⟩ := checkInitializedTokAcc_spec hTE
  rw [hTES] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hQVAmtB, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hTEAmtB, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  obtain ⟨hNeVTB, hNeSt⟩ := (pubkeyEq_ok_iff ..).mp hPk
  rw [hNeSt] at hRun
  obtain ⟨hNeVTT, hRun⟩ := peelReq hRun
  have hNe7_10 : readPubkey s0 (keyPtr (slot 7)) ≠ readPubkey s0 (keyPtr (slot 10)) := by
    intro hEq
    have hT : decide (readPubkey s0 (keyPtr (slot 7)) = readPubkey s0 (keyPtr (slot 10))) = true :=
      decide_eq_true hEq
    rw [hNeVTB, hT] at hNeVTT
    cases hNeVTT
  rcases (bind_ok_iff ..).mp hRun with ⟨bump, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨burnMode, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨epSlots, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨minBatch, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨initRate, _, hL, hRun⟩
  cases hL
  exact ⟨hDexOwnEq, hDexLenB, hDexMagB, hMktOwnEq, hMktLenB, hMktMagB,
    hMktDexEq, hDexQmEq, hMktRecEq,
    hQVLen, u64_add_0 _ ▸ hQVMint, hQVOwn, hTELen, u64_add_0 _ ▸ hTEMint, hTEOwn,
    hQVAmtB, hTEAmtB, hNe7_10, hRun⟩

theorem initReward_peel_prePda {s0 sPost : SvmState} {nAccs ixLen : Nat}
    {slot : Nat → AccountView} {ixPtr pidPtr : Ptr}
    (hParse : LeanSVM.Input.parseIxOnly ACC_MEM_LO s0 =
      .ok (UInt64.ofNat nAccs, slot 0, { ptr := ixPtr, len := UInt64.ofNat ixLen }, pidPtr) s0)
    (hNc : 12 ≤ nAccs → ∀ k k', k < 11 → k' = k + 1 → nextCursor (slot k) s0 = .ok (slot k') s0)
    (hPos : 1 ≤ ixLen) (hIxLt : ixLen < 2 ^ 64) (hOp : s0.readU8 (ixPtr + 0) = 0)
    (hDisp : Percolator.RewardModule.dispatch ACC_MEM_LO s0 = .ok () sPost) :
    InitPrePda s0 sPost nAccs ixLen slot ixPtr pidPtr := by
  have hIxGe1 : UInt64.ofNat ixLen ≥ 1 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
    exact hPos
  have hRun : handleInitReward ACC_MEM_LO s0 = .ok () sPost := by
    unfold Percolator.RewardModule.dispatch at hDisp
    rw [bind_ok_rw hParse] at hDisp
    dsimp only at hDisp
    rw [bind_ok_rw (require_ok_rw _ _ _ (decide_eq_true hIxGe1))] at hDisp
    have hLd : loadU8 ixPtr 0 s0 = .ok 0 s0 := by
      change SvmStep.ok (s0.readU8 (ixPtr + 0)) s0 = .ok 0 s0
      rw [hOp]
    rw [bind_ok_rw hLd] at hDisp
    exact hDisp
  unfold handleInitReward RewardModule.requireNonDup at hRun
  rw [bind_ok_rw hParse] at hRun
  dsimp only at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hReq12, hRun⟩
  have hReq12B := (rew_req_elim hReq12).1
  rw [(rew_req_elim hReq12).2] at hRun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq12B
  have h12 : 12 ≤ nAccs := by
    have h := UInt64.le_iff_toNat_le.mp hReq12B.1
    rw [UInt64.toNat_ofNat'] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  have hIx28 : 28 ≤ ixLen := by
    have h := UInt64.le_iff_toNat_le.mp hReq12B.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt] at h
    exact h
  have hNc' := hNc h12
  rw [bind_ok_rw (hNc' 0 1 (by decide) rfl), bind_ok_rw (hNc' 1 2 (by decide) rfl),
    bind_ok_rw (hNc' 2 3 (by decide) rfl), bind_ok_rw (hNc' 3 4 (by decide) rfl),
    bind_ok_rw (hNc' 4 5 (by decide) rfl), bind_ok_rw (hNc' 5 6 (by decide) rfl),
    bind_ok_rw (hNc' 6 7 (by decide) rfl), bind_ok_rw (hNc' 7 8 (by decide) rfl),
    bind_ok_rw (hNc' 8 9 (by decide) rfl), bind_ok_rw (hNc' 9 10 (by decide) rfl),
    bind_ok_rw (hNc' 10 11 (by decide) rfl)] at hRun
  have peelNd {k : Nat} {f : Unit → SolanaM Unit}
      (h : (AccountView.requireNonDup (slot k) PErr.aliasedAccounts >>= f) s0 = .ok () sPost) :
      s0.mem (slot k) = ABI.nonDupMarker ∧ f () s0 = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hNd, hf⟩
    obtain ⟨hMk, hW⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hNd
    rw [hW] at hf
    exact ⟨hMk, hf⟩
  obtain ⟨hMk0, hRun⟩ := peelNd (k := 0) hRun
  obtain ⟨_, hRun⟩ := peelNd (k := 1) hRun
  obtain ⟨hMk2, hRun⟩ := peelNd (k := 2) hRun
  obtain ⟨hMk3, hRun⟩ := peelNd (k := 3) hRun
  obtain ⟨hMk4, hRun⟩ := peelNd (k := 4) hRun
  obtain ⟨hMk5, hRun⟩ := peelNd (k := 5) hRun
  obtain ⟨hMk7, hRun⟩ := peelNd (k := 7) hRun
  obtain ⟨hMk10, hRun⟩ := peelNd (k := 10) hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hSg0B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hWr0B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp hPk).2] at hRun
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hLen0B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hMag0B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨tMintDup, _, hL, hRun⟩
  cases hL
  have hTMintMark : s0.mem (slot 9) = ABI.nonDupMarker ∨ s0.mem (slot 9) = UInt8.ofNat 6 := by
    by_cases hC : (s0.readU8 (slot 9) != ABI.nonDupMarker) = true
    · rw [ite_eq_left hC] at hRun
      obtain ⟨hEq6, _⟩ := peelReq hRun
      exact Or.inr (beq_iff_eq.mp hEq6)
    · left
      cases hEq : (s0.readU8 (slot 9) == ABI.nonDupMarker)
      · exact absurd (by simp [bne, hEq]) hC
      · exact beq_iff_eq.mp hEq
  have hRun := peelIfCont (fun h => (peelReq h).2) hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨tProgDup, _, hL, hRun⟩
  cases hL
  have hTProgMark : s0.mem (slot 11) = ABI.nonDupMarker ∨ s0.mem (slot 11) = UInt8.ofNat 8 := by
    by_cases hC : (s0.readU8 (slot 11) != ABI.nonDupMarker) = true
    · rw [ite_eq_left hC] at hRun
      obtain ⟨hEq8, _⟩ := peelReq hRun
      exact Or.inr (beq_iff_eq.mp hEq8)
    · left
      cases hEq : (s0.readU8 (slot 11) == ABI.nonDupMarker)
      · exact absurd (by simp [bne, hEq]) hC
      · exact beq_iff_eq.mp hEq
  have hRun := peelIfCont (fun h => (peelReq h).2) hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hMk8B, hRun⟩ := peelReq hRun
  have hMk8 : s0.mem (slot 8) = ABI.nonDupMarker := beq_iff_eq.mp hMk8B
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hMk6B, hRun⟩ := peelReq hRun
  have hMk6 : s0.mem (slot 6) = ABI.nonDupMarker := beq_iff_eq.mp hMk6B
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hTok8, hRun⟩
  rw [(checkTokenOr2022ProgWithErr_ok_iff ..).mp hTok8 |>.1] at hRun
  have hRun := peelIfCont (fun h => by
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hTok11, hRest⟩
    unfold CPI.checkTokenOr2022Prog at hTok11
    rw [(checkTokenOr2022ProgWithErr_ok_iff ..).mp hTok11 |>.1] at hRest
    exact hRest) hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp hPk).2] at hRun
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨qDec, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp hPk).2] at hRun
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨tmLen, _, hL, hRun⟩
  cases hL
  obtain ⟨_, hRun⟩ := peelReq hRun
  have hRun := peelIfCont (fun h => by
    obtain ⟨_, h⟩ := peelReq h
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hL, h⟩
    cases hL
    obtain ⟨_, h⟩ := peelReq h
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hTlv, h⟩
    rw [checkToken2022MintTlv_pure hTlv] at h
    exact h) hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨tDec, _, hL, hRun⟩
  cases hL
  obtain ⟨hDexOwnEq, hDexLenB, hDexMagB, hMktOwnEq, hMktLenB, hMktMagB,
    hMktDexEq, hDexQmEq, hMktRecEq,
    hQVLen, hQVMint, hQVOwn, hTELen, hTEMint, hTEOwn, hQVAmtB, hTEAmtB, hNe7_10, hRunPda⟩ :=
    initReward_peel_part2 hRun
  exact ⟨h12, hIx28, hMk0, hMk2, hMk3, hMk4, hMk5, hMk6, hMk7, hMk8, hMk10, hTMintMark, hTProgMark,
    hSg0B, hWr0B, hLen0B, hMag0B, hDexOwnEq, hDexLenB, hDexMagB, hMktOwnEq, hMktLenB, hMktMagB,
    hMktDexEq, hDexQmEq, hMktRecEq,
    hQVLen, hQVMint, hQVOwn, hTELen, hTEMint, hTEOwn, hQVAmtB, hTEAmtB, hNe7_10, ⟨_, _, _, hRunPda⟩⟩

theorem initReward_peel_postPda {s0 sPost : SvmState} {nAccs : Nat}
    {slot : Nat → AccountView} {ixPtr pidPtr : Ptr} {qDec tDec : UInt8} {tMintLen : UInt64}
    (hSp : s0.stackSp = STACK_MEM_HI)
    (hS0Lo : ACC_MEM_LO.toNat ≤ (keyPtr (slot 0)).toNat) (hS0Hi : (keyPtr (slot 0)).toNat + 32 ≤ 2 ^ 64)
    (hS5Lo : ACC_MEM_LO.toNat ≤ (keyPtr (slot 5)).toNat) (hS5Hi : (keyPtr (slot 5)).toNat + 32 ≤ 2 ^ 64)
    (hPidLo : ACC_MEM_LO.toNat ≤ pidPtr.toNat) (hPidHi : pidPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun :
      (let mktId := s0.readU64 (dataPtr (slot 4) + MktOff.marketId)
      let bump := s0.readU8 (ixPtr + 1)
      let burnMode := s0.readU8 (ixPtr + 2)
      let epSlots := s0.readU64 (ixPtr + 4)
      let minBatch := s0.readU64 (ixPtr + 12)
      let initRate := s0.readU64 (ixPtr + 20)
      let tMint := if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6
      let tProg := if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8
      do
        verifyRewAuthPda (slot 0) (slot 5) bump pidPtr
        SolanaM.require (burnMode <= 1) RErr.badBurnMode
        SolanaM.require ((← loadU32 (dataPtr tMint) 46) == 0) RErr.mintMismatch
        let tfOff ← LeanSVM.Token2022.findExtensionOffset (dataPtr tMint) tMintLen
          LeanSVM.Token2022.ExtensionType.TransferFeeConfig
        SolanaM.require (burnMode == 0 || tfOff == 0) RErr.mintMismatch
        if burnMode == 0 then
          SolanaM.require (!(← isNativeMint tMint)) RErr.badBurnMode
          SolanaM.require ((← loadU32 (dataPtr (slot 10)) 109) == 0) RErr.badBurnMode
        SolanaM.require (epSlots >= MIN_EPOCH_SLOTS && epSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatch >= 1) PErr.invalidParams
        SolanaM.require (minBatch <= 4_611_686_018_427) PErr.invalidParams
        SolanaM.require (initRate >= MIN_RATE_E6 && initRate <= MAX_RATE_E6) PErr.invalidParams
        let cData := dataPtr (slot 0)
        CPI.zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8 cData RewOff.pdaBump bump
        storeU8 cData RewOff.burnMode burnMode
        storeU8 cData RewOff.quoteDecimals qDec
        storeU8 cData RewOff.targetDecimals tDec
        pubkeyCopy (cData + RewOff.percProg) (keyPtr (slot 2))
        pubkeyCopy (cData + RewOff.dex) (keyPtr (slot 3))
        pubkeyCopy (cData + RewOff.market) (keyPtr (slot 4))
        storeU64 cData RewOff.marketId mktId
        pubkeyCopy (cData + RewOff.quoteMint) (keyPtr (slot 6))
        pubkeyCopy (cData + RewOff.quoteVault) (keyPtr (slot 7))
        pubkeyCopy (cData + RewOff.targetMint) (keyPtr tMint)
        pubkeyCopy (cData + RewOff.targetEscrow) (keyPtr (slot 10))
        pubkeyCopy (cData + RewOff.targetTokProg) (keyPtr tProg)
        if burnMode == 1 then
          SolanaM.require (UInt64.ofNat nAccs >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← nextCursor (slot 11)
          AccountView.requireNonDup burnSinkTok PErr.aliasedAccounts
          checkInitializedTokAcc burnSinkTok tProg tMint (slot 5)
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 10)))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 7)))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epSlots
        storeU64 cData RewOff.minBatchQuote minBatch
        storeU64 cData RewOff.reserveRateE6 initRate) s0 = .ok () sPost) :
    ∃ sPda : SvmState,
      s0.readU8 (slot 5 + ABI.accIsSignerOffset) = 0 ∧
      readPubkey s0 (keyPtr (slot 5)) =
        expectedRewAuthPda (readPubkey s0 (keyPtr (slot 0))) (s0.readU8 (ixPtr + 1)) (readPubkey s0 pidPtr) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPda.mem x = s0.mem x) ∧
      s0.readU8 (ixPtr + 2) ≤ 1 ∧
      (s0.readU64 (ixPtr + 4) ≥ MIN_EPOCH_SLOTS ∧ s0.readU64 (ixPtr + 4) ≤ MAX_EPOCH_SLOTS) ∧
      (s0.readU64 (ixPtr + 12) ≥ 1 ∧ s0.readU64 (ixPtr + 12) ≤ 4_611_686_018_427) ∧
      (s0.readU64 (ixPtr + 20) ≥ MIN_RATE_E6 ∧ s0.readU64 (ixPtr + 20) ≤ MAX_RATE_E6) ∧
      (do
        let cData := dataPtr (slot 0)
        CPI.zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8 cData RewOff.pdaBump (s0.readU8 (ixPtr + 1))
        storeU8 cData RewOff.burnMode (s0.readU8 (ixPtr + 2))
        storeU8 cData RewOff.quoteDecimals qDec
        storeU8 cData RewOff.targetDecimals tDec
        pubkeyCopy (cData + RewOff.percProg) (keyPtr (slot 2))
        pubkeyCopy (cData + RewOff.dex) (keyPtr (slot 3))
        pubkeyCopy (cData + RewOff.market) (keyPtr (slot 4))
        storeU64 cData RewOff.marketId (s0.readU64 (dataPtr (slot 4) + MktOff.marketId))
        pubkeyCopy (cData + RewOff.quoteMint) (keyPtr (slot 6))
        pubkeyCopy (cData + RewOff.quoteVault) (keyPtr (slot 7))
        pubkeyCopy (cData + RewOff.targetMint)
          (keyPtr (if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6))
        pubkeyCopy (cData + RewOff.targetEscrow) (keyPtr (slot 10))
        pubkeyCopy (cData + RewOff.targetTokProg)
          (keyPtr (if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8))
        if s0.readU8 (ixPtr + 2) == 1 then
          SolanaM.require (UInt64.ofNat nAccs >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← nextCursor (slot 11)
          AccountView.requireNonDup burnSinkTok PErr.aliasedAccounts
          checkInitializedTokAcc burnSinkTok
            (if s0.readU8 (slot 11) == ABI.nonDupMarker then slot 11 else slot 8)
            (if s0.readU8 (slot 9) == ABI.nonDupMarker then slot 9 else slot 6) (slot 5)
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 10)))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr (slot 7)))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots (s0.readU64 (ixPtr + 4))
        storeU64 cData RewOff.minBatchQuote (s0.readU64 (ixPtr + 12))
        storeU64 cData RewOff.reserveRateE6 (s0.readU64 (ixPtr + 20))) sPda = .ok () sPost := by
  dsimp only at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sPda, hPda, hRun⟩
  obtain ⟨hAuthNotSg, hPdaEq, hPdaAbove⟩ :=
    verifyRewAuthPda_spec hSp hS0Lo hS0Hi hS5Lo hS5Hi hPidLo hPidHi hPda
  obtain ⟨hBurnLeB, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨tfOff, _, hTf, hRun⟩
  rw [(LeanSVM.Verify.Token2022Specs.findExtensionOffset_ok_iff.mp hTf).1] at hRun
  obtain ⟨_, hRun⟩ := peelReq hRun
  have hRun := peelIfCont (fun h => by
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hNat, h⟩
    rw [isNativeMint_pure hNat] at h
    obtain ⟨_, h⟩ := peelReq h
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hL, h⟩
    cases hL
    exact (peelReq h).2) hRun
  obtain ⟨hEpSlotsB, hRun⟩ := peelReq hRun
  obtain ⟨hMinB1B, hRun⟩ := peelReq hRun
  obtain ⟨hMinBHiB, hRun⟩ := peelReq hRun
  obtain ⟨hRateB, hRun⟩ := peelReq hRun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEpSlotsB hRateB
  exact ⟨sPda, hAuthNotSg, hPdaEq, hPdaAbove, of_decide_eq_true hBurnLeB, hEpSlotsB,
    ⟨of_decide_eq_true hMinB1B, of_decide_eq_true hMinBHiB⟩, hRateB, hRun⟩


end Percolator.Reward.Proofs
