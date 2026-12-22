import Percolator.Oracles.Proofs.OraclesCpiHelper

/-!
# Percolator.Oracles.Proofs.OraclesCpiFrame

Non-market `sysInvokeSignedC` memory frame (`sysInvokeSignedC_updateOracle_frame`),
universal `commitTx` crank other-account frame (`commitTx_crank_other_accts_unchanged`),
slot-0 readback (`commitTx_slot0_readback`), and `txAccSpecs` non-dup key distinctness.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit

private theorem cpiAccountWritable_mkt_false {origMem propMem : UInt64 → UInt8}
    {inv : CpiInvocation} {info : CpiAccountInfo} {x : UInt64} {mode : CpiWritebackMode}
    (hInfoNot : ¬ (info.infoPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < info.infoPtr.toNat + 24))
    (hInfoNW : info.infoPtr.toNat + 24 ≤ 2 ^ 64)
    (hLamNot : ¬ (info.lamportsPtr.toNat ≤ x.toNat ∧ x.toNat < info.lamportsPtr.toNat + 16))
    (hLamNW : info.lamportsPtr.toNat + 16 ≤ 2 ^ 64)
    (hOwnNot : ¬ (info.ownerPtr.toNat ≤ x.toNat ∧ x.toNat < info.ownerPtr.toNat + 32))
    (hOwnNW : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (hDataNot : ¬ (info.dataPtr.toNat ≤ x.toNat ∧
      x.toNat < info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hDataLenNW : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hDataNW : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64) :
    cpiAccountWritable origMem propMem inv info x mode = false := by
  unfold cpiAccountWritable cpiWriteWindowOf
  by_cases hAllow : (!cpiMetaAllowsWrite origMem inv info) = true
  · simp only [hAllow, ↓reduceIte]
  · have hAF : (!cpiMetaAllowsWrite origMem inv info) = false := Bool.eq_false_iff.mpr hAllow
    simp only [hAF, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains]
    have hSpanFalse : ∀ (a b len : UInt64),
        b.toNat + len.toNat ≤ 2 ^ 64 →
        ¬ (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + len.toNat) →
        decide (a - b < len) = false := by
      intro a b len hnw hnot
      apply Bool.eq_false_iff.mpr
      intro hltB
      have hlt : a - b < len := of_decide_eq_true hltB
      have hltN : (a - b).toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      by_cases hle : b.toNat ≤ a.toNat
      · rw [UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr hle)] at hltN
        exact hnot ⟨hle, by omega⟩
      · have hwrap : (a - b).toNat = a.toNat + (2 ^ 64 - b.toNat) := by
          rw [UInt64.toNat_sub]
          have : a.toNat < b.toNat := by omega
          have : b.toNat < 2 ^ 64 := b.toNat_lt
          have : a.toNat < 2 ^ 64 := a.toNat_lt
          omega
        omega
    have hInfo16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
      u64_add_toNat_noWrap (by
        have : (16 : UInt64).toNat = 16 := rfl
        omega)
    have hLam8 : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 :=
      u64_add_toNat_noWrap (by
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
    have h1 : decide (x - info.lamportsPtr < 8) = false :=
      hSpanFalse x info.lamportsPtr 8 (by
        have : (8 : UInt64).toNat = 8 := rfl
        omega) (fun h => hLamNot ⟨h.1, by
          have : (8 : UInt64).toNat = 8 := rfl
          omega⟩)
    have h2 : decide (x - info.ownerPtr < 32) = false :=
      hSpanFalse x info.ownerPtr 32 (by
        have : (32 : UInt64).toNat = 32 := rfl
        omega) (fun h => hOwnNot ⟨h.1, by
          have : (32 : UInt64).toNat = 32 := rfl
          omega⟩)
    have h3 : decide (x - (info.infoPtr + 16) < 8) = false :=
      hSpanFalse x (info.infoPtr + 16) 8 (by
        have : (8 : UInt64).toNat = 8 := rfl
        omega) (fun h => hInfoNot ⟨by omega, by
          have : (8 : UInt64).toNat = 8 := rfl
          omega⟩)
    have h4 : decide (x - (info.lamportsPtr + 8) < 8) = false :=
      hSpanFalse x (info.lamportsPtr + 8) 8 (by
        have : (8 : UInt64).toNat = 8 := rfl
        omega) (fun h => hLamNot ⟨by omega, by
          have : (8 : UInt64).toNat = 8 := rfl
          omega⟩)
    have hCappedLe : ∀ (newLen : UInt64),
        (cpiCappedDataLen info.dataLen newLen).toNat ≤
          info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
      intro newLen
      unfold cpiCappedDataLen
      have hSum : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat =
          info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat :=
        u64_add_toNat_noWrap (by omega)
      split
      · split
        · rename_i hLe1
          have hLeN := UInt64.le_iff_toNat_le.mp hLe1
          omega
        · rw [hSum]
          exact Nat.le_refl _
      · omega
    have hMaxLe : (if (mode == .committed || memEq32 origMem info.ownerPtr inv.progKeyPtr) = true then
        cpiWritebackDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16))
        else 0).toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
      split
      · unfold cpiWritebackDataLen
        have hCap := hCappedLe (memReadU64 propMem (info.infoPtr + 16))
        split
        · exact hCap
        · rename_i hNotLe
          have hGt : MAX_ACCOUNT_DATA_LEN.toNat <
              (cpiCappedDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16))).toNat := by
            have := mt UInt64.le_iff_toNat_le.mpr hNotLe
            omega
          omega
      · have : (0 : UInt64).toNat = 0 := rfl
        omega
    have h5 : decide (x - info.dataPtr <
        if (mode == .committed || memEq32 origMem info.ownerPtr inv.progKeyPtr) = true then
          cpiWritebackDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16))
        else 0) = false :=
      hSpanFalse x info.dataPtr _ (by omega) (fun h => hDataNot ⟨h.1, by omega⟩)
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    refine ⟨Or.inr h1, Or.inr ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩

private theorem cpiAccountWritable_pda_false {origMem propMem : UInt64 → UInt8}
    {inv : CpiInvocation} {info : CpiAccountInfo} {x : UInt64} {mode : CpiWritebackMode}
    {metasPtr mktKeyPtr pdaKeyPtr : UInt64}
    (hMLen : inv.metasLen = 2) (hMPtr : inv.metasPtr = metasPtr)
    (hM0K : memReadU64 origMem metasPtr = mktKeyPtr) (hM1W : origMem (metasPtr + 16 + 8) = 0)
    (hInfoK : info.keyPtr = pdaKeyPtr) (hNe : memEq32 origMem pdaKeyPtr mktKeyPtr = false) :
    cpiAccountWritable origMem propMem inv info x mode = false := by
  unfold cpiAccountWritable cpiWriteWindowOf
  have hMetaF : cpiMetaAllowsWrite origMem inv info = false := by
    unfold cpiMetaAllowsWrite
    split
    · rfl
    · rw [hMLen, hMPtr]
      have h2N : (2 : UInt64).toNat = 2 := rfl
      rw [h2N]
      simp only [decodeCpiMetas, List.any_cons, List.any_nil, Bool.or_false, hM0K, hM1W, hInfoK,
        hNe, bne_self_eq_false, Bool.and_false, Bool.false_and]
  simp only [hMetaF, Bool.not_false, ↓reduceIte]

theorem sysInvokeSignedC_updateOracle_frame
    {buf infos signersArr rc : UInt64} {mkt pda percProg : AccountView} {s s' : SvmState}
    (hBufHi : buf.toNat + 280 ≤ ACC_MEM_LO.toNat) (hInfos : infos = buf + 72)
    (hTr0 : s.cpiTrace = [])
    (hPKey : s.readU64 buf = keyPtr percProg)
    (hMptr : s.readU64 (buf + 8) = buf + 40) (hMlen : s.readU64 (buf + 16) = 2)
    (hDptr : s.readU64 (buf + 24) = buf + 184) (hDlen : s.readU64 (buf + 32) = 18)
    (hM0K : s.readU64 (buf + 40) = keyPtr mkt) (hM1W : s.mem (buf + 40 + 16 + 8) = 0)
    (hI0L : s.readU64 (buf + 72 + 8) = mkt + ABI.accLamportsOffset)
    (hI0DL : s.readU64 (buf + 72 + 16) = s.readU64 (mkt + ABI.accDataLenOffset))
    (hI0D : s.readU64 (buf + 72 + 24) = dataPtr mkt)
    (hI0O : s.readU64 (buf + 72 + 32) = ownerPtr mkt)
    (hI1K : s.readU64 (buf + 128) = keyPtr pda)
    (hMktAcc : ACC_MEM_LO.toNat ≤ mkt.toNat)
    (hMktNW : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hKeyNe : readPubkey s (keyPtr pda) ≠ readPubkey s (keyPtr mkt))
    (hCall : sysInvokeSignedC buf infos 2 signersArr 1 s = .ok rc s') (hRc0 : rc = 0) :
    ∃ inv,
      s'.cpiTrace = [inv] ∧ inv.progKeyPtr = keyPtr percProg ∧
      inv.metasPtr = buf + 40 ∧ inv.metasLen = 2 ∧
      inv.dataPtr = buf + 184 ∧ inv.dataLen = 18 ∧
      inv.seedsPtr = signersArr ∧ inv.seedsLen = 1 ∧
      (∀ x : UInt64,
        ¬ (buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 96) →
        ¬ (mkt.toNat + 40 ≤ x.toNat ∧
           x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
             MAX_PERMITTED_DATA_INCREASE.toNat) →
        s'.mem x = s.mem x) := by
  subst infos
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hTr := (sysInvokeSignedC_cpiTrace_spec buf (buf + 72) 2 signersArr 1 s s' rc hCall).1 hRc0
  have hPres := (sysInvokeSignedC_preserves_non_writable buf (buf + 72) 2 signersArr 1 s s' rc hCall).2
  let inv := decodeCpiInvocation s.mem buf (buf + 72) 2 signersArr 1
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlotOrigDataLens
  have hInvDef : inv = decodeCpiInvocation s.mem buf (buf + 72) 2 signersArr 1
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlotOrigDataLens := rfl
  have hRd64 : ∀ p, memReadU64 s.mem p = s.readU64 p := fun _ => rfl
  have hB72 : (buf + 72).toNat = buf.toNat + 72 :=
    u64_add_toNat_noWrap (by
      have : (72 : UInt64).toNat = 72 := rfl
      omega)
  have hB128 : buf + 72 + 56 = buf + 128 := by
    apply UInt64.toNat_inj.mp
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have h128 : (128 : UInt64).toNat = 128 := rfl
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, h72, h56, h128,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hMktLam : (mkt + ABI.accLamportsOffset).toNat = mkt.toNat + 72 :=
    u64_add_toNat_noWrap (by
      have : ABI.accLamportsOffset.toNat = 72 := rfl
      omega)
  have hPadN : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hMktOwn : (ownerPtr mkt).toNat = mkt.toNat + 40 := by
    unfold ownerPtr
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [← h40]
    exact u64_add_toNat_noWrap (a := mkt) (b := ABI.accOwnerOffset) (by omega)
  have hMktData : (dataPtr mkt).toNat = mkt.toNat + 88 := by
    unfold dataPtr
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    rw [← h88]
    exact u64_add_toNat_noWrap (a := mkt) (b := ABI.accDataOffset) (by omega)
  have hMemEqF : memEq32 s.mem (keyPtr pda) (keyPtr mkt) = false := by
    cases hEq : memEq32 s.mem (keyPtr pda) (keyPtr mkt)
    · rfl
    · exact False.elim (hKeyNe ((memEq32_iff_readPubkey s (keyPtr pda) (keyPtr mkt)).mp hEq))
  have hFrame : ∀ x : UInt64,
      ¬ (buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 96) →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧
         x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
           MAX_PERMITTED_DATA_INCREASE.toNat) →
      s'.mem x = s.mem x := by
    intro x hxBuf hxMkt
    apply hPres x
    unfold cpiAddrWritable cpiActiveInfos
    have hInfosEq : inv.infos = [
        { infoPtr := buf + 72
          keyPtr := memReadU64 s.mem (buf + 72)
          lamportsPtr := memReadU64 s.mem (buf + 72 + 8)
          dataLen := memReadU64 s.mem (buf + 72 + 16)
          dataPtr := memReadU64 s.mem (buf + 72 + 24)
          ownerPtr := memReadU64 s.mem (buf + 72 + 32)
          isSigner := s.mem (buf + 72 + 48) != 0
          isWritable := s.mem (buf + 72 + 49) != 0 },
        { infoPtr := buf + 128
          keyPtr := memReadU64 s.mem (buf + 128)
          lamportsPtr := memReadU64 s.mem (buf + 128 + 8)
          dataLen := memReadU64 s.mem (buf + 128 + 16)
          dataPtr := memReadU64 s.mem (buf + 128 + 24)
          ownerPtr := memReadU64 s.mem (buf + 128 + 32)
          isSigner := s.mem (buf + 128 + 48) != 0
          isWritable := s.mem (buf + 128 + 49) != 0 }] := by
      simp only [hInvDef, decodeCpiInvocation, decodeCpiInfos,
        show (2 : UInt64).toNat = 2 from rfl, hB128]
    rw [hInfosEq, List.any_eq_false]
    intro info hMem
    rw [List.mem_filterMap] at hMem
    obtain ⟨⟨info', idx⟩, hZip, hOpt⟩ := hMem
    dsimp only at hOpt
    split at hOpt
    · cases hOpt
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hZip
      rcases hZip with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have hW0 : cpiAccountWritable s.mem (s.cpiHandler s.mem inv).2 inv
            { infoPtr := buf + 72
              keyPtr := memReadU64 s.mem (buf + 72)
              lamportsPtr := memReadU64 s.mem (buf + 72 + 8)
              dataLen := memReadU64 s.mem (buf + 72 + 16)
              dataPtr := memReadU64 s.mem (buf + 72 + 24)
              ownerPtr := memReadU64 s.mem (buf + 72 + 32)
              isSigner := s.mem (buf + 72 + 48) != 0
              isWritable := s.mem (buf + 72 + 49) != 0 } x (cpiModeOf s inv) = false :=
          cpiAccountWritable_mkt_false
            (by
              dsimp only
              rw [hB72]
              omega)
            (by
              dsimp only
              rw [hB72]
              omega)
            (by
              dsimp only
              rw [hRd64, hI0L, hMktLam]
              omega)
            (by
              dsimp only
              rw [hRd64, hI0L, hMktLam]
              omega)
            (by
              dsimp only
              rw [hRd64, hI0O, hMktOwn]
              omega)
            (by
              dsimp only
              rw [hRd64, hI0O, hMktOwn]
              omega)
            (by
              dsimp only
              rw [hRd64, hI0D, hMktData, hRd64, hI0DL]
              omega)
            (by
              dsimp only
              rw [hRd64, hI0DL]
              omega)
            (by
              dsimp only
              rw [hRd64, hI0D, hMktData, hRd64, hI0DL]
              omega)
        exact Bool.eq_false_iff.mp hW0
      · have hW1 : cpiAccountWritable s.mem (s.cpiHandler s.mem inv).2 inv
            { infoPtr := buf + 128
              keyPtr := memReadU64 s.mem (buf + 128)
              lamportsPtr := memReadU64 s.mem (buf + 128 + 8)
              dataLen := memReadU64 s.mem (buf + 128 + 16)
              dataPtr := memReadU64 s.mem (buf + 128 + 24)
              ownerPtr := memReadU64 s.mem (buf + 128 + 32)
              isSigner := s.mem (buf + 128 + 48) != 0
              isWritable := s.mem (buf + 128 + 49) != 0 } x (cpiModeOf s inv) = false :=
          cpiAccountWritable_pda_false
            (metasPtr := buf + 40) (mktKeyPtr := keyPtr mkt) (pdaKeyPtr := keyPtr pda)
            (by simpa [hInvDef, decodeCpiInvocation, hRd64] using hMlen)
            (by simpa [hInvDef, decodeCpiInvocation, hRd64] using hMptr)
            (by simpa [hRd64] using hM0K)
            hM1W
            (by simpa [hRd64] using hI1K)
            hMemEqF
        exact Bool.eq_false_iff.mp hW1
    · cases hOpt
  refine ⟨inv, by simpa [hTr0] using hTr,
    by simpa [hInvDef, decodeCpiInvocation, hRd64] using hPKey,
    by simpa [hInvDef, decodeCpiInvocation, hRd64] using hMptr,
    by simpa [hInvDef, decodeCpiInvocation, hRd64] using hMlen,
    by simpa [hInvDef, decodeCpiInvocation, hRd64] using hDptr,
    by simpa [hInvDef, decodeCpiInvocation, hRd64] using hDlen,
    rfl, rfl, hFrame⟩

theorem commitTx_crank_other_accts_unchanged
    (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (post : SvmState)
    (hB : AgaveTxBounds c ms sg ix)
    (hLive : ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (hLen2 : 2 ≤ ms.length)
    (hnd0 : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hnd1 : ((txAccSpecs c ms sg)[1]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (let p0 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
         p0.toNat + 88 ≤ x.toNat ∧
         x.toNat < p0.toNat + 88 + (c.acctOrEmpty (ms[0]'(by omega)).key).data.size) →
      ¬ (let p1 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
         p1.toNat + 40 ≤ x.toNat ∧
         x.toNat < p1.toNat + 88 + (c.acctOrEmpty (ms[1]'(by omega)).key).data.size +
           MAX_PERMITTED_DATA_INCREASE.toNat) →
      post.mem x = (serializeTx c ms sg ix pid).mem x) :
    ∀ k, k ≠ (ms[0]'(by omega)).key → k ≠ (ms[1]'(by omega)).key →
      (commitTx c ms sg post).accts k = c.accts k := by
  intro k hNe0 hNe1
  have hSpLen := txAccSpecs_length c ms sg
  have hDisjK : ∀ (j : Nat) (hj : j < ms.length),
      (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(hSpLen ▸ hj)).isDup = false →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40)
        (48 + (c.acctOrEmpty k).data.size) x →
      post.mem x = (serializeTx c ms sg ix pid).mem x := by
    intro j hj hkj hndj x hx
    have hjNe0 : 0 ≠ j := fun h0 => hNe0 (by
      subst h0
      exact hkj.symm)
    have hjNe1 : 1 ≠ j := fun h1 => hNe1 (by
      subst h1
      exact hkj.symm)
    have hIj := serializeTx_slot_info c ms sg ix pid hB hj hndj
    have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 :=
      u64_add_toNat_noWrap (by
        have : (40 : UInt64).toNat = 40 := rfl
        omega)
    unfold inSpanNat at hx
    have hD0 := serializeTx_nonDup_disj_slots c ms sg ix pid hB (by omega) hj hjNe0 hnd0 hndj
    have hD1 := serializeTx_nonDup_disj_slots c ms sg ix pid hB (by omega) hj hjNe1 hnd1 hndj
    rw [hkj] at hD0 hD1
    have hPadEq : ABI.maxPermittedDataIncrease.toNat = MAX_PERMITTED_DATA_INCREASE.toNat := rfl
    apply hFrame x (by omega)
    · intro hIn0
      rcases hD0 with h1 | h2
      · omega
      · omega
    · intro hIn1
      rcases hD1 with h1 | h2
      · omega
      · omega
  cases hCk : c.accts k with
  | some ak =>
    have hOrK : c.acctOrEmpty k = ak := by simp [Chain.acctOrEmpty, hCk]
    exact commitTx_acct_unchanged_of_mem_agree c ms sg ix pid post k ak hB hCk
      (fun hW => hLive k hW ak hCk)
      (fun j hj hkj hndj x hx => hDisjK j hj hkj hndj x (by
        rw [hOrK]
        exact hx))
  | none =>
    by_cases hWk : metaIsWritable ms k = true
    · obtain ⟨j, hj, hkj, hndj, _⟩ := commitTx_writable_slot c ms sg post hWk
      have hLam0 : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) = 0 := by
        rw [commitTx_slot_lamports_of_mem_agree c ms sg ix pid post hB hj hndj (fun x hlo hhi =>
          hDisjK j hj hkj hndj x (by
            have hIj := serializeTx_slot_info c ms sg ix pid hB hj hndj
            have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40).toNat =
                (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 :=
              u64_add_toNat_noWrap (by
                have : (40 : UInt64).toNat = 40 := rfl
                omega)
            unfold inSpanNat
            omega))]
        simp [hkj, Chain.acctOrEmpty, hCk]
      exact commitTx_slot_reaped c ms sg post hWk hj hkj hndj hLam0
    · rw [commitTx_readOnly_eq c ms sg post (Bool.eq_false_iff.mpr hWk), hCk]

theorem commitTx_slot0_readback
    (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (post : SvmState)
    (hB : AgaveTxBounds c ms sg ix)
    (hLive : ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (hLen1 : 1 ≤ ms.length)
    (hnd0 : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hSzPos : 0 < (c.acctOrEmpty (ms[0]'(by omega)).key).data.size)
    (hHdrEq : ∀ x : UInt64,
      let p0 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
      p0.toNat + 40 ≤ x.toNat → x.toNat < p0.toNat + 88 →
      post.mem x = (serializeTx c ms sg ix pid).mem x)
    (hROUntouched : metaIsWritable ms (ms[0]'(by omega)).key = false →
      let p0 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
      ∀ off, off < (c.acctOrEmpty (ms[0]'(by omega)).key).data.size →
        post.mem (dataPtr p0 + UInt64.ofNat off) =
          byteArrayRead (c.acctOrEmpty (ms[0]'(by omega)).key).data off) :
    ∃ a',
      (commitTx c ms sg post).accts (ms[0]'(by omega)).key = some a' ∧
      a'.data.size = (c.acctOrEmpty (ms[0]'(by omega)).key).data.size ∧
      ∀ off, off < a'.data.size →
        byteArrayRead a'.data off =
          post.mem (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + UInt64.ofNat off) := by
  let k0 := (ms[0]'(by omega)).key
  obtain ⟨a0, hCk0⟩ := some_of_size_pos (n := (c.acctOrEmpty k0).data.size) hSzPos rfl
  have hOr0 : c.acctOrEmpty k0 = a0 := by simp [Chain.acctOrEmpty, hCk0]
  by_cases hW0 : metaIsWritable ms k0 = true
  · have hLamNe : a0.lamports ≠ 0 := hLive k0 hW0 a0 hCk0
    have hI0 := serializeTx_slot_info c ms sg ix pid hB (j := 0) (by omega) hnd0
    have hLamEq : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accLamportsOffset) =
        a0.lamports := by
      have hL := commitTx_slot_lamports_of_mem_agree c ms sg ix pid post hB (j := 0) (by omega) hnd0
        (fun x hlo hhi => hHdrEq x (by omega) (by omega))
      simpa [k0, hOr0] using hL
    have hHdrSpan : ∀ off len : Nat, 40 ≤ off → off + len ≤ 88 →
        ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + UInt64.ofNat off) len x →
          post.mem x = (serializeTx c ms sg ix pid).mem x := by
      intro off len ho1 ho2 x hx
      have hPOff : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + UInt64.ofNat off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0).toNat + off := by
        have hOffN : (UInt64.ofNat off).toNat = off := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), hOffN]
      unfold inSpanNat at hx
      exact hHdrEq x (by omega) (by omega)
    obtain ⟨a', hAcc', _, hSz', _, hRB8, _, _, _, _⟩ :=
      commitTx_writable_slot_read c ms sg ix pid post k0 a0 hB hCk0 0 (by omega) rfl hnd0 hW0
        (by
          rw [hLamEq]
          exact hLamNe)
        (hHdrSpan 40 32 (by decide) (by decide))
        (hHdrSpan 80 8 (by decide) (by decide))
    refine ⟨a', hAcc', by
      rw [hOr0]
      exact hSz', fun off hoff => ?_⟩
    exact hRB8 off (by omega)
  · have hWF : metaIsWritable ms k0 = false := Bool.eq_false_iff.mpr hW0
    refine ⟨a0, by
      rw [commitTx_readOnly_eq c ms sg post hWF, hCk0], by rw [hOr0], fun off hoff => ?_⟩
    rw [hROUntouched hWF off (by
      rw [hOr0]
      exact hoff), hOr0]

theorem txAccSpecs_nonDup_keys_ne_31 {c : Chain} {a0 a1 a2 a3 a4 : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey}
    (hnd3 : ((txAccSpecs c (a0 :: a1 :: a2 :: a3 :: a4 :: rest) sg)[3]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false) :
    a3.key ≠ a1.key := by
  intro hEq
  simp only [txAccSpecs, txAccSpecsAux, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at hnd3
  rw [hEq] at hnd3
  cases hF : findKeyIdx a1.key [a0.key, a1.key, a2.key] with
  | some j =>
    rw [hF] at hnd3
    cases hnd3
  | none =>
    simp only [findKeyIdx] at hF
    by_cases h01 : (a0.key == a1.key) = true
    · simp only [h01, ↓reduceIte] at hF
      cases hF
    · have h01f : (a0.key == a1.key) = false := Bool.eq_false_iff.mpr h01
      simp only [h01f, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.map_some] at hF
      cases hF

end Percolator.Oracles.Proofs
