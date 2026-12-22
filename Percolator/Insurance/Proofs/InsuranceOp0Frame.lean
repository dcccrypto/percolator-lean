/-
  Percolator.Insurance.Proofs.InsuranceOp0Frame — Slot-1 (`payer`) preservation for `Op 0 InitPool`.

  Proves `op0_payer_frame`: for any passing `Op 0 InitPool` (`runIns`, `pid ≠ Pubkey.zero`),
  1. If `payer` is a live `pid`-owned account, it keeps `owner = pid` and its exact `data` bytes.
  2. If `payer` is not `pid`-owned, it stays non-`pid`-owned.
-/
import Percolator.Insurance.Proofs.InsuranceOp0Cpi

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.InsuranceModule Percolator.Insurance.Audit

private theorem op0_alloc_pres {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (h7 : 7 ≤ ms.length)
    {sTop sAlloc : SvmState} {mktKeyPtr tagPtr : Ptr} {delay tag : UInt64} {bump : UInt8}
    (hDirTop : sTop.linkedCalleeProgs = [])
    (hCpiTop : sTop.cpiHandler = defaultCpiHandler)
    (hSpTopHi : sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpTopLo : STACK_MEM_HI.toNat - 200 ≤ sTop.stackSp.toNat)
    (hSysTop : memReadPubkey sTop.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero)
    (hAlloc : systemAllocateInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) InsPoolOff.size
      mktKeyPtr tagPtr delay bump tag sTop = .ok () sAlloc) :
    sAlloc.linkedCalleeProgs = [] ∧ sAlloc.cpiHandler = defaultCpiHandler ∧
    sAlloc.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat - 600 ≤ sAlloc.stackSp.toNat ∧
    memReadPubkey sAlloc.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero ∧
    (∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size →
      sAlloc.mem x = sTop.mem x) := by
  have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  unfold systemAllocateInsPoolSigned at hAlloc
  obtain ⟨buf, s1, hAl, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAl
  have hAl312 : ((312 : UInt64) + 7 &&& 18446744073709551608) = 312 := by decide
  rw [hAl312] at hAlloc
  obtain ⟨_, s2, h2, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s3, h3, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s4, h4, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s5, h5, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s6, h6, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s7, h7s, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s8, h8s, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨rc, sInv, hInv, hReq⟩ := (bind_ok_iff ..).mp hAlloc
  have hsA := ro_require _ _ _ _ _ hReq
  rw [hsA]
  have hRc0 : rc = 0 := by
    unfold SolanaM.require at hReq
    cases hEq : (rc == 0) with
    | false =>
      rw [hEq] at hReq
      cases hReq
    | true => exact beq_iff_eq.mp hEq
  subst hRc0
  have hSpGe : (312 : UInt64).toNat ≤ sTop.stackSp.toNat := by
    have : (312 : UInt64).toNat = 312 := rfl
    omega
  have hBufNat : (sTop.stackSp - 312).toNat = sTop.stackSp.toNat - 312 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSpGe)
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBufAdd (k : UInt64) (hk : k.toNat ≤ 312) :
      (sTop.stackSp - 312 + k).toNat = (sTop.stackSp - 312).toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hM1 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sTop
      { sTop with stackSp := sTop.stackSp - 312 } := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  have hM2 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat)
      { sTop with stackSp := sTop.stackSp - 312 } s2 := by
    have hA := hBufAdd 304 (by decide)
    have : (304 : UInt64).toNat = 304 := rfl
    exact moi_storeU64_span h2 (by
      rw [UInt64.add_zero]
      omega) fun x _ hx2 => by
      rw [UInt64.add_zero] at hx2
      omega
  have hM3 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s2 s3 := by
    have hA := hBufAdd 112 (by decide)
    have : (112 : UInt64).toNat = 112 := rfl
    exact moi_storeU32_span h3 (by
      rw [UInt64.add_zero]
      omega) fun x _ hx2 => by
      rw [UInt64.add_zero] at hx2
      omega
  have hM4 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s3 s4 := by
    have h116 : (112 : UInt64) + 4 = 116 := by decide
    have hA := hBufAdd 116 (by decide)
    have : (116 : UInt64).toNat = 116 := rfl
    exact moi_storeU64_span h4 (by
      rw [UInt64.add_assoc, h116]
      omega) fun x _ hx2 => by
      rw [UInt64.add_assoc, h116] at hx2
      omega
  have hM04 := moi_trans hM1 (moi_trans hM2 (moi_trans hM3 hM4))
  have hSuf := allocAssign_suffix_preserves S h7 (seedsOff := 128)
    (by
      have : (128 : UInt64).toNat = 128 := rfl
      omega)
    (by decide) hDirTop hCpiTop hSysTop hM04 h5 h6 h7s h8s hInv
  have hSp4 : s4.stackSp = sTop.stackSp - 312 := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h2
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h3
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h4
    rfl
  refine ⟨hSuf.1, hSuf.2.1,
    by
      rw [hSuf.2.2.1, hSp4, hBufNat]
      omega,
    by
      rw [hSuf.2.2.1, hSp4, hBufNat]
      omega,
    hSuf.2.2.2.1, hSuf.2.2.2.2⟩

private theorem op0_assign_pres {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (h7 : 7 ≤ ms.length)
    {sAlloc sAssign : SvmState} {pidPtr mktKeyPtr tagPtr : Ptr} {delay tag : UInt64} {bump : UInt8}
    (hDirAl : sAlloc.linkedCalleeProgs = [])
    (hCpiAl : sAlloc.cpiHandler = defaultCpiHandler)
    (hSpAlHi : sAlloc.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpAlLo : STACK_MEM_HI.toNat - 600 ≤ sAlloc.stackSp.toNat)
    (hSysAl : memReadPubkey sAlloc.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero)
    (hAssign : systemAssignInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) pidPtr
      mktKeyPtr tagPtr delay bump tag sAlloc = .ok () sAssign) :
    ∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size →
      sAssign.mem x = sAlloc.mem x := by
  have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  unfold systemAssignInsPoolSigned at hAssign
  obtain ⟨buf, s1, hAl, hAssign⟩ := (bind_ok_iff ..).mp hAssign
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAl
  have hAl336 : ((336 : UInt64) + 7 &&& 18446744073709551608) = 336 := by decide
  rw [hAl336] at hAssign
  obtain ⟨_, s2, h2, hAssign⟩ := (bind_ok_iff ..).mp hAssign
  obtain ⟨_, s3, h3, hAssign⟩ := (bind_ok_iff ..).mp hAssign
  obtain ⟨_, s4, h4, hAssign⟩ := (bind_ok_iff ..).mp hAssign
  obtain ⟨_, s5, h5, hAssign⟩ := (bind_ok_iff ..).mp hAssign
  obtain ⟨_, s6, h6, hAssign⟩ := (bind_ok_iff ..).mp hAssign
  obtain ⟨_, s7, h7s, hAssign⟩ := (bind_ok_iff ..).mp hAssign
  obtain ⟨_, s8, h8s, hAssign⟩ := (bind_ok_iff ..).mp hAssign
  obtain ⟨rc, sInv, hInv, hReq⟩ := (bind_ok_iff ..).mp hAssign
  have hsAs := ro_require _ _ _ _ _ hReq
  rw [hsAs]
  have hRc0 : rc = 0 := by
    unfold SolanaM.require at hReq
    cases hEq : (rc == 0) with
    | false =>
      rw [hEq] at hReq
      cases hReq
    | true => exact beq_iff_eq.mp hEq
  subst hRc0
  have hSpGe : (336 : UInt64).toNat ≤ sAlloc.stackSp.toNat := by
    have : (336 : UInt64).toNat = 336 := rfl
    omega
  have hBufNat : (sAlloc.stackSp - 336).toNat = sAlloc.stackSp.toNat - 336 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSpGe)
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBufAdd (k : UInt64) (hk : k.toNat ≤ 336) :
      (sAlloc.stackSp - 336 + k).toNat = (sAlloc.stackSp - 336).toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hM1 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sAlloc
      { sAlloc with stackSp := sAlloc.stackSp - 336 } := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  have hM2 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat)
      { sAlloc with stackSp := sAlloc.stackSp - 336 } s2 := by
    have hA := hBufAdd 328 (by decide)
    have : (328 : UInt64).toNat = 328 := rfl
    exact moi_storeU64_span h2 (by
      rw [UInt64.add_zero]
      omega) fun x _ hx2 => by
      rw [UInt64.add_zero] at hx2
      omega
  have hM3 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s2 s3 := by
    have hA := hBufAdd 112 (by decide)
    have : (112 : UInt64).toNat = 112 := rfl
    exact moi_storeU32_span h3 (by
      rw [UInt64.add_zero]
      omega) fun x _ hx2 => by
      rw [UInt64.add_zero] at hx2
      omega
  have hM4 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s3 s4 := by
    have h116 : (112 : UInt64) + 4 = 116 := by decide
    have hA := hBufAdd 116 (by decide)
    have : (116 : UInt64).toNat = 116 := rfl
    exact moi_pubkeyCopy h4 (by
      rw [UInt64.add_assoc, h116]
      omega) fun x _ hx2 => by
      rw [UInt64.add_assoc, h116] at hx2
      omega
  have hM04 := moi_trans hM1 (moi_trans hM2 (moi_trans hM3 hM4))
  have hSuf := allocAssign_suffix_preserves S h7 (seedsOff := 152)
    (by
      have : (152 : UInt64).toNat = 152 := rfl
      omega)
    (by decide) hDirAl hCpiAl hSysAl hM04 h5 h6 h7s h8s hInv
  exact hSuf.2.2.2.2

/-- For any passing `Op 0 InitPool` (`runIns`, `pid ≠ Pubkey.zero`, `ms = pool :: payer :: ...`):
    1. If `payer` is a live `pid`-owned account, it keeps `owner = pid` and its exact `data` bytes.
    2. If `payer` is not `pid`-owned, it stays non-`pid`-owned. -/
theorem op0_payer_frame {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : InsLive c ms) (hPidNz : pid ≠ Pubkey.zero)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 0)
    (hOk : insOk c pid ms sg ix = true) :
    ∃ pool payer rest, ms = pool :: payer :: rest ∧
      (∀ a, c.accts payer.key = some a → a.owner = pid → a.lamports ≠ 0 → a.data.size ≠ 0 →
        ∃ a', (runIns c pid ms sg ix).accts payer.key = some a' ∧
          a'.owner = pid ∧ a'.data = a.data) ∧
      (∀ a a', c.accts payer.key = some a → (runIns c pid ms sg ix).accts payer.key = some a' →
        a'.owner = a.owner ∧ a'.data = a.data) ∧
      ((∀ a, c.accts payer.key = some a → a.owner ≠ pid) →
        ∀ a', (runIns c pid ms sg ix).accts payer.key = some a' → a'.owner ≠ pid) := by
  obtain ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, rest, p', hMsEq, _, _, _, hSysKey,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    initPoolCreatesBoundPool_proved c pid ms sg ix S hLive hIx hOp hOk
  have h7 : 7 ≤ ms.length := by
    rw [hMsEq]
    simp
  have hK0 : (ms[0]'(by omega)).key = pool.key := by simp [hMsEq]
  have hK1 : (ms[1]'(by omega)).key = payer.key := by simp [hMsEq]
  have hK6 : (ms[6]'(by omega)).key = sysProg.key := by simp [hMsEq]
  let s0 := serializeTx c ms sg ix pid
  have hStepEx : ∃ sPost, InsuranceModule.dispatch ACC_MEM_LO s0 = .ok () sPost := by
    unfold insOk Contract.succeeded at hOk
    cases hD : InsuranceModule.dispatch ACC_MEM_LO s0 with
    | err _ _ =>
      rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
        InsuranceModule.dispatch ACC_MEM_LO s0 from rfl, hD] at hOk
      cases hOk
    | ok u sPost =>
      cases u
      exact ⟨sPost, rfl⟩
  obtain ⟨sPost, hDisp⟩ := hStepEx
  have hRunEq : runIns c pid ms sg ix = commitTx c ms sg sPost := by
    unfold runIns executeChainTxn
    dsimp only
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .ok () sPost from hDisp]
  have hv := S.bounds.valid_input pid
  have hOp0 : InsuranceModule.dispatch ACC_MEM_LO s0 = handleInitPool ACC_MEM_LO s0 := by
    have hIxLt64 : ix.size < 2 ^ 64 := by
      have := S.bounds.2.2
      omega
    have hGe1 : decide (UInt64.ofNat ix.size ≥ 1) = true := by
      apply decide_eq_true
      rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt64]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega
    unfold InsuranceModule.dispatch
    rw [CheckedDispatch.bind_ok hv.parseIxOnly_valid]
    dsimp only
    have hReq : SolanaM.require (UInt64.ofNat ix.size >= 1) Err.invalidInstructionData s0 =
        .ok () s0 := by
      unfold SolanaM.require
      rw [hGe1]
      rfl
    rw [CheckedDispatch.bind_ok hReq]
    have hByte : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 0 := by
      have hB := S.ixByte 0 hIx
      have h0 : (serializeTx c ms sg ix pid).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
        simpa only [TxBuilderAuto.ixSlice, TxSlotBundle.specs, TxSlotBundle.sPre,
          UInt64.toNat_zero] using hB
      exact h0.trans hOp
    have hLd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0 s0 = .ok 0 s0 := by
      show SvmStep.ok (s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0)) s0 =
        .ok 0 s0
      rw [hByte]
    rw [CheckedDispatch.bind_ok hLd]
    rfl
  rw [hOp0] at hDisp
  unfold handleInitPool at hDisp
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, ixSl, pidPtr⟩, hP7, hBody⟩ :=
    ro_peel (ro_parseStrict7 _ _) hDisp
  have hSlots7 : a0 = S.slots.slotPtr 0 ∧ a1 = S.slots.slotPtr 1 ∧ a6 = S.slots.slotPtr 6 := by
    unfold Input.parseStrict7 Input.parse7 Input.numAccounts at hP7
    obtain ⟨_, sP7, hP7a, hP7b⟩ := (bind_ok_iff ..).mp hP7
    have hsP7a := ro_bind (ro_rawLoadU64 _) (fun _ => ro_bind (ro_require _ _) fun _ =>
      ro_bind (ro_nextCursor _) fun _ => ro_bind (ro_nextCursor _) fun _ =>
      ro_bind (ro_nextCursor _) fun _ => ro_bind (ro_nextCursor _) fun _ =>
      ro_bind (ro_nextCursor _) fun _ => ro_bind (ro_nextCursor _) fun _ =>
      ro_bind (ro_nextCursor _) fun _ => ro_bind (ro_skipAccounts _ _) fun _ =>
      ro_bind (ro_rawLoadU64 _) fun _ => ro_pure _) _ _ _ hP7a
    rw [hsP7a] at hP7a hP7b
    have hNum : rawLoadU64 ACC_MEM_LO s0 = .ok (UInt64.ofNat (txAccSpecs c ms sg).length) s0 := by
      show SvmStep.ok (s0.readU64 ACC_MEM_LO) s0 = _
      rw [hv.numAccsEq]
    rw [CheckedDispatch.bind_ok hNum] at hP7a
    dsimp only at hP7a
    obtain ⟨_, _, hP7a⟩ := ro_peel (ro_require _ _) hP7a
    have hNext (j : Nat) (hj : j + 1 < ms.length) :
        AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) s0 =
          .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j + 1)) s0 :=
      hv.nextCursor_at (by
        rw [txAccSpecs_length]
        omega)
    have hFirst : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 := by
      unfold Input.firstAccount accPtr accOffsetNat
      cases txAccSpecs c ms sg with
      | nil => exact (UInt64.add_zero _).symm
      | cons _ _ => exact (UInt64.add_zero _).symm
    rw [hFirst] at hP7a
    rw [CheckedDispatch.bind_ok (hNext 0 (by omega)),
      CheckedDispatch.bind_ok (hNext 1 (by omega)),
      CheckedDispatch.bind_ok (hNext 2 (by omega)),
      CheckedDispatch.bind_ok (hNext 3 (by omega)),
      CheckedDispatch.bind_ok (hNext 4 (by omega)),
      CheckedDispatch.bind_ok (hNext 5 (by omega))] at hP7a
    obtain ⟨_, _, hP7a⟩ := ro_peel (ro_nextCursor _) hP7a
    obtain ⟨_, _, hP7a⟩ := ro_peel (ro_skipAccounts _ _) hP7a
    obtain ⟨_, _, hP7a⟩ := ro_peel (ro_rawLoadU64 _) hP7a
    obtain ⟨hTupA, _⟩ := SvmStep.ok.inj hP7a
    subst hTupA
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨hTup, _⟩ := SvmStep.ok.inj hP7b
    exact ⟨(congrArg Prod.fst hTup).symm, (congrArg (fun x => x.2.1) hTup).symm,
      (congrArg (fun x => x.2.2.2.2.2.2.1) hTup).symm⟩
  obtain ⟨rfl, rfl, rfl⟩ := hSlots7
  -- Peel all read-only validation binds before `if curLam < rentLamports`
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_isSigner _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_isWritable _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_isWritable _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_checkSystemProg _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_isSigner _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_loadU8 _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_loadU64 _ _) hBody
  obtain ⟨rentLamports, _, hBody⟩ := ro_peel (ro_loadU64 _ _) hBody
  have hPeelIf64 : ∀ {P : Prop} [Decidable P] {p off : UInt64} {k : UInt64 → SolanaM Unit},
      (if P then (loadU64 p off >>= k) else k 0) s0 = .ok () sPost →
      ∃ v : UInt64, k v s0 = .ok () sPost := by
    intro P _ p off k h
    split at h
    · obtain ⟨v, _, h'⟩ := ro_peel (ro_loadU64 _ _) h
      exact ⟨v, h'⟩
    · exact ⟨0, h⟩
  have hPeelIf8 : ∀ {P : Prop} [Decidable P] {p off : UInt64} {k : UInt8 → SolanaM Unit},
      (if P then (loadU8 p off >>= k) else k 0) s0 = .ok () sPost →
      ∃ v : UInt8, k v s0 = .ok () sPost := by
    intro P _ p off k h
    split at h
    · obtain ⟨v, _, h'⟩ := ro_peel (ro_loadU8 _ _) h
      exact ⟨v, h'⟩
    · exact ⟨0, h⟩
  obtain ⟨_, hBody⟩ := hPeelIf64 hBody
  obtain ⟨_, hBody⟩ := hPeelIf8 hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_pubkeyEq _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_dataLen _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_pubkeyEq _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_dataLen _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_loadU32 _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_loadU64 _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_pubkeyEq _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_pubkeyEq _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_pubkeyEq _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_dataLen _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_loadU32 _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_pubkeyEq _ _) hBody
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_require _ _) hBody
  obtain ⟨curLam, _, hBody⟩ := ro_peel (ro_lamports _) hBody
  -- Peel: (1) optional `systemTransfer`, (2) `systemAllocateInsPoolSigned`,
  -- (3) `systemAssignInsPoolSigned`, (4) slot-0 data tail + `log64`
  dsimp only at hBody
  have hPeelTop : ∀ {p : Prop} [Decidable p] {t k : SolanaM Unit},
      (if p then (t >>= fun _ => k) else k) s0 = .ok () sPost →
      ∃ sTop, (if p then t s0 = .ok () sTop else sTop = s0) ∧ k sTop = .ok () sPost := by
    intro p _ t k h
    by_cases hp : p
    · rw [ite_eq_left hp] at h
      obtain ⟨_, sTop, ht, hk⟩ := (bind_ok_iff ..).mp h
      refine ⟨sTop, ?_, hk⟩
      rw [ite_eq_left hp]
      exact ht
    · rw [ite_eq_right hp] at h
      refine ⟨s0, ?_, h⟩
      rw [ite_eq_right hp]
  obtain ⟨sTop, hTop, hAfterTop⟩ := hPeelTop hBody
  obtain ⟨_, sAlloc, hAlloc, hAfterAlloc⟩ := (bind_ok_iff ..).mp hAfterTop
  obtain ⟨_, sAssign, hAssign, hTail⟩ := (bind_ok_iff ..).mp hAfterAlloc
  have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  have hInf6 := (S.slots.slot_info (S.nonDup ⟨6, by omega⟩)).2.1
  have hLo0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).1
  have hLo1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).1
  have hLo6 := (S.slots.slot_info (S.nonDup ⟨6, by omega⟩)).1
  dsimp only at hInf0 hInf1 hInf6 hLo0 hLo1 hLo6
  have hDisj01 := TxCommitFrame.slotDisjoint
    (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 by decide))
    (S.nonDup ⟨0, by omega⟩) (S.nonDup ⟨1, by omega⟩)
  -- Step 1 (`hTop`): either `sTop = s0`, OR `systemTransfer` (payer.dataLen = 0, only lamports changed)
  have hTopFacts :
      sTop.linkedCalleeProgs = [] ∧ sTop.cpiHandler = defaultCpiHandler ∧
      sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat - 200 ≤ sTop.stackSp.toNat ∧
      memReadPubkey sTop.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero ∧
      (∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
        x.toNat < (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size →
        ¬ inSpan (S.slots.slotPtr 1 + ABI.accLamportsOffset) 8 x → sTop.mem x = s0.mem x) ∧
      (s0.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) ≠ 0 → sTop.mem = s0.mem) := by
    have hSys0 : memReadPubkey s0.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero := by
      have hF := (S.facts 6 (by omega)).key
      have hK6' : S.slots.key ⟨6, by omega⟩ = sysProg.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        exact hK6
      rw [hK6', hSysKey] at hF
      exact hF
    by_cases hLt : curLam < rentLamports
    · rw [ite_eq_left hLt] at hTop
      have hPoolPayerNe : pool.key ≠ payer.key := by
        have hNd := S.keys
        rw [hMsEq] at hNd
        simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hNd
        exact fun hEq => hNd.1 (Or.inl hEq)
      have hDisjLam : spansDisjoint (S.slots.slotPtr 1 + ABI.accLamportsOffset) 8
          (S.slots.slotPtr 0 + ABI.accLamportsOffset) 8 := by
        unfold spansDisjoint
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hP0L : (S.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 0).toNat + 72 :=
          u64_add_toNat_noWrap (by omega)
        have hP1L : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
          u64_add_toNat_noWrap (by omega)
        rcases hDisj01 with hL | hR
        · dsimp only at hL
          right
          omega
        · dsimp only at hR
          left
          omega
      have hDist : accKey s0 (S.slots.slotPtr 1) ≠ accKey s0 (S.slots.slotPtr 0) := by
        have hk1 : accKey s0 (S.slots.slotPtr 1) = payer.key := by
          have hF := (S.facts 1 (by omega)).key
          unfold TxSlotBundle.key TxSlotBundle.accMeta at hF
          rw [hK1] at hF
          exact hF
        have hk0 : accKey s0 (S.slots.slotPtr 0) = pool.key := by
          have hF := (S.facts 0 (by omega)).key
          unfold TxSlotBundle.key TxSlotBundle.accMeta at hF
          rw [hK0] at hF
          exact hF
        rw [hk1, hk0]
        exact Ne.symm hPoolPayerNe
      have hSysId : accKey s0 (S.slots.slotPtr 6) = systemProgId := by
        have hk6 : accKey s0 (S.slots.slotPtr 6) = sysProg.key := by
          have hF := (S.facts 6 (by omega)).key
          unfold TxSlotBundle.key TxSlotBundle.accMeta at hF
          rw [hK6] at hF
          exact hF
        rw [hk6]
        exact hSysKey
      have hSub200 : (STACK_MEM_HI - 200).toNat = 0x300000000 - 200 := stackSub_toNat 200 (by decide)
      obtain ⟨hSpT, hHandT, _, _, _, _, _, _, _, _, _, hMemT, hData0⟩ :=
        systemTransfer_ok (defaultCpiHandler_satisfies_cpiPolicyAgave pid) rfl
          (by
            show (200 : UInt64).toNat ≤ STACK_MEM_HI.toNat
            have : (200 : UInt64).toNat = 200 := rfl
            omega)
          (Nat.le_refl _)
          hLo6 (by omega) hSysId hLo1 (by omega) hLo0 (by omega)
          hDisjLam hDist hTop
      have hDirectT : sTop.linkedCalleeProgs = [] := by
        unfold systemTransfer at hTop
        obtain ⟨_, s1, h1, hTop⟩ := (bind_ok_iff ..).mp hTop
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h1
        have hAl200 : ((200 : UInt64) + 7 &&& 18446744073709551608) = 200 := by decide
        rw [hAl200] at hTop
        obtain ⟨_, s2, h2, hTop⟩ := (bind_ok_iff ..).mp hTop
        obtain ⟨_, s3, h3, hTop⟩ := (bind_ok_iff ..).mp hTop
        obtain ⟨_, s4, h4, hTop⟩ := (bind_ok_iff ..).mp hTop
        obtain ⟨_, s5, h5, hTop⟩ := (bind_ok_iff ..).mp hTop
        obtain ⟨_, s6, h6, hTop⟩ := (bind_ok_iff ..).mp hTop
        obtain ⟨_, s7, h7s, hTop⟩ := (bind_ok_iff ..).mp hTop
        obtain ⟨_, s8, h8s, hTop⟩ := (bind_ok_iff ..).mp hTop
        obtain ⟨rc, s9, hInv, hReq⟩ := (bind_ok_iff ..).mp hTop
        have hsT := ro_require _ _ _ _ _ hReq
        rw [hsT]
        have hRc0 : rc = 0 := by
          unfold SolanaM.require at hReq
          cases hEq : (rc == 0) with
          | false =>
            rw [hEq] at hReq
            cases hReq
          | true => exact beq_iff_eq.mp hEq
        subst hRc0
        have hSpEq : s0.stackSp = STACK_MEM_HI := rfl
        have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
        have hBufAdd (k : UInt64) (hk : k.toNat ≤ 200) :
            (s0.stackSp - 200 + k).toNat = (STACK_MEM_HI - 200).toNat + k.toNat := by
          rw [hSpEq]
          exact u64_add_toNat_noWrap (by omega)
        have hL2 := (SvmStep.ok.inj h2).2
        have hL3 := (SvmStep.ok.inj h3).2
        have hA40 := hBufAdd 40 (by decide)
        have hA72 := hBufAdd 72 (by decide)
        have : (40 : UInt64).toNat = 40 := rfl
        have : (16 : UInt64).toNat = 16 := rfl
        have : (56 : UInt64).toNat = 56 := rfl
        have : (72 : UInt64).toNat = 72 := rfl
        have hA40_16 : (s0.stackSp - 200 + 40 + 16).toNat = (STACK_MEM_HI - 200).toNat + 56 := by
          rw [u64_add_toNat_noWrap (by omega), hA40]
          omega
        have hA72_56 : (s0.stackSp - 200 + 72 + 56).toNat = (STACK_MEM_HI - 200).toNat + 128 := by
          rw [u64_add_toNat_noWrap (by omega), hA72]
          omega
        have hL4 := (moi_writeMeta h4 (by omega)).direct
        have hL5 := (moi_writeMeta h5 (by omega)).direct
        have hL6 := (moi_writeAccountInfo h6 (by omega)).direct
        have hL7 := (moi_writeAccountInfo h7s (by omega)).direct
        have hL8 := (moi_writeInstruction h8s (by
          rw [hSpEq]
          omega)).1.direct
        have hD8 : s8.linkedCalleeProgs = [] := by
          rw [hL8, hL7, hL6, hL5, hL4, ← hL3, ← hL2]
          rfl
        exact (sysInvoke_mem_eq_of_prop_eq hD8 hInv (fun _ => False)
          (fun _ _ _ _ _ _ _ _ _ _ h => False.elim h)).1
      have hSysTop : memReadPubkey sTop.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero := by
        rw [← hSys0]
        have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
        have hKNW6 : (AccountView.keyPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 8 :=
          u64_add_toNat_noWrap (by omega)
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hP0L : (S.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 0).toNat + 72 :=
          u64_add_toNat_noWrap (by omega)
        have hP1L : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
          u64_add_toNat_noWrap (by omega)
        have hDisj60 := TxCommitFrame.slotDisjoint
          (Fin.ne_of_val_ne (show (6 : Nat) ≠ 0 by decide))
          (S.nonDup ⟨6, by omega⟩) (S.nonDup ⟨0, by omega⟩)
        have hDisj61 := TxCommitFrame.slotDisjoint
          (Fin.ne_of_val_ne (show (6 : Nat) ≠ 1 by decide))
          (S.nonDup ⟨6, by omega⟩) (S.nonDup ⟨1, by omega⟩)
        exact memReadPubkey_eq_of_mem_bytes (s1 := sTop) (s2 := s0)
          (p := AccountView.keyPtr (S.slots.slotPtr 6)) fun k hk => by
            have hKNat : (UInt64.ofNat k).toNat = k := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            have hAdd := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr 6))
              (b := UInt64.ofNat k) (by omega)
            refine hMemT _ ?_
            rintro (hStk | h1 | h0)
            · omega
            · unfold inSpan at h1
              rcases hDisj61 with hL | hR
              · dsimp only at hL
                omega
              · dsimp only at hR
                omega
            · unfold inSpan at h0
              rcases hDisj60 with hL | hR
              · dsimp only at hL
                omega
              · dsimp only at hR
                omega
      refine ⟨hDirectT, hHandT,
        by
          rw [hSpT, show s0.stackSp = STACK_MEM_HI from rfl, hSub200, hHiNat]
          omega,
        by
          rw [hSpT, show s0.stackSp = STACK_MEM_HI from rfl, hSub200, hHiNat]
          omega,
        hSysTop, ?_, ?_⟩
      · intro x hx1 hx2 hNotLam1
        refine hMemT x ?_
        rintro (hStk | hL1 | hL0)
        · omega
        · exact hNotLam1 hL1
        · unfold inSpan at hL0
          have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hP0L : (S.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 0).toNat + 72 :=
            u64_add_toNat_noWrap (by omega)
          rcases hDisj01 with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
      · intro hLenNz
        exact absurd hData0 hLenNz
    · rw [ite_eq_right hLt] at hTop
      rw [hTop]
      exact ⟨rfl, rfl, Nat.le_refl _, by
        show STACK_MEM_HI.toNat - 200 ≤ STACK_MEM_HI.toNat
        omega, hSys0, fun _ _ _ _ => rfl, fun _ => rfl⟩
  obtain ⟨hDirTop, hCpiTop, hSpTopHi, hSpTopLo, hSysTop, hTopMem1, hTopPid⟩ := hTopFacts
  -- Step 2 (`hAlloc`) & Step 3 (`hAssign`): touch only stack + slot 0
  obtain ⟨hDirAl, hCpiAl, hSpAlHi, hSpAlLo, hSysAl, hAllocMem1⟩ :=
    op0_alloc_pres S h7 hDirTop hCpiTop hSpTopHi hSpTopLo hSysTop hAlloc
  have hAssignMem1 := op0_assign_pres S h7 hDirAl hCpiAl hSpAlHi hSpAlLo hSysAl hAssign
  -- Step 4 (`hTail`): writes ONLY slot 0 data `[dataPtr 0, dataPtr 0 + 168)` + `log64`
  have hTailMem1 : ∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size →
      sPost.mem x = sAssign.mem x := by
    obtain ⟨_, t0, ht0, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t1, ht1, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t2, ht2, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t3, ht3, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t4, ht4, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t5, ht5, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t6, ht6, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t7, ht7, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t8, ht8, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t9, ht9, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t10, ht10, hTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, t11, ht11, hLog⟩ := (bind_ok_iff ..).mp hTail
    unfold log64 sysLog64 at hLog
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hLog
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hD0NW : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_toNat_noWrap (by omega)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    let P0 := fun x : Ptr => (S.slots.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 0).toNat + 168
    have h21 : (InsPoolOff.size >>> 3).toNat = 21 := by decide
    have hZero : (0 : UInt64).toNat = 0 := rfl
    change zeroWords (S.slots.dataPtr 0) 0 (InsPoolOff.size >>> 3) sAssign = .ok () t0 at ht0
    have hMT0 : MemOnlyIn P0 sAssign t0 :=
      moi_zeroWords 21 0 (InsPoolOff.size >>> 3) h21 ht0 (by omega) fun x hx1 hx2 => ⟨by omega, by omega⟩
    have hMT1 : MemOnlyIn P0 t0 t1 := moi_storeU32_span ht1 (by
      change (S.slots.dataPtr 0 + 0).toNat + 4 ≤ 2 ^ 64
      rw [UInt64.add_zero]
      omega) fun x hx1 hx2 => by
        change (S.slots.dataPtr 0 + 0).toNat ≤ x.toNat at hx1
        change x.toNat < (S.slots.dataPtr 0 + 0).toNat + 4 at hx2
        rw [UInt64.add_zero] at hx1 hx2
        exact ⟨by omega, by omega⟩
    have hU8 (o : UInt64) (ho : o.toNat < 168) {u v : SvmState} {w : UInt8}
        (h : storeU8 (S.slots.dataPtr 0) o w u = .ok () v) : MemOnlyIn P0 u v := by
      have hA : (S.slots.dataPtr 0 + o).toNat = (S.slots.dataPtr 0).toNat + o.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact moi_storeU8 h ⟨by omega, by omega⟩
    have hU64 (o : UInt64) (ho : o.toNat + 8 ≤ 168) {u v : SvmState} {w : UInt64}
        (h : storeU64 (S.slots.dataPtr 0) o w u = .ok () v) : MemOnlyIn P0 u v := by
      have hA : (S.slots.dataPtr 0 + o).toNat = (S.slots.dataPtr 0).toNat + o.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact moi_storeU64_span h (by omega) fun x hx1 hx2 => ⟨by omega, by omega⟩
    have hPk (o : UInt64) (ho : o.toNat + 32 ≤ 168) {u v : SvmState} {src : Ptr}
        (h : pubkeyCopy (S.slots.dataPtr 0 + o) src u = .ok () v) : MemOnlyIn P0 u v := by
      have hA : (S.slots.dataPtr 0 + o).toNat = (S.slots.dataPtr 0).toNat + o.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact moi_pubkeyCopy h (by omega) fun x hx1 hx2 => ⟨by omega, by omega⟩
    have hMTail : MemOnlyIn P0 sAssign t11 :=
      moi_trans hMT0 (moi_trans hMT1 (moi_trans (hU8 InsPoolOff.bump (by decide) ht2)
        (moi_trans (hU8 InsPoolOff.poolKind (by decide) ht3)
          (moi_trans (hU64 InsPoolOff.cooldownSlots (by decide) ht4)
            (moi_trans (hU64 InsPoolOff.totalShares (by decide) ht5)
              (moi_trans (hU64 InsPoolOff.withdrawDelaySlots (by decide) ht6)
                (moi_trans (hU64 InsPoolOff.marketId (by decide) ht7)
                  (moi_trans (hPk InsPoolOff.percolatorProg (by decide) ht8)
                    (moi_trans (hPk InsPoolOff.dex (by decide) ht9)
                      (moi_trans (hPk InsPoolOff.market (by decide) ht10)
                        (hPk InsPoolOff.quoteMint (by decide) ht11)))))))))))
    intro x hx1 hx2
    refine hMTail.memOut x ?_
    rintro ⟨hp1, hp2⟩
    rcases hDisj01 with hL | hR
    · dsimp only at hL
      omega
    · dsimp only at hR
      omega
  -- Combine Steps 1-4 and lift through `commitTx`
  have hNonLamEq : ∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size →
      ¬ inSpan (S.slots.slotPtr 1 + ABI.accLamportsOffset) 8 x →
      sPost.mem x = S.slots.sPre.mem x := fun x hx1 hx2 hNL =>
    (hTailMem1 x hx1 hx2).trans ((hAssignMem1 x hx1 hx2).trans
      ((hAllocMem1 x hx1 hx2).trans (hTopMem1 x hx1 hx2 hNL)))
  refine ⟨pool, payer, mkt :: dex :: quoteMint :: percProg :: sysProg :: rest, hMsEq, ?_, ?_, ?_⟩
  · intro a hLk hOwn hLam hSzNz
    have hA : S.slots.acct ⟨1, by omega⟩ = a := by
      unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta Chain.acctOrEmpty
      rw [hK1, hLk]
    have hLenNz : s0.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) ≠ 0 := by
      have hF := (S.facts 1 (by omega)).dataLen
      rw [hA] at hF
      intro h0
      have hEq0 : UInt64.ofNat a.data.size = 0 := hF.symm.trans h0
      have hToNat := congrArg UInt64.toNat hEq0
      have hLt64 : a.data.size < 2 ^ 64 := by
        rw [← hA]
        omega
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64] at hToNat
      exact hSzNz hToNat
    have hTopEq := hTopPid hLenNz
    have hAllEq : ∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
        x.toNat < (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size →
        sPost.mem x = S.slots.sPre.mem x := fun x hx1 hx2 =>
      (hTailMem1 x hx1 hx2).trans ((hAssignMem1 x hx1 hx2).trans
        ((hAllocMem1 x hx1 hx2).trans (congrFun hTopEq x)))
    have hA : S.slots.acct ⟨1, by omega⟩ = a := by
      unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta Chain.acctOrEmpty
      rw [hK1, hLk]
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hOwnNW : (S.slots.slotPtr 1 + ABI.accOwnerOffset).toNat = (S.slots.slotPtr 1).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have hLamNW : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
      u64_add_toNat_noWrap (by omega)
    have hLenNW : (S.slots.slotPtr 1 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 1).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have hDatNW : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 :=
      u64_add_toNat_noWrap (by omega)
    have hSzLt : a.data.size < 2 ^ 64 := by
      rw [← hA]
      omega
    have hSzNat : (UInt64.ofNat a.data.size).toNat = a.data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
    have h1 : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 1 + ABI.accOwnerOffset) 32 :=
      fun x hx => by
        unfold inSpan at hx
        exact (hAllEq x (by omega) (by omega)).symm
    have h2 : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 1 + ABI.accDataLenOffset) 8 :=
      fun x hx => by
        unfold inSpan at hx
        exact (hAllEq x (by omega) (by omega)).symm
    have h3 : AccMemUnchanged S.slots.sPre sPost (S.slots.dataPtr 1) (UInt64.ofNat a.data.size) :=
      fun x hx => by
        unfold inSpan at hx
        rw [hSzNat, ← hA] at hx
        exact (hAllEq x (by omega) (by omega)).symm
    have h4 : S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) ≤
        sPost.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) := by
      have hEq : sPost.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) := by
        refine readU64_eq_of_mem_eq fun k hk => ?_
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr 1 + ABI.accLamportsOffset)
          (b := UInt64.ofNat k) (by omega)
        exact hAllEq _ (by omega) (by omega)
      rw [hEq]
      exact UInt64.le_refl _
    rw [hRunEq]
    have hLk' : c.accts (ms[1]'(by omega)).key = some a := by
      rw [hK1]
      exact hLk
    obtain ⟨a', hA', hO', hD'⟩ := commitTx_slot_preserve_live S ⟨1, by omega⟩ hLk' hLam h1 h2 h3 h4
    rw [hK1] at hA'
    exact ⟨a', hA', hO'.trans hOwn, hD'⟩
  · intro a a' hLk hLk'
    rw [hRunEq] at hLk'
    by_cases hWr : metaIsWritable ms payer.key = true
    · have hA : S.slots.acct ⟨1, by omega⟩ = a := by
        unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta Chain.acctOrEmpty
        rw [hK1, hLk]
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hOwnNW : (S.slots.slotPtr 1 + ABI.accOwnerOffset).toNat = (S.slots.slotPtr 1).toNat + 40 :=
        u64_add_toNat_noWrap (by omega)
      have hLamNW : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have hLenNW : (S.slots.slotPtr 1 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 1).toNat + 80 :=
        u64_add_toNat_noWrap (by omega)
      have hDatNW : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 :=
        u64_add_toNat_noWrap (by omega)
      have hWr' : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        rw [hK1]
        exact hWr
      have hCom := commitTx_writable_slot S sPost ⟨1, by omega⟩ hWr'
      dsimp only at hCom
      change (commitTx c ms sg sPost).accts (S.slots.key ⟨1, by omega⟩) = _ at hCom
      have hKey1 : S.slots.key ⟨1, by omega⟩ = payer.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        exact hK1
      rw [hKey1, hLk'] at hCom
      by_cases hLam0 : ((readChainAcctFromSlot sPost (ms[1]'(by omega)).key (S.slots.slotPtr 1)
          (c.acctOrEmpty (ms[1]'(by omega)).key).executable).lamports == 0) = true
      · rw [ite_eq_left hLam0] at hCom
        cases hCom
      · rw [ite_eq_right hLam0] at hCom
        obtain rfl := Option.some.inj hCom
        have hOwnEq : memReadPubkey sPost.mem (S.slots.slotPtr 1 + ABI.accOwnerOffset) = a.owner := by
          have hEq := memReadPubkey_eq_of_mem_bytes (s1 := sPost) (s2 := S.slots.sPre)
            (p := S.slots.slotPtr 1 + ABI.accOwnerOffset) fun k hk => by
              have hKNat : (UInt64.ofNat k).toNat = k := by
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr 1 + ABI.accOwnerOffset)
                (b := UInt64.ofNat k) (by omega)
              exact hNonLamEq _ (by omega) (by omega) (by
                unfold inSpan
                omega)
          have hF := (S.facts 1 (by omega)).owner
          rw [hA] at hF
          exact hEq.trans hF
        have hLenEq : sPost.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = UInt64.ofNat a.data.size := by
          have hEq := readU64_eq_of_mem_eq (s1 := sPost) (s2 := S.slots.sPre)
            (p := S.slots.slotPtr 1 + ABI.accDataLenOffset) fun k hk => by
              have hKNat : (UInt64.ofNat k).toNat = k := by
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr 1 + ABI.accDataLenOffset)
                (b := UInt64.ofNat k) (by omega)
              exact hNonLamEq _ (by omega) (by omega) (by
                unfold inSpan
                omega)
          have hF := (S.facts 1 (by omega)).dataLen
          rw [hA] at hF
          exact hEq.trans hF
        refine ⟨?_, ?_⟩
        · unfold readChainAcctFromSlot
          dsimp only
          exact hOwnEq
        · have hSzLt : a.data.size < 2 ^ 64 := by
            rw [← hA]
            omega
          have hPostSz : (readChainAcctFromSlot sPost (ms[1]'(by omega)).key (S.slots.slotPtr 1)
              (c.acctOrEmpty (ms[1]'(by omega)).key).executable).data.size = a.data.size := by
            unfold readChainAcctFromSlot
            dsimp only
            rw [readByteArray_size, hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
          refine ByteArray.ext (Array.ext hPostSz fun idx hi1 hi2 => ?_)
          have hi2' : idx < (S.slots.acct ⟨1, by omega⟩).data.size := by
            rw [hA]
            exact hi2
          have hB := readChainAcctFromSlot_byte sPost (ms[1]'(by omega)).key (S.slots.slotPtr 1)
            (c.acctOrEmpty (ms[1]'(by omega)).key).executable idx (by
              rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
              exact hi2)
          have hIdxNat : (UInt64.ofNat idx).toNat = idx := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 1) (b := UInt64.ofNat idx) (by omega)
          have hMemEq := hNonLamEq (S.slots.dataPtr 1 + UInt64.ofNat idx) (by omega) (by omega) (by
            unfold inSpan
            omega)
          have hPreB := (S.facts 1 (by omega)).readU8 (UInt64.ofNat idx) (by
            rw [hIdxNat]
            omega)
          rw [hA, hIdxNat] at hPreB
          have hAll := hB.trans (hMemEq.trans hPreB)
          unfold byteArrayRead at hAll
          have hi1' : idx < (readChainAcctFromSlot sPost (ms[1]'(by omega)).key (S.slots.slotPtr 1)
              (c.acctOrEmpty (ms[1]'(by omega)).key).executable).data.size := hi1
          have hi2'' : idx < a.data.size := hi2
          simp only [hi1', hi2'', ↓reduceDIte] at hAll
          exact hAll
    · have hRO : metaIsWritable ms payer.key = false := Bool.eq_false_iff.mpr hWr
      have hEq := commitTx_readOnly_eq c ms sg sPost hRO
      rw [hEq, hLk] at hLk'
      obtain rfl := Option.some.inj hLk'
      exact ⟨rfl, rfl⟩
  · intro hPre
    have hOwnEq : memReadPubkey sPost.mem (S.slots.slotPtr 1 + ABI.accOwnerOffset) =
        memReadPubkey S.slots.sPre.mem (S.slots.slotPtr 1 + ABI.accOwnerOffset) := by
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hOwnNW : (S.slots.slotPtr 1 + ABI.accOwnerOffset).toNat = (S.slots.slotPtr 1).toNat + 40 :=
        u64_add_toNat_noWrap (by omega)
      have hLamNW : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      exact memReadPubkey_eq_of_mem_bytes (s1 := sPost) (s2 := S.slots.sPre)
        (p := S.slots.slotPtr 1 + ABI.accOwnerOffset) fun k hk => by
          have hKNat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr 1 + ABI.accOwnerOffset)
            (b := UInt64.ofNat k) (by omega)
          exact hNonLamEq _ (by omega) (by omega) (by
            unfold inSpan
            omega)
    have hOwnNe : memReadPubkey sPost.mem (S.slots.slotPtr 1 + ABI.accOwnerOffset) ≠ pid := by
      have hF : memReadPubkey S.slots.sPre.mem (S.slots.slotPtr 1 + ABI.accOwnerOffset) =
          (S.slots.acct ⟨1, by omega⟩).owner := (S.facts 1 (by omega)).owner
      rw [hOwnEq, hF]
      unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta Chain.acctOrEmpty
      rw [hK1]
      cases hLk : c.accts payer.key with
      | none => exact hPidNz.symm
      | some a => exact hPre a hLk
    rw [hRunEq]
    have hPre' : ∀ a, c.accts (ms[1]'(by omega)).key = some a → a.owner ≠ pid := by
      rw [hK1]
      exact hPre
    have hPost := commitTx_slot_preserve_non_pid S ⟨1, by omega⟩ hPre' hOwnNe
    rw [hK1] at hPost
    exact hPost

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
