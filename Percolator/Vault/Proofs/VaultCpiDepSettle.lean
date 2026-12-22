import Percolator.Vault.Proofs.VaultCpiWithdraw

/-!
# Percolator.Vault.Proofs.VaultCpi

Kernel-pure proofs of all Half 2 user-facing promises and concrete outer-existential (`∃`)
non-vacuity witnesses in `Percolator.Vault.Audit.VaultCpi` directly over REAL compiled
`Percolator.PercolatorVault.dispatch` and `Percolator.Core.dispatch`, including complete
Issue `#248` closure (full-burn pay>0, full-burn pay=0, partial pay=0, matured queued exit,
and 4-step open-leg delayed exit with REAL Core `Op 10 RefreshLeg` crank).
-/
namespace Percolator.Vault.Proofs.Cpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.TxCpiFrameAuto
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit Percolator.Vault.Abi
open Percolator.Verify Percolator.Verify.PromiseVaultPayFwd
open Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseCoreCranksFwd
open scoped LeanSVM.Verify.Query

/-! ### 3. Op 9 (`SettleMaturedWithdrawVault`): Universal Guard & Pre-CPI Rejection -/

private theorem checkPvVault_ok_iff {s t : SvmState} {vault : AccountView} {progId : Ptr} :
    PercolatorVault.checkPvVault vault progId s = .ok () t ↔
      readPubkey s (AccountView.ownerPtr vault) = readPubkey s progId ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 (AccountView.dataPtr vault + PvOff.magic) = MAGIC_PVAULT ∧
      t = s := by
  unfold PercolatorVault.checkPvVault
  rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)]
  constructor
  · intro h
    obtain ⟨hOwn, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨dLen, _, hDL, h⟩ := (bind_ok_iff ..).mp h
    unfold AccountView.dataLen rawLoadU64 at hDL
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hDL
    obtain ⟨hSz, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨mag, _, hM, h⟩ := (bind_ok_iff ..).mp h
    unfold loadU32 at hM
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hM
    unfold SolanaM.require at h
    split at h
    · rename_i hMag
      exact ⟨beq_iff_eq.mp hOwn, beq_iff_eq.mp hSz, beq_iff_eq.mp hMag, (SvmStep.ok.inj h).2.symm⟩
    · cases h
  · rintro ⟨hOwn, hSz, hMag, hEq⟩
    rw [hEq]
    have h1 : (readPubkey s (AccountView.ownerPtr vault) == readPubkey s progId) = true :=
      beq_iff_eq.mpr hOwn
    rw [CheckedDispatch.bind_ok (require_succeeds _ _ _ h1)]
    have h2 : AccountView.dataLen vault s = .ok PvOff.size s := by
      unfold AccountView.dataLen rawLoadU64
      exact congrArg (fun x => SvmStep.ok x s) hSz
    rw [CheckedDispatch.bind_ok h2]
    have h3 : (PvOff.size == PvOff.size) = true := beq_self_eq_true _
    rw [CheckedDispatch.bind_ok (require_succeeds _ _ _ h3)]
    have h4 : loadU32 (AccountView.dataPtr vault) PvOff.magic s = .ok MAGIC_PVAULT s := by
      unfold loadU32
      exact congrArg (fun x => SvmStep.ok x s) hMag
    rw [CheckedDispatch.bind_ok h4]
    exact require_succeeds _ _ _ (beq_self_eq_true _)

private theorem settleMatured_peel {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 9)
    {post : SvmState} (hOk : vaultDispatchWith c pid ms sg ix cpiH = .ok () post) :
    ∃ vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
        mint :: dexVault :: tokProg :: percProg :: rest ∧
      SettleMaturedChecks c pid vault receipt owner destTok dex vaultPfl tokProg percProg := by
  have hOp := dispatch_op_eq_cpi S cpiH 9 hIx hTag
  have hRun : handleSettleMaturedWithdrawVault ACC_MEM_LO (sPreCpi S cpiH) = .ok () post :=
    (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).symm.trans hOk
  unfold handleSettleMaturedWithdrawVault at hRun
  rw [CheckedDispatch.bind_ok (parseIxOnly_sPreCpi S cpiH)] at hRun
  obtain ⟨_, s0, hGeReq, hRun⟩ := (bind_ok_iff ..).mp hRun
  have h11 : 11 ≤ ms.length ∧ s0 = sPreCpi S cpiH := by
    unfold SolanaM.require at hGeReq
    split at hGeReq
    · rename_i hG
      simp only [Bool.and_eq_true, ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        msLen_toNat_eq S] at hG
      exact ⟨hG.1, (SvmStep.ok.inj hGeReq).2.symm⟩
    · cases hGeReq
  obtain ⟨h11, rfl⟩ := h11
  rcases ms with _ | ⟨vault, _ | ⟨receipt, _ | ⟨owner, _ | ⟨destTok, _ | ⟨dex,
    _ | ⟨vaultPfl, _ | ⟨vaultAuthPda, _ | ⟨mint, _ | ⟨dexVault, _ | ⟨tokProg,
      _ | ⟨percProg, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at h11)
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 0) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 1) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 2) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 3) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 4) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 5) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 6) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 7) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 8) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 9) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 0) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 1) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 2) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 3) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 4) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 5) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 6) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 7) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 8) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 9) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 10) (by simp))] at hRun
  simp only [Nat.reduceAdd] at hRun
  rw [CheckedDispatch.bind_ok (isWritable_sPreCpi S cpiH (i := 0) (by simp))] at hRun
  obtain ⟨hWrV, hRun⟩ := SvmPeel.bind_require_ok hRun
  rw [CheckedDispatch.bind_ok (isWritable_sPreCpi S cpiH (i := 1) (by simp))] at hRun
  obtain ⟨hWrR, hRun⟩ := SvmPeel.bind_require_ok hRun
  rw [CheckedDispatch.bind_ok (isWritable_sPreCpi S cpiH (i := 2) (by simp))] at hRun
  obtain ⟨hWrO, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨hNeRO, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  obtain ⟨⟨⟩, sPv, hPvOk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hVOwn, hVSzRaw, hVMagRaw, rfl⟩ := checkPvVault_ok_iff.mp hPvOk
  have hVSz : UInt64.ofNat (c.acctOrEmpty vault.key).data.size = PvOff.size := by
    have h0 := dataLen_sPreCpi S cpiH (i := 0) (by simp)
    unfold AccountView.dataLen rawLoadU64 at h0
    have h1 := (SvmStep.ok.inj h0).1
    simp only [List.getElem_cons_zero] at h1
    exact h1.symm.trans hVSzRaw
  have hVSzNat : (c.acctOrEmpty vault.key).data.size = PvOff.size.toNat := by
    have := congrArg UInt64.toNat hVSz
    have hSz0 := acctSize_toNat_eq S (i := 0) (by simp)
    simp only [List.getElem_cons_zero] at hSz0
    rw [hSz0] at this
    exact this
  obtain ⟨hPerc, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  dsimp only at hRun
  obtain ⟨hDex, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  obtain ⟨⟨⟩, sTok, hTokOk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hTokProg, rfl⟩ := checkSplTokenProg_ok_iff.mp hTokOk
  obtain ⟨hROwnP, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  rw [CheckedDispatch.bind_ok (dataLen_sPreCpi S cpiH (i := 1) (by simp))] at hRun
  obtain ⟨hRSz, hRun⟩ := SvmPeel.bind_require_ok hRun
  have hRSzNat : (c.acctOrEmpty receipt.key).data.size = PvRecOff.size.toNat := by
    have := congrArg UInt64.toNat (beq_iff_eq.mp hRSz)
    rw [acctSize_toNat_eq S (i := 1) (by simp)] at this
    exact this
  obtain ⟨hRMag, hRun⟩ := SvmPeel.bind_require_ok (by
    change (SolanaM.require ((sPreCpi S cpiH).readU32 _ == MAGIC_PVREC) _ >>= _) _ = _ at hRun
    exact hRun)
  dsimp only at hRun
  obtain ⟨hRVault, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  obtain ⟨hROwn, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  obtain ⟨⟨⟩, sDt, hDtOwn, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hDtOwnP, rfl⟩ := checkSplTokenOwnerPtr_ok_iff.mp hDtOwn
  rw [CheckedDispatch.bind_ok (dataLen_sPreCpi S cpiH (i := 3) (by simp))] at hRun
  obtain ⟨hDtSz, hRun⟩ := SvmPeel.bind_require_ok hRun
  have hDtSzNat : 165 ≤ (c.acctOrEmpty destTok.key).data.size := by
    simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      acctSize_toNat_eq S (i := 3) (by simp)] at hDtSz
    exact hDtSz
  obtain ⟨_, _, hL8, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL8
  obtain ⟨hDtSt, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨hDtROwn, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  rw [CheckedDispatch.bind_ok (dataLen_sPreCpi S cpiH (i := 4) (by simp))] at hRun
  obtain ⟨hDexSz, hRun⟩ := SvmPeel.bind_require_ok hRun
  have hDexSzNat : (c.acctOrEmpty dex.key).data.size = DexOff.size.toNat := by
    have := congrArg UInt64.toNat (beq_iff_eq.mp hDexSz)
    rw [acctSize_toNat_eq S (i := 4) (by simp)] at this
    exact this
  obtain ⟨hDtMint, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  obtain ⟨curSlot, sClk, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hSlotEq, _, hMemClk⟩ := getClockSlot_ok_facts (by
    change 40 ≤ STACK_MEM_HI.toNat
    decide) hClk
  have hSlotC : curSlot = c.slot := hSlotEq
  subst hSlotC
  have hReadR (off : UInt64) (hOff : off.toNat + 8 ≤ PvRecOff.size.toNat) :
      sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + off) =
        byteArrayReadU64 (c.acctOrEmpty receipt.key).data off.toNat := by
    have hOff1 : off.toNat + 8 ≤ (c.acctOrEmpty ((vault :: receipt :: owner :: destTok :: dex ::
            vaultPfl :: vaultAuthPda :: mint :: dexVault :: tokProg ::
            percProg :: rest)[1]'(by simp)).key).data.size := by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hRSzNat]
      exact hOff
    have h1 := readU64_of_mem_eq (s1 := sClk) (s2 := sPreCpi S cpiH)
      (p := AccountView.dataPtr (S.slots.slotPtr 1) + off) (fun k hk =>
        hMemClk _ (slotDataAddr_ge_stackSp S cpiH (i := 1) (by simp) (off := off.toNat)
          hOff1 k hk |> fun h => by
            simpa [UInt64.ofNat_toNat] using h))
    rw [h1]
    have h2 := readData_u64_sPreCpi S cpiH (i := 1) (by simp) (off := off.toNat) hOff1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, UInt64.ofNat_toNat] at h2
    exact h2
  have hReadV (off : UInt64) (hOff : off.toNat + 8 ≤ PvOff.size.toNat) :
      sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + off) =
        byteArrayReadU64 (c.acctOrEmpty vault.key).data off.toNat := by
    have hOff0 : off.toNat + 8 ≤ (c.acctOrEmpty ((vault :: receipt :: owner :: destTok :: dex ::
        vaultPfl :: vaultAuthPda :: mint :: dexVault :: tokProg :: percProg :: rest)[0]'(by simp)).key).data.size := by
      simp only [List.getElem_cons_zero]
      rw [hVSzNat]
      exact hOff
    have h1 := readU64_of_mem_eq (s1 := sClk) (s2 := sPreCpi S cpiH)
      (p := AccountView.dataPtr (S.slots.slotPtr 0) + off) (fun k hk =>
        hMemClk _ (slotDataAddr_ge_stackSp S cpiH (i := 0) (by simp) (off := off.toNat)
          hOff0 k hk |> fun h => by
            simpa [UInt64.ofNat_toNat] using h))
    rw [h1]
    have h2 := readData_u64_sPreCpi S cpiH (i := 0) (by simp) (off := off.toNat) hOff0
    simp only [List.getElem_cons_zero, UInt64.ofNat_toNat] at h2
    exact h2
  rw [CheckedDispatch.bind_ok (show loadU64 (AccountView.dataPtr (S.slots.slotPtr 1))
    PvRecOff.lastDepositSlot sClk = .ok _ sClk from rfl)] at hRun
  rw [CheckedDispatch.bind_ok (show loadU64 (AccountView.dataPtr (S.slots.slotPtr 0))
    PvOff.lockupSlots sClk = .ok _ sClk from rfl)] at hRun
  obtain ⟨unlockL, sUnl, hAddL, hRun⟩ := (bind_ok_iff (m := checkedAdd64 _ _) ..).mp hRun
  obtain ⟨hLockFit, hUnlEq, _, hSUnl⟩ := (checkedAdd64_ok_iff ..).mp hAddL
  rw [hSUnl] at hRun
  obtain ⟨hLockDone, hRun⟩ := SvmPeel.bind_require_ok hRun
  have hPflLenEq : AccountView.dataLen (S.slots.slotPtr 5) sClk =
      .ok (UInt64.ofNat (c.acctOrEmpty vaultPfl.key).data.size) sClk := by
    have h0 := dataLen_sPreCpi S cpiH (i := 5) (by simp)
    unfold AccountView.dataLen rawLoadU64 at h0 ⊢
    have hEqR := readU64_of_mem_eq (fun k hk =>
      hMemClk _ (slotHdrAddr_ge_stackSp S cpiH (i := 5) (by simp) k hk))
    have hVal : sClk.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty vaultPfl.key).data.size :=
      hEqR.trans (SvmStep.ok.inj h0).1
    exact congrArg (fun x => SvmStep.ok x sClk) hVal
  rw [CheckedDispatch.bind_ok hPflLenEq] at hRun
  obtain ⟨hPflSz, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, _, hLd3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hLd3
  obtain ⟨_, _, hLd4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hLd4
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, _, hLd5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hLd5
  obtain ⟨hBurnPos, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, _, hLd6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hLd6
  obtain ⟨hMature, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, _, hLd7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hLd7
  obtain ⟨_, sSub, hSubPend, _⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hPendLe, _, _⟩ := (checkedSub64_ok_iff ..).mp hSubPend
  have hWrV' : vault.isWritable = true := isWritable_of_metaIsWritable S.keys (i := ⟨0, by simp⟩) hWrV
  have hWrR' : receipt.isWritable = true := isWritable_of_metaIsWritable S.keys (i := ⟨1, by simp⟩) hWrR
  have hWrO' : owner.isWritable = true := isWritable_of_metaIsWritable S.keys (i := ⟨2, by simp⟩) hWrO
  have hNeRO' : receipt.key ≠ owner.key := by
    rw [readPubkey_key_sPreCpi S cpiH (i := 1) (by simp),
      readPubkey_key_sPreCpi S cpiH (i := 2) (by simp)] at hNeRO
    exact of_decide_eq_false (by simpa using hNeRO)
  have hVOwn' : (c.acctOrEmpty vault.key).owner = pid := by
    rw [readPubkey_owner_sPreCpi S cpiH (i := 0) (by simp), readPubkey_prog_sPreCpi S cpiH] at hVOwn
    exact hVOwn
  have hVMag' : (readVault (c.acctOrEmpty vault.key).data).magic = MAGIC_PVAULT := by
    have hR0 := readData_u32_sPreCpi S cpiH (i := 0) (by simp) (off := PvOff.magic.toNat) (by
      simp only [List.getElem_cons_zero]
      rw [hVSzNat]
      decide)
    simp only [List.getElem_cons_zero] at hR0
    simpa [readVault, PvOff.magic, u64_add_0] using hVMagRaw.symm.trans hR0 |>.symm
  have hPerc' : percProg.key = (readVault (c.acctOrEmpty vault.key).data).percProg := by
    have h0 := readData_pubkey_sPreCpi S cpiH (i := 0) (by simp) (off := PvOff.percProg.toNat) (by
      simp only [List.getElem_cons_zero]
      rw [hVSzNat]
      decide)
    simp only [List.getElem_cons_zero] at h0
    rw [readPubkey_key_sPreCpi S cpiH (i := 10) (by simp),
      show AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.percProg =
        AccountView.dataPtr (S.slots.slotPtr 0) + UInt64.ofNat PvOff.percProg.toNat from rfl, h0] at hPerc
    exact beq_iff_eq.mp hPerc
  have hDex' : dex.key = readVaultDex (c.acctOrEmpty vault.key).data := by
    have h0 := readData_pubkey_sPreCpi S cpiH (i := 0) (by simp) (off := PvOff.dex.toNat) (by
      simp only [List.getElem_cons_zero]
      rw [hVSzNat]
      decide)
    simp only [List.getElem_cons_zero] at h0
    rw [readPubkey_key_sPreCpi S cpiH (i := 4) (by simp),
      show AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.dex =
        AccountView.dataPtr (S.slots.slotPtr 0) + UInt64.ofNat PvOff.dex.toNat from rfl, h0] at hDex
    exact beq_iff_eq.mp hDex
  have hTokProg' : tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId := by
    rwa [readPubkey_key_sPreCpi S cpiH (i := 9) (by simp)] at hTokProg
  have hROwnP' : (c.acctOrEmpty receipt.key).owner = pid := by
    rw [readPubkey_owner_sPreCpi S cpiH (i := 1) (by simp), readPubkey_prog_sPreCpi S cpiH] at hROwnP
    exact beq_iff_eq.mp hROwnP
  have hRMag' : (readReceipt (c.acctOrEmpty receipt.key).data).magic = MAGIC_PVREC := by
    have hR0 := readData_u32_sPreCpi S cpiH (i := 1) (by simp) (off := PvRecOff.magic.toNat) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hRSzNat]
      decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR0
    simpa [readReceipt, PvRecOff.magic, u64_add_0] using (beq_iff_eq.mp hRMag).symm.trans hR0 |>.symm
  have hRVault' : (readReceipt (c.acctOrEmpty receipt.key).data).vault = vault.key := by
    have h1 := readData_pubkey_sPreCpi S cpiH (i := 1) (by simp) (off := PvRecOff.vault.toNat) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hRSzNat]
      decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    rw [show AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.vault =
        AccountView.dataPtr (S.slots.slotPtr 1) + UInt64.ofNat PvRecOff.vault.toNat from rfl, h1,
      readPubkey_key_sPreCpi S cpiH (i := 0) (by simp)] at hRVault
    exact beq_iff_eq.mp hRVault
  have hROwn' : (readReceipt (c.acctOrEmpty receipt.key).data).owner = owner.key := by
    have h1 := readData_pubkey_sPreCpi S cpiH (i := 1) (by simp) (off := PvRecOff.owner.toNat) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hRSzNat]
      decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    rw [show AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.owner =
        AccountView.dataPtr (S.slots.slotPtr 1) + UInt64.ofNat PvRecOff.owner.toNat from rfl, h1,
      readPubkey_key_sPreCpi S cpiH (i := 2) (by simp)] at hROwn
    exact beq_iff_eq.mp hROwn
  have hDtOwnP' : (c.acctOrEmpty destTok.key).owner = splTokenProgId ∨
      (c.acctOrEmpty destTok.key).owner = splToken2022ProgId := by
    rwa [readPubkey_owner_sPreCpi S cpiH (i := 3) (by simp)] at hDtOwnP
  have hDtSt' : readSplState (c.acctOrEmpty destTok.key).data = 1 := by
    have hB := readData_byte_sPreCpi S cpiH (i := 3) (by simp) (off := 108) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hB
    exact hB.symm.trans (beq_iff_eq.mp hDtSt)
  have hDtROwn' : readSplOwner (c.acctOrEmpty destTok.key).data =
      (readReceipt (c.acctOrEmpty receipt.key).data).owner := by
    have h3 := readData_pubkey_sPreCpi S cpiH (i := 3) (by simp) (off := 32) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
    have h1 := readData_pubkey_sPreCpi S cpiH (i := 1) (by simp) (off := PvRecOff.owner.toNat) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hRSzNat]
      decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    rw [show AccountView.dataPtr (S.slots.slotPtr 3) + 32 =
        AccountView.dataPtr (S.slots.slotPtr 3) + UInt64.ofNat 32 from rfl, h3,
      show AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.owner =
        AccountView.dataPtr (S.slots.slotPtr 1) + UInt64.ofNat PvRecOff.owner.toNat from rfl, h1] at hDtROwn
    exact beq_iff_eq.mp hDtROwn
  have hDtMint' : readSplMint (c.acctOrEmpty destTok.key).data =
      (Dex.readBytes (c.acctOrEmpty dex.key).data).quoteMint := by
    have hM0 := readData_pubkey_sPreCpi S cpiH (i := 3) (by simp) (off := 0) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero,
      show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at hM0
    have h4 := readData_pubkey_sPreCpi S cpiH (i := 4) (by simp) (off := DexOff.quoteMint.toNat) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hDexSzNat]
      decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h4
    rw [hM0, show AccountView.dataPtr (S.slots.slotPtr 4) + DexOff.quoteMint =
        AccountView.dataPtr (S.slots.slotPtr 4) + UInt64.ofNat DexOff.quoteMint.toNat from rfl, h4] at hDtMint
    exact beq_iff_eq.mp hDtMint
  have hLockLe' : (readReceipt (c.acctOrEmpty receipt.key).data).lastDepositSlot.toNat +
      (readVaultLockup (c.acctOrEmpty vault.key).data).toNat ≤ c.slot.toNat := by
    rw [hReadR PvRecOff.lastDepositSlot (by decide), hReadV PvOff.lockupSlots (by decide)] at hLockFit hUnlEq
    have hDone := of_decide_eq_true hLockDone
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hUnlEq, u64_add_toNat_noWrap hLockFit] at hDone
    exact hDone
  have hBurnPos' : 0 < (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares := by
    rw [hReadR PvRecOff.pendingWithdrawShares (by decide)] at hBurnPos
    exact of_decide_eq_true hBurnPos
  have hMature' : (readReceipt (c.acctOrEmpty receipt.key).data).withdrawUnlockSlot ≤ c.slot := by
    rw [hReadR PvRecOff.withdrawUnlockSlot (by decide)] at hMature
    exact of_decide_eq_true hMature
  have hPendLe' : (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares ≤
      (readVault (c.acctOrEmpty vault.key).data).totalPendingShares := by
    rw [hReadV PvOff.totalPendingShares (by decide),
      hReadR PvRecOff.pendingWithdrawShares (by decide)] at hPendLe
    exact hPendLe
  refine ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault,
    tokProg, percProg, rest, rfl, hWrV', hWrR', hWrO', hNeRO', hVOwn', hVSz,
    hVMag', hPerc', hDex', hTokProg', hROwnP', beq_iff_eq.mp hRSz, hRMag', hRVault', hROwn',
    hDtOwnP', hDtSzNat, hDtSt', hDtROwn', beq_iff_eq.mp hDexSz, hDtMint', hLockLe',
    hBurnPos', hMature', hPendLe', beq_iff_eq.mp hPflSz⟩

theorem settleMaturedWithdrawGuard_proved : SettleMaturedWithdrawGuard :=
  fun _ _ _ _ _ _ _ S hIx hTag hOk => settleMatured_peel S _ hIx hTag hOk

private structure PureAll {α : Type} (m : SolanaM α) : Prop where
  ok_state : ∀ s a s', m s = .ok a s' → s' = s
  err_state : ∀ s e s', m s = .err e s' → s' = s

private theorem pureAll_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PureAll m) (hf : ∀ a, PureAll (f a)) : PureAll (m >>= f) := by
  constructor
  · intro s b s' h
    obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
    have hEq1 := hm.ok_state _ _ _ h1
    subst hEq1
    exact (hf a).ok_state _ _ _ h2
  · intro s e s' h
    change SolanaM.bind m f s = .err e s' at h
    unfold SolanaM.bind at h
    cases h1 : m s with
    | err e1 t1 =>
      rw [h1] at h
      obtain ⟨_, rfl⟩ := SvmStep.err.inj h
      exact hm.err_state _ _ _ h1
    | ok a s1 =>
      rw [h1] at h
      have hEq1 := hm.ok_state _ _ _ h1
      subst hEq1
      exact (hf a).err_state _ _ _ h

private theorem pureAll_require (b : Bool) (e : UInt64) : PureAll (SolanaM.require b e) := by
  constructor
  · intro s a s' h
    unfold SolanaM.require at h
    cases b with
    | true => exact (SvmStep.ok.inj h).2.symm
    | false => cases h
  · intro s e' s' h
    unfold SolanaM.require at h
    cases b with
    | true => cases h
    | false => exact (SvmStep.err.inj h).2.symm

private theorem pureAll_loadU8 (p o : Ptr) : PureAll (loadU8 p o) :=
  ⟨fun _ _ _ h => (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem pureAll_loadU32 (p o : Ptr) : PureAll (loadU32 p o) :=
  ⟨fun _ _ _ h => (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem pureAll_loadU64 (p o : Ptr) : PureAll (loadU64 p o) :=
  ⟨fun _ _ _ h => (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem pureAll_isSigner (v : AccountView) : PureAll (AccountView.isSigner v) :=
  ⟨fun _ _ _ h => (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem pureAll_isWritable (v : AccountView) : PureAll (AccountView.isWritable v) :=
  ⟨fun _ _ _ h => (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem pureAll_dataLen (v : AccountView) : PureAll (AccountView.dataLen v) :=
  ⟨fun _ _ _ h => (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem pureAll_pubkeyEq (p q : Ptr) : PureAll (pubkeyEq p q) := by
  constructor
  · intro s b s' h
    rw [pubkeyEq_run] at h
    exact (SvmStep.ok.inj h).2.symm
  · intro s e s' h
    rw [pubkeyEq_run] at h
    cases h

private theorem pureAll_keyIsSpl (p : Ptr) : PureAll (LeanSVM.Token2022.keyIsSplToken p) := by
  constructor
  · intro s _ s' h
    rw [keyIsSpl_run] at h
    exact (SvmStep.ok.inj h).2.symm
  · intro s _ s' h
    rw [keyIsSpl_run] at h
    cases h

private theorem pureAll_keyIs2022 (p : Ptr) : PureAll (LeanSVM.Token2022.keyIsToken2022 p) := by
  constructor
  · intro s _ s' h
    rw [keyIs2022_run] at h
    exact (SvmStep.ok.inj h).2.symm
  · intro s _ s' h
    rw [keyIs2022_run] at h
    cases h

private theorem pureAll_checkPvVault (v : AccountView) (p : Ptr) :
    PureAll (PercolatorVault.checkPvVault v p) := by
  unfold PercolatorVault.checkPvVault
  refine pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
    pureAll_bind (pureAll_dataLen ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
    pureAll_bind (pureAll_loadU32 ..) fun _ => pureAll_require ..

private theorem pureAll_checkSplTokenProg (tok : AccountView) :
    PureAll (PercolatorVault.checkSplTokenProg tok) := by
  unfold PercolatorVault.checkSplTokenProg LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  refine pureAll_bind (pureAll_keyIsSpl _) fun _ =>
    pureAll_bind (pureAll_keyIs2022 _) fun _ => pureAll_require ..

private theorem pureAll_checkSplTokenOwnerPtr (p : Ptr) :
    PureAll (PercolatorVault.checkSplTokenOwnerPtr p) := by
  unfold PercolatorVault.checkSplTokenOwnerPtr
  refine pureAll_bind (pureAll_keyIsSpl _) fun _ =>
    pureAll_bind (pureAll_keyIs2022 _) fun _ => pureAll_require ..

private theorem pureAll_checkedAdd64 (a b : UInt64) : PureAll (checkedAdd64 a b) := by
  unfold checkedAdd64
  refine pureAll_bind (pureAll_require ..) fun _ =>
    ⟨fun _ _ _ h => (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem solana_bind_assoc {α β γ : Type} (m : SolanaM α)
    (f : α → SolanaM β) (g : β → SolanaM γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases m s with
  | ok a s1 => rfl
  | err e s1 => rfl

private theorem settleMatured_err_before_store {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg : TxAccMeta}
    {rest : List TxAccMeta}
    (hMs : ms = vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
      mint :: dexVault :: tokProg :: percProg :: rest)
    (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 9)
    (hBad : (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares = 0 ∨
      c.slot < (readReceipt (c.acctOrEmpty receipt.key).data).withdrawUnlockSlot ∨
      readSplOwner (c.acctOrEmpty destTok.key).data ≠ (readReceipt (c.acctOrEmpty receipt.key).data).owner) :
    ∃ e t, vaultDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = [] := by
  subst hMs
  have hOp := dispatch_op_eq_cpi S cpiH 9 hIx hTag
  change ∃ e t, PercolatorVault.dispatch ACC_MEM_LO (sPreCpi S cpiH) = .err e t ∧ t.cpiTrace = []
  rw [TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp]
  have hTr0 : (sPreCpi S cpiH).cpiTrace = [] := rfl
  change ∃ e t, handleSettleMaturedWithdrawVault ACC_MEM_LO (sPreCpi S cpiH) = .err e t ∧ t.cpiTrace = []
  unfold handleSettleMaturedWithdrawVault
  rw [CheckedDispatch.bind_ok (parseIxOnly_sPreCpi S cpiH)]
  dsimp only
  have hGe : (decide (UInt64.ofNat (vault :: receipt :: owner :: destTok :: dex :: vaultPfl ::
      vaultAuthPda :: mint :: dexVault :: tokProg :: percProg :: rest).length ≥ 11) &&
      decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 1)) = true := by
    simp only [Bool.and_eq_true, ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      msLen_toNat_eq S, S.ixLen]
    exact ⟨by simp, hIx⟩
  rw [CheckedDispatch.bind_ok (require_succeeds _ _ _ hGe)]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 0) (by simp))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 1) (by simp))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 2) (by simp))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 3) (by simp))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 4) (by simp))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 5) (by simp))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 6) (by simp))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 7) (by simp))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 8) (by simp))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 9) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 0) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 1) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 2) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 3) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 4) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 5) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 6) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 7) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 8) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 9) (by simp))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 10) (by simp))]
  simp only [Nat.reduceAdd]
  let prePure1 : SolanaM Unit := do
    SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 0)) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 1)) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 2)) Err.invalidAccountData
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 1))
      (AccountView.keyPtr (S.slots.slotPtr 2)))) PErr.aliasedAccounts
    checkPvVault (S.slots.slotPtr 0) S.slots.progIdPtr
    let vData := AccountView.dataPtr (S.slots.slotPtr 0)
    SolanaM.require (← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 10))
      (vData + PvOff.percProg)) VErr.progMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 4))
      (vData + PvOff.dex)) PErr.dexMismatch
    checkSplTokenProg (S.slots.slotPtr 9)
  let prePure2 : SolanaM Unit := do
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 1))
      S.slots.progIdPtr) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 1)) == PvRecOff.size)
      Err.invalidAccountData
    let rData := AccountView.dataPtr (S.slots.slotPtr 1)
    SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + PvRecOff.vault)
      (AccountView.keyPtr (S.slots.slotPtr 0))) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (rData + PvRecOff.owner)
      (AccountView.keyPtr (S.slots.slotPtr 2))) PErr.ownerMismatch
    checkSplTokenOwnerPtr (AccountView.ownerPtr (S.slots.slotPtr 3))
    SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 3)) >= 165) VErr.feeTokBad
    let dtData := AccountView.dataPtr (S.slots.slotPtr 3)
    SolanaM.require ((← loadU8 dtData 108) == 1) VErr.feeTokBad
    SolanaM.require (← pubkeyEq (dtData + 32) (rData + PvRecOff.owner)) PErr.ownerMismatch
    SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 4)) == DexOff.size)
      Err.invalidAccountData
    SolanaM.require (← pubkeyEq dtData
      (AccountView.dataPtr (S.slots.slotPtr 4) + DexOff.quoteMint)) PErr.mintMismatch
  let prePure : SolanaM Unit := prePure1 >>= fun _ => prePure2
  have hPure1 : PureAll prePure1 := by
    refine pureAll_bind (pureAll_isWritable _) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_isWritable _) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_isWritable _) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_checkPvVault ..) fun _ =>
      pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_checkSplTokenProg _
  have hPure2 : PureAll prePure2 := by
    refine pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_dataLen _) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_loadU32 ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_checkSplTokenOwnerPtr _) fun _ =>
      pureAll_bind (pureAll_dataLen _) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_loadU8 ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_dataLen _) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
      pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_require ..
  have hPure : PureAll prePure := pureAll_bind hPure1 (fun _ => hPure2)
  have hAssocPre (k : SolanaM Unit) :
      (prePure >>= fun _ => k) (sPreCpi S cpiH) =
        (do
          SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 0)) Err.invalidAccountData
          SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 1)) Err.invalidAccountData
          SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 2)) Err.invalidAccountData
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 1))
            (AccountView.keyPtr (S.slots.slotPtr 2)))) PErr.aliasedAccounts
          checkPvVault (S.slots.slotPtr 0) S.slots.progIdPtr
          let vData := AccountView.dataPtr (S.slots.slotPtr 0)
          SolanaM.require (← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 10))
            (vData + PvOff.percProg)) VErr.progMismatch
          SolanaM.require (← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 4))
            (vData + PvOff.dex)) PErr.dexMismatch
          checkSplTokenProg (S.slots.slotPtr 9)
          SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 1))
            S.slots.progIdPtr) Err.illegalOwner
          SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 1)) == PvRecOff.size)
            Err.invalidAccountData
          let rData := AccountView.dataPtr (S.slots.slotPtr 1)
          SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
          SolanaM.require (← pubkeyEq (rData + PvRecOff.vault)
            (AccountView.keyPtr (S.slots.slotPtr 0))) VErr.vaultMismatch
          SolanaM.require (← pubkeyEq (rData + PvRecOff.owner)
            (AccountView.keyPtr (S.slots.slotPtr 2))) PErr.ownerMismatch
          checkSplTokenOwnerPtr (AccountView.ownerPtr (S.slots.slotPtr 3))
          SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 3)) >= 165) VErr.feeTokBad
          let dtData := AccountView.dataPtr (S.slots.slotPtr 3)
          SolanaM.require ((← loadU8 dtData 108) == 1) VErr.feeTokBad
          SolanaM.require (← pubkeyEq (dtData + 32) (rData + PvRecOff.owner)) PErr.ownerMismatch
          SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 4)) == DexOff.size)
            Err.invalidAccountData
          SolanaM.require (← pubkeyEq dtData
            (AccountView.dataPtr (S.slots.slotPtr 4) + DexOff.quoteMint)) PErr.mintMismatch
          k) (sPreCpi S cpiH) := by
    simp only [prePure, prePure1, prePure2, solana_bind_assoc]
  cases hPre : prePure (sPreCpi S cpiH) with
  | err e t =>
    have hEqT : t = sPreCpi S cpiH := hPure.err_state _ _ _ hPre
    subst hEqT
    refine ⟨e, sPreCpi S cpiH, ?_, hTr0⟩
    rw [← hAssocPre]
    rw [bind_err hPre]
  | ok u t =>
    have hEqT : t = sPreCpi S cpiH := hPure.ok_state _ _ _ hPre
    subst hEqT
    have hPreFacts :
        (c.acctOrEmpty vault.key).data.size = PvOff.size.toNat ∧
        (c.acctOrEmpty receipt.key).data.size = PvRecOff.size.toNat ∧
        readSplOwner (c.acctOrEmpty destTok.key).data =
          (readReceipt (c.acctOrEmpty receipt.key).data).owner := by
      obtain ⟨⟨⟩, _, hP1, hP2⟩ := (bind_ok_iff ..).mp hPre
      have hS1 := hPure1.ok_state _ _ _ hP1
      subst hS1
      unfold prePure1 at hP1
      rw [CheckedDispatch.bind_ok (isWritable_sPreCpi S cpiH (i := 0) (by simp))] at hP1
      obtain ⟨_, hP1⟩ := SvmPeel.bind_require_ok hP1
      rw [CheckedDispatch.bind_ok (isWritable_sPreCpi S cpiH (i := 1) (by simp))] at hP1
      obtain ⟨_, hP1⟩ := SvmPeel.bind_require_ok hP1
      rw [CheckedDispatch.bind_ok (isWritable_sPreCpi S cpiH (i := 2) (by simp))] at hP1
      obtain ⟨_, hP1⟩ := SvmPeel.bind_require_ok hP1
      obtain ⟨_, hP1⟩ := SvmPeel.bind_require_ok (by
        rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hP1
        exact hP1)
      obtain ⟨⟨⟩, _, hPvOk, _⟩ := (bind_ok_iff ..).mp hP1
      obtain ⟨_, hVSzRaw, _, rfl⟩ := checkPvVault_ok_iff.mp hPvOk
      have hVSz : UInt64.ofNat (c.acctOrEmpty vault.key).data.size = PvOff.size := by
        have h0 := dataLen_sPreCpi S cpiH (i := 0) (by simp)
        unfold AccountView.dataLen rawLoadU64 at h0
        have h1 := (SvmStep.ok.inj h0).1
        simp only [List.getElem_cons_zero] at h1
        exact h1.symm.trans hVSzRaw
      unfold prePure2 at hP2
      obtain ⟨_, hP2⟩ := SvmPeel.bind_require_ok (by
        rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hP2
        exact hP2)
      dsimp only at hP2
      rw [CheckedDispatch.bind_ok (dataLen_sPreCpi S cpiH (i := 1) (by simp))] at hP2
      obtain ⟨hRSz, hP2⟩ := SvmPeel.bind_require_ok hP2
      obtain ⟨_, hP2⟩ := SvmPeel.bind_require_ok (by
        change (SolanaM.require ((sPreCpi S cpiH).readU32 _ == MAGIC_PVREC) _ >>= _) _ = _ at hP2
        exact hP2)
      dsimp only at hP2
      obtain ⟨_, hP2⟩ := SvmPeel.bind_require_ok (by
        rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hP2
        exact hP2)
      obtain ⟨_, hP2⟩ := SvmPeel.bind_require_ok (by
        rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hP2
        exact hP2)
      obtain ⟨⟨⟩, _, hDtOwnOk, hP2⟩ := (bind_ok_iff ..).mp hP2
      obtain ⟨_, rfl⟩ := checkSplTokenOwnerPtr_ok_iff.mp hDtOwnOk
      rw [CheckedDispatch.bind_ok (dataLen_sPreCpi S cpiH (i := 3) (by simp))] at hP2
      obtain ⟨hDtSz, hP2⟩ := SvmPeel.bind_require_ok hP2
      obtain ⟨_, _, hL8, hP2⟩ := (bind_ok_iff ..).mp hP2
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL8
      obtain ⟨_, hP2⟩ := SvmPeel.bind_require_ok hP2
      obtain ⟨hDtROwn, _⟩ := SvmPeel.bind_require_ok (by
        rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hP2
        exact hP2)
      have hVSzNat : (c.acctOrEmpty vault.key).data.size = PvOff.size.toNat := by
        have := congrArg UInt64.toNat hVSz
        have hSz0 := acctSize_toNat_eq S (i := 0) (by simp)
        simp only [List.getElem_cons_zero] at hSz0
        rwa [hSz0] at this
      have hRSzNat : (c.acctOrEmpty receipt.key).data.size = PvRecOff.size.toNat := by
        have := congrArg UInt64.toNat (beq_iff_eq.mp hRSz)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
        have hSz1 := acctSize_toNat_eq S (i := 1) (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hSz1
        rwa [hSz1] at this
      have hDtSzNat : 165 ≤ (c.acctOrEmpty destTok.key).data.size := by
        have hSz3 := acctSize_toNat_eq S (i := 3) (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hSz3
        simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le,
          List.getElem_cons_succ, List.getElem_cons_zero, hSz3] at hDtSz
        exact hDtSz
      have hDtOwn : readSplOwner (c.acctOrEmpty destTok.key).data =
          (readReceipt (c.acctOrEmpty receipt.key).data).owner := by
        have h3 := readData_pubkey_sPreCpi S cpiH (i := 3) (by simp) (off := 32) (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
        have h1 := readData_pubkey_sPreCpi S cpiH (i := 1) (by simp) (off := PvRecOff.owner.toNat) (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hRSzNat]
          decide)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
        rw [show AccountView.dataPtr (S.slots.slotPtr 3) + 32 =
            AccountView.dataPtr (S.slots.slotPtr 3) + UInt64.ofNat 32 from rfl, h3,
          show AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.owner =
            AccountView.dataPtr (S.slots.slotPtr 1) + UInt64.ofNat PvRecOff.owner.toNat from rfl, h1] at hDtROwn
        exact beq_iff_eq.mp hDtROwn
      exact ⟨hVSzNat, hRSzNat, hDtOwn⟩
    rw [← hAssocPre, CheckedDispatch.bind_ok hPre]
    cases hClk : PercolatorVault.getClockSlot (sPreCpi S cpiH) with
    | err e t =>
      rw [bind_err hClk]
      exact ⟨e, t, rfl, (getClockSlot_err_trace hClk).trans hTr0⟩
    | ok curSlot sClk =>
      rw [CheckedDispatch.bind_ok hClk]
      obtain ⟨hSlotEq, hTrClk, hMemClk⟩ := getClockSlot_ok_facts (by
        change 40 ≤ STACK_MEM_HI.toNat
        decide) hClk
      have hSlotC : curSlot = c.slot := hSlotEq
      subst hSlotC
      have hReadR (off : UInt64) (hOff : off.toNat + 8 ≤ PvRecOff.size.toNat) :
          sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + off) =
            byteArrayReadU64 (c.acctOrEmpty receipt.key).data off.toNat := by
        have hOff1 : off.toNat + 8 ≤ (c.acctOrEmpty ((vault :: receipt :: owner :: destTok :: dex ::
            vaultPfl :: vaultAuthPda :: mint :: dexVault :: tokProg ::
            percProg :: rest)[1]'(by simp)).key).data.size := by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hPreFacts.2.1]
          exact hOff
        have h1 := readU64_of_mem_eq (s1 := sClk) (s2 := sPreCpi S cpiH)
          (p := AccountView.dataPtr (S.slots.slotPtr 1) + off) (fun k hk =>
            hMemClk _ (slotDataAddr_ge_stackSp S cpiH (i := 1) (by simp) (off := off.toNat)
              hOff1 k hk |> fun h => by
                simpa [UInt64.ofNat_toNat] using h))
        rw [h1]
        have h2 := readData_u64_sPreCpi S cpiH (i := 1) (by simp) (off := off.toNat) hOff1
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, UInt64.ofNat_toNat] at h2
        exact h2
      let midPure : SolanaM Unit := do
        let unlockSlot ← checkedAdd64
          (← loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) PvRecOff.lastDepositSlot)
          (← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.lockupSlots)
        SolanaM.require (c.slot >= unlockSlot) VErr.lockupActive
        SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 5)) == PflOff.size)
          Err.invalidAccountData
      have hMidPure : PureAll midPure :=
        pureAll_bind (pureAll_loadU64 ..) fun _ =>
          pureAll_bind (pureAll_loadU64 ..) fun _ =>
          pureAll_bind (pureAll_checkedAdd64 ..) fun _ =>
          pureAll_bind (pureAll_require ..) fun _ =>
          pureAll_bind (pureAll_dataLen _) fun _ =>
          pureAll_require ..
      have hAssocMid (k : SolanaM Unit) :
          (midPure >>= fun _ => k) sClk =
            (do
              let unlockSlot ← checkedAdd64
                (← loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) PvRecOff.lastDepositSlot)
                (← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.lockupSlots)
              SolanaM.require (c.slot >= unlockSlot) VErr.lockupActive
              SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 5)) == PflOff.size)
                Err.invalidAccountData
              k) sClk := by
        simp only [midPure, solana_bind_assoc]
      cases hMid : midPure sClk with
      | err e t =>
        have hEqT : t = sClk := hMidPure.err_state _ _ _ hMid
        rw [hEqT] at hMid
        refine ⟨e, sClk, ?_, hTrClk.trans hTr0⟩
        rw [← hAssocMid, bind_err hMid]
      | ok u t =>
        have hEqT : t = sClk := hMidPure.ok_state _ _ _ hMid
        rw [hEqT] at hMid
        rw [← hAssocMid, CheckedDispatch.bind_ok hMid]
        have hLoadPreIm : loadU64 (AccountView.dataPtr (S.slots.slotPtr 5)) PflOff.totalIm sClk =
            .ok (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm)) sClk := rfl
        rw [CheckedDispatch.bind_ok hLoadPreIm]
        have hLoadLastDep : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) PvRecOff.lastDepositSlot sClk =
            .ok (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.lastDepositSlot)) sClk := rfl
        rw [CheckedDispatch.bind_ok hLoadLastDep]
        by_cases hLock2 : (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0 ||
            decide (c.slot > sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.lastDepositSlot))) = true
        · rw [CheckedDispatch.bind_ok (require_succeeds _ _ _ hLock2)]
          have hLoadBurn : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1))
              PvRecOff.pendingWithdrawShares sClk =
              .ok (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares sClk := by
            unfold loadU64
            exact congrArg (fun x => SvmStep.ok x sClk)
              (hReadR PvRecOff.pendingWithdrawShares (by decide))
          rw [CheckedDispatch.bind_ok hLoadBurn]
          rcases hBad with hPend0 | hNotMat | hBadOwn
          · refine ⟨VErr.withdrawNotRequested, sClk, ?_, hTrClk.trans hTr0⟩
            rw [hPend0]
            have hF : (decide ((0 : UInt64) > 0)) = false := rfl
            rw [hF]
            have hReqE : SolanaM.require false VErr.withdrawNotRequested sClk =
                .err VErr.withdrawNotRequested sClk := rfl
            rw [bind_err hReqE]
          · by_cases hPendPos : decide ((readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares > 0) = true
            · rw [CheckedDispatch.bind_ok (require_succeeds _ _ _ hPendPos)]
              have hLoadUnl : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1))
                  PvRecOff.withdrawUnlockSlot sClk =
                  .ok (readReceipt (c.acctOrEmpty receipt.key).data).withdrawUnlockSlot sClk := by
                unfold loadU64
                exact congrArg (fun x => SvmStep.ok x sClk)
                  (hReadR PvRecOff.withdrawUnlockSlot (by decide))
              rw [CheckedDispatch.bind_ok hLoadUnl]
              have hF : decide (c.slot ≥ (readReceipt (c.acctOrEmpty receipt.key).data).withdrawUnlockSlot) = false :=
                Bool.eq_false_iff.mpr fun h =>
                  Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp hNotMat)
                    (UInt64.le_iff_toNat_le.mp (of_decide_eq_true h))
              rw [hF]
              have hReqE : SolanaM.require false VErr.withdrawTimerActive sClk =
                  .err VErr.withdrawTimerActive sClk := rfl
              rw [bind_err hReqE]
              exact ⟨VErr.withdrawTimerActive, sClk, rfl, hTrClk.trans hTr0⟩
            · have hF : decide ((readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares > 0) = false :=
                Bool.eq_false_iff.mpr hPendPos
              rw [hF]
              have hReqE : SolanaM.require false VErr.withdrawNotRequested sClk =
                  .err VErr.withdrawNotRequested sClk := rfl
              rw [bind_err hReqE]
              exact ⟨VErr.withdrawNotRequested, sClk, rfl, hTrClk.trans hTr0⟩
          · exact absurd hPreFacts.2.2 hBadOwn
        · have hF : (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0 ||
              decide (c.slot > sClk.readU64
                (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.lastDepositSlot))) = false :=
            Bool.eq_false_iff.mpr hLock2
          rw [hF]
          have hReqE : SolanaM.require false VErr.lockupActive sClk =
              .err VErr.lockupActive sClk := rfl
          rw [bind_err hReqE]
          exact ⟨VErr.lockupActive, sClk, rfl, hTrClk.trans hTr0⟩

theorem settleMaturedWithdrawRejectsPrematureOrSpoofed_proved :
    SettleMaturedWithdrawRejectsPrematureOrSpoofed := by
  intro c pid vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg
    percProg rest sg ix cpiH ms r0 dt0 S hIx hTag hBad
  obtain ⟨eDef, tDef, hDef, _⟩ := settleMatured_err_before_store S defaultCpiHandler rfl hIx hTag hBad
  have hDef' : PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err eDef tDef := hDef
  exact ⟨settleMatured_err_before_store S cpiH rfl hIx hTag hBad, exec_err_accts hDef'⟩

/-! ### 4. Op 2 (`DepositVault`): Universal Safety & Pre-CPI Rejection -/

private theorem depositVault_peel {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 2)
    {post : SvmState} (hOk : vaultDispatchWith c pid ms sg ix cpiH = .ok () post) :
    ∃ vault receipt depositor depTok dex vaultPfl mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: depositor :: depTok :: dex :: vaultPfl :: mint :: dexVault ::
        tokProg :: percProg :: rest ∧
      let amount := byteArrayReadU64 ix 1
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      (ix.size = 9 ∨ 17 ≤ ix.size) ∧
      depositor.key ∈ sg ∧
      vault.isWritable = true ∧ receipt.isWritable = true ∧
      (c.acctOrEmpty vault.key).owner = pid ∧ v0.magic = MAGIC_PVAULT ∧
      percProg.key = v0.percProg ∧
      dex.key = readVaultDex (c.acctOrEmpty vault.key).data ∧
      (tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId) ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧
      UInt64.ofNat (c.acctOrEmpty receipt.key).data.size = PvRecOff.size ∧
      ((r0.magic = 0 ∧ receipt.key ∈ sg) ∨
        (r0.magic = MAGIC_PVREC ∧ r0.vault = vault.key ∧ r0.owner = depositor.key)) ∧
      0 < amount := by
  have hOp := dispatch_op_eq_cpi S cpiH 2 hIx hTag
  have hRun : handleDepositVault ACC_MEM_LO (sPreCpi S cpiH) = .ok () post :=
    (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).symm.trans hOk
  unfold handleDepositVault at hRun
  rw [CheckedDispatch.bind_ok (parseIxOnly_sPreCpi S cpiH)] at hRun
  obtain ⟨_, s0, hGeReq, hRun⟩ := (bind_ok_iff ..).mp hRun
  have h10 : 10 ≤ ms.length ∧ (ix.size = 9 ∨ 17 ≤ ix.size) ∧ s0 = sPreCpi S cpiH := by
    unfold SolanaM.require at hGeReq
    split at hGeReq
    · rename_i hG
      simp only [Bool.and_eq_true, Bool.or_eq_true, ge_iff_le, beq_iff_eq, decide_eq_true_eq,
        UInt64.le_iff_toNat_le, msLen_toNat_eq S, S.ixLen] at hG
      refine ⟨hG.1, ?_, (SvmStep.ok.inj hGeReq).2.symm⟩
      rcases hG.2 with hEq9 | hGe17
      · exact Or.inl (by
          have := congrArg UInt64.toNat hEq9
          rwa [S.ixLen] at this)
      · exact Or.inr hGe17
    · cases hGeReq
  obtain ⟨h10, hIxLen, rfl⟩ := h10
  have h9 : 9 ≤ ix.size := by omega
  rcases ms with _ | ⟨vault, _ | ⟨receipt, _ | ⟨depositor, _ | ⟨depTok, _ | ⟨dex,
    _ | ⟨vaultPfl, _ | ⟨mint, _ | ⟨dexVault, _ | ⟨tokProg, _ | ⟨percProg, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at h10)
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 0) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 1) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 2) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 3) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 4) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 5) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 6) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 7) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 8) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 0) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 1) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 2) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 3) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 4) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 5) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 6) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 7) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 8) (by simp))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 9) (by simp))] at hRun
  simp only [Nat.reduceAdd] at hRun
  rw [CheckedDispatch.bind_ok (isSigner_sPreCpi S cpiH (i := 2) (by simp))] at hRun
  obtain ⟨hDepSg, hRun⟩ := SvmPeel.bind_require_ok hRun
  rw [CheckedDispatch.bind_ok (isWritable_sPreCpi S cpiH (i := 0) (by simp))] at hRun
  obtain ⟨hWrV, hRun⟩ := SvmPeel.bind_require_ok hRun
  rw [CheckedDispatch.bind_ok (isWritable_sPreCpi S cpiH (i := 1) (by simp))] at hRun
  obtain ⟨hWrR, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨⟨⟩, sPv, hPvOk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hVOwn, hVSzRaw, hVMagRaw, rfl⟩ := checkPvVault_ok_iff.mp hPvOk
  have hVSz : UInt64.ofNat (c.acctOrEmpty vault.key).data.size = PvOff.size := by
    have h0 := dataLen_sPreCpi S cpiH (i := 0) (by simp)
    unfold AccountView.dataLen rawLoadU64 at h0
    have h1 := (SvmStep.ok.inj h0).1
    simp only [List.getElem_cons_zero] at h1
    exact h1.symm.trans hVSzRaw
  have hVSzNat : (c.acctOrEmpty vault.key).data.size = PvOff.size.toNat := by
    have := congrArg UInt64.toNat hVSz
    have hSz0 := acctSize_toNat_eq S (i := 0) (by simp)
    simp only [List.getElem_cons_zero] at hSz0
    rw [hSz0] at this
    exact this
  obtain ⟨hPerc, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  dsimp only at hRun
  obtain ⟨hDex, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  obtain ⟨⟨⟩, sTok, hTokOk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hTokProg, rfl⟩ := checkSplTokenProg_ok_iff.mp hTokOk
  obtain ⟨hAmtPos, hRun⟩ := SvmPeel.bind_require_ok (by
    change (SolanaM.require ((sPreCpi S cpiH).readU64 _ > 0) _ >>= _) _ = _ at hRun
    exact hRun)
  dsimp only at hRun
  obtain ⟨hROwnP, hRun⟩ := SvmPeel.bind_require_ok (by
    rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
    exact hRun)
  rw [CheckedDispatch.bind_ok (dataLen_sPreCpi S cpiH (i := 1) (by simp))] at hRun
  obtain ⟨hRSz, hRun⟩ := SvmPeel.bind_require_ok hRun
  have hRSzNat : (c.acctOrEmpty receipt.key).data.size = PvRecOff.size.toNat := by
    have := congrArg UInt64.toNat (beq_iff_eq.mp hRSz)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    have hSz1 := acctSize_toNat_eq S (i := 1) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hSz1
    rwa [hSz1] at this
  have hRMagEq : (sPreCpi S cpiH).readU32 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.magic) =
      (readReceipt (c.acctOrEmpty receipt.key).data).magic := by
    have h0 := readData_u32_sPreCpi S cpiH (i := 1) (by simp) (off := PvRecOff.magic.toNat)
      (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hRSzNat]
        decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
    simpa [readReceipt, PvRecOff.magic, u64_add_0] using h0
  have hRecBranch :
      ((readReceipt (c.acctOrEmpty receipt.key).data).magic = 0 ∧ receipt.key ∈ sg) ∨
      ((readReceipt (c.acctOrEmpty receipt.key).data).magic = MAGIC_PVREC ∧
        (readReceipt (c.acctOrEmpty receipt.key).data).vault = vault.key ∧
        (readReceipt (c.acctOrEmpty receipt.key).data).owner = depositor.key) := by
    obtain ⟨rMagic, _, hLoadM, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hLoadM
    rw [hRMagEq] at hRun
    split at hRun
    · rename_i hZ
      rw [CheckedDispatch.bind_ok (isSigner_sPreCpi S cpiH (i := 1) (by simp))] at hRun
      obtain ⟨hRSg, _⟩ := SvmPeel.bind_require_ok hRun
      exact Or.inl ⟨beq_iff_eq.mp hZ, List.contains_iff_mem.mp hRSg⟩
    · obtain ⟨hRMag, hRun⟩ := SvmPeel.bind_require_ok hRun
      obtain ⟨hRVault, hRun⟩ := SvmPeel.bind_require_ok (by
        rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
        exact hRun)
      obtain ⟨hROwn, _⟩ := SvmPeel.bind_require_ok (by
        rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hRun
        exact hRun)
      have hRV' : (readReceipt (c.acctOrEmpty receipt.key).data).vault = vault.key := by
        have h1 := readData_pubkey_sPreCpi S cpiH (i := 1) (by simp) (off := PvRecOff.vault.toNat) (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hRSzNat]
          decide)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
        rw [show AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.vault =
            AccountView.dataPtr (S.slots.slotPtr 1) + UInt64.ofNat PvRecOff.vault.toNat from rfl, h1,
          readPubkey_key_sPreCpi S cpiH (i := 0) (by simp)] at hRVault
        exact beq_iff_eq.mp hRVault
      have hRO' : (readReceipt (c.acctOrEmpty receipt.key).data).owner = depositor.key := by
        have h1 := readData_pubkey_sPreCpi S cpiH (i := 1) (by simp) (off := PvRecOff.owner.toNat) (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hRSzNat]
          decide)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
        rw [show AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.owner =
            AccountView.dataPtr (S.slots.slotPtr 1) + UInt64.ofNat PvRecOff.owner.toNat from rfl, h1,
          readPubkey_key_sPreCpi S cpiH (i := 2) (by simp)] at hROwn
        exact beq_iff_eq.mp hROwn
      exact Or.inr ⟨beq_iff_eq.mp hRMag, hRV', hRO'⟩
  have hWrV' : vault.isWritable = true := isWritable_of_metaIsWritable S.keys (i := ⟨0, by simp⟩) hWrV
  have hWrR' : receipt.isWritable = true := isWritable_of_metaIsWritable S.keys (i := ⟨1, by simp⟩) hWrR
  have hVOwn' : (c.acctOrEmpty vault.key).owner = pid := by
    rw [readPubkey_owner_sPreCpi S cpiH (i := 0) (by simp), readPubkey_prog_sPreCpi S cpiH] at hVOwn
    exact hVOwn
  have hVMag' : (readVault (c.acctOrEmpty vault.key).data).magic = MAGIC_PVAULT := by
    have hR0 := readData_u32_sPreCpi S cpiH (i := 0) (by simp) (off := PvOff.magic.toNat) (by
      simp only [List.getElem_cons_zero]
      rw [hVSzNat]
      decide)
    simp only [List.getElem_cons_zero] at hR0
    simpa [readVault, PvOff.magic, u64_add_0] using hVMagRaw.symm.trans hR0 |>.symm
  have hPerc' : percProg.key = (readVault (c.acctOrEmpty vault.key).data).percProg := by
    have h0 := readData_pubkey_sPreCpi S cpiH (i := 0) (by simp) (off := PvOff.percProg.toNat) (by
      simp only [List.getElem_cons_zero]
      rw [hVSzNat]
      decide)
    simp only [List.getElem_cons_zero] at h0
    rw [readPubkey_key_sPreCpi S cpiH (i := 9) (by simp),
      show AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.percProg =
        AccountView.dataPtr (S.slots.slotPtr 0) + UInt64.ofNat PvOff.percProg.toNat from rfl, h0] at hPerc
    exact beq_iff_eq.mp hPerc
  have hDex' : dex.key = readVaultDex (c.acctOrEmpty vault.key).data := by
    have h0 := readData_pubkey_sPreCpi S cpiH (i := 0) (by simp) (off := PvOff.dex.toNat) (by
      simp only [List.getElem_cons_zero]
      rw [hVSzNat]
      decide)
    simp only [List.getElem_cons_zero] at h0
    rw [readPubkey_key_sPreCpi S cpiH (i := 4) (by simp),
      show AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.dex =
        AccountView.dataPtr (S.slots.slotPtr 0) + UInt64.ofNat PvOff.dex.toNat from rfl, h0] at hDex
    exact beq_iff_eq.mp hDex
  have hTokProg' : tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId := by
    rwa [readPubkey_key_sPreCpi S cpiH (i := 8) (by simp)] at hTokProg
  have hROwnP' : (c.acctOrEmpty receipt.key).owner = pid := by
    rw [readPubkey_owner_sPreCpi S cpiH (i := 1) (by simp), readPubkey_prog_sPreCpi S cpiH] at hROwnP
    exact beq_iff_eq.mp hROwnP
  have hAmtPos' : 0 < byteArrayReadU64 ix 1 := by
    have hIx1 := ixU64_sPreCpi S cpiH (off := 1) (by
      change 1 + 8 ≤ ix.size
      omega)
    rw [hIx1] at hAmtPos
    exact of_decide_eq_true hAmtPos
  refine ⟨vault, receipt, depositor, depTok, dex, vaultPfl, mint, dexVault, tokProg, percProg,
    rest, rfl, hIxLen, List.contains_iff_mem.mp hDepSg, hWrV', hWrR', hVOwn', hVMag', hPerc', hDex',
    hTokProg', hROwnP', beq_iff_eq.mp hRSz, hRecBranch, hAmtPos'⟩

theorem depositVaultSafetyAndAuth_proved : DepositVaultSafetyAndAuth :=
  fun _ _ _ _ _ _ _ S hIx hTag hOk => depositVault_peel S _ hIx hTag hOk

private theorem depositVault_err_exact {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {vault receipt depositor depTok dex vaultPfl mint dexVault tokProg percProg : TxAccMeta}
    {rest : List TxAccMeta}
    (hMs : ms = vault :: receipt :: depositor :: depTok :: dex :: vaultPfl :: mint :: dexVault ::
      tokProg :: percProg :: rest)
    (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 2)
    (hBad : depositor.key ∉ sg ∨
      ((ix.size = 9 ∨ 17 ≤ ix.size) ∧ byteArrayReadU64 ix 1 = 0) ∨
      ((readReceipt (c.acctOrEmpty receipt.key).data).magic = 0 ∧ receipt.key ∉ sg)) :
    ∃ e, vaultDispatchWith c pid ms sg ix cpiH = .err e (sPreCpi S cpiH) := by
  subst hMs
  have hOp := dispatch_op_eq_cpi S cpiH 2 hIx hTag
  change ∃ e, PercolatorVault.dispatch ACC_MEM_LO (sPreCpi S cpiH) = .err e (sPreCpi S cpiH)
  rw [TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp]
  change ∃ e, handleDepositVault ACC_MEM_LO (sPreCpi S cpiH) = .err e (sPreCpi S cpiH)
  unfold handleDepositVault
  rw [CheckedDispatch.bind_ok (parseIxOnly_sPreCpi S cpiH)]
  dsimp only
  by_cases hLenOk : (decide (UInt64.ofNat (vault :: receipt :: depositor :: depTok :: dex :: vaultPfl ::
      mint :: dexVault :: tokProg :: percProg :: rest).length ≥ 10) &&
      ((TxBuilderAuto.ixSlice S.slots).len == 9 || decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 17))) = true
  · rw [CheckedDispatch.bind_ok (require_succeeds _ _ _ hLenOk)]
    rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 0) (by simp))]
    rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 1) (by simp))]
    rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 2) (by simp))]
    rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 3) (by simp))]
    rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 4) (by simp))]
    rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 5) (by simp))]
    rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 6) (by simp))]
    rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 7) (by simp))]
    rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 8) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 0) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 1) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 2) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 3) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 4) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 5) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 6) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 7) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 8) (by simp))]
    rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 9) (by simp))]
    simp only [Nat.reduceAdd]
    let midP1 : SolanaM Unit := do
      SolanaM.require (← AccountView.isSigner (S.slots.slotPtr 2)) Err.missingRequiredSignature
      SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 0)) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 1)) Err.invalidAccountData
      checkPvVault (S.slots.slotPtr 0) S.slots.progIdPtr
      let vData := AccountView.dataPtr (S.slots.slotPtr 0)
      SolanaM.require (← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 9))
        (vData + PvOff.percProg)) VErr.progMismatch
      SolanaM.require (← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 4))
        (vData + PvOff.dex)) PErr.dexMismatch
      checkSplTokenProg (S.slots.slotPtr 8)
    have hMidP1 : PureAll midP1 := by
      refine pureAll_bind (pureAll_isSigner _) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
        pureAll_bind (pureAll_isWritable _) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
        pureAll_bind (pureAll_isWritable _) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
        pureAll_bind (pureAll_checkPvVault ..) fun _ =>
        pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
        pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
        pureAll_checkSplTokenProg _
    have hAssocMid1 (k : SolanaM Unit) :
        (midP1 >>= fun _ => k) (sPreCpi S cpiH) =
          (do
            SolanaM.require (← AccountView.isSigner (S.slots.slotPtr 2)) Err.missingRequiredSignature
            SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 0)) Err.invalidAccountData
            SolanaM.require (← AccountView.isWritable (S.slots.slotPtr 1)) Err.invalidAccountData
            checkPvVault (S.slots.slotPtr 0) S.slots.progIdPtr
            let vData := AccountView.dataPtr (S.slots.slotPtr 0)
            SolanaM.require (← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 9))
              (vData + PvOff.percProg)) VErr.progMismatch
            SolanaM.require (← pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 4))
              (vData + PvOff.dex)) PErr.dexMismatch
            checkSplTokenProg (S.slots.slotPtr 8)
            k) (sPreCpi S cpiH) := by
      simp only [midP1, solana_bind_assoc]
    cases hM1 : midP1 (sPreCpi S cpiH) with
    | err eM tM =>
      have hTM := hMidP1.err_state _ _ _ hM1
      subst hTM
      refine ⟨eM, ?_⟩
      rw [← hAssocMid1, bind_err hM1]
    | ok u tM =>
      have hTM := hMidP1.ok_state _ _ _ hM1
      subst hTM
      have h9 : 9 ≤ ix.size := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, ge_iff_le, beq_iff_eq, decide_eq_true_eq,
          UInt64.le_iff_toNat_le, msLen_toNat_eq S, S.ixLen] at hLenOk
        rcases hLenOk.2 with hEq9 | hGe17
        · have := congrArg UInt64.toNat hEq9
          rw [S.ixLen] at this
          change ix.size = 9 at this
          omega
        · change 17 ≤ ix.size at hGe17
          omega
      have hDepSg : sg.contains depositor.key = true := by
        have hM := hM1
        unfold midP1 at hM
        rw [CheckedDispatch.bind_ok (isSigner_sPreCpi S cpiH (i := 2) (by simp))] at hM
        exact (SvmPeel.bind_require_ok hM).1
      rw [← hAssocMid1, CheckedDispatch.bind_ok hM1]
      have hLoadAmt : loadU64 (TxBuilderAuto.ixSlice S.slots).ptr 1 (sPreCpi S cpiH) =
          .ok (byteArrayReadU64 ix 1) (sPreCpi S cpiH) := by
        unfold loadU64
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH))
          (ixU64_sPreCpi S cpiH (off := 1) (by
            change 1 + 8 ≤ ix.size
            omega))
      rw [CheckedDispatch.bind_ok hLoadAmt]
      let midP2 : SolanaM Unit := do
        SolanaM.require (byteArrayReadU64 ix 1 > 0) PErr.invalidParams
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 1))
          S.slots.progIdPtr) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 1)) == PvRecOff.size)
          Err.invalidAccountData
      have hMidP2 : PureAll midP2 :=
        pureAll_bind (pureAll_require ..) fun _ =>
          pureAll_bind (pureAll_pubkeyEq ..) fun _ => pureAll_bind (pureAll_require ..) fun _ =>
          pureAll_bind (pureAll_dataLen _) fun _ => pureAll_require ..
      have hAssocMid2 (k : SolanaM Unit) :
          (midP2 >>= fun _ => k) (sPreCpi S cpiH) =
            (do
              SolanaM.require (byteArrayReadU64 ix 1 > 0) PErr.invalidParams
              SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 1))
                S.slots.progIdPtr) Err.illegalOwner
              SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 1)) == PvRecOff.size)
                Err.invalidAccountData
              k) (sPreCpi S cpiH) := by
        simp only [midP2, solana_bind_assoc]
      cases hM2 : midP2 (sPreCpi S cpiH) with
      | err eM2 tM2 =>
        have hTM2 := hMidP2.err_state _ _ _ hM2
        subst hTM2
        refine ⟨eM2, ?_⟩
        rw [← hAssocMid2, bind_err hM2]
      | ok u2 tM2 =>
        have hTM2 := hMidP2.ok_state _ _ _ hM2
        subst hTM2
        have hM20 := hM2
        unfold midP2 at hM2
        obtain ⟨hAmtPos, hM2⟩ := SvmPeel.bind_require_ok hM2
        obtain ⟨_, hM2⟩ := SvmPeel.bind_require_ok (by
          rw [CheckedDispatch.bind_ok (pubkeyEq_run ..)] at hM2
          exact hM2)
        rw [CheckedDispatch.bind_ok (dataLen_sPreCpi S cpiH (i := 1) (by simp))] at hM2
        have hRSz : (UInt64.ofNat (c.acctOrEmpty receipt.key).data.size == PvRecOff.size) = true := by
          unfold SolanaM.require at hM2
          split at hM2
          · assumption
          · cases hM2
        have hRSzNat : (c.acctOrEmpty receipt.key).data.size = PvRecOff.size.toNat := by
          have := congrArg UInt64.toNat (beq_iff_eq.mp hRSz)
          have hSz1 := acctSize_toNat_eq S (i := 1) (by simp)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hSz1
          rwa [hSz1] at this
        rcases hBad with hNoSg | ⟨_, hAmt0⟩ | ⟨hMag0, hNoRSg⟩
        · exact absurd (List.contains_iff_mem.mp hDepSg) hNoSg
        · exfalso
          rw [hAmt0] at hAmtPos
          exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPos))
        · refine ⟨Err.missingRequiredSignature, ?_⟩
          rw [← hAssocMid2, CheckedDispatch.bind_ok hM20]
          have hRMagEq : (sPreCpi S cpiH).readU32
              (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.magic) = 0 := by
            have h0 := readData_u32_sPreCpi S cpiH (i := 1) (by simp) (off := PvRecOff.magic.toNat)
              (by
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hRSzNat]
                decide)
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
            have h0' : (sPreCpi S cpiH).readU32
                (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.magic) =
                (readReceipt (c.acctOrEmpty receipt.key).data).magic := by
              simpa [readReceipt, PvRecOff.magic, u64_add_0] using h0
            exact h0'.trans hMag0
          have hLM : loadU32 (AccountView.dataPtr (S.slots.slotPtr 1)) PvRecOff.magic (sPreCpi S cpiH) =
              .ok 0 (sPreCpi S cpiH) := by
            unfold loadU32
            exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) hRMagEq
          rw [CheckedDispatch.bind_ok hLM]
          have hZ0 : ((0 : UInt32) == 0) = true := rfl
          simp only [hZ0, ↓reduceIte]
          rw [CheckedDispatch.bind_ok (isSigner_sPreCpi S cpiH (i := 1) (by simp))]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hF : sg.contains receipt.key = false :=
            Bool.eq_false_iff.mpr fun hC => hNoRSg (List.contains_iff_mem.mp hC)
          rw [hF]
          have hReqE : SolanaM.require false Err.missingRequiredSignature (sPreCpi S cpiH) =
              .err Err.missingRequiredSignature (sPreCpi S cpiH) := rfl
          rw [bind_err hReqE]
  · have hF : (decide (UInt64.ofNat (vault :: receipt :: depositor :: depTok :: dex :: vaultPfl ::
        mint :: dexVault :: tokProg :: percProg :: rest).length ≥ 10) &&
        ((TxBuilderAuto.ixSlice S.slots).len == 9 || decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 17))) = false :=
      Bool.eq_false_iff.mpr hLenOk
    rw [hF]
    have hReqE : SolanaM.require false Err.invalidInstructionData (sPreCpi S cpiH) =
        .err Err.invalidInstructionData (sPreCpi S cpiH) := rfl
    rw [bind_err hReqE]
    exact ⟨Err.invalidInstructionData, rfl⟩

theorem depositVaultRejectsUnsignedOrZero_proved : DepositVaultRejectsUnsignedOrZero := by
  intro c pid vault receipt depositor depTok dex vaultPfl mint dexVault tokProg percProg
    rest sg ix cpiH ms r0 S hIx hTag hBad
  obtain ⟨eDef, hDef⟩ := depositVault_err_exact S defaultCpiHandler rfl hIx hTag hBad
  have hDef' : PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .err eDef (serializeTx c ms sg ix pid) := hDef
  exact ⟨depositVault_err_exact S cpiH rfl hIx hTag hBad, exec_err_accts hDef'⟩

end Percolator.Vault.Proofs.Cpi
