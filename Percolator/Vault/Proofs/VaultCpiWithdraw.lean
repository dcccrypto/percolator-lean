import Percolator.Vault.Audit.VaultCpi
import Percolator.Vault.Abi.Vault
import Percolator.Verify.PromiseVaultPayFwd
import Percolator.Verify.PromiseCoreCranksFwd
import Percolator.Verify.TypedCertifiedPercolatorVault
import LeanSVM.Verify.WitnessAuto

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

/-! ### 1. Shared Low-Level Helpers (`sPreCpi`, Slot Header & Data Readbacks, `getClockSlot`) -/

def sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) : SvmState :=
  { S.slots.sPre with cpiHandler := cpiH }

theorem msLen_toNat_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    (UInt64.ofNat ms.length).toNat = ms.length := by
  have hC := S.count
  have hMod : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt hC (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMod]

theorem ixLen_toNat_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    (UInt64.ofNat ix.size).toNat = ix.size := by
  have hP := S.packet
  have hMod : ix.size < 2 ^ 64 := Nat.lt_of_le_of_lt hP (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMod]

theorem acctSize_toNat_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {i : Nat} (hi : i < ms.length) :
    (UInt64.ofNat (c.acctOrEmpty (ms[i]'hi).key).data.size).toNat =
      (c.acctOrEmpty (ms[i]'hi).key).data.size := by
  have hSz := S.sizes (ms[i]'hi) (List.getElem_mem hi)
  have hMod : (c.acctOrEmpty (ms[i]'hi).key).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt hSz (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMod]

theorem parseIxOnly_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) :
    LeanSVM.Input.parseIxOnly ACC_MEM_LO (sPreCpi S cpiH) =
      .ok (UInt64.ofNat ms.length, S.slots.slotPtr 0,
        TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) (sPreCpi S cpiH) := by
  have hv := validSerializedInput_of_mem_eq (s1 := S.slots.sPre) (s2 := sPreCpi S cpiH)
    rfl S.slots.validInput
  have hInj := SvmStep.ok.inj
    (S.slots.validInput.parseIxOnly_valid.symm.trans (TxBuilderAuto.parseIxOnly_ok S.slots))
  exact hInj.1 ▸ hv.parseIxOnly_valid

theorem dispatch_op_eq_cpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (op : UInt8) (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = op) :
    OpcodeInput op ACC_MEM_LO (sPreCpi S cpiH) :=
  ⟨_, _, _, _, parseIxOnly_sPreCpi S cpiH, S.ixLen ▸ hIx,
    (u64_add_0 _ ▸ S.ixByte 0 hIx).trans hTag⟩

theorem exec_err_accts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {e : UInt64} {st : SvmState}
    (hErr : PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e st) :
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts := by
  simp [vaultOk, runVault, Contract.succeeded, executeChainTxn, hErr]

theorem isWritable_of_metaIsWritable {ms : List TxAccMeta}
    (hNodup : (ms.map TxAccMeta.key).Nodup) {i : Fin ms.length}
    (hWr : metaIsWritable ms (ms[i.val]).key = true) :
    (ms[i.val]).isWritable = true := by
  induction ms with
  | nil => exact Fin.elim0 i
  | cons m rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    cases i with
    | mk idx hlt =>
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero, metaIsWritable, List.any_cons, Bool.or_eq_true,
          Bool.and_eq_true, beq_self_eq_true, true_and] at hWr
        rcases hWr with hM | hRest
        · exact hM
        · obtain ⟨m', hm', hEq⟩ := List.any_eq_true.mp hRest
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          exact False.elim (hNodup.1 (List.mem_map.mpr ⟨m', hm', hEq.1⟩))
      | succ j =>
        simp only [List.getElem_cons_succ, metaIsWritable, List.any_cons, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq] at hWr
        rcases hWr with ⟨hEq, _⟩ | hRest
        · exact False.elim (hNodup.1 (List.mem_map.mpr ⟨rest[j]'(Nat.lt_of_succ_lt_succ hlt),
            List.getElem_mem _, hEq.symm⟩))
        · exact ih hNodup.2 (i := ⟨j, Nat.lt_of_succ_lt_succ hlt⟩) hRest

theorem bind_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState}
    {e : UInt64} (h : m s = .err e t) : (m >>= f) s = .err e t := by
  change (match m s with | .ok a s' => f a s' | .err e s' => .err e s') = _
  rw [h]

theorem step_ok_of_succeeded {step : SvmStep Unit} (h : Contract.succeeded step = true) :
    ∃ post, step = .ok () post := by
  cases step with
  | ok u post => exact ⟨post, rfl⟩
  | err e post => cases h

theorem getClockSlot_ok_facts {s t : SvmState} {v : UInt64}
    (hSp : 40 ≤ s.stackSp.toNat)
    (h : PercolatorVault.getClockSlot s = .ok v t) :
    v = s.slot ∧ t.cpiTrace = s.cpiTrace ∧
    ∀ p : Ptr, s.stackSp.toNat ≤ p.toNat → t.mem p = s.mem p := by
  unfold PercolatorVault.getClockSlot at h
  obtain ⟨buf, s1, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hReq, hLoad⟩ := (bind_ok_iff ..).mp h
  unfold stackAlloc rawStackAlloc at hAlloc
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAlloc
  have hBufEq : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := rfl
  rw [hBufEq] at hClk hLoad
  have hBufLe : (s.stackSp - 40).toNat + 40 = s.stackSp.toNat := by
    have hGe : (40 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr hSp
    rw [UInt64.toNat_sub_of_le s.stackSp 40 hGe]
    have h40 : (40 : UInt64).toNat = 40 := rfl
    omega
  have hRc0 : rc = 0 ∧ s2 = s3 := by
    unfold SolanaM.require at hReq
    split at hReq
    · rename_i hEq0
      exact ⟨beq_iff_eq.mp hEq0, (SvmStep.ok.inj hReq).2⟩
    · cases hReq
  obtain ⟨rfl, rfl⟩ := hRc0
  have hC : s2.cpiTrace = s.cpiTrace ∧ s2.readU64 (s.stackSp - 40) = s.slot ∧
      ∀ p : Ptr, (s.stackSp - 40).toNat + 40 ≤ p.toNat → s2.mem p = s.mem p := by
    unfold sysGetClock at hClk
    split at hClk
    · cases hClk
    · split at hClk
      · cases hClk
      · obtain ⟨_, rfl⟩ := SvmStep.ok.inj hClk
        have hNoWrap : (s.stackSp - 40).toNat + 40 < 2 ^ 64 := by
          have := s.stackSp.toNat_lt
          omega
        have hWDisj (st : SvmState) (k : UInt64) (hk : k.toNat ≤ 32) (val : UInt64)
            (p : Ptr) (hp : (s.stackSp - 40).toNat + 40 ≤ p.toNat) :
            (st.writeU64 ((s.stackSp - 40) + k) val).mem p = st.mem p :=
          SplTokenSpecs.writeU64_mem_outside_buf st (s.stackSp - 40) k val p 40
            (by omega) (by omega) (fun hin => by
              unfold inSpanNat at hin
              omega)
        have hW (p : Ptr) (hp : (s.stackSp - 40).toNat + 40 ≤ p.toNat) :
            (((((({ s with stackSp := s.stackSp - 40 } : SvmState).writeU64 (s.stackSp - 40) s.slot).writeU64
              ((s.stackSp - 40) + 8) s.epochStartTimestamp).writeU64 ((s.stackSp - 40) + 16) s.epoch).writeU64
              ((s.stackSp - 40) + 24) s.leaderScheduleEpoch).writeU64
              ((s.stackSp - 40) + 32) s.unixTimestamp).mem p = s.mem p := by
          rw [hWDisj _ 32 (by decide) _ p hp, hWDisj _ 24 (by decide) _ p hp,
            hWDisj _ 16 (by decide) _ p hp, hWDisj _ 8 (by decide) _ p hp]
          have h0 := hWDisj { s with stackSp := s.stackSp - 40 } 0 (by decide) s.slot p hp
          simpa [u64_add_0] using h0
        have hRDisj (st : SvmState) (k : UInt64) (hk : 8 ≤ k.toNat) (hk2 : k.toNat ≤ 32) (val : UInt64) :
            (st.writeU64 ((s.stackSp - 40) + k) val).readU64 (s.stackSp - 40) =
              st.readU64 (s.stackSp - 40) := by
          have h8 : (8 : UInt64).toNat = 8 := rfl
          apply SvmState.readU64_writeU64_disjoint
          · right
            rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]
            omega
          · rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by omega)]
            have hMax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
            omega
          · rw [UInt64.le_iff_toNat_le]
            have hMax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
            omega
        have hR : (((((({ s with stackSp := s.stackSp - 40 } : SvmState).writeU64 (s.stackSp - 40) s.slot).writeU64
            ((s.stackSp - 40) + 8) s.epochStartTimestamp).writeU64 ((s.stackSp - 40) + 16) s.epoch).writeU64
            ((s.stackSp - 40) + 24) s.leaderScheduleEpoch).writeU64
            ((s.stackSp - 40) + 32) s.unixTimestamp).readU64 (s.stackSp - 40) = s.slot := by
          rw [hRDisj _ 32 (by decide) (by decide), hRDisj _ 24 (by decide) (by decide),
            hRDisj _ 16 (by decide) (by decide), hRDisj _ 8 (by decide) (by decide),
            SvmState.readU64_writeU64_same]
        exact ⟨rfl, hR, hW⟩
  unfold loadU64 at hLoad
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hLoad
  exact ⟨by
      rw [u64_add_0]
      exact hC.2.1,
    hC.1, fun p hp => hC.2.2 p (by omega)⟩

theorem getClockSlot_err_trace {s t : SvmState} {e : UInt64}
    (h : PercolatorVault.getClockSlot s = .err e t) : t.cpiTrace = s.cpiTrace := by
  unfold PercolatorVault.getClockSlot at h
  obtain ⟨buf, s1, hA⟩ : ∃ buf s1, stackAlloc 40 s = .ok buf s1 ∧ s1.cpiTrace = s.cpiTrace :=
    ⟨_, _, rfl, rfl⟩
  rw [CheckedDispatch.bind_ok hA.1] at h
  cases hC : sysGetClock buf s1 with
  | err e2 t2 =>
    rw [bind_err hC] at h
    obtain ⟨_, rfl⟩ := SvmStep.err.inj h
    unfold sysGetClock at hC
    split at hC
    · cases hC
    · split at hC
      · exact (congrArg SvmState.cpiTrace (SvmStep.err.inj hC).2.symm).trans hA.2
      · cases hC
  | ok rc s2 =>
    rw [CheckedDispatch.bind_ok hC] at h
    have hT2 : s2.cpiTrace = s1.cpiTrace := by
      unfold sysGetClock at hC
      split at hC
      · exact congrArg SvmState.cpiTrace (SvmStep.ok.inj hC).2.symm
      · split at hC
        · cases hC
        · obtain ⟨_, rfl⟩ := SvmStep.ok.inj hC
          rfl
    cases hReq : SolanaM.require (rc == 0) rc s2 with
    | err e3 t3 =>
      rw [bind_err hReq] at h
      obtain ⟨_, rfl⟩ := SvmStep.err.inj h
      unfold SolanaM.require at hReq
      split at hReq
      · cases hReq
      · exact (congrArg SvmState.cpiTrace (SvmStep.err.inj hReq).2.symm).trans (hT2.trans hA.2)
    | ok u s3 =>
      rw [CheckedDispatch.bind_ok hReq] at h
      unfold loadU64 at h
      cases h

theorem withdrawClock_slot_ok {n : UInt64} {vault vaultPfl percProg cur : UInt64}
    {s t : SvmState} (hSp : 40 ≤ s.stackSp.toNat)
    (h : PercolatorVault.withdrawClock n vault vaultPfl percProg s = .ok cur t) :
    cur = s.slot := by
  unfold PercolatorVault.withdrawClock at h
  obtain ⟨cur0, c1, hClk, hRest⟩ := (bind_ok_iff ..).mp h
  have hCur0 := (getClockSlot_ok_facts hSp hClk).1
  obtain ⟨preIm, _, _, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨nMkts0, _, _, hRest⟩ := (bind_ok_iff ..).mp hRest
  have hTail : ∀ {mktStart : UInt64} {st0 : SvmState},
      (do
        let mCtx ← stackAlloc 24
        storeU64 mCtx 0 mktStart
        storeU64 mCtx 8 (AccountView.keyPtr percProg)
        storeU64 mCtx 16 nMkts0
        let loadedCount ← loadU64 mCtx 16
        SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
        let nMkts := if preIm == 0 then n - 11 else loadedCount
        SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
        let _ ← loadFreshPvNav (AccountView.dataPtr vault) vaultPfl percProg mCtx cur0
        pvCheckDepositSpotAligned (AccountView.dataPtr vault) vaultPfl percProg mCtx true
        pure cur0) st0 = .ok cur t → cur = cur0 := by
    intro _ _ hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hT
    rfl
  split at hRest
  · obtain ⟨_, _, _, hRest⟩ := (bind_ok_iff ..).mp hRest
    exact (hTail hRest).trans hCur0
  · obtain ⟨_, _, _, hRest⟩ := (bind_ok_iff ..).mp hRest
    exact (hTail hRest).trans hCur0

theorem readPubkey_of_mem_eq {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    readPubkey s1 p = readPubkey s2 p := by
  unfold readPubkey SvmState.readU64 SvmState.readU32
  simp only [h]

theorem nextCursor_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) :
    AccountView.nextCursor (S.slots.slotPtr i) (sPreCpi S cpiH) =
      .ok (S.slots.slotPtr (i + 1)) (sPreCpi S cpiH) := by
  have h := (TxBuilderAuto.nextCursor_chain_ok (b := S.slots)).1 i hi
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h ⊢
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h ⊢
  have hB : (sPreCpi S cpiH).readU8 (S.slots.slotPtr i) = S.slots.sPre.readU8 (S.slots.slotPtr i) := rfl
  rw [hB]
  split at h
  · rename_i hCond
    rw [ite_eq_left hCond]
    exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1
  · rename_i hCond
    rw [ite_eq_right hCond]
    exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1

theorem requireNonDup_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) :
    PercolatorVault.requireNonDup (S.slots.slotPtr i) (sPreCpi S cpiH) =
      .ok () (sPreCpi S cpiH) := by
  obtain ⟨_, _, hNd, _, _, _, _, _, _, _⟩ := S.slots.slot_info (i := ⟨i, hi⟩) (S.nonDup ⟨i, hi⟩)
  unfold PercolatorVault.requireNonDup
  change SolanaM.require ((sPreCpi S cpiH).readU8 (S.slots.slotPtr i) == ABI.nonDupMarker) _ _ = _
  have hByte : (sPreCpi S cpiH).readU8 (S.slots.slotPtr i) = ABI.nonDupMarker := hNd
  rw [hByte]
  rfl

theorem isSigner_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) :
    AccountView.isSigner (S.slots.slotPtr i) (sPreCpi S cpiH) =
      .ok (sg.contains (ms[i]'hi).key) (sPreCpi S cpiH) := by
  have h := (TxBuilderAuto.slotHeader (b := S.slots) (i := ⟨i, hi⟩) (S.nonDup ⟨i, hi⟩)).isSigner
  unfold AccountView.isSigner at h ⊢
  change SvmStep.ok _ (sPreCpi S cpiH) = _
  exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1

theorem isWritable_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) :
    AccountView.isWritable (S.slots.slotPtr i) (sPreCpi S cpiH) =
      .ok (metaIsWritable ms (ms[i]'hi).key) (sPreCpi S cpiH) := by
  have h := (TxBuilderAuto.slotHeader (b := S.slots) (i := ⟨i, hi⟩) (S.nonDup ⟨i, hi⟩)).isWritable
  unfold AccountView.isWritable at h ⊢
  change SvmStep.ok _ (sPreCpi S cpiH) = _
  exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1

theorem dataLen_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) :
    AccountView.dataLen (S.slots.slotPtr i) (sPreCpi S cpiH) =
      .ok (UInt64.ofNat (c.acctOrEmpty (ms[i]'hi).key).data.size) (sPreCpi S cpiH) := by
  have h := (TxBuilderAuto.slotHeader (b := S.slots) (i := ⟨i, hi⟩) (S.nonDup ⟨i, hi⟩)).dataLen
  unfold AccountView.dataLen rawLoadU64 at h ⊢
  change SvmStep.ok _ (sPreCpi S cpiH) = _
  exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1

theorem readPubkey_key_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) :
    readPubkey (sPreCpi S cpiH) (AccountView.keyPtr (S.slots.slotPtr i)) = (ms[i]'hi).key := by
  rw [readPubkey_of_mem_eq (s1 := sPreCpi S cpiH) (s2 := S.slots.sPre) rfl]
  exact (TxBuilderAuto.slotHeader (b := S.slots) (i := ⟨i, hi⟩) (S.nonDup ⟨i, hi⟩)).key

theorem readPubkey_owner_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) :
    readPubkey (sPreCpi S cpiH) (AccountView.ownerPtr (S.slots.slotPtr i)) =
      (c.acctOrEmpty (ms[i]'hi).key).owner := by
  rw [readPubkey_of_mem_eq (s1 := sPreCpi S cpiH) (s2 := S.slots.sPre) rfl]
  exact (TxBuilderAuto.slotHeader (b := S.slots) (i := ⟨i, hi⟩) (S.nonDup ⟨i, hi⟩)).owner

theorem readPubkey_prog_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) :
    readPubkey (sPreCpi S cpiH) S.slots.progIdPtr = pid := by
  rw [readPubkey_of_mem_eq (s1 := sPreCpi S cpiH) (s2 := S.slots.sPre) rfl]
  exact S.progIdRead

theorem readData_byte_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) {off : Nat}
    (hOff : off < (c.acctOrEmpty (ms[i]'hi).key).data.size) :
    (sPreCpi S cpiH).readU8 (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hData⟩ := S.slots.slot_info (i := ⟨i, hi⟩) (S.nonDup ⟨i, hi⟩)
  exact hData off hOff

theorem readData_u32_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) {off : Nat}
    (hOff : off + 4 ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size) :
    (sPreCpi S cpiH).readU32 (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off) =
      byteArrayReadU32 (c.acctOrEmpty (ms[i]'hi).key).data off := by
  have hB (k : Nat) (hk : k < 4) :
      (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + UInt64.ofNat k) =
        byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + k) := by
    have hAdd : AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + UInt64.ofNat k =
        AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat (off + k) := by
      rw [u64_add_assoc, UInt64.ofNat_add]
    rw [hAdd]
    exact readData_byte_sPreCpi S cpiH hi (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  have h0 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data off := by
    have := hB 0 (by decide)
    rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0, Nat.add_zero] at this
    exact this
  have h1 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 1) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 1) := hB 1 (by decide)
  have h2 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 2) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 2) := hB 2 (by decide)
  have h3 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 3) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 3) := hB 3 (by decide)
  rw [h0, h1, h2, h3]

theorem readData_u64_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) {off : Nat}
    (hOff : off + 8 ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size) :
    (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty (ms[i]'hi).key).data off := by
  have hB (k : Nat) (hk : k < 8) :
      (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + UInt64.ofNat k) =
        byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + k) := by
    have hAdd : AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + UInt64.ofNat k =
        AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat (off + k) := by
      rw [u64_add_assoc, UInt64.ofNat_add]
    rw [hAdd]
    exact readData_byte_sPreCpi S cpiH hi (by omega)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
  have h0 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data off := by
    have := hB 0 (by decide)
    rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0, Nat.add_zero] at this
    exact this
  have h1 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 1) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 1) := hB 1 (by decide)
  have h2 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 2) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 2) := hB 2 (by decide)
  have h3 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 3) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 3) := hB 3 (by decide)
  have h4 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 4) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 4) := hB 4 (by decide)
  have h5 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 5) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 5) := hB 5 (by decide)
  have h6 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 6) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 6) := hB 6 (by decide)
  have h7 : (sPreCpi S cpiH).mem (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 7) =
      byteArrayRead (c.acctOrEmpty (ms[i]'hi).key).data (off + 7) := hB 7 (by decide)
  have h41 : AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 4 + 1 =
      AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 5 := by
    rw [u64_add_assoc]
    rfl
  have h42 : AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 4 + 2 =
      AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 6 := by
    rw [u64_add_assoc]
    rfl
  have h43 : AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 4 + 3 =
      AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 7 := by
    rw [u64_add_assoc]
    rfl
  rw [h41, h42, h43, h0, h1, h2, h3, h4, h5, h6, h7]

theorem readData_pubkey_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) {off : Nat}
    (hOff : off + 32 ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size) :
    readPubkey (sPreCpi S cpiH) (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off) =
      byteArrayReadPubkey (c.acctOrEmpty (ms[i]'hi).key).data off := by
  have hW (k : Nat) (hk : k < 4) :
      (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off +
        UInt64.ofNat (k * 8)) =
        byteArrayReadU64 (c.acctOrEmpty (ms[i]'hi).key).data (off + k * 8) := by
    have hAdd : AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + UInt64.ofNat (k * 8) =
        AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat (off + k * 8) := by
      rw [u64_add_assoc, UInt64.ofNat_add]
    rw [hAdd]
    exact readData_u64_sPreCpi S cpiH hi (by omega)
  unfold readPubkey byteArrayReadPubkey
  have h0 : (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty (ms[i]'hi).key).data off :=
    readData_u64_sPreCpi S cpiH hi (by omega)
  have h1 : (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 8) =
      byteArrayReadU64 (c.acctOrEmpty (ms[i]'hi).key).data (off + 8) := hW 1 (by decide)
  have h2 : (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 16) =
      byteArrayReadU64 (c.acctOrEmpty (ms[i]'hi).key).data (off + 16) := hW 2 (by decide)
  have h3 : (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + 24) =
      byteArrayReadU64 (c.acctOrEmpty (ms[i]'hi).key).data (off + 24) := hW 3 (by decide)
  rw [h0, h1, h2, h3]

theorem pubkeyEq_run (p q : Ptr) (s : SvmState) :
    pubkeyEq p q s = .ok (readPubkey s p == readPubkey s q) s :=
  (pubkeyEq_ok_iff p q (readPubkey s p == readPubkey s q) s s).mpr
    ⟨Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]), rfl⟩

theorem keyIsSpl_run (p : Ptr) (s : SvmState) :
    LeanSVM.Token2022.keyIsSplToken p s = .ok (readPubkey s p == splTokenProgId) s := by
  unfold LeanSVM.Token2022.keyIsSplToken readPubkey splTokenProgId
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64, loadU64, u64_add_0]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    simp_all
  · intro h
    exact ⟨⟨⟨congrArg Pubkey.w0 h, congrArg Pubkey.w1 h⟩, congrArg Pubkey.w2 h⟩, congrArg Pubkey.w3 h⟩

theorem keyIs2022_run (p : Ptr) (s : SvmState) :
    LeanSVM.Token2022.keyIsToken2022 p s = .ok (readPubkey s p == splToken2022ProgId) s := by
  unfold LeanSVM.Token2022.keyIsToken2022 readPubkey splToken2022ProgId
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64, loadU64, u64_add_0]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    simp_all
  · intro h
    exact ⟨⟨⟨congrArg Pubkey.w0 h, congrArg Pubkey.w1 h⟩, congrArg Pubkey.w2 h⟩, congrArg Pubkey.w3 h⟩

theorem ixU64_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {off : UInt64} (hOff : off.toNat + 8 ≤ ix.size) :
    (sPreCpi S cpiH).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + off) =
      byteArrayReadU64 ix off.toNat :=
  S.ixWord off hOff

theorem checkSplTokenProg_ok_iff {s t : SvmState} {tok : AccountView} :
    PercolatorVault.checkSplTokenProg tok s = .ok () t ↔
      (readPubkey s (AccountView.keyPtr tok) = splTokenProgId ∨
        readPubkey s (AccountView.keyPtr tok) = splToken2022ProgId) ∧ t = s := by
  unfold PercolatorVault.checkSplTokenProg LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  rw [CheckedDispatch.bind_ok (keyIsSpl_run (AccountView.keyPtr tok) s),
    CheckedDispatch.bind_ok (keyIs2022_run (AccountView.keyPtr tok) s)]
  unfold SolanaM.require
  split
  · rename_i hOr
    simp only [Bool.or_eq_true, beq_iff_eq] at hOr
    constructor
    · intro h
      exact ⟨hOr, (SvmStep.ok.inj h).2.symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  · rename_i hNo
    simp only [Bool.or_eq_true, beq_iff_eq] at hNo
    constructor
    · intro h
      cases h
    · rintro ⟨hOr, _⟩
      exact absurd hOr hNo

theorem checkSplTokenOwnerPtr_ok_iff {s t : SvmState} {p : Ptr} :
    PercolatorVault.checkSplTokenOwnerPtr p s = .ok () t ↔
      (readPubkey s p = splTokenProgId ∨ readPubkey s p = splToken2022ProgId) ∧ t = s := by
  unfold PercolatorVault.checkSplTokenOwnerPtr
  rw [CheckedDispatch.bind_ok (keyIsSpl_run p s),
    CheckedDispatch.bind_ok (keyIs2022_run p s)]
  unfold SolanaM.require
  split
  · rename_i hOr
    simp only [Bool.or_eq_true, beq_iff_eq] at hOr
    constructor
    · intro h
      exact ⟨hOr, (SvmStep.ok.inj h).2.symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  · rename_i hNo
    simp only [Bool.or_eq_true, beq_iff_eq] at hNo
    constructor
    · intro h
      cases h
    · rintro ⟨hOr, _⟩
      exact absurd hOr hNo

theorem slotDataAddr_ge_stackSp {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) {off : Nat}
    (hOff : off + 8 ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size) :
    ∀ k : Nat, k < 8 →
      (sPreCpi S cpiH).stackSp.toNat ≤
        (AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + UInt64.ofNat k).toNat := by
  intro k hk
  have hSp : (sPreCpi S cpiH).stackSp = STACK_MEM_HI := rfl
  rw [hSp]
  obtain ⟨hLo, hHi, _, _, _, _, _, _, _, _⟩ := S.slots.slot_info (i := ⟨i, hi⟩) (S.nonDup ⟨i, hi⟩)
  have hAccLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHi' : (S.slots.slotPtr i).toNat + 88 + (c.acctOrEmpty (ms[i]'hi).key).data.size < 2 ^ 64 := by
    change (S.slots.slotPtr i).toNat + 88 + (c.acctOrEmpty (ms[i]'hi).key).data.size + _ < 2 ^ 64 at hHi
    omega
  have hDp : (AccountView.dataPtr (S.slots.slotPtr i)).toNat = (S.slots.slotPtr i).toNat + 88 := by
    unfold AccountView.dataPtr
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    exact u64_add_toNat_noWrap (by omega)
  have hAdd : AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat off + UInt64.ofNat k =
      AccountView.dataPtr (S.slots.slotPtr i) + UInt64.ofNat (off + k) := by
    rw [u64_add_assoc, UInt64.ofNat_add]
  rw [hAdd, u64_add_toNat_noWrap (by
    rw [hDp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega)]
  have hLo' : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr i).toNat := hLo
  omega

theorem slotHdrAddr_ge_stackSp {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {i : Nat} (hi : i < ms.length) :
    ∀ k : Nat, k < 8 →
      (sPreCpi S cpiH).stackSp.toNat ≤
        (S.slots.slotPtr i + ABI.accDataLenOffset + UInt64.ofNat k).toNat := by
  intro k hk
  have hSp : (sPreCpi S cpiH).stackSp = STACK_MEM_HI := rfl
  rw [hSp]
  obtain ⟨hLo, hHi, _, _, _, _, _, _, _, _⟩ := S.slots.slot_info (i := ⟨i, hi⟩) (S.nonDup ⟨i, hi⟩)
  have hAccLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hEnd : (S.slots.slotPtr i).toNat + 88 < 2 ^ 64 := by
    change (S.slots.slotPtr i).toNat + 88 + _ + _ < 2 ^ 64 at hHi
    omega
  have hOff80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h1 : (S.slots.slotPtr i + ABI.accDataLenOffset).toNat = (S.slots.slotPtr i).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  have h2 : (S.slots.slotPtr i + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
      (S.slots.slotPtr i).toNat + 80 + k := by
    rw [u64_add_toNat_noWrap (by
      rw [h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLo' : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr i).toNat := hLo
  omega

theorem readU64_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (hMem : ∀ k : Nat, k < 8 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    s1.readU64 p = s2.readU64 p := by
  unfold SvmState.readU64 SvmState.readU32
  have h0 : s1.mem p = s2.mem p := by
    have := hMem 0 (by decide)
    rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at this
    exact this
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := hMem 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := hMem 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := hMem 3 (by decide)
  have h4 : s1.mem (p + 4) = s2.mem (p + 4) := hMem 4 (by decide)
  have h5 : s1.mem (p + 5) = s2.mem (p + 5) := hMem 5 (by decide)
  have h6 : s1.mem (p + 6) = s2.mem (p + 6) := hMem 6 (by decide)
  have h7 : s1.mem (p + 7) = s2.mem (p + 7) := hMem 7 (by decide)
  simp only [u64_add_assoc, UInt64.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]

/-! ### 2. Op 3 (`WithdrawVault`): Universal Safety & Pre-CPI Rejection -/

private theorem withdraw_eval_route {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (h11 : 11 ≤ ms.length) (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 3) :
    vaultDispatchWith c pid ms sg ix cpiH =
      (PercolatorVault.withdrawAction (UInt64.ofNat ms.length)).run
        (PercolatorVault.withdrawClock (UInt64.ofNat ms.length)
          (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
        (Query.cursor S (withdrawVaultIndex h11)) (sPreCpi S cpiH) := by
  have hOp := dispatch_op_eq_cpi S cpiH 3 hIx hTag
  change PercolatorVault.dispatch ACC_MEM_LO (sPreCpi S cpiH) = _
  rw [TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp]
  change handleWithdrawVault ACC_MEM_LO (sPreCpi S cpiH) = _
  unfold handleWithdrawVault
  rw [CheckedDispatch.bind_ok (parseIxOnly_sPreCpi S cpiH)]
  have hGe : decide (UInt64.ofNat ms.length ≥ 11) = true := by
    simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, msLen_toNat_eq S]
    exact h11
  dsimp only
  rw [CheckedDispatch.bind_ok (require_succeeds _ _ _ hGe)]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 0) (by omega))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 1) (by omega))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 2) (by omega))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 3) (by omega))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 4) (by omega))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 5) (by omega))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 6) (by omega))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 7) (by omega))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 8) (by omega))]
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 9) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 0) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 1) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 2) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 3) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 4) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 5) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 6) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 7) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 8) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 9) (by omega))]
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 10) (by omega))]
  have hCur : (⟨fun i : WithdrawPos => match i with
      | .vault => S.slots.slotPtr 0
      | .receipt => S.slots.slotPtr 1
      | .owner => S.slots.slotPtr 2
      | .destTok => S.slots.slotPtr 3
      | .dex => S.slots.slotPtr 4
      | .vaultPfl => S.slots.slotPtr 5
      | .vaultAuthPda => S.slots.slotPtr 6
      | .mint => S.slots.slotPtr 7
      | .dexVault => S.slots.slotPtr 8
      | .tokProg => S.slots.slotPtr 9
      | .percProg => S.slots.slotPtr 10,
      TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor WithdrawPos) =
      Query.cursor S (withdrawVaultIndex h11) := by
    unfold Query.cursor Query.slotCursor
    congr 1
    funext i
    cases i
    all_goals rfl
  exact congrArg (fun p => (PercolatorVault.withdrawAction (UInt64.ofNat ms.length)).run
    (PercolatorVault.withdrawClock (UInt64.ofNat ms.length)
      (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10)) p (sPreCpi S cpiH)) hCur

private theorem withdrawQuery_run_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (h11 : 11 ≤ ms.length) (h9 : 9 ≤ ix.size) :
    PercolatorVault.withdrawQuery.run (Query.cursor S (withdrawVaultIndex h11)) (sPreCpi S cpiH) =
      Query.result (sPreCpi S cpiH)
        (PercolatorVault.withdrawQuery.eval (Query.inputs c ms sg ix pid (withdrawVaultIndex h11))) := by
  have hDec0 := Query.decode S (withdrawVaultIndex h11) S.slots.sPre.stackSp h9
  have hS0 : ({ S.slots.sPre with stackSp := S.slots.sPre.stackSp } : SvmState) = S.slots.sPre := by
    cases S.slots.sPre
    rfl
  rw [hS0] at hDec0
  have hDec : Query.Decodes 9 (Query.inputs c ms sg ix pid (withdrawVaultIndex h11))
      (Query.cursor S (withdrawVaultIndex h11)) (sPreCpi S cpiH) :=
    { key := hDec0.key
      writable := fun i => by
        have h := hDec0.writable i
        unfold AccountView.isWritable at h ⊢
        change SvmStep.ok _ (sPreCpi S cpiH) = _
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1
      signer := fun i => by
        have h := hDec0.signer i
        unfold AccountView.isSigner at h ⊢
        change SvmStep.ok _ (sPreCpi S cpiH) = _
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1
      size := fun i => by
        have h := hDec0.size i
        unfold AccountView.dataLen rawLoadU64 at h ⊢
        change SvmStep.ok _ (sPreCpi S cpiH) = _
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1
      byte := fun i o hf => by
        have h := hDec0.byte i o hf
        unfold loadU8 at h ⊢
        change SvmStep.ok _ (sPreCpi S cpiH) = _
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1
      tag := fun i o hf => by
        have h := hDec0.tag i o hf
        unfold loadU32 at h ⊢
        change SvmStep.ok _ (sPreCpi S cpiH) = _
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1
      word := fun i o hf => by
        have h := hDec0.word i o hf
        unfold loadU64 at h ⊢
        change SvmStep.ok _ (sPreCpi S cpiH) = _
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1
      arg := fun o hf => by
        have h := hDec0.arg o hf
        unfold loadU64 at h ⊢
        change SvmStep.ok _ (sPreCpi S cpiH) = _
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1
      ixLen := hDec0.ixLen
      argAt := fun o hf => by
        have h := hDec0.argAt o hf
        unfold loadU64 at h ⊢
        change SvmStep.ok _ (sPreCpi S cpiH) = _
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1
      argByteAt := fun o hf => by
        have h := hDec0.argByteAt o hf
        unfold loadU8 at h ⊢
        change SvmStep.ok _ (sPreCpi S cpiH) = _
        exact congrArg (fun x => SvmStep.ok x (sPreCpi S cpiH)) (SvmStep.ok.inj h).1 }
  exact PercolatorVault.withdrawQuery.valid hDec
    (withdrawVault_bounded (UInt64.ofNat ms.length) _ h9)

private theorem withdraw_ok_extract {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (h11 : 11 ≤ ms.length) (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 3)
    {post : SvmState} (hOk : vaultDispatchWith c pid ms sg ix cpiH = .ok () post) :
    9 ≤ ix.size ∧
    ∃ a b,
      PercolatorVault.withdrawQuery.eval (Query.inputs c ms sg ix pid (withdrawVaultIndex h11)) = .ok a ∧
      (PercolatorVault.withdrawCompute a c.slot).eval = .ok b := by
  rw [withdraw_eval_route S cpiH h11 hIx hTag] at hOk
  unfold Query.CpiUpdate2.run at hOk
  obtain ⟨_, s0, hLenReq, hOk⟩ := (bind_ok_iff ..).mp hOk
  have h9 : 9 ≤ ix.size ∧ s0 = sPreCpi S cpiH := by
    unfold SolanaM.require at hLenReq
    split at hLenReq
    · rename_i hG
      refine ⟨?_, (SvmStep.ok.inj hLenReq).2.symm⟩
      dsimp only [Query.cursor, Query.slotCursor] at hG
      simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, S.ixLen] at hG
      exact hG
    · cases hLenReq
  obtain ⟨h9, rfl⟩ := h9
  obtain ⟨a, s1, hQRun, hOk⟩ := (bind_ok_iff ..).mp hOk
  dsimp only [PercolatorVault.withdrawAction] at hQRun
  rw [withdrawQuery_run_sPreCpi S cpiH h11 h9] at hQRun
  have hQOk : PercolatorVault.withdrawQuery.eval
      (Query.inputs c ms sg ix pid (withdrawVaultIndex h11)) = .ok a ∧ s1 = sPreCpi S cpiH := by
    cases hEv : PercolatorVault.withdrawQuery.eval
        (Query.inputs c ms sg ix pid (withdrawVaultIndex h11)) with
    | error e =>
      rw [hEv] at hQRun
      cases hQRun
    | ok a' =>
      rw [hEv] at hQRun
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hQRun
      exact ⟨rfl, rfl⟩
  obtain ⟨hQEv, rfl⟩ := hQOk
  obtain ⟨slot, s2, hClk, hOk⟩ := (bind_ok_iff ..).mp hOk
  have hSlot : slot = c.slot := withdrawClock_slot_ok (by
    change 40 ≤ STACK_MEM_HI.toNat
    decide) hClk
  subst hSlot
  obtain ⟨b, s3, hComp, _⟩ := (bind_ok_iff ..).mp hOk
  dsimp only [PercolatorVault.withdrawAction] at hComp
  rw [(PercolatorVault.withdrawCompute a c.slot).valid s2] at hComp
  have hCompOk : (PercolatorVault.withdrawCompute a c.slot).eval = .ok b := by
    cases hEv : (PercolatorVault.withdrawCompute a c.slot).eval with
    | error e =>
      rw [hEv] at hComp
      cases hComp
    | ok b' =>
      rw [hEv] at hComp
      rw [(SvmStep.ok.inj hComp).1]
  exact ⟨h9, a, b, hQEv, hCompOk⟩

private theorem withdraw_checks_of_eval_ok {c : Chain} {pid : Pubkey}
    {vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c (vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
      mint :: dexVault :: tokProg :: percProg :: rest) sg ix pid)
    {a : PercolatorVault.WithdrawRead} {b : PercolatorVault.WithdrawPlan}
    (hQEv : PercolatorVault.withdrawQuery.eval
      (Query.inputs c (vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
        mint :: dexVault :: tokProg :: percProg :: rest) sg ix pid (withdrawVaultIndex (by simp))) = .ok a)
    (hCEv : (PercolatorVault.withdrawCompute a c.slot).eval = .ok b) :
    let burn := byteArrayReadU64 ix 1
    let v0 := readVault (c.acctOrEmpty vault.key).data
    let r0 := readReceipt (c.acctOrEmpty receipt.key).data
    let p0 := PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data
    owner.key ∈ sg ∧
    vault.isWritable = true ∧ receipt.isWritable = true ∧ owner.isWritable = true ∧
    vault.key ≠ receipt.key ∧ receipt.key ≠ owner.key ∧
    (c.acctOrEmpty vault.key).owner = pid ∧ v0.magic = MAGIC_PVAULT ∧
    (c.acctOrEmpty receipt.key).owner = pid ∧ r0.magic = MAGIC_PVREC ∧
    r0.vault = vault.key ∧ r0.owner = owner.key ∧
    vaultPfl.key = v0.vaultPortfolio ∧ percProg.key = v0.percProg ∧
    dex.key = readVaultDex (c.acctOrEmpty vault.key).data ∧
    (tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId) ∧
    0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ v0.totalShares ∧
    DEAD_PV_SHARES ≤ v0.totalShares - burn ∧
    r0.lastDepositSlot.toNat + (readVaultLockup (c.acctOrEmpty vault.key).data).toNat ≤ c.slot.toNat ∧
    (v0.withdrawDelaySlots = 0 ∨
      (0 < r0.pendingWithdrawShares ∧ burn ≤ r0.pendingWithdrawShares ∧
        r0.withdrawUnlockSlot ≤ c.slot)) ∧
    p0.capital.toNat + p0.totalLockedMm.toNat < 2 ^ 64 := by
  svm_query_ok [PercolatorVault.withdrawQuery] at hQEv
  obtain ⟨hSg, hWrV, hWrR, hWrO, hNeVR, hNeRO, ⟨hOwnV, hSzV, hMagV⟩, hPerc, hDex, hTokProg,
    hOwnR, hSzR, hMagR, hRVault, hROwn, hVPfl, _, _, _, hA⟩ := hQEv
  subst hA
  simp only [Query.inputs, withdrawVaultIndex, List.getElem_cons_zero,
    List.getElem_cons_succ] at hSg hWrV hWrR hWrO hNeVR hNeRO hOwnV hSzV hMagV hPerc hDex hTokProg
  simp only [Query.inputs, withdrawVaultIndex, List.getElem_cons_zero,
    List.getElem_cons_succ] at hOwnR hSzR hMagR hRVault hROwn hVPfl
  have hWrV' : vault.isWritable = true := isWritable_of_metaIsWritable S.keys (i := ⟨0, by simp⟩) hWrV
  have hWrR' : receipt.isWritable = true := isWritable_of_metaIsWritable S.keys (i := ⟨1, by simp⟩) hWrR
  have hWrO' : owner.isWritable = true := isWritable_of_metaIsWritable S.keys (i := ⟨2, by simp⟩) hWrO
  have hNeVR' : vault.key ≠ receipt.key := by
    have h0 : (!decide (vault.key = receipt.key)) = true := hNeVR
    intro h
    rw [h] at h0
    simp at h0
  have hNeRO' : receipt.key ≠ owner.key := by
    have h0 : (!decide (receipt.key = owner.key)) = true := hNeRO
    intro h
    rw [h] at h0
    simp at h0
  have hTokProg' : tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId := by
    unfold PercolatorVault.pvCheckTokenProg at hTokProg
    dsimp only at hTokProg
    split at hTokProg
    · rename_i hT
      exact of_decide_eq_true hT
    · cases hTokProg
  have hExceptBind : ∀ {α β : Type} {x : Except UInt64 α} {f : α → Except UInt64 β} {v : β},
      (x >>= f) = .ok v → ∃ a0, x = .ok a0 ∧ f a0 = .ok v := by
    intro α β x f v h
    cases x with
    | error e => cases h
    | ok a0 => exact ⟨a0, rfl, h⟩
  have hReqOk : ∀ {cond : Bool} {e : UInt64} {u : Unit},
      (Query.Scalar.require cond e).eval = .ok u → cond = true := by
    intro cond e u h
    unfold Query.Scalar.require at h
    split at h
    · assumption
    · cases h
  have hAddOk : ∀ {x y z : UInt64},
      (Query.Scalar.add x y).eval = .ok z → x.toNat + y.toNat < 2 ^ 64 ∧ z = x + y := by
    intro x y z h
    unfold Query.Scalar.add at h
    split at h
    · rename_i hFit
      exact ⟨hFit, (Except.ok.inj h).symm⟩
    · cases h
  unfold PercolatorVault.withdrawCompute PercolatorVault.withdrawComputeSpec at hCEv
  obtain ⟨unlockL, hAddL, hCEv⟩ := hExceptBind hCEv
  obtain ⟨hLockFit, rfl⟩ := hAddOk hAddL
  obtain ⟨_, hLockDone, hCEv⟩ := hExceptBind hCEv
  have hLockDone' := hReqOk hLockDone
  obtain ⟨_, _, hCEv⟩ := hExceptBind hCEv
  obtain ⟨_, _, hCEv⟩ := hExceptBind hCEv
  obtain ⟨_, hBurnReq, hCEv⟩ := hExceptBind hCEv
  have hBurnCond := hReqOk hBurnReq
  obtain ⟨_, hCapAdd, hCEv⟩ := hExceptBind hCEv
  obtain ⟨hCapFit, _⟩ := hAddOk hCapAdd
  obtain ⟨_, _, hCEv⟩ := hExceptBind hCEv
  obtain ⟨_, hD1Req, hCEv⟩ := hExceptBind hCEv
  have hD1 := hReqOk hD1Req
  obtain ⟨_, hD2Req, hCEv⟩ := hExceptBind hCEv
  have hD2 := hReqOk hD2Req
  obtain ⟨_, hD3Req, _⟩ := hExceptBind hCEv
  have hD3 := hReqOk hD3Req
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBurnCond
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hD1 hD2 hD3
  have hDelay :
      (readVault (c.acctOrEmpty vault.key).data).withdrawDelaySlots = 0 ∨
      (0 < (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares ∧
        byteArrayReadU64 ix 1 ≤
          (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares ∧
        (readReceipt (c.acctOrEmpty receipt.key).data).withdrawUnlockSlot ≤ c.slot) := by
    rcases hD1 with hZ | hP
    · exact Or.inl hZ
    · rcases hD2 with hZ | hB
      · exact Or.inl hZ
      · rcases hD3 with hZ | hU
        · exact Or.inl hZ
        · exact Or.inr ⟨hP, hB, hU⟩
  have hLockLe :
      (readReceipt (c.acctOrEmpty receipt.key).data).lastDepositSlot.toNat +
        (readVaultLockup (c.acctOrEmpty vault.key).data).toNat ≤ c.slot.toNat := by
    have hDone := of_decide_eq_true hLockDone'
    rw [ge_iff_le, UInt64.le_iff_toNat_le, u64_add_toNat_noWrap hLockFit] at hDone
    exact hDone
  exact ⟨of_decide_eq_true hSg, hWrV', hWrR', hWrO', hNeVR', hNeRO',
    of_decide_eq_true hOwnV, hMagV, of_decide_eq_true hOwnR, hMagR,
    of_decide_eq_true hRVault, of_decide_eq_true hROwn, of_decide_eq_true hVPfl,
    of_decide_eq_true hPerc, of_decide_eq_true hDex, hTokProg',
    hBurnCond.1.1.1, hBurnCond.1.1.2, hBurnCond.1.2, hBurnCond.2,
    hLockLe, hDelay, hCapFit⟩

theorem withdrawVaultSafetyAndExitGate_proved : WithdrawVaultSafetyAndExitGate := by
  intro c pid ms sg ix cpiH post S hIx hTag hOk
  have h11 : 11 ≤ ms.length := by
    have hOp := dispatch_op_eq_cpi S cpiH 3 hIx hTag
    have hRun : handleWithdrawVault ACC_MEM_LO (sPreCpi S cpiH) = .ok () post :=
      (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).symm.trans hOk
    unfold handleWithdrawVault at hRun
    rw [CheckedDispatch.bind_ok (parseIxOnly_sPreCpi S cpiH)] at hRun
    obtain ⟨_, _, hGe, _⟩ := (bind_ok_iff ..).mp hRun
    unfold SolanaM.require at hGe
    split at hGe
    · rename_i hG
      simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, msLen_toNat_eq S] at hG
      exact hG
    · cases hGe
  rcases ms with _ | ⟨vault, _ | ⟨receipt, _ | ⟨owner, _ | ⟨destTok, _ | ⟨dex,
    _ | ⟨vaultPfl, _ | ⟨vaultAuthPda, _ | ⟨mint, _ | ⟨dexVault, _ | ⟨tokProg,
      _ | ⟨percProg, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at h11
  have h11' : 11 ≤ (vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
      mint :: dexVault :: tokProg :: percProg :: rest).length := by simp
  obtain ⟨h9, a, b, hQEv, hCEv⟩ := withdraw_ok_extract S cpiH h11' hIx hTag hOk
  exact ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint,
    dexVault, tokProg, percProg, rest, rfl, h9, withdraw_checks_of_eval_ok S hQEv hCEv⟩

/-! ### 1b. Non-CPI `cpiTrace` Preservation (`withdrawClock`, `pvCloseReceipt`, `pvRequireExitGate`) -/

/-- `TraceInv m` asserts that `m` preserves `cpiTrace` on BOTH `.ok` and `.err` outcomes. -/
private structure TraceInv {α : Type} (m : SolanaM α) : Prop where
  ok  : ∀ s a t, m s = .ok a t → t.cpiTrace = s.cpiTrace
  err : ∀ s e t, m s = .err e t → t.cpiTrace = s.cpiTrace

private theorem ti_pure (a : α) : TraceInv (Pure.pure a : SolanaM α) :=
  ⟨fun _ _ _ h => congrArg SvmState.cpiTrace (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem ti_fail (e : UInt64) : TraceInv (SolanaM.fail e : SolanaM α) :=
  ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => congrArg SvmState.cpiTrace (SvmStep.err.inj h).2.symm⟩

private theorem ti_require (c : Bool) (e : UInt64) : TraceInv (SolanaM.require c e) := by
  unfold SolanaM.require
  split
  · exact ti_pure ()
  · exact ti_fail e

private theorem ti_bind {m : SolanaM α} {f : α → SolanaM β}
    (hm : TraceInv m) (hf : ∀ a, TraceInv (f a)) : TraceInv (m >>= f) := by
  refine ⟨fun s b t h => ?_, fun s e t h => ?_⟩
  · obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
    exact ((hf a).ok _ _ _ h2).trans (hm.ok _ _ _ h1)
  · change SolanaM.bind m f s = .err e t at h
    unfold SolanaM.bind at h
    cases h1 : m s with
    | err e1 t1 =>
      rw [h1] at h
      obtain ⟨_, rfl⟩ := SvmStep.err.inj h
      exact hm.err _ _ _ h1
    | ok a s1 =>
      rw [h1] at h
      exact ((hf a).err _ _ _ h).trans (hm.ok _ _ _ h1)

private theorem ti_ite {c : Prop} [Decidable c] {a b : SolanaM α}
    (h1 : c → TraceInv a) (h2 : ¬ c → TraceInv b) : TraceInv (if c then a else b) := by
  by_cases hc : c
  · simpa only [ite_eq_left hc] using h1 hc
  · simpa only [ite_eq_right hc] using h2 hc

private theorem ti_dite {c : Prop} [Decidable c] {a : c → SolanaM α} {b : ¬ c → SolanaM α}
    (h1 : ∀ hc, TraceInv (a hc)) (h2 : ∀ hnc, TraceInv (b hnc)) :
    TraceInv (if h : c then a h else b h) := by
  by_cases hc : c
  · simpa only [dite_eq_left hc] using h1 hc
  · simpa only [dite_eq_right hc] using h2 hc

private theorem ti_loadU8 (p o : UInt64) : TraceInv (loadU8 p o) :=
  ⟨fun _ _ _ h => congrArg SvmState.cpiTrace (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem ti_loadU16 (p o : UInt64) : TraceInv (loadU16 p o) :=
  ⟨fun _ _ _ h => congrArg SvmState.cpiTrace (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem ti_loadU32 (p o : UInt64) : TraceInv (loadU32 p o) :=
  ⟨fun _ _ _ h => congrArg SvmState.cpiTrace (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem ti_loadU64 (p o : UInt64) : TraceInv (loadU64 p o) :=
  ⟨fun _ _ _ h => congrArg SvmState.cpiTrace (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem ti_rawLoadU8 (p : UInt64) : TraceInv (rawLoadU8 p) :=
  ⟨fun _ _ _ h => congrArg SvmState.cpiTrace (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem ti_rawLoadU64 (p : UInt64) : TraceInv (rawLoadU64 p) :=
  ⟨fun _ _ _ h => congrArg SvmState.cpiTrace (SvmStep.ok.inj h).2.symm, fun _ _ _ h => by cases h⟩

private theorem ti_storeU32 (p o : UInt64) (v : UInt32) : TraceInv (storeU32 p o v) :=
  ⟨fun _ _ _ h => by
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl,
   fun _ _ _ h => by cases h⟩

private theorem ti_storeU64 (p o v : UInt64) : TraceInv (storeU64 p o v) :=
  ⟨fun _ _ _ h => by
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl,
   fun _ _ _ h => by cases h⟩

private theorem ti_rawStoreU64 (p v : UInt64) : TraceInv (rawStoreU64 p v) :=
  ⟨fun _ _ _ h => by
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl,
   fun _ _ _ h => by cases h⟩

private theorem ti_stackAlloc (n : UInt64) : TraceInv (stackAlloc n) :=
  ⟨fun _ _ _ h => by
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl,
   fun _ _ _ h => by cases h⟩

private theorem ti_sysGetClock (p : UInt64) : TraceInv (sysGetClock p) := by
  refine ⟨fun s a t h => ?_, fun s e t h => ?_⟩
  · unfold sysGetClock at h
    split at h
    · obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl
    · split at h
      · cases h
      · obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
        rfl
  · unfold sysGetClock at h
    split at h
    · cases h
    · split at h
      · obtain ⟨_, rfl⟩ := SvmStep.err.inj h
        rfl
      · cases h

private theorem ti_checkedAdd64 (a b : UInt64) : TraceInv (checkedAdd64 a b) := by
  unfold checkedAdd64
  repeat' with_reducible first
    | exact ti_pure _ | exact ti_fail _ | exact ti_require _ _
    | apply ti_bind | apply ti_ite | intro _

private theorem ti_checkedSub64 (a b : UInt64) : TraceInv (checkedSub64 a b) := by
  unfold checkedSub64
  repeat' with_reducible first
    | exact ti_pure _ | exact ti_fail _ | exact ti_require _ _
    | apply ti_bind | apply ti_ite | intro _

private theorem ti_checkedMul64 (a b : UInt64) : TraceInv (checkedMul64 a b) := by
  unfold checkedMul64
  repeat' with_reducible first
    | exact ti_pure _ | exact ti_fail _ | exact ti_require _ _
    | apply ti_bind | apply ti_ite | intro _

private theorem ti_mulDiv64 (a b d : UInt64) : TraceInv (LeanSVM.Math.mulDiv64 a b d) := by
  refine ⟨fun s r t h => ?_, fun s e t h => ?_⟩
  · rw [LeanSVM.Math.mulDiv64_eval] at h
    split at h
    · exact congrArg SvmState.cpiTrace (SvmStep.ok.inj h).2.symm
    · cases h
  · rw [LeanSVM.Math.mulDiv64_eval] at h
    split at h
    · cases h
    · exact congrArg SvmState.cpiTrace (SvmStep.err.inj h).2.symm

private theorem ti_mulDiv64Ceil (a b d : UInt64) : TraceInv (LeanSVM.Math.mulDiv64Ceil a b d) := by
  unfold LeanSVM.Math.mulDiv64Ceil
  apply ti_bind (ti_require _ _)
  intro _
  apply ti_ite (fun _ => ti_pure _)
  intro _
  apply ti_bind (ti_mulDiv64 _ _ _)
  intro _
  apply ti_ite
  · intro _
    exact ti_ite (fun _ => ti_pure _) (fun _ => ti_checkedAdd64 _ _)
  · intro _
    exact ti_ite (fun _ => ti_pure _) (fun _ => ti_checkedAdd64 _ _)

private theorem ti_pubkeyEq (p1 p2 : Ptr) : TraceInv (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  repeat' with_reducible first
    | apply ti_bind | apply ti_ite | exact ti_rawLoadU64 _ | exact ti_pure _ | intro _

private theorem ti_nextCursor (a : AccountView) : TraceInv (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor
  apply ti_bind (ti_rawLoadU8 _)
  intro _
  exact ti_ite (fun _ => ti_bind (ti_rawLoadU64 _) (fun _ => ti_pure _)) (fun _ => ti_pure _)

private theorem ti_requireNonDup (a : AccountView) : TraceInv (LeanSVM.requireNonDup a) := by
  unfold LeanSVM.requireNonDup
  exact ti_bind (ti_rawLoadU8 _) (fun _ => ti_require _ _)

private theorem ti_pvRequireNonDup (a : AccountView) :
    TraceInv (PercolatorVault.requireNonDup a) := by
  unfold PercolatorVault.requireNonDup
  exact ti_bind (ti_rawLoadU8 _) (fun _ => ti_require _ _)

private theorem ti_dataLen (a : AccountView) : TraceInv (AccountView.dataLen a) :=
  ti_rawLoadU64 _

private theorem ti_lamports (a : AccountView) : TraceInv (AccountView.lamports a) :=
  ti_rawLoadU64 _

private theorem ti_setLamports (a : AccountView) (v : UInt64) :
    TraceInv (AccountView.setLamports a v) :=
  ti_rawStoreU64 _ _

private theorem ti_getClockSlot : TraceInv PercolatorVault.getClockSlot := by
  unfold PercolatorVault.getClockSlot
  exact ti_bind (ti_stackAlloc _) (fun _ =>
    ti_bind (ti_sysGetClock _) (fun _ =>
      ti_bind (ti_require _ _) (fun _ => ti_loadU64 _ _)))

private theorem ti_getClockSlotAndTs : TraceInv OracleAdapter.getClockSlotAndTs := by
  unfold OracleAdapter.getClockSlotAndTs
  exact ti_bind (ti_stackAlloc _) (fun _ =>
    ti_bind (ti_sysGetClock _) (fun _ =>
      ti_bind (ti_require _ _) (fun _ =>
        ti_bind (ti_loadU64 _ _) (fun _ =>
          ti_bind (ti_loadU64 _ _) (fun _ => ti_pure _)))))

local macro "trace_step" : tactic => `(tactic| with_reducible first
  | exact ti_pure _ | exact ti_fail _ | exact ti_require _ _
  | exact ti_loadU8 _ _ | exact ti_loadU16 _ _ | exact ti_loadU32 _ _ | exact ti_loadU64 _ _
  | exact ti_rawLoadU8 _ | exact ti_rawLoadU64 _
  | exact ti_storeU32 _ _ _ | exact ti_storeU64 _ _ _ | exact ti_rawStoreU64 _ _
  | exact ti_stackAlloc _ | exact ti_sysGetClock _
  | exact ti_checkedAdd64 _ _ | exact ti_checkedSub64 _ _ | exact ti_checkedMul64 _ _
  | exact ti_mulDiv64 _ _ _ | exact ti_mulDiv64Ceil _ _ _
  | exact ti_pubkeyEq _ _ | exact ti_nextCursor _
  | exact ti_requireNonDup _ | exact ti_pvRequireNonDup _
  | exact ti_dataLen _ | exact ti_lamports _ | exact ti_setLamports _ _
  | exact ti_getClockSlot | exact ti_getClockSlotAndTs
  | apply ti_bind | apply ti_ite | apply ti_dite | intro _ | dsimp only | split)

private theorem ti_zeroWords (base off nWords : UInt64) :
    TraceInv (LeanSVM.CPI.zeroWords base off nWords) := by
  induction off, nWords using LeanSVM.CPI.zeroWords.induct with
  | case1 off nWords h =>
    rw [LeanSVM.CPI.zeroWords, dite_eq_left h]
    exact ti_pure ()
  | case2 off nWords h ih =>
    rw [LeanSVM.CPI.zeroWords, dite_eq_right h]
    exact ti_bind (ti_storeU64 _ _ _) (fun _ => ih)

private theorem ti_pvSkipAccounts (cur rem : UInt64) :
    TraceInv (PercolatorVault.pvSkipAccounts cur rem) := by
  induction cur, rem using PercolatorVault.pvSkipAccounts.induct with
  | case1 cur rem h ih =>
    rw [PercolatorVault.pvSkipAccounts, dite_eq_left h]
    exact ti_bind (ti_nextCursor _) ih
  | case2 cur rem h =>
    rw [PercolatorVault.pvSkipAccounts, dite_eq_right h]
    exact ti_pure _

private theorem ti_findAmmMarketSlotLoop (d mid idx count : UInt64) :
    TraceInv (OracleAmmMatcher.findAmmMarketSlotLoop d mid idx count) := by
  have hAux : ∀ k idx, count.toNat - idx.toNat ≤ k →
      TraceInv (OracleAmmMatcher.findAmmMarketSlotLoop d mid idx count) := by
    intro k
    induction k with
    | zero =>
      intro idx hk
      rw [OracleAmmMatcher.findAmmMarketSlotLoop]
      have hNotLt : ¬ idx < count := by
        intro hLt
        have := UInt64.lt_iff_toNat_lt.mp hLt
        omega
      rw [dite_eq_right hNotLt]
      exact ti_pure _
    | succ k ih =>
      intro idx hk
      rw [OracleAmmMatcher.findAmmMarketSlotLoop]
      by_cases hLt : idx < count
      · rw [dite_eq_left hLt]
        have hLtN : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        have hNext : (idx + 1).toNat = idx.toNat + 1 := by
          have := count.toNat_lt
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hRec := ih (idx + 1) (by omega)
        repeat' with_reducible first | exact hRec | trace_step
      · rw [dite_eq_right hLt]
        exact ti_pure _
  exact hAux (count.toNat - idx.toNat) idx (Nat.le_refl _)

private theorem ti_divU128By64 (hi lo d : UInt64) :
    TraceInv (OracleAdapter.divU128By64 hi lo d) := by
  unfold OracleAdapter.divU128By64
  repeat' trace_step

private theorem ti_divU128By64Ceil (hi lo d : UInt64) :
    TraceInv (OracleAdapter.divU128By64Ceil hi lo d) := by
  unfold OracleAdapter.divU128By64Ceil
  repeat' with_reducible first | exact ti_divU128By64 _ _ _ | trace_step

private theorem ti_scaleU64ToE6 (x e : UInt64) :
    TraceInv (OracleAdapter.scaleU64ToE6 x e) := by
  unfold OracleAdapter.scaleU64ToE6
  repeat' with_reducible first | exact ti_divU128By64 _ _ _ | trace_step

private theorem ti_scaleU64ToE6Ceil (x e : UInt64) :
    TraceInv (OracleAdapter.scaleU64ToE6Ceil x e) := by
  unfold OracleAdapter.scaleU64ToE6Ceil
  repeat' with_reducible first
    | exact ti_divU128By64Ceil _ _ _ | exact ti_scaleU64ToE6 _ _ | trace_step

private theorem ti_scaleU128ToE6 (hi lo e : UInt64) :
    TraceInv (OracleAdapter.scaleU128ToE6 hi lo e) := by
  unfold OracleAdapter.scaleU128ToE6
  repeat' with_reducible first
    | exact ti_divU128By64 _ _ _ | exact ti_scaleU64ToE6 _ _ | trace_step

private theorem ti_parseOracleFeed (feed : AccountView) (k o f : Ptr) (ty : UInt8)
    (pin stale : Bool) (age cur ts : UInt64) :
    TraceInv (OracleAdapter.parseOracleFeed feed k o f ty pin stale age cur ts) := by
  unfold OracleAdapter.parseOracleFeed
  repeat' with_reducible first
    | exact ti_divU128By64 _ _ _
    | exact ti_divU128By64Ceil _ _ _
    | exact ti_scaleU64ToE6 _ _
    | exact ti_scaleU64ToE6Ceil _ _
    | exact ti_scaleU128ToE6 _ _ _
    | trace_step

private theorem ti_pvDepositPairAligned (vData ammData : Ptr) (percProg mkt feed : AccountView)
    (curSlot curTs : UInt64) (w : Bool) :
    TraceInv (pvDepositPairAligned vData ammData percProg mkt feed curSlot curTs w) := by
  unfold pvDepositPairAligned
  repeat' with_reducible first
    | exact ti_findAmmMarketSlotLoop _ _ _ _
    | exact ti_parseOracleFeed _ _ _ _ _ _ _ _ _ _
    | trace_step

private theorem ti_pvDepositPairsLoop (vData ammData : Ptr) (percProg : AccountView)
    (mc fc rem curSlot curTs : UInt64) (w : Bool) :
    TraceInv (pvDepositPairsLoop vData ammData percProg mc fc rem curSlot curTs w) := by
  induction mc, fc, rem using pvDepositPairsLoop.induct with
  | case1 mc fc rem h ih =>
    rw [pvDepositPairsLoop, dite_eq_left h]
    repeat' with_reducible first | exact ti_pvDepositPairAligned _ _ _ _ _ _ _ _ | exact ih _ _ | trace_step
  | case2 mc fc rem h =>
    rw [pvDepositPairsLoop, dite_eq_right h]
    exact ti_pure _

private theorem ti_pvCheckDepositSpotAligned (vData : Ptr) (vaultPfl percProg : AccountView)
    (mCtx : Ptr) (w : Bool) :
    TraceInv (pvCheckDepositSpotAligned vData vaultPfl percProg mCtx w) := by
  unfold pvCheckDepositSpotAligned
  repeat' with_reducible first
    | exact ti_pvSkipAccounts _ _
    | exact ti_pvDepositPairsLoop _ _ _ _ _ _ _ _ _
    | trace_step

private theorem ti_verifyLegMarketEntryKLoop (m lp key cur rem : UInt64) (mode : UInt8) :
    TraceInv (verifyLegMarketEntryKLoop m lp key cur rem mode) := by
  induction m, rem using verifyLegMarketEntryKLoop.induct with
  | case1 m rem h ih =>
    rw [verifyLegMarketEntryKLoop, dite_eq_left h]
    unfold pvComputeMarginWithAdlFloor
    repeat' with_reducible first | exact ih _ | trace_step
  | case2 m rem h =>
    rw [verifyLegMarketEntryKLoop, dite_eq_right h]
    exact ti_fail _

private theorem ti_scanPvPflPosPnlLoop (f mCtx cur idx acc : UInt64) (mode : UInt8) :
    TraceInv (scanPvPflPosPnlLoop f mCtx cur idx acc mode) := by
  induction idx, acc using scanPvPflPosPnlLoop.induct f with
  | case1 idx acc h ih1 ih2 =>
    rw [scanPvPflPosPnlLoop, dite_eq_left h]
    repeat' with_reducible first
      | exact ti_verifyLegMarketEntryKLoop _ _ _ _ _ _
      | exact ih1 _ | exact ih2 | trace_step
  | case2 idx acc h =>
    rw [scanPvPflPosPnlLoop, dite_eq_right h]
    exact ti_pure _

private theorem ti_loadFreshPvNav (vData : Ptr) (vaultPfl percProg : AccountView) (mCtx : Ptr)
    (curSlot : UInt64) (mode : UInt8) :
    TraceInv (loadFreshPvNav vData vaultPfl percProg mCtx curSlot mode) := by
  unfold loadFreshPvNav
  repeat' with_reducible first | exact ti_scanPvPflPosPnlLoop _ _ _ _ _ _ | trace_step

private theorem ti_pvDepositMktCount (vData : Ptr) (vaultPfl : AccountView) (n : UInt64) :
    TraceInv (pvDepositMktCount vData vaultPfl n) := by
  unfold pvDepositMktCount
  repeat' trace_step

private theorem ti_withdrawClock (n : UInt64) (vault vaultPfl percProg : AccountView) :
    TraceInv (PercolatorVault.withdrawClock n vault vaultPfl percProg) := by
  unfold PercolatorVault.withdrawClock
  repeat' with_reducible first
    | exact ti_pvDepositMktCount _ _ _
    | exact ti_loadFreshPvNav _ _ _ _ _ _
    | exact ti_pvCheckDepositSpotAligned _ _ _ _ _
    | trace_step

private theorem ti_pvCloseReceipt (receipt owner : AccountView) :
    TraceInv (pvCloseReceipt receipt owner) := by
  unfold pvCloseReceipt
  repeat' with_reducible first | exact ti_zeroWords _ _ _ | trace_step

private theorem ti_pvRequireExitGate (fData : Ptr) (payout : UInt64) :
    TraceInv (pvRequireExitGate fData payout) := by
  unfold pvRequireExitGate
  repeat' trace_step

private theorem ti_wordStores (base : Ptr) (ws : List (UInt64 × UInt64)) (done : SolanaM Unit)
    (hDone : TraceInv done) : TraceInv (LeanSVM.wordStores base ws done) := by
  induction ws with
  | nil => exact hDone
  | cons hd tl ih =>
    unfold LeanSVM.wordStores
    exact ti_bind (ti_storeU64 _ _ _) (fun _ => ih)

private theorem ti_writesEmit (base : Ptr) (ws : LeanSVM.Writes) (done : SolanaM Unit)
    (hDone : TraceInv done) : TraceInv (ws.emit base done) := by
  rw [ws.valid]
  exact ti_wordStores base ws.words done hDone

/-- Any successful Op 3 (`WithdrawVault`) with computed `payout = 0` performs ZERO CPI calls
    (`post.cpiTrace = []`). -/
theorem withdrawZero_cpiTrace_empty {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h11 : 11 ≤ ms.length) (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 3)
    {post : SvmState}
    (hOk : PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post)
    (hPay0 : ∀ a b,
      PercolatorVault.withdrawQuery.eval (Query.inputs c ms sg ix pid (withdrawVaultIndex h11)) = .ok a →
      (PercolatorVault.withdrawCompute a c.slot).eval = .ok b →
      b.payout = 0) :
    post.cpiTrace = [] := by
  have hOk' : vaultDispatchWith c pid ms sg ix defaultCpiHandler = .ok () post := hOk
  rw [withdraw_eval_route S defaultCpiHandler h11 hIx hTag] at hOk'
  unfold Query.CpiUpdate2.run at hOk'
  obtain ⟨_, s0, hLenReq, hOk'⟩ := (bind_ok_iff ..).mp hOk'
  have h9 : 9 ≤ ix.size ∧ s0 = sPreCpi S defaultCpiHandler := by
    unfold SolanaM.require at hLenReq
    split at hLenReq
    · rename_i hG
      refine ⟨?_, (SvmStep.ok.inj hLenReq).2.symm⟩
      dsimp only [Query.cursor, Query.slotCursor] at hG
      simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, S.ixLen] at hG
      exact hG
    · cases hLenReq
  obtain ⟨h9, rfl⟩ := h9
  obtain ⟨a, s1, hQRun, hOk'⟩ := (bind_ok_iff ..).mp hOk'
  dsimp only [PercolatorVault.withdrawAction] at hQRun
  rw [withdrawQuery_run_sPreCpi S defaultCpiHandler h11 h9] at hQRun
  have hQOk : PercolatorVault.withdrawQuery.eval
      (Query.inputs c ms sg ix pid (withdrawVaultIndex h11)) = .ok a ∧
      s1 = sPreCpi S defaultCpiHandler := by
    cases hEv : PercolatorVault.withdrawQuery.eval
        (Query.inputs c ms sg ix pid (withdrawVaultIndex h11)) with
    | error e =>
      rw [hEv] at hQRun
      cases hQRun
    | ok a' =>
      rw [hEv] at hQRun
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hQRun
      exact ⟨rfl, rfl⟩
  obtain ⟨hQEv, rfl⟩ := hQOk
  obtain ⟨slot, s2, hClk, hOk'⟩ := (bind_ok_iff ..).mp hOk'
  have hSlot : slot = c.slot := withdrawClock_slot_ok (by
    change 40 ≤ STACK_MEM_HI.toNat
    decide) hClk
  subst hSlot
  have hTr2 : s2.cpiTrace = [] := (ti_withdrawClock ..).ok _ _ _ hClk
  obtain ⟨b, s3, hComp, hEmit⟩ := (bind_ok_iff ..).mp hOk'
  dsimp only [PercolatorVault.withdrawAction] at hComp hEmit
  rw [(PercolatorVault.withdrawCompute a c.slot).valid s2] at hComp
  have hCEv : (PercolatorVault.withdrawCompute a c.slot).eval = .ok b ∧ s3 = s2 := by
    cases hEv : (PercolatorVault.withdrawCompute a c.slot).eval with
    | error e =>
      rw [hEv] at hComp
      cases hComp
    | ok b' =>
      rw [hEv] at hComp
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hComp
      exact ⟨rfl, rfl⟩
  obtain ⟨hCEv, rfl⟩ := hCEv
  have hb0 : b.payout = 0 := hPay0 a b hQEv hCEv
  have hAfterTr : TraceInv (PercolatorVault.withdrawAfter (UInt64.ofNat ms.length) a c.slot b
      (Query.cursor S (withdrawVaultIndex h11))) := by
    unfold PercolatorVault.withdrawAfter
    have hNotPos : ¬ (b.payout > 0) := by
      rw [hb0]
      decide
    simp only [hNotPos, ↓reduceIte]
    repeat' with_reducible first
      | exact ti_pvCloseReceipt _ _
      | exact ti_pvRequireExitGate _ _
      | trace_step
  have hEmitTr : TraceInv ((PercolatorVault.withdrawVaultWrites a c.slot b).emit
      (AccountView.dataPtr ((Query.cursor S (withdrawVaultIndex h11)).slot .vault))
      ((PercolatorVault.withdrawReceiptWrites a c.slot b).emit
        (AccountView.dataPtr ((Query.cursor S (withdrawVaultIndex h11)).slot .receipt))
        (PercolatorVault.withdrawAfter (UInt64.ofNat ms.length) a c.slot b
          (Query.cursor S (withdrawVaultIndex h11))))) :=
    ti_writesEmit _ _ _ (ti_writesEmit _ _ _ hAfterTr)
  exact (hEmitTr.ok _ _ _ hEmit).trans hTr2

theorem withdrawVaultRejectsUnauthorizedOrUnmatured_proved :
    WithdrawVaultRejectsUnauthorizedOrUnmatured := by
  intro c pid vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg
    percProg rest sg ix cpiH ms v0 r0 S hIx hTag hBad
  have h11 : 11 ≤ ms.length := by simp [ms]
  have hReject : ∀ cpiH' : VerifyCpiHandler,
      ∃ e t, vaultDispatchWith c pid ms sg ix cpiH' = .err e t ∧ t.cpiTrace = [] := by
    intro cpiH'
    have hRoute := withdraw_eval_route S cpiH' h11 hIx hTag
    have hTr0 : (sPreCpi S cpiH').cpiTrace = [] := rfl
    rw [hRoute]
    unfold Query.CpiUpdate2.run
    by_cases h9 : 9 ≤ ix.size
    · have hReq9 : SolanaM.require (decide ((Query.cursor S (withdrawVaultIndex h11)).ix.len ≥ 9))
          Err.invalidInstructionData (sPreCpi S cpiH') = .ok () (sPreCpi S cpiH') := by
        unfold SolanaM.require
        have hGe : decide ((Query.cursor S (withdrawVaultIndex h11)).ix.len ≥ 9) = true := by
          dsimp only [Query.cursor, Query.slotCursor]
          simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, S.ixLen]
          exact h9
        rw [hGe]
        rfl
      rw [CheckedDispatch.bind_ok hReq9]
      dsimp only [PercolatorVault.withdrawAction]
      cases hQEv : PercolatorVault.withdrawQuery.eval
          (Query.inputs c ms sg ix pid (withdrawVaultIndex h11)) with
      | error e =>
        have hQErr : PercolatorVault.withdrawQuery.run (Query.cursor S (withdrawVaultIndex h11))
            (sPreCpi S cpiH') = .err e (sPreCpi S cpiH') := by
          rw [withdrawQuery_run_sPreCpi S cpiH' h11 h9, hQEv]
          rfl
        exact ⟨e, sPreCpi S cpiH', bind_err hQErr, hTr0⟩
      | ok a =>
        have hQOk : PercolatorVault.withdrawQuery.run (Query.cursor S (withdrawVaultIndex h11))
            (sPreCpi S cpiH') = .ok a (sPreCpi S cpiH') := by
          rw [withdrawQuery_run_sPreCpi S cpiH' h11 h9, hQEv]
          rfl
        rw [CheckedDispatch.bind_ok hQOk]
        cases hClk : PercolatorVault.withdrawClock (UInt64.ofNat ms.length)
            (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10) (sPreCpi S cpiH') with
        | err e t =>
          exact ⟨e, t, bind_err hClk, ((ti_withdrawClock ..).err _ _ _ hClk).trans hTr0⟩
        | ok slot s2 =>
          rw [CheckedDispatch.bind_ok hClk]
          have hSlot : slot = c.slot := withdrawClock_slot_ok (by
            change 40 ≤ STACK_MEM_HI.toNat
            decide) hClk
          subst hSlot
          have hTr2 : s2.cpiTrace = [] := ((ti_withdrawClock ..).ok _ _ _ hClk).trans hTr0
          cases hCEv : (PercolatorVault.withdrawCompute a c.slot).eval with
          | error e =>
            have hCErr : (PercolatorVault.withdrawCompute a c.slot).run s2 = .err e s2 := by
              rw [(PercolatorVault.withdrawCompute a c.slot).valid s2, hCEv]
              rfl
            exact ⟨e, s2, bind_err hCErr, hTr2⟩
          | ok b =>
            exfalso
            obtain ⟨hSg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              hBurnPos, hBurnLe, _, hDead, _, hDelay, _⟩ :=
              withdraw_checks_of_eval_ok S hQEv hCEv
            rcases hBad with hNoSg | ⟨_, hB0 | hBGt | hDeadLt | ⟨hDPos, hP0 | hPLt | hUnl⟩⟩
            · exact hNoSg hSg
            · rw [hB0] at hBurnPos
              exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hBurnPos)
            · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hBurnLe) (UInt64.lt_iff_toNat_lt.mp hBGt)
            · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hDead) (UInt64.lt_iff_toNat_lt.mp hDeadLt)
            · rcases hDelay with hD0 | ⟨hPPos, _, _⟩
              · rw [hD0] at hDPos
                exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hDPos)
              · rw [hP0] at hPPos
                exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hPPos)
            · rcases hDelay with hD0 | ⟨_, hBLeP, _⟩
              · rw [hD0] at hDPos
                exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hDPos)
              · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hBLeP) (UInt64.lt_iff_toNat_lt.mp hPLt)
            · rcases hDelay with hD0 | ⟨_, _, hUnlLe⟩
              · rw [hD0] at hDPos
                exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hDPos)
              · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hUnlLe) (UInt64.lt_iff_toNat_lt.mp hUnl)
    · have hReqF : SolanaM.require (decide ((Query.cursor S (withdrawVaultIndex h11)).ix.len ≥ 9))
          Err.invalidInstructionData (sPreCpi S cpiH') =
          .err Err.invalidInstructionData (sPreCpi S cpiH') := by
        unfold SolanaM.require
        have hF : decide ((Query.cursor S (withdrawVaultIndex h11)).ix.len ≥ 9) = false := by
          dsimp only [Query.cursor, Query.slotCursor]
          simp only [ge_iff_le, decide_eq_false_iff_not, UInt64.le_iff_toNat_le, S.ixLen]
          exact h9
        rw [hF]
        rfl
      exact ⟨Err.invalidInstructionData, sPreCpi S cpiH', bind_err hReqF, hTr0⟩
  obtain ⟨eDef, tDef, hDef, _⟩ := hReject defaultCpiHandler
  have hDef' : PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err eDef tDef := hDef
  exact ⟨hReject cpiH, exec_err_accts hDef'⟩


end Percolator.Vault.Proofs.Cpi
