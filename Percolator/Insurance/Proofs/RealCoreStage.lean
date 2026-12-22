/-
  Percolator.Insurance.Proofs.RealCoreStage — Shared `SwapCpiFree`, header-preservation,
  and 7-account Core CPI linked-to-direct `InsOwnedTyped` staging transfer helpers.
-/
import Percolator.Insurance.Proofs.InsuranceCoreDistinct
import Percolator.Insurance.Proofs.InsuranceCpiClean
import Percolator.Insurance.Proofs.RealCoreOp0
import Percolator.Insurance.Proofs.RealCoreLinkedBridge
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.CrossAudit

/-! ### Part 1: Shared `SwapCpiFree` & Header-Preservation Helpers -/

def StkOrData01 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (_h2 : 2 ≤ ms.length) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨
    ((S.slots.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 0).toNat + 168) ∨
    ((S.slots.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 136)

theorem hdr_eq_of_stkOrData01 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (h2 : 2 ≤ ms.length)
    {s0 s : SvmState} (hS0Mem : s0.mem = S.slots.sPre.mem)
    (hM : MemOnlyIn (StkOrData01 S h2) s0 s) :
    ∀ (i : Fin ms.length) (x : Ptr), (S.slots.slotPtr i.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr i.val).toNat + 88 → s.mem x = S.slots.sPre.mem x := by
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  dsimp only at hInf0 hInf1
  have hD0NW : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hD1NW : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  intro i x hx1 hx2
  rw [← hS0Mem]
  have hLoI := (S.slots.slot_info (S.nonDup i)).1
  refine hM.memOut x ?_
  rintro (hStk | ⟨h01, h02⟩ | ⟨h11, h12⟩)
  · omega
  · by_cases hi0 : i = ⟨0, by omega⟩
    · rw [hi0] at hx1 hx2
      dsimp only at hx1 hx2
      omega
    · rcases TxCommitFrame.slotDisjoint hi0 (S.nonDup i) (S.nonDup ⟨0, by omega⟩) with hL | hR
      · dsimp only at hL
        omega
      · dsimp only at hR
        omega
  · by_cases hi1 : i = ⟨1, by omega⟩
    · rw [hi1] at hx1 hx2
      dsimp only at hx1 hx2
      omega
    · rcases TxCommitFrame.slotDisjoint hi1 (S.nonDup i) (S.nonDup ⟨1, by omega⟩) with hL | hR
      · dsimp only at hL
        omega
      · dsimp only at hR
        omega

private theorem hdr_dataLens_and_marks {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {s : SvmState}
    (hHdr : ∀ (i : Fin ms.length) (x : Ptr), (S.slots.slotPtr i.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr i.val).toNat + 88 → s.mem x = S.slots.sPre.mem x) :
    (∀ j : Fin ms.length, s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct j).data.size) ∧
    (∀ j : Fin ms.length, s.mem (S.slots.slotPtr j.val) = ABI.nonDupMarker) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hFits := (S.facts j.val j.isLt).fits
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hNW : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have hEq : s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_eq fun k hk => by
        have hA : (S.slots.slotPtr j.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
            (S.slots.slotPtr j.val).toNat + 80 + k := by
          rw [u64_add_ofNat_toNat_noWrap (by omega), hNW]
        exact hHdr j _ (by omega) (by omega)
    exact hEq.trans (S.facts j.val j.isLt).dataLen
  · have hSh := (S.bounds.valid_input pid).slotsValid j.val (by
      rw [txAccSpecs_length]
      exact j.isLt)
    simp only [ValidAccSlot, S.slots.hNonDup j (S.nonDup j), Bool.false_eq_true, ↓reduceIte] at hSh
    exact (hHdr j _ (Nat.le_refl _) (by omega)).trans hSh.1

theorem sw_peekPoolKind (input : Ptr) : SwapCpiFree (peekPoolKind input) := by
  unfold peekPoolKind
  exact SwapCpiFree.bind (SwapCpiFree.parseIxOnly input) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.dataLen _) fun _ =>
      SwapCpiFree.cond _ (fun _ => SwapCpiFree.loadU8 _ _) (fun _ => SwapCpiFree.pure _)

theorem sw_checkInsPool (pool : AccountView) (progId : Ptr) :
    SwapCpiFree (checkInsPool pool progId) := by
  unfold checkInsPool
  exact SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.dataLen _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU32 _ _) fun _ => SwapCpiFree.require _ _

theorem sw_keyIsSplToken (k : Ptr) : SwapCpiFree (LeanSVM.Token2022.keyIsSplToken k) := by
  unfold LeanSVM.Token2022.keyIsSplToken
  exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.pure _

theorem sw_keyIsToken2022 (k : Ptr) : SwapCpiFree (LeanSVM.Token2022.keyIsToken2022 k) := by
  unfold LeanSVM.Token2022.keyIsToken2022
  exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.pure _

theorem sw_checkTokenOr2022 (a : AccountView) (e : UInt64) :
    SwapCpiFree (LeanSVM.Token2022.checkTokenOr2022ProgWithErr a e) := by
  unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  exact SwapCpiFree.bind (sw_keyIsSplToken _) fun _ =>
    SwapCpiFree.bind (sw_keyIsToken2022 _) fun _ => SwapCpiFree.require _ _

theorem sw_requireMarketId (pData mData : Ptr) : SwapCpiFree (requireMarketId pData mData) := by
  unfold requireMarketId
  exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.require _ _

theorem sw_depositNav (kind : UInt8) (mData : Ptr) : SwapCpiFree (depositNav kind mData) := by
  unfold depositNav
  exact SwapCpiFree.cond _
    (fun _ => SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.pure _)
    (fun _ => SwapCpiFree.loadU64 _ _)

theorem sw_depositMintShares (kind : UInt8) (mData a t n : UInt64) :
    SwapCpiFree (depositMintShares kind mData a t n) :=
  SwapCpiFree.mulDiv64 a t n

theorem sw_getClockSlot : SwapCpiFree InsuranceModule.getClockSlot := by
  unfold InsuranceModule.getClockSlot
  exact SwapCpiFree.bind (SwapCpiFree.stackAlloc _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.sysGetClock _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.loadU64 _ _

/-! ### Part 2: Unified 7-Account Core CPI Linked-to-Direct Transfer -/

theorem sw_cpi7_stage_linked {c : Chain} {pid core : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hCorePid : core ≠ pid) (hCoreSpl : core ≠ splTokenProgId)
    (hCore22 : core ≠ splToken2022ProgId) (hCoreSys : core ≠ systemProgId)
    (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (S : LocalTxSetup c ms sg ix pid) (hTyped : InsOwnedTyped c pid)
    {buf : Ptr} {percProg : AccountView} {amount seedsPtr seedsLen : UInt64} {op w2 sg2 : UInt8}
    {j0 j1 j2 j3 j4 j5 j6 : Fin ms.length}
    (hBufHi : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hNd : ([j0, j1, j2, j3, j4, j5, j6] : List (Fin ms.length)).Nodup)
    (hOpLiq : op = IxOp.depositInsurance ∨ op = IxOp.withdrawInsurance ∨
      op = IxOp.depositBuffer ∨ op = IxOp.withdrawBuffer)
    {seedsM : SolanaM Unit} (hSeedsSw : SwapCpiFree seedsM)
    (hSeedsMoi : ∀ u v, seedsM u = .ok () v →
      MemOnlyIn (fun x => buf.toNat + 560 ≤ x.toNat ∧ x.toNat < STACK_MEM_HI.toNat) u v)
    {sD tL : SvmState}
    (hCpiD : sD.cpiHandler = realCoreCpi pid core) (hDirD : sD.linkedCalleeProgs = [])
    (hHdrD : ∀ (i : Fin ms.length) (x : Ptr), (S.slots.slotPtr i.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr i.val).toNat + 88 → sD.mem x = S.slots.sPre.mem x)
    (hRunL : (do
        storeU8 (buf + 544) 0 op
        storeU64 (buf + 544) 1 amount
        writeMeta (buf + 40) (S.slots.slotPtr j0.val) 1 0
        writeMeta (buf + 40 + 16) (S.slots.slotPtr j1.val) 1 0
        writeMeta (buf + 40 + 32) (S.slots.slotPtr j2.val) w2 sg2
        writeMeta (buf + 40 + 48) (S.slots.slotPtr j3.val) 1 0
        writeMeta (buf + 40 + 64) (S.slots.slotPtr j4.val) 0 0
        writeMeta (buf + 40 + 80) (S.slots.slotPtr j5.val) 1 0
        writeMeta (buf + 40 + 96) (S.slots.slotPtr j6.val) 0 0
        writeAccountInfo (buf + 152) (S.slots.slotPtr j0.val)
        writeAccountInfo (buf + 152 + 56) (S.slots.slotPtr j1.val)
        writeAccountInfo (buf + 152 + 112) (S.slots.slotPtr j2.val)
        writeAccountInfo (buf + 152 + 168) (S.slots.slotPtr j3.val)
        writeAccountInfo (buf + 152 + 224) (S.slots.slotPtr j4.val)
        writeAccountInfo (buf + 152 + 280) (S.slots.slotPtr j5.val)
        writeAccountInfo (buf + 152 + 336) (S.slots.slotPtr j6.val)
        writeInstruction buf (AccountView.keyPtr percProg) (buf + 40) 7 (buf + 544) 9
        seedsM
        let rc ← sysInvokeSignedC buf (buf + 152) 7 seedsPtr seedsLen
        SolanaM.require (rc == 0) rc)
      (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] sD) = .ok () tL) :
    ∃ tD, (do
        storeU8 (buf + 544) 0 op
        storeU64 (buf + 544) 1 amount
        writeMeta (buf + 40) (S.slots.slotPtr j0.val) 1 0
        writeMeta (buf + 40 + 16) (S.slots.slotPtr j1.val) 1 0
        writeMeta (buf + 40 + 32) (S.slots.slotPtr j2.val) w2 sg2
        writeMeta (buf + 40 + 48) (S.slots.slotPtr j3.val) 1 0
        writeMeta (buf + 40 + 64) (S.slots.slotPtr j4.val) 0 0
        writeMeta (buf + 40 + 80) (S.slots.slotPtr j5.val) 1 0
        writeMeta (buf + 40 + 96) (S.slots.slotPtr j6.val) 0 0
        writeAccountInfo (buf + 152) (S.slots.slotPtr j0.val)
        writeAccountInfo (buf + 152 + 56) (S.slots.slotPtr j1.val)
        writeAccountInfo (buf + 152 + 112) (S.slots.slotPtr j2.val)
        writeAccountInfo (buf + 152 + 168) (S.slots.slotPtr j3.val)
        writeAccountInfo (buf + 152 + 224) (S.slots.slotPtr j4.val)
        writeAccountInfo (buf + 152 + 280) (S.slots.slotPtr j5.val)
        writeAccountInfo (buf + 152 + 336) (S.slots.slotPtr j6.val)
        writeInstruction buf (AccountView.keyPtr percProg) (buf + 40) 7 (buf + 544) 9
        seedsM
        let rc ← sysInvokeSignedC buf (buf + 152) 7 seedsPtr seedsLen
        SolanaM.require (rc == 0) rc) sD = .ok () tD ∧
      (InsOwnedTyped (commitTx c ms sg tD) pid → InsOwnedTyped (commitTx c ms sg tL) pid) := by
  obtain ⟨_, sD0L, hD0L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sD0, hD0, hEq⟩ := sw_ok_back (SwapCpiFree.storeU8 _ _ _) hD0L
  rw [hEq] at hRunL
  obtain ⟨_, sD1L, hD1L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sD1, hD1, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hD1L
  rw [hEq] at hRunL
  obtain ⟨_, sM0L, hM0L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sM0, hM0, hEq⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) hM0L
  rw [hEq] at hRunL
  obtain ⟨_, sM1L, hM1L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sM1, hM1, hEq⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) hM1L
  rw [hEq] at hRunL
  obtain ⟨_, sM2L, hM2L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sM2, hM2, hEq⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) hM2L
  rw [hEq] at hRunL
  obtain ⟨_, sM3L, hM3L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sM3, hM3, hEq⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) hM3L
  rw [hEq] at hRunL
  obtain ⟨_, sM4L, hM4L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sM4, hM4, hEq⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) hM4L
  rw [hEq] at hRunL
  obtain ⟨_, sM5L, hM5L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sM5, hM5, hEq⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) hM5L
  rw [hEq] at hRunL
  obtain ⟨_, sM6L, hM6L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sM6, hM6, hEq⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) hM6L
  rw [hEq] at hRunL
  obtain ⟨_, sI0L, hI0L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sI0, hI0, hEq⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) hI0L
  rw [hEq] at hRunL
  obtain ⟨_, sI1L, hI1L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sI1, hI1, hEq⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) hI1L
  rw [hEq] at hRunL
  obtain ⟨_, sI2L, hI2L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sI2, hI2, hEq⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) hI2L
  rw [hEq] at hRunL
  obtain ⟨_, sI3L, hI3L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sI3, hI3, hEq⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) hI3L
  rw [hEq] at hRunL
  obtain ⟨_, sI4L, hI4L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sI4, hI4, hEq⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) hI4L
  rw [hEq] at hRunL
  obtain ⟨_, sI5L, hI5L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sI5, hI5, hEq⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) hI5L
  rw [hEq] at hRunL
  obtain ⟨_, sI6L, hI6L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sI6, hI6, hEq⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) hI6L
  rw [hEq] at hRunL
  obtain ⟨_, sIxL, hIxL, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sIx, hIx, hEq⟩ := sw_ok_back (SwapCpiFree.writeInstruction _ _ _ _ _ _) hIxL
  rw [hEq] at hRunL
  obtain ⟨_, sSdL, hSdL, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨sSd, hSd, hEq⟩ := sw_ok_back hSeedsSw hSdL
  rw [hEq] at hRunL
  obtain ⟨rc, sInvL, hInvL, hReqL⟩ := (bind_ok_iff ..).mp hRunL
  have hRc0 : rc = 0 := by
    unfold SolanaM.require at hReqL
    cases hEqB : (rc == 0) with
    | false =>
      rw [hEqB] at hReqL
      cases hReqL
    | true => exact beq_iff_eq.mp hEqB
  subst hRc0
  have hsPostL : tL = sInvL := ro_require _ _ _ _ _ hReqL
  subst hsPostL
  -- Staging MemOnlyIn facts on `sD → sSd`
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hBufAdd (k : UInt64) (hk : k.toNat ≤ 560) : (buf + k).toNat = buf.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h544n : (544 : UInt64).toNat = 544 := rfl
  have h545 : (544 : UInt64) + 1 = 545 := by decide
  have h545n : (545 : UInt64).toNat = 545 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h152n : (152 : UInt64).toNat = 152 := rfl
  have hA40 := hBufAdd 40 (by decide)
  have hA152 := hBufAdd 152 (by decide)
  have hA544 := hBufAdd 544 (by decide)
  have hA545 := hBufAdd 545 (by decide)
  have hMD0 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sD sD0 :=
    moi_storeU8 hD0 (by
      rw [UInt64.add_zero, hA544]
      omega)
  have hMD1 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sD0 sD1 :=
    moi_storeU64_span hD1 (by
      rw [UInt64.add_assoc, h545, hA545]
      omega) fun x _ hx2 => by
      rw [UInt64.add_assoc, h545, hA545] at hx2
      omega
  have hMeta0 := moi_writeMeta hM0 (by omega)
  have hMeta (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 16 ≤ 112)
      {u v : SvmState} {a : AccountView} {w sg0 : UInt8}
      (h : writeMeta (buf + 40 + o) a w sg0 u = .ok () v) :
      MemOnlyIn (fun x => buf.toNat + 40 ≤ x.toNat ∧ x.toNat < buf.toNat + 152) u v := by
    have hAo : (buf + 40 + o).toNat = buf.toNat + 40 + on := by
      have h1 := u64_add_toNat_noWrap (a := buf + 40) (b := o) (by omega)
      rw [hA40, hOn] at h1
      exact h1
    exact moi_mono (moi_writeMeta h (by omega)) fun _ hx => by omega
  have hInfo0 := moi_writeAccountInfo hI0 (by omega)
  have hInfo (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 56 ≤ 392)
      {u v : SvmState} {a : AccountView}
      (h : writeAccountInfo (buf + 152 + o) a u = .ok () v) :
      MemOnlyIn (fun x => buf.toNat + 152 ≤ x.toNat ∧ x.toNat < buf.toNat + 544) u v := by
    have hAo : (buf + 152 + o).toNat = buf.toNat + 152 + on := by
      have h1 := u64_add_toNat_noWrap (a := buf + 152) (b := o) (by omega)
      rw [hA152, hOn] at h1
      exact h1
    exact moi_mono (moi_writeAccountInfo h (by omega)) fun _ hx => by omega
  obtain ⟨hMIx, _⟩ := moi_writeInstruction hIx (by omega)
  obtain ⟨hBufDpIx, hBufDlIx⟩ := moi_writeInstruction_dp_dl hIx (by omega)
  have hMSd := hSeedsMoi sIx sSd hSd
  have hMToM6 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sD sM6 :=
    moi_trans hMD0 (moi_trans hMD1 (moi_trans (moi_stackWrite (by omega) hMeta0)
      (moi_trans (moi_mono (hMeta 16 16 rfl (by omega) hM1) fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 32 32 rfl (by omega) hM2) fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 48 48 rfl (by omega) hM3) fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 64 64 rfl (by omega) hM4) fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 80 80 rfl (by omega) hM5) fun _ hx => by omega)
        (moi_mono (hMeta 96 96 rfl (by omega) hM6) fun _ hx => by omega))))))))
  have hMToSd : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sD sSd :=
    moi_trans hMToM6 (moi_trans (moi_stackWrite (by omega) hInfo0)
      (moi_trans (moi_mono (hInfo 56 56 rfl (by omega) hI1) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 112 112 rfl (by omega) hI2) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 168 168 rfl (by omega) hI3) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 224 224 rfl (by omega) hI4) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 280 280 rfl (by omega) hI5) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 336 336 rfl (by omega) hI6) fun _ hx => by omega)
      (moi_trans (moi_stackWrite (by omega) hMIx) (moi_mono hMSd fun _ hx => hx.2)))))))))
  have hHdrM6 : ∀ (i : Fin ms.length) (x : Ptr), (S.slots.slotPtr i.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr i.val).toNat + 88 → sM6.mem x = S.slots.sPre.mem x := fun i x hx1 hx2 => by
    have hLo := (S.slots.slot_info (S.nonDup i)).1
    exact (hMToM6.memOut x (by omega)).trans (hHdrD i x hx1 hx2)
  have hHdrSd : ∀ (i : Fin ms.length) (x : Ptr), (S.slots.slotPtr i.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr i.val).toNat + 88 → sSd.mem x = S.slots.sPre.mem x := fun i x hx1 hx2 => by
    have hLo := (S.slots.slot_info (S.nonDup i)).1
    exact (hMToSd.memOut x (by omega)).trans (hHdrD i x hx1 hx2)
  have hCpiSd : sSd.cpiHandler = realCoreCpi pid core := hMToSd.cpi.trans hCpiD
  have hDirSd : sSd.linkedCalleeProgs = [] := hMToSd.direct.trans hDirD
  obtain ⟨_, _, _, sInvD, hInvD, _, _⟩ := sysInvokeSignedC_linked_to_direct hCpiSd hDirSd hInvL
  have hClAndAt := cpi7_infos_clean S (by omega) hNd hI0 hI1 hI2 hI3 hI4 hI5 hI6
    (fun x hx1 hx2 => (hMSd.memOut x (by omega)).trans (hMIx.memOut x (by omega)))
    (hdr_dataLens_and_marks S hHdrM6).1 (hdr_dataLens_and_marks S hHdrSd).2
  have hInfosInSlots : ∀ info ∈ decodeCpiInfos sSd.mem (buf + 152) 7,
      ∃ j : Fin ms.length,
        info.keyPtr = S.slots.slotPtr j.val + 8 ∧ info.ownerPtr = S.slots.slotPtr j.val + 40 ∧
        info.lamportsPtr = S.slots.slotPtr j.val + 72 ∧ info.dataPtr = S.slots.slotPtr j.val + 88 ∧
        info.dataLen = UInt64.ofNat (S.slots.acct j).data.size := by
    intro info hIn
    obtain ⟨k, hkLt, hEqK⟩ := List.mem_iff_getElem.mp hIn
    have h7 : (decodeCpiInfos sSd.mem (buf + 152) 7).length = 7 := rfl
    have hk7 : k < 7 := h7 ▸ hkLt
    have hAt := hClAndAt.2 ⟨k, hk7⟩
    dsimp only at hAt
    rw [hEqK] at hAt
    exact ⟨([j0, j1, j2, j3, j4, j5, j6] : List (Fin ms.length))[k]'hk7,
      hAt.2.1, hAt.2.2.1, hAt.2.2.2.1, hAt.2.2.2.2.1, hAt.2.2.2.2.2⟩
  have hSdPres64 (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 8 ≤ 40) :
      memReadU64 sSd.mem (buf + o) = memReadU64 sIx.mem (buf + o) := by
    rw [memReadU64_eq_readU64 (s := sSd), memReadU64_eq_readU64 (s := sIx)]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAo : (buf + o).toNat = buf.toNat + on := by
      rw [hBufAdd o (by omega), hOn]
    have hAk := u64_add_toNat_noWrap (a := buf + o) (b := UInt64.ofNat k) (by omega)
    exact hMSd.memOut _ (by omega)
  have hDpSd : memReadU64 sSd.mem (buf + 24) = buf + 544 :=
    (hSdPres64 24 24 rfl (by omega)).trans hBufDpIx
  have hDlSd : memReadU64 sSd.mem (buf + 32) = 9 :=
    (hSdPres64 32 32 rfl (by omega)).trans hBufDlIx
  have hNot544 : MemOnlyIn (fun x => x.toNat ≠ buf.toNat + 544) sD0 sSd :=
    moi_trans (moi_storeU64_span hD1 (by
      rw [UInt64.add_assoc, h545, hA545]
      omega)
      (fun x hx1 _ => by
        rw [UInt64.add_assoc, h545, hA545] at hx1
        omega))
      (moi_trans (moi_mono hMeta0 fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 16 16 rfl (by omega) hM1) fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 32 32 rfl (by omega) hM2) fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 48 48 rfl (by omega) hM3) fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 64 64 rfl (by omega) hM4) fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 80 80 rfl (by omega) hM5) fun _ hx => by omega)
      (moi_trans (moi_mono (hMeta 96 96 rfl (by omega) hM6) fun _ hx => by omega)
      (moi_trans (moi_mono hInfo0 fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 56 56 rfl (by omega) hI1) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 112 112 rfl (by omega) hI2) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 168 168 rfl (by omega) hI3) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 224 224 rfl (by omega) hI4) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 280 280 rfl (by omega) hI5) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfo 336 336 rfl (by omega) hI6) fun _ hx => by omega)
      (moi_trans (moi_mono hMIx fun _ hx => by omega)
        (moi_mono hMSd fun _ hx => by omega))))))))))))))))
  have hOpSd : sSd.mem (buf + 544) = op := by
    have h0 : sD0.mem (buf + 544) = op := by
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj hD0
      simp only [SvmState.writeU8, UInt64.add_zero, beq_self_eq_true, ↓reduceIte]
    exact (hNot544.memOut _ (by
      rw [hA544]
      omega)).trans h0
  refine ⟨sInvD, ?_, fun hTypedD => ?_⟩
  · exact (bind_ok_iff ..).mpr ⟨(), sD0, hD0,
      (bind_ok_iff ..).mpr ⟨(), sD1, hD1,
      (bind_ok_iff ..).mpr ⟨(), sM0, hM0,
      (bind_ok_iff ..).mpr ⟨(), sM1, hM1,
      (bind_ok_iff ..).mpr ⟨(), sM2, hM2,
      (bind_ok_iff ..).mpr ⟨(), sM3, hM3,
      (bind_ok_iff ..).mpr ⟨(), sM4, hM4,
      (bind_ok_iff ..).mpr ⟨(), sM5, hM5,
      (bind_ok_iff ..).mpr ⟨(), sM6, hM6,
      (bind_ok_iff ..).mpr ⟨(), sI0, hI0,
      (bind_ok_iff ..).mpr ⟨(), sI1, hI1,
      (bind_ok_iff ..).mpr ⟨(), sI2, hI2,
      (bind_ok_iff ..).mpr ⟨(), sI3, hI3,
      (bind_ok_iff ..).mpr ⟨(), sI4, hI4,
      (bind_ok_iff ..).mpr ⟨(), sI5, hI5,
      (bind_ok_iff ..).mpr ⟨(), sI6, hI6,
      (bind_ok_iff ..).mpr ⟨(), sIx, hIx,
      (bind_ok_iff ..).mpr ⟨(), sSd, hSd,
      (bind_ok_iff ..).mpr ⟨0, sInvD, hInvD, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact linked_cpi_preserves_insOwnedTyped hCorePid hCoreSpl hCore22 hCoreSys hPidSpl hPidSys
      S hTyped rfl hCpiSd hDirSd hInvL hInvD hHdrSd
      hClAndAt.1 hInfosInSlots hDlSd (by
        change sSd.mem (memReadU64 sSd.mem (buf + 24)) = IxOp.depositInsurance ∨
          sSd.mem (memReadU64 sSd.mem (buf + 24)) = IxOp.withdrawInsurance ∨
          sSd.mem (memReadU64 sSd.mem (buf + 24)) = IxOp.depositBuffer ∨
          sSd.mem (memReadU64 sSd.mem (buf + 24)) = IxOp.withdrawBuffer
        rw [hDpSd, hOpSd]
        exact hOpLiq) hTypedD

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
