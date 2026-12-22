/-
  Percolator.Insurance.Proofs.RealCoreOp1 — Linked (`runInsCpiL`) `InsOwnedTyped` preservation
  for `Op 1 Deposit` under real `Percolator.Core.dispatch`.
-/
import Percolator.Insurance.Proofs.RealCoreStage
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.CrossAudit

/-! ### Part 3: Op 1 (`Deposit`) Linked Preservation -/

private theorem op1_post_rec_linked {c : Chain} {pid core : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hCorePid : core ≠ pid) (hCoreSpl : core ≠ splTokenProgId)
    (hCore22 : core ≠ splToken2022ProgId) (hCoreSys : core ≠ systemProgId)
    (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length) (hTyped : InsOwnedTyped c pid)
    {kind : UInt8} {amount minted newTotSh nav : UInt64} {sD0 sRecD sPostL : SvmState}
    (hS0Mem : sD0.mem = S.slots.sPre.mem)
    (hSpRec : sRecD.stackSp = STACK_MEM_HI)
    (hMRec : MemOnlyIn (StkOrData01 S (by omega)) sD0 sRecD)
    (hCpi0 : sD0.cpiHandler = realCoreCpi pid core) (hDir0 : sD0.linkedCalleeProgs = [])
    (hPostRecL : (do
        let oldRecSh ← loadU64 (S.slots.dataPtr 1) InsRecOff.shares
        let oldMin ← loadU64 (S.slots.dataPtr 1) InsRecOff.minShares
        let newRecSh ← checkedAdd64 oldRecSh minted
        let curSlot ← InsuranceModule.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU64 (S.slots.dataPtr 0) InsPoolOff.totalShares newTotSh
        storeU64 (S.slots.dataPtr 1) InsRecOff.shares newRecSh
        storeU32 (S.slots.dataPtr 1) InsRecOff.lastDepositBucket curBucket.toUInt32
        storeU64 (S.slots.dataPtr 1) InsRecOff.lastDepositSlot curSlot
        storeU64 (S.slots.dataPtr 1) InsRecOff.startSlot curSlot
        let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
        storeU64 (S.slots.dataPtr 1) InsRecOff.minShares newMin
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 (S.slots.slotPtr 3)
        storeU64 accs7 8 (S.slots.slotPtr 4)
        storeU64 accs7 16 (S.slots.slotPtr 2)
        storeU64 accs7 24 (S.slots.slotPtr 5)
        storeU64 accs7 32 (S.slots.slotPtr 6)
        storeU64 accs7 40 (S.slots.slotPtr 7)
        storeU64 accs7 48 (S.slots.slotPtr 8)
        cpiDepositInsurance (S.slots.slotPtr 9) accs7 amount (poolDepositOp kind)
        log64 EVT_INS_DEPOSIT amount minted newTotSh nav)
      (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] sRecD) = .ok () sPostL) :
    ∃ sPostD, (do
        let oldRecSh ← loadU64 (S.slots.dataPtr 1) InsRecOff.shares
        let oldMin ← loadU64 (S.slots.dataPtr 1) InsRecOff.minShares
        let newRecSh ← checkedAdd64 oldRecSh minted
        let curSlot ← InsuranceModule.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU64 (S.slots.dataPtr 0) InsPoolOff.totalShares newTotSh
        storeU64 (S.slots.dataPtr 1) InsRecOff.shares newRecSh
        storeU32 (S.slots.dataPtr 1) InsRecOff.lastDepositBucket curBucket.toUInt32
        storeU64 (S.slots.dataPtr 1) InsRecOff.lastDepositSlot curSlot
        storeU64 (S.slots.dataPtr 1) InsRecOff.startSlot curSlot
        let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
        storeU64 (S.slots.dataPtr 1) InsRecOff.minShares newMin
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 (S.slots.slotPtr 3)
        storeU64 accs7 8 (S.slots.slotPtr 4)
        storeU64 accs7 16 (S.slots.slotPtr 2)
        storeU64 accs7 24 (S.slots.slotPtr 5)
        storeU64 accs7 32 (S.slots.slotPtr 6)
        storeU64 accs7 40 (S.slots.slotPtr 7)
        storeU64 accs7 48 (S.slots.slotPtr 8)
        cpiDepositInsurance (S.slots.slotPtr 9) accs7 amount (poolDepositOp kind)
        log64 EVT_INS_DEPOSIT amount minted newTotSh nav) sRecD = .ok () sPostD ∧
      (InsOwnedTyped (commitTx c ms sg sPostD) pid → InsOwnedTyped (commitTx c ms sg sPostL) pid) := by
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  dsimp only at hInf0 hInf1
  have hD0NW : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hD1NW : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  obtain ⟨oldRecSh, hOR, hPostRecL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hPostRecL
  obtain ⟨oldMin, hOM, hPostRecL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hPostRecL
  obtain ⟨newRecSh, hNR, hPostRecL⟩ := sw_ro_peel (ro_checkedAdd64 _ _) (SwapCpiFree.checkedAdd64 _ _) hPostRecL
  obtain ⟨curSlot, sClkL, hClkL, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sClk, hClk, hEq⟩ := sw_ok_back sw_getClockSlot hClkL
  rw [hEq] at hPostRecL
  obtain ⟨hMClk, hSpClk⟩ := moi_getClockSlot hSpRec hClk
  obtain ⟨_, sSt0L, hSt0L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sSt0, hSt0, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hSt0L
  rw [hEq] at hPostRecL
  obtain ⟨_, sSt1L, hSt1L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sSt1, hSt1, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hSt1L
  rw [hEq] at hPostRecL
  obtain ⟨_, sSt2L, hSt2L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sSt2, hSt2, hEq⟩ := sw_ok_back (SwapCpiFree.storeU32 _ _ _) hSt2L
  rw [hEq] at hPostRecL
  obtain ⟨_, sSt3L, hSt3L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sSt3, hSt3, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hSt3L
  rw [hEq] at hPostRecL
  obtain ⟨_, sSt4L, hSt4L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sSt4, hSt4, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hSt4L
  rw [hEq] at hPostRecL
  obtain ⟨_, sSt5L, hSt5L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sSt5, hSt5, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hSt5L
  rw [hEq] at hPostRecL
  obtain ⟨accs7, sA0L, hA0L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sA0, hA0, hEq⟩ := sw_ok_back (SwapCpiFree.stackAlloc 56) hA0L
  rw [hEq] at hPostRecL
  obtain ⟨_, sA1L, hA1L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sA1, hA1, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA1L
  rw [hEq] at hPostRecL
  obtain ⟨_, sA2L, hA2L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sA2, hA2, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA2L
  rw [hEq] at hPostRecL
  obtain ⟨_, sA3L, hA3L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sA3, hA3, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA3L
  rw [hEq] at hPostRecL
  obtain ⟨_, sA4L, hA4L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sA4, hA4, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA4L
  rw [hEq] at hPostRecL
  obtain ⟨_, sA5L, hA5L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sA5, hA5, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA5L
  rw [hEq] at hPostRecL
  obtain ⟨_, sA6L, hA6L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sA6, hA6, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA6L
  rw [hEq] at hPostRecL
  obtain ⟨_, sA7L, hA7L, hPostRecL⟩ := (bind_ok_iff ..).mp hPostRecL
  obtain ⟨sA7, hA7, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA7L
  rw [hEq] at hPostRecL
  obtain ⟨_, sCpiL, hCpiL, hLogL⟩ := (bind_ok_iff ..).mp hPostRecL
  have hLogLMem : sPostL.mem = sCpiL.mem := by
    unfold log64 sysLog64 at hLogL
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hLogL
    rfl
  have hSpSt5 : sSt5.stackSp = STACK_MEM_HI - 40 := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt0
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt1
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt2
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt3
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt4
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt5
    exact hSpClk
  have hAl56 : ((56 : UInt64) + 7 &&& 18446744073709551608) = 56 := by decide
  obtain ⟨hAccsEq, hsA0Eq⟩ := SvmStep.ok.inj hA0
  rw [hAl56, hSpSt5] at hAccsEq hsA0Eq
  have hSub4056 : (STACK_MEM_HI - 40 : UInt64) - 56 = STACK_MEM_HI - 96 := by decide
  rw [hSub4056] at hAccsEq hsA0Eq
  subst hAccsEq
  have hSpA7 : sA7.stackSp = STACK_MEM_HI - 96 := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hA1
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hA2
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hA3
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hA4
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hA5
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hA6
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hA7
    rw [← hsA0Eq]
    rfl
  have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hSub96 : (STACK_MEM_HI - 96).toNat = 0x300000000 - 96 := stackSub_toNat 96 (by decide)
  have hRecU64 (off : UInt64) (ho : off.toNat + 8 ≤ 136) {u v : SvmState} {w : UInt64}
      (h : storeU64 (S.slots.dataPtr 1) off w u = .ok () v) :
      MemOnlyIn (StkOrData01 S (by omega)) u v := by
    have hA : (S.slots.dataPtr 1 + off).toNat = (S.slots.dataPtr 1).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hAccsU64 (o : UInt64) (ho : o.toNat + 8 ≤ 56) {u v : SvmState} {w : UInt64}
      (h : storeU64 (STACK_MEM_HI - 96) o w u = .ok () v) :
      MemOnlyIn (StkOrData01 S (by omega)) u v := by
    have hA : (STACK_MEM_HI - 96 + o).toNat = (STACK_MEM_HI - 96).toNat + o.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) fun x _ hx2 => Or.inl (by omega)
  have hMA7 : MemOnlyIn (StkOrData01 S (by omega)) sD0 sA7 := by
    have hOff16 : InsPoolOff.totalShares.toNat = 16 := rfl
    have hA16' : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat = (S.slots.dataPtr 0).toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    have hMSt0 : MemOnlyIn (StkOrData01 S (by omega)) sClk sSt0 :=
      moi_storeU64_span (p := S.slots.dataPtr 0) (off := InsPoolOff.totalShares) hSt0 (by omega)
        (fun x hx1 hx2 => Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hOff4 : InsRecOff.lastDepositBucket.toNat = 4 := rfl
    have hA4' : (S.slots.dataPtr 1 + InsRecOff.lastDepositBucket).toNat = (S.slots.dataPtr 1).toNat + 4 :=
      u64_add_toNat_noWrap (by omega)
    have hMSt2 : MemOnlyIn (StkOrData01 S (by omega)) sSt1 sSt2 :=
      moi_storeU32_span (p := S.slots.dataPtr 1) (off := InsRecOff.lastDepositBucket) hSt2 (by omega)
        (fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩))
    exact moi_trans hMRec (moi_trans (moi_mono hMClk fun _ hx => Or.inl hx)
      (moi_trans hMSt0 (moi_trans (hRecU64 InsRecOff.shares (by decide) hSt1)
      (moi_trans hMSt2 (moi_trans (hRecU64 InsRecOff.lastDepositSlot (by decide) hSt3)
      (moi_trans (hRecU64 InsRecOff.startSlot (by decide) hSt4)
      (moi_trans (hRecU64 InsRecOff.minShares (by decide) hSt5)
      (moi_trans (by
        rw [← hsA0Eq]
        exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)
      (moi_trans (hAccsU64 0 (by decide) hA1)
      (moi_trans (hAccsU64 8 (by decide) hA2)
      (moi_trans (hAccsU64 16 (by decide) hA3)
      (moi_trans (hAccsU64 24 (by decide) hA4)
      (moi_trans (hAccsU64 32 (by decide) hA5)
      (moi_trans (hAccsU64 40 (by decide) hA6) (hAccsU64 48 (by decide) hA7)))))))))))))))
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := accs7_stage_reads hA1 hA2 hA3 hA4 hA5 hA6 hA7
  unfold cpiDepositInsurance at hCpiL
  obtain ⟨v0, hv0, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
  have hv0' : v0 = S.slots.slotPtr 3 := (SvmStep.ok.inj hv0).1.symm.trans r0
  subst hv0'
  obtain ⟨v1, hv1, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
  have hv1' : v1 = S.slots.slotPtr 4 := (SvmStep.ok.inj hv1).1.symm.trans r1
  subst hv1'
  obtain ⟨v2, hv2, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
  have hv2' : v2 = S.slots.slotPtr 2 := (SvmStep.ok.inj hv2).1.symm.trans r2
  subst hv2'
  obtain ⟨v3, hv3, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
  have hv3' : v3 = S.slots.slotPtr 5 := (SvmStep.ok.inj hv3).1.symm.trans r3
  subst hv3'
  obtain ⟨v4, hv4, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
  have hv4' : v4 = S.slots.slotPtr 6 := (SvmStep.ok.inj hv4).1.symm.trans r4
  subst hv4'
  obtain ⟨v5, hv5, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
  have hv5' : v5 = S.slots.slotPtr 7 := (SvmStep.ok.inj hv5).1.symm.trans r5
  subst hv5'
  obtain ⟨v6, hv6, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
  have hv6' : v6 = S.slots.slotPtr 8 := (SvmStep.ok.inj hv6).1.symm.trans r6
  subst hv6'
  obtain ⟨buf, sBufL, hBufL, hCpiL⟩ := (bind_ok_iff ..).mp hCpiL
  obtain ⟨sBuf, hBuf, hEq⟩ := sw_ok_back (SwapCpiFree.stackAlloc 560) hBufL
  rw [hEq] at hCpiL
  have hAl560 : ((560 : UInt64) + 7 &&& 18446744073709551608) = 560 := by decide
  obtain ⟨hBufEq, hsBufEq⟩ := SvmStep.ok.inj hBuf
  rw [hAl560, hSpA7] at hBufEq hsBufEq
  have hBuf656 : (STACK_MEM_HI - 96 : UInt64) - 560 = STACK_MEM_HI - 656 := by decide
  rw [hBuf656] at hBufEq hsBufEq
  subst hBufEq
  have hSub656 : (STACK_MEM_HI - 656).toNat = 0x300000000 - 656 := stackSub_toNat 656 (by decide)
  have hMBuf : MemOnlyIn (StkOrData01 S (by omega)) sD0 sBuf :=
    moi_trans hMA7 (by
      rw [← hsBufEq]
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)
  have hOpDep : poolDepositOp kind = IxOp.depositInsurance ∨ poolDepositOp kind = IxOp.withdrawInsurance ∨
      poolDepositOp kind = IxOp.depositBuffer ∨ poolDepositOp kind = IxOp.withdrawBuffer := by
    unfold poolDepositOp
    cases (kind == 0)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
  have hNdDep : ([⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩,
      ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : List (Fin ms.length)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff,
      List.nodup_nil, and_true]
    decide
  obtain ⟨sCpiD, hStageD, hTransfer⟩ := sw_cpi7_stage_linked hCorePid hCoreSpl hCore22 hCoreSys
    hPidSpl hPidSys S hTyped (buf := STACK_MEM_HI - 656) (by omega) hNdDep hOpDep
    (seedsM := pure ()) (SwapCpiFree.pure ())
    (fun u v h => by
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      exact moi_refl u)
    (hMBuf.cpi.trans hCpi0) (hMBuf.direct.trans hDir0)
    (hdr_eq_of_stkOrData01 S (by omega) hS0Mem hMBuf) hCpiL
  have hCpiD : cpiDepositInsurance (S.slots.slotPtr 9) (STACK_MEM_HI - 96) amount
      (poolDepositOp kind) sA7 = .ok () sCpiD := by
    unfold cpiDepositInsurance
    exact (bind_ok_iff ..).mpr ⟨_, sA7, hv0, (bind_ok_iff ..).mpr ⟨_, sA7, hv1,
      (bind_ok_iff ..).mpr ⟨_, sA7, hv2, (bind_ok_iff ..).mpr ⟨_, sA7, hv3,
      (bind_ok_iff ..).mpr ⟨_, sA7, hv4, (bind_ok_iff ..).mpr ⟨_, sA7, hv5,
      (bind_ok_iff ..).mpr ⟨_, sA7, hv6, (bind_ok_iff ..).mpr ⟨_, sBuf, hBuf, hStageD⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨sPostD, hLogD, hLogDMem⟩ : ∃ sPostD,
      log64 EVT_INS_DEPOSIT amount minted newTotSh nav sCpiD = .ok () sPostD ∧ sPostD.mem = sCpiD.mem :=
    ⟨_, rfl, rfl⟩
  refine ⟨sPostD, ?_, fun hTD => ?_⟩
  · exact (bind_ok_iff ..).mpr ⟨oldRecSh, sRecD, hOR, (bind_ok_iff ..).mpr ⟨oldMin, sRecD, hOM,
      (bind_ok_iff ..).mpr ⟨newRecSh, sRecD, hNR, (bind_ok_iff ..).mpr ⟨curSlot, sClk, hClk,
      (bind_ok_iff ..).mpr ⟨(), sSt0, hSt0, (bind_ok_iff ..).mpr ⟨(), sSt1, hSt1,
      (bind_ok_iff ..).mpr ⟨(), sSt2, hSt2, (bind_ok_iff ..).mpr ⟨(), sSt3, hSt3,
      (bind_ok_iff ..).mpr ⟨(), sSt4, hSt4, (bind_ok_iff ..).mpr ⟨(), sSt5, hSt5,
      (bind_ok_iff ..).mpr ⟨_, sA0, hA0, (bind_ok_iff ..).mpr ⟨(), sA1, hA1,
      (bind_ok_iff ..).mpr ⟨(), sA2, hA2, (bind_ok_iff ..).mpr ⟨(), sA3, hA3,
      (bind_ok_iff ..).mpr ⟨(), sA4, hA4, (bind_ok_iff ..).mpr ⟨(), sA5, hA5,
      (bind_ok_iff ..).mpr ⟨(), sA6, hA6, (bind_ok_iff ..).mpr ⟨(), sA7, hA7,
      (bind_ok_iff ..).mpr ⟨(), sCpiD, hCpiD, hLogD⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · rw [commitTx_eq_of_mem_eq c ms sg (s1 := sPostL) (s2 := sCpiL) hLogLMem]
    rw [commitTx_eq_of_mem_eq c ms sg (s1 := sPostD) (s2 := sCpiD) hLogDMem] at hTD
    exact hTransfer hTD

theorem op1_linked_typed {c : Chain} {pid core : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hCorePid : core ≠ pid) (hCoreSpl : core ≠ splTokenProgId)
    (hCore22 : core ≠ splToken2022ProgId) (hCoreSys : core ≠ systemProgId)
    (hPidNz : pid ≠ Pubkey.zero) (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (S : LocalTxSetup c ms sg ix pid) (hLive : InsLive c ms) (hTyped : InsOwnedTyped c pid)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hOkL : insCpiOkL c pid ms sg ix (realCoreCpi pid core) [pubkeyToBytes core] = true) :
    InsOwnedTyped (runInsCpiL c pid ms sg ix (realCoreCpi pid core) [pubkeyToBytes core]) pid := by
  let cpi := realCoreCpi pid core
  let linked := [pubkeyToBytes core]
  let sD0 := serializeTxWithCpi c ms sg ix pid cpi
  let sL0 := swapCpi cpi linked sD0
  have hsLDef : { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked } = sL0 := rfl
  obtain ⟨sPostL, hDispL⟩ : ∃ sPostL, InsuranceModule.dispatch ACC_MEM_LO sL0 = .ok () sPostL := by
    unfold insCpiOkL Contract.succeeded at hOkL
    rw [hsLDef] at hOkL
    cases hD : InsuranceModule.dispatch ACC_MEM_LO sL0 with
    | err _ _ =>
      rw [hD] at hOkL
      cases hOkL
    | ok _ sPostL => exact ⟨sPostL, rfl⟩
  have hvC : ValidSerializedInput sD0 ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq (s1 := serializeTx c ms sg ix pid) (s2 := sD0) rfl
      (S.bounds.valid_input pid)
  have hParseIx := hvC.parseIxOnly_valid
  have hOp1Rd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0 sD0 = .ok 1 sD0 := by
    have hB := S.ixByte 0 hIx
    have h0 : (serializeTx c ms sg ix pid).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
      simpa only [TxBuilderAuto.ixSlice, TxSlotBundle.specs, TxSlotBundle.sPre,
        UInt64.toNat_zero] using hB
    show SvmStep.ok ((serializeTx c ms sg ix pid).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0)) sD0 = .ok 1 sD0
    rw [h0, hOp]
  -- Peel `dispatch` → `peekPoolKind` → `handleDepositK kind`
  have hDispL0 := hDispL
  unfold InsuranceModule.dispatch at hDispL
  obtain ⟨ixRes, hIxD, hDispL⟩ := sw_ro_peel (ro_parseIxOnly _) (SwapCpiFree.parseIxOnly _) hDispL
  have hIxEq := (SvmStep.ok.inj (hIxD.symm.trans hParseIx)).1
  subst hIxEq
  obtain ⟨_, hGe1D, hDispL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDispL
  obtain ⟨opV, hOpD, hDispL⟩ := sw_ro_peel (ro_loadU8 _ _) (SwapCpiFree.loadU8 _ _) hDispL
  have hOpEq := (SvmStep.ok.inj (hOpD.symm.trans hOp1Rd)).1
  subst hOpEq
  unfold handleDeposit at hDispL
  obtain ⟨kind, hKindD, hDepL⟩ := sw_ro_peel (ro_peekPoolKind _) (sw_peekPoolKind _) hDispL
  unfold handleDepositK at hDepL
  obtain ⟨ixRes2, hIx2D, hDepL⟩ := sw_ro_peel (ro_parseIxOnly _) (SwapCpiFree.parseIxOnly _) hDepL
  have hIx2Eq := (SvmStep.ok.inj (hIx2D.symm.trans hParseIx)).1
  subst hIx2Eq
  obtain ⟨_, hReq10, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  have h10 : 10 ≤ ms.length := by
    have hAnd : (UInt64.ofNat (txAccSpecs c ms sg).length ≥ 10) := by
      unfold SolanaM.require at hReq10
      cases hB : (decide (UInt64.ofNat (txAccSpecs c ms sg).length ≥ 10) &&
          (UInt64.ofNat ix.size == 9 || decide (UInt64.ofNat ix.size ≥ 17))) with
      | false =>
        rw [hB] at hReq10
        cases hReq10
      | true => exact decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hB).1
    have hToN := UInt64.le_iff_toNat_le.mp hAnd
    have h10n : (10 : UInt64).toNat = 10 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hvC.lenLt64, txAccSpecs_length, h10n] at hToN
    exact hToN
  have hNext (j : Nat) (hj : j + 1 < ms.length) :
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) sD0 =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j + 1)) sD0 :=
    hvC.nextCursor_at (by
      rw [txAccSpecs_length]
      omega)
  obtain ⟨s1, hN1, hDepL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hDepL
  have hs1 := (SvmStep.ok.inj (hN1.symm.trans (hNext 0 (by omega)))).1
  subst hs1
  obtain ⟨s2, hN2, hDepL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hDepL
  have hs2 := (SvmStep.ok.inj (hN2.symm.trans (hNext 1 (by omega)))).1
  subst hs2
  obtain ⟨s3, hN3, hDepL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hDepL
  have hs3 := (SvmStep.ok.inj (hN3.symm.trans (hNext 2 (by omega)))).1
  subst hs3
  obtain ⟨s4, hN4, hDepL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hDepL
  have hs4 := (SvmStep.ok.inj (hN4.symm.trans (hNext 3 (by omega)))).1
  subst hs4
  obtain ⟨s5, hN5, hDepL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hDepL
  have hs5 := (SvmStep.ok.inj (hN5.symm.trans (hNext 4 (by omega)))).1
  subst hs5
  obtain ⟨s6, hN6, hDepL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hDepL
  have hs6 := (SvmStep.ok.inj (hN6.symm.trans (hNext 5 (by omega)))).1
  subst hs6
  obtain ⟨s7, hN7, hDepL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hDepL
  have hs7 := (SvmStep.ok.inj (hN7.symm.trans (hNext 6 (by omega)))).1
  subst hs7
  obtain ⟨s8, hN8, hDepL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hDepL
  have hs8 := (SvmStep.ok.inj (hN8.symm.trans (hNext 7 (by omega)))).1
  subst hs8
  obtain ⟨s9, hN9, hDepL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hDepL
  have hs9 := (SvmStep.ok.inj (hN9.symm.trans (hNext 8 (by omega)))).1
  subst hs9
  -- Peel all read-only checks up to `rMagic ← loadU32 rData InsRecOff.magic`
  obtain ⟨_, hND0, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨_, hND1, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨_, hND2, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨_, hND3, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨_, hND4, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨_, hND5, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨_, hND6, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨_, hND7, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨_, hND8, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨_, hND9, hDepL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hDepL
  obtain ⟨bW0, hW0, hDepL⟩ := sw_ro_peel (ro_isWritable _) (SwapCpiFree.isWritable _) hDepL
  obtain ⟨_, hW0r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bW1, hW1, hDepL⟩ := sw_ro_peel (ro_isWritable _) (SwapCpiFree.isWritable _) hDepL
  obtain ⟨_, hW1r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bS2, hS2, hDepL⟩ := sw_ro_peel (ro_isSigner _) (SwapCpiFree.isSigner _) hDepL
  obtain ⟨_, hS2r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bW3, hW3, hDepL⟩ := sw_ro_peel (ro_isWritable _) (SwapCpiFree.isWritable _) hDepL
  obtain ⟨_, hW3r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bW4, hW4, hDepL⟩ := sw_ro_peel (ro_isWritable _) (SwapCpiFree.isWritable _) hDepL
  obtain ⟨_, hW4r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bW5, hW5, hDepL⟩ := sw_ro_peel (ro_isWritable _) (SwapCpiFree.isWritable _) hDepL
  obtain ⟨_, hW5r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bW7, hW7, hDepL⟩ := sw_ro_peel (ro_isWritable _) (SwapCpiFree.isWritable _) hDepL
  obtain ⟨_, hW7r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨_, hChkP, hDepL⟩ := sw_ro_peel (ro_checkInsPool _ _) (sw_checkInsPool _ _) hDepL
  obtain ⟨_, hChkT, hDepL⟩ := sw_ro_peel (ro_checkTokenOr2022 _ _) (sw_checkTokenOr2022 _ _) hDepL
  obtain ⟨amount, hAmt, hDepL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hDepL
  obtain ⟨_, hAmtR, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  have hPeelIf : ∀ {α : Type} {P : Prop} [Decidable P] {m : SolanaM α} {d : α} {k : α → SolanaM Unit},
      ReadOnly m → SwapCpiFree m →
      (if P then (m >>= k) else (pure d >>= k)) sL0 = .ok () sPostL →
      ∃ v : α, (if P then m else pure d) sD0 = .ok v sD0 ∧ k v sL0 = .ok () sPostL := by
    intro α P _ m d k hRO hSw h
    by_cases hp : P
    · rw [ite_eq_left hp] at h
      obtain ⟨v, hv1, hk⟩ := sw_ro_peel hRO hSw h
      refine ⟨v, ?_, hk⟩
      rw [ite_eq_left hp]
      exact hv1
    · rw [ite_eq_right hp] at h
      obtain ⟨v, hv1, hk⟩ := sw_ro_peel (ro_pure _) (SwapCpiFree.pure _) h
      refine ⟨v, ?_, hk⟩
      rw [ite_eq_right hp]
      exact hv1
  obtain ⟨minShares, hMinSh, hDepL⟩ := hPeelIf (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hDepL
  obtain ⟨bP9, hP9, hDepL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hDepL
  obtain ⟨_, hP9r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bP3, hP3, hDepL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hDepL
  obtain ⟨_, hP3r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bP4, hP4, hDepL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hDepL
  obtain ⟨_, hP4r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bP6, hP6, hDepL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hDepL
  obtain ⟨_, hP6r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨bM0, hM0, hDepL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hDepL
  obtain ⟨_, hM0r, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨vML, hML, hDepL⟩ := sw_ro_peel (ro_dataLen _) (SwapCpiFree.dataLen _) hDepL
  obtain ⟨_, hMLr, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨vMM, hMM, hDepL⟩ := sw_ro_peel (ro_loadU32 _ _) (SwapCpiFree.loadU32 _ _) hDepL
  obtain ⟨_, hMMr, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨_, hMId, hDepL⟩ := sw_ro_peel (ro_requireMarketId _ _) (sw_requireMarketId _ _) hDepL
  obtain ⟨vMS, hMS, hDepL⟩ := sw_ro_peel (ro_loadU8 _ _) (SwapCpiFree.loadU8 _ _) hDepL
  obtain ⟨_, hMSr, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨nav, hNav, hDepL⟩ := sw_ro_peel (ro_depositNav _ _) (sw_depositNav _ _) hDepL
  obtain ⟨bRO, hRO, hDepL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hDepL
  obtain ⟨_, hROr, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨vRL, hRL, hDepL⟩ := sw_ro_peel (ro_dataLen _) (SwapCpiFree.dataLen _) hDepL
  obtain ⟨_, hRLr, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨totSh, hTot, hDepL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hDepL
  let mintBranchM : SolanaM (UInt64 × UInt64) :=
    if totSh == 0 then do
      SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
      let m := amount - DEAD_INS_SHARES
      let nTot ← checkedAdd64 nav amount
      pure (m, nTot)
    else do
      SolanaM.require (nav > 0) IErr.poolWipedOut
      let m ← depositMintShares kind (AccountView.dataPtr (S.slots.slotPtr 4)) amount totSh nav
      SolanaM.require (m > 0) PErr.invalidParams
      let nTot ← checkedAdd64 totSh m
      pure (m, nTot)
  have hMintPeel : ∀ {k : UInt64 × UInt64 → SolanaM Unit},
      (if totSh == 0 then do
        SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
        let m := amount - DEAD_INS_SHARES
        let nTot ← checkedAdd64 nav amount
        let x ← pure (m, nTot)
        k x
      else do
        SolanaM.require (nav > 0) IErr.poolWipedOut
        let m ← depositMintShares kind (AccountView.dataPtr (S.slots.slotPtr 4)) amount totSh nav
        SolanaM.require (m > 0) PErr.invalidParams
        let nTot ← checkedAdd64 totSh m
        let x ← pure (m, nTot)
        k x) sL0 = .ok () sPostL →
      ∃ minted newTotSh, mintBranchM sD0 = .ok (minted, newTotSh) sD0 ∧
        k (minted, newTotSh) sL0 = .ok () sPostL := by
    intro k hIn
    by_cases hT0 : (totSh == 0) = true
    · rw [ite_eq_left hT0] at hIn
      obtain ⟨_, h1, hIn⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hIn
      obtain ⟨nTot, h2, hIn⟩ := sw_ro_peel (ro_checkedAdd64 _ _) (SwapCpiFree.checkedAdd64 _ _) hIn
      obtain ⟨p, hP, hIn⟩ := sw_ro_peel (ro_pure _) (SwapCpiFree.pure _) hIn
      have hpEq : p = (amount - DEAD_INS_SHARES, nTot) := (SvmStep.ok.inj hP).1.symm
      subst hpEq
      refine ⟨amount - DEAD_INS_SHARES, nTot, ?_, hIn⟩
      dsimp only [mintBranchM]
      rw [ite_eq_left hT0]
      exact (bind_ok_iff ..).mpr ⟨(), sD0, h1, (bind_ok_iff ..).mpr ⟨nTot, sD0, h2, rfl⟩⟩
    · rw [ite_eq_right hT0] at hIn
      obtain ⟨_, h1, hIn⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hIn
      obtain ⟨m, h2, hIn⟩ := sw_ro_peel (ro_depositMintShares _ _ _ _ _)
        (sw_depositMintShares _ _ _ _ _) hIn
      obtain ⟨_, h3, hIn⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hIn
      obtain ⟨nTot, h4, hIn⟩ := sw_ro_peel (ro_checkedAdd64 _ _) (SwapCpiFree.checkedAdd64 _ _) hIn
      obtain ⟨p, hP, hIn⟩ := sw_ro_peel (ro_pure _) (SwapCpiFree.pure _) hIn
      have hpEq : p = (m, nTot) := (SvmStep.ok.inj hP).1.symm
      subst hpEq
      refine ⟨m, nTot, ?_, hIn⟩
      dsimp only [mintBranchM]
      rw [ite_eq_right hT0]
      exact (bind_ok_iff ..).mpr ⟨(), sD0, h1, (bind_ok_iff ..).mpr ⟨m, sD0, h2,
        (bind_ok_iff ..).mpr ⟨(), sD0, h3, (bind_ok_iff ..).mpr ⟨nTot, sD0, h4, rfl⟩⟩⟩⟩
  obtain ⟨minted, newTotSh, hMintD, hDepL⟩ := hMintPeel hDepL
  dsimp only at hDepL
  obtain ⟨_, hSlip, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
  obtain ⟨rMagic, hRMag, hDepL⟩ := sw_ro_peel (ro_loadU32 _ _) (SwapCpiFree.loadU32 _ _) hDepL
  -- Receipt init or check (writes ONLY slot 1 data `[dataPtr 1, dataPtr 1 + 136)`)
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  dsimp only at hInf0 hInf1
  have hD0NW : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hD1NW : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  let recBranchM : SolanaM Unit :=
    if rMagic == 0 then do
      SolanaM.require (← AccountView.isSigner (S.slots.slotPtr 1)) Err.missingRequiredSignature
      zeroWords (S.slots.dataPtr 1) 0 (InsRecOff.size >>> 3)
      storeU32 (S.slots.dataPtr 1) InsRecOff.magic MAGIC_INS_RECPT
      pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0))
      pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2))
    else do
      SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (S.slots.dataPtr 1 + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0)))
        IErr.poolMismatch
      SolanaM.require (← pubkeyEq (S.slots.dataPtr 1 + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2)))
        PErr.ownerMismatch
  have hRecPeel : ∀ {k : Unit → SolanaM Unit},
      (if rMagic == 0 then do
        SolanaM.require (← AccountView.isSigner (S.slots.slotPtr 1)) Err.missingRequiredSignature
        zeroWords (S.slots.dataPtr 1) 0 (InsRecOff.size >>> 3)
        storeU32 (S.slots.dataPtr 1) InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0))
        let r ← pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2))
        k r
      else do
        SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (S.slots.dataPtr 1 + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0)))
          IErr.poolMismatch
        let r ← SolanaM.require
          (← pubkeyEq (S.slots.dataPtr 1 + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2)))
          PErr.ownerMismatch
        k r) sL0 = .ok () sPostL →
      ∃ sRecD, recBranchM sD0 = .ok () sRecD ∧
        sRecD.stackSp = STACK_MEM_HI ∧ MemOnlyIn (StkOrData01 S (by omega)) sD0 sRecD ∧
        k () (swapCpi cpi linked sRecD) = .ok () sPostL := by
    intro k hDepL
    by_cases hZ0 : (rMagic == 0) = true
    · rw [ite_eq_left hZ0] at hDepL
      obtain ⟨bRS, hRS, hDepL⟩ := sw_ro_peel (ro_isSigner _) (SwapCpiFree.isSigner _) hDepL
      obtain ⟨_, hRSr, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
      obtain ⟨_, sZL, hZL, hDepL⟩ := (bind_ok_iff ..).mp hDepL
      obtain ⟨sZ, hZ, hEq⟩ := sw_ok_back (SwapCpiFree.zeroWords _ _ _) hZL
      rw [hEq] at hDepL
      obtain ⟨_, sML, hML, hDepL⟩ := (bind_ok_iff ..).mp hDepL
      obtain ⟨sM, hM, hEq⟩ := sw_ok_back (SwapCpiFree.storeU32 _ _ _) hML
      rw [hEq] at hDepL
      obtain ⟨_, sPL, hPL, hDepL⟩ := (bind_ok_iff ..).mp hDepL
      obtain ⟨sP, hP, hEq⟩ := sw_ok_back (SwapCpiFree.pubkeyCopy _ _) hPL
      rw [hEq] at hDepL
      obtain ⟨_, sRecL, hOL, hDepL⟩ := (bind_ok_iff ..).mp hDepL
      obtain ⟨sRec, hO, hEq⟩ := sw_ok_back (SwapCpiFree.pubkeyCopy _ _) hOL
      rw [hEq] at hDepL
      have h17 : (InsRecOff.size >>> 3).toNat = 17 := by decide
      have hZero : (0 : UInt64).toNat = 0 := rfl
      have hMZ : MemOnlyIn (StkOrData01 S (by omega)) sD0 sZ :=
        moi_zeroWords 17 0 (InsRecOff.size >>> 3) h17 hZ (by omega)
          fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩)
      have hMM : MemOnlyIn (StkOrData01 S (by omega)) sZ sM :=
        moi_storeU32_span hM (by
          change (S.slots.dataPtr 1 + 0).toNat + 4 ≤ 2 ^ 64
          rw [UInt64.add_zero]
          omega)
          fun x hx1 hx2 => by
            change (S.slots.dataPtr 1 + 0).toNat ≤ x.toNat at hx1
            change x.toNat < (S.slots.dataPtr 1 + 0).toNat + 4 at hx2
            rw [UInt64.add_zero] at hx1 hx2
            exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      have hA16 : (S.slots.dataPtr 1 + InsRecOff.pool).toNat = (S.slots.dataPtr 1).toNat + 16 :=
        u64_add_toNat_noWrap (by
          have : InsRecOff.pool.toNat = 16 := rfl
          omega)
      have hA48 : (S.slots.dataPtr 1 + InsRecOff.owner).toNat = (S.slots.dataPtr 1).toNat + 48 :=
        u64_add_toNat_noWrap (by
          have : InsRecOff.owner.toNat = 48 := rfl
          omega)
      have hMP : MemOnlyIn (StkOrData01 S (by omega)) sM sP :=
        moi_pubkeyCopy hP (by omega) fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩)
      have hMO : MemOnlyIn (StkOrData01 S (by omega)) sP sRec :=
        moi_pubkeyCopy hO (by omega) fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩)
      have hSpZ : sZ.stackSp = STACK_MEM_HI := by
        have hGo : ∀ (n : Nat) (o w : UInt64) {u v : SvmState}, w.toNat = n →
            zeroWords (S.slots.dataPtr 1) o w u = .ok () v → v.stackSp = u.stackSp := by
          intro n
          induction n with
          | zero =>
            intro o w u v hw h
            have hw0 : (w == 0) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp hw)
            rw [zeroWords.eq_def] at h
            simp only [hw0, ↓reduceDIte] at h
            obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
            rfl
          | succ k ih =>
            intro o w u v hw h
            have hNe : ¬ (w == 0) = true := fun h0 => by
              have := beq_iff_eq.mp h0
              subst this
              cases hw
            rw [zeroWords.eq_def] at h
            simp only [hNe] at h
            obtain ⟨_, u1, hu1, hr⟩ := (bind_ok_iff ..).mp h
            have hSub : (w - 1).toNat = k := by
              have h1 : (1 : UInt64).toNat = 1 := rfl
              rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
              have : (1 : UInt64).toNat = 1 := rfl
              omega
            have hu1Sp : u1.stackSp = u.stackSp := by
              obtain ⟨_, rfl⟩ := SvmStep.ok.inj hu1
              rfl
            exact (ih _ _ hSub hr).trans hu1Sp
        exact (hGo 17 0 _ h17 hZ).trans rfl
      have hSpPk : ∀ {d s' : Ptr} {u v : SvmState}, pubkeyCopy d s' u = .ok () v → v.stackSp = u.stackSp := by
        intro d s' u v h
        unfold pubkeyCopy at h
        obtain ⟨_, _, h1, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h1
        obtain ⟨_, _, h2, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h2
        obtain ⟨_, _, h3, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h3
        obtain ⟨_, _, h4, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h4
        obtain ⟨_, _, h5, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h5
        obtain ⟨_, _, h6, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h6
        obtain ⟨_, _, h7, h8⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h7
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h8
        rfl
      have hSpM : sM.stackSp = sZ.stackSp := by
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hM
        rfl
      refine ⟨sRec, ?_, (hSpPk hO).trans ((hSpPk hP).trans (hSpM.trans hSpZ)),
        moi_trans hMZ (moi_trans hMM (moi_trans hMP hMO)), hDepL⟩
      dsimp only [recBranchM]
      rw [ite_eq_left hZ0]
      exact (bind_ok_iff ..).mpr ⟨bRS, sD0, hRS, (bind_ok_iff ..).mpr ⟨(), sD0, hRSr,
        (bind_ok_iff ..).mpr ⟨(), sZ, hZ, (bind_ok_iff ..).mpr ⟨(), sM, hM,
        (bind_ok_iff ..).mpr ⟨(), sP, hP, hO⟩⟩⟩⟩⟩
    · rw [ite_eq_right hZ0] at hDepL
      obtain ⟨_, hE1, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
      obtain ⟨bE2, hE2, hDepL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hDepL
      obtain ⟨_, hE3, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
      obtain ⟨bE4, hE4, hDepL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hDepL
      obtain ⟨_, hE5, hDepL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDepL
      refine ⟨sD0, ?_, rfl, moi_refl sD0, hDepL⟩
      dsimp only [recBranchM]
      rw [ite_eq_right hZ0]
      exact (bind_ok_iff ..).mpr ⟨(), sD0, hE1, (bind_ok_iff ..).mpr ⟨bE2, sD0, hE2,
        (bind_ok_iff ..).mpr ⟨(), sD0, hE3, (bind_ok_iff ..).mpr ⟨bE4, sD0, hE4, hE5⟩⟩⟩⟩
  obtain ⟨sRecD, hRecD, hSpRec, hMRec, hPostRecL⟩ := hRecPeel hDepL
  obtain ⟨sPostD, hPostRecD, hTransfer⟩ := op1_post_rec_linked hCorePid hCoreSpl hCore22 hCoreSys
    hPidSpl hPidSys S h10 hTyped (sD0 := sD0) rfl hSpRec hMRec rfl rfl hPostRecL
  have hBindIf : ∀ {α : Type} {P : Prop} [Decidable P] {m : SolanaM α} {d v : α} {k : α → SolanaM Unit},
      (if P then m else pure d) sD0 = .ok v sD0 → k v sD0 = .ok () sPostD →
      (if P then (m >>= k) else (pure d >>= k)) sD0 = .ok () sPostD := by
    intro α P _ m d v k h1 h2
    by_cases hp : P
    · rw [ite_eq_left hp] at h1 ⊢
      exact (bind_ok_iff ..).mpr ⟨v, sD0, h1, h2⟩
    · rw [ite_eq_right hp] at h1 ⊢
      exact (bind_ok_iff ..).mpr ⟨v, sD0, h1, h2⟩
  have hDepD : handleDepositK kind ACC_MEM_LO sD0 = .ok () sPostD := by
    unfold handleDepositK
    refine (bind_ok_iff ..).mpr ⟨_, sD0, hIx2D, (bind_ok_iff ..).mpr ⟨(), sD0, hReq10,
      (bind_ok_iff ..).mpr ⟨_, sD0, hN1, (bind_ok_iff ..).mpr ⟨_, sD0, hN2,
      (bind_ok_iff ..).mpr ⟨_, sD0, hN3, (bind_ok_iff ..).mpr ⟨_, sD0, hN4,
      (bind_ok_iff ..).mpr ⟨_, sD0, hN5, (bind_ok_iff ..).mpr ⟨_, sD0, hN6,
      (bind_ok_iff ..).mpr ⟨_, sD0, hN7, (bind_ok_iff ..).mpr ⟨_, sD0, hN8,
      (bind_ok_iff ..).mpr ⟨_, sD0, hN9,
      (bind_ok_iff ..).mpr ⟨(), sD0, hND0, (bind_ok_iff ..).mpr ⟨(), sD0, hND1,
      (bind_ok_iff ..).mpr ⟨(), sD0, hND2, (bind_ok_iff ..).mpr ⟨(), sD0, hND3,
      (bind_ok_iff ..).mpr ⟨(), sD0, hND4, (bind_ok_iff ..).mpr ⟨(), sD0, hND5,
      (bind_ok_iff ..).mpr ⟨(), sD0, hND6, (bind_ok_iff ..).mpr ⟨(), sD0, hND7,
      (bind_ok_iff ..).mpr ⟨(), sD0, hND8, (bind_ok_iff ..).mpr ⟨(), sD0, hND9, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    refine (bind_ok_iff ..).mpr ⟨bW0, sD0, hW0, (bind_ok_iff ..).mpr ⟨(), sD0, hW0r,
      (bind_ok_iff ..).mpr ⟨bW1, sD0, hW1, (bind_ok_iff ..).mpr ⟨(), sD0, hW1r,
      (bind_ok_iff ..).mpr ⟨bS2, sD0, hS2, (bind_ok_iff ..).mpr ⟨(), sD0, hS2r,
      (bind_ok_iff ..).mpr ⟨bW3, sD0, hW3, (bind_ok_iff ..).mpr ⟨(), sD0, hW3r,
      (bind_ok_iff ..).mpr ⟨bW4, sD0, hW4, (bind_ok_iff ..).mpr ⟨(), sD0, hW4r,
      (bind_ok_iff ..).mpr ⟨bW5, sD0, hW5, (bind_ok_iff ..).mpr ⟨(), sD0, hW5r,
      (bind_ok_iff ..).mpr ⟨bW7, sD0, hW7, (bind_ok_iff ..).mpr ⟨(), sD0, hW7r,
      (bind_ok_iff ..).mpr ⟨(), sD0, hChkP, (bind_ok_iff ..).mpr ⟨(), sD0, hChkT,
      (bind_ok_iff ..).mpr ⟨amount, sD0, hAmt, (bind_ok_iff ..).mpr ⟨(), sD0, hAmtR,
      hBindIf hMinSh ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    refine (bind_ok_iff ..).mpr ⟨bP9, sD0, hP9, (bind_ok_iff ..).mpr ⟨(), sD0, hP9r,
      (bind_ok_iff ..).mpr ⟨bP3, sD0, hP3, (bind_ok_iff ..).mpr ⟨(), sD0, hP3r,
      (bind_ok_iff ..).mpr ⟨bP4, sD0, hP4, (bind_ok_iff ..).mpr ⟨(), sD0, hP4r,
      (bind_ok_iff ..).mpr ⟨bP6, sD0, hP6, (bind_ok_iff ..).mpr ⟨(), sD0, hP6r,
      (bind_ok_iff ..).mpr ⟨bM0, sD0, hM0, (bind_ok_iff ..).mpr ⟨(), sD0, hM0r,
      (bind_ok_iff ..).mpr ⟨vML, sD0, hML, (bind_ok_iff ..).mpr ⟨(), sD0, hMLr,
      (bind_ok_iff ..).mpr ⟨vMM, sD0, hMM, (bind_ok_iff ..).mpr ⟨(), sD0, hMMr,
      (bind_ok_iff ..).mpr ⟨(), sD0, hMId,
      (bind_ok_iff ..).mpr ⟨vMS, sD0, hMS, (bind_ok_iff ..).mpr ⟨(), sD0, hMSr,
      (bind_ok_iff ..).mpr ⟨nav, sD0, hNav,
      (bind_ok_iff ..).mpr ⟨bRO, sD0, hRO, (bind_ok_iff ..).mpr ⟨(), sD0, hROr,
      (bind_ok_iff ..).mpr ⟨vRL, sD0, hRL, (bind_ok_iff ..).mpr ⟨(), sD0, hRLr,
      (bind_ok_iff ..).mpr ⟨totSh, sD0, hTot, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hBindRec : ∀ {k : Unit → SolanaM Unit}, k () sRecD = .ok () sPostD →
        (if rMagic == 0 then do
          SolanaM.require (← AccountView.isSigner (S.slots.slotPtr 1)) Err.missingRequiredSignature
          zeroWords (S.slots.dataPtr 1) 0 (InsRecOff.size >>> 3)
          storeU32 (S.slots.dataPtr 1) InsRecOff.magic MAGIC_INS_RECPT
          pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0))
          let r ← pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2))
          k r
        else do
          SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
          SolanaM.require (← pubkeyEq (S.slots.dataPtr 1 + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0)))
            IErr.poolMismatch
          let r ← SolanaM.require
            (← pubkeyEq (S.slots.dataPtr 1 + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2)))
            PErr.ownerMismatch
          k r) sD0 = .ok () sPostD := by
      intro k hk
      by_cases hZ0 : (rMagic == 0) = true
      · dsimp only [recBranchM] at hRecD
        rw [ite_eq_left hZ0] at hRecD ⊢
        obtain ⟨b1, u1, hu1, hRecD⟩ := (bind_ok_iff ..).mp hRecD
        obtain ⟨_, u2, hu2, hRecD⟩ := (bind_ok_iff ..).mp hRecD
        obtain ⟨_, u3, hu3, hRecD⟩ := (bind_ok_iff ..).mp hRecD
        obtain ⟨_, u4, hu4, hRecD⟩ := (bind_ok_iff ..).mp hRecD
        obtain ⟨_, u5, hu5, hu6⟩ := (bind_ok_iff ..).mp hRecD
        exact (bind_ok_iff ..).mpr ⟨b1, u1, hu1, (bind_ok_iff ..).mpr ⟨(), u2, hu2,
          (bind_ok_iff ..).mpr ⟨(), u3, hu3, (bind_ok_iff ..).mpr ⟨(), u4, hu4,
          (bind_ok_iff ..).mpr ⟨(), u5, hu5, (bind_ok_iff ..).mpr ⟨(), sRecD, hu6, hk⟩⟩⟩⟩⟩⟩
      · dsimp only [recBranchM] at hRecD
        rw [ite_eq_right hZ0] at hRecD ⊢
        obtain ⟨_, u1, hu1, hRecD⟩ := (bind_ok_iff ..).mp hRecD
        obtain ⟨b2, u2, hu2, hRecD⟩ := (bind_ok_iff ..).mp hRecD
        obtain ⟨_, u3, hu3, hRecD⟩ := (bind_ok_iff ..).mp hRecD
        obtain ⟨b4, u4, hu4, hu5⟩ := (bind_ok_iff ..).mp hRecD
        exact (bind_ok_iff ..).mpr ⟨(), u1, hu1, (bind_ok_iff ..).mpr ⟨b2, u2, hu2,
          (bind_ok_iff ..).mpr ⟨(), u3, hu3, (bind_ok_iff ..).mpr ⟨b4, u4, hu4,
          (bind_ok_iff ..).mpr ⟨(), sRecD, hu5, hk⟩⟩⟩⟩⟩
    have hBindMint : ∀ {k : UInt64 × UInt64 → SolanaM Unit}, k (minted, newTotSh) sD0 = .ok () sPostD →
        (if totSh == 0 then do
          SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
          let m := amount - DEAD_INS_SHARES
          let nTot ← checkedAdd64 nav amount
          let x ← pure (m, nTot)
          k x
        else do
          SolanaM.require (nav > 0) IErr.poolWipedOut
          let m ← depositMintShares kind (AccountView.dataPtr (S.slots.slotPtr 4)) amount totSh nav
          SolanaM.require (m > 0) PErr.invalidParams
          let nTot ← checkedAdd64 totSh m
          let x ← pure (m, nTot)
          k x) sD0 = .ok () sPostD := by
      intro k hk
      by_cases hT0 : (totSh == 0) = true
      · dsimp only [mintBranchM] at hMintD
        rw [ite_eq_left hT0] at hMintD ⊢
        obtain ⟨_, u1, hu1, hMintD⟩ := (bind_ok_iff ..).mp hMintD
        obtain ⟨nTot, u2, hu2, hP⟩ := (bind_ok_iff ..).mp hMintD
        have hu1' := ro_require _ _ _ _ _ hu1
        subst hu1'
        have hu2' := ro_checkedAdd64 _ _ _ _ _ hu2
        subst hu2'
        obtain ⟨hPair, _⟩ := SvmStep.ok.inj hP
        obtain ⟨hM, hN⟩ := Prod.mk.inj hPair
        subst hM hN
        exact (bind_ok_iff ..).mpr ⟨(), sD0, hu1, (bind_ok_iff ..).mpr ⟨nTot, sD0, hu2,
          (bind_ok_iff ..).mpr ⟨(amount - DEAD_INS_SHARES, nTot), sD0, rfl, hk⟩⟩⟩
      · dsimp only [mintBranchM] at hMintD
        rw [ite_eq_right hT0] at hMintD ⊢
        obtain ⟨_, u1, hu1, hMintD⟩ := (bind_ok_iff ..).mp hMintD
        obtain ⟨m, u2, hu2, hMintD⟩ := (bind_ok_iff ..).mp hMintD
        obtain ⟨_, u3, hu3, hMintD⟩ := (bind_ok_iff ..).mp hMintD
        obtain ⟨nTot, u4, hu4, hP⟩ := (bind_ok_iff ..).mp hMintD
        have hu1' := ro_require _ _ _ _ _ hu1
        subst hu1'
        have hu2' := ro_depositMintShares _ _ _ _ _ _ _ _ hu2
        subst hu2'
        have hu3' := ro_require _ _ _ _ _ hu3
        subst hu3'
        have hu4' := ro_checkedAdd64 _ _ _ _ _ hu4
        subst hu4'
        obtain ⟨hPair, _⟩ := SvmStep.ok.inj hP
        obtain ⟨hM, hN⟩ := Prod.mk.inj hPair
        subst hM hN
        exact (bind_ok_iff ..).mpr ⟨(), sD0, hu1, (bind_ok_iff ..).mpr ⟨m, sD0, hu2,
          (bind_ok_iff ..).mpr ⟨(), sD0, hu3, (bind_ok_iff ..).mpr ⟨nTot, sD0, hu4,
          (bind_ok_iff ..).mpr ⟨(m, nTot), sD0, rfl, hk⟩⟩⟩⟩⟩
    exact hBindMint ((bind_ok_iff ..).mpr ⟨(), sD0, hSlip,
      (bind_ok_iff ..).mpr ⟨rMagic, sD0, hRMag, hBindRec hPostRecD⟩⟩)
  have hDispD : InsuranceModule.dispatch ACC_MEM_LO sD0 = .ok () sPostD := by
    unfold InsuranceModule.dispatch
    exact (bind_ok_iff ..).mpr ⟨_, sD0, hIxD, (bind_ok_iff ..).mpr ⟨(), sD0, hGe1D,
      (bind_ok_iff ..).mpr ⟨1, sD0, hOpD, (bind_ok_iff ..).mpr ⟨kind, sD0, hKindD, hDepD⟩⟩⟩⟩
  have hTypedD : InsOwnedTyped (commitTx c ms sg sPostD) pid := by
    have hDir := ins_owned_typed_genesis.2.2 c pid ms sg ix cpi S hLive hPidNz
      (fun _ _ => real_core_no_forge_pid pid core hCoreSpl hCore22 hCoreSys hPidSpl hPidSys)
      (fun _ h0 => absurd (hOp.symm.trans h0) (by decide)) hTyped
    unfold runInsCpi executeChainTxnWithCpi at hDir
    dsimp only at hDir
    rw [show InsuranceModule.dispatch ACC_MEM_LO sD0 = .ok () sPostD from hDispD] at hDir
    exact hDir
  unfold runInsCpiL
  rw [hsLDef, hDispL0]
  exact hTransfer hTypedD

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
