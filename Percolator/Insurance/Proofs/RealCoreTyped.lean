/-
  Percolator.Insurance.Proofs.RealCoreTyped — Linked (`runInsCpiL`) preservation of `InsOwnedTyped`
  across ALL `InsuranceModule` ops `0..5` and unknown `≥ 6` with REAL `Percolator.Core.dispatch`.
-/
import Percolator.Insurance.Proofs.RealCoreOp1
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.CrossAudit

private theorem sw_writePdaSeedsD (sbuf mktKeyPtr cooldownPtr delayPtr : Ptr) (bump : UInt8)
    (tag : UInt64) :
    SwapCpiFree (writeInsPoolPdaSeedsD sbuf mktKeyPtr cooldownPtr delayPtr bump tag) := by
  unfold writeInsPoolPdaSeedsD
  refine SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.cond _ ?_ ?_
  · intro _
    refine SwapCpiFree.bind ?_ fun _ => SwapCpiFree.pure _
    unfold writeInsPoolPdaSeeds
    exact SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.pure _
  · intro _
    unfold writeInsPoolPdaSeeds5
    exact SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.storeU64 _ _ _

private theorem sw_scalar {β : Type} (sc : Query.Scalar β) : SwapCpiFree sc.run := by
  intro _ _ _
  rw [sc.valid, sc.valid]
  cases sc.eval
  all_goals rfl

private theorem sw_qBind {ι : Type} {l : Nat} {α β : Type}
    {q : Query ι l α} {f : α → Query ι l β} {cur : Query.Cursor ι}
    (hq : SwapCpiFree (q.run cur)) (hf : ∀ a, SwapCpiFree ((f a).run cur)) :
    SwapCpiFree ((Query.bind q f).run cur) :=
  SwapCpiFree.bind hq hf

private theorem sw_withdrawQuery (kind : UInt8) (cur : Query.Cursor WithdrawPos) :
    SwapCpiFree ((withdrawQuery kind).run cur) := by
  unfold withdrawQuery
  refine sw_qBind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.isWritable _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.isWritable _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.isSigner _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (sw_checkInsPool _ _) fun _ =>
    sw_qBind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.dataLen _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU32 _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.pure _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.cond _ (fun _ => SwapCpiFree.loadU64 _ _) (fun _ => SwapCpiFree.pure _)) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.require _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind (SwapCpiFree.loadU8 _ _) fun _ =>
    sw_qBind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind (SwapCpiFree.dataLen _) fun _ =>
    sw_qBind (SwapCpiFree.cond _
      (fun _ => sw_qBind (SwapCpiFree.loadU32 _ _) fun _ =>
        sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
        sw_qBind (SwapCpiFree.loadU64 _ _) fun _ =>
        SwapCpiFree.cond _ (fun _ => SwapCpiFree.loadU64 _ _) (fun _ => SwapCpiFree.pure _))
      (fun _ => SwapCpiFree.pure _)) fun _ =>
    sw_qBind (SwapCpiFree.isWritable _) fun _ =>
    sw_qBind (SwapCpiFree.isWritable _) fun _ =>
    sw_qBind (SwapCpiFree.isWritable _) fun _ =>
    sw_qBind (SwapCpiFree.isWritable _) fun _ =>
    sw_qBind (SwapCpiFree.bind (sw_keyIsSplToken _) fun _ =>
      SwapCpiFree.bind (sw_keyIsToken2022 _) fun _ => SwapCpiFree.pure _) fun _ =>
    SwapCpiFree.pure _

private theorem op2_linked_typed {c : Chain} {pid core : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hCorePid : core ≠ pid) (hCoreSpl : core ≠ splTokenProgId)
    (hCore22 : core ≠ splToken2022ProgId) (hCoreSys : core ≠ systemProgId)
    (hPidNz : pid ≠ Pubkey.zero) (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (S : LocalTxSetup c ms sg ix pid) (hLive : InsLive c ms) (hTyped : InsOwnedTyped c pid)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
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
  have hOp2Rd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0 sD0 = .ok 2 sD0 := by
    have hB := S.ixByte 0 hIx
    have h0 : (serializeTx c ms sg ix pid).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
      simpa only [TxBuilderAuto.ixSlice, TxSlotBundle.specs, TxSlotBundle.sPre,
        UInt64.toNat_zero] using hB
    show SvmStep.ok ((serializeTx c ms sg ix pid).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0)) sD0 = .ok 2 sD0
    rw [h0, hOp]
  have hDispL0 := hDispL
  unfold InsuranceModule.dispatch at hDispL
  obtain ⟨ixRes, hIxD, hDispL⟩ := sw_ro_peel (ro_parseIxOnly _) (SwapCpiFree.parseIxOnly _) hDispL
  have hIxEq := (SvmStep.ok.inj (hIxD.symm.trans hParseIx)).1
  subst hIxEq
  obtain ⟨_, hGe1D, hDispL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDispL
  obtain ⟨opV, hOpD, hDispL⟩ := sw_ro_peel (ro_loadU8 _ _) (SwapCpiFree.loadU8 _ _) hDispL
  have hOpEq := (SvmStep.ok.inj (hOpD.symm.trans hOp2Rd)).1
  subst hOpEq
  unfold handleWithdraw at hDispL
  obtain ⟨kind, hKindD, hWdL⟩ := sw_ro_peel (ro_peekPoolKind _) (sw_peekPoolKind _) hDispL
  unfold handleWithdrawK at hWdL
  obtain ⟨ixRes2, hIx2D, hWdL⟩ := sw_ro_peel (ro_parseIxOnly _) (SwapCpiFree.parseIxOnly _) hWdL
  have hIx2Eq := (SvmStep.ok.inj (hIx2D.symm.trans hParseIx)).1
  subst hIx2Eq
  obtain ⟨_, hReq10, hWdL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hWdL
  have h10 : 10 ≤ ms.length := by
    have hGe : UInt64.ofNat (txAccSpecs c ms sg).length ≥ 10 := by
      unfold SolanaM.require at hReq10
      by_cases hB : UInt64.ofNat (txAccSpecs c ms sg).length ≥ 10
      · exact hB
      · rw [decide_eq_false hB] at hReq10
        cases hReq10
    have hToN := UInt64.le_iff_toNat_le.mp hGe
    have h10n : (10 : UInt64).toNat = 10 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hvC.lenLt64, txAccSpecs_length, h10n] at hToN
    exact hToN
  have hNext (j : Nat) (hj : j + 1 < ms.length) :
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) sD0 =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j + 1)) sD0 :=
    hvC.nextCursor_at (by
      rw [txAccSpecs_length]
      omega)
  obtain ⟨s1, hN1, hWdL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hWdL
  have hs1 := (SvmStep.ok.inj (hN1.symm.trans (hNext 0 (by omega)))).1
  subst hs1
  obtain ⟨s2, hN2, hWdL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hWdL
  have hs2 := (SvmStep.ok.inj (hN2.symm.trans (hNext 1 (by omega)))).1
  subst hs2
  obtain ⟨s3, hN3, hWdL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hWdL
  have hs3 := (SvmStep.ok.inj (hN3.symm.trans (hNext 2 (by omega)))).1
  subst hs3
  obtain ⟨s4, hN4, hWdL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hWdL
  have hs4 := (SvmStep.ok.inj (hN4.symm.trans (hNext 3 (by omega)))).1
  subst hs4
  obtain ⟨s5, hN5, hWdL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hWdL
  have hs5 := (SvmStep.ok.inj (hN5.symm.trans (hNext 4 (by omega)))).1
  subst hs5
  obtain ⟨s6, hN6, hWdL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hWdL
  have hs6 := (SvmStep.ok.inj (hN6.symm.trans (hNext 5 (by omega)))).1
  subst hs6
  obtain ⟨s7, hN7, hWdL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hWdL
  have hs7 := (SvmStep.ok.inj (hN7.symm.trans (hNext 6 (by omega)))).1
  subst hs7
  obtain ⟨s8, hN8, hWdL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hWdL
  have hs8 := (SvmStep.ok.inj (hN8.symm.trans (hNext 7 (by omega)))).1
  subst hs8
  obtain ⟨s9, hN9, hWdL⟩ := sw_ro_peel (ro_nextCursor _) (SwapCpiFree.nextCursor _) hWdL
  have hs9 := (SvmStep.ok.inj (hN9.symm.trans (hNext 8 (by omega)))).1
  subst hs9
  obtain ⟨_, hND0, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  obtain ⟨_, hND1, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  obtain ⟨_, hND2, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  obtain ⟨_, hND3, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  obtain ⟨_, hND4, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  obtain ⟨_, hND5, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  obtain ⟨_, hND6, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  obtain ⟨_, hND7, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  obtain ⟨_, hND8, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  obtain ⟨_, hND9, hWdL⟩ := sw_ro_peel (ro_requireNonDup _ _) (SwapCpiFree.requireNonDup _ _) hWdL
  unfold Query.CpiUpdate2.run withdrawAction at hWdL
  dsimp only at hWdL
  obtain ⟨_, hIxLenR, hWdL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hWdL
  obtain ⟨rd, hQryD, hWdL⟩ := sw_ro_peel (ro_withdrawQuery kind _) (sw_withdrawQuery kind _) hWdL
  obtain ⟨curSlot, sClkL, hClkL, hWdL⟩ := (bind_ok_iff ..).mp hWdL
  obtain ⟨sClk, hClk, hEq⟩ := sw_ok_back sw_getClockSlot hClkL
  rw [hEq] at hWdL
  obtain ⟨hMClk, hSpClk⟩ := moi_getClockSlot rfl hClk
  obtain ⟨plan, hPlanD, hWdL⟩ := sw_ro_peel (ro_scalar (withdrawCompute rd curSlot))
    (sw_scalar (withdrawCompute rd curSlot)) hWdL
  rw [(withdrawPoolWrites rd curSlot plan).valid] at hWdL
  unfold withdrawPoolWrites withdrawReceiptWrites Writes.put Writes.nil wordStores at hWdL
  dsimp only at hWdL
  obtain ⟨_, sP0L, hP0L, hWdL⟩ := (bind_ok_iff ..).mp hWdL
  obtain ⟨sP0, hP0, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hP0L
  rw [hEq] at hWdL
  obtain ⟨_, sR0L, hR0L, hWdL⟩ := (bind_ok_iff ..).mp hWdL
  obtain ⟨sR0, hR0, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hR0L
  rw [hEq] at hWdL
  obtain ⟨_, sR1L, hR1L, hWdL⟩ := (bind_ok_iff ..).mp hWdL
  obtain ⟨sR1, hR1, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hR1L
  rw [hEq] at hWdL
  obtain ⟨_, sR2L, hR2L, hWdL⟩ := (bind_ok_iff ..).mp hWdL
  obtain ⟨sR2, hR2, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hR2L
  rw [hEq] at hWdL
  obtain ⟨_, sR3L, hR3L, hWdL⟩ := (bind_ok_iff ..).mp hWdL
  obtain ⟨sR3, hR3, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hR3L
  rw [hEq] at hWdL
  obtain ⟨_, sR4L, hR4L, hWdL⟩ := (bind_ok_iff ..).mp hWdL
  obtain ⟨sR4, hR4, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hR4L
  rw [hEq] at hWdL
  obtain ⟨_, sMidL, hR5L, hAfterL⟩ := (bind_ok_iff ..).mp hWdL
  obtain ⟨sMid, hR5, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hR5L
  rw [hEq] at hAfterL
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  dsimp only at hInf0 hInf1
  have hD0NW : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hD1NW : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hRecU64 (off : UInt64) (ho : off.toNat + 8 ≤ 136) {u v : SvmState} {w : UInt64}
      (h : storeU64 (S.slots.dataPtr 1) off w u = .ok () v) :
      MemOnlyIn (StkOrData01 S (by omega)) u v := by
    have hA : (S.slots.dataPtr 1 + off).toNat = (S.slots.dataPtr 1).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hMMid : MemOnlyIn (StkOrData01 S (by omega)) sD0 sMid := by
    have hOff16 : InsPoolOff.totalShares.toNat = 16 := rfl
    have hA16' : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat = (S.slots.dataPtr 0).toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    have hMP0 : MemOnlyIn (StkOrData01 S (by omega)) sClk sP0 :=
      moi_storeU64_span (p := S.slots.dataPtr 0) (off := InsPoolOff.totalShares) hP0 (by omega)
        (fun x hx1 hx2 => Or.inr (Or.inl ⟨by omega, by omega⟩))
    exact moi_trans (moi_mono hMClk fun _ hx => Or.inl hx)
      (moi_trans hMP0
      (moi_trans (hRecU64 InsRecOff.shares (by decide) hR0)
      (moi_trans (hRecU64 InsRecOff.minShares (by decide) hR1)
      (moi_trans (hRecU64 InsRecOff.pendingWithdrawShares (by decide) hR2)
      (moi_trans (hRecU64 InsRecOff.withdrawRequestSlot (by decide) hR3)
      (moi_trans (hRecU64 InsRecOff.withdrawUnlockSlot (by decide) hR4)
        (hRecU64 InsRecOff.exitCapPayout (by decide) hR5)))))))
  have hSpMid : sMid.stackSp = STACK_MEM_HI - 40 := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hP0
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hR0
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hR1
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hR2
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hR3
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hR4
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hR5
    exact hSpClk
  -- Split `withdrawAfter` on `plan.payout > 0`
  unfold withdrawAfter at hAfterL
  dsimp only at hAfterL
  have hAfterStep : ∃ sPostD,
      withdrawAfter kind rd curSlot plan
        ⟨fun i => match i with
          | .pool => S.slots.slotPtr 0 | .receipt => S.slots.slotPtr 1 | .owner => S.slots.slotPtr 2
          | .dex => S.slots.slotPtr 3 | .mkt => S.slots.slotPtr 4 | .dest => S.slots.slotPtr 5
          | .mint => S.slots.slotPtr 6 | .vault => S.slots.slotPtr 7 | .token => S.slots.slotPtr 8
          | .core => S.slots.slotPtr 9,
          { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, len := UInt64.ofNat ix.size },
          afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size⟩ sMid = .ok () sPostD ∧
      (InsOwnedTyped (commitTx c ms sg sPostD) pid → InsOwnedTyped (commitTx c ms sg sPostL) pid) := by
    by_cases hPos : plan.payout > 0
    · rw [ite_eq_left hPos] at hAfterL
      obtain ⟨accs7, sA0L, hA0L, hAfterL⟩ := (bind_ok_iff ..).mp hAfterL
      obtain ⟨sA0, hA0, hEq⟩ := sw_ok_back (SwapCpiFree.stackAlloc 56) hA0L
      rw [hEq] at hAfterL
      obtain ⟨_, sA1L, hA1L, hAfterL⟩ := (bind_ok_iff ..).mp hAfterL
      obtain ⟨sA1, hA1, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA1L
      rw [hEq] at hAfterL
      obtain ⟨_, sA2L, hA2L, hAfterL⟩ := (bind_ok_iff ..).mp hAfterL
      obtain ⟨sA2, hA2, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA2L
      rw [hEq] at hAfterL
      obtain ⟨_, sA3L, hA3L, hAfterL⟩ := (bind_ok_iff ..).mp hAfterL
      obtain ⟨sA3, hA3, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA3L
      rw [hEq] at hAfterL
      obtain ⟨_, sA4L, hA4L, hAfterL⟩ := (bind_ok_iff ..).mp hAfterL
      obtain ⟨sA4, hA4, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA4L
      rw [hEq] at hAfterL
      obtain ⟨_, sA5L, hA5L, hAfterL⟩ := (bind_ok_iff ..).mp hAfterL
      obtain ⟨sA5, hA5, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA5L
      rw [hEq] at hAfterL
      obtain ⟨_, sA6L, hA6L, hAfterL⟩ := (bind_ok_iff ..).mp hAfterL
      obtain ⟨sA6, hA6, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA6L
      rw [hEq] at hAfterL
      obtain ⟨_, sA7L, hA7L, hAfterL⟩ := (bind_ok_iff ..).mp hAfterL
      obtain ⟨sA7, hA7, hEq⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) hA7L
      rw [hEq] at hAfterL
      obtain ⟨_, sCpiL, hCpiL, hLogL⟩ := (bind_ok_iff ..).mp hAfterL
      have hLogLMem : sPostL.mem = sCpiL.mem := by
        unfold log64 sysLog64 at hLogL
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hLogL
        rfl
      have hAl56 : ((56 : UInt64) + 7 &&& 18446744073709551608) = 56 := by decide
      obtain ⟨hAccsEq, hsA0Eq⟩ := SvmStep.ok.inj hA0
      rw [hAl56, hSpMid] at hAccsEq hsA0Eq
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
      have hAccsU64 (o : UInt64) (ho : o.toNat + 8 ≤ 56) {u v : SvmState} {w : UInt64}
          (h : storeU64 (STACK_MEM_HI - 96) o w u = .ok () v) :
          MemOnlyIn (StkOrData01 S (by omega)) u v := by
        have hA : (STACK_MEM_HI - 96 + o).toNat = (STACK_MEM_HI - 96).toNat + o.toNat :=
          u64_add_toNat_noWrap (by omega)
        exact moi_storeU64_span h (by omega) fun x _ hx2 => Or.inl (by omega)
      have hMA7 : MemOnlyIn (StkOrData01 S (by omega)) sD0 sA7 :=
        moi_trans hMMid (moi_trans (by
          rw [← hsA0Eq]
          exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)
          (moi_trans (hAccsU64 0 (by decide) hA1)
          (moi_trans (hAccsU64 8 (by decide) hA2)
          (moi_trans (hAccsU64 16 (by decide) hA3)
          (moi_trans (hAccsU64 24 (by decide) hA4)
          (moi_trans (hAccsU64 32 (by decide) hA5)
          (moi_trans (hAccsU64 40 (by decide) hA6) (hAccsU64 48 (by decide) hA7))))))))
      obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := accs7_stage_reads hA1 hA2 hA3 hA4 hA5 hA6 hA7
      unfold cpiWithdrawInsurance at hCpiL
      obtain ⟨v0, hv0, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
      have hv0' : v0 = S.slots.slotPtr 3 := (SvmStep.ok.inj hv0).1.symm.trans r0
      subst hv0'
      obtain ⟨v1, hv1, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
      have hv1' : v1 = S.slots.slotPtr 4 := (SvmStep.ok.inj hv1).1.symm.trans r1
      subst hv1'
      obtain ⟨v2, hv2, hCpiL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hCpiL
      have hv2' : v2 = S.slots.slotPtr 0 := (SvmStep.ok.inj hv2).1.symm.trans r2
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
      obtain ⟨sBuf, hBuf, hEq⟩ := sw_ok_back (SwapCpiFree.stackAlloc 736) hBufL
      rw [hEq] at hCpiL
      have hAl736 : ((736 : UInt64) + 7 &&& 18446744073709551608) = 736 := by decide
      obtain ⟨hBufEq, hsBufEq⟩ := SvmStep.ok.inj hBuf
      rw [hAl736, hSpA7] at hBufEq hsBufEq
      have hBuf832 : (STACK_MEM_HI - 96 : UInt64) - 736 = STACK_MEM_HI - 832 := by decide
      rw [hBuf832] at hBufEq hsBufEq
      subst hBufEq
      have hSub832 : (STACK_MEM_HI - 832).toNat = 0x300000000 - 832 := stackSub_toNat 832 (by decide)
      have hMBuf : MemOnlyIn (StkOrData01 S (by omega)) sD0 sBuf :=
        moi_trans hMA7 (by
          rw [← hsBufEq]
          exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)
      have hOpWdr : poolWithdrawOp kind = IxOp.depositInsurance ∨ poolWithdrawOp kind = IxOp.withdrawInsurance ∨
          poolWithdrawOp kind = IxOp.depositBuffer ∨ poolWithdrawOp kind = IxOp.withdrawBuffer := by
        unfold poolWithdrawOp
        cases (kind == 0)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
      have hNdWdr : ([⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩,
          ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : List (Fin ms.length)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff,
          List.nodup_nil, and_true]
        decide
      have hA560 : (STACK_MEM_HI - 832 + 560).toNat = (STACK_MEM_HI - 832).toNat + 560 :=
        u64_add_toNat_noWrap (by
          have : (560 : UInt64).toNat = 560 := rfl
          omega)
      have hSeedsMoi : ∀ u v, writeInsPoolPdaSeedsD (STACK_MEM_HI - 832 + 560)
          (AccountView.keyPtr (S.slots.slotPtr 4))
          (AccountView.dataPtr (S.slots.slotPtr 0) + InsPoolOff.cooldownSlots)
          (AccountView.dataPtr (S.slots.slotPtr 0) + InsPoolOff.withdrawDelaySlots)
          rd.bump (poolTag kind) u = .ok () v →
          MemOnlyIn (fun x => (STACK_MEM_HI - 832).toNat + 560 ≤ x.toNat ∧ x.toNat < STACK_MEM_HI.toNat) u v := by
        intro u v h
        have hHi : (STACK_MEM_HI - 832 + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by
          rw [hA560, hSub832, hHiNat]
          omega
        have hM := moi_writeInsPoolPdaSeedsD h hHi
        refine moi_mono hM fun x hx => ⟨?_, ?_⟩
        · rw [← hA560]
          exact hx.1
        · exact Nat.lt_of_lt_of_le hx.2 hHi
      obtain ⟨sCpiD, hStageD, hTransfer⟩ := sw_cpi7_stage_linked hCorePid hCoreSpl hCore22 hCoreSys
        hPidSpl hPidSys S hTyped (buf := STACK_MEM_HI - 832) (by omega) hNdWdr hOpWdr
        (seedsM := writeInsPoolPdaSeedsD (STACK_MEM_HI - 832 + 560)
          (AccountView.keyPtr (S.slots.slotPtr 4))
          (AccountView.dataPtr (S.slots.slotPtr 0) + InsPoolOff.cooldownSlots)
          (AccountView.dataPtr (S.slots.slotPtr 0) + InsPoolOff.withdrawDelaySlots)
          rd.bump (poolTag kind))
        (sw_writePdaSeedsD _ _ _ _ _ _) hSeedsMoi
        hMBuf.cpi hMBuf.direct (hdr_eq_of_stkOrData01 S (by omega) (s0 := sD0) rfl hMBuf) hCpiL
      have hCpiD : cpiWithdrawInsurance (S.slots.slotPtr 9) (STACK_MEM_HI - 96) plan.payout
          (AccountView.keyPtr (S.slots.slotPtr 4))
          (AccountView.dataPtr (S.slots.slotPtr 0) + InsPoolOff.cooldownSlots)
          (AccountView.dataPtr (S.slots.slotPtr 0) + InsPoolOff.withdrawDelaySlots)
          rd.bump (poolWithdrawOp kind) (poolTag kind) sA7 = .ok () sCpiD := by
        unfold cpiWithdrawInsurance
        exact (bind_ok_iff ..).mpr ⟨_, sA7, hv0, (bind_ok_iff ..).mpr ⟨_, sA7, hv1,
          (bind_ok_iff ..).mpr ⟨_, sA7, hv2, (bind_ok_iff ..).mpr ⟨_, sA7, hv3,
          (bind_ok_iff ..).mpr ⟨_, sA7, hv4, (bind_ok_iff ..).mpr ⟨_, sA7, hv5,
          (bind_ok_iff ..).mpr ⟨_, sA7, hv6, (bind_ok_iff ..).mpr ⟨_, sBuf, hBuf, hStageD⟩⟩⟩⟩⟩⟩⟩⟩
      obtain ⟨sPostD, hLogD, hLogDMem⟩ : ∃ sPostD,
          log64 EVT_INS_WITHDRAW rd.burn plan.payout plan.newTotSh rd.ins sCpiD = .ok () sPostD ∧
            sPostD.mem = sCpiD.mem := ⟨_, rfl, rfl⟩
      refine ⟨sPostD, ?_, fun hTD => ?_⟩
      · unfold withdrawAfter
        dsimp only
        rw [ite_eq_left hPos]
        exact (bind_ok_iff ..).mpr ⟨_, sA0, hA0, (bind_ok_iff ..).mpr ⟨(), sA1, hA1,
          (bind_ok_iff ..).mpr ⟨(), sA2, hA2, (bind_ok_iff ..).mpr ⟨(), sA3, hA3,
          (bind_ok_iff ..).mpr ⟨(), sA4, hA4, (bind_ok_iff ..).mpr ⟨(), sA5, hA5,
          (bind_ok_iff ..).mpr ⟨(), sA6, hA6, (bind_ok_iff ..).mpr ⟨(), sA7, hA7,
          (bind_ok_iff ..).mpr ⟨(), sCpiD, hCpiD, hLogD⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · rw [commitTx_eq_of_mem_eq c ms sg (s1 := sPostL) (s2 := sCpiL) hLogLMem]
        rw [commitTx_eq_of_mem_eq c ms sg (s1 := sPostD) (s2 := sCpiD) hLogDMem] at hTD
        exact hTransfer hTD
    · rw [ite_eq_right hPos] at hAfterL
      obtain ⟨sPostD, hLogD, hEqPost⟩ := sw_ok_back (sw_log64_pub _ _ _ _ _) hAfterL
      have hMemEq : sPostL.mem = sPostD.mem := by
        rw [hEqPost]
        rfl
      refine ⟨sPostD, ?_, fun hTD => ?_⟩
      · unfold withdrawAfter
        dsimp only
        rw [ite_eq_right hPos]
        exact hLogD
      · rw [commitTx_eq_of_mem_eq c ms sg hMemEq]
        exact hTD
  obtain ⟨sPostD, hAfterD, hTransfer⟩ := hAfterStep
  have hWdD : handleWithdrawK kind ACC_MEM_LO sD0 = .ok () sPostD := by
    unfold handleWithdrawK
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
    unfold Query.CpiUpdate2.run withdrawAction
    dsimp only
    refine (bind_ok_iff ..).mpr ⟨(), sD0, hIxLenR, (bind_ok_iff ..).mpr ⟨rd, sD0, hQryD,
      (bind_ok_iff ..).mpr ⟨curSlot, sClk, hClk, (bind_ok_iff ..).mpr ⟨plan, sClk, hPlanD, ?_⟩⟩⟩⟩
    rw [(withdrawPoolWrites rd curSlot plan).valid]
    unfold withdrawPoolWrites withdrawReceiptWrites Writes.put Writes.nil wordStores
    dsimp only
    exact (bind_ok_iff ..).mpr ⟨(), sP0, hP0, (bind_ok_iff ..).mpr ⟨(), sR0, hR0,
      (bind_ok_iff ..).mpr ⟨(), sR1, hR1, (bind_ok_iff ..).mpr ⟨(), sR2, hR2,
      (bind_ok_iff ..).mpr ⟨(), sR3, hR3, (bind_ok_iff ..).mpr ⟨(), sR4, hR4,
      (bind_ok_iff ..).mpr ⟨(), sMid, hR5, hAfterD⟩⟩⟩⟩⟩⟩⟩
  have hDispD : InsuranceModule.dispatch ACC_MEM_LO sD0 = .ok () sPostD := by
    unfold InsuranceModule.dispatch
    exact (bind_ok_iff ..).mpr ⟨_, sD0, hIxD, (bind_ok_iff ..).mpr ⟨(), sD0, hGe1D,
      (bind_ok_iff ..).mpr ⟨2, sD0, hOpD, (bind_ok_iff ..).mpr ⟨kind, sD0, hKindD, hWdD⟩⟩⟩⟩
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

/-! ### Part 4: Master Linked `InsOwnedTyped` Preservation Theorem -/

/-- Linked (`runInsCpiL`) preservation of `InsOwnedTyped` (and hence `CoreDistinctFromPid`)
    across ALL `InsuranceModule` ops `0..5` and unknown `≥ 6` with REAL `Percolator.Core.dispatch`. -/
theorem real_core_ins_owned_typed_preserved : RealCoreInsOwnedTypedPreserved := by
  intro c pid core ms sg ix hCorePid hCoreSpl hCore22 hCoreSys hPidNz hPidSpl hPidSys S hLive hTyped
  let cpi := realCoreCpi pid core
  let linked := [pubkeyToBytes core]
  by_cases hOkL : insCpiOkL c pid ms sg ix cpi linked = true
  · have hIxPos : 0 < ix.size := Classical.byContradiction fun h0 => by
      have hEq0 : ix.size = 0 := Nat.eq_zero_of_not_pos h0
      let sD0 := serializeTxWithCpi c ms sg ix pid cpi
      have hvC : ValidSerializedInput sD0 ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
        validSerializedInput_of_mem_eq (s1 := serializeTx c ms sg ix pid) (s2 := sD0) rfl
          (S.bounds.valid_input pid)
      unfold insCpiOkL Contract.succeeded at hOkL
      cases hD : InsuranceModule.dispatch ACC_MEM_LO (swapCpi cpi linked sD0) with
      | err _ _ =>
        change Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO (swapCpi cpi linked sD0)) = true at hOkL
        rw [hD] at hOkL
        cases hOkL
      | ok _ sPostL =>
        unfold InsuranceModule.dispatch at hD
        obtain ⟨ixRes, hIxD, hD⟩ := sw_ro_peel (ro_parseIxOnly _) (SwapCpiFree.parseIxOnly _) hD
        have hIxEq := (SvmStep.ok.inj (hIxD.symm.trans hvC.parseIxOnly_valid)).1
        subst hIxEq
        obtain ⟨_, hReq, _⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hD
        rw [hEq0] at hReq
        cases hReq
    have hOpLt6 : (byteArrayRead ix 0).toNat < 6 := Classical.byContradiction fun hGe => by
      let sD0 := serializeTxWithCpi c ms sg ix pid cpi
      have hvC : ValidSerializedInput sD0 ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
        validSerializedInput_of_mem_eq (s1 := serializeTx c ms sg ix pid) (s2 := sD0) rfl
          (S.bounds.valid_input pid)
      unfold insCpiOkL Contract.succeeded at hOkL
      cases hD : InsuranceModule.dispatch ACC_MEM_LO (swapCpi cpi linked sD0) with
      | err _ _ =>
        change Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO (swapCpi cpi linked sD0)) = true at hOkL
        rw [hD] at hOkL
        cases hOkL
      | ok _ sPostL =>
        unfold InsuranceModule.dispatch at hD
        obtain ⟨ixRes, hIxD, hD⟩ := sw_ro_peel (ro_parseIxOnly _) (SwapCpiFree.parseIxOnly _) hD
        have hIxEq := (SvmStep.ok.inj (hIxD.symm.trans hvC.parseIxOnly_valid)).1
        subst hIxEq
        obtain ⟨_, _, hD⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hD
        obtain ⟨opV, hOpD, hD⟩ := sw_ro_peel (ro_loadU8 _ _) (SwapCpiFree.loadU8 _ _) hD
        have hOpVal : opV = byteArrayRead ix 0 := by
          have hB := S.ixByte 0 hIxPos
          have h0 : (serializeTx c ms sg ix pid).readU8
              (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
            simpa only [TxBuilderAuto.ixSlice, TxSlotBundle.specs, TxSlotBundle.sPre,
              UInt64.toNat_zero] using hB
          have h1 : opV = (serializeTx c ms sg ix pid).readU8
              (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) :=
            (SvmStep.ok.inj hOpD).1.symm
          exact h1.trans h0
        subst hOpVal
        have hN (k : UInt8) (hk : k.toNat < 6) : (byteArrayRead ix 0 == k) = false :=
          beq_false_of_ne fun h => hGe (h ▸ hk)
        simp only [hN 0 (by decide), hN 1 (by decide), hN 2 (by decide), hN 3 (by decide),
          hN 4 (by decide), hN 5 (by decide), Bool.false_eq_true, ↓reduceIte] at hD
        cases hD
    let op := byteArrayRead ix 0
    have hOpCases : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by
      have hN : op.toNat < 6 := hOpLt6
      have hC : op.toNat = 0 ∨ op.toNat = 1 ∨ op.toNat = 2 ∨
          op.toNat = 3 ∨ op.toNat = 4 ∨ op.toNat = 5 := by omega
      rcases hC with h | h | h | h | h | h
      · exact Or.inl (UInt8.toNat_inj.mp h)
      · exact Or.inr (Or.inl (UInt8.toNat_inj.mp h))
      · exact Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.mp h)))))
    rcases hOpCases with hOp0 | hOp1 | hOp2 | hOp3 | hOp4 | hOp5
    · -- Op 0 (`InitPool`)
      obtain ⟨_, hAcctsEq⟩ := op0_linked_eq_direct hCoreSys hPidSys S hIxPos hOp0 hOkL
      have hDir := ins_owned_typed_genesis.2.2 c pid ms sg ix defaultCpiHandler S hLive hPidNz
        (fun _ hNe0 => absurd hOp0 hNe0) (fun _ _ => rfl) hTyped
      intro k a hLk hOwn
      rw [hAcctsEq] at hLk
      exact hDir k a hLk hOwn
    · -- Op 1 (`Deposit`)
      exact op1_linked_typed hCorePid hCoreSpl hCore22 hCoreSys hPidNz hPidSpl hPidSys
        S hLive hTyped hIxPos hOp1 hOkL
    · -- Op 2 (`Withdraw`)
      exact op2_linked_typed hCorePid hCoreSpl hCore22 hCoreSys hPidNz hPidSpl hPidSys
        S hLive hTyped hIxPos hOp2 hOkL
    · -- Op 3 (`CloseReceipt`)
      have hEq := (ops345_linked_cpi_agnostic (cpi := cpi) (linked := linked) S hIxPos (Or.inl hOp3)).2
      have hDir := ins_owned_typed_genesis.2.2 c pid ms sg ix cpi S hLive hPidNz
        (fun _ _ => real_core_no_forge_pid pid core hCoreSpl hCore22 hCoreSys hPidSpl hPidSys)
        (fun _ h0 => absurd (hOp3.symm.trans h0) (by decide)) hTyped
      have hEqD := (ops345_cpi_agnostic (cpi := cpi) S hIxPos (Or.inl hOp3)).2
      intro k a hLk hOwn
      rw [hEq, ← hEqD] at hLk
      exact hDir k a hLk hOwn
    · -- Op 4 (`RequestWithdraw`)
      have hEq := (ops345_linked_cpi_agnostic (cpi := cpi) (linked := linked) S hIxPos
        (Or.inr (Or.inl hOp4))).2
      have hDir := ins_owned_typed_genesis.2.2 c pid ms sg ix cpi S hLive hPidNz
        (fun _ _ => real_core_no_forge_pid pid core hCoreSpl hCore22 hCoreSys hPidSpl hPidSys)
        (fun _ h0 => absurd (hOp4.symm.trans h0) (by decide)) hTyped
      have hEqD := (ops345_cpi_agnostic (cpi := cpi) S hIxPos (Or.inr (Or.inl hOp4))).2
      intro k a hLk hOwn
      rw [hEq, ← hEqD] at hLk
      exact hDir k a hLk hOwn
    · -- Op 5 (`CancelWithdraw`)
      have hEq := (ops345_linked_cpi_agnostic (cpi := cpi) (linked := linked) S hIxPos
        (Or.inr (Or.inr hOp5))).2
      have hDir := ins_owned_typed_genesis.2.2 c pid ms sg ix cpi S hLive hPidNz
        (fun _ _ => real_core_no_forge_pid pid core hCoreSpl hCore22 hCoreSys hPidSpl hPidSys)
        (fun _ h0 => absurd (hOp5.symm.trans h0) (by decide)) hTyped
      have hEqD := (ops345_cpi_agnostic (cpi := cpi) S hIxPos (Or.inr (Or.inr hOp5))).2
      intro k a hLk hOwn
      rw [hEq, ← hEqD] at hLk
      exact hDir k a hLk hOwn
  · unfold runInsCpiL
    unfold insCpiOkL Contract.succeeded at hOkL
    cases hD : InsuranceModule.dispatch ACC_MEM_LO
        { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked } with
    | err _ _ => exact hTyped
    | ok _ _ =>
      rw [hD] at hOkL
      exact absurd rfl hOkL

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
