import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Insurance.Proofs.InsuranceDeposit
import Percolator.Insurance.Proofs.InsuranceWithdraw
import Percolator.Insurance.Proofs.InsuranceCpiNVWdr
import Percolator.Insurance.Proofs.InsuranceCpiNVDepBase
import Percolator.Insurance.Proofs.InsuranceExitNV
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceCpiNVDep

Concrete non-vacuity witnesses for `Op 1 Deposit` (`DepositZeroDilutionAndBooksNV` and
Issue `#252` `F > 0` witness `DepositRejectsFrontedOrBadAuthNV`) plus master Half-2 bundle
`insurance_cpi_complete : InsuranceCpiPromises`.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxForward LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.AccountFrameAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open LeanSVM.Svm.WitnessKit
open Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit Percolator.Insurance.Abi

private theorem storeU64_eq (b off v : UInt64) (s : SvmState) :
    storeU64 b off v s = .ok () (s.writeU64 (b + off) v) := rfl

private theorem storeU32_eq (b off : UInt64) (v : UInt32) (s : SvmState) :
    storeU32 b off v s = .ok () (s.writeU32 (b + off) v) := rfl

private theorem insCpiOk_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {s' : SvmState}
    (h : Percolator.InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () s') :
    insCpiOk c pid ms sg ix cpi = true := by
  unfold insCpiOk LeanSVM.Verify.HandlerContract.Contract.succeeded
  rw [h]

private theorem runInsCpi_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {s' : SvmState}
    (h : Percolator.InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () s') :
    runInsCpi c pid ms sg ix cpi = commitTx c ms sg s' := by
  unfold runInsCpi executeChainTxnWithCpi
  dsimp only
  rw [h]

private theorem depIns_dispatch_ok_gen (c : Chain) (hSlot80 : c.slot = 80)
    (S : LocalTxSetup c cpiDepMs [insOwnerKey] (depositIx 5_000) insPid)
    (hA0 : S.slots.acct ⟨0, by decide⟩ = mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId)
    (hA1 : S.slots.acct ⟨1, by decide⟩ = mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0)
    (hA2 : S.slots.acct ⟨2, by decide⟩ = mkSysAcct insOwnerKey 500_000)
    (hA3 : S.slots.acct ⟨3, by decide⟩ = mkCpiDexAcct 10_000 10_000)
    (hA4 : S.slots.acct ⟨4, by decide⟩ = mkCpiMktAcct insInstantPoolKey insMktId 10_000 0)
    (hA5 : S.slots.acct ⟨5, by decide⟩ = mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000)
    (hA6 : S.slots.acct ⟨6, by decide⟩ = mkSplMintAcct insMintKey 6)
    (hA7 : S.slots.acct ⟨7, by decide⟩ = mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000)
    (hA8 : S.slots.acct ⟨8, by decide⟩ = mkSplProgAcct) :
    let cpi := depositCoreCheckCpi insCoreProgKey 5_000
    insCpiOk c insPid cpiDepMs [insOwnerKey] (depositIx 5_000) cpi = true ∧
    ∃ p' r',
      (runInsCpi c insPid cpiDepMs [insOwnerKey] (depositIx 5_000) cpi).accts
        insInstantPoolKey = some p' ∧
      (runInsCpi c insPid cpiDepMs [insOwnerKey] (depositIx 5_000) cpi).accts
        insReceiptKey = some r' ∧
      (InsPoolView.readBytes p'.data).totalShares = 3_000 ∧
      (InsReceiptView.readBytes r'.data).shares = 2_000 := by
  let ms := cpiDepMs
  let sg := [insOwnerKey]
  let ix := depositIx 5_000
  let cpi := depositCoreCheckCpi insCoreProgKey 5_000
  let s0 : SvmState := serializeTxWithCpi c ms sg ix insPid cpi
  have hValid : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    S.bounds.valid_input_withCpi insPid cpi
  have hParse := hValid.parseIxOnly_valid
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f4 := S.facts 4 (by decide)
  have f8 := S.facts 8 (by decide)
  have f9 := S.facts 9 (by decide)
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = InsPoolOff.size.toNat := by
    rw [hA0]
    exact size_patchFieldList ..
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = InsRecOff.size.toNat := by
    rw [hA1]
    exact size_patchFieldList ..
  have hSz4 : (S.slots.acct ⟨4, by decide⟩).data.size = MktOff.size.toNat := by
    rw [hA4]
    exact size_patchFieldList ..
  have hSpecsLen : (txAccSpecs c ms sg).length = 10 := (txAccSpecs_length c ms sg).trans rfl
  have hNC : ∀ i (hi : i < 9),
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) s0 =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (i + 1)) s0 :=
    fun i hi => hValid.nextCursor_at (by omega)
  have hND : ∀ i (hi : i < 10),
      InsuranceModule.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) s0 = .ok () s0 := by
    intro i hi
    have hM : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) = ABI.nonDupMarker :=
      (S.facts i (show i < ms.length from hi)).marker
    exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hM, rfl⟩
  have hSp0 : s0.stackSp = STACK_MEM_HI := serializeTxWithCpi_sp c ms sg ix insPid cpi
  have hClk := (fwd_clock_of InsuranceModule.getClockSlot) s0
    ⟨by
      rw [hSp0]
      decide, by
      rw [hSp0]
      exact Nat.le_refl _⟩
    (by
      rw [hSp0]
      decide)
  obtain ⟨sClk, hClkRun, hClkMem, hClkSp⟩ :
      ∃ sClk, InsuranceModule.getClockSlot s0 = .ok 80 sClk ∧
        MemStackOr s0 sClk (fun _ => False) ∧ sClk.stackSp = STACK_MEM_HI - 40 :=
    ⟨SvmStep.state (InsuranceModule.getClockSlot s0),
      by
        have hR := hClk.1.run
        have hS0Slot : s0.slot = 80 := hSlot80
        simpa only [hS0Slot] using hR,
      hClk.1.mem, hClk.2.trans (by rw [hSp0])⟩
  have hClkCfg := getClockSlot_cfg hClkRun
  let pData := S.slots.dataPtr 0
  let rData := S.slots.dataPtr 1
  let sW1 := sClk.writeU64 (pData + InsPoolOff.totalShares) 3_000
  let sW2 := sW1.writeU64 (rData + InsRecOff.shares) 2_000
  let sW3 := sW2.writeU32 (rData + InsRecOff.lastDepositBucket) 5
  let sW4 := sW3.writeU64 (rData + InsRecOff.lastDepositSlot) 80
  let sW5 := sW4.writeU64 (rData + InsRecOff.startSlot) 80
  obtain ⟨sMid, hSMid⟩ : ∃ sMid, sMid = sW5.writeU64 (rData + InsRecOff.minShares) 1_000 := ⟨_, rfl⟩
  have hMidCfg : sMid.cpiHandler = sClk.cpiHandler ∧ sMid.linkedCalleeProgs = sClk.linkedCalleeProgs ∧
      sMid.txDataAllocated = sClk.txDataAllocated ∧ sMid.callerSlotPrivileges = sClk.callerSlotPrivileges ∧
      sMid.callerSlotOrigDataLens = sClk.callerSlotOrigDataLens ∧ sMid.cpiBaselineMem = sClk.cpiBaselineMem ∧
      sMid.stackSp = sClk.stackSp := by
    rw [hSMid]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hW0 := FrameAuto.slot_data_subspan (off := 0) (w := InsPoolOff.size)
    (S.nonDup ⟨0, by decide⟩) (by
      rw [hSz0]
      exact Nat.le_add_right _ _)
  have hW1 := FrameAuto.slot_data_subspan (off := 0) (w := InsRecOff.size)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_add_right _ _)
  have hSpan0 : SpanValid pData InsPoolOff.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hW0 (S.nonDup _)
  have hSpan1 : SpanValid rData InsRecOff.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hW1 (S.nonDup _)
  have hMidOut : ∀ x,
      (¬ inSpan (pData + InsPoolOff.totalShares) 8 x) →
      (¬ inSpan (rData + InsRecOff.shares) 8 x) →
      (¬ inSpan (rData + InsRecOff.lastDepositBucket) 4 x) →
      (¬ inSpan (rData + InsRecOff.lastDepositSlot) 8 x) →
      (¬ inSpan (rData + InsRecOff.startSlot) 8 x) →
      (¬ inSpan (rData + InsRecOff.minShares) 8 x) →
      sMid.mem x = sClk.mem x := by
    intro x h1 h2 h3 h4 h5 h6
    have hn1 := Nat.le_of_lt (inAccMem_sub hSpan0 (off := InsPoolOff.totalShares) (w := 8) (by decide)).2
    have hn2 := Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.shares) (w := 8) (by decide)).2
    have hn3 := Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.lastDepositBucket) (w := 4) (by decide)).2
    have hn4 := Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.lastDepositSlot) (w := 8) (by decide)).2
    have hn5 := Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.startSlot) (w := 8) (by decide)).2
    have hn6 := Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.minShares) (w := 8) (by decide)).2
    rw [hSMid, mem_writeU64_outside_span sW5 _ x _ hn6 h6,
      mem_writeU64_outside_span sW4 _ x _ hn5 h5,
      mem_writeU64_outside_span sW3 _ x _ hn4 h4,
      mem_writeU32_outside sW2 _ x _ hn3 h3,
      mem_writeU64_outside_span sW1 _ x _ hn2 h2,
      mem_writeU64_outside_span sClk _ x _ hn1 h1]
  have hMidFrame : MemStackOr S.slots.sPre sMid (S.slots.inDirtyDataSlots [0, 1]) := by
    intro x hNot
    have hHi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun h => hNot (.inl h))
    have hNotD : ¬ S.slots.inDirtyDataSlots [0, 1] x := fun h => hNot (.inr h)
    have hNotF (i : Fin ms.length) (hi : i.val ∈ ([0, 1] : List Nat)) (off w : UInt64)
        (hFit : off.toNat + w.toNat ≤ (S.slots.acct i).data.size) :
        ¬ inSpan (S.slots.dataPtr i.val + off) w x :=
      fun hIn => hNotD (AccountFrameAuto.inDirtyDataSlots_of_field S.slots hi (S.nonDup i) hFit x hIn)
    have hEqClk : sMid.mem x = sClk.mem x := hMidOut x
      (hNotF ⟨0, by decide⟩ (by decide) InsPoolOff.totalShares 8 (by
        rw [hSz0]
        decide))
      (hNotF ⟨1, by decide⟩ (by decide) InsRecOff.shares 8 (by
        rw [hSz1]
        decide))
      (hNotF ⟨1, by decide⟩ (by decide) InsRecOff.lastDepositBucket 4 (by
        rw [hSz1]
        decide))
      (hNotF ⟨1, by decide⟩ (by decide) InsRecOff.lastDepositSlot 8 (by
        rw [hSz1]
        decide))
      (hNotF ⟨1, by decide⟩ (by decide) InsRecOff.startSlot 8 (by
        rw [hSz1]
        decide))
      (hNotF ⟨1, by decide⟩ (by decide) InsRecOff.minShares 8 (by
        rw [hSz1]
        decide))
    have hClkEq : sClk.mem x = s0.mem x := hClkMem x (fun h => h.elim (by omega) False.elim)
    exact (hEqClk.trans hClkEq).trans (congrFun (serializeTxWithCpi_mem c ms sg ix insPid cpi) x)
  let accs7 : Ptr := (STACK_MEM_HI - 40) - 56
  obtain ⟨sA7, hSA7⟩ : ∃ sA7, sA7 =
      ((((((({ sMid with stackSp := accs7 } : SvmState).writeU64 (accs7 + 0) (S.slots.slotPtr 3)).writeU64
        (accs7 + 8) (S.slots.slotPtr 4)).writeU64 (accs7 + 16) (S.slots.slotPtr 2)).writeU64
        (accs7 + 24) (S.slots.slotPtr 5)).writeU64 (accs7 + 32) (S.slots.slotPtr 6)).writeU64
        (accs7 + 40) (S.slots.slotPtr 7)).writeU64 (accs7 + 48) (S.slots.slotPtr 8) := ⟨_, rfl⟩
  obtain ⟨tCpi, hCpiRun, hPostMem⟩ := depIns_cpi_step_ok c S sMid sA7 hSA7 hMidFrame
    (hMidCfg.1.trans hClkCfg.1)
    (hMidCfg.2.1.trans (hClkCfg.2.1.trans (serializeTxWithCpi_linked c ms sg ix insPid cpi)))
    (hMidCfg.2.2.1.trans (hClkCfg.2.2.1.trans (serializeTxWithCpi_txAlloc c ms sg ix insPid cpi)))
    (hMidCfg.2.2.2.1.trans (hClkCfg.2.2.2.1.trans (serializeTxWithCpi_priv c ms sg ix insPid cpi)))
    (hMidCfg.2.2.2.2.1.trans (hClkCfg.2.2.2.2.1.trans (serializeTxWithCpi_origLens c ms sg ix insPid cpi)))
    (hMidCfg.2.2.2.2.2.1.trans (hClkCfg.2.2.2.2.2.trans (serializeTxWithCpi_baseline c ms sg ix insPid cpi)))
    hA2 hA3 hA4 hA5 hA6 hA7 hA8
  have hS0Mem : s0.mem = S.slots.sPre.mem := serializeTxWithCpi_mem c ms sg ix insPid cpi
  have hS0U8 (a : Ptr) : s0.readU8 a = S.slots.sPre.readU8 a := by simp only [SvmState.readU8, hS0Mem]
  have hS0U32 (a : Ptr) : s0.readU32 a = S.slots.sPre.readU32 a := by simp only [SvmState.readU32, hS0Mem]
  have hS0U64 (a : Ptr) : s0.readU64 a = S.slots.sPre.readU64 a := by
    simp only [SvmState.readU64, SvmState.readU32, hS0Mem]
  have hS0Pk (a : Ptr) : readPubkey s0 a = readPubkey S.slots.sPre a := by simp only [readPubkey, hS0U64]
  let sPost := { tCpi with logs := tCpi.logs ++
    [s!"{EVT_INS_DEPOSIT} {(5_000 : UInt64)} {(1_000 : UInt64)} {(3_000 : UInt64)} {(10_000 : UInt64)}"] }
  have hDispOk : Percolator.InsuranceModule.dispatch ACC_MEM_LO s0 = .ok () sPost := by
    unfold Percolator.InsuranceModule.dispatch
    rw [bind_ok hParse]
    dsimp only
    rw [bind_ok (by
      unfold SolanaM.require
      have hGe1 : (1 : UInt64) ≤ UInt64.ofNat ix.size := by
        change (1 : UInt64) ≤ UInt64.ofNat (depositIx 5_000).size
        decide
      simp only [hGe1, decide_true, ↓reduceIte, SolanaM.pure] :
      SolanaM.require (UInt64.ofNat ix.size ≥ 1) Err.invalidInstructionData s0 = .ok () s0)]
    have hIx0 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) = 1 := by
      rw [hS0U8]
      have h1 := S.ixByte 0 (by decide)
      rw [u64_add_0] at h1
      exact h1.trans (by decide)
    rw [bind_ok (by
      simp only [loadU8, rawLoadU8, u64_add_0, hIx0] :
      loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0 s0 = .ok 1 s0)]
    simp only [show ((1 : UInt8) == 0) = false by decide,
      show ((1 : UInt8) == 1) = true by decide, Bool.false_eq_true, ↓reduceIte]
    unfold handleDeposit
    have hPeek : peekPoolKind ACC_MEM_LO s0 = .ok 0 s0 := by
      unfold peekPoolKind
      rw [bind_ok hParse]
      dsimp only
      rw [bind_ok (by
        unfold AccountView.dataLen rawLoadU64
        rfl : AccountView.dataLen (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) s0 =
          .ok (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)) s0)]
      have hLen : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset) =
          UInt64.ofNat (S.slots.acct ⟨0, by decide⟩).data.size := by
        rw [hS0U64]
        exact f0.dataLen
      rw [hLen, hSz0, hSpecsLen]
      simp only [show (UInt64.ofNat 10 ≥ 1 &&
          UInt64.ofNat InsPoolOff.size.toNat > InsPoolOff.poolKind) = true by decide,
        ↓reduceIte, loadU8, rawLoadU8]
      have hK : s0.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) +
          InsPoolOff.poolKind) = 0 := by
        rw [hS0U8]
        have h1 := f0.readU8 InsPoolOff.poolKind (by
          rw [hSz0]
          decide)
        rw [hA0] at h1
        exact h1.trans (by
          simp only [mkCpiPoolAcct, byteArrayRead_patchFieldList]
          decide)
      rw [hK]
    rw [bind_ok hPeek]
    unfold handleDepositK
    rw [bind_ok hParse]
    dsimp only
    rw [bind_ok (by
      rw [hSpecsLen]
      unfold SolanaM.require
      have hG : (UInt64.ofNat 10 ≥ 10 &&
          (UInt64.ofNat ix.size == 9 || UInt64.ofNat ix.size ≥ 17)) = true := by
        change (UInt64.ofNat 10 ≥ 10 &&
          (UInt64.ofNat (depositIx 5_000).size == 9 || UInt64.ofNat (depositIx 5_000).size ≥ 17)) = true
        decide
      simp only [hG, ↓reduceIte, SolanaM.pure] :
      SolanaM.require (UInt64.ofNat (txAccSpecs c ms sg).length ≥ 10 &&
        (UInt64.ofNat ix.size == 9 || UInt64.ofNat ix.size ≥ 17)) Err.invalidInstructionData s0 = .ok () s0)]
    rw [bind_ok (hNC 0 (by decide)), bind_ok (hNC 1 (by decide)), bind_ok (hNC 2 (by decide)),
      bind_ok (hNC 3 (by decide)), bind_ok (hNC 4 (by decide)), bind_ok (hNC 5 (by decide)),
      bind_ok (hNC 6 (by decide)), bind_ok (hNC 7 (by decide)), bind_ok (hNC 8 (by decide))]
    simp only [Nat.reduceAdd]
    rw [bind_ok (hND 0 (by decide)), bind_ok (hND 1 (by decide)), bind_ok (hND 2 (by decide)),
      bind_ok (hND 3 (by decide)), bind_ok (hND 4 (by decide)), bind_ok (hND 5 (by decide)),
      bind_ok (hND 6 (by decide)), bind_ok (hND 7 (by decide)), bind_ok (hND 8 (by decide)),
      bind_ok (hND 9 (by decide))]
    have hWr (i : Fin ms.length) (hw : metaIsWritable ms (S.slots.key i) = true) :
        AccountView.isWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val) s0 = .ok true s0 := by
      have h1 : s0.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val + ABI.accIsWritableOffset) ≠ 0 := by
        rw [hS0U8]
        exact (S.facts i.val i.isLt).writable_ne hw
      simp only [AccountView.isWritable, Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure, SolanaM.pure,
        bne_iff_ne.mpr h1]
    have hSig : AccountView.isSigner (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) s0 = .ok true s0 := by
      have h1 : s0.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2 + ABI.accIsSignerOffset) ≠ 0 := by
        rw [hS0U8]
        exact f2.signer_ne (List.mem_singleton_self _)
      simp only [AccountView.isSigner, Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure, SolanaM.pure,
        bne_iff_ne.mpr h1]
    rw [bind_ok (hWr ⟨0, by decide⟩ (by
        change metaIsWritable cpiDepMs insInstantPoolKey = true
        decide)),
      bind_ok (by rfl : SolanaM.require true Err.invalidAccountData s0 = .ok () s0),
      bind_ok (hWr ⟨1, by decide⟩ (by
        change metaIsWritable cpiDepMs insReceiptKey = true
        decide)),
      bind_ok (by rfl : SolanaM.require true Err.invalidAccountData s0 = .ok () s0),
      bind_ok hSig, bind_ok (by rfl : SolanaM.require true Err.missingRequiredSignature s0 = .ok () s0),
      bind_ok (hWr ⟨3, by decide⟩ (by
        change metaIsWritable cpiDepMs insDexKey = true
        decide)),
      bind_ok (by rfl : SolanaM.require true Err.invalidAccountData s0 = .ok () s0),
      bind_ok (hWr ⟨4, by decide⟩ (by
        change metaIsWritable cpiDepMs insMktKey = true
        decide)),
      bind_ok (by rfl : SolanaM.require true Err.invalidAccountData s0 = .ok () s0),
      bind_ok (hWr ⟨5, by decide⟩ (by
        change metaIsWritable cpiDepMs insUserTokKey = true
        decide)),
      bind_ok (by rfl : SolanaM.require true Err.invalidAccountData s0 = .ok () s0),
      bind_ok (hWr ⟨7, by decide⟩ (by
        change metaIsWritable cpiDepMs insVaultKey = true
        decide)),
      bind_ok (by rfl : SolanaM.require true Err.invalidAccountData s0 = .ok () s0)]
    have hSlotEq : ∀ k : Nat, accPtr ACC_MEM_LO (txAccSpecs c ms sg) k = S.slots.slotPtr k := fun _ => rfl
    have hDataEq : ∀ k : Nat, AccountView.dataPtr (S.slots.slotPtr k) = S.slots.dataPtr k := fun _ => rfl
    have hProgEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size = S.slots.progIdPtr := rfl
    have hIxPtrEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 = (TxBuilderAuto.ixSlice S.slots).ptr := rfl
    rw [hProgEq]
    simp only [hSlotEq, hIxPtrEq]
    have hChkPool : checkInsPool (S.slots.slotPtr 0) S.slots.progIdPtr s0 = .ok () s0 := by
      unfold checkInsPool
      have hOwn : readPubkey s0 (AccountView.ownerPtr (S.slots.slotPtr 0)) =
          readPubkey s0 S.slots.progIdPtr := by
        rw [hS0Pk, hS0Pk]
        change accOwner S.slots.sPre (S.slots.slotPtr 0) = readPubkey S.slots.sPre S.slots.progIdPtr
        rw [f0.owner, S.progIdRead, hA0]
        rfl
      have hDL : s0.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat InsPoolOff.size.toNat := by
        rw [hS0U64, f0.dataLen, hSz0]
      have hMag : s0.readU32 (AccountView.dataPtr (S.slots.slotPtr 0) + InsPoolOff.magic) = MAGIC_INS_POOL := by
        rw [hS0U32]
        have h1 := f0.readU32 InsPoolOff.magic (by
          rw [hSz0]
          decide)
        rw [hA0] at h1
        exact h1.trans (by
          simp only [mkCpiPoolAcct, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      rw [bind_ok (by
          rw [pubkeyEq_eq_ok, hOwn]
          simp only [decide_true] :
          pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 0)) S.slots.progIdPtr s0 = .ok true s0),
        bind_ok (by rfl : SolanaM.require true Err.illegalOwner s0 = .ok () s0),
        bind_ok (by simp only [AccountView.dataLen, rawLoadU64, hDL] :
          AccountView.dataLen (S.slots.slotPtr 0) s0 = .ok (UInt64.ofNat InsPoolOff.size.toNat) s0),
        bind_ok (by
          unfold SolanaM.require
          have hGe : UInt64.ofNat InsPoolOff.size.toNat ≥ InsPoolOff.size := by decide
          simp only [hGe, decide_true, ↓reduceIte, SolanaM.pure] :
          SolanaM.require (UInt64.ofNat InsPoolOff.size.toNat ≥ InsPoolOff.size) Err.invalidAccountData s0 = .ok () s0),
        bind_ok (by simp only [loadU32, rawLoadU32, hMag] :
          loadU32 (AccountView.dataPtr (S.slots.slotPtr 0)) InsPoolOff.magic s0 = .ok MAGIC_INS_POOL s0)]
      unfold SolanaM.require
      simp only [beq_self_eq_true, ↓reduceIte, SolanaM.pure]
    rw [bind_ok hChkPool]
    have hTokOk : LeanSVM.Token2022.checkTokenOr2022ProgWithErr (S.slots.slotPtr 8)
        PErr.invalidTokenProg s0 = .ok () s0 := by
      unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr
      have hK8 : readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 8)) = splTokenProgId := by
        rw [hS0Pk]
        exact f8.key
      unfold readPubkey at hK8
      have hw0' : s0.readU64 (AccountView.keyPtr (S.slots.slotPtr 8)) = splTokenProgId.w0 :=
        congrArg Pubkey.w0 hK8
      have hw1' : s0.readU64 (AccountView.keyPtr (S.slots.slotPtr 8) + 8) = splTokenProgId.w1 :=
        congrArg Pubkey.w1 hK8
      have hw2' : s0.readU64 (AccountView.keyPtr (S.slots.slotPtr 8) + 16) = splTokenProgId.w2 :=
        congrArg Pubkey.w2 hK8
      have hw3' : s0.readU64 (AccountView.keyPtr (S.slots.slotPtr 8) + 24) = splTokenProgId.w3 :=
        congrArg Pubkey.w3 hK8
      have hw0 : loadU64 (AccountView.keyPtr (S.slots.slotPtr 8)) 0 s0 = .ok splTokenProgId.w0 s0 := by
        simp only [loadU64, rawLoadU64, u64_add_0, hw0']
      have hw1 : loadU64 (AccountView.keyPtr (S.slots.slotPtr 8)) 8 s0 = .ok splTokenProgId.w1 s0 := by
        simp only [loadU64, rawLoadU64, hw1']
      have hw2 : loadU64 (AccountView.keyPtr (S.slots.slotPtr 8)) 16 s0 = .ok splTokenProgId.w2 s0 := by
        simp only [loadU64, rawLoadU64, hw2']
      have hw3 : loadU64 (AccountView.keyPtr (S.slots.slotPtr 8)) 24 s0 = .ok splTokenProgId.w3 s0 := by
        simp only [loadU64, rawLoadU64, hw3']
      have hSpl : LeanSVM.Token2022.keyIsSplToken (AccountView.keyPtr (S.slots.slotPtr 8)) s0 = .ok true s0 := by
        unfold LeanSVM.Token2022.keyIsSplToken
        rw [bind_ok hw0, bind_ok hw1, bind_ok hw2, bind_ok hw3]
        have hEq : (splTokenProgId.w0 == CPI.TOKEN_PROG_W0 && splTokenProgId.w1 == CPI.TOKEN_PROG_W1 &&
            splTokenProgId.w2 == CPI.TOKEN_PROG_W2 && splTokenProgId.w3 == CPI.TOKEN_PROG_W3) = true := by decide
        rw [hEq]
        rfl
      have h2022 : LeanSVM.Token2022.keyIsToken2022 (AccountView.keyPtr (S.slots.slotPtr 8)) s0 = .ok false s0 := by
        unfold LeanSVM.Token2022.keyIsToken2022
        rw [bind_ok hw0, bind_ok hw1, bind_ok hw2, bind_ok hw3]
        have hEq : (splTokenProgId.w0 == CPI.TOKEN_2022_W0 && splTokenProgId.w1 == CPI.TOKEN_2022_W1 &&
            splTokenProgId.w2 == CPI.TOKEN_2022_W2 && splTokenProgId.w3 == CPI.TOKEN_2022_W3) = false := by decide
        rw [hEq]
        rfl
      rw [bind_ok hSpl, bind_ok h2022]
      rfl
    rw [bind_ok hTokOk]
    have hAmt : s0.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 5_000 := by
      rw [hS0U64]
      exact (S.ixWord 1 (by decide)).trans (by decide +kernel)
    rw [bind_ok (by simp [loadU64, rawLoadU64, hAmt] :
      loadU64 (TxBuilderAuto.ixSlice S.slots).ptr 1 s0 = .ok 5_000 s0)]
    rw [bind_ok (by
      unfold SolanaM.require
      simp only [show ((5_000 : UInt64) > 0) = true by decide, decide_true, ↓reduceIte, SolanaM.pure] :
      SolanaM.require ((5_000 : UInt64) > 0) PErr.invalidParams s0 = .ok () s0)]
    have hNot17 : ¬ (UInt64.ofNat ix.size ≥ 17) := by
      change ¬ (UInt64.ofNat (depositIx 5_000).size ≥ 17)
      decide
    simp only [hNot17, ↓reduceIte, pure_bind, hDataEq]
    have hPkEq (j : Fin ms.length) (off : UInt64) (expected : Pubkey)
        (hFit : off.toNat + 32 ≤ InsPoolOff.size.toNat)
        (hKey : S.slots.key j = expected)
        (hEq : byteArrayReadPubkey (mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId).data off.toNat =
          expected) :
        pubkeyEq (AccountView.keyPtr (S.slots.slotPtr j.val)) (pData + off) s0 = .ok true s0 := by
      have h1 := f0.readPubkey off (by
        rw [hSz0]
        exact hFit)
      rw [hA0] at h1
      have hK : readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr j.val)) = expected := by
        rw [hS0Pk]
        exact (S.facts j.val j.isLt).key.trans hKey
      have hP : readPubkey s0 (pData + off) = expected := by
        rw [hS0Pk]
        exact h1.trans hEq
      simp only [pubkeyEq_eq_ok, hK, hP, decide_true]
    rw [bind_ok (hPkEq ⟨9, by decide⟩ InsPoolOff.percolatorProg insCoreProgKey (by decide) rfl (by
          simp only [mkCpiPoolAcct, byteArrayReadPubkey, byteArrayReadU64,
            byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)),
      bind_ok (by rfl : SolanaM.require true IErr.progMismatch s0 = .ok () s0),
      bind_ok (hPkEq ⟨3, by decide⟩ InsPoolOff.dex insDexKey (by decide) rfl (by
          simp only [mkCpiPoolAcct, byteArrayReadPubkey, byteArrayReadU64,
            byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)),
      bind_ok (by rfl : SolanaM.require true IErr.dexMismatch s0 = .ok () s0),
      bind_ok (hPkEq ⟨4, by decide⟩ InsPoolOff.market insMktKey (by decide) rfl (by
          simp only [mkCpiPoolAcct, byteArrayReadPubkey, byteArrayReadU64,
            byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)),
      bind_ok (by rfl : SolanaM.require true IErr.mktMismatch s0 = .ok () s0),
      bind_ok (hPkEq ⟨6, by decide⟩ InsPoolOff.quoteMint insMintKey (by decide) rfl (by
          simp only [mkCpiPoolAcct, byteArrayReadPubkey, byteArrayReadU64,
            byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)),
      bind_ok (by rfl : SolanaM.require true IErr.mintMismatch s0 = .ok () s0)]
    have hCheckedAdd (a b c : UInt64) (hSum : a + b = c) (hGe : c ≥ a) :
        checkedAdd64 a b s0 = .ok c s0 := by
      unfold checkedAdd64
      rw [hSum, bind_ok (by
        unfold SolanaM.require
        simp only [hGe, decide_true, ↓reduceIte, SolanaM.pure] :
        SolanaM.require (c ≥ a) Err.arithmeticOverflow s0 = .ok () s0)]
      rfl
    have hMktOwn : pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 4))
        (AccountView.keyPtr (S.slots.slotPtr 9)) s0 = .ok true s0 := by
      have h1 : readPubkey s0 (AccountView.ownerPtr (S.slots.slotPtr 4)) = insCoreProgKey := by
        rw [hS0Pk]
        change accOwner S.slots.sPre (S.slots.slotPtr 4) = insCoreProgKey
        rw [f4.owner, hA4]
        rfl
      have h2 : readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 9)) = insCoreProgKey := by
        rw [hS0Pk]
        exact f9.key
      simp only [pubkeyEq_eq_ok, h1, h2, decide_true]
    have hMktDL : AccountView.dataLen (S.slots.slotPtr 4) s0 = .ok (UInt64.ofNat MktOff.size.toNat) s0 := by
      simp only [AccountView.dataLen, rawLoadU64, hS0U64, f4.dataLen, hSz4]
    have hMktMag : loadU32 (S.slots.dataPtr 4) MktOff.magic s0 = .ok MAGIC_MARKET s0 := by
      have h1 := f4.readU32 MktOff.magic (by
        rw [hSz4]
        decide)
      rw [hA4] at h1
      have h1' : S.slots.sPre.readU32 (S.slots.dataPtr 4 + MktOff.magic) = MAGIC_MARKET :=
        h1.trans (by
          simp only [mkCpiMktAcct, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      simp only [loadU32, rawLoadU32, hS0U32, h1']
    have hMktId : requireMarketId pData (S.slots.dataPtr 4) s0 = .ok () s0 := by
      unfold requireMarketId
      have h1 := f0.readU64 InsPoolOff.marketId (by
        rw [hSz0]
        decide)
      have h2 := f4.readU64 MktOff.marketId (by
        rw [hSz4]
        decide)
      rw [hA0] at h1
      rw [hA4] at h2
      have h1' : S.slots.sPre.readU64 (pData + InsPoolOff.marketId) = insMktId :=
        h1.trans (by
          simp only [mkCpiPoolAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      have h2' : S.slots.sPre.readU64 (S.slots.dataPtr 4 + MktOff.marketId) = insMktId :=
        h2.trans (by
          simp only [mkCpiMktAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      rw [bind_ok (by simp only [loadU64, rawLoadU64, hS0U64, h1'] :
            loadU64 pData InsPoolOff.marketId s0 = .ok insMktId s0),
          bind_ok (by simp only [loadU64, rawLoadU64, hS0U64, h2'] :
            loadU64 (S.slots.dataPtr 4) MktOff.marketId s0 = .ok insMktId s0)]
      unfold SolanaM.require
      simp only [beq_self_eq_true, ↓reduceIte, SolanaM.pure]
    have hMktSt : loadU8 (S.slots.dataPtr 4) MktOff.status s0 = .ok STATUS_ACTIVE s0 := by
      have h1 := f4.readU8 MktOff.status (by
        rw [hSz4]
        decide)
      rw [hA4] at h1
      have h1' : S.slots.sPre.readU8 (S.slots.dataPtr 4 + MktOff.status) = STATUS_ACTIVE :=
        h1.trans (by
          simp only [mkCpiMktAcct, byteArrayRead_patchFieldList]
          decide)
      simp only [loadU8, rawLoadU8, hS0U8, h1']
    have hNav : depositNav 0 (S.slots.dataPtr 4) s0 = .ok 10_000 s0 := by
      unfold depositNav
      have h1 := f4.readU64 MktOff.insurance (by
        rw [hSz4]
        decide)
      have h2 := f4.readU64 MktOff.insFronted (by
        rw [hSz4]
        decide)
      rw [hA4] at h1 h2
      have h1' : S.slots.sPre.readU64 (S.slots.dataPtr 4 + MktOff.insurance) = 10_000 :=
        h1.trans (by
          simp only [mkCpiMktAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      have h2' : S.slots.sPre.readU64 (S.slots.dataPtr 4 + MktOff.insFronted) = 0 :=
        h2.trans (by
          simp only [mkCpiMktAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [bind_ok (by simp only [loadU64, rawLoadU64, hS0U64, h1'] :
            loadU64 (S.slots.dataPtr 4) MktOff.insurance s0 = .ok 10_000 s0),
          bind_ok (by simp only [loadU64, rawLoadU64, hS0U64, h2'] :
            loadU64 (S.slots.dataPtr 4) MktOff.insFronted s0 = .ok 0 s0),
          bind_ok (by rfl : SolanaM.require ((0 : UInt64) == 0) PErr.nonzeroState s0 = .ok () s0)]
      rfl
    have hRecOwn : pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 1)) S.slots.progIdPtr s0 = .ok true s0 := by
      have h1 : readPubkey s0 (AccountView.ownerPtr (S.slots.slotPtr 1)) = insPid := by
        rw [hS0Pk]
        change accOwner S.slots.sPre (S.slots.slotPtr 1) = insPid
        rw [f1.owner, hA1]
        rfl
      have h2 : readPubkey s0 S.slots.progIdPtr = insPid := by
        rw [hS0Pk]
        exact S.progIdRead
      simp only [pubkeyEq_eq_ok, h1, h2, decide_true]
    have hRecDL : AccountView.dataLen (S.slots.slotPtr 1) s0 = .ok (UInt64.ofNat InsRecOff.size.toNat) s0 := by
      simp only [AccountView.dataLen, rawLoadU64, hS0U64, f1.dataLen, hSz1]
    have hTotSh : loadU64 pData InsPoolOff.totalShares s0 = .ok 2_000 s0 := by
      have h1 := f0.readU64 InsPoolOff.totalShares (by
        rw [hSz0]
        decide)
      rw [hA0] at h1
      have h1' : S.slots.sPre.readU64 (pData + InsPoolOff.totalShares) = 2_000 :=
        h1.trans (by
          simp only [mkCpiPoolAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      simp only [loadU64, rawLoadU64, hS0U64, h1']
    have hMintSh : depositMintShares 0 (S.slots.dataPtr 4) 5_000 2_000 10_000 s0 = .ok 1_000 s0 := by
      unfold depositMintShares
      exact (LeanSVM.Math.mulDiv64_ok_iff 5_000 2_000 10_000 1_000 s0 s0).mpr
        ⟨by decide, by decide, rfl⟩
    have hRMag : loadU32 rData InsRecOff.magic s0 = .ok MAGIC_INS_RECPT s0 := by
      have h1 := f1.readU32 InsRecOff.magic (by
        rw [hSz1]
        decide)
      rw [hA1] at h1
      have h1' : S.slots.sPre.readU32 (rData + InsRecOff.magic) = MAGIC_INS_RECPT :=
        h1.trans (by
          simp only [mkCpiReceiptAcct, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      simp only [loadU32, rawLoadU32, hS0U32, h1']
    have hRPool : pubkeyEq (rData + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0)) s0 = .ok true s0 := by
      have h1 := f1.readPubkey InsRecOff.pool (by
        rw [hSz1]
        decide)
      rw [hA1] at h1
      have hA : readPubkey s0 (rData + InsRecOff.pool) = insInstantPoolKey := by
        rw [hS0Pk]
        exact h1.trans (by
          simp only [mkCpiReceiptAcct, byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32,
            byteArrayRead_patchFieldList]
          decide)
      have hB : readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 0)) = insInstantPoolKey := by
        rw [hS0Pk]
        exact f0.key
      simp only [pubkeyEq_eq_ok, hA, hB, decide_true]
    have hROwn : pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2)) s0 = .ok true s0 := by
      have h1 := f1.readPubkey InsRecOff.owner (by
        rw [hSz1]
        decide)
      rw [hA1] at h1
      have hA : readPubkey s0 (rData + InsRecOff.owner) = insOwnerKey := by
        rw [hS0Pk]
        exact h1.trans (by
          simp only [mkCpiReceiptAcct, byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32,
            byteArrayRead_patchFieldList]
          decide)
      have hB : readPubkey s0 (AccountView.keyPtr (S.slots.slotPtr 2)) = insOwnerKey := by
        rw [hS0Pk]
        exact f2.key
      simp only [pubkeyEq_eq_ok, hA, hB, decide_true]
    have hOldSh : loadU64 rData InsRecOff.shares s0 = .ok 1_000 s0 := by
      have h1 := f1.readU64 InsRecOff.shares (by
        rw [hSz1]
        decide)
      rw [hA1] at h1
      have h1' : S.slots.sPre.readU64 (rData + InsRecOff.shares) = 1_000 :=
        h1.trans (by
          simp only [mkCpiReceiptAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      simp only [loadU64, rawLoadU64, hS0U64, h1']
    have hOldMin : loadU64 rData InsRecOff.minShares s0 = .ok 1_000 s0 := by
      have h1 := f1.readU64 InsRecOff.minShares (by
        rw [hSz1]
        decide)
      rw [hA1] at h1
      have h1' : S.slots.sPre.readU64 (rData + InsRecOff.minShares) = 1_000 :=
        h1.trans (by
          simp only [mkCpiReceiptAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide)
      simp only [loadU64, rawLoadU64, hS0U64, h1']
    rw [bind_ok hMktOwn, bind_ok (by rfl : SolanaM.require true Err.illegalOwner s0 = .ok () s0),
      bind_ok hMktDL, bind_ok (by
        unfold SolanaM.require
        simp only [show (UInt64.ofNat MktOff.size.toNat ≥ MktOff.size) = true by decide,
          decide_true, ↓reduceIte, SolanaM.pure] :
        SolanaM.require (UInt64.ofNat MktOff.size.toNat ≥ MktOff.size) Err.invalidAccountData s0 = .ok () s0),
      bind_ok hMktMag, bind_ok (by
        unfold SolanaM.require
        simp only [beq_self_eq_true, ↓reduceIte, SolanaM.pure] :
        SolanaM.require (MAGIC_MARKET == MAGIC_MARKET) PErr.invalidMagic s0 = .ok () s0),
      bind_ok hMktId, bind_ok hMktSt, bind_ok (by
        unfold SolanaM.require
        simp only [beq_self_eq_true, ↓reduceIte, SolanaM.pure] :
        SolanaM.require (STATUS_ACTIVE == STATUS_ACTIVE) PErr.invalidStatus s0 = .ok () s0),
      bind_ok hNav, bind_ok hRecOwn, bind_ok (by rfl : SolanaM.require true Err.illegalOwner s0 = .ok () s0),
      bind_ok hRecDL, bind_ok (by
        unfold SolanaM.require
        simp only [show (UInt64.ofNat InsRecOff.size.toNat == InsRecOff.size) = true by decide,
          ↓reduceIte, SolanaM.pure] :
        SolanaM.require (UInt64.ofNat InsRecOff.size.toNat == InsRecOff.size) Err.invalidAccountData s0 = .ok () s0),
      bind_ok hTotSh]
    simp only [show ((2_000 : UInt64) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok (by
        unfold SolanaM.require
        simp only [show ((10_000 : UInt64) > 0) = true by decide, decide_true, ↓reduceIte, SolanaM.pure] :
        SolanaM.require ((10_000 : UInt64) > 0) IErr.poolWipedOut s0 = .ok () s0),
      bind_ok hMintSh,
      bind_ok (by
        unfold SolanaM.require
        simp only [show ((1_000 : UInt64) > 0) = true by decide, decide_true, ↓reduceIte, SolanaM.pure] :
        SolanaM.require ((1_000 : UInt64) > 0) PErr.invalidParams s0 = .ok () s0),
      bind_ok (hCheckedAdd 2_000 1_000 3_000 (by decide) (by decide)),
      bind_ok (by
        unfold SolanaM.require
        simp only [show ((1_000 : UInt64) ≥ 0) = true by decide, decide_true, ↓reduceIte, SolanaM.pure] :
        SolanaM.require ((1_000 : UInt64) ≥ 0) IErr.minSharesNotMet s0 = .ok () s0),
      bind_ok hRMag]
    simp only [show (MAGIC_INS_RECPT == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok (by
        unfold SolanaM.require
        simp only [beq_self_eq_true, ↓reduceIte, SolanaM.pure] :
        SolanaM.require (MAGIC_INS_RECPT == MAGIC_INS_RECPT) PErr.invalidMagic s0 = .ok () s0),
      bind_ok hRPool, bind_ok (by rfl : SolanaM.require true IErr.poolMismatch s0 = .ok () s0),
      bind_ok hROwn, bind_ok (by rfl : SolanaM.require true PErr.ownerMismatch s0 = .ok () s0),
      bind_ok hOldSh, bind_ok hOldMin,
      bind_ok (hCheckedAdd 1_000 1_000 2_000 (by decide) (by decide)),
      bind_ok hClkRun]
    simp only [show (((80 : UInt64) >>> 4) &&& 0xFFFFFFFF).toUInt32 = 5 by decide,
      show ((1_000 : UInt64) == 0) = false by decide,
      show ((1_000 : UInt64) ≤ 2_000) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    have hAlloc56 : stackAlloc 56 sMid = .ok accs7 { sMid with stackSp := accs7 } := by
      unfold stackAlloc rawStackAlloc
      have hSpMid : sMid.stackSp = STACK_MEM_HI - 40 := hMidCfg.2.2.2.2.2.2.trans hClkSp
      rw [hSpMid]
      rfl
    rw [bind_ok (storeU64_eq pData InsPoolOff.totalShares 3_000 sClk),
      bind_ok (storeU64_eq rData InsRecOff.shares 2_000 _),
      bind_ok (storeU32_eq rData InsRecOff.lastDepositBucket 5 _),
      bind_ok (storeU64_eq rData InsRecOff.lastDepositSlot 80 _),
      bind_ok (storeU64_eq rData InsRecOff.startSlot 80 _),
      bind_ok (storeU64_eq rData InsRecOff.minShares 1_000 _),
      ← hSMid, bind_ok hAlloc56,
      bind_ok (storeU64_eq accs7 0 (S.slots.slotPtr 3) _),
      bind_ok (storeU64_eq accs7 8 (S.slots.slotPtr 4) _),
      bind_ok (storeU64_eq accs7 16 (S.slots.slotPtr 2) _),
      bind_ok (storeU64_eq accs7 24 (S.slots.slotPtr 5) _),
      bind_ok (storeU64_eq accs7 32 (S.slots.slotPtr 6) _),
      bind_ok (storeU64_eq accs7 40 (S.slots.slotPtr 7) _),
      bind_ok (storeU64_eq accs7 48 (S.slots.slotPtr 8) _),
      ← hSA7, show poolDepositOp 0 = IxOp.depositInsurance from rfl, bind_ok hCpiRun]
    unfold log64 sysLog64
    rfl
  have hOk : insCpiOk c insPid ms sg ix cpi = true := insCpiOk_of_ok hDispOk
  have hRunEq : runInsCpi c insPid ms sg ix cpi = commitTx c ms sg sPost := runInsCpi_of_ok hDispOk
  have hPostTot : sPost.readU64 (pData + InsPoolOff.totalShares) = 3_000 := by
    have hSub := inAccMem_sub hSpan0 (off := InsPoolOff.totalShares) (w := 8) (by decide)
    have hEq : sPost.readU64 (pData + InsPoolOff.totalShares) =
        sMid.readU64 (pData + InsPoolOff.totalShares) :=
      readU64_eq_of_memEqRange (Nat.le_of_lt hSub.2) (fun x hx => hPostMem x (Nat.le_trans hSub.1 hx.1))
    rw [hEq]
    have hDisj (off w : UInt64) (hFit : off.toNat + w.toNat ≤ InsRecOff.size.toNat) :
        spansDisjoint (rData + off) w (pData + InsPoolOff.totalShares) 8 := by
      have hSub0 := FrameAuto.slot_data_subspan (off := InsPoolOff.totalShares) (w := 8)
        (S.nonDup ⟨0, by decide⟩) (by
          rw [hSz0]
          exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
      have hSub1 := FrameAuto.slot_data_subspan (off := off) (w := w)
        (S.nonDup ⟨1, by decide⟩) (by
          rw [hSz1]
          exact Nat.le_trans hFit (Nat.le_add_right _ _))
      exact FrameAuto.slots_disjoint hSub1 hSub0 (by decide) (S.nonDup _) (S.nonDup _)
    have hMid1 : sMid.readU64 (pData + InsPoolOff.totalShares) = sW1.readU64 (pData + InsPoolOff.totalShares) := by
      rw [hSMid, readU64_writeU64_disjoint_span _ _ _ _
            (Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.minShares) (w := 8) (by decide)).2)
            (Nat.le_of_lt hSub.2) (hDisj InsRecOff.minShares 8 (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _
            (Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.startSlot) (w := 8) (by decide)).2)
            (Nat.le_of_lt hSub.2) (hDisj InsRecOff.startSlot 8 (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _
            (Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.lastDepositSlot) (w := 8) (by decide)).2)
            (Nat.le_of_lt hSub.2) (hDisj InsRecOff.lastDepositSlot 8 (by decide)),
        readU64_writeU32_disjoint _ _ _ _
            (Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.lastDepositBucket) (w := 4) (by decide)).2)
            (Nat.le_of_lt hSub.2) (hDisj InsRecOff.lastDepositBucket 4 (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _
            (Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.shares) (w := 8) (by decide)).2)
            (Nat.le_of_lt hSub.2) (hDisj InsRecOff.shares 8 (by decide))]
    rw [hMid1]
    exact SvmState.readU64_writeU64_same sClk _ 3_000
  have hPostRec : sPost.readU64 (rData + InsRecOff.shares) = 2_000 := by
    have hSub := inAccMem_sub hSpan1 (off := InsRecOff.shares) (w := 8) (by decide)
    have hEq : sPost.readU64 (rData + InsRecOff.shares) = sMid.readU64 (rData + InsRecOff.shares) :=
      readU64_eq_of_memEqRange (Nat.le_of_lt hSub.2) (fun x hx => hPostMem x (Nat.le_trans hSub.1 hx.1))
    rw [hEq]
    have hDisjR (off w : UInt64) (hFit : off.toNat + w.toNat ≤ InsRecOff.size.toNat)
        (hSep : off.toNat + w.toNat ≤ InsRecOff.shares.toNat ∨
          InsRecOff.shares.toNat + 8 ≤ off.toNat) :
        spansDisjoint (rData + off) w (rData + InsRecOff.shares) 8 :=
      FrameAuto.fields_disjoint hSpan1 hFit (by decide) hSep
    have hMid2 : sMid.readU64 (rData + InsRecOff.shares) = sW2.readU64 (rData + InsRecOff.shares) := by
      rw [hSMid, readU64_writeU64_disjoint_span _ _ _ _
            (Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.minShares) (w := 8) (by decide)).2)
            (Nat.le_of_lt hSub.2)
            (hDisjR InsRecOff.minShares 8 (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _
            (Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.startSlot) (w := 8) (by decide)).2)
            (Nat.le_of_lt hSub.2)
            (hDisjR InsRecOff.startSlot 8 (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _
            (Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.lastDepositSlot) (w := 8) (by decide)).2)
            (Nat.le_of_lt hSub.2)
            (hDisjR InsRecOff.lastDepositSlot 8 (by decide) (.inr (by decide))),
        readU64_writeU32_disjoint _ _ _ _
            (Nat.le_of_lt (inAccMem_sub hSpan1 (off := InsRecOff.lastDepositBucket) (w := 4) (by decide)).2)
            (Nat.le_of_lt hSub.2)
            (hDisjR InsRecOff.lastDepositBucket 4 (by decide) (.inl (by decide)))]
    rw [hMid2]
    exact SvmState.readU64_writeU64_same sW1 _ 2_000
  have hS0Eq : { S.slots.sPre with cpiHandler := cpi } = s0 := rfl
  let hWire : TxCommitAuto.ChainWireEnv c insPid
      (fun ptr st => Percolator.InsuranceModule.dispatch ptr { st with cpiHandler := cpi })
      ms sg ix ms.length (commitTx c ms sg sPost) :=
    ⟨S.slots, sPost, hS0Eq.symm ▸ hDispOk, rfl⟩
  have hEff : TxCommitAuto.CommitEffect hWire [0, 1] :=
    ⟨fun x hNot => (hPostMem x (Nat.le_of_not_lt (fun h => hNot (.inl h)))).trans (hMidFrame x hNot)⟩
  have hRb0 := TxCommitAuto.commit_mem_to_acct hWire hEff (j := ⟨0, by decide⟩) (S.nonDup _)
    (Or.inl (by
      change metaIsWritable cpiDepMs insInstantPoolKey = true
      decide))
    (fun _ => by
      rw [hA0]
      decide)
  have hRb1 := TxCommitAuto.commit_mem_to_acct hWire hEff (j := ⟨1, by decide⟩) (S.nonDup _)
    (Or.inl (by
      change metaIsWritable cpiDepMs insReceiptKey = true
      decide))
    (fun _ => by
      rw [hA1]
      decide)
  have hL0 := TxCommitAuto.commit_lookup_of_effect hWire hEff (j := ⟨0, by decide⟩) (S.nonDup _)
    (by
      change metaIsWritable cpiDepMs insInstantPoolKey = true
      decide)
    (by
      rw [hA0]
      decide)
  have hL1 := TxCommitAuto.commit_lookup_of_effect hWire hEff (j := ⟨1, by decide⟩) (S.nonDup _)
    (by
      change metaIsWritable cpiDepMs insReceiptKey = true
      decide)
    (by
      rw [hA1]
      decide)
  have hK0 : hWire.slots.key ⟨0, by decide⟩ = insInstantPoolKey := rfl
  have hK1 : hWire.slots.key ⟨1, by decide⟩ = insReceiptKey := rfl
  let p' := (commitTx c ms sg sPost).acctOrEmpty insInstantPoolKey
  let r' := (commitTx c ms sg sPost).acctOrEmpty insReceiptKey
  have hL0' : (runInsCpi c insPid ms sg ix cpi).accts insInstantPoolKey = some p' := by
    rw [hRunEq]
    change (commitTx c ms sg sPost).accts insInstantPoolKey =
      some ((commitTx c ms sg sPost).acctOrEmpty insInstantPoolKey)
    rw [← hK0]
    exact hL0
  have hL1' : (runInsCpi c insPid ms sg ix cpi).accts insReceiptKey = some r' := by
    rw [hRunEq]
    change (commitTx c ms sg sPost).accts insReceiptKey =
      some ((commitTx c ms sg sPost).acctOrEmpty insReceiptKey)
    rw [← hK1]
    exact hL1
  have hPoolTot' : (InsPoolView.readBytes p'.data).totalShares = 3_000 := by
    change byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty insInstantPoolKey).data
      InsPoolOff.totalShares.toNat = 3_000
    rw [← hK0, hRb0.u64 InsPoolOff.totalShares.toNat (by
      rw [hSz0]
      decide)]
    exact hPostTot
  have hRecSh' : (InsReceiptView.readBytes r'.data).shares = 2_000 := by
    change byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty insReceiptKey).data
      InsRecOff.shares.toNat = 2_000
    rw [← hK1, hRb1.u64 InsRecOff.shares.toNat (by
      rw [hSz1]
      decide)]
    exact hPostRec
  have hMsEq : ms = cpiDepMs := rfl
  have hSgEq : sg = [insOwnerKey] := rfl
  have hIxEq : ix = depositIx 5_000 := rfl
  have hCpiEq : cpi = depositCoreCheckCpi insCoreProgKey 5_000 := rfl
  rw [hMsEq, hSgEq, hIxEq, hCpiEq] at hOk hL0' hL1'
  dsimp only
  exact ⟨hOk, p', r', hL0', hL1', hPoolTot', hRecSh'⟩

private theorem depIns_dispatch_ok :
    let cpi := depositCoreCheckCpi insCoreProgKey 5_000
    insCpiOk cpiDepositZeroChain insPid cpiDepMs [insOwnerKey] (depositIx 5_000) cpi = true ∧
    ∃ p' r',
      (runInsCpi cpiDepositZeroChain insPid cpiDepMs [insOwnerKey] (depositIx 5_000) cpi).accts
        insInstantPoolKey = some p' ∧
      (runInsCpi cpiDepositZeroChain insPid cpiDepMs [insOwnerKey] (depositIx 5_000) cpi).accts
        insReceiptKey = some r' ∧
      (InsPoolView.readBytes p'.data).totalShares = 3_000 ∧
      (InsReceiptView.readBytes r'.data).shares = 2_000 :=
  depIns_dispatch_ok_gen cpiDepositZeroChain rfl
    (dep_localSetup 10_000 0 20_000 10_000 cpiDepMs [insOwnerKey] (depositIx 5_000) insPid
      (by decide) (by decide) (by decide))
    depZ_pool_acct depZ_rec_acct depZ_owner_acct depZ_dex_acct depZ_mkt_acct
    depZ_src_acct depZ_mint_acct depZ_vault_acct depZ_tok_acct

/-! ### `Op 1 Deposit` `*NV` Witnesses & Master Bundle `insurance_cpi_complete` -/

private theorem insPoolView_kind_eq (bs : ByteArray) :
    (InsPoolView.readBytes bs).kind = byteArrayRead bs 5 := rfl

theorem deposit_zero_dilution_and_books_nv : DepositZeroDilutionAndBooksNV := by
  have hS : LocalTxSetup cpiDepositZeroChain cpiDepMs [insOwnerKey] (depositIx 5_000) insPid :=
    dep_localSetup 10_000 0 20_000 10_000 cpiDepMs [insOwnerKey] (depositIx 5_000) insPid
      (by decide) (by decide) (by decide)
  have hLive : InsLive cpiDepositZeroChain cpiDepMs :=
    dep_live 10_000 0 20_000 10_000 cpiDepMs
  obtain ⟨hInsOk, p', r', hp', hr', hPT, hRS⟩ := depIns_dispatch_ok
  have hMsEq : cpiDepMs = depositMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey
      insMktKey insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey := rfl
  rw [hMsEq] at hS hLive hInsOk hp' hr'
  have hZKind : (InsPoolView.readBytes (cpiDepositZeroChain.acctOrEmpty insInstantPoolKey).data).kind = 0 := by
    rw [depZ_pool_acct, insPoolView_kind_eq]
    simp only [mkCpiPoolAcct, byteArrayRead_patchFieldList]
    decide
  have hZFr : (Market.readBytes (cpiDepositZeroChain.acctOrEmpty insMktKey).data).insFronted = 0 := by
    rw [depZ_mkt_acct]
    show byteArrayReadU64 (mkCpiMktAcct insInstantPoolKey insMktId 10_000 0).data
      MktOff.insFronted.toNat = 0
    simp only [mkCpiMktAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
    decide
  have hZTot : (InsPoolView.readBytes
      (cpiDepositZeroChain.acctOrEmpty insInstantPoolKey).data).totalShares = 2_000 := by
    rw [depZ_pool_acct]
    show byteArrayReadU64 (mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId).data
      InsPoolOff.totalShares.toNat = 2_000
    simp only [mkCpiPoolAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
    decide
  have hZRec : (InsReceiptView.readBytes (cpiDepositZeroChain.acctOrEmpty insReceiptKey).data).shares = 1_000 := by
    rw [depZ_rec_acct]
    show byteArrayReadU64 (mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0).data
      InsRecOff.shares.toNat = 1_000
    simp only [mkCpiReceiptAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
    decide
  refine ⟨cpiDepositZeroChain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey,
    insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 5_000,
    p', r', hS, hLive, by decide, by decide, by decide,
    hZKind, hZFr, ?_, hInsOk, hp', hr', ?_, ?_⟩
  · rw [hZTot]
    decide
  · rw [hPT, hZTot]
    decide
  · rw [hRS, hPT, hZTot, hZRec]
    decide

theorem deposit_rejects_fronted_or_bad_auth_nv : DepositRejectsFrontedOrBadAuthNV := by
  have hSF : LocalTxSetup cpiDepositFrontedChain cpiDepMs [insOwnerKey] (depositIx 5_000) insPid :=
    dep_localSetup 10_000 2_000 20_000 10_000 cpiDepMs [insOwnerKey] (depositIx 5_000) insPid
      (by decide) (by decide) (by decide)
  have hSZ : LocalTxSetup cpiDepositZeroChain cpiDepMs [insOwnerKey] (depositIx 5_000) insPid :=
    dep_localSetup 10_000 0 20_000 10_000 cpiDepMs [insOwnerKey] (depositIx 5_000) insPid
      (by decide) (by decide) (by decide)
  have hKind0 : (InsPoolView.readBytes (cpiDepositFrontedChain.acctOrEmpty insInstantPoolKey).data).kind = 0 := by
    rw [depF_pool_acct, insPoolView_kind_eq]
    simp only [mkCpiPoolAcct, byteArrayRead_patchFieldList]
    decide
  have hFFr : (Market.readBytes (cpiDepositFrontedChain.acctOrEmpty insMktKey).data).insFronted = 2_000 := by
    rw [depF_mkt_acct]
    show byteArrayReadU64 (mkCpiMktAcct insInstantPoolKey insMktId 10_000 2_000).data
      MktOff.insFronted.toNat = 2_000
    simp only [mkCpiMktAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
    decide
  have hZFr : (Market.readBytes (cpiDepositZeroChain.acctOrEmpty insMktKey).data).insFronted = 0 := by
    rw [depZ_mkt_acct]
    show byteArrayReadU64 (mkCpiMktAcct insInstantPoolKey insMktId 10_000 0).data
      MktOff.insFronted.toNat = 0
    simp only [mkCpiMktAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
    decide
  have hFPos : 0 < (Market.readBytes (cpiDepositFrontedChain.acctOrEmpty insMktKey).data).insFronted := by
    rw [hFFr]
    decide
  have hFNe : (Market.readBytes (cpiDepositFrontedChain.acctOrEmpty insMktKey).data).insFronted ≠ 0 := by
    rw [hFFr]
    decide
  have hRej := deposit_rejects_fronted_or_bad_auth cpiDepositFrontedChain insPid
    ⟨insInstantPoolKey, true⟩ ⟨insReceiptKey, true⟩ ⟨insOwnerKey, false⟩ ⟨insDexKey, true⟩
    ⟨insMktKey, true⟩ ⟨insUserTokKey, true⟩ ⟨insMintKey, false⟩ ⟨insVaultKey, true⟩
    ⟨splTokenProgId, false⟩ ⟨insCoreProgKey, false⟩ [] [insOwnerKey] (depositIx 5_000)
    (depositCoreCheckCpi insCoreProgKey 5_000) hSF (by decide) (by decide)
    (Or.inr (Or.inr (Or.inl ⟨hKind0, hFNe⟩)))
  have hMsEq : cpiDepMs = depositMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey
      insMktKey insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey := rfl
  have hMsList : [⟨insInstantPoolKey, true⟩, ⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩,
      ⟨insDexKey, true⟩, ⟨insMktKey, true⟩, ⟨insUserTokKey, true⟩, ⟨insMintKey, false⟩,
      ⟨insVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨insCoreProgKey, false⟩] =
      depositMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey
      insMktKey insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey := rfl
  have hZeroOk := depIns_dispatch_ok.1
  rw [hMsEq] at hSF hSZ hZeroOk
  rw [hMsList] at hRej
  exact ⟨cpiDepositFrontedChain, cpiDepositZeroChain, insPid, insInstantPoolKey, insReceiptKey,
    insOwnerKey, insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 5_000,
    hSF, hSZ, by decide, by decide, by decide, hKind0, hFPos, hZFr,
    hRej.1, hRej.2, hZeroOk⟩

/-- Master Half-2 audit bundle: all 10 universal theorems + all 10 paired 1-to-1 concrete `*NV`
    non-vacuity witnesses (`Op 1 Deposit #252`, `Op 2 Withdraw F > 0`, `WithdrawLive`,
    `DelayedExitLive`, `InsOwnedTypedGenesis`, `ShareLedgerGenesis`, `OwnerOnlyReceiptFrame`,
    and unknown opcode `≥ 6`) over real compiled `Percolator.InsuranceModule.dispatch`. -/
theorem insurance_cpi_complete : InsuranceCpiPromises := by
  unfold InsuranceCpiPromises
  exact ⟨deposit_zero_dilution_and_books, deposit_rejects_fronted_or_bad_auth,
    withdraw_cash_only_and_bounds, withdraw_rejects_invalid_call,
    withdraw_live, delayed_exit_live,
    dispatch_rejects_unknown_opcode, ins_owned_typed_genesis,
    share_ledger_genesis, owner_only_receipt_frame,
    deposit_zero_dilution_and_books_nv, deposit_rejects_fronted_or_bad_auth_nv,
    withdraw_cash_only_and_bounds_nv, withdraw_rejects_invalid_call_nv,
    withdraw_live_nv, delayed_exit_live_nv,
    dispatch_rejects_unknown_opcode_nv, ins_owned_typed_genesis_nv,
    share_ledger_genesis_nv, owner_only_receipt_frame_nv⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
