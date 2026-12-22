import Percolator.Insurance.CrossAudit
import Percolator.Insurance.Proofs.RealCoreNoForge
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.RealCorePidSlot

Proves that REAL compiled `Percolator.Core.dispatch` (`CrossAudit.realCoreCpi`) on 9-byte Core
liquidity CPIs (`Ops 8/9/24/25`):
1. Never mutates ANY byte of ANY `pid`-owned account (header OR data), and never mutates ANY
   owner byte of ANY account — in BOTH `.direct` and `.committed` (`runInsCpiL`) writeback modes!
2. Preserves `sysInvokeSignedC` success when stripping `linkedCalleeProgs` to `[]` (so any passing
   `.committed` Core CPI also passes in `.direct` mode with identical pre-CPI state).
-/
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiSlotEffect
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiReadback
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.CrossAudit
open Percolator.Verify.PromiseLinkedCoreCpi Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.TypedChainComposition

private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7

private theorem memWriteU64_inside' (m : UInt64 → UInt8) (p : UInt64) (v : UInt64)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) {k : Nat} (hk : k < 8) :
    memWriteU64 m p v (p + UInt64.ofNat k) = (v >>> UInt64.ofNat (8 * k)).toUInt8 := by
  have hN (j : UInt64) (hj : j.toNat < 8) : (p + j).toNat = p.toNat + j.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hNe (a b : UInt64) (ha : a.toNat < 8) (hb : b.toNat < 8) (hAB : a.toNat ≠ b.toNat) :
      (p + a == p + b) = false := by
    apply beq_false_of_ne
    intro hEq
    have hT := congrArg UInt64.toNat hEq
    rw [hN a ha, hN b hb] at hT
    omega
  have hNe0 (b : UInt64) (hb : b.toNat < 8) (hB : 0 ≠ b.toNat) :
      (p == p + b) = false := by
    have h := hNe 0 b (by decide) hb hB
    simpa only [UInt64.add_zero] using h
  unfold memWriteU64 memWriteU8
  have hIdx : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hIdx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, Nat.mul_zero, UInt64.shiftRight_zero,
      hNe0 1 (by decide) (by decide), hNe0 2 (by decide) (by decide), hNe0 3 (by decide) (by decide),
      hNe0 4 (by decide) (by decide), hNe0 5 (by decide) (by decide), hNe0 6 (by decide) (by decide),
      hNe0 7 (by decide) (by decide), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [hNe 1 2 (by decide) (by decide) (by decide), hNe 1 3 (by decide) (by decide) (by decide),
      hNe 1 4 (by decide) (by decide) (by decide), hNe 1 5 (by decide) (by decide) (by decide),
      hNe 1 6 (by decide) (by decide) (by decide), hNe 1 7 (by decide) (by decide) (by decide),
      show UInt64.ofNat 1 = 1 from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [hNe 2 3 (by decide) (by decide) (by decide), hNe 2 4 (by decide) (by decide) (by decide),
      hNe 2 5 (by decide) (by decide) (by decide), hNe 2 6 (by decide) (by decide) (by decide),
      hNe 2 7 (by decide) (by decide) (by decide),
      show UInt64.ofNat 2 = 2 from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [hNe 3 4 (by decide) (by decide) (by decide), hNe 3 5 (by decide) (by decide) (by decide),
      hNe 3 6 (by decide) (by decide) (by decide), hNe 3 7 (by decide) (by decide) (by decide),
      show UInt64.ofNat 3 = 3 from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [hNe 4 5 (by decide) (by decide) (by decide), hNe 4 6 (by decide) (by decide) (by decide),
      hNe 4 7 (by decide) (by decide) (by decide),
      show UInt64.ofNat 4 = 4 from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [hNe 5 6 (by decide) (by decide) (by decide), hNe 5 7 (by decide) (by decide) (by decide),
      show UInt64.ofNat 5 = 5 from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [hNe 6 7 (by decide) (by decide) (by decide),
      show UInt64.ofNat 6 = 6 from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [show UInt64.ofNat 7 = 7 from rfl, beq_self_eq_true, ↓reduceIte]
    rfl

private theorem slot_byte_outside_other_and_spl {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst : Fin 7}
    (hSrcSz : (b.acct src).data.size = 165) (hDstSz : (b.acct dst).data.size = 165)
    {j : Nat} (hj : j < (txAccSpecs c metas signers).length)
    (hNdJ : ((txAccSpecs c metas signers)[j]'hj).isDup = false)
    (hNe0 : j ≠ 0) (hNe1 : j ≠ 1) (hNeSrc : j ≠ src.val) (hNeDst : j ≠ dst.val)
    {x : Ptr}
    (hxLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat)
    (hxHi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat +
      ((txAccSpecs c metas signers)[j]'hj).stride.toNat) :
    ACC_MEM_LO.toNat ≤ x.toNat ∧
    ¬ TxCommitFrame.dirtyData b [1, 0] x ∧
    ¬ SplTokenSpecs.SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x := by
  have hVal := b.hB.valid_input pid
  have hNdOf (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length c metas signers ▸
        Nat.lt_of_lt_of_le i.isLt b.hLen)).isDup = false :=
    b.hNonDup i (nd i)
  have hJ := CpiSlotEffect.slot_bounds hVal hj hNdJ
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSlotDisj (idx : Fin 7) (hNe : j ≠ idx.val) :
      ∀ (off len : Nat), off + len ≤ ((txAccSpecs c metas signers)[idx.val]'(by
          rw [txAccSpecs_length]
          exact Nat.lt_of_lt_of_le idx.isLt b.hLen)).stride.toNat →
        ¬ ((b.slotPtr idx.val).toNat + off ≤ x.toNat ∧ x.toNat < (b.slotPtr idx.val).toNat + off + len) := by
    intro off len hLen ⟨hL, hU⟩
    have hIdxLt : idx.val < (txAccSpecs c metas signers).length := by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le idx.isLt b.hLen
    have hSep := hVal.slots_disjoint hj hIdxLt hNe
    unfold spansDisjoint at hSep
    have hPtr : b.slotPtr idx.val = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx.val := rfl
    rw [hPtr] at hL hU
    omega
  refine ⟨by
      have hJAcc := hVal.accPtr_toNat (Nat.le_of_lt hj)
      have hAbv := hVal.aboveAccLo
      omega, ?_, ?_⟩
  · rintro ⟨i, hi, hIn⟩
    have hNeI : j ≠ i.val := by
      simp at hi
      rcases hi with h | h
      · rw [h]
        exact hNe1
      · rw [h]
        exact hNe0
    have hILt : i.val < (txAccSpecs c metas signers).length :=
      txAccSpecs_length c metas signers ▸ Nat.lt_of_lt_of_le i.isLt b.hLen
    have hIShape := hVal.slotsValid i.val hILt
    simp only [ValidAccSlot, hNdOf i] at hIShape
    have hIStr : 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        ((txAccSpecs c metas signers)[i.val]'hILt).stride.toNat := by
      have hBnd := accStride_bounds _ hIShape.2.2.2.2.2.2.2.2
      have hISF := Token2022Transfer.SlotPtrFacts.of b (nd i)
      have hLenEq : ((txAccSpecs c metas signers)[i.val]'hILt).dataLen.toNat = (b.acct i).data.size := by
        have h1 : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
            ((txAccSpecs c metas signers)[i.val]'hILt).dataLen := hIShape.2.2.2.2.2.2.2.1
        rw [← h1]
        exact hISF.lenNat
      have hStrEq : ((txAccSpecs c metas signers)[i.val]'hILt).stride =
          (((txAccSpecs c metas signers)[i.val]'hILt).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        simp [SerializedAccSpec.stride, hNdOf i]
      have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rw [hStrEq, h10k]
      omega
    have hISF := Token2022Transfer.SlotPtrFacts.of b (nd i)
    have hDNat : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := hISF.dataEq
    unfold inSpanNat at hIn
    exact hSlotDisj i hNeI 88 ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)
      (by omega) ⟨by omega, by omega⟩
  · intro hFp
    have hSrcLt : src.val < (txAccSpecs c metas signers).length :=
      txAccSpecs_length c metas signers ▸ Nat.lt_of_lt_of_le src.isLt b.hLen
    have hDstLt : dst.val < (txAccSpecs c metas signers).length :=
      txAccSpecs_length c metas signers ▸ Nat.lt_of_lt_of_le dst.isLt b.hLen
    have hSrcB := CpiSlotEffect.slot_bounds hVal hSrcLt (hNdOf src)
    have hDstB := CpiSlotEffect.slot_bounds hVal hDstLt (hNdOf dst)
    have hSrcSF := Token2022Transfer.SlotPtrFacts.of b (nd src)
    have hDstSF := Token2022Transfer.SlotPtrFacts.of b (nd dst)
    have hSrcStr : 88 + 165 ≤ ((txAccSpecs c metas signers)[src.val]'hSrcLt).stride.toNat := by
      have h2 : 88 + (b.sPre.readU64 (b.slotPtr src.val + ABI.accDataLenOffset)).toNat ≤
          ((txAccSpecs c metas signers)[src.val]'hSrcLt).stride.toNat := hSrcB.2
      rw [hSrcSF.lenNat, hSrcSz] at h2
      exact h2
    have hDstStr : 88 + 165 ≤ ((txAccSpecs c metas signers)[dst.val]'hDstLt).stride.toNat := by
      have h2 : 88 + (b.sPre.readU64 (b.slotPtr dst.val + ABI.accDataLenOffset)).toNat ≤
          ((txAccSpecs c metas signers)[dst.val]'hDstLt).stride.toNat := hDstB.2
      rw [hDstSF.lenNat, hDstSz] at h2
      exact h2
    unfold SplTokenSpecs.SplTransferFootprintGen at hFp
    rcases hFp with h1 | h2 | h3 | h4
    · unfold inSpan at h1
      have hP : (AccountView.dataPtr (b.slotPtr src.val) + 64).toNat = (b.slotPtr src.val).toNat + 152 := by
        have hD : (AccountView.dataPtr (b.slotPtr src.val)).toNat = (b.slotPtr src.val).toNat + 88 := hSrcSF.dataEq
        have hHi := hSrcSF.hi
        rw [u64_add_toNat_noWrap (by omega), hD, h64]
      exact hSlotDisj src hNeSrc 152 65 (by omega) ⟨by omega, by omega⟩
    · unfold inSpan at h2
      have hP : (AccountView.dataPtr (b.slotPtr dst.val) + 64).toNat = (b.slotPtr dst.val).toNat + 152 := by
        have hD : (AccountView.dataPtr (b.slotPtr dst.val)).toNat = (b.slotPtr dst.val).toNat + 88 := hDstSF.dataEq
        have hHi := hDstSF.hi
        rw [u64_add_toNat_noWrap (by omega), hD, h64]
      exact hSlotDisj dst hNeDst 152 8 (by omega) ⟨by omega, by omega⟩
    · unfold inSpan at h3
      have hP := hSrcSF.lamEq
      exact hSlotDisj src hNeSrc 72 8 (by omega) ⟨by omega, by omega⟩
    · unfold inSpan at h4
      have hP := hDstSF.lamEq
      exact hSlotDisj dst hNeDst 72 8 (by omega) ⟨by omega, by omega⟩

private theorem core_vault4_pid_slot_bytes {pid core : Pubkey} {mem proposed : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {o : LiveOp} {resolved : List CpiAccountInfo}
    (hCorePid : core ≠ pid) (hCoreSpl : core ≠ splTokenProgId) (hCore22 : core ≠ splToken2022ProgId)
    (hCoreSys : core ≠ systemProgId) (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (hRun : CoreCpiRun core (nested (realCoreRegistry core) 1 (fun m i => (defaultCpiHandler m i, none))
      [pid] [pubkeyToBytes core] core inv) [pubkeyToBytes core] mem proposed inv cs cs' o)
    (hOp : o = .depositInsurance ∨ o = .withdrawInsurance ∨ o = .depositBuffer ∨ o = .withdrawBuffer)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {j : Nat} (hj : j < resolved.length)
    (hNdJ : ((cpiCalleeAccSpecsOf mem inv resolved)[j]'(
      cpiCalleeAccSpecsOf_length mem inv resolved ▸ hj)).isDup = false)
    (hOwnPid : memReadPubkey mem (resolved[j]'hj).ownerPtr = pid)
    {x : Ptr}
    (hxLo : (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf mem inv resolved) j).toNat ≤ x.toNat)
    (hxHi : x.toNat < (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf mem inv resolved) j).toNat + 88 +
      (resolved[j]'hj).dataLen.toNat) :
    cs'.mem x = cs.mem x := by
  have hMarshal := hRun.marshal
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  obtain ⟨hBounds, hRestore⟩ := LinkedCpiAuto.marshalCpiCalleeStateWith_view hMarshal
  have hRestore' : withFrame cs (serializeTxWithCpi (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) core cs.cpiHandler) = cs :=
    (congrArg (withFrame cs) hRestore.symm).trans (CpiReadback.restore cs)
  have hBaseMem : (withFrame cs (serializeTxWithCpi (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) core cs.cpiHandler)).mem = cs.mem :=
    congrArg SvmState.mem hRestore'
  obtain ⟨hPtrEq, hjTx, hNdTx⟩ := callee_view_slot hRes hj hNdJ
  have hv := marshalCpiCalleeState_valid_input hMarshal
  have hj' : j < (cpiCalleeAccSpecs mem inv).length := cpiCalleeAccSpecs_length hRes ▸ hj
  have hNdJ' : ((cpiCalleeAccSpecs mem inv)[j]'hj').isDup = false := by
    simpa only [hSpecOf] using hNdJ
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[j]'hj' = cpiCalleeAccSpec mem inv (resolved[j]'hj) := by
    simp only [hSpecOf] at hNdJ' ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hj hNdJ'
  have hSlot := hv.slotsValid j hj'
  rw [hSpecEq] at hSlot
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hOwnCs : accOwner cs (accPtr ACC_MEM_LO (txAccSpecs (calleeViewChain mem inv)
      (calleeViewMetas mem inv) (calleeViewSigners mem inv)) j) = pid := by
    rw [← hPtrEq, ← hSpecOf]
    exact hSlot.2.2.2.2.2.1.trans hOwnPid
  have hLenCs : cs.readU64 (accPtr ACC_MEM_LO (txAccSpecs (calleeViewChain mem inv)
      (calleeViewMetas mem inv) (calleeViewSigners mem inv)) j + ABI.accDataLenOffset) =
      (resolved[j]'hj).dataLen := by
    rw [← hPtrEq, ← hSpecOf]
    exact hSlot.2.2.2.2.2.2.2.1
  have hXHiTx : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs (calleeViewChain mem inv)
      (calleeViewMetas mem inv) (calleeViewSigners mem inv)) j).toNat +
      ((txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv))[j]'hjTx).stride.toNat := by
    have hValTx := hBounds.valid_input core
    have hBndJ := CpiSlotEffect.slot_bounds hValTx hjTx hNdTx
    have hMemEq : (serializeTx (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv) (calleeViewIx mem inv) core).mem = cs.mem := by
      rw [← hBaseMem]
      rfl
    have hRdEq : (serializeTx (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv) (calleeViewIx mem inv) core).readU64
        (accPtr ACC_MEM_LO (txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
          (calleeViewSigners mem inv)) j + ABI.accDataLenOffset) = (resolved[j]'hj).dataLen := by
      rw [← hLenCs]
      exact readU64_eq_of_mem_eq (fun _ _ => congrFun hMemEq _)
    have hStr := hBndJ.2
    rw [hRdEq] at hStr
    rw [hPtrEq] at hxHi
    omega
  have hNeSlot (b : Slots (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) core)
      (nd : ∀ i, b.nonDup i = true) (k : Fin 7) (hKNe : (b.acct k).owner ≠ pid) : j ≠ k.val := by
    intro hEq
    have hOwnK : accOwner b.sPre (b.slotPtr k.val) = (b.acct k).owner :=
      (b.slot_hdr_info_of_unchanged (nd k) (fun _ _ => rfl)).2.1
    have hMemEq : b.sPre.mem = cs.mem := by
      rw [← hBaseMem]
      exact (b.sPreCpi_mem cs.cpiHandler).symm
    have hOwnEq : accOwner b.sPre (b.slotPtr k.val) = pid := by
      have hPtrK : b.slotPtr k.val = accPtr ACC_MEM_LO (txAccSpecs (calleeViewChain mem inv)
          (calleeViewMetas mem inv) (calleeViewSigners mem inv)) j := by
        rw [hEq]
        rfl
      rw [hPtrK, ← hOwnCs]
      exact congrArg (fun m => memReadPubkey m _) hMemEq
    exact hKNe (hOwnK.symm.trans hOwnEq)
  refine core_vault4_frame hCoreSpl hCore22 hCoreSys hPidSpl hPidSys hRun hOp ?_
  intro b nd _ hD0Own hM1Own src dst hSrcSz hDstSz hSrcOwn hDstOwn
  exact slot_byte_outside_other_and_spl b nd hSrcSz hDstSz hjTx hNdTx
    (hNeSlot b nd 0 (fun h => hCorePid (hD0Own.symm.trans h)))
    (hNeSlot b nd 1 (fun h => hCorePid (hM1Own.symm.trans h)))
    (hNeSlot b nd src (fun h => hPidSpl (h.symm.trans hSrcOwn)))
    (hNeSlot b nd dst (fun h => hPidSpl (h.symm.trans hDstOwn))) (hPtrEq ▸ hxLo) hXHiTx

private theorem commitOne_preserves_acc_mem {origMem curMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs cs' : SvmState} {slotPtr : Ptr} {info : CpiAccountInfo} {x : Ptr}
    (hCl : CpiSlotLayout origMem info)
    (hXAcc : ACC_MEM_LO.toNat ≤ x.toNat)
    (hCur : curMem x = origMem x)
    (hCase : ¬ inSpanNat (info.keyPtr - 8) (88 + info.dataLen.toNat) x ∨
      ((∀ y, slotPtr.toNat ≤ y.toNat → y.toNat < slotPtr.toNat + 88 + info.dataLen.toNat → cs'.mem y = cs.mem y) ∧
        memReadPubkey cs.mem (slotPtr + ABI.accOwnerOffset) = memReadPubkey origMem info.ownerPtr ∧
        memReadU64 cs.mem (slotPtr + ABI.accLamportsOffset) = memReadU64 origMem info.lamportsPtr ∧
        memReadU64 cs.mem (slotPtr + ABI.accDataLenOffset) = info.dataLen ∧
        memReadU64 origMem (info.lamportsPtr + 8) = info.dataLen ∧
        (∀ k < info.dataLen.toNat, cs.mem (AccountView.dataPtr slotPtr + UInt64.ofNat k) =
          origMem (info.dataPtr + UInt64.ofNat k)) ∧
        slotPtr.toNat + 88 + info.dataLen.toNat < 2 ^ 64)) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = origMem x := by
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have li := hCl
  unfold CpiSlotLayout at li
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have hLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
  have hLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have hDatOff : ABI.accDataOffset.toNat = 88 := rfl
  have hInfOut : ¬ inSpanNat (info.infoPtr + 16) 8 x := by
    intro hIn
    unfold inSpanNat at hIn
    have hA : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := u64_add_toNat_noWrap (by omega)
    omega
  have hOwnN : info.ownerPtr.toNat = (info.keyPtr - 8).toNat + 40 := by
    rw [li.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h40]
  have hLamN : info.lamportsPtr.toNat = (info.keyPtr - 8).toNat + 72 := by
    rw [li.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h72]
  have hLenN : (info.lamportsPtr + 8).toNat = (info.keyPtr - 8).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hDatN : info.dataPtr.toNat = (info.keyPtr - 8).toNat + 88 := by
    rw [li.2.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false => simpa using hCur
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hCase with hOutSlot | ⟨hCsEq, hOwnCs, hLamCs, hLenCs, hLenOrig, hDatCs, hSlotNW⟩
    · have hOutOwn : ¬ inSpanNat info.ownerPtr 32 x := fun h => hOutSlot (by
        unfold inSpanNat at h ⊢
        omega)
      have hOutLen : ¬ inSpanNat (info.lamportsPtr + 8) 8 x := fun h => hOutSlot (by
        unfold inSpanNat at h ⊢
        omega)
      have hOutDat : ¬ inSpanNat info.dataPtr info.dataLen.toNat x := fun h => hOutSlot (by
        unfold inSpanNat at h ⊢
        omega)
      have hOutLam : ¬ inSpanNat info.lamportsPtr 8 x := fun h => hOutSlot (by
        unfold inSpanNat at h ⊢
        omega)
      split
      · rename_i hNW
        rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true hNW) hOutLam,
          memPatchRange_outside _ _ _ _ _ _ hOutDat, memPatchRange_outside _ _ _ _ _ _ hOutLen,
          memPatchRange_outside _ _ _ _ _ _ hInfOut, memPatchRange_outside _ _ _ _ _ _ hOutOwn]
        exact hCur
      · rw [memPatchRange_outside _ _ _ _ _ _ hOutDat, memPatchRange_outside _ _ _ _ _ _ hOutLen,
          memPatchRange_outside _ _ _ _ _ _ hInfOut, memPatchRange_outside _ _ _ _ _ _ hOutOwn]
        exact hCur
    · have hLamNW : info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 := by omega
      simp only [decide_eq_true hLamNW, ↓reduceIte]
      have hCsLamEq : cs'.readU64 (slotPtr + ABI.accLamportsOffset) = memReadU64 origMem info.lamportsPtr := by
        rw [← memReadU64_eq_readU64]
        refine (CpiReadback.word_of_bytes (off := ABI.accLamportsOffset) fun k hk => ?_).trans hLamCs
        have hAdd : (slotPtr + UInt64.ofNat (ABI.accLamportsOffset.toNat + k)).toNat =
            slotPtr.toNat + 72 + k := by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        exact hCsEq _ (by omega) (by omega)
      by_cases hInLam : inSpanNat info.lamportsPtr 8 x
      · have hInLam' : info.lamportsPtr.toNat ≤ x.toNat ∧ x.toNat < info.lamportsPtr.toNat + 8 := hInLam
        have hOff : x.toNat - info.lamportsPtr.toNat < 8 := by omega
        have hXEq : info.lamportsPtr + UInt64.ofNat (x.toNat - info.lamportsPtr.toNat) = x := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        have hWByte := memWriteU64_inside' (m := memPatchRange (memPatchRange (memPatchRange
          (memPatchRange curMem cs'.mem info.ownerPtr (slotPtr + ABI.accOwnerOffset) 32) cs'.mem
          (info.infoPtr + 16) (slotPtr + ABI.accDataLenOffset) 8) cs'.mem
          (info.lamportsPtr + 8) (slotPtr + ABI.accDataLenOffset) 8) cs'.mem
          info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat)
          info.lamportsPtr (cs'.readU64 (slotPtr + ABI.accLamportsOffset)) (by omega) hOff
        rw [hXEq] at hWByte
        rw [hWByte, hCsLamEq]
        have hRd := HandlerCpiWriteback.u64ToLeBytes_readU64_get { SvmState.empty with mem := origMem }
          info.lamportsPtr (x.toNat - info.lamportsPtr.toNat) hOff
        rw [hXEq] at hRd
        have h1 :
            (memReadU64 origMem info.lamportsPtr >>>
              UInt64.ofNat (8 * (x.toNat - info.lamportsPtr.toNat))).toUInt8 =
            (u64ToLeBytes (memReadU64 origMem info.lamportsPtr))[
              x.toNat - info.lamportsPtr.toNat]?.getD 0 := by
          unfold u64ToLeBytes
          have hIdx : x.toNat - info.lamportsPtr.toNat = 0 ∨ x.toNat - info.lamportsPtr.toNat = 1 ∨
              x.toNat - info.lamportsPtr.toNat = 2 ∨ x.toNat - info.lamportsPtr.toNat = 3 ∨
              x.toNat - info.lamportsPtr.toNat = 4 ∨ x.toNat - info.lamportsPtr.toNat = 5 ∨
              x.toNat - info.lamportsPtr.toNat = 6 ∨ x.toNat - info.lamportsPtr.toNat = 7 := by omega
          rcases hIdx with h | h | h | h | h | h | h | h
          · rw [h]
            rfl
          · rw [h]
            rfl
          · rw [h]
            rfl
          · rw [h]
            rfl
          · rw [h]
            rfl
          · rw [h]
            rfl
          · rw [h]
            rfl
          · rw [h]
            rfl
        rw [h1]
        have hRdEq : { SvmState.empty with mem := origMem }.readU64 info.lamportsPtr =
            memReadU64 origMem info.lamportsPtr :=
          (memReadU64_eq_readU64 { SvmState.empty with mem := origMem } info.lamportsPtr).symm
        rw [hRdEq] at hRd
        rw [hRd]
        rfl
      · rw [memWriteU64_outside _ info.lamportsPtr x _ hLamNW hInLam]
        by_cases hInDat : inSpanNat info.dataPtr info.dataLen.toNat x
        · have hInDat' : info.dataPtr.toNat ≤ x.toNat ∧ x.toNat < info.dataPtr.toNat + info.dataLen.toNat := hInDat
          unfold memPatchRange
          simp only [hInDat', and_self, ↓reduceIte]
          have hOff : x.toNat - info.dataPtr.toNat < info.dataLen.toNat := by omega
          have hDpNW : (AccountView.dataPtr slotPtr).toNat = slotPtr.toNat + 88 :=
            u64_add_toNat_noWrap (by omega)
          have hY : (AccountView.dataPtr slotPtr + UInt64.ofNat (x.toNat - info.dataPtr.toNat)).toNat =
              slotPtr.toNat + 88 + (x.toNat - info.dataPtr.toNat) := by
            rw [u64_add_ofNat_toNat_noWrap (by omega)]
            omega
          have hXEq : info.dataPtr + UInt64.ofNat (x.toNat - info.dataPtr.toNat) = x := by
            apply UInt64.toNat_inj.mp
            rw [u64_add_ofNat_toNat_noWrap (by omega)]
            omega
          exact (hCsEq _ (by omega) (by omega)).trans ((hDatCs _ hOff).trans (congrArg origMem hXEq))
        · rw [memPatchRange_outside _ _ _ _ _ _ hInDat]
          by_cases hInLen : inSpanNat (info.lamportsPtr + 8) 8 x
          · have hInLen' : (info.lamportsPtr + 8).toNat ≤ x.toNat ∧
                x.toNat < (info.lamportsPtr + 8).toNat + 8 := hInLen
            unfold memPatchRange
            simp only [hInLen', and_self, ↓reduceIte]
            have hOff : x.toNat - (info.lamportsPtr + 8).toNat < 8 := by omega
            have h80NW : (slotPtr + ABI.accDataLenOffset).toNat = slotPtr.toNat + 80 :=
              u64_add_toNat_noWrap (by omega)
            have hY : (slotPtr + ABI.accDataLenOffset + UInt64.ofNat (x.toNat - (info.lamportsPtr + 8).toNat)).toNat =
                slotPtr.toNat + 80 + (x.toNat - (info.lamportsPtr + 8).toNat) := by
              rw [u64_add_ofNat_toNat_noWrap (by omega)]
              omega
            have hXEq : info.lamportsPtr + 8 + UInt64.ofNat (x.toNat - (info.lamportsPtr + 8).toNat) = x := by
              apply UInt64.toNat_inj.mp
              rw [u64_add_ofNat_toNat_noWrap (by omega)]
              omega
            exact (hCsEq _ (by omega) (by omega)).trans
              ((memReadU64_eq_byte (hLenCs.trans hLenOrig.symm) hOff).trans (congrArg origMem hXEq))
          · rw [memPatchRange_outside _ _ _ _ _ _ hInLen, memPatchRange_outside _ _ _ _ _ _ hInfOut]
            by_cases hInOwn : inSpanNat info.ownerPtr 32 x
            · have hInOwn' : info.ownerPtr.toNat ≤ x.toNat ∧ x.toNat < info.ownerPtr.toNat + 32 := hInOwn
              unfold memPatchRange
              simp only [hInOwn', and_self, ↓reduceIte]
              have hOff : x.toNat - info.ownerPtr.toNat < 32 := by omega
              have h40NW : (slotPtr + ABI.accOwnerOffset).toNat = slotPtr.toNat + 40 :=
                u64_add_toNat_noWrap (by omega)
              have hY : (slotPtr + ABI.accOwnerOffset + UInt64.ofNat (x.toNat - info.ownerPtr.toNat)).toNat =
                  slotPtr.toNat + 40 + (x.toNat - info.ownerPtr.toNat) := by
                rw [u64_add_ofNat_toNat_noWrap (by omega)]
                omega
              have hXEq : info.ownerPtr + UInt64.ofNat (x.toNat - info.ownerPtr.toNat) = x := by
                apply UInt64.toNat_inj.mp
                rw [u64_add_ofNat_toNat_noWrap (by omega)]
                omega
              exact (hCsEq _ (by omega) (by omega)).trans
                ((memReadPubkey_eq_byte hOwnCs hOff).trans (congrArg origMem hXEq))
            · rw [memPatchRange_outside _ _ _ _ _ _ hInOwn]
              exact hCur

/-- On any 9-byte Core liquidity CPI (`Ops 8/9/24/25`) that succeeds under `realCoreCpi pid core`,
    every account-memory byte `x ≥ ACC_MEM_LO` outside all non-`pid`-owned accounts in `inv.infos`
    is 100% unchanged in the proposed memory! -/
theorem real_core_preserves_pid_acc_mem {pid core : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hCorePid : core ≠ pid) (hCoreSpl : core ≠ splTokenProgId) (hCore22 : core ≠ splToken2022ProgId)
    (hCoreSys : core ≠ systemProgId) (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (hIsCore : memReadPubkey mem inv.progKeyPtr = core)
    (hOp : mem inv.dataPtr = IxOp.depositInsurance ∨ mem inv.dataPtr = IxOp.withdrawInsurance ∨
      mem inv.dataPtr = IxOp.depositBuffer ∨ mem inv.dataPtr = IxOp.withdrawBuffer)
    (hCl : CpiInfosClean mem inv.infos) (hPriv : cpiPrivilegesValid mem inv = true)
    (hOk : (realCoreCpi pid core mem inv).1 = 0)
    (hSelfLen : ∀ info ∈ inv.infos, memReadU64 mem (info.lamportsPtr + 8) = info.dataLen)
    {x : Ptr} (hXAcc : ACC_MEM_LO.toNat ≤ x.toNat)
    (hOutNonPid : ∀ info ∈ inv.infos, memReadPubkey mem info.ownerPtr ≠ pid →
      ¬ inSpanNat (info.keyPtr - 8) (88 + info.dataLen.toNat) x) :
    (realCoreCpi pid core mem inv).2 x = mem x := by
  change (depthCpiFullHandler (realCoreRegistry core) 2 (fun m i => (defaultCpiHandler m i, none))
    [pid] [pubkeyToBytes core] mem inv).1.1 = 0 at hOk
  change (depthCpiFullHandler (realCoreRegistry core) 2 (fun m i => (defaultCpiHandler m i, none))
    [pid] [pubkeyToBytes core] mem inv).1.2 x = mem x
  have hProg : isProgInv core mem inv :=
    (isProgInv_iff_readPubkey core { SvmState.empty with mem := mem } inv).mpr hIsCore
  have hReg : realCoreRegistry core core = some Core.dispatch := by simp [realCoreRegistry]
  let prop := (depthCpiFullHandler (realCoreRegistry core) 2 (fun m i => (defaultCpiHandler m i, none))
    [pid] [pubkeyToBytes core] mem inv).1.2
  have hOkPair : linkedCore (realCoreRegistry core) 1 (fun m i => (defaultCpiHandler m i, none))
      [pid] [pubkeyToBytes core] mem inv = (0, prop) := Prod.ext hOk rfl
  obtain ⟨_, cs, cs', o, hRun⟩ := linked_core_cpi_run hReg hProg hOkPair
  have hOpLive : o = .depositInsurance ∨ o = .withdrawInsurance ∨ o = .depositBuffer ∨ o = .withdrawBuffer := by
    have hCode := hRun.opcode.2
    rcases hOp with h | h | h | h
    · exact .inl (code_inj (hCode.trans h))
    · exact .inr (.inl (code_inj (hCode.trans h)))
    · exact .inr (.inr (.inl (code_inj (hCode.trans h))))
    · exact .inr (.inr (.inr (code_inj (hCode.trans h))))
  change prop x = mem x
  rw [hRun.writeback]
  unfold commitCpiCalleeWritable
  cases hRes : resolveCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    dsimp only
    let allSpecs := cpiCalleeAccSpecsOf mem inv resolved
    have hv := marshalCpiCalleeState_valid_input hRun.marshal
    have hSpecOf : cpiCalleeAccSpecs mem inv = allSpecs := by
      simp [allSpecs, cpiCalleeAccSpecs, hRes]
    suffices hGo : ∀ (idx : Nat) (rs : List CpiAccountInfo) (ss : List SerializedAccSpec)
        (cm : UInt64 → UInt8),
        (∀ u (hu : u < rs.length), ∃ huR : idx + u < resolved.length, rs[u]'hu = resolved[idx + u]'huR) →
        (∀ u (hu : u < ss.length), ∃ huS : idx + u < allSpecs.length, ss[u]'hu = allSpecs[idx + u]'huS) →
        cm x = mem x →
        commitCpiCalleeWritableGo mem inv allSpecs cs' idx rs ss cm x = mem x from
      hGo 0 resolved allSpecs mem (fun u hu => ⟨by simpa using hu, by simp⟩)
        (fun u hu => ⟨by simpa using hu, by simp⟩) rfl
    intro idx rs
    induction rs generalizing idx with
    | nil =>
      intro ss cm _ _ hCm
      cases ss
      · exact hCm
      · exact hCm
    | cons r0 rs' ih =>
      intro ss cm hRs hSs hCm
      cases ss with
      | nil => exact hCm
      | cons s0 ss' =>
        obtain ⟨huR, hR0⟩ := hRs 0 (Nat.zero_lt_succ _)
        obtain ⟨huS, hS0⟩ := hSs 0 (Nat.zero_lt_succ _)
        have hR0' : r0 = resolved[idx]'(by simpa using huR) := by simpa using hR0
        have hS0' : s0 = allSpecs[idx]'(by simpa using huS) := by simpa using hS0
        unfold commitCpiCalleeWritableGo
        dsimp only
        refine ih (idx + 1) ss' _
          (fun u hu => by
            obtain ⟨h1, h2⟩ := hRs (u + 1) (Nat.succ_lt_succ hu)
            exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 u] using h2⟩)
          (fun u hu => by
            obtain ⟨h1, h2⟩ := hSs (u + 1) (Nat.succ_lt_succ hu)
            exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 u] using h2⟩) ?_
        cases hDup : s0.isDup with
        | true => simpa using hCm
        | false =>
          by_cases hWr : cpiMetaAllowsWrite mem inv r0 = true
          · have hR0In : r0 ∈ inv.infos :=
              resolved_writable_mem_infos hPriv hRes (hR0' ▸ List.getElem_mem _) hWr
            have hNdIdx : (allSpecs[idx]'(by simpa using huS)).isDup = false := hS0' ▸ hDup
            refine commitOne_preserves_acc_mem (cs := cs) (hCl.1 r0 hR0In) hXAcc hCm ?_
            by_cases hOwnP : memReadPubkey mem r0.ownerPtr = pid
            · right
              have hjIdx : idx < resolved.length := by simpa using huR
              have hIdxS : idx < (cpiCalleeAccSpecs mem inv).length := by
                rw [hSpecOf]
                simpa using huS
              have hSlot := hv.slotsValid idx hIdxS
              have hSpecEq : (cpiCalleeAccSpecs mem inv)[idx]'hIdxS =
                  cpiCalleeAccSpec mem inv (resolved[idx]'hjIdx) := by
                simp only [hSpecOf]
                exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hjIdx hNdIdx
              rw [hSpecEq] at hSlot
              simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ↓reduceIte] at hSlot
              have hAccB := CpiSlotEffect.slot_bounds hv (j := idx) hIdxS
                (by simpa only [hSpecOf] using hNdIdx)
              have hLenS : cs.readU64 (accPtr ACC_MEM_LO allSpecs idx + ABI.accDataLenOffset) = r0.dataLen := by
                rw [hR0', ← hSpecOf]
                exact hSlot.2.2.2.2.2.2.2.1
              have hNWSlot : (accPtr ACC_MEM_LO allSpecs idx).toNat + 88 + r0.dataLen.toNat < 2 ^ 64 := by
                have hB2 := hAccB.1.2
                rw [hSpecOf, hLenS] at hB2
                omega
              refine ⟨fun y hy1 hy2 => core_vault4_pid_slot_bytes hCorePid hCoreSpl hCore22 hCoreSys hPidSpl hPidSys
                  hRun hOpLive hRes hjIdx hNdIdx (hR0' ▸ hOwnP) hy1 (hR0' ▸ hy2),
                by
                  rw [hR0', ← hSpecOf]
                  exact hSlot.2.2.2.2.2.1,
                by
                  rw [hR0', ← hSpecOf]
                  exact hSlot.2.2.2.2.2.2.1,
                by
                  rw [hR0', ← hSpecOf]
                  exact hSlot.2.2.2.2.2.2.2.1,
                hSelfLen r0 hR0In,
                fun k hk => by
                  have hB := marshalCpiCalleeState_data_byte hRun.marshal hRes hjIdx
                    (by simpa only [hSpecOf] using hNdIdx) (hR0' ▸ hk)
                  rw [hR0', ← hSpecOf]
                  exact hB,
                hNWSlot⟩
            · exact Or.inl (hOutNonPid r0 hR0In hOwnP)
          · unfold commitOneCpiAccount
            have hWrF : cpiMetaAllowsWrite mem inv r0 = false := Bool.eq_false_iff.mpr hWr
            simpa [hWrF] using hCm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."

end Percolator.Insurance.Proofs
