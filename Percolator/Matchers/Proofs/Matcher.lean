import Percolator.Matchers.Proofs.MatcherSvm
import Percolator.Matchers.Proofs.MatcherNV

/-!
# Percolator.Matchers.Proofs.Matcher

Complete universal security proofs for `Percolator.Matcher` (PropAMM, Ops 0..2 + unknown
opcodes), discharging `MatcherPromises` via fast `MatcherSvm` lemmas + `AgaveTxBounds` lifts.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.DoStep
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.Matcher Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 3. `AgaveTxBounds` Chain Lifts (M1, M2, M3, M4) -/

theorem matcherInitPinsAuthorityAndFrame_proved : MatcherInitPinsAuthorityAndFrame := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [matcher_dispatch_eq hB hPos, hOp] at hDisp
  simp only [beq_self_eq_true, ↓reduceIte] at hDisp
  have hParse : ∃ ctx owner ix progId,
      Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
        .ok (ctx, owner, ix, progId) (serializeTx c ms sg ixData pid) := by
    unfold handleInitPropAmm at hDisp
    obtain ⟨⟨ctx, owner, ix, progId⟩, s1, hp, _⟩ := step_bind hDisp
    exact ⟨ctx, owner, ix, progId, by rwa [(Input.parseStrict2_sound _ _ _ _ _ _ _ _ hp).1] at hp⟩
  obtain ⟨ctxV, ownV, ixS, progV, hParse⟩ := hParse
  have hv := hB.valid_input pid
  obtain ⟨_, hLenS, hA0, hA1, hIxEq, hProgEq, hNd0', hNd1'⟩ := hv.parseStrict2_ok hParse
  have hLen2 : 2 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
  cases ms with
  | nil => simp at hLen2
  | cons ctx rest0 =>
    cases rest0 with
    | nil => simp at hLen2
    | cons owner rest =>
      let b := mkBundle2 hB hLen2 hNd0' hNd1' (pid := pid)
      have hNd0 : b.nonDup 0 = true := rfl
      have hNd1 : b.nonDup 1 = true := rfl
      change ctxV = b.slotPtr 0 at hA0
      change ownV = b.slotPtr 1 at hA1
      have hInfo0 := b.slot_info hNd0
      have hInfo1 := b.slot_info hNd1
      dsimp only [Fin.val_zero, Fin.val_one] at hInfo0 hInfo1
      have hSz0 : (c.acctOrEmpty ctx.key).data.size = PropOff.size.toNat := by
        unfold handleInitPropAmm at hDisp
        svm_symexec hDisp
        cases hParse.symm.trans hparse
        rw [hA0] at hreq_5
        have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hreq_5)
        change (UInt64.ofNat (c.acctOrEmpty ctx.key).data.size).toNat = PropOff.size.toNat at hEq
        have hSmall : (c.acctOrEmpty ctx.key).data.size < 2 ^ 64 := by
          have := hB.2.1 ctx (List.mem_cons_self ..)
          omega
        rw [u64_ofNat_small_toNat hSmall] at hEq
        exact hEq
      have hSz0' : (b.acct 0).data.size = PropOff.size.toNat := hSz0
      have hD88 : (dataPtr ctxV).toNat = ctxV.toNat + 88 := by
        rw [hA0]
        change (b.slotPtr 0 + 88).toNat = _
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hFit : (b.slotPtr 0).toNat + (88 : UInt64).toNat < 2 ^ 64 := by
          rw [h88]
          omega
        rw [u64_add_toNat_noWrap hFit, h88]
      have hKeyDisj : spansDisjoint (dataPtr ctxV) PropOff.size (keyPtr ownV) 32 := by
        have hDisj := slotDisjoint (b := b) (i := 0) (j := 1) (by decide) hNd0 hNd1
        unfold SlotDisjoint at hDisj
        dsimp only [Fin.val_zero, Fin.val_one] at hDisj
        have hK1 : (keyPtr ownV).toNat = ownV.toNat + 8 := by
          rw [hA1]
          change (b.slotPtr 1 + 8).toNat = _
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hFit : (b.slotPtr 1).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
            rw [h8]
            omega
          rw [u64_add_toNat_noWrap hFit, h8]
        unfold spansDisjoint
        rw [hD88, hK1, hA0, hA1]
        have hP : PropOff.size.toNat = 272 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hS0 : (b.acct 0).data.size = 272 := hSz0
        omega
      have hKeyFit : (keyPtr ownV).toNat + 32 ≤ 2 ^ 64 := by
        rw [hA1]
        change (b.slotPtr 1 + 8).toNat + 32 ≤ _
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hFit : (b.slotPtr 1).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
          rw [h8]
          omega
        rw [u64_add_toNat_noWrap hFit, h8]
        omega
      have hIxSpan := ixPtr_span_of_bounds hB
      have hIxFit : ixS.ptr.toNat + ixS.len.toNat ≤ 2 ^ 64 := by
        rw [hIxEq]
        dsimp only
        rw [ixLen_toNat_of_bounds hB]
        omega
      have hIxDisj : (dataPtr ctxV).toNat + 272 ≤ ixS.ptr.toNat := by
        rw [hA0, hIxEq]
        dsimp only
        have hEnd := slot0_end_le_ixPtr b (by decide) hNd0
        have hS0 : (b.acct ⟨0, by decide⟩).data.size = 272 := hSz0
        rw [hS0] at hEnd
        exact hEnd
      have hCtxFit : ctxV.toNat + 360 < 2 ^ 64 := by
        rw [hA0]
        have hS0 : (b.acct 0).data.size = 272 := hSz0
        omega
      have hKeyA : ACC_MEM_LO.toNat ≤ (keyPtr ownV).toNat := by
        rw [hA1]
        change ACC_MEM_LO.toNat ≤ (b.slotPtr 1 + 8).toNat
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [u64_add_toNat_noWrap (by
          rw [h8]
          omega), h8]
        omega
      obtain ⟨hSig0, hSig1, hWr0, hOwnP, _, hMag0, hIx36, hN1, hN8, hNLen, hHalf, hFill,
        hPMag, hPSt, hPOwn, hPHalf, hPImp, hPFill, hPPau, hPAlc, hPMkts, hOut⟩ :=
        initPropAmm_svm hParse hDisp hCtxFit (by
          rw [hA0]
          exact hInfo0.1) hKeyA hKeyDisj hKeyFit hIxFit hIxDisj
          (Nat.le_refl _)
      simp only [hA0, hA1, hIxEq, hProgEq] at hSig0 hSig1 hWr0 hOwnP hMag0 hIx36 hN1 hN8 hNLen hHalf hFill
      simp only [hA0, hA1, hIxEq] at hPMag hPSt hPOwn hPHalf hPImp hPFill hPPau hPAlc hPMkts hOut
      rw [ixLen_toNat_of_bounds hB] at hIx36 hNLen
      have hB2 := ixByte_u64 hB (pid := pid) (off := 2) (by
        show 2 < _
        omega)
      change _ = byteArrayRead ixData 2 at hB2
      rw [hB2] at hN1 hN8 hNLen hPAlc hPMkts
      have hB1 := ixByte_u64 hB (pid := pid) (off := 1) (by
        show 1 < _
        omega)
      change _ = byteArrayRead ixData 1 at hB1
      rw [hB1] at hPPau
      have hU4 := ixU64_u64 hB (pid := pid) (off := 4) (by
        show 4 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 4 at hU4
      rw [hU4] at hHalf hPHalf
      have hU12 := ixU64_u64 hB (pid := pid) (off := 12) (by
        show 12 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 12 at hU12
      rw [hU12] at hPImp
      have hU20 := ixU64_u64 hB (pid := pid) (off := 20) (by
        show 20 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 20 at hU20
      rw [hU20] at hFill hPFill
      have hSz00 : (b.acct ⟨0, by decide⟩).data.size = PropOff.size.toNat := hSz0
      have hFrame : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) := by
        rw [hSz0']
        exact hOut
      have rb := slot0_readback_of_frame b (by decide) hLive hNd0
        (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0) (by
          rw [hSz00]
          decide) hFrame
      let ctx' := (commitTx c (ctx :: owner :: rest) sg post).acctOrEmpty (b.key ⟨0, by decide⟩)
      have hLook : (runMatcher c pid (ctx :: owner :: rest) sg ixData).accts ctx.key = some ctx' := by
        rw [runMatcher, hChain]
        exact rb.lookup
      refine ⟨ctx, owner, rest, ctx', rfl,
        b.key_ne (by decide : (0 : Fin 2) ≠ 1) hNd0 hNd1,
        hInfo0.2.2.2.2.2.2.2.1.mp hSig0, hInfo1.2.2.2.2.2.2.2.1.mp hSig1,
        hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0,
        hInfo0.2.2.2.2.1.symm.trans (hOwnP.trans b.lift_progId),
        hSz0,
        (sPre_readU32_u64 b hNd0 (off := 0) (by
          rw [hSz0']
          decide)).symm.trans hMag0,
        hIx36, hN1, hN8, hNLen, hHalf, hFill, hLook, rb.owner_eq,
        (slotReadback_readU32 rb (off := 0) (by
          rw [hSz00]
          decide)).trans hPMag,
        (slotReadback_readU32 rb (off := 4) (by
          rw [hSz00]
          decide)).trans hPSt,
        (slotReadback_readPubkey_u64 rb (off := PropOff.owner) (by
          rw [hSz00]
          decide)).trans
          (hPOwn.trans hInfo1.2.2.2.1),
        (slotReadback_readU64_u64 rb (off := PropOff.halfSpreadBps) (by
          rw [hSz00]
          decide)).trans hPHalf,
        (slotReadback_readU64_u64 rb (off := PropOff.impactBps) (by
          rw [hSz00]
          decide)).trans hPImp,
        (slotReadback_readU64_u64 rb (off := PropOff.maxFillQty) (by
          rw [hSz00]
          decide)).trans hPFill,
        (slotReadback_readU8_u64 rb (off := PropOff.paused) (by
          rw [hSz00]
          decide)).trans hPPau,
        (slotReadback_readU8_u64 rb (off := PropOff.allowedCount) (by
          rw [hSz00]
          decide)).trans hPAlc,
        ?_, fun k hNe => by
          rw [runMatcher, hChain]
          exact commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrame hNe⟩
      intro i hi
      have h208 : PropOff.allowedMarkets.toNat = 208 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hCntEq : (byteArrayRead ixData 2).toUInt64.toNat = (byteArrayRead ixData 2).toNat := rfl
      have hi8 : i < 8 := Nat.lt_of_lt_of_le hi (by omega)
      have hIx8 : 28 + i * 8 + 8 ≤ ixData.size := by
        have h1 := Nat.mul_le_mul_right 8 (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at h1
        omega
      have hOff : PropOff.allowedMarkets.toNat + i * 8 + 8 ≤ (b.acct ⟨0, by decide⟩).data.size := by
        rw [hSz00]
        have : PropOff.size.toNat = 272 := rfl
        omega
      rw [readPropAllowed, slotReadback_readU64 rb hOff]
      have hU : UInt64.ofNat i < (byteArrayRead ixData 2).toUInt64 :=
        UInt64.lt_iff_toNat_lt.mpr (by
          rw [u64_ofNat_small_toNat (by omega), hCntEq]
          exact hi)
      have hD88' : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
        simpa [TxSlotBundle.dataPtr, ← hA0] using hD88
      have hDstA : (b.dataPtr 0 + PropOff.allowedMarkets).toNat = (b.dataPtr 0).toNat + 208 := by
        rw [u64_add_toNat_noWrap (by
          rw [h208]
          omega), h208]
      have hSrcA : (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: owner :: rest) sg) + 8 + 28).toNat =
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: owner :: rest) sg) + 8).toNat + 28 := by
        have h28 : (28 : UInt64).toNat = 28 := rfl
        rw [u64_add_toNat_noWrap (by
          rw [h28]
          omega), h28]
      have hMul : (UInt64.ofNat i * 8).toNat = i * 8 := by
        rw [MathAuto.toNat_mul_eq (by
          rw [u64_ofNat_small_toNat (by omega), h8]
          omega),
            u64_ofNat_small_toNat (by omega)]
        rfl
      have hPtrD : b.dataPtr 0 + UInt64.ofNat (PropOff.allowedMarkets.toNat + i * 8) =
          b.dataPtr 0 + PropOff.allowedMarkets + UInt64.ofNat i * 8 := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by omega),
            u64_add_toNat_noWrap (by
              rw [hDstA, hMul]
              omega), hDstA, hMul, h208]
        omega
      have hPtrS : afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: owner :: rest) sg) + 8 + UInt64.ofNat (28 + i * 8) =
          afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: owner :: rest) sg) + 8 + 28 + UInt64.ofNat i * 8 := by
        apply UInt64.toNat_inj.mp
        have hL : (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: owner :: rest) sg) + 8 +
            UInt64.ofNat (28 + i * 8)).toNat =
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: owner :: rest) sg) + 8).toNat + (28 + i * 8) :=
          u64_add_ofNat_toNat_noWrap (by omega)
        have hR : (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: owner :: rest) sg) + 8 + 28 +
            UInt64.ofNat i * 8).toNat =
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: owner :: rest) sg) + 8).toNat + 28 + i * 8 := by
          rw [u64_add_toNat_noWrap (by
            rw [hSrcA, hMul]
            omega), hSrcA, hMul]
        rw [hL, hR]
        omega
      have ⟨hEq, hPosI⟩ := hPMkts (UInt64.ofNat i) hU
      change post.readU64 (b.dataPtr 0 + PropOff.allowedMarkets + UInt64.ofNat i * 8) =
        (serializeTx c (ctx :: owner :: rest) sg ixData pid).readU64
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: owner :: rest) sg) + 8 + 28 + UInt64.ofNat i * 8) at hEq
      change 0 < post.readU64 (b.dataPtr 0 + PropOff.allowedMarkets + UInt64.ofNat i * 8) at hPosI
      rw [hPtrD, hEq, ← hPtrS, ixU64_of_bounds hB (pid := pid) (off := 28 + i * 8) hIx8]
      exact ⟨rfl, by
        rw [← ixU64_of_bounds hB (pid := pid) (off := 28 + i * 8) hIx8, hPtrS, ← hEq]
        exact hPosI⟩

theorem matcherUpdateAuthAndImmutableAllowlist_proved : MatcherUpdateAuthAndImmutableAllowlist := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [matcher_dispatch_eq hB hPos, hOp] at hDisp
  simp only [beq_self_eq_true, ↓reduceIte] at hDisp
  have hParse : ∃ ctx owner ix progId,
      Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
        .ok (ctx, owner, ix, progId) (serializeTx c ms sg ixData pid) := by
    unfold handleUpdatePropAmm at hDisp
    obtain ⟨⟨ctx, owner, ix, progId⟩, s1, hp, _⟩ := step_bind hDisp
    exact ⟨ctx, owner, ix, progId, by rwa [(Input.parseStrict2_sound _ _ _ _ _ _ _ _ hp).1] at hp⟩
  obtain ⟨ctxV, ownV, ixS, progV, hParse⟩ := hParse
  have hv := hB.valid_input pid
  obtain ⟨_, hLenS, hA0, hA1, hIxEq, hProgEq, hNd0', hNd1'⟩ := hv.parseStrict2_ok hParse
  have hLen2 : 2 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
  cases ms with
  | nil => simp at hLen2
  | cons ctx rest0 =>
    cases rest0 with
    | nil => simp at hLen2
    | cons owner rest =>
      let b := mkBundle2 hB hLen2 hNd0' hNd1' (pid := pid)
      have hNd0 : b.nonDup 0 = true := rfl
      have hNd1 : b.nonDup 1 = true := rfl
      change ctxV = b.slotPtr 0 at hA0
      change ownV = b.slotPtr 1 at hA1
      have hInfo0 := b.slot_info hNd0
      have hInfo1 := b.slot_info hNd1
      dsimp only [Fin.val_zero, Fin.val_one] at hInfo0 hInfo1
      have hCtxFit : ctxV.toNat + 360 < 2 ^ 64 := by
        rw [hA0]
        have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega
      obtain ⟨hSig1, hWr0, hOwnP, hLen0, hMag0, hOwnM, hIx28, hHalf, hFill,
        hPMag, hPOwn, hPPau, hPHalf, hPImp, hPFill, hPAlc, hPMkts, hOut⟩ :=
        updatePropAmm_svm hParse hDisp hCtxFit
      simp only [hA0, hA1, hIxEq, hProgEq] at hSig1 hWr0 hOwnP hLen0 hMag0 hOwnM hIx28 hHalf hFill
      simp only [hA0, hIxEq] at hPMag hPOwn hPPau hPHalf hPImp hPFill hPAlc hPMkts hOut
      rw [ixLen_toNat_of_bounds hB] at hIx28
      have hSz0 : (c.acctOrEmpty ctx.key).data.size = PropOff.size.toNat := by
        have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hLen0)
        rw [u64_ofNat_small_toNat (by
          have := hB.2.1 ctx (List.mem_cons_self ..)
          omega)] at hEq
        exact hEq
      have hSz0' : (b.acct 0).data.size = PropOff.size.toNat := hSz0
      have hB1 := ixByte_u64 hB (pid := pid) (off := 1) (by
        show 1 < _
        omega)
      change _ = byteArrayRead ixData 1 at hB1
      rw [hB1] at hPPau
      have hU4 := ixU64_u64 hB (pid := pid) (off := 4) (by
        show 4 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 4 at hU4
      rw [hU4] at hHalf hPHalf
      have hU12 := ixU64_u64 hB (pid := pid) (off := 12) (by
        show 12 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 12 at hU12
      rw [hU12] at hPImp
      have hU20 := ixU64_u64 hB (pid := pid) (off := 20) (by
        show 20 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 20 at hU20
      rw [hU20] at hFill hPFill
      have hSz00 : (b.acct ⟨0, by decide⟩).data.size = PropOff.size.toNat := hSz0
      have hFrame : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) :=
        fun x hx => hOut x (fun hIn => hx (Or.inr (by rwa [hSz0'])))
      have rb := slot0_readback_of_frame b (by decide) hLive hNd0
        (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0) (by
          rw [hSz00]
          decide) hFrame
      let ctx' := (commitTx c (ctx :: owner :: rest) sg post).acctOrEmpty (b.key ⟨0, by decide⟩)
      have hLook : (runMatcher c pid (ctx :: owner :: rest) sg ixData).accts ctx.key = some ctx' := by
        rw [runMatcher, hChain]
        exact rb.lookup
      refine ⟨ctx, owner, rest, ctx', rfl,
        b.key_ne (by decide : (0 : Fin 2) ≠ 1) hNd0 hNd1,
        hInfo1.2.2.2.2.2.2.2.1.mp hSig1,
        hInfo1.2.2.2.1.symm.trans (hOwnM.trans (sPre_readPubkey_u64 b hNd0 (off := PropOff.owner) (by
          rw [hSz0']
          decide))),
        hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0,
        hInfo0.2.2.2.2.1.symm.trans (hOwnP.trans b.lift_progId),
        (sPre_readU32_u64 b hNd0 (off := PropOff.magic) (by
          rw [hSz0']
          decide)).symm.trans hMag0,
        hIx28, hHalf, hFill, hLook, rb.owner_eq,
        (slotReadback_readU32 rb (off := 0) (by
          rw [hSz00]
          decide)).trans hPMag,
        (slotReadback_readPubkey_u64 rb (off := PropOff.owner) (by
          rw [hSz00]
          decide)).trans
          (hPOwn.trans (sPre_readPubkey_u64 b hNd0 (off := PropOff.owner) (by
            rw [hSz0']
            decide))),
        (slotReadback_readU8_u64 rb (off := PropOff.paused) (by
          rw [hSz00]
          decide)).trans hPPau,
        (slotReadback_readU64_u64 rb (off := PropOff.halfSpreadBps) (by
          rw [hSz00]
          decide)).trans hPHalf,
        (slotReadback_readU64_u64 rb (off := PropOff.impactBps) (by
          rw [hSz00]
          decide)).trans hPImp,
        (slotReadback_readU64_u64 rb (off := PropOff.maxFillQty) (by
          rw [hSz00]
          decide)).trans hPFill,
        (slotReadback_readU8_u64 rb (off := PropOff.allowedCount) (by
          rw [hSz00]
          decide)).trans
          (hPAlc.trans (sPre_readU8_u64 b hNd0 (off := PropOff.allowedCount) (by
            rw [hSz0']
            decide))),
        ?_, fun k hNe => by
          rw [runMatcher, hChain]
          exact commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrame hNe⟩
      intro i hi
      have hMaxL : MAX_LEGS.toNat = 8 := rfl
      have h208 : PropOff.allowedMarkets.toNat = 208 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hOff : PropOff.allowedMarkets.toNat + i * 8 + 8 ≤ (b.acct ⟨0, by decide⟩).data.size := by
        rw [hSz00]
        have : PropOff.size.toNat = 272 := rfl
        omega
      rw [readPropAllowed, readPropAllowed, slotReadback_readU64 rb hOff]
      have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
        change (b.slotPtr 0 + 88).toNat = _
        have h88 : (88 : UInt64).toNat = 88 := rfl
        rw [u64_add_toNat_noWrap (by
          rw [h88]
          omega), h88]
      have hDstA : (b.dataPtr 0 + PropOff.allowedMarkets).toNat = (b.dataPtr 0).toNat + 208 := by
        rw [u64_add_toNat_noWrap (by
          rw [h208]
          omega), h208]
      have hMul : (UInt64.ofNat i * 8).toNat = i * 8 := by
        rw [MathAuto.toNat_mul_eq (by
          rw [u64_ofNat_small_toNat (by omega), h8]
          omega),
            u64_ofNat_small_toNat (by omega)]
        rfl
      have hPtr : b.dataPtr 0 + UInt64.ofNat (PropOff.allowedMarkets.toNat + i * 8) =
          b.dataPtr 0 + PropOff.allowedMarkets + UInt64.ofNat i * 8 := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by omega),
            u64_add_toNat_noWrap (by
              rw [hDstA, hMul]
              omega), hDstA, hMul, h208]
        omega
      have hM := hPMkts (UInt64.ofNat i) (by
        rw [u64_ofNat_small_toNat (by omega)]
        omega)
      change post.readU64 (b.dataPtr 0 + PropOff.allowedMarkets + UInt64.ofNat i * 8) =
        b.sPre.readU64 (b.dataPtr 0 + PropOff.allowedMarkets + UInt64.ofNat i * 8) at hM
      rw [hPtr, hM, ← hPtr]
      exact sPre_readU64_data b hNd0 hOff

theorem matcherQuoteBoundsReturnAndFrame_proved : MatcherQuoteBoundsReturnAndFrame := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [matcher_dispatch_eq hB hPos, hOp] at hDisp
  simp only [beq_self_eq_true, ↓reduceIte] at hDisp
  have hParse := parseIxOnly_of_bounds hB (pid := pid)
  have hv := hB.valid_input pid
  have hLen1 : 1 ≤ ms.length := by
    unfold handlePropAmmQuote at hDisp
    svm_symexec hDisp
    cases hParse.symm.trans hparse
    have h := UInt64.le_iff_toNat_le.mp hreq.1
    rw [msLen_toNat_of_bounds hB] at h
    exact h
  cases ms with
  | nil => simp at hLen1
  | cons ctx rest =>
    have hMark0 : (serializeTx c (ctx :: rest) sg ixData pid).mem
        (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) 0) = ABI.nonDupMarker := by
      unfold handlePropAmmQuote at hDisp
      svm_symexec hDisp
      cases hParse.symm.trans hparse
      exact (AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup |>.1
    have hNd0' := nonDup_of_marker_on_validInput hv (by
      rw [txAccSpecs_length]
      exact hLen1) hMark0
    let b := mkBundle1 hB hLen1 hNd0' (pid := pid)
    have hNd0 : b.nonDup 0 = true := rfl
    have hInfo0 := b.slot_info hNd0
    dsimp only [Fin.val_zero] at hInfo0
    have hSz0 : (c.acctOrEmpty ctx.key).data.size = PropOff.size.toNat := by
      unfold handlePropAmmQuote at hDisp
      svm_symexec hDisp
      cases hParse.symm.trans hparse
      have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hreq_3)
      rw [u64_ofNat_small_toNat (by
        have := hB.2.1 ctx (List.mem_cons_self ..)
        omega)] at hEq
      exact hEq
    have hSz0' : (b.acct 0).data.size = PropOff.size.toNat := hSz0
    have hSz00 : (b.acct ⟨0, by decide⟩).data.size = PropOff.size.toNat := hSz0
    have hIxSpan := ixPtr_span_of_bounds hB
    have hIxDisj : (b.dataPtr 0).toNat + 272 ≤ (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat := by
      have hEnd := slot0_end_le_ixPtr b (by decide) hNd0
      rw [hSz00] at hEnd
      exact hEnd
    have hCtxFit : (b.slotPtr 0).toNat + 360 < 2 ^ 64 := by
      have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega
    have hSpLo : 128 ≤ (serializeTx c (ctx :: rest) sg ixData pid).stackSp.toNat := by
      show 128 ≤ STACK_MEM_HI.toNat
      decide
    obtain ⟨_, hWr0, hOwnP, _, hMag0, hPau0, _, hIx80, hK1, hK8, hKFits, hA1, hA8,
      hPMag, hPSt, hPSeq, hLegs, hPOwn, hPHalf, hPImp, hPFill, hPPau, hPAlc, hPMkts, hFrame272⟩ :=
      quotePropAmm_svm hParse hDisp hCtxFit hInfo0.1 hIxSpan.1
        (by
          change (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) + 8).toNat +
            (UInt64.ofNat ixData.size).toNat ≤ 2 ^ 64
          rw [ixLen_toNat_of_bounds hB]
          omega) hIxDisj hSpLo (Nat.le_refl _)
    dsimp only at hIx80 hK1 hK8 hKFits hPSeq hLegs
    rw [ixLen_toNat_of_bounds hB] at hIx80 hKFits
    have hB1 := ixByte_u64 hB (pid := pid) (off := 1) (by
      show 1 < _
      omega)
    change _ = byteArrayRead ixData 1 at hB1
    rw [hB1] at hK1 hK8 hKFits hLegs
    have hU24 := ixU64_u64 hB (pid := pid) (off := 24) (by
      show 24 + 8 ≤ _
      omega)
    change _ = byteArrayReadU64 ixData 24 at hU24
    rw [hU24] at hPSeq
    have hFrame : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) := by
      rw [hSz0']
      exact hFrame272
    have rb := slot0_readback_of_frame b (by decide) hLive hNd0
      (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0) (by
        rw [hSz00]
        decide) hFrame
    let ctx' := (commitTx c (ctx :: rest) sg post).acctOrEmpty (b.key ⟨0, by decide⟩)
    have hLook : (runMatcher c pid (ctx :: rest) sg ixData).accts ctx.key = some ctx' := by
      rw [runMatcher, hChain]
      exact rb.lookup
    have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
      change (b.slotPtr 0 + 88).toNat = _
      have h88 : (88 : UInt64).toNat = 88 := rfl
      rw [u64_add_toNat_noWrap (by
        rw [h88]
        omega), h88]
    have hAlc0 := sPre_readU8_u64 b hNd0 (off := PropOff.allowedCount) (by
      rw [hSz0']
      decide)
    change b.sPre.readU8 (b.dataPtr 0 + PropOff.allowedCount) = _ at hAlc0
    refine ⟨ctx, rest, ctx', rfl,
      hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0,
      hInfo0.2.2.2.2.1.symm.trans (hOwnP.trans b.lift_progId),
      (sPre_readU32_u64 b hNd0 (off := PropOff.magic) (by
        rw [hSz0']
        decide)).symm.trans hMag0,
      (sPre_readU8_u64 b hNd0 (off := PropOff.paused) (by
        rw [hSz0']
        decide)).symm.trans hPau0,
      hK1, hK8, hKFits,
      by
        change 1 ≤ (b.sPre.readU8 (b.dataPtr 0 + PropOff.allowedCount)).toUInt64.toNat at hA1
        rw [hAlc0] at hA1
        exact hA1,
      by
        change (b.sPre.readU8 (b.dataPtr 0 + PropOff.allowedCount)).toUInt64.toNat ≤ 8 at hA8
        rw [hAlc0] at hA8
        exact hA8,
      hLook, rb.owner_eq,
      by
        dsimp only [readPropCtx, readMatcherReturn]
        rw [slotReadback_readU32 rb (off := 0) (by
          rw [hSz00]
          decide),
            slotReadback_readU32 rb (off := 4) (by
              rw [hSz00]
              decide),
            slotReadback_readU64 rb (off := 8) (by
              rw [hSz00]
              decide)]
        change MatcherReturnView.mk (post.readU32 (b.dataPtr 0 + PropOff.magic))
          (post.readU32 (b.dataPtr 0 + PropOff.status))
          (post.readU64 (b.dataPtr 0 + PropOff.seq)) = _
        change post.readU32 (b.dataPtr 0 + PropOff.magic) = _ at hPMag
        change post.readU32 (b.dataPtr 0 + PropOff.status) = _ at hPSt
        change post.readU64 (b.dataPtr 0 + PropOff.seq) = _ at hPSeq
        rw [hPMag, hPSt, hPSeq],
      ?_,
      (slotReadback_readPubkey_u64 rb (off := PropOff.owner) (by
        rw [hSz00]
        decide)).trans
        (hPOwn.trans (sPre_readPubkey_u64 b hNd0 (off := PropOff.owner) (by
          rw [hSz0']
          decide))),
      (slotReadback_readU64_u64 rb (off := PropOff.halfSpreadBps) (by
        rw [hSz00]
        decide)).trans
        (hPHalf.trans (sPre_readU64_u64 b hNd0 (off := PropOff.halfSpreadBps) (by
          rw [hSz0']
          decide))),
      (slotReadback_readU64_u64 rb (off := PropOff.impactBps) (by
        rw [hSz00]
        decide)).trans
        (hPImp.trans (sPre_readU64_u64 b hNd0 (off := PropOff.impactBps) (by
          rw [hSz0']
          decide))),
      (slotReadback_readU64_u64 rb (off := PropOff.maxFillQty) (by
        rw [hSz00]
        decide)).trans
        (hPFill.trans (sPre_readU64_u64 b hNd0 (off := PropOff.maxFillQty) (by
          rw [hSz0']
          decide))),
      (slotReadback_readU8_u64 rb (off := PropOff.paused) (by
        rw [hSz00]
        decide)).trans
        (hPPau.trans (sPre_readU8_u64 b hNd0 (off := PropOff.paused) (by
          rw [hSz0']
          decide))),
      (slotReadback_readU8_u64 rb (off := PropOff.allowedCount) (by
        rw [hSz00]
        decide)).trans
        (hPAlc.trans hAlc0),
      ?_, fun k hNe => by
        rw [runMatcher, hChain]
        exact commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrame hNe⟩
    · intro j hj
      have hK8eq : (byteArrayRead ixData 1).toUInt64.toNat = (byteArrayRead ixData 1).toNat := rfl
      have hj8 : j < 8 := Nat.lt_of_lt_of_le hj (by omega)
      have hO : 32 + j * 48 + 48 ≤ ixData.size := by
        have h1 := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at h1
        omega
      have hLeg := hLegs (UInt64.ofNat j) (UInt64.lt_iff_toNat_lt.mpr (by
        rw [u64_ofNat_small_toNat (by omega)]
        simpa using hj))
      have hIxOff : afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) + 8 + 32 + UInt64.ofNat j * 48 =
          afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) + 8 + UInt64.ofNat (32 + j * 48) := by
        apply UInt64.toNat_inj.mp
        have h48 : (48 : UInt64).toNat = 48 := rfl
        have hMul : (UInt64.ofNat j * 48).toNat = j * 48 := by
          rw [MathAuto.toNat_mul_eq (by
            rw [u64_ofNat_small_toNat (by omega), h48]
            omega),
              u64_ofNat_small_toNat (by omega)]
          rfl
        have h32 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) + 8 + 32).toNat =
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) + 8).toNat + 32 := by
          have h32n : (32 : UInt64).toNat = 32 := rfl
          rw [u64_add_toNat_noWrap (by
            rw [h32n]
            omega), h32n]
        rw [u64_add_toNat_noWrap (by
          rw [h32, hMul]
          omega), h32, hMul,
            u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      have hQ1 : b.dataPtr 0 + UInt64.ofNat (16 + j * 16) =
          b.dataPtr 0 + (PropOff.quotesBase + UInt64.ofNat j * 16) := by
        apply UInt64.toNat_inj.mp
        have h16 : (16 : UInt64).toNat = 16 := rfl
        have hMul : (UInt64.ofNat j * 16).toNat = j * 16 := by
          rw [MathAuto.toNat_mul_eq (by
            rw [u64_ofNat_small_toNat (by omega), h16]
            omega),
              u64_ofNat_small_toNat (by omega)]
          rfl
        have hP : (PropOff.quotesBase + UInt64.ofNat j * 16).toNat = 16 + j * 16 := by
          have h16b : PropOff.quotesBase.toNat = 16 := rfl
          rw [u64_add_toNat_noWrap (by
            rw [h16b, hMul]
            omega), h16b, hMul]
        rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by
          rw [hP]
          omega), hP]
      have hQ2 : b.dataPtr 0 + UInt64.ofNat (16 + j * 16 + 8) =
          b.dataPtr 0 + ((PropOff.quotesBase + UInt64.ofNat j * 16) + 8) := by
        apply UInt64.toNat_inj.mp
        have h16 : (16 : UInt64).toNat = 16 := rfl
        have hMul : (UInt64.ofNat j * 16).toNat = j * 16 := by
          rw [MathAuto.toNat_mul_eq (by
            rw [u64_ofNat_small_toNat (by omega), h16]
            omega),
              u64_ofNat_small_toNat (by omega)]
          rfl
        have hP : ((PropOff.quotesBase + UInt64.ofNat j * 16) + 8).toNat = 16 + j * 16 + 8 := by
          have h1 : (PropOff.quotesBase + UInt64.ofNat j * 16).toNat = 16 + j * 16 := by
            have h16b : PropOff.quotesBase.toNat = 16 := rfl
            rw [u64_add_toNat_noWrap (by
              rw [h16b, hMul]
              omega), h16b, hMul]
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [u64_add_toNat_noWrap (by
            rw [h1, h8]
            omega), h1, h8]
        rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by
          rw [hP]
          omega), hP]
      have hExecEq : readQuotePrice ctx'.data j =
          post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) 0) +
            (PropOff.quotesBase + UInt64.ofNat j * 16)) := by
        have hOffQ : 16 + j * 16 + 8 ≤ (b.acct ⟨0, by decide⟩).data.size := by
          rw [hSz00]
          have : PropOff.size.toNat = 272 := rfl
          omega
        rw [readQuotePrice, slotReadback_readU64 rb hOffQ, hQ1]
        rfl
      have hFillEq : readQuoteQty ctx'.data j =
          post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) 0) +
            ((PropOff.quotesBase + UInt64.ofNat j * 16) + 8)) := by
        have hOffQ : 16 + j * 16 + 8 + 8 ≤ (b.acct ⟨0, by decide⟩).data.size := by
          rw [hSz00]
          have : PropOff.size.toNat = 272 := rfl
          omega
        rw [readQuoteQty, slotReadback_readU64 rb hOffQ, hQ2]
        rfl
      have hMaxF : (serializeTx c (ctx :: rest) sg ixData pid).readU64
          (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) 0) + PropOff.maxFillQty) =
          (readPropCtx (c.acctOrEmpty ctx.key).data).maxFillQty :=
        sPre_readU64_u64 b hNd0 (off := PropOff.maxFillQty) (by
          rw [hSz0']
          decide)
      unfold PropQuoteLegBound
      dsimp only at hLeg ⊢
      have hIxStep : ∀ (off : UInt64), off.toNat ≤ 40 →
          afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) + 8 +
            UInt64.ofNat (32 + j * 48) + off =
          afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) + 8 +
            UInt64.ofNat (32 + j * 48 + off.toNat) := by
        intro off hoff
        apply UInt64.toNat_inj.mp
        have hA : (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) + 8 +
            UInt64.ofNat (32 + j * 48)).toNat =
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) + 8).toNat + (32 + j * 48) :=
          u64_add_ofNat_toNat_noWrap (by omega)
        rw [u64_add_toNat_noWrap (by
          rw [hA]
          omega), hA, u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      rw [hIxOff,
          hIxStep 1 (by decide), hIxStep 2 (by decide), hIxStep 8 (by decide),
          hIxStep 16 (by decide), hIxStep 32 (by decide), hIxStep 40 (by decide)] at hLeg
      dsimp only [UInt64.reduceToNat] at hLeg
      simp only [ixByte_of_bounds hB (pid := pid) (off := 32 + j * 48) (by omega),
          ixByte_of_bounds hB (pid := pid) (off := 32 + j * 48 + 1) (by omega),
          ixByte_of_bounds hB (pid := pid) (off := 32 + j * 48 + 2) (by omega),
          ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 8) (by omega),
          ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 16) (by omega),
          ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 32) (by omega),
          ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 40) (by omega),
          hMaxF] at hLeg
      rw [hExecEq, hFillEq]
      obtain ⟨h1, h2, h3, h4, h5, hPosExec, ⟨a, haLt, haEq⟩, h7, h8, h9, h10⟩ := hLeg
      refine ⟨h1, h2, h3, h4, h5, hPosExec, ?_, h7, h8, h9, h10, ?_⟩
      · refine ⟨a.toNat, ?_, ?_⟩
        · have hLt := UInt64.lt_iff_toNat_lt.mp haLt
          change a.toNat < (b.sPre.readU8 (b.dataPtr 0 + PropOff.allowedCount)).toUInt64.toNat at hLt
          rw [hAlc0] at hLt
          exact hLt
        · have ha8 : a.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp haLt) hA8
          have hPtrA : b.dataPtr 0 + (PropOff.allowedMarkets + a * 8) =
              b.dataPtr 0 + UInt64.ofNat (208 + a.toNat * 8) := by
            apply UInt64.toNat_inj.mp
            have h8 : (8 : UInt64).toNat = 8 := rfl
            have hMul : (a * 8).toNat = a.toNat * 8 := MathAuto.toNat_mul_eq (by
              rw [h8]
              omega)
            have hP : (PropOff.allowedMarkets + a * 8).toNat = 208 + a.toNat * 8 := by
              have h208 : PropOff.allowedMarkets.toNat = 208 := rfl
              rw [u64_add_toNat_noWrap (by
                rw [h208, hMul]
                omega), h208, hMul]
            rw [u64_add_toNat_noWrap (by
              rw [hP]
              omega), hP, u64_add_ofNat_toNat_noWrap (by omega)]
          change b.sPre.readU64 (b.dataPtr 0 + (PropOff.allowedMarkets + a * 8)) = _ at haEq
          have hOffA : 208 + a.toNat * 8 + 8 ≤ (b.acct 0).data.size := by
            rw [hSz0']
            have : PropOff.size.toNat = 272 := rfl
            omega
          rw [hPtrA] at haEq
          exact (sPre_readU64_data b hNd0 hOffA).symm.trans haEq
      · intro hCap
        apply UInt64.le_iff_toNat_le.mpr
        have hMLe := UInt64.le_iff_toNat_le.mp h5
        cases hSide : offerIsBuying (byteArrayRead ixData (32 + j * 48))
            (byteArrayRead ixData (32 + j * 48 + 1)) with
        | false =>
          rw [hSide] at h10
          simp only [Bool.false_eq_true, ↓reduceIte] at h10
          omega
        | true =>
          rw [hSide] at h10 hCap
          simp only [↓reduceIte, Bool.true_eq_false, false_or] at h10 hCap
          omega
    · intro i hi
      have hMaxL : MAX_LEGS.toNat = 8 := rfl
      have h208 : PropOff.allowedMarkets.toNat = 208 := rfl
      have hOff : PropOff.allowedMarkets.toNat + i * 8 + 8 ≤ (b.acct 0).data.size := by
        rw [hSz0']
        have : PropOff.size.toNat = 272 := rfl
        omega
      rw [readPropAllowed, readPropAllowed, slotReadback_readU64 rb hOff]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hMul : (UInt64.ofNat i * 8).toNat = i * 8 := by
        rw [MathAuto.toNat_mul_eq (by
          rw [u64_ofNat_small_toNat (by omega), h8]
          omega),
            u64_ofNat_small_toNat (by omega)]
        rfl
      have hPtr : b.dataPtr 0 + UInt64.ofNat (PropOff.allowedMarkets.toNat + i * 8) =
          b.dataPtr 0 + (PropOff.allowedMarkets + UInt64.ofNat i * 8) := by
        apply UInt64.toNat_inj.mp
        have hP : (PropOff.allowedMarkets + UInt64.ofNat i * 8).toNat = 208 + i * 8 := by
          rw [u64_add_toNat_noWrap (by
            rw [h208, hMul]
            omega), h208, hMul]
        rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by
          rw [hP]
          omega), hP]
        rfl
      have hM := hPMkts (UInt64.ofNat i) (by
        rw [u64_ofNat_small_toNat (by omega)]
        omega)
      change post.readU64 (b.dataPtr 0 + (PropOff.allowedMarkets + UInt64.ofNat i * 8)) =
        b.sPre.readU64 (b.dataPtr 0 + (PropOff.allowedMarkets + UInt64.ofNat i * 8)) at hM
      rw [hPtr, hM, ← hPtr]
      exact sPre_readU64_data b hNd0 hOff

theorem matcherRejectsBadAuthOrPausedOrUnknown_proved : MatcherRejectsBadAuthOrPausedOrUnknown := by
  intro c pid ms sg ixData hB hPos hBad
  cases hDisp : Percolator.Matcher.dispatch ACC_MEM_LO (serializeTx c ms sg ixData pid) with
  | err e t => exact exec_err_result hDisp
  | ok _ post =>
    exfalso
    rw [matcher_dispatch_eq hB hPos] at hDisp
    rcases hBad with ⟨hOp0, hNoSig⟩ | ⟨hOp1, hNoAuth⟩ | ⟨hOp2, hPaused⟩ | hGe3
    · rw [hOp0] at hDisp
      simp only [beq_self_eq_true, ↓reduceIte] at hDisp
      unfold handleInitPropAmm at hDisp
      svm_symexec hDisp
      have hv := hB.valid_input pid
      obtain ⟨_, hLenS, hA0, hA1, _, _, hNd0', hNd1'⟩ := hv.parseStrict2_ok hparse
      have hLen2 : 2 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
      cases ms with
      | nil => simp at hLen2
      | cons ctx rest0 =>
        cases rest0 with
        | nil => simp at hLen2
        | cons owner rest =>
          let b := mkBundle2 hB hLen2 hNd0' hNd1' (pid := pid)
          subst hA0 hA1
          have hSig0 : ctx.key ∈ sg := (b.slot_info (i := 0) rfl).2.2.2.2.2.2.2.1.mp hreq_1
          have hSig1 : owner.key ∈ sg := (b.slot_info (i := 1) rfl).2.2.2.2.2.2.2.1.mp hreq_2
          rcases hNoSig ctx owner rest rfl with h0 | h1
          · exact h0 hSig0
          · exact h1 hSig1
    · rw [hOp1] at hDisp
      simp only [beq_self_eq_true, ↓reduceIte] at hDisp
      unfold handleUpdatePropAmm at hDisp
      svm_symexec hDisp
      have hv := hB.valid_input pid
      obtain ⟨_, hLenS, hA0, hA1, _, _, hNd0', hNd1'⟩ := hv.parseStrict2_ok hparse
      have hLen2 : 2 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
      cases ms with
      | nil => simp at hLen2
      | cons ctx rest0 =>
        cases rest0 with
        | nil => simp at hLen2
        | cons owner rest =>
          let b := mkBundle2 hB hLen2 hNd0' hNd1' (pid := pid)
          subst hA0 hA1
          have hInfo0 := b.slot_info (i := 0) rfl
          have hInfo1 := b.slot_info (i := 1) rfl
          dsimp only [Fin.val_zero, Fin.val_one] at hInfo0 hInfo1
          have hSz0 : (c.acctOrEmpty ctx.key).data.size = PropOff.size.toNat := by
            have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hreq_4)
            rw [u64_ofNat_small_toNat (by
              have := hB.2.1 ctx (List.mem_cons_self ..)
              omega)] at hEq
            exact hEq
          have hSz0' : (b.acct 0).data.size = PropOff.size.toNat := hSz0
          have hSig1 : owner.key ∈ sg := hInfo1.2.2.2.2.2.2.2.1.mp hreq_1
          have hOwn : owner.key = (readPropCtx (c.acctOrEmpty ctx.key).data).owner :=
            hInfo1.2.2.2.1.symm.trans
              (hreq_6.trans (sPre_readPubkey_u64 b (i := 0) rfl (off := PropOff.owner) (by
                rw [hSz0']
                decide)))
          rcases hNoAuth ctx owner rest rfl with h0 | h1
          · exact h0 hSig1
          · exact h1 hOwn
    · rw [hOp2] at hDisp
      simp only [beq_self_eq_true, ↓reduceIte] at hDisp
      unfold handlePropAmmQuote at hDisp
      svm_symexec hDisp
      have hv := hB.valid_input pid
      cases (parseIxOnly_of_bounds hB (pid := pid)).symm.trans hparse
      have hLen1 : 1 ≤ ms.length := by
        have h := UInt64.le_iff_toNat_le.mp hreq.1
        rw [msLen_toNat_of_bounds hB] at h
        exact h
      cases ms with
      | nil => simp at hLen1
      | cons ctx rest =>
        have hMark0 : (serializeTx c (ctx :: rest) sg ixData pid).mem
            (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: rest) sg) 0) = ABI.nonDupMarker :=
          (AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup |>.1
        have hNd0' := nonDup_of_marker_on_validInput hv (by
          rw [txAccSpecs_length]
          exact hLen1) hMark0
        let b := mkBundle1 hB hLen1 hNd0' (pid := pid)
        have hInfo0 := b.slot_info (i := 0) rfl
        dsimp only [Fin.val_zero] at hInfo0
        have hSz0 : (c.acctOrEmpty ctx.key).data.size = PropOff.size.toNat := by
          have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hreq_3)
          rw [u64_ofNat_small_toNat (by
            have := hB.2.1 ctx (List.mem_cons_self ..)
            omega)] at hEq
          exact hEq
        have hSz0' : (b.acct 0).data.size = PropOff.size.toNat := hSz0
        have hPau0 : (readPropCtx (c.acctOrEmpty ctx.key).data).paused = 0 :=
          (sPre_readU8_u64 b (i := 0) rfl (off := PropOff.paused) (by
            rw [hSz0']
            decide)).symm.trans hreq_5
        exact hPaused ctx rest rfl hPau0
    · have hNe0 : (byteArrayRead ixData 0 == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        exact absurd hGe3 (by
          rw [h]
          decide)
      have hNe1 : (byteArrayRead ixData 0 == 1) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        exact absurd hGe3 (by
          rw [h]
          decide)
      have hNe2 : (byteArrayRead ixData 0 == 2) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        exact absurd hGe3 (by
          rw [h]
          decide)
      simp only [hNe0, hNe1, hNe2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hDisp
      cases hDisp

/-! ### 4. Master `Percolator.Matcher` Bundle -/

theorem matcherQuoteBoundsReturnAndFrameNV_proved :
    MatcherQuoteBoundsReturnAndFrameNV :=
  matcherQuoteBoundsReturnAndFrameNV_of_m3 matcherQuoteBoundsReturnAndFrame_proved

theorem matcherRejectsBadAuthOrPausedOrUnknownNV_proved :
    MatcherRejectsBadAuthOrPausedOrUnknownNV :=
  matcherRejectsBadAuthOrPausedOrUnknownNV_of_reject matcherRejectsBadAuthOrPausedOrUnknown_proved

theorem matcher_complete : MatcherPromises :=
  ⟨matcherInitPinsAuthorityAndFrame_proved,
   matcherInitPinsAuthorityAndFrameNV_proved,
   matcherUpdateAuthAndImmutableAllowlist_proved,
   matcherUpdateAuthAndImmutableAllowlistNV_proved,
   matcherQuoteBoundsReturnAndFrame_proved,
   matcherQuoteBoundsReturnAndFrameNV_proved,
   matcherRejectsBadAuthOrPausedOrUnknown_proved,
   matcherRejectsBadAuthOrPausedOrUnknownNV_proved⟩

end Percolator.Matchers.Proofs
