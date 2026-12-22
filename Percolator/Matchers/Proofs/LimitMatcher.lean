import Percolator.Matchers.Proofs.LimitMatcherCore
import Percolator.Matchers.Proofs.LimitMatcherNV

/-!
# Percolator.Matchers.Proofs.LimitMatcher

End-to-end `AgaveTxBounds` proofs of Promises L4-L6 and `limitMatcher_complete`
directly over REAL compiled `Percolator.LimitMatcher.dispatch`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.AgaveAuto LeanSVM.Verify.HandlerContract
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 4. Promise L4: `CancelOrder` & `CancelAll` (Ops 3 & 4) -/

theorem limitCancelAuthClearsAndFrame_proved : LimitCancelAuthClearsAndFrame := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [limit_dispatch_eq hB hPos] at hDisp
  rcases hOp with hOp3 | hOp4
  · rw [hOp3] at hDisp
    simp only [beq_self_eq_true, ↓reduceIte] at hDisp
    have hParse : ∃ ctx owner ix progId,
        Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
          .ok (ctx, owner, ix, progId) (serializeTx c ms sg ixData pid) := by
      unfold handleCancelOrder at hDisp
      obtain ⟨⟨ctx, owner, ix, progId⟩, s1, hp, _⟩ := step_bind hDisp
      exact ⟨ctx, owner, ix, progId, by rwa [(Input.parseStrict2_sound _ _ _ _ _ _ _ _ hp).1] at hp⟩
    obtain ⟨ctxV, ownV, ixS, progV, hParse⟩ := hParse
    have hv := hB.valid_input pid
    obtain ⟨_, hLenS, hA0, hA1, hIxEq, hProgEq, hNd0', hNd1'⟩ := hv.parseStrict2_ok hParse
    have hLen2 : 2 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
    cases ms with
    | nil => simp at hLen2
    | cons ctx r0 =>
      cases r0 with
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
        have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        obtain ⟨hSig1, hWr0, hOwnP, hLen0, hMag0, hOwnM, hIx2, hSlot8, hAct0, hOut⟩ :=
          cancelOrder_svm hParse hDisp (by
            rw [hA0]
            omega)
        simp only [hA0, hA1, hIxEq, hProgEq] at hSig1 hWr0 hOwnP hLen0 hMag0 hOwnM hIx2 hSlot8 hAct0 hOut
        rw [ixLen_toNat_of_bounds hB] at hIx2
        have hSz0 : (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat := by
          have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hLen0)
          change (UInt64.ofNat (c.acctOrEmpty ctx.key).data.size).toNat = BookOff.size.toNat at hEq
          have hSm : (c.acctOrEmpty ctx.key).data.size < 2 ^ 64 := by
            have := hB.2.1 ctx (List.mem_cons_self ..)
            omega
          rw [u64_ofNat_small_toNat hSm] at hEq
          exact hEq
        have hSz0' : (b.acct 0).data.size = BookOff.size.toNat := hSz0
        have hSz00 : (b.acct ⟨0, by decide⟩).data.size = BookOff.size.toNat := hSz0
        have hB1 := ixByte_u64 hB (pid := pid) (off := 1) (by
          show 1 < _
          omega)
        change _ = byteArrayRead ixData 1 at hB1
        rw [hB1] at hSlot8 hAct0
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
          change (b.slotPtr 0 + 88).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h88]
            omega), h88]
        have h256 : (256 : UInt64).toNat = 256 := rfl
        have hB896 : BookOff.size.toNat = 896 := rfl
        have hD256 : (dataPtr (b.slotPtr 0) + 256).toNat = (b.dataPtr 0).toNat + 256 := by
          change (b.dataPtr 0 + 256).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h256]
            omega), h256]
        have hFrame : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) :=
          fun x hx => hOut x (fun ⟨h1, h2⟩ => hx (Or.inr ⟨by omega, by
            rw [hSz0']
            omega⟩))
        have rb := slot0_readback_of_frame b (by decide) hLive hNd0
          (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0) (by
            rw [hSz00]
            decide) hFrame
        let ctx' := (commitTx c (ctx :: owner :: rest) sg post).acctOrEmpty (b.key ⟨0, by decide⟩)
        have hLook : (runLimitMatcher c pid (ctx :: owner :: rest) sg ixData).accts ctx.key = some ctx' := by
          rw [runLimitMatcher, hChain]
          exact rb.lookup
        have hPres256 : ∀ x : Ptr, x.toNat < (b.dataPtr 0).toNat + 256 → post.mem x = b.sPre.mem x :=
          fun x hx => hOut x (fun ⟨h1, h2⟩ => by omega)
        have hHdr := slot0_book_hdr_pres b (by decide) hNd0 hSz00 rb hD88 (fun x _ hx => hPres256 x hx)
        have hSlotEq : (byteArrayRead ixData 1).toUInt64.toNat = (byteArrayRead ixData 1).toNat := rfl
        refine ⟨ctx, owner, rest, ctx', rfl,
          hInfo1.2.2.2.2.2.2.2.1.mp hSig1,
          hInfo1.2.2.2.1.symm.trans (hOwnM.trans (sPre_readPubkey_u64 b hNd0 (off := BookOff.owner) (by
            rw [hSz0']
            decide))),
          hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0,
          hInfo0.2.2.2.2.1.symm.trans (hOwnP.trans b.lift_progId),
          (sPre_readU32_u64 b hNd0 (off := BookOff.magic) (by
            rw [hSz0']
            decide)).symm.trans hMag0,
          hLook, rb.owner_eq, ?_, hHdr.1, hHdr.2.1, hHdr.2.2.1, hHdr.2.2.2, ?_,
          fun h4 => absurd (hOp3.symm.trans h4) (by decide),
          fun k hNe => by
            rw [runLimitMatcher, hChain]
            exact commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrame hNe⟩
        · rw [readLimitBook, readMatcherReturn, slotReadback_readU32 rb (off := 0) (by
          rw [hSz00]
          decide)]
          have hM : post.readU32 (b.dataPtr 0 + 0) = b.sPre.readU32 (b.dataPtr 0 + 0) := by
            apply readU32_eq_of_mem_eq
            intro k hk
            apply hPres256
            have h0 : (b.dataPtr 0 + 0).toNat = (b.dataPtr 0).toNat := by simp
            rw [u64_add_ofNat_toNat_noWrap (by omega), h0]
            omega
          exact hM.trans hMag0
        · intro _
          refine ⟨hIx2, by rwa [← hSlotEq], ?_⟩
          unfold readOrderSlot
          dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.active, UInt64.reduceToNat, Nat.add_zero]
          rw [slotReadback_readU8 rb (by
            rw [hSz00]
            omega)]
          have hD0 : (dataPtr (b.slotPtr 0)).toNat = (b.dataPtr 0).toNat := rfl
          have hPtr : b.dataPtr 0 + UInt64.ofNat (256 + (byteArrayRead ixData 1).toNat * 80) =
              orderPtrAt (dataPtr (b.slotPtr 0)) (byteArrayRead ixData 1).toUInt64 + OrdOff.active := by
            apply UInt64.toNat_inj.mp
            have hOrd := orderPtrAt_toNat (d := dataPtr (b.slotPtr 0)) (slotIdx := (byteArrayRead ixData 1).toUInt64)
              (by omega) hSlot8
            have h0 : (orderPtrAt (dataPtr (b.slotPtr 0)) (byteArrayRead ixData 1).toUInt64 + OrdOff.active).toNat =
                (orderPtrAt (dataPtr (b.slotPtr 0)) (byteArrayRead ixData 1).toUInt64).toNat := by simp [OrdOff.active]
            rw [u64_add_ofNat_toNat_noWrap (by omega), h0, hOrd, hSlotEq]
            omega
          rw [hPtr]
          exact hAct0
  · rw [hOp4] at hDisp
    simp only [beq_self_eq_true, ↓reduceIte] at hDisp
    have hParse : ∃ ctx owner ix progId,
        Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
          .ok (ctx, owner, ix, progId) (serializeTx c ms sg ixData pid) := by
      unfold handleCancelAll at hDisp
      obtain ⟨⟨ctx, owner, ix, progId⟩, s1, hp, _⟩ := step_bind hDisp
      exact ⟨ctx, owner, ix, progId, by rwa [(Input.parseStrict2_sound _ _ _ _ _ _ _ _ hp).1] at hp⟩
    obtain ⟨ctxV, ownV, ixS, progV, hParse⟩ := hParse
    have hv := hB.valid_input pid
    obtain ⟨_, hLenS, hA0, hA1, hIxEq, hProgEq, hNd0', hNd1'⟩ := hv.parseStrict2_ok hParse
    have hLen2 : 2 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
    cases ms with
    | nil => simp at hLen2
    | cons ctx r0 =>
      cases r0 with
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
        have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        obtain ⟨hSig1, hWr0, hOwnP, hLen0, hMag0, hOwnM, hAll0, hOut⟩ :=
          cancelAll_svm hParse hDisp (by
            rw [hA0]
            omega)
        simp only [hA0, hA1, hProgEq] at hSig1 hWr0 hOwnP hLen0 hMag0 hOwnM hAll0 hOut
        have hSz0 : (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat := by
          have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hLen0)
          change (UInt64.ofNat (c.acctOrEmpty ctx.key).data.size).toNat = BookOff.size.toNat at hEq
          have hSm : (c.acctOrEmpty ctx.key).data.size < 2 ^ 64 := by
            have := hB.2.1 ctx (List.mem_cons_self ..)
            omega
          rw [u64_ofNat_small_toNat hSm] at hEq
          exact hEq
        have hSz0' : (b.acct 0).data.size = BookOff.size.toNat := hSz0
        have hSz00 : (b.acct ⟨0, by decide⟩).data.size = BookOff.size.toNat := hSz0
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
          change (b.slotPtr 0 + 88).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h88]
            omega), h88]
        have h256 : (256 : UInt64).toNat = 256 := rfl
        have hB896 : BookOff.size.toNat = 896 := rfl
        have hD256 : (dataPtr (b.slotPtr 0) + 256).toNat = (b.dataPtr 0).toNat + 256 := by
          change (b.dataPtr 0 + 256).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h256]
            omega), h256]
        have hFrame : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) :=
          fun x hx => hOut x (fun ⟨h1, h2⟩ => hx (Or.inr ⟨by omega, by
            rw [hSz0']
            omega⟩))
        have rb := slot0_readback_of_frame b (by decide) hLive hNd0
          (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0) (by
            rw [hSz00]
            decide) hFrame
        let ctx' := (commitTx c (ctx :: owner :: rest) sg post).acctOrEmpty (b.key ⟨0, by decide⟩)
        have hLook : (runLimitMatcher c pid (ctx :: owner :: rest) sg ixData).accts ctx.key = some ctx' := by
          rw [runLimitMatcher, hChain]
          exact rb.lookup
        have hPres256 : ∀ x : Ptr, x.toNat < (b.dataPtr 0).toNat + 256 → post.mem x = b.sPre.mem x :=
          fun x hx => hOut x (fun ⟨h1, h2⟩ => by omega)
        have hHdr := slot0_book_hdr_pres b (by decide) hNd0 hSz00 rb hD88 (fun x _ hx => hPres256 x hx)
        refine ⟨ctx, owner, rest, ctx', rfl,
          hInfo1.2.2.2.2.2.2.2.1.mp hSig1,
          hInfo1.2.2.2.1.symm.trans (hOwnM.trans (sPre_readPubkey_u64 b hNd0 (off := BookOff.owner) (by
            rw [hSz0']
            decide))),
          hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0,
          hInfo0.2.2.2.2.1.symm.trans (hOwnP.trans b.lift_progId),
          (sPre_readU32_u64 b hNd0 (off := BookOff.magic) (by
            rw [hSz0']
            decide)).symm.trans hMag0,
          hLook, rb.owner_eq, ?_, hHdr.1, hHdr.2.1, hHdr.2.2.1, hHdr.2.2.2,
          fun h3 => absurd (hOp4.symm.trans h3) (by decide), ?_,
          fun k hNe => by
            rw [runLimitMatcher, hChain]
            exact commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrame hNe⟩
        · rw [readLimitBook, readMatcherReturn, slotReadback_readU32 rb (off := 0) (by
          rw [hSz00]
          decide)]
          have hM : post.readU32 (b.dataPtr 0 + 0) = b.sPre.readU32 (b.dataPtr 0 + 0) := by
            apply readU32_eq_of_mem_eq
            intro k hk
            apply hPres256
            have h0 : (b.dataPtr 0 + 0).toNat = (b.dataPtr 0).toNat := by simp
            rw [u64_add_ofNat_toNat_noWrap (by omega), h0]
            omega
          exact hM.trans hMag0
        · intro _ i hi
          have hi8 : i < 8 := hi
          unfold readOrderSlot
          dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.active, UInt64.reduceToNat, Nat.add_zero]
          rw [slotReadback_readU8 rb (by
            rw [hSz00]
            omega)]
          have hD0 : (dataPtr (b.slotPtr 0)).toNat = (b.dataPtr 0).toNat := rfl
          have hPtr : b.dataPtr 0 + UInt64.ofNat (256 + i * 80) =
              orderPtrAt (dataPtr (b.slotPtr 0)) (UInt64.ofNat i) + OrdOff.active := by
            apply UInt64.toNat_inj.mp
            have hOrd := orderPtrAt_toNat (d := dataPtr (b.slotPtr 0)) (slotIdx := UInt64.ofNat i)
              (by omega) (by
                rw [u64_ofNat_small_toNat (by omega)]
                exact hi8)
            have h0 : (orderPtrAt (dataPtr (b.slotPtr 0)) (UInt64.ofNat i) + OrdOff.active).toNat =
                (orderPtrAt (dataPtr (b.slotPtr 0)) (UInt64.ofNat i)).toNat := by simp [OrdOff.active]
            rw [u64_add_ofNat_toNat_noWrap (by omega), h0, hOrd, u64_ofNat_small_toNat (by omega)]
            omega
          rw [hPtr]
          exact hAll0 (UInt64.ofNat i) (by
            rw [u64_ofNat_small_toNat (by omega)]
            exact hi8)

/-! ### 5. Promise L5: `CrankTrailing` (Op 5) -/

theorem limitCrankTrailingMonotoneAndFresh_proved : LimitCrankTrailingMonotoneAndFresh := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [limit_dispatch_eq hB hPos, hOp] at hDisp
  simp only [beq_self_eq_true, ↓reduceIte] at hDisp
  have hParse : ∃ ctx mkt ix progId,
      Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
        .ok (ctx, mkt, ix, progId) (serializeTx c ms sg ixData pid) := by
    unfold handleCrankTrailing at hDisp
    obtain ⟨⟨ctx, mkt, ix, progId⟩, s1, hp, _⟩ := step_bind hDisp
    exact ⟨ctx, mkt, ix, progId, by rwa [(Input.parseStrict2_sound _ _ _ _ _ _ _ _ hp).1] at hp⟩
  obtain ⟨ctxV, mktV, ixS, progV, hParse⟩ := hParse
  have hv := hB.valid_input pid
  obtain ⟨_, hLenS, hA0, hA1, hIxEq, hProgEq, hNd0', hNd1'⟩ := hv.parseStrict2_ok hParse
  have hLen2 : 2 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
  cases ms with
  | nil => simp at hLen2
  | cons ctx r0 =>
    cases r0 with
    | nil => simp at hLen2
    | cons mkt rest =>
      let b := mkBundle2 hB hLen2 hNd0' hNd1' (pid := pid)
      have hNd0 : b.nonDup 0 = true := rfl
      have hNd1 : b.nonDup 1 = true := rfl
      change ctxV = b.slotPtr 0 at hA0
      change mktV = b.slotPtr 1 at hA1
      have hInfo0 := b.slot_info hNd0
      have hInfo1 := b.slot_info hNd1
      dsimp only [Fin.val_zero, Fin.val_one] at hInfo0 hInfo1
      have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hIxSpan := ixPtr_span_of_bounds hB
      have hSpLo : 41 ≤ (serializeTx c (ctx :: mkt :: rest) sg ixData pid).stackSp.toNat := by
        show 41 ≤ STACK_MEM_HI.toNat
        decide
      have hSpNe : (serializeTx c (ctx :: mkt :: rest) sg ixData pid).stackSp - 40 ≠ 0 := by
        show STACK_MEM_HI - 40 ≠ 0
        decide
      have ⟨hIx2, hMktSz⟩ : 2 ≤ ixData.size ∧ (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat := by
        unfold handleCrankTrailing at hDisp
        svm_symexec hDisp
        cases hParse.symm.trans hparse
        rw [hIxEq] at hreq
        have hI := UInt64.le_iff_toNat_le.mp hreq
        rw [ixLen_toNat_of_bounds hB] at hI
        rw [hA1] at hreq_6
        have hEq := congrArg UInt64.toNat (hInfo1.2.2.2.2.2.2.1.symm.trans hreq_6)
        change (UInt64.ofNat (c.acctOrEmpty mkt.key).data.size).toNat = MktOff.size.toNat at hEq
        have hSm : (c.acctOrEmpty mkt.key).data.size < 2 ^ 64 := by
          have := hB.2.1 mkt (by simp)
          omega
        rw [u64_ofNat_small_toNat hSm] at hEq
        exact ⟨hI, hEq⟩
      have hMktSz' : (b.acct 1).data.size = MktOff.size.toNat := hMktSz
      obtain ⟨hWr0, hOwnP, hLen0, hMag0, _, hSlot8, hMktOwn, _, hMktMag, hMktDex, hMktSt,
        hFresh1, hFresh2, hAct0, hType0, hMid0, hFlg0, hWmMono, hFrameTrig⟩ :=
        crankTrailing_svm hParse hDisp (by
          rw [hA0]
          omega) (by
          rw [hA0]
          exact hInfo0.1)
          (by
            rw [hA1]
            exact hInfo1.1) (by
            rw [hA1, ← hMktSz']
            omega)
          (by
            rw [hIxEq]
            exact hIxSpan.1) (by
            rw [hIxEq]
            dsimp only
            omega)
          hSpLo hSpNe (Nat.le_refl _)
      simp only [hA0, hA1, hIxEq, hProgEq] at hWr0 hOwnP hLen0 hMag0 hSlot8 hMktOwn hMktMag hMktDex
      simp only [hA0, hA1, hIxEq] at hMktSt hFresh1 hFresh2 hAct0 hType0 hMid0 hFlg0 hWmMono hFrameTrig
      have hSz0 : (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat := by
        have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hLen0)
        change (UInt64.ofNat (c.acctOrEmpty ctx.key).data.size).toNat = BookOff.size.toNat at hEq
        have hSm : (c.acctOrEmpty ctx.key).data.size < 2 ^ 64 := by
          have := hB.2.1 ctx (List.mem_cons_self ..)
          omega
        rw [u64_ofNat_small_toNat hSm] at hEq
        exact hEq
      have hSz0' : (b.acct 0).data.size = BookOff.size.toNat := hSz0
      have hSz00 : (b.acct ⟨0, by decide⟩).data.size = BookOff.size.toNat := hSz0
      have hB1 := ixByte_u64 hB (pid := pid) (off := 1) (by
        show 1 < _
        omega)
      change _ = byteArrayRead ixData 1 at hB1
      rw [hB1] at hSlot8 hAct0 hType0 hMid0 hFlg0 hWmMono hFrameTrig
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
        change (b.slotPtr 0 + 88).toNat = _
        rw [u64_add_toNat_noWrap (by
          rw [h88]
          omega), h88]
      have hB896 : BookOff.size.toNat = 896 := rfl
      have hSlotEq : (byteArrayRead ixData 1).toUInt64.toNat = (byteArrayRead ixData 1).toNat := rfl
      have hSlotNat : (byteArrayRead ixData 1).toNat < 8 := by rwa [← hSlotEq]
      have hD0 : (dataPtr (b.slotPtr 0)).toNat = (b.dataPtr 0).toNat := rfl
      have hOrd := orderPtrAt_toNat (d := dataPtr (b.slotPtr 0)) (slotIdx := (byteArrayRead ixData 1).toUInt64)
        (by omega) hSlot8
      have hTrigOff : (orderPtrAt (dataPtr (b.slotPtr 0)) (byteArrayRead ixData 1).toUInt64 +
          OrdOff.triggerPrice).toNat = (b.dataPtr 0).toNat + 256 + (byteArrayRead ixData 1).toNat * 80 + 24 := by
        have h24 : OrdOff.triggerPrice.toNat = 24 := rfl
        rw [u64_add_toNat_noWrap (by
          rw [hOrd, h24]
          omega), hOrd, h24, hSlotEq]
        omega
      have hFrame : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) := by
        intro x hx
        apply hFrameTrig x
        rintro (hSt | hIn)
        · exact hx (Or.inl hSt)
        · unfold inSpanNat at hIn
          exact hx (Or.inr ⟨by omega, by
            rw [hSz0']
            omega⟩)
      have rb := slot0_readback_of_frame b (by decide) hLive hNd0
        (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0) (by
          rw [hSz00]
          decide) hFrame
      let ctx' := (commitTx c (ctx :: mkt :: rest) sg post).acctOrEmpty (b.key ⟨0, by decide⟩)
      have hLook : (runLimitMatcher c pid (ctx :: mkt :: rest) sg ixData).accts ctx.key = some ctx' := by
        rw [runLimitMatcher, hChain]
        exact rb.lookup
      have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have hPres256 : ∀ x : Ptr, (b.dataPtr 0).toNat ≤ x.toNat → x.toNat < (b.dataPtr 0).toNat + 256 →
          post.mem x = b.sPre.mem x := by
        intro x hx1 hx2
        apply hFrameTrig x
        rintro (hSt | hIn)
        · omega
        · unfold inSpanNat at hIn
          omega
      have hHdr := slot0_book_hdr_pres b (by decide) hNd0 hSz00 rb hD88 (fun x hx1 hx2 => hPres256 x (by omega) hx2)
      have hPtrOp : ∀ off : UInt64, off.toNat < 80 →
          b.dataPtr 0 + UInt64.ofNat (256 + (byteArrayRead ixData 1).toNat * 80 + off.toNat) =
            orderPtrAt (dataPtr (b.slotPtr 0)) (byteArrayRead ixData 1).toUInt64 + off := by
        intro off hoff
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by
          rw [hOrd]
          omega), hOrd, hSlotEq]
        omega
      have hSlotEq8 : ∀ off : UInt64, off.toNat < 80 →
          b.sPre.readU8 (orderPtrAt (dataPtr (b.slotPtr 0)) (byteArrayRead ixData 1).toUInt64 + off) =
            byteArrayRead (c.acctOrEmpty ctx.key).data (256 + (byteArrayRead ixData 1).toNat * 80 + off.toNat) := by
        intro off hoff
        rw [← hPtrOp off hoff]
        exact sPre_readU8_data b hNd0 (by
          rw [hSz0']
          omega)
      have hSlotEq64 : ∀ off : UInt64, off.toNat + 8 ≤ 80 →
          b.sPre.readU64 (orderPtrAt (dataPtr (b.slotPtr 0)) (byteArrayRead ixData 1).toUInt64 + off) =
            byteArrayReadU64 (c.acctOrEmpty ctx.key).data (256 + (byteArrayRead ixData 1).toNat * 80 + off.toNat) := by
        intro off hoff
        rw [← hPtrOp off (by omega)]
        exact sPre_readU64_data b hNd0 (by
          rw [hSz0']
          omega)
      have hMktLast := sPre_readU64_u64 b hNd1 (off := MktOff.lastOracleSlot) (by
        rw [hMktSz']
        decide)
      have hMktStale := sPre_readU64_u64 b hNd1 (off := MktOff.maxStaleness) (by
        rw [hMktSz']
        decide)
      have hMktMid := sPre_readU64_u64 b hNd1 (off := MktOff.marketId) (by
        rw [hMktSz']
        decide)
      have hMktMark := sPre_readU64_u64 b hNd1 (off := MktOff.markPrice) (by
        rw [hMktSz']
        decide)
      have hPostWm : (readOrderSlot ctx'.data (byteArrayRead ixData 1).toNat).triggerPrice =
          post.readU64 (orderPtrAt (dataPtr (b.slotPtr 0))
            (byteArrayRead ixData 1).toUInt64 + OrdOff.triggerPrice) := by
        unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.triggerPrice, UInt64.reduceToNat]
        have hP := hPtrOp OrdOff.triggerPrice (by decide)
        dsimp only [OrdOff.triggerPrice, UInt64.reduceToNat] at hP
        rw [slotReadback_readU64 rb (by
          rw [hSz00]
          omega), hP]
      have hFresh1' : (Market.readBytes (c.acctOrEmpty mkt.key).data).lastOracleSlot ≤ c.slot := by
        change byteArrayReadU64 (b.acct 1).data MktOff.lastOracleSlot.toNat ≤ c.slot
        rw [← hMktLast]
        exact hFresh1
      have hFresh2' : c.slot - (Market.readBytes (c.acctOrEmpty mkt.key).data).lastOracleSlot ≤
          (Market.readBytes (c.acctOrEmpty mkt.key).data).maxStaleness := by
        change c.slot - byteArrayReadU64 (b.acct 1).data MktOff.lastOracleSlot.toNat ≤
          byteArrayReadU64 (b.acct 1).data MktOff.maxStaleness.toNat
        rw [← hMktLast, ← hMktStale]
        exact hFresh2
      have hAct0' : (readOrderSlot (c.acctOrEmpty ctx.key).data (byteArrayRead ixData 1).toNat).active ≠ 0 := by
        change byteArrayRead (c.acctOrEmpty ctx.key).data
          (256 + (byteArrayRead ixData 1).toNat * 80 + OrdOff.active.toNat) ≠ 0
        rw [← hSlotEq8 OrdOff.active (by decide)]
        exact hAct0
      have hType0' : (readOrderSlot (c.acctOrEmpty ctx.key).data (byteArrayRead ixData 1).toNat).orderType =
          OrdType.trailingStop := by
        change byteArrayRead (c.acctOrEmpty ctx.key).data
          (256 + (byteArrayRead ixData 1).toNat * 80 + OrdOff.orderType.toNat) = _
        rw [← hSlotEq8 OrdOff.orderType (by decide)]
        exact hType0
      have hMid0' : (readOrderSlot (c.acctOrEmpty ctx.key).data (byteArrayRead ixData 1).toNat).marketId =
          (Market.readBytes (c.acctOrEmpty mkt.key).data).marketId := by
        change byteArrayReadU64 (c.acctOrEmpty ctx.key).data
          (256 + (byteArrayRead ixData 1).toNat * 80 + OrdOff.marketId.toNat) =
          byteArrayReadU64 (b.acct 1).data MktOff.marketId.toNat
        rw [← hSlotEq64 OrdOff.marketId (by decide), ← hMktMid]
        exact hMid0
      have hFlg0' : ((readOrderSlot (c.acctOrEmpty ctx.key).data (byteArrayRead ixData 1).toNat).flags &&&
          OrdFlag.triggered) = 0 := by
        change (byteArrayRead (c.acctOrEmpty ctx.key).data
          (256 + (byteArrayRead ixData 1).toNat * 80 + OrdOff.flags.toNat) &&& OrdFlag.triggered) = 0
        rw [← hSlotEq8 OrdOff.flags (by decide)]
        exact hFlg0
      refine ⟨ctx, mkt, rest, ctx', rfl,
        hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0,
        hInfo0.2.2.2.2.1.symm.trans (hOwnP.trans b.lift_progId),
        (sPre_readU32_u64 b hNd0 (off := BookOff.magic) (by
          rw [hSz0']
          decide)).symm.trans hMag0,
        hIx2, hSlotNat,
        hInfo1.2.2.2.2.1.symm.trans
          (hMktOwn.trans (sPre_readPubkey_u64 b hNd0 (off := BookOff.percolatorProg) (by
            rw [hSz0']
            decide))),
        hMktSz,
        (sPre_readU32_u64 b hNd1 (off := MktOff.magic) (by
          rw [hMktSz']
          decide)).symm.trans hMktMag,
        (sPre_readPubkey_u64 b hNd1 (off := MktOff.dex) (by
          rw [hMktSz']
          decide)).symm.trans
          (hMktDex.trans (sPre_readPubkey_u64 b hNd0 (off := BookOff.dex) (by
            rw [hSz0']
            decide))),
        (sPre_readU8_u64 b hNd1 (off := MktOff.status) (by
          rw [hMktSz']
          decide)).symm.trans hMktSt,
        hFresh1', hFresh2', hAct0', hType0', hMid0', hFlg0',
        hLook, rb.owner_eq, ?_, hHdr.1, hHdr.2.1, hHdr.2.2.1, hHdr.2.2.2, ?_, ?_,
        fun k hNe => by
          rw [runLimitMatcher, hChain]
          exact commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrame hNe⟩
      · rw [readLimitBook, readMatcherReturn, slotReadback_readU32 rb (off := 0) (by
        rw [hSz00]
        decide)]
        have hM : post.readU32 (b.dataPtr 0 + 0) = b.sPre.readU32 (b.dataPtr 0 + 0) := by
          apply readU32_eq_of_mem_eq
          intro k hk
          have h0 : (b.dataPtr 0 + 0).toNat = (b.dataPtr 0).toNat := by simp
          have hX := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 0 + 0) (k := k) (by omega)
          exact hPres256 _ (by omega) (by omega)
        exact hM.trans hMag0
      · rw [hPostWm]
        have hMib : (readOrderSlot (c.acctOrEmpty ctx.key).data (byteArrayRead ixData 1).toNat).makerIsBuy =
            b.sPre.readU8 (orderPtrAt (dataPtr (b.slotPtr 0)) (byteArrayRead ixData 1).toUInt64 + OrdOff.makerIsBuy) :=
          (hSlotEq8 OrdOff.makerIsBuy (by decide)).symm
        have hOldWm : (readOrderSlot (c.acctOrEmpty ctx.key).data (byteArrayRead ixData 1).toNat).triggerPrice =
            b.sPre.readU64 (orderPtrAt (dataPtr (b.slotPtr 0))
              (byteArrayRead ixData 1).toUInt64 + OrdOff.triggerPrice) :=
          (hSlotEq64 OrdOff.triggerPrice (by decide)).symm
        have hMk : (Market.readBytes (c.acctOrEmpty mkt.key).data).markPrice =
            b.sPre.readU64 (dataPtr (b.slotPtr 1) + MktOff.markPrice) := hMktMark.symm
        rw [hMib, hOldWm, hMk]
        exact hWmMono
      · intro j hj hNe
        have hMO8 : MAX_ORDERS.toNat = 8 := rfl
        apply orderSlot_readback_eq b (by decide) hNd0 hSz00 rb hj hD88
        intro k hk
        apply hFrameTrig
        rintro (hSt | hIn)
        · have hX := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 0) (k := 256 + j * 80 + k) (by omega)
          omega
        · have hX := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 0) (k := 256 + j * 80 + k) (by omega)
          unfold inSpanNat at hIn
          omega

/-! ### 6. Promise L6: Rejection on Missing Auth / Paused / Bad Sysvar / Inactive Market / Unknown Op -/

theorem limitRejectsBadAuthOrPausedOrUnknown_proved : LimitRejectsBadAuthOrPausedOrUnknown := by
  intro c pid ms sg ixData hB hPos hBad
  cases hDisp : Percolator.LimitMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ixData pid) with
  | err e t => exact exec_err_result hDisp
  | ok _ post =>
    exfalso
    rw [limit_dispatch_eq hB hPos] at hDisp
    rcases hBad with ⟨hOp0, hNoSig⟩ | ⟨hOp134, hNoAuth⟩ | ⟨hOp2, hBadFill⟩ | ⟨hOp5, hInact⟩ | hGe6
    · rw [hOp0] at hDisp
      simp only [beq_self_eq_true, ↓reduceIte] at hDisp
      unfold handleInitBook at hDisp
      svm_symexec hDisp
      have hv := hB.valid_input pid
      obtain ⟨_, hLenS, hA0, hA1, _, _, _, _, hNd0', hNd1', _, _⟩ := hv.parseStrict4_ok hparse
      have hLen4 : 4 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
      cases ms with
      | nil => simp at hLen4
      | cons ctx r0 =>
        cases r0 with
        | nil => simp at hLen4
        | cons owner rest =>
          have hLen2 : 2 ≤ (ctx :: owner :: rest).length := by omega
          let b := mkBundle2 hB hLen2 hNd0' hNd1' (pid := pid)
          subst hA0 hA1
          have hSig0 : ctx.key ∈ sg := (b.slot_info (i := 0) rfl).2.2.2.2.2.2.2.1.mp hreq
          have hSig1 : owner.key ∈ sg := (b.slot_info (i := 1) rfl).2.2.2.2.2.2.2.1.mp hreq_1
          rcases hNoSig ctx owner rest rfl with h0 | h1
          · exact h0 hSig0
          · exact h1 hSig1
    · have hAuthContra : ∀ (hParse : ∃ ctx owner ix progId,
          Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
            .ok (ctx, owner, ix, progId) (serializeTx c ms sg ixData pid) ∧
          (serializeTx c ms sg ixData pid).readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
          (serializeTx c ms sg ixData pid).readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
          readPubkey (serializeTx c ms sg ixData pid) (keyPtr owner) =
            readPubkey (serializeTx c ms sg ixData pid) (dataPtr ctx + BookOff.owner)), False := by
        rintro ⟨ctxV, ownV, _, _, hP, hSig1, hLen0, hOwnM⟩
        have hv := hB.valid_input pid
        obtain ⟨_, hLenS, hA0, hA1, _, _, hNd0', hNd1'⟩ := hv.parseStrict2_ok hP
        have hLen2 : 2 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
        cases ms with
        | nil => simp at hLen2
        | cons ctx r0 =>
          cases r0 with
          | nil => simp at hLen2
          | cons owner rest =>
            let b := mkBundle2 hB hLen2 hNd0' hNd1' (pid := pid)
            subst hA0 hA1
            have hInfo0 := b.slot_info (i := 0) rfl
            have hInfo1 := b.slot_info (i := 1) rfl
            dsimp only [Fin.val_zero, Fin.val_one] at hInfo0 hInfo1
            have hSz0 : (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat := by
              have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hLen0)
              change (UInt64.ofNat (c.acctOrEmpty ctx.key).data.size).toNat = BookOff.size.toNat at hEq
              have hSm : (c.acctOrEmpty ctx.key).data.size < 2 ^ 64 := by
                have := hB.2.1 ctx (List.mem_cons_self ..)
                omega
              rw [u64_ofNat_small_toNat hSm] at hEq
              exact hEq
            have hSz0' : (b.acct 0).data.size = BookOff.size.toNat := hSz0
            have hS1 : owner.key ∈ sg := hInfo1.2.2.2.2.2.2.2.1.mp hSig1
            have hO1 : owner.key = (readLimitBook (c.acctOrEmpty ctx.key).data).owner :=
              hInfo1.2.2.2.1.symm.trans
                (hOwnM.trans (sPre_readPubkey_u64 b (i := 0) rfl (off := BookOff.owner) (by
                  rw [hSz0']
                  decide)))
            rcases hNoAuth ctx owner rest rfl with h0 | h1
            · exact h0 hS1
            · exact h1 hO1
      rcases hOp134 with hOp1 | hOp3 | hOp4
      · rw [hOp1] at hDisp
        simp only [beq_self_eq_true, ↓reduceIte] at hDisp
        unfold handlePlaceOrder at hDisp
        svm_symexec hDisp
        exact hAuthContra ⟨_, _, _, _, hparse, hreq_1, hreq_4, hreq_6⟩
      · rw [hOp3] at hDisp
        simp only [beq_self_eq_true, ↓reduceIte] at hDisp
        unfold handleCancelOrder at hDisp
        svm_symexec hDisp
        exact hAuthContra ⟨_, _, _, _, hparse, hreq_1, hreq_4, hreq_6⟩
      · rw [hOp4] at hDisp
        simp only [beq_self_eq_true, ↓reduceIte] at hDisp
        unfold handleCancelAll at hDisp
        svm_symexec hDisp
        exact hAuthContra ⟨_, _, _, _, hparse, hreq, hreq_3, hreq_5⟩
    · rw [hOp2] at hDisp
      simp only [beq_self_eq_true, ↓reduceIte] at hDisp
      unfold handleFillOrders at hDisp
      svm_symexec hDisp
      obtain ⟨_, _, hCall, _⟩ := step_bind hDisp
      have ⟨_, hSys⟩ := checkCaller_spec hCall
      have hv := hB.valid_input pid
      obtain ⟨_, hLenS, hA0, hA1, hA2, _, _, hNd0', hNd1', hNd2'⟩ := hv.parseStrict3_ok hparse
      have hLen3 : 3 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
      cases ms with
      | nil => simp at hLen3
      | cons ctx r0 =>
        cases r0 with
        | nil => simp at hLen3
        | cons sysvarIx r1 =>
          cases r1 with
          | nil => simp at hLen3
          | cons lpPfl rest =>
            let b := mkBundle3 hB hLen3 hNd0' hNd1' hNd2' (pid := pid)
            subst hA0 hA1 hA2
            have hInfo0 := b.slot_info (i := 0) rfl
            have hInfo1 := b.slot_info (i := 1) rfl
            dsimp only [Fin.val_zero, Fin.val_one] at hInfo0 hInfo1
            have hSz0 : (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat := by
              have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hreq_3)
              change (UInt64.ofNat (c.acctOrEmpty ctx.key).data.size).toNat = BookOff.size.toNat at hEq
              have hSm : (c.acctOrEmpty ctx.key).data.size < 2 ^ 64 := by
                have := hB.2.1 ctx (List.mem_cons_self ..)
                omega
              rw [u64_ofNat_small_toNat hSm] at hEq
              exact hEq
            have hSz0' : (b.acct 0).data.size = BookOff.size.toNat := hSz0
            have hPau0 : (readLimitBook (c.acctOrEmpty ctx.key).data).paused = 0 :=
              (sPre_readU8_u64 b (i := 0) rfl (off := BookOff.paused) (by
                rw [hSz0']
                decide)).symm.trans hreq_5
            have hSysK : sysvarIx.key = sysvarIxPubkey := hInfo1.2.2.2.1.symm.trans hSys
            rcases hBadFill ctx sysvarIx lpPfl rest rfl with h0 | h1
            · exact h0 hPau0
            · exact h1 hSysK
    · rw [hOp5] at hDisp
      simp only [beq_self_eq_true, ↓reduceIte] at hDisp
      have hSpLo : 41 ≤ (serializeTx c ms sg ixData pid).stackSp.toNat := by
        show 41 ≤ STACK_MEM_HI.toNat
        decide
      unfold handleCrankTrailing at hDisp
      svm_symexec hDisp
      have hv := hB.valid_input pid
      obtain ⟨_, hLenS, hA0, hA1, _, _, hNd0', hNd1'⟩ := hv.parseStrict2_ok hparse
      have hLen2 : 2 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
      cases ms with
      | nil => simp at hLen2
      | cons ctx r0 =>
        cases r0 with
        | nil => simp at hLen2
        | cons mkt rest =>
          let b := mkBundle2 hB hLen2 hNd0' hNd1' (pid := pid)
          subst hA0 hA1
          have hInfo1 := b.slot_info (i := 1) rfl
          dsimp only [Fin.val_one] at hInfo1
          have hSz1 : (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat := by
            have hEq := congrArg UInt64.toNat (hInfo1.2.2.2.2.2.2.1.symm.trans hreq_6)
            change (UInt64.ofNat (c.acctOrEmpty mkt.key).data.size).toNat = MktOff.size.toNat at hEq
            have hSm : (c.acctOrEmpty mkt.key).data.size < 2 ^ 64 := by
              have := hB.2.1 mkt (by simp)
              omega
            rw [u64_ofNat_small_toNat hSm] at hEq
            exact hEq
          have hSz1' : (b.acct 1).data.size = MktOff.size.toNat := hSz1
          have hSt : (Market.readBytes (c.acctOrEmpty mkt.key).data).status = STATUS_ACTIVE :=
            (sPre_readU8_u64 b (i := 1) rfl (off := MktOff.status) (by
              rw [hSz1']
              decide)).symm.trans hreq_9
          exact hInact ctx mkt rest rfl hSt
    · have hNe : ∀ k : UInt8, k.toNat < 6 → (byteArrayRead ixData 0 == k) = false := by
        intro k hk
        rw [beq_eq_false_iff_ne]
        intro h
        have := congrArg UInt8.toNat h
        omega
      simp only [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide),
        hNe 3 (by decide), hNe 4 (by decide), hNe 5 (by decide),
        Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hDisp
      cases hDisp

/-! ### 7. Master `Percolator.LimitMatcher` Bundle -/

theorem limitFillCallerAuthReturnAndFrameNV_proved :
    LimitFillCallerAuthReturnAndFrameNV :=
  limitFillCallerAuthReturnAndFrameNV_of_l3 limitFillCallerAuthReturnAndFrame_proved

theorem limitRejectsBadAuthOrPausedOrUnknownNV_proved :
    LimitRejectsBadAuthOrPausedOrUnknownNV :=
  limitRejectsBadAuthOrPausedOrUnknownNV_of_reject limitRejectsBadAuthOrPausedOrUnknown_proved

theorem limitMatcher_complete : LimitMatcherPromises :=
  ⟨limitInitPinsOwnerDexProgAndFrame_proved,
   limitInitPinsOwnerDexProgAndFrameNV_proved,
   limitPlaceOrderAuthValidationAndFrame_proved,
   limitPlaceOrderAuthValidationAndFrameNV_proved,
   limitFillCallerAuthReturnAndFrame_proved,
   limitFillCallerAuthReturnAndFrameNV_proved,
   limitCancelAuthClearsAndFrame_proved,
   limitCancelAuthClearsAndFrameNV_proved,
   limitCrankTrailingMonotoneAndFresh_proved,
   limitCrankTrailingMonotoneAndFreshNV_proved,
   limitRejectsBadAuthOrPausedOrUnknown_proved,
   limitRejectsBadAuthOrPausedOrUnknownNV_proved⟩

end Percolator.Matchers.Proofs
