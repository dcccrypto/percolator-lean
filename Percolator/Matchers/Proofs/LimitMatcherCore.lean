import Percolator.Matchers.Proofs.LimitMatcherFillL3
import Percolator.Matchers.Proofs.LimitMatcherNV

/-!
# Percolator.Matchers.Proofs.LimitMatcher

Complete universal security proofs for `Percolator.LimitMatcher` (Ops 0..5 + unknown opcodes),
discharging `LimitMatcherPromises` via fast `LimitMatcherSvm` lemmas + `AgaveTxBounds` lifts.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.DoStep
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

theorem slot0_book_hdr_pres {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ixData : ByteArray} {n : Nat}
    (b : TxSlotBundle c ms sg ixData pid n) (h0 : 0 < n) {post : SvmState}
    (hNd0 : b.nonDup ⟨0, h0⟩ = true)
    (hSz : (b.acct ⟨0, h0⟩).data.size = BookOff.size.toNat)
    (rb : SlotReadback b post ⟨0, h0⟩)
    (hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88)
    (hPres : ∀ x : Ptr, (b.dataPtr 0).toNat + 144 ≤ x.toNat →
      x.toNat < (b.dataPtr 0).toNat + 256 → post.mem x = b.sPre.mem x) :
    let ctx' := (commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)
    let c0 := readLimitBook (b.acct ⟨0, h0⟩).data
    let c' := readLimitBook ctx'.data
    c'.owner = c0.owner ∧ c'.percolatorProg = c0.percolatorProg ∧
    c'.dex = c0.dex ∧ c'.paused = c0.paused := by
  have hInfo0 := b.slot_info hNd0
  dsimp only [Fin.val_mk] at hInfo0
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hB896 : BookOff.size.toNat = 896 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hPk : ∀ off : UInt64, 144 ≤ off.toNat → off.toNat + 32 ≤ 256 →
      readPubkey post (b.dataPtr 0 + off) = readPubkey b.sPre (b.dataPtr 0 + off) := by
    intro off hLo hHi
    have hA : (b.dataPtr 0 + off).toNat = (b.dataPtr 0).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    apply readPubkey_eq_of_memEqRange (by omega)
    intro x hx
    have ⟨hx1, hx2⟩ : (b.dataPtr 0 + off).toNat ≤ x.toNat ∧
        x.toNat < (b.dataPtr 0 + off).toNat + 32 := hx
    exact hPres x (by omega) (by omega)
  refine ⟨
    (slotReadback_readPubkey_u64 rb (off := BookOff.owner) (by
      rw [hSz]
      decide)).trans
      ((hPk BookOff.owner (by decide) (by decide)).trans
        (sPre_readPubkey_u64 b hNd0 (off := BookOff.owner) (by
          rw [hSz]
          decide))),
    (slotReadback_readPubkey_u64 rb (off := BookOff.percolatorProg) (by
      rw [hSz]
      decide)).trans
      ((hPk BookOff.percolatorProg (by decide) (by decide)).trans
        (sPre_readPubkey_u64 b hNd0 (off := BookOff.percolatorProg) (by
          rw [hSz]
          decide))),
    (slotReadback_readPubkey_u64 rb (off := BookOff.dex) (by
      rw [hSz]
      decide)).trans
      ((hPk BookOff.dex (by decide) (by decide)).trans
        (sPre_readPubkey_u64 b hNd0 (off := BookOff.dex) (by
          rw [hSz]
          decide))),
    (slotReadback_readU8_u64 rb (off := BookOff.paused) (by
      rw [hSz]
      decide)).trans
      ((hPres (b.dataPtr 0 + BookOff.paused)
        (by
          have : BookOff.paused.toNat = 240 := rfl
          rw [u64_add_toNat_noWrap (by
            rw [this]
            omega), this]
          omega)
        (by
          have : BookOff.paused.toNat = 240 := rfl
          rw [u64_add_toNat_noWrap (by
            rw [this]
            omega), this]
          omega)).trans
        (sPre_readU8_u64 b hNd0 (off := BookOff.paused) (by
          rw [hSz]
          decide)))⟩

theorem orderSlot_readback_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ixData : ByteArray} {n : Nat}
    (b : TxSlotBundle c ms sg ixData pid n) (h0 : 0 < n) {post : SvmState}
    (hNd0 : b.nonDup ⟨0, h0⟩ = true)
    (hSz : (b.acct ⟨0, h0⟩).data.size = BookOff.size.toNat)
    (rb : SlotReadback b post ⟨0, h0⟩) {j : Nat} (hj : j < 8)
    (hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88)
    (hEq : ∀ k : Nat, k < 80 →
      post.mem (b.dataPtr 0 + UInt64.ofNat (256 + j * 80 + k)) =
        b.sPre.mem (b.dataPtr 0 + UInt64.ofNat (256 + j * 80 + k))) :
    readOrderSlot ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data j =
      readOrderSlot (b.acct ⟨0, h0⟩).data j := by
  have hInfo0 := b.slot_info hNd0
  dsimp only [Fin.val_mk] at hInfo0
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hB896 : BookOff.size.toNat = 896 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hU8 : ∀ off : Nat, off < 80 →
      byteArrayRead ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data (256 + j * 80 + off) =
        byteArrayRead (b.acct ⟨0, h0⟩).data (256 + j * 80 + off) := by
    intro off hoff
    rw [slotReadback_readU8 rb (by
      rw [hSz]
      omega)]
    exact (hEq off hoff).trans (sPre_readU8_data b hNd0 (by
      rw [hSz]
      omega))
  have hU64 : ∀ off : Nat, off + 8 ≤ 80 →
      byteArrayReadU64 ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data (256 + j * 80 + off) =
        byteArrayReadU64 (b.acct ⟨0, h0⟩).data (256 + j * 80 + off) := by
    intro off hoff
    rw [slotReadback_readU64 rb (by
      rw [hSz]
      omega)]
    have hR : post.readU64 (b.dataPtr 0 + UInt64.ofNat (256 + j * 80 + off)) =
        b.sPre.readU64 (b.dataPtr 0 + UInt64.ofNat (256 + j * 80 + off)) := by
      apply readU64_eq_of_mem_eq
      intro m hm
      rw [ptr_add_ofNat_add (by omega)]
      have hAdd : 256 + j * 80 + off + m = 256 + j * 80 + (off + m) := by omega
      rw [hAdd]
      exact hEq (off + m) (by omega)
    exact hR.trans (sPre_readU64_data b hNd0 (by
      rw [hSz]
      omega))
  unfold readOrderSlot
  dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.active, OrdOff.orderType,
    OrdOff.makerIsBuy, OrdOff.flags, OrdOff.ocoLink, OrdOff.marketId, OrdOff.limitPrice,
    OrdOff.triggerPrice, OrdOff.remainingQty, OrdOff.expirySlot, OrdOff.paramA,
    OrdOff.lastFillSlot, UInt64.reduceToNat]
  rw [hU8 0 (by decide), hU8 1 (by decide), hU8 2 (by decide), hU8 3 (by decide), hU8 4 (by decide),
      hU64 8 (by decide), hU64 16 (by decide), hU64 24 (by decide), hU64 32 (by decide),
      hU64 40 (by decide), hU64 48 (by decide), hU64 56 (by decide)]

/-! ### 1. Promise L1: `InitBook` (Op 0) -/

theorem limitInitPinsOwnerDexProgAndFrame_proved : LimitInitPinsOwnerDexProgAndFrame := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [limit_dispatch_eq hB hPos, hOp] at hDisp
  simp only [beq_self_eq_true, ↓reduceIte] at hDisp
  have hParse : ∃ ctx owner percProg dex ix progId,
      Input.parseStrict4 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
        .ok (ctx, owner, percProg, dex, ix, progId) (serializeTx c ms sg ixData pid) := by
    unfold handleInitBook at hDisp
    obtain ⟨⟨ctx, owner, percProg, dex, ix, progId⟩, s1, hp, _⟩ := step_bind hDisp
    exact ⟨ctx, owner, percProg, dex, ix, progId,
      by rwa [(Input.parseStrict4_sound _ _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
  obtain ⟨ctxV, ownV, progV, dexV, ixS, pidV, hParse⟩ := hParse
  have hv := hB.valid_input pid
  obtain ⟨_, hLenS, hA0, hA1, hA2, hA3, _, hPidEq, hNd0', hNd1', hNd2', hNd3'⟩ := hv.parseStrict4_ok hParse
  have hLen4 : 4 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
  cases ms with
  | nil => simp at hLen4
  | cons ctx r0 =>
    cases r0 with
    | nil => simp at hLen4
    | cons owner r1 =>
      cases r1 with
      | nil => simp at hLen4
      | cons percProg r2 =>
        cases r2 with
        | nil => simp at hLen4
        | cons dex rest =>
          let b := mkBundle4 hB hLen4 hNd0' hNd1' hNd2' hNd3' (pid := pid)
          have hNd0 : b.nonDup 0 = true := rfl
          have hNd1 : b.nonDup 1 = true := rfl
          have hNd2 : b.nonDup 2 = true := rfl
          have hNd3 : b.nonDup 3 = true := rfl
          change ctxV = b.slotPtr 0 at hA0
          change ownV = b.slotPtr 1 at hA1
          change progV = b.slotPtr 2 at hA2
          change dexV = b.slotPtr 3 at hA3
          have hInfo0 := b.slot_info hNd0
          have hInfo1 := b.slot_info hNd1
          have hInfo2 := b.slot_info hNd2
          have hInfo3 := b.slot_info hNd3
          dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hInfo0 hInfo1 hInfo2 hInfo3
          have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have hB896 : BookOff.size.toNat = 896 := rfl
          have hD88 : (dataPtr ctxV).toNat = ctxV.toNat + 88 := by
            rw [hA0]
            change (b.slotPtr 0 + 88).toNat = _
            rw [u64_add_toNat_noWrap (by
              rw [h88]
              omega), h88]
          have hSz0 : (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat := by
            unfold handleInitBook at hDisp
            svm_symexec hDisp
            cases hParse.symm.trans hparse
            rw [hA0] at hreq_4
            have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hreq_4)
            change (UInt64.ofNat (c.acctOrEmpty ctx.key).data.size).toNat = BookOff.size.toNat at hEq
            have hSm : (c.acctOrEmpty ctx.key).data.size < 2 ^ 64 := by
              have := hB.2.1 ctx (List.mem_cons_self ..)
              omega
            rw [u64_ofNat_small_toNat hSm] at hEq
            exact hEq
          have hSz0' : (b.acct 0).data.size = BookOff.size.toNat := hSz0
          have hSz00 : (b.acct ⟨0, by decide⟩).data.size = BookOff.size.toNat := hSz0
          have hKeyDisjOf : ∀ (j : Fin 4) (hj : (0 : Fin 4) ≠ j) (hNdJ : b.nonDup j = true),
              (keyPtr (b.slotPtr j)).toNat + 32 ≤ 2 ^ 64 ∧
              spansDisjoint (dataPtr (b.slotPtr 0)) BookOff.size (keyPtr (b.slotPtr j)) 32 := by
            intro j hj hNdJ
            have hInfoJ := b.slot_info hNdJ
            have hDisj := slotDisjoint (b := b) (i := 0) (j := j) hj hNd0 hNdJ
            unfold SlotDisjoint at hDisj
            dsimp only [Fin.val_zero] at hDisj
            have hKJ : (keyPtr (b.slotPtr j)).toNat = (b.slotPtr j).toNat + 8 := by
              change (b.slotPtr j + 8).toNat = _
              rw [u64_add_toNat_noWrap (by
                rw [h8]
                omega), h8]
            have hD0 : (dataPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 88 := by
              simpa [hA0] using hD88
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have hB896 : BookOff.size.toNat = 896 := rfl
            refine ⟨by omega, ?_⟩
            unfold spansDisjoint
            omega
          have ⟨hOwnFit, hOwnDisj⟩ := hKeyDisjOf 1 (by decide) hNd1
          have ⟨hProgFit, hProgDisj⟩ := hKeyDisjOf 2 (by decide) hNd2
          have ⟨hDexFit, hDexDisj⟩ := hKeyDisjOf 3 (by decide) hNd3
          change (keyPtr (b.slotPtr 1)).toNat + 32 ≤ 2 ^ 64 at hOwnFit
          change spansDisjoint (dataPtr (b.slotPtr 0)) BookOff.size (keyPtr (b.slotPtr 1)) 32 at hOwnDisj
          change (keyPtr (b.slotPtr 2)).toNat + 32 ≤ 2 ^ 64 at hProgFit
          change spansDisjoint (dataPtr (b.slotPtr 0)) BookOff.size (keyPtr (b.slotPtr 2)) 32 at hProgDisj
          change (keyPtr (b.slotPtr 3)).toNat + 32 ≤ 2 ^ 64 at hDexFit
          change spansDisjoint (dataPtr (b.slotPtr 0)) BookOff.size (keyPtr (b.slotPtr 3)) 32 at hDexDisj
          rw [← hA1] at hOwnFit hOwnDisj
          rw [← hA2] at hProgFit hProgDisj
          rw [← hA3] at hDexFit hDexDisj
          rw [← hA0] at hOwnDisj hProgDisj hDexDisj
          have hCtxFit : ctxV.toNat + 984 < 2 ^ 64 := by
            rw [hA0]
            omega
          obtain ⟨hSig0, hSig1, hWr0, hOwnP, _, hMag0, hDexOwn, hDexLen, hDexMag,
            hPMag, hPSt, hPOwn, hPProg, hPDex, hPPau, hPAct, hOut⟩ :=
            initBook_svm hParse hDisp hCtxFit hOwnFit hProgFit hDexFit hOwnDisj hProgDisj hDexDisj
          simp only [hA0, hA1, hA2, hA3, hPidEq] at hSig0 hSig1 hWr0 hOwnP hMag0 hDexOwn hDexLen hDexMag
          simp only [hA0, hA1, hA2, hA3] at hPMag hPSt hPOwn hPProg hPDex hPPau hPAct hOut
          have hDexSz : (c.acctOrEmpty dex.key).data.size = DexOff.size.toNat := by
            have hEq := congrArg UInt64.toNat (hInfo3.2.2.2.2.2.2.1.symm.trans hDexLen)
            change (UInt64.ofNat (c.acctOrEmpty dex.key).data.size).toNat = DexOff.size.toNat at hEq
            have hSm : (c.acctOrEmpty dex.key).data.size < 2 ^ 64 := by
              have := hB.2.1 dex (by simp)
              omega
            rw [u64_ofNat_small_toNat hSm] at hEq
            exact hEq
          have hDexSz' : (b.acct 3).data.size = DexOff.size.toNat := hDexSz
          have hFrame : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) :=
            fun x hx => hOut x (fun hIn => hx (Or.inr (by rwa [hSz0'])))
          have rb := slot0_readback_of_frame b (by decide) hLive hNd0
            (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0) (by
              rw [hSz00]
              decide) hFrame
          let ctx' := (commitTx c (ctx :: owner :: percProg :: dex :: rest) sg post).acctOrEmpty (b.key ⟨0, by decide⟩)
          have hLook :
              (runLimitMatcher c pid (ctx :: owner :: percProg :: dex :: rest) sg ixData).accts
                ctx.key = some ctx' := by
            rw [runLimitMatcher, hChain]
            exact rb.lookup
          refine ⟨ctx, owner, percProg, dex, rest, ctx', rfl,
            hInfo0.2.2.2.2.2.2.2.1.mp hSig0, hInfo1.2.2.2.2.2.2.2.1.mp hSig1,
            hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0,
            hInfo0.2.2.2.2.1.symm.trans (hOwnP.trans b.lift_progId),
            hSz0,
            (sPre_readU32_u64 b hNd0 (off := BookOff.magic) (by
              rw [hSz0']
              decide)).symm.trans hMag0,
            hInfo3.2.2.2.2.1.symm.trans (hDexOwn.trans hInfo2.2.2.2.1),
            hDexSz,
            (sPre_readU32_u64 b hNd3 (off := DexOff.magic) (by
              rw [hDexSz']
              decide)).symm.trans hDexMag,
            hLook, rb.owner_eq,
            (slotReadback_readU32 rb (off := 0) (by
              rw [hSz00]
              decide)).trans hPMag,
            (slotReadback_readU32 rb (off := 4) (by
              rw [hSz00]
              decide)).trans hPSt,
            (slotReadback_readPubkey_u64 rb (off := BookOff.owner) (by
              rw [hSz00]
              decide)).trans
              (hPOwn.trans hInfo1.2.2.2.1),
            (slotReadback_readPubkey_u64 rb (off := BookOff.percolatorProg) (by
              rw [hSz00]
              decide)).trans
              (hPProg.trans hInfo2.2.2.2.1),
            (slotReadback_readPubkey_u64 rb (off := BookOff.dex) (by
              rw [hSz00]
              decide)).trans
              (hPDex.trans hInfo3.2.2.2.1),
            (slotReadback_readU8_u64 rb (off := BookOff.paused) (by
              rw [hSz00]
              decide)).trans hPPau,
            ?_, fun k hNe => by
              rw [runLimitMatcher, hChain]
              exact commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrame hNe⟩
          intro i hi
          have hi8 : i < 8 := hi
          unfold readOrderSlot
          dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.active, UInt64.reduceToNat, Nat.add_zero]
          rw [slotReadback_readU8 rb (by
            rw [hSz00]
            omega)]
          have hD88' : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
            simpa [TxSlotBundle.dataPtr, ← hA0] using hD88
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
          exact hPAct (UInt64.ofNat i) (by
            rw [u64_ofNat_small_toNat (by omega)]
            exact hi8)

/-! ### 2. Promise L2: `PlaceOrder` (Op 1) -/

theorem limitPlaceOrderAuthValidationAndFrame_proved : LimitPlaceOrderAuthValidationAndFrame := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [limit_dispatch_eq hB hPos, hOp] at hDisp
  simp only [beq_self_eq_true, ↓reduceIte] at hDisp
  have hParse : ∃ ctx owner ix progId,
      Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
        .ok (ctx, owner, ix, progId) (serializeTx c ms sg ixData pid) := by
    unfold handlePlaceOrder at hDisp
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
      have hCtxFit : ctxV.toNat + 984 < 2 ^ 64 := by
        rw [hA0]
        omega
      obtain ⟨hSig1, hWr0, hOwnP, hLen0, hMag0, hOwnM, hIx54, hSlot8, hOtype, hMidPos, hRemPos, hLimLe,
        ⟨hPAct, hPOtype, hPMkBuy, hPFlEq, hPFlags, hPMid, hPLim, hPTrig, hPRem, hPExp, hPParam⟩, hOut⟩ :=
        placeOrder_svm hParse hDisp hCtxFit
      simp only [hA0, hA1, hIxEq, hProgEq] at hSig1 hWr0 hOwnP hLen0 hMag0 hOwnM hIx54 hSlot8 hOtype
      simp only [hA0, hIxEq] at hMidPos hRemPos hLimLe hPAct hPOtype hPMkBuy hPFlEq hPFlags
      simp only [hA0, hIxEq] at hPMid hPLim hPTrig hPRem hPExp hPParam hOut
      rw [ixLen_toNat_of_bounds hB] at hIx54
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
      have hB2 := ixByte_u64 hB (pid := pid) (off := 2) (by
        show 2 < _
        omega)
      change _ = byteArrayRead ixData 2 at hB2
      have hB3 := ixByte_u64 hB (pid := pid) (off := 3) (by
        show 3 < _
        omega)
      change _ = byteArrayRead ixData 3 at hB3
      have hB4 := ixByte_u64 hB (pid := pid) (off := 4) (by
        show 4 < _
        omega)
      change _ = byteArrayRead ixData 4 at hB4
      have hU6 := ixU64_u64 hB (pid := pid) (off := 6) (by
        show 6 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 6 at hU6
      have hU14 := ixU64_u64 hB (pid := pid) (off := 14) (by
        show 14 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 14 at hU14
      have hU22 := ixU64_u64 hB (pid := pid) (off := 22) (by
        show 22 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 22 at hU22
      have hU30 := ixU64_u64 hB (pid := pid) (off := 30) (by
        show 30 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 30 at hU30
      have hU38 := ixU64_u64 hB (pid := pid) (off := 38) (by
        show 38 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 38 at hU38
      have hU46 := ixU64_u64 hB (pid := pid) (off := 46) (by
        show 46 + 8 ≤ _
        omega)
      change _ = byteArrayReadU64 ixData 46 at hU46
      rw [hB1] at hSlot8 hPAct hPOtype hPMkBuy hPFlEq hPFlags hPMid hPLim hPTrig hPRem hPExp hPParam
      rw [hB2] at hOtype hPOtype
      rw [hB3] at hPMkBuy
      rw [hB4] at hPFlEq
      rw [hU6] at hMidPos hPMid
      rw [hU14] at hLimLe hPLim
      rw [hU22] at hPTrig
      rw [hU30] at hRemPos hPRem
      rw [hU38] at hPExp
      rw [hU46] at hPParam
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
        change (b.slotPtr 0 + 88).toNat = _
        rw [u64_add_toNat_noWrap (by
          rw [h88]
          omega), h88]
      have h256 : (256 : UInt64).toNat = 256 := rfl
      have hB896 : BookOff.size.toNat = 896 := rfl
      have hD0 : (dataPtr (b.slotPtr 0)).toNat = (b.dataPtr 0).toNat := rfl
      have hD256 : (dataPtr (b.slotPtr 0) + 256).toNat = (b.dataPtr 0).toNat + 256 := by
        change (b.dataPtr 0 + 256).toNat = _
        rw [u64_add_toNat_noWrap (by
          rw [h256]
          omega), h256]
      have hFrame : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) := by
        intro x hx
        apply hOut x
        intro hIn
        unfold inSpanNat at hIn
        exact hx (Or.inr ⟨by omega, by
          rw [hSz0']
          omega⟩)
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
      have hSlotNat : (byteArrayRead ixData 1).toNat < 8 := by rwa [← hSlotEq]
      have hPtrOp : ∀ off : UInt64, off.toNat < 80 →
          b.dataPtr 0 + UInt64.ofNat (256 + (byteArrayRead ixData 1).toNat * 80 + off.toNat) =
            orderPtrAt (dataPtr (b.slotPtr 0)) (byteArrayRead ixData 1).toUInt64 + off := by
        intro off hoff
        apply UInt64.toNat_inj.mp
        have hOrd := orderPtrAt_toNat (d := dataPtr (b.slotPtr 0)) (slotIdx := (byteArrayRead ixData 1).toUInt64)
          (by omega) hSlot8
        rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by
          rw [hOrd]
          omega), hOrd, hSlotEq]
        omega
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
        hIx54, hSlotNat, hOtype, hMidPos, hRemPos, hLimLe, hLook, rb.owner_eq,
        ?_, hHdr.1, hHdr.2.1, hHdr.2.2.1, hHdr.2.2.2,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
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
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.active, UInt64.reduceToNat, Nat.add_zero]
        rw [slotReadback_readU8 rb (by
          rw [hSz00]
          omega)]
        simpa [OrdOff.active] using (congrArg post.readU8 (hPtrOp OrdOff.active (by decide))).trans hPAct
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.orderType, UInt64.reduceToNat]
        rw [slotReadback_readU8 rb (by
          rw [hSz00]
          omega)]
        exact (congrArg post.readU8 (hPtrOp OrdOff.orderType (by decide))).trans hPOtype
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.makerIsBuy, UInt64.reduceToNat]
        rw [slotReadback_readU8 rb (by
          rw [hSz00]
          omega)]
        exact (congrArg post.readU8 (hPtrOp OrdOff.makerIsBuy (by decide))).trans hPMkBuy
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.flags, UInt64.reduceToNat]
        rw [slotReadback_readU8 rb (by
          rw [hSz00]
          omega)]
        exact (congrArg post.readU8 (hPtrOp OrdOff.flags (by decide))).trans hPFlEq
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.flags, UInt64.reduceToNat]
        rw [slotReadback_readU8 rb (by
          rw [hSz00]
          omega)]
        have hP := hPtrOp OrdOff.flags (by decide)
        dsimp only [OrdOff.flags, UInt64.reduceToNat] at hP
        rw [hP]
        exact hPFlags
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.marketId, UInt64.reduceToNat]
        rw [slotReadback_readU64 rb (by
          rw [hSz00]
          omega)]
        exact (congrArg post.readU64 (hPtrOp OrdOff.marketId (by decide))).trans hPMid
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.limitPrice, UInt64.reduceToNat]
        rw [slotReadback_readU64 rb (by
          rw [hSz00]
          omega)]
        exact (congrArg post.readU64 (hPtrOp OrdOff.limitPrice (by decide))).trans hPLim
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.triggerPrice, UInt64.reduceToNat]
        rw [slotReadback_readU64 rb (by
          rw [hSz00]
          omega)]
        exact (congrArg post.readU64 (hPtrOp OrdOff.triggerPrice (by decide))).trans hPTrig
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.remainingQty, UInt64.reduceToNat]
        rw [slotReadback_readU64 rb (by
          rw [hSz00]
          omega)]
        exact (congrArg post.readU64 (hPtrOp OrdOff.remainingQty (by decide))).trans hPRem
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.expirySlot, UInt64.reduceToNat]
        rw [slotReadback_readU64 rb (by
          rw [hSz00]
          omega)]
        exact (congrArg post.readU64 (hPtrOp OrdOff.expirySlot (by decide))).trans hPExp
      · unfold readOrderSlot
        dsimp only [BookOff.ordersBase, BookOff.orderStride, OrdOff.paramA, UInt64.reduceToNat]
        rw [slotReadback_readU64 rb (by
          rw [hSz00]
          omega)]
        exact (congrArg post.readU64 (hPtrOp OrdOff.paramA (by decide))).trans hPParam

private theorem slot_dataPtr_noWrap {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {k : Fin n} (hNd : b.nonDup k = true) :
    (b.dataPtr k.val).toNat + (b.acct k).data.size < 2 ^ 64 := by
  have hk : k.val < b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact Nat.lt_of_lt_of_le k.isLt b.hLen
  have hNdS : (b.specs[k.val]'hk).isDup = false := b.hNonDup k hNd
  have hSlot := b.validInput.slotsValid k.val hk
  unfold ValidAccSlot at hSlot
  simp only [hNdS, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hB1 := (accStride_bounds (b.specs[k.val]'hk).dataLen hSlot.2.2.2.2.2.2.2.2).1
  have hStr : (b.specs[k.val]'hk).stride =
      ((b.specs[k.val]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hNdS]
  have hP := b.validInput.accPtr_toNat (Nat.le_of_lt hk)
  have hTot := accOffsetNat_add_stride_le_total hk
  have hNW := b.validInput.noWrap
  have hInfo := b.slot_info hNd
  have hDL : (b.specs[k.val]'hk).dataLen.toNat = (b.acct k).data.size := by
    have hEq := congrArg UInt64.toNat (hSlot.2.2.2.2.2.2.2.1.symm.trans hInfo.2.2.2.2.2.2.1)
    have hSm := b.hB.2.1 (ms[k.val]'(Nat.lt_of_lt_of_le k.isLt b.hLen)) (List.getElem_mem ..)
    change _ = (UInt64.ofNat (b.acct k).data.size).toNat at hEq
    rw [u64_ofNat_small_toNat (by omega)] at hEq
    exact hEq
  have hStrN : (b.specs[k.val]'hk).stride.toNat =
      (((b.specs[k.val]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat :=
    congrArg UInt64.toNat hStr
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD : (b.dataPtr k.val).toNat = (accPtr ACC_MEM_LO b.specs k.val).toNat + 88 := by
    change (accPtr ACC_MEM_LO b.specs k.val + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [hP, h88]
      omega), h88]
  omega

/-! ### 3. Promise L3: `FillOrders` (Op 2) -/

theorem limitFillCallerAuthReturnAndFrame_proved : LimitFillCallerAuthReturnAndFrame := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [limit_dispatch_eq hB hPos, hOp] at hDisp
  simp only [beq_self_eq_true, ↓reduceIte] at hDisp
  have hParse : ∃ ctx sysvarIx lpPfl ix progId,
      Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
        .ok (ctx, sysvarIx, lpPfl, ix, progId) (serializeTx c ms sg ixData pid) := by
    unfold handleFillOrders at hDisp
    obtain ⟨⟨ctx, sysvarIx, lpPfl, ix, progId⟩, s1, hp, _⟩ := step_bind hDisp
    exact ⟨ctx, sysvarIx, lpPfl, ix, progId,
      by rwa [(Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
  obtain ⟨ctxV, sysV, lpV, ixS, progV, hParse⟩ := hParse
  have hv := hB.valid_input pid
  obtain ⟨_, hLenS, hA0, hA1, hA2, hIxEq, hProgEq, hNd0', hNd1', hNd2'⟩ := hv.parseStrict3_ok hParse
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
        have hNd0 : b.nonDup 0 = true := rfl
        have hNd1 : b.nonDup 1 = true := rfl
        have hNd2 : b.nonDup 2 = true := rfl
        change ctxV = b.slotPtr 0 at hA0
        change sysV = b.slotPtr 1 at hA1
        change lpV = b.slotPtr 2 at hA2
        have hInfo0 := b.slot_info hNd0
        have hInfo1 := b.slot_info hNd1
        have hInfo2 := b.slot_info hNd2
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hInfo0 hInfo1 hInfo2
        have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hB896 : BookOff.size.toNat = 896 := rfl
        have hSz0 : (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat := by
          unfold handleFillOrders at hDisp
          svm_symexec hDisp
          cases hParse.symm.trans hparse
          rw [hA0] at hreq_3
          have hEq := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hreq_3)
          change (UInt64.ofNat (c.acctOrEmpty ctx.key).data.size).toNat = BookOff.size.toNat at hEq
          have hSm : (c.acctOrEmpty ctx.key).data.size < 2 ^ 64 := by
            have := hB.2.1 ctx (List.mem_cons_self ..)
            omega
          rw [u64_ofNat_small_toNat hSm] at hEq
          exact hEq
        have hSz0' : (b.acct 0).data.size = BookOff.size.toNat := hSz0
        have hSz00 : (b.acct ⟨0, by decide⟩).data.size = BookOff.size.toNat := hSz0
        have hIxSpan := ixPtr_span_of_bounds hB
        have hIxDisj : (dataPtr ctxV).toNat + 896 ≤ ixS.ptr.toNat := by
          rw [hA0, hIxEq]
          dsimp only
          have hEnd := slot0_end_le_ixPtr b (by decide) hNd0
          rw [hSz00] at hEnd
          exact hEnd
        have hSpLo : 1536 ≤ (serializeTx c (ctx :: sysvarIx :: lpPfl :: rest) sg ixData pid).stackSp.toNat := by
          show 1536 ≤ STACK_MEM_HI.toNat
          decide
        have hBooks := fillOrders_books_svm hParse hDisp (by
            rw [hA0]
            omega) (by
            rw [hA0]
            exact hInfo0.1)
            (by
              rw [hIxEq]
              exact hIxSpan.1)
            (by
              rw [hIxEq]
              dsimp only
              rw [ixLen_toNat_of_bounds hB]
              omega)
            hIxDisj hSpLo (Nat.le_refl _)
        obtain ⟨hWr0, hOwnP, _, hMag0, hPau0, hLpOwn, hLpLen, hLpMag, hLpDex, hLpOwner, hLpCtx, hSysKey,
          hK1, hK8, hKFits, hPMag, hPSt, hPSeq, hLegs, hPres144, hFrame896⟩ :=
          fillOrders_svm hParse hDisp (by
            rw [hA0]
            omega) (by
            rw [hA0]
            exact hInfo0.1)
            (by
              rw [hIxEq]
              exact hIxSpan.1)
            (by
              rw [hIxEq]
              dsimp only
              rw [ixLen_toNat_of_bounds hB]
              omega)
            hIxDisj hSpLo (Nat.le_refl _)
        simp only [hA0, hA2, hProgEq] at hWr0 hOwnP hMag0 hPau0 hLpOwn hLpLen hLpMag
        simp only [hA0, hA1, hA2, hIxEq] at hLpDex hLpOwner hLpCtx hSysKey hK1 hK8 hKFits
        simp only [hA0, hIxEq] at hPMag hPSt hPSeq hLegs hPres144 hFrame896
        rw [ixLen_toNat_of_bounds hB] at hKFits
        have hLpSz : (c.acctOrEmpty lpPfl.key).data.size = PflOff.size.toNat := by
          have hEq := congrArg UInt64.toNat (hInfo2.2.2.2.2.2.2.1.symm.trans hLpLen)
          change (UInt64.ofNat (c.acctOrEmpty lpPfl.key).data.size).toNat = PflOff.size.toNat at hEq
          have hSm : (c.acctOrEmpty lpPfl.key).data.size < 2 ^ 64 := by
            have := hB.2.1 lpPfl (by simp)
            omega
          rw [u64_ofNat_small_toNat hSm] at hEq
          exact hEq
        have hLpSz' : (b.acct 2).data.size = PflOff.size.toNat := hLpSz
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
          exact hFrame896
        have rb := slot0_readback_of_frame b (by decide) hLive hNd0
          (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0) (by
            rw [hSz00]
            decide) hFrame
        let ctx' := (commitTx c (ctx :: sysvarIx :: lpPfl :: rest) sg post).acctOrEmpty (b.key ⟨0, by decide⟩)
        have hLook :
            (runLimitMatcher c pid (ctx :: sysvarIx :: lpPfl :: rest) sg ixData).accts ctx.key =
              some ctx' := by
          rw [runLimitMatcher, hChain]
          exact rb.lookup
        have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
          change (b.slotPtr 0 + 88).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h88]
            omega), h88]
        have hHdr := slot0_book_hdr_pres b (by decide) hNd0 hSz00 rb hD88 hPres144
        have hKeq : (byteArrayRead ixData 1).toUInt64.toNat = (byteArrayRead ixData 1).toNat := rfl
        simp only [hA0, hA1, hA2, hIxEq] at hBooks
        obtain ⟨hB1', hB2', hB3', hB4', hB5', hB6', hB7', hB8', hB9', hB10', hB11', hB12', hB13',
          hSlotInv, slotOf, hLegMakers, hFillLe, hSumEq, hOcoLe, hProv⟩ := hBooks
        rw [hB1] at hLegMakers hFillLe hSumEq hOcoLe hProv
        have hSysAuth := sysvarCaller_of_svm b (by decide) (by decide) (by decide) hNd0 hNd1 hNd2 hSz00
          (by
            have hS1 : (b.acct ⟨1, by decide⟩).data.size = (c.acctOrEmpty sysvarIx.key).data.size := rfl
            have := hB.2.1 sysvarIx (by simp)
            omega)
          (slot_dataPtr_noWrap b (k := ⟨1, by decide⟩) hNd1)
          ⟨hB1', hB2', hB3', hB4', hB5', hB6', hB7', hB8', hB9', hB10', hB11', hB12', hB13'⟩
        have ⟨hBookInv, hSlotRB⟩ := limitFillBook_readback b (by decide) hNd0 hSz00
          (by omega) rb (k := (byteArrayRead ixData 1).toNat) (by omega) slotOf hSlotInv
          (by
            rw [hKeq] at hFillLe
            exact hFillLe)
          (by
            rw [hKeq] at hSumEq
            exact hSumEq)
          (by
            rw [hKeq] at hOcoLe
            exact hOcoLe)
          (by
            rw [hKeq] at hProv
            exact hProv)
        refine ⟨ctx, sysvarIx, lpPfl, rest, ctx', slotOf, rfl,
          hInfo0.2.2.2.2.2.2.2.2.1.mp hWr0,
          hInfo0.2.2.2.2.1.symm.trans (hOwnP.trans b.lift_progId),
          (sPre_readU32_u64 b hNd0 (off := BookOff.magic) (by
            rw [hSz0']
            decide)).symm.trans hMag0,
          (sPre_readU8_u64 b hNd0 (off := BookOff.paused) (by
            rw [hSz0']
            decide)).symm.trans hPau0,
          hInfo2.2.2.2.2.1.symm.trans
            (hLpOwn.trans (sPre_readPubkey_u64 b hNd0 (off := BookOff.percolatorProg) (by
              rw [hSz0']
              decide))),
          hLpSz,
          (sPre_readU32_u64 b hNd2 (off := PflOff.magic) (by
            rw [hLpSz']
            decide)).symm.trans hLpMag,
          (sPre_readPubkey_u64 b hNd2 (off := PflOff.dex) (by
            rw [hLpSz']
            decide)).symm.trans
            (hLpDex.trans (sPre_readPubkey_u64 b hNd0 (off := BookOff.dex) (by
              rw [hSz0']
              decide))),
          (sPre_readPubkey_u64 b hNd2 (off := PflOff.owner) (by
            rw [hLpSz']
            decide)).symm.trans
            (hLpOwner.trans (sPre_readPubkey_u64 b hNd0 (off := BookOff.owner) (by
              rw [hSz0']
              decide))),
          (sPre_readPubkey_u64 b hNd2 (off := PflOff.matcherCtx) (by
            rw [hLpSz']
            decide)).symm.trans
            (hLpCtx.trans hInfo0.2.2.2.1),
          hInfo1.2.2.2.1.symm.trans hSysKey,
          hSysAuth,
          by omega, by
            have : MAX_LEGS.toNat = 8 := rfl
            omega, by omega, hLook, rb.owner_eq,
          by
            dsimp only [readLimitBook, readMatcherReturn]
            rw [slotReadback_readU32 rb (off := 0) (by
              rw [hSz00]
              decide),
                slotReadback_readU32 rb (off := 4) (by
                  rw [hSz00]
                  decide),
                slotReadback_readU64 rb (off := 8) (by
                  rw [hSz00]
                  decide)]
            change MatcherReturnView.mk (post.readU32 (b.dataPtr 0 + BookOff.magic))
              (post.readU32 (b.dataPtr 0 + BookOff.status))
              (post.readU64 (b.dataPtr 0 + BookOff.seq)) = _
            change post.readU32 (b.dataPtr 0 + BookOff.magic) = _ at hPMag
            change post.readU32 (b.dataPtr 0 + BookOff.status) = _ at hPSt
            change post.readU64 (b.dataPtr 0 + BookOff.seq) = _ at hPSeq
            rw [hPMag, hPSt, hPSeq],
          ?_, hBookInv, hHdr.1, hHdr.2.1, hHdr.2.2.1, hHdr.2.2.2,
          fun k hNe => by
            rw [runLimitMatcher, hChain]
            exact commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrame hNe⟩
        intro j hj
        have hj8 : j < 8 := Nat.lt_of_lt_of_le hj (by omega)
        have hO : 32 + j * 48 + 48 ≤ ixData.size := by
          have h1 := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hj)
          rw [Nat.succ_mul] at h1
          omega
        have hLeg := hLegs (UInt64.ofNat j) (UInt64.lt_iff_toNat_lt.mpr (by
          rw [u64_ofNat_small_toNat (by omega), hKeq]
          exact hj))
        have hIxOff : afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 +
            32 + UInt64.ofNat j * 48 =
            afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 +
            UInt64.ofNat (32 + j * 48) := by
          apply UInt64.toNat_inj.mp
          have h48 : (48 : UInt64).toNat = 48 := rfl
          have h32n : (32 : UInt64).toNat = 32 := rfl
          have hMul : (UInt64.ofNat j * 48).toNat = j * 48 := by
            rw [MathAuto.toNat_mul_eq (by
              rw [u64_ofNat_small_toNat (by omega), h48]
              omega),
                u64_ofNat_small_toNat (by omega)]
            rfl
          have h32 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 + 32).toNat =
              (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8).toNat + 32 := by
            rw [u64_add_toNat_noWrap (by
              rw [h32n]
              omega), h32n]
          rw [u64_add_toNat_noWrap (by
            rw [h32, hMul]
            omega), h32, hMul,
              u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        have hQ1 : b.dataPtr 0 + UInt64.ofNat (16 + j * 16) =
            b.dataPtr 0 + (BookOff.quotesBase + UInt64.ofNat j * 16) := by
          apply UInt64.toNat_inj.mp
          have h16 : (16 : UInt64).toNat = 16 := rfl
          have hMul : (UInt64.ofNat j * 16).toNat = j * 16 := by
            rw [MathAuto.toNat_mul_eq (by
              rw [u64_ofNat_small_toNat (by omega), h16]
              omega),
                u64_ofNat_small_toNat (by omega)]
            rfl
          have hP : (BookOff.quotesBase + UInt64.ofNat j * 16).toNat = 16 + j * 16 := by
            have hB : BookOff.quotesBase.toNat = 16 := rfl
            rw [u64_add_toNat_noWrap (by
              rw [hB, hMul]
              omega), hB, hMul]
          rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by
            rw [hP]
            omega), hP]
        have hQ2 : b.dataPtr 0 + UInt64.ofNat (16 + j * 16 + 8) =
            b.dataPtr 0 + ((BookOff.quotesBase + UInt64.ofNat j * 16) + 8) := by
          apply UInt64.toNat_inj.mp
          have h16 : (16 : UInt64).toNat = 16 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hMul : (UInt64.ofNat j * 16).toNat = j * 16 := by
            rw [MathAuto.toNat_mul_eq (by
              rw [u64_ofNat_small_toNat (by omega), h16]
              omega),
                u64_ofNat_small_toNat (by omega)]
            rfl
          have hP1 : (BookOff.quotesBase + UInt64.ofNat j * 16).toNat = 16 + j * 16 := by
            have hB : BookOff.quotesBase.toNat = 16 := rfl
            rw [u64_add_toNat_noWrap (by
              rw [hB, hMul]
              omega), hB, hMul]
          have hP : ((BookOff.quotesBase + UInt64.ofNat j * 16) + 8).toNat = 16 + j * 16 + 8 := by
            rw [u64_add_toNat_noWrap (by
              rw [hP1, h8]
              omega), hP1, h8]
          rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by
            rw [hP]
            omega), hP]
        have hExecEq : readQuotePrice ctx'.data j =
            post.readU64 (dataPtr (b.slotPtr 0) + (BookOff.quotesBase + UInt64.ofNat j * 16)) := by
          rw [readQuotePrice, slotReadback_readU64 rb (by
            rw [hSz00]
            omega), hQ1]
          rfl
        have hFillEq : readQuoteQty ctx'.data j =
            post.readU64 (dataPtr (b.slotPtr 0) + ((BookOff.quotesBase + UInt64.ofNat j * 16) + 8)) := by
          rw [readQuoteQty, slotReadback_readU64 rb (by
            rw [hSz00]
            omega), hQ2]
          rfl
        have hIxStep : ∀ (off : UInt64), off.toNat ≤ 40 →
            afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 +
              UInt64.ofNat (32 + j * 48) + off =
            afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 +
              UInt64.ofNat (32 + j * 48 + off.toNat) := by
          intro off hoff
          apply UInt64.toNat_inj.mp
          have hA : (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 +
              UInt64.ofNat (32 + j * 48)).toNat =
              (afterAccsPtr ACC_MEM_LO
                (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8).toNat + (32 + j * 48) :=
            u64_add_ofNat_toNat_noWrap (by omega)
          rw [u64_add_toNat_noWrap (by
            rw [hA]
            omega), hA, u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        have hMaker := hLegMakers (UInt64.ofNat j) (UInt64.lt_iff_toNat_lt.mpr (by
          rw [u64_ofNat_small_toNat (by omega), hKeq]
          exact hj))
        unfold LimitFillLegBound
        dsimp only at hLeg hMaker ⊢
        rw [hIxOff, hIxStep 1 (by decide), hIxStep 16 (by decide),
            hIxStep 24 (by decide), hIxStep 32 (by decide)] at hLeg
        rw [hIxOff, hIxStep 1 (by decide), hIxStep 8 (by decide)] at hMaker
        dsimp only [UInt64.reduceToNat] at hLeg hMaker
        simp only [ixByte_of_bounds hB (pid := pid) (off := 32 + j * 48) (by omega),
            ixByte_of_bounds hB (pid := pid) (off := 32 + j * 48 + 1) (by omega),
            ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 16) (by omega),
            ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 24) (by omega),
            ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 32) (by omega)] at hLeg
        simp only [ixByte_of_bounds hB (pid := pid) (off := 32 + j * 48) (by omega),
            ixByte_of_bounds hB (pid := pid) (off := 32 + j * 48 + 1) (by omega),
            ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 8) (by omega)] at hMaker
        rw [hExecEq, hFillEq]
        obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := hLeg
        obtain ⟨hm8, hMAct, hMMid, hMSide, hMFLe, hMML, hMLat, hMElig⟩ := hMaker
        have hJNat : (UInt64.ofNat j).toNat = j := u64_ofNat_small_toNat (by omega)
        rw [hJNat] at hm8 hMAct hMMid hMSide hMFLe hMML hMLat
        obtain ⟨sA, sO, sM, sFl0, sId, sLp, sTp, sRm0, sEx, sPa, sLs, sRm', sFl'⟩ := hSlotRB (slotOf j) hm8
        have hA0Eq : b.acct ⟨0, by decide⟩ = c.acctOrEmpty ctx.key := rfl
        have hCtxEq : (commitTx c (ctx :: sysvarIx :: lpPfl :: rest) sg post).acctOrEmpty
            (b.key ⟨0, by decide⟩) = ctx' := rfl
        rw [hA0Eq] at sA sO sM sFl0 sId sLp sTp sRm0 sEx sPa sLs
        rw [hCtxEq] at sRm' sFl'
        refine ⟨l1, l2, l3, l4, l5, l6, l7, l8, hm8, ?_⟩
        rw [sA, sO, sM, sFl0, sId, sLp, sTp, sRm0, sEx, sPa, sLs, sRm', sFl']
        refine ⟨hMAct, hMMid, hMSide, hMFLe, hMML, hMLat, ?_⟩
        unfold BatchLegElig at hMElig
        dsimp only at hMElig
        rw [hJNat] at hMElig
        have hIxCur : (serializeTx c (ctx :: sysvarIx :: lpPfl :: rest) sg ixData pid).readU64
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 + 16) =
            byteArrayReadU64 ixData 16 := by
          have h := ixU64_u64 hB (pid := pid) (off := 16) (by
            show 16 + 8 ≤ _
            omega)
          simpa only [UInt64.reduceToNat] using h
        rw [hIxCur, hIxOff, hIxStep 2 (by decide), hIxStep 24 (by decide),
            hIxStep 32 (by decide), hIxStep 40 (by decide)] at hMElig
        dsimp only [UInt64.reduceToNat] at hMElig
        simp only [ixByte_of_bounds hB (pid := pid) (off := 32 + j * 48) (by omega),
            ixByte_of_bounds hB (pid := pid) (off := 32 + j * 48 + 2) (by omega),
            ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 24) (by omega),
            ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 32) (by omega),
            ixU64_of_bounds hB (pid := pid) (off := 32 + j * 48 + 40) (by omega)] at hMElig
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hMElig
        refine ⟨e1, e2, e3, e4, e5, ?_, e7, e8, ?_, ?_⟩
        · intro hF
          obtain ⟨hNonTw, hTw⟩ := e6 hF
          refine ⟨fun hNe => ?_, hTw⟩
          obtain ⟨hZ, hU⟩ := hNonTw hNe
          exact ⟨hZ, fun j' hj' => hU j' (Nat.zero_le _) hj'⟩
        · intro hOt
          obtain ⟨hTrNz, hTrig⟩ := e9 hOt
          refine ⟨hTrNz, ?_⟩
          rcases hTrig with hLat0 | ⟨j', _, hj'Le, hj'Sl, hFire⟩
          · exact Or.inl hLat0
          · right
            refine ⟨j', hj'Le, hj'Sl, ?_⟩
            have hj'Lt : j' < (byteArrayRead ixData 1).toNat := Nat.lt_of_le_of_lt hj'Le hj
            have hO' : 32 + j' * 48 + 48 ≤ ixData.size := by
              have h1 := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hj'Lt)
              rw [Nat.succ_mul] at h1
              omega
            have hMarkPtr :
                afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 +
                  32 + UInt64.ofNat j' * 48 + 32 =
                afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 +
                  UInt64.ofNat (32 + j' * 48 + 32) := by
              apply UInt64.toNat_inj.mp
              have h48 : (48 : UInt64).toNat = 48 := rfl
              have h32n : (32 : UInt64).toNat = 32 := rfl
              have hMul : (UInt64.ofNat j' * 48).toNat = j' * 48 := by
                rw [MathAuto.toNat_mul_eq (by
                  rw [u64_ofNat_small_toNat (by omega), h48]
                  omega),
                    u64_ofNat_small_toNat (by omega)]
                rfl
              have h32 :
                  (afterAccsPtr ACC_MEM_LO
                    (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 + 32).toNat =
                  (afterAccsPtr ACC_MEM_LO
                    (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8).toNat + 32 := by
                rw [u64_add_toNat_noWrap (by
                  rw [h32n]
                  omega), h32n]
              have hBase : (afterAccsPtr ACC_MEM_LO
                  (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 +
                  32 + UInt64.ofNat j' * 48).toNat =
                  (afterAccsPtr ACC_MEM_LO
                    (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8).toNat +
                    (32 + j' * 48) := by
                rw [u64_add_toNat_noWrap (by
                  rw [h32, hMul]
                  omega), h32, hMul]
                omega
              rw [u64_add_toNat_noWrap (by
                rw [hBase, h32n]
                omega), hBase, h32n, u64_add_ofNat_toNat_noWrap (by omega)]
              omega
            have hMP' :
                (serializeTx c (ctx :: sysvarIx :: lpPfl :: rest) sg ixData pid).readU64
                  (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: sysvarIx :: lpPfl :: rest) sg) + 8 +
                    32 + UInt64.ofNat j' * 48 + 32) =
                byteArrayReadU64 ixData (32 + j' * 48 + 32) := by
              rw [hMarkPtr]
              exact ixU64_of_bounds hB (pid := pid) (off := 32 + j' * 48 + 32) (by omega)
            rw [hMP'] at hFire
            unfold orderTriggerFired
            dsimp only
            rw [sO, sM, sTp, sPa]
            exact hFire
        · intro hTw
          obtain ⟨t1, t2, t3, t4⟩ := e10 hTw
          exact ⟨t1, t2, t3, fun hInt hCur j' hj' => t4 hInt hCur j' (Nat.zero_le _) hj'⟩

end Percolator.Matchers.Proofs
