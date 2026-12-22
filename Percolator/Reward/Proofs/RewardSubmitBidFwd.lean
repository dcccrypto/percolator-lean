import Percolator.Reward.Proofs.RewardSubmitBidPrep

/-!
# Percolator.Reward.Proofs.RewardSubmitBidFwd

Core-free symbolic forward execution of REAL compiled `RewardModule.dispatch` Op 2 (`SubmitBid`)
on a fresh uninitialized `BidReceipt` (`bidMagic = 0`), proving `rewardOk = true`.

Combined with `submitBid_ledger_step` (`RewardLedgerBid.lean`), this yields the full post-state
field readbacks and 4-account frame for any fresh-receipt `SubmitBid` step in a reachable trace.
ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

/-- Symbolic forward execution of `RewardModule.dispatch` Op 2 (`SubmitBid`) on a fresh
    (`bidMagic = 0`) `BidReceipt`, proving `rewardOk = true`. -/
theorem submitBid_fresh_ok {c : Chain} {pid cfgKey epKey recKey bidderKey srcKey escKey tMintKey : Pubkey}
    {cfg0 ep0 rec0 src0 esc0 tm0 : ChainAcct} {amount : UInt64}
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hMs : ms = [
      { key := cfgKey, isWritable := false },
      { key := epKey, isWritable := true },
      { key := recKey, isWritable := true },
      { key := bidderKey, isWritable := false },
      { key := srcKey, isWritable := true },
      { key := escKey, isWritable := true },
      { key := tMintKey, isWritable := false },
      { key := splTokenProgId, isWritable := false }])
    (hSg : sg = [bidderKey, recKey])
    (hIxLen : ix.size = 9)
    (hIxOp : byteArrayRead ix 0 = 2)
    (hIxAmt : byteArrayReadU64 ix 1 = amount)
    (hAmtPos : 0 < amount)
    (S : LocalTxSetup c ms sg ix pid)
    (hLkCfg : c.accts cfgKey = some cfg0) (hLkEp : c.accts epKey = some ep0)
    (hLkRec : c.accts recKey = some rec0) (hLkSrc : c.accts srcKey = some src0)
    (hLkEsc : c.accts escKey = some esc0) (hLkTm : c.accts tMintKey = some tm0)
    (hSrcEx : src0.executable = false) (hEscEx : esc0.executable = false)
    (hCfgOwn : cfg0.owner = pid) (hCfgSz : cfg0.data.size = 408)
    (hCfgMag : rewMagic cfg0.data = MAGIC_REWARD)
    (hActPos : 0 < rewActiveQuote cfg0.data)
    (hActEp : rewActiveEpochAcc cfg0.data = epKey)
    (hCfgEsc : rewTargetEscrow cfg0.data = escKey)
    (hCfgTm : rewTargetMint cfg0.data = tMintKey)
    (hCfgTok : rewTargetTokProg cfg0.data = splTokenProgId)
    (hEpOwn : ep0.owner = pid) (hEpSz : ep0.data.size = 112)
    (hEpMag : epMagic ep0.data = MAGIC_EPOCH) (hEpCfg : epCfg ep0.data = cfgKey)
    (hEpSet0 : epSettled ep0.data = 0) (hSlotLt : c.slot < epEndSlot ep0.data)
    (hRecOwn : rec0.owner = pid) (hRecSz : rec0.data.size = 120) (hRecMag0 : bidMagic rec0.data = 0)
    (hSpl : SplTransferFacts src0 tm0 esc0 tMintKey bidderKey amount (rewTargetDecimals cfg0.data))
    (hTotNw : (epTotalBids ep0.data).toNat + amount.toNat < 2 ^ 64)
    (hTotVbNw : (epTotalBids ep0.data).toNat + amount.toNat + (epVirtBids ep0.data).toNat < 2 ^ 64) :
    rewardOk c pid ms sg ix = true := by
  have hIxRd0 : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = byteArrayReadU64 ix 1 :=
    ixSlice_readU64_at1 S hIxLen
  subst hMs hSg
  have hLen8 : ([
      { key := cfgKey, isWritable := false }, { key := epKey, isWritable := true },
      { key := recKey, isWritable := true }, { key := bidderKey, isWritable := false },
      { key := srcKey, isWritable := true }, { key := escKey, isWritable := true },
      { key := tMintKey, isWritable := false },
      { key := splTokenProgId, isWritable := false }] : List TxAccMeta).length = 8 := rfl
  have hD := dispatch_eq_handler S (by omega)
  rw [hIxOp] at hD
  have hDispEq : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre =
      handleSubmitBid ACC_MEM_LO S.slots.sPre := by
    have h0 : ¬ ((2 : UInt8) == 0) = true := by decide
    have h1 : ¬ ((2 : UInt8) == 1) = true := by decide
    have h2 : ((2 : UInt8) == 2) = true := by decide
    dsimp only at hD
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] at hD
    exact hD
  apply rewardOk_iff_ok.mpr
  change ∃ sPost, Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost
  rw [hDispEq]
  have hAc0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkCfg
  have hAc1 : S.slots.acct ⟨1, by omega⟩ = ep0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkEp
  have hAc2 : S.slots.acct ⟨2, by omega⟩ = rec0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkRec
  have hAc4 : S.slots.acct ⟨4, by omega⟩ = src0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkSrc
  have hAc5 : S.slots.acct ⟨5, by omega⟩ = esc0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkEsc
  have hAc6 : S.slots.acct ⟨6, by omega⟩ = tm0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkTm
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408 := hAc0 ▸ hCfgSz
  have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := hAc1 ▸ hEpSz
  have hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120 := hAc2 ▸ hRecSz
  have hSz4 : (S.slots.acct ⟨4, by omega⟩).data.size = 165 := hAc4 ▸ hSpl.srcSize
  have hSz5 : (S.slots.acct ⟨5, by omega⟩).data.size = 165 := hAc5 ▸ hSpl.dstSize
  have hSz6 : (S.slots.acct ⟨6, by omega⟩).data.size = 82 := hAc6 ▸ hSpl.mintSize
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hI4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  have hI5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
  have hI6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
  have hI7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  dsimp only at hI0 hI1 hI2 hI3 hI4 hI5 hI6 hI7
  have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨sSlot, hGetSl, hPlSl, hFrSl, hSlSp⟩ := fwd_getSlot_plain S.slots.sPre rfl
  obtain ⟨_, _, hPlSlEq⟩ := hPlSl
  have hSlAbv (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) : sSlot.mem x = S.slots.sPre.mem x :=
    hFrSl x (by
      rintro (hLt | hF)
      · omega
      · exact hF)
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hDisj2 (k : Nat) (hk : k < 8) (hne : k ≠ 2) (off : UInt64) (hoff : off.toNat + 32 ≤ 120) :
      spansDisjoint (dataPtr (S.slots.slotPtr 2) + off) 32 (keyPtr (S.slots.slotPtr k)) 32 := by
    have hIk := S.slots.slot_info (S.nonDup ⟨k, by omega⟩)
    dsimp only at hIk
    have hKk : (keyPtr (S.slots.slotPtr k)).toNat = (S.slots.slotPtr k).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hOff := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (b := off) (by
      rw [hSz2] at hI2
      omega)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hNot := fun x (hA : inSpanNat (dataPtr (S.slots.slotPtr 2) + off) 32 x)
        (hB : inSpanNat (keyPtr (S.slots.slotPtr k)) 32 x) =>
      slot_inSlotFull_disjoint S (i := 2) (j := k) (by omega) (by omega) hne.symm (x := x)
        (by
          unfold inSpanNat at hA
          unfold inSlotFull inSpanNat
          rw [hSz2]
          omega)
        (by
          unfold inSpanNat at hB
          unfold inSlotFull inSpanNat
          omega)
    unfold spansDisjoint
    by_cases hLt : (dataPtr (S.slots.slotPtr 2) + off).toNat ≤ (keyPtr (S.slots.slotPtr k)).toNat
    · left
      exact Classical.byContradiction fun hGt =>
        hNot (keyPtr (S.slots.slotPtr k)) (by
          unfold inSpanNat
          omega) (by
          unfold inSpanNat
          omega)
    · right
      exact Classical.byContradiction fun hGt =>
        hNot (dataPtr (S.slots.slotPtr 2) + off) (by
          unfold inSpanNat
          omega) (by
          unfold inSpanNat
          omega)
  obtain ⟨mRec, hRecInit, hFrRec, hRecAmt0⟩ := fresh_rec_init_step (S.slots.slotPtr 0)
    (S.slots.slotPtr 1) (S.slots.slotPtr 2) (S.slots.slotPtr 3) (epEpochId ep0.data) sSlot
    (by
      rw [hSz2] at hI2
      omega)
    (by
      have hK0 : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      omega)
    (by
      have hK1 : (keyPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      omega)
    (by
      have hK3 : (keyPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      omega)
    (hDisj2 0 (by decide) (by decide) BidOff.cfg (by decide))
    (hDisj2 1 (by decide) (by decide) BidOff.epochAcc (by decide))
    (hDisj2 3 (by decide) (by decide) BidOff.bidder (by decide))
  let sRec : SvmState := { sSlot with mem := mRec }
  have hFrameRec : MemStackOr S.slots.sPre sRec (inSpan (dataPtr (S.slots.slotPtr 2)) 120) := by
    intro x hx
    have hNot2 : ¬ inSpanNat (dataPtr (S.slots.slotPtr 2)) 120 x := fun hIn =>
      hx (Or.inr (by
        unfold inSpanNat at hIn
        unfold inSpan
        have : (120 : UInt64).toNat = 120 := rfl
        omega))
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun hLt => hx (Or.inl hLt)
    exact (hFrRec x hNot2).trans (hFrSl x (by
      rintro (hLt | hF)
      · exact hNotSt hLt
      · exact hF))
  have hRecSlotEq {j : Nat} (hj : j < 8) (hne2 : j ≠ 2) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x →
        sRec.mem x = S.slots.sPre.mem x := fun x hx => by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
    dsimp only at hIj
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSlotFull inSpanNat at hx
      omega
    exact hFrameRec x (by
      rintro (hSt | hIn2)
      · omega
      · exact slot_inSlotFull_disjoint S (by omega) (by omega) hne2 hx (by
          unfold inSpan at hIn2
          unfold inSlotFull inSpanNat
          rw [hSz2]
          have : (120 : UInt64).toNat = 120 := rfl
          omega))
  have hCleanWin (j : Fin 8) (hne2 : j.val ≠ 2) (w : UInt64)
      (hw : w.toNat ≤ 88 + (S.slots.acct ⟨j.val, by omega⟩).data.size) :
      AccMemUnchanged sRec S.slots.sPre (S.slots.slotPtr j.val) w := fun x hx =>
    hRecSlotEq j.isLt hne2 x (by
      unfold inSpan at hx
      unfold inSlotFull inSpanNat
      omega)
  have hRecAvoidHdr : ∀ x, inSpan (dataPtr (S.slots.slotPtr 2)) 120 x →
      ¬ CpiCallerFrame.CallerHeaderByte ACC_MEM_LO S.slots.specs x := fun x hx =>
    CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots S.slots
      ⟨⟨2, by omega⟩, List.mem_singleton_self _, S.nonDup ⟨2, by omega⟩, by
        unfold inSpan at hx
        unfold inSpanNat
        dsimp only
        rw [hSz2]
        have : (120 : UInt64).toNat = 120 := rfl
        have hDP2 : S.slots.dataPtr 2 = dataPtr (S.slots.slotPtr 2) := rfl
        rw [hDP2]
        exact ⟨by omega, by omega⟩⟩
  have hRecSlotOk (j : Fin 8) (m : Bool)
      (hEx : (!m || !(S.slots.acct ⟨j.val, by omega⟩).executable) = true) :
      AgaveAuto.CallerSlotConsistent sRec (S.slots.slotPtr j.val) m :=
    (CpiCallerTransport.callerSlotCert_of_serialized S.slots (S.nonDup ⟨j.val, by omega⟩) hEx).of_memStackOr
      (by
        change sSlot.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens
        rw [hPlSlEq])
      hFrameRec hRecAvoidHdr
  have hDist4653 : [(⟨4, by omega⟩ : Fin ([
      { key := cfgKey, isWritable := false }, { key := epKey, isWritable := true },
      { key := recKey, isWritable := true }, { key := bidderKey, isWritable := false },
      { key := srcKey, isWritable := true }, { key := escKey, isWritable := true },
      { key := tMintKey, isWritable := false },
      { key := splTokenProgId, isWritable := false }] : List TxAccMeta).length),
      ⟨6, by omega⟩, ⟨5, by omega⟩, ⟨3, by omega⟩].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 6),
      Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 5),
      Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 3)⟩,
      ⟨Fin.ne_of_val_ne (by decide : (6 : Nat) ≠ 5),
      Fin.ne_of_val_ne (by decide : (6 : Nat) ≠ 3)⟩,
      Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 3)⟩
  have hTr0 := S.transferInputs (tok := ⟨7, by omega⟩) (src := ⟨4, by omega⟩)
    (mint := ⟨6, by omega⟩) (dst := ⟨5, by omega⟩) (auth := ⟨3, by omega⟩)
    hDist4653
    (by
      change metaIsWritable _ srcKey = true
      simp [metaIsWritable])
    (by
      change metaIsWritable _ escKey = true
      simp [metaIsWritable])
    hAc4 hAc6 hAc5 hSpl
  have hTrGen : ConstructiveAuto.TransferInputsGeneral sRec (S.slots.slotPtr 7) (S.slots.slotPtr 4)
      (S.slots.slotPtr 6) (S.slots.slotPtr 5) (S.slots.slotPtr 3) amount (rewTargetDecimals cfg0.data) :=
    SplTransport.transfer_after_writes
      (hTr0.toGeneral
        (submitBid_slot_disjoint S hLen8 4 6 (by decide) (by decide) (by decide) 253 170 (by
          rw [hSz4]
          decide) (by
          rw [hSz6]
          decide))
        (submitBid_slot_disjoint S hLen8 5 6 (by decide) (by decide) (by decide) 253 170 (by
          rw [hSz5]
          decide) (by
          rw [hSz6]
          decide)))
      (by
        change sSlot.cpiHandler = _
        rw [hPlSlEq])
      (by
        change sSlot.txDataAllocated = _
        rw [hPlSlEq])
      (by
        change sSlot.callerSlotPrivileges = _
        rw [hPlSlEq])
      (by
        change sSlot.linkedCalleeProgs = _
        rw [hPlSlEq])
      (fun h => absurd h (by
        change (sSlot.cpiBaselineMem).isSome = true at h
        rw [hPlSlEq] at h
        simp [TxSlotBundle.sPre, serializeTx] at h))
      (hRecSlotOk ⟨4, by decide⟩ true (by
        rw [hAc4, hSrcEx]
        rfl))
      (hRecSlotOk ⟨6, by decide⟩ false rfl)
      (hRecSlotOk ⟨5, by decide⟩ true (by
        rw [hAc5, hEscEx]
        rfl))
      (hRecSlotOk ⟨3, by decide⟩ false rfl)
      (hCleanWin ⟨7, by decide⟩ (by decide) 88 (by
        have : (88 : UInt64).toNat = 88 := rfl
        omega))
      (hCleanWin ⟨4, by decide⟩ (by decide) 253 (by
        rw [hSz4]
        decide))
      (hCleanWin ⟨6, by decide⟩ (by decide) 170 (by
        rw [hSz6]
        decide))
      (hCleanWin ⟨5, by decide⟩ (by decide) 253 (by
        rw [hSz5]
        decide))
      (hCleanWin ⟨3, by decide⟩ (by decide) 88 (by
        have : (88 : UInt64).toNat = 88 := rfl
        omega))
  have hTrRec : ConstructiveAuto.TransferInputs sRec (S.slots.slotPtr 7) (S.slots.slotPtr 4)
      (S.slots.slotPtr 6) (S.slots.slotPtr 5) (S.slots.slotPtr 3) amount (rewTargetDecimals cfg0.data) :=
    submitBid_transfer_inputs_of_general S hLen8 hTr0 hTrGen (fun hj hne2 x hx => hRecSlotEq hj hne2 x hx)
  have hRoomRec : StackRoom sRec 377 := by
    have hStVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
    change StackRoom { sSlot with mem := mRec } 377
    unfold StackRoom
    dsimp only
    omega
  have hAuthSg : SplTokenSpecs.accCallerSigner sRec (S.slots.slotPtr 3) = true := by
    have hEq : SplTokenSpecs.accCallerSigner sRec (S.slots.slotPtr 3) =
        SplTokenSpecs.accCallerSigner S.slots.sPre (S.slots.slotPtr 3) := by
      unfold SplTokenSpecs.accCallerSigner
      have h1 : (S.slots.slotPtr 3 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 3).toNat + 1 :=
        u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
      have hM : sRec.mem (S.slots.slotPtr 3 + ABI.accIsSignerOffset) =
          S.slots.sPre.mem (S.slots.slotPtr 3 + ABI.accIsSignerOffset) :=
        hRecSlotEq (j := 3) (by decide) (by decide) _ (by
          unfold inSlotFull inSpanNat
          omega)
      have hPriv : sRec.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by
        change sSlot.callerSlotPrivileges = _
        rw [hPlSlEq]
      rw [hPriv, hM]
    rw [hEq]
    exact (accCallerSigner_iff_mem_signers c _ [bidderKey, recKey] ix pid S.bounds rfl (j := 3)
      (by omega) (S.slots.hNonDup ⟨3, by omega⟩ (S.nonDup ⟨3, by omega⟩))).mpr (by simp)
  obtain ⟨sCpi, hXferOk, hXferPost⟩ :=
    ConstructiveAuto.tokenTransferChecked_exec_ok hTrRec hRoomRec hAuthSg
  have hSlotReadU64 {j : Nat} (hj : j < 8) (hne2 : j ≠ 2) (o : UInt64)
      (ho : o.toNat + 8 ≤ (S.slots.acct ⟨j, by omega⟩).data.size) :
      sRec.readU64 (dataPtr (S.slots.slotPtr j) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr j) + o) := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
    dsimp only at hIj
    have hDj : (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr j)) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hRecSlotEq hj hne2 x (by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
  have hPre5 : sRec.readU64 (dataPtr (S.slots.slotPtr 5) + 64) = esc0.splAmount := by
    rw [hSlotReadU64 (by decide) (by decide) 64 (by
      rw [hSz5]
      decide)]
    have h1 := (S.facts 5 (by omega)).readU64 64 (by
      rw [hSz5]
      decide)
    rw [hAc5] at h1
    exact h1
  have hPost5 : sCpi.readU64 (dataPtr (S.slots.slotPtr 5) + 64) = esc0.splAmount + amount := by
    have hD := hXferPost.destBalance
    unfold splBalance at hD
    rw [show SPL_TOKEN_AMOUNT_OFF = 64 from rfl, hPre5] at hD
    exact hD
  have hSubOk : checkedSub64 (esc0.splAmount + amount) esc0.splAmount Err.arithmeticOverflow sCpi =
      .ok amount sCpi := by
    have hNw := hSpl.credit
    have hGe : esc0.splAmount ≤ esc0.splAmount + amount := UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap hNw]
      omega)
    have hEq : esc0.splAmount + amount - esc0.splAmount = amount := by
      apply UInt64.toNat_inj.mp
      rw [u64_sub_toNat_noWrap hGe, u64_add_toNat_noWrap hNw]
      omega
    simpa [hEq] using checkedSub64_succeeds (esc0.splAmount + amount) esc0.splAmount
      Err.arithmeticOverflow sCpi hGe
  have hCpiSlot {j : Nat} (hj : j < 8) (hne4 : j ≠ 4) (hne5 : j ≠ 5) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x →
        sCpi.mem x = sRec.mem x := fun x hx => by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
    dsimp only at hIj
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSlotFull inSpanNat at hx
      omega
    apply hXferPost.memory x
    rintro (hSt | h4 | h5)
    · omega
    · exact slot_inSlotFull_disjoint S (by omega) (by omega) hne4 hx (by
        have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have h64 : (dataPtr (S.slots.slotPtr 4) + 64).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
        unfold inSpan at h4
        unfold inSlotFull inSpanNat
        rw [hSz4]
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
    · exact slot_inSlotFull_disjoint S (by omega) (by omega) hne5 hx (by
        have hD5 : (dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have h64 : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
        unfold inSpan at h5
        unfold inSlotFull inSpanNat
        rw [hSz5]
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
  have hCpiU64 {j : Nat} (hj : j < 8) (hne4 : j ≠ 4) (hne5 : j ≠ 5) (o : UInt64)
      (ho : o.toNat + 8 ≤ (S.slots.acct ⟨j, by omega⟩).data.size) :
      sCpi.readU64 (dataPtr (S.slots.slotPtr j) + o) =
        sRec.readU64 (dataPtr (S.slots.slotPtr j) + o) := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
    dsimp only at hIj
    have hDj : (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr j)) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hCpiSlot hj hne4 hne5 x (by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
  have hCpiTot : sCpi.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) = epTotalBids ep0.data := by
    rw [hCpiU64 (by decide) (by decide) (by decide) EpochOff.totalBids (by
        rw [hSz1]
        decide),
      hSlotReadU64 (by decide) (by decide) EpochOff.totalBids (by
        rw [hSz1]
        decide)]
    have h1 := (S.facts 1 (by omega)).readU64 EpochOff.totalBids (by
      rw [hSz1]
      decide)
    rw [hAc1] at h1
    exact h1
  have hCpiVb : sCpi.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) = epVirtBids ep0.data := by
    rw [hCpiU64 (by decide) (by decide) (by decide) EpochOff.virtBids (by
        rw [hSz1]
        decide),
      hSlotReadU64 (by decide) (by decide) EpochOff.virtBids (by
        rw [hSz1]
        decide)]
    have h1 := (S.facts 1 (by omega)).readU64 EpochOff.virtBids (by
      rw [hSz1]
      decide)
    rw [hAc1] at h1
    exact h1
  have hCpiRecAmt : sCpi.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount) = 0 := by
    rw [hCpiU64 (by decide) (by decide) (by decide) BidOff.amount (by
      rw [hSz2]
      decide)]
    exact hRecAmt0
  have hSlU8 {p : Ptr} (hp : ACC_MEM_LO.toNat ≤ p.toNat) : sSlot.readU8 p = S.slots.sPre.readU8 p := hSlAbv p hp
  have hSlU32 {p : Ptr} (h1 : ACC_MEM_LO.toNat ≤ p.toNat) (h2 : p.toNat + 4 ≤ 2 ^ 64) :
      sSlot.readU32 p = S.slots.sPre.readU32 p :=
    readU32_eq_of_memEqRange h2 fun x hx => hSlAbv x (by
      unfold inSpan at hx
      omega)
  have hSlU64 {p : Ptr} (h1 : ACC_MEM_LO.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ 2 ^ 64) :
      sSlot.readU64 p = S.slots.sPre.readU64 p :=
    readU64_eq_of_memEqRange h2 fun x hx => hSlAbv x (by
      unfold inSpan at hx
      omega)
  have hSlPk {p : Ptr} (h1 : ACC_MEM_LO.toNat ≤ p.toNat) (h2 : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey sSlot p = readPubkey S.slots.sPre p :=
    readPubkey_eq_of_mem_agree h2 fun x hx => hSlAbv x (by
      unfold inSpanNat at hx
      omega)
  have hB2 : ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size + 32 < 2 ^ 64 :=
    S.bounds.2.2
  have hAft : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs := by
    unfold afterAccsPtr
    exact (S.bounds.valid_input pid).accPtr_toNat (k := S.slots.specs.length) (Nat.le_refl _)
  have hIxPtrNat : (TxBuilderAuto.ixSlice S.slots).ptr.toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 := by
    change (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat = _
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), hAft, h8]
  have hPidNat : S.slots.progIdPtr.toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size := by
    change ((TxBuilderAuto.ixSlice S.slots).ptr + UInt64.ofNat ix.size).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by omega), hIxPtrNat]
  have hIxAmtRd : sSlot.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = amount := by
    have hO1 : ((TxBuilderAuto.ixSlice S.slots).ptr + 1).toNat = (TxBuilderAuto.ixSlice S.slots).ptr.toNat + 1 :=
      u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
    rw [hSlU64 (by omega) (by omega)]
    exact hIxRd0.trans hIxAmt
  have hRecDec : sRec.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.targetDecimals) = rewTargetDecimals cfg0.data := by
    have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hO : (dataPtr (S.slots.slotPtr 0) + 7).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 7 :=
      u64_add_ofNat_toNat_noWrap (k := 7) (by
        rw [hSz0] at hI0
        omega)
    have hM : sRec.mem (dataPtr (S.slots.slotPtr 0) + RewOff.targetDecimals) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + RewOff.targetDecimals) :=
      hRecSlotEq (j := 0) (by decide) (by decide) _ (by
        unfold inSlotFull inSpanNat
        rw [hSz0, show RewOff.targetDecimals = 7 from rfl]
        omega)
    have h1 := (S.facts 0 (by omega)).readU8 RewOff.targetDecimals (by
      rw [hSz0]
      decide)
    rw [hAc0] at h1
    exact hM.trans h1
  have hSlDL (j : Nat) (hj : j < 8) :
      AccountView.dataLen (S.slots.slotPtr j) sSlot =
        .ok (UInt64.ofNat (S.slots.acct ⟨j, by omega⟩).data.size) sSlot := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
    dsimp only at hIj
    have hO : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    change SvmStep.ok (sSlot.readU64 _) _ = _
    rw [hSlU64 (by omega) (by omega), (S.facts j (by omega)).dataLen]
  have hSlCfgPk (o : UInt64) (ho : o.toNat + 32 ≤ 408) :
      readPubkey sSlot (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadPubkey cfg0.data o.toNat := by
    have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by
      rw [hSz0] at hI0
      omega)
    rw [hSlPk (by omega) (by omega)]
    have h1 := (S.facts 0 (by omega)).readPubkey o (by
      rw [hSz0]
      exact ho)
    rw [hAc0] at h1
    exact h1
  have hSlKey (j : Nat) (hj : j < 8) :
      readPubkey sSlot (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, by omega⟩ := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
    dsimp only at hIj
    have hK : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact (hSlPk (by omega) (by omega)).trans (S.facts j (by omega)).key
  have hSlOwn (j : Nat) (hj : j < 8) :
      readPubkey sSlot (ownerPtr (S.slots.slotPtr j)) = (S.slots.acct ⟨j, by omega⟩).owner := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
    dsimp only at hIj
    have hO : (ownerPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    exact (hSlPk (by omega) (by omega)).trans (S.facts j (by omega)).owner
  have hSlPid : readPubkey sSlot S.slots.progIdPtr = pid :=
    (hSlPk (by omega) (by omega)).trans (serializeTx_progId_eq c _ [bidderKey, recKey] ix pid S.bounds)
  have hNe45 : S.slots.key ⟨4, by omega⟩ ≠ S.slots.key ⟨5, by omega⟩ :=
    S.key_ne (i := ⟨4, by omega⟩) (j := ⟨5, by omega⟩) (by
      intro hF
      have hV := congrArg Fin.val hF
      dsimp only at hV
      omega)
  unfold handleSubmitBid
  rw [bind_ok (TxForward.fwd_parseIxOnly S.slots).run]
  dsimp only
  have hIxLenEq : (TxBuilderAuto.ixSlice S.slots).len = 9 := by
    change UInt64.ofNat ix.size = 9
    rw [hIxLen]
    rfl
  rw [hIxLenEq,
    bind_ok (require_succeeds _ _ _ (by
      rw [hLen8]
      decide)),
    bind_ok (TxForward.fwd_nextCursor S.slots (i := 0) (by omega)).run,
    bind_ok (TxForward.fwd_nextCursor S.slots (i := 1) (by omega)).run,
    bind_ok (TxForward.fwd_nextCursor S.slots (i := 2) (by omega)).run,
    bind_ok (TxForward.fwd_nextCursor S.slots (i := 3) (by omega)).run,
    bind_ok (TxForward.fwd_nextCursor S.slots (i := 4) (by omega)).run,
    bind_ok (TxForward.fwd_nextCursor S.slots (i := 5) (by omega)).run,
    bind_ok (TxForward.fwd_nextCursor S.slots (i := 6) (by omega)).run]
  simp only [Nat.reduceAdd]
  rw [bind_ok (requireNonDup_fwd S ⟨0, by omega⟩), bind_ok (requireNonDup_fwd S ⟨1, by omega⟩),
    bind_ok (requireNonDup_fwd S ⟨2, by omega⟩), bind_ok (requireNonDup_fwd S ⟨3, by omega⟩),
    bind_ok (requireNonDup_fwd S ⟨4, by omega⟩), bind_ok (requireNonDup_fwd S ⟨5, by omega⟩),
    bind_ok (requireNonDup_fwd S ⟨6, by omega⟩), bind_ok (requireNonDup_fwd S ⟨7, by omega⟩),
    bind_ok (isSigner_fwd S ⟨3, by omega⟩ (by
      change bidderKey ∈ [bidderKey, recKey]
      simp)),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (isWritable_fwd S ⟨1, by omega⟩ (by
      change metaIsWritable _ epKey = true
      simp [metaIsWritable])),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (isWritable_fwd S ⟨2, by omega⟩ (by
      change metaIsWritable _ recKey = true
      simp [metaIsWritable])),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (checkRewardCfg_fwd S ⟨0, by omega⟩ (hAc0 ▸ hCfgOwn) (hAc0 ▸ hCfgSz) (hAc0 ▸ hCfgMag)),
    bind_ok (checkEpochAcc_fwd S ⟨1, by omega⟩ ⟨0, by omega⟩ (hAc1 ▸ hEpOwn) (hAc1 ▸ hEpSz)
      (hAc1 ▸ hEpMag) (hAc1 ▸ hEpCfg)),
    bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.activeQuote S.slots.sPre =
      .ok (rewActiveQuote cfg0.data) S.slots.sPre by
      change SvmStep.ok (S.slots.sPre.readU64 _) _ = _
      have h1 := (S.facts 0 (by omega)).readU64 RewOff.activeQuote (by
        rw [hSz0]
        decide)
      rw [hAc0] at h1
      rw [h1]),
    bind_ok (require_succeeds _ _ _ (decide_eq_true hActPos)),
    bind_ok (pubkeyEq_fwd (by
      have h1 := (S.facts 0 (by omega)).readPubkey RewOff.activeEpochAcc (by
        rw [hSz0]
        decide)
      rw [hAc0] at h1
      exact (S.facts 1 (by omega)).key.trans (hActEp.symm.trans h1.symm))),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (show loadU8 (dataPtr (S.slots.slotPtr 1)) EpochOff.settled S.slots.sPre = .ok 0 S.slots.sPre by
      change SvmStep.ok (S.slots.sPre.readU8 _) _ = _
      have h1 := (S.facts 1 (by omega)).readU8 EpochOff.settled (by
        rw [hSz1]
        decide)
      rw [hAc1] at h1
      exact congrArg (SvmStep.ok · _) (h1.trans hEpSet0)),
    bind_ok (require_succeeds _ _ _ (by decide)),
    bind_ok hGetSl,
    bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.endSlot sSlot =
      .ok (epEndSlot ep0.data) sSlot by
      change SvmStep.ok (sSlot.readU64 _) _ = _
      have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
        u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have hO : (dataPtr (S.slots.slotPtr 1) + 88).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 88 :=
        u64_add_ofNat_toNat_noWrap (k := 88) (by
          rw [hSz1] at hI1
          omega)
      rw [show EpochOff.endSlot = 88 from rfl, hSlU64 (by omega) (by omega)]
      have h1 := (S.facts 1 (by omega)).readU64 88 (by
        rw [hSz1]
        decide)
      rw [hAc1] at h1
      exact congrArg (SvmStep.ok · sSlot) h1),
    bind_ok (require_succeeds _ _ _ (decide_eq_true (by
      have hSlC : S.slots.sPre.slot = c.slot := rfl
      rw [hSlC]
      exact hSlotLt))),
    bind_ok (pubkeyEq_fwd ((hSlKey 5 (by decide)).trans
      (hCfgEsc.symm.trans (hSlCfgPk RewOff.targetEscrow (by decide)).symm))),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (hSlDL 5 (by decide)),
    bind_ok (require_succeeds _ _ _ (by
      rw [hSz5]
      decide)),
    bind_ok (pubkeyEq_fwd ((hSlKey 6 (by decide)).trans
      (hCfgTm.symm.trans (hSlCfgPk RewOff.targetMint (by decide)).symm))),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (pubkeyEq_fwd ((hSlKey 7 (by decide)).trans
      (hCfgTok.symm.trans (hSlCfgPk RewOff.targetTokProg (by decide)).symm))),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (pubkeyEq_fwd_false (by
      rw [hSlKey 4 (by decide), hSlKey 5 (by decide)]
      exact hNe45)),
    bind_ok (require_succeeds _ _ _ (by decide)),
    bind_ok (show loadU64 (TxBuilderAuto.ixSlice S.slots).ptr 1 sSlot = .ok amount sSlot from
      congrArg (SvmStep.ok · sSlot) hIxAmtRd),
    bind_ok (require_succeeds _ _ _ (decide_eq_true hAmtPos)),
    bind_ok (pubkeyEq_fwd ((hSlOwn 2 (by decide)).trans ((hAc2 ▸ hRecOwn).trans hSlPid.symm))),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (hSlDL 2 (by decide)),
    bind_ok (require_succeeds _ _ _ (by
      rw [hSz2]
      rfl)),
    bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.epochId sSlot =
      .ok (epEpochId ep0.data) sSlot by
      change SvmStep.ok (sSlot.readU64 _) _ = _
      have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
        u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have hO : (dataPtr (S.slots.slotPtr 1) + 40).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 40 :=
        u64_add_ofNat_toNat_noWrap (k := 40) (by
          rw [hSz1] at hI1
          omega)
      rw [show EpochOff.epochId = 40 from rfl, hSlU64 (by omega) (by omega)]
      have h1 := (S.facts 1 (by omega)).readU64 40 (by
        rw [hSz1]
        decide)
      rw [hAc1] at h1
      exact congrArg (SvmStep.ok · sSlot) h1),
    bind_ok (show loadU32 (dataPtr (S.slots.slotPtr 2)) BidOff.magic sSlot = .ok 0 sSlot by
      change SvmStep.ok (sSlot.readU32 _) _ = _
      rw [show BidOff.magic = 0 from rfl, UInt64.add_zero, hSlU32 (by omega) (by
        rw [hSz2] at hI2
        omega)]
      have h1 := (S.facts 2 (by omega)).readU32 0 (by
        rw [hSz2]
        decide)
      rw [hAc2, UInt64.add_zero] at h1
      exact congrArg (SvmStep.ok · sSlot) (h1.trans hRecMag0))]
  simp only [beq_self_eq_true, ↓reduceIte]
  have hRecSg : AccountView.isSigner (S.slots.slotPtr 2) sSlot = .ok true sSlot := by
    have h1 := isSigner_fwd S ⟨2, by omega⟩ (by
      change recKey ∈ [bidderKey, recKey]
      simp)
    have hO : (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 2).toNat + 1 :=
      u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
    unfold AccountView.isSigner rawLoadU8 at h1 ⊢
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h1 ⊢
    rw [hSlU8 (by omega)]
    exact congrArg (SvmStep.ok · sSlot) (SvmStep.ok.inj h1).1
  rw [bind_ok hRecSg, bind_ok (require_succeeds _ _ _ rfl)]
  rw [hRecInit]
  rw [bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 5)) 64 sRec = .ok esc0.splAmount sRec from
      congrArg (SvmStep.ok · sRec) hPre5),
    bind_ok (show loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.targetDecimals sRec =
      .ok (rewTargetDecimals cfg0.data) sRec from congrArg (SvmStep.ok · sRec) hRecDec),
    bind_ok hXferOk,
    bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 5)) 64 sCpi = .ok (esc0.splAmount + amount) sCpi from
      congrArg (SvmStep.ok · sCpi) hPost5),
    bind_ok hSubOk,
    bind_ok (require_succeeds _ _ _ (decide_eq_true hAmtPos)),
    bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids sCpi =
      .ok (epTotalBids ep0.data) sCpi from congrArg (SvmStep.ok · sCpi) hCpiTot),
    bind_ok (checkedAdd64_succeeds (epTotalBids ep0.data) amount sCpi hTotNw),
    bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.virtBids sCpi =
      .ok (epVirtBids ep0.data) sCpi from congrArg (SvmStep.ok · sCpi) hCpiVb),
    bind_ok (checkedAdd64_succeeds (epTotalBids ep0.data + amount) (epVirtBids ep0.data) sCpi (by
      rw [u64_add_toNat_noWrap hTotNw]
      exact hTotVbNw)),
    bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount sCpi = .ok 0 sCpi from
      congrArg (SvmStep.ok · sCpi) hCpiRecAmt),
    bind_ok (checkedAdd64_succeeds 0 amount sCpi (by
      have : (0 : UInt64).toNat = 0 := rfl
      have := amount.toNat_lt
      omega))]
  exact ⟨_, rfl⟩

end Percolator.Reward.Proofs
