import Percolator.Governance.Proofs.GovernanceHelpers

/-!
# Percolator.Governance.Proofs.GovernanceOp4CastVote

Kernel-checked step specification for Op 4 (`CastVote`) over REAL
`Percolator.GovernanceModule.dispatch`.
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.TxCpiWallAuto
open LeanSVM.Verify.TxCpiFrameAuto
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

/-! ### 3. Op 4 (`CastVote`) Step Facts -/

structure CastVoteStepFacts (c : Chain) (pid : Pubkey)
    (prop escrow voteRec voter : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  voterSig : voter.key ∈ sg
  propSz : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat
  escOwn : (c.acctOrEmpty escrow.key).owner = pid
  escSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat
  escMagic : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC
  escOwner : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = voter.key
  vrSz : (c.acctOrEmpty voteRec.key).data.size = VoteRecord.size.toNat
  propPostSz : ∀ p', (runGov c pid (prop :: escrow :: voteRec :: voter :: rest) sg ix).accts prop.key = some p' →
    p'.data.size = GovProposal.size.toNat
  vrPostSz : ∀ v', (runGov c pid (prop :: escrow :: voteRec :: voter :: rest) sg ix).accts voteRec.key = some v' →
    v'.data.size = VoteRecord.size.toNat
  escPostLive : (c.acctOrEmpty escrow.key).lamports ≠ 0 →
    let ms := prop :: escrow :: voteRec :: voter :: rest
    let e0 := VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data
    ∃ e', (runGov c pid ms sg ix).accts escrow.key = some e' ∧ e'.owner = pid ∧
      e'.data.size = VoteEscrow.size.toNat ∧ e'.lamports ≠ 0 ∧
      (VoteEscrow.readBytes e'.data).magic = GOV_ESCROW_MAGIC ∧
      (VoteEscrow.readBytes e'.data).realm = e0.realm ∧
      (VoteEscrow.readBytes e'.data).owner = e0.owner ∧
      (VoteEscrow.readBytes e'.data).amount = e0.amount ∧
      e0.unlockSlot.toNat ≤ (VoteEscrow.readBytes e'.data).unlockSlot.toNat
  escPostReaped : (c.acctOrEmpty escrow.key).lamports = 0 →
    (runGov c pid (prop :: escrow :: voteRec :: voter :: rest) sg ix).accts escrow.key = none
  frame : ∀ k, k ≠ prop.key → k ≠ escrow.key → k ≠ voteRec.key →
    let ms := prop :: escrow :: voteRec :: voter :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

private theorem castVote_sym (input : Ptr) (s sPost : SvmState)
    (hLo : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleCastVote input s = .ok () sPost) :
    ∃ (n : UInt64) (prop : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (escrow voteRec voter : AccountView),
      Input.parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
      AccountView.nextCursor prop s = .ok escrow s ∧
      AccountView.nextCursor escrow s = .ok voteRec s ∧
      AccountView.nextCursor voteRec s = .ok voter s ∧
      s.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
      s.readU8 (prop + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr escrow) = readPubkey s progId ∧
      s.readU64 (escrow + ABI.accDataLenOffset) = VoteEscrow.size ∧
      s.readU32 (AccountView.dataPtr escrow) = GOV_ESCROW_MAGIC ∧
      s.readU8 (escrow + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr escrow + VoteEscrow.ownerOff) = readPubkey s (AccountView.keyPtr voter) ∧
      s.readU64 (voteRec + ABI.accDataLenOffset) = VoteRecord.size ∧
      s.readU8 (voteRec + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
      ((AccountView.dataPtr voteRec).toNat + VoteRecord.size.toNat < 2 ^ 64 →
        ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpan (AccountView.dataPtr voteRec) VoteRecord.size x →
          ¬ SymExec.WSpan (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) 8 x →
          ¬ SymExec.WSpan (AccountView.dataPtr prop + GovProposal.yesVotesOff) 8 x →
          sPost.mem x = s.mem x) ∧
      ((AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff).toNat + 8 < 2 ^ 64 →
        (AccountView.dataPtr prop + GovProposal.yesVotesOff).toNat + 8 < 2 ^ 64 →
        spansDisjoint (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) 8
          (AccountView.dataPtr prop + GovProposal.yesVotesOff) 8 →
        (s.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff)).toNat ≤
          (sPost.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff)).toNat) := by
  unfold handleCastVote checkRec checkSized checkPdaKey at hOk
  svm_symexec hOk
  obtain ⟨buf, sPda, hPda, hTail⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, _, hPdaSpLo, hPdaSpHi, hPdaMem⟩ := derivePda_ok (by omega) hHi hPda
  svm_symexec hTail
  have hEMag : s.readU32 (AccountView.dataPtr escrow) = GOV_ESCROW_MAGIC := by
    simpa [UInt64.add_zero] using hreq_6
  refine ⟨_, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2,
    hreq_2, hreq_8, hreq_4, hreq_5, hEMag, hreq_9, hkey, hreq_12, hreq_10, hreq_7, ?_, ?_⟩
  · intro hVFit x hxLo hNotV hNotE hNotP
    have h1 : sPost.mem x = sPda.mem x := hframe.mem x (by
      intro hW
      have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hxLt := x.toNat_lt
      have hVRSz : VoteRecord.size.toNat = 80 := rfl
      have hInV : ∀ (off w : Nat), off + w ≤ 80 →
          SymExec.WSpan (AccountView.dataPtr voteRec + UInt64.ofNat off) w x → False := by
        intro off w hEnd hWv
        apply hNotV
        unfold inSpan
        unfold SymExec.WSpan at hWv
        have hPo : (AccountView.dataPtr voteRec + UInt64.ofNat off).toNat =
            (AccountView.dataPtr voteRec).toNat + off := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [or_assoc] at hW
      rcases hW with hW | hW | hW | hW | hW | hW | hW | hW
      · omega
      · exact hInV 0 4 (by decide) (by simpa [UInt64.add_zero] using hW)
      · exact hInV 4 1 (by decide) hW
      · exact hInV 8 32 (by decide) hW
      · exact hInV 40 8 (by decide) hW
      · exact hInV 48 32 (by decide) hW
      · exact hNotE hW
      · exact hNotP hW)
    exact h1.trans (hPdaMem x hxLo)
  · intro hEFit hPFit hDjEP
    have hEq : sPost.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) =
        sPda₇.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) := by
      rw [hsPda₈]
      refine mem_eq_u64_span (by omega) (fun x hx => ?_)
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hxLt := x.toNat_lt
      have hNotP : ¬ SymExec.WSpan (AccountView.dataPtr prop + GovProposal.yesVotesOff) 8 x := by
        intro hW
        unfold SymExec.WSpan at hW
        unfold spansDisjoint at hDjEP
        rcases hDjEP with hL | hR
        · omega
        · omega
      exact SymExec.mem_writeU64_of_not_wspan _ _ hNotP
    rw [hEq, hsPda₇, readU64_writeU64_same']
    unfold maxU64
    split
    · exact Nat.le_refl _
    · rename_i hF
      have hLt : (s.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff)).toNat <
          (s.readU64 (AccountView.dataPtr prop + GovProposal.votingEndSlotOff)).toNat := by
        exact Classical.byContradiction fun hNot =>
          hF (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt hNot))
      omega

theorem castVote_step_facts {c : Chain} {pid : Pubkey}
    {prop escrow voteRec voter : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (prop :: escrow :: voteRec :: voter :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 4)
    (hOk : govOk c pid (prop :: escrow :: voteRec :: voter :: rest) sg ix = true) :
    CastVoteStepFacts c pid prop escrow voteRec voter rest sg ix := by
  let ms := prop :: escrow :: voteRec :: voter :: rest
  change GovTxBounds c ms sg ix at hB
  change govOk c pid ms sg ix = true at hOk
  let b := canonical hB.1 pid
  have hS : b.sPre = serializeTx c ms sg ix pid := rfl
  cases hDisp : GovernanceModule.dispatch ACC_MEM_LO b.sPre with
  | err _ _ =>
    unfold govOk at hOk
    rw [← hS, hDisp] at hOk
    exact Bool.noConfusion hOk
  | ok u sPost =>
    cases u
    have hCommit : runGov c pid (prop :: escrow :: voteRec :: voter :: rest) sg ix = commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hRun : handleCastVote ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    obtain ⟨n, pPtr, ixS, pId, ePtr, vPtr, vtPtr, hParse, hN1, hN2, hN3,
      hPSz, hPWr, hEOwn, hESz, hEMag, hEWr, hEOwner, hVSz, hVWr, hVtSig, hMemOut, hUnlGe⟩ :=
      castVote_sym ACC_MEM_LO b.sPre sPost (show STACK_MEM_LO.toNat + 144 ≤ STACK_MEM_HI.toNat by decide)
        (Nat.le_refl _) hRun
    cases hParse.symm.trans (TxForward.fwd_parseIxOnly b).run
    cases hN1.symm.trans (TxForward.fwd_nextCursor b (i := 0) (by simp [ms])).run
    cases hN2.symm.trans (TxForward.fwd_nextCursor b (i := 1) (by simp [ms])).run
    cases hN3.symm.trans (TxForward.fwd_nextCursor b (i := 2) (by simp [ms])).run
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF0 : SlotFacts b 0 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨0, by simp [ms]⟩)
    have hF1 : SlotFacts b 1 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨1, by simp [ms]⟩)
    have hF2 : SlotFacts b 2 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨2, by simp [ms]⟩)
    have hF3 : SlotFacts b 3 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨3, by simp [ms]⟩)
    have hIsDup : ∀ (j : Nat) (hj : j < ms.length),
        ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false :=
      fun _ hj => slot_isDup_false (pid := pid) hB hj
    have hSlotLo : ∀ (j : Nat) (hj : j < ms.length), ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat :=
      fun j hj => (b.slot_info (hNd ⟨j, hj⟩)).1
    have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
    have hAccOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
    have hAccLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
    have hAccLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hPSzNat : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty prop.key).data.size = GovProposal.size := hF0.dataLen.symm.trans hPSz
      have hLt := acct_size_lt_pow64 hB.1 (m := prop) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hESzNat : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size := hF1.dataLen.symm.trans hESz
      have hLt := acct_size_lt_pow64 hB.1 (m := escrow) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hVSzNat : (c.acctOrEmpty voteRec.key).data.size = VoteRecord.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty voteRec.key).data.size = VoteRecord.size := hF2.dataLen.symm.trans hVSz
      have hLt := acct_size_lt_pow64 hB.1 (m := voteRec) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hEOwnEq : (c.acctOrEmpty escrow.key).owner = pid := hF1.owner.symm.trans (hEOwn.trans b.lift_progId)
    have hEMagEq : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC := by
      have hR0 := hF1.readU32 0 (by
        change 4 ≤ (c.acctOrEmpty escrow.key).data.size
        rw [hESzNat]
        decide)
      simp only [UInt64.add_zero] at hR0
      exact hR0.symm.trans hEMag
    have hEOwnerEq : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = voter.key :=
      (hF1.readPubkey 40 (by
        change 72 ≤ (c.acctOrEmpty escrow.key).data.size
        rw [hESzNat]
        decide)).symm.trans (hEOwner.trans hF3.key)
    have hPWrMeta : metaIsWritable ms prop.key = true := hF0.writable.mp hPWr
    have hEWrMeta : metaIsWritable ms escrow.key = true := hF1.writable.mp hEWr
    have hVWrMeta : metaIsWritable ms voteRec.key = true := hF2.writable.mp hVWr
    have hVtSigMem : voter.key ∈ sg := hF3.signer.mp hVtSig
    have hSv1 := hF1.spanValid (w := 88) (Nat.le_of_eq hESzNat.symm)
    have hSv2 := hF2.spanValid (w := 80) (Nat.le_of_eq hVSzNat.symm)
    change (AccountView.dataPtr (b.slotPtr 2)).toNat + VoteRecord.size.toNat < 2 ^ 64 →
      ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr (b.slotPtr 2)) VoteRecord.size x →
        ¬ SymExec.WSpan (AccountView.dataPtr (b.slotPtr 1) + VoteEscrow.unlockSlotOff) 8 x →
        ¬ SymExec.WSpan (AccountView.dataPtr (b.slotPtr 0) + GovProposal.yesVotesOff) 8 x →
        sPost.mem x = b.sPre.mem x at hMemOut
    have hMemOut' := hMemOut hSv2.2
    have hSlotDisj : ∀ (j k : Nat) (hj : j < ms.length) (hk : k < ms.length), j ≠ k →
        ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + 10240 →
          (b.slotPtr k).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr k).toNat + 88 + (b.acct ⟨k, hk⟩).data.size + 10240 → False := by
      intro j k hj hk hne x hJ1 hJ2 hK1 hK2
      have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1 hj hk hne (hIsDup j hj) (hIsDup k hk)
      change ((b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr k).toNat ∨
        (b.slotPtr k).toNat + 88 + (b.acct ⟨k, hk⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr j).toNat) at hDj
      rcases hDj with h1 | h2
      · omega
      · omega
    have hDp0 : (AccountView.dataPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 88 := by
      unfold AccountView.dataPtr
      have := hF0.fits
      rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
    have hDp1 : (AccountView.dataPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 88 := by
      unfold AccountView.dataPtr
      have := hF1.fits
      rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
    have hDp2 : (AccountView.dataPtr (b.slotPtr 2)).toNat = (b.slotPtr 2).toNat + 88 := by
      unfold AccountView.dataPtr
      have := hF2.fits
      rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
    have hEUnlOff :
        (AccountView.dataPtr (b.slotPtr 1) + VoteEscrow.unlockSlotOff).toNat =
          (b.slotPtr 1).toNat + 168 := by
      have := hF1.fits
      have h80 : VoteEscrow.unlockSlotOff.toNat = 80 := rfl
      rw [UInt64.toNat_add, hDp1, h80, Nat.mod_eq_of_lt (by omega)]
    have hPYesOff :
        (AccountView.dataPtr (b.slotPtr 0) + GovProposal.yesVotesOff).toNat =
          (b.slotPtr 0).toNat + 224 := by
      have := hF0.fits
      have h136 : GovProposal.yesVotesOff.toNat = 136 := rfl
      rw [UInt64.toNat_add, hDp0, h136, Nat.mod_eq_of_lt (by omega)]
    have hS0 : (b.acct ⟨0, by simp [ms]⟩).data.size = 144 := hPSzNat
    have hS1 : (b.acct ⟨1, by simp [ms]⟩).data.size = 88 := hESzNat
    have hS2 : (b.acct ⟨2, by simp [ms]⟩).data.size = 80 := hVSzNat
    have h80 : VoteRecord.size.toNat = 80 := rfl
    have hENotUnl : ∀ x : Ptr, (b.slotPtr 1).toNat ≤ x.toNat → x.toNat < (b.slotPtr 1).toNat + 168 →
        sPost.mem x = b.sPre.mem x := by
      intro x h1 h2
      have hxLt := x.toNat_lt
      have := hF0.fits
      have := hF1.fits
      have := hF2.fits
      refine hMemOut' x (Nat.le_trans (hSlotLo 1 (by simp [ms])) h1) ?_ ?_ ?_
      · intro hIn
        unfold inSpan at hIn
        exact hSlotDisj 1 2 (by simp [ms]) (by simp [ms]) (by decide) x h1 (by omega) (by omega) (by omega)
      · intro hW
        unfold SymExec.WSpan at hW
        omega
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj 1 0 (by simp [ms]) (by simp [ms]) (by decide) x h1 (by omega) (by omega) (by omega)
    have hLam1 : sPost.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty escrow.key).lamports :=
      (slot_u64_eq (sz := 0) (off := ABI.accLamportsOffset) (by
        have := hF1.fits
        omega) (by omega) (fun x h1 h2 => hENotUnl x h1 (by omega))).trans hF1.lamports
    have hSlotHdr : ∀ (idx : Nat) (hi : idx < ms.length) (hF : SlotFacts b idx hi),
        ∀ x : Ptr, (b.slotPtr idx).toNat ≤ x.toNat → x.toNat < (b.slotPtr idx).toNat + 88 →
          sPost.mem x = b.sPre.mem x := by
      intro idx hi hF x h1 h2
      have hxLt := x.toNat_lt
      have := hF0.fits
      have := hF1.fits
      have := hF2.fits
      refine hMemOut' x (Nat.le_trans (hSlotLo idx hi) h1) ?_ ?_ ?_
      · intro hIn
        unfold inSpan at hIn
        by_cases hEq : idx = 2
        · subst hEq
          omega
        · exact hSlotDisj idx 2 hi (by simp [ms]) hEq x h1 (by omega) (by omega) (by omega)
      · intro hW
        unfold SymExec.WSpan at hW
        by_cases hEq : idx = 1
        · subst hEq
          omega
        · exact hSlotDisj idx 1 hi (by simp [ms]) hEq x h1 (by omega) (by omega) (by omega)
      · intro hW
        unfold SymExec.WSpan at hW
        by_cases hEq : idx = 0
        · subst hEq
          omega
        · exact hSlotDisj idx 0 hi (by simp [ms]) hEq x h1 (by omega) (by omega) (by omega)
    refine ⟨hVtSigMem, hPSzNat, hEOwnEq, hESzNat, hEMagEq, hEOwnerEq, hVSzNat, ?_, ?_, ?_, ?_, ?_⟩
    · -- propPostSz
      intro p' hAt
      rw [hCommit] at hAt
      have hLam0Nz : sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) ≠ 0 := by
        intro hZ
        have hNone := commitTx_slot_reaped c ms sg sPost hPWrMeta (by simp [ms] : 0 < ms.length)
          rfl (hIsDup 0 (by simp [ms])) hZ
        rw [hNone] at hAt
        cases hAt
      have hC0 : WritableSlotCommit c ms sg sPost 0 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 0 (by simp [ms])) hPWrMeta hLam0Nz
      have hLk := hC0.lookup
      change (commitTx c ms sg sPost).accts prop.key = _ at hLk
      rw [hLk] at hAt
      cases Option.some.inj hAt
      have hSz := hC0.size
      rw [hC0.acct] at hSz
      have hLen0 : sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = GovProposal.size := by
        have hEq := slot_u64_eq (sz := 0) (off := ABI.accDataLenOffset) (by
          have := hF0.fits
          omega) (by omega) (fun x h1 h2 => hSlotHdr 0 (by simp [ms]) hF0 x h1 (by omega))
        rw [hEq, hF0.dataLen]
        change UInt64.ofNat (c.acctOrEmpty prop.key).data.size = GovProposal.size
        rw [hPSzNat]
        rfl
      change _ = GovProposal.size.toNat
      rw [hSz]
      change (sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = _
      rw [hLen0]
    · -- vrPostSz
      intro v' hAt
      rw [hCommit] at hAt
      have hLam2Nz : sPost.readU64 (b.slotPtr 2 + ABI.accLamportsOffset) ≠ 0 := by
        intro hZ
        have hNone := commitTx_slot_reaped c ms sg sPost hVWrMeta (by simp [ms] : 2 < ms.length)
          rfl (hIsDup 2 (by simp [ms])) hZ
        rw [hNone] at hAt
        cases hAt
      have hC2 : WritableSlotCommit c ms sg sPost 2 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 2 (by simp [ms])) hVWrMeta hLam2Nz
      have hLk := hC2.lookup
      change (commitTx c ms sg sPost).accts voteRec.key = _ at hLk
      rw [hLk] at hAt
      cases Option.some.inj hAt
      have hSz := hC2.size
      rw [hC2.acct] at hSz
      have hLen2 : sPost.readU64 (b.slotPtr 2 + ABI.accDataLenOffset) = VoteRecord.size := by
        have hEq := slot_u64_eq (sz := 0) (off := ABI.accDataLenOffset) (by
          have := hF2.fits
          omega) (by omega) (fun x h1 h2 => hSlotHdr 2 (by simp [ms]) hF2 x h1 (by omega))
        rw [hEq, hF2.dataLen]
        change UInt64.ofNat (c.acctOrEmpty voteRec.key).data.size = VoteRecord.size
        rw [hVSzNat]
        rfl
      change _ = VoteRecord.size.toNat
      rw [hSz]
      change (sPost.readU64 (b.slotPtr 2 + ABI.accDataLenOffset)).toNat = _
      rw [hLen2]
    · -- escPostLive
      intro hEscLam
      dsimp only
      rw [hCommit]
      have hLen1 : sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = VoteEscrow.size := by
        have hEq := slot_u64_eq (sz := 0) (off := ABI.accDataLenOffset) (by
          have := hF1.fits
          omega) (by omega) (fun x h1 h2 => hENotUnl x h1 (by omega))
        rw [hEq, hF1.dataLen]
        change UInt64.ofNat (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size
        rw [hESzNat]
        rfl
      have hOwn1 : readPubkey sPost (AccountView.ownerPtr (b.slotPtr 1)) = pid :=
        (slot_pubkey_eq (sz := 0) (off := ABI.accOwnerOffset) (by
          have := hF1.fits
          omega) (by omega) (fun x h1 h2 => hENotUnl x h1 (by omega))).trans (hF1.owner.trans hEOwnEq)
      have hC1 : WritableSlotCommit c ms sg sPost 1 (by simp [ms]) := by
        refine commit_writable_slot (by simp [ms]) (hIsDup 1 (by simp [ms])) hEWrMeta ?_
        change sPost.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) ≠ 0
        rw [hLam1]
        exact hEscLam
      have hL1Nat : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accDataLenOffset)).toNat = 88 := by
        change (sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)).toNat = 88
        rw [hLen1]
        rfl
      have hNW1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)).toNat +
          (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
        rw [hL1Nat]
        exact hSv1.2
      refine ⟨_, hC1.lookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hO := hC1.owner
        rw [hC1.acct] at hO
        exact hO.trans hOwn1
      · have hSz := hC1.size
        rw [hC1.acct] at hSz
        exact hSz.trans hL1Nat
      · have hL := hC1.lamports
        rw [hC1.acct] at hL
        exact hL.symm ▸ (hLam1.symm ▸ hEscLam)
      · have hR := hC1.readU32 0 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadU32 _ 0 = GOV_ESCROW_MAGIC
        rw [hR, show UInt64.ofNat 0 = (0 : UInt64) from rfl, UInt64.add_zero]
        have hStep : ∀ k : Nat, k < 4 →
            sPost.mem (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat k) =
              b.sPre.mem (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat k) := by
          intro k hk
          have := hF1.fits
          have hP : (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat k).toNat = (b.slotPtr 1).toNat + 88 + k := by
            rw [UInt64.toNat_add, hDp1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact hENotUnl _ (by omega) (by omega)
        have hEq := mem_eq_u32 (hENotUnl _ (by omega) (by omega))
          (hStep 1 (by decide)) (hStep 2 (by decide)) (hStep 3 (by decide))
        exact hEq.trans hEMag
      · have hR := hC1.readPubkey 8 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadPubkey _ 8 = _
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 8 = b.slotPtr 1 + 96 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : readPubkey sPost (AccountView.dataPtr (b.slotPtr 1) + 8) =
            readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + 8) := by
          rw [hA]
          have := hF1.fits
          refine mem_eq_pubkey_span (by
            have h96 : (96 : UInt64).toNat = 96 := rfl
            rw [UInt64.toNat_add, h96, Nat.mod_eq_of_lt (by omega)]
            omega) (fun x hx => by
              unfold inSpan at hx
              have h96 : (96 : UInt64).toNat = 96 := rfl
              have h32 : (32 : UInt64).toNat = 32 := rfl
              have hA1 : (b.slotPtr 1 + 96).toNat = (b.slotPtr 1).toNat + 96 := by
                rw [UInt64.toNat_add, h96, Nat.mod_eq_of_lt (by omega)]
              exact hENotUnl x (by omega) (by omega))
        exact hEq.trans (hF1.readPubkey 8 (by
          change 40 ≤ (c.acctOrEmpty escrow.key).data.size
          rw [hESzNat]
          decide))
      · have hR := hC1.readPubkey 40 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadPubkey _ 40 = _
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 40 = b.slotPtr 1 + 128 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : readPubkey sPost (AccountView.dataPtr (b.slotPtr 1) + 40) =
            readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + 40) := by
          rw [hA]
          have := hF1.fits
          refine mem_eq_pubkey_span (by
            have h128 : (128 : UInt64).toNat = 128 := rfl
            rw [UInt64.toNat_add, h128, Nat.mod_eq_of_lt (by omega)]
            omega) (fun x hx => by
              unfold inSpan at hx
              have h128 : (128 : UInt64).toNat = 128 := rfl
              have h32 : (32 : UInt64).toNat = 32 := rfl
              have hA1 : (b.slotPtr 1 + 128).toNat = (b.slotPtr 1).toNat + 128 := by
                rw [UInt64.toNat_add, h128, Nat.mod_eq_of_lt (by omega)]
              exact hENotUnl x (by omega) (by omega))
        exact hEq.trans (hF1.readPubkey 40 (by
          change 72 ≤ (c.acctOrEmpty escrow.key).data.size
          rw [hESzNat]
          decide))
      · have hR := hC1.readU64 72 (by omega) (by
          have := hSv1.2
          have : (88 : UInt64).toNat = 88 := rfl
          change (AccountView.dataPtr (b.slotPtr 1)).toNat + 72 + 8 ≤ 2 ^ 64
          omega)
        rw [hC1.acct] at hR
        change byteArrayReadU64 _ 72 = _
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 72 = b.slotPtr 1 + 160 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : sPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72) =
            b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72) := by
          rw [hA]
          have := hF1.fits
          refine mem_eq_u64_span (by
            have h160 : (160 : UInt64).toNat = 160 := rfl
            rw [UInt64.toNat_add, h160, Nat.mod_eq_of_lt (by omega)]
            omega) (fun x hx => by
              unfold inSpan at hx
              have h160 : (160 : UInt64).toNat = 160 := rfl
              have h8 : (8 : UInt64).toNat = 8 := rfl
              have hA1 : (b.slotPtr 1 + 160).toNat = (b.slotPtr 1).toNat + 160 := by
                rw [UInt64.toNat_add, h160, Nat.mod_eq_of_lt (by omega)]
              exact hENotUnl x (by omega) (by omega))
        exact hEq.trans (hF1.readU64 72 (by
          change 80 ≤ (c.acctOrEmpty escrow.key).data.size
          rw [hESzNat]
          decide))
      · have hR := hC1.readU64 80 (by omega) (by
          have := hSv1.2
          have : (88 : UInt64).toNat = 88 := rfl
          change (AccountView.dataPtr (b.slotPtr 1)).toNat + 80 + 8 ≤ 2 ^ 64
          omega)
        rw [hC1.acct] at hR
        change _ ≤ (byteArrayReadU64 _ 80).toNat
        rw [hR]
        have hPre := hF1.readU64 80 (by
          change 88 ≤ (c.acctOrEmpty escrow.key).data.size
          rw [hESzNat]
          decide)
        have hDjEP : spansDisjoint (AccountView.dataPtr (b.slotPtr 1) + VoteEscrow.unlockSlotOff) 8
            (AccountView.dataPtr (b.slotPtr 0) + GovProposal.yesVotesOff) 8 := by
          unfold spansDisjoint
          have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1
            (by simp [ms] : 1 < ms.length) (by simp [ms] : 0 < ms.length) (by decide)
            (hIsDup 1 (by simp [ms])) (hIsDup 0 (by simp [ms]))
          change ((b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by simp [ms]⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
              (b.slotPtr 0).toNat ∨
            (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by simp [ms]⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
              (b.slotPtr 1).toNat) at hDj
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rcases hDj with h1 | h2
          · exact .inl (by omega)
          · exact .inr (by omega)
        change (AccountView.dataPtr (b.slotPtr 1) + VoteEscrow.unlockSlotOff).toNat + 8 < 2 ^ 64 →
          (AccountView.dataPtr (b.slotPtr 0) + GovProposal.yesVotesOff).toNat + 8 < 2 ^ 64 →
          spansDisjoint (AccountView.dataPtr (b.slotPtr 1) + VoteEscrow.unlockSlotOff) 8
            (AccountView.dataPtr (b.slotPtr 0) + GovProposal.yesVotesOff) 8 → _ at hUnlGe
        have hGe := hUnlGe (by
          have := hF1.fits
          omega) (by
          have := hF0.fits
          omega) hDjEP
        rwa [hPre] at hGe
    · -- escPostReaped
      intro hLamZ
      rw [hCommit]
      exact commitTx_slot_reaped c ms sg sPost hEWrMeta (by simp [ms] : 1 < ms.length)
        rfl (hIsDup 1 (by simp [ms])) (hLam1.trans hLamZ)
    · -- frame
      intro k hNeP hNeE hNeV
      dsimp only
      rw [hCommit]
      refine commit_slot_frame (pid := pid) (sPost := sPost) hB (fun j hj hk y hy1 hy2 => ?_)
      have hj0 : j ≠ 0 := fun hEq => by
        subst hEq
        exact hNeP hk.symm
      have hj1 : j ≠ 1 := fun hEq => by
        subst hEq
        exact hNeE hk.symm
      have hj2 : j ≠ 2 := fun hEq => by
        subst hEq
        exact hNeV hk.symm
      change (b.slotPtr j).toNat + 40 ≤ y.toNat at hy1
      have hSzEq : (c.acctOrEmpty k).data.size = (b.acct ⟨j, hj⟩).data.size := by
        change (c.acctOrEmpty k).data.size = (c.acctOrEmpty (ms[j]'hj).key).data.size
        rw [hk]
      change y.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size at hy2
      have hyLt := y.toNat_lt
      refine hMemOut' y (Nat.le_trans (hSlotLo j hj) (by omega)) ?_ ?_ ?_
      · intro hIn
        unfold inSpan at hIn
        exact hSlotDisj j 2 hj (by simp [ms]) hj2 y (by omega) (by omega) (by omega) (by omega)
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj j 1 hj (by simp [ms]) hj1 y (by omega) (by omega) (by omega) (by omega)
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj j 0 hj (by simp [ms]) hj0 y (by omega) (by omega) (by omega) (by omega)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
