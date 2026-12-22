import Percolator.Governance.Proofs.GovernanceHelpers

/-!
# Percolator.Governance.Proofs.GovernanceOpsClose

Kernel-checked step specifications for the three close ops of `Percolator.GovernanceModule.dispatch`:
Op 7 (`CloseVoteEscrow`), Op 8 (`CloseVoteRecord`), and Op 9 (`CloseProposal`), sharing a single
`drainClosedAccount` symbolic + commit-frame lemma.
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

/-! ### 1. Shared `drainClosedAccount` Symbolic & Commit-Frame Helpers -/

private theorem drainClosedAccount_sym {acc dest : AccountView} {s s' : SvmState}
    (h : drainClosedAccount acc dest s = .ok () s') :
    s.readU8 (dest + ABI.accIsWritableOffset) ≠ 0 ∧
    (s.readU64 (dest + ABI.accLamportsOffset)).toNat +
      (s.readU64 (acc + ABI.accLamportsOffset)).toNat < 2 ^ 64 ∧
    s' = SvmState.writeU32 (SvmState.writeU64 (SvmState.writeU64 s (dest + ABI.accLamportsOffset)
        (s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset)))
      (acc + ABI.accLamportsOffset) 0) (AccountView.dataPtr acc) DEAD_MAGIC := by
  unfold drainClosedAccount at h
  svm_symexec h
  subst hs₃ hs₂ hs₁
  refine ⟨hreq, hadd, ?_⟩
  simp only [UInt64.add_zero]

private theorem resolveDrainDest_state_eq {owner dest target : AccountView} {idx : UInt8} {err : UInt64}
    {s s' : SvmState} (h : resolveDrainDest owner dest idx err s = .ok target s') : s' = s := by
  unfold resolveDrainDest loadU8 rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, UInt64.add_zero] at h
  split at h
  · exact (SvmStep.ok.inj h).2.symm
  · simp only [SolanaM.require, Pure.pure] at h
    split at h
    · exact (SvmStep.ok.inj h).2.symm
    · cases h

private theorem resolveDrainDest_nonDup {owner dest target : AccountView} {idx : UInt8} {err : UInt64}
    {s s' : SvmState} (hTag : s.readU8 dest = 0xFF)
    (h : resolveDrainDest owner dest idx err s = .ok target s') :
    target = dest ∧ s' = s := by
  unfold resolveDrainDest loadU8 rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, UInt64.add_zero, hTag, Pure.pure] at h
  have hInj := SvmStep.ok.inj h
  exact ⟨hInj.1.symm, hInj.2.symm⟩

/-- Shared post-commit characterization of a `dest` slot whose ONLY write is its lamports field. -/
private theorem commit_drain_dest {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {dIdx : Nat}
    (hB : GovTxBounds c ms sg ix) (hd : dIdx < ms.length)
    (hFd : SlotFacts (canonical hB.1 pid) dIdx hd)
    (hWr : metaIsWritable ms (ms[dIdx]'hd).key = true)
    (hPostMem : ∀ x : Ptr, ((canonical hB.1 pid).slotPtr dIdx).toNat ≤ x.toNat →
      x.toNat < ((canonical hB.1 pid).slotPtr dIdx).toNat + 88 + (c.acctOrEmpty (ms[dIdx]'hd).key).data.size →
      (x.toNat < ((canonical hB.1 pid).slotPtr dIdx).toNat + 72 ∨
       ((canonical hB.1 pid).slotPtr dIdx).toNat + 80 ≤ x.toNat) →
      sPost.mem x = (canonical hB.1 pid).sPre.mem x)
    (hLamAdd : (sPost.readU64 ((canonical hB.1 pid).slotPtr dIdx + ABI.accLamportsOffset)).toNat ≥
      (c.acctOrEmpty (ms[dIdx]'hd).key).lamports.toNat) :
    (∀ a, c.accts (ms[dIdx]'hd).key = some a → a.lamports ≠ 0 →
      ∃ a', (commitTx c ms sg sPost).accts (ms[dIdx]'hd).key = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data ∧ a'.lamports ≠ 0) ∧
    (∀ a', (commitTx c ms sg sPost).accts (ms[dIdx]'hd).key = some a' →
      a'.owner = (c.acctOrEmpty (ms[dIdx]'hd).key).owner ∧
      a'.data = (c.acctOrEmpty (ms[dIdx]'hd).key).data) := by
  let b := canonical hB.1 pid
  have hIsDup : ((txAccSpecs c ms sg)[dIdx]'(txAcc_len hd)).isDup = false :=
    slot_isDup_false (pid := pid) hB hd
  have hFits : (b.slotPtr dIdx).toNat + 88 + (c.acctOrEmpty (ms[dIdx]'hd).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hFd.fits
  have hAccOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have hAccLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
  have hOwnPost : readPubkey sPost (AccountView.ownerPtr (b.slotPtr dIdx)) =
      (c.acctOrEmpty (ms[dIdx]'hd).key).owner := by
    have hEq : readPubkey sPost (b.slotPtr dIdx + ABI.accOwnerOffset) =
        readPubkey b.sPre (b.slotPtr dIdx + ABI.accOwnerOffset) := by
      refine mem_eq_pubkey_span (by
        rw [UInt64.toNat_add, hAccOwnOff, Nat.mod_eq_of_lt (by omega)]
        omega) (fun x hx => by
          unfold inSpan at hx
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have hA : (b.slotPtr dIdx + ABI.accOwnerOffset).toNat = (b.slotPtr dIdx).toNat + 40 := by
            rw [UInt64.toNat_add, hAccOwnOff, Nat.mod_eq_of_lt (by omega)]
          exact hPostMem x (by
            change (b.slotPtr dIdx).toNat ≤ x.toNat
            omega) (by
            change x.toNat < (b.slotPtr dIdx).toNat + 88 + (c.acctOrEmpty (ms[dIdx]'hd).key).data.size
            omega) (.inl (by
            change x.toNat < (b.slotPtr dIdx).toNat + 72
            omega)))
    exact hEq.trans hFd.owner
  have hLenPost : sPost.readU64 (b.slotPtr dIdx + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (ms[dIdx]'hd).key).data.size := by
    have hEq : sPost.readU64 (b.slotPtr dIdx + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr dIdx + ABI.accDataLenOffset) := by
      refine mem_eq_u64_span (by
        rw [UInt64.toNat_add, hAccLenOff, Nat.mod_eq_of_lt (by omega)]
        omega) (fun x hx => by
          unfold inSpan at hx
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hA : (b.slotPtr dIdx + ABI.accDataLenOffset).toNat = (b.slotPtr dIdx).toNat + 80 := by
            rw [UInt64.toNat_add, hAccLenOff, Nat.mod_eq_of_lt (by omega)]
          exact hPostMem x (by
            change (b.slotPtr dIdx).toNat ≤ x.toNat
            omega) (by
            change x.toNat < (b.slotPtr dIdx).toNat + 88 + (c.acctOrEmpty (ms[dIdx]'hd).key).data.size
            omega) (.inr (by
            change (b.slotPtr dIdx).toNat + 80 ≤ x.toNat
            omega)))
    exact hEq.trans hFd.dataLen
  have hLenNat : (sPost.readU64 (b.slotPtr dIdx + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (ms[dIdx]'hd).key).data.size := by
    rw [hLenPost]
    have hLt := acct_size_lt_pow64 hB.1 (m := ms[dIdx]'hd) (List.getElem_mem hd)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
  have hExtract : ∀ (hLamNz : sPost.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) ≠ 0),
      ∃ a', (commitTx c ms sg sPost).accts (ms[dIdx]'hd).key = some a' ∧
        a'.owner = (c.acctOrEmpty (ms[dIdx]'hd).key).owner ∧
        a'.data = (c.acctOrEmpty (ms[dIdx]'hd).key).data ∧
        a'.lamports ≠ 0 := by
    intro hLamNz
    have hC : WritableSlotCommit c ms sg sPost dIdx hd :=
      commit_writable_slot hd hIsDup hWr hLamNz
    refine ⟨_, hC.lookup, ?_, ?_, ?_⟩
    · have hO := hC.owner
      rw [hC.acct] at hO
      exact hO.trans hOwnPost
    · apply ByteArray.ext
      apply Array.ext
      · have hSz := hC.size
        rw [hC.acct] at hSz
        exact hSz.trans hLenNat
      · intro i hi1 hi2
        have hiSz : i < (c.acctOrEmpty (ms[dIdx]'hd).key).data.size := hi2
        have hR := hC.readU8 i (by
          change i < (sPost.readU64 (b.slotPtr dIdx + ABI.accDataLenOffset)).toNat
          omega)
        rw [hC.acct] at hR
        have hLHS : ((readChainAcctFromSlot sPost (ms[dIdx]'hd).key
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) dIdx)
            (c.acctOrEmpty (ms[dIdx]'hd).key).executable).data.data)[i] =
            byteArrayRead (readChainAcctFromSlot sPost (ms[dIdx]'hd).key
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) dIdx)
              (c.acctOrEmpty (ms[dIdx]'hd).key).executable).data i := by
          unfold byteArrayRead
          have hi1' : i < (readChainAcctFromSlot sPost (ms[dIdx]'hd).key
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) dIdx)
              (c.acctOrEmpty (ms[dIdx]'hd).key).executable).data.size := hi1
          simp only [hi1', ↓reduceDIte]
          rfl
        have hRHS : ((c.acctOrEmpty (ms[dIdx]'hd).key).data.data)[i] =
            byteArrayRead (c.acctOrEmpty (ms[dIdx]'hd).key).data i := by
          unfold byteArrayRead
          simp only [hiSz, ↓reduceDIte]
          rfl
        rw [hLHS, hRHS, hR]
        have hPre := hFd.data i hiSz
        have hPtr : (AccountView.dataPtr (b.slotPtr dIdx) + UInt64.ofNat i).toNat =
            (b.slotPtr dIdx).toNat + 88 + i := by
          unfold AccountView.dataPtr
          have hA : (b.slotPtr dIdx + ABI.accDataOffset).toNat = (b.slotPtr dIdx).toNat + 88 := by
            rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
          rw [UInt64.toNat_add, hA, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        exact (hPostMem _ (by
          change (b.slotPtr dIdx).toNat ≤ (AccountView.dataPtr (b.slotPtr dIdx) + UInt64.ofNat i).toNat
          omega) (by
          change (AccountView.dataPtr (b.slotPtr dIdx) + UInt64.ofNat i).toNat <
            (b.slotPtr dIdx).toNat + 88 + (c.acctOrEmpty (ms[dIdx]'hd).key).data.size
          omega) (.inr (by
          change (b.slotPtr dIdx).toNat + 80 ≤ (AccountView.dataPtr (b.slotPtr dIdx) + UInt64.ofNat i).toNat
          omega))).trans hPre
    · have hL := hC.lamports
      rw [hC.acct] at hL
      exact hL.symm ▸ hLamNz
  refine ⟨?_, ?_⟩
  · intro a hOld hLam
    have hEqA : c.acctOrEmpty (ms[dIdx]'hd).key = a := by
      unfold Chain.acctOrEmpty
      rw [hOld]
    have hLamNz : sPost.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) ≠ 0 := by
      intro hZ
      have h0 : (sPost.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset)).toNat = 0 :=
        congrArg UInt64.toNat hZ
      have hNat : a.lamports.toNat = 0 := by
        rw [hEqA] at hLamAdd
        change (sPost.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset)).toNat ≥ a.lamports.toNat at hLamAdd
        omega
      exact hLam (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat))
    obtain ⟨a', hLk, hO', hD', hL'⟩ := hExtract hLamNz
    exact ⟨a', hLk, hEqA ▸ hO', hEqA ▸ hD', hL'⟩
  · intro a' hAt
    have hLamNz : sPost.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) ≠ 0 := by
      intro hZ
      have hNone := commitTx_slot_reaped c ms sg sPost hWr hd rfl hIsDup hZ
      rw [hNone] at hAt
      cases hAt
    obtain ⟨a'', hLk, hO', hD', _⟩ := hExtract hLamNz
    rw [hLk] at hAt
    cases Option.some.inj hAt
    exact ⟨hO', hD'⟩

/-! ### 2. Op 7 (`CloseVoteEscrow`) Step Facts -/

structure CloseEscrowStepFacts (c : Chain) (pid : Pubkey)
    (escrow owner dest : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  ownerSig : owner.key ∈ sg
  escOwn : (c.acctOrEmpty escrow.key).owner = pid
  escSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat
  escMagic : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC
  escOwner : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = owner.key
  escAmt0 : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount = 0
  escUnlocked : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).unlockSlot ≤ c.slot
  escPostNone : (runGov c pid (escrow :: owner :: dest :: rest) sg ix).accts escrow.key = none
  destPostLive : ∀ a, c.accts dest.key = some a → a.lamports ≠ 0 →
    ∃ a', (runGov c pid (escrow :: owner :: dest :: rest) sg ix).accts dest.key = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.lamports ≠ 0
  destPostData : ∀ a', (runGov c pid (escrow :: owner :: dest :: rest) sg ix).accts dest.key = some a' →
    a'.owner = (c.acctOrEmpty dest.key).owner ∧ a'.data = (c.acctOrEmpty dest.key).data
  frame : ∀ k, k ≠ escrow.key → k ≠ dest.key →
    let ms := escrow :: owner :: dest :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

private theorem closeEscrow_sym (input : Ptr) (s sPost : SvmState)
    (hSpLo : 41 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleCloseVoteEscrow input s = .ok () sPost) :
    ∃ (n : UInt64) (escrow : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (owner dest target : AccountView) (sMid : SvmState),
      Input.parseIxOnly input s = .ok (n, escrow, ix, progId) s ∧
      AccountView.nextCursor escrow s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dest s ∧
      readPubkey s (AccountView.ownerPtr escrow) = readPubkey s progId ∧
      s.readU64 (escrow + ABI.accDataLenOffset) = VoteEscrow.size ∧
      s.readU32 (AccountView.dataPtr escrow) = GOV_ESCROW_MAGIC ∧
      s.readU8 (escrow + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr escrow + VoteEscrow.ownerOff) = readPubkey s (AccountView.keyPtr owner) ∧
      s.readU64 (AccountView.dataPtr escrow + VoteEscrow.amountOff) = 0 ∧
      s.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) ≤ s.slot ∧
      resolveDrainDest owner dest 1 GErr.aliased sMid = .ok target sMid ∧
      drainClosedAccount escrow target sMid = .ok () sPost ∧
      (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ SymExec.WSpan (AccountView.dataPtr escrow + VoteEscrow.amountOff) 8 x →
        ¬ SymExec.WSpan (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) 8 x →
        sMid.mem x = s.mem x) := by
  unfold handleCloseVoteEscrow checkRec at hOk
  svm_symexec hOk
  obtain ⟨target, sT, hRes, hDrain⟩ := (bind_ok_iff ..).mp hOk
  have hResEq := resolveDrainDest_state_eq hRes
  subst hResEq
  have hMag : s.readU32 (AccountView.dataPtr escrow) = GOV_ESCROW_MAGIC := by
    simpa [UInt64.add_zero] using hreq_3
  refine ⟨_, _, _, _, _, _, target, _, hparse, hcursor, hcursor_1, hreq_1, hreq_2, hMag,
    hreq_4, hreq_5, hkey, hreq_6, hreq_7, hRes, hDrain, fun x hx hN1 hN2 => ?_⟩
  refine hframe.mem x (by
    intro hBad
    rcases hBad with hLt | hW1 | hW2
    · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · exact hN1 hW1
    · exact hN2 hW2)

theorem closeEscrow_step_facts {c : Chain} {pid : Pubkey}
    {escrow owner dest : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (escrow :: owner :: dest :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 7)
    (hOk : govOk c pid (escrow :: owner :: dest :: rest) sg ix = true) :
    CloseEscrowStepFacts c pid escrow owner dest rest sg ix := by
  let ms := escrow :: owner :: dest :: rest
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
    have hCommit : runGov c pid (escrow :: owner :: dest :: rest) sg ix = commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hRun : handleCloseVoteEscrow ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    obtain ⟨n, ePtr, ixS, pId, oPtr, dPtr, target, sMid, hParse, hN1, hN2,
      hEOwn, hESz, hEMag, hEWr, hOSig, hEOwner, hEAmt0, hEUnl, hRes, hDrain, hMidMem⟩ :=
      closeEscrow_sym ACC_MEM_LO b.sPre sPost (show _ ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hRun
    have hP0 := (TxForward.fwd_parseIxOnly b).run
    rw [hP0] at hParse
    have hT := Prod.mk.inj (SvmStep.ok.inj hParse).1
    have hT2 := Prod.mk.inj hT.2
    have hT3 := Prod.mk.inj hT2.2
    rcases hT with ⟨rfl, _⟩
    rcases hT2 with ⟨hE, _⟩
    rcases hT3 with ⟨hIx, hPid⟩
    subst hE
    subst hIx
    subst hPid
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF0 : SlotFacts b 0 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨0, by simp [ms]⟩)
    have hF1 : SlotFacts b 1 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨1, by simp [ms]⟩)
    have hF2 : SlotFacts b 2 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨2, by simp [ms]⟩)
    have hP1 := (TxForward.fwd_nextCursor b (i := 0) (by simp [ms])).run
    rw [hP1] at hN1
    have hO : oPtr = b.slotPtr 1 := (SvmStep.ok.inj hN1).1.symm
    subst hO
    have hP2 := (TxForward.fwd_nextCursor b (i := 1) (by simp [ms])).run
    rw [hP2] at hN2
    have hD : dPtr = b.slotPtr 2 := (SvmStep.ok.inj hN2).1.symm
    subst hD
    have hIsDup : ∀ (j : Nat) (hj : j < ms.length),
        ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false :=
      fun _ hj => slot_isDup_false (pid := pid) hB hj
    have hSlotLo : ∀ (j : Nat) (hj : j < ms.length), ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat :=
      fun j hj => (b.slot_info (hNd ⟨j, hj⟩)).1
    have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
    have hAccLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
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
    have hESzNat : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size := hF0.dataLen.symm.trans hESz
      have hLt := acct_size_lt_pow64 hB.1 (m := escrow) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hMidSlot : ∀ (j : Nat) (hj : j < ms.length), j ≠ 0 →
        ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
          sMid.mem x = b.sPre.mem x := by
      intro j hj hne x hxLo hxHi
      refine hMidMem x (Nat.le_trans (hSlotLo j hj) hxLo) ?_ ?_
      · intro hW
        unfold SymExec.WSpan at hW
        have hxLt := x.toNat_lt
        have hF := hF0.fits
        have hEscS : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hESzNat
        have hP : (AccountView.dataPtr (b.slotPtr 0) + VoteEscrow.amountOff).toNat = (b.slotPtr 0).toNat + 160 := by
          unfold AccountView.dataPtr VoteEscrow.amountOff
          have h72 : (72 : UInt64).toNat = 72 := rfl
          have hA : (b.slotPtr 0 + ABI.accDataOffset).toNat = (b.slotPtr 0).toNat + 88 := by
            rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
          rw [UInt64.toNat_add, hA, h72, Nat.mod_eq_of_lt (by omega)]
        exact hSlotDisj j 0 hj (by simp [ms]) hne x hxLo (by omega) (by omega) (by omega)
      · intro hW
        unfold SymExec.WSpan at hW
        have hxLt := x.toNat_lt
        have hF := hF0.fits
        have hEscS : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hESzNat
        have hP : (AccountView.dataPtr (b.slotPtr 0) + VoteEscrow.unlockSlotOff).toNat = (b.slotPtr 0).toNat + 168 := by
          unfold AccountView.dataPtr VoteEscrow.unlockSlotOff
          have h80 : (80 : UInt64).toNat = 80 := rfl
          have hA : (b.slotPtr 0 + ABI.accDataOffset).toNat = (b.slotPtr 0).toNat + 88 := by
            rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
          rw [UInt64.toNat_add, hA, h80, Nat.mod_eq_of_lt (by omega)]
        exact hSlotDisj j 0 hj (by simp [ms]) hne x hxLo (by omega) (by omega) (by omega)
    have hTag2 : sMid.readU8 (b.slotPtr 2) = 0xFF := by
      have hM : sMid.mem (b.slotPtr 2) = b.sPre.mem (b.slotPtr 2) :=
        hMidSlot 2 (by simp [ms]) (by decide) (b.slotPtr 2) (Nat.le_refl _) (by omega)
      exact hM.trans hF2.marker
    obtain ⟨rfl, _⟩ := resolveDrainDest_nonDup hTag2 hRes
    obtain ⟨hDWrMid, hLamNoOv, hSPost⟩ := drainClosedAccount_sym hDrain
    have hDWrMeta : metaIsWritable ms dest.key = true := by
      have hM : sMid.mem (b.slotPtr 2 + ABI.accIsWritableOffset) =
          b.sPre.mem (b.slotPtr 2 + ABI.accIsWritableOffset) := by
        have h2 : (ABI.accIsWritableOffset).toNat = 2 := rfl
        have := hF2.fits
        have hP : (b.slotPtr 2 + ABI.accIsWritableOffset).toNat = (b.slotPtr 2).toNat + 2 := by
          rw [UInt64.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
        exact hMidSlot 2 (by simp [ms]) (by decide) _ (by omega) (by omega)
      have hWPre : b.sPre.readU8 (b.slotPtr 2 + ABI.accIsWritableOffset) ≠ 0 := by
        change sMid.mem (b.slotPtr 2 + ABI.accIsWritableOffset) ≠ 0 at hDWrMid
        rwa [hM] at hDWrMid
      exact hF2.writable.mp hWPre
    have hEWrMeta : metaIsWritable ms escrow.key = true := hF0.writable.mp hEWr
    have hOSigMem : owner.key ∈ sg := hF1.signer.mp hOSig
    have hPostMem : ∀ x : Ptr,
        ¬ SymExec.WSpan (b.slotPtr 2 + ABI.accLamportsOffset) 8 x →
        ¬ SymExec.WSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x →
        ¬ SymExec.WSpan (AccountView.dataPtr (b.slotPtr 0)) 4 x →
        sPost.mem x = sMid.mem x := by
      intro x hN2 hN0 hND
      rw [hSPost]
      rw [SymExec.mem_writeU32_of_not_wspan _ _ hND,
        SymExec.mem_writeU64_of_not_wspan _ _ hN0,
        SymExec.mem_writeU64_of_not_wspan _ _ hN2]
    have hDestLamPre : sMid.readU64 (b.slotPtr 2 + ABI.accLamportsOffset) = (c.acctOrEmpty dest.key).lamports :=
      (slot_u64_eq (off := ABI.accLamportsOffset) (by
        have := hF2.fits
        omega) (by omega) (hMidSlot 2 (by simp [ms]) (by decide))).trans hF2.lamports
    have hDestLamPost : sPost.readU64 (b.slotPtr 2 + ABI.accLamportsOffset) =
        sMid.readU64 (b.slotPtr 2 + ABI.accLamportsOffset) +
          sMid.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) := by
      have hF2F := hF2.fits
      have hF0F := hF0.fits
      have hEscS : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hESzNat
      have hP2 : (b.slotPtr 2 + ABI.accLamportsOffset).toNat = (b.slotPtr 2).toNat + 72 := by
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hP0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := by
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hDp0 : (AccountView.dataPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 88 := by
        unfold AccountView.dataPtr
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hEq1 : sPost.readU64 (b.slotPtr 2 + ABI.accLamportsOffset) =
          (sMid.writeU64 (b.slotPtr 2 + ABI.accLamportsOffset)
            (sMid.readU64 (b.slotPtr 2 + ABI.accLamportsOffset) +
              sMid.readU64 (b.slotPtr 0 + ABI.accLamportsOffset))).readU64 (b.slotPtr 2 + ABI.accLamportsOffset) := by
        rw [hSPost]
        refine mem_eq_u64_span (by omega) (fun x hx => by
          unfold inSpan at hx
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hxLt := x.toNat_lt
          have hND : ¬ SymExec.WSpan (AccountView.dataPtr (b.slotPtr 0)) 4 x := by
            intro hW
            unfold SymExec.WSpan at hW
            exact hSlotDisj 2 0 (by simp [ms]) (by simp [ms]) (by decide) x (by omega) (by omega) (by omega) (by omega)
          have hN0 : ¬ SymExec.WSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x := by
            intro hW
            unfold SymExec.WSpan at hW
            exact hSlotDisj 2 0 (by simp [ms]) (by simp [ms]) (by decide) x (by omega) (by omega) (by omega) (by omega)
          rw [SymExec.mem_writeU32_of_not_wspan _ _ hND, SymExec.mem_writeU64_of_not_wspan _ _ hN0])
      exact hEq1.trans (readU64_writeU64_same' _ _ _)
    have hEscLam0 : sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = 0 := by
      have hF0F := hF0.fits
      have hP0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := by
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hDp0 : (AccountView.dataPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 88 := by
        unfold AccountView.dataPtr
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hEq1 : sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) =
          ((sMid.writeU64 (b.slotPtr 2 + ABI.accLamportsOffset)
            (sMid.readU64 (b.slotPtr 2 + ABI.accLamportsOffset) +
              sMid.readU64 (b.slotPtr 0 + ABI.accLamportsOffset))).writeU64
            (b.slotPtr 0 + ABI.accLamportsOffset) 0).readU64 (b.slotPtr 0 + ABI.accLamportsOffset) := by
        rw [hSPost]
        refine mem_eq_u64_span (by omega) (fun x hx => by
          unfold inSpan at hx
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hxLt := x.toNat_lt
          have hND : ¬ SymExec.WSpan (AccountView.dataPtr (b.slotPtr 0)) 4 x := by
            intro hW
            unfold SymExec.WSpan at hW
            omega
          exact SymExec.mem_writeU32_of_not_wspan _ _ hND)
      exact hEq1.trans (readU64_writeU64_same' _ _ _)
    have hDestSpec := commit_drain_dest (pid := pid) (dIdx := 2) hB (by simp [ms]) hF2 hDWrMeta (by
      intro x hx1 hx2 hOut
      change (b.slotPtr 2).toNat ≤ x.toNat at hx1
      change x.toNat < (b.slotPtr 2).toNat + 88 + (b.acct ⟨2, by simp [ms]⟩).data.size at hx2
      change x.toNat < (b.slotPtr 2).toNat + 72 ∨ (b.slotPtr 2).toNat + 80 ≤ x.toNat at hOut
      have hF2F := hF2.fits
      have hF0F := hF0.fits
      have hEscS : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hESzNat
      have hxLt := x.toNat_lt
      have hP2 : (b.slotPtr 2 + ABI.accLamportsOffset).toNat = (b.slotPtr 2).toNat + 72 := by
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hP0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := by
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hDp0 : (AccountView.dataPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 88 := by
        unfold AccountView.dataPtr
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      refine (hPostMem x ?_ ?_ ?_).trans (hMidSlot 2 (by simp [ms]) (by decide) x hx1 hx2)
      · intro hW
        unfold SymExec.WSpan at hW
        omega
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj 2 0 (by simp [ms]) (by simp [ms]) (by decide) x hx1 (by omega) (by omega) (by omega)
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj 2 0 (by simp [ms]) (by simp [ms]) (by decide) x hx1 (by omega) (by omega) (by omega)) (by
      change (sPost.readU64 (b.slotPtr 2 + ABI.accLamportsOffset)).toNat ≥ (c.acctOrEmpty dest.key).lamports.toNat
      rw [hDestLamPost, UInt64.toNat_add, Nat.mod_eq_of_lt hLamNoOv, hDestLamPre]
      omega)
    refine ⟨hOSigMem, hF0.owner.symm.trans (hEOwn.trans b.lift_progId), hESzNat, ?_, ?_, ?_, ?_, ?_,
      by
      rw [hCommit]
      exact hDestSpec.1, by
      rw [hCommit]
      exact hDestSpec.2, ?_⟩
    · have hR0 := hF0.readU32 0 (by
        change 4 ≤ (c.acctOrEmpty escrow.key).data.size
        rw [hESzNat]
        decide)
      simp only [UInt64.add_zero] at hR0
      exact hR0.symm.trans hEMag
    · exact (hF0.readPubkey 40 (by
        change 72 ≤ (c.acctOrEmpty escrow.key).data.size
        rw [hESzNat]
        decide)).symm.trans (hEOwner.trans hF1.key)
    · exact (hF0.readU64 72 (by
        change 80 ≤ (c.acctOrEmpty escrow.key).data.size
        rw [hESzNat]
        decide)).symm.trans hEAmt0
    · have hU := hF0.readU64 80 (by
        change 88 ≤ (c.acctOrEmpty escrow.key).data.size
        rw [hESzNat]
        decide)
      rwa [hU] at hEUnl
    · rw [hCommit]
      exact commitTx_slot_reaped c ms sg sPost hEWrMeta (by simp [ms] : 0 < ms.length)
        rfl (hIsDup 0 (by simp [ms])) hEscLam0
    · intro k hNeE hNeD
      dsimp only
      rw [hCommit]
      refine commit_slot_frame (pid := pid) (sPost := sPost) hB (fun j hj hk y hy1 hy2 => ?_)
      have hj0 : j ≠ 0 := fun hEq => by
        subst hEq
        exact hNeE hk.symm
      have hj2 : j ≠ 2 := fun hEq => by
        subst hEq
        exact hNeD hk.symm
      change (b.slotPtr j).toNat + 40 ≤ y.toNat at hy1
      have hSzEq : (c.acctOrEmpty k).data.size = (b.acct ⟨j, hj⟩).data.size := by
        change (c.acctOrEmpty k).data.size = (c.acctOrEmpty (ms[j]'hj).key).data.size
        rw [hk]
      change y.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size at hy2
      have hF2F := hF2.fits
      have hF0F := hF0.fits
      have hEscS : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hESzNat
      have hyLt := y.toNat_lt
      have hP2 : (b.slotPtr 2 + ABI.accLamportsOffset).toNat = (b.slotPtr 2).toNat + 72 := by
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hP0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := by
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hDp0 : (AccountView.dataPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 88 := by
        unfold AccountView.dataPtr
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      refine (hPostMem y ?_ ?_ ?_).trans (hMidSlot j hj hj0 y (by omega) (by omega))
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj j 2 hj (by simp [ms]) hj2 y (by omega) (by omega) (by omega) (by omega)
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj j 0 hj (by simp [ms]) hj0 y (by omega) (by omega) (by omega) (by omega)
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj j 0 hj (by simp [ms]) hj0 y (by omega) (by omega) (by omega) (by omega)

/-! ### 3. Op 8 (`CloseVoteRecord`) & Op 9 (`CloseProposal`) Step Facts -/

structure CloseVoteRecStepFacts (c : Chain) (pid : Pubkey)
    (voteRec prop voter dest : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  vrSz : (c.acctOrEmpty voteRec.key).data.size = VoteRecord.size.toNat
  vrPostNone : (runGov c pid (voteRec :: prop :: voter :: dest :: rest) sg ix).accts voteRec.key = none
  destPostLive : ∀ a, c.accts dest.key = some a → a.lamports ≠ 0 →
    ∃ a', (runGov c pid (voteRec :: prop :: voter :: dest :: rest) sg ix).accts dest.key = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.lamports ≠ 0
  destPostData : ∀ a', (runGov c pid (voteRec :: prop :: voter :: dest :: rest) sg ix).accts dest.key = some a' →
    a'.owner = (c.acctOrEmpty dest.key).owner ∧ a'.data = (c.acctOrEmpty dest.key).data
  frame : ∀ k, k ≠ voteRec.key → k ≠ dest.key →
    let ms := voteRec :: prop :: voter :: dest :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

structure ClosePropStepFacts (c : Chain) (pid : Pubkey)
    (prop realm dest : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  propSz : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat
  propPostNone : (runGov c pid (prop :: realm :: dest :: rest) sg ix).accts prop.key = none
  destPostLive : ∀ a, c.accts dest.key = some a → a.lamports ≠ 0 →
    ∃ a', (runGov c pid (prop :: realm :: dest :: rest) sg ix).accts dest.key = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.lamports ≠ 0
  destPostData : ∀ a', (runGov c pid (prop :: realm :: dest :: rest) sg ix).accts dest.key = some a' →
    a'.owner = (c.acctOrEmpty dest.key).owner ∧ a'.data = (c.acctOrEmpty dest.key).data
  frame : ∀ k, k ≠ prop.key → k ≠ dest.key →
    let ms := prop :: realm :: dest :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

/-- Generic post-commit close lemma for Op 8 and Op 9 once symbolic execution yields `drainClosedAccount`. -/
private theorem commit_close_generic {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sMid sPost : SvmState} {dIdx : Nat} {sz0 : Nat}
    (hB : GovTxBounds c ms sg ix) (h0 : 0 < ms.length) (hd : dIdx < ms.length) (hdNe : dIdx ≠ 0)
    (hSz0 : (c.acctOrEmpty (ms[0]'h0).key).data.size = sz0) (hSz0Ge : 4 ≤ sz0)
    (hWr0 : metaIsWritable ms (ms[0]'h0).key = true)
    (hMidSlot : ∀ (j : Nat) (hj : j < ms.length), j ≠ 0 →
      ∀ x : Ptr, ((canonical hB.1 pid).slotPtr j).toNat ≤ x.toNat →
        x.toNat < ((canonical hB.1 pid).slotPtr j).toNat + 88 + ((canonical hB.1 pid).acct ⟨j, hj⟩).data.size →
        sMid.mem x = (canonical hB.1 pid).sPre.mem x)
    (hDrain : drainClosedAccount ((canonical hB.1 pid).slotPtr 0)
      ((canonical hB.1 pid).slotPtr dIdx) sMid = .ok () sPost) :
    (commitTx c ms sg sPost).accts (ms[0]'h0).key = none ∧
    (∀ a, c.accts (ms[dIdx]'hd).key = some a → a.lamports ≠ 0 →
      ∃ a', (commitTx c ms sg sPost).accts (ms[dIdx]'hd).key = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data ∧ a'.lamports ≠ 0) ∧
    (∀ a', (commitTx c ms sg sPost).accts (ms[dIdx]'hd).key = some a' →
      a'.owner = (c.acctOrEmpty (ms[dIdx]'hd).key).owner ∧
      a'.data = (c.acctOrEmpty (ms[dIdx]'hd).key).data) ∧
    (∀ k, k ≠ (ms[0]'h0).key → k ≠ (ms[dIdx]'hd).key →
      (commitTx c ms sg sPost).accts k = c.accts k ∨
        ((commitTx c ms sg sPost).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)) := by
  let b := canonical hB.1 pid
  change ∀ (j : Nat) (hj : j < ms.length), j ≠ 0 →
      ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat →
        x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
        sMid.mem x = b.sPre.mem x at hMidSlot
  change drainClosedAccount (b.slotPtr 0) (b.slotPtr dIdx) sMid = .ok () sPost at hDrain
  have hNd := slot_nonDup_all (pid := pid) hB
  have hF0 : SlotFacts b 0 h0 := slotFacts b h0 (hNd ⟨0, h0⟩)
  have hFd : SlotFacts b dIdx hd := slotFacts b hd (hNd ⟨dIdx, hd⟩)
  have hIsDup : ∀ (j : Nat) (hj : j < ms.length),
      ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false :=
    fun _ hj => slot_isDup_false (pid := pid) hB hj
  have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
  have hAccLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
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
  obtain ⟨hDWrMid, hLamNoOv, hSPost⟩ := drainClosedAccount_sym hDrain
  have hDWrMeta : metaIsWritable ms (ms[dIdx]'hd).key = true := by
    have hM : sMid.mem (b.slotPtr dIdx + ABI.accIsWritableOffset) =
        b.sPre.mem (b.slotPtr dIdx + ABI.accIsWritableOffset) := by
      have h2 : (ABI.accIsWritableOffset).toNat = 2 := rfl
      have := hFd.fits
      have hP : (b.slotPtr dIdx + ABI.accIsWritableOffset).toNat = (b.slotPtr dIdx).toNat + 2 := by
        rw [UInt64.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
      exact hMidSlot dIdx hd hdNe _ (by omega) (by omega)
    have hWPre : b.sPre.readU8 (b.slotPtr dIdx + ABI.accIsWritableOffset) ≠ 0 := by
      change sMid.mem (b.slotPtr dIdx + ABI.accIsWritableOffset) ≠ 0 at hDWrMid
      rwa [hM] at hDWrMid
    exact hFd.writable.mp hWPre
  have hPostMem : ∀ x : Ptr,
      ¬ SymExec.WSpan (b.slotPtr dIdx + ABI.accLamportsOffset) 8 x →
      ¬ SymExec.WSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x →
      ¬ SymExec.WSpan (AccountView.dataPtr (b.slotPtr 0)) 4 x →
      sPost.mem x = sMid.mem x := by
    intro x hNd' hN0 hND
    rw [hSPost]
    rw [SymExec.mem_writeU32_of_not_wspan _ _ hND,
      SymExec.mem_writeU64_of_not_wspan _ _ hN0,
      SymExec.mem_writeU64_of_not_wspan _ _ hNd']
  have hF0F := hF0.fits
  have hFdF := hFd.fits
  have hS0 : (b.acct ⟨0, h0⟩).data.size = sz0 := hSz0
  have hPd : (b.slotPtr dIdx + ABI.accLamportsOffset).toNat = (b.slotPtr dIdx).toNat + 72 := by
    rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
  have hP0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := by
    rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
  have hDp0 : (AccountView.dataPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
  have hDestLamPre : sMid.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) =
      (c.acctOrEmpty (ms[dIdx]'hd).key).lamports :=
    (slot_u64_eq (off := ABI.accLamportsOffset) (by omega) (by
      change (ABI.accLamportsOffset).toNat + 8 ≤ 88 + (b.acct ⟨dIdx, hd⟩).data.size
      omega) (hMidSlot dIdx hd hdNe)).trans hFd.lamports
  have hDestLamPost : sPost.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) =
      sMid.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) +
        sMid.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) := by
    have hEq1 : sPost.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) =
        (sMid.writeU64 (b.slotPtr dIdx + ABI.accLamportsOffset)
          (sMid.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) +
            sMid.readU64 (b.slotPtr 0 + ABI.accLamportsOffset))).readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) := by
      rw [hSPost]
      refine mem_eq_u64_span (by omega) (fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hxLt := x.toNat_lt
        have hND : ¬ SymExec.WSpan (AccountView.dataPtr (b.slotPtr 0)) 4 x := by
          intro hW
          unfold SymExec.WSpan at hW
          exact hSlotDisj dIdx 0 hd h0 hdNe x (by omega) (by omega) (by omega) (by omega)
        have hN0 : ¬ SymExec.WSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x := by
          intro hW
          unfold SymExec.WSpan at hW
          exact hSlotDisj dIdx 0 hd h0 hdNe x (by omega) (by omega) (by omega) (by omega)
        rw [SymExec.mem_writeU32_of_not_wspan _ _ hND, SymExec.mem_writeU64_of_not_wspan _ _ hN0])
    exact hEq1.trans (readU64_writeU64_same' _ _ _)
  have hLam0 : sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = 0 := by
    have hEq1 : sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) =
        ((sMid.writeU64 (b.slotPtr dIdx + ABI.accLamportsOffset)
          (sMid.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset) +
            sMid.readU64 (b.slotPtr 0 + ABI.accLamportsOffset))).writeU64
          (b.slotPtr 0 + ABI.accLamportsOffset) 0).readU64 (b.slotPtr 0 + ABI.accLamportsOffset) := by
      rw [hSPost]
      refine mem_eq_u64_span (by omega) (fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hxLt := x.toNat_lt
        have hND : ¬ SymExec.WSpan (AccountView.dataPtr (b.slotPtr 0)) 4 x := by
          intro hW
          unfold SymExec.WSpan at hW
          omega
        exact SymExec.mem_writeU32_of_not_wspan _ _ hND)
    exact hEq1.trans (readU64_writeU64_same' _ _ _)
  have hDestSpec := commit_drain_dest (pid := pid) (dIdx := dIdx) hB hd hFd hDWrMeta (by
    intro x hx1 hx2 hOut
    change (b.slotPtr dIdx).toNat ≤ x.toNat at hx1
    change x.toNat < (b.slotPtr dIdx).toNat + 88 + (b.acct ⟨dIdx, hd⟩).data.size at hx2
    change x.toNat < (b.slotPtr dIdx).toNat + 72 ∨ (b.slotPtr dIdx).toNat + 80 ≤ x.toNat at hOut
    have hxLt := x.toNat_lt
    refine (hPostMem x ?_ ?_ ?_).trans (hMidSlot dIdx hd hdNe x hx1 hx2)
    · intro hW
      unfold SymExec.WSpan at hW
      omega
    · intro hW
      unfold SymExec.WSpan at hW
      exact hSlotDisj dIdx 0 hd h0 hdNe x hx1 (by omega) (by omega) (by omega)
    · intro hW
      unfold SymExec.WSpan at hW
      exact hSlotDisj dIdx 0 hd h0 hdNe x hx1 (by omega) (by omega) (by omega)) (by
    change (sPost.readU64 (b.slotPtr dIdx + ABI.accLamportsOffset)).toNat ≥
      (c.acctOrEmpty (ms[dIdx]'hd).key).lamports.toNat
    rw [hDestLamPost, UInt64.toNat_add, Nat.mod_eq_of_lt hLamNoOv, hDestLamPre]
    omega)
  refine ⟨commitTx_slot_reaped c ms sg sPost hWr0 h0 rfl (hIsDup 0 h0) hLam0,
    hDestSpec.1, hDestSpec.2, ?_⟩
  intro k hNe0 hNed
  refine commit_slot_frame (pid := pid) (sPost := sPost) hB (fun j hj hk y hy1 hy2 => ?_)
  have hj0 : j ≠ 0 := fun hEq => by
    subst hEq
    exact hNe0 hk.symm
  have hjd : j ≠ dIdx := fun hEq => by
    subst hEq
    exact hNed hk.symm
  change (b.slotPtr j).toNat + 40 ≤ y.toNat at hy1
  have hSzEq : (c.acctOrEmpty k).data.size = (b.acct ⟨j, hj⟩).data.size := by
    change (c.acctOrEmpty k).data.size = (c.acctOrEmpty (ms[j]'hj).key).data.size
    rw [hk]
  change y.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size at hy2
  have hyLt := y.toNat_lt
  refine (hPostMem y ?_ ?_ ?_).trans (hMidSlot j hj hj0 y (by omega) (by omega))
  · intro hW
    unfold SymExec.WSpan at hW
    exact hSlotDisj j dIdx hj hd hjd y (by omega) (by omega) (by omega) (by omega)
  · intro hW
    unfold SymExec.WSpan at hW
    exact hSlotDisj j 0 hj h0 hj0 y (by omega) (by omega) (by omega) (by omega)
  · intro hW
    unfold SymExec.WSpan at hW
    exact hSlotDisj j 0 hj h0 hj0 y (by omega) (by omega) (by omega) (by omega)

private theorem closeVoteRec_sym (input : Ptr) (s sPost : SvmState)
    (hLo : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleCloseVoteRecord input s = .ok () sPost) :
    ∃ (n : UInt64) (voteRec : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (prop voter dest target : AccountView) (sMid : SvmState),
      Input.parseIxOnly input s = .ok (n, voteRec, ix, progId) s ∧
      AccountView.nextCursor voteRec s = .ok prop s ∧
      AccountView.nextCursor prop s = .ok voter s ∧
      AccountView.nextCursor voter s = .ok dest s ∧
      s.readU64 (voteRec + ABI.accDataLenOffset) = VoteRecord.size ∧
      (ACC_MEM_LO.toNat ≤ (voteRec + ABI.accIsWritableOffset).toNat →
        s.readU8 (voteRec + ABI.accIsWritableOffset) ≠ 0) ∧
      resolveDrainDest voter dest 2 GErr.aliased sMid = .ok target sMid ∧
      drainClosedAccount voteRec target sMid = .ok () sPost ∧
      (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ SymExec.WSpan (AccountView.dataPtr voteRec + VoteRecord.votedOff) 1 x →
        sMid.mem x = s.mem x) := by
  unfold handleCloseVoteRecord checkRec checkPdaKey at hOk
  svm_symexec hOk
  obtain ⟨buf, sPda, hPda, hTail⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, _, hPdaSpLo, hPdaSpHi, hPdaMem⟩ := derivePda_ok (by omega) hHi hPda
  svm_symexec +split hTail
  all_goals
    obtain ⟨target, sT, hRes, hDrain⟩ := (bind_ok_iff ..).mp hTail
    have hResEq := resolveDrainDest_state_eq hRes
    subst hResEq
    refine ⟨_, _, _, _, _, _, _, target, _, hparse, hcursor, hcursor_1, hcursor_2, hreq_2,
      fun hLoW => by
        have hM := hPdaMem (voteRec + ABI.accIsWritableOffset) hLoW
        change sPda.mem (voteRec + ABI.accIsWritableOffset) ≠ 0 at hreq_5
        rwa [hM] at hreq_5,
      hRes, hDrain, fun x hx hNW => ?_⟩
    have h1 := hframe.mem x (by
      intro hBad
      rcases hBad with hLt | hW
      · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega
      · exact hNW hW)
    exact h1.trans (hPdaMem x hx)

theorem closeVoteRec_step_facts {c : Chain} {pid : Pubkey}
    {voteRec prop voter dest : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (voteRec :: prop :: voter :: dest :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 8)
    (hOk : govOk c pid (voteRec :: prop :: voter :: dest :: rest) sg ix = true) :
    CloseVoteRecStepFacts c pid voteRec prop voter dest rest sg ix := by
  let ms := voteRec :: prop :: voter :: dest :: rest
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
    have hCommit : runGov c pid (voteRec :: prop :: voter :: dest :: rest) sg ix = commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hRun : handleCloseVoteRecord ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    obtain ⟨n, vrPtr, ixS, pId, pPtr, vPtr, dPtr, target, sMid, hParse, hN1, hN2, hN3,
      hVrSz, hVrWr, hRes, hDrain, hMidMem⟩ :=
      closeVoteRec_sym ACC_MEM_LO b.sPre sPost (show _ ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hRun
    have hP0 := (TxForward.fwd_parseIxOnly b).run
    rw [hP0] at hParse
    have hT := Prod.mk.inj (SvmStep.ok.inj hParse).1
    have hT2 := Prod.mk.inj hT.2
    have hT3 := Prod.mk.inj hT2.2
    rcases hT with ⟨rfl, _⟩
    rcases hT2 with ⟨hVR, _⟩
    rcases hT3 with ⟨hIx, hPid⟩
    subst hVR
    subst hIx
    subst hPid
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF0 : SlotFacts b 0 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨0, by simp [ms]⟩)
    have hP1 := (TxForward.fwd_nextCursor b (i := 0) (by simp [ms])).run
    rw [hP1] at hN1
    have hP : pPtr = b.slotPtr 1 := (SvmStep.ok.inj hN1).1.symm
    subst hP
    have hP2 := (TxForward.fwd_nextCursor b (i := 1) (by simp [ms])).run
    rw [hP2] at hN2
    have hV : vPtr = b.slotPtr 2 := (SvmStep.ok.inj hN2).1.symm
    subst hV
    have hP3 := (TxForward.fwd_nextCursor b (i := 2) (by simp [ms])).run
    rw [hP3] at hN3
    have hD : dPtr = b.slotPtr 3 := (SvmStep.ok.inj hN3).1.symm
    subst hD
    have hVrSzNat : (c.acctOrEmpty voteRec.key).data.size = VoteRecord.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty voteRec.key).data.size = VoteRecord.size := hF0.dataLen.symm.trans hVrSz
      have hLt := acct_size_lt_pow64 hB.1 (m := voteRec) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hVrWrMeta : metaIsWritable ms voteRec.key = true := hF0.writable.mp (hVrWr (by
      have hSlotLo0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := (b.slot_info (hNd ⟨0, by simp [ms]⟩)).1
      have hF0F := hF0.fits
      have h2 : ABI.accIsWritableOffset.toNat = 2 := rfl
      rw [UInt64.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
      omega))
    have hMidSlot : ∀ (j : Nat) (hj : j < ms.length), j ≠ 0 →
        ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
          sMid.mem x = b.sPre.mem x := by
      intro j hj hne x hxLo hxHi
      have hSlotLo : ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat := (b.slot_info (hNd ⟨j, hj⟩)).1
      refine hMidMem x (Nat.le_trans hSlotLo hxLo) ?_
      intro hW
      unfold SymExec.WSpan at hW
      have hxLt := x.toNat_lt
      have hF := hF0.fits
      have hVrS : (b.acct ⟨0, by simp [ms]⟩).data.size = 80 := hVrSzNat
      have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
      have hP : (AccountView.dataPtr (b.slotPtr 0) + VoteRecord.votedOff).toNat = (b.slotPtr 0).toNat + 92 := by
        unfold AccountView.dataPtr VoteRecord.votedOff
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have hA : (b.slotPtr 0 + ABI.accDataOffset).toNat = (b.slotPtr 0).toNat + 88 := by
          rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.toNat_add, hA, h4, Nat.mod_eq_of_lt (by omega)]
      have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1 hj (by simp [ms]) hne
        (slot_isDup_false (pid := pid) hB hj) (slot_isDup_false (pid := pid) hB (by simp [ms]))
      change ((b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr 0).toNat ∨
        (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by simp [ms]⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr j).toNat) at hDj
      have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rcases hDj with h1 | h2
      · omega
      · omega
    have hTag3 : sMid.readU8 (b.slotPtr 3) = 0xFF := by
      have hM : sMid.mem (b.slotPtr 3) = b.sPre.mem (b.slotPtr 3) :=
        hMidSlot 3 (by simp [ms]) (by decide) (b.slotPtr 3) (Nat.le_refl _) (by omega)
      exact hM.trans (slotFacts b (by simp [ms]) (hNd ⟨3, by simp [ms]⟩)).marker
    obtain ⟨rfl, _⟩ := resolveDrainDest_nonDup hTag3 hRes
    have hGen := commit_close_generic (pid := pid) (dIdx := 3) (sz0 := VoteRecord.size.toNat)
      hB (by simp [ms]) (by simp [ms]) (by decide) hVrSzNat (by decide) hVrWrMeta hMidSlot hDrain
    exact ⟨hVrSzNat, by
      rw [hCommit]
      exact hGen.1, by
      rw [hCommit]
      exact hGen.2.1, by
      rw [hCommit]
      exact hGen.2.2.1, by
      intro k h1 h2
      dsimp only
      rw [hCommit]
      exact hGen.2.2.2 k h1 h2⟩

private theorem closeProp_sym (input : Ptr) (s sPost : SvmState)
    (hSpLo : 41 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleCloseProposal input s = .ok () sPost) :
    ∃ (n : UInt64) (prop : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (realm dest : AccountView) (sMid : SvmState),
      Input.parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
      AccountView.nextCursor prop s = .ok realm s ∧
      AccountView.nextCursor realm s = .ok dest s ∧
      s.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
      s.readU8 (prop + ABI.accIsWritableOffset) ≠ 0 ∧
      drainClosedAccount prop dest sMid = .ok () sPost ∧
      (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x) := by
  unfold handleCloseProposal checkRec finalizeEndSlot at hOk
  svm_symexec hOk
  refine ⟨_, _, _, _, _, _, s₁, hparse, hcursor, hcursor_1, hreq_2, hreq_7, hOk, fun x hx => ?_⟩
  refine hframe.mem x (by
    intro hBad
    rcases hBad with hLt | hF
    · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · exact False.elim hF)

theorem closeProp_step_facts {c : Chain} {pid : Pubkey}
    {prop realm dest : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (prop :: realm :: dest :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 9)
    (hOk : govOk c pid (prop :: realm :: dest :: rest) sg ix = true) :
    ClosePropStepFacts c pid prop realm dest rest sg ix := by
  let ms := prop :: realm :: dest :: rest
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
    have hCommit : runGov c pid (prop :: realm :: dest :: rest) sg ix = commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hRun : handleCloseProposal ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    obtain ⟨n, pPtr, ixS, pId, rPtr, dPtr, sMid, hParse, hN1, hN2, hPSz, hPWr, hDrain, hMidMem⟩ :=
      closeProp_sym ACC_MEM_LO b.sPre sPost (show _ ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hRun
    have hP0 := (TxForward.fwd_parseIxOnly b).run
    rw [hP0] at hParse
    have hT := Prod.mk.inj (SvmStep.ok.inj hParse).1
    have hT2 := Prod.mk.inj hT.2
    have hT3 := Prod.mk.inj hT2.2
    rcases hT with ⟨rfl, _⟩
    rcases hT2 with ⟨hP, _⟩
    rcases hT3 with ⟨hIx, hPid⟩
    subst hP
    subst hIx
    subst hPid
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF0 : SlotFacts b 0 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨0, by simp [ms]⟩)
    have hP1 := (TxForward.fwd_nextCursor b (i := 0) (by simp [ms])).run
    rw [hP1] at hN1
    have hR : rPtr = b.slotPtr 1 := (SvmStep.ok.inj hN1).1.symm
    subst hR
    have hP2 := (TxForward.fwd_nextCursor b (i := 1) (by simp [ms])).run
    rw [hP2] at hN2
    have hD : dPtr = b.slotPtr 2 := (SvmStep.ok.inj hN2).1.symm
    subst hD
    have hPSzNat : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty prop.key).data.size = GovProposal.size := hF0.dataLen.symm.trans hPSz
      have hLt := acct_size_lt_pow64 hB.1 (m := prop) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hPWrMeta : metaIsWritable ms prop.key = true := hF0.writable.mp hPWr
    have hMidSlot : ∀ (j : Nat) (hj : j < ms.length), j ≠ 0 →
        ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
          sMid.mem x = b.sPre.mem x := fun j hj _ x hxLo _ =>
      hMidMem x (Nat.le_trans (b.slot_info (hNd ⟨j, hj⟩)).1 hxLo)
    have hGen := commit_close_generic (pid := pid) (dIdx := 2) (sz0 := GovProposal.size.toNat)
      hB (by simp [ms]) (by simp [ms]) (by decide) hPSzNat (by decide) hPWrMeta hMidSlot hDrain
    exact ⟨hPSzNat, by
      rw [hCommit]
      exact hGen.1, by
      rw [hCommit]
      exact hGen.2.1, by
      rw [hCommit]
      exact hGen.2.2.1, by
      intro k h1 h2
      dsimp only
      rw [hCommit]
      exact hGen.2.2.2 k h1 h2⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
