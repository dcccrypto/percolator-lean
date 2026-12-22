import Percolator.Governance.Proofs.GovernanceHelpers

/-!
# Percolator.Governance.Proofs.GovernanceOpsInitCreate

Kernel-checked step specifications for Op 0 (`InitGovRealm`) and Op 3 (`CreateProposal`)
over REAL `Percolator.GovernanceModule.dispatch`.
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

/-! ### 1. Op 0 (`InitGovRealm`) Step Facts -/

structure InitRealmStepFacts (c : Chain) (pid : Pubkey)
    (realm mint vault tok : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  realmOwn : (c.acctOrEmpty realm.key).owner = pid
  realmSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat
  realmMagicPre : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = 0
  vaultOwn : (c.acctOrEmpty vault.key).owner = splTokenProgId
  vaultSz : (c.acctOrEmpty vault.key).data.size = 165
  vaultState : (c.acctOrEmpty vault.key).splState = 1
  vaultDel0 : (c.acctOrEmpty vault.key).splDelegateOpt = 0
  vaultClose0 : (c.acctOrEmpty vault.key).splCloseAuthOpt = 0
  realmPostLive : (c.acctOrEmpty realm.key).lamports ≠ 0 →
    let ms := realm :: mint :: vault :: tok :: rest
    ∃ r', (runGov c pid ms sg ix).accts realm.key = some r' ∧ r'.owner = pid ∧
      r'.data.size = GovRealm.size.toNat ∧ r'.lamports ≠ 0 ∧
      (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
      (GovRealm.readBytes r'.data).escrowVault = vault.key
  realmPostReaped : (c.acctOrEmpty realm.key).lamports = 0 →
    (runGov c pid (realm :: mint :: vault :: tok :: rest) sg ix).accts realm.key = none
  frame : ∀ k, k ≠ realm.key →
    let ms := realm :: mint :: vault :: tok :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

private theorem initRealm_sym (input : Ptr) (s sPost : SvmState)
    (hLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleInitGovRealm input s = .ok () sPost) :
    ∃ (n : UInt64) (realm : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (mint vault tokProg : AccountView),
      Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      AccountView.nextCursor realm s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vault s ∧
      AccountView.nextCursor vault s = .ok tokProg s ∧
      readPubkey s (AccountView.ownerPtr realm) = readPubkey s progId ∧
      s.readU64 (realm + ABI.accDataLenOffset) = GovRealm.size ∧
      s.readU32 (AccountView.dataPtr realm) = 0 ∧
      s.readU8 (realm + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      (ACC_MEM_LO.toNat ≤ vault.toNat → vault.toNat + 88 + 165 < 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr tokProg).toNat →
        (AccountView.keyPtr tokProg).toNat + 32 < 2 ^ 64 →
        readPubkey s (AccountView.ownerPtr vault) = splTokenProgId ∧
        s.readU64 (vault + ABI.accDataLenOffset) = 165 ∧
        s.readU8 (AccountView.dataPtr vault + 108) = 1 ∧
        s.readU32 (AccountView.dataPtr vault + 72) = 0 ∧
        s.readU32 (AccountView.dataPtr vault + 129) = 0) ∧
      ((AccountView.dataPtr realm).toNat + GovRealm.size.toNat < 2 ^ 64 →
        ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpan (AccountView.dataPtr realm) GovRealm.size x → sPost.mem x = s.mem x) ∧
      (ACC_MEM_LO.toNat ≤ (AccountView.dataPtr realm).toNat →
        (AccountView.dataPtr realm).toNat + GovRealm.size.toNat < 2 ^ 64 →
        spansDisjoint (AccountView.dataPtr realm) GovRealm.size (AccountView.keyPtr vault) 32 →
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr vault).toNat →
        (AccountView.keyPtr vault).toNat + 32 < 2 ^ 64 →
        sPost.readU32 (AccountView.dataPtr realm) = GOV_REALM_MAGIC ∧
        readPubkey sPost (AccountView.dataPtr realm + GovRealm.escrowVaultOff) =
          readPubkey s (AccountView.keyPtr vault)) := by
  unfold handleInitGovRealm checkRec checkSplMint checkSplAccount checkUserSplAccount at hOk
  svm_symexec hOk
  obtain ⟨buf, sPda, hPda, hTail⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, _, _, hPdaSpHi, hPdaMem⟩ := derivePda_ok hLo hHi hPda
  svm_symexec hTail
  have hMag0 : s.readU32 (AccountView.dataPtr realm) = 0 := by
    simpa [UInt64.add_zero] using hreq_3
  have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
  have hAccOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have hAccLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have hGRSz : GovRealm.size.toNat = 88 := rfl
  refine ⟨_, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hreq_1, hreq_2, hMag0,
    hreq_5, htokProg, ?_, ?_, ?_⟩
  · intro hVLo hVFit hTLo hTFit
    have hVMem : ∀ x : Ptr, vault.toNat ≤ x.toNat → x.toNat < vault.toNat + 88 + 165 →
        sPda.mem x = s.mem x := fun x hx1 _ => hPdaMem x (Nat.le_trans hVLo hx1)
    have hVOwnEq : readPubkey sPda (AccountView.ownerPtr vault) = readPubkey s (AccountView.ownerPtr vault) :=
      slot_pubkey_eq (sz := 165) (off := ABI.accOwnerOffset) hVFit (by omega) hVMem
    have hVLenEq : sPda.readU64 (vault + ABI.accDataLenOffset) = s.readU64 (vault + ABI.accDataLenOffset) :=
      slot_u64_eq (sz := 165) (off := ABI.accDataLenOffset) hVFit (by omega) hVMem
    have hTokKeyEq : readPubkey sPda (AccountView.keyPtr tokProg) = readPubkey s (AccountView.keyPtr tokProg) :=
      mem_eq_pubkey_span (by omega) (fun x hx => by
        unfold inSpan at hx
        exact hPdaMem x (by omega))
    have hDpV : (AccountView.dataPtr vault).toNat = vault.toNat + 88 := by
      unfold AccountView.dataPtr
      rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
    have hStEq : sPda.readU8 (AccountView.dataPtr vault + 108) = s.readU8 (AccountView.dataPtr vault + 108) := by
      have h108 : (108 : UInt64).toNat = 108 := rfl
      have hP : (AccountView.dataPtr vault + 108).toNat = vault.toNat + 196 := by
        rw [UInt64.toNat_add, hDpV, h108, Nat.mod_eq_of_lt (by omega)]
      exact hVMem _ (by omega) (by omega)
    have hDelEq : sPda.readU32 (AccountView.dataPtr vault + 72) = s.readU32 (AccountView.dataPtr vault + 72) := by
      have hA : AccountView.dataPtr vault + 72 = vault + 160 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      rw [hA]
      exact slot_u32_eq (sz := 165) (off := 160) hVFit (by decide) hVMem
    have hClsEq : sPda.readU32 (AccountView.dataPtr vault + 129) = s.readU32 (AccountView.dataPtr vault + 129) := by
      have hA : AccountView.dataPtr vault + 129 = vault + 217 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      rw [hA]
      exact slot_u32_eq (sz := 165) (off := 217) hVFit (by decide) hVMem
    exact ⟨hVOwnEq.symm.trans (hreq_11.trans (hTokKeyEq.trans htokProg)),
      hVLenEq.symm.trans hreq_12, hStEq.symm.trans hreq_14, hDelEq.symm.trans hreq_16,
      hClsEq.symm.trans hreq_17⟩
  · intro hFit x hxLo hNotIn
    have h1 : sPost.mem x = sPda.mem x := hframe.mem x (by
      intro hW
      have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hxLt := x.toNat_lt
      have hInR : ∀ (off w : Nat), off + w ≤ 88 →
          SymExec.WSpan (AccountView.dataPtr realm + UInt64.ofNat off) w x → False := by
        intro off w hEnd hWr
        apply hNotIn
        unfold inSpan
        unfold SymExec.WSpan at hWr
        have hPo : (AccountView.dataPtr realm + UInt64.ofNat off).toNat = (AccountView.dataPtr realm).toNat + off := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [or_assoc] at hW
      rcases hW with hLt | hW | hW | hW | hW | hW | hW | hW
      · omega
      · exact hInR 0 4 (by decide) hW
      · exact hInR 4 1 (by decide) hW
      · exact hInR 5 1 (by decide) hW
      · exact hInR 8 32 (by decide) hW
      · exact hInR 40 8 (by decide) hW
      · exact hInR 48 8 (by decide) hW
      · exact hInR 56 32 (by decide) hW)
    exact h1.trans (hPdaMem x hxLo)
  · intro hRLo hFit hDjV hVLo hVFit
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hP56 : (AccountView.dataPtr realm + GovRealm.escrowVaultOff).toNat =
        (AccountView.dataPtr realm).toNat + 56 := by
      change (AccountView.dataPtr realm + 56).toNat = _
      rw [UInt64.toNat_add, h56, Nat.mod_eq_of_lt (by omega)]
    constructor
    · have hStep : ∀ k : Nat, k < 4 →
          sPost.mem (AccountView.dataPtr realm + UInt64.ofNat k) =
            sPda₁.mem (AccountView.dataPtr realm + UInt64.ofNat k) := by
        intro k hk
        have hPk : (AccountView.dataPtr realm + UInt64.ofNat k).toNat = (AccountView.dataPtr realm).toNat + k := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hNW : ∀ (off w : Nat), 4 ≤ off → off + w ≤ 88 →
            ¬ SymExec.WSpan (AccountView.dataPtr realm + UInt64.ofNat off) w
                (AccountView.dataPtr realm + UInt64.ofNat k) := by
          intro off w hOff hEnd hW
          unfold SymExec.WSpan at hW
          have hPo : (AccountView.dataPtr realm + UInt64.ofNat off).toNat =
              (AccountView.dataPtr realm).toNat + off := by
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hSp6 : sPda₆.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
          have hE : sPda₆.stackSp = sPda.stackSp := by
            have h64 : sPda₆.stackSp = sPda₄.stackSp := by
              rw [hsPda₆, hsPda₅]
              rfl
            have h30 : sPda₃.stackSp = sPda.stackSp := by
              rw [hsPda₃, hsPda₂, hsPda₁]
              rfl
            exact h64.trans ((pubkeyCopy_preserves_meta hcopy).2.2.trans h30)
          rw [hE]
          exact Nat.le_trans hPdaSpHi hHi
        have hSp3 : sPda₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
          have hE : sPda₃.stackSp = sPda.stackSp := by
            rw [hsPda₃, hsPda₂, hsPda₁]
            rfl
          rw [hE]
          exact Nat.le_trans hPdaSpHi hHi
        have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have h7 : sPost.mem (AccountView.dataPtr realm + UInt64.ofNat k) =
            sPda₆.mem (AccountView.dataPtr realm + UInt64.ofNat k) := hF₇.mem _ (by
          rintro (hLt | hW)
          · omega
          · exact hNW 56 32 (by decide) (by decide) hW)
        have h6' : sPda₆.mem (AccountView.dataPtr realm + UInt64.ofNat k) =
            sPda₅.mem (AccountView.dataPtr realm + UInt64.ofNat k) := by
          rw [hsPda₆]
          exact SymExec.mem_writeU64_of_not_wspan _ _ (hNW 48 8 (by decide) (by decide))
        have h5 : sPda₅.mem (AccountView.dataPtr realm + UInt64.ofNat k) =
            sPda₄.mem (AccountView.dataPtr realm + UInt64.ofNat k) := by
          rw [hsPda₅]
          exact SymExec.mem_writeU64_of_not_wspan _ _ (hNW 40 8 (by decide) (by decide))
        have h4' : sPda₄.mem (AccountView.dataPtr realm + UInt64.ofNat k) =
            sPda₃.mem (AccountView.dataPtr realm + UInt64.ofNat k) := hF₄.mem _ (by
          rintro (hLt | hW)
          · omega
          · exact hNW 8 32 (by decide) (by decide) hW)
        have h3 : sPda₃.mem (AccountView.dataPtr realm + UInt64.ofNat k) =
            sPda₂.mem (AccountView.dataPtr realm + UInt64.ofNat k) := by
          rw [hsPda₃]
          exact SymExec.mem_writeU8_of_not_wspan _ _ (hNW 5 1 (by decide) (by decide))
        have h2 : sPda₂.mem (AccountView.dataPtr realm + UInt64.ofNat k) =
            sPda₁.mem (AccountView.dataPtr realm + UInt64.ofNat k) := by
          rw [hsPda₂]
          exact SymExec.mem_writeU8_of_not_wspan _ _ (hNW 4 1 (by decide) (by decide))
        exact h7.trans (h6'.trans (h5.trans (h4'.trans (h3.trans h2))))
      have hEq := mem_eq_u32 (by simpa [UInt64.add_zero] using hStep 0 (by decide))
        (hStep 1 (by decide)) (hStep 2 (by decide)) (hStep 3 (by decide))
      rw [hEq, hsPda₁]
      simp only [UInt64.add_zero]
      exact readU32_writeU32_same sPda (AccountView.dataPtr realm) GOV_REALM_MAGIC
    · have hDj56 : spansDisjoint (AccountView.dataPtr realm + GovRealm.escrowVaultOff) 32
          (AccountView.keyPtr vault) 32 := by
        unfold spansDisjoint at hDjV ⊢
        rcases hDjV with hL | hR
        · exact .inl (by omega)
        · exact .inr (by omega)
      have hFit56 : (AccountView.dataPtr realm + GovRealm.escrowVaultOff).toNat + 32 ≤ 2 ^ 64 := by omega
      have hWr := (pubkeyCopy_ok_iff _ _ _ _ hDj56 hFit56 (Nat.le_of_lt hVFit)).mp hcopy_1
      have hRv := SymExec.readPubkey_of_written hWr hFit56 (fun _ _ => rfl)
      rw [hRv]
      refine mem_eq_pubkey_span (by omega) (fun x hx => ?_)
      unfold inSpan at hx
      have hSp3 : sPda₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        have hE : sPda₃.stackSp = sPda.stackSp := by
          rw [hsPda₃, hsPda₂, hsPda₁]
          rfl
        rw [hE]
        exact Nat.le_trans hPdaSpHi hHi
      have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hInV : ∀ (off w : Nat), off + w ≤ 88 →
          ¬ SymExec.WSpan (AccountView.dataPtr realm + UInt64.ofNat off) w x := by
        intro off w hEnd hW
        unfold SymExec.WSpan at hW
        have hxLt := x.toNat_lt
        have hPo : (AccountView.dataPtr realm + UInt64.ofNat off).toNat = (AccountView.dataPtr realm).toNat + off := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        unfold spansDisjoint at hDjV
        rcases hDjV with hL | hR
        · omega
        · omega
      have h6' : sPda₆.mem x = sPda₅.mem x := by
        rw [hsPda₆]
        exact SymExec.mem_writeU64_of_not_wspan _ _ (hInV 48 8 (by decide))
      have h5 : sPda₅.mem x = sPda₄.mem x := by
        rw [hsPda₅]
        exact SymExec.mem_writeU64_of_not_wspan _ _ (hInV 40 8 (by decide))
      have h4' : sPda₄.mem x = sPda₃.mem x := hF₄.mem x (by
        rintro (hLt | hW)
        · omega
        · exact hInV 8 32 (by decide) hW)
      have h3 : sPda₃.mem x = sPda₂.mem x := by
        rw [hsPda₃]
        exact SymExec.mem_writeU8_of_not_wspan _ _ (hInV 5 1 (by decide))
      have h2 : sPda₂.mem x = sPda₁.mem x := by
        rw [hsPda₂]
        exact SymExec.mem_writeU8_of_not_wspan _ _ (hInV 4 1 (by decide))
      have h1 : sPda₁.mem x = sPda.mem x := by
        rw [hsPda₁]
        exact SymExec.mem_writeU32_of_not_wspan _ _ (by
          simpa [UInt64.add_zero] using hInV 0 4 (by decide))
      exact h6'.trans (h5.trans (h4'.trans (h3.trans (h2.trans (h1.trans (hPdaMem x (by omega)))))))

theorem initRealm_step_facts {c : Chain} {pid : Pubkey}
    {realm mint vault tok : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (realm :: mint :: vault :: tok :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 0)
    (hOk : govOk c pid (realm :: mint :: vault :: tok :: rest) sg ix = true) :
    InitRealmStepFacts c pid realm mint vault tok rest sg ix := by
  let ms := realm :: mint :: vault :: tok :: rest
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
    have hCommit : runGov c pid (realm :: mint :: vault :: tok :: rest) sg ix = commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hRun : handleInitGovRealm ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    obtain ⟨n, rPtr, ixS, pId, mPtr, vPtr, tPtr, hParse, hN1, hN2, hN3,
      hROwn, hRSz, hRMag0, hRWr, _, hVaultPre, hMemOut, hPostFields⟩ :=
      initRealm_sym ACC_MEM_LO b.sPre sPost (show STACK_MEM_LO.toNat + 104 ≤ STACK_MEM_HI.toNat by decide)
        (Nat.le_refl _) hRun
    cases hParse.symm.trans (TxForward.fwd_parseIxOnly b).run
    have hM1 : mPtr = b.slotPtr 1 :=
      (SvmStep.ok.inj (hN1.symm.trans (TxForward.fwd_nextCursor b (i := 0) (by simp [ms])).run)).1
    subst hM1
    have hV2 : vPtr = b.slotPtr 2 :=
      (SvmStep.ok.inj (hN2.symm.trans (TxForward.fwd_nextCursor b (i := 1) (by simp [ms])).run)).1
    subst hV2
    have hT3 : tPtr = b.slotPtr 3 :=
      (SvmStep.ok.inj (hN3.symm.trans (TxForward.fwd_nextCursor b (i := 2) (by simp [ms])).run)).1
    subst hT3
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF0 : SlotFacts b 0 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨0, by simp [ms]⟩)
    have hF2 : SlotFacts b 2 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨2, by simp [ms]⟩)
    have hF3 : SlotFacts b 3 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨3, by simp [ms]⟩)
    have hIsDup : ∀ (j : Nat) (hj : j < ms.length),
        ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false :=
      fun _ hj => slot_isDup_false (pid := pid) hB hj
    have hSlotLo : ∀ (j : Nat) (hj : j < ms.length), ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat :=
      fun j hj => (b.slot_info (hNd ⟨j, hj⟩)).1
    have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
    have hAccKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
    have hAccOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
    have hAccLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
    have hAccLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hRSzNat : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty realm.key).data.size = GovRealm.size := hF0.dataLen.symm.trans hRSz
      have hLt := acct_size_lt_pow64 hB.1 (m := realm) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hROwnEq : (c.acctOrEmpty realm.key).owner = pid := hF0.owner.symm.trans (hROwn.trans b.lift_progId)
    have hRWrMeta : metaIsWritable ms realm.key = true := hF0.writable.mp hRWr
    have hVLo := hSlotLo 2 (by simp [ms])
    have hTKeyLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 3)).toNat := by
      unfold AccountView.keyPtr
      have := hF3.fits
      have h3 := hSlotLo 3 (by simp [ms])
      rw [UInt64.toNat_add, hAccKeyOff, Nat.mod_eq_of_lt (by omega)]
      omega
    have hTKeyNW : (AccountView.keyPtr (b.slotPtr 3)).toNat + 32 < 2 ^ 64 := by
      unfold AccountView.keyPtr
      have := hF3.fits
      rw [UInt64.toNat_add, hAccKeyOff, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨hVOwnRaw, hVSzRaw, hVStRaw, hVDelRaw, hVClsRaw⟩ := hVaultPre hVLo (by
      have := hF2.fits
      omega) hTKeyLo hTKeyNW
    have hVSzNat : (c.acctOrEmpty vault.key).data.size = 165 := by
      have hU : UInt64.ofNat (c.acctOrEmpty vault.key).data.size = 165 := hF2.dataLen.symm.trans hVSzRaw
      have hLt := acct_size_lt_pow64 hB.1 (m := vault) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hVOwnEq : (c.acctOrEmpty vault.key).owner = splTokenProgId := hF2.owner.symm.trans hVOwnRaw
    have hVStEq : (c.acctOrEmpty vault.key).splState = 1 := by
      have hD := hF2.data 108 (by
        change 108 < (c.acctOrEmpty vault.key).data.size
        rw [hVSzNat]
        decide)
      exact hD.symm.trans hVStRaw
    have hVDelEq : (c.acctOrEmpty vault.key).splDelegateOpt = 0 :=
      (hF2.readU32 72 (by
        change 76 ≤ (c.acctOrEmpty vault.key).data.size
        rw [hVSzNat]
        decide)).symm.trans hVDelRaw
    have hVClsEq : (c.acctOrEmpty vault.key).splCloseAuthOpt = 0 :=
      (hF2.readU32 129 (by
        change 133 ≤ (c.acctOrEmpty vault.key).data.size
        rw [hVSzNat]
        decide)).symm.trans hVClsRaw
    have hSv0 := hF0.spanValid (w := 88) (Nat.le_of_eq hRSzNat.symm)
    have hDp0 : (AccountView.dataPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 88 := by
      unfold AccountView.dataPtr
      have := hF0.fits
      rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
    have hRPostFit : (AccountView.dataPtr (b.slotPtr 0)).toNat + GovRealm.size.toNat < 2 ^ 64 := hSv0.2
    have hMemOut' := hMemOut hRPostFit
    have hRHdr : ∀ x : Ptr, (b.slotPtr 0).toNat ≤ x.toNat → x.toNat < (b.slotPtr 0).toNat + 88 →
        sPost.mem x = b.sPre.mem x := by
      intro x h1 h2
      refine hMemOut' x (Nat.le_trans (hSlotLo 0 (by simp [ms])) h1) ?_
      unfold inSpan
      omega
    have hLam0 : sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty realm.key).lamports :=
      (slot_u64_eq (sz := 0) (off := ABI.accLamportsOffset) (by
        have := hF0.fits
        omega) (by omega) (fun x h1 h2 => hRHdr x h1 (by omega))).trans hF0.lamports
    have hVKeyLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 2)).toNat := by
      unfold AccountView.keyPtr
      have := hF2.fits
      rw [UInt64.toNat_add, hAccKeyOff, Nat.mod_eq_of_lt (by omega)]
      omega
    have hVKeyNW : (AccountView.keyPtr (b.slotPtr 2)).toNat + 32 < 2 ^ 64 := by
      unfold AccountView.keyPtr
      have := hF2.fits
      rw [UInt64.toNat_add, hAccKeyOff, Nat.mod_eq_of_lt (by omega)]
      omega
    have hDjV : spansDisjoint (AccountView.dataPtr (b.slotPtr 0)) GovRealm.size
        (AccountView.keyPtr (b.slotPtr 2)) 32 := by
      unfold spansDisjoint AccountView.keyPtr
      have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1
        (by simp [ms] : 0 < ms.length) (by simp [ms] : 2 < ms.length) (by decide)
        (hIsDup 0 (by simp [ms])) (hIsDup 2 (by simp [ms]))
      change ((b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by simp [ms]⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr 2).toNat ∨
        (b.slotPtr 2).toNat + 88 + (b.acct ⟨2, by simp [ms]⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr 0).toNat) at hDj
      have hF2F := hF2.fits
      have hRS0 : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hRSzNat
      have hK2 : (b.slotPtr 2 + ABI.accKeyOffset).toNat = (b.slotPtr 2).toNat + 8 := by
        rw [UInt64.toNat_add, hAccKeyOff, Nat.mod_eq_of_lt (by omega)]
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h88 : GovRealm.size.toNat = 88 := rfl
      rcases hDj with h1 | h2
      · exact .inl (by omega)
      · exact .inr (by omega)
    have hRDataLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (b.slotPtr 0)).toNat := by
      have := hSlotLo 0 (by simp [ms])
      omega
    obtain ⟨hPostMag, hPostVault⟩ := hPostFields hRDataLo hRPostFit hDjV hVKeyLo hVKeyNW
    refine ⟨hROwnEq, hRSzNat, ?_, hVOwnEq, hVSzNat, hVStEq, hVDelEq, hVClsEq, ?_, ?_, ?_⟩
    · have hR0 := hF0.readU32 0 (by
        change 4 ≤ (c.acctOrEmpty realm.key).data.size
        rw [hRSzNat]
        decide)
      simp only [UInt64.add_zero] at hR0
      exact hR0.symm.trans hRMag0
    · intro hRLam
      dsimp only
      rw [hCommit]
      have hLen0 : sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = GovRealm.size := by
        have hEq := slot_u64_eq (sz := 0) (off := ABI.accDataLenOffset) (by
          have := hF0.fits
          omega) (by omega) (fun x h1 h2 => hRHdr x h1 (by omega))
        rw [hEq, hF0.dataLen]
        change UInt64.ofNat (c.acctOrEmpty realm.key).data.size = GovRealm.size
        rw [hRSzNat]
        rfl
      have hOwn0 : readPubkey sPost (AccountView.ownerPtr (b.slotPtr 0)) = pid :=
        (slot_pubkey_eq (sz := 0) (off := ABI.accOwnerOffset) (by
          have := hF0.fits
          omega) (by omega) (fun x h1 h2 => hRHdr x h1 (by omega))).trans (hF0.owner.trans hROwnEq)
      have hC0 : WritableSlotCommit c ms sg sPost 0 (by simp [ms]) := by
        refine commit_writable_slot (by simp [ms]) (hIsDup 0 (by simp [ms])) hRWrMeta ?_
        change sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) ≠ 0
        rw [hLam0]
        exact hRLam
      have hL0Nat : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)).toNat = 88 := by
        change (sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = 88
        rw [hLen0]
        rfl
      have hNW0 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat +
          (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
        rw [hL0Nat]
        exact hSv0.2
      refine ⟨_, hC0.lookup, ?_, ?_, ?_, ?_, ?_⟩
      · have hO := hC0.owner
        rw [hC0.acct] at hO
        exact hO.trans hOwn0
      · have hSz := hC0.size
        rw [hC0.acct] at hSz
        exact hSz.trans hL0Nat
      · have hL := hC0.lamports
        rw [hC0.acct] at hL
        exact hL.symm ▸ (hLam0.symm ▸ hRLam)
      · have hR := hC0.readU32 0 (by omega) hNW0
        rw [hC0.acct] at hR
        change byteArrayReadU32 _ 0 = GOV_REALM_MAGIC
        rw [hR, show UInt64.ofNat 0 = (0 : UInt64) from rfl, UInt64.add_zero]
        exact hPostMag
      · have hR := hC0.readPubkey 56 (by omega) hNW0
        rw [hC0.acct] at hR
        change byteArrayReadPubkey _ 56 = vault.key
        rw [hR]
        exact hPostVault.trans hF2.key
    · intro hLamZ
      rw [hCommit]
      exact commitTx_slot_reaped c ms sg sPost hRWrMeta (by simp [ms] : 0 < ms.length)
        rfl (hIsDup 0 (by simp [ms])) (hLam0.trans hLamZ)
    · intro k hNeR
      dsimp only
      rw [hCommit]
      refine commit_slot_frame (pid := pid) (sPost := sPost) hB (fun j hj hk y hy1 hy2 => ?_)
      have hj0 : j ≠ 0 := fun hEq => by
        subst hEq
        exact hNeR hk.symm
      change (b.slotPtr j).toNat + 40 ≤ y.toNat at hy1
      have hSzEq : (c.acctOrEmpty k).data.size = (b.acct ⟨j, hj⟩).data.size := by
        change (c.acctOrEmpty k).data.size = (c.acctOrEmpty (ms[j]'hj).key).data.size
        rw [hk]
      change y.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size at hy2
      refine hMemOut' y (Nat.le_trans (hSlotLo j hj) (by omega)) ?_
      unfold inSpan
      have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1 hj (by simp [ms]) hj0
        (hIsDup j hj) (hIsDup 0 (by simp [ms]))
      change ((b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr 0).toNat ∨
        (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by simp [ms]⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr j).toNat) at hDj
      have hRS0 : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hRSzNat
      have h88 : GovRealm.size.toNat = 88 := rfl
      rcases hDj with h1 | h2
      · omega
      · omega

/-! ### 2. Op 3 (`CreateProposal`) Step Facts -/

structure CreateProposalStepFacts (c : Chain) (pid : Pubkey)
    (realm prop mint : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  realmOwn : (c.acctOrEmpty realm.key).owner = pid
  realmSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat
  realmMagic : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC
  propSz : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat
  realmPostLive : (c.acctOrEmpty realm.key).lamports ≠ 0 →
    let ms := realm :: prop :: mint :: rest
    ∃ r', (runGov c pid ms sg ix).accts realm.key = some r' ∧ r'.owner = pid ∧
      r'.data.size = GovRealm.size.toNat ∧ r'.lamports ≠ 0 ∧
      (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
      (GovRealm.readBytes r'.data).escrowVault = (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escrowVault
  realmPostReaped : (c.acctOrEmpty realm.key).lamports = 0 →
    (runGov c pid (realm :: prop :: mint :: rest) sg ix).accts realm.key = none
  propPostSz : ∀ p', (runGov c pid (realm :: prop :: mint :: rest) sg ix).accts prop.key = some p' →
    p'.data.size = GovProposal.size.toNat
  frame : ∀ k, k ≠ realm.key → k ≠ prop.key →
    let ms := realm :: prop :: mint :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

private theorem createProposal_sym (input : Ptr) (s sPost : SvmState)
    (hSpLo : 41 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleCreateProposal input s = .ok () sPost) :
    ∃ (n : UInt64) (realm : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (prop mint : AccountView),
      Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      AccountView.nextCursor realm s = .ok prop s ∧
      AccountView.nextCursor prop s = .ok mint s ∧
      readPubkey s (AccountView.ownerPtr realm) = readPubkey s progId ∧
      s.readU64 (realm + ABI.accDataLenOffset) = GovRealm.size ∧
      s.readU32 (AccountView.dataPtr realm) = GOV_REALM_MAGIC ∧
      s.readU8 (realm + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
      s.readU8 (prop + ABI.accIsWritableOffset) ≠ 0 ∧
      ((AccountView.dataPtr prop).toNat + GovProposal.size.toNat < 2 ^ 64 →
        ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ SymExec.WSpan (AccountView.dataPtr realm + GovRealm.nextProposalIdOff) 8 x →
          ¬ inSpan (AccountView.dataPtr prop) GovProposal.size x →
          sPost.mem x = s.mem x) := by
  unfold handleCreateProposal checkRec checkSized at hOk
  svm_symexec hOk
  have hRMag : s.readU32 (AccountView.dataPtr realm) = GOV_REALM_MAGIC := by
    simpa [UInt64.add_zero] using hreq_3
  refine ⟨_, _, _, _, _, _, hparse, hcursor, hcursor_1, hreq_1, hreq_2, hRMag, hreq_8, hreq_6, hreq_4, ?_⟩
  intro hPFit x hxLo hNotR hNotP
  refine hframe.mem x (by
    intro hW
    have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hxLt := x.toNat_lt
    have hGPSz : GovProposal.size.toNat = 144 := rfl
    have hInP : ∀ (off w : Nat), off + w ≤ 144 →
        SymExec.WSpan (AccountView.dataPtr prop + UInt64.ofNat off) w x → False := by
      intro off w hEnd hWp
      apply hNotP
      unfold inSpan
      unfold SymExec.WSpan at hWp
      have hPo : (AccountView.dataPtr prop + UInt64.ofNat off).toNat = (AccountView.dataPtr prop).toNat + off := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [or_assoc] at hW
    rcases hW with hW | hW | hW | hW | hW | hW | hW | hW | hW | hW | hW | hW | hW | hW
    · omega
    · exact hNotR hW
    · exact hInP 0 4 (by decide) (by simpa [UInt64.add_zero] using hW)
    · exact hInP 4 1 (by decide) hW
    · exact hInP 5 1 (by decide) hW
    · exact hInP 6 1 (by decide) hW
    · exact hInP 8 32 (by decide) hW
    · exact hInP 40 8 (by decide) hW
    · exact hInP 48 32 (by decide) hW
    · exact hInP 80 32 (by decide) hW
    · exact hInP 112 8 (by decide) hW
    · exact hInP 120 8 (by decide) hW
    · exact hInP 128 8 (by decide) hW
    · exact hInP 136 8 (by decide) hW)

theorem createProposal_step_facts {c : Chain} {pid : Pubkey}
    {realm prop mint : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (realm :: prop :: mint :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hOk : govOk c pid (realm :: prop :: mint :: rest) sg ix = true) :
    CreateProposalStepFacts c pid realm prop mint rest sg ix := by
  let ms := realm :: prop :: mint :: rest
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
    have hCommit : runGov c pid (realm :: prop :: mint :: rest) sg ix = commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hRun : handleCreateProposal ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    obtain ⟨n, rPtr, ixS, pId, pPtr, mPtr, hParse, hN1, hN2, hROwn, hRSz, hRMag, hRWr, hPSz, hPWr, hMemOut⟩ :=
      createProposal_sym ACC_MEM_LO b.sPre sPost (show 41 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hRun
    cases hParse.symm.trans (TxForward.fwd_parseIxOnly b).run
    have hP1 : pPtr = b.slotPtr 1 :=
      (SvmStep.ok.inj (hN1.symm.trans (TxForward.fwd_nextCursor b (i := 0) (by simp [ms])).run)).1
    subst hP1
    have hM2 : mPtr = b.slotPtr 2 :=
      (SvmStep.ok.inj (hN2.symm.trans (TxForward.fwd_nextCursor b (i := 1) (by simp [ms])).run)).1
    subst hM2
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF0 : SlotFacts b 0 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨0, by simp [ms]⟩)
    have hF1 : SlotFacts b 1 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨1, by simp [ms]⟩)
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
    have hRSzNat : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty realm.key).data.size = GovRealm.size := hF0.dataLen.symm.trans hRSz
      have hLt := acct_size_lt_pow64 hB.1 (m := realm) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hPSzNat : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty prop.key).data.size = GovProposal.size := hF1.dataLen.symm.trans hPSz
      have hLt := acct_size_lt_pow64 hB.1 (m := prop) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hROwnEq : (c.acctOrEmpty realm.key).owner = pid := hF0.owner.symm.trans (hROwn.trans b.lift_progId)
    have hRMagEq : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC := by
      have hR0 := hF0.readU32 0 (by
        change 4 ≤ (c.acctOrEmpty realm.key).data.size
        rw [hRSzNat]
        decide)
      simp only [UInt64.add_zero] at hR0
      exact hR0.symm.trans hRMag
    have hRWrMeta : metaIsWritable ms realm.key = true := hF0.writable.mp hRWr
    have hPWrMeta : metaIsWritable ms prop.key = true := hF1.writable.mp hPWr
    have hSv0 := hF0.spanValid (w := 88) (Nat.le_of_eq hRSzNat.symm)
    have hSv1 := hF1.spanValid (w := 144) (Nat.le_of_eq hPSzNat.symm)
    have hMemOut' := hMemOut hSv1.2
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
    have hNextOff : (AccountView.dataPtr (b.slotPtr 0) + GovRealm.nextProposalIdOff).toNat =
        (b.slotPtr 0).toNat + 136 := by
      have := hF0.fits
      have h48 : GovRealm.nextProposalIdOff.toNat = 48 := rfl
      rw [UInt64.toNat_add, hDp0, h48, Nat.mod_eq_of_lt (by omega)]
    have hRNotNext : ∀ x : Ptr, (b.slotPtr 0).toNat ≤ x.toNat → x.toNat < (b.slotPtr 0).toNat + 176 →
        (x.toNat < (b.slotPtr 0).toNat + 136 ∨ (b.slotPtr 0).toNat + 144 ≤ x.toNat) →
        sPost.mem x = b.sPre.mem x := by
      intro x h1 h2 hOut
      have hxLt := x.toNat_lt
      have hS0 : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hRSzNat
      have hS1 : (b.acct ⟨1, by simp [ms]⟩).data.size = 144 := hPSzNat
      have h144 : GovProposal.size.toNat = 144 := rfl
      refine hMemOut' x (Nat.le_trans (hSlotLo 0 (by simp [ms])) h1) ?_ ?_
      · intro hW
        unfold SymExec.WSpan at hW
        omega
      · intro hIn
        unfold inSpan at hIn
        exact hSlotDisj 0 1 (by simp [ms]) (by simp [ms]) (by decide) x h1 (by omega) (by omega) (by omega)
    have hPHdr : ∀ x : Ptr, (b.slotPtr 1).toNat ≤ x.toNat → x.toNat < (b.slotPtr 1).toNat + 88 →
        sPost.mem x = b.sPre.mem x := by
      intro x h1 h2
      have hxLt := x.toNat_lt
      have := hF0.fits
      have := hF1.fits
      have hS0 : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hRSzNat
      have hS1 : (b.acct ⟨1, by simp [ms]⟩).data.size = 144 := hPSzNat
      refine hMemOut' x (Nat.le_trans (hSlotLo 1 (by simp [ms])) h1) ?_ ?_
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj 1 0 (by simp [ms]) (by simp [ms]) (by decide) x h1 (by omega) (by omega) (by omega)
      · intro hIn
        unfold inSpan at hIn
        omega
    have hLam0 : sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty realm.key).lamports :=
      (slot_u64_eq (sz := 0) (off := ABI.accLamportsOffset) (by
        have := hF0.fits
        omega) (by omega) (fun x h1 h2 => hRNotNext x h1 (by omega) (.inl (by omega)))).trans hF0.lamports
    refine ⟨hROwnEq, hRSzNat, hRMagEq, hPSzNat, ?_, ?_, ?_, ?_⟩
    · intro hRLam
      dsimp only
      rw [hCommit]
      have hLen0 : sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = GovRealm.size := by
        have hEq := slot_u64_eq (sz := 0) (off := ABI.accDataLenOffset) (by
          have := hF0.fits
          omega) (by omega) (fun x h1 h2 => hRNotNext x h1 (by omega) (.inl (by omega)))
        rw [hEq, hF0.dataLen]
        change UInt64.ofNat (c.acctOrEmpty realm.key).data.size = GovRealm.size
        rw [hRSzNat]
        rfl
      have hOwn0 : readPubkey sPost (AccountView.ownerPtr (b.slotPtr 0)) = pid :=
        (slot_pubkey_eq (sz := 0) (off := ABI.accOwnerOffset) (by
          have := hF0.fits
          omega) (by omega) (fun x h1 h2 => hRNotNext x h1 (by omega) (.inl (by omega)))).trans
          (hF0.owner.trans hROwnEq)
      have hC0 : WritableSlotCommit c ms sg sPost 0 (by simp [ms]) := by
        refine commit_writable_slot (by simp [ms]) (hIsDup 0 (by simp [ms])) hRWrMeta ?_
        change sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) ≠ 0
        rw [hLam0]
        exact hRLam
      have hL0Nat : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)).toNat = 88 := by
        change (sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = 88
        rw [hLen0]
        rfl
      have hNW0 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat +
          (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
        rw [hL0Nat]
        exact hSv0.2
      refine ⟨_, hC0.lookup, ?_, ?_, ?_, ?_, ?_⟩
      · have hO := hC0.owner
        rw [hC0.acct] at hO
        exact hO.trans hOwn0
      · have hSz := hC0.size
        rw [hC0.acct] at hSz
        exact hSz.trans hL0Nat
      · have hL := hC0.lamports
        rw [hC0.acct] at hL
        exact hL.symm ▸ (hLam0.symm ▸ hRLam)
      · have hR := hC0.readU32 0 (by omega) hNW0
        rw [hC0.acct] at hR
        change byteArrayReadU32 _ 0 = GOV_REALM_MAGIC
        rw [hR, show UInt64.ofNat 0 = (0 : UInt64) from rfl, UInt64.add_zero]
        have hStep : ∀ k : Nat, k < 4 →
            sPost.mem (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat k) =
              b.sPre.mem (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat k) := by
          intro k hk
          have := hF0.fits
          have hP : (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat k).toNat = (b.slotPtr 0).toNat + 88 + k := by
            rw [UInt64.toNat_add, hDp0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact hRNotNext _ (by omega) (by omega) (.inl (by omega))
        have hEq := mem_eq_u32 (hRNotNext _ (by omega) (by omega) (.inl (by omega)))
          (hStep 1 (by decide)) (hStep 2 (by decide)) (hStep 3 (by decide))
        exact hEq.trans hRMag
      · have hR := hC0.readPubkey 56 (by omega) hNW0
        rw [hC0.acct] at hR
        change byteArrayReadPubkey _ 56 = _
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 0) + 56 = b.slotPtr 0 + 144 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : readPubkey sPost (AccountView.dataPtr (b.slotPtr 0) + 56) =
            readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 0) + 56) := by
          rw [hA]
          have := hF0.fits
          refine mem_eq_pubkey_span (by
            have h144 : (144 : UInt64).toNat = 144 := rfl
            rw [UInt64.toNat_add, h144, Nat.mod_eq_of_lt (by omega)]
            omega) (fun x hx => by
              unfold inSpan at hx
              have h144 : (144 : UInt64).toNat = 144 := rfl
              have h32 : (32 : UInt64).toNat = 32 := rfl
              have hA1 : (b.slotPtr 0 + 144).toNat = (b.slotPtr 0).toNat + 144 := by
                rw [UInt64.toNat_add, h144, Nat.mod_eq_of_lt (by omega)]
              exact hRNotNext x (by omega) (by omega) (.inr (by omega)))
        exact hEq.trans (hF0.readPubkey 56 (by
          change 88 ≤ (c.acctOrEmpty realm.key).data.size
          rw [hRSzNat]
          decide))
    · intro hLamZ
      rw [hCommit]
      exact commitTx_slot_reaped c ms sg sPost hRWrMeta (by simp [ms] : 0 < ms.length)
        rfl (hIsDup 0 (by simp [ms])) (hLam0.trans hLamZ)
    · intro p' hAt
      rw [hCommit] at hAt
      have hLam1Nz : sPost.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) ≠ 0 := by
        intro hZ
        have hNone := commitTx_slot_reaped c ms sg sPost hPWrMeta (by simp [ms] : 1 < ms.length)
          rfl (hIsDup 1 (by simp [ms])) hZ
        rw [hNone] at hAt
        cases hAt
      have hC1 : WritableSlotCommit c ms sg sPost 1 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 1 (by simp [ms])) hPWrMeta hLam1Nz
      have hLk := hC1.lookup
      change (commitTx c ms sg sPost).accts prop.key = _ at hLk
      rw [hLk] at hAt
      cases Option.some.inj hAt
      have hSz := hC1.size
      rw [hC1.acct] at hSz
      have hLen1 : sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = GovProposal.size := by
        have hEq := slot_u64_eq (sz := 0) (off := ABI.accDataLenOffset) (by
          have := hF1.fits
          omega) (by omega) (fun x h1 h2 => hPHdr x h1 (by omega))
        rw [hEq, hF1.dataLen]
        change UInt64.ofNat (c.acctOrEmpty prop.key).data.size = GovProposal.size
        rw [hPSzNat]
        rfl
      change _ = GovProposal.size.toNat
      rw [hSz]
      change (sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)).toNat = _
      rw [hLen1]
    · intro k hNeR hNeP
      dsimp only
      rw [hCommit]
      refine commit_slot_frame (pid := pid) (sPost := sPost) hB (fun j hj hk y hy1 hy2 => ?_)
      have hj0 : j ≠ 0 := fun hEq => by
        subst hEq
        exact hNeR hk.symm
      have hj1 : j ≠ 1 := fun hEq => by
        subst hEq
        exact hNeP hk.symm
      change (b.slotPtr j).toNat + 40 ≤ y.toNat at hy1
      have hSzEq : (c.acctOrEmpty k).data.size = (b.acct ⟨j, hj⟩).data.size := by
        change (c.acctOrEmpty k).data.size = (c.acctOrEmpty (ms[j]'hj).key).data.size
        rw [hk]
      change y.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size at hy2
      have hyLt := y.toNat_lt
      have hS0 : (b.acct ⟨0, by simp [ms]⟩).data.size = 88 := hRSzNat
      have hS1 : (b.acct ⟨1, by simp [ms]⟩).data.size = 144 := hPSzNat
      have h144 : GovProposal.size.toNat = 144 := rfl
      refine hMemOut' y (Nat.le_trans (hSlotLo j hj) (by omega)) ?_ ?_
      · intro hW
        unfold SymExec.WSpan at hW
        exact hSlotDisj j 0 hj (by simp [ms]) hj0 y (by omega) (by omega) (by omega) (by omega)
      · intro hIn
        unfold inSpan at hIn
        exact hSlotDisj j 1 hj (by simp [ms]) hj1 y (by omega) (by omega) (by omega) (by omega)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
