import Percolator.Incentives.Proofs.IncentivesHelpers

/-!
# Percolator.Incentives.Proofs.IncentivesPdaBind

Shared PDA derivation bridge (`CanonicalPda` / `AtCanonicalPda` -> `isCanonicalIncPda` over
`Chain`, `Pubkey`, `UInt64`) and thin symexec field-copy helpers for Ops `1`, `2`, and `4`.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.TypedCertifiedIncentivesModule

/-! ### 1. AboveStack & Canonical PDA Bridges -/

theorem progId_aboveStack {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    AboveStack (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) 32 := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hno := S.bounds.2.2
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
    unfold afterAccsPtr
    exact hv.accPtr_toNat (Nat.le_refl _)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
    rw [MathAuto.toNat_add_eq (by omega), hAft, h8]
  have hP : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size := by
    have hSz : (UInt64.ofNat ix.size).toNat = ix.size := Nat.mod_eq_of_lt (by omega)
    rw [MathAuto.toNat_add_eq (by omega), hIx8, hSz]
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem ix_off_aboveStack {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {off n : Nat} (hFit : off + n ≤ ix.size) :
    AboveStack (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) n := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hno := S.bounds.2.2
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
    unfold afterAccsPtr
    exact hv.accPtr_toNat (Nat.le_refl _)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
    rw [MathAuto.toNat_add_eq (by omega), hAft, h8]
  have hP : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + off := by
    have hOff : (UInt64.ofNat off).toNat = off := Nat.mod_eq_of_lt (by omega)
    rw [MathAuto.toNat_add_eq (by omega), hIx8, hOff]
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem slot_data_off_aboveStack {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) {off : UInt64} {n : Nat}
    (hFit : off.toNat + n ≤ (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) :
    AboveStack (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + off) n := by
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
  have hdp := dataPtr_toNat_eq pid S.bounds hj (nonDup_of_local S hj)
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h1 := hI.1
  have h2 := hI.2.1
  have hAdd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + off).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 + off.toNat := by
    rw [MathAuto.toNat_add_eq (by omega), hdp]
  exact ⟨by omega, by omega⟩

theorem isCanonicalIncPda_of_tryFind {tag : UInt32} {k1 : Pubkey} {k2 : List UInt8}
    {pid addr : Pubkey} {bump : UInt8}
    (h : tryFindPda (u32ToLeBytes tag ++ pubkeyToBytes k1 ++ k2) (pubkeyToBytes pid) =
      some (pubkeyToBytes addr, bump)) :
    isCanonicalIncPda tag k1 k2 pid addr :=
  ⟨bump, h⟩

theorem canonicalPda_len0_to_incPda {s : SvmState} {tag : UInt32} {k1 k2 pidPtr : Ptr}
    {pk1 pid addr : Pubkey}
    (hC : CanonicalPda s tag k1 k2 0 pidPtr addr)
    (hK1 : readPubkey s k1 = pk1) (hPid : readPubkey s pidPtr = pid) :
    isCanonicalIncPda tag pk1 [] pid addr := by
  obtain ⟨bump, hF⟩ := hC
  have hEmpty : memReadBytes s.mem k2 (0 : UInt64).toNat = [] := rfl
  rw [hK1, hPid, hEmpty] at hF
  exact isCanonicalIncPda_of_tryFind hF

theorem canonicalPda_len8_to_incPda {s : SvmState} {tag : UInt32} {k1 k2 pidPtr : Ptr}
    {pk1 pid addr : Pubkey} {v : UInt64}
    (hC : CanonicalPda s tag k1 k2 8 pidPtr addr)
    (hK1 : readPubkey s k1 = pk1) (hV : s.readU64 k2 = v) (hPid : readPubkey s pidPtr = pid) :
    isCanonicalIncPda tag pk1 (u64ToLeBytes v) pid addr := by
  obtain ⟨bump, hF⟩ := hC
  have h8 : memReadBytes s.mem k2 (8 : UInt64).toNat = u64ToLeBytes v := by
    have h : memReadBytes s.mem k2 8 = u64ToLeBytes (s.readU64 k2) := memReadBytes_8_eq_u64ToLeBytes s.mem k2
    rw [hV] at h
    exact h
  rw [hK1, hPid, h8] at hF
  exact isCanonicalIncPda_of_tryFind hF

theorem canonicalPda_len32_to_incPda {s : SvmState} {tag : UInt32} {k1 k2 pidPtr : Ptr}
    {pk1 pk2 pid addr : Pubkey}
    (hC : CanonicalPda s tag k1 k2 32 pidPtr addr)
    (hK1 : readPubkey s k1 = pk1) (hK2 : readPubkey s k2 = pk2) (hPid : readPubkey s pidPtr = pid) :
    isCanonicalIncPda tag pk1 (pubkeyToBytes pk2) pid addr := by
  obtain ⟨bump, hF⟩ := hC
  have h32 : memReadBytes s.mem k2 (32 : UInt64).toNat = pubkeyToBytes pk2 := by
    have h := memReadBytes_32_eq_pubkeyToBytes s k2
    simpa [hK2] using h
  rw [hK1, hPid, h32] at hF
  exact isCanonicalIncPda_of_tryFind hF

/-! ### 2. Thin SymExec Field-Binding Helpers (Ops 1, 2, 4) -/

theorem initPool_cfg_epoch {input : Ptr} {s s' : SvmState}
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitEpochPool input s = .ok () s') :
    ∃ n cfg ix progId target pool, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧ AccountView.nextCursor target s = .ok pool s ∧
      (IncentiveTarget.read s (AccountView.dataPtr target)).cfg = readPubkey s (AccountView.keyPtr cfg) ∧
      (SpanValid (AccountView.dataPtr pool) EpochPool.size →
        (EpochPool.read s' (AccountView.dataPtr pool)).epoch = s.readU64 (ix.ptr + 1) ∧
        (AboveStack (AccountView.keyPtr cfg) 32 →
          spansDisjoint (AccountView.dataPtr pool) EpochPool.size (AccountView.keyPtr cfg) 32 →
          (EpochPool.read s' (AccountView.dataPtr pool)).cfg = readPubkey s (AccountView.keyPtr cfg))) := by
  unfold handleInitEpochPool checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, hparse, hcursor, hcursor_1, hkey,
    fun validPool => ⟨by svm_struct_update, fun aboveCfg djCfg => ?_⟩⟩
  have validCfgKey : SpanValid (AccountView.keyPtr v.2.1) 32 := ⟨aboveCfg.1, aboveCfg.2⟩
  have hC := (copyPubkeyAt_spec validPool (by decide)
    (spansDisjoint_sub_left validPool (by decide) djCfg) (Nat.le_of_lt aboveCfg.2) hcopy).1
  exact (by svm_struct_update : (EpochPool.read s' (AccountView.dataPtr pool)).cfg =
    (EpochPool.read s₆ (AccountView.dataPtr pool)).cfg).trans (hC.trans (by svm_struct_update))

theorem submit_cfg_receiptKey {input : Ptr} {s s' : SvmState}
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt owner, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧
      AccountView.nextCursor target s = .ok pool s ∧
      AccountView.nextCursor pool s = .ok chk s ∧
      AccountView.nextCursor chk s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧
      (SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        SpanValid (AccountView.dataPtr pool) EpochPool.size →
        spansDisjoint (AccountView.dataPtr chk) ReceiptCheckpoint.size
          (AccountView.dataPtr pool) EpochPool.size →
        (AboveStack (AccountView.keyPtr cfg) 32 →
          spansDisjoint (AccountView.dataPtr chk) ReceiptCheckpoint.size (AccountView.keyPtr cfg) 32 →
          (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).cfg = readPubkey s (AccountView.keyPtr cfg)) ∧
        (AboveStack (AccountView.keyPtr receipt) 32 →
          spansDisjoint (AccountView.dataPtr chk) ReceiptCheckpoint.size (AccountView.keyPtr receipt) 32 →
          (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).receiptKey =
            readPubkey s (AccountView.keyPtr receipt)) ∧
        (SpanValid (AccountView.dataPtr receipt) 136 →
          spansDisjoint (AccountView.dataPtr chk) ReceiptCheckpoint.size (AccountView.dataPtr receipt) 136 →
          (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).owner =
            readPubkey s (AccountView.keyPtr owner))) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, receipt, owner,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
    fun validChk validPool hDisj => ⟨?_, ?_, ?_⟩⟩
  · intro aboveCfg djCfg
    have validCfgKey : SpanValid (AccountView.keyPtr v.2.1) 32 := ⟨aboveCfg.1, aboveCfg.2⟩
    have hC := (copyPubkeyAt_spec validChk (by decide)
      (spansDisjoint_sub_left validChk (by decide) djCfg) (Nat.le_of_lt aboveCfg.2) hcopy).1
    exact (by svm_struct_update : (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).cfg =
      (ReceiptCheckpoint.read _ (AccountView.dataPtr chk)).cfg).trans (hC.trans (by svm_struct_update))
  · intro aboveRec djRec
    have validRecKey : SpanValid (AccountView.keyPtr receipt) 32 := ⟨aboveRec.1, aboveRec.2⟩
    have hC := (copyPubkeyAt_spec validChk (by decide)
      (spansDisjoint_sub_left validChk (by decide) djRec) (Nat.le_of_lt aboveRec.2) hcopy_2).1
    exact (by svm_struct_update : (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).receiptKey =
      (ReceiptCheckpoint.read _ (AccountView.dataPtr chk)).receiptKey).trans (hC.trans (by svm_struct_update))
  · intro validRec djRec
    by_cases hIsV : s.readU8 (AccountView.dataPtr target + IncentiveTarget.targetKindOff) = 0
    · simp only [hIsV, ↓reduceIte] at hcopy_3 hreq_22
      have hC := (copyPubkeyAt_spec validChk (by decide)
        (spansDisjoint_sub_left validRec (by decide)
          (spansDisjoint_sub_left validChk (by decide) djRec).symm).symm
        (validRec.field_noWrap (off := 40) (w := 32) (by decide)).2.1 hcopy_3).1
      exact (by svm_struct_update : (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).owner =
        (ReceiptCheckpoint.read _ (AccountView.dataPtr chk)).owner).trans
        (hC.trans ((by svm_struct_update : readPubkey _ (AccountView.dataPtr receipt + 40) =
          readPubkey s (AccountView.dataPtr receipt + 40)).trans hreq_22.symm))
    · simp only [hIsV, ↓reduceIte] at hcopy_3 hreq_22
      have hC := (copyPubkeyAt_spec validChk (by decide)
        (spansDisjoint_sub_left validRec (by decide)
          (spansDisjoint_sub_left validChk (by decide) djRec).symm).symm
        (validRec.field_noWrap (off := 48) (w := 32) (by decide)).2.1 hcopy_3).1
      exact (by svm_struct_update : (ReceiptCheckpoint.read s' (AccountView.dataPtr chk)).owner =
        (ReceiptCheckpoint.read _ (AccountView.dataPtr chk)).owner).trans
        (hC.trans ((by svm_struct_update : readPubkey _ (AccountView.dataPtr receipt + 48) =
          readPubkey s (AccountView.dataPtr receipt + 48)).trans hreq_22.symm))

theorem applyGov_kind0_cfg_targetKey {input : Ptr} {s s' : SvmState}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok prop s ∧
      AccountView.nextCursor prop s = .ok applied s ∧
      AccountView.nextCursor applied s = .ok target s ∧
      (ApplyGeometry cfg applied target →
        (GovProposal.read s (AccountView.dataPtr prop)).actionKind = 0 →
        (AboveStack (AccountView.keyPtr cfg) 32 →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size (AccountView.keyPtr cfg) 32 →
          spansDisjoint (AccountView.dataPtr target) IncentiveTarget.size (AccountView.keyPtr cfg) 32 →
          (IncentiveTarget.read s' (AccountView.dataPtr target)).cfg =
            readPubkey s (AccountView.keyPtr cfg)) ∧
        (SpanValid (AccountView.dataPtr prop) GovProposal.size →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size
            (AccountView.dataPtr prop) GovProposal.size →
          spansDisjoint (AccountView.dataPtr target) IncentiveTarget.size
            (AccountView.dataPtr prop) GovProposal.size →
          (IncentiveTarget.read s' (AccountView.dataPtr target)).targetKey =
            (GovProposal.read s (AccountView.dataPtr prop)).targetKey)) := by
  run_unfolded +split h [handleApplyGovProposal, applyAddTarget, applySetWeight, applyDeadlineSlot,
    promotable, checkRec, checkSized, checkPdaKey]
  rotate_left 3
  cases h
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun ⟨validCfg, validApplied, validTarget, djAC, djAT, djTC⟩ _ => ⟨?_, ?_⟩⟩
    · intro aboveCfg djACfg djTCfg
      have validCfgKey : SpanValid (AccountView.keyPtr v.2.1) 32 := ⟨aboveCfg.1, aboveCfg.2⟩
      have hC := (copyPubkeyAt_spec validTarget (by decide)
        (spansDisjoint_sub_left validTarget (by decide) djTCfg) (Nat.le_of_lt aboveCfg.2) hcopy_2).1
      exact (by svm_struct_update : (IncentiveTarget.read s' (AccountView.dataPtr target)).cfg =
        (IncentiveTarget.read _ (AccountView.dataPtr target)).cfg).trans (hC.trans (by svm_struct_update))
    · intro validProp djAP djTP
      have hC := (copyPubkeyAt_spec validTarget (by decide)
        (spansDisjoint_sub_left validProp (by decide)
          (spansDisjoint_sub_left validTarget (by decide) djTP).symm).symm
        (validProp.field_noWrap (off := GovProposal.targetKeyOff) (w := 32) (by decide)).2.1 hcopy_3).1
      exact (by svm_struct_update : (IncentiveTarget.read s' (AccountView.dataPtr target)).targetKey =
        (IncentiveTarget.read _ (AccountView.dataPtr target)).targetKey).trans
        (hC.trans (by svm_struct_update))
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun _ h0 => absurd h0 hc⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun _ h0 => absurd h0 hc⟩

/-! ### 3. Owner & Target Identity Helpers (Ops 3, 4, 8) -/

theorem applyGov_owners_kind1 {input : Ptr} {s s' : SvmState}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok prop s ∧
      AccountView.nextCursor prop s = .ok applied s ∧
      AccountView.nextCursor applied s = .ok target s ∧
      readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧
      (ApplyGeometry cfg applied target →
        ((GovProposal.read s (AccountView.dataPtr prop)).actionKind = 0 →
          AboveStack (AccountView.ownerPtr target) 32 →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size
            (AccountView.ownerPtr target) 32 →
          AboveStack progId 32 →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size progId 32 →
          readPubkey s (AccountView.ownerPtr target) = readPubkey s progId) ∧
        ((GovProposal.read s (AccountView.dataPtr prop)).actionKind = 1 →
          AboveStack (AccountView.ownerPtr target) 32 →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size
            (AccountView.ownerPtr target) 32 →
          AboveStack progId 32 →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size progId 32 →
          AboveStack (AccountView.keyPtr cfg) 32 →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size
            (AccountView.keyPtr cfg) 32 →
          AboveStack (AccountView.keyPtr target) 32 →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size
            (AccountView.keyPtr target) 32 →
          SpanValid (AccountView.dataPtr prop) GovProposal.size →
          spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size
            (AccountView.dataPtr prop) GovProposal.size →
          readPubkey s (AccountView.ownerPtr target) = readPubkey s progId ∧
          (IncentiveTarget.read s (AccountView.dataPtr target)).cfg =
            readPubkey s (AccountView.keyPtr cfg) ∧
          readPubkey s (AccountView.keyPtr target) =
            (GovProposal.read s (AccountView.dataPtr prop)).targetKey)) := by
  run_unfolded +split h [handleApplyGovProposal, applyAddTarget, applySetWeight, applyDeadlineSlot,
    promotable, checkRec, checkSized, checkPdaKey]
  rotate_left 3
  cases h
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      hreq_1, fun ⟨_, validApplied, _, _, _, _⟩ => ⟨?_, fun h1 => absurd (hc.symm.trans h1) (by decide)⟩⟩
    intro _ abOwn djOwn abPid djPid
    have validOwn : SpanValid (AccountView.ownerPtr target) 32 := ⟨abOwn.1, abOwn.2⟩
    have validPid : SpanValid v.2.2.2 32 := ⟨abPid.1, abPid.2⟩
    have hO : readPubkey s₈ (AccountView.ownerPtr target) = readPubkey s (AccountView.ownerPtr target) := by
      svm_struct_update
    have hP : readPubkey s₈ v.2.2.2 = readPubkey s v.2.2.2 := by svm_struct_update
    rw [← hO, ← hP]
    exact hreq_20
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      hreq_1, fun ⟨_, validApplied, validTarget, _, djAT, _⟩ =>
        ⟨fun h0 => absurd (hc_1.symm.trans h0) (by decide), ?_⟩⟩
    intro _ abOwn djOwn abPid djPid abCfg djCfg abTk djTk validProp djAP
    have validOwn : SpanValid (AccountView.ownerPtr target) 32 := ⟨abOwn.1, abOwn.2⟩
    have validPid : SpanValid v.2.2.2 32 := ⟨abPid.1, abPid.2⟩
    have validCfgK : SpanValid (AccountView.keyPtr v.2.1) 32 := ⟨abCfg.1, abCfg.2⟩
    have validTk : SpanValid (AccountView.keyPtr target) 32 := ⟨abTk.1, abTk.2⟩
    have hO : readPubkey s₇ (AccountView.ownerPtr target) = readPubkey s (AccountView.ownerPtr target) := by
      svm_struct_update
    have hP : readPubkey s₇ v.2.2.2 = readPubkey s v.2.2.2 := by svm_struct_update
    have hT : IncentiveTarget.read s₇ (AccountView.dataPtr target) =
        IncentiveTarget.read s (AccountView.dataPtr target) := by svm_struct_update
    have hCK : readPubkey s₇ (AccountView.keyPtr v.2.1) = readPubkey s (AccountView.keyPtr v.2.1) := by
      svm_struct_update
    have hTK : readPubkey s₇ (AccountView.keyPtr target) = readPubkey s (AccountView.keyPtr target) := by
      svm_struct_update
    have hPr : GovProposal.read s₇ (AccountView.dataPtr prop) =
        GovProposal.read s (AccountView.dataPtr prop) := by svm_struct_update
    refine ⟨?_, ?_, ?_⟩
    · rw [← hO, ← hP]
      exact hreq_18
    · rw [← hT, ← hCK]
      exact hkey
    · rw [← hTK, ← hPr]
      exact hreq_22
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      hreq_1, fun _ => ⟨fun h0 => absurd h0 hc, fun h1 => absurd h1 hc_1⟩⟩

theorem veto_owners_cfg {input : Ptr} {s s' : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoPendingActivation input s = .ok () s') :
    ∃ n cfg ix progId origProp target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok origProp s ∧
      AccountView.nextCursor origProp s = .ok target s ∧
      readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧
      ((GovProposal.read s (AccountView.dataPtr origProp)).actionKind ≠ 2 →
        AboveStack (AccountView.ownerPtr target) 32 →
        AboveStack progId 32 →
        AboveStack (AccountView.keyPtr cfg) 32 →
        SpanValid (AccountView.dataPtr target) IncentiveTarget.size →
        readPubkey s (AccountView.ownerPtr target) = readPubkey s progId ∧
        (IncentiveTarget.read s (AccountView.dataPtr target)).cfg =
          readPubkey s (AccountView.keyPtr cfg)) := by
  run_unfolded +split h [handleVetoPendingActivation, checkRec, checkPdaKey]
  rotate_left 3
  cases h
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1, hreq_1,
      fun hne => absurd hc hne⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1, hreq_1,
      fun _ abOwn abPid abCfg validTarget => ?_⟩
    have hO := input_pubkey_kept hF₁ hHi abOwn
    have hP := input_pubkey_kept hF₁ hHi abPid
    have hCK := input_pubkey_kept hF₁ hHi abCfg
    have hT := IncentiveTarget.read_congr validTarget fun x hx =>
      input_mem_kept hF₁ hHi x (Nat.not_lt_of_ge (Nat.le_trans validTarget.1 hx.1))
    rw [← hO, ← hP, ← hT, ← hCK]
    exact ⟨hreq_11, hkey⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1, hreq_1,
      fun _ abOwn abPid abCfg validTarget => ?_⟩
    have hO := input_pubkey_kept hF₁ hHi abOwn
    have hP := input_pubkey_kept hF₁ hHi abPid
    have hCK := input_pubkey_kept hF₁ hHi abCfg
    have hT := IncentiveTarget.read_congr validTarget fun x hx =>
      input_mem_kept hF₁ hHi x (Nat.not_lt_of_ge (Nat.le_trans validTarget.1 hx.1))
    rw [← hO, ← hP, ← hT, ← hCK]
    exact ⟨hreq_11, hkey⟩

theorem claimPrefix_owners {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView × UInt64 × Ptr × UInt8}
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : claimPrefix input s = .ok args mid) :
    ∃ n cfg ix progId pool chk, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok pool s ∧
      AccountView.nextCursor pool s = .ok chk s ∧
      readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧
      readPubkey s (AccountView.ownerPtr pool) = readPubkey s progId ∧
      readPubkey s (AccountView.ownerPtr chk) = readPubkey s progId := by
  unfold claimPrefix claimOpenSlot checkRec checkTokenProg at h
  simp only [bind_assoc] at h
  svm_symexec h
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, pool, chk, hparse, hcursor, hcursor_1, hreq_1, hreq_4, hreq_7⟩

theorem splV1_mintTo_auth_checks {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {mint tok auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 9) (hOp : mem inv.dataPtr = 7)
    (hResolved : resolveDefaultCpiInfos mem inv = some (mint :: tok :: auth :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    cpiCalleeIsSigner mem inv 2 auth = true ∧
    memReadU32 mem mint.dataPtr = 1 ∧
    memEq32 mem (mint.dataPtr + 4) auth.keyPtr = true := by
  obtain ⟨hNotSys, hIsTok⟩ := isSplTokenV1Inv_flags hProg
  have hL1 : ¬ inv.dataLen < 1 := UInt64.not_lt.mpr (UInt64.le_trans (by decide) hLen)
  have hL9 : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr hLen
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hL1, hL9, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((7 : UInt8) == 3) = false by decide, show ((7 : UInt8) == 12) = false by decide,
    show ((7 : UInt8) == 7) = true by decide] at hOk
  split at hOk
  · cases hOk
  next hChk =>
    have hChkF : (!cpiCalleeIsWritable mem inv 0 mint || !cpiCalleeIsWritable mem inv 1 tok ||
        !cpiCalleeIsSigner mem inv 2 auth || !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
        !memEq32 mem tok.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) || !(tok.dataLen == 165) ||
        mem (mint.dataPtr + 45) != 1 || memReadU32 mem mint.dataPtr != 1 ||
        !memEq32 mem (mint.dataPtr + 4) auth.keyPtr || mem (tok.dataPtr + 108) != 1 ||
        !memEq32 mem tok.dataPtr mint.keyPtr) = false := Bool.eq_false_iff.mpr hChk
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq, beq_iff_eq] at hChkF
    exact ⟨hChkF.1.1.1.1.1.1.1.1.1.2, hChkF.1.1.1.2, hChkF.1.1.2⟩

theorem cpiSignedBySeeds_len1_spec {mem : UInt64 → UInt8} {progId seeds : List UInt8}
    {keyPtr seedsPtr : Ptr} (hPtr : seedsPtr ≠ 0)
    (hDec : decodeSignerSeedGroup mem (memReadU64 mem seedsPtr) (memReadU64 mem (seedsPtr + 8)).toNat =
      some seeds)
    (hSig : cpiSignedBySeeds mem progId keyPtr seedsPtr 1 = true) :
    pdaDerive seeds progId = memReadBytes mem keyPtr 32 ∧
    Ed25519.isOffCurveBytes (memReadBytes mem keyPtr 32) = true := by
  unfold cpiSignedBySeeds at hSig
  simp only [show ((1 : UInt64) == 0) = false by decide,
    show ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
    beq_false_of_ne hPtr, Bool.or_false, Bool.false_eq_true,
    show (1 : UInt64).toNat = 1 from rfl, cpiSignedBySeedsLoop] at hSig
  split at hSig
  · cases hSig
  · split at hSig
    · cases hSig
    · simp only [hDec, Bool.and_eq_true, beq_iff_eq] at hSig
      have hEq : pdaDerive seeds progId = memReadBytes mem keyPtr 32 := hSig.1
      exact ⟨hEq, hEq ▸ hSig.2⟩

end Percolator.Incentives.Proofs
