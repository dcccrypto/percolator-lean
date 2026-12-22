import Percolator.Incentives.Proofs.IncentivesEpochInvOps
import Percolator.Incentives.Proofs.IncentivesClose
import Percolator.Incentives.Proofs.IncentivesClaimOp3
import Percolator.Incentives.Proofs.IncentivesOp5Custody

/-!
# IncentivesModule — Per-Opcode Preservation Specs for `EpochCapSumInv` (Ops 1–8)

Compact pre/post account header, size, magic, field, and frame specifications for
Ops 1, 2, 3, 4, 5, 6, 7, 8 on real `Percolator.IncentivesModule.dispatch`, reusing
the universal theorems in `IncentivesAdmin`, `IncentivesClaim`, `IncentivesClaimOp3`,
`IncentivesClose`, and `IncentivesOp5Custody`.
-/

namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

private theorem list_extract3 {α : Type} {l : List α} (h : 3 ≤ l.length) :
    ∃ a b c r, l = a :: b :: c :: r := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, r, rfl⟩

private theorem list_extract4 {α : Type} {l : List α} (h : 4 ≤ l.length) :
    ∃ a b c d r, l = a :: b :: c :: d :: r := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, d, r, rfl⟩

private theorem list_extract6 {α : Type} {l : List α} (h : 6 ≤ l.length) :
    ∃ a b c d e f r, l = a :: b :: c :: d :: e :: f :: r := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, r⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, d, e, f, r, rfl⟩

private theorem list_extract8 {α : Type} {l : List α} (h : 8 ≤ l.length) :
    ∃ a b c d e f g h' r, l = a :: b :: c :: d :: e :: f :: g :: h' :: r := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h', r⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, d, e, f, g, h', r, rfl⟩

private theorem len_ge_of_parse {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : UInt64} {cfg : AccountView}
    {ixS : LeanSVM.ByteSlice} {prog : Ptr}
    (S : LocalTxSetup c ms sg ix pid)
    (hp : parseIxOnly ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok (n, cfg, ixS, prog)
      (serializeTx c ms sg ix pid)) :
    n.toNat = ms.length ∧ ixS.len.toNat = ix.size := by
  obtain ⟨rfl, _, rfl, _⟩ := parse_eq_of_bounds S.bounds hp
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hLen := hv.lenLt64
  rw [txAccSpecs_length] at hLen
  have hIx := S.bounds.2.2
  refine ⟨?_, ?_⟩
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen]
  · dsimp only
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-! ### Op 1 (`InitEpochPool`) -/

private theorem op1_meta {input : Ptr} {s s' : SvmState}
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitEpochPool input s = .ok () s') :
    ∃ n cfg ix progId target pool, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧
      AccountView.nextCursor target s = .ok pool s ∧
      3 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      accOwner s cfg = readPubkey s progId ∧ s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU32 (AccountView.dataPtr cfg + 0) = INC_CFG_MAGIC ∧
      accOwner s target = readPubkey s progId ∧
      s.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
      s.readU32 (AccountView.dataPtr target + 0) = INC_TARGET_MAGIC ∧
      accOwner s pool = readPubkey s progId ∧ s.readU64 (pool + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧
      (EpochPool.read s (AccountView.dataPtr pool)).magic = 0 ∧
      (SpanValid (AccountView.dataPtr pool) EpochPool.size →
        WritesOnly s s' [(AccountView.dataPtr pool, EpochPool.size)]) := by
  unfold handleInitEpochPool checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, hparse, hcursor, hcursor_1,
    UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
    hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, hreq_8, hreq_9, hreq_7, hreq_11,
    fun valid => by close_writes_only hframe⟩

theorem op1_epoch_inv_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 1) (hOk : incOk c pid ms sg ix = true) :
    ∃ cfg target pool rest, ms = cfg :: target :: pool :: rest ∧ 9 ≤ ix.size ∧
      let c0 := cfgOf c cfg.key
      let t0 := tgtOf c target.key
      let c' := runInc c pid ms sg ix
      let p' := poolOf c' pool.key
      let base := incBaseMint c0.initEpochMint.toNat c0.rampStep.toNat
        c0.terminalEpochMint.toNat p'.epoch.toNat
      (c.acctOrEmpty cfg.key).owner = pid ∧ (c.acctOrEmpty cfg.key).data.size = 208 ∧
      c0.magic = INC_CFG_MAGIC ∧
      (c.acctOrEmpty target.key).owner = pid ∧ (c.acctOrEmpty target.key).data.size = 144 ∧
      t0.magic = INC_TARGET_MAGIC ∧ t0.cfg = cfg.key ∧
      (c.acctOrEmpty pool.key).owner = pid ∧ (c.acctOrEmpty pool.key).data.size = 104 ∧
      (poolOf c pool.key).magic = 0 ∧
      (c'.accts pool.key).isSome ∧ (c'.acctOrEmpty pool.key).owner = pid ∧
      (c'.acctOrEmpty pool.key).data.size = 104 ∧
      p'.magic = INC_POOL_MAGIC ∧ p'.cfg = cfg.key ∧ p'.target = target.key ∧
      p'.totalMinted = 0 ∧ 0 < c0.epochLenSlots.toNat ∧ c0.genesisSlot.toNat ≤ c.slot.toNat ∧
      p'.epoch.toNat = (c.slot.toNat - c0.genesisSlot.toNat) / c0.epochLenSlots.toNat ∧
      isCanonicalIncPda TAG_INC_POOL target.key (u64ToLeBytes p'.epoch) pid pool.key ∧
      p'.epochMintCap.toNat ≤
        base * (effValue t0.activeWeight t0.pendingWeight t0.pendingActivateEpoch p'.epoch).toNat / 10_000 ∧
      (∀ k, k ≠ pool.key → c'.accts k = c.accts k) := by
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleInitEpochPool ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 1) (opcodeInput_of_bounds S.bounds 1 (by omega) hTag)).symm.trans hDisp
  obtain ⟨n, cfgV, ixS, progV, tgtV, poolV, hp, hc1, hc2, hN3, hIx9,
    hCfgOwnS, hCfgLenS, hCfgMagS, hTgtOwnS, hTgtLenS, hTgtMagS,
    hPoolOwnS, hPoolLenS, hPoolWrS, hPoolMag0S, hWO⟩ := op1_meta (sp_ge 161 (by decide)) sp_le hRun
  obtain ⟨hNeq, hIxeq⟩ := len_ge_of_parse S hp
  obtain ⟨cfg, target, pool, rest, rfl⟩ := list_extract3 (hNeq ▸ hN3)
  have hIx9' : 9 ≤ ix.size := hIxeq ▸ hIx9
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hT := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp) hc1
  have hP := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp) (hT ▸ hc2)
  subst hT
  subst hP
  have hPid := serializeTx_progId_eq c (cfg :: target :: pool :: rest) sg ix pid S.bounds
  have hI0 := serializeTx_slot_info c (cfg :: target :: pool :: rest) sg ix pid S.bounds
    (j := 0) (by simp) (nonDup_of_local S (j := 0) (by simp))
  have hI1 := serializeTx_slot_info c (cfg :: target :: pool :: rest) sg ix pid S.bounds
    (j := 1) (by simp) (nonDup_of_local S (j := 1) (by simp))
  have hI2 := serializeTx_slot_info c (cfg :: target :: pool :: rest) sg ix pid S.bounds
    (j := 2) (by simp) (nonDup_of_local S (j := 2) (by simp))
  have hCfgOwn : (c.acctOrEmpty cfg.key).owner = pid := by
    unfold accOwner at hCfgOwnS
    rw [hI0.2.2.2.2.1, hPid] at hCfgOwnS
    exact hCfgOwnS
  have hTgtOwn : (c.acctOrEmpty target.key).owner = pid := by
    unfold accOwner at hTgtOwnS
    rw [hI1.2.2.2.2.1, hPid] at hTgtOwnS
    exact hTgtOwnS
  have hPoolOwn : (c.acctOrEmpty pool.key).owner = pid := by
    unfold accOwner at hPoolOwnS
    rw [hI2.2.2.2.2.1, hPid] at hPoolOwnS
    exact hPoolOwnS
  have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
    have h := slot_dataLen_toNat S (j := 0) (by simp)
    rw [hCfgLenS] at h
    exact h.symm
  have hTgtSz : (c.acctOrEmpty target.key).data.size = 144 := by
    have h := slot_dataLen_toNat S (j := 1) (by simp)
    rw [hTgtLenS] at h
    exact h.symm
  have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
    have h := slot_dataLen_toNat S (j := 2) (by simp)
    rw [hPoolLenS] at h
    exact h.symm
  have hCfgMag : (cfgOf c cfg.key).magic = INC_CFG_MAGIC :=
    (congrArg IncentiveConfig.magic ((bytesMatch_pre S (j := 0) (by simp)).cfg hCfgSz)).trans hCfgMagS
  have hTgtMag : (tgtOf c target.key).magic = INC_TARGET_MAGIC :=
    (congrArg IncentiveTarget.magic ((bytesMatch_pre S (j := 1) (by simp)).target hTgtSz)).trans hTgtMagS
  have hPoolMag0 : (poolOf c pool.key).magic = 0 :=
    (congrArg EpochPool.magic ((bytesMatch_pre S (j := 2) (by simp)).pool hPoolSz)).trans hPoolMag0S
  have hPoolWr := slot_writable_meta S (j := 2) (by simp) hPoolWrS
  have hWOP := hWO (slot_spanValid S (j := 2) (by simp) (sz := EpochPool.size)
    (le_size_add_pad (by decide)))
  have hHdr2 := slot_hdr_kept_of_data_writesOnly S hLive hWOP (DirtyKeys := fun k => k = pool.key)
    (fun w hw => by
      simp only [List.mem_singleton] at hw
      rw [hw]
      dsimp only
      exact ⟨2, by simp, rfl, rfl, le_size_add_pad (by decide)⟩)
    (j := 2) (by simp) hPoolWr (by simp [hPoolSz])
  have hRunEq : runInc c pid (cfg :: target :: pool :: rest) sg ix =
      commitTx c (cfg :: target :: pool :: rest) sg post := runInc_of_ok hDisp
  obtain ⟨hBps, _, hEpPos, hGenLe, _, hTgtCfg, hPda, hEpEq, hPMag, hPCfg, hPEp,
    hMint0, hPTgt, hCapEq, _, _, hFr⟩ :=
    op1_initEpochPool_proved.1 c pid cfg target pool rest sg ix S hLive hIx9' hTag hOk
  refine ⟨cfg, target, pool, rest, rfl, hIx9', hCfgOwn, hCfgSz, hCfgMag,
    hTgtOwn, hTgtSz, hTgtMag, hTgtCfg, hPoolOwn, hPoolSz, hPoolMag0, ?_, ?_, ?_,
    hPMag, hPCfg, hPTgt, hMint0, hEpPos, hGenLe, hPEp ▸ hEpEq, hPEp ▸ hPda, ?_, hFr⟩
  · rw [hRunEq]
    exact hHdr2.1
  · rw [hRunEq]
    exact hHdr2.2.1.trans hPoolOwn
  · rw [hRunEq]
    exact hHdr2.2.2.1.trans hPoolSz
  · rw [hPEp, hCapEq]
    have hBudLe : incBaseMint (cfgOf c cfg.key).initEpochMint.toNat (cfgOf c cfg.key).rampStep.toNat
        (cfgOf c cfg.key).terminalEpochMint.toNat (byteArrayReadU64 ix 1).toNat *
        (effValue (cfgOf c cfg.key).activeMintBps (cfgOf c cfg.key).pendingMintBps
          (cfgOf c cfg.key).pendingMintActivateEpoch (byteArrayReadU64 ix 1)).toNat / 10_000 ≤
        incBaseMint (cfgOf c cfg.key).initEpochMint.toNat (cfgOf c cfg.key).rampStep.toNat
          (cfgOf c cfg.key).terminalEpochMint.toNat (byteArrayReadU64 ix 1).toNat :=
      Nat.div_le_of_le_mul (by
        have hB : (effValue (cfgOf c cfg.key).activeMintBps (cfgOf c cfg.key).pendingMintBps
            (cfgOf c cfg.key).pendingMintActivateEpoch (byteArrayReadU64 ix 1)).toNat ≤ 10_000 := hBps
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ hB)
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hBudLe)

/-! ### Op 2 (`SubmitReceipt`) -/

private theorem op2_meta {input : Ptr} {s s' : SvmState}
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt owner, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧ AccountView.nextCursor target s = .ok pool s ∧
      AccountView.nextCursor pool s = .ok chk s ∧ AccountView.nextCursor chk s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧
      6 ≤ n.toNat ∧ 2 ≤ ix.len.toNat ∧
      accOwner s pool = readPubkey s progId ∧ s.readU64 (pool + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU32 (AccountView.dataPtr pool + 0) = INC_POOL_MAGIC ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (chk + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      s.readU8 (chk + ABI.accIsWritableOffset) ≠ 0 ∧
      (SpanValid (AccountView.dataPtr pool) EpochPool.size →
        SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        spansDisjoint (AccountView.dataPtr pool) EpochPool.size
          (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        WritesOnly s s' [(AccountView.dataPtr pool, EpochPool.size),
          (AccountView.dataPtr chk, ReceiptCheckpoint.size)] ∧
        let p0 := EpochPool.read s (AccountView.dataPtr pool)
        let p' := EpochPool.read s' (AccountView.dataPtr pool)
        p'.magic = p0.magic ∧ p'.cfg = p0.cfg ∧ p'.epoch = p0.epoch ∧ p'.target = p0.target ∧
        p'.epochMintCap = p0.epochMintCap ∧ p'.totalMinted = p0.totalMinted) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  have h6 : (6 : UInt64).toNat = 6 := rfl
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, receipt, owner,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, ?_,
    UInt64.le_iff_toNat_le.mp hreq.2,
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    fun validPool validChk hDisj => ?_⟩
  · rw [← h6]
    exact UInt64.le_iff_toNat_le.mp (by assumption)
  have hWO : WritesOnly s s' [(AccountView.dataPtr pool, EpochPool.size),
      (AccountView.dataPtr chk, ReceiptCheckpoint.size)] := by close_writes_only hframe
  refine ⟨hWO, by svm_struct_update, ?_, by svm_struct_update, ?_,
    by svm_struct_update, by svm_struct_update⟩
  · have hP := validPool.field_noWrap (off := EpochPool.cfgOff) (w := 32) (by decide)
    have hSc := validPool.field_noWrap (off := EpochPool.totalScoreOff) (w := 8) (by decide)
    have hChkIn : ∀ y, ((((((((SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.magicOff) 4 y ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.hasClaimedOff) 1 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.cfgOff) 32 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.targetOff) 32 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.receiptKeyOff) 32 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.ownerOff) 32 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.lastEpochOff) 8 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.lastCountedSlotOff) 8 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.epochScoreOff) 8 y) →
        inSpan (AccountView.dataPtr chk) ReceiptCheckpoint.size y := by
      intro y
      split_or_imp
      all_goals exact fun w => inSpan_of_field validChk (by decide) w
    exact readPubkey_eq_of_memEqRange hP.2.1 fun x hx =>
      hframe.mem x (by
        intro hBad
        rcases hBad with hSt | (hChkW | hScW)
        · have := validPool.1
          unfold inSpan at hx
          omega
        · have hIn := hChkIn x hChkW
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have hOff : EpochPool.cfgOff.toNat = 8 := rfl
          have h104 : EpochPool.size.toNat = 104 := rfl
          unfold spansDisjoint at hDisj
          unfold inSpan at hx hIn
          omega
        · have h32 : (32 : UInt64).toNat = 32 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hOff : EpochPool.cfgOff.toNat = 8 := rfl
          have hScO : EpochPool.totalScoreOff.toNat = 56 := rfl
          unfold SymExec.WSpan at hScW
          unfold inSpan at hx
          omega)
  · have hP := validPool.field_noWrap (off := EpochPool.targetOff) (w := 32) (by decide)
    have hSc := validPool.field_noWrap (off := EpochPool.totalScoreOff) (w := 8) (by decide)
    have hChkIn : ∀ y, ((((((((SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.magicOff) 4 y ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.hasClaimedOff) 1 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.cfgOff) 32 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.targetOff) 32 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.receiptKeyOff) 32 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.ownerOff) 32 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.lastEpochOff) 8 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.lastCountedSlotOff) 8 y) ∨
        SymExec.WSpan (AccountView.dataPtr chk + ReceiptCheckpoint.epochScoreOff) 8 y) →
        inSpan (AccountView.dataPtr chk) ReceiptCheckpoint.size y := by
      intro y
      split_or_imp
      all_goals exact fun w => inSpan_of_field validChk (by decide) w
    exact readPubkey_eq_of_memEqRange hP.2.1 fun x hx =>
      hframe.mem x (by
        intro hBad
        rcases hBad with hSt | (hChkW | hScW)
        · have := validPool.1
          unfold inSpan at hx
          omega
        · have hIn := hChkIn x hChkW
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have hOff : EpochPool.targetOff.toNat = 72 := rfl
          have h104 : EpochPool.size.toNat = 104 := rfl
          unfold spansDisjoint at hDisj
          unfold inSpan at hx hIn
          omega
        · have h32 : (32 : UInt64).toNat = 32 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hOff : EpochPool.targetOff.toNat = 72 := rfl
          have hScO : EpochPool.totalScoreOff.toNat = 56 := rfl
          unfold SymExec.WSpan at hScW
          unfold inSpan at hx
          omega)

theorem op2_epoch_inv_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 2) (hOk : incOk c pid ms sg ix = true) :
    ∃ cfg target pool chk receipt owner rest,
      ms = cfg :: target :: pool :: chk :: receipt :: owner :: rest ∧ 2 ≤ ix.size ∧
      let p0 := poolOf c pool.key
      let c' := runInc c pid ms sg ix
      let p' := poolOf c' pool.key
      (c.acctOrEmpty pool.key).owner = pid ∧ (c.acctOrEmpty pool.key).data.size = 104 ∧
      p0.magic = INC_POOL_MAGIC ∧ (c.acctOrEmpty chk.key).data.size = 160 ∧
      (c'.accts pool.key).isSome ∧ (c'.acctOrEmpty pool.key).owner = pid ∧
      (c'.acctOrEmpty pool.key).data.size = 104 ∧
      p'.magic = p0.magic ∧ p'.cfg = p0.cfg ∧ p'.epoch = p0.epoch ∧ p'.target = p0.target ∧
      p'.epochMintCap = p0.epochMintCap ∧ p'.totalMinted = p0.totalMinted ∧
      (c'.acctOrEmpty chk.key).data.size = 160 ∧
      (∀ k, k ≠ pool.key → k ≠ chk.key → c'.accts k = c.accts k) := by
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleSubmitReceipt ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 2) (opcodeInput_of_bounds S.bounds 2 (by omega) hTag)).symm.trans hDisp
  obtain ⟨n, cfgV, ixS, progV, tgtV, poolV, chkV, recV, ownV, hp, hc1, hc2, hc3, hc4, hc5,
    hN6, hIx2, hPoolOwnS, hPoolLenS, hPoolMagS, hPoolWrS, hChkLenS, hChkWrS, hPost⟩ :=
    op2_meta (sp_ge 265 (by decide)) sp_le hRun
  obtain ⟨hNeq, hIxeq⟩ := len_ge_of_parse S hp
  obtain ⟨cfg, target, pool, chk, receipt, owner, rest, rfl⟩ := list_extract6 (hNeq ▸ hN6)
  have hIx2' : 2 ≤ ix.size := hIxeq ▸ hIx2
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hT := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp) hc1
  have hP := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp) (hT ▸ hc2)
  have hK := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp) (hP ▸ hc3)
  have hR := nextCursor_eq_of_bounds S.bounds (j := 3) (by simp) (hK ▸ hc4)
  have hO := nextCursor_eq_of_bounds S.bounds (j := 4) (by simp) (hR ▸ hc5)
  subst hT
  subst hP
  subst hK
  subst hR
  subst hO
  let ms' := cfg :: target :: pool :: chk :: receipt :: owner :: rest
  have hPid := serializeTx_progId_eq c ms' sg ix pid S.bounds
  have hI2 := serializeTx_slot_info c ms' sg ix pid S.bounds (j := 2) (by simp [ms'])
    (nonDup_of_local S (j := 2) (by simp))
  have hPoolOwn : (c.acctOrEmpty pool.key).owner = pid := by
    unfold accOwner at hPoolOwnS
    rw [hI2.2.2.2.2.1, hPid] at hPoolOwnS
    exact hPoolOwnS
  have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
    have h := slot_dataLen_toNat S (j := 2) (by simp)
    rw [hPoolLenS] at h
    exact h.symm
  have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
    have h := slot_dataLen_toNat S (j := 3) (by simp)
    rw [hChkLenS] at h
    exact h.symm
  have hPoolPre : poolOf c pool.key = EpochPool.read (serializeTx c ms' sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2)) :=
    (bytesMatch_pre S (j := 2) (by simp)).pool hPoolSz
  have hPoolMag : (poolOf c pool.key).magic = INC_POOL_MAGIC := by
    rw [hPoolPre]
    exact hPoolMagS
  have hSpanP := slot_spanValid S (j := 2) (by simp) (sz := EpochPool.size)
    (le_size_add_pad (by decide))
  have hSpanK := slot_spanValid S (j := 3) (by simp) (sz := ReceiptCheckpoint.size)
    (le_size_add_pad (by decide))
  have hDisjPK := slot_data_disjoint S (i := 2) (j := 3) (by simp) (by simp)
    (by decide) (sz1 := EpochPool.size) (sz2 := ReceiptCheckpoint.size)
    (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
  obtain ⟨hWO, hPMag, hPCfg, hPEp, hPTgt, hPCap, hPMint⟩ := hPost hSpanP hSpanK hDisjPK
  have hPoolWr := slot_writable_meta S (j := 2) (by simp) hPoolWrS
  have hChkWr := slot_writable_meta S (j := 3) (by simp) hChkWrS
  have hInW : ∀ w ∈ [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2), EpochPool.size),
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3), ReceiptCheckpoint.size)],
      ∃ (i : Nat) (hi : i < ms'.length), ((ms'[i]'hi).key = pool.key ∨ (ms'[i]'hi).key = chk.key) ∧
        w.1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) i) ∧
        w.2.toNat ≤ (c.acctOrEmpty (ms'[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨2, by simp [ms'], Or.inl rfl, rfl, le_size_add_pad (n := EpochPool.size.toNat) (by decide)⟩
    · exact ⟨3, by simp [ms'], Or.inr rfl, rfl,
        le_size_add_pad (n := ReceiptCheckpoint.size.toNat) (by decide)⟩
  have hHdr2 := slot_hdr_kept_of_data_writesOnly S hLive hWO
    (DirtyKeys := fun k => k = pool.key ∨ k = chk.key) hInW (j := 2) (by simp)
    hPoolWr (by simpa [ms'] using hPoolSz ▸ (by decide : 0 < 104))
  have hHdr3 := slot_hdr_kept_of_data_writesOnly S hLive hWO
    (DirtyKeys := fun k => k = pool.key ∨ k = chk.key) hInW (j := 3) (by simp)
    hChkWr (by simpa [ms'] using hChkSz ▸ (by decide : 0 < 160))
  have hRunEq : runInc c pid ms' sg ix = commitTx c ms' sg post := runInc_of_ok hDisp
  have hPoolPost : poolOf (commitTx c ms' sg post) pool.key =
      EpochPool.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2)) :=
    hHdr2.2.2.2.pool (hHdr2.2.2.1.trans hPoolSz)
  have hFr := (op2_submitReceipt_proved.1 c pid cfg target pool chk receipt owner rest sg ix
    S hLive hIx2' hTag hOk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨cfg, target, pool, chk, receipt, owner, rest, rfl, hIx2',
    hPoolOwn, hPoolSz, hPoolMag, hChkSz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFr⟩
  · rw [hRunEq]
    exact hHdr2.1
  · rw [hRunEq]
    exact hHdr2.2.1.trans hPoolOwn
  · rw [hRunEq]
    exact hHdr2.2.2.1.trans hPoolSz
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hPMag
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hPCfg
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hPEp
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hPTgt
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hPCap
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hPMint
  · rw [hRunEq]
    exact hHdr3.2.2.1.trans hChkSz

/-! ### Op 3 (`ClaimEpoch`) -/

private theorem op3_pool_fields_mid {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView × UInt64 × Ptr × UInt8}
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : claimPrefix input s = .ok args mid) :
    ∃ n cfg ix progId pool chk, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok pool s ∧
      AccountView.nextCursor pool s = .ok chk s ∧
      8 ≤ n.toNat ∧ s.readU32 (AccountView.dataPtr pool + 0) = INC_POOL_MAGIC ∧
      (SpanValid (AccountView.dataPtr pool) EpochPool.size →
        SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        spansDisjoint (AccountView.dataPtr pool) EpochPool.size
          (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        let p0 := EpochPool.read s (AccountView.dataPtr pool)
        let pM := EpochPool.read mid (AccountView.dataPtr pool)
        pM.magic = p0.magic ∧ pM.cfg = p0.cfg ∧ pM.epoch = p0.epoch ∧
        pM.target = p0.target ∧ pM.epochMintCap = p0.epochMintCap) := by
  unfold claimPrefix claimOpenSlot checkRec checkTokenProg at h
  simp only [bind_assoc] at h
  svm_symexec h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, pool, chk, hparse, hcursor, hcursor_1, ?_, by assumption,
    fun validPool validChk hDisj => ?_⟩
  · rw [← h8]
    exact UInt64.le_iff_toNat_le.mp (by assumption)
  refine ⟨by svm_struct_update, ?_, by svm_struct_update, ?_, by svm_struct_update⟩
  · have hP := validPool.field_noWrap (off := EpochPool.cfgOff) (w := 32) (by decide)
    have hM := validPool.field_noWrap (off := EpochPool.totalMintedOff) (w := 8) (by decide)
    exact readPubkey_eq_of_memEqRange hP.2.1 fun x hx =>
      hframe.mem x (by
        intro hBad
        rcases hBad with hSt | (hChkW | hMW)
        · have := validPool.1
          unfold inSpan at hx
          omega
        · have hIn := inSpan_of_field validChk (by decide) hChkW
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have hOff : EpochPool.cfgOff.toNat = 8 := rfl
          have h104 : EpochPool.size.toNat = 104 := rfl
          unfold spansDisjoint at hDisj
          unfold inSpan at hx hIn
          omega
        · have h32 : (32 : UInt64).toNat = 32 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hOff : EpochPool.cfgOff.toNat = 8 := rfl
          have hMOff : EpochPool.totalMintedOff.toNat = 64 := rfl
          unfold SymExec.WSpan at hMW
          unfold inSpan at hx
          omega)
  · have hP := validPool.field_noWrap (off := EpochPool.targetOff) (w := 32) (by decide)
    have hM := validPool.field_noWrap (off := EpochPool.totalMintedOff) (w := 8) (by decide)
    exact readPubkey_eq_of_memEqRange hP.2.1 fun x hx =>
      hframe.mem x (by
        intro hBad
        rcases hBad with hSt | (hChkW | hMW)
        · have := validPool.1
          unfold inSpan at hx
          omega
        · have hIn := inSpan_of_field validChk (by decide) hChkW
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have hOff : EpochPool.targetOff.toNat = 72 := rfl
          have h104 : EpochPool.size.toNat = 104 := rfl
          unfold spansDisjoint at hDisj
          unfold inSpan at hx hIn
          omega
        · have h32 : (32 : UInt64).toNat = 32 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hOff : EpochPool.targetOff.toNat = 72 := rfl
          have hMOff : EpochPool.totalMintedOff.toNat = 64 := rfl
          unfold SymExec.WSpan at hMW
          unfold inSpan at hx
          omega)

theorem op3_epoch_inv_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 3) (hOk : incOk c pid ms sg ix = true) :
    ∃ cfg pool chk owner mint destTok incAuth tokProg rest,
      ms = cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest ∧
      let p0 := poolOf c pool.key
      let c' := runInc c pid ms sg ix
      let p' := poolOf c' pool.key
      (c.acctOrEmpty pool.key).owner = pid ∧ (c.acctOrEmpty pool.key).data.size = 104 ∧
      p0.magic = INC_POOL_MAGIC ∧
      (c.acctOrEmpty chk.key).data.size = 160 ∧
      (c.acctOrEmpty mint.key).data.size = 82 ∧
      (c.acctOrEmpty destTok.key).data.size = 165 ∧
      (c'.accts pool.key).isSome ∧ (c'.acctOrEmpty pool.key).owner = pid ∧
      (c'.acctOrEmpty pool.key).data.size = 104 ∧
      p'.magic = p0.magic ∧ p'.cfg = p0.cfg ∧ p'.epoch = p0.epoch ∧ p'.target = p0.target ∧
      p'.epochMintCap = p0.epochMintCap ∧ p'.totalMinted.toNat ≤ p'.epochMintCap.toNat ∧
      (c'.acctOrEmpty chk.key).data.size = 160 ∧
      (c'.acctOrEmpty mint.key).data.size = 82 ∧
      (c'.acctOrEmpty destTok.key).data.size = 165 ∧
      (∀ k, k ≠ pool.key → k ≠ chk.key → k ≠ mint.key → k ≠ destTok.key → c'.accts k = c.accts k) := by
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleClaimEpoch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 3) (opcodeInput_of_bounds S.bounds 3 (by omega) hTag)).symm.trans hDisp
  obtain ⟨args, mid, hPre, hMint⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨n8, cfg8, ix8, prog8, pool8, chk8, hpF, hc1F, hc2F, hN8, hPoolMagS, hMidFields⟩ :=
    op3_pool_fields_mid (sp_ge 49 (by decide)) sp_le hPre
  obtain ⟨hNeq, _⟩ := len_ge_of_parse S hpF
  obtain ⟨cfg, pool, chk, owner, mint, destTok, incAuth, tokProg, rest, rfl⟩ :=
    list_extract8 (hNeq ▸ hN8)
  let ms' := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
  change LocalTxSetup c ms' sg ix pid at S
  change IncLive c ms' at hLive
  change handleClaimEpoch ACC_MEM_LO (serializeTx c ms' sg ix pid) = .ok () post at hRun
  change claimPrefix ACC_MEM_LO (serializeTx c ms' sg ix pid) = .ok args mid at hPre
  change parseIxOnly ACC_MEM_LO (serializeTx c ms' sg ix pid) =
    .ok (n8, cfg8, ix8, prog8) (serializeTx c ms' sg ix pid) at hpF
  change AccountView.nextCursor cfg8 (serializeTx c ms' sg ix pid) =
    .ok pool8 (serializeTx c ms' sg ix pid) at hc1F
  change AccountView.nextCursor pool8 (serializeTx c ms' sg ix pid) =
    .ok chk8 (serializeTx c ms' sg ix pid) at hc2F
  change (serializeTx c ms' sg ix pid).readU32 (AccountView.dataPtr pool8 + 0) =
    INC_POOL_MAGIC at hPoolMagS
  change SpanValid (AccountView.dataPtr pool8) EpochPool.size →
    SpanValid (AccountView.dataPtr chk8) ReceiptCheckpoint.size →
    spansDisjoint (AccountView.dataPtr pool8) EpochPool.size
      (AccountView.dataPtr chk8) ReceiptCheckpoint.size →
    let p0 := EpochPool.read (serializeTx c ms' sg ix pid) (AccountView.dataPtr pool8)
    let pM := EpochPool.read mid (AccountView.dataPtr pool8)
    pM.magic = p0.magic ∧ pM.cfg = p0.cfg ∧ pM.epoch = p0.epoch ∧
    pM.target = p0.target ∧ pM.epochMintCap = p0.epochMintCap at hMidFields
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, payout, hpEx, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
    hArgsEq, _, hPoolLen, hChkLen, hPoolWrS, hChkWrS, hTokKey, _, _, _,
    hMidCpi, hMidPriv, hMidSpHi, hMidSpLo, hMidWO⟩ :=
    claimPrefix_extra (sp_ge 49 (by decide)) sp_le hPre
  obtain ⟨_, hMidProgId0, _, _, _, _⟩ := claimPrefix_cfg (sp_ge 49 (by decide)) sp_le hPre
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hpEx
  have hP := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms']) hc1
  have hK := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms']) (hP ▸ hc2)
  have hO := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms']) (hK ▸ hc3)
  have hM := nextCursor_eq_of_bounds S.bounds (j := 3) (by simp [ms']) (hO ▸ hc4)
  have hD := nextCursor_eq_of_bounds S.bounds (j := 4) (by simp [ms']) (hM ▸ hc5)
  have hA := nextCursor_eq_of_bounds S.bounds (j := 5) (by simp [ms']) (hD ▸ hc6)
  have hT := nextCursor_eq_of_bounds S.bounds (j := 6) (by simp [ms']) (hA ▸ hc7)
  subst hP
  subst hK
  subst hO
  subst hM
  subst hD
  subst hA
  subst hT
  obtain ⟨_, hCfgF, _, _⟩ := parse_eq_of_bounds S.bounds hpF
  subst hCfgF
  have hPF := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms']) hc1F
  have hKF := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms']) (hPF ▸ hc2F)
  subst hPF
  subst hKF
  rw [hArgsEq] at hMint
  have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
    have h := slot_dataLen_toNat S (j := 1) (by simp [ms'])
    rw [hPoolLen] at h
    exact h.symm
  have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
    have h := slot_dataLen_toNat S (j := 2) (by simp [ms'])
    rw [hChkLen] at h
    exact h.symm
  have hPoolPre : poolOf c pool.key = EpochPool.read (serializeTx c ms' sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 1)) :=
    (bytesMatch_pre S (j := 1) (by simp [ms'])).pool hPoolSz
  have hPoolMag : (poolOf c pool.key).magic = INC_POOL_MAGIC := by
    rw [hPoolPre]
    exact hPoolMagS
  have hSpanPool := slot_spanValid S (j := 1) (by simp [ms']) (sz := EpochPool.size)
    (le_size_add_pad (by decide))
  have hSpanChk := slot_spanValid S (j := 2) (by simp [ms']) (sz := ReceiptCheckpoint.size)
    (le_size_add_pad (by decide))
  have hDisjPK := slot_data_disjoint S (i := 1) (j := 2) (by simp [ms']) (by simp [ms'])
    (by decide) (sz1 := EpochPool.size) (sz2 := ReceiptCheckpoint.size)
    (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
  have hMidWrites := hMidWO hSpanChk hSpanPool
  obtain ⟨hMMag, hMCfg, hMEp, hMTgt, hMCap⟩ := hMidFields hSpanPool hSpanChk hDisjPK
  have hSpGe417 : 417 ≤ (serializeTx c ms' sg ix pid).stackSp.toNat := sp_ge 417 (by decide)
  have hMidRoom : StackRoom mid 369 := ⟨by omega, hMidSpHi⟩
  obtain ⟨hMintSz, hDestSz, hMintWrM, hDestWrM, _, _, _, _, _, _, _, hCpiFr⟩ :=
    op3_mint_cpi_effect S hMidRoom hMidCpi hMidPriv hMidProgId0 hTokKey hMidWrites hMint
  have hPoolWr := slot_writable_meta S (j := 1) (by simp [ms']) hPoolWrS
  have hChkWr := slot_writable_meta S (j := 2) (by simp [ms']) hChkWrS
  have hMidMem := mem_eq_of_data_writesOnly S hMidWrites
    (DirtyKeys := fun k => k = pool.key ∨ k = chk.key)
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨2, by simp [ms'], Or.inr rfl, rfl,
          le_size_add_pad (n := ReceiptCheckpoint.size.toNat) (by decide)⟩
      · exact ⟨1, by simp [ms'], Or.inl rfl, rfl,
          le_size_add_pad (n := EpochPool.size.toNat) (by decide)⟩)
  have hIMint := serializeTx_slot_info c ms' sg ix pid S.bounds (j := 4) (by simp [ms'])
    (nonDup_of_local S (j := 4) (by simp [ms']))
  have hIDest := serializeTx_slot_info c ms' sg ix pid S.bounds (j := 5) (by simp [ms'])
    (nonDup_of_local S (j := 5) (by simp [ms']))
  have hdpMint := dataPtr_toNat_eq pid S.bounds (j := 4) (by simp [ms'])
    (nonDup_of_local S (j := 4) (by simp [ms']))
  have hdpDest := dataPtr_toNat_eq pid S.bounds (j := 5) (by simp [ms'])
    (nonDup_of_local S (j := 5) (by simp [ms']))
  have h36N : (36 : UInt64).toNat = 36 := rfl
  have h64N : (64 : UInt64).toNat = 64 := rfl
  have hPadN : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h2M := hIMint.2.1
  have h2D := hIDest.2.1
  have h36 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 4) + 36).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 4)).toNat + 36 :=
    MathAuto.toNat_add_eq (by omega)
  have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 5) + 64).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 5)).toNat + 64 :=
    MathAuto.toNat_add_eq (by omega)
  have hPostEqMid : ∀ {j : Nat} (hj : j < ms'.length) (x : Ptr),
      (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j).toNat ≤ x.toNat →
      ((j ≠ 4 ∧ j ≠ 5 ∧ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j).toNat + 88 +
          (c.acctOrEmpty (ms'[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) ∨
       x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j).toNat + 88) →
      post.mem x = mid.mem x := by
    intro j hj x hx1 hCase
    have hI := serializeTx_slot_info c ms' sg ix pid S.bounds hj (nonDup_of_local S hj)
    have h1 := hI.1
    have h2 := hI.2.1
    have h1M := hIMint.1
    have h1D := hIDest.1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    refine hCpiFr x (by omega) ?_ ?_
    · intro hIn
      unfold inSpan at hIn
      rw [h36] at hIn
      rcases hCase with ⟨hne4, _, hx2⟩ | hx2
      · rcases slot_disjoint_ne S (i := j) (j := 4) hj (by simp [ms']) hne4 with hlt | hgt
        · omega
        · omega
      · by_cases hEq4 : j = 4
        · subst hEq4
          omega
        · rcases slot_disjoint_ne S (i := j) (j := 4) hj (by simp [ms']) hEq4 with hlt | hgt
          · omega
          · omega
    · intro hIn
      unfold inSpan at hIn
      rw [h64] at hIn
      rcases hCase with ⟨_, hne5, hx2⟩ | hx2
      · rcases slot_disjoint_ne S (i := j) (j := 5) hj (by simp [ms']) hne5 with hlt | hgt
        · omega
        · omega
      · by_cases hEq5 : j = 5
        · subst hEq5
          omega
        · rcases slot_disjoint_ne S (i := j) (j := 5) hj (by simp [ms']) hEq5 with hlt | hgt
          · omega
          · omega
  have hSlotHdr : ∀ (j : Nat) (hj : j < ms'.length),
      metaIsWritable ms' (ms'[j]'hj).key = true →
      0 < (c.acctOrEmpty (ms'[j]'hj).key).data.size →
      ((commitTx c ms' sg post).accts (ms'[j]'hj).key).isSome ∧
      ((commitTx c ms' sg post).acctOrEmpty (ms'[j]'hj).key).owner =
        (c.acctOrEmpty (ms'[j]'hj).key).owner ∧
      ((commitTx c ms' sg post).acctOrEmpty (ms'[j]'hj).key).data.size =
        (c.acctOrEmpty (ms'[j]'hj).key).data.size ∧
      BytesMatch post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j))
        ((commitTx c ms' sg post).acctOrEmpty (ms'[j]'hj).key).data := by
    intro j hj hW hPos
    have hI := serializeTx_slot_info c ms' sg ix pid S.bounds hj (nonDup_of_local S hj)
    have h1 := hI.1
    have h2 := hI.2.1
    have hMidH := hMidMem.2 j hj
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hLamEq : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j + ABI.accLamportsOffset) =
        (serializeTx c ms' sg ix pid).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j + ABI.accLamportsOffset) := by
      have hP := MathAuto.toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j)
        (b := ABI.accLamportsOffset) (by omega)
      refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans hMidH.1
      unfold inSpan at hx
      exact hPostEqMid hj x (by omega) (Or.inr (by omega))
    have hDlEq : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j + ABI.accDataLenOffset) =
        (serializeTx c ms' sg ix pid).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j + ABI.accDataLenOffset) := by
      have hP := MathAuto.toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j)
        (b := ABI.accDataLenOffset) (by omega)
      refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans hMidH.2
      unfold inSpan at hx
      exact hPostEqMid hj x (by omega) (Or.inr (by omega))
    have hBM := bytesMatch_post_of_hdr_kept S hLive hj hW hPos hLamEq hDlEq
    have hSome : ∃ a0, c.accts (ms'[j]'hj).key = some a0 := by
      cases hc : c.accts (ms'[j]'hj).key with
      | none => simp [Chain.acctOrEmpty, hc] at hPos
      | some a0 => exact ⟨a0, rfl⟩
    obtain ⟨a0, ha0⟩ := hSome
    have hLamNe : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j + ABI.accLamportsOffset) ≠ 0 := by
      rw [hLamEq, hI.2.2.2.2.2.1, Chain.acctOrEmpty, ha0]
      exact hLive (ms'[j]'hj).key hW a0 ha0
    have hPost := commitTx_slot_live c ms' sg post hW hj rfl (nonDup_of_local S hj) hLamNe
    have hOP : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j).toNat + 40 := by
      unfold AccountView.ownerPtr
      rw [u64_add_toNat_noWrap (by omega), h40]
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hOwnPost : readPubkey post (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) j)) =
        (c.acctOrEmpty (ms'[j]'hj).key).owner := by
      refine (readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_).trans hI.2.2.2.2.1
      unfold inSpan at hx
      refine (hPostEqMid hj x (by omega) (Or.inr (by omega))).trans ?_
      exact hMidWrites x (by omega) fun w hw hInW => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have hDP := dataPtr_toNat_eq pid S.bounds (j := 2) (by simp [ms'])
            (nonDup_of_local S (j := 2) (by simp [ms']))
          have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
          change inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2))
            ReceiptCheckpoint.size x at hInW
          unfold inSpan at hInW
          by_cases hj2 : j = 2
          · subst hj2
            omega
          · rcases slot_disjoint_ne S hj (by simp [ms']) hj2 with hlt | hgt
            · omega
            · omega
        · have hDP := dataPtr_toNat_eq pid S.bounds (j := 1) (by simp [ms'])
            (nonDup_of_local S (j := 1) (by simp [ms']))
          have h104 : EpochPool.size.toNat = 104 := rfl
          change inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 1))
            EpochPool.size x at hInW
          unfold inSpan at hInW
          by_cases hj1 : j = 1
          · subst hj1
            omega
          · rcases slot_disjoint_ne S hj (by simp [ms']) hj1 with hlt | hgt
            · omega
            · omega
    refine ⟨?_, ?_, hBM.1, hBM.2⟩
    · rw [hPost]
      rfl
    · unfold Chain.acctOrEmpty
      rw [hPost]
      exact hOwnPost
  have hHdr1 := hSlotHdr 1 (by simp [ms']) hPoolWr (by simp [ms', hPoolSz])
  have hHdr2 := hSlotHdr 2 (by simp [ms']) hChkWr (by simp [ms', hChkSz])
  have hHdr4 := hSlotHdr 4 (by simp [ms']) hMintWrM (by simp [ms', hMintSz])
  have hHdr5 := hSlotHdr 5 (by simp [ms']) hDestWrM (by simp [ms', hDestSz])
  have hPoolPostEqMid : EpochPool.read post
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 1)) =
      EpochPool.read mid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 1)) := by
    have hDP1 := dataPtr_toNat_eq pid S.bounds (j := 1) (by simp [ms'])
      (nonDup_of_local S (j := 1) (by simp [ms']))
    have h104 : EpochPool.size.toNat = 104 := rfl
    exact EpochPool.read_eq_of_mem_agree hSpanPool fun x hx =>
      (hPostEqMid (j := 1) (by simp [ms']) x (by
        unfold inSpan at hx
        omega) (Or.inl ⟨by decide, by decide, by
        unfold inSpan at hx
        omega⟩)).symm
  have hRunEq : runInc c pid ms' sg ix = commitTx c ms' sg post := runInc_of_ok hDisp
  have hPoolPost : poolOf (commitTx c ms' sg post) pool.key =
      EpochPool.read mid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 1)) :=
    (hHdr1.2.2.2.pool (hHdr1.2.2.1.trans hPoolSz)).trans hPoolPostEqMid
  have hOp3 := op3_claimEpoch_proved.1 c pid cfg pool chk owner mint destTok incAuth tokProg rest
    sg ix S hLive hLen hTag hOk
  have hPoolOwn : (c.acctOrEmpty pool.key).owner = pid := hOp3.2.2.1
  have hMintedLe : (poolOf (runInc c pid ms' sg ix) pool.key).totalMinted.toNat ≤
      (poolOf (runInc c pid ms' sg ix) pool.key).epochMintCap.toNat := by
    have hCapEq : (poolOf (runInc c pid ms' sg ix) pool.key).epochMintCap =
        (poolOf c pool.key).epochMintCap := by
      rw [hRunEq, hPoolPost, hPoolPre]
      exact hMCap
    rw [hCapEq, hOp3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hOp3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨cfg, pool, chk, owner, mint, destTok, incAuth, tokProg, rest, rfl,
    hPoolOwn, hPoolSz, hPoolMag, hChkSz, hMintSz, hDestSz,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hMintedLe, ?_, ?_, ?_,
    hOp3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · rw [hRunEq]
    exact hHdr1.1
  · rw [hRunEq]
    exact hHdr1.2.1.trans hPoolOwn
  · rw [hRunEq]
    exact hHdr1.2.2.1.trans hPoolSz
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hMMag
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hMCfg
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hMEp
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hMTgt
  · rw [hRunEq, hPoolPost, hPoolPre]
    exact hMCap
  · rw [hRunEq]
    exact hHdr2.2.2.1.trans hChkSz
  · rw [hRunEq]
    exact hHdr4.2.2.1.trans hMintSz
  · rw [hRunEq]
    exact hHdr5.2.2.1.trans hDestSz

end Percolator.Incentives.Proofs
