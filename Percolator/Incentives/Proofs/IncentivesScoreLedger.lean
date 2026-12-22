import Percolator.Incentives.Proofs.IncentivesEpochInv
import Percolator.Incentives.Proofs.IncentivesClaimFwd

/-!
# Percolator.Incentives.Proofs.IncentivesScoreLedger

Inductive proof of `PoolScoreLedger` and its zero-capacity-premise corollary
`Op3ClaimEpochForwardFromLedger` over real `Percolator.IncentivesModule.dispatch`:
1. Op 1 (`InitEpochPool`) initializes `PoolScoreState` with `chks = []` (`totalScore = 0`, `totalMinted = 0`).
2. Monotonic slot advance preserves `PoolScoreState`.
3. Every `Percolator.IncentivesModule.dispatch` tx (ALL opcodes `0..8` and unknown/empty) preserves `PoolScoreState`.
4. Any live unclaimed checkpoint of the pool satisfies `totalMinted + payout ≤ epochMintCap`, discharging the
   remaining-capacity (and `payout < 2^64`) premises of `Op3ClaimEpochForward`.
-/

namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

/-! ### Minimal Per-Op Score/Checkpoint Bridges (Ops 1, 2, 3) -/

private theorem op1_totalScore_meta {input : Ptr} {s s' : SvmState}
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitEpochPool input s = .ok () s') :
    ∃ n cfg ix progId target pool, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧ AccountView.nextCursor target s = .ok pool s ∧
      3 ≤ n.toNat ∧ s.readU64 (pool + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧
      (SpanValid (AccountView.dataPtr pool) EpochPool.size →
        WritesOnly s s' [(AccountView.dataPtr pool, EpochPool.size)] ∧
        (EpochPool.read s' (AccountView.dataPtr pool)).totalScore = 0) := by
  unfold handleInitEpochPool checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  have h3 : (3 : UInt64).toNat = 3 := rfl
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, hparse, hcursor, hcursor_1, ?_,
    by assumption, by assumption, fun validPool => ⟨by close_writes_only hframe, by svm_struct_update⟩⟩
  rw [← h3]
  exact UInt64.le_iff_toNat_le.mp hreq.1

private theorem op1_totalScore_zero {c : Chain} {pid : Pubkey} {cfg target pool : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c (cfg :: target :: pool :: rest) sg ix pid)
    (hLive : IncLive c (cfg :: target :: pool :: rest))
    (hLen : 9 ≤ ix.size) (hTag : byteArrayRead ix 0 = 1)
    (hOk : incOk c pid (cfg :: target :: pool :: rest) sg ix = true) :
    (poolOf (runInc c pid (cfg :: target :: pool :: rest) sg ix) pool.key).totalScore = 0 := by
  let ms := cfg :: target :: pool :: rest
  change LocalTxSetup c ms sg ix pid at S
  change IncLive c ms at hLive
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleInitEpochPool ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 1) (opcodeInput_of_bounds S.bounds 1 (by omega) hTag)).symm.trans hDisp
  obtain ⟨_, _, _, _, _, _, hp, hc1, hc2, _, hPoolLenS, hPoolWrS, hPost⟩ :=
    op1_totalScore_meta (sp_ge 161 (by decide)) sp_le hRun
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hT := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
  have hP := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hT ▸ hc2)
  subst hT
  subst hP
  have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
    have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
    rw [hPoolLenS] at h
    exact h.symm
  have hSpan := slot_spanValid S (j := 2) (by simp [ms]) (sz := EpochPool.size)
    (le_size_add_pad (by decide))
  obtain ⟨hWO, hScore0⟩ := hPost hSpan
  have hPoolWr := slot_writable_meta S (j := 2) (by simp [ms]) hPoolWrS
  have hInW : ∀ w ∈ [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2), EpochPool.size)],
      ∃ (i : Nat) (hi : i < ms.length), (ms[i]'hi).key = pool.key ∧
        w.1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) ∧
        w.2.toNat ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat := by
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨2, by simp [ms], rfl, rfl, le_size_add_pad (n := EpochPool.size.toNat) (by decide)⟩
  have hHdr2 := slot_hdr_kept_of_data_writesOnly S hLive hWO (DirtyKeys := fun k => k = pool.key)
    hInW (j := 2) (by simp [ms]) hPoolWr (by simpa [ms] using hPoolSz ▸ (by decide : 0 < 104))
  have hPoolPost : poolOf (commitTx c ms sg post) pool.key =
      EpochPool.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) :=
    hHdr2.2.2.2.pool (hHdr2.2.2.1.trans hPoolSz)
  rw [runInc_of_ok hDisp, hPoolPost]
  exact hScore0

private theorem op2_chk_owner_meta {input : Ptr} {s s' : SvmState}
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧ AccountView.nextCursor target s = .ok pool s ∧
      AccountView.nextCursor pool s = .ok chk s ∧
      s.readU64 (pool + ABI.accDataLenOffset) = EpochPool.size ∧
      accOwner s chk = readPubkey s progId ∧ s.readU64 (chk + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      s.readU8 (chk + ABI.accIsWritableOffset) ≠ 0 ∧
      (SpanValid (AccountView.dataPtr pool) EpochPool.size →
        SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        WritesOnly s s' [(AccountView.dataPtr pool, EpochPool.size),
          (AccountView.dataPtr chk, ReceiptCheckpoint.size)]) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, hparse, hcursor, hcursor_1, hcursor_2,
    by assumption, by assumption, by assumption, by assumption, fun _ _ => by close_writes_only hframe⟩

private theorem op2_chk_ledger_facts {c : Chain} {pid : Pubkey}
    {cfg target pool chk receipt owner : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c (cfg :: target :: pool :: chk :: receipt :: owner :: rest) sg ix pid)
    (hLive : IncLive c (cfg :: target :: pool :: chk :: receipt :: owner :: rest))
    (hLen : 2 ≤ ix.size) (hTag : byteArrayRead ix 0 = 2)
    (hOk : incOk c pid (cfg :: target :: pool :: chk :: receipt :: owner :: rest) sg ix = true) :
    let c' := runInc c pid (cfg :: target :: pool :: chk :: receipt :: owner :: rest) sg ix
    let k0 := chkOf c chk.key
    let p0 := poolOf c pool.key
    (c.acctOrEmpty chk.key).owner = pid ∧ (c'.accts chk.key).isSome ∧
    (c'.acctOrEmpty chk.key).owner = pid ∧
    (k0.magic ≠ 0 → k0.magic = INC_CHK_MAGIC ∧ k0.cfg = cfg.key ∧ k0.target = target.key ∧
      (k0.lastEpoch = p0.epoch → k0.hasClaimed = 0)) := by
  let ms := cfg :: target :: pool :: chk :: receipt :: owner :: rest
  change LocalTxSetup c ms sg ix pid at S
  change IncLive c ms at hLive
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleSubmitReceipt ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 2) (opcodeInput_of_bounds S.bounds 2 (by omega) hTag)).symm.trans hDisp
  obtain ⟨_, _, _, _, _, _, _, hpO, hc1O, hc2O, hc3O, hPoolLenS, hChkOwnS, hChkLenS, hChkWrS, hWOFn⟩ :=
    op2_chk_owner_meta (sp_ge 265 (by decide)) sp_le hRun
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hpO
  have hT := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1O
  have hP := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hT ▸ hc2O)
  have hK := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hP ▸ hc3O)
  subst hT
  subst hP
  subst hK
  have hPid := serializeTx_progId_eq c ms sg ix pid S.bounds
  have hI0 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
    (nonDup_of_local S (j := 0) (by simp [ms]))
  have hI1 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
    (nonDup_of_local S (j := 1) (by simp [ms]))
  have hI3 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 3) (by simp [ms])
    (nonDup_of_local S (j := 3) (by simp [ms]))
  have hChkOwn : (c.acctOrEmpty chk.key).owner = pid := by
    unfold accOwner at hChkOwnS
    rw [hI3.2.2.2.2.1, hPid] at hChkOwnS
    exact hChkOwnS
  have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
    have h := slot_dataLen_toNat S (j := 3) (by simp [ms])
    rw [hChkLenS] at h
    exact h.symm
  have hChkWr := slot_writable_meta S (j := 3) (by simp [ms]) hChkWrS
  have hSpanPool := slot_spanValid S (j := 2) (by simp [ms]) (sz := EpochPool.size)
    (le_size_add_pad (by decide))
  have hSpanChk := slot_spanValid S (j := 3) (by simp [ms]) (sz := ReceiptCheckpoint.size)
    (le_size_add_pad (by decide))
  have hWO := hWOFn hSpanPool hSpanChk
  have hInW : ∀ w ∈ [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2), EpochPool.size),
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3), ReceiptCheckpoint.size)],
      ∃ (i : Nat) (hi : i < ms.length), ((ms[i]'hi).key = pool.key ∨ (ms[i]'hi).key = chk.key) ∧
        w.1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) ∧
        w.2.toNat ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨2, by simp [ms], Or.inl rfl, rfl, le_size_add_pad (n := EpochPool.size.toNat) (by decide)⟩
    · exact ⟨3, by simp [ms], Or.inr rfl, rfl,
        le_size_add_pad (n := ReceiptCheckpoint.size.toNat) (by decide)⟩
  have hHdr3 := slot_hdr_kept_of_data_writesOnly S hLive hWO
    (DirtyKeys := fun k => k = pool.key ∨ k = chk.key) hInW (j := 3) (by simp [ms])
    hChkWr (by simpa [ms] using hChkSz ▸ (by decide : 0 < 160))
  obtain ⟨_, _, _, _, _, _, _, _, hpB, hc1B, hc2B, hc3B, hc4B, _, _, _, _, _, _, hBound, _⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count ACC_MEM_LO _ _
      (sp_ge 265 (by decide)) sp_le hRun
  obtain ⟨_, hCfgB, _, _⟩ := parse_eq_of_bounds S.bounds hpB
  subst hCfgB
  have hTB := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1B
  have hPB := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hTB ▸ hc2B)
  have hKB := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hPB ▸ hc3B)
  have hRB := nextCursor_eq_of_bounds S.bounds (j := 3) (by simp [ms]) (hKB ▸ hc4B)
  subst hTB
  subst hPB
  subst hKB
  subst hRB
  have hPoolSz' : (c.acctOrEmpty pool.key).data.size = 104 := by
    have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
    rw [hPoolLenS] at h
    exact h.symm
  have hPoolPre : poolOf c pool.key = EpochPool.read (serializeTx c ms sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) :=
    (bytesMatch_pre S (j := 2) (by simp [ms])).pool hPoolSz'
  have hChkPre : chkOf c chk.key = ReceiptCheckpoint.read (serializeTx c ms sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)) :=
    (bytesMatch_pre S (j := 3) (by simp [ms])).chk hChkSz
  have hKey0 : readPubkey (serializeTx c ms sg ix pid)
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfg.key := hI0.2.2.2.1
  have hKey1 : readPubkey (serializeTx c ms sg ix pid)
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = target.key := hI1.2.2.2.1
  refine ⟨hChkOwn, ?_, ?_, ?_⟩
  · rw [runInc_of_ok hDisp]
    exact hHdr3.1
  · rw [runInc_of_ok hDisp]
    exact hHdr3.2.1.trans hChkOwn
  · intro hNz
    rw [hChkPre] at hNz
    obtain ⟨hMag, hCfg, _, hTgt, _, hSameEp, _⟩ := hBound hNz
    rw [hChkPre, hPoolPre]
    exact ⟨hMag, hCfg.trans hKey0, hTgt.trans hKey1, hSameEp⟩

private theorem op3_score_mid {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView × UInt64 × Ptr × UInt8}
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : claimPrefix input s = .ok args mid) :
    ∃ n cfg ix progId pool chk, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok pool s ∧ AccountView.nextCursor pool s = .ok chk s ∧
      s.readU32 (AccountView.dataPtr chk + 0) = INC_CHK_MAGIC ∧
      (SpanValid (AccountView.dataPtr pool) EpochPool.size →
        SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        spansDisjoint (AccountView.dataPtr pool) EpochPool.size
          (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        (EpochPool.read mid (AccountView.dataPtr pool)).totalScore =
          (EpochPool.read s (AccountView.dataPtr pool)).totalScore) := by
  unfold claimPrefix claimOpenSlot checkRec checkTokenProg at h
  simp only [bind_assoc] at h
  svm_symexec h
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, pool, chk, hparse, hcursor, hcursor_1, by assumption,
    fun validPool validChk hDisj => by svm_struct_update⟩

private theorem op3_totalScore_and_chk_magic {c : Chain} {pid : Pubkey}
    {cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix pid)
    (hLive : IncLive c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest))
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 3)
    (hOk : incOk c pid (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix = true) :
    (chkOf c chk.key).magic = INC_CHK_MAGIC ∧
    (poolOf (runInc c pid (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix)
      pool.key).totalScore = (poolOf c pool.key).totalScore := by
  let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
  change LocalTxSetup c ms sg ix pid at S
  change IncLive c ms at hLive
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleClaimEpoch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 3) (opcodeInput_of_bounds S.bounds 3 (by omega) hTag)).symm.trans hDisp
  obtain ⟨args, mid, hPre, hMint⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, _, _, _, _, hpS, hc1S, hc2S, hChkMagS, hMidScore⟩ :=
    op3_score_mid (sp_ge 49 (by decide)) sp_le hPre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, payout, hpEx, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
    hArgsEq, _, hPoolLen, hChkLen, hPoolWrS, hChkWrS, hTokKey, _, _, _,
    hMidCpi, hMidPriv, hMidSpHi, hMidSpLo, hMidWO⟩ :=
    claimPrefix_extra (sp_ge 49 (by decide)) sp_le hPre
  obtain ⟨_, hMidProgId0, _, _, _, _⟩ := claimPrefix_cfg (sp_ge 49 (by decide)) sp_le hPre
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hpEx
  have hP := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
  have hK := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hP ▸ hc2)
  have hO := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hK ▸ hc3)
  have hM := nextCursor_eq_of_bounds S.bounds (j := 3) (by simp [ms]) (hO ▸ hc4)
  have hD := nextCursor_eq_of_bounds S.bounds (j := 4) (by simp [ms]) (hM ▸ hc5)
  have hA := nextCursor_eq_of_bounds S.bounds (j := 5) (by simp [ms]) (hD ▸ hc6)
  have hT := nextCursor_eq_of_bounds S.bounds (j := 6) (by simp [ms]) (hA ▸ hc7)
  subst hP
  subst hK
  subst hO
  subst hM
  subst hD
  subst hA
  subst hT
  obtain ⟨_, hCfgS, _, _⟩ := parse_eq_of_bounds S.bounds hpS
  subst hCfgS
  have hPS := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1S
  have hKS := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hPS ▸ hc2S)
  subst hPS
  subst hKS
  rw [hArgsEq] at hMint
  have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
    have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
    rw [hPoolLen] at h
    exact h.symm
  have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
    have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
    rw [hChkLen] at h
    exact h.symm
  have hPoolPre : poolOf c pool.key = EpochPool.read (serializeTx c ms sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) :=
    (bytesMatch_pre S (j := 1) (by simp [ms])).pool hPoolSz
  have hChkPre : chkOf c chk.key = ReceiptCheckpoint.read (serializeTx c ms sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) :=
    (bytesMatch_pre S (j := 2) (by simp [ms])).chk hChkSz
  have hSpanPool := slot_spanValid S (j := 1) (by simp [ms]) (sz := EpochPool.size)
    (le_size_add_pad (by decide))
  have hSpanChk := slot_spanValid S (j := 2) (by simp [ms]) (sz := ReceiptCheckpoint.size)
    (le_size_add_pad (by decide))
  have hDisjPK := slot_data_disjoint S (i := 1) (j := 2) (by simp [ms]) (by simp [ms])
    (by decide) (sz1 := EpochPool.size) (sz2 := ReceiptCheckpoint.size)
    (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
  have hScoreMid := hMidScore hSpanPool hSpanChk hDisjPK
  have hPoolWr := slot_writable_meta S (j := 1) (by simp [ms]) hPoolWrS
  have hSpPre : 500 ≤ (serializeTx c ms sg ix pid).stackSp.toNat := sp_ge 500 (by decide)
  have hMidRoom : StackRoom mid 369 := ⟨by omega, hMidSpHi⟩
  have hMidWrites := hMidWO hSpanChk hSpanPool
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hCpiFr⟩ :=
    op3_mint_cpi_effect S hMidRoom hMidCpi hMidPriv hMidProgId0 hTokKey hMidWrites hMint
  have hMidMem := mem_eq_of_data_writesOnly S hMidWrites
    (DirtyKeys := fun k => k = pool.key ∨ k = chk.key)
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨2, by simp [ms], Or.inr rfl, rfl,
          le_size_add_pad (n := ReceiptCheckpoint.size.toNat) (by decide)⟩
      · exact ⟨1, by simp [ms], Or.inl rfl, rfl,
          le_size_add_pad (n := EpochPool.size.toNat) (by decide)⟩)
  have hI1 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
    (nonDup_of_local S (j := 1) (by simp [ms]))
  have hIMint := serializeTx_slot_info c ms sg ix pid S.bounds (j := 4) (by simp [ms])
    (nonDup_of_local S (j := 4) (by simp [ms]))
  have hIDest := serializeTx_slot_info c ms sg ix pid S.bounds (j := 5) (by simp [ms])
    (nonDup_of_local S (j := 5) (by simp [ms]))
  have hdp1 := dataPtr_toNat_eq pid S.bounds (j := 1) (by simp [ms])
    (nonDup_of_local S (j := 1) (by simp [ms]))
  have hdpMint := dataPtr_toNat_eq pid S.bounds (j := 4) (by simp [ms])
    (nonDup_of_local S (j := 4) (by simp [ms]))
  have hdpDest := dataPtr_toNat_eq pid S.bounds (j := 5) (by simp [ms])
    (nonDup_of_local S (j := 5) (by simp [ms]))
  have h2M := hIMint.2.1
  have h2D := hIDest.2.1
  have hPadN : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h36N : (36 : UInt64).toNat = 36 := rfl
  have h64N : (64 : UInt64).toNat = 64 := rfl
  have h36 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 36).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)).toNat + 36 :=
    MathAuto.toNat_add_eq (by omega)
  have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) + 64).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5)).toNat + 64 :=
    MathAuto.toNat_add_eq (by omega)
  have hPostEqMid1 : ∀ x : Ptr,
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat + 88 +
        (c.acctOrEmpty pool.key).data.size + ABI.maxPermittedDataIncrease.toNat →
      post.mem x = mid.mem x := by
    intro x hx1 hx2
    have h1 := hI1.1
    have h2 := hI1.2.1
    have h1M := hIMint.1
    have h1D := hIDest.1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    refine hCpiFr x (by omega) ?_ ?_
    · intro hIn
      unfold inSpan at hIn
      rw [h36] at hIn
      rcases slot_disjoint_ne S (i := 1) (j := 4) (by simp [ms]) (by simp [ms]) (by decide) with hlt | hgt
      · omega
      · omega
    · intro hIn
      unfold inSpan at hIn
      rw [h64] at hIn
      rcases slot_disjoint_ne S (i := 1) (j := 5) (by simp [ms]) (by simp [ms]) (by decide) with hlt | hgt
      · omega
      · omega
  have hPoolPostEq : EpochPool.read post
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) =
      EpochPool.read mid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) :=
    EpochPool.read_congr hSpanPool fun x hx => by
      have h104 : EpochPool.size.toNat = 104 := rfl
      unfold inSpan at hx
      exact hPostEqMid1 x (by omega) (by omega)
  have hMidH1 := hMidMem.2 1 (by simp [ms])
  have h1 := hI1.1
  have h2 := hI1.2.1
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hLamEq : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accLamportsOffset) =
      (serializeTx c ms sg ix pid).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accLamportsOffset) := by
    have hP := MathAuto.toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)
      (b := ABI.accLamportsOffset) (by omega)
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans hMidH1.1
    unfold inSpan at hx
    exact hPostEqMid1 x (by omega) (by omega)
  have hDlEq : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accDataLenOffset) =
      (serializeTx c ms sg ix pid).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accDataLenOffset) := by
    have hP := MathAuto.toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)
      (b := ABI.accDataLenOffset) (by omega)
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans hMidH1.2
    unfold inSpan at hx
    exact hPostEqMid1 x (by omega) (by omega)
  have hPoolPos : 0 < (c.acctOrEmpty pool.key).data.size := by omega
  have hBM1 := bytesMatch_post_of_hdr_kept S hLive (j := 1) (by simp [ms]) hPoolWr
    (by simpa [ms] using hPoolPos) hLamEq hDlEq
  have hPoolPost : poolOf (commitTx c ms sg post) pool.key =
      EpochPool.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) :=
    hBM1.2.pool (hBM1.1.trans hPoolSz)
  refine ⟨?_, ?_⟩
  · rw [hChkPre]
    exact hChkMagS
  · rw [runInc_of_ok hDisp, hPoolPost, hPoolPostEq, hPoolPre]
    exact hScoreMid

/-! ### Reusable Preservation Helpers for `PoolScoreState` -/

private theorem poolScoreState_of_preserved {c c' : Chain} {pid cfgKey targetKey : Pubkey}
    {epoch : UInt64} {poolKey : Pubkey} {chks : List Pubkey}
    (hSt : PoolScoreState c pid cfgKey targetKey epoch poolKey chks)
    (hSlot : c'.slot = c.slot)
    (hCfgSome : (c'.accts cfgKey).isSome) (hCfgOwn : (c'.acctOrEmpty cfgKey).owner = pid)
    (hCfgSz : (c'.acctOrEmpty cfgKey).data.size = IncentiveConfig.size.toNat)
    (hCfgMag : (cfgOf c' cfgKey).magic = INC_CFG_MAGIC)
    (hCfgGen : (cfgOf c' cfgKey).genesisSlot = (cfgOf c cfgKey).genesisSlot)
    (hCfgEpLen : (cfgOf c' cfgKey).epochLenSlots = (cfgOf c cfgKey).epochLenSlots)
    (hPoolSome : (c'.accts poolKey).isSome)
    (hPoolOwn : (c'.acctOrEmpty poolKey).owner = (c.acctOrEmpty poolKey).owner)
    (hPoolData : (c'.acctOrEmpty poolKey).data = (c.acctOrEmpty poolKey).data)
    (hPoolUniq : ∀ pk, (c'.acctOrEmpty pk).owner = pid →
      (c'.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c' pk).magic = INC_POOL_MAGIC → (poolOf c' pk).cfg = cfgKey →
      (poolOf c' pk).target = targetKey → (poolOf c' pk).epoch = epoch → pk = poolKey)
    (hChkKeep : ∀ k ∈ chks, (c'.accts k).isSome ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (hChkCl : ∀ k, (c'.acctOrEmpty k).owner = pid →
      (c'.acctOrEmpty k).data.size = ReceiptCheckpoint.size.toNat →
      (chkOf c' k).magic = INC_CHK_MAGIC → (chkOf c' k).cfg = cfgKey →
      (chkOf c' k).target = targetKey → (chkOf c' k).lastEpoch = epoch →
      (chkOf c' k).hasClaimed = 0 → k ∈ chks) :
    PoolScoreState c' pid cfgKey targetKey epoch poolKey chks := by
  obtain ⟨hNeSys, _, _, _, _, _, hPO, hPSz, hPM, hPC, hPT, hPE, hPPda, _,
    hCNd, hCAll, _, hPreM, hSumLe, hIneq⟩ := hSt
  have hPEq : poolOf c' poolKey = poolOf c poolKey := by
    unfold poolOf
    rw [hPoolData]
  have hPSz' : (c'.acctOrEmpty poolKey).data.size = EpochPool.size.toNat := by
    rw [hPoolData]
    exact hPSz
  have hMapEq : (chks.map fun k => (chkOf c' k).epochScore.toNat) =
      (chks.map fun k => (chkOf c k).epochScore.toNat) :=
    List.map_congr_left fun k hk => by
      unfold chkOf
      rw [(hChkKeep k hk).2.2]
  refine ⟨hNeSys, hCfgSome, hCfgOwn, hCfgSz, hCfgMag, hPoolSome, hPoolOwn.trans hPO, hPSz',
    hPEq.symm ▸ hPM, hPEq.symm ▸ hPC, hPEq.symm ▸ hPT, hPEq.symm ▸ hPE, hPPda, hPoolUniq,
    hCNd, ?_, hChkCl, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hS, hO, hD⟩ := hChkKeep k hk
    have hPre := hCAll k hk
    have hKEq : chkOf c' k = chkOf c k := by
      unfold chkOf
      rw [hD]
    exact ⟨hS, hO.trans hPre.2.1, hD.symm ▸ hPre.2.2.1, hKEq.symm ▸ hPre.2.2.2.1,
      hKEq.symm ▸ hPre.2.2.2.2.1, hKEq.symm ▸ hPre.2.2.2.2.2.1,
      hKEq.symm ▸ hPre.2.2.2.2.2.2.1, hKEq.symm ▸ hPre.2.2.2.2.2.2.2⟩
  · intro hLt
    rw [hSlot, hCfgGen, hCfgEpLen] at hLt
    rw [hPEq]
    exact hPreM hLt
  · rw [hMapEq, hPEq]
    exact hSumLe
  · rw [hMapEq, hPEq]
    exact hIneq

private theorem poolScoreState_of_erase_chk {c c' : Chain} {pid cfgKey targetKey : Pubkey}
    {epoch : UInt64} {poolKey chkKey : Pubkey} {chks : List Pubkey}
    (hSt : PoolScoreState c pid cfgKey targetKey epoch poolKey chks)
    (hSlot : c'.slot = c.slot)
    (hCfgSome : (c'.accts cfgKey).isSome) (hCfgOwn : (c'.acctOrEmpty cfgKey).owner = pid)
    (hCfgSz : (c'.acctOrEmpty cfgKey).data.size = IncentiveConfig.size.toNat)
    (hCfgMag : (cfgOf c' cfgKey).magic = INC_CFG_MAGIC)
    (hCfgGen : (cfgOf c' cfgKey).genesisSlot = (cfgOf c cfgKey).genesisSlot)
    (hCfgEpLen : (cfgOf c' cfgKey).epochLenSlots = (cfgOf c cfgKey).epochLenSlots)
    (hPoolSome : (c'.accts poolKey).isSome)
    (hPoolOwn : (c'.acctOrEmpty poolKey).owner = (c.acctOrEmpty poolKey).owner)
    (hPoolData : (c'.acctOrEmpty poolKey).data = (c.acctOrEmpty poolKey).data)
    (hPoolUniq : ∀ pk, (c'.acctOrEmpty pk).owner = pid →
      (c'.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c' pk).magic = INC_POOL_MAGIC → (poolOf c' pk).cfg = cfgKey →
      (poolOf c' pk).target = targetKey → (poolOf c' pk).epoch = epoch → pk = poolKey)
    (hChkDead : ¬ ((c'.acctOrEmpty chkKey).owner = pid ∧
      (c'.acctOrEmpty chkKey).data.size = ReceiptCheckpoint.size.toNat ∧
      (chkOf c' chkKey).magic = INC_CHK_MAGIC ∧ (chkOf c' chkKey).cfg = cfgKey ∧
      (chkOf c' chkKey).target = targetKey ∧ (chkOf c' chkKey).lastEpoch = epoch ∧
      (chkOf c' chkKey).hasClaimed = 0))
    (hOtherKeep : ∀ k, k ≠ chkKey → k ∈ chks → (c'.accts k).isSome ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (hOtherCl : ∀ k, k ≠ chkKey → (c'.acctOrEmpty k).owner = pid →
      (c'.acctOrEmpty k).data.size = ReceiptCheckpoint.size.toNat →
      (chkOf c' k).magic = INC_CHK_MAGIC → (chkOf c' k).cfg = cfgKey →
      (chkOf c' k).target = targetKey → (chkOf c' k).lastEpoch = epoch →
      (chkOf c' k).hasClaimed = 0 → k ∈ chks) :
    PoolScoreState c' pid cfgKey targetKey epoch poolKey (chks.erase chkKey) := by
  obtain ⟨hNeSys, _, _, _, _, _, hPO, hPSz, hPM, hPC, hPT, hPE, hPPda, _,
    hCNd, hCAll, _, hPreM, hSumLe, hIneq⟩ := hSt
  have hPEq : poolOf c' poolKey = poolOf c poolKey := by
    unfold poolOf
    rw [hPoolData]
  have hPSz' : (c'.acctOrEmpty poolKey).data.size = EpochPool.size.toNat := by
    rw [hPoolData]
    exact hPSz
  have hMapEq : ((chks.erase chkKey).map fun k => (chkOf c' k).epochScore.toNat) =
      ((chks.erase chkKey).map fun k => (chkOf c k).epochScore.toNat) :=
    List.map_congr_left fun k hk => by
      have hNe : k ≠ chkKey := fun hE => by
        subst hE
        exact (List.Nodup.not_mem_erase hCNd) hk
      unfold chkOf
      rw [(hOtherKeep k hNe (List.mem_of_mem_erase hk)).2.2]
  have hErLe : ((chks.erase chkKey).map fun k => (chkOf c k).epochScore.toNat).sum ≤
      (chks.map fun k => (chkOf c k).epochScore.toNat).sum := by
    by_cases hMem : chkKey ∈ chks
    · have hAdd := sum_map_erase_add (fun k => (chkOf c k).epochScore.toNat) chks chkKey hCNd hMem
      omega
    · rw [List.erase_of_not_mem hMem]
      exact Nat.le_refl _
  refine ⟨hNeSys, hCfgSome, hCfgOwn, hCfgSz, hCfgMag, hPoolSome, hPoolOwn.trans hPO, hPSz',
    hPEq.symm ▸ hPM, hPEq.symm ▸ hPC, hPEq.symm ▸ hPT, hPEq.symm ▸ hPE, hPPda, hPoolUniq,
    List.Nodup.erase chkKey hCNd, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hNe : k ≠ chkKey := fun hE => by
      subst hE
      exact (List.Nodup.not_mem_erase hCNd) hk
    have hIn := List.mem_of_mem_erase hk
    obtain ⟨hS, hO, hD⟩ := hOtherKeep k hNe hIn
    have hPre := hCAll k hIn
    have hKEq : chkOf c' k = chkOf c k := by
      unfold chkOf
      rw [hD]
    exact ⟨hS, hO.trans hPre.2.1, hD.symm ▸ hPre.2.2.1, hKEq.symm ▸ hPre.2.2.2.1,
      hKEq.symm ▸ hPre.2.2.2.2.1, hKEq.symm ▸ hPre.2.2.2.2.2.1,
      hKEq.symm ▸ hPre.2.2.2.2.2.2.1, hKEq.symm ▸ hPre.2.2.2.2.2.2.2⟩
  · intro k hO hSz hM hC hT hE hCl
    have hNe : k ≠ chkKey := fun hEq => by
      subst hEq
      exact hChkDead ⟨hO, hSz, hM, hC, hT, hE, hCl⟩
    exact (List.mem_erase_of_ne hNe).mpr (hOtherCl k hNe hO hSz hM hC hT hE hCl)
  · intro hLt
    rw [hSlot, hCfgGen, hCfgEpLen] at hLt
    rw [hPEq]
    exact hPreM hLt
  · rw [hMapEq, hPEq]
    exact Nat.le_trans hErLe hSumLe
  · rw [hMapEq, hPEq]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hErLe) _) hIneq

/-! ### Part 1: Op 1 Initialization, Part 2: Monotonic Slot Advance, Part 4: Soundness Discharge -/

private theorem poolScoreLedger_init {c : Chain} {pid : Pubkey} {cfg target pool : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hNeSys : pid ≠ systemProgId)
    (S : LocalTxSetup c (cfg :: target :: pool :: rest) sg ix pid)
    (hLive : IncLive c (cfg :: target :: pool :: rest))
    (hLen : 9 ≤ ix.size) (hTag : byteArrayRead ix 0 = 1)
    (hOk : incOk c pid (cfg :: target :: pool :: rest) sg ix = true)
    (hNoPool : ∀ pk, (c.acctOrEmpty pk).owner = pid → (c.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c pk).magic = INC_POOL_MAGIC → (poolOf c pk).cfg = cfg.key →
      (poolOf c pk).target = target.key → (poolOf c pk).epoch ≠ byteArrayReadU64 ix 1)
    (hNoChk : ∀ k, (c.acctOrEmpty k).owner = pid → (c.acctOrEmpty k).data.size = ReceiptCheckpoint.size.toNat →
      (chkOf c k).magic = INC_CHK_MAGIC → (chkOf c k).cfg = cfg.key →
      (chkOf c k).target = target.key → (chkOf c k).lastEpoch = byteArrayReadU64 ix 1 →
      (chkOf c k).hasClaimed ≠ 0) :
    PoolScoreState (runInc c pid (cfg :: target :: pool :: rest) sg ix) pid cfg.key target.key
      (byteArrayReadU64 ix 1) pool.key [] := by
  let ms := cfg :: target :: pool :: rest
  let c' := runInc c pid ms sg ix
  obtain ⟨cfg1, tgt1, pool1, rest1, hEqMs, _, hCfgOwn, hCfgSz, hCfgMag, _, _, _, _,
    _, hPoolSz0, _, hPoolSome', hPoolOwn', hPoolSz', hPoolMag', hPoolCfg', hPoolTgt',
    hPoolMint0', _, _, _, hPoolPda', _, hFr⟩ :=
    op1_epoch_inv_spec S hLive (by omega) hTag hOk
  injection hEqMs with h1 htl1
  injection htl1 with h2 htl2
  injection htl2 with h3 h4
  subst h1
  subst h2
  subst h3
  subst h4
  have hOp1 := op1_initEpochPool_proved.1 c pid cfg target pool rest sg ix S hLive hLen hTag hOk
  have hPoolEp' : (poolOf c' pool.key).epoch = byteArrayReadU64 ix 1 := hOp1.2.2.2.2.2.2.2.2.2.2.1
  have hScore0 := op1_totalScore_zero S hLive hLen hTag hOk
  have hPoolNeCfg : pool.key ≠ cfg.key := fun hE => by
    rw [hE, hCfgSz] at hPoolSz0
    exact absurd hPoolSz0 (by decide)
  have hCfgEq : c'.accts cfg.key = c.accts cfg.key := hFr cfg.key hPoolNeCfg.symm
  have hCfgA : c'.acctOrEmpty cfg.key = c.acctOrEmpty cfg.key := by
    unfold Chain.acctOrEmpty
    rw [hCfgEq]
  have hCfgSome : (c.accts cfg.key).isSome := by
    cases h : c.accts cfg.key with
    | none =>
      unfold Chain.acctOrEmpty at hCfgSz
      rw [h] at hCfgSz
      change ByteArray.empty.size = 208 at hCfgSz
      exact absurd hCfgSz (by decide)
    | some _ => rfl
  refine ⟨hNeSys, hCfgEq ▸ hCfgSome, hCfgA ▸ hCfgOwn, hCfgA ▸ hCfgSz, ?_,
    hPoolSome', hPoolOwn', hPoolSz', hPoolMag', hPoolCfg', hPoolTgt', hPoolEp',
    hPoolEp' ▸ hPoolPda', ?_, List.nodup_nil, fun _ h => absurd h (List.not_mem_nil), ?_,
    fun _ => hPoolMint0', by simp [hScore0], by simp [hPoolMint0', hScore0]⟩
  · unfold cfgOf
    rw [hCfgA]
    exact hCfgMag
  · intro pk hO hSz hM hC hT hE
    by_cases hEq : pk = pool.key
    · exact hEq
    · have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
        unfold Chain.acctOrEmpty
        rw [hFr pk hEq]
      have hPEq : poolOf c' pk = poolOf c pk := by
        unfold poolOf
        rw [hA]
      exact absurd (hPEq ▸ hE) (hNoPool pk (hA ▸ hO) (hA ▸ hSz) (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hT))
  · intro k hO hSz hM hC hT hE hCl
    have hNe : k ≠ pool.key := fun hEq => by
      rw [hEq, hPoolSz'] at hSz
      exact absurd hSz (by decide)
    have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [hFr k hNe]
    have hKEq : chkOf c' k = chkOf c k := by
      unfold chkOf
      rw [hA]
    exact absurd (hKEq ▸ hCl)
      (hNoChk k (hA ▸ hO) (hA ▸ hSz) (hKEq ▸ hM) (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE))

private theorem poolScoreLedger_slot {c : Chain} {pid cfgKey targetKey : Pubkey} {epoch : UInt64}
    {poolKey : Pubkey} {chks : List Pubkey} {slot' : UInt64}
    (hSt : PoolScoreState c pid cfgKey targetKey epoch poolKey chks)
    (hLe : c.slot.toNat ≤ slot'.toNat) :
    PoolScoreState { c with slot := slot' } pid cfgKey targetKey epoch poolKey chks := by
  obtain ⟨hNeSys, hCS, hCO, hCSz, hCM, hPS, hPO, hPSz, hPM, hPC, hPT, hPE, hPPda, hPUniq,
    hCNd, hCAll, hCCl, hPreM, hSumLe, hIneq⟩ := hSt
  exact ⟨hNeSys, hCS, hCO, hCSz, hCM, hPS, hPO, hPSz, hPM, hPC, hPT, hPE, hPPda, hPUniq,
    hCNd, hCAll, hCCl, fun hLt => hPreM (Nat.lt_of_le_of_lt hLe hLt), hSumLe, hIneq⟩

private theorem poolScoreLedger_discharge {c : Chain} {pid cfgKey targetKey : Pubkey} {epoch : UInt64}
    {poolKey chkKey : Pubkey} {chks : List Pubkey}
    (hSt : PoolScoreState c pid cfgKey targetKey epoch poolKey chks)
    (hOwn : (c.acctOrEmpty chkKey).owner = pid)
    (hSz : (c.acctOrEmpty chkKey).data.size = ReceiptCheckpoint.size.toNat)
    (hMag : (chkOf c chkKey).magic = INC_CHK_MAGIC) (hCfg : (chkOf c chkKey).cfg = cfgKey)
    (hTgt : (chkOf c chkKey).target = targetKey) (hEp : (chkOf c chkKey).lastEpoch = epoch)
    (hCl : (chkOf c chkKey).hasClaimed = 0) (hScorePos : 0 < (poolOf c poolKey).totalScore.toNat) :
    (poolOf c poolKey).totalMinted.toNat +
      (chkOf c chkKey).epochScore.toNat * (poolOf c poolKey).epochMintCap.toNat /
        (poolOf c poolKey).totalScore.toNat ≤ (poolOf c poolKey).epochMintCap.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hCNd, _, hCCl, _, _, hIneq⟩ := hSt
  have hMem : chkKey ∈ chks := hCCl chkKey hOwn hSz hMag hCfg hTgt hEp hCl
  have hEr := sum_map_erase_add (fun k => (chkOf c k).epochScore.toNat) chks chkKey hCNd hMem
  have hScoreLe : (chkOf c chkKey).epochScore.toNat ≤
      (chks.map fun k => (chkOf c k).epochScore.toNat).sum := by omega
  let S := (poolOf c poolKey).totalScore.toNat
  let M := (poolOf c poolKey).totalMinted.toNat
  let C := (poolOf c poolKey).epochMintCap.toNat
  let s := (chkOf c chkKey).epochScore.toNat
  have hDivMul : (s * C / S) * S ≤ s * C := Nat.div_mul_le_self (s * C) S
  have hMulLe : (M + s * C / S) * S ≤ C * S := by
    calc (M + s * C / S) * S
        = M * S + (s * C / S) * S := Nat.add_mul ..
      _ ≤ M * S + s * C := Nat.add_le_add_left hDivMul _
      _ ≤ M * S + (chks.map fun k => (chkOf c k).epochScore.toNat).sum * C :=
          Nat.add_le_add_left (Nat.mul_le_mul_right C hScoreLe) _
      _ ≤ S * C := hIneq
      _ = C * S := Nat.mul_comm S C
  exact Nat.le_of_mul_le_mul_right hMulLe hScorePos

/-! ### Part 3: Full Dispatch Step Preservation Across ALL Opcodes `0..8` and Unknown/Empty -/

private theorem step_op2_score {c : Chain} {pid cfgKey targetKey : Pubkey} {epoch : UInt64}
    {poolKey : Pubkey} {chks : List Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSt : PoolScoreState c pid cfgKey targetKey epoch poolKey chks)
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 2) (hOk : incOk c pid ms sg ix = true) :
    ∃ chks', PoolScoreState (runInc c pid ms sg ix) pid cfgKey targetKey epoch poolKey chks' := by
  let c' := runInc c pid ms sg ix
  have hSlot : c'.slot = c.slot := runInc_slot c pid ms sg ix
  obtain ⟨cfg, target, pool, chk, receipt, owner, rest, rfl, hIx2, hPoolOwn, hPoolSz, hPoolMag, hChkSz,
    hPoolSome', hPoolOwn', hPoolSz', hPMag', hPCfg', hPEp', hPTgt', hPCap', hPMint', hChkSz', hFr⟩ :=
    op2_epoch_inv_spec S hLive hLen hTag hOk
  have hOp2 := op2_submitReceipt_proved.1 c pid cfg target pool chk receipt owner rest sg ix
    S hLive hIx2 hTag hOk
  obtain ⟨_, _, hPoolCfg, hPoolTgt, _, _, _, _, _, _, _, hLtOpen, _, hKMag', hKCl',
    hKCfg', _, _, hKEp', hKTgt', hKLe, hTotScore', hKScore', _, _, _, _⟩ := hOp2
  obtain ⟨hChkOwn, hChkSome', hChkOwn', hKBound⟩ := op2_chk_ledger_facts S hLive hIx2 hTag hOk
  have hCfgNePool : cfgKey ≠ pool.key := fun hE => by
    have hSz := hSt.2.2.2.1
    rw [hE, hPoolSz] at hSz
    exact absurd hSz (by decide)
  have hCfgNeChk : cfgKey ≠ chk.key := fun hE => by
    have hSz := hSt.2.2.2.1
    rw [hE, hChkSz] at hSz
    exact absurd hSz (by decide)
  have hCfgEq : c'.accts cfgKey = c.accts cfgKey := hFr cfgKey hCfgNePool hCfgNeChk
  have hCfgA : c'.acctOrEmpty cfgKey = c.acctOrEmpty cfgKey := by
    unfold Chain.acctOrEmpty
    rw [hCfgEq]
  have hCfgVal : cfgOf c' cfgKey = cfgOf c cfgKey := by
    unfold cfgOf
    rw [hCfgA]
  have hPoolUniq' : ∀ pk, (c'.acctOrEmpty pk).owner = pid →
      (c'.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c' pk).magic = INC_POOL_MAGIC → (poolOf c' pk).cfg = cfgKey →
      (poolOf c' pk).target = targetKey → (poolOf c' pk).epoch = epoch → pk = poolKey := by
    intro pk hO hSz hM hC hT hE
    by_cases hEqP : pk = pool.key
    · subst hEqP
      exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pool.key hPoolOwn hPoolSz hPoolMag
        (hPCfg'.symm.trans hC) (hPTgt'.symm.trans hT) (hPEp'.symm.trans hE)
    · have hNeK : pk ≠ chk.key := fun hE2 => by
        rw [hE2, hChkSz'] at hSz
        exact absurd hSz (by decide)
      have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
        unfold Chain.acctOrEmpty
        rw [hFr pk hEqP hNeK]
      have hPEq : poolOf c' pk = poolOf c pk := by
        unfold poolOf
        rw [hA]
      exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hA ▸ hO) (hA ▸ hSz) (hPEq ▸ hM)
        (hPEq ▸ hC) (hPEq ▸ hT) (hPEq ▸ hE)
  by_cases hSameP : pool.key = poolKey
  · subst hSameP
    obtain ⟨hNeSys, hCS, hCO, hCSz, hCM, _, _, _, _, hPC, hPT, hPE, hPPda, _,
      hCNd, hCAll, hCCl, hPreM, hSumLe, _⟩ := hSt
    have hCfgEqK : cfg.key = cfgKey := hPoolCfg.symm.trans hPC
    have hTgtEqK : target.key = targetKey := hPoolTgt.symm.trans hPT
    have hM0 : (poolOf c pool.key).totalMinted = 0 := by
      rw [hCfgEqK, hPE] at hLtOpen
      exact hPreM hLtOpen
    have hM0' : (poolOf c' pool.key).totalMinted = 0 := hPMint'.trans hM0
    have hOtherKeep : ∀ k, k ≠ chk.key → k ∈ chks → c'.accts k = c.accts k := fun k hNeK hk =>
      hFr k (fun hE => by
        have hSz := (hCAll k hk).2.2.1
        rw [hE, hPoolSz] at hSz
        exact absurd hSz (by decide)) hNeK
    by_cases hRolls : ((chkOf c chk.key).magic == 0 || (chkOf c chk.key).lastEpoch < (poolOf c pool.key).epoch) = true
    · have hNotIn : chk.key ∉ chks := fun hMem => by
        have hPre := hCAll chk.key hMem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hRolls
        rcases hRolls with hM | hLt
        · rw [hPre.2.2.2.1] at hM
          exact absurd hM (by decide)
        · rw [hPre.2.2.2.2.2.2.1, hPE] at hLt
          exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hLt)
      have hMapRest : (chks.map fun k => (chkOf c' k).epochScore.toNat) =
          (chks.map fun k => (chkOf c k).epochScore.toNat) :=
        List.map_congr_left fun k hk => by
          have hNe : k ≠ chk.key := fun hE => hNotIn (hE ▸ hk)
          unfold chkOf Chain.acctOrEmpty
          rw [hOtherKeep k hNe hk]
      have hSumNew : ((chk.key :: chks).map fun k => (chkOf c' k).epochScore.toNat).sum ≤
          (poolOf c' pool.key).totalScore.toNat := by
        simp only [List.map_cons, List.sum_cons, hMapRest]
        rw [hKScore', hTotScore']
        simp only [hRolls, ↓reduceIte]
        omega
      refine ⟨chk.key :: chks, hNeSys, hCfgEq ▸ hCS, hCfgA ▸ hCO, hCfgA ▸ hCSz, hCfgVal ▸ hCM,
        hPoolSome', hPoolOwn', hPoolSz', hPMag'.trans hPoolMag, hPCfg'.trans hPC, hPTgt'.trans hPT,
        hPEp'.trans hPE, hPPda, hPoolUniq', List.nodup_cons.mpr ⟨hNotIn, hCNd⟩, ?_, ?_,
        fun _ => hM0', hSumNew, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hIn
        · exact ⟨hChkSome', hChkOwn', hChkSz', hKMag', hKCfg'.trans hCfgEqK,
            hKTgt'.trans hTgtEqK, hKEp'.trans hPE, hKCl'⟩
        · have hNe : k ≠ chk.key := fun hE => hNotIn (hE ▸ hIn)
          have hEq := hOtherKeep k hNe hIn
          have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hKEq : chkOf c' k = chkOf c k := by
            unfold chkOf
            rw [hA]
          have hPre := hCAll k hIn
          exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1, hKEq ▸ hPre.2.2.2.1,
            hKEq ▸ hPre.2.2.2.2.1, hKEq ▸ hPre.2.2.2.2.2.1,
            hKEq ▸ hPre.2.2.2.2.2.2.1, hKEq ▸ hPre.2.2.2.2.2.2.2⟩
      · intro k hO hSz hM hC hT hE hCl
        by_cases hEqK : k = chk.key
        · subst hEqK
          exact List.mem_cons_self ..
        · have hNeP : k ≠ pool.key := fun hE2 => by
            rw [hE2, hPoolSz'] at hSz
            exact absurd hSz (by decide)
          have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
            unfold Chain.acctOrEmpty
            rw [hFr k hNeP hEqK]
          have hKEq : chkOf c' k = chkOf c k := by
            unfold chkOf
            rw [hA]
          exact List.mem_cons_of_mem _ (hCCl k (hA ▸ hO) (hA ▸ hSz) (hKEq ▸ hM)
            (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl))
      · rw [hM0']
        simpa [UInt64.toNat_zero] using Nat.mul_le_mul_right _ hSumNew
    · have hMagNz : (chkOf c chk.key).magic ≠ 0 := fun hZ => by
        simp [hZ] at hRolls
      have hNotLt : ¬ (chkOf c chk.key).lastEpoch < (poolOf c pool.key).epoch := fun hLt => by
        simp [hLt] at hRolls
      obtain ⟨hKMag0, hKCfg0, hKTgt0, hSameEpCl⟩ := hKBound hMagNz
      have hEpEq : (chkOf c chk.key).lastEpoch = (poolOf c pool.key).epoch := by
        have hGe : (poolOf c pool.key).epoch.toNat ≤ (chkOf c chk.key).lastEpoch.toNat :=
          Nat.le_of_not_lt fun hLt => hNotLt (UInt64.lt_iff_toNat_lt.mpr hLt)
        rcases hKLe with hZ | hLe
        · exact absurd hZ hMagNz
        · exact UInt64.toNat_inj.mp (by omega)
      have hKIn : chk.key ∈ chks := hCCl chk.key hChkOwn hChkSz hKMag0
        (hKCfg0.trans hCfgEqK) (hKTgt0.trans hTgtEqK) (hEpEq.trans hPE) (hSameEpCl hEpEq)
      have hErOld := sum_map_erase_add (fun k => (chkOf c k).epochScore.toNat) chks chk.key hCNd hKIn
      have hErNew := sum_map_erase_add (fun k => (chkOf c' k).epochScore.toNat) chks chk.key hCNd hKIn
      have hRestEq : ((chks.erase chk.key).map fun k => (chkOf c' k).epochScore.toNat) =
          ((chks.erase chk.key).map fun k => (chkOf c k).epochScore.toNat) :=
        List.map_congr_left fun k hk => by
          have hNe : k ≠ chk.key := fun hE => by
            subst hE
            exact (List.Nodup.not_mem_erase hCNd) hk
          unfold chkOf Chain.acctOrEmpty
          rw [hOtherKeep k hNe (List.mem_of_mem_erase hk)]
      rw [hRestEq] at hErNew
      have hSumNew : (chks.map fun k => (chkOf c' k).epochScore.toNat).sum ≤
          (poolOf c' pool.key).totalScore.toNat := by
        rw [hKScore'] at hErNew
        simp only [hRolls, Bool.false_eq_true, ↓reduceIte] at hErNew
        dsimp only [c'] at hErNew ⊢
        rw [hTotScore']
        omega
      refine ⟨chks, hNeSys, hCfgEq ▸ hCS, hCfgA ▸ hCO, hCfgA ▸ hCSz, hCfgVal ▸ hCM,
        hPoolSome', hPoolOwn', hPoolSz', hPMag'.trans hPoolMag, hPCfg'.trans hPC, hPTgt'.trans hPT,
        hPEp'.trans hPE, hPPda, hPoolUniq', hCNd, ?_, ?_, fun _ => hM0', hSumNew, ?_⟩
      · intro k hk
        by_cases hEqK : k = chk.key
        · subst hEqK
          exact ⟨hChkSome', hChkOwn', hChkSz', hKMag', hKCfg'.trans hCfgEqK,
            hKTgt'.trans hTgtEqK, hKEp'.trans hPE, hKCl'⟩
        · have hEq := hOtherKeep k hEqK hk
          have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hKEq : chkOf c' k = chkOf c k := by
            unfold chkOf
            rw [hA]
          have hPre := hCAll k hk
          exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1, hKEq ▸ hPre.2.2.2.1,
            hKEq ▸ hPre.2.2.2.2.1, hKEq ▸ hPre.2.2.2.2.2.1,
            hKEq ▸ hPre.2.2.2.2.2.2.1, hKEq ▸ hPre.2.2.2.2.2.2.2⟩
      · intro k hO hSz hM hC hT hE hCl
        by_cases hEqK : k = chk.key
        · subst hEqK
          exact hKIn
        · have hNeP : k ≠ pool.key := fun hE2 => by
            rw [hE2, hPoolSz'] at hSz
            exact absurd hSz (by decide)
          have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
            unfold Chain.acctOrEmpty
            rw [hFr k hNeP hEqK]
          have hKEq : chkOf c' k = chkOf c k := by
            unfold chkOf
            rw [hA]
          exact hCCl k (hA ▸ hO) (hA ▸ hSz) (hKEq ▸ hM) (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl)
      · rw [hM0']
        simpa [UInt64.toNat_zero] using Nat.mul_le_mul_right _ hSumNew
  · have hPoolNeChk : poolKey ≠ chk.key := fun hE => by
      have hSz := hSt.2.2.2.2.2.2.2.1
      rw [hE, hChkSz] at hSz
      exact absurd hSz (by decide)
    have hPoolEq : c'.accts poolKey = c.accts poolKey := hFr poolKey (Ne.symm hSameP) hPoolNeChk
    have hPoolA : c'.acctOrEmpty poolKey = c.acctOrEmpty poolKey := by
      unfold Chain.acctOrEmpty
      rw [hPoolEq]
    have hChkDead : ¬ ((c'.acctOrEmpty chk.key).owner = pid ∧
        (c'.acctOrEmpty chk.key).data.size = ReceiptCheckpoint.size.toNat ∧
        (chkOf c' chk.key).magic = INC_CHK_MAGIC ∧ (chkOf c' chk.key).cfg = cfgKey ∧
        (chkOf c' chk.key).target = targetKey ∧ (chkOf c' chk.key).lastEpoch = epoch ∧
        (chkOf c' chk.key).hasClaimed = 0) := by
      intro ⟨_, _, _, hKC, hKT, hKE, _⟩
      exact hSameP (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pool.key hPoolOwn hPoolSz hPoolMag
        (hPoolCfg.trans (hKCfg'.symm.trans hKC))
        (hPoolTgt.trans (hKTgt'.symm.trans hKT))
        (hKEp'.symm.trans hKE))
    refine ⟨chks.erase chk.key, poolScoreState_of_erase_chk hSt hSlot
      (hCfgEq ▸ hSt.2.1) (hCfgA ▸ hSt.2.2.1) (hCfgA ▸ hSt.2.2.2.1) (hCfgVal ▸ hSt.2.2.2.2.1)
      (by rw [hCfgVal]) (by rw [hCfgVal])
      (hPoolEq ▸ hSt.2.2.2.2.2.1) (by rw [hPoolA]) (by rw [hPoolA]) hPoolUniq' hChkDead ?_ ?_⟩
    · intro k hNeK hk
      have hNeP : k ≠ pool.key := fun hE => by
        have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.1
        rw [hE, hPoolSz] at hSz
        exact absurd hSz (by decide)
      have hEq := hFr k hNeP hNeK
      have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hEq]
      exact ⟨hEq ▸ (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).1, by rw [hA], by rw [hA]⟩
    · intro k hNeK hO hSz hM hC hT hE hCl
      have hNeP : k ≠ pool.key := fun hE2 => by
        rw [hE2, hPoolSz'] at hSz
        exact absurd hSz (by decide)
      have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hFr k hNeP hNeK]
      have hKEq : chkOf c' k = chkOf c k := by
        unfold chkOf
        rw [hA]
      exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hA ▸ hO) (hA ▸ hSz) (hKEq ▸ hM)
        (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl)

private theorem step_op3_score {c : Chain} {pid cfgKey targetKey : Pubkey} {epoch : UInt64}
    {poolKey : Pubkey} {chks : List Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSt : PoolScoreState c pid cfgKey targetKey epoch poolKey chks)
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 3) (hOk : incOk c pid ms sg ix = true) :
    ∃ chks', PoolScoreState (runInc c pid ms sg ix) pid cfgKey targetKey epoch poolKey chks' := by
  let c' := runInc c pid ms sg ix
  have hSlot : c'.slot = c.slot := runInc_slot c pid ms sg ix
  obtain ⟨cfg, pool, chk, owner, mint, destTok, incAuth, tokProg, rest, rfl,
    hPoolOwn, hPoolSz, hPoolMag, hChkSz, hMintSz, hDestSz,
    hPoolSome', hPoolOwn', hPoolSz', hPMag', hPCfg', hPEp', hPTgt', hPCap', _,
    hChkSz', hMintSz', hDestSz', hFr⟩ := op3_epoch_inv_spec S hLive hLen hTag hOk
  have hOp3 := op3_claimEpoch_proved.1 c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix
    S hLive hLen hTag hOk
  obtain ⟨_, _, _, hChkOwn, _, hKCfg, hPCfg, hPTgt, hKEp, hKCl0, _, _, _, _, _,
    hGeOpen, _, _, _, _, hKCl1', hPMint', _, _, _⟩ := hOp3
  obtain ⟨hKMag0, hPScore'⟩ := op3_totalScore_and_chk_magic S hLive hLen hTag hOk
  have hCfgEq : c'.accts cfgKey = c.accts cfgKey := hFr cfgKey
    (fun hE => by
      have hSz := hSt.2.2.2.1
      rw [hE, hPoolSz] at hSz
      exact absurd hSz (by decide))
    (fun hE => by
      have hSz := hSt.2.2.2.1
      rw [hE, hChkSz] at hSz
      exact absurd hSz (by decide))
    (fun hE => by
      have hSz := hSt.2.2.2.1
      rw [hE, hMintSz] at hSz
      exact absurd hSz (by decide))
    (fun hE => by
      have hSz := hSt.2.2.2.1
      rw [hE, hDestSz] at hSz
      exact absurd hSz (by decide))
  have hCfgA : c'.acctOrEmpty cfgKey = c.acctOrEmpty cfgKey := by
    unfold Chain.acctOrEmpty
    rw [hCfgEq]
  have hCfgVal : cfgOf c' cfgKey = cfgOf c cfgKey := by
    unfold cfgOf
    rw [hCfgA]
  have hPoolUniq' : ∀ pk, (c'.acctOrEmpty pk).owner = pid →
      (c'.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c' pk).magic = INC_POOL_MAGIC → (poolOf c' pk).cfg = cfgKey →
      (poolOf c' pk).target = targetKey → (poolOf c' pk).epoch = epoch → pk = poolKey := by
    intro pk hO hSz hM hC hT hE
    by_cases hEqP : pk = pool.key
    · subst hEqP
      exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pool.key hPoolOwn hPoolSz hPoolMag
        (hPCfg'.symm.trans hC) (hPTgt'.symm.trans hT) (hPEp'.symm.trans hE)
    · have hNeK : pk ≠ chk.key := fun hE2 => by
        rw [hE2, hChkSz'] at hSz
        exact absurd hSz (by decide)
      have hNeM : pk ≠ mint.key := fun hE2 => by
        rw [hE2, hMintSz'] at hSz
        exact absurd hSz (by decide)
      have hNeD : pk ≠ destTok.key := fun hE2 => by
        rw [hE2, hDestSz'] at hSz
        exact absurd hSz (by decide)
      have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
        unfold Chain.acctOrEmpty
        rw [hFr pk hEqP hNeK hNeM hNeD]
      have hPEq : poolOf c' pk = poolOf c pk := by
        unfold poolOf
        rw [hA]
      exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hA ▸ hO) (hA ▸ hSz) (hPEq ▸ hM)
        (hPEq ▸ hC) (hPEq ▸ hT) (hPEq ▸ hE)
  have hChkDead : ¬ ((c'.acctOrEmpty chk.key).owner = pid ∧
      (c'.acctOrEmpty chk.key).data.size = ReceiptCheckpoint.size.toNat ∧
      (chkOf c' chk.key).magic = INC_CHK_MAGIC ∧ (chkOf c' chk.key).cfg = cfgKey ∧
      (chkOf c' chk.key).target = targetKey ∧ (chkOf c' chk.key).lastEpoch = epoch ∧
      (chkOf c' chk.key).hasClaimed = 0) := by
    intro ⟨_, _, _, _, _, _, hCl0⟩
    rw [hKCl1'] at hCl0
    exact absurd hCl0 (by decide)
  by_cases hSameP : pool.key = poolKey
  · subst hSameP
    obtain ⟨hNeSys, hCS, hCO, hCSz, hCM, _, _, _, _, hPC, hPT, hPE, hPPda, _,
      hCNd, hCAll, hCCl, _, hSumLe, hIneq⟩ := hSt
    have hCfgEqK : cfg.key = cfgKey := hPCfg.symm.trans hPC
    have hKIn : chk.key ∈ chks := hCCl chk.key hChkOwn hChkSz hKMag0
      (hKCfg.trans hCfgEqK) (hPTgt.symm.trans hPT) (hKEp.trans hPE) hKCl0
    have hErOld := sum_map_erase_add (fun k => (chkOf c k).epochScore.toNat) chks chk.key hCNd hKIn
    have hOtherEq : ∀ k, k ≠ chk.key → k ∈ chks → c'.accts k = c.accts k := fun k hNeK hk => by
      have hSz := (hCAll k hk).2.2.1
      exact hFr k
        (fun hE => by
          rw [hE, hPoolSz] at hSz
          exact absurd hSz (by decide))
        hNeK
        (fun hE => by
          rw [hE, hMintSz] at hSz
          exact absurd hSz (by decide))
        (fun hE => by
          rw [hE, hDestSz] at hSz
          exact absurd hSz (by decide))
    have hMapEr : ((chks.erase chk.key).map fun k => (chkOf c' k).epochScore.toNat) =
        ((chks.erase chk.key).map fun k => (chkOf c k).epochScore.toNat) :=
      List.map_congr_left fun k hk => by
        have hNe : k ≠ chk.key := fun hE => by
          subst hE
          exact (List.Nodup.not_mem_erase hCNd) hk
        unfold chkOf Chain.acctOrEmpty
        rw [hOtherEq k hNe (List.mem_of_mem_erase hk)]
    refine ⟨chks.erase chk.key, hNeSys, hCfgEq ▸ hCS, hCfgA ▸ hCO, hCfgA ▸ hCSz, hCfgVal ▸ hCM,
      hPoolSome', hPoolOwn', hPoolSz', hPMag'.trans hPoolMag, hPCfg'.trans hPC, hPTgt'.trans hPT,
      hPEp'.trans hPE, hPPda, hPoolUniq', List.Nodup.erase chk.key hCNd, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hNe : k ≠ chk.key := fun hE => by
        subst hE
        exact (List.Nodup.not_mem_erase hCNd) hk
      have hIn := List.mem_of_mem_erase hk
      have hEq := hOtherEq k hNe hIn
      have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hEq]
      have hKEq : chkOf c' k = chkOf c k := by
        unfold chkOf
        rw [hA]
      have hPre := hCAll k hIn
      exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1, hKEq ▸ hPre.2.2.2.1,
        hKEq ▸ hPre.2.2.2.2.1, hKEq ▸ hPre.2.2.2.2.2.1,
        hKEq ▸ hPre.2.2.2.2.2.2.1, hKEq ▸ hPre.2.2.2.2.2.2.2⟩
    · intro k hO hSz hM hC hT hE hCl
      have hNeK : k ≠ chk.key := fun hEq => hChkDead ⟨hEq ▸ hO, hEq ▸ hSz, hEq ▸ hM,
        hEq ▸ hC, hEq ▸ hT, hEq ▸ hE, hEq ▸ hCl⟩
      have hNeP : k ≠ pool.key := fun hEq => by
        rw [hEq, hPoolSz'] at hSz
        exact absurd hSz (by decide)
      have hNeM : k ≠ mint.key := fun hEq => by
        rw [hEq, hMintSz'] at hSz
        exact absurd hSz (by decide)
      have hNeD : k ≠ destTok.key := fun hEq => by
        rw [hEq, hDestSz'] at hSz
        exact absurd hSz (by decide)
      have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hFr k hNeP hNeK hNeM hNeD]
      have hKEq : chkOf c' k = chkOf c k := by
        unfold chkOf
        rw [hA]
      exact (List.mem_erase_of_ne hNeK).mpr
        (hCCl k (hA ▸ hO) (hA ▸ hSz) (hKEq ▸ hM) (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl))
    · intro hLt
      rw [hSlot, hCfgVal] at hLt
      rw [hCfgEqK, hPE] at hGeOpen
      exact absurd hLt (Nat.not_lt.mpr hGeOpen)
    · rw [hMapEr, hPScore']
      omega
    · rw [hMapEr, hPScore', hPCap', hPMint']
      let S0 := (poolOf c pool.key).totalScore.toNat
      let M0 := (poolOf c pool.key).totalMinted.toNat
      let C0 := (poolOf c pool.key).epochMintCap.toNat
      let sk := (chkOf c chk.key).epochScore.toNat
      let U1 := ((chks.erase chk.key).map fun k => (chkOf c k).epochScore.toNat).sum
      have hDiv : (sk * C0 / S0) * S0 ≤ sk * C0 := Nat.div_mul_le_self (sk * C0) S0
      calc (M0 + sk * C0 / S0) * S0 + U1 * C0
          = M0 * S0 + (sk * C0 / S0) * S0 + U1 * C0 := by rw [Nat.add_mul]
        _ ≤ M0 * S0 + sk * C0 + U1 * C0 := Nat.add_le_add_right (Nat.add_le_add_left hDiv _) _
        _ = M0 * S0 + (sk + U1) * C0 := by rw [Nat.add_mul, Nat.add_assoc]
        _ = M0 * S0 + (chks.map fun k => (chkOf c k).epochScore.toNat).sum * C0 := by rw [← hErOld]
        _ ≤ S0 * C0 := hIneq
  · have hPoolEq : c'.accts poolKey = c.accts poolKey := hFr poolKey (Ne.symm hSameP)
      (fun hE => by
        have hSz := hSt.2.2.2.2.2.2.2.1
        rw [hE, hChkSz] at hSz
        exact absurd hSz (by decide))
      (fun hE => by
        have hSz := hSt.2.2.2.2.2.2.2.1
        rw [hE, hMintSz] at hSz
        exact absurd hSz (by decide))
      (fun hE => by
        have hSz := hSt.2.2.2.2.2.2.2.1
        rw [hE, hDestSz] at hSz
        exact absurd hSz (by decide))
    have hPoolA : c'.acctOrEmpty poolKey = c.acctOrEmpty poolKey := by
      unfold Chain.acctOrEmpty
      rw [hPoolEq]
    refine ⟨chks.erase chk.key, poolScoreState_of_erase_chk hSt hSlot
      (hCfgEq ▸ hSt.2.1) (hCfgA ▸ hSt.2.2.1) (hCfgA ▸ hSt.2.2.2.1) (hCfgVal ▸ hSt.2.2.2.2.1)
      (by rw [hCfgVal]) (by rw [hCfgVal])
      (hPoolEq ▸ hSt.2.2.2.2.2.1) (by rw [hPoolA]) (by rw [hPoolA]) hPoolUniq' hChkDead ?_ ?_⟩
    · intro k hNeK hk
      have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.1
      have hEq := hFr k
        (fun hE => by
          rw [hE, hPoolSz] at hSz
          exact absurd hSz (by decide))
        hNeK
        (fun hE => by
          rw [hE, hMintSz] at hSz
          exact absurd hSz (by decide))
        (fun hE => by
          rw [hE, hDestSz] at hSz
          exact absurd hSz (by decide))
      have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hEq]
      exact ⟨hEq ▸ (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).1, by rw [hA], by rw [hA]⟩
    · intro k hNeK hO hSz hM hC hT hE hCl
      have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hFr k
          (fun hEq => by
            rw [hEq, hPoolSz'] at hSz
            exact absurd hSz (by decide))
          hNeK
          (fun hEq => by
            rw [hEq, hMintSz'] at hSz
            exact absurd hSz (by decide))
          (fun hEq => by
            rw [hEq, hDestSz'] at hSz
            exact absurd hSz (by decide))]
      have hKEq : chkOf c' k = chkOf c k := by
        unfold chkOf
        rw [hA]
      exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hA ▸ hO) (hA ▸ hSz) (hKEq ▸ hM)
        (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl)

private theorem chk_magic_ne_of_byte0_zero {a : ChainAcct} (h0 : byteArrayReadU32 a.data 0 = 0) :
    (ReceiptCheckpoint.readBytes a.data).magic ≠ INC_CHK_MAGIC := by
  intro hEq
  have hZ : (ReceiptCheckpoint.readBytes a.data).magic = 0 := h0
  rw [hZ] at hEq
  exact absurd hEq (by decide)

private theorem poolScoreState_of_unchanged {c c' : Chain} {pid cfgKey targetKey : Pubkey}
    {epoch : UInt64} {poolKey : Pubkey} {chks : List Pubkey}
    (hSt : PoolScoreState c pid cfgKey targetKey epoch poolKey chks)
    (hSlot : c'.slot = c.slot)
    (hCfgEq : c'.accts cfgKey = c.accts cfgKey)
    (hPoolEq : c'.accts poolKey = c.accts poolKey)
    (hPoolUniqEq : ∀ pk, (c'.acctOrEmpty pk).owner = pid →
      (c'.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c' pk).magic = INC_POOL_MAGIC → (poolOf c' pk).cfg = cfgKey →
      (poolOf c' pk).target = targetKey → (poolOf c' pk).epoch = epoch →
      c'.accts pk = c.accts pk)
    (hChkEq : ∀ k ∈ chks, c'.accts k = c.accts k)
    (hChkClEq : ∀ k, (c'.acctOrEmpty k).owner = pid →
      (c'.acctOrEmpty k).data.size = ReceiptCheckpoint.size.toNat →
      (chkOf c' k).magic = INC_CHK_MAGIC → (chkOf c' k).cfg = cfgKey →
      (chkOf c' k).target = targetKey → (chkOf c' k).lastEpoch = epoch →
      (chkOf c' k).hasClaimed = 0 → c'.accts k = c.accts k) :
    PoolScoreState c' pid cfgKey targetKey epoch poolKey chks := by
  have hCfgA : c'.acctOrEmpty cfgKey = c.acctOrEmpty cfgKey := by
    unfold Chain.acctOrEmpty
    rw [hCfgEq]
  have hCfgV : cfgOf c' cfgKey = cfgOf c cfgKey := by
    unfold cfgOf
    rw [hCfgA]
  have hPoolA : c'.acctOrEmpty poolKey = c.acctOrEmpty poolKey := by
    unfold Chain.acctOrEmpty
    rw [hPoolEq]
  exact poolScoreState_of_preserved hSt hSlot
    (hCfgEq ▸ hSt.2.1) (hCfgA ▸ hSt.2.2.1) (hCfgA ▸ hSt.2.2.2.1) (hCfgV ▸ hSt.2.2.2.2.1)
    (by rw [hCfgV]) (by rw [hCfgV])
    (hPoolEq ▸ hSt.2.2.2.2.2.1) (by rw [hPoolA]) (by rw [hPoolA])
    (fun pk hO hSz hM hC hT hE => by
      have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
        unfold Chain.acctOrEmpty
        rw [hPoolUniqEq pk hO hSz hM hC hT hE]
      have hPEq : poolOf c' pk = poolOf c pk := by
        unfold poolOf
        rw [hA]
      exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hA ▸ hO) (hA ▸ hSz) (hPEq ▸ hM)
        (hPEq ▸ hC) (hPEq ▸ hT) (hPEq ▸ hE))
    (fun k hk => by
      have hEq := hChkEq k hk
      have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hEq]
      exact ⟨hEq ▸ (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).1, by rw [hA], by rw [hA]⟩)
    (fun k hO hSz hM hC hT hE hCl => by
      have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hChkClEq k hO hSz hM hC hT hE hCl]
      have hKEq : chkOf c' k = chkOf c k := by
        unfold chkOf
        rw [hA]
      exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hA ▸ hO) (hA ▸ hSz) (hKEq ▸ hM)
        (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl))

private theorem poolScoreLedger_step {c : Chain} {pid cfgKey targetKey : Pubkey} {epoch : UInt64}
    {poolKey : Pubkey} {chks : List Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSt : PoolScoreState c pid cfgKey targetKey epoch poolKey chks)
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms) :
    ∃ chks', PoolScoreState (runInc c pid ms sg ix) pid cfgKey targetKey epoch poolKey chks' := by
  by_cases hOk : incOk c pid ms sg ix = true
  · have hLen : 1 ≤ ix.size := by
      by_cases hZ : ix.size = 0
      · have hRej := unknownOpcodeRejects_proved c pid ms sg ix S.bounds (Or.inl hZ)
        rw [hRej.1] at hOk
        exact absurd hOk (by decide)
      · omega
    let c' := runInc c pid ms sg ix
    have hSlot : c'.slot = c.slot := runInc_slot c pid ms sg ix
    have hCfgSzSt : (c.acctOrEmpty cfgKey).data.size = 208 := hSt.2.2.2.1
    have hPoolSzSt : (c.acctOrEmpty poolKey).data.size = 104 := hSt.2.2.2.2.2.2.2.1
    match hTag : (byteArrayRead ix 0).toNat with
    | 0 =>
      have hTag0 : byteArrayRead ix 0 = 0 := UInt8.toNat_inj.mp hTag
      obtain ⟨cfg, _, _, _, gTgts, _, _, _, hCfgSz, hCfgMag0, _, _, hCfgSz', _, _, _, _, _,
        _, _, hGTAll, _, hFr⟩ := op0_epoch_inv_spec S hLive hLen hTag0 hOk
      have hCfgNe : cfg.key ≠ cfgKey := fun hE => by
        have hM := hSt.2.2.2.2.1
        rw [← hE, hCfgMag0] at hM
        exact absurd hM (by decide)
      refine ⟨chks, poolScoreState_of_unchanged hSt hSlot
        (hFr cfgKey hCfgNe.symm fun hM => by
          have hCM := hSt.2.2.2.2.1
          have h0 : (cfgOf c cfgKey).magic = 0 := (hGTAll cfgKey hM).1
          rw [h0] at hCM
          exact absurd hCM (by decide))
        (hFr poolKey
          (fun h => by
            rw [h, hCfgSz] at hPoolSzSt
            exact absurd hPoolSzSt (by decide))
          (fun hM => by
            have hPM := hSt.2.2.2.2.2.2.2.2.1
            have h0 : (poolOf c poolKey).magic = 0 := (hGTAll poolKey hM).1
            rw [h0] at hPM
            exact absurd hPM (by decide)))
        (fun pk _ hSz _ _ _ _ => hFr pk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun hM => by
            have hT := (hGTAll pk hM).2.2.2.1
            rw [hT] at hSz
            exact absurd hSz (by decide)))
        (fun k hk => hFr k
          (fun h => by
            have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.1
            rw [h, hCfgSz] at hSz
            exact absurd hSz (by decide))
          (fun hM => by
            have hKM := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.2.1
            have h0 : (chkOf c k).magic = 0 := (hGTAll k hM).1
            rw [h0] at hKM
            exact absurd hKM (by decide)))
        (fun k _ hSz _ _ _ _ _ => hFr k
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun hM => by
            have hT := (hGTAll k hM).2.2.2.1
            rw [hT] at hSz
            exact absurd hSz (by decide)))⟩
    | 1 =>
      have hTag1 : byteArrayRead ix 0 = 1 := UInt8.toNat_inj.mp hTag
      obtain ⟨_, _, pool1, _, _, _, _, _, _, _, _, _, _, _, hPool1Sz0, hPool1Mag0,
        _, _, hPool1Sz', _, _, hPool1Tgt', _, _, _, _, hPool1Pda', _, hFr⟩ :=
        op1_epoch_inv_spec S hLive hLen hTag1 hOk
      have hPool1Ne : pool1.key ≠ poolKey := fun hE => by
        have hM := hSt.2.2.2.2.2.2.2.2.1
        rw [← hE, hPool1Mag0] at hM
        exact absurd hM (by decide)
      refine ⟨chks, poolScoreState_of_unchanged hSt hSlot
        (hFr cfgKey fun h => by
          rw [h, hPool1Sz0] at hCfgSzSt
          exact absurd hCfgSzSt (by decide))
        (hFr poolKey hPool1Ne.symm)
        (fun pk _ _ _ _ hT hE => by
          have hNe : pk ≠ pool1.key := fun hEq => by
            subst hEq
            have hPda1 : isCanonicalIncPda TAG_INC_POOL targetKey (u64ToLeBytes epoch) pid pool1.key := by
              rw [← hT, ← hE, hPool1Tgt']
              exact hPool1Pda'
            exact hPool1Ne (pda_canonical_unique hPda1 hSt.2.2.2.2.2.2.2.2.2.2.2.2.1)
          exact hFr pk hNe)
        (fun k hk => hFr k fun h => by
          have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.1
          rw [h, hPool1Sz0] at hSz
          exact absurd hSz (by decide))
        (fun k _ hSz _ _ _ _ _ => hFr k fun h => by
          rw [h, hPool1Sz'] at hSz
          exact absurd hSz (by decide))⟩
    | 2 => exact step_op2_score hSt S hLive hLen (UInt8.toNat_inj.mp hTag) hOk
    | 3 => exact step_op3_score hSt S hLive hLen (UInt8.toNat_inj.mp hTag) hOk
    | 4 =>
      have hTag4 : byteArrayRead ix 0 = 4 := UInt8.toNat_inj.mp hTag
      obtain ⟨cfg, _, applied, target, _, _, _, hCfgSz, _, hAppSz, _, _, _,
        hCfgSome', hCfgOwn', hCfgSz', hFrz, hAppSz', hKinds, hK0, hK1, hK2, hFr⟩ :=
        op4_epoch_inv_spec S hLive hLen hTag4 hOk
      have hPoolEq : c'.accts poolKey = c.accts poolKey := by
        have hNeC : poolKey ≠ cfg.key := fun h => by
          rw [h, hCfgSz] at hPoolSzSt
          exact absurd hPoolSzSt (by decide)
        have hNeA : poolKey ≠ applied.key := fun h => by
          rw [h, hAppSz] at hPoolSzSt
          exact absurd hPoolSzSt (by decide)
        rcases hKinds with hk0 | hk1 | hk2
        · have hTSz := (hK0 hk0).2.1
          exact hFr poolKey hNeC hNeA fun hT => by
            rw [hT, hTSz] at hPoolSzSt
            exact absurd hPoolSzSt (by decide)
        · have hTSz := (hK1 hk1).2.1
          exact hFr poolKey hNeC hNeA fun hT => by
            rw [hT, hTSz] at hPoolSzSt
            exact absurd hPoolSzSt (by decide)
        · by_cases hT : poolKey = target.key
          · subst hT
            exact (hK2 hk2).2
          · exact hFr poolKey hNeC hNeA hT
      have hPoolA : c'.acctOrEmpty poolKey = c.acctOrEmpty poolKey := by
        unfold Chain.acctOrEmpty
        rw [hPoolEq]
      have hCfgKeep : (c'.accts cfgKey).isSome ∧ (c'.acctOrEmpty cfgKey).owner = pid ∧
          (c'.acctOrEmpty cfgKey).data.size = IncentiveConfig.size.toNat ∧
          (cfgOf c' cfgKey).magic = INC_CFG_MAGIC ∧
          (cfgOf c' cfgKey).genesisSlot = (cfgOf c cfgKey).genesisSlot ∧
          (cfgOf c' cfgKey).epochLenSlots = (cfgOf c cfgKey).epochLenSlots := by
        by_cases hEqC : cfgKey = cfg.key
        · subst hEqC
          exact ⟨hCfgSome', hCfgOwn', hCfgSz', hFrz.1.trans hSt.2.2.2.2.1,
            hFrz.2.2.2.2.2.2.2.2.2.2.1, hFrz.2.2.2.2.2.2.2.2.2.1⟩
        · have hNeA : cfgKey ≠ applied.key := fun h => by
            rw [h, hAppSz] at hCfgSzSt
            exact absurd hCfgSzSt (by decide)
          have hEq : c'.accts cfgKey = c.accts cfgKey := by
            rcases hKinds with hk0 | hk1 | hk2
            · have hTSz := (hK0 hk0).2.1
              exact hFr cfgKey hEqC hNeA fun hT => by
                rw [hT, hTSz] at hCfgSzSt
                exact absurd hCfgSzSt (by decide)
            · have hTSz := (hK1 hk1).2.1
              exact hFr cfgKey hEqC hNeA fun hT => by
                rw [hT, hTSz] at hCfgSzSt
                exact absurd hCfgSzSt (by decide)
            · by_cases hT : cfgKey = target.key
              · subst hT
                exact (hK2 hk2).2
              · exact hFr cfgKey hEqC hNeA hT
          have hA : c'.acctOrEmpty cfgKey = c.acctOrEmpty cfgKey := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hV : cfgOf c' cfgKey = cfgOf c cfgKey := by
            unfold cfgOf
            rw [hA]
          exact ⟨hEq ▸ hSt.2.1, hA ▸ hSt.2.2.1, hA ▸ hSt.2.2.2.1, hV ▸ hSt.2.2.2.2.1,
            by rw [hV], by rw [hV]⟩
      refine ⟨chks, poolScoreState_of_preserved hSt hSlot hCfgKeep.1 hCfgKeep.2.1 hCfgKeep.2.2.1
        hCfgKeep.2.2.2.1 hCfgKeep.2.2.2.2.1 hCfgKeep.2.2.2.2.2
        (hPoolEq ▸ hSt.2.2.2.2.2.1) (by rw [hPoolA]) (by rw [hPoolA]) ?_ ?_ ?_⟩
      · intro pk hO hSz hM hC hT hE
        have hEq : c'.accts pk = c.accts pk := by
          have hNeC : pk ≠ cfg.key := fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide)
          have hNeA : pk ≠ applied.key := fun h => by
            rw [h, hAppSz'] at hSz
            exact absurd hSz (by decide)
          rcases hKinds with hk0 | hk1 | hk2
          · exact hFr pk hNeC hNeA fun hT2 => by
              rw [hT2, (hK0 hk0).2.2.2.2.2.1] at hSz
              exact absurd hSz (by decide)
          · exact hFr pk hNeC hNeA fun hT2 => by
              rw [hT2, (hK1 hk1).2.2.2.2.2.2.1] at hSz
              exact absurd hSz (by decide)
          · by_cases hT2 : pk = target.key
            · subst hT2
              exact (hK2 hk2).2
            · exact hFr pk hNeC hNeA hT2
        have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hPEq : poolOf c' pk = poolOf c pk := by
          unfold poolOf
          rw [hA]
        exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hA ▸ hO) (hA ▸ hSz) (hPEq ▸ hM)
          (hPEq ▸ hC) (hPEq ▸ hT) (hPEq ▸ hE)
      · intro k hk
        have hSzK := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.1
        have hEq : c'.accts k = c.accts k := by
          have hNeC : k ≠ cfg.key := fun h => by
            rw [h, hCfgSz] at hSzK
            exact absurd hSzK (by decide)
          have hNeA : k ≠ applied.key := fun h => by
            rw [h, hAppSz] at hSzK
            exact absurd hSzK (by decide)
          rcases hKinds with hk0 | hk1 | hk2
          · exact hFr k hNeC hNeA fun hT2 => by
              rw [hT2, (hK0 hk0).2.1] at hSzK
              exact absurd hSzK (by decide)
          · exact hFr k hNeC hNeA fun hT2 => by
              rw [hT2, (hK1 hk1).2.1] at hSzK
              exact absurd hSzK (by decide)
          · by_cases hT2 : k = target.key
            · subst hT2
              exact (hK2 hk2).2
            · exact hFr k hNeC hNeA hT2
        have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        exact ⟨hEq ▸ (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).1, by rw [hA], by rw [hA]⟩
      · intro k hO hSz hM hC hT hE hCl
        have hEq : c'.accts k = c.accts k := by
          have hNeC : k ≠ cfg.key := fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide)
          have hNeA : k ≠ applied.key := fun h => by
            rw [h, hAppSz'] at hSz
            exact absurd hSz (by decide)
          rcases hKinds with hk0 | hk1 | hk2
          · exact hFr k hNeC hNeA fun hT2 => by
              rw [hT2, (hK0 hk0).2.2.2.2.2.1] at hSz
              exact absurd hSz (by decide)
          · exact hFr k hNeC hNeA fun hT2 => by
              rw [hT2, (hK1 hk1).2.2.2.2.2.2.1] at hSz
              exact absurd hSz (by decide)
          · by_cases hT2 : k = target.key
            · subst hT2
              exact (hK2 hk2).2
            · exact hFr k hNeC hNeA hT2
        have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hKEq : chkOf c' k = chkOf c k := by
          unfold chkOf
          rw [hA]
        exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hA ▸ hO) (hA ▸ hSz) (hKEq ▸ hM)
          (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl)
    | 5 =>
      have hTag5 : byteArrayRead ix 0 = 5 := UInt8.toNat_inj.mp hTag
      obtain ⟨payer, record, _, _, _, _, hPayPos, hPayZ, hRec0, hRecM0, hFr⟩ :=
        op5_epoch_inv_spec S hLive hLen hTag5 hOk
      have hPayEq : ∀ k, (c.acctOrEmpty k).data.size ≠ 0 → k ≠ record.key →
          c'.accts k = c.accts k := fun k hSz hNeR => by
        by_cases hP : k = payer.key
        · subst hP
          by_cases hL : byteArrayReadU64 ix 2 = 0
          · exact hPayZ hL
          · exact absurd (hPayPos (Nat.pos_of_ne_zero fun h0 => hL (UInt64.toNat_inj.mp h0))).1 hSz
        · exact hFr k hP hNeR
      have hPayEqPost : ∀ k, (c'.acctOrEmpty k).data.size ≠ 0 → k ≠ record.key →
          c'.accts k = c.accts k := fun k hSz hNeR => by
        by_cases hP : k = payer.key
        · subst hP
          by_cases hL : byteArrayReadU64 ix 2 = 0
          · exact hPayZ hL
          · exact absurd (hPayPos (Nat.pos_of_ne_zero fun h0 => hL (UInt64.toNat_inj.mp h0))).2 hSz
        · exact hFr k hP hNeR
      refine ⟨chks, poolScoreState_of_unchanged hSt hSlot
        (hPayEq cfgKey (by
          rw [hCfgSzSt]
          decide) (fun h => by
          rw [h, hRec0] at hCfgSzSt
          exact absurd hCfgSzSt (by decide)))
        (hPayEq poolKey (by
          rw [hPoolSzSt]
          decide) (fun h => by
          rw [h, hRec0] at hPoolSzSt
          exact absurd hPoolSzSt (by decide)))
        (fun pk _ hSz hM _ _ _ => hPayEqPost pk (by
          rw [hSz]
          decide) (fun h => by
          subst h
          have hZ := (magic_of_byte0_zero hRecM0).2.2
          change (EpochPool.readBytes _).magic = _ at hM
          rw [hZ] at hM
          exact absurd hM (by decide)))
        (fun k hk => hPayEq k (by
          rw [(hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.1]
          decide) (fun h => by
          have hS := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.1
          rw [h, hRec0] at hS
          exact absurd hS (by decide)))
        (fun k _ hSz hM _ _ _ _ => hPayEqPost k (by
          rw [hSz]
          decide) (fun h => by
          subst h
          exact chk_magic_ne_of_byte0_zero hRecM0 hM))⟩
    | 6 =>
      have hTag6 : byteArrayRead ix 0 = 6 := UInt8.toNat_inj.mp hTag
      obtain ⟨_, chk, _, dest, _, _, hChkSz, hChkNone, hDestSome, hDestOwn, hDestData, hFr⟩ :=
        op6_epoch_inv_spec S hLive hLen hTag6 hOk
      have hKeep : ∀ k, k ≠ chk.key →
          ((c.accts k).isSome → (c'.accts k).isSome) ∧
          (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
          (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hNe => by
        by_cases hD : k = dest.key
        · subst hD
          exact ⟨hDestSome, hDestOwn, hDestData⟩
        · have hEq := hFr k hNe hD
          have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          exact ⟨fun hs => hEq ▸ hs, congrArg ChainAcct.owner hA, congrArg ChainAcct.data hA⟩
      have hKC := hKeep cfgKey fun h => by
        rw [h, hChkSz] at hCfgSzSt
        exact absurd hCfgSzSt (by decide)
      have hCV : cfgOf c' cfgKey = cfgOf c cfgKey := by
        unfold cfgOf
        rw [hKC.2.2]
      have hKP := hKeep poolKey fun h => by
        rw [h, hChkSz] at hPoolSzSt
        exact absurd hPoolSzSt (by decide)
      have hChkDead : ¬ ((c'.acctOrEmpty chk.key).owner = pid ∧
          (c'.acctOrEmpty chk.key).data.size = ReceiptCheckpoint.size.toNat ∧
          (chkOf c' chk.key).magic = INC_CHK_MAGIC ∧ (chkOf c' chk.key).cfg = cfgKey ∧
          (chkOf c' chk.key).target = targetKey ∧ (chkOf c' chk.key).lastEpoch = epoch ∧
          (chkOf c' chk.key).hasClaimed = 0) := by
        intro ⟨_, hSz, _⟩
        unfold Chain.acctOrEmpty at hSz
        rw [hChkNone] at hSz
        change ByteArray.empty.size = ReceiptCheckpoint.size.toNat at hSz
        exact absurd hSz (by decide)
      refine ⟨chks.erase chk.key, poolScoreState_of_erase_chk hSt hSlot
        (hKC.1 hSt.2.1) (hKC.2.1.trans hSt.2.2.1) (hKC.2.2.symm ▸ hCfgSzSt)
        (hCV ▸ hSt.2.2.2.2.1) (by rw [hCV]) (by rw [hCV])
        (hKP.1 hSt.2.2.2.2.2.1) hKP.2.1 hKP.2.2 ?_ hChkDead ?_ ?_⟩
      · intro pk hO hSz hM hC hT hE
        have hNe : pk ≠ chk.key := fun hEq => by
          subst hEq
          unfold Chain.acctOrEmpty at hSz
          rw [hChkNone] at hSz
          change ByteArray.empty.size = EpochPool.size.toNat at hSz
          exact absurd hSz (by decide)
        have hK := hKeep pk hNe
        have hPEq : poolOf c' pk = poolOf c pk := by
          unfold poolOf
          rw [hK.2.2]
        exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hK.2.1 ▸ hO) (hK.2.2 ▸ hSz)
          (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hT) (hPEq ▸ hE)
      · intro k hNeK hk
        have hK := hKeep k hNeK
        exact ⟨hK.1 (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).1, hK.2.1, hK.2.2⟩
      · intro k hNeK hO hSz hM hC hT hE hCl
        have hK := hKeep k hNeK
        have hKEq : chkOf c' k = chkOf c k := by
          unfold chkOf
          rw [hK.2.2]
        exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hK.2.1 ▸ hO) (hK.2.2 ▸ hSz)
          (hKEq ▸ hM) (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl)
    | 7 =>
      have hTag7 : byteArrayRead ix 0 = 7 := UInt8.toNat_inj.mp hTag
      obtain ⟨_, _, applied, dest, _, _, hAppSz, hAppNone, hDestSome, hDestOwn, hDestData, hFr⟩ :=
        op7_epoch_inv_spec S hLive hLen hTag7 hOk
      have hKeep : ∀ k, k ≠ applied.key →
          ((c.accts k).isSome → (c'.accts k).isSome) ∧
          (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
          (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hNe => by
        by_cases hD : k = dest.key
        · subst hD
          exact ⟨hDestSome, hDestOwn, hDestData⟩
        · have hEq := hFr k hNe hD
          have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          exact ⟨fun hs => hEq ▸ hs, congrArg ChainAcct.owner hA, congrArg ChainAcct.data hA⟩
      have hKC := hKeep cfgKey fun h => by
        rw [h, hAppSz] at hCfgSzSt
        exact absurd hCfgSzSt (by decide)
      have hCV : cfgOf c' cfgKey = cfgOf c cfgKey := by
        unfold cfgOf
        rw [hKC.2.2]
      have hKP := hKeep poolKey fun h => by
        rw [h, hAppSz] at hPoolSzSt
        exact absurd hPoolSzSt (by decide)
      refine ⟨chks, poolScoreState_of_preserved hSt hSlot
        (hKC.1 hSt.2.1) (hKC.2.1.trans hSt.2.2.1) (hKC.2.2.symm ▸ hCfgSzSt)
        (hCV ▸ hSt.2.2.2.2.1) (by rw [hCV]) (by rw [hCV])
        (hKP.1 hSt.2.2.2.2.2.1) hKP.2.1 hKP.2.2 ?_ ?_ ?_⟩
      · intro pk hO hSz hM hC hT hE
        have hNe : pk ≠ applied.key := fun hEq => by
          subst hEq
          unfold Chain.acctOrEmpty at hSz
          rw [hAppNone] at hSz
          change ByteArray.empty.size = EpochPool.size.toNat at hSz
          exact absurd hSz (by decide)
        have hK := hKeep pk hNe
        have hPEq : poolOf c' pk = poolOf c pk := by
          unfold poolOf
          rw [hK.2.2]
        exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hK.2.1 ▸ hO) (hK.2.2 ▸ hSz)
          (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hT) (hPEq ▸ hE)
      · intro k hk
        have hSzK := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.1
        have hK := hKeep k fun h => by
          rw [h, hAppSz] at hSzK
          exact absurd hSzK (by decide)
        exact ⟨hK.1 (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).1, hK.2.1, hK.2.2⟩
      · intro k hO hSz hM hC hT hE hCl
        have hNe : k ≠ applied.key := fun hEq => by
          subst hEq
          unfold Chain.acctOrEmpty at hSz
          rw [hAppNone] at hSz
          change ByteArray.empty.size = ReceiptCheckpoint.size.toNat at hSz
          exact absurd hSz (by decide)
        have hK := hKeep k hNe
        have hKEq : chkOf c' k = chkOf c k := by
          unfold chkOf
          rw [hK.2.2]
        exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hK.2.1 ▸ hO) (hK.2.2 ▸ hSz)
          (hKEq ▸ hM) (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl)
    | 8 =>
      have hTag8 : byteArrayRead ix 0 = 8 := UInt8.toNat_inj.mp hTag
      obtain ⟨cfg, _, target, _, _, _, hCfgSz, _, _, _,
        hCfgSome', hCfgOwn', hCfgSz', hFrz, hKinds, hK0, hK1, hK2, hFr⟩ :=
        op8_epoch_inv_spec S hLive hLen hTag8 hOk
      have hPoolEq : c'.accts poolKey = c.accts poolKey := by
        have hNeC : poolKey ≠ cfg.key := fun h => by
          rw [h, hCfgSz] at hPoolSzSt
          exact absurd hPoolSzSt (by decide)
        rcases hKinds with hk2 | hk0 | hk1
        · by_cases hT : poolKey = target.key
          · subst hT
            exact (hK2 hk2).2
          · exact hFr poolKey hNeC hT
        · exact hFr poolKey hNeC fun hT => by
            rw [hT, (hK0 hk0).2.1] at hPoolSzSt
            exact absurd hPoolSzSt (by decide)
        · exact hFr poolKey hNeC fun hT => by
            rw [hT, (hK1 hk1).2.1] at hPoolSzSt
            exact absurd hPoolSzSt (by decide)
      have hPoolA : c'.acctOrEmpty poolKey = c.acctOrEmpty poolKey := by
        unfold Chain.acctOrEmpty
        rw [hPoolEq]
      have hCfgKeep : (c'.accts cfgKey).isSome ∧ (c'.acctOrEmpty cfgKey).owner = pid ∧
          (c'.acctOrEmpty cfgKey).data.size = IncentiveConfig.size.toNat ∧
          (cfgOf c' cfgKey).magic = INC_CFG_MAGIC ∧
          (cfgOf c' cfgKey).genesisSlot = (cfgOf c cfgKey).genesisSlot ∧
          (cfgOf c' cfgKey).epochLenSlots = (cfgOf c cfgKey).epochLenSlots := by
        by_cases hEqC : cfgKey = cfg.key
        · subst hEqC
          exact ⟨hCfgSome', hCfgOwn', hCfgSz', hFrz.1.trans hSt.2.2.2.2.1,
            hFrz.2.2.2.2.2.2.2.2.2.2.1, hFrz.2.2.2.2.2.2.2.2.2.1⟩
        · have hEq : c'.accts cfgKey = c.accts cfgKey := by
            rcases hKinds with hk2 | hk0 | hk1
            · by_cases hT : cfgKey = target.key
              · subst hT
                exact (hK2 hk2).2
              · exact hFr cfgKey hEqC hT
            · exact hFr cfgKey hEqC fun hT => by
                rw [hT, (hK0 hk0).2.1] at hCfgSzSt
                exact absurd hCfgSzSt (by decide)
            · exact hFr cfgKey hEqC fun hT => by
                rw [hT, (hK1 hk1).2.1] at hCfgSzSt
                exact absurd hCfgSzSt (by decide)
          have hA : c'.acctOrEmpty cfgKey = c.acctOrEmpty cfgKey := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hV : cfgOf c' cfgKey = cfgOf c cfgKey := by
            unfold cfgOf
            rw [hA]
          exact ⟨hEq ▸ hSt.2.1, hA ▸ hSt.2.2.1, hA ▸ hSt.2.2.2.1, hV ▸ hSt.2.2.2.2.1,
            by rw [hV], by rw [hV]⟩
      refine ⟨chks, poolScoreState_of_preserved hSt hSlot hCfgKeep.1 hCfgKeep.2.1 hCfgKeep.2.2.1
        hCfgKeep.2.2.2.1 hCfgKeep.2.2.2.2.1 hCfgKeep.2.2.2.2.2
        (hPoolEq ▸ hSt.2.2.2.2.2.1) (by rw [hPoolA]) (by rw [hPoolA]) ?_ ?_ ?_⟩
      · intro pk hO hSz hM hC hT hE
        have hNeC : pk ≠ cfg.key := fun h => by
          rw [h, hCfgSz'] at hSz
          exact absurd hSz (by decide)
        have hEq : c'.accts pk = c.accts pk := by
          rcases hKinds with hk2 | hk0 | hk1
          · by_cases hT2 : pk = target.key
            · subst hT2
              exact (hK2 hk2).2
            · exact hFr pk hNeC hT2
          · exact hFr pk hNeC fun hT2 => by
              rw [hT2, (hK0 hk0).2.2.2.2.2.2.1] at hSz
              exact absurd hSz (by decide)
          · exact hFr pk hNeC fun hT2 => by
              rw [hT2, (hK1 hk1).2.2.2.2.2.2.2.1] at hSz
              exact absurd hSz (by decide)
        have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hPEq : poolOf c' pk = poolOf c pk := by
          unfold poolOf
          rw [hA]
        exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hA ▸ hO) (hA ▸ hSz) (hPEq ▸ hM)
          (hPEq ▸ hC) (hPEq ▸ hT) (hPEq ▸ hE)
      · intro k hk
        have hSzK := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.1
        have hNeC : k ≠ cfg.key := fun h => by
          rw [h, hCfgSz] at hSzK
          exact absurd hSzK (by decide)
        have hEq : c'.accts k = c.accts k := by
          rcases hKinds with hk2 | hk0 | hk1
          · by_cases hT2 : k = target.key
            · subst hT2
              exact (hK2 hk2).2
            · exact hFr k hNeC hT2
          · exact hFr k hNeC fun hT2 => by
              rw [hT2, (hK0 hk0).2.1] at hSzK
              exact absurd hSzK (by decide)
          · exact hFr k hNeC fun hT2 => by
              rw [hT2, (hK1 hk1).2.1] at hSzK
              exact absurd hSzK (by decide)
        have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        exact ⟨hEq ▸ (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).1, by rw [hA], by rw [hA]⟩
      · intro k hO hSz hM hC hT hE hCl
        have hNeC : k ≠ cfg.key := fun h => by
          rw [h, hCfgSz'] at hSz
          exact absurd hSz (by decide)
        have hEq : c'.accts k = c.accts k := by
          rcases hKinds with hk2 | hk0 | hk1
          · by_cases hT2 : k = target.key
            · subst hT2
              exact (hK2 hk2).2
            · exact hFr k hNeC hT2
          · exact hFr k hNeC fun hT2 => by
              rw [hT2, (hK0 hk0).2.2.2.2.2.2.1] at hSz
              exact absurd hSz (by decide)
          · exact hFr k hNeC fun hT2 => by
              rw [hT2, (hK1 hk1).2.2.2.2.2.2.2.1] at hSz
              exact absurd hSz (by decide)
        have hA : c'.acctOrEmpty k = c.acctOrEmpty k := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hKEq : chkOf c' k = chkOf c k := by
          unfold chkOf
          rw [hA]
        exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (hA ▸ hO) (hA ▸ hSz) (hKEq ▸ hM)
          (hKEq ▸ hC) (hKEq ▸ hT) (hKEq ▸ hE) (hKEq ▸ hCl)
    | n + 9 =>
      have hRej := unknownOpcodeRejects_proved c pid ms sg ix S.bounds (Or.inr (by omega))
      rw [hRej.1] at hOk
      exact absurd hOk (by decide)
  · have hFalse : incOk c pid ms sg ix = false := Bool.eq_false_iff.mpr hOk
    rw [incOk_false_runInc hFalse]
    exact ⟨chks, hSt⟩

/-! ### Public Theorems: `PoolScoreLedger` and `Op3ClaimEpochForwardFromLedger` -/

theorem poolScoreLedger_proved : PoolScoreLedger :=
  ⟨fun _ _ _ _ _ _ _ _ hNeSys S hLive hLen hTag hOk hNoPool hNoChk =>
      poolScoreLedger_init hNeSys S hLive hLen hTag hOk hNoPool hNoChk,
   fun _ _ _ _ _ _ _ _ hSt hLe => poolScoreLedger_slot hSt hLe,
   fun _ _ _ _ _ _ _ _ _ _ hSt S hLive => poolScoreLedger_step hSt S hLive,
   fun _ _ _ _ _ _ _ _ hSt hO hSz hM hC hT hE hCl hPos =>
      poolScoreLedger_discharge hSt hO hSz hM hC hT hE hCl hPos⟩

theorem op3_claimEpochForwardFromLedger_proved : Op3ClaimEpochForwardFromLedger := by
  intro c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix chks
    ms c0 p0 k0 m0 d0 payout hSt S hLive
    hIx hTag hPoolWr hChkWr hChkOwn hChkSz hChkMag hOwnSg hTokKey hKCfg hKOwn hCMint
    hMulOv hOpenOv hSlotGe hKEp hKCl0 hKPos hSPos hCapPos hCapLe hMintWr hDestWr
    hMOwn hMSz hMEx hDOwn hDSz hDEx hMInit hMOpt hMAuth hDState hDMint hPda hOff hSupOv hDestOv
  have hCapBound := poolScoreLedger_discharge hSt hChkOwn hChkSz hChkMag hKCfg rfl hKEp hKCl0 hSPos
  have hPayLt : (chkOf c chk.key).epochScore.toNat * (poolOf c pool.key).epochMintCap.toNat /
      (poolOf c pool.key).totalScore.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left ..) hCapBound)
      (poolOf c pool.key).epochMintCap.toNat_lt
  exact op3_claimEpochForward_proved c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix
    S hLive hIx hTag hSt.2.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1
    hSt.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2.1 hPoolWr
    hChkOwn hChkSz hChkMag hChkWr hOwnSg hTokKey
    hSt.2.2.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2.2.2.1 hKCfg hKOwn hCMint
    hMulOv hOpenOv hSlotGe hKEp hKCl0 hKPos hSPos hCapPos hCapLe hPayLt hCapBound
    hMintWr hDestWr hMOwn hMSz hMEx hDOwn hDSz hDEx hMInit hMOpt hMAuth hDState hDMint
    hPda hOff hSupOv hDestOv

end Percolator.Incentives.Proofs
