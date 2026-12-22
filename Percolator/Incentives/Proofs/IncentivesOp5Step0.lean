import Percolator.Incentives.Proofs.IncentivesOp5Alloc

/-!
# Percolator.Incentives.Proofs.IncentivesOp5Step0

Constructive forward proof for Step 0 of `Op5AllocRecordNV`:
`CPI.systemTransfer sysProg payer record lam mid = .ok () t0` via
`CpiScratchBudget.marshal_metasFirst_within` + `CpiMarshalForward.of_wire_forward` +
`defaultCpiHandler_systemTransfer_succeeds`, plus shared `op5_rec_cons` for Steps 1 & 2.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiStaging
open LeanSVM.Verify.ConstructiveTokenOpsAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiCommitAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

private theorem marshal2_fields {p1 p2 p3 pk mp nm dp dl : Ptr} {a0 a1 : AccountView}
    {w0 sg0 w1 sg1 : UInt8} {s sM sI u : SvmState}
    (hM : writeMetasList p1 [(a0, w0, sg0), (a1, w1, sg1)] s = .ok () sM)
    (hI : writeInfosList p2 [a0, a1] sM = .ok () sI)
    (hX : CPI.writeInstruction p3 pk mp nm dp dl sI = .ok () u) :
    u.cpiBaselineMem = s.cpiBaselineMem ∧ u.linkedCalleeProgs = s.linkedCalleeProgs := by
  simp only [writeMetasList, CPI.writeMeta, storeU64, storeU8, rawStoreU64, rawStoreU8,
    Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hM
  cases hM
  simp only [writeInfosList, CPI.writeAccountInfo, storeU64, storeU8,
    rawStoreU64, rawLoadU8, rawStoreU8,
    Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hI
  cases hI
  simp only [CPI.writeInstruction, storeU64, rawStoreU64, Bind.bind, SolanaM.bind] at hX
  cases hX
  exact ⟨rfl, rfl⟩

private theorem sc_step_pre0 {b0 sp lam : Ptr} {mid s0a : SvmState}
    (hSc : CpiScratchFrame b0 sp mid s0a)
    (h184 : b0.toNat ≤ (b0 + 184 + 0).toNat ∧ (b0 + 184 + 0).toNat + 4 ≤ sp.toNat)
    (h188 : b0.toNat ≤ (b0 + 184 + 4).toNat ∧ (b0 + 184 + 4).toNat + 8 ≤ sp.toNat) :
    CpiScratchFrame b0 sp mid
      ((s0a.writeU32 (b0 + 184 + 0) 2).writeU64 (b0 + 184 + 4) lam) :=
  CpiScratchFrame.step_storeU64
    (CpiScratchFrame.step_storeU32 hSc h184 rfl)
    h188 rfl

private theorem op5_step0_reads {b0 lam : Ptr} {s0a u0 : SvmState}
    (hb0Hi : b0.toNat + 200 < 2 ^ 64)
    (hOut0 : ∀ x, inSpanNat (b0 + 184) 16 x →
      u0.mem x = ((s0a.writeU32 (b0 + 184 + 0) 2).writeU64 (b0 + 184 + 4) lam).mem x) :
    memReadU32 u0.mem (b0 + 184) = 2 ∧ memReadU64 u0.mem (b0 + 184 + 4) = lam := by
  have h184 : (184 : UInt64).toNat = 184 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hB184 : (b0 + 184).toNat = b0.toNat + 184 := u64_add_toNat_noWrap (by omega)
  have hB188 : (b0 + 184 + 4).toNat = b0.toNat + 188 := by
    rw [u64_add_toNat_noWrap (by omega), hB184, h4]
  let sb := (s0a.writeU32 (b0 + 184 + 0) 2).writeU64 (b0 + 184 + 4) lam
  have hOp : memReadU32 u0.mem (b0 + 184) = 2 := by
    have hEq : u0.readU32 (b0 + 184) = sb.readU32 (b0 + 184) :=
      readU32_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h4n : (4 : UInt64).toNat = 4 := rfl
        exact hOut0 x ⟨hx.1, by omega⟩
    have hSb : sb.readU32 (b0 + 184) = (s0a.writeU32 (b0 + 184 + 0) 2).readU32 (b0 + 184) :=
      readU32_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h4n : (4 : UInt64).toNat = 4 := rfl
        have h8n : (8 : UInt64).toNat = 8 := rfl
        exact mem_writeU64_outside_span _ (b0 + 184 + 4) x lam (by omega) (fun hIn => by
          unfold inSpan at hIn
          omega)
    have hW : (s0a.writeU32 (b0 + 184 + 0) 2).readU32 (b0 + 184) = 2 := by
      rw [u64_add_0]
      exact readU32_writeU32_same s0a (b0 + 184) 2
    exact hEq.trans (hSb.trans hW)
  have hAmt : memReadU64 u0.mem (b0 + 184 + 4) = lam := by
    have hEq : u0.readU64 (b0 + 184 + 4) = sb.readU64 (b0 + 184 + 4) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h8n : (8 : UInt64).toNat = 8 := rfl
        exact hOut0 x ⟨by omega, by omega⟩
    exact hEq.trans (readU64_writeU64_same' _ (b0 + 184 + 4) lam)
  exact ⟨hOp, hAmt⟩

private theorem sysTransfer_compose {sysProg payer record : AccountView} {lam b0 : Ptr}
    {mid s0a s0M s0I u0 t0 : SvmState}
    (hAlloc : stackAlloc 200 mid = .ok b0 s0a)
    (hM : writeMetasList (b0 + 40) [(payer, 1, 1), (record, 1, 0)]
      ((s0a.writeU32 (b0 + 184 + 0) 2).writeU64 (b0 + 184 + 4) lam) = .ok () s0M)
    (hI : writeInfosList (b0 + 72) [payer, record] s0M = .ok () s0I)
    (hX : CPI.writeInstruction b0 (AccountView.keyPtr sysProg) (b0 + 40) 2 (b0 + 184) 12 s0I =
      .ok () u0)
    (hCall : (do let rc ← sysInvokeSignedC b0 (b0 + 72) 2 0 0
                 SolanaM.require (rc == 0) rc) u0 = .ok () t0) :
    CPI.systemTransfer sysProg payer record lam mid = .ok () t0 := by
  let s0b := (s0a.writeU32 (b0 + 184 + 0) 2).writeU64 (b0 + 184 + 4) lam
  have h1 : storeU32 (b0 + 184) 0 2 s0a = .ok () (s0a.writeU32 (b0 + 184 + 0) 2) := rfl
  have h2 : storeU64 (b0 + 184) 4 lam (s0a.writeU32 (b0 + 184 + 0) 2) = .ok () s0b := rfl
  have hM' : (do CPI.writeMeta (b0 + 40) payer 1 1
                 CPI.writeMeta (b0 + 40 + 16) record 1 0) s0b = .ok () s0M := by
    simp only [writeMetasList, bind_ok_iff, pure_ok_iff] at hM
    obtain ⟨_, sA, hA, _, sB, hB, _, rfl⟩ := hM
    exact (bind_ok_iff ..).mpr ⟨(), sA, hA, hB⟩
  have hI' : (do CPI.writeAccountInfo (b0 + 72) payer
                 CPI.writeAccountInfo (b0 + 72 + 56) record) s0M = .ok () s0I := by
    simp only [writeInfosList, bind_ok_iff, pure_ok_iff] at hI
    obtain ⟨_, sA, hA, _, sB, hB, _, rfl⟩ := hI
    exact (bind_ok_iff ..).mpr ⟨(), sA, hA, hB⟩
  unfold CPI.systemTransfer
  rw [bind_ok hAlloc, bind_ok h1, bind_ok h2]
  obtain ⟨_, sA, hA, hB⟩ := (bind_ok_iff ..).mp hM'
  obtain ⟨_, sC, hC, hD⟩ := (bind_ok_iff ..).mp hI'
  rw [bind_ok hA, bind_ok hB, bind_ok hC, bind_ok hD, bind_ok hX]
  exact hCall

theorem op5_rec_cons
    {c : Chain} {pid payerKey recKey : Pubkey} {ixGood : ByteArray} {t : SvmState}
    (hS1 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixGood pid)
    (hRecExec : (c.acctOrEmpty recKey).executable = false)
    (hTOrig : t.callerSlotOrigDataLens =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotOrigDataLens)
    (hTNum : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat + 8 →
      t.mem x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x)
    (hTSlot0 : ∀ x, inSpanNat
      (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 0) 72 x →
      t.mem x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x)
    (hTSlot1 : ∀ x, inSpanNat
      (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1) 72 x →
      t.mem x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x) :
    AgaveAuto.CallerSlotConsistent t
      (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1) true := by
  let ms := op5Ms payerKey recKey
  let specs := txAccSpecs c ms [payerKey]
  let s0 := serializeTx c ms [payerKey] ixGood pid
  let payer := accPtr ACC_MEM_LO specs 0
  let record := accPtr ACC_MEM_LO specs 1
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h0Lt : 0 < ms.length := by simp [ms, op5Ms]
  have h1Lt : 1 < ms.length := by simp [ms, op5Ms]
  have hI0 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 0) h0Lt
    (nonDup_of_local hS1 (j := 0) h0Lt)
  have hI1 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 1) h1Lt
    (nonDup_of_local hS1 (j := 1) h1Lt)
  have h0_1 : ACC_MEM_LO.toNat ≤ payer.toNat := hI0.1
  have h0_2 : payer.toNat + 88 + (c.acctOrEmpty payerKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI0.2.1
  have h1_1 : ACC_MEM_LO.toNat ≤ record.toNat := hI1.1
  have h1_2 : record.toNat + 88 + (c.acctOrEmpty recKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI1.2.1
  have hkp0 : (AccountView.keyPtr payer).toNat = payer.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 0) h0Lt (nonDup_of_local hS1 (j := 0) h0Lt)
  have hkp1 : (AccountView.keyPtr record).toNat = record.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 1) h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have hR80 : (record + ABI.accDataLenOffset).toNat = record.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80Off]
  have hv0 := hS1.bounds.valid_input pid
  have hLen0 : 0 < specs.length := by
    have hL := txAccSpecs_length c ms [payerKey]
    have hML : ms.length = 3 := rfl
    dsimp only [specs]
    omega
  have hLen1 : 1 < specs.length := by
    have hL := txAccSpecs_length c ms [payerKey]
    have hML : ms.length = 3 := rfl
    dsimp only [specs]
    omega
  have hNumEq : memReadU64 t.mem ACC_MEM_LO = 3 := by
    have hNW : ACC_MEM_LO.toNat + 8 ≤ 2 ^ 64 := by decide
    have hEq : t.readU64 ACC_MEM_LO = s0.readU64 ACC_MEM_LO :=
      readU64_eq_of_memEqRange hNW fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        exact hTNum x hx.1 (by omega)
    exact hEq.trans hv0.numAccsEq
  have hP0Eq : ACC_MEM_LO + 8 = payer := by
    unfold payer accPtr
    have hZ : accOffsetNat specs 0 = 0 := by
      cases specs with
      | nil => rfl
      | cons _ _ => rfl
    rw [hZ, show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
  have hSlot0 := hv0.slotsValid 0 hLen0
  unfold ValidAccSlot at hSlot0
  rw [nonDup_of_local hS1 (j := 0) h0Lt] at hSlot0
  simp only [Bool.false_eq_true, ↓reduceIte] at hSlot0
  have hSlot1 := hv0.slotsValid 1 hLen1
  unfold ValidAccSlot at hSlot1
  rw [nonDup_of_local hS1 (j := 1) h1Lt] at hSlot1
  simp only [Bool.false_eq_true, ↓reduceIte] at hSlot1
  have hOrig0 : t.callerSlotOrigDataLens payer =
      some (UInt64.ofNat (c.acctOrEmpty payerKey).data.size) := by
    rw [hTOrig]
    have hO := hv0.origDataLensOfSpecs_accPtr (k := 0) hLen0 (nonDup_of_local hS1 (j := 0) h0Lt)
    change origDataLensOfSpecs ACC_MEM_LO specs payer = _
    rw [hO]
    rfl
  have hNext0 : payer + ((UInt64.ofNat (c.acctOrEmpty payerKey).data.size +
      ABI.accStrideRoundAdd) &&& ABI.align8Mask) = record := by
    have hNC := hv0.nextCursor_at (k := 0) hLen0
    unfold AccountView.nextCursor at hNC
    simp only [bind_ok_iff, rawLoadU8_ok_iff] at hNC
    obtain ⟨dup, _, ⟨hDup, rfl⟩, hIf⟩ := hNC
    rw [hDup, hSlot0.1, beq_self_eq_true] at hIf
    simp only [↓reduceIte, bind_ok_iff, rawLoadU64_ok_iff, pure_ok_iff] at hIf
    obtain ⟨dl, _, ⟨hDl, rfl⟩, hRet, _⟩ := hIf
    have hDlEq : dl = UInt64.ofNat (c.acctOrEmpty payerKey).data.size := by
      have hL := slot_dataLen_toNat hS1 (j := 0) h0Lt
      have hSz : (c.acctOrEmpty payerKey).data.size < 2 ^ 64 := by
        have hB := hS1.bounds.2.1 ⟨payerKey, true⟩ (by simp [op5Ms])
        omega
      rw [hDl]
      exact UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSz]
        exact hL)
    rw [← hDlEq]
    exact hRet.symm
  have hNe01 : payerKey ≠ recKey := by
    have hNd := hS1.keys
    simp only [op5Ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
    exact hNd.1.1
  have hStepRec (m : Ptr → UInt8) (hm : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → m x = t.mem x) :
      (decodeCpiCallerSlots m t.callerSlotOrigDataLens).find?
        (fun cs => memEq32 m cs.info.keyPtr (AccountView.keyPtr record)) =
      some ⟨⟨record + 64, AccountView.keyPtr record, record + ABI.accLamportsOffset,
        memReadU64 t.mem (record + ABI.accDataLenOffset), AccountView.dataPtr record,
        AccountView.ownerPtr record,
        t.mem (record + ABI.accIsSignerOffset) != 0, t.mem (record + ABI.accIsWritableOffset) != 0⟩,
        t.mem (record + ABI.accIsExecutableOffset) != 0⟩ := by
    have hN : memReadU64 m ACC_MEM_LO = 3 := by
      refine (CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hm _ ?_).trans hNumEq
      have hKVal : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), hKVal]
      omega
    have hM0 : m payer = ABI.nonDupMarker :=
      (hm payer (by omega)).trans ((hTSlot0 payer ⟨Nat.le_refl _, by
        change payer.toNat < payer.toNat + 72
        omega⟩).trans hSlot0.1)
    have hM1 : m record = ABI.nonDupMarker :=
      (hm record (by omega)).trans ((hTSlot1 record ⟨Nat.le_refl _, by
        change record.toNat < record.toNat + 72
        omega⟩).trans hSlot1.1)
    have hK0 : memReadPubkey m (AccountView.keyPtr payer) = payerKey := by
      have hNW0 : (AccountView.keyPtr payer).toNat + 32 ≤ 2 ^ 64 := by
        rw [hkp0]
        omega
      have hEq : readPubkey { s0 with mem := m } (AccountView.keyPtr payer) =
          readPubkey s0 (AccountView.keyPtr payer) :=
        readPubkey_eq_of_memEqRange hNW0 fun x hx => by
          unfold inSpan at hx
          rw [hkp0] at hx
          have h32 : (32 : UInt64).toNat = 32 := rfl
          exact (hm x (by omega)).trans (hTSlot0 x ⟨by
            change payer.toNat ≤ x.toNat
            omega, by
            change x.toNat < payer.toNat + 72
            omega⟩)
      exact hEq.trans hI0.2.2.2.1
    have hK1 : memReadPubkey m (AccountView.keyPtr record) = recKey := by
      have hNW1 : (AccountView.keyPtr record).toNat + 32 ≤ 2 ^ 64 := by
        rw [hkp1]
        omega
      have hEq : readPubkey { s0 with mem := m } (AccountView.keyPtr record) =
          readPubkey s0 (AccountView.keyPtr record) :=
        readPubkey_eq_of_memEqRange hNW1 fun x hx => by
          unfold inSpan at hx
          rw [hkp1] at hx
          have h32 : (32 : UInt64).toNat = 32 := rfl
          exact (hm x (by omega)).trans (hTSlot1 x ⟨by
            change record.toNat ≤ x.toNat
            omega, by
            change x.toNat < record.toNat + 72
            omega⟩)
      exact hEq.trans hI1.2.2.2.1
    have hKeyNe : memEq32 m (payer + ABI.accKeyOffset) (AccountView.keyPtr record) = false := by
      cases hB : memEq32 m (payer + ABI.accKeyOffset) (AccountView.keyPtr record) with
      | false => rfl
      | true =>
        have hEq := (memEq32_iff_memReadPubkey m (AccountView.keyPtr payer)
          (AccountView.keyPtr record)).mp hB
        rw [hK0, hK1] at hEq
        exact False.elim (hNe01 hEq)
    have hKeyEq : memEq32 m (record + ABI.accKeyOffset) (AccountView.keyPtr record) = true :=
      memEq32_self m (AccountView.keyPtr record)
    have hDlEqM : memReadU64 m (record + ABI.accDataLenOffset) =
        memReadU64 t.mem (record + ABI.accDataLenOffset) :=
      CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hm _ (by
        have hKVal : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), hR80, hKVal]
        omega)
    have h1Off : ABI.accIsSignerOffset.toNat = 1 := rfl
    have h2Off : ABI.accIsWritableOffset.toNat = 2 := rfl
    have h3Off : ABI.accIsExecutableOffset.toNat = 3 := rfl
    have hSigEqM : m (record + ABI.accIsSignerOffset) = t.mem (record + ABI.accIsSignerOffset) :=
      hm _ (by
        rw [u64_add_toNat_noWrap (by omega), h1Off]
        omega)
    have hWrtEqM : m (record + ABI.accIsWritableOffset) = t.mem (record + ABI.accIsWritableOffset) :=
      hm _ (by
        rw [u64_add_toNat_noWrap (by omega), h2Off]
        omega)
    have hExeEqM : m (record + ABI.accIsExecutableOffset) =
        t.mem (record + ABI.accIsExecutableOffset) :=
      hm _ (by
        rw [u64_add_toNat_noWrap (by omega), h3Off]
        omega)
    unfold decodeCpiCallerSlots
    rw [hN, hP0Eq]
    simp only [show ((3 : UInt64) == 0) = false by decide,
      show decide ((3 : UInt64) > 255) = false by decide, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, show (3 : UInt64).toNat = 3 from rfl]
    unfold decodeCpiCallerSlotsLoop
    rw [hM0, beq_self_eq_true]
    simp only [↓reduceIte, hOrig0, Option.getD_some, hNext0]
    unfold decodeCpiCallerSlotsLoop
    rw [hM1, beq_self_eq_true]
    simp only [↓reduceIte, List.find?_cons]
    rw [hKeyNe, hKeyEq, hDlEqM, hSigEqM, hWrtEqM, hExeEqM]
    rfl
  refine Or.inr ⟨_, hStepRec t.mem (fun _ _ => rfl), ?_, rfl, rfl, hStepRec⟩
  have hSpec1 := txAccSpecs_nonDup_fields c ms [payerKey] (j := 1) h1Lt
    (nonDup_of_local hS1 (j := 1) h1Lt)
  have h3 : ABI.accIsExecutableOffset.toNat = 3 := rfl
  have hO3 : (record + ABI.accIsExecutableOffset).toNat = record.toNat + 3 := by
    rw [u64_add_toNat_noWrap (by omega), h3]
  have hE0 : t.mem (record + ABI.accIsExecutableOffset) = 0 := by
    refine (hTSlot1 _ ⟨by
      change record.toNat ≤ _
      omega, by
      change (record + ABI.accIsExecutableOffset).toNat < record.toNat + 72
      omega⟩).trans (hSlot1.2.2.2.1.trans ?_)
    rw [hSpec1.2.2.2.2.2.1]
    simp [ms, op5Ms, hRecExec]
  simp [hE0]

private theorem op5_step0_prop_lens {b0 payer record : Ptr} {u0 : SvmState} {oldPay oldRec lam : UInt64}
    (hb0Le : b0.toNat + 200 ≤ STACK_MEM_HI.toNat)
    (hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat)
    (hPayLo : ACC_MEM_LO.toNat ≤ payer.toNat)
    (hPayHi : payer.toNat + 88 < 2 ^ 64)
    (hRecLo : ACC_MEM_LO.toNat ≤ record.toNat)
    (hRecHi : record.toNat + 88 < 2 ^ 64)
    (hDisj : payer.toNat + 88 ≤ record.toNat ∨ record.toNat + 88 ≤ payer.toNat) :
    let prop0 := memWriteU64 (memWriteU64 u0.mem (payer + ABI.accLamportsOffset) (oldPay - lam))
      (record + ABI.accLamportsOffset) (oldRec + lam)
    (∀ x, x.toNat < ACC_MEM_LO.toNat → prop0 x = u0.mem x) ∧
    (∀ x, inSpan (payer + ABI.accDataLenOffset) 8 x → prop0 x = u0.mem x) ∧
    (∀ x, inSpan (record + ABI.accDataLenOffset) 8 x → prop0 x = u0.mem x) ∧
    (∀ x, ¬ inSpan (payer + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (record + ABI.accLamportsOffset) 8 x → prop0 x = u0.mem x) := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP72 : (payer + ABI.accLamportsOffset).toNat = payer.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hR72 : (record + ABI.accLamportsOffset).toNat = record.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hP80 : (payer + ABI.accDataLenOffset).toNat = payer.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hR80 : (record + ABI.accDataLenOffset).toNat = record.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hOut : ∀ x, ¬ inSpan (payer + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (record + ABI.accLamportsOffset) 8 x →
      memWriteU64 (memWriteU64 u0.mem (payer + ABI.accLamportsOffset) (oldPay - lam))
        (record + ABI.accLamportsOffset) (oldRec + lam) x = u0.mem x := by
    intro x hNP hNR
    rw [memWriteU64_outside _ _ _ _ (by omega) hNR, memWriteU64_outside _ _ _ _ (by omega) hNP]
  refine ⟨fun x hx => hOut x (fun h => by
      unfold inSpan at h
      omega)
      (fun h => by
      unfold inSpan at h
      omega),
    fun x hx => hOut x (fun h => by
      unfold inSpan at hx h
      omega)
      (fun h => by
      unfold inSpan at hx h
      rcases hDisj with hlt | hgt
      · omega
      · omega),
    fun x hx => hOut x (fun h => by
      unfold inSpan at hx h
      rcases hDisj with hlt | hgt
      · omega
      · omega)
      (fun h => by
      unfold inSpan at hx h
      omega),
    hOut⟩

private theorem cpiTotalDataIncrease_eq_zero {origMem propMem : UInt64 → UInt8} {inv : CpiInvocation} :
    ∀ {infos : List CpiAccountInfo},
      (∀ info ∈ infos, memReadU64 propMem (info.infoPtr + 16) = info.dataLen) →
      cpiTotalDataIncrease origMem propMem inv infos = 0
  | [], _ => rfl
  | info :: rest, h => by
    unfold cpiTotalDataIncrease
    have hEq := h info (List.mem_cons_self ..)
    have hRest := cpiTotalDataIncrease_eq_zero (origMem := origMem) (inv := inv)
      (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [hEq, hRest]
    have hNotGt : ¬ (info.dataLen > info.dataLen) := fun hLt =>
      Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hLt)
    dsimp only
    split
    · rfl
    · rw [UInt64.add_zero]

private theorem sysInvoke0_meta_zero {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {u t : SvmState}
    (hBase : u.cpiBaselineMem = none) (hTx0 : u.txDataAllocated = 0)
    (hInc0 :
      let inv := decodeCpiInvocation u.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        u.callerProgramId u.txDataAllocated u.callerSlotPrivileges
        u.slot u.epochStartTimestamp u.epoch u.leaderScheduleEpoch u.unixTimestamp u.rent
        u.callerSlotOrigDataLens
      cpiTotalDataIncrease u.mem (u.cpiHandler u.mem inv).2 inv (cpiActiveInfos u.mem inv) = 0)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen u = .ok 0 t) :
    t.stackSp = u.stackSp ∧ t.cpiHandler = u.cpiHandler ∧
    t.callerProgramId = u.callerProgramId ∧
    t.txDataAllocated = 0 ∧
    t.callerSlotPrivileges = u.callerSlotPrivileges ∧
    t.callerSlotOrigDataLens = u.callerSlotOrigDataLens ∧
    t.cpiBaselineMem = none ∧
    t.linkedCalleeProgs = u.linkedCalleeProgs := by
  unfold sysInvokeSignedC at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h
                refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, by simp [hBase], rfl⟩
                change u.txDataAllocated + _ = 0
                rw [hInc0, hTx0]
                rfl

theorem op5_step_transfer
    {c : Chain} {pid payerKey recKey : Pubkey} {ixGood : ByteArray} {mid : SvmState} {lam : UInt64}
    (hS1 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixGood pid)
    (hPayOwn : (c.acctOrEmpty payerKey).owner = systemProgId)
    (hPayData : (c.acctOrEmpty payerKey).data = ByteArray.empty)
    (hPayExec : (c.acctOrEmpty payerKey).executable = false)
    (hRecData : (c.acctOrEmpty recKey).data = ByteArray.empty)
    (hRecExec : (c.acctOrEmpty recKey).executable = false)
    (hBal : lam.toNat ≤ (c.acctOrEmpty payerKey).lamports.toNat)
    (hNoOv : (c.acctOrEmpty recKey).lamports.toNat + lam.toNat < 2 ^ 64)
    (hMidSp : mid.stackSp = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).stackSp - 104)
    (hMidCfg : CfgKept (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid) mid)
    (hMidCpi : mid.cpiHandler = defaultCpiHandler)
    (hMidCP : mid.callerProgramId =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerProgramId)
    (hMidTx : mid.txDataAllocated = 0)
    (hMidPriv : mid.callerSlotPrivileges =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotPrivileges)
    (hMidOrig : mid.callerSlotOrigDataLens =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotOrigDataLens)
    (hMidAbove : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      mid.mem x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x) :
    let ms := op5Ms payerKey recKey
    let specs := txAccSpecs c ms [payerKey]
    let s0 := serializeTx c ms [payerKey] ixGood pid
    let payer := accPtr ACC_MEM_LO specs 0
    let record := accPtr ACC_MEM_LO specs 1
    let sysProg := accPtr ACC_MEM_LO specs 2
    let buf := s0.stackSp - 104
    ∃ t0, CPI.systemTransfer sysProg payer record lam mid = .ok () t0 ∧
      t0.stackSp = buf - 200 ∧ t0.cpiHandler = defaultCpiHandler ∧
      t0.callerProgramId = s0.callerProgramId ∧
      t0.txDataAllocated = 0 ∧
      t0.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      t0.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
      t0.cpiBaselineMem = none ∧ t0.linkedCalleeProgs = [] ∧
      (∀ x, inSpanNat buf 72 x → t0.mem x = mid.mem x) ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (payer + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (record + ABI.accLamportsOffset) 8 x → t0.mem x = s0.mem x) := by
  let ms := op5Ms payerKey recKey
  let specs := txAccSpecs c ms [payerKey]
  let s0 := serializeTx c ms [payerKey] ixGood pid
  let payer := accPtr ACC_MEM_LO specs 0
  let record := accPtr ACC_MEM_LO specs 1
  let sysProg := accPtr ACC_MEM_LO specs 2
  let buf := s0.stackSp - 104
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackBig : 712 ≤ STACK_MEM_HI.toNat := by decide
  have hlt := STACK_MEM_HI.toNat_lt
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h40Off : ABI.accOwnerOffset.toNat = 40 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have h32Off : (32 : UInt64).toNat = 32 := rfl
  have hBufNat : buf.toNat = STACK_MEM_HI.toNat - 104 := by
    dsimp only [buf]
    rw [hSp0]
    exact u64_sub_toNat_noWrap (by omega)
  have h0Lt : 0 < ms.length := by simp [ms, op5Ms]
  have h1Lt : 1 < ms.length := by simp [ms, op5Ms]
  have h2Lt : 2 < ms.length := by simp [ms, op5Ms]
  have hI0 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 0) h0Lt
    (nonDup_of_local hS1 (j := 0) h0Lt)
  have hI1 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 1) h1Lt
    (nonDup_of_local hS1 (j := 1) h1Lt)
  have hI2 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 2) h2Lt
    (nonDup_of_local hS1 (j := 2) h2Lt)
  have h0_1 : ACC_MEM_LO.toNat ≤ payer.toNat := hI0.1
  have h0_2 : payer.toNat + 88 + (c.acctOrEmpty payerKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI0.2.1
  have h1_1 : ACC_MEM_LO.toNat ≤ record.toNat := hI1.1
  have h1_2 : record.toNat + 88 + (c.acctOrEmpty recKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI1.2.1
  have h2_1 : ACC_MEM_LO.toNat ≤ sysProg.toNat := hI2.1
  have h2_2 : sysProg.toNat + 88 + (c.acctOrEmpty systemProgId).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI2.2.1
  have hkp0 : (AccountView.keyPtr payer).toNat = payer.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 0) h0Lt (nonDup_of_local hS1 (j := 0) h0Lt)
  have hkp1 : (AccountView.keyPtr record).toNat = record.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 1) h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)
  have hkp2 : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 2) h2Lt (nonDup_of_local hS1 (j := 2) h2Lt)
  have hPayWin : AccWindow payer := ⟨by omega, by omega⟩
  have hRecWin : AccWindow record := ⟨by omega, by omega⟩
  have hNe01 : payerKey ≠ recKey := by
    have hNd := hS1.keys
    simp only [op5Ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
    exact hNd.1.1
  have hDisj01 : payer.toNat + 88 ≤ record.toNat ∨ record.toNat + 88 ≤ payer.toNat := by
    have hD := slot_disjoint_ne hS1 (i := 0) (j := 1) h0Lt h1Lt (by decide)
    dsimp only [payer, record, specs, ms] at hD ⊢
    rcases hD with hlt0 | hgt0
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hP72 : (payer + ABI.accLamportsOffset).toNat = payer.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72Off]
  have hR72 : (record + ABI.accLamportsOffset).toNat = record.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72Off]
  have hP80 : (payer + ABI.accDataLenOffset).toNat = payer.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80Off]
  have hR80 : (record + ABI.accDataLenOffset).toNat = record.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80Off]
  have hP40 : (payer + ABI.accOwnerOffset).toNat = payer.toNat + 40 := by
    rw [u64_add_toNat_noWrap (by omega), h40Off]
  let b0 := buf - 200
  have hb0Nat : b0.toNat = buf.toNat - 200 := u64_sub_toNat_noWrap (by omega)
  have hb0Hi : b0.toNat + 200 < 2 ^ 64 := by omega
  have hb0LeStack : b0.toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have hMidSpNat : mid.stackSp.toNat = buf.toNat := congrArg UInt64.toNat hMidSp
  have hMidSpLeStack : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hAdd (k : UInt64) (hk : k.toNat ≤ 200) : (b0 + k).toNat = b0.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hB0_40 : (b0 + 40).toNat = b0.toNat + 40 := hAdd 40 (by decide)
  have hB0_72 : (b0 + 72).toNat = b0.toNat + 72 := hAdd 72 (by decide)
  have hB0_184 : (b0 + 184).toNat = b0.toNat + 184 := hAdd 184 (by decide)
  have hB0_188 : (b0 + 188).toNat = b0.toNat + 188 := hAdd 188 (by decide)
  have hB0EqBuf : b0.toNat + 200 = mid.stackSp.toNat := by omega
  have hBud0 : CpiScratchBudget mid 200 b0 :=
    ⟨⟨by omega, hMidSpLeStack⟩, UInt64.lt_iff_toNat_lt.mpr (by omega), by rw [hMidSp]⟩
  have hAlloc0 := CpiScratchBudget.alloc_frame (s := mid) (reserve := 200) (by decide)
    hBud0.room hBud0.bufNz
  let s0a : SvmState := { mid with stackSp := b0 }
  have hSc0a : CpiScratchFrame b0 mid.stackSp mid s0a := by
    simpa [hMidSp, b0] using hAlloc0.2.2
  have hR184 : b0.toNat ≤ (b0 + 184 + 0).toNat ∧ (b0 + 184 + 0).toNat + 4 ≤ mid.stackSp.toNat := by
    rw [u64_add_0, hB0_184, ← hB0EqBuf]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have hR188 : b0.toNat ≤ (b0 + 184 + 4).toNat ∧ (b0 + 184 + 4).toNat + 8 ≤ mid.stackSp.toNat := by
    rw [u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl, hB0_188, ← hB0EqBuf]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  let s0b := (s0a.writeU32 (b0 + 184 + 0) 2).writeU64 (b0 + 184 + 4) lam
  have hSc0b : CpiScratchFrame b0 mid.stackSp mid s0b := sc_step_pre0 hSc0a hR184 hR188
  let L0 := metasFirstLayout b0 [(payer, 1, 1), (record, 1, 0)] [payer, record] 0 0
  have hFitHi : b0.toNat + 40 + 16 * 2 + 56 * 2 ≤ mid.stackSp.toNat := by
    rw [← hB0EqBuf]
    omega
  have hFit0 : L0.Fits b0 mid.stackSp :=
    CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) hFitHi hMidSpLeStack
      (by
        simp only [List.length_cons, List.length_nil]
        decide)
      (by
        simp only [List.length_cons, List.length_nil]
        decide)
  obtain ⟨s0M, hM0⟩ := writeMetasList_ok L0.entries L0.metasPtr s0b
  obtain ⟨s0I, hI0W⟩ := writeInfosList_ok L0.views L0.infosPtr s0M
  obtain ⟨u0, hX0⟩ := writeInstruction_ok L0.ixPtr (AccountView.keyPtr sysProg) L0.metasPtr
    (UInt64.ofNat L0.entries.length) (b0 + 184) 12 s0I
  have hU0Fields := marshal2_fields hM0 hI0W hX0
  have hBase0 : u0.cpiBaselineMem = none := hU0Fields.1.trans hMidCfg.1
  have hLink0 : u0.linkedCalleeProgs = [] := hU0Fields.2.trans hMidCfg.2.2
  have hWinMem : ∀ a ∈ L0.views, AccWindow a := by
    intro a ha
    simp only [L0, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hPayWin
    · exact hRecWin
  obtain ⟨wire0, hMPtr0, hScU0, hOut0⟩ := hBud0.marshal_metasFirst_within (wAll := 184) (kM := 40)
    (kI := 72) (wM := 32) (wI := 112) sysProg ⟨b0 + 184, 12⟩ hFit0 hSc0b hWinMem
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hM0 hI0W hX0
  have hRunM0 : marshalLayout .metasFirst L0 sysProg ⟨b0 + 184, 12⟩ s0b = .ok () u0 :=
    bind_unit_ok hM0 (bind_unit_ok hI0W hX0)
  have hFlagsM0 := CpiMarshalForward.marshalLayout_metaFlags .metasFirst L0 sysProg ⟨b0 + 184, 12⟩ hFit0
    hWinMem hSc0b (fun e he => by
      simp only [L0, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨Nat.le_refl _, Nat.zero_le _⟩) hRunM0
  have hMLen0 : (L0.call.inv u0).metasLen.toNat = L0.entries.length := by
    have hL := congrArg List.length wire0.metas
    rw [decodeCpiMetas_length] at hL
    simp only [L0, metasFirstLayout, expectedCpiMetasList, List.length_cons, List.length_nil] at hL ⊢
    exact hL
  have hFlags0 : cpiMetaFlagsValid u0.mem (L0.call.inv u0).metasPtr
      (L0.call.inv u0).metasLen.toNat = true := by
    rw [hMPtr0, hMLen0]
    exact hFlagsM0
  obtain ⟨hOp2Raw, hAmtRaw⟩ := op5_step0_reads hb0Hi (fun x hx => by
    apply hOut0 x
    unfold inSpanNat at hx ⊢
    rw [u64_add_0]
    rw [hB0_184] at hx
    omega)
  let info0 := expectedCpiInfo mid (b0 + 72) payer
  let info1 := expectedCpiInfo mid (b0 + 72 + 56) record
  have hSysKeyS0 : readPubkey s0 (AccountView.keyPtr sysProg) = systemProgId := by
    have hK2 := hI2.2.2.2.1
    simp only [ms, op5Ms, List.getElem_cons_succ, List.getElem_cons_zero] at hK2
    exact hK2
  have hSysU : memReadPubkey u0.mem (L0.call.inv u0).progKeyPtr = systemProgId := by
    rw [wire0.programPtr]
    have hEq : readPubkey u0 (AccountView.keyPtr sysProg) =
        readPubkey s0 (AccountView.keyPtr sysProg) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := by omega
        exact (wire0.above x (Nat.le_trans hMidSpLeStack hxS)).trans (hMidAbove x hxS)
    exact hEq.trans hSysKeyS0
  have hProg0 : isSystemProgInv u0.mem (L0.call.inv u0) := by
    unfold isSystemProgInv
    exact (memIsZero32_iff_readPubkey u0 (L0.call.inv u0).progKeyPtr).mpr hSysU
  have hOp2 : memReadU32 u0.mem (L0.call.inv u0).dataPtr = 2 := by
    rw [wire0.dataPtr]
    exact hOp2Raw
  have hAmt : memReadU64 u0.mem ((L0.call.inv u0).dataPtr + 4) = lam := by
    rw [wire0.dataPtr]
    exact hAmtRaw
  have hZ0 : (0 : UInt64).toNat = 0 := rfl
  have hMNz : (L0.call.inv u0).metasPtr ≠ 0 := by
    rw [hMPtr0]
    intro hz
    have h0 := congrArg UInt64.toNat hz
    change (b0 + 40).toNat = (0 : UInt64).toNat at h0
    rw [hB0_40, hZ0] at h0
    exact Nat.ne_of_gt (Nat.add_pos_right _ (by decide)) h0
  have hINz : L0.infosPtr ≠ 0 := by
    intro hz
    have h0 := congrArg UInt64.toNat hz
    change (b0 + 72).toNat = (0 : UInt64).toNat at h0
    rw [hB0_72, hZ0] at h0
    exact Nat.ne_of_gt (Nat.add_pos_right _ (by decide)) h0
  have hMLenEq0 : (L0.call.inv u0).metasLen = 2 := UInt64.toNat_inj.mp hMLen0
  have hMetas0 : decodeCpiMetas u0.mem (L0.call.inv u0).metasPtr
      (L0.call.inv u0).metasLen.toNat =
      [expectedCpiMeta payer 1 1, expectedCpiMeta record 1 0] := wire0.metas
  have hInfos0 : (L0.call.inv u0).infos = [info0, info1] := wire0.infos
  have hU0KeyNe : memEq32 u0.mem (AccountView.keyPtr payer) (AccountView.keyPtr record) = false := by
    cases hB : memEq32 u0.mem (AccountView.keyPtr payer) (AccountView.keyPtr record) with
    | false => rfl
    | true =>
      have hEq := (memEq32_iff_memReadPubkey u0.mem (AccountView.keyPtr payer)
        (AccountView.keyPtr record)).mp hB
      have hK0 : readPubkey u0 (AccountView.keyPtr payer) = payerKey := by
        refine (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          have hxS : STACK_MEM_HI.toNat ≤ x.toNat := by omega
          exact (wire0.above x (Nat.le_trans hMidSpLeStack hxS)).trans (hMidAbove x hxS)).trans hI0.2.2.2.1
      have hK1 : readPubkey u0 (AccountView.keyPtr record) = recKey := by
        refine (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          have hxS : STACK_MEM_HI.toNat ≤ x.toNat := by omega
          exact (wire0.above x (Nat.le_trans hMidSpLeStack hxS)).trans (hMidAbove x hxS)).trans hI1.2.2.2.1
      change readPubkey u0 (AccountView.keyPtr payer) = readPubkey u0 (AccountView.keyPtr record) at hEq
      rw [hK0, hK1] at hEq
      exact False.elim (hNe01 hEq)
  have hRes0 : resolveDefaultCpiInfos u0.mem (L0.call.inv u0) = some [info0, info1] := by
    unfold resolveDefaultCpiInfos
    rw [hMLenEq0]
    simp only [beq_eq_false_iff_ne.mpr hMNz, show decide ((2 : UInt64) > 255) = false by decide,
      hInfos0]
    have hMet0' : decodeCpiMetas u0.mem (L0.call.inv u0).metasPtr (2 : UInt64).toNat =
        [expectedCpiMeta payer 1 1, expectedCpiMeta record 1 0] := by
      rw [← hMLenEq0]
      exact hMetas0
    rw [hMet0']
    simp only [resolveCpiMetaInfos, List.find?, expectedCpiMeta, info0, info1, expectedCpiInfo,
      memEq32_self, hU0KeyNe, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hPaySgMid : SplTokenSpecs.accCallerSigner mid payer = true :=
    (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms [payerKey] ixGood pid
      hS1.bounds hMidPriv h0Lt (nonDup_of_local hS1 (j := 0) h0Lt)).mpr (by
        change payerKey ∈ [payerKey]
        simp)
  have hPayWrMid : SplTokenSpecs.accCallerWritable mid payer = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms [payerKey] ixGood pid
      hS1.bounds hMidPriv h0Lt (nonDup_of_local hS1 (j := 0) h0Lt)).mpr
      (hS1.metaWritable ⟨0, h0Lt⟩ rfl)
  have hRecWrMid : SplTokenSpecs.accCallerWritable mid record = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms [payerKey] ixGood pid
      hS1.bounds hMidPriv h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)).mpr
      (hS1.metaWritable ⟨1, h1Lt⟩ rfl)
  have hPin0 := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := mid) (sPrep := u0)
    (acc := payer) (info := info0) rfl rfl (by omega) (by omega)
    (fun x hx => wire0.above x (Nat.le_trans hMidSpLeStack hx))
  have hPin1 := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := mid) (sPrep := u0)
    (acc := record) (info := info1) rfl rfl (by omega) (by omega)
    (fun x hx => wire0.above x (Nat.le_trans hMidSpLeStack hx))
  have hMet0' : decodeCpiMetas u0.mem (L0.call.inv u0).metasPtr (2 : UInt64).toNat =
      [expectedCpiMeta payer 1 1, expectedCpiMeta record 1 0] := by
    rw [← hMLenEq0]
    exact hMetas0
  have hS0 : cpiCalleeIsSigner u0.mem (L0.call.inv u0) 0 info0 = true := by
    unfold cpiCalleeIsSigner
    have hCP : (cpiCallerPrivileges (L0.call.inv u0).callerSlotPrivileges u0.mem info0).1 = true := by
      change (cpiCallerPrivileges u0.callerSlotPrivileges u0.mem info0).1 = true
      rw [wire0.privileges, hPin0]
      exact hPaySgMid
    rw [hMLenEq0, hMet0', hCP]
    simp only [beq_eq_false_iff_ne.mpr hMNz, show ((2 : UInt64) == 0) = false by decide,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, List.any_cons,
      expectedCpiMeta, info0, expectedCpiInfo, memEq32_self,
      show ((1 : UInt8) != 0) = true by decide, Bool.true_and, Bool.true_or]
  have hW0 : cpiCalleeIsWritable u0.mem (L0.call.inv u0) 0 info0 = true := by
    unfold cpiCalleeIsWritable
    have hCP : (cpiCallerPrivileges (L0.call.inv u0).callerSlotPrivileges u0.mem info0).2 = true := by
      change (cpiCallerPrivileges u0.callerSlotPrivileges u0.mem info0).2 = true
      rw [wire0.privileges, hPin0]
      exact hPayWrMid
    rw [hMLenEq0, hMet0', hCP]
    simp only [Bool.not_true, beq_eq_false_iff_ne.mpr hMNz,
      show ((2 : UInt64) == 0) = false by decide, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_cons_zero, List.any_cons, expectedCpiMeta, info0, expectedCpiInfo,
      memEq32_self, show ((1 : UInt8) != 0) = true by decide, Bool.true_and, Bool.true_or]
  have hW1 : cpiCalleeIsWritable u0.mem (L0.call.inv u0) 1 info1 = true := by
    unfold cpiCalleeIsWritable
    have hCP : (cpiCallerPrivileges (L0.call.inv u0).callerSlotPrivileges u0.mem info1).2 = true := by
      change (cpiCallerPrivileges u0.callerSlotPrivileges u0.mem info1).2 = true
      rw [wire0.privileges, hPin1]
      exact hRecWrMid
    rw [hMLenEq0, hMet0', hCP]
    simp only [Bool.not_true, beq_eq_false_iff_ne.mpr hMNz,
      show ((2 : UInt64) == 0) = false by decide, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.any_cons, expectedCpiMeta, info1,
      expectedCpiInfo, memEq32_self, show ((1 : UInt8) != 0) = true by decide,
      Bool.true_and, Bool.true_or, Bool.or_true]
  have hPayLen0 : info0.dataLen = 0 := by
    change mid.readU64 (payer + ABI.accDataLenOffset) = 0
    have hEq : mid.readU64 (payer + ABI.accDataLenOffset) = s0.readU64 (payer + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hMidAbove x (by omega)
    have hL := slot_dataLen_toNat hS1 (j := 0) h0Lt
    have hZ : (c.acctOrEmpty (op5Ms payerKey recKey)[0].key).data.size = 0 := by
      simp only [op5Ms, List.getElem_cons_zero, hPayData]
      rfl
    rw [hZ] at hL
    exact hEq.trans (UInt64.toNat_inj.mp hL)
  have hPayOwn0 : memIsZero32 u0.mem info0.ownerPtr = true := by
    rw [memIsZero32_iff_readPubkey u0]
    have hOP0 : (AccountView.ownerPtr payer).toNat = payer.toNat + 40 := hP40
    have hEq : readPubkey u0 (AccountView.ownerPtr payer) = readPubkey s0 (AccountView.ownerPtr payer) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := by omega
        exact (wire0.above x (Nat.le_trans hMidSpLeStack hxS)).trans (hMidAbove x hxS)
    have hO0 := hI0.2.2.2.2.1
    simp only [ms, op5Ms, List.getElem_cons_zero] at hO0
    exact hEq.trans (hO0.trans hPayOwn)
  have hDisjLam : spansDisjoint info0.lamportsPtr 8 info1.lamportsPtr 8 := by
    rcases hDisj01 with hlt0 | hgt0
    · exact Or.inl (by
        change (payer + ABI.accLamportsOffset).toNat + (8 : UInt64).toNat ≤ (record + ABI.accLamportsOffset).toNat
        omega)
    · exact Or.inr (by
        change (record + ABI.accLamportsOffset).toNat + (8 : UInt64).toNat ≤ (payer + ABI.accLamportsOffset).toNat
        omega)
  have hPayLamU : memReadU64 u0.mem info0.lamportsPtr = (c.acctOrEmpty payerKey).lamports := by
    have hEq : u0.readU64 (payer + ABI.accLamportsOffset) = s0.readU64 (payer + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := by omega
        exact (wire0.above x (Nat.le_trans hMidSpLeStack hxS)).trans (hMidAbove x hxS)
    have hL0 := hI0.2.2.2.2.2.1
    simp only [ms, op5Ms, List.getElem_cons_zero] at hL0
    exact hEq.trans hL0
  have hRecLamU : memReadU64 u0.mem info1.lamportsPtr = (c.acctOrEmpty recKey).lamports := by
    have hEq : u0.readU64 (record + ABI.accLamportsOffset) = s0.readU64 (record + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := by omega
        exact (wire0.above x (Nat.le_trans hMidSpLeStack hxS)).trans (hMidAbove x hxS)
    have hL1 := hI1.2.2.2.2.2.1
    simp only [ms, op5Ms, List.getElem_cons_succ, List.getElem_cons_zero] at hL1
    exact hEq.trans hL1
  have hDLen12 : (L0.call.inv u0).dataLen ≥ 12 := by
    rw [wire0.dataLen]
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  have hCall0 := defaultCpiHandler_systemTransfer_succeeds u0.mem (L0.call.inv u0) info0 info1 []
    hProg0 hDLen12 hOp2 hRes0 hS0 hW0 hW1 hPayLen0 hPayOwn0 hDisjLam
    (by
      change (payer + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64
      omega)
    (by
      change (record + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64
      omega)
    (by
      rw [hAmt, hPayLamU]
      exact hBal)
    (by
      rw [hAmt, hRecLamU]
      exact hNoOv)
  rw [hAmt, hPayLamU, hRecLamU] at hCall0
  let prop0 := memWriteU64 (memWriteU64 u0.mem (payer + ABI.accLamportsOffset)
    ((c.acctOrEmpty payerKey).lamports - lam)) (record + ABI.accLamportsOffset)
    ((c.acctOrEmpty recKey).lamports + lam)
  obtain ⟨hPropLo, hPropP80, hPropR80, hPropOut⟩ :=
    op5_step0_prop_lens (u0 := u0) (oldPay := (c.acctOrEmpty payerKey).lamports)
      (oldRec := (c.acctOrEmpty recKey).lamports) (lam := lam)
      hb0LeStack hStackLo h0_1 (by omega) h1_1 (by omega) hDisj01
  have hInfo0Lens : memReadU64 prop0 (info0.infoPtr + 16) = memReadU64 u0.mem (info0.infoPtr + 16) ∧
      memReadU64 prop0 (info0.lamportsPtr + 8) = memReadU64 u0.mem (info0.lamportsPtr + 8) := by
    refine ⟨CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hPropLo _ ?_,
      CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hPropP80 _ ?_⟩
    · have h16 : (16 : UInt64).toNat = 16 := rfl
      have hK : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
      have h1 : (b0 + 72 + 16).toNat = b0.toNat + 88 := by
        rw [u64_add_toNat_noWrap (by omega), hB0_72, h16]
      change (b0 + 72 + 16 + UInt64.ofNat k).toNat < ACC_MEM_LO.toNat
      rw [u64_add_toNat_noWrap (by omega), h1, hK]
      omega
    · have hEq : info0.lamportsPtr + 8 = payer + ABI.accDataLenOffset := by
        change payer + ABI.accLamportsOffset + 8 = payer + ABI.accDataLenOffset
        rw [u64_add_assoc]
        rfl
      rw [hEq]
      unfold inSpan
      have hK : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
      have hNW : (payer + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
          (payer + ABI.accDataLenOffset).toNat + k := by
        rw [u64_add_toNat_noWrap (by omega), hK]
      rw [hNW]
      exact ⟨Nat.le_add_right _ _, by omega⟩
  have hInfo1Lens : memReadU64 prop0 (info1.infoPtr + 16) = memReadU64 u0.mem (info1.infoPtr + 16) ∧
      memReadU64 prop0 (info1.lamportsPtr + 8) = memReadU64 u0.mem (info1.lamportsPtr + 8) := by
    refine ⟨CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hPropLo _ ?_,
      CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hPropR80 _ ?_⟩
    · have h56 : (56 : UInt64).toNat = 56 := rfl
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have hK : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
      have h1 : (b0 + 72 + 56).toNat = b0.toNat + 128 := by
        rw [u64_add_toNat_noWrap (by omega), hB0_72, h56]
      have h2 : (b0 + 72 + 56 + 16).toNat = b0.toNat + 144 := by
        rw [u64_add_toNat_noWrap (by omega), h1, h16]
      change (b0 + 72 + 56 + 16 + UInt64.ofNat k).toNat < ACC_MEM_LO.toNat
      rw [u64_add_toNat_noWrap (by omega), h2, hK]
      omega
    · have hEq : info1.lamportsPtr + 8 = record + ABI.accDataLenOffset := by
        change record + ABI.accLamportsOffset + 8 = record + ABI.accDataLenOffset
        rw [u64_add_assoc]
        rfl
      rw [hEq]
      unfold inSpan
      have hK : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
      have hNW : (record + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
          (record + ABI.accDataLenOffset).toNat + k := by
        rw [u64_add_toNat_noWrap (by omega), hK]
      rw [hNW]
      exact ⟨Nat.le_add_right _ _, by omega⟩
  have hRecLen0 : info1.dataLen = 0 := by
    change mid.readU64 (record + ABI.accDataLenOffset) = 0
    have hEq : mid.readU64 (record + ABI.accDataLenOffset) = s0.readU64 (record + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hMidAbove x (by omega)
    have hL := slot_dataLen_toNat hS1 (j := 1) h1Lt
    have hZ : (c.acctOrEmpty (op5Ms payerKey recKey)[1].key).data.size = 0 := by
      simp only [op5Ms, List.getElem_cons_succ, List.getElem_cons_zero, hRecData]
      rfl
    rw [hZ] at hL
    exact hEq.trans (UInt64.toNat_inj.mp hL)
  have hInfo0Dl : memReadU64 u0.mem (info0.infoPtr + 16) = info0.dataLen ∧
      memReadU64 u0.mem (info0.lamportsPtr + 8) = info0.dataLen := by
    refine ⟨?_, ?_⟩
    · have hMem : info0 ∈ decodeCpiInfos u0.mem (b0 + 72) 2 := by
        have hEq : decodeCpiInfos u0.mem (b0 + 72) 2 = [info0, info1] := hInfos0
        rw [hEq]
        exact List.mem_cons_self ..
      exact decodeCpiInfos_dataLen u0.mem 2 (b0 + 72) info0 hMem
    · have hEq : info0.lamportsPtr + 8 = payer + ABI.accDataLenOffset := by
        change payer + ABI.accLamportsOffset + 8 = payer + ABI.accDataLenOffset
        rw [u64_add_assoc]
        rfl
      rw [hEq]
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact wire0.above x (by omega)
  have hInfo1Dl : memReadU64 u0.mem (info1.infoPtr + 16) = info1.dataLen ∧
      memReadU64 u0.mem (info1.lamportsPtr + 8) = info1.dataLen := by
    refine ⟨?_, ?_⟩
    · have hMem : info1 ∈ decodeCpiInfos u0.mem (b0 + 72) 2 := by
        have hEq : decodeCpiInfos u0.mem (b0 + 72) 2 = [info0, info1] := hInfos0
        rw [hEq]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      exact decodeCpiInfos_dataLen u0.mem 2 (b0 + 72) info1 hMem
    · have hEq : info1.lamportsPtr + 8 = record + ABI.accDataLenOffset := by
        change record + ABI.accLamportsOffset + 8 = record + ABI.accDataLenOffset
        rw [u64_add_assoc]
        rfl
      rw [hEq]
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact wire0.above x (by omega)
  have hEnd : (afterAccsPtr ACC_MEM_LO specs).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length :=
    (hS1.bounds.valid_input pid).accPtr_toNat (Nat.le_refl _)
  have hValidMid : ValidSerializedInput mid ACC_MEM_LO specs (UInt64.ofNat ixGood.size) :=
    validInput_of_hdr_kept hS1
      (fun x hx _ => hMidAbove x (by omega))
      (fun j hj x hx _ => hMidAbove x (by
        have hI := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds hj
          (nonDup_of_local hS1 hj)
        have := hI.1
        omega))
      (fun x hx _ => hMidAbove x (by
        dsimp only [specs] at hEnd
        omega))
  have hConsPay : AgaveAuto.CallerSlotConsistent mid payer true :=
    callerSlotConsistent_of_valid hS1 hValidMid hMidOrig (j := 0) h0Lt (fun _ => by
      simp only [op5Ms, List.getElem_cons_zero]
      exact hPayExec)
  have hConsRec : AgaveAuto.CallerSlotConsistent mid record true :=
    callerSlotConsistent_of_valid hS1 hValidMid hMidOrig (j := 1) h1Lt (fun _ => by
      simp only [op5Ms, List.getElem_cons_succ, List.getElem_cons_zero]
      exact hRecExec)
  have hCallerPay : CallerAccount mid payer := by
    have h0 := hS1.callerAccount ⟨0, h0Lt⟩
    refine ⟨h0.1, h0.2.1, ?_⟩
    rw [hMidPriv]
    exact h0.2.2
  have hCallerRec : CallerAccount mid record := by
    have h0 := hS1.callerAccount ⟨1, h1Lt⟩
    refine ⟨h0.1, h0.2.1, ?_⟩
    rw [hMidPriv]
    exact h0.2.2
  have hDL0 : cpiDataLensValid u0.mem prop0 (L0.call.inv u0)
      (cpiActiveInfos u0.mem (L0.call.inv u0)) = true := by
    unfold cpiDataLensValid
    rw [List.all_eq_true]
    intro info hMem
    have hIn := cpiActiveInfos_mem hMem
    rw [hInfos0] at hIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with rfl | rfl
    · dsimp only
      rw [hInfo0Lens.1, hInfo0Lens.2, hInfo0Dl.1, hInfo0Dl.2, hPayLen0]
      split
      · rfl
      · decide
    · dsimp only
      rw [hInfo1Lens.1, hInfo1Lens.2, hInfo1Dl.1, hInfo1Dl.2, hRecLen0]
      split
      · rfl
      · decide
  have hInc0 : cpiTotalDataIncrease u0.mem prop0 (L0.call.inv u0)
      (cpiActiveInfos u0.mem (L0.call.inv u0)) = 0 := by
    apply cpiTotalDataIncrease_eq_zero
    intro info hMem
    have hIn := cpiActiveInfos_mem hMem
    rw [hInfos0] at hIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with rfl | rfl
    · exact hInfo0Lens.1.trans hInfo0Dl.1
    · exact hInfo1Lens.1.trans hInfo1Dl.1
  have hSeeds0 : cpiSignerSeedsValid u0.mem (L0.call.inv u0) = true := by
    unfold cpiSignerSeedsValid
    change (if (0 : UInt64) == 0 then true else _) = true
    rfl
  obtain ⟨t0, hSys0, hSpec0⟩ := CpiMarshalForward.of_wire_forward (reserve := 200) (err := id)
    wire0 hBud0.room.2 hScU0.sp hScU0.slot hScU0.txAlloc hBud0.spBounds hBud0.nz0
    (fun _ hz => hMNz hz) (fun _ hz => hINz hz) hSeeds0 hFlags0 hFit0.metasCount hFit0.viewsCount
    (fun e he => by
      simp only [L0, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hPayWin
      · exact hRecWin)
    hWinMem
    (by
      have hKeyMidNe : accKey mid payer ≠ accKey mid record := by
        intro hEq
        have hKP : accKey mid payer = payerKey :=
          (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
            unfold inSpan at hx
            exact hMidAbove x (by omega)).trans hI0.2.2.2.1
        have hKR : accKey mid record = recKey :=
          (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
            unfold inSpan at hx
            exact hMidAbove x (by omega)).trans hI1.2.2.2.1
        rw [hKP, hKR] at hEq
        exact hNe01 hEq
      simp [L0, metasFirstLayout, hKeyMidNe])
    (fun e he => by
      simp only [L0, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨payer, by simp [L0, metasFirstLayout], rfl, hConsPay, fun _ => hPayWrMid,
          fun _ => Or.inl hPaySgMid⟩
      · exact ⟨record, by simp [L0, metasFirstLayout], rfl, hConsRec, fun _ => hRecWrMid,
          fun hS => by
            dsimp only at hS
            exact absurd hS (by decide)⟩)
    (fun hSome => by
      rw [hBase0] at hSome
      cases hSome)
    (fun _ => ⟨prop0, hDL0, by
      rw [hMidCpi]
      exact hCall0,
      fun hMode => by
        simp [cpiModeOf, hLink0] at hMode
        exact absurd hMode (by decide),
      by
        rw [hMidTx, hInc0]
        decide,
      by
        rw [hMidTx, hInc0]
        decide⟩)
    (fun a ha => by
      simp only [L0, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hCallerPay
      · exact hCallerRec)
  have hAllocEq : stackAlloc 200 mid = .ok b0 s0a := by
    have hA := hAlloc0.1
    have hEqB : mid.stackSp - 200 = b0 := congrArg (· - 200) hMidSp
    rw [hEqB] at hA
    exact hA
  have hFull0 : CPI.systemTransfer sysProg payer record lam mid = .ok () t0 :=
    sysTransfer_compose hAllocEq hM0 hI0W hX0 hSys0
  have hU0Tx0 : u0.txDataAllocated = 0 := hScU0.txAlloc.trans hMidTx
  have hU0Cpi : u0.cpiHandler = defaultCpiHandler := hScU0.handler.trans hMidCpi
  have hPropEq0 : (u0.cpiHandler u0.mem (L0.call.inv u0)).2 = prop0 := by
    rw [hU0Cpi, hCall0]
    rfl
  have hMeta0 := sysInvoke0_meta_zero hBase0 hU0Tx0 (by
    dsimp only
    change cpiTotalDataIncrease u0.mem (u0.cpiHandler u0.mem (L0.call.inv u0)).2
      (L0.call.inv u0) (cpiActiveInfos u0.mem (L0.call.inv u0)) = 0
    rw [hPropEq0]
    exact hInc0) hSpec0.ok.run
  have hPropEq0' : proposal L0.call u0 = prop0 := by
    unfold proposal
    rw [hU0Cpi, hCall0]
    rfl
  refine ⟨t0, hFull0,
    hMeta0.1.trans hScU0.sp,
    hMeta0.2.1.trans hU0Cpi,
    hMeta0.2.2.1.trans (hScU0.caller.trans hMidCP),
    hMeta0.2.2.2.1,
    hMeta0.2.2.2.2.1.trans (wire0.privileges.trans hMidPriv),
    hMeta0.2.2.2.2.2.1.trans (wire0.origDataLens.trans hMidOrig),
    hMeta0.2.2.2.2.2.2.1,
    hMeta0.2.2.2.2.2.2.2.trans hLink0,
    fun x hx => ?_, fun x hx hNP hNR => ?_⟩
  · change inSpanNat buf 72 x at hx
    rw [hSpec0.ok.writeback x, hPropEq0']
    unfold inSpanNat at hx
    split
    · exact (hPropLo x (by omega)).trans (wire0.above x (by omega))
    · exact wire0.above x (by omega)
  · rw [hSpec0.ok.writeback x, hPropEq0']
    split
    · exact (hPropOut x hNP hNR).trans
        ((wire0.above x (by omega)).trans (hMidAbove x hx))
    · exact (wire0.above x (by omega)).trans (hMidAbove x hx)

end Percolator.Incentives.Proofs
