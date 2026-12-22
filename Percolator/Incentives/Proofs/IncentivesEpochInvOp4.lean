import Percolator.Incentives.Proofs.IncentivesEpochInvOps
import Percolator.Incentives.Proofs.IncentivesOp5Custody

/-!
# IncentivesModule — Per-Opcode Preservation Specs for `EpochCapSumInv` (Ops 4 & 5)

Compact pre/post account header, size, magic, field, and frame specifications for
Op 4 (`ApplyGovProposal`) and Op 5 (`AllocRecord`) on real `Percolator.IncentivesModule.dispatch`.
-/

namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

private theorem list_extract3_op4 {α : Type} {l : List α} (h : 3 ≤ l.length) :
    ∃ a b c r, l = a :: b :: c :: r := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, r, rfl⟩

private theorem list_extract4_op4 {α : Type} {l : List α} (h : 4 ≤ l.length) :
    ∃ a b c d r, l = a :: b :: c :: d :: r := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, d, r, rfl⟩

private theorem len_ge_of_parse_op4 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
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

private theorem writesOnly_mono_op4 {s0 s1 : SvmState} {w1 w2 : List (Ptr × UInt64)}
    (h : WritesOnly s0 s1 w1) (hSub : ∀ w ∈ w1, w ∈ w2) : WritesOnly s0 s1 w2 :=
  fun x hx hNot => h x hx fun w hw => hNot w (hSub w hw)

/-! ### Op 4 (`ApplyGovProposal`) -/

private theorem op4_meta {input : Ptr} {s s' : SvmState}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok prop s ∧ AccountView.nextCursor prop s = .ok applied s ∧
      AccountView.nextCursor applied s = .ok target s ∧ 4 ≤ n.toNat ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU32 (AccountView.dataPtr cfg + 0) = INC_CFG_MAGIC ∧
      s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
      s.readU64 (applied + ABI.accDataLenOffset) = AppliedProposal.size ∧
      s.readU8 (applied + ABI.accIsWritableOffset) ≠ 0 ∧
      let p0 := GovProposal.read s (AccountView.dataPtr prop)
      (ApplyGeometry cfg applied target → SpanValid target 88 →
        spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size target 88 →
        (p0.actionKind = 0 →
          s.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
          s.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
          (IncentiveTarget.read s (AccountView.dataPtr target)).magic = 0 ∧
          WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size),
            (AccountView.dataPtr applied, AppliedProposal.size),
            (AccountView.dataPtr target, IncentiveTarget.size)] ∧
          (IncentiveTarget.read s' (AccountView.dataPtr target)).magic = INC_TARGET_MAGIC) ∧
        (p0.actionKind = 1 →
          s.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
          s.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
          (IncentiveTarget.read s (AccountView.dataPtr target)).magic = INC_TARGET_MAGIC ∧
          WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size),
            (AccountView.dataPtr applied, AppliedProposal.size),
            (AccountView.dataPtr target, IncentiveTarget.size)] ∧
          (IncentiveTarget.read s' (AccountView.dataPtr target)).magic = INC_TARGET_MAGIC ∧
          (IncentiveTarget.read s' (AccountView.dataPtr target)).cfg =
            (IncentiveTarget.read s (AccountView.dataPtr target)).cfg) ∧
        (p0.actionKind = 2 →
          WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size),
            (AccountView.dataPtr applied, AppliedProposal.size)])) := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  run_unfolded +split h [handleApplyGovProposal, applyAddTarget, applySetWeight, applyDeadlineSlot,
    promotable, checkRec, checkSized, checkPdaKey]
  rotate_left 3
  cases h
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1,
      hcursor_2, ?_, hreq_2, hreq_3, hreq_4, hreq_9, hreq_7, hreq_5,
      fun ⟨validCfg, validApplied, validTarget, hDC, hDT, hCA⟩ hTHdr hDTH =>
        ⟨fun _ => ?_, fun h1 => absurd (hc.symm.trans h1) (by decide),
          fun h2 => absurd (hc.symm.trans h2) (by decide)⟩⟩
    · rw [← h4]
      exact UInt64.le_iff_toNat_le.mp hreq
    · have hDL : s₈.readU64 (target + ABI.accDataLenOffset) = s.readU64 (target + ABI.accDataLenOffset) := by
        svm_struct_update
      have hWr : s₈.readU8 (target + ABI.accIsWritableOffset) = s.readU8 (target + ABI.accIsWritableOffset) := by
        svm_struct_update
      have hMg : s₈.readU32 (AccountView.dataPtr target + 0) = s.readU32 (AccountView.dataPtr target + 0) := by
        svm_struct_update
      exact ⟨hDL.symm.trans hreq_21, hWr ▸ hreq_19, hMg.symm.trans hreq_22,
        by close_writes_only hframe, by svm_struct_update⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1,
      hcursor_2, ?_, hreq_2, hreq_3, hreq_4, hreq_9, hreq_7, hreq_5,
      fun ⟨validCfg, validApplied, validTarget, hDC, hDT, hCA⟩ hTHdr hDTH =>
        ⟨fun h0 => absurd h0 hc, fun _ => ?_, fun h2 => absurd (hc_1.symm.trans h2) (by decide)⟩⟩
    · rw [← h4]
      exact UInt64.le_iff_toNat_le.mp hreq
    · have hDL : s₇.readU64 (target + ABI.accDataLenOffset) = s.readU64 (target + ABI.accDataLenOffset) := by
        svm_struct_update
      have hWr : s₇.readU8 (target + ABI.accIsWritableOffset) = s.readU8 (target + ABI.accIsWritableOffset) := by
        svm_struct_update
      have hMg : s₇.readU32 (AccountView.dataPtr target + 0) = s.readU32 (AccountView.dataPtr target + 0) := by
        svm_struct_update
      have hWO : WritesOnly s s' [(AccountView.dataPtr v.2.1, IncentiveConfig.size),
          (AccountView.dataPtr applied, AppliedProposal.size),
          (AccountView.dataPtr target, IncentiveTarget.size)] := by close_writes_only hframe
      have hNotLow : ∀ x, inSpan (AccountView.dataPtr target) IncentiveTarget.size x →
          x.toNat < (AccountView.dataPtr target).toNat + 104 → s'.mem x = s.mem x := by
        intro x hx hLt
        apply hframe.mem x
        intro hBad
        rcases hBad with hSt | hw
        · have := validTarget.1
          unfold inSpan at hx
          omega
        · have h8 : (8 : UInt64).toNat = 8 := rfl
          have hActW := validTarget.field_noWrap (off := IncentiveTarget.activeWeightOff) (w := 8) (by decide)
          have hPenW := validTarget.field_noWrap (off := IncentiveTarget.pendingWeightOff) (w := 8) (by decide)
          have hPenA := validTarget.field_noWrap (off := IncentiveTarget.pendingActivateEpochOff) (w := 8) (by decide)
          have hPenP := validTarget.field_noWrap (off := IncentiveTarget.pendingPropIdOff) (w := 8) (by decide)
          have hActO : IncentiveTarget.activeWeightOff.toNat = 104 := rfl
          have hPenWO : IncentiveTarget.pendingWeightOff.toNat = 112 := rfl
          have hPenAO : IncentiveTarget.pendingActivateEpochOff.toNat = 120 := rfl
          have hPenPO : IncentiveTarget.pendingPropIdOff.toNat = 136 := rfl
          rcases hw with ((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w
          · have hIn := inSpan_of_field validApplied (by decide) w
            unfold spansDisjoint at hDT
            unfold inSpan at hx hIn
            omega
          · have hIn := inSpan_of_field validApplied (by decide) w
            unfold spansDisjoint at hDT
            unfold inSpan at hx hIn
            omega
          · have hIn := inSpan_of_field validApplied (by decide) w
            unfold spansDisjoint at hDT
            unfold inSpan at hx hIn
            omega
          · have hIn := inSpan_of_field validApplied (by decide) w
            unfold spansDisjoint at hDT
            unfold inSpan at hx hIn
            omega
          · have hIn := inSpan_of_field validApplied (by decide) w
            unfold spansDisjoint at hDT
            unfold inSpan at hx hIn
            omega
          · unfold SymExec.WSpan at w
            omega
          · unfold SymExec.WSpan at w
            omega
          · unfold SymExec.WSpan at w
            omega
          · unfold SymExec.WSpan at w
            omega
          · have hIn := inSpan_of_field validCfg (by decide) w
            unfold spansDisjoint at hCA
            unfold inSpan at hx hIn
            omega
      have hMagKept : (IncentiveTarget.read s' (AccountView.dataPtr target)).magic = INC_TARGET_MAGIC := by
        have hP := validTarget.field_noWrap (off := IncentiveTarget.magicOff) (w := 4) (by decide)
        have hEq : s'.readU32 (AccountView.dataPtr target + IncentiveTarget.magicOff) =
            s.readU32 (AccountView.dataPtr target + IncentiveTarget.magicOff) :=
          readU32_eq_of_memEqRange hP.2.1 fun x hx =>
            hNotLow x (by
              have h4 : (4 : UInt64).toNat = 4 := rfl
              have hOff : IncentiveTarget.magicOff.toNat = 0 := rfl
              have h144 : IncentiveTarget.size.toNat = 144 := rfl
              unfold inSpan at hx ⊢
              omega) (by
              have h4 : (4 : UInt64).toNat = 4 := rfl
              have hOff : IncentiveTarget.magicOff.toNat = 0 := rfl
              unfold inSpan at hx
              omega)
        exact hEq.trans (hMg.symm.trans hreq_20)
      have hCfgKept : (IncentiveTarget.read s' (AccountView.dataPtr target)).cfg =
          (IncentiveTarget.read s (AccountView.dataPtr target)).cfg := by
        have hP := validTarget.field_noWrap (off := IncentiveTarget.cfgOff) (w := 32) (by decide)
        exact readPubkey_eq_of_memEqRange hP.2.1 fun x hx =>
          hNotLow x (by
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have hOff : IncentiveTarget.cfgOff.toNat = 8 := rfl
            have h144 : IncentiveTarget.size.toNat = 144 := rfl
            unfold inSpan at hx ⊢
            omega) (by
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have hOff : IncentiveTarget.cfgOff.toNat = 8 := rfl
            unfold inSpan at hx
            omega)
      exact ⟨hDL.symm.trans hreq_19, hWr ▸ hreq_21, hMg.symm.trans hreq_20, hWO,
        hMagKept, hCfgKept⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1,
      hcursor_2, ?_, hreq_2, hreq_3, hreq_4, hreq_9, hreq_7, hreq_5,
      fun ⟨validCfg, validApplied, _, _, _, _⟩ _ _ =>
        ⟨fun h0 => absurd h0 hc, fun h1 => absurd h1 hc_1,
          fun _ => by close_writes_only hframe⟩⟩
    rw [← h4]
    exact UInt64.le_iff_toNat_le.mp hreq

theorem op4_epoch_inv_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 4) (hOk : incOk c pid ms sg ix = true) :
    ∃ cfg prop applied target rest, ms = cfg :: prop :: applied :: target :: rest ∧
      let c0 := cfgOf c cfg.key
      let p0 := propOf c prop.key
      let t0 := tgtOf c target.key
      let c' := runInc c pid ms sg ix
      let cfg' := cfgOf c' cfg.key
      let t' := tgtOf c' target.key
      let cur := (c.slot.toNat - c0.genesisSlot.toNat) / c0.epochLenSlots.toNat
      (c.acctOrEmpty cfg.key).owner = pid ∧ (c.acctOrEmpty cfg.key).data.size = 208 ∧
      c0.magic = INC_CFG_MAGIC ∧ (c.acctOrEmpty applied.key).data.size = 80 ∧
      0 < c0.epochLenSlots.toNat ∧ c0.genesisSlot.toNat ≤ c.slot.toNat ∧
      1 ≤ c0.activationDelayEpochs.toNat ∧
      (c'.accts cfg.key).isSome ∧ (c'.acctOrEmpty cfg.key).owner = pid ∧
      (c'.acctOrEmpty cfg.key).data.size = 208 ∧ incFrozenEq c0 cfg' ∧
      (c'.acctOrEmpty applied.key).data.size = 80 ∧
      (p0.actionKind = 0 ∨ p0.actionKind = 1 ∨ p0.actionKind = 2) ∧
      (p0.actionKind = 0 →
        (c.acctOrEmpty target.key).owner = pid ∧ (c.acctOrEmpty target.key).data.size = 144 ∧
        t0.magic = 0 ∧ (c'.accts target.key).isSome ∧ (c'.acctOrEmpty target.key).owner = pid ∧
        (c'.acctOrEmpty target.key).data.size = 144 ∧ t'.magic = INC_TARGET_MAGIC ∧
        t'.cfg = cfg.key ∧ t'.activeWeight = 0 ∧ cur < t'.pendingActivateEpoch.toNat ∧
        cfg'.weightReserve.toNat = c0.weightReserve.toNat + tgtBound t' ∧
        cfg'.weightReserve.toNat ≤ BPS_DEN.toNat) ∧
      (p0.actionKind = 1 →
        (c.acctOrEmpty target.key).owner = pid ∧ (c.acctOrEmpty target.key).data.size = 144 ∧
        t0.magic = INC_TARGET_MAGIC ∧ t0.cfg = cfg.key ∧
        (c'.accts target.key).isSome ∧ (c'.acctOrEmpty target.key).owner = pid ∧
        (c'.acctOrEmpty target.key).data.size = 144 ∧ t'.magic = INC_TARGET_MAGIC ∧
        t'.cfg = cfg.key ∧
        t'.activeWeight = effValue t0.activeWeight t0.pendingWeight t0.pendingActivateEpoch (UInt64.ofNat cur) ∧
        cur < t'.pendingActivateEpoch.toNat ∧ tgtBound t0 ≤ c0.weightReserve.toNat ∧
        cfg'.weightReserve.toNat + tgtBound t0 = c0.weightReserve.toNat + tgtBound t' ∧
        cfg'.weightReserve.toNat ≤ BPS_DEN.toNat) ∧
      (p0.actionKind = 2 →
        cfg'.weightReserve = c0.weightReserve ∧ c'.accts target.key = c.accts target.key) ∧
      (∀ k, k ≠ cfg.key → k ≠ applied.key → k ≠ target.key → c'.accts k = c.accts k) := by
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleApplyGovProposal ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 4) (opcodeInput_of_bounds S.bounds 4 (by omega) hTag)).symm.trans hDisp
  obtain ⟨n, cfgV, ixS, progV, propV, appV, tgtV, hp, hc1, hc2, hc3, hN4,
    hCfgLen, hCfgMagS, hCfgWrS, hPropLen, hAppLen, hAppWrS, hGeom⟩ :=
    op4_meta (sp_ge 249 (by decide)) sp_le hRun
  obtain ⟨hNeq, _⟩ := len_ge_of_parse_op4 S hp
  obtain ⟨cfg, prop, applied, target, rest, rfl⟩ := list_extract4_op4 (hNeq ▸ hN4)
  let ms' := cfg :: prop :: applied :: target :: rest
  change LocalTxSetup c ms' sg ix pid at S
  change IncLive c ms' at hLive
  change handleApplyGovProposal ACC_MEM_LO (serializeTx c ms' sg ix pid) = .ok () post at hRun
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hP := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms']) hc1
  have hA := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms']) (hP ▸ hc2)
  have hT := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms']) (hA ▸ hc3)
  subst hP
  subst hA
  subst hT
  have hOp4 := op4_applyGovProposal_proved.1 c pid cfg prop applied target rest sg ix
    S hLive hLen hTag hOk
  obtain ⟨hCfgOwn, _, _, _, _, _, hDelay1, hEpPos, hGenLe, _, _, _, _, _, hFrz, _,
    hKinds, hOp4K0, hOp4K1, hOp4K2, hFr⟩ := hOp4
  have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
    have h := slot_dataLen_toNat S (j := 0) (by simp [ms'])
    rw [hCfgLen] at h
    exact h.symm
  have hPropSz : (c.acctOrEmpty prop.key).data.size = 144 := by
    have h := slot_dataLen_toNat S (j := 1) (by simp [ms'])
    rw [hPropLen] at h
    exact h.symm
  have hAppSz : (c.acctOrEmpty applied.key).data.size = 80 := by
    have h := slot_dataLen_toNat S (j := 2) (by simp [ms'])
    rw [hAppLen] at h
    exact h.symm
  have hCfgMag : (cfgOf c cfg.key).magic = INC_CFG_MAGIC :=
    (congrArg IncentiveConfig.magic ((bytesMatch_pre S (j := 0) (by simp [ms'])).cfg hCfgSz)).trans hCfgMagS
  have hCfgWr := slot_writable_meta S (j := 0) (by simp [ms']) hCfgWrS
  have hAppWr := slot_writable_meta S (j := 2) (by simp [ms']) hAppWrS
  have hRunEq : runInc c pid ms' sg ix = commitTx c ms' sg post := runInc_of_ok hDisp
  have hSpan0 := slot_spanValid S (j := 0) (by simp [ms']) (sz := IncentiveConfig.size)
    (le_size_add_pad (by decide))
  have hSpan2 := slot_spanValid S (j := 2) (by simp [ms']) (sz := AppliedProposal.size)
    (le_size_add_pad (by decide))
  have hSpan3 := slot_spanValid S (j := 3) (by simp [ms']) (sz := IncentiveTarget.size)
    (le_size_add_pad (by decide))
  have hDisj20 := slot_data_disjoint S (i := 2) (j := 0) (by simp [ms']) (by simp [ms'])
    (by decide) (sz1 := AppliedProposal.size) (sz2 := IncentiveConfig.size)
    (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
  have hDisj23 := slot_data_disjoint S (i := 2) (j := 3) (by simp [ms']) (by simp [ms'])
    (by decide) (sz1 := AppliedProposal.size) (sz2 := IncentiveTarget.size)
    (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
  have hDisj30 := slot_data_disjoint S (i := 3) (j := 0) (by simp [ms']) (by simp [ms'])
    (by decide) (sz1 := IncentiveTarget.size) (sz2 := IncentiveConfig.size)
    (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
  have hI3 := serializeTx_slot_info c ms' sg ix pid S.bounds (j := 3) (by simp [ms'])
    (nonDup_of_local S (j := 3) (by simp [ms']))
  have hTHdr : SpanValid (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3) 88 := by
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h1 := hI3.1
    have h2 := hI3.2.1
    exact ⟨by omega, by omega⟩
  have hDTH : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2))
      AppliedProposal.size (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3) 88 := by
    have hDP2 := dataPtr_toNat_eq pid S.bounds (j := 2) (by simp [ms'])
      (nonDup_of_local S (j := 2) (by simp [ms']))
    have h80 : AppliedProposal.size.toNat = 80 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold spansDisjoint
    rcases slot_disjoint_ne S (i := 2) (j := 3) (by simp [ms']) (by simp [ms']) (by decide)
      with hlt | hgt
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hGeomAll := hGeom ⟨hSpan0, hSpan2, hSpan3, hDisj20, hDisj23, hDisj30⟩ hTHdr hDTH
  have hPropPre : GovProposal.read (serializeTx c ms' sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 1)) = propOf c prop.key :=
    ((bytesMatch_pre S (j := 1) (by simp [ms'])).prop hPropSz).symm
  rw [hPropPre] at hGeomAll
  obtain ⟨hK0, hK1, hK2⟩ := hGeomAll
  have hWOAll : WritesOnly (serializeTx c ms' sg ix pid) post
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 0), IncentiveConfig.size),
       (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2), AppliedProposal.size),
       (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3), IncentiveTarget.size)] := by
    rcases hKinds with hk0 | hk1 | hk2
    · exact (hK0 hk0).2.2.2.1
    · exact (hK1 hk1).2.2.2.1
    · exact writesOnly_mono_op4 (hK2 hk2) fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  have hInW : ∀ w ∈ [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 0), IncentiveConfig.size),
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2), AppliedProposal.size),
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3), IncentiveTarget.size)],
      ∃ (i : Nat) (hi : i < ms'.length),
        ((ms'[i]'hi).key = cfg.key ∨ (ms'[i]'hi).key = applied.key ∨ (ms'[i]'hi).key = target.key) ∧
        w.1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) i) ∧
        w.2.toNat ≤ (c.acctOrEmpty (ms'[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, by simp [ms'], Or.inl rfl, rfl,
        le_size_add_pad (n := IncentiveConfig.size.toNat) (by decide)⟩
    · exact ⟨2, by simp [ms'], Or.inr (Or.inl rfl), rfl,
        le_size_add_pad (n := AppliedProposal.size.toNat) (by decide)⟩
    · exact ⟨3, by simp [ms'], Or.inr (Or.inr rfl), rfl,
        le_size_add_pad (n := IncentiveTarget.size.toNat) (by decide)⟩
  have hHdr0 := slot_hdr_kept_of_data_writesOnly S hLive hWOAll
    (DirtyKeys := fun k => k = cfg.key ∨ k = applied.key ∨ k = target.key) hInW
    (j := 0) (by simp [ms']) hCfgWr (by simp [ms', hCfgSz])
  have hHdr2 := slot_hdr_kept_of_data_writesOnly S hLive hWOAll
    (DirtyKeys := fun k => k = cfg.key ∨ k = applied.key ∨ k = target.key) hInW
    (j := 2) (by simp [ms']) hAppWr (by simp [ms', hAppSz])
  refine ⟨cfg, prop, applied, target, rest, rfl, hCfgOwn, hCfgSz, hCfgMag, hAppSz,
    hEpPos, hGenLe, hDelay1, ?_, ?_, ?_, hFrz, ?_, hKinds, ?_, ?_, ?_, hFr⟩
  · rw [hRunEq]
    exact hHdr0.1
  · rw [hRunEq]
    exact hHdr0.2.1.trans hCfgOwn
  · rw [hRunEq]
    exact hHdr0.2.2.1.trans hCfgSz
  · rw [hRunEq]
    exact hHdr2.2.2.1.trans hAppSz
  · intro hk0
    obtain ⟨hTgtLen, hTgtWrS, hTgtMag0S, _, hMagPost⟩ := hK0 hk0
    obtain ⟨hTgtOwn, _, hTgtCfg', _, _, hAct0, _, hPenAct, _, _, _, hResEq, hResLe⟩ := hOp4K0 hk0
    have hTgtSz : (c.acctOrEmpty target.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 3) (by simp [ms'])
      rw [hTgtLen] at h
      exact h.symm
    have hTgtMag0 : (tgtOf c target.key).magic = 0 :=
      (congrArg IncentiveTarget.magic ((bytesMatch_pre S (j := 3) (by simp [ms'])).target hTgtSz)).trans hTgtMag0S
    have hTgtWr := slot_writable_meta S (j := 3) (by simp [ms']) hTgtWrS
    have hHdr3 := slot_hdr_kept_of_data_writesOnly S hLive hWOAll
      (DirtyKeys := fun k => k = cfg.key ∨ k = applied.key ∨ k = target.key) hInW
      (j := 3) (by simp [ms']) hTgtWr (by simp [ms', hTgtSz])
    have hTgtPost : tgtOf (commitTx c ms' sg post) target.key =
        IncentiveTarget.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3)) :=
      hHdr3.2.2.2.target (hHdr3.2.2.1.trans hTgtSz)
    refine ⟨hTgtOwn, hTgtSz, hTgtMag0, ?_, ?_, ?_, ?_, hTgtCfg', hAct0, by omega, hResEq, hResLe⟩
    · rw [hRunEq]
      exact hHdr3.1
    · rw [hRunEq]
      exact hHdr3.2.1.trans hTgtOwn
    · rw [hRunEq]
      exact hHdr3.2.2.1.trans hTgtSz
    · rw [hRunEq, hTgtPost]
      exact hMagPost
  · intro hk1
    obtain ⟨hTgtLen, hTgtWrS, hTgtMagS, _, hMagPost, hCfgKept⟩ := hK1 hk1
    obtain ⟨hTgtOwn, hTgtCfg0, _, hActEq, _, hPenAct, _, hBndLe, hResCons, hResLe⟩ := hOp4K1 hk1
    have hTgtSz : (c.acctOrEmpty target.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 3) (by simp [ms'])
      rw [hTgtLen] at h
      exact h.symm
    have hTgtPre : tgtOf c target.key = IncentiveTarget.read (serializeTx c ms' sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3)) :=
      (bytesMatch_pre S (j := 3) (by simp [ms'])).target hTgtSz
    have hTgtMag : (tgtOf c target.key).magic = INC_TARGET_MAGIC := by
      rw [hTgtPre]
      exact hTgtMagS
    have hTgtWr := slot_writable_meta S (j := 3) (by simp [ms']) hTgtWrS
    have hHdr3 := slot_hdr_kept_of_data_writesOnly S hLive hWOAll
      (DirtyKeys := fun k => k = cfg.key ∨ k = applied.key ∨ k = target.key) hInW
      (j := 3) (by simp [ms']) hTgtWr (by simp [ms', hTgtSz])
    have hTgtPost : tgtOf (commitTx c ms' sg post) target.key =
        IncentiveTarget.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3)) :=
      hHdr3.2.2.2.target (hHdr3.2.2.1.trans hTgtSz)
    refine ⟨hTgtOwn, hTgtSz, hTgtMag, hTgtCfg0, ?_, ?_, ?_, ?_, ?_,
      hActEq, by omega, hBndLe, hResCons, hResLe⟩
    · rw [hRunEq]
      exact hHdr3.1
    · rw [hRunEq]
      exact hHdr3.2.1.trans hTgtOwn
    · rw [hRunEq]
      exact hHdr3.2.2.1.trans hTgtSz
    · rw [hRunEq, hTgtPost]
      exact hMagPost
    · rw [hRunEq, hTgtPost, hCfgKept, ← hTgtPre]
      exact hTgtCfg0
  · intro hk2
    obtain ⟨_, _, _, _, hResEq, hTgtFr, _⟩ := hOp4K2 hk2
    exact ⟨hResEq, hTgtFr⟩

/-! ### Op 5 (`AllocRecord`) -/

private theorem op5_bounds {input : Ptr} {s mid : SvmState}
    {res : AccountView × AccountView × AccountView × Ptr × UInt64 × UInt64 × Ptr}
    (h : allocRecPrefix input s = .ok res mid) :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      3 ≤ n.toNat ∧ 74 ≤ ix.len.toNat := by
  unfold allocRecPrefix at h
  obtain ⟨⟨n, cfg, ix, progId⟩, s1, hp, hR⟩ := (bind_ok_iff ..).mp h
  have hS1 : s1 = s := (parseIxOnly_ok_elim input s s1 (n, cfg, ix, progId) hp).1
  subst s1
  obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hR
  obtain ⟨hCond, _⟩ := (require_ok_iff ..).mp hReq
  have hAnd := Bool.and_eq_true .. |>.mp hCond
  exact ⟨n, cfg, ix, progId, hp,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hAnd.1),
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hAnd.2)⟩

theorem op5_epoch_inv_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 5) (hOk : incOk c pid ms sg ix = true) :
    ∃ payer record sysProg rest, ms = payer :: record :: sysProg :: rest ∧ 74 ≤ ix.size ∧
      let c' := runInc c pid ms sg ix
      let lamports := byteArrayReadU64 ix 2
      (0 < lamports.toNat →
        (c.acctOrEmpty payer.key).data.size = 0 ∧ (c'.acctOrEmpty payer.key).data.size = 0) ∧
      (lamports = 0 → c'.accts payer.key = c.accts payer.key) ∧
      (c.acctOrEmpty record.key).data.size = 0 ∧
      byteArrayReadU32 (c'.acctOrEmpty record.key).data 0 = 0 ∧
      (∀ k, k ≠ payer.key → k ≠ record.key → c'.accts k = c.accts k) := by
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleAllocRecord ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 5) (opcodeInput_of_bounds S.bounds 5 (by omega) hTag)).symm.trans hDisp
  have hRunU := hRun
  unfold handleAllocRecord at hRunU
  obtain ⟨_, _, hPre, _⟩ := (bind_ok_iff ..).mp hRunU
  obtain ⟨n, cfg, ixS, prog, hp, hN3, hIx74⟩ := op5_bounds hPre
  obtain ⟨hNeq, hIxeq⟩ := len_ge_of_parse_op4 S hp
  obtain ⟨payer, record, sysProg, rest, rfl⟩ := list_extract3_op4 (hNeq ▸ hN3)
  have hIx74' : 74 ≤ ix.size := hIxeq ▸ hIx74
  obtain ⟨hPay0, hPayZ, hRec0, hRecM0, hFr⟩ :=
    op5_epoch_inv_facts S hLive hIx74' hTag hOk
  obtain ⟨_, _, hPayWrF, _, _, _, _, _, _, _, hPayDL0, _, _, hMemAll⟩ :=
    op5_default_custody_core S hIx74' hRun
  have hRunEq : runInc c pid (payer :: record :: sysProg :: rest) sg ix =
      commitTx c (payer :: record :: sysProg :: rest) sg post := runInc_of_ok hDisp
  refine ⟨payer, record, sysProg, rest, rfl, hIx74', fun hPos => ⟨hPay0 hPos, ?_⟩,
    hPayZ, hRec0, hRecM0, hFr⟩
  rw [hRunEq]
  have hWr0 := (hPayWrF hPos).2
  by_cases hDead : post.readU64
      (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 0 +
        ABI.accLamportsOffset) = 0
  · have hReap := commitTx_slot_reaped c (payer :: record :: sysProg :: rest) sg post hWr0
      (j := 0) (by simp) rfl (nonDup_of_local S (j := 0) (by simp)) hDead
    unfold Chain.acctOrEmpty
    rw [hReap]
    rfl
  · have hAlive := commitTx_slot_live c (payer :: record :: sysProg :: rest) sg post hWr0
      (j := 0) (by simp) rfl (nonDup_of_local S (j := 0) (by simp)) hDead
    unfold Chain.acctOrEmpty
    rw [hAlive]
    simp only [readChainAcctFromSlot, readByteArray_size]
    have hI0 := serializeTx_slot_info c (payer :: record :: sysProg :: rest) sg ix pid S.bounds
      (j := 0) (by simp) (nonDup_of_local S (j := 0) (by simp))
    have hI1 := serializeTx_slot_info c (payer :: record :: sysProg :: rest) sg ix pid S.bounds
      (j := 1) (by simp) (nonDup_of_local S (j := 1) (by simp))
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have h10 := hI0.1
    have h20 := hI0.2.1
    have h11 := hI1.1
    have h21 := hI1.2.1
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hDP1 := dataPtr_toNat_eq pid S.bounds (j := 1) (by simp)
      (nonDup_of_local S (j := 1) (by simp))
    have hOP1 : (AccountView.ownerPtr
        (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1).toNat + 40 := by
      unfold AccountView.ownerPtr
      rw [u64_add_toNat_noWrap (by omega), h40]
    have hP080 : (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 0 +
        ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 0).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have hP072 : (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 0 +
        ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 0).toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), h72]
    have hP172 : (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1 +
        ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1).toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), h72]
    have hP180 : (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1 +
        ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have hRecSizeLe : (if byteArrayRead ix 1 = 0 then EpochPool.size
        else if byteArrayRead ix 1 = 1 then ReceiptCheckpoint.size
        else if byteArrayRead ix 1 = 2 then AppliedProposal.size
        else IncentiveTarget.size).toNat ≤ ABI.maxPermittedDataIncrease.toNat := by
      split
      · decide
      · split
        · decide
        · split
          · decide
          · decide
    have hDlEq : post.readU64
        (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 0 +
          ABI.accDataLenOffset) =
        (serializeTx c (payer :: record :: sysProg :: rest) sg ix pid).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 0 +
            ABI.accDataLenOffset) := by
      refine readU64_eq_of_memEqRange (by omega) fun x hx => hMemAll x ?_
      unfold inSpan at hx
      rintro (hSt | ⟨_, hL0⟩ | hL1 | hD1 | hDa1 | hO1)
      · omega
      · unfold inSpan at hL0
        omega
      · unfold inSpan at hL1
        rcases slot_disjoint_ne S (i := 0) (j := 1) (by simp) (by simp) (by decide) with hlt | hgt
        · omega
        · omega
      · unfold inSpan at hD1
        rcases slot_disjoint_ne S (i := 0) (j := 1) (by simp) (by simp) (by decide) with hlt | hgt
        · omega
        · omega
      · unfold inSpanNat at hDa1
        rcases slot_disjoint_ne S (i := 0) (j := 1) (by simp) (by simp) (by decide) with hlt | hgt
        · omega
        · omega
      · unfold inSpanNat at hO1
        rcases slot_disjoint_ne S (i := 0) (j := 1) (by simp) (by simp) (by decide) with hlt | hgt
        · omega
        · omega
    rw [hDlEq, hPayDL0 hPos]
    rfl

end Percolator.Incentives.Proofs
