import Percolator.Incentives.Proofs.IncentivesPdaBind

/-!
# Percolator.Incentives.Proofs.IncentivesAdmin

Kernel-pure universal proofs for Half 1 admin, governance, veto, and unknown-opcode promises
(`Op0InitIncentives`, `Op1InitEpochPool`, `Op4ApplyGovProposal`, `Op8VetoPendingActivation`,
`UnknownOpcodeRejects`) directly over REAL compiled `Percolator.IncentivesModule.dispatch`,
reusing `Percolator.Verify.AbstractIncentivesSpecs` and `TypedCertifiedIncentivesModule`.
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

theorem sp_ge {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (n : Nat) (hn : n ≤ STACK_MEM_HI.toNat) :
    n ≤ (serializeTx c ms sg ix pid).stackSp.toNat := hn

theorem sp_le {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} :
    (serializeTx c ms sg ix pid).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _

theorem le_size_add_pad {n m : Nat} (hn : n ≤ ABI.maxPermittedDataIncrease.toNat) :
    n ≤ m + ABI.maxPermittedDataIncrease.toNat :=
  Nat.le_trans hn (Nat.le_add_left ..)

/-! ### 1. Thin Extensions Over `AbstractIncentivesSpecs` -/

private theorem init_extra {input : Ptr} {s s' : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitIncentives input s = .ok () s') :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU32 (AccountView.dataPtr cfg + 0) = 0 ∧
      s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (ix.ptr + 17)).toNat ∧
      2 ≤ (s.readU64 (ix.ptr + 25)).toNat ∧ 1 ≤ (s.readU64 (ix.ptr + 33)).toNat ∧
      1 ≤ (s.readU64 (ix.ptr + 41)).toNat ∧ (s.readU64 (ix.ptr + 41)).toNat ≤ MAX_TARGETS.toNat ∧
      (SpanValid (AccountView.dataPtr cfg) IncentiveConfig.size →
        WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size)] ∧
        (IncentiveConfig.read s' (AccountView.dataPtr cfg)).magic = INC_CFG_MAGIC) := by
  unfold handleInitIncentives checkRec checkSplMint at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, hparse, hreq_2, hreq_3, hreq_4, hreq_5,
    UInt64.lt_iff_toNat_lt.mp hreq_10.1, UInt64.le_iff_toNat_le.mp hreq_10.2,
    UInt64.le_iff_toNat_le.mp hreq_11.1, UInt64.le_iff_toNat_le.mp hreq_11.2,
    UInt64.le_iff_toNat_le.mp hreq_12.1, UInt64.le_iff_toNat_le.mp hreq_12.2,
    fun valid => ⟨by close_writes_only hframe, by svm_struct_update⟩⟩

private theorem accOffsetNat_zero (accs : List SerializedAccSpec) : accOffsetNat accs 0 = 0 := by
  cases accs with
  | nil => rfl
  | cons _ _ => rfl

private theorem valid_after_slot0_data_write {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {mid : SvmState} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ms.length)
    (hWO : WritesOnly (serializeTx c ms sg ix pid) mid
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0), IncentiveConfig.size)]) :
    ValidSerializedInput mid ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hdp0 := dataPtr_toNat_eq pid S.bounds hPos (nonDup_of_local S hPos)
  have hI0 := serializeTx_slot_info c ms sg ix pid S.bounds hPos (nonDup_of_local S hPos)
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAgree : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) IncentiveConfig.size x →
      mid.mem x = (serializeTx c ms sg ix pid).mem x := fun x hx hNot =>
    hWO x (by omega) (fun w hw => by
      simp only [List.mem_singleton] at hw
      rw [hw]
      exact hNot)
  have hR64 : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      spansDisjoint p 8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) IncentiveConfig.size →
      mid.readU64 p = (serializeTx c ms sg ix pid).readU64 p := by
    intro p hp hNW hDis
    have hEq : ∀ b : Nat, b < 8 → mid.mem (p + UInt64.ofNat b) =
        (serializeTx c ms sg ix pid).mem (p + UInt64.ofNat b) := by
      intro b hb
      have hbN : (UInt64.ofNat b).toNat = b := Nat.mod_eq_of_lt (by omega)
      have hPb : (p + UInt64.ofNat b).toNat = p.toNat + b := by
        rw [MathAuto.toNat_add_eq (by omega), hbN]
      apply hAgree _ (by omega)
      intro hIn
      obtain ⟨h1, h2⟩ := hIn
      unfold spansDisjoint at hDis
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega
    unfold SvmState.readU64 SvmState.readU32
    have h0 : mid.mem p = (serializeTx c ms sg ix pid).mem p := by
      have t : mid.mem (p + 0) = (serializeTx c ms sg ix pid).mem (p + 0) := hEq 0 (by decide)
      simpa [u64_add_0] using t
    have h1 : mid.mem (p + 1) = (serializeTx c ms sg ix pid).mem (p + 1) := hEq 1 (by decide)
    have h2 : mid.mem (p + 2) = (serializeTx c ms sg ix pid).mem (p + 2) := hEq 2 (by decide)
    have h3 : mid.mem (p + 3) = (serializeTx c ms sg ix pid).mem (p + 3) := hEq 3 (by decide)
    have h4 : mid.mem (p + 4) = (serializeTx c ms sg ix pid).mem (p + 4) := hEq 4 (by decide)
    have h5 : mid.mem (p + 4 + 1) = (serializeTx c ms sg ix pid).mem (p + 4 + 1) := by
      simpa [UInt64.add_assoc] using hEq 5 (by decide)
    have h6 : mid.mem (p + 4 + 2) = (serializeTx c ms sg ix pid).mem (p + 4 + 2) := by
      simpa [UInt64.add_assoc] using hEq 6 (by decide)
    have h7 : mid.mem (p + 4 + 3) = (serializeTx c ms sg ix pid).mem (p + 4 + 3) := by
      simpa [UInt64.add_assoc] using hEq 7 (by decide)
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hPk : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      spansDisjoint p 32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) IncentiveConfig.size →
      readPubkey mid p = readPubkey (serializeTx c ms sg ix pid) p := by
    intro p hp hNW hDis
    unfold readPubkey
    have hW : ∀ (off : UInt64) (offN : Nat), off.toNat = offN → offN + 8 ≤ 32 →
        mid.readU64 (p + off) = (serializeTx c ms sg ix pid).readU64 (p + off) := by
      intro off offN hoff hle
      have hP : (p + off).toNat = p.toNat + offN := by
        rw [MathAuto.toNat_add_eq (by omega), hoff]
      apply hR64 _ (by omega) (by omega)
      unfold spansDisjoint at hDis ⊢
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega
    have h0 : mid.readU64 p = (serializeTx c ms sg ix pid).readU64 p := by
      simpa [u64_add_0] using hW 0 0 rfl (by decide)
    rw [h0, hW 8 8 rfl (by decide), hW 16 16 rfl (by decide), hW 24 24 rfl (by decide)]
  have hNoWrap := hv.noWrap
  have hAcc0 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0).toNat = ACC_MEM_LO.toNat + 8 := by
    unfold accPtr
    rw [accOffsetNat_zero]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := MathAuto.toNat_add_eq (by omega)
    change (ACC_MEM_LO + 8 + 0).toNat = _
    rw [u64_add_0, hAdd]
  have hNumDis : spansDisjoint ACC_MEM_LO 8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) IncentiveConfig.size := by
    unfold spansDisjoint
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact Or.inl (by omega)
  have hAfNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
    unfold afterAccsPtr accPtr
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := MathAuto.toNat_add_eq (by omega)
    have hTotEq : accOffsetNat (txAccSpecs c ms sg) (txAccSpecs c ms sg).length =
        totalAccsBytes (txAccSpecs c ms sg) := rfl
    have hTotMod : (UInt64.ofNat (totalAccsBytes (txAccSpecs c ms sg))).toNat =
        totalAccsBytes (txAccSpecs c ms sg) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hTotEq, MathAuto.toNat_add_eq (by omega), hAdd8, hTotMod]
  have hAfterGe : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0).toNat + 88 +
      (c.acctOrEmpty (ms[0]'hPos).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat := by
    have hLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
    have h0Lt : 0 < (txAccSpecs c ms sg).length := hLen ▸ hPos
    have hnd0 := nonDup_of_local S hPos
    have hStr := hv.slotsValid 0 h0Lt
    unfold ValidAccSlot at hStr
    simp only [hnd0, Bool.false_eq_true, ↓reduceIte] at hStr
    have hStrideB := accStride_bounds ((txAccSpecs c ms sg)[0]'h0Lt).dataLen
      hStr.2.2.2.2.2.2.2.2
    have hStrEq : ((txAccSpecs c ms sg)[0]'h0Lt).stride =
        (((txAccSpecs c ms sg)[0]'h0Lt).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride
      simp [hnd0]
    rw [← hStrEq] at hStrideB
    have hTot := accOffsetNat_add_stride_le_total h0Lt
    have hOff0 := accOffsetNat_zero (txAccSpecs c ms sg)
    have hDl : ((txAccSpecs c ms sg)[0]'h0Lt).dataLen.toNat =
        (c.acctOrEmpty (ms[0]'hPos).key).data.size := by
      have hF := txAccSpecs_nonDup_fields c ms sg hPos hnd0
      have hSz := S.bounds.2.1 (ms[0]'hPos) (List.getElem_mem hPos)
      rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64,
    (hR64 ACC_MEM_LO (Nat.le_refl _) (by omega) hNumDis).trans hv.numAccsEq,
    fun k hk => ?_, ?_⟩
  · have hkM : k < ms.length := by rwa [txAccSpecs_length] at hk
    have hnd := nonDup_of_local S hkM
    have hs := hv.slotsValid k hk
    unfold ValidAccSlot at hs ⊢
    simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    have hIk := serializeTx_slot_info c ms sg ix pid S.bounds hkM hnd
    have hHdrDis : ∀ (off : UInt64) (offN len : Nat), off.toNat = offN → offN + len ≤ 88 →
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat + offN ∧
        spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) (UInt64.ofNat len)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) IncentiveConfig.size := by
      intro off offN len hoff hle
      have hP : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat + offN := by
        have hI2 := hIk.2.1
        rw [MathAuto.toNat_add_eq (by omega), hoff]
      refine ⟨hP, ?_⟩
      unfold spansDisjoint
      have hLenN : (UInt64.ofNat len).toNat = len := Nat.mod_eq_of_lt (by omega)
      have hCfgSz : IncentiveConfig.size.toNat = 208 := rfl
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      by_cases hk0 : k = 0
      · subst hk0
        exact Or.inl (by omega)
      · rcases slot_disjoint_ne S hPos hkM (Ne.symm hk0) with hlt | hgt
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
    have hP0 := hHdrDis 0 0 1 rfl (by decide)
    have hP1 := hHdrDis ABI.accIsSignerOffset 1 1 rfl (by decide)
    have hP2 := hHdrDis ABI.accIsWritableOffset 2 1 rfl (by decide)
    have hP3 := hHdrDis ABI.accIsExecutableOffset 3 1 rfl (by decide)
    have hP8 := hHdrDis ABI.accKeyOffset 8 32 rfl (by decide)
    have hP40 := hHdrDis ABI.accOwnerOffset 40 32 rfl (by decide)
    have hP72 := hHdrDis ABI.accLamportsOffset 72 8 rfl (by decide)
    have hP80 := hHdrDis ABI.accDataLenOffset 80 8 rfl (by decide)
    have hNotIn : ∀ (p : UInt64),
        spansDisjoint p 1 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) IncentiveConfig.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) IncentiveConfig.size p := by
      intro p hd hIn
      unfold spansDisjoint at hd
      obtain ⟨h1, h2⟩ := hIn
      have h1N : (1 : UInt64).toNat = 1 := rfl
      omega
    have h1 := hIk.1
    have h2 := hIk.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.2.2.2.2.2.2.2.2⟩
    · exact (hAgree _ (by omega) (hNotIn _ (by simpa [u64_add_0] using hP0.2))).trans hs.1
    · exact (hAgree _ (by omega) (hNotIn _ hP1.2)).trans hs.2.1
    · exact (hAgree _ (by omega) (hNotIn _ hP2.2)).trans hs.2.2.1
    · exact (hAgree _ (by omega) (hNotIn _ hP3.2)).trans hs.2.2.2.1
    · exact (hPk _ (by omega) (by omega) hP8.2).trans hs.2.2.2.2.1
    · exact (hPk _ (by omega) (by omega) hP40.2).trans hs.2.2.2.2.2.1
    · exact (hR64 _ (by omega) (by omega) hP72.2).trans hs.2.2.2.2.2.2.1
    · exact (hR64 _ (by omega) (by omega) hP80.2).trans hs.2.2.2.2.2.2.2.1
  · have hCfgSz : IncentiveConfig.size.toNat = 208 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h1 := hI0.1
    have hDisAf : spansDisjoint (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)) 8
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) IncentiveConfig.size :=
      Or.inr (by omega)
    exact (hR64 _ (by omega) (by omega) hDisAf).trans hv.ixLenEq

private theorem initWithGenesis_len113 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s' : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ms.length) (hLen : ix.size = 113)
    (h : handleInitWithGenesisTargets ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () s') :
    handleInitIncentives ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () s' := by
  unfold handleInitWithGenesisTargets at h
  obtain ⟨u, mid, hInit, hRest⟩ := (bind_ok_iff ..).mp h
  cases u
  obtain ⟨n, cfg, ixs, progId, hp, _, _, _, _, _, _, _, _, _, _, hPost⟩ :=
    init_extra (sp_ge 145 (by decide)) sp_le hInit
  obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hWO := (hPost (slot_spanValid S hPos (le_size_add_pad (by decide)))).1
  have hvMid := valid_after_slot0_data_write S hPos hWO
  have hpMid := hvMid.parseIxOnly_valid
  rw [bind_ok hpMid] at hRest
  simp only [hLen, show ¬ ((UInt64.ofNat 113) > 113) from by decide, ↓reduceIte] at hRest
  cases hRest
  exact hInit

private theorem initPool_extra {input : Ptr} {s s' : SvmState}
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitEpochPool input s = .ok () s') :
    ∃ n cfg ix progId target pool, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok target s ∧ AccountView.nextCursor target s = .ok pool s ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
      s.readU64 (pool + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU32 (AccountView.dataPtr pool + 0) = 0 ∧
      0 < (IncentiveConfig.read s (AccountView.dataPtr cfg)).epochLenSlots.toNat ∧
      (IncentiveConfig.read s (AccountView.dataPtr cfg)).genesisSlot.toNat ≤ s.slot.toNat ∧
      (SpanValid (AccountView.dataPtr pool) EpochPool.size →
        WritesOnly s s' [(AccountView.dataPtr pool, EpochPool.size)] ∧
        (EpochPool.read s' (AccountView.dataPtr pool)).magic = INC_POOL_MAGIC) := by
  unfold handleInitEpochPool checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  rw [hF₁.slotEq] at hreq_12
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, hparse, hcursor, hcursor_1,
    hreq_2, hreq_5, hreq_9, hreq_7, hreq_11,
    UInt64.lt_iff_toNat_lt.mp hreq_12.1, UInt64.le_iff_toNat_le.mp hreq_12.2,
    fun valid => ⟨by close_writes_only hframe, by svm_struct_update⟩⟩

private theorem applyGov_extra {input : Ptr} {s s' : SvmState}
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok prop s ∧ AccountView.nextCursor prop s = .ok applied s ∧
      AccountView.nextCursor applied s = .ok target s ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
      s.readU64 (applied + ABI.accDataLenOffset) = AppliedProposal.size ∧
      s.readU8 (applied + ABI.accIsWritableOffset) ≠ 0 := by
  unfold handleApplyGovProposal checkRec checkSized at h
  simp only [bind_assoc] at h
  svm_symexec h
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
    hreq_2, hreq_4, hreq_9, hreq_7, hreq_5⟩

private theorem applyGov_proposalId {input : Ptr} {s s' : SvmState}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok prop s ∧ AccountView.nextCursor prop s = .ok applied s ∧
      AccountView.nextCursor applied s = .ok target s ∧
      (ApplyGeometry cfg applied target →
        (AppliedProposal.read s' (AccountView.dataPtr applied)).proposalId =
          (GovProposal.read s (AccountView.dataPtr prop)).proposalId ∧
        ((GovProposal.read s (AccountView.dataPtr prop)).actionKind = 0 ∨
          (GovProposal.read s (AccountView.dataPtr prop)).actionKind = 1 →
          (IncentiveTarget.read s' (AccountView.dataPtr target)).pendingPropId =
            (GovProposal.read s (AccountView.dataPtr prop)).proposalId)) := by
  run_unfolded +split h [handleApplyGovProposal, applyAddTarget, applySetWeight, applyDeadlineSlot,
    promotable, checkRec, checkSized, checkPdaKey]
  rotate_left 3
  cases h
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun ⟨validCfg, validApplied, validTarget, _, _, _⟩ =>
        ⟨by svm_struct_update, fun _ => by svm_struct_update⟩⟩
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun ⟨validCfg, validApplied, validTarget, _, _, _⟩ =>
        ⟨by svm_struct_update, fun _ => by svm_struct_update⟩⟩
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun ⟨validCfg, validApplied, validTarget, _, _, _⟩ =>
        ⟨by svm_struct_update, fun h01 => h01.elim (fun h0 => absurd h0 hc) (fun h1 => absurd h1 hc_1)⟩⟩

private theorem applyGov_target_hdr {input : Ptr} {s s' : SvmState}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok prop s ∧ AccountView.nextCursor prop s = .ok applied s ∧
      AccountView.nextCursor applied s = .ok target s ∧
      (ApplyGeometry cfg applied target → SpanValid target 88 →
        spansDisjoint (AccountView.dataPtr applied) AppliedProposal.size target 88 →
        ((GovProposal.read s (AccountView.dataPtr prop)).actionKind = 0 →
          s.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
          s.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
          (IncentiveConfig.read s (AccountView.dataPtr cfg)).weightReserve.toNat +
            (GovProposal.read s (AccountView.dataPtr prop)).newValue.toNat ≤ BPS_DEN.toNat) ∧
        ((GovProposal.read s (AccountView.dataPtr prop)).actionKind = 1 →
          s.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
          s.readU8 (target + ABI.accIsWritableOffset) ≠ 0) ∧
        ((GovProposal.read s (AccountView.dataPtr prop)).actionKind = 2 →
          WritesOnly s s'
            [(AccountView.dataPtr cfg, IncentiveConfig.size),
             (AccountView.dataPtr applied, AppliedProposal.size)])) := by
  run_unfolded +split h [handleApplyGovProposal, applyAddTarget, applySetWeight, applyDeadlineSlot,
    promotable, checkRec, checkSized, checkPdaKey]
  rotate_left 3
  cases h
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun ⟨validCfg, validApplied, validTarget, _, _, _⟩ hTHdr hDTH =>
        ⟨fun _ => ?_, fun h1 => absurd (hc.symm.trans h1) (by decide),
          fun h2 => absurd (hc.symm.trans h2) (by decide)⟩⟩
    have keptR : s₈.readU64 (v.2.1.dataPtr + IncentiveConfig.weightReserveOff) =
        (IncentiveConfig.read s (AccountView.dataPtr v.2.1)).weightReserve := by svm_struct_update
    have hDL : s₈.readU64 (target + ABI.accDataLenOffset) = s.readU64 (target + ABI.accDataLenOffset) := by
      svm_struct_update
    have hWr : s₈.readU8 (target + ABI.accIsWritableOffset) = s.readU8 (target + ABI.accIsWritableOffset) := by
      svm_struct_update
    rw [keptR] at hadd_3 hreq_25
    have h1 := UInt64.le_iff_toNat_le.mp hreq_25
    rw [MathAuto.toNat_add_eq hadd_3] at h1
    exact ⟨hDL.symm.trans hreq_21, hWr ▸ hreq_19, h1⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun ⟨validCfg, validApplied, validTarget, _, _, _⟩ hTHdr hDTH =>
        ⟨fun h0 => absurd h0 hc, fun _ => ?_, fun h2 => absurd (hc_1.symm.trans h2) (by decide)⟩⟩
    have hDL : s₇.readU64 (target + ABI.accDataLenOffset) = s.readU64 (target + ABI.accDataLenOffset) := by
      svm_struct_update
    have hWr : s₇.readU8 (target + ABI.accIsWritableOffset) = s.readU8 (target + ABI.accIsWritableOffset) := by
      svm_struct_update
    exact ⟨hDL.symm.trans hreq_19, hWr ▸ hreq_21⟩
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      fun ⟨validCfg, validApplied, _, _, _, _⟩ _ _ =>
        ⟨fun h0 => absurd h0 hc, fun h1 => absurd h1 hc_1,
          fun _ => by close_writes_only hframe⟩⟩

theorem slot_target_rw_of_mem {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s1 post : SvmState} {j : Nat}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms) (hj : j < ms.length)
    (hHdrKept : ∀ off : Nat, off < 88 →
      s1.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + UInt64.ofNat off) =
      (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + UInt64.ofNat off))
    (hDL : s1.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) = IncentiveTarget.size)
    (hWr : s1.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accIsWritableOffset) ≠ 0)
    (hH1 : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) =
      (serializeTx c ms sg ix pid).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset))
    (hH2 : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
      (serializeTx c ms sg ix pid).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)) :
    IncentiveTarget.read (serializeTx c ms sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) = tgtOf c ms[j].key ∧
    tgtOf (commitTx c ms sg post) ms[j].key =
      IncentiveTarget.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) := by
  have hTgtDL : s1.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
      (serializeTx c ms sg ix pid).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) := by
    let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset
    have hB : ∀ b : Nat, b < 8 →
        s1.mem (p + UInt64.ofNat b) = (serializeTx c ms sg ix pid).mem (p + UInt64.ofNat b) := by
      intro b hb
      have hEq : p + UInt64.ofNat b = accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + UInt64.ofNat (80 + b) := by
        dsimp only [p, ABI.accDataLenOffset]
        rw [UInt64.add_assoc]
        congr 1
        apply UInt64.toNat_inj.mp
        have h80 : (80 : UInt64).toNat = 80 := rfl
        have hLb : (UInt64.ofNat b).toNat = b := Nat.mod_eq_of_lt (by omega)
        have hL80b : (UInt64.ofNat (80 + b)).toNat = 80 + b := Nat.mod_eq_of_lt (by omega)
        rw [MathAuto.toNat_add_eq (by omega), h80, hLb, hL80b]
      rw [hEq]
      exact hHdrKept (80 + b) (by omega)
    unfold SvmState.readU64 SvmState.readU32
    have hb0 : s1.mem p = (serializeTx c ms sg ix pid).mem p := by
      simpa [u64_add_0] using hB 0 (by decide)
    have hb1 : s1.mem (p + 1) = (serializeTx c ms sg ix pid).mem (p + 1) := hB 1 (by decide)
    have hb2 : s1.mem (p + 2) = (serializeTx c ms sg ix pid).mem (p + 2) := hB 2 (by decide)
    have hb3 : s1.mem (p + 3) = (serializeTx c ms sg ix pid).mem (p + 3) := hB 3 (by decide)
    have hb4 : s1.mem (p + 4) = (serializeTx c ms sg ix pid).mem (p + 4) := hB 4 (by decide)
    have hb5 : s1.mem (p + 4 + 1) = (serializeTx c ms sg ix pid).mem (p + 4 + 1) := by
      simpa [UInt64.add_assoc] using hB 5 (by decide)
    have hb6 : s1.mem (p + 4 + 2) = (serializeTx c ms sg ix pid).mem (p + 4 + 2) := by
      simpa [UInt64.add_assoc] using hB 6 (by decide)
    have hb7 : s1.mem (p + 4 + 3) = (serializeTx c ms sg ix pid).mem (p + 4 + 3) := by
      simpa [UInt64.add_assoc] using hB 7 (by decide)
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hTgtWrEq : s1.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accIsWritableOffset) =
      (serializeTx c ms sg ix pid).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accIsWritableOffset) := hHdrKept 2 (by decide)
  have hTgtSz : (c.acctOrEmpty ms[j].key).data.size = 144 := by
    have h := slot_dataLen_toNat S hj
    rw [hTgtDL.symm.trans hDL] at h
    exact h.symm
  have hTgtPre := ((bytesMatch_pre S hj).target hTgtSz).symm
  have hTgtWr := slot_writable_meta S hj (hTgtWrEq ▸ hWr)
  have hPostTgtM := bytesMatch_post_of_hdr_kept S hLive hj hTgtWr (by omega) hH1 hH2
  exact ⟨hTgtPre, hPostTgtM.2.target (by omega)⟩

theorem hdr_kept_of_frame {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s1 : SvmState} {j : Nat}
    (S : LocalTxSetup c ms sg ix pid) (hj : j < ms.length)
    (hFs1 : SymExec.SymFrame (fun _ => False) (serializeTx c ms sg ix pid) s1) :
    ∀ off : Nat, off < 88 →
      s1.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + UInt64.ofNat off) =
      (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + UInt64.ofNat off) := by
  intro off hoff
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds (j := j) hj (nonDup_of_local S hj)
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h1 := hI.1
  have h2 := hI.2.1
  have hO : (UInt64.ofNat off).toNat = off := Nat.mod_eq_of_lt (by omega)
  have hP : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + off := by
    rw [MathAuto.toNat_add_eq (by omega), hO]
  exact input_mem_kept hFs1 sp_le _ (by omega)

/-! ### 2. Half 1 Universal Proofs (`Op0`, `Op1`, `Op4`, `Op8`, `Unknown`) -/

theorem op0_initIncentives_proved : Op0InitIncentives := by
  constructor
  · intro c pid cfg mint tokProg rest sg ix ms S hLive hLen hTag hOk
    obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
    have hRun : handleInitWithGenesisTargets ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 0) (opcodeInput_of_bounds S.bounds 0 (by omega) hTag)).symm.trans hDisp
    have hInit := initWithGenesis_len113 S (by simp [ms]) hLen hRun
    obtain ⟨n, cfgA, ixs, progId, hp0, hBorn⟩ := incentives_init_birth_bounds ACC_MEM_LO
      (serializeTx c ms sg ix pid) post (sp_ge 145 (by decide)) sp_le hInit
    obtain ⟨_, _, _, _, mintA, tokA, hp1, hc1, hc2, hMint⟩ := incentives_init_checks_mint_and_freeze_auth
      ACC_MEM_LO (serializeTx c ms sg ix pid) post (sp_ge 145 (by decide)) sp_le hInit
    obtain ⟨_, _, _, _, hp2, hCfgLen, _, hCfgSg, hCfgWr, _, _, _, _, _, _, hPost0⟩ :=
      init_extra (sp_ge 145 (by decide)) sp_le hInit
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp0
    obtain ⟨_, hCfg1, _, hPid1⟩ := parse_eq_of_bounds S.bounds hp1
    subst hCfg1
    subst hPid1
    obtain ⟨_, hCfg2, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfg2
    have hMintA := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    subst hMintA
    have hTokA := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2
    subst hTokA
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hMintSz : (c.acctOrEmpty mint.key).data.size = 82 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hMint.2.2.1] at h
      exact h.symm
    have hITok := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
      (nonDup_of_local S (j := 2) (by simp [ms]))
    have hIMint := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp [ms]))
    have hSpanCfg := slot_spanValid S (j := 0) (by simp [ms]) (sz := IncentiveConfig.size)
      (le_size_add_pad (by decide))
    have hPost0' := hPost0 hSpanCfg
    have hMem := mem_eq_of_data_writesOnly S hPost0'.1 (DirtyKeys := fun k => k = cfg.key)
      (fun w hw => by
        simp only [List.mem_singleton] at hw
        refine ⟨0, by simp [ms], rfl, by rw [hw], ?_⟩
        rw [hw]
        dsimp only
        exact le_size_add_pad (by decide))
    have hCfgMetaWr := slot_writable_meta S (j := 0) (by simp [ms]) hCfgWr
    have hPostMatch := bytesMatch_post_of_hdr_kept S hLive (j := 0) (by simp [ms]) hCfgMetaWr
      (by
        dsimp only [ms, List.getElem_cons_zero]
        omega)
      (hMem.2 0 (by simp [ms])).1 (hMem.2 0 (by simp [ms])).2
    have hCfgPost : cfgOf (commitTx c ms sg post) cfg.key =
        IncentiveConfig.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) :=
      hPostMatch.2.cfg (by
        dsimp only [ms, List.getElem_cons_zero] at hPostMatch ⊢
        omega)
    have hBornCfg := hBorn hSpanCfg
    have hTokKey : tokProg.key = splTokenProgId := by
      have h := hMint.1
      unfold accKey at h
      rw [hITok.2.2.2.1] at h
      exact h
    have hMintOwn : (c.acctOrEmpty mint.key).owner = splTokenProgId := by
      have h := hMint.2.1
      rw [hIMint.2.2.2.2.1, hITok.2.2.2.1] at h
      exact h.trans hTokKey
    have hCfgMintEq : (IncentiveConfig.read post
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))).mint = mint.key := by
      have h := hMint.2.2.2.2.2.2.2 hSpanCfg
        (slot_data_disjoint_key S (i := 0) (j := 1) (by simp [ms]) (by simp [ms])
          (by decide) (by
            dsimp only [ms, List.getElem_cons_zero]
            have h208 : IncentiveConfig.size.toNat = 208 := rfl
            omega))
        (slot_key_aboveStack S (j := 1) (by simp [ms]))
      rw [hIMint.2.2.2.1] at h
      exact h
    have hICfg := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
      (nonDup_of_local S (j := 0) (by simp [ms]))
    have hMintAuthPda : isCanonicalIncPda TAG_INC_MINT cfg.key [] pid
        (splMintAuth (c.acctOrEmpty mint.key)) := by
      have hCan := hMint.2.2.2.2.2.2.1 (slot_key_aboveStack S (j := 0) (by simp [ms]))
        (progId_aboveStack S)
        (slot_data_off_aboveStack S (j := 1) (by simp [ms]) (off := 4) (n := 32) (by
          dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
          have h4 : (4 : UInt64).toNat = 4 := rfl
          omega))
      have hAuthEq : readPubkey (serializeTx c ms sg ix pid)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) + 4) =
          splMintAuth (c.acctOrEmpty mint.key) := by
        have h := slot_readPubkey_eq S (j := 1) (by simp [ms]) (off := 4) (by
          dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
        exact h
      rw [hAuthEq] at hCan
      exact canonicalPda_len0_to_incPda hCan hICfg.2.2.2.1 (serializeTx_progId_eq c ms sg ix pid S.bounds)
    rw [runInc_of_ok hDisp, hCfgPost]
    refine ⟨(slot_signer_iff S (j := 0) (by simp [ms])).mp hCfgSg, hTokKey, hMintOwn, hMintSz,
      ?_, ?_, hMintAuthPda, ?_, hPost0'.2, hCfgMintEq, hBornCfg.1, hBornCfg.2.1, hBornCfg.2.2.1,
      hBornCfg.2.2.2.1, hBornCfg.2.2.2.2.2.1, hBornCfg.2.2.2.2.1, hBornCfg.2.2.2.2.2.2.2.1,
      hBornCfg.2.2.2.2.2.2.1, hBornCfg.2.2.2.2.2.2.2.2,
      fun k hk => commitTx_frame_full (DirtyKeys := fun k => k = cfg.key) S.bounds hLive hMem.1 hk⟩
    · have h := slot_readU8_eq S (j := 1) (by simp [ms]) (off := 45)
        (by
          dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      exact h.symm.trans hMint.2.2.2.1
    · have h := slot_readU32_eq S (j := 1) (by simp [ms]) (off := 0)
        (by
          dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      change (serializeTx c ms sg ix pid).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) + 0) = _ at h
      exact h.symm.trans hMint.2.2.2.2.1
    · have h := slot_readU32_eq S (j := 1) (by simp [ms]) (off := 46)
        (by
          dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      exact h.symm.trans hMint.2.2.2.2.2.1
  · intro c pid cfg mint tokProg rest sg ix ms S hLen hTag hBad
    apply incRejects_of_not_ok
    intro post hDisp
    have hRun : handleInitWithGenesisTargets ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 0) (opcodeInput_of_bounds S.bounds 0 (by omega) hTag)).symm.trans hDisp
    unfold handleInitWithGenesisTargets at hRun
    obtain ⟨u, mid, hInit, _⟩ := (bind_ok_iff ..).mp hRun
    cases u
    obtain ⟨_, _, _, _, hp, hCfgLen, hMag0, hSg, _, hI0, hIT, hEL, hDel, hM1, hM2, _⟩ :=
      init_extra (sp_ge 145 (by decide)) sp_le hInit
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hIx1 : (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayReadU64 ix 1 :=
      serializeTx_ix_readU64 (progId := pid) S.bounds (s := serializeTx c ms sg ix pid)
        (fun _ _ => rfl) (off := 1) (by omega)
    have hIx17 : (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 17) = byteArrayReadU64 ix 17 :=
      serializeTx_ix_readU64 (progId := pid) S.bounds (s := serializeTx c ms sg ix pid)
        (fun _ _ => rfl) (off := 17) (by omega)
    have hIx25 : (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 25) = byteArrayReadU64 ix 25 :=
      serializeTx_ix_readU64 (progId := pid) S.bounds (s := serializeTx c ms sg ix pid)
        (fun _ _ => rfl) (off := 25) (by omega)
    have hIx33 : (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 33) = byteArrayReadU64 ix 33 :=
      serializeTx_ix_readU64 (progId := pid) S.bounds (s := serializeTx c ms sg ix pid)
        (fun _ _ => rfl) (off := 33) (by omega)
    have hIx41 : (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 41) = byteArrayReadU64 ix 41 :=
      serializeTx_ix_readU64 (progId := pid) S.bounds (s := serializeTx c ms sg ix pid)
        (fun _ _ => rfl) (off := 41) (by omega)
    rw [hIx1] at hI0 hIT
    rw [hIx17] at hIT
    rw [hIx25] at hEL
    rw [hIx33] at hDel
    rw [hIx41] at hM1 hM2
    rcases hBad with hNoSg | hMag | hZ | hGt | hE | hD | hM0 | hMBig
    · exact hNoSg ((slot_signer_iff S (j := 0) (by simp [ms])).mp hSg)
    · have h := slot_readU32_eq S (j := 0) (by simp [ms]) (off := 0)
        (by
          dsimp only [ms, List.getElem_cons_zero]
          omega)
      exact hMag (h.symm.trans (by simpa [u64_add_0] using hMag0))
    · rw [hZ] at hI0
      exact Nat.lt_irrefl 0 hI0
    · exact Nat.not_lt.mpr hIT (UInt64.lt_iff_toNat_lt.mp hGt)
    · exact Nat.not_lt.mpr hEL (UInt64.lt_iff_toNat_lt.mp hE)
    · rw [hD] at hDel
      exact Nat.not_le.mpr (by decide) hDel
    · rw [hM0] at hM1
      exact Nat.not_le.mpr (by decide) hM1
    · exact Nat.not_lt.mpr hM2 (UInt64.lt_iff_toNat_lt.mp hMBig)

theorem op1_initEpochPool_proved : Op1InitEpochPool := by
  constructor
  · intro c pid cfg target pool rest sg ix ms S hLive hLen hTag hOk
    obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
    have hRun : handleInitEpochPool ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 1) (opcodeInput_of_bounds S.bounds 1 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, hp1, hc1, hc2, hPO⟩ := incentives_initEpochPool_cap_within_schedule
      ACC_MEM_LO (serializeTx c ms sg ix pid) post (sp_ge 161 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, hp2, hc1', hc2', hCfgLen, hTgtLen, hPoolLen, hPoolWr, _, hELPos, hGenLe,
      hPost1⟩ := initPool_extra (sp_ge 161 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, hp3, hc1'', hc2'', hTgtCfg0, hPoolBind⟩ :=
      initPool_cfg_epoch (sp_ge 161 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hT := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    subst hT
    have hP := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2
    subst hP
    obtain ⟨_, hCfg2, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfg2
    have hT' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    subst hT'
    have hP' := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2'
    subst hP'
    obtain ⟨_, hCfg3, hIx3, _⟩ := parse_eq_of_bounds S.bounds hp3
    subst hCfg3
    subst hIx3
    have hT'' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1''
    subst hT''
    have hP'' := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2''
    subst hP''
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hTgtSz : (c.acctOrEmpty target.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hTgtLen] at h
      exact h.symm
    have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
      have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
      rw [hPoolLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hTgtPre : IncentiveTarget.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = tgtOf c target.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).target hTgtSz).symm
    have hIx1 : (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayReadU64 ix 1 :=
      serializeTx_ix_readU64 (progId := pid) S.bounds (s := serializeTx c ms sg ix pid)
        (fun _ _ => rfl) (off := 1) (by omega)
    have hSpanPool := slot_spanValid S (j := 2) (by simp [ms]) (sz := EpochPool.size)
      (le_size_add_pad (by decide))
    have hPost1' := hPost1 hSpanPool
    have hMem := mem_eq_of_data_writesOnly S hPost1'.1 (DirtyKeys := fun k => k = pool.key)
      (fun w hw => by
        simp only [List.mem_singleton] at hw
        refine ⟨2, by simp [ms], rfl, by rw [hw], ?_⟩
        rw [hw]
        dsimp only
        exact le_size_add_pad (by decide))
    have hPoolMetaWr := slot_writable_meta S (j := 2) (by simp [ms]) hPoolWr
    have hPostMatch := bytesMatch_post_of_hdr_kept S hLive (j := 2) (by simp [ms]) hPoolMetaWr
      (by
        dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hMem.2 2 (by simp [ms])).1 (hMem.2 2 (by simp [ms])).2
    have hPoolPost : poolOf (commitTx c ms sg post) pool.key =
        EpochPool.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) :=
      hPostMatch.2.pool (by
        dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hPostMatch ⊢
        omega)
    have hICfg := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
      (nonDup_of_local S (j := 0) (by simp [ms]))
    have hITgt := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp [ms]))
    have hIPool := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
      (nonDup_of_local S (j := 2) (by simp [ms]))
    have hTgtCfg : (tgtOf c target.key).cfg = cfg.key := by
      rw [hTgtPre, hICfg.2.2.2.1] at hTgtCfg0
      exact hTgtCfg0
    have hPoolPda : isCanonicalIncPda TAG_INC_POOL target.key
        (u64ToLeBytes (byteArrayReadU64 ix 1)) pid pool.key := by
      have hCan := hPO.2.2.2.1 (slot_key_aboveStack S (j := 1) (by simp [ms]))
        (ix_off_aboveStack S (off := 1) (n := 8) (by omega))
        (progId_aboveStack S) (slot_key_aboveStack S (j := 2) (by simp [ms]))
      rw [hIPool.2.2.2.1] at hCan
      exact canonicalPda_len8_to_incPda hCan hITgt.2.2.2.1 hIx1
        (serializeTx_progId_eq c ms sg ix pid S.bounds)
    have hPoolB := hPoolBind hSpanPool
    have hPoolEp : (EpochPool.read post
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))).epoch =
        byteArrayReadU64 ix 1 := hPoolB.1.trans hIx1
    have hPoolCfg : (EpochPool.read post
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))).cfg = cfg.key := by
      have h := hPoolB.2 (slot_key_aboveStack S (j := 0) (by simp [ms]))
        (slot_data_disjoint_key S (i := 2) (j := 0) (by simp [ms]) (by simp [ms])
          (by decide) (by
            dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
            have h104 : EpochPool.size.toNat = 104 := rfl
            omega))
      rw [hICfg.2.2.2.1] at h
      exact h
    have hPOData := hPO.2.2.2.2 hSpanPool
    have hPoolTgt : (EpochPool.read post
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))).target = target.key := by
      have h := hPOData.2.2.2 (slot_key_aboveStack S (j := 1) (by simp [ms]))
        (slot_data_disjoint_key S (i := 2) (j := 1) (by simp [ms]) (by simp [ms])
          (by decide) (by
            dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
            have h104 : EpochPool.size.toNat = 104 := rfl
            omega))
      rw [hITgt.2.2.2.1] at h
      exact h
    have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
    have hEL : 0 < (cfgOf c cfg.key).epochLenSlots.toNat := by
      rw [hCfgPre] at hELPos
      exact hELPos
    have hGen : (cfgOf c cfg.key).genesisSlot.toNat ≤ c.slot.toNat := by
      rw [hCfgPre, hSlotEq] at hGenLe
      exact hGenLe
    have hEpEq : (byteArrayReadU64 ix 1).toNat =
        (c.slot.toNat - (cfgOf c cfg.key).genesisSlot.toNat) / (cfgOf c cfg.key).epochLenSlots.toNat := by
      have h := congrArg UInt64.toNat hPO.2.2.1
      rw [hIx1] at h
      unfold currentEpoch at h
      rw [hCfgPre, hSlotEq, UInt64.toNat_div, MathAuto.toNat_sub_eq hGen] at h
      exact h
    rw [runInc_of_ok hDisp, hPoolPost]
    dsimp only [PoolOpened] at hPO hPOData
    rw [hIx1, hCfgPre, hTgtPre] at hPO hPOData
    have hCapBnd : (EpochPool.read post
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))).epochMintCap.toNat ≤
        incBaseMint (cfgOf c cfg.key).initEpochMint.toNat (cfgOf c cfg.key).rampStep.toNat
          (cfgOf c cfg.key).terminalEpochMint.toNat (byteArrayReadU64 ix 1).toNat *
          tgtBound (tgtOf c target.key) / 10_000 := by
      rw [hPOData.2.1]
      exact Nat.div_le_div_right (Nat.mul_le_mul (Kit.mul_bps_div_le hPO.1)
        (incentives_effective_weight_le_reservation _ _ _ _))
    refine ⟨hPO.1, hPO.2.1, hEL, hGen,
      incentives_effective_weight_le_reservation _ _ _ _, hTgtCfg, hPoolPda, hEpEq, hPost1'.2,
      hPoolCfg, hPoolEp, hPOData.1, hPoolTgt,
      hPOData.2.1, hCapBnd, hPOData.2.2.1,
      fun k hk => commitTx_frame_full (DirtyKeys := fun k => k = pool.key) S.bounds hLive hMem.1 hk⟩
  · intro c pid cfg target pool rest sg ix ms S hLen hTag c0 hBad
    apply incRejects_of_not_ok
    intro post hDisp
    have hRun : handleInitEpochPool ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 1) (opcodeInput_of_bounds S.bounds 1 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, hp1, hc1, hc2, hPO⟩ := incentives_initEpochPool_cap_within_schedule
      ACC_MEM_LO (serializeTx c ms sg ix pid) post (sp_ge 161 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, hp2, hc1', hc2', hCfgLen, _, hPoolLen, _, hMag0, _, _, _⟩ :=
      initPool_extra (sp_ge 161 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hT := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    subst hT
    have hP := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2
    subst hP
    obtain ⟨_, hCfg2, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfg2
    have hT' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    subst hT'
    have hP' := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2'
    subst hP'
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
      have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
      rw [hPoolLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hIx1 : (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayReadU64 ix 1 :=
      serializeTx_ix_readU64 (progId := pid) S.bounds (s := serializeTx c ms sg ix pid)
        (fun _ _ => rfl) (off := 1) (by omega)
    rcases hBad with hMag | ⟨_, hGen, hNeEp⟩
    · have h := slot_readU32_eq S (j := 2) (by simp [ms]) (off := 0)
        (by
          dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      exact hMag (h.symm.trans (by simpa [u64_add_0] using hMag0))
    · have h := congrArg UInt64.toNat hPO.2.2.1
      rw [hIx1] at h
      unfold currentEpoch at h
      have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
      rw [hCfgPre, hSlotEq, UInt64.toNat_div, MathAuto.toNat_sub_eq hGen] at h
      exact hNeEp h

theorem op4_applyGovProposal_proved : Op4ApplyGovProposal := by
  constructor
  · intro c pid cfg prop applied target rest sg ix ms S hLive hLen hTag hOk
    obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
    have hRun : handleApplyGovProposal ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 4) (opcodeInput_of_bounds S.bounds 4 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, _, hp1, hc1, hc2, hc3, hApp⟩ :=
      incentives_applyGov_cpi_free_timelocked_and_schedule_immutable
        ACC_MEM_LO (serializeTx c ms sg ix pid) post (sp_ge 249 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, hp2, hc1', hc2', hc3', hCfgLen, hCfgWr, hPropLen, hAppLen, hAppWr⟩ :=
      applyGov_extra hRun
    obtain ⟨_, _, _, _, _, _, _, hpId, hc1Id, hc2Id, hc3Id, hAppIdFn⟩ :=
      applyGov_proposalId (sp_ge 249 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, hpTh, hc1Th, hc2Th, hc3Th, hTgtHdrFn⟩ :=
      applyGov_target_hdr (sp_ge 249 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, hpK0, hc1K0, hc2K0, hc3K0, hK0FieldsFn⟩ :=
      applyGov_kind0_cfg_targetKey (sp_ge 249 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, hpOwn, hc1Own, hc2Own, hc3Own, hCfgOwn0, hOwnK1Fn⟩ :=
      applyGov_owners_kind1 (sp_ge 249 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hPr := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    subst hPr
    have hAp := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2
    subst hAp
    have hTg := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) hc3
    subst hTg
    obtain ⟨_, hCfg2, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfg2
    have hPr' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    subst hPr'
    have hAp' := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2'
    subst hAp'
    have hTg' := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) hc3'
    subst hTg'
    obtain ⟨_, hCfgId, _, _⟩ := parse_eq_of_bounds S.bounds hpId
    subst hCfgId
    have hPrId := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Id
    subst hPrId
    have hApId := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2Id
    subst hApId
    have hTgId := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) hc3Id
    subst hTgId
    obtain ⟨_, hCfgTh, _, _⟩ := parse_eq_of_bounds S.bounds hpTh
    subst hCfgTh
    have hPrTh := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Th
    subst hPrTh
    have hApTh := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2Th
    subst hApTh
    have hTgTh := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) hc3Th
    subst hTgTh
    obtain ⟨_, hCfgK0, _, _⟩ := parse_eq_of_bounds S.bounds hpK0
    subst hCfgK0
    have hPrK0 := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1K0
    subst hPrK0
    have hApK0 := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2K0
    subst hApK0
    have hTgK0 := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) hc3K0
    subst hTgK0
    obtain ⟨_, hCfgOwn, _, hPidOwn⟩ := parse_eq_of_bounds S.bounds hpOwn
    subst hCfgOwn
    subst hPidOwn
    have hPrOwn := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Own
    subst hPrOwn
    have hApOwn := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2Own
    subst hApOwn
    have hTgOwn := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) hc3Own
    subst hTgOwn
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hPropSz : (c.acctOrEmpty prop.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hPropLen] at h
      exact h.symm
    have hAppSz : (c.acctOrEmpty applied.key).data.size = 80 := by
      have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
      rw [hAppLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hPropPre : GovProposal.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = propOf c prop.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).prop hPropSz).symm
    have hAppPre : AppliedProposal.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = appOf c applied.key :=
      ((bytesMatch_pre S (j := 2) (by simp [ms])).applied hAppSz).symm
    have hGeom : ApplyGeometry (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) :=
      ⟨slot_spanValid S (j := 0) (by simp [ms]) (le_size_add_pad (by decide)),
       slot_spanValid S (j := 2) (by simp [ms]) (le_size_add_pad (by decide)),
       slot_spanValid S (j := 3) (by simp [ms]) (le_size_add_pad (by decide)),
       slot_data_disjoint S (i := 2) (j := 0) (by simp [ms]) (by simp [ms]) (by decide)
         (le_size_add_pad (by decide)) (le_size_add_pad (by decide)),
       slot_data_disjoint S (i := 2) (j := 3) (by simp [ms]) (by simp [ms]) (by decide)
         (le_size_add_pad (by decide)) (le_size_add_pad (by decide)),
       slot_data_disjoint S (i := 3) (j := 0) (by simp [ms]) (by simp [ms]) (by decide)
         (le_size_add_pad (by decide)) (le_size_add_pad (by decide))⟩
    have hPostA := hApp.2.2.2.2.2.2.2.2.2.2.2.2 hGeom
    have hWO := hPostA.2.2.2.2.2.1
    have hMem := mem_eq_of_data_writesOnly S hWO
      (DirtyKeys := fun k => k = cfg.key ∨ k = applied.key ∨ k = target.key)
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · refine ⟨0, by simp [ms], Or.inl rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide)
        · refine ⟨2, by simp [ms], Or.inr (Or.inl rfl), rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide)
        · refine ⟨3, by simp [ms], Or.inr (Or.inr rfl), rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide))
    have hCfgMetaWr := slot_writable_meta S (j := 0) (by simp [ms]) hCfgWr
    have hAppMetaWr := slot_writable_meta S (j := 2) (by simp [ms]) hAppWr
    have hPostCfgM := bytesMatch_post_of_hdr_kept S hLive (j := 0) (by simp [ms]) hCfgMetaWr
      (by
        dsimp only [ms, List.getElem_cons_zero]
        omega)
      (hMem.2 0 (by simp [ms])).1 (hMem.2 0 (by simp [ms])).2
    have hPostAppM := bytesMatch_post_of_hdr_kept S hLive (j := 2) (by simp [ms]) hAppMetaWr
      (by
        dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hMem.2 2 (by simp [ms])).1 (hMem.2 2 (by simp [ms])).2
    have hCfgPost : cfgOf (commitTx c ms sg post) cfg.key =
        IncentiveConfig.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) :=
      hPostCfgM.2.cfg (by
        dsimp only [ms, List.getElem_cons_zero] at hPostCfgM ⊢
        omega)
    have hAppPost : appOf (commitTx c ms sg post) applied.key =
        AppliedProposal.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) :=
      hPostAppM.2.applied (by
        dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hPostAppM ⊢
        omega)
    have hIProp := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp [ms]))
    have hFrozen : incFrozenEq (cfgOf c cfg.key)
        (IncentiveConfig.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))) := by
      have hStep := hPostA.2.1
      rw [hCfgPre] at hStep
      rcases hStep with ⟨_, hEq, _⟩ | ⟨_, _, _, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hEq]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hEq]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
    have hEL : 0 < (cfgOf c cfg.key).epochLenSlots.toNat := by
      have h := hPostA.2.2.2.2.2.2.1
      rw [hCfgPre] at h
      exact h
    have hGen : (cfgOf c cfg.key).genesisSlot.toNat ≤ c.slot.toNat := by
      have h := hPostA.2.2.2.2.2.2.2.1
      rw [hCfgPre, hSlotEq] at h
      exact h
    have hCurU64 : currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) =
        UInt64.ofNat ((c.slot.toNat - (cfgOf c cfg.key).genesisSlot.toNat) /
          (cfgOf c cfg.key).epochLenSlots.toNat) := by
      unfold currentEpoch
      apply UInt64.toNat_inj.mp
      rw [hCfgPre, hSlotEq, UInt64.toNat_div, MathAuto.toNat_sub_eq hGen]
      have hLt : (c.slot.toNat - (cfgOf c cfg.key).genesisSlot.toNat) /
          (cfgOf c cfg.key).epochLenSlots.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.slot.toNat_lt)
      exact (Nat.mod_eq_of_lt hLt).symm
    have hCurNat : (currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat =
        (c.slot.toNat - (cfgOf c cfg.key).genesisSlot.toNat) / (cfgOf c cfg.key).epochLenSlots.toNat := by
      unfold currentEpoch
      rw [hCfgPre, hSlotEq, UInt64.toNat_div, MathAuto.toNat_sub_eq hGen]
    have hStep := hPostA.2.1
    have hFits := hApp.2.2.2.2.2.2.2.1
    rw [hCfgPre] at hFits
    have hActToNat : (currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) +
        (cfgOf c cfg.key).activationDelayEpochs).toNat =
        (c.slot.toNat - (cfgOf c cfg.key).genesisSlot.toNat) / (cfgOf c cfg.key).epochLenSlots.toNat +
          (cfgOf c cfg.key).activationDelayEpochs.toNat := by
      rw [MathAuto.toNat_add_eq hFits, hCurNat]
    have hKinds : (propOf c prop.key).actionKind = 0 ∨ (propOf c prop.key).actionKind = 1 ∨
        (propOf c prop.key).actionKind = 2 := by
      rcases hStep with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨h2, _⟩
      · exact Or.inr (Or.inl (hPropPre ▸ h1))
      · exact Or.inl (hPropPre ▸ h0)
      · exact Or.inr (Or.inr (hPropPre ▸ h2))
    obtain ⟨hAppId, hTgtPidFn⟩ := hAppIdFn hGeom
    have hTHdr : SpanValid (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) 88 := by
      have hIT := serializeTx_slot_info c ms sg ix pid S.bounds (j := 3) (by simp [ms])
        (nonDup_of_local S (j := 3) (by simp [ms]))
      have h1 := hIT.1
      have h2 := hIT.2.1
      have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have h88 : (88 : UInt64).toNat = 88 := rfl
      exact ⟨by omega, by omega⟩
    have hDTH : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
        AppliedProposal.size (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) 88 := by
      have hdpi := dataPtr_toNat_eq pid S.bounds (j := 2) (by simp [ms])
        (nonDup_of_local S (j := 2) (by simp [ms]))
      have hSz : AppliedProposal.size.toNat = 80 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      unfold spansDisjoint
      rcases slot_disjoint_ne S (i := 2) (j := 3) (by simp [ms]) (by simp [ms]) (by decide) with hlt | hgt
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    obtain ⟨hTgt0, hTgt1, hTgt2⟩ := hTgtHdrFn hGeom hTHdr hDTH
    have hActNe0 : (currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) +
        (cfgOf c cfg.key).activationDelayEpochs != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro hZ
      have h1 := congrArg UInt64.toNat hZ
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have h2 := hApp.2.2.2.2.2.1
      rw [hCfgPre] at h2
      omega
    have hICfg := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
      (nonDup_of_local S (j := 0) (by simp [ms]))
    have hIApp := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
      (nonDup_of_local S (j := 2) (by simp [ms]))
    have hITgt := serializeTx_slot_info c ms sg ix pid S.bounds (j := 3) (by simp [ms])
      (nonDup_of_local S (j := 3) (by simp [ms]))
    have hAppPda : isCanonicalIncPda TAG_INC_APPLIED cfg.key (pubkeyToBytes prop.key) pid applied.key := by
      have hCan := hApp.2.2.2.2.2.2.2.2.2.2.1 (slot_key_aboveStack S (j := 0) (by simp [ms]))
        (slot_key_aboveStack S (j := 1) (by simp [ms]))
        (progId_aboveStack S) (slot_key_aboveStack S (j := 2) (by simp [ms]))
      rw [hIApp.2.2.2.1] at hCan
      exact canonicalPda_len32_to_incPda hCan hICfg.2.2.2.1 hIProp.2.2.2.1
        (serializeTx_progId_eq c ms sg ix pid S.bounds)
    have hCfgOwner : (c.acctOrEmpty cfg.key).owner = pid := by
      rw [hICfg.2.2.2.2.1, serializeTx_progId_eq c ms sg ix pid S.bounds] at hCfgOwn0
      exact hCfgOwn0
    have hTgtOwnAbove : AboveStack (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)) 32 := by
      have h1 := hITgt.1
      have h2 := hITgt.2.1
      have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have hO : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3).toNat + 40 := MathAuto.toNat_add_eq (by omega)
      exact ⟨by omega, by omega⟩
    have hDisjAppTgtOwn : spansDisjoint
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) AppliedProposal.size
        (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)) 32 := by
      have h2 := hITgt.2.1
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have hO : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3).toNat + 40 := MathAuto.toNat_add_eq (by omega)
      have hdp2 := dataPtr_toNat_eq pid S.bounds (j := 2) (by simp [ms])
        (nonDup_of_local S (j := 2) (by simp [ms]))
      have h80 : AppliedProposal.size.toNat = 80 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      unfold spansDisjoint
      rcases slot_disjoint_ne S (i := 2) (j := 3) (by simp [ms]) (by simp [ms]) (by decide) with hlt | hgt
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hDisjAppPid : spansDisjoint
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) AppliedProposal.size
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) 32 := by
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
      have hdp2 := dataPtr_toNat_eq pid S.bounds (j := 2) (by simp [ms])
        (nonDup_of_local S (j := 2) (by simp [ms]))
      have h2Lt : 2 < (txAccSpecs c ms sg).length := by
        rw [txAccSpecs_length]
        simp [ms]
      have hnd2 := nonDup_of_local S (j := 2) (by simp [ms])
      have hStr := hv.slotsValid 2 h2Lt
      unfold ValidAccSlot at hStr
      simp only [hnd2, Bool.false_eq_true, ↓reduceIte] at hStr
      have hStrideB := accStride_bounds ((txAccSpecs c ms sg)[2]'h2Lt).dataLen
        hStr.2.2.2.2.2.2.2.2
      have hStrEq : ((txAccSpecs c ms sg)[2]'h2Lt).stride =
          (((txAccSpecs c ms sg)[2]'h2Lt).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        unfold SerializedAccSpec.stride
        simp [hnd2]
      rw [← hStrEq] at hStrideB
      have hTot := accOffsetNat_add_stride_le_total h2Lt
      have hAcc2 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2).toNat =
          ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) 2 := hv.accPtr_toNat (Nat.le_of_lt h2Lt)
      have h80 : AppliedProposal.size.toNat = 80 := rfl
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      unfold spansDisjoint
      exact Or.inl (by omega)
    obtain ⟨hOwnK0Fn, hOwnK1Fn'⟩ := hOwnK1Fn hGeom
    have hAppSz2 : AppliedProposal.size.toNat ≤ (c.acctOrEmpty (ms[2]'(by simp [ms])).key).data.size := by
      dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
      have h80 : AppliedProposal.size.toNat = 80 := rfl
      omega
    have hSpanProp := slot_spanValid S (j := 1) (by simp [ms]) (sz := GovProposal.size)
      (le_size_add_pad (by decide))
    have hDisjAP := slot_data_disjoint S (i := 2) (j := 1) (by simp [ms]) (by simp [ms]) (by decide)
      (sz1 := AppliedProposal.size) (sz2 := GovProposal.size)
      (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
    rw [runInc_of_ok hDisp, hCfgPost, hAppPost]
    dsimp only [Applied] at hApp
    rw [hCfgPre, hPropPre, hAppPre, hIProp.2.2.2.2.1, hSlotEq] at hApp
    refine ⟨hCfgOwner, hApp.1, hApp.2.1, hApp.2.2.1, hApp.2.2.2.1, hApp.2.2.2.2.1, hApp.2.2.2.2.2.1,
      hEL, hGen, hApp.2.2.2.2.2.2.1, hApp.2.2.2.2.2.2.2.2.2.1, hAppPda, hPostA.1,
      hPropPre ▸ hAppId, hFrozen, ?_, hKinds, ?_, ?_, ?_, ?_⟩
    · have hTc := hPostA.2.2.1.2.1
      rw [hCfgPre] at hTc
      exact hTc
    · intro hk0
      obtain ⟨hDL, hWr, hResLe⟩ := hTgt0 (hPropPre ▸ hk0)
      have hTgtOwner : (c.acctOrEmpty target.key).owner = pid := by
        have h := hOwnK0Fn (hPropPre ▸ hk0) hTgtOwnAbove hDisjAppTgtOwn (progId_aboveStack S) hDisjAppPid
        rw [hITgt.2.2.2.2.1, serializeTx_progId_eq c ms sg ix pid S.bounds] at h
        exact h
      obtain ⟨_, hTgtPost⟩ := slot_target_rw_of_mem S hLive (j := 3) (by simp [ms])
        (fun _ _ => rfl) hDL hWr (hMem.2 3 (by simp [ms])).1 (hMem.2 3 (by simp [ms])).2
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hTgtPost
      have hTgtPda : isCanonicalIncPda TAG_INC_TARGET cfg.key
          (pubkeyToBytes (propOf c prop.key).targetKey) pid target.key := by
        have hCan := hApp.2.2.2.2.2.2.2.2.2.2.2.1 hk0 (slot_key_aboveStack S (j := 0) (by simp [ms]))
          (slot_data_off_aboveStack S (j := 1) (by simp [ms]) (off := GovProposal.targetKeyOff) (n := 32) (by
            dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
            have hOff : GovProposal.targetKeyOff.toNat = 48 := rfl
            omega))
          (progId_aboveStack S) (slot_key_aboveStack S (j := 3) (by simp [ms]))
        rw [hITgt.2.2.2.1] at hCan
        have hK2 : readPubkey (serializeTx c ms sg ix pid)
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) + GovProposal.targetKeyOff) =
            (propOf c prop.key).targetKey := by
          rw [← hPropPre]
          rfl
        exact canonicalPda_len32_to_incPda hCan hICfg.2.2.2.1 hK2
          (serializeTx_progId_eq c ms sg ix pid S.bounds)
      have hDisjCP := slot_data_disjoint S (i := 0) (j := 1) (by simp [ms]) (by simp [ms]) (by decide)
        (sz1 := IncentiveConfig.size) (sz2 := GovProposal.size)
        (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
      have hDisjTP := slot_data_disjoint S (i := 3) (j := 1) (by simp [ms]) (by simp [ms]) (by decide)
        (sz1 := IncentiveTarget.size) (sz2 := GovProposal.size)
        (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
      have hTgtRP : (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))).receiptProgram =
          (propOf c prop.key).receiptProgram := by
        have h := (hPostA.2.2.2.2.2.2.2.2.1 (hPropPre ▸ hk0)).2 hSpanProp hDisjCP hDisjAP hDisjTP
        rw [hPropPre] at h
        exact h
      obtain ⟨hK0CfgFn, hK0TkFn⟩ := hK0FieldsFn hGeom (hPropPre ▸ hk0)
      have hTgtSz3 : IncentiveTarget.size.toNat ≤ (c.acctOrEmpty (ms[3]'(by simp [ms])).key).data.size := by
        have h := slot_dataLen_toNat S (j := 3) (by simp [ms])
        rw [hDL] at h
        have h144 : IncentiveTarget.size.toNat = 144 := rfl
        omega
      have hTgtCfg : (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))).cfg = cfg.key := by
        have h := hK0CfgFn (slot_key_aboveStack S (j := 0) (by simp [ms]))
          (slot_data_disjoint_key S (i := 2) (j := 0) (by simp [ms]) (by simp [ms]) (by decide) hAppSz2)
          (slot_data_disjoint_key S (i := 3) (j := 0) (by simp [ms]) (by simp [ms]) (by decide) hTgtSz3)
        rw [hICfg.2.2.2.1] at h
        exact h
      have hTgtTk : (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))).targetKey =
          (propOf c prop.key).targetKey := by
        have h := hK0TkFn hSpanProp hDisjAP hDisjTP
        rw [hPropPre] at h
        exact h
      have hW := hPostA.2.2.2.1 (hPropPre ▸ hk0)
      rw [hCfgPre, hPropPre] at hW
      have hAW : (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))).activeWeight = 0 :=
        congrArg Sched.active hW
      have hPW : (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))).pendingWeight =
          (propOf c prop.key).newValue := congrArg Sched.pending hW
      have hPA : (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))).pendingActivateEpoch =
          currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) +
            (cfgOf c cfg.key).activationDelayEpochs := congrArg Sched.activate hW
      have hBnd : tgtBound (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))) =
          (propOf c prop.key).newValue.toNat := by
        unfold tgtBound targetWeightBound
        rw [hAW, hPW, hPA, hActNe0, Bool.true_and]
        by_cases hPos : (0 : UInt64) < (propOf c prop.key).newValue
        · simp [hPos]
        · have hZ : (propOf c prop.key).newValue.toNat = 0 := by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
            omega
          simp [hPos, hZ]
      rcases hStep with ⟨h1, _⟩ | ⟨_, _, _, hEq⟩ | ⟨h2, _⟩
      · exact absurd ((hPropPre ▸ h1).symm.trans hk0) (by decide)
      · rw [hCfgPre, hPropPre] at hEq hResLe
        have hBps : BPS_DEN.toNat = 10_000 := rfl
        have hAddNoOv : (cfgOf c cfg.key).weightReserve.toNat + (propOf c prop.key).newValue.toNat < 2 ^ 64 := by
          omega
        rw [hTgtPost]
        have hTgtPid := hTgtPidFn (Or.inl (hPropPre ▸ hk0))
        rw [hPropPre] at hTgtPid
        refine ⟨hTgtOwner, hTgtPda, hTgtCfg, hTgtTk, hTgtRP, hAW, hPW, by rw [hPA, hActToNat],
          hTgtPid, by rw [hEq], hBnd, ?_, ?_⟩
        · rw [hEq, hBnd]
          exact MathAuto.toNat_add_eq hAddNoOv
        · rw [hEq, MathAuto.toNat_add_eq hAddNoOv]
          exact hResLe
      · exact absurd ((hPropPre ▸ h2).symm.trans hk0) (by decide)
    · intro hk1
      obtain ⟨hDL, hWr⟩ := hTgt1 (hPropPre ▸ hk1)
      obtain ⟨hTgtPre, hTgtPost⟩ := slot_target_rw_of_mem S hLive (j := 3) (by simp [ms])
        (fun _ _ => rfl) hDL hWr (hMem.2 3 (by simp [ms])).1 (hMem.2 3 (by simp [ms])).2
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hTgtPre hTgtPost
      obtain ⟨hTgtOwn1, hTgtCfg1, hTgtKey1⟩ := hOwnK1Fn' (hPropPre ▸ hk1) hTgtOwnAbove hDisjAppTgtOwn
        (progId_aboveStack S) hDisjAppPid
        (slot_key_aboveStack S (j := 0) (by simp [ms]))
        (slot_data_disjoint_key S (i := 2) (j := 0) (by simp [ms]) (by simp [ms]) (by decide) hAppSz2)
        (slot_key_aboveStack S (j := 3) (by simp [ms]))
        (slot_data_disjoint_key S (i := 2) (j := 3) (by simp [ms]) (by simp [ms]) (by decide) hAppSz2)
        hSpanProp hDisjAP
      rw [hITgt.2.2.2.2.1, serializeTx_progId_eq c ms sg ix pid S.bounds] at hTgtOwn1
      rw [hTgtPre, hICfg.2.2.2.1] at hTgtCfg1
      rw [hITgt.2.2.2.1, hPropPre] at hTgtKey1
      have hW := hPostA.2.2.2.2.1 (hPropPre ▸ hk1)
      rw [hCfgPre, hPropPre, hTgtPre] at hW
      have hAW : (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))).activeWeight =
          effValue (tgtOf c target.key).activeWeight (tgtOf c target.key).pendingWeight
            (tgtOf c target.key).pendingActivateEpoch
            (currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) :=
        congrArg Sched.active hW
      have hPW : (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))).pendingWeight =
          (propOf c prop.key).newValue := congrArg Sched.pending hW
      have hPA : (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))).pendingActivateEpoch =
          currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) +
            (cfgOf c cfg.key).activationDelayEpochs := congrArg Sched.activate hW
      have hBnd : tgtBound (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))) =
          (if (propOf c prop.key).newValue > effValue (tgtOf c target.key).activeWeight
            (tgtOf c target.key).pendingWeight (tgtOf c target.key).pendingActivateEpoch
            (currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))
          then (propOf c prop.key).newValue
          else effValue (tgtOf c target.key).activeWeight (tgtOf c target.key).pendingWeight
            (tgtOf c target.key).pendingActivateEpoch
            (currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))).toNat := by
        unfold tgtBound targetWeightBound
        rw [hAW, hPW, hPA, hActNe0, Bool.true_and]
        by_cases hGt : effValue (tgtOf c target.key).activeWeight (tgtOf c target.key).pendingWeight
            (tgtOf c target.key).pendingActivateEpoch
            (currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) <
            (propOf c prop.key).newValue
        · simp [hGt]
        · simp [hGt]
      rcases hStep with ⟨_, _, hLe, oldB, newB, hOld, hNew, hOldLe, hResEq⟩ | ⟨h0, _⟩ | ⟨h2, _⟩
      · rw [hTgtPre] at hOld
        rw [hPropPre, hTgtPre] at hNew
        rw [hCfgPre] at hOldLe hResEq
        have hOldLe' : tgtBound (tgtOf c target.key) ≤ (cfgOf c cfg.key).weightReserve.toNat := by
          unfold tgtBound
          rw [← hOld]
          exact hOldLe
        rw [hTgtPost]
        have hTgtPid := hTgtPidFn (Or.inr (hPropPre ▸ hk1))
        rw [hPropPre] at hTgtPid
        refine ⟨hTgtOwn1, hTgtCfg1, hTgtKey1, by rw [hAW, hCurU64], hPW, by rw [hPA, hActToNat],
          hTgtPid, hOldLe', ?_, hLe⟩
        rw [hResEq, hOld, hNew, hBnd]
        unfold tgtBound at hOldLe' ⊢
        omega
      · exact absurd ((hPropPre ▸ h0).symm.trans hk1) (by decide)
      · exact absurd ((hPropPre ▸ h2).symm.trans hk1) (by decide)
    · intro hk2
      rcases hStep with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨_, hEq⟩
      · exact absurd ((hPropPre ▸ h1).symm.trans hk2) (by decide)
      · exact absurd ((hPropPre ▸ h0).symm.trans hk2) (by decide)
      · rw [hCfgPre, hPropPre] at hEq
        have hWO2 := hTgt2 (hPropPre ▸ hk2)
        have hMem2 := mem_eq_of_data_writesOnly S hWO2
          (DirtyKeys := fun k => k = cfg.key ∨ k = applied.key)
          (fun w hw => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · refine ⟨0, by simp [ms], Or.inl rfl, rfl, ?_⟩
              dsimp only
              exact le_size_add_pad (by decide)
            · refine ⟨2, by simp [ms], Or.inr rfl, rfl, ?_⟩
              dsimp only
              exact le_size_add_pad (by decide))
        have hTgtNe : ¬ (target.key = cfg.key ∨ target.key = applied.key) := by
          have hNd := S.keys
          dsimp only [ms] at hNd
          simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
          rintro (hEq0 | hEq2)
          · exact hNd.1.2.2.1 hEq0.symm
          · exact hNd.2.2.1.1 hEq2.symm
        have hTgtUnch : (commitTx c ms sg post).accts target.key = c.accts target.key :=
          commitTx_frame_full (DirtyKeys := fun k => k = cfg.key ∨ k = applied.key)
            S.bounds hLive hMem2.1 hTgtNe
        have hBndEq : tgtBound (tgtOf (commitTx c ms sg post) target.key) = tgtBound (tgtOf c target.key) := by
          unfold tgtOf Chain.acctOrEmpty
          rw [hTgtUnch]
        refine ⟨by rw [hEq, hCurU64], by rw [hEq], by rw [hEq, hActToNat], by rw [hEq],
          by rw [hEq], hTgtUnch, hBndEq⟩
    · intro k hk1 hk2 hk3
      exact commitTx_frame_full (DirtyKeys := fun k => k = cfg.key ∨ k = applied.key ∨ k = target.key)
        S.bounds hLive hMem.1 (fun h => by
        rcases h with h1 | h2 | h3
        · exact hk1 h1
        · exact hk2 h2
        · exact hk3 h3)
  · intro c pid cfg prop applied target rest sg ix ms S hLen hTag c0 p0 hBad
    apply incRejects_of_not_ok
    intro post hDisp
    have hRun : handleApplyGovProposal ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 4) (opcodeInput_of_bounds S.bounds 4 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, _, hp1, hc1, hc2, hc3, hApp⟩ :=
      incentives_applyGov_cpi_free_timelocked_and_schedule_immutable
        ACC_MEM_LO (serializeTx c ms sg ix pid) post (sp_ge 249 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, hp2, hc1', hc2', _, hCfgLen, _, hPropLen, hAppLen, _⟩ :=
      applyGov_extra hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hPr := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    subst hPr
    have hAp := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2
    subst hAp
    have hTg := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) hc3
    subst hTg
    obtain ⟨_, hCfg2, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfg2
    have hPr' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    subst hPr'
    have hAp' := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2'
    subst hAp'
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hPropSz : (c.acctOrEmpty prop.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hPropLen] at h
      exact h.symm
    have hAppSz : (c.acctOrEmpty applied.key).data.size = 80 := by
      have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
      rw [hAppLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hPropPre : GovProposal.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = propOf c prop.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).prop hPropSz).symm
    have hAppPre : AppliedProposal.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = appOf c applied.key :=
      ((bytesMatch_pre S (j := 2) (by simp [ms])).applied hAppSz).symm
    dsimp only [Applied] at hApp
    rw [hCfgPre, hPropPre, hAppPre] at hApp
    have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
    rw [hSlotEq] at hApp
    rcases hBad with hP | hA | hExp
    · exact hP hApp.2.2.2.1
    · exact hA hApp.2.2.2.2.1
    · exact Nat.not_lt.mpr hExp hApp.2.2.2.2.2.2.2.2.2.1

theorem unknownOpcodeRejects_proved : UnknownOpcodeRejects := by
  intro c pid ms sg ix hB hBad
  apply incRejects_of_not_ok
  intro post hDisp
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  unfold Percolator.IncentivesModule.dispatch at hDisp
  rw [bind_ok hv.parseIxOnly_valid] at hDisp
  rcases hBad with hZero | hGe9
  · svm_symexec hDisp
    rw [hZero] at hreq
    exact absurd hreq (by decide)
  · svm_symexec hDisp
    have hPos : 0 < ix.size := by
      cases hs : ix.size with
      | zero =>
        have h0 : byteArrayRead ix 0 = 0 := by
          unfold byteArrayRead
          simp [hs]
        rw [h0] at hGe9
        exact absurd hGe9 (by decide)
      | succ _ => exact Nat.succ_pos _
    have hb := serializeTx_ix_readU8 (progId := pid) hB (s := serializeTx c ms sg ix pid)
      (fun _ _ => rfl) (off := 0) (by omega)
    dsimp only at hDisp
    rw [show UInt64.ofNat 0 = 0 from rfl] at hb
    rw [hb] at hDisp
    have hNe : ∀ k : UInt8, k.toNat < 9 → (byteArrayRead ix 0 == k) = false := fun k hk =>
      beq_false_of_ne (fun hEq => by
        rw [hEq] at hGe9
        omega)
    simp only [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide),
      hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide), hNe 7 (by decide),
      hNe 8 (by decide), Bool.false_eq_true, ↓reduceIte] at hDisp
    cases hDisp

end Percolator.Incentives.Proofs
