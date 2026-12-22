import Percolator.Incentives.Proofs.IncentivesAdmin
import LeanSVM.Verify.InputCpiSpecs

/-!
# Percolator.Incentives.Proofs.IncentivesClose

Kernel-pure proofs of Half 1 close promises (`Op6CloseReceiptCheckpoint`, `Op7CloseAppliedProposal`
including non-vacuous `AgaveTxBounds` self-drain alias rejections).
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

/-! ### 1. Shared Drain & `AgaveTxBounds` Duplicate-Slot Helpers -/

private theorem drain_mem_and_effects {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {pre s' : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    {iAcc iDest : Nat} (hAcc : iAcc < ms.length) (hDest : iDest < ms.length) (hne : iAcc ≠ iDest)
    (hAccWr : metaIsWritable ms (ms[iAcc]'hAcc).key = true)
    (hAccSz : 4 ≤ (c.acctOrEmpty (ms[iAcc]'hAcc).key).data.size)
    (hPreSp : pre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPreWO : WritesOnly (serializeTx c ms sg ix pid) pre
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc),
        UInt64.ofNat (c.acctOrEmpty (ms[iAcc]'hAcc).key).data.size)])
    (hDrain : IncentivesModule.drainClosedAccount
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc)
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest) pre = .ok () s') :
    (commitTx c ms sg s').accts (ms[iAcc]'hAcc).key = none ∧
    ((commitTx c ms sg s').acctOrEmpty (ms[iDest]'hDest).key).lamports.toNat =
      (c.acctOrEmpty (ms[iDest]'hDest).key).lamports.toNat +
        (c.acctOrEmpty (ms[iAcc]'hAcc).key).lamports.toNat ∧
    (∀ k, k ≠ (ms[iAcc]'hAcc).key → k ≠ (ms[iDest]'hDest).key →
      (commitTx c ms sg s').accts k = c.accts k) := by
  have hndAcc := nonDup_of_local S hAcc
  have hndDest := nonDup_of_local S hDest
  have hIAcc := serializeTx_slot_info c ms sg ix pid S.bounds hAcc hndAcc
  have hIDest := serializeTx_slot_info c ms sg ix pid S.bounds hDest hndDest
  have hPreMem := mem_eq_of_data_writesOnly S hPreWO (DirtyKeys := fun k => k = (ms[iAcc]'hAcc).key)
    (fun w hw => by
      simp only [List.mem_singleton] at hw
      refine ⟨iAcc, hAcc, rfl, by rw [hw], ?_⟩
      rw [hw]
      have hSz := S.bounds.2.1 (ms[iAcc]'hAcc) (List.getElem_mem hAcc)
      have hMax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
      have hMod : (UInt64.ofNat (c.acctOrEmpty (ms[iAcc]'hAcc).key).data.size).toNat =
          (c.acctOrEmpty (ms[iAcc]'hAcc).key).data.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      dsimp only
      omega)
  have hDrCopy := hDrain
  unfold IncentivesModule.drainClosedAccount at hDrCopy
  svm_symexec hDrCopy
  have hDestWr : metaIsWritable ms (ms[iDest]'hDest).key = true := by
    have hWPre : pre.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest + ABI.accIsWritableOffset) =
        (serializeTx c ms sg ix pid).mem
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest + ABI.accIsWritableOffset) := by
      have hD1 := hIDest.1
      have hD2 := hIDest.2.1
      have hP2 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest + ABI.accIsWritableOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest).toNat + 2 := by
        have h2 : ABI.accIsWritableOffset.toNat = 2 := rfl
        rw [MathAuto.toNat_add_eq (by omega), h2]
      apply hPreMem.1 _ (by omega)
      intro i hi hndi hDi
      have hEq : i = iAcc := by
        rcases Nat.lt_trichotomy i iAcc with hlt | rfl | hgt
        · refine absurd ?_
            (List.pairwise_iff_getElem.mp S.keys i iAcc (by simpa using hi) (by simpa using hAcc) hlt)
          simp only [List.getElem_map]
          exact hDi
        · rfl
        · refine absurd ?_
            (List.pairwise_iff_getElem.mp S.keys iAcc i (by simpa using hAcc) (by simpa using hi) hgt)
          simp only [List.getElem_map]
          exact hDi.symm
      subst hEq
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hxFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest)
          (c.acctOrEmpty (ms[iDest]'hDest).key).data.size
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest + ABI.accIsWritableOffset) :=
        ⟨by omega, by omega⟩
      intro hIn
      exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds hDest hAcc hne.symm hndDest hndAcc
        hIn hxFull
    exact slot_writable_meta S hDest (by
      change (serializeTx c ms sg ix pid).mem _ ≠ 0
      rw [← hWPre]
      exact hreq)
  have hA2 := hIAcc.2.1
  have hD2 := hIDest.2.1
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hAccLamNat : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc).toNat + 72 := by
    rw [MathAuto.toNat_add_eq (by omega), h72]
  have hDestLamNat : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest).toNat + 72 := by
    rw [MathAuto.toNat_add_eq (by omega), h72]
  have hdpAcc := dataPtr_toNat_eq pid S.bounds hAcc hndAcc
  have hAccMagicDisj : spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc + ABI.accLamportsOffset) 8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc)) 4 := by
    unfold spansDisjoint
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact Or.inl (by omega)
  have hLamDisj : spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc + ABI.accLamportsOffset) 8
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest + ABI.accLamportsOffset) 8 := by
    unfold spansDisjoint
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases slot_disjoint_ne S hAcc hDest hne with hlt | hgt
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hDestMagicDisj : spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest + ABI.accLamportsOffset) 8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc)) 4 := by
    unfold spansDisjoint
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rcases slot_disjoint_ne S hAcc hDest hne with hlt | hgt
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hEff := incentives_drainClosedAccount_effect hDrain (by omega) (by omega) (by omega)
    hAccMagicDisj hLamDisj hDestMagicDisj
  have hLamAccPre : pre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc + ABI.accLamportsOffset) =
      (c.acctOrEmpty (ms[iAcc]'hAcc).key).lamports :=
    (hPreMem.2 iAcc hAcc).1.trans hIAcc.2.2.2.2.2.1
  have hLamDestPre : pre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest + ABI.accLamportsOffset) =
      (c.acctOrEmpty (ms[iDest]'hDest).key).lamports :=
    (hPreMem.2 iDest hDest).1.trans hIDest.2.2.2.2.2.1
  refine ⟨commitTx_slot_reaped c ms sg s' hAccWr hAcc rfl hndAcc hEff.2.1, ?_, ?_⟩
  · rw [commitTx_acctOrEmpty_writable_lamports c ms sg s' hDestWr hDest rfl hndDest, hEff.2.2,
      MathAuto.toNat_add_eq hadd, hLamDestPre, hLamAccPre]
  · intro k hkAcc hkDest
    have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        (∀ (i : Nat) (hi : i < ms.length),
          ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = false →
          ((ms[i]'hi).key = (ms[iAcc]'hAcc).key ∨ (ms[i]'hi).key = (ms[iDest]'hDest).key) →
          ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)
              (c.acctOrEmpty (ms[i]'hi).key).data.size x) →
        s'.mem x = (serializeTx c ms sg ix pid).mem x := by
      intro x hxLo hOut
      have hNotAcc : ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iAcc)
          (c.acctOrEmpty (ms[iAcc]'hAcc).key).data.size x :=
        hOut iAcc hAcc hndAcc (Or.inl rfl)
      have hNotDest : ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) iDest)
          (c.acctOrEmpty (ms[iDest]'hDest).key).data.size x :=
        hOut iDest hDest hndDest (Or.inr rfl)
      have hDrEq : s'.mem x = pre.mem x := by
        have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        apply hframe.mem x
        intro hOr
        rcases hOr with hLt | hW
        · omega
        · have h4 : (4 : UInt64).toNat = 4 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          have hxLt := x.toNat_lt
          rcases hW with (h1 | h2) | h3
          · unfold SymExec.WSpan at h1
            exact hNotDest ⟨by omega, by omega⟩
          · unfold SymExec.WSpan at h2
            exact hNotAcc ⟨by omega, by omega⟩
          · rw [u64_add_0] at h3
            unfold SymExec.WSpan at h3
            exact hNotAcc ⟨by omega, by omega⟩
      exact hDrEq.trans (hPreMem.1 x hxLo (fun i hi hndi hDi => hOut i hi hndi (Or.inl hDi)))
    exact commitTx_frame_full S.bounds hLive
      (DirtyKeys := fun k => k = (ms[iAcc]'hAcc).key ∨ k = (ms[iDest]'hDest).key)
      hMem (fun h => h.elim hkAcc hkDest)

private theorem dup_mem_of_nonDup_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {i j : Nat} (hi : i < ms.length) (hj : j < ms.length) (hne : i ≠ j)
    (hndI : ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = false)
    (hEq : (ms[i]'hi).key = (ms[j]'hj).key) :
    (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) ≠ ABI.nonDupMarker ∧
    ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = true := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hj' : j < (txAccSpecs c ms sg).length := by
    rw [txAccSpecs_length]
    exact hj
  have hDup : ((txAccSpecs c ms sg)[j]'hj').isDup = true := by
    cases hd : ((txAccSpecs c ms sg)[j]'hj').isDup with
    | true => rfl
    | false =>
      exact absurd hEq (txAccSpecs_nonDup_key_ne c ms sg hi hj hne hndI hd)
  have hSlot := hv.slotsValid j hj'
  unfold ValidAccSlot at hSlot
  simp only [hDup, ↓reduceIte] at hSlot
  refine ⟨?_, hDup⟩
  change (serializeTx c ms sg ix pid).readU8 _ ≠ _
  rw [hSlot.1]
  exact hSlot.2

private theorem accPtr_after_data_of_lt {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {i j : Nat} (hij : i < j) (hj : j < ms.length)
    (hndI : ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ Nat.lt_trans hij hj)).isDup = false)
    {sz : UInt64} (hSz : sz.toNat ≤ ABI.maxPermittedDataIncrease.toNat) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)).toNat + sz.toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hi : i < ms.length := Nat.lt_trans hij hj
  have hi' : i < (txAccSpecs c ms sg).length := txAccSpecs_length c ms sg ▸ hi
  have hj' : j < (txAccSpecs c ms sg).length := txAccSpecs_length c ms sg ▸ hj
  have hdp := dataPtr_toNat_eq pid hB hi hndI
  have hAccNat : ∀ k (hk : k ≤ (txAccSpecs c ms sg).length),
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) k := by
    intro k hk
    unfold accPtr
    have hNW := hv.noWrap
    have hOff := accOffsetNat_le_total hk
    have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := MathAuto.toNat_add_eq (by omega)
    rw [MathAuto.toNat_add_eq (by
      rw [hAdd8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), hAdd8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hPi := hAccNat i (by omega)
  have hPj := hAccNat j (by omega)
  have hStep := accOffsetNat_succ hi'
  have hMono : accOffsetNat (txAccSpecs c ms sg) (i + 1) ≤ accOffsetNat (txAccSpecs c ms sg) j := by
    have hGen : ∀ d, i + 1 + d ≤ (txAccSpecs c ms sg).length →
        accOffsetNat (txAccSpecs c ms sg) (i + 1) ≤ accOffsetNat (txAccSpecs c ms sg) (i + 1 + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        exact Nat.le_refl _
      | succ d ih =>
        intro hle
        have h1 := ih (by omega)
        have h2 := accOffsetNat_succ (accs := txAccSpecs c ms sg) (k := i + 1 + d) (by omega)
        rw [show i + 1 + (d + 1) = i + 1 + d + 1 from by omega, h2]
        omega
    have h := hGen (j - (i + 1)) (by omega)
    rwa [show i + 1 + (j - (i + 1)) = j from by omega] at h
  have hStr := hv.slotsValid i hi'
  unfold ValidAccSlot at hStr
  simp only [hndI, Bool.false_eq_true, ↓reduceIte] at hStr
  have hStrideB := accStride_bounds ((txAccSpecs c ms sg)[i]'hi').dataLen hStr.2.2.2.2.2.2.2.2
  have hStrEq : ((txAccSpecs c ms sg)[i]'hi').stride =
      (((txAccSpecs c ms sg)[i]'hi').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride
    simp [hndI]
  rw [← hStrEq] at hStrideB
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

/-! ### 2. Op 6 (`CloseReceiptCheckpoint`) & Op 7 (`CloseAppliedProposal`) Universal Proofs -/

private theorem closeChk_extra {input : Ptr} {s s' : SvmState}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseReceiptCheckpoint input s = .ok () s') :
    ∃ n cfg ix progId chk owner dest pre, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok chk s ∧ AccountView.nextCursor chk s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dest s ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU64 (chk + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      s.readU8 (chk + ABI.accIsWritableOffset) ≠ 0 ∧
      s.mem chk = ABI.nonDupMarker ∧
      s.mem owner = ABI.nonDupMarker ∧
      pre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        WritesOnly s pre [(AccountView.dataPtr chk, ReceiptCheckpoint.size)]) ∧
      ((pre.mem dest = 0xFF ∧ IncentivesModule.drainClosedAccount chk dest pre = .ok () s') ∨
       (pre.mem dest = 2 ∧ IncentivesModule.drainClosedAccount chk owner pre = .ok () s')) := by
  unfold handleCloseReceiptCheckpoint claimOpenSlot checkRec AccountView.requireNonDup
    IncentivesModule.resolveDrainDest at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
      hreq_3, hreq_7, hreq_10, by simpa [SvmState.readU8, u64_add_0] using hreq_5,
      by simpa [SvmState.readU8, u64_add_0] using hreq_9,
      Nat.le_trans hframe.spLe hHi, fun valid => by close_writes_only hframe,
      Or.inl ⟨by simpa [SvmState.readU8, u64_add_0] using hc_1, h⟩⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
      hreq_3, hreq_7, hreq_10, by simpa [SvmState.readU8, u64_add_0] using hreq_5,
      by simpa [SvmState.readU8, u64_add_0] using hreq_9,
      Nat.le_trans hframe.spLe hHi, fun valid => by close_writes_only hframe,
      Or.inr ⟨by
        simp only [SvmState.readU8, u64_add_0] at *
        assumption, h⟩⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
      hreq_3, hreq_7, hreq_10, by simpa [SvmState.readU8, u64_add_0] using hreq_5,
      by simpa [SvmState.readU8, u64_add_0] using hreq_9,
      Nat.le_trans hframe.spLe hHi, fun valid => by close_writes_only hframe,
      Or.inl ⟨by simpa [SvmState.readU8, u64_add_0] using hc_1, h⟩⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
      hreq_3, hreq_7, hreq_10, by simpa [SvmState.readU8, u64_add_0] using hreq_5,
      by simpa [SvmState.readU8, u64_add_0] using hreq_9,
      Nat.le_trans hframe.spLe hHi, fun valid => by close_writes_only hframe,
      Or.inr ⟨by
        simp only [SvmState.readU8, u64_add_0] at *
        assumption, h⟩⟩

theorem op6_closeReceiptCheckpoint_proved : Op6CloseReceiptCheckpoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro c pid cfg chk owner dest rest sg ix ms S hLive hLen hTag hOk
    obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
    have hRun : handleCloseReceiptCheckpoint ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 6) (opcodeInput_of_bounds S.bounds 6 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, _, _, hp1, hc1, hc2, hc3, hOwnSg, hChkCfg, hChkOwn, hDue, hClm,
      _, _, _⟩ := incentives_closeReceiptCheckpoint_owner_signed_and_drains
        ACC_MEM_LO (serializeTx c ms sg ix pid) post (sp_ge 41 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, pre, hp2, hc1', hc2', hc3', hCfgLen, hChkLen, hChkWr, _, _,
      hPreSp, hPreWO, hDrBranch⟩ := closeChk_extra (sp_ge 41 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hC := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    have hO := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hC ▸ hc2)
    have hD := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hO ▸ hc3)
    subst hC
    subst hO
    subst hD
    obtain ⟨_, hCfgEq, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfgEq
    have hC' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    have hO' := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hC' ▸ hc2')
    have hD' := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hO' ▸ hc3')
    subst hC'
    subst hO'
    subst hD'
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hChkLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hChkPre : ReceiptCheckpoint.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = chkOf c chk.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).chk hChkSz).symm
    have hICfg := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
      (nonDup_of_local S (j := 0) (by simp [ms]))
    have hIOwn := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
      (nonDup_of_local S (j := 2) (by simp [ms]))
    have hIDest := serializeTx_slot_info c ms sg ix pid S.bounds (j := 3) (by simp [ms])
      (nonDup_of_local S (j := 3) (by simp [ms]))
    have hSpanChk := slot_spanValid S (j := 1) (by simp [ms]) (sz := ReceiptCheckpoint.size)
      (le_size_add_pad (by decide))
    have hPreDestEq : pre.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) =
        (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) := by
      have hAfter := accPtr_after_data_of_lt S.bounds (pid := pid) (i := 1) (j := 3) (by decide)
        (by simp [ms]) (nonDup_of_local S (j := 1) (by simp [ms])) (sz := ReceiptCheckpoint.size)
        (by decide)
      have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have hD1 := hIDest.1
      have hSp := sp_le (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid)
      refine (hPreWO hSpanChk) _ (by omega) (fun w hw hwx => ?_)
      simp only [List.mem_singleton] at hw
      rw [hw] at hwx
      dsimp only [inSpan, inSpanNat, Nat.zero_add, Nat.reduceAdd] at hwx
      omega
    have hDrain : IncentivesModule.drainClosedAccount
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) pre =
        .ok () post := by
      rcases hDrBranch with ⟨_, hDr⟩ | ⟨hEq2, _⟩
      · exact hDr
      · have hFF : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) =
            ABI.nonDupMarker := hIDest.2.2.1
        exact absurd (hFF.symm.trans (hPreDestEq.symm.trans hEq2)) (by decide)
    have hChkMetaWr := slot_writable_meta S (j := 1) (by simp [ms]) hChkWr
    have hPreWO' : WritesOnly (serializeTx c ms sg ix pid) pre
        [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1),
          UInt64.ofNat (c.acctOrEmpty chk.key).data.size)] := by
      rw [hChkSz]
      exact hPreWO hSpanChk
    have hDrEff := drain_mem_and_effects S hLive (iAcc := 1) (iDest := 3) (by simp [ms]) (by simp [ms])
      (by decide) hChkMetaWr (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hChkSz]
        decide) hPreSp hPreWO' hDrain
    have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
    rw [runInc_of_ok hDisp]
    rw [hChkPre, hICfg.2.2.2.1] at hChkCfg
    rw [hChkPre, hIOwn.2.2.2.1] at hChkOwn
    rw [hCfgPre, hChkPre, hSlotEq] at hDue
    rw [hChkPre] at hClm
    have hIxLen : (UInt64.ofNat ix.size).toNat = ix.size := by
      have hB2 := S.bounds.2.2
      exact Nat.mod_eq_of_lt (by omega)
    have hClm' : (chkOf c chk.key).hasClaimed = 1 ∨ (chkOf c chk.key).epochScore = 0 ∨
        (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) = 1 := by
      rcases hClm with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ?_)
        rw [hIxLen] at h3
        by_cases h2le : 2 ≤ ix.size
        · simp only [h2le, ↓reduceIte] at h3 ⊢
          have hb := serializeTx_ix_readU8 (progId := pid) S.bounds (s := serializeTx c ms sg ix pid)
            (fun _ _ => rfl) (off := 1) (by omega)
          exact hb.symm.trans h3
        · simp only [h2le, ↓reduceIte] at h3
          exact absurd h3 (by decide)
    exact ⟨(slot_signer_iff S (j := 2) (by simp [ms])).mp hOwnSg, hChkCfg, hChkOwn, hDue, hClm',
      hDrEff.1, hDrEff.2.1, hDrEff.2.2⟩
  · intro c pid cfg chk owner dest rest sg ix ms S hLen hTag c0 k0 hBad
    apply incRejects_of_not_ok
    intro post hDisp
    have hRun : handleCloseReceiptCheckpoint ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 6) (opcodeInput_of_bounds S.bounds 6 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, _, _, hp1, hc1, hc2, _, hOwnSg, _, hChkOwn, hDue, _, _, _, _⟩ :=
      incentives_closeReceiptCheckpoint_owner_signed_and_drains
        ACC_MEM_LO (serializeTx c ms sg ix pid) post (sp_ge 41 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, _, hp2, hc1', _, _, hCfgLen, hChkLen, _, _, _, _, _, _⟩ :=
      closeChk_extra (sp_ge 41 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hC := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    have hO := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hC ▸ hc2)
    subst hC
    subst hO
    obtain ⟨_, hCfgEq, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfgEq
    have hC' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    subst hC'
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hChkLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hChkPre : ReceiptCheckpoint.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = chkOf c chk.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).chk hChkSz).symm
    have hIOwn := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
      (nonDup_of_local S (j := 2) (by simp [ms]))
    have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
    rcases hBad with hNoSg | hOwnNe | hEarly
    · exact hNoSg ((slot_signer_iff S (j := 2) (by simp [ms])).mp hOwnSg)
    · rw [hChkPre, hIOwn.2.2.2.1] at hChkOwn
      exact hOwnNe hChkOwn
    · rw [hCfgPre, hChkPre, hSlotEq] at hDue
      exact Nat.not_le.mpr hEarly hDue
  · intro c pid cfg chk owner dest rest sg ix ms hB hLen hTag hAlias
    apply incRejects_of_not_ok
    intro post hDisp
    have hRun : handleCloseReceiptCheckpoint ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 6) (opcodeInput_of_bounds hB 6 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, pre, hp, hc1, hc2, hc3, _, _, _, hChkFF, _, _, hPreWO, hDrBranch⟩ :=
      closeChk_extra (sp_ge 41 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds hB hp
    have hC := nextCursor_eq_of_bounds hB (j := 0) (by simp [ms]) hc1
    have hO := nextCursor_eq_of_bounds hB (j := 1) (by simp [ms]) (hC ▸ hc2)
    have hD := nextCursor_eq_of_bounds hB (j := 2) (by simp [ms]) (hO ▸ hc3)
    subst hC
    subst hO
    subst hD
    have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
    have h1Lt : 1 < (txAccSpecs c ms sg).length := by
      rw [txAccSpecs_length]
      simp [ms]
    have h3Lt : 3 < (txAccSpecs c ms sg).length := by
      rw [txAccSpecs_length]
      simp [ms]
    have hChkNonDup : ((txAccSpecs c ms sg)[1]'h1Lt).isDup = false :=
      nonDup_of_marker_on_validInput hv h1Lt hChkFF
    have hDup := dup_mem_of_nonDup_eq hB (pid := pid) (i := 1) (j := 3) (by simp [ms]) (by simp [ms])
      (by decide) hChkNonDup hAlias
    have hI1 := serializeTx_slot_info c ms sg ix pid hB (j := 1) (by simp [ms]) hChkNonDup
    have hdp1 := dataPtr_toNat_eq pid hB (j := 1) (by simp [ms]) hChkNonDup
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hSpanChk : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
        ReceiptCheckpoint.size := by
      have h1 := hI1.1
      have h2 := hI1.2.1
      have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      exact ⟨by omega, by omega⟩
    have hAfter := accPtr_after_data_of_lt hB (pid := pid) (i := 1) (j := 3) (by decide)
      (by simp [ms]) hChkNonDup (sz := ReceiptCheckpoint.size) (by decide)
    have hSp := sp_le (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid)
    have hPreMem : pre.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) =
        (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) := by
      refine (hPreWO hSpanChk) _ (by omega) (fun w hw hwx => ?_)
      simp only [List.mem_singleton] at hw
      rw [hw] at hwx
      dsimp only [inSpan, inSpanNat, Nat.zero_add, Nat.reduceAdd] at hwx
      omega
    rcases hDrBranch with ⟨hFF, _⟩ | ⟨hEq2, _⟩
    · exact hDup.1 (hPreMem.symm.trans hFF)
    · have hSlot3 := hv.slotsValid 3 h3Lt
      unfold ValidAccSlot at hSlot3
      simp only [hDup.2, ↓reduceIte] at hSlot3
      have hIdx2 : ((txAccSpecs c ms sg)[3]'h3Lt).dupIdx = UInt8.ofNat 2 :=
        hSlot3.1.symm.trans (hPreMem.symm.trans hEq2)
      have hMax : MAX_TX_ACCOUNTS ≤ 255 := by decide
      have hLen255 : ms.length ≤ 255 := by
        have hCnt := hB.1
        omega
      have hRes := txAccSpecs_dup_key_eq c ms sg hLen255 (k := 3) (prev := 2)
        (by simp [ms]) (by simp [ms]) hDup.2 hIdx2
      have hKeyEq : (ms[1]'(by simp [ms])).key = (ms[2]'(by simp [ms])).key :=
        hAlias.trans hRes.2.1
      exact txAccSpecs_nonDup_key_ne c ms sg (by simp [ms]) (by simp [ms]) (by decide)
        hChkNonDup hRes.2.2 hKeyEq

private theorem closeApp_extra {input : Ptr} {s s' : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseAppliedProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied dest pre, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok prop s ∧ AccountView.nextCursor prop s = .ok applied s ∧
      AccountView.nextCursor applied s = .ok dest s ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU64 (applied + ABI.accDataLenOffset) = AppliedProposal.size ∧
      s.readU8 (applied + ABI.accIsWritableOffset) ≠ 0 ∧
      s.mem applied = ABI.nonDupMarker ∧
      pre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (SpanValid (AccountView.dataPtr applied) AppliedProposal.size →
        WritesOnly s pre [(AccountView.dataPtr applied, AppliedProposal.size)]) ∧
      IncentivesModule.drainClosedAccount applied dest pre = .ok () s' := by
  unfold handleCloseAppliedProposal applyDeadlineSlot checkRec AccountView.requireNonDup
    checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
    hreq_3, hreq_8, hreq_10, by simpa [SvmState.readU8, u64_add_0] using hreq_6,
    Nat.le_trans hframe.spLe hHi, fun valid => by close_writes_only hframe, h⟩

theorem op7_closeAppliedProposal_proved : Op7CloseAppliedProposal := by
  refine ⟨?_, ?_, ?_⟩
  · intro c pid cfg prop applied dest rest sg ix ms S hLive hLen hTag hOk
    obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
    have hRun : handleCloseAppliedProposal ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 7) (opcodeInput_of_bounds S.bounds 7 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, entry, _, hp1, hc1, hc2, hc3, hFEntry, hPropOwn, hPropLen, hPropMag,
      hPropRealm, hAppCfg, _, hIdEq, _, hDue, _, _⟩ :=
      incentives_closeAppliedProposal_drains_after_deadline
        ACC_MEM_LO (serializeTx c ms sg ix pid) post (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, pre, hp2, hc1', hc2', hc3', hCfgLen, hAppLen, hAppWr, _,
      hPreSp, hPreWO, hDrain⟩ := closeApp_extra (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hPr := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    have hAp := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hPr ▸ hc2)
    have hDe := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hAp ▸ hc3)
    subst hPr
    subst hAp
    subst hDe
    obtain ⟨_, hCfgEq, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfgEq
    have hPr' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    have hAp' := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hPr' ▸ hc2')
    have hDe' := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hAp' ▸ hc3')
    subst hPr'
    subst hAp'
    subst hDe'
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
    have hSpanCfg := slot_spanValid S (j := 0) (by simp [ms]) (sz := IncentiveConfig.size)
      (le_size_add_pad (by decide))
    have hSpanProp := slot_spanValid S (j := 1) (by simp [ms]) (sz := GovProposal.size)
      (le_size_add_pad (by decide))
    have hSpanApp := slot_spanValid S (j := 2) (by simp [ms]) (sz := AppliedProposal.size)
      (le_size_add_pad (by decide))
    have hCfgEntry : IncentiveConfig.read entry
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      (IncentiveConfig.read_congr hSpanCfg fun x hx =>
        input_mem_kept hFEntry sp_le x (Nat.not_lt_of_ge (Nat.le_trans hSpanCfg.1 hx.1))).trans
        ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hPropEntry : GovProposal.read entry
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = propOf c prop.key :=
      (GovProposal.read_congr hSpanProp fun x hx =>
        input_mem_kept hFEntry sp_le x (Nat.not_lt_of_ge (Nat.le_trans hSpanProp.1 hx.1))).trans
        ((bytesMatch_pre S (j := 1) (by simp [ms])).prop hPropSz).symm
    have hAppEntry : AppliedProposal.read entry
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = appOf c applied.key :=
      (AppliedProposal.read_congr hSpanApp fun x hx =>
        input_mem_kept hFEntry sp_le x (Nat.not_lt_of_ge (Nat.le_trans hSpanApp.1 hx.1))).trans
        ((bytesMatch_pre S (j := 2) (by simp [ms])).applied hAppSz).symm
    have hICfg := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
      (nonDup_of_local S (j := 0) (by simp [ms]))
    have hIProp := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp [ms]))
    have hAppMetaWr := slot_writable_meta S (j := 2) (by simp [ms]) hAppWr
    have hPreWO' : WritesOnly (serializeTx c ms sg ix pid) pre
        [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2),
          UInt64.ofNat (c.acctOrEmpty applied.key).data.size)] := by
      rw [hAppSz]
      exact hPreWO hSpanApp
    have hDrEff := drain_mem_and_effects S hLive (iAcc := 2) (iDest := 3) (by simp [ms]) (by simp [ms])
      (by decide) hAppMetaWr (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hAppSz]
        decide) hPreSp hPreWO' hDrain
    rw [runInc_of_ok hDisp]
    rw [hPropEntry, hAppEntry] at hIdEq
    rw [hCfgEntry, hPropEntry, hFEntry.slotEq] at hDue
    refine ⟨?_, ?_, ?_, ?_, hIdEq, hDue, hDrEff.1, hDrEff.2.1, hDrEff.2.2⟩
    · have h := slot_readPubkey_eq S (j := 0) (by simp [ms]) (off := 40) (by
        simp only [ms, List.getElem_cons_zero]
        omega)
      rw [hIProp.2.2.2.2.1] at hPropOwn
      exact hPropOwn.trans h
    · have h := slot_readU32_eq S (j := 1) (by simp [ms]) (off := 0) (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at h
      simpa [propOf, GovProposal.readBytes, u64_add_0] using h.symm.trans hPropMag
    · have h1 := slot_readPubkey_eq S (j := 1) (by simp [ms]) (off := 8) (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      have h2 := slot_readPubkey_eq S (j := 0) (by simp [ms]) (off := 72) (by
        simp only [ms, List.getElem_cons_zero]
        omega)
      exact h1.symm.trans (hPropRealm.trans h2)
    · have h := slot_readPubkey_eq S (j := 2) (by simp [ms]) (off := 8) (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      rw [hICfg.2.2.2.1] at hAppCfg
      exact h.symm.trans hAppCfg
  · intro c pid cfg prop applied dest rest sg ix ms S hLen hTag c0 p0 hBad
    apply incRejects_of_not_ok
    intro post hDisp
    have hRun : handleCloseAppliedProposal ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 7) (opcodeInput_of_bounds S.bounds 7 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, entry, _, hp1, hc1, hc2, _, hFEntry, _, hPropLen, _, _, _, _, hIdEq,
      _, hDue, _, _⟩ := incentives_closeAppliedProposal_drains_after_deadline
        ACC_MEM_LO (serializeTx c ms sg ix pid) post (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, _, hp2, hc1', hc2', _, hCfgLen, hAppLen, _, _, _, _, _⟩ :=
      closeApp_extra (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hPr := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    have hAp := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hPr ▸ hc2)
    subst hPr
    subst hAp
    obtain ⟨_, hCfgEq, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfgEq
    have hPr' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    have hAp' := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hPr' ▸ hc2')
    subst hPr'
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
    have hSpanCfg := slot_spanValid S (j := 0) (by simp [ms]) (sz := IncentiveConfig.size)
      (le_size_add_pad (by decide))
    have hSpanProp := slot_spanValid S (j := 1) (by simp [ms]) (sz := GovProposal.size)
      (le_size_add_pad (by decide))
    have hSpanApp := slot_spanValid S (j := 2) (by simp [ms]) (sz := AppliedProposal.size)
      (le_size_add_pad (by decide))
    have hCfgEntry : IncentiveConfig.read entry
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      (IncentiveConfig.read_congr hSpanCfg fun x hx =>
        input_mem_kept hFEntry sp_le x (Nat.not_lt_of_ge (Nat.le_trans hSpanCfg.1 hx.1))).trans
        ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hPropEntry : GovProposal.read entry
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = propOf c prop.key :=
      (GovProposal.read_congr hSpanProp fun x hx =>
        input_mem_kept hFEntry sp_le x (Nat.not_lt_of_ge (Nat.le_trans hSpanProp.1 hx.1))).trans
        ((bytesMatch_pre S (j := 1) (by simp [ms])).prop hPropSz).symm
    have hAppEntry : AppliedProposal.read entry
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = appOf c applied.key :=
      (AppliedProposal.read_congr hSpanApp fun x hx =>
        input_mem_kept hFEntry sp_le x (Nat.not_lt_of_ge (Nat.le_trans hSpanApp.1 hx.1))).trans
        ((bytesMatch_pre S (j := 2) (by simp [ms])).applied hAppSz).symm
    rw [hPropEntry, hAppEntry] at hIdEq
    rw [hCfgEntry, hPropEntry, hFEntry.slotEq] at hDue
    rcases hBad with hIdNe | hEarly
    · exact hIdNe hIdEq
    · exact Nat.not_le.mpr hEarly hDue
  · intro c pid cfg prop applied dest rest sg ix ms hB hLen hTag hAlias
    apply incRejects_of_not_ok
    intro post hDisp
    have hRun : handleCloseAppliedProposal ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 7) (opcodeInput_of_bounds hB 7 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, pre, hp, hc1, hc2, hc3, _, _, _, hAppFF, _, hPreWO, hDrain⟩ :=
      closeApp_extra (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds hB hp
    have hPr := nextCursor_eq_of_bounds hB (j := 0) (by simp [ms]) hc1
    have hAp := nextCursor_eq_of_bounds hB (j := 1) (by simp [ms]) (hPr ▸ hc2)
    have hDe := nextCursor_eq_of_bounds hB (j := 2) (by simp [ms]) (hAp ▸ hc3)
    subst hPr
    subst hAp
    subst hDe
    have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
    have h2Lt : 2 < (txAccSpecs c ms sg).length := by
      rw [txAccSpecs_length]
      simp [ms]
    have h2NonDup : ((txAccSpecs c ms sg)[2]'h2Lt).isDup = false :=
      nonDup_of_marker_on_validInput hv h2Lt hAppFF
    have hDup := dup_mem_of_nonDup_eq hB (pid := pid) (i := 2) (j := 3) (by simp [ms]) (by simp [ms])
      (by decide) h2NonDup hAlias
    unfold IncentivesModule.drainClosedAccount AccountView.requireNonDup at hDrain
    simp only [bind_assoc] at hDrain
    svm_symexec hDrain
    have hDestFF : pre.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) = ABI.nonDupMarker := by
      simpa [SvmState.readU8, u64_add_0] using hreq
    have hI2 := serializeTx_slot_info c ms sg ix pid hB (j := 2) (by simp [ms]) h2NonDup
    have hdp2 := dataPtr_toNat_eq pid hB (j := 2) (by simp [ms]) h2NonDup
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hSpanApp : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
        AppliedProposal.size := by
      have h1 := hI2.1
      have h2 := hI2.2.1
      have h80 : AppliedProposal.size.toNat = 80 := rfl
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      exact ⟨by omega, by omega⟩
    have hAfter := accPtr_after_data_of_lt hB (pid := pid) (i := 2) (j := 3) (by decide)
      (by simp [ms]) h2NonDup (sz := AppliedProposal.size) (by decide)
    have hSp := sp_le (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid)
    have hPreMem : pre.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) =
        (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) := by
      refine (hPreWO hSpanApp) _ (by omega) (fun w hw hwx => ?_)
      simp only [List.mem_singleton] at hw
      rw [hw] at hwx
      dsimp only [inSpan, inSpanNat, Nat.zero_add, Nat.reduceAdd] at hwx
      omega
    exact hDup.1 (hPreMem.symm.trans hDestFF)

private theorem veto_extra {input : Ptr} {s s' : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoPendingActivation input s = .ok () s') :
    ∃ n cfg ix progId origProp target s1, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok origProp s ∧
      AccountView.nextCursor origProp s = .ok target s ∧
      SymExec.SymFrame (fun _ => False) s s1 ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (origProp + ABI.accDataLenOffset) = GovProposal.size ∧
      ((GovProposal.read s (AccountView.dataPtr origProp)).actionKind = 2 →
        SpanValid (AccountView.dataPtr cfg) IncentiveConfig.size →
        WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size)]) ∧
      ((GovProposal.read s (AccountView.dataPtr origProp)).actionKind ≠ 2 →
        s1.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
        s1.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
        (SpanValid (AccountView.dataPtr cfg) IncentiveConfig.size →
          SpanValid (AccountView.dataPtr target) IncentiveTarget.size →
          tgtBound (IncentiveTarget.read s (AccountView.dataPtr target)) ≤
            (IncentiveConfig.read s (AccountView.dataPtr cfg)).weightReserve.toNat ∧
          (IncentiveConfig.read s (AccountView.dataPtr cfg)).weightReserve.toNat -
            tgtBound (IncentiveTarget.read s (AccountView.dataPtr target)) +
            (IncentiveTarget.read s (AccountView.dataPtr target)).activeWeight.toNat < 2 ^ 64)) := by
  unfold handleVetoPendingActivation checkRec checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  rotate_left 3
  cases h
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, s₁, hparse, hcursor, hcursor_1, hF₁,
      hreq_2, hreq_4, hreq_6, fun _ validCfg => by close_writes_only hframe, fun hne => absurd hc hne⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, s₁, hparse, hcursor, hcursor_1, hF₁,
      hreq_2, hreq_4, hreq_6, fun h2 _ => absurd h2 hc, fun _ => ⟨hreq_12, hreq_14, fun validCfg validTarget => ?_⟩⟩
    have hc2 : (IncentiveConfig.read s₂ (AccountView.dataPtr v.2.1)).weightReserve =
        (IncentiveConfig.read s (AccountView.dataPtr v.2.1)).weightReserve := by svm_struct_update
    have ht2 : IncentiveTarget.read s₂ (AccountView.dataPtr target) =
        IncentiveTarget.read s (AccountView.dataPtr target) := by svm_struct_update
    have hAW : s₂.readU64 (AccountView.dataPtr target + IncentiveTarget.activeWeightOff) =
        (IncentiveTarget.read s (AccountView.dataPtr target)).activeWeight := congrArg IncentiveTarget.activeWeight ht2
    have hPW : s₂.readU64 (AccountView.dataPtr target + IncentiveTarget.pendingWeightOff) =
        (IncentiveTarget.read s (AccountView.dataPtr target)).pendingWeight :=
        congrArg IncentiveTarget.pendingWeight ht2
    have hPA : s₂.readU64 (AccountView.dataPtr target + IncentiveTarget.pendingActivateEpochOff) =
        (IncentiveTarget.read s (AccountView.dataPtr target)).pendingActivateEpoch :=
      congrArg IncentiveTarget.pendingActivateEpoch ht2
    have hWR : s₂.readU64 (v.2.1.dataPtr + IncentiveConfig.weightReserveOff) =
        (IncentiveConfig.read s (AccountView.dataPtr v.2.1)).weightReserve := hc2
    rw [hAW, hPW, hPA, hWR] at hsub_1 hadd
    rw [MathAuto.toNat_sub_eq hsub_1] at hadd
    exact ⟨hsub_1, hadd⟩
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, s₁, hparse, hcursor, hcursor_1, hF₁,
      hreq_2, hreq_4, hreq_6, fun h2 _ => absurd h2 hc, fun _ => ⟨hreq_12, hreq_14, fun validCfg validTarget => ?_⟩⟩
    have hc1 : (IncentiveConfig.read s₁ (AccountView.dataPtr v.2.1)).weightReserve =
        (IncentiveConfig.read s (AccountView.dataPtr v.2.1)).weightReserve := by svm_struct_update
    have ht1 : IncentiveTarget.read s₁ (AccountView.dataPtr target) =
        IncentiveTarget.read s (AccountView.dataPtr target) := by svm_struct_update
    have hAW : s₁.readU64 (AccountView.dataPtr target + IncentiveTarget.activeWeightOff) =
        (IncentiveTarget.read s (AccountView.dataPtr target)).activeWeight := congrArg IncentiveTarget.activeWeight ht1
    have hPW : s₁.readU64 (AccountView.dataPtr target + IncentiveTarget.pendingWeightOff) =
        (IncentiveTarget.read s (AccountView.dataPtr target)).pendingWeight :=
        congrArg IncentiveTarget.pendingWeight ht1
    have hPA : s₁.readU64 (AccountView.dataPtr target + IncentiveTarget.pendingActivateEpochOff) =
        (IncentiveTarget.read s (AccountView.dataPtr target)).pendingActivateEpoch :=
      congrArg IncentiveTarget.pendingActivateEpoch ht1
    have hWR : s₁.readU64 (v.2.1.dataPtr + IncentiveConfig.weightReserveOff) =
        (IncentiveConfig.read s (AccountView.dataPtr v.2.1)).weightReserve := hc1
    rw [hAW, hPW, hPA, hWR] at hsub hadd
    rw [MathAuto.toNat_sub_eq hsub] at hadd
    exact ⟨hsub, hadd⟩

theorem op8_vetoPendingActivation_proved : Op8VetoPendingActivation := by
  constructor
  · intro c pid cfg origProp target rest sg ix ms S hLive hLen hTag hOk
    obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
    have hRun : handleVetoPendingActivation ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 8) (opcodeInput_of_bounds S.bounds 8 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, hp1, hc1, hc2, hVP⟩ :=
      incentives_vetoPendingActivation_spec ACC_MEM_LO (serializeTx c ms sg ix pid) post
        (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, s1, hp2, hc1', hc2', hFs1, hCfgLen, hCfgWr, hPropLen, hWO2Fn, hTgtInfo⟩ :=
      veto_extra (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, hpOwn, hc1Own, hc2Own, hCfgOwn0, hTgtOwnCfgFn⟩ :=
      veto_owners_cfg (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hPr := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    subst hPr
    have hTg := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2
    subst hTg
    obtain ⟨_, hCfg2, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfg2
    have hPr' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    subst hPr'
    have hTg' := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2'
    subst hTg'
    obtain ⟨_, hCfgOwn, _, hPidOwn⟩ := parse_eq_of_bounds S.bounds hpOwn
    subst hCfgOwn
    subst hPidOwn
    have hPrOwn := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Own
    subst hPrOwn
    have hTgOwn := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2Own
    subst hTgOwn
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hPropSz : (c.acctOrEmpty origProp.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hPropLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hPropPre : GovProposal.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = propOf c origProp.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).prop hPropSz).symm
    have hPostV := hVP.2.2.2.2.2.2.2.2.2
      (slot_spanValid S (j := 0) (by simp [ms]) (le_size_add_pad (by decide)))
      (slot_spanValid S (j := 2) (by simp [ms]) (le_size_add_pad (by decide)))
      (slot_data_disjoint S (i := 2) (j := 0) (by simp [ms]) (by simp [ms]) (by decide)
        (le_size_add_pad (by decide)) (le_size_add_pad (by decide)))
    have hMem := mem_eq_of_data_writesOnly S hPostV.1
      (DirtyKeys := fun k => k = cfg.key ∨ k = target.key)
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · refine ⟨0, by simp [ms], Or.inl rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide)
        · refine ⟨2, by simp [ms], Or.inr rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide))
    have hCfgMetaWr := slot_writable_meta S (j := 0) (by simp [ms]) hCfgWr
    have hPostCfgM := bytesMatch_post_of_hdr_kept S hLive (j := 0) (by simp [ms]) hCfgMetaWr
      (by
        dsimp only [ms, List.getElem_cons_zero]
        omega)
      (hMem.2 0 (by simp [ms])).1 (hMem.2 0 (by simp [ms])).2
    have hCfgPost : cfgOf (commitTx c ms sg post) cfg.key =
        IncentiveConfig.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) :=
      hPostCfgM.2.cfg (by
        dsimp only [ms, List.getElem_cons_zero] at hPostCfgM ⊢
        omega)
    have hIProp := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp [ms]))
    have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
    dsimp only [VetoPending] at hVP hPostV
    rw [hCfgPre, hPropPre, hIProp.2.2.2.2.1, hSlotEq] at hVP
    have hCurEq : (currentEpoch (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat =
        (c.slot.toNat - (cfgOf c cfg.key).genesisSlot.toNat) / (cfgOf c cfg.key).epochLenSlots.toNat := by
      unfold currentEpoch
      rw [hCfgPre, hSlotEq, UInt64.toNat_div, MathAuto.toNat_sub_eq hVP.2.2.2.2.2.1]
    have hFrozen : incFrozenEq (cfgOf c cfg.key)
        (IncentiveConfig.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))) := by
      rcases hVP.2.2.2.2.2.2.1 with hk2 | hk0 | hk1
      · have h := (hPostV.2.2.2.2.1 (hPropPre ▸ hk2)).2.2.1
        rw [hCfgPre] at h
        rw [h]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have h := (hPostV.2.2.2.2.2.1 (hPropPre ▸ hk0)).2.2.2.2.1
        rw [hCfgPre] at h
        rw [h]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have h := (hPostV.2.2.2.2.2.2 (hPropPre ▸ hk1)).2.2.1
        rw [hCfgPre] at h
        rw [h]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hICfg := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
      (nonDup_of_local S (j := 0) (by simp [ms]))
    have hITgt := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
      (nonDup_of_local S (j := 2) (by simp [ms]))
    have hCfgOwner : (c.acctOrEmpty cfg.key).owner = pid := by
      rw [hICfg.2.2.2.2.1, serializeTx_progId_eq c ms sg ix pid S.bounds] at hCfgOwn0
      exact hCfgOwn0
    have hTgtOwnAbove : AboveStack (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) 32 := by
      have h1 := hITgt.1
      have h2 := hITgt.2.1
      have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have hO : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2).toNat + 40 := MathAuto.toNat_add_eq (by omega)
      exact ⟨by omega, by omega⟩
    rw [runInc_of_ok hDisp, hCfgPost]
    refine ⟨hCfgOwner, hVP.1, hVP.2.1, hVP.2.2.1, hVP.2.2.2.1, hVP.2.2.2.2.1, hVP.2.2.2.2.2.1, hFrozen,
      hVP.2.2.2.2.2.2.1, ?_, ?_, ?_,
      fun k hk1 hk2 => commitTx_frame_full (DirtyKeys := fun k => k = cfg.key ∨ k = target.key)
        S.bounds hLive hMem.1 (fun h => h.elim hk1 hk2)⟩
    · intro hk2
      have h := hPostV.2.2.2.2.1 (hPropPre ▸ hk2)
      rw [hCfgPre, hPropPre, hCurEq] at h
      have hWO2 := hWO2Fn (hPropPre ▸ hk2)
        (slot_spanValid S (j := 0) (by simp [ms]) (le_size_add_pad (by decide)))
      have hMem2 := mem_eq_of_data_writesOnly S hWO2 (DirtyKeys := fun k => k = cfg.key)
        (fun w hw => by
          simp only [List.mem_singleton] at hw
          subst hw
          refine ⟨0, by simp [ms], rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide))
      have hTgtNe : target.key ≠ cfg.key := by
        have hNd := S.keys
        dsimp only [ms] at hNd
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
        exact fun hEq => hNd.1.2.1 hEq.symm
      have hTgtUnch : (commitTx c ms sg post).accts target.key = c.accts target.key :=
        commitTx_frame_full (DirtyKeys := fun k => k = cfg.key) S.bounds hLive hMem2.1 hTgtNe
      have hBndEq : tgtBound (tgtOf (commitTx c ms sg post) target.key) = tgtBound (tgtOf c target.key) := by
        unfold tgtOf Chain.acctOrEmpty
        rw [hTgtUnch]
      refine ⟨h.1, h.2.1, by rw [h.2.2.1], by rw [h.2.2.1], by rw [h.2.2.1], by rw [h.2.2.1],
        hTgtUnch, hBndEq⟩
    · intro hk0
      have hNe2 : (GovProposal.read (serializeTx c ms sg ix pid)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))).actionKind ≠ 2 := by
        rw [hPropPre, hk0]
        decide
      obtain ⟨hDL, hWr, hResFn⟩ := hTgtInfo hNe2
      obtain ⟨hResLe, hAddNoOv⟩ := hResFn
        (slot_spanValid S (j := 0) (by simp [ms]) (le_size_add_pad (by decide)))
        (slot_spanValid S (j := 2) (by simp [ms]) (le_size_add_pad (by decide)))
      obtain ⟨hTgtPre, hTgtPost⟩ := slot_target_rw_of_mem S hLive (j := 2) (by simp [ms])
        (hdr_kept_of_frame S (j := 2) (by simp [ms]) hFs1) hDL hWr
        (hMem.2 2 (by simp [ms])).1 (hMem.2 2 (by simp [ms])).2
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hTgtPre hTgtPost
      have h := hPostV.2.2.2.2.2.1 (hPropPre ▸ hk0)
      rw [hCfgPre, hPropPre, hTgtPre, hCurEq] at h
      rw [hCfgPre, hTgtPre] at hResLe hAddNoOv
      rw [hTgtPost]
      have hTB' : tgtBound (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))) = 0 := by
        unfold tgtBound targetWeightBound
        rw [h.2.2.2.2.2.1]
        simp [h.2.2.1]
      obtain ⟨hTgtOwn0, hTgtCfg0⟩ := hTgtOwnCfgFn hNe2 hTgtOwnAbove (progId_aboveStack S)
        (slot_key_aboveStack S (j := 0) (by simp [ms]))
        (slot_spanValid S (j := 2) (by simp [ms]) (le_size_add_pad (by decide)))
      rw [hITgt.2.2.2.2.1, serializeTx_progId_eq c ms sg ix pid S.bounds] at hTgtOwn0
      rw [hTgtPre, hICfg.2.2.2.1] at hTgtCfg0
      have hTgtPda : isCanonicalIncPda TAG_INC_TARGET cfg.key
          (pubkeyToBytes (propOf c origProp.key).targetKey) pid target.key := by
        have hCan := hVP.2.2.2.2.2.2.2.1 hk0 (slot_key_aboveStack S (j := 0) (by simp [ms]))
          (slot_data_off_aboveStack S (j := 1) (by simp [ms]) (off := GovProposal.targetKeyOff) (n := 32) (by
            dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
            have hOff : GovProposal.targetKeyOff.toNat = 48 := rfl
            omega))
          (progId_aboveStack S) (slot_key_aboveStack S (j := 2) (by simp [ms]))
        rw [hITgt.2.2.2.1] at hCan
        have hK2 : readPubkey (serializeTx c ms sg ix pid)
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) + GovProposal.targetKeyOff) =
            (propOf c origProp.key).targetKey := by
          rw [← hPropPre]
          rfl
        exact canonicalPda_len32_to_incPda hCan hICfg.2.2.2.1 hK2
          (serializeTx_progId_eq c ms sg ix pid S.bounds)
      refine ⟨hTgtOwn0, hTgtCfg0, hTgtPda, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2.1],
        by rw [h.2.2.2.2.2.1], by rw [h.2.2.2.2.2.1], by rw [h.2.2.2.2.2.1], by rw [h.2.2.2.2.2.1],
        hResLe, hTB', ?_⟩
      rw [h.2.2.2.2.1, hTB']
      unfold vetoWeightReserve
      have hSub : (cfgOf c cfg.key).weightReserve -
          targetWeightBound (tgtOf c target.key).activeWeight (tgtOf c target.key).pendingWeight
            (tgtOf c target.key).pendingActivateEpoch + (tgtOf c target.key).activeWeight =
          (cfgOf c cfg.key).weightReserve -
          targetWeightBound (tgtOf c target.key).activeWeight (tgtOf c target.key).pendingWeight
            (tgtOf c target.key).pendingActivateEpoch := by
        rw [h.2.2.1, u64_add_0]
      rw [hSub, MathAuto.toNat_sub_eq hResLe]
      unfold tgtBound at hResLe ⊢
      omega
    · intro hk1
      have hNe2 : (GovProposal.read (serializeTx c ms sg ix pid)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))).actionKind ≠ 2 := by
        rw [hPropPre, hk1]
        decide
      obtain ⟨hDL, hWr, hResFn⟩ := hTgtInfo hNe2
      obtain ⟨hResLe, hAddNoOv⟩ := hResFn
        (slot_spanValid S (j := 0) (by simp [ms]) (le_size_add_pad (by decide)))
        (slot_spanValid S (j := 2) (by simp [ms]) (le_size_add_pad (by decide)))
      obtain ⟨hTgtPre, hTgtPost⟩ := slot_target_rw_of_mem S hLive (j := 2) (by simp [ms])
        (hdr_kept_of_frame S (j := 2) (by simp [ms]) hFs1) hDL hWr
        (hMem.2 2 (by simp [ms])).1 (hMem.2 2 (by simp [ms])).2
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hTgtPre hTgtPost
      have h := hPostV.2.2.2.2.2.2 (hPropPre ▸ hk1)
      rw [hCfgPre, hPropPre, hTgtPre, hCurEq] at h
      rw [hCfgPre, hTgtPre] at hResLe hAddNoOv
      rw [hTgtPost]
      have hTB' : tgtBound (IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))) =
          (tgtOf c target.key).activeWeight.toNat := by
        unfold tgtBound targetWeightBound
        rw [h.2.2.2.1]
        simp
      obtain ⟨hTgtOwn1, hTgtCfg1⟩ := hTgtOwnCfgFn hNe2 hTgtOwnAbove (progId_aboveStack S)
        (slot_key_aboveStack S (j := 0) (by simp [ms]))
        (slot_spanValid S (j := 2) (by simp [ms]) (le_size_add_pad (by decide)))
      rw [hITgt.2.2.2.2.1, serializeTx_progId_eq c ms sg ix pid S.bounds] at hTgtOwn1
      rw [hTgtPre, hICfg.2.2.2.1] at hTgtCfg1
      have hTgtKey1 : target.key = (propOf c origProp.key).targetKey := by
        have hK := hVP.2.2.2.2.2.2.2.2.1 hk1 (slot_key_aboveStack S (j := 2) (by simp [ms]))
          (slot_data_off_aboveStack S (j := 1) (by simp [ms]) (off := GovProposal.targetKeyOff) (n := 32) (by
            dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
            have hOff : GovProposal.targetKeyOff.toNat = 48 := rfl
            omega))
        rw [hITgt.2.2.2.1] at hK
        exact hK
      refine ⟨hTgtOwn1, hTgtCfg1, hTgtKey1, h.1, h.2.1, by rw [h.2.2.2.1], by rw [h.2.2.2.1], by rw [h.2.2.2.1],
        hResLe, hTB', ?_⟩
      rw [h.2.2.1, hTB']
      unfold vetoWeightReserve
      have hSubEq : ((cfgOf c cfg.key).weightReserve -
          targetWeightBound (tgtOf c target.key).activeWeight (tgtOf c target.key).pendingWeight
            (tgtOf c target.key).pendingActivateEpoch).toNat =
          (cfgOf c cfg.key).weightReserve.toNat - tgtBound (tgtOf c target.key) :=
        MathAuto.toNat_sub_eq hResLe
      rw [MathAuto.toNat_add_eq (by
        rw [hSubEq]
        exact hAddNoOv), hSubEq]
      omega
  · intro c pid cfg origProp target rest sg ix ms S hLen hTag c0 p0 hBad
    apply incRejects_of_not_ok
    intro post hDisp
    have hRun : handleVetoPendingActivation ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 8) (opcodeInput_of_bounds S.bounds 8 (by omega) hTag)).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, hp1, hc1, hc2, hVP⟩ :=
      incentives_vetoPendingActivation_spec ACC_MEM_LO (serializeTx c ms sg ix pid) post
        (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, hp2, hc1', _, _, hCfgLen, _, hPropLen, _⟩ :=
      veto_extra (sp_ge 145 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp1
    have hPr := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    subst hPr
    have hTg := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) hc2
    subst hTg
    obtain ⟨_, hCfg2, _, _⟩ := parse_eq_of_bounds S.bounds hp2
    subst hCfg2
    have hPr' := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1'
    subst hPr'
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hPropSz : (c.acctOrEmpty origProp.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hPropLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hPropPre : GovProposal.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = propOf c origProp.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).prop hPropSz).symm
    have hPostV := hVP.2.2.2.2.2.2.2.2.2
      (slot_spanValid S (j := 0) (by simp [ms]) (le_size_add_pad (by decide)))
      (slot_spanValid S (j := 2) (by simp [ms]) (le_size_add_pad (by decide)))
      (slot_data_disjoint S (i := 2) (j := 0) (by simp [ms]) (by simp [ms]) (by decide)
        (le_size_add_pad (by decide)) (le_size_add_pad (by decide)))
    rcases hBad with hNoVeto | ⟨hk2, _, hGen, hAct⟩
    · dsimp only [VetoPending] at hVP
      rw [hPropPre] at hVP
      exact hNoVeto hVP.2.2.2.1
    · have h := (hPostV.2.2.2.2.1 (hPropPre ▸ hk2)).1
      unfold currentEpoch at h
      have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
      rw [hCfgPre, hSlotEq, UInt64.toNat_div, MathAuto.toNat_sub_eq hGen] at h
      exact Nat.not_lt.mpr hAct h

end Percolator.Incentives.Proofs
