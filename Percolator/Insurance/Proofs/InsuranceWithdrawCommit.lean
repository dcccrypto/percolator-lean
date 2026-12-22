import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.InsuranceContract
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.WitnessExecTactic
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceWithdrawCommit

Post-CPI pool/receipt preservation and `commitTx` readback lemmas for `Op 2 Withdraw`
(`Percolator.Insurance.Proofs.InsuranceWithdraw` and `InsuranceExitFwd`), valid for ANY
`cpi : VerifyCpiHandler`.

Because `receipt` (slot 1) is never passed to `cpiWithdrawInsurance` and `pool` (slot 0) is passed
read-only (`isWritable = 0`), LeanSVM's Agave `cpiMetaAllowsWrite` write-protection preserves BOTH
slots across ANY `cpi`, yielding exact `withdrawnPool` and `withdrawnReceipt` books even when
`payout > 0`.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open Percolator.Verify.TypedInsCpiForward

/-! ### `cpiWithdrawInsurance` Preserves Both `pool` (Slot 0) and `receipt` (Slot 1) -/

theorem wd_cpi_preserves_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length)
    {s s' : SvmState} {accs7 mk cd dl amount tag : UInt64} {bump op : UInt8}
    (hSp : s.stackSp = STACK_MEM_HI - 96)
    (hT0 : s.readU64 (accs7 + 0) = S.slots.slotPtr 3)
    (hT1 : s.readU64 (accs7 + 8) = S.slots.slotPtr 4)
    (hT2 : s.readU64 (accs7 + 16) = S.slots.slotPtr 0)
    (hT3 : s.readU64 (accs7 + 24) = S.slots.slotPtr 5)
    (hT4 : s.readU64 (accs7 + 32) = S.slots.slotPtr 6)
    (hT5 : s.readU64 (accs7 + 40) = S.slots.slotPtr 7)
    (hT6 : s.readU64 (accs7 + 48) = S.slots.slotPtr 8)
    (hMk : inAccMem mk 32) (hCd : inAccMem cd 8) (hDl : inAccMem dl 8)
    (hHdrs : ∀ j : Fin ms.length, j.val < 9 →
      s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size)
    (hKeys : ∀ j : Fin ms.length, j.val < 9 →
      accKey s (S.slots.slotPtr j.val) = (ms[j.val]'j.isLt).key)
    (hCpi : cpiWithdrawInsurance (S.slots.slotPtr 9) accs7 amount mk cd dl bump op tag s = .ok () s')
    {i : Fin ms.length} (hi2 : i.val < 2) {p len : UInt64}
    (hWithin : FrameAuto.WithinSlot S.slots i p len) :
    AccMemUnchanged s s' p len := by
  have h736Le : 736 ≤ s.stackSp.toNat := by
    rw [hSp]
    decide
  unfold cpiWithdrawInsurance at hCpi
  svm_symexec hCpi 8
  rw [hT0, hT1, hT2, hT3, hT4, hT5, hT6] at hCpi
  subst hs₁
  let buf : Ptr := s.stackSp - 736
  let views : List AccountView :=
    [S.slots.slotPtr 3, S.slots.slotPtr 4, S.slots.slotPtr 0, S.slots.slotPtr 5,
     S.slots.slotPtr 6, S.slots.slotPtr 7, S.slots.slotPtr 8]
  let L := withdrawLayout s.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4)
    (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
    (S.slots.slotPtr 7) (S.slots.slotPtr 8)
  have hSpLo : 736 < s.stackSp.toNat := by
    rw [hSp]
    decide
  have hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp]
    decide
  have hB : CpiInvokeAuto.CpiScratchBudget s 736 buf :=
    ⟨⟨Nat.le_of_lt hSpLo, hSpHi⟩, UInt64.lt_iff_toNat_lt.mpr hSpLo, rfl⟩
  have hViewIdx (a : AccountView) (ha : a ∈ views) :
      ∃ j : Fin ms.length, j.val < 9 ∧ j.val ≠ 1 ∧ j.val ≠ 2 ∧ a = S.slots.slotPtr j.val := by
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, by omega⟩, by simp, by simp, by simp, rfl⟩
    · exact ⟨⟨4, by omega⟩, by simp, by simp, by simp, rfl⟩
    · exact ⟨⟨0, by omega⟩, by simp, by simp, by simp, rfl⟩
    · exact ⟨⟨5, by omega⟩, by simp, by simp, by simp, rfl⟩
    · exact ⟨⟨6, by omega⟩, by simp, by simp, by simp, rfl⟩
    · exact ⟨⟨7, by omega⟩, by simp, by simp, by simp, rfl⟩
    · exact ⟨⟨8, by omega⟩, by simp, by simp, by simp, rfl⟩
  have hMems : ∀ a ∈ views, inAccMem a 88 := by
    intro a ha
    obtain ⟨j, _, _, _, rfl⟩ := hViewIdx a ha
    exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
      (S.slots.slot_info (S.nonDup j)).1, FrameAuto.header_end_lt (S.nonDup j)⟩
  have hFits : L.Fits buf s.stackSp :=
    hB.fits_metasFirst (entries := L.entries) (views := L.views)
      (groups := buf + 560 + 80) (count := 1)
      (show 40 + 16 * 7 + 56 * 7 ≤ (736 : UInt64).toNat by decide)
      (show 7 ≤ 255 by decide) (show 7 ≤ 255 by decide)
  obtain ⟨s2, sM, sI, sX, hOp, hM, hV, hX, -, scX, -, mR, iR, hdr, bytesR, -, flagsX⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      (S.slots.slotPtr 9) op amount hB hFits hMems rfl rfl rfl
      (by decide)
      (show (40 : UInt64).toNat + 16 * 7 ≤ (544 : UInt64).toNat by decide)
      (show (152 : UInt64).toNat + 56 * 7 ≤ (544 : UInt64).toNat by decide)
      (by decide)
  obtain ⟨sS, hS⟩ := seeds_ok (buf + 560) mk cd dl bump tag sX
  have hBufEq : s.stackSp - 736 = buf := rfl
  have hStage :
      (storeU8 (buf + 544) 0 op >>= fun _ =>
       storeU64 (buf + 544) 1 amount >>= fun _ =>
       writeMetasList (buf + 40) L.entries >>= fun _ =>
       writeInfosList (buf + 152) L.views >>= fun _ =>
        CPI.writeInstruction buf (AccountView.keyPtr (S.slots.slotPtr 9)) (buf + 40) 7 (buf + 544) 9 >>= fun _ =>
        writeInsPoolPdaSeedsD (buf + 560) mk cd dl bump tag)
        (SymExec.withStackSp s buf) = .ok () sS := by
    obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    exact (bind_ok_iff ..).mpr ⟨_, _, h1, (bind_ok_iff ..).mpr ⟨_, _, h2,
      (bind_ok_iff ..).mpr ⟨_, _, hM, (bind_ok_iff ..).mpr ⟨_, _, hV,
      (bind_ok_iff ..).mpr ⟨_, _, hX, hS⟩⟩⟩⟩⟩
  have hCpi' :
      ((storeU8 (buf + 544) 0 op >>= fun _ =>
        storeU64 (buf + 544) 1 amount >>= fun _ =>
        writeMetasList (buf + 40) L.entries >>= fun _ =>
        writeInfosList (buf + 152) L.views >>= fun _ =>
        CPI.writeInstruction buf (AccountView.keyPtr (S.slots.slotPtr 9)) (buf + 40) 7 (buf + 544) 9 >>= fun _ =>
        writeInsPoolPdaSeedsD (buf + 560) mk cd dl bump tag) >>= fun _ =>
       sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 80) 1 >>= fun rc =>
       SolanaM.require (rc == 0) rc)
        (SymExec.withStackSp s buf) = .ok () s' := by
    rw [hbuf] at hCpi
    dsimp only [L, withdrawLayout, CpiInvokeAuto.metasFirstLayout, withdrawEntries,
      writeMetasList, writeInfosList]
    simpa only [buf, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] using hCpi
  rw [bind_ok hStage] at hCpi'
  have bNw : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have bn : buf.toNat + 736 = s.stackSp.toNat := by
    have h1 := hB.bNat
    change buf.toNat = s.stackSp.toNat - 736 at h1
    omega
  have hBS : (buf + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  have bnz : buf + 560 ≠ 0 := hB.off_ne_zero (k := 560) (by decide)
  obtain ⟨scT, -, fr, -⟩ := poolSeedGroup bnz hBS hMk hCd
    ⟨Nat.le_trans (by omega) hDl.1, hDl.2⟩ hS
  have scS : CpiInvokeAuto.CpiScratchFrame buf s.stackSp s sS :=
    scT (by svm_frame_arith) (by svm_frame_arith) scX
  have hBefore : L.Fits buf (buf + 544) :=
    CpiInvokeAuto.CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) (by
      change buf.toNat + 40 + 16 * 7 + 56 * 7 ≤ _
      rw [hB.off_toNat (by decide)]
      exact Nat.le_refl _) (by svm_frame_arith) hFits.metasCount hFits.viewsCount
  have hLenPay : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  obtain ⟨mS, iS, hdrS, -, -⟩ := CpiStaging.afterSeeds (L := L) (program := S.slots.slotPtr 9)
    (payload := [op] ++ u64ToLeBytes amount) (seeds := buf + 560) (width := 176) hBefore
    (by rw [hLenPay]
        svm_frame_arith) fr mR iR hdr bytesR
    (flagsX (by simp [L, withdrawLayout, CpiInvokeAuto.metasFirstLayout, withdrawEntries]))
  have wire : CpiInvokeAuto.CpiInvokeSpec s sS L.call (S.slots.slotPtr 9) ⟨buf + 544, 9⟩
      L.entries L.views :=
    CpiInvokeAuto.CpiInvokeSpec.of_slices scS mS iS hdrS
  have signed := CpiInvokeAuto.signedCall_of_run (call := L.call)
    (CpiInvokeAuto.signedCall_of_checked hCpi').run
  have hBufEnd := (hB.fit0 (Nat.le_refl _)).2
  have sframe : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte L.call sS) s.stackSp.toNat s s' :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp (fun h => Nat.lt_of_lt_of_le (scS.sp ▸ h)
      (Nat.le_trans (Nat.le_add_right _ _) hBufEnd)) id)).trans
      (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨Nat.sub_self _ ▸ Nat.zero_le _, Nat.le_trans signed.frame.stack.2
        (scS.sp ▸ Nat.le_trans (Nat.le_add_right _ _) hBufEnd)⟩,
      signed.frame.slotEq.trans scS.slot⟩
  have hSpanP := FrameAuto.slot_spanValid hWithin (S.nonDup i)
  refine CpiCommitted.preserve_span_meta wire sframe hSpHi hSpanP.1 hMems ?_
  intro a ha
  obtain ⟨j, hj9, hj1, hj2, rfl⟩ := hViewIdx a ha
  by_cases hji : j = i
  · -- Only possible when `i = 0` (`pool`), which is passed read-only (`isWritable = 0`).
    subst hji
    have hj0 : j.val = 0 := by omega
    have hPoolEq : S.slots.slotPtr j.val = S.slots.slotPtr 0 := congrArg S.slots.slotPtr hj0
    left
    intro ip
    refine CpiCommitted.readonly_meta_preserved wire hSpHi (S.slots.slotPtr j.val)
      (CpiInvokeAuto.AccWindow.of_inAccMem (hMems _ ha)) ?_ ?_ ip
    · intro e he _
      have heMem : e.1 ∈ views := by
        simp only [L, withdrawLayout, CpiInvokeAuto.metasFirstLayout, withdrawEntries,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp [views]
      exact CpiInvokeAuto.AccWindow.of_inAccMem (hMems _ heMem)
    · intro e he hWrt
      simp only [L, withdrawLayout, CpiInvokeAuto.metasFirstLayout, withdrawEntries,
        List.mem_cons, List.not_mem_nil, or_false] at he
      have hKeyNe {k : Nat} (hk : k < 9) (hkNe : k ≠ j.val) :
          accKey s (S.slots.slotPtr k) ≠
            accKey s (S.slots.slotPtr j.val) := by
        rw [hKeys ⟨k, by omega⟩ hk, hKeys j hj9]
        intro hEq
        have hPw : (ms.map TxAccMeta.key).Pairwise (· ≠ ·) := List.pairwise_iff_getElem.mpr (by
          have h := List.pairwise_iff_getElem.mp S.keys
          exact h)
        have hRel := List.pairwise_iff_getElem.mp S.keys
        have hKLt : k < (ms.map TxAccMeta.key).length := by
          rw [List.length_map]
          omega
        by_cases hLt : k < j.val
        · exact hRel k j.val hKLt (by simp) hLt (by simpa using hEq)
        · exact hRel j.val k (by simp) hKLt (by omega) (by simpa using hEq.symm)
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hKeyNe (by decide) (by omega)
      · exact hKeyNe (by decide) (by omega)
      · exact absurd rfl hWrt
      · exact hKeyNe (by decide) (by omega)
      · exact absurd rfl hWrt
      · exact hKeyNe (by decide) (by omega)
      · exact absurd rfl hWrt
  · right
    right
    have hDL : (s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat =
        (S.slots.acct j).data.size := by
      rw [hHdrs j hj9]
      have hLt : (S.slots.acct j).data.size < 2 ^ 64 := by
        have hB := S.sizes (ms[j.val]'j.isLt) (List.getElem_mem j.isLt)
        change (S.slots.acct j).data.size ≤ MAX_PERMITTED_DATA_LENGTH at hB
        have : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
        omega
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    have hEndJ := (S.slots.slot_info (S.nonDup j)).2.1
    have hDataJ := FrameAuto.dataPtr_noWrap (FrameAuto.header_end_lt (S.nonDup j))
    have hLim : (AccountView.dataPtr (S.slots.slotPtr j.val)).toNat +
        (s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
      rw [hDL, hDataJ]
      have : ABI.accDataOffset.toNat = 88 := rfl
      have : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
      omega
    refine ⟨hLim, ?_⟩
    have hDisj := TxCommitFrame.slotDisjoint (Ne.symm hji) (S.nonDup i) (S.nonDup j)
    rcases hDisj with hLt | hGt
    · left
      have hW2 := hWithin.2
      unfold FrameAuto.slotSize at hW2
      omega
    · right
      rw [hDL, hDataJ]
      have hW1 := hWithin.1
      have : ABI.accDataOffset.toNat = 88 := rfl
      have : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
      omega

/-! ### `withdrawAfter` Preserves Both `pool` and `receipt` for ANY `cpi` -/

theorem wd_after_preserves_pool_and_rec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length)
    (idx : WithdrawPos → Fin ms.length)
    (hIdx : idx .pool = ⟨0, by omega⟩ ∧ idx .receipt = ⟨1, by omega⟩ ∧
      idx .owner = ⟨2, by omega⟩ ∧ idx .dex = ⟨3, by omega⟩ ∧ idx .mkt = ⟨4, by omega⟩ ∧
      idx .dest = ⟨5, by omega⟩ ∧ idx .mint = ⟨6, by omega⟩ ∧ idx .vault = ⟨7, by omega⟩ ∧
      idx .token = ⟨8, by omega⟩ ∧ idx .core = ⟨9, by omega⟩)
    {kind : UInt8} {rd : WithdrawRead} {plan : WithdrawPlan} {sMid sPost : SvmState}
    (hSpMid : sMid.stackSp = STACK_MEM_HI - 40)
    (hPoolSz : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size)
    (hHdrs : ∀ j : Fin ms.length, j.val < 9 →
      sMid.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size)
    (hKeys : ∀ j : Fin ms.length, j.val < 9 →
      accKey sMid (S.slots.slotPtr j.val) = (ms[j.val]'j.isLt).key)
    (hAfter : withdrawAfter kind rd c.slot plan (Query.slotCursor S.slots idx) sMid = .ok () sPost)
    {i : Fin ms.length} (hi2 : i.val < 2) {p len : UInt64}
    (hWithin : FrameAuto.WithinSlot S.slots i p len) :
    AccMemUnchanged sMid sPost p len := by
  unfold withdrawAfter at hAfter
  by_cases hPos : plan.payout > 0
  · rw [ite_eq_left hPos] at hAfter
    obtain ⟨accs7, sA0, hAl, hRun⟩ := (bind_ok_iff ..).mp hAfter
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAl
    obtain ⟨_, sA1, h7, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h7
    obtain ⟨_, sA2, h8, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h8
    obtain ⟨_, sA3, h9, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h9
    obtain ⟨_, sA4, h10s, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h10s
    obtain ⟨_, sA5, h11, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h11
    obtain ⟨_, sA6, h12, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h12
    obtain ⟨_, sA7, h13, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨uC, sAfterCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp hRun
    cases uC
    unfold log64 sysLog64 at hLog
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hLog
    have hSlotEq : ∀ q, (Query.slotCursor S.slots idx).slot q = S.slots.slotPtr (idx q).val :=
      fun _ => rfl
    simp only [hSlotEq, hIdx.1, hIdx.2.2.2.1, hIdx.2.2.2.2.1, hIdx.2.2.2.2.2.1,
      hIdx.2.2.2.2.2.2.1, hIdx.2.2.2.2.2.2.2.1, hIdx.2.2.2.2.2.2.2.2.1,
      hIdx.2.2.2.2.2.2.2.2.2] at h13 hCpi
    have h56 : (((56 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) = 56 := by decide
    have hAccs7Eq : sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) = STACK_MEM_HI - 96 := by
      rw [h56, hSpMid]
      decide
    have hsA7 : sA7 =
        ((((((({ sMid with stackSp := STACK_MEM_HI - 96 } : SvmState).writeU64
          (STACK_MEM_HI - 96 + 0) (S.slots.slotPtr 3)).writeU64
          (STACK_MEM_HI - 96 + 8) (S.slots.slotPtr 4)).writeU64
          (STACK_MEM_HI - 96 + 16) (S.slots.slotPtr 0)).writeU64
          (STACK_MEM_HI - 96 + 24) (S.slots.slotPtr 5)).writeU64
          (STACK_MEM_HI - 96 + 32) (S.slots.slotPtr 6)).writeU64
          (STACK_MEM_HI - 96 + 40) (S.slots.slotPtr 7)).writeU64
          (STACK_MEM_HI - 96 + 48) (S.slots.slotPtr 8) := by
      have h := (SvmStep.ok.inj h13).2.symm
      rw [hAccs7Eq] at h
      simpa only [hSlotEq, hIdx.1, hIdx.2.2.2.1, hIdx.2.2.2.2.1, hIdx.2.2.2.2.2.1,
        hIdx.2.2.2.2.2.2.1, hIdx.2.2.2.2.2.2.2.1, hIdx.2.2.2.2.2.2.2.2.1,
        hIdx.2.2.2.2.2.2.2.2.2] using h
    rw [hAccs7Eq] at hCpi
    have hSpA7 : sA7.stackSp = STACK_MEM_HI - 96 := by
      rw [hsA7]
      rfl
    have hAccsFit (off : UInt64) (hLe : off.toNat + 8 ≤ 56) :
        (STACK_MEM_HI - 96 + off).toNat = (STACK_MEM_HI - 96).toNat + off.toNat ∧
        (STACK_MEM_HI - 96 + off).toNat + 8 ≤ STACK_MEM_HI.toNat := by
      have hBase : (STACK_MEM_HI - 96).toNat = STACK_MEM_HI.toNat - 96 := by decide
      have hHiGe : 96 ≤ STACK_MEM_HI.toNat := by decide
      have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
      have hW := u64_add_toNat_noWrap (a := STACK_MEM_HI - 96) (b := off) (by omega)
      exact ⟨hW, by omega⟩
    have hStDisj (o1 o2 : UInt64) (h1 : o1.toNat + 8 ≤ 56) (h2 : o2.toNat + 8 ≤ 56)
        (hSep : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) :
        spansDisjoint (STACK_MEM_HI - 96 + o1) 8 (STACK_MEM_HI - 96 + o2) 8 := by
      unfold spansDisjoint
      rw [(hAccsFit o1 h1).1, (hAccsFit o2 h2).1]
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    have hStNW (o : UInt64) (ho : o.toNat + 8 ≤ 56) : (STACK_MEM_HI - 96 + o).toNat + 8 ≤ 2 ^ 64 :=
      Nat.le_trans (hAccsFit o ho).2 (Nat.le_of_lt STACK_MEM_HI.toNat_lt)
    have hT6 : sA7.readU64 (STACK_MEM_HI - 96 + 48) = S.slots.slotPtr 8 := by
      rw [hsA7]
      exact SvmState.readU64_writeU64_same _ _ _
    have hT5 : sA7.readU64 (STACK_MEM_HI - 96 + 40) = S.slots.slotPtr 7 := by
      rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 40 (by decide))
        (hStDisj 48 40 (by decide) (by decide) (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same _ _ _
    have hT4 : sA7.readU64 (STACK_MEM_HI - 96 + 32) = S.slots.slotPtr 6 := by
      rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 32 (by decide))
        (hStDisj 48 32 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 32 (by decide))
        (hStDisj 40 32 (by decide) (by decide) (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same _ _ _
    have hT3 : sA7.readU64 (STACK_MEM_HI - 96 + 24) = S.slots.slotPtr 5 := by
      rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 24 (by decide))
        (hStDisj 48 24 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 24 (by decide))
        (hStDisj 40 24 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 32 (by decide)) (hStNW 24 (by decide))
        (hStDisj 32 24 (by decide) (by decide) (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same _ _ _
    have hT2 : sA7.readU64 (STACK_MEM_HI - 96 + 16) = S.slots.slotPtr 0 := by
      rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 16 (by decide))
        (hStDisj 48 16 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 16 (by decide))
        (hStDisj 40 16 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 32 (by decide)) (hStNW 16 (by decide))
        (hStDisj 32 16 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 24 (by decide)) (hStNW 16 (by decide))
        (hStDisj 24 16 (by decide) (by decide) (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same _ _ _
    have hT1 : sA7.readU64 (STACK_MEM_HI - 96 + 8) = S.slots.slotPtr 4 := by
      rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 8 (by decide))
        (hStDisj 48 8 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 8 (by decide))
        (hStDisj 40 8 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 32 (by decide)) (hStNW 8 (by decide))
        (hStDisj 32 8 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 24 (by decide)) (hStNW 8 (by decide))
        (hStDisj 24 8 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 16 (by decide)) (hStNW 8 (by decide))
        (hStDisj 16 8 (by decide) (by decide) (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same _ _ _
    have hT0 : sA7.readU64 (STACK_MEM_HI - 96 + 0) = S.slots.slotPtr 3 := by
      rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 0 (by decide))
        (hStDisj 48 0 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 0 (by decide))
        (hStDisj 40 0 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 32 (by decide)) (hStNW 0 (by decide))
        (hStDisj 32 0 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 24 (by decide)) (hStNW 0 (by decide))
        (hStDisj 24 0 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 16 (by decide)) (hStNW 0 (by decide))
        (hStDisj 16 0 (by decide) (by decide) (.inr (by decide))),
        readU64_writeU64_disjoint_span _ _ _ _ (hStNW 8 (by decide)) (hStNW 0 (by decide))
        (hStDisj 8 0 (by decide) (by decide) (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same _ _ _
    have hA7Above (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sA7.mem x = sMid.mem x := by
      have hOut (o : UInt64) (ho : o.toNat + 8 ≤ 56) : ¬ inSpan (STACK_MEM_HI - 96 + o) 8 x := by
        intro hIn
        unfold inSpan at hIn
        have := (hAccsFit o ho).2
        have : (8 : UInt64).toNat = 8 := rfl
        omega
      rw [hsA7,
        mem_writeU64_outside_span _ _ x _ (hStNW 48 (by decide)) (hOut 48 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hStNW 40 (by decide)) (hOut 40 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hStNW 32 (by decide)) (hOut 32 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hStNW 24 (by decide)) (hOut 24 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hStNW 16 (by decide)) (hOut 16 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hStNW 8 (by decide)) (hOut 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hStNW 0 (by decide)) (hOut 0 (by decide))]
    have hSlotInAcc (j : Fin ms.length) : inAccMem (S.slots.slotPtr j.val) 88 :=
      ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
        (S.slots.slot_info (S.nonDup j)).1, FrameAuto.header_end_lt (S.nonDup j)⟩
    have hMk : inAccMem (AccountView.keyPtr (S.slots.slotPtr 4)) 32 :=
      inAccMem_sub (hSlotInAcc ⟨4, by omega⟩) (by decide)
    have hPoolData : inAccMem (S.slots.dataPtr 0) InsPoolOff.size.toNat := by
      have hW := FrameAuto.slot_data_subspan (S.nonDup ⟨0, by omega⟩) (off := 0) (w := InsPoolOff.size)
        (by
          have : (0 : UInt64).toNat = 0 := rfl
          omega)
      have hSp := FrameAuto.slot_spanValid (u64_add_0 _ ▸ hW) (S.nonDup ⟨0, by omega⟩)
      exact ⟨hSp.1, hSp.2⟩
    have hCd : inAccMem (S.slots.dataPtr 0 + InsPoolOff.cooldownSlots) 8 :=
      inAccMem_sub hPoolData (by decide)
    have hDl : inAccMem (S.slots.dataPtr 0 + InsPoolOff.withdrawDelaySlots) 8 :=
      inAccMem_sub hPoolData (by decide)
    have hHdrsA7 (j : Fin ms.length) (hj : j.val < 9) :
        sA7.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
          UInt64.ofNat (S.slots.acct j).data.size := by
      have hSub := inAccMem_sub (hSlotInAcc j) (off := ABI.accDataLenOffset) (w := 8) (by decide)
      have hEq := readU64_eq_of_memEqRange (Nat.le_of_lt hSub.2) fun x hx =>
        hA7Above x (Nat.le_trans hSub.1 hx.1)
      exact hEq.trans (hHdrs j hj)
    have hKeysA7 (j : Fin ms.length) (hj : j.val < 9) :
        accKey sA7 (S.slots.slotPtr j.val) = (ms[j.val]'j.isLt).key := by
      have hSub := inAccMem_sub (hSlotInAcc j) (off := ABI.accKeyOffset) (w := 32) (by decide)
      have hEq : accKey sA7 (S.slots.slotPtr j.val) =
          accKey sMid (S.slots.slotPtr j.val) :=
        readPubkey_eq_of_memEqRange (Nat.le_of_lt hSub.2) fun x hx =>
          hA7Above x (Nat.le_trans hSub.1 hx.1)
      exact hEq.trans (hKeys j hj)
    have hPres := wd_cpi_preserves_slot S h10 hSpA7 hT0 hT1 hT2 hT3 hT4 hT5 hT6
      hMk hCd hDl hHdrsA7 hKeysA7 hCpi hi2 hWithin
    have hSpanP := FrameAuto.slot_spanValid hWithin (S.nonDup i)
    intro x hx
    have h1 := hPres x hx
    have h2 := hA7Above x (Nat.le_trans hSpanP.1 hx.1)
    exact (h2.symm).trans h1
  · rw [ite_eq_right hPos] at hAfter
    unfold log64 sysLog64 at hAfter
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hAfter
    intro _ _
    rfl

/-! ### Full Account Commit from Slot Preservation -/

theorem wd_commit_slot_of_encodes {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {C : Contract} {sMid sPost : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (j : Nat) (hj : j < ms.length)
    (hW : metaIsWritable ms (ms[j]'hj).key = true)
    (hEnc : Contract.Encodes c ⟨pid, ms, sg⟩ (C.apply c.acctOrEmpty) sMid)
    (hPres : AccMemUnchanged sMid sPost (S.slots.slotPtr j)
      (UInt64.ofNat (88 + (S.slots.acct ⟨j, hj⟩).data.size)))
    (hDataLe : (C.apply c.acctOrEmpty (ms[j]'hj).key).data.size ≤ (S.slots.acct ⟨j, hj⟩).data.size)
    (hLive : (C.apply c.acctOrEmpty (ms[j]'hj).key).lamports ≠ 0) :
    (commitTx c ms sg sPost).accts (ms[j]'hj).key = some (C.apply c.acctOrEmpty (ms[j]'hj).key) := by
  let post := C.apply c.acctOrEmpty
  have hND : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false :=
    S.slots.hNonDup ⟨j, hj⟩ (S.nonDup ⟨j, hj⟩)
  have hSlotEnc : readChainAcctFromSlot sMid (ms[j]'hj).key
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
      (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0) =
      post (ms[j]'hj).key := by
    have hExec : (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0) =
        (c.acctOrEmpty (ms[j]'hj).key).executable := by
      have hF := (txAccSpecs_nonDup_fields c ms sg hj hND).2.2.2.2.2.1
      rw [hF]
      cases (c.acctOrEmpty (ms[j]'hj).key).executable
      all_goals rfl
    rw [hExec]
    exact hEnc j hj hW hND
  have hSlotInfo := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
  have hPBound : (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSlotInfo.2.1
  have hHdrNW := FrameAuto.header_end_lt (S.nonDup ⟨j, hj⟩)
  have hDataNW := FrameAuto.dataPtr_noWrap hHdrNW
  have hPtrEq : accPtr ACC_MEM_LO (txAccSpecs c ms sg) j = S.slots.slotPtr j := rfl
  have hSpanLen : (UInt64.ofNat (88 + (S.slots.acct ⟨j, hj⟩).data.size)).toNat =
      88 + (S.slots.acct ⟨j, hj⟩).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hMemEqIn : ∀ (off len : UInt64),
      off.toNat + len.toNat ≤ 88 + (S.slots.acct ⟨j, hj⟩).data.size →
      ∀ x, inSpan (S.slots.slotPtr j + off) len x → sPost.mem x = sMid.mem x := by
    intro off len hFit x hx
    have hAddNW := u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := off) (by omega)
    have hIn : inSpan (S.slots.slotPtr j)
        (UInt64.ofNat (88 + (S.slots.acct ⟨j, hj⟩).data.size)) x := by
      unfold inSpan at hx ⊢
      rw [hSpanLen]
      omega
    exact (hPres x hIn).symm
  have hLamEq : sPost.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) =
      sMid.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) :=
    readU64_eq_of_memEqRange (by
      have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accLamportsOffset) (by
        have : ABI.accLamportsOffset.toNat = 72 := rfl
        omega)
      have : ABI.accLamportsOffset.toNat = 72 := rfl
      omega) (hMemEqIn ABI.accLamportsOffset 8 (by
      have : ABI.accLamportsOffset.toNat = 72 := rfl
      have : (8 : UInt64).toNat = 8 := rfl
      omega))
  have hLenEq : sPost.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
      sMid.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by
      have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        omega)
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      omega) (hMemEqIn ABI.accDataLenOffset 8 (by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      have : (8 : UInt64).toNat = 8 := rfl
      omega))
  have hOwnEq : readPubkey sPost (S.slots.slotPtr j + ABI.accOwnerOffset) =
      readPubkey sMid (S.slots.slotPtr j + ABI.accOwnerOffset) :=
    readPubkey_eq_of_memEqRange (by
      have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accOwnerOffset) (by
        have : ABI.accOwnerOffset.toNat = 40 := rfl
        omega)
      have : ABI.accOwnerOffset.toNat = 40 := rfl
      omega) (hMemEqIn ABI.accOwnerOffset 32 (by
      have : ABI.accOwnerOffset.toNat = 40 := rfl
      have : (32 : UInt64).toNat = 32 := rfl
      omega))
  have hLamMid : sMid.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) ≠ 0 := by
    have hLamEqPost : (readChainAcctFromSlot sMid (ms[j]'hj).key (S.slots.slotPtr j)
        (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0)).lamports =
        (post (ms[j]'hj).key).lamports := congrArg ChainAcct.lamports (hPtrEq ▸ hSlotEnc)
    have hEq' : sMid.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) =
        (post (ms[j]'hj).key).lamports := by
      simpa [readChainAcctFromSlot] using hLamEqPost
    rw [hEq']
    exact hLive
  have hLamPost : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) ≠ 0 :=
    hLamEq.symm ▸ hLamMid
  change (commitTx c ms sg sPost).accts (ms[j]'hj).key = some (post (ms[j]'hj).key)
  rw [WitnessExecTactic.commitTx_slot_lookup c ms sg sPost S.keys j hj hW hND hLamPost, ← hSlotEnc]
  congr 1
  rw [hPtrEq]
  refine chainAcct_ext rfl hOwnEq hLamEq ?_ rfl
  have hSzMid : (sMid.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat =
      (post (ms[j]'hj).key).data.size := by
    have := congrArg (fun a => a.data.size) (hPtrEq ▸ hSlotEnc)
    simpa [readChainAcctFromSlot, readByteArray_size] using this
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.size_data, readChainAcctFromSlot, readByteArray_size]
    exact congrArg UInt64.toNat hLenEq
  · intro k hk1 hk2
    have hkLt : k < (sMid.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat := by
      simpa [readChainAcctFromSlot, readByteArray_size, hLenEq] using hk1
    have hDataLe' : (post (ms[j]'hj).key).data.size ≤ (S.slots.acct ⟨j, hj⟩).data.size := hDataLe
    have hKFit : 88 + k < 88 + (S.slots.acct ⟨j, hj⟩).data.size := by omega
    have hBPost := readChainAcctFromSlot_byte sPost (ms[j]'hj).key (S.slots.slotPtr j)
      (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0) k (hLenEq.symm ▸ hkLt)
    have hBMid := readChainAcctFromSlot_byte sMid (ms[j]'hj).key (S.slots.slotPtr j)
      (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0) k hkLt
    have hE1 : (readChainAcctFromSlot sPost (ms[j]'hj).key (S.slots.slotPtr j)
        (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0)).data.data[k] =
        byteArrayRead (readChainAcctFromSlot sPost (ms[j]'hj).key (S.slots.slotPtr j)
          (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0)).data k := by
      unfold byteArrayRead
      rw [dite_eq_left (by exact hk1)]
      rfl
    have hE2 : (readChainAcctFromSlot sMid (ms[j]'hj).key (S.slots.slotPtr j)
        (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0)).data.data[k] =
        byteArrayRead (readChainAcctFromSlot sMid (ms[j]'hj).key (S.slots.slotPtr j)
          (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0)).data k := by
      unfold byteArrayRead
      rw [dite_eq_left (by exact hk2)]
      rfl
    rw [hE1, hE2, hBPost, hBMid]
    have hIn : inSpan (S.slots.slotPtr j)
        (UInt64.ofNat (88 + (S.slots.acct ⟨j, hj⟩).data.size))
        (AccountView.dataPtr (S.slots.slotPtr j) + UInt64.ofNat k) := by
      have hKLt64 : k < 2 ^ 64 := by omega
      have hD : (AccountView.dataPtr (S.slots.slotPtr j)).toNat =
          (S.slots.slotPtr j).toNat + 88 := by
        have h := hDataNW
        have : ABI.accDataOffset.toNat = 88 := rfl
        simpa [this] using h
      have hAdd := u64_add_toNat_noWrap
        (a := AccountView.dataPtr (S.slots.slotPtr j))
        (b := UInt64.ofNat k) (by
          rw [hD, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hKLt64]
          omega)
      unfold inSpan
      rw [hAdd, hD, hSpanLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hKLt64]
      omega
    exact (hPres _ hIn).symm

/-! ### Standalone `midState` Header Frame & Post-CPI Commit Wrapper -/

private theorem wd_writeWords_sp (p : Ptr) (s : SvmState) (fs : Contract.Words) :
    (Contract.writeWords p s fs).stackSp = s.stackSp := by
  induction fs generalizing s with
  | nil => rfl
  | cons kv tl ih => exact ih _

private theorem wd_writeWords_mem_out {p : Ptr} {s : SvmState} {fs : Contract.Words}
    {x : Ptr} (hOut : ∀ kv ∈ fs, (p + kv.1).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (p + kv.1) 8 x) :
    (Contract.writeWords p s fs).mem x = s.mem x := by
  induction fs generalizing s with
  | nil => rfl
  | cons kv tl ih =>
    have hHead := hOut kv (List.Mem.head _)
    have hTail : ∀ kv' ∈ tl, (p + kv'.1).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (p + kv'.1) 8 x :=
      fun kv' hM => hOut kv' (List.Mem.tail _ hM)
    exact (ih hTail).trans (mem_writeU64_outside_span s (p + kv.1) x kv.2 hHead.1 hHead.2)

theorem wd_midState_commit_slot {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length)
    (idx : WithdrawPos → Fin ms.length)
    (hIdx : idx .pool = ⟨0, by omega⟩ ∧ idx .receipt = ⟨1, by omega⟩ ∧
      idx .owner = ⟨2, by omega⟩ ∧ idx .dex = ⟨3, by omega⟩ ∧ idx .mkt = ⟨4, by omega⟩ ∧
      idx .dest = ⟨5, by omega⟩ ∧ idx .mint = ⟨6, by omega⟩ ∧ idx .vault = ⟨7, by omega⟩ ∧
      idx .token = ⟨8, by omega⟩ ∧ idx .core = ⟨9, by omega⟩)
    {kind : UInt8} {rd : WithdrawRead} {plan : WithdrawPlan}
    {fs₁ fs₂ : Contract.Words} {C : Contract} {sClk sPost : SvmState}
    (hSpClk : sClk.stackSp = STACK_MEM_HI - 40)
    (hClkAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      sClk.mem x = (serializeTxWithCpi c ms sg ix pid cpi).mem x)
    (hPoolSz : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size)
    (hFit1 : ∀ kv ∈ fs₁, kv.1.toNat + 8 ≤ (S.slots.acct ⟨0, by omega⟩).data.size)
    (hFit2 : ∀ kv ∈ fs₂, kv.1.toNat + 8 ≤ (S.slots.acct ⟨1, by omega⟩).data.size)
    (hEnc : Contract.Encodes c ⟨pid, ms, sg⟩ (C.apply c.acctOrEmpty)
      (Contract.writeWords (S.slots.dataPtr 1)
        (Contract.writeWords (S.slots.dataPtr 0) sClk fs₁) fs₂))
    (hAfter : withdrawAfter kind rd c.slot plan (Query.slotCursor S.slots idx)
      (Contract.writeWords (S.slots.dataPtr 1)
        (Contract.writeWords (S.slots.dataPtr 0) sClk fs₁) fs₂) = .ok () sPost)
    (j : Nat) (hj : j < ms.length) (hj2 : j < 2)
    (hW : metaIsWritable ms (ms[j]'hj).key = true)
    (hDataLe : (C.apply c.acctOrEmpty (ms[j]'hj).key).data.size ≤ (S.slots.acct ⟨j, hj⟩).data.size)
    (hLive : (C.apply c.acctOrEmpty (ms[j]'hj).key).lamports ≠ 0) :
    (commitTx c ms sg sPost).accts (ms[j]'hj).key = some (C.apply c.acctOrEmpty (ms[j]'hj).key) := by
  let s0 := serializeTxWithCpi c ms sg ix pid cpi
  let sMid := Contract.writeWords (S.slots.dataPtr 1)
    (Contract.writeWords (S.slots.dataPtr 0) sClk fs₁) fs₂
  have hSpMid : sMid.stackSp = STACK_MEM_HI - 40 := by
    dsimp only [sMid]
    rw [wd_writeWords_sp, wd_writeWords_sp]
    exact hSpClk
  have hHdrWithin (k : Fin ms.length) : FrameAuto.WithinSlot S.slots k (S.slots.slotPtr k.val) 88 := by
    refine ⟨Nat.le_refl _, ?_⟩
    unfold FrameAuto.slotSize
    have : (88 : UInt64).toNat = 88 := rfl
    have : ABI.accDataOffset.toNat = 88 := rfl
    omega
  have hHdrMem (k : Fin ms.length) (x : Ptr) (hx : inSpan (S.slots.slotPtr k.val) 88 x) :
      sMid.mem x = S.slots.sPre.mem x := by
    have hSpanX := FrameAuto.slot_spanValid (hHdrWithin k) (S.nonDup k)
    have hXGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hSpanX.1 hx.1
    have hNotIn (q : Fin ms.length) (off : UInt64)
        (hFit : off.toNat + 8 ≤ (S.slots.acct q).data.size) :
        (S.slots.dataPtr q.val + off).toNat + 8 ≤ 2 ^ 64 ∧
        ¬ inSpan (S.slots.dataPtr q.val + off) 8 x := by
      have hSub := FrameAuto.slot_data_subspan (S.nonDup q) (off := off) (w := 8)
        (Nat.le_trans hFit (Nat.le_add_right _ _))
      have hSpSub := FrameAuto.slot_spanValid hSub (S.nonDup q)
      refine ⟨Nat.le_of_lt hSpSub.2, ?_⟩
      intro hIn
      by_cases hqk : q = k
      · subst hqk
        have hD : (S.slots.dataPtr q.val).toNat = (S.slots.slotPtr q.val).toNat + 88 := by
          have h := FrameAuto.dataPtr_noWrap (FrameAuto.header_end_lt (S.nonDup q))
          have : ABI.accDataOffset.toNat = 88 := rfl
          dsimp only [TxSlotBundle.dataPtr]
          omega
        have hInfo := (S.slots.slot_info (S.nonDup q)).2.1
        have hWOff := u64_add_toNat_noWrap (a := S.slots.dataPtr q.val) (b := off) (by omega)
        unfold inSpan at hx hIn
        have : (88 : UInt64).toNat = 88 := rfl
        omega
      · have hDisj := FrameAuto.slots_disjoint hSub (hHdrWithin k) hqk (S.nonDup q) (S.nonDup k)
        unfold spansDisjoint at hDisj
        unfold inSpan at hx hIn
        have : (88 : UInt64).toNat = 88 := rfl
        have : (8 : UInt64).toNat = 8 := rfl
        omega
    have hOut2 : ∀ kv ∈ fs₂, (S.slots.dataPtr 1 + kv.1).toNat + 8 ≤ 2 ^ 64 ∧
        ¬ inSpan (S.slots.dataPtr 1 + kv.1) 8 x :=
      fun kv hM => hNotIn ⟨1, by omega⟩ kv.1 (hFit2 kv hM)
    have hOut1 : ∀ kv ∈ fs₁, (S.slots.dataPtr 0 + kv.1).toNat + 8 ≤ 2 ^ 64 ∧
        ¬ inSpan (S.slots.dataPtr 0 + kv.1) 8 x :=
      fun kv hM => hNotIn ⟨0, by omega⟩ kv.1 (hFit1 kv hM)
    exact (wd_writeWords_mem_out hOut2).trans ((wd_writeWords_mem_out hOut1).trans (hClkAbove x hXGe))
  have hHdrsMid (k : Fin ms.length) (_ : k.val < 9) :
      sMid.readU64 (S.slots.slotPtr k.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct k).data.size := by
    have hInfo := (S.slots.slot_info (S.nonDup k)).2.1
    have hA := u64_add_toNat_noWrap (a := S.slots.slotPtr k.val) (b := ABI.accDataLenOffset) (by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      omega)
    have hNW : (S.slots.slotPtr k.val + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      omega
    have hEq := readU64_eq_of_memEqRange hNW fun x hx => hHdrMem k x (by
      unfold inSpan at hx ⊢
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      have : (88 : UInt64).toNat = 88 := rfl
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
    exact hEq.trans (S.facts k.val k.isLt).dataLen
  have hKeysMid (k : Fin ms.length) (_ : k.val < 9) :
      accKey sMid (S.slots.slotPtr k.val) = (ms[k.val]'k.isLt).key := by
    have hInfo := (S.slots.slot_info (S.nonDup k)).2.1
    have hA := u64_add_toNat_noWrap (a := S.slots.slotPtr k.val) (b := ABI.accKeyOffset) (by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      omega)
    have hNW : (S.slots.slotPtr k.val + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      omega
    have hEq : accKey sMid (S.slots.slotPtr k.val) = accKey S.slots.sPre (S.slots.slotPtr k.val) :=
      readPubkey_eq_of_memEqRange hNW fun x hx => hHdrMem k x (by
        unfold inSpan at hx ⊢
        change (S.slots.slotPtr k.val + ABI.accKeyOffset).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.slotPtr k.val + ABI.accKeyOffset).toNat + (32 : UInt64).toNat at hx
        have : ABI.accKeyOffset.toNat = 8 := rfl
        have : (88 : UInt64).toNat = 88 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        omega)
    exact hEq.trans (S.facts k.val k.isLt).key
  have hWithinJ : FrameAuto.WithinSlot S.slots ⟨j, hj⟩ (S.slots.slotPtr j)
      (UInt64.ofNat (88 + (S.slots.acct ⟨j, hj⟩).data.size)) := by
    have hInfo : (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (S.slots.slot_info (S.nonDup ⟨j, hj⟩)).2.1
    have hLen : (UInt64.ofNat (88 + (S.slots.acct ⟨j, hj⟩).data.size)).toNat =
        88 + (S.slots.acct ⟨j, hj⟩).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ⟨Nat.le_refl _, ?_⟩
    unfold FrameAuto.slotSize
    change (S.slots.slotPtr j).toNat + (UInt64.ofNat (88 + (S.slots.acct ⟨j, hj⟩).data.size)).toNat ≤
      (S.slots.slotPtr j).toNat + (ABI.accDataOffset.toNat + (S.slots.acct ⟨j, hj⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat)
    rw [hLen]
    have : ABI.accDataOffset.toNat = 88 := rfl
    omega
  have hPres := wd_after_preserves_pool_and_rec S h10 idx hIdx hSpMid hPoolSz
    hHdrsMid hKeysMid hAfter hj2 hWithinJ
  exact wd_commit_slot_of_encodes S j hj hW hEnc hPres hDataLe hLive

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
