import Percolator.Insurance.Audit.InsuranceCpi
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceDirectFrame

Shared Agave direct-mode (`linkedCalleeProgs = []`) CPI account-ownership preservation and
`commitTx` slot readback lemmas for `Percolator.Insurance.Proofs.InsuranceOpFrames` and
`InsuranceShareLedger`.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### `callerSlotPrivileges` Slot Resolution -/

theorem pinCpiCallerSlots_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {p : Ptr}
    (hGe : ACC_MEM_LO.toNat ≤ p.toNat)
    (hSome : ((serializeTxWithCpi c ms sg ix pid cpi).callerSlotPrivileges p).isSome = true) :
    ∃ j : Fin ms.length, p = S.slots.slotPtr j.val + ABI.accLamportsOffset := by
  have hNe0 : p ≠ 0 := by
    intro h0
    subst h0
    have h0' : (0 : UInt64).toNat = 0 := rfl
    have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    omega
  change (pinCpiCallerSlots (fun q =>
    let specs := txAccSpecs c ms sg
    let idxs := List.range specs.length
    (idxs.find? fun i => q == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
      match specs[i]? with
      | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
      | none => none) p).isSome = true at hSome
  unfold pinCpiCallerSlots at hSome
  rw [beq_false_of_ne hNe0, ite_eq_right (by decide)] at hSome
  dsimp only at hSome
  cases hFind : (List.range (txAccSpecs c ms sg).length).find?
      (fun i => p == accPtr ACC_MEM_LO (txAccSpecs c ms sg) i + ABI.accLamportsOffset) with
  | none =>
    rw [hFind] at hSome
    simp at hSome
  | some idx =>
    have hMem := List.mem_of_find?_eq_some hFind
    have hSat := List.find?_some hFind
    rw [List.mem_range, txAccSpecs_length] at hMem
    exact ⟨⟨idx, hMem⟩, beq_iff_eq.mp hSat⟩

/-! ### `decodeCpiInfos` Stack Pointer Bound & Range Helpers -/

private theorem mem_decodeCpiInfos_infoPtr (mem : Ptr → UInt8) (base : Ptr) (n : Nat)
    (hFit : base.toNat + 56 * n ≤ STACK_MEM_HI.toNat) {info : CpiAccountInfo}
    (hMem : info ∈ decodeCpiInfos mem base n) :
    (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
  induction n generalizing base with
  | zero => cases hMem
  | succ k ih =>
    unfold decodeCpiInfos at hMem
    have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h16Nat : (16 : UInt64).toNat = 16 := rfl
    have h56Nat : (56 : UInt64).toNat = 56 := rfl
    rcases List.mem_cons.mp hMem with rfl | hTl
    · have h16 : (base + 16).toNat = base.toNat + 16 := u64_add_toNat_noWrap (by omega)
      change (base + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
      omega
    · have h56 : (base + 56).toNat = base.toNat + 56 := u64_add_toNat_noWrap (by omega)
      exact ih (base + 56) (by omega) hTl

private theorem u64_sub_lt_of_in_range {a b len : UInt64}
    (hNW : b.toNat + len.toNat < 2 ^ 64) (hSub : a - b < len) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + len.toNat := by
  have hLt := UInt64.lt_iff_toNat_lt.mp hSub
  have hMod := UInt64.toNat_sub a b
  have haLt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hbLt : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  omega

private theorem memEq32_iff_memReadPubkey' (mem : Ptr → UInt8) (p q : Ptr) :
    memEq32 mem p q = true ↔ memReadPubkey mem p = memReadPubkey mem q := by
  unfold memEq32 memReadPubkey
  simp only [Bool.and_eq_true, beq_iff_eq, Pubkey.mk.injEq, and_assoc]

private theorem memReadPubkey_eq_of_bytes {m₁ m₂ : Ptr → UInt8} {p : Ptr}
    (hBytes : ∀ k < 32, m₁ (p + UInt64.ofNat k) = m₂ (p + UInt64.ofNat k)) :
    memReadPubkey m₁ p = memReadPubkey m₂ p := by
  have hW (off : Nat) (hoff : off + 8 ≤ 32) :
      memReadU64 m₁ (p + UInt64.ofNat off) = memReadU64 m₂ (p + UInt64.ofNat off) := by
    refine CpiCommitted.word_eq fun j hj => ?_
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact hBytes (off + j) (by omega)
  unfold memReadPubkey
  have h0 : memReadU64 m₁ p = memReadU64 m₂ p := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hW 0 (by decide)
  have h8 : memReadU64 m₁ (p + 8) = memReadU64 m₂ (p + 8) := hW 8 (by decide)
  have h16 : memReadU64 m₁ (p + 16) = memReadU64 m₂ (p + 16) := hW 16 (by decide)
  have h24 : memReadU64 m₁ (p + 24) = memReadU64 m₂ (p + 24) := hW 24 (by decide)
  rw [h0, h8, h16, h24]

private theorem u64_add72_sub32 (p : UInt64) : p + 72 - 32 = p + 40 := by
  have h : p + 72 = p + 40 + 32 := by
    rw [UInt64.add_assoc]
    rfl
  rw [h, UInt64.add_sub_cancel]

/-! ### Direct-Mode `sysInvokeSignedC` Slot Preservation -/

/-- Core Agave direct-mode (`linkedCalleeProgs = []`) CPI slot-preservation theorem.
    Works for ANY `sysInvokeSignedC` call with stack-allocated `infosPtr`, requiring ZERO
    per-callee staging boilerplate. -/
theorem direct_cpi_slot_frame {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid)
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s t : SvmState}
    (hRun : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t)
    (hDirect : s.linkedCalleeProgs = [])
    (hPriv : s.callerSlotPrivileges = (serializeTxWithCpi c ms sg ix pid cpi).callerSlotPrivileges)
    (hInfosStack : infosPtr.toNat + 56 * infosLen.toNat ≤ STACK_MEM_HI.toNat)
    (hDataLens : ∀ j : Fin ms.length,
      s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size)
    (i : Fin ms.length) :
    let spI := S.slots.slotPtr i.val
    let lenI := UInt64.ofNat (S.slots.acct i).data.size
    (memReadPubkey s.mem (spI + ABI.accOwnerOffset) ≠ memReadPubkey s.mem (memReadU64 s.mem ixPtr) →
      AccMemUnchanged s t (spI + ABI.accOwnerOffset) 32 ∧
      AccMemUnchanged s t (spI + ABI.accDataLenOffset) 8 ∧
      AccMemUnchanged s t (S.slots.dataPtr i.val) lenI ∧
      s.readU64 (spI + ABI.accLamportsOffset) ≤ t.readU64 (spI + ABI.accLamportsOffset)) ∧
    (CpiNoForgePid pid s.cpiHandler →
      memReadU64 s.mem (ixPtr + 32) = 9 →
      (let dp := memReadU64 s.mem (ixPtr + 24)
       s.mem dp = IxOp.depositInsurance ∨ s.mem dp = IxOp.withdrawInsurance ∨
       s.mem dp = IxOp.depositBuffer ∨ s.mem dp = IxOp.withdrawBuffer) →
      CpiInfosClean s.mem (decodeCpiInfos s.mem infosPtr infosLen.toNat) →
      memReadPubkey s.mem (spI + ABI.accOwnerOffset) ≠ pid →
      memReadPubkey t.mem (spI + ABI.accOwnerOffset) ≠ pid) := by
  intro spI lenI
  unfold sysInvokeSignedC at hRun
  split at hRun
  · cases hRun
  · dsimp only at hRun
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens
    change (if (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv) = true then
      SvmStep.err 1 s else _) = SvmStep.ok 0 t at hRun
    split at hRun
    · cases hRun
    · rename_i hValid
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hValid
      split at hRun
      · cases hRun
      · let prop := (s.cpiHandler s.mem inv).2
        split at hRun
        · cases hRun
        · rename_i hRcOk
          have hRc0 : (s.cpiHandler s.mem inv).1 = 0 := by
            cases hEq : ((s.cpiHandler s.mem inv).1 != 0) with
            | true => exact absurd hEq hRcOk
            | false =>
              simpa only [bne_eq_false_iff_eq] using hEq
          split at hRun
          · cases hRun
          · split at hRun
            · cases hRun
            · rename_i hLensOk
              have hLensT : cpiDataLensValid s.mem prop inv (cpiActiveInfos s.mem inv) = true := by
                cases hL : cpiDataLensValid s.mem prop inv (cpiActiveInfos s.mem inv) with
                | true => rfl
                | false =>
                  rw [hL] at hLensOk
                  exact absurd rfl hLensOk
              split at hRun
              · cases hRun
              · obtain ⟨_, ht⟩ := SvmStep.ok.inj hRun
                have hMode : cpiModeOf s inv = .direct := by
                  unfold cpiModeOf
                  simp [hDirect]
                have hMemEq (a : Ptr) :
                    t.mem a = if (cpiActiveInfos s.mem inv).any
                        (cpiAccountWritable s.mem prop inv · a .direct)
                      then prop a else s.mem a := by
                  rw [← ht]
                  show (if ((cpiActiveInfos s.mem inv).filterMap
                      (cpiWriteWindowOf s.mem prop inv · (cpiModeOf s inv))).any (·.contains a)
                    then prop a else s.mem a) = _
                  rw [hMode, filterMap_any_contains_eq_cpiAddrWritable]
                have hModeNeCom : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := rfl
                have h40 : (40 : UInt64).toNat = 40 := rfl
                have h72 : (72 : UInt64).toNat = 72 := rfl
                have h80 : (80 : UInt64).toNat = 80 := rfl
                have h88 : (88 : UInt64).toNat = 88 := rfl
                have h32 : (32 : UInt64).toNat = 32 := rfl
                have h8 : (8 : UInt64).toNat = 8 := rfl
                have hActValid : ∀ info ∈ cpiActiveInfos s.mem inv,
                    cpiAccountInfoPinned info = true ∧
                    (∃ j : Fin ms.length, info.lamportsPtr = S.slots.slotPtr j.val + ABI.accLamportsOffset) ∧
                    (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
                  intro info hi
                  have hIV := hValid.2
                  unfold cpiAccountInfosValid at hIV
                  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hIV
                  have hPin := hIV.1 info hi
                  have hSlotSome := hIV.2 info hi
                  have hPinGe : ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat := by
                    unfold cpiAccountInfoPinned at hPin
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPin
                    exact UInt64.le_iff_toNat_le.mp hPin.1.1.1
                  have hPriv0 : (inv.callerSlotPrivileges 0).isSome = true := by
                    change (s.callerSlotPrivileges 0).isSome = true
                    rw [hPriv]
                    rfl
                  have hPrivInfo : ((serializeTxWithCpi c ms sg ix pid cpi).callerSlotPrivileges
                      info.lamportsPtr).isSome = true := by
                    rw [hPriv0] at hSlotSome
                    simp only [Bool.not_true, Bool.false_or] at hSlotSome
                    change (s.callerSlotPrivileges info.lamportsPtr).isSome = true at hSlotSome
                    rw [← hPriv]
                    exact hSlotSome
                  refine ⟨hPin, pinCpiCallerSlots_slot S hPinGe hPrivInfo,
                    mem_decodeCpiInfos_infoPtr s.mem infosPtr infosLen.toNat hInfosStack
                      (cpiActiveInfos_mem hi)⟩
                have hDisjOther {info : CpiAccountInfo} (hi : info ∈ cpiActiveInfos s.mem inv)
                    {j : Fin ms.length} (hjNe : j ≠ i)
                    (hLamJ : info.lamportsPtr = S.slots.slotPtr j.val + ABI.accLamportsOffset)
                    {x : Ptr} (hxIn : (S.slots.slotPtr i.val).toNat ≤ x.toNat ∧
                      x.toNat < (S.slots.slotPtr i.val).toNat + 88 + (S.slots.acct i).data.size) :
                    cpiAccountWritable s.mem prop inv info x .direct = false := by
                  obtain ⟨hPin, _, hInfoStk⟩ := hActValid info hi
                  unfold cpiAccountInfoPinned at hPin
                  simp only [Bool.and_eq_true, beq_iff_eq] at hPin
                  have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
                  have hInfI := (S.slots.slot_info (S.nonDup i)).2.1
                  have hLoI := (S.slots.slot_info (S.nonDup i)).1
                  have hLamNW : (S.slots.slotPtr j.val + 72).toNat = (S.slots.slotPtr j.val).toNat + 72 :=
                    u64_add_toNat_noWrap (by omega)
                  have hOwnPtr : info.ownerPtr = S.slots.slotPtr j.val + 40 := by
                    rw [hPin.1.2, hLamJ]
                    exact u64_add72_sub32 (S.slots.slotPtr j.val)
                  have hOwnNW : (S.slots.slotPtr j.val + 40).toNat = (S.slots.slotPtr j.val).toNat + 40 :=
                    u64_add_toNat_noWrap (by omega)
                  have hLenPtr : info.lamportsPtr + 8 = S.slots.slotPtr j.val + 80 := by
                    rw [hLamJ]
                    change S.slots.slotPtr j.val + 72 + 8 = S.slots.slotPtr j.val + 80
                    rw [UInt64.add_assoc]
                    rfl
                  have hLenNW : (S.slots.slotPtr j.val + 80).toNat = (S.slots.slotPtr j.val).toNat + 80 :=
                    u64_add_toNat_noWrap (by omega)
                  have hDatPtr : info.dataPtr = S.slots.slotPtr j.val + 88 := by
                    rw [hPin.2, hLamJ]
                    change S.slots.slotPtr j.val + 72 + 16 = S.slots.slotPtr j.val + 88
                    rw [UInt64.add_assoc]
                    rfl
                  have hDatNW : (S.slots.slotPtr j.val + 88).toNat = (S.slots.slotPtr j.val).toNat + 88 :=
                    u64_add_toNat_noWrap (by omega)
                  have hSlotDisj := TxCommitFrame.slotDisjoint hjNe (S.nonDup j) (S.nonDup i)
                  have hMax10240 : ABI.maxPermittedDataIncrease.toNat = MAX_PERMITTED_DATA_INCREASE.toNat := rfl
                  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
                  unfold cpiAccountWritable cpiWriteWindowOf
                  by_cases hWr : cpiMetaAllowsWrite s.mem inv info = true
                  · simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hModeNeCom,
                      CpiWriteWindow.contains, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
                    have hNotLam : ¬ (x - info.lamportsPtr < 8) := by
                      intro hLt
                      have hR := u64_sub_lt_of_in_range (by
                        rw [hLamJ]
                        change (S.slots.slotPtr j.val + 72).toNat + 8 < 2 ^ 64
                        omega) hLt
                      rw [hLamJ] at hR
                      change (S.slots.slotPtr j.val + 72).toNat ≤ x.toNat ∧
                        x.toNat < (S.slots.slotPtr j.val + 72).toNat + 8 at hR
                      rcases hSlotDisj with hL | hR2
                      all_goals omega
                    refine ⟨.inr (decide_eq_false hNotLam), ?_⟩
                    by_cases hOwn : memEq32 s.mem info.ownerPtr inv.progKeyPtr = true
                    · right
                      unfold cpiDataLensValid at hLensT
                      have hDLAll := List.all_eq_true.mp hLensT info hi
                      simp only [hWr, hOwn, Bool.not_true, Bool.or_self, Bool.false_eq_true,
                        ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hDLAll
                      have hLenEq : info.dataLen.toNat = (S.slots.acct j).data.size := by
                        have h1 : info.dataLen = s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) := by
                          rw [hDLAll.1.1.1.1, hLenPtr]
                          rfl
                        rw [h1, hDataLens j]
                        have hSz := S.sizes (ms[j.val]'j.isLt) (List.getElem_mem j.isLt)
                        change (S.slots.acct j).data.size ≤ MAX_PERMITTED_DATA_LENGTH at hSz
                        have : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
                        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                      have hNoWrapLen : info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
                        rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by omega)]
                        omega
                      have hMaxLe : (cpiWritebackDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16))).toNat ≤
                          (S.slots.acct j).data.size + MAX_PERMITTED_DATA_INCREASE.toNat := by
                        have hC := UInt64.le_iff_toNat_le.mp
                          (cpiWritebackDataLen_le (newLen := memReadU64 prop (info.infoPtr + 16)) hNoWrapLen)
                        rw [u64_add_toNat_noWrap (by omega), hLenEq] at hC
                        exact hC
                      have hNotOwn : ¬ (x - info.ownerPtr < 32) := by
                        intro hLt
                        have hR := u64_sub_lt_of_in_range (by
                          rw [hOwnPtr]
                          omega) hLt
                        rw [hOwnPtr] at hR
                        rcases hSlotDisj with hL | hR2
                        all_goals omega
                      have hNotInf : ¬ (x - (info.infoPtr + 16) < 8) := by
                        intro hLt
                        have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
                        have hR := u64_sub_lt_of_in_range (by omega) hLt
                        omega
                      have hNotDL : ¬ (x - (info.lamportsPtr + 8) < 8) := by
                        intro hLt
                        have hR := u64_sub_lt_of_in_range (by
                          rw [hLenPtr]
                          omega) hLt
                        rw [hLenPtr] at hR
                        rcases hSlotDisj with hL | hR2
                        all_goals omega
                      have hNotDat : ¬ (x - info.dataPtr <
                          cpiWritebackDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16))) := by
                        intro hLt
                        have hR := u64_sub_lt_of_in_range (by
                          rw [hDatPtr]
                          omega) hLt
                        rw [hDatPtr] at hR
                        rcases hSlotDisj with hL | hR2
                        all_goals omega
                      simp only [hOwn, Bool.false_or, ↓reduceIte]
                      exact ⟨⟨⟨decide_eq_false hNotOwn, decide_eq_false hNotInf⟩,
                        decide_eq_false hNotDL⟩, decide_eq_false hNotDat⟩
                    · left
                      simp [hOwn]
                  · simp [hWr]
                have hInfI : spI.toNat + 88 + (S.slots.acct i).data.size +
                    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (S.slots.slot_info (S.nonDup i)).2.1
                have hLoI : ACC_MEM_LO.toNat ≤ spI.toNat := (S.slots.slot_info (S.nonDup i)).1
                have hOwnNWI : (spI + 40).toNat = spI.toNat + 40 := u64_add_toNat_noWrap (by omega)
                have hLamNWI : (spI + 72).toNat = spI.toNat + 72 := u64_add_toNat_noWrap (by omega)
                have hLenNWI : (spI + 80).toNat = spI.toNat + 80 := u64_add_toNat_noWrap (by omega)
                have hDatNWI : (spI + 88).toNat = spI.toNat + 88 := u64_add_toNat_noWrap (by omega)
                have hOwnAddrEq : spI + ABI.accOwnerOffset = spI + 40 := rfl
                have hLamAddrEq : spI + ABI.accLamportsOffset = spI + 72 := rfl
                have hLenAddrEq : spI + ABI.accDataLenOffset = spI + 80 := rfl
                have hDatAddrEq : S.slots.dataPtr i.val = spI + 88 := rfl
                have hLenINat : lenI.toNat = (S.slots.acct i).data.size := by
                  have hSz := S.sizes (ms[i.val]'i.isLt) (List.getElem_mem i.isLt)
                  change (S.slots.acct i).data.size ≤ MAX_PERMITTED_DATA_LENGTH at hSz
                  have : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
                  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                have hForeignByte (hNeCallee : memReadPubkey s.mem (spI + ABI.accOwnerOffset) ≠
                    memReadPubkey s.mem (memReadU64 s.mem ixPtr))
                    {x : Ptr} (hxIn : spI.toNat ≤ x.toNat ∧ x.toNat < spI.toNat + 88 + (S.slots.acct i).data.size)
                    (hxNoLam : x.toNat < spI.toNat + 72 ∨ spI.toNat + 80 ≤ x.toNat) :
                    s.mem x = t.mem x := by
                  rw [hMemEq x]
                  suffices hAll : (cpiActiveInfos s.mem inv).any
                      (cpiAccountWritable s.mem prop inv · x .direct) = false by
                    simp [hAll]
                  rw [List.any_eq_false]
                  intro info hi
                  obtain ⟨hPin, ⟨j, hLamJ⟩, _⟩ := hActValid info hi
                  by_cases hji : j = i
                  · subst hji
                    unfold cpiAccountInfoPinned at hPin
                    simp only [Bool.and_eq_true, beq_iff_eq] at hPin
                    have hOwnPtr : info.ownerPtr = spI + ABI.accOwnerOffset := by
                      rw [hPin.1.2, hLamJ]
                      exact u64_add72_sub32 spI
                    have hOwnFalse : memEq32 s.mem info.ownerPtr inv.progKeyPtr = false := by
                      cases hEq : memEq32 s.mem info.ownerPtr inv.progKeyPtr with
                      | false => rfl
                      | true =>
                        have hPk := (memEq32_iff_memReadPubkey' s.mem info.ownerPtr inv.progKeyPtr).mp hEq
                        rw [hOwnPtr] at hPk
                        exact absurd hPk hNeCallee
                    unfold cpiAccountWritable cpiWriteWindowOf
                    by_cases hWr : cpiMetaAllowsWrite s.mem inv info = true
                    · have hNotLam : ¬ (x - info.lamportsPtr < 8) := by
                        intro hLt
                        have hR := u64_sub_lt_of_in_range (by
                          rw [hLamJ, hLamAddrEq]
                          omega) hLt
                        rw [hLamJ, hLamAddrEq] at hR
                        omega
                      simp [hWr, hModeNeCom, hOwnFalse, CpiWriteWindow.contains,
                        decide_eq_false hNotLam]
                    · simp [hWr]
                  · simp [hDisjOther hi hji hLamJ hxIn]
                refine ⟨?_, ?_⟩
                · intro hNeCallee
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro x hx
                    unfold inSpan at hx
                    rw [hOwnAddrEq, hOwnNWI] at hx
                    exact hForeignByte hNeCallee (x := x) (by omega) (.inl (by omega))
                  · intro x hx
                    unfold inSpan at hx
                    rw [hLenAddrEq, hLenNWI] at hx
                    exact hForeignByte hNeCallee (x := x) (by omega) (.inr (by omega))
                  · intro x hx
                    unfold inSpan at hx
                    rw [hDatAddrEq, hDatNWI, hLenINat] at hx
                    exact hForeignByte hNeCallee (x := x) (by omega) (.inr (by omega))
                  · by_cases hAny : ∃ info ∈ cpiActiveInfos s.mem inv,
                        cpiMetaAllowsWrite s.mem inv info = true ∧
                        info.lamportsPtr = spI + ABI.accLamportsOffset ∧
                        memReadU64 prop info.lamportsPtr ≥ memReadU64 s.mem info.lamportsPtr
                    · obtain ⟨info, hi, hWr, hLamEq, hGe⟩ := hAny
                      have hReadEq : t.readU64 (spI + ABI.accLamportsOffset) =
                          memReadU64 prop (spI + ABI.accLamportsOffset) := by
                        rw [← memReadU64_eq_readU64]
                        refine CpiCommitted.word_eq fun k hk => ?_
                        rw [hMemEq]
                        have hTrue : (cpiActiveInfos s.mem inv).any
                            (cpiAccountWritable s.mem prop inv ·
                              (spI + ABI.accLamportsOffset + UInt64.ofNat k) .direct) = true := by
                          rw [List.any_eq_true]
                          refine ⟨info, hi, ?_⟩
                          unfold cpiAccountWritable cpiWriteWindowOf
                          simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                            CpiWriteWindow.contains, Bool.or_eq_true, Bool.and_eq_true]
                          left
                          refine ⟨by simp [hGe], ?_⟩
                          rw [← hLamEq, UInt64.add_comm info.lamportsPtr, UInt64.add_sub_cancel]
                          exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by
                            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h8]
                            exact hk))
                        simp [hTrue]
                      rw [hReadEq, ← memReadU64_eq_readU64]
                      simpa [hLamEq] using hGe
                    · have hEqLam : t.readU64 (spI + ABI.accLamportsOffset) =
                          s.readU64 (spI + ABI.accLamportsOffset) := by
                        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
                        refine CpiCommitted.word_eq fun k hk => ?_
                        rw [hMemEq]
                        suffices hFalse : (cpiActiveInfos s.mem inv).any
                            (cpiAccountWritable s.mem prop inv ·
                              (spI + ABI.accLamportsOffset + UInt64.ofNat k) .direct) = false by
                          simp [hFalse]
                        rw [List.any_eq_false]
                        intro info hi
                        obtain ⟨hPin, ⟨j, hLamJ⟩, _⟩ := hActValid info hi
                        have hKNat : (UInt64.ofNat k).toNat = k := by
                          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                        have hXNW : (spI + ABI.accLamportsOffset + UInt64.ofNat k).toNat =
                            spI.toNat + 72 + k := by
                          rw [hLamAddrEq, u64_add_toNat_noWrap (by omega), hLamNWI, hKNat]
                        by_cases hji : j = i
                        · subst hji
                          unfold cpiAccountInfoPinned at hPin
                          simp only [Bool.and_eq_true, beq_iff_eq] at hPin
                          have hOwnPtr : info.ownerPtr = spI + ABI.accOwnerOffset := by
                            rw [hPin.1.2, hLamJ]
                            exact u64_add72_sub32 spI
                          have hOwnFalse : memEq32 s.mem info.ownerPtr inv.progKeyPtr = false := by
                            cases hEq : memEq32 s.mem info.ownerPtr inv.progKeyPtr with
                            | false => rfl
                            | true =>
                              have hPk := (memEq32_iff_memReadPubkey' s.mem info.ownerPtr inv.progKeyPtr).mp hEq
                              rw [hOwnPtr] at hPk
                              exact absurd hPk hNeCallee
                          unfold cpiAccountWritable cpiWriteWindowOf
                          by_cases hWr : cpiMetaAllowsWrite s.mem inv info = true
                          · have hNotGe : ¬ (memReadU64 prop info.lamportsPtr ≥ memReadU64 s.mem info.lamportsPtr) :=
                              fun hGe => hAny ⟨info, hi, hWr, hLamJ, hGe⟩
                            simp [hWr, hModeNeCom, hOwnFalse, CpiWriteWindow.contains, decide_eq_false hNotGe]
                          · simp [hWr]
                        · simp [hDisjOther hi hji hLamJ (by
                          change spI.toNat ≤ _ ∧ _ < spI.toNat + 88 + (S.slots.acct i).data.size
                          rw [hXNW]
                          omega)]
                      rw [hEqLam]
                      exact UInt64.le_refl _
                · intro hNoForge hLen9 hOpLiq hClean hNotPid
                  by_cases hOwnedInfo : ∃ info ∈ cpiActiveInfos s.mem inv,
                      cpiMetaAllowsWrite s.mem inv info = true ∧
                      info.lamportsPtr = spI + ABI.accLamportsOffset ∧
                      memEq32 s.mem info.ownerPtr inv.progKeyPtr = true
                  · obtain ⟨info, hi, hWr, hLamEq, hOwnEq⟩ := hOwnedInfo
                    obtain ⟨hPin, _, _⟩ := hActValid info hi
                    unfold cpiAccountInfoPinned at hPin
                    simp only [Bool.and_eq_true, beq_iff_eq] at hPin
                    have hOwnPtr : info.ownerPtr = spI + ABI.accOwnerOffset := by
                      rw [hPin.1.2, hLamEq]
                      exact u64_add72_sub32 spI
                    have hPkEq : memReadPubkey t.mem (spI + ABI.accOwnerOffset) =
                        memReadPubkey prop info.ownerPtr := by
                      rw [hOwnPtr]
                      refine memReadPubkey_eq_of_bytes fun k hk => ?_
                      rw [hMemEq]
                      have hTrue : (cpiActiveInfos s.mem inv).any
                          (cpiAccountWritable s.mem prop inv ·
                            (spI + ABI.accOwnerOffset + UInt64.ofNat k) .direct) = true := by
                        rw [List.any_eq_true]
                        refine ⟨info, hi, ?_⟩
                        unfold cpiAccountWritable cpiWriteWindowOf
                        simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hModeNeCom,
                          hOwnEq, CpiWriteWindow.contains, Bool.true_or, Bool.true_and, Bool.or_eq_true]
                        right
                        left
                        left
                        left
                        rw [← hOwnPtr, UInt64.add_comm info.ownerPtr, UInt64.add_sub_cancel]
                        exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by
                          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h32]
                          exact hk))
                      simp [hTrue]
                    have hProgEq : memReadPubkey s.mem info.ownerPtr = memReadPubkey s.mem inv.progKeyPtr :=
                      (memEq32_iff_memReadPubkey' s.mem info.ownerPtr inv.progKeyPtr).mp hOwnEq
                    have hProgNe : memReadPubkey s.mem inv.progKeyPtr ≠ pid :=
                      hProgEq ▸ (hOwnPtr.symm ▸ hNotPid)
                    rw [hPkEq]
                    exact hNoForge s.mem inv info hProgNe hLen9 hOpLiq hClean hValid.1 hRc0 hi (hOwnPtr.symm ▸ hNotPid)
                  · have hPkEq : memReadPubkey t.mem (spI + ABI.accOwnerOffset) =
                        memReadPubkey s.mem (spI + ABI.accOwnerOffset) := by
                      refine memReadPubkey_eq_of_bytes fun k hk => ?_
                      rw [hMemEq]
                      suffices hFalse : (cpiActiveInfos s.mem inv).any
                          (cpiAccountWritable s.mem prop inv ·
                            (spI + ABI.accOwnerOffset + UInt64.ofNat k) .direct) = false by
                        simp [hFalse]
                      rw [List.any_eq_false]
                      intro info hi
                      obtain ⟨hPin, ⟨j, hLamJ⟩, _⟩ := hActValid info hi
                      have hKNat : (UInt64.ofNat k).toNat = k := by
                        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                      have hXNW : (spI + ABI.accOwnerOffset + UInt64.ofNat k).toNat =
                          spI.toNat + 40 + k := by
                        rw [hOwnAddrEq, u64_add_toNat_noWrap (by omega), hOwnNWI, hKNat]
                      by_cases hji : j = i
                      · subst hji
                        unfold cpiAccountWritable cpiWriteWindowOf
                        by_cases hWr : cpiMetaAllowsWrite s.mem inv info = true
                        · have hOwnFalse : memEq32 s.mem info.ownerPtr inv.progKeyPtr = false := by
                            cases hEq : memEq32 s.mem info.ownerPtr inv.progKeyPtr with
                            | false => rfl
                            | true => exact absurd ⟨info, hi, hWr, hLamJ, hEq⟩ hOwnedInfo
                          have hNotLam : ¬ (spI + ABI.accOwnerOffset + UInt64.ofNat k - info.lamportsPtr < 8) := by
                            intro hLt
                            have hR := u64_sub_lt_of_in_range (by
                              rw [hLamJ, hLamAddrEq]
                              omega) hLt
                            rw [hLamJ, hLamAddrEq] at hR
                            omega
                          simp [hWr, hModeNeCom, hOwnFalse, CpiWriteWindow.contains,
                            decide_eq_false hNotLam]
                        · simp [hWr]
                      · simp [hDisjOther hi hji hLamJ (by
                          change spI.toNat ≤ _ ∧ _ < spI.toNat + 88 + (S.slots.acct i).data.size
                          rw [hXNW]
                          omega)]
                    rw [hPkEq]
                    exact hNotPid

/-! ### `commitTx` Slot Readback Helpers -/

private theorem commitAcctsGo_other {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {sPost : SvmState} {k : Pubkey} :
    ∀ (idx : Nat) (rem : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      (∀ m ∈ rem, m.key ≠ k) →
      commitAcctsGo ms (txAccSpecs c ms sg) sPost idx rem ss acc k = acc k
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | idx, m :: rem, sp :: ss, acc, hNe => by
    unfold commitAcctsGo
    rw [commitAcctsGo_other (c := c) (ms := ms) (sg := sg) (sPost := sPost) (k := k)
      (idx + 1) rem ss _ (fun x hx => hNe x (List.mem_cons_of_mem _ hx))]
    split
    · have hKm : (k == m.key) = false := beq_false_of_ne (Ne.symm (hNe m List.mem_cons_self))
      dsimp only
      rw [hKm]
      rfl
    · rfl

theorem commitTx_writable_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (sPost : SvmState)
    (i : Fin ms.length) (hWr : metaIsWritable ms (ms[i.val]'i.isLt).key = true) :
    let k := (ms[i.val]'i.isLt).key
    let aPost := readChainAcctFromSlot sPost k (S.slots.slotPtr i.val) (c.acctOrEmpty k).executable
    (commitTx c ms sg sPost).accts k = if aPost.lamports == 0 then none else some aPost := by
  intro k aPost
  have hLenSpecs : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hILtS : i.val < (txAccSpecs c ms sg).length := hLenSpecs.symm ▸ i.isLt
  have hND : ((txAccSpecs c ms sg)[i.val]'hILtS).isDup = false :=
    S.slots.hNonDup i (S.nonDup i)
  have hExec : (((txAccSpecs c ms sg)[i.val]'hILtS).isExecutable != 0) =
      (c.acctOrEmpty k).executable := by
    have hF := (txAccSpecs_nonDup_fields c ms sg i.isLt hND).2.2.2.2.2.1
    rw [hF]
    cases (c.acctOrEmpty k).executable
    all_goals rfl
  have hSplit : ∀ (idx : Nat) (rem : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct)
      (hLen : rem.length = ss.length)
      (hNodup : (rem.map TxAccMeta.key).Nodup)
      (j : Nat) (hj : j < rem.length)
      (hKey : (rem[j]'hj).key = k)
      (hSpND : (ss[j]'(hLen ▸ hj)).isDup = false),
      commitAcctsGo ms (txAccSpecs c ms sg) sPost idx rem ss acc k =
        let aP := readChainAcctFromSlot sPost k
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (idx + j))
          ((ss[j]'(hLen ▸ hj)).isExecutable != 0)
        if aP.lamports == 0 then none else some aP := by
    intro idx rem
    induction rem generalizing idx with
    | nil =>
      intro _ _ _ _ j hj
      simp at hj
    | cons m rem' ih =>
      intro ss acc hLen hNodup j hj hKey hSpND
      cases ss with
      | nil => simp at hLen
      | cons sp ss' =>
        rw [List.map_cons, List.nodup_cons] at hNodup
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at hKey hSpND
          unfold commitAcctsGo
          have hNoK : ∀ x ∈ rem', x.key ≠ k := by
            intro x hx hEq
            exact hNodup.1 (hKey.trans hEq.symm ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
          rw [commitAcctsGo_other (c := c) (ms := ms) (sg := sg) (sPost := sPost) (k := k)
            (idx + 1) rem' ss' _ hNoK]
          change (if (metaIsWritable ms m.key && !sp.isDup) = true then _ else acc) k = _
          have hWrK : metaIsWritable ms k = true := hWr
          simp only [hKey, hWrK, hSpND, Bool.not_false, Bool.and_true, ↓reduceIte,
            beq_self_eq_true, Nat.add_zero, List.getElem_cons_zero]
        | succ j' =>
          simp only [List.getElem_cons_succ] at hKey hSpND
          unfold commitAcctsGo
          have hJ'Lt : j' < rem'.length := by
            simp only [List.length_cons] at hj
            omega
          have hStep := ih (idx + 1) ss'
            (if (metaIsWritable ms m.key && !sp.isDup) = true then
              let aP0 := readChainAcctFromSlot sPost m.key
                (accPtr ACC_MEM_LO (txAccSpecs c ms sg) idx) (sp.isExecutable != 0)
              fun q => if q == m.key then (if aP0.lamports == 0 then none else some aP0) else acc q
            else acc)
            (by
              simp only [List.length_cons] at hLen
              omega) hNodup.2 j' hJ'Lt hKey hSpND
          have hIdx : idx + 1 + j' = idx + (j' + 1) := by omega
          rw [hIdx] at hStep
          exact hStep
  have hRes := hSplit 0 ms (txAccSpecs c ms sg) c.accts hLenSpecs.symm S.keys
    i.val i.isLt rfl hND
  unfold commitTx
  dsimp only
  rw [hRes]
  simp only [Nat.zero_add, hExec]
  rfl

/-- Lift unchanged `owner`/`dataLen`/`data` + non-decreasing `lamports` on a live slot `i`
    through `commitTx`. -/
theorem commitTx_slot_preserve_live {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {sPost : SvmState}
    (i : Fin ms.length) {a : ChainAcct}
    (hLk : c.accts (ms[i.val]'i.isLt).key = some a) (hLive : a.lamports ≠ 0)
    (hOwn : AccMemUnchanged (serializeTxWithCpi c ms sg ix pid cpi) sPost
      (S.slots.slotPtr i.val + ABI.accOwnerOffset) 32)
    (hLen : AccMemUnchanged (serializeTxWithCpi c ms sg ix pid cpi) sPost
      (S.slots.slotPtr i.val + ABI.accDataLenOffset) 8)
    (hDat : AccMemUnchanged (serializeTxWithCpi c ms sg ix pid cpi) sPost
      (S.slots.dataPtr i.val) (UInt64.ofNat a.data.size))
    (hLam : (serializeTxWithCpi c ms sg ix pid cpi).readU64
        (S.slots.slotPtr i.val + ABI.accLamportsOffset) ≤
      sPost.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset)) :
    ∃ a', (commitTx c ms sg sPost).accts (ms[i.val]'i.isLt).key = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data := by
  let k := (ms[i.val]'i.isLt).key
  by_cases hWr : metaIsWritable ms k = true
  · have hCom := commitTx_writable_slot S sPost i hWr
    dsimp only at hCom
    let s0 := serializeTxWithCpi c ms sg ix pid cpi
    have hAcctEq : S.slots.acct i = a := by
      unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta Chain.acctOrEmpty
      rw [hLk]
    have hSlotInfo := S.slots.slot_info (S.nonDup i)
    have hPBound : (S.slots.slotPtr i.val).toNat + 88 + a.data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hAcctEq ▸ hSlotInfo.2.1
    have hFacts := S.facts i.val i.isLt
    have hS0Mem : s0.mem = S.slots.sPre.mem := rfl
    have hLam0 : s0.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) = a.lamports := by
      rw [← memReadU64_eq_readU64, hS0Mem, memReadU64_eq_readU64, ← hAcctEq]
      exact hFacts.lamports
    have hPostLamNe0 : sPost.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 := by
      rw [hLam0] at hLam
      intro h0
      rw [h0] at hLam
      exact hLive (UInt64.le_antisymm hLam UInt64.zero_le)
    have hOwnEq : readPubkey sPost (S.slots.slotPtr i.val + ABI.accOwnerOffset) = a.owner := by
      have h0 : memReadPubkey s0.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) = a.owner := by
        rw [hS0Mem]
        have hF := hFacts.owner
        rw [hAcctEq] at hF
        exact hF
      rw [← h0]
      change memReadPubkey sPost.mem _ = memReadPubkey s0.mem _
      refine memReadPubkey_eq_of_bytes fun j hj => ?_
      have hNW1 : (S.slots.slotPtr i.val + ABI.accOwnerOffset).toNat = (S.slots.slotPtr i.val).toNat + 40 :=
        u64_add_toNat_noWrap (by
          have : ABI.accOwnerOffset.toNat = 40 := rfl
          omega)
      have hIn : inSpan (S.slots.slotPtr i.val + ABI.accOwnerOffset) 32
          (S.slots.slotPtr i.val + ABI.accOwnerOffset + UInt64.ofNat j) := by
        unfold inSpan
        have hJNat : (UInt64.ofNat j).toNat = j := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hNW2 : (S.slots.slotPtr i.val + ABI.accOwnerOffset + UInt64.ofNat j).toNat =
            (S.slots.slotPtr i.val + ABI.accOwnerOffset).toNat + (UInt64.ofNat j).toNat :=
          u64_add_toNat_noWrap (by omega)
        rw [hNW2, hNW1, hJNat]
        have : (32 : UInt64).toNat = 32 := rfl
        omega
      exact (hOwn _ hIn).symm
    have hLenEq : sPost.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset) =
        UInt64.ofNat a.data.size := by
      have h0 : s0.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat a.data.size := by
        rw [← memReadU64_eq_readU64, hS0Mem, memReadU64_eq_readU64, ← hAcctEq]
        exact hFacts.dataLen
      rw [← h0, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
      refine CpiCommitted.word_eq fun j hj => ?_
      have hNW1 : (S.slots.slotPtr i.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr i.val).toNat + 80 :=
        u64_add_toNat_noWrap (by
          have : ABI.accDataLenOffset.toNat = 80 := rfl
          omega)
      have hIn : inSpan (S.slots.slotPtr i.val + ABI.accDataLenOffset) 8
          (S.slots.slotPtr i.val + ABI.accDataLenOffset + UInt64.ofNat j) := by
        unfold inSpan
        have hJNat : (UInt64.ofNat j).toNat = j := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hNW2 : (S.slots.slotPtr i.val + ABI.accDataLenOffset + UInt64.ofNat j).toNat =
            (S.slots.slotPtr i.val + ABI.accDataLenOffset).toNat + (UInt64.ofNat j).toNat :=
          u64_add_toNat_noWrap (by omega)
        rw [hNW2, hNW1, hJNat]
        have : (8 : UInt64).toNat = 8 := rfl
        omega
      exact (hLen _ hIn).symm
    have hSzLt : a.data.size < 2 ^ 64 := by omega
    have hDataEq : (readChainAcctFromSlot sPost k (S.slots.slotPtr i.val)
        (c.acctOrEmpty k).executable).data = a.data := by
      unfold readChainAcctFromSlot
      dsimp only
      rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
      apply ByteArray.ext
      apply Array.ext
      · exact Array.size_ofFn
      · intro j hj1 hj2
        simp only [readByteArray, Array.getElem_ofFn]
        have hJLt : j < a.data.size := hj2
        have hNW1 : (S.slots.dataPtr i.val).toNat = (S.slots.slotPtr i.val).toNat + 88 :=
          FrameAuto.dataPtr_noWrap (FrameAuto.header_end_lt (S.nonDup i))
        have hJNat : (UInt64.ofNat j).toNat = j := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hSzNat : (UInt64.ofNat a.data.size).toNat = a.data.size := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
        have hIn : inSpan (S.slots.dataPtr i.val) (UInt64.ofNat a.data.size)
            (S.slots.slotPtr i.val + ABI.accDataOffset + UInt64.ofNat j) := by
          unfold inSpan
          change (S.slots.dataPtr i.val).toNat ≤ (S.slots.dataPtr i.val + UInt64.ofNat j).toNat ∧
            (S.slots.dataPtr i.val + UInt64.ofNat j).toNat <
              (S.slots.dataPtr i.val).toNat + (UInt64.ofNat a.data.size).toNat
          have hNW2 : (S.slots.dataPtr i.val + UInt64.ofNat j).toNat =
              (S.slots.dataPtr i.val).toNat + (UInt64.ofNat j).toNat :=
            u64_add_toNat_noWrap (by omega)
          rw [hNW2, hJNat, hSzNat]
          omega
        have hMemJ := (hDat _ hIn).symm
        have hImg : s0.mem (S.slots.slotPtr i.val + ABI.accDataOffset + UInt64.ofNat j) =
            byteArrayRead a.data j := by
          have hB := hSlotInfo.2.2.2.2.2.2.2.2.2 j (by
            rw [hAcctEq]
            exact hJLt)
          rw [hAcctEq] at hB
          exact hB
        have hReadEq : byteArrayRead a.data j = a.data.data[j]'hj2 := by
          unfold byteArrayRead
          exact dite_eq_left hJLt
        exact hMemJ.trans (hImg.trans hReadEq)
    refine ⟨readChainAcctFromSlot sPost k (S.slots.slotPtr i.val) (c.acctOrEmpty k).executable, ?_,
      hOwnEq, hDataEq⟩
    rw [hCom]
    have hLamP : (readChainAcctFromSlot sPost k (S.slots.slotPtr i.val)
        (c.acctOrEmpty k).executable).lamports =
        sPost.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) := rfl
    rw [hLamP, beq_false_of_ne hPostLamNe0]
    rfl
  · rw [commitTx_readOnly_eq c ms sg sPost (Bool.eq_false_iff.mpr hWr)]
    exact ⟨a, hLk, rfl, rfl⟩

/-- Lift `owner(i) ≠ pid` on slot `i` through `commitTx`. -/
theorem commitTx_slot_preserve_non_pid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {sPost : SvmState}
    (i : Fin ms.length) (hPre : ∀ a, c.accts (ms[i.val]'i.isLt).key = some a → a.owner ≠ pid)
    (hOwnNe : memReadPubkey sPost.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) ≠ pid) :
    ∀ a', (commitTx c ms sg sPost).accts (ms[i.val]'i.isLt).key = some a' → a'.owner ≠ pid := by
  let k := (ms[i.val]'i.isLt).key
  by_cases hWr : metaIsWritable ms k = true
  · have hCom := commitTx_writable_slot S sPost i hWr
    dsimp only at hCom
    intro a' hLk
    rw [hCom] at hLk
    split at hLk
    · cases hLk
    · cases Option.some.inj hLk
      exact hOwnNe
  · intro a' hLk
    rw [commitTx_readOnly_eq c ms sg sPost (Bool.eq_false_iff.mpr hWr)] at hLk
    exact hPre a' hLk

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
