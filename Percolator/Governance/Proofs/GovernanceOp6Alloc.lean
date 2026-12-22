import Percolator.Governance.Proofs.GovernanceHelpers
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.SplTokenSpecs

/-!
# Percolator.Governance.Proofs.GovernanceOp6Alloc

Kernel-checked step specification (`AllocVoteStepFacts`, `allocVoteRecord_step_facts`) for Op 6
(`AllocVoteRecord`) over REAL `Percolator.GovernanceModule.dispatch`, composing `allocVotePrefix`
with `TypedCpi.systemTransfer_ok`, `defaultCpiHandler_systemAllocate_frame_ok`, and
`defaultCpiHandler_systemAssign_exact_ok`.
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
open LeanSVM.Verify.SplTokenSpecs
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

private theorem memReadU64_eq_span {m1 m2 : UInt64 → UInt8} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (h : ∀ x, inSpan p 8 x → m1 x = m2 x) :
    memReadU64 m1 p = memReadU64 m2 p := by
  rw [memReadU64_eq_readU64 { SvmState.empty with mem := m1 },
      memReadU64_eq_readU64 { SvmState.empty with mem := m2 }]
  exact mem_eq_u64_span hNW h

/-! ### 1. Generic System-Program `Allocate` & `Assign` With-Seeds Frame Lemmas -/

/-- Exact frame + `dataLen = 0` precondition + post-`dataLen ∈ {0, space}` for
    `Token2022.systemAllocateWithSeeds` under `defaultCpiHandler`. -/
private theorem systemAllocateWithSeeds_step
    {sysProg pdaAcc : AccountView} {space seeds seedCount : UInt64} {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 144 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat)
    (hAccNW : pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (hOk : Token2022.systemAllocateWithSeeds sysProg pdaAcc space seeds seedCount s = .ok () s') :
    s'.stackSp = s.stackSp - 144 ∧ s'.cpiHandler = defaultCpiHandler ∧
    s.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 ∧
    (s'.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 ∨
     s'.readU64 (pdaAcc + ABI.accDataLenOffset) = space) ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (pdaAcc + ABI.accDataLenOffset) 8 x →
      ¬ inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x →
      s'.mem x = s.mem x) := by
  unfold Token2022.systemAllocateWithSeeds at hOk
  obtain ⟨_, s0, hSysChk, hOk1⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨hS0, h0, h8, h16, h24⟩ := CPI.checkSystemProg_sound sysProg s s0 hSysChk
  cases hS0
  have hSysId : accKey s sysProg = systemProgId := by
    unfold accKey readPubkey AccountView.keyPtr systemProgId
    unfold AccountView.keyPtr at h0 h8 h16 h24
    have hP0 : sysProg + ABI.accKeyOffset + 0 = sysProg + ABI.accKeyOffset := by simp
    rw [hP0] at h0
    rw [h0, h8, h16, h24]
    rfl
  rcases (bind_ok_iff ..).mp hOk1 with ⟨b, sA, hAlloc, hOk⟩
  have ⟨hB, hBHi, hsA⟩ := SplTokenSpecs.stackAlloc_ok (n := 144) (by decide) hSpLo hAlloc
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold Token2022.writeSignerGroup at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sG1, hGrp, hOk⟩
  rcases (bind_ok_iff ..).mp hGrp with ⟨_, sGR, hGR, hGrp2⟩
  obtain ⟨_, hSGR⟩ := require_ok_elim hGR
  cases hSGR
  rcases (bind_ok_iff ..).mp hGrp2 with ⟨_, sG0, hG0, hG1⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM, hM, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI, hI, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, sPost, hSys, hReq⟩
  have hReqP := require_ok_elim hReq
  obtain ⟨hRc0, rfl⟩ := hReqP
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  have hsG0 := storeU64_ok_elim hG0
  have hsG1 := storeU64_ok_elim hG1
  have hsD0 := storeU32_ok_elim hD0
  have hsD1 := storeU64_ok_elim hD1
  have h40 : (b + 40).toNat = b.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have h56 : (b + 56).toNat = b.toNat + 56 := u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
  have h112 : (b + 112).toNat = b.toNat + 112 := u64_add_ofNat_toNat_noWrap (k := 112) (by omega)
  have h128 : (b + 128).toNat = b.toNat + 128 := u64_add_ofNat_toNat_noWrap (k := 128) (by omega)
  have hS_M := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM
  have hS_I := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hAbvD1 : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sD1.mem x = s.mem x := by
    intro x hx
    have hxLt := x.toNat_lt
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h112_4 : (b + 112 + 4).toNat = b.toNat + 116 := by
      rw [UInt64.toNat_add, h112, h4, Nat.mod_eq_of_lt (by omega)]
    have h128_8 : (b + 128 + 8).toNat = b.toNat + 136 := by
      rw [UInt64.toNat_add, h128, h8, Nat.mod_eq_of_lt (by omega)]
    rw [hsD1, mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
        unfold inSpan at h
        omega),
      hsD0, UInt64.add_zero, mem_writeU32_outside _ _ x _ (by omega) (fun h => by
        unfold inSpan at h
        omega),
      hsG1, mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
        unfold inSpan at h
        omega),
      hsG0, UInt64.add_zero, mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
        unfold inSpan at h
        omega), hsA]
  have hAbvM : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = s.mem x := fun x hx => by
    rw [hS_M.2.2.2.2.2.2.2 x (fun hin => by
      unfold inSpanNat at hin
      omega)]
    exact hAbvD1 x hx
  have hAbv : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpanNat at hin
        omega),
      hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpanNat at hin
        omega)]
    exact hAbvM x hx
  have hRS := accHeader_eq_of_above hAccLo (by omega) hAbvM
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI) (s0 := s) (ptr := b + 56) (acc := pdaAcc)
    (by omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
      unfold inSpanNat at hx hin
      omega))
    hS_I.2.2.2.2.1 hS_I.2.2.2.2.2.1 (hS_I.2.2.2.2.2.2.1.trans hRS.1)
    hS_I.2.2.2.2.2.2.2.1 hS_I.2.2.2.2.2.2.2.2.1
    (hS_I.2.2.2.2.2.2.2.2.2.1.trans hRS.2.1) (hS_I.2.2.2.2.2.2.2.2.2.2.1.trans hRS.2.2)
  have hDataEq : ∀ x : Ptr, inSpanNat (b + 112) 12 x → sPrep.mem x = sD1.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpanNat at hx hin
        omega),
      hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpanNat at hx hin
        omega),
      hS_M.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpanNat at hx hin
        omega)]
  obtain ⟨_, _, _, proposedMem, hHandCall, hSp1, hHand1, _, _, hMem1, _, _⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 56) 1 (b + 128) 1 sPrep s' hSys
  have hPrepSp : sPrep.stackSp = b := by
    rw [hS_Ix.1, hS_I.1, hS_M.1, hsD1, hsD0, hsG1, hsG0, hsA]
    rfl
  have hPrepHand : sPrep.cpiHandler = defaultCpiHandler := by
    rw [hS_Ix.2.1, hS_I.2.1, hS_M.2.1, hsD1, hsD0, hsG1, hsG0, hsA]
    exact hHand
  rw [hPrepHand] at hHandCall
  let inv := decodeCpiInvocation sPrep.mem b (b + 56) 1 (b + 128) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    show memReadU64 sPrep.mem b = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.1
  have hInvMPtr : inv.metasPtr = b + 40 := by
    show memReadU64 sPrep.mem (b + 8) = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.1
  have hInvMLen : inv.metasLen = 1 := by
    show memReadU64 sPrep.mem (b + 16) = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 112 := by
    show memReadU64 sPrep.mem (b + 24) = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 12 := by
    show memReadU64 sPrep.mem (b + 32) = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.2.2.2.1
  have hProgSys : isSystemProgInv sPrep.mem inv := by
    unfold isSystemProgInv
    rw [hInvProg]
    have hK : accKey sPrep sysProg = systemProgId := by
      have hKeyPtr : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 := by
        unfold AccountView.keyPtr
        have h8 : ABI.accKeyOffset.toNat = 8 := rfl
        rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
      exact (mem_eq_pubkey_span (by omega) (fun x hx => by
        unfold inSpan at hx
        exact hAbv x (by omega))).trans hSysId
    exact (memIsZero32_iff_readPubkey sPrep (AccountView.keyPtr sysProg)).mpr hK
  have hOp8 : memReadU32 sPrep.mem (b + 112) = 8 := by
    show sPrep.readU32 (b + 112) = 8
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h112_4 : (b + 112 + 4).toNat = b.toNat + 116 := by
      rw [UInt64.toNat_add, h112, h4, Nat.mod_eq_of_lt (by omega)]
    rw [readU32_eq_of_memEqRange (s1 := sPrep) (s2 := sD0) (by omega) (fun x hx => by
      unfold inSpan at hx
      rw [hDataEq x ⟨by omega, by omega⟩, hsD1, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by
        unfold inSpan at hin
        have : (8 : UInt64).toNat = 8 := rfl
        omega)]),
      hsD0, UInt64.add_zero, readU32_writeU32_same]
  have hSpace : memReadU64 sPrep.mem (b + 112 + 4) = space := by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h112_4 : (b + 112 + 4).toNat = b.toNat + 116 := by
      rw [UInt64.toNat_add, h112, h4, Nat.mod_eq_of_lt (by omega)]
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx => by
      unfold inSpan at hx
      exact hDataEq x ⟨by omega, by omega⟩), hsD1, SvmState.readU64_writeU64_same]
  let info0 := SplTokenSpecs.tcInfo s (b + 56) pdaAcc
  have hInvInfos : inv.infos = [info0] := congrArg (fun x => [x]) hInfo0
  have hMeta0Key : memReadU64 sPrep.mem (b + 40) = AccountView.keyPtr pdaAcc := by
    rw [memReadU64_eq_readU64]
    have hEq : sPrep.readU64 (b + 40) = sM.readU64 (b + 40) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hin
            omega),
          hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hin
            omega)])
    exact hEq.trans hS_M.2.2.2.2.1
  have hMPtrNe0 : b + 40 ≠ 0 := by
    intro hZ
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have := congrArg UInt64.toNat hZ
    omega
  have hInvRes : resolveDefaultCpiInfos sPrep.mem inv = some [info0] :=
    resolveDefaultCpiInfos_metas1 sPrep.mem inv info0 [] hInvInfos hInvMLen (hInvMPtr ▸ hMPtrNe0)
      (by
        rw [hInvMPtr, hMeta0Key]
        exact memEq32_self sPrep.mem (AccountView.keyPtr pdaAcc))
  have hLam8 : pdaAcc + ABI.accLamportsOffset + 8 = pdaAcc + ABI.accDataLenOffset := by
    rw [UInt64.add_assoc]
    rfl
  have hAccD : (AccountView.dataPtr pdaAcc).toNat = pdaAcc.toNat + 88 := by
    unfold AccountView.dataPtr
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by omega)]
  have h80 : (pdaAcc + ABI.accDataLenOffset).toNat = pdaAcc.toNat + 80 := by
    have hO : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [UInt64.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
  rcases defaultCpiHandler_systemAllocate_frame_ok sPrep.mem proposedMem inv info0 []
      hProgSys (hInvDL ▸ Nat.le_refl _) (hInvDP ▸ hOp8) hInvRes
      (by
        change (b + 56 + 16).toNat + 8 ≤ 2 ^ 64
        have h16 : (16 : UInt64).toNat = 16 := rfl
        rw [UInt64.toNat_add, h56, h16, Nat.mod_eq_of_lt (by omega)]
        omega)
      (by
        change (pdaAcc + ABI.accLamportsOffset + 8).toNat + 8 ≤ 2 ^ 64
        rw [hLam8, h80]
        omega)
      (by
        change (AccountView.dataPtr pdaAcc).toNat + (memReadU64 sPrep.mem (inv.dataPtr + 4)).toNat ≤ 2 ^ 64
        rw [hInvDP, hSpace, hAccD]
        omega)
      hHandCall with ⟨_, _, hLen0, _, _, _, _, hFr⟩
  rw [hInvDP, hSpace] at hFr
  have hPropDL : memReadU64 proposedMem (pdaAcc + ABI.accDataLenOffset) = space := by
    have hSysB : ((memReadU64 sPrep.mem inv.progKeyPtr ||| memReadU64 sPrep.mem (inv.progKeyPtr + 8) |||
        memReadU64 sPrep.mem (inv.progKeyPtr + 16) |||
        memReadU64 sPrep.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
    have hLen4 : ¬ (inv.dataLen < 4) := hInvDL ▸ (by decide)
    have hLen12 : ¬ (inv.dataLen < 12) := by
      rw [hInvDL]
      decide
    have hOp8' : memReadU32 sPrep.mem inv.dataPtr = 8 := hInvDP ▸ hOp8
    change defaultCpiHandler sPrep.mem inv = (0, proposedMem) at hHandCall
    unfold defaultCpiHandler at hHandCall
    simp only [hSysB, hLen4, hLen12, hOp8', hInvRes, Bool.false_eq_true, ↓reduceIte,
      show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hHandCall
    split at hHandCall
    · cases hHandCall
    · have hPropEqM := (Prod.mk.inj hHandCall).2.symm
      rw [hPropEqM, hInvDP, hSpace]
      change memReadU64 (memZeroBytes (memWriteU64 (memWriteU64 sPrep.mem (b + 56 + 16) space)
        (pdaAcc + ABI.accLamportsOffset + 8) space) (AccountView.dataPtr pdaAcc) space.toNat)
        (pdaAcc + ABI.accDataLenOffset) = space
      rw [hLam8]
      refine (memReadU64_eq_span (by omega) fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        exact memZeroBytes_outside _ _ x _ (by omega) (fun hin => by
          unfold inSpanNat at hin
          omega)).trans (memReadU64_writeU64_same _ (pdaAcc + ABI.accDataLenOffset) space)
  have hPreLen0 : s.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 := hLen0
  have hPrepLen0 : sPrep.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 :=
    (readU64_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx
      exact hAbv x (by omega))).trans hPreLen0
  refine ⟨hSp1.trans (hPrepSp.trans hB), hHand1.trans hPrepHand, hPreLen0, ?_, ?_⟩
  · -- Post dataLen is either 0 (if writeback skipped) or space (if writeback applied)
    have hConst : ∀ (a₁ a₂ : UInt64),
        inSpan (pdaAcc + ABI.accDataLenOffset) 8 a₁ →
        inSpan (pdaAcc + ABI.accDataLenOffset) 8 a₂ →
        cpiAddrWritable sPrep.mem proposedMem inv a₁ (cpiModeOf sPrep inv) =
          cpiAddrWritable sPrep.mem proposedMem inv a₂ (cpiModeOf sPrep inv) := by
      intro a₁ a₂ ha₁ ha₂
      unfold cpiAddrWritable cpiActiveInfos
      rw [hInvInfos]
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil]
      split
      · rfl
      · rename_i bInfo hBInfo
        split at hBInfo
        · cases Option.some.inj hBInfo
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          unfold cpiAccountWritable
          cases hW : cpiWriteWindowOf sPrep.mem proposedMem inv info0 (cpiModeOf sPrep inv) with
          | none => rfl
          | some w =>
            dsimp only
            have hWLP : w.lamportsPtr = info0.lamportsPtr := by
              unfold cpiWriteWindowOf at hW
              split at hW
              · cases hW
              · cases Option.some.inj hW
                rfl
            have hSub : ∀ a, inSpan (pdaAcc + ABI.accDataLenOffset) 8 a →
                decide (a - (info0.lamportsPtr + 8) < 8) = true := fun a ha => by
              unfold inSpan at ha
              have h8 : (8 : UInt64).toNat = 8 := rfl
              rw [show info0.lamportsPtr + 8 = pdaAcc + ABI.accDataLenOffset from hLam8]
              have hDiff := u64_sub_toNat_noWrap ha.1
              exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))
            have hNotLP : ∀ a, inSpan (pdaAcc + ABI.accDataLenOffset) 8 a →
                decide (a - w.lamportsPtr < 8) = false := fun a ha => by
              unfold inSpan at ha
              have h8 : (8 : UInt64).toNat = 8 := rfl
              have h72 : (pdaAcc + ABI.accLamportsOffset).toNat = pdaAcc.toNat + 72 := by
                have hO : ABI.accLamportsOffset.toNat = 72 := rfl
                rw [UInt64.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
              rw [hWLP]
              change decide (a - (pdaAcc + ABI.accLamportsOffset) < 8) = false
              have hDiff := u64_sub_toNat_noWrap (a := a) (b := pdaAcc + ABI.accLamportsOffset) (by omega)
              exact decide_eq_false (fun hLt => by
                have := UInt64.lt_iff_toNat_lt.mp hLt
                omega)
            unfold CpiWriteWindow.contains
            rw [hNotLP a₁ ha₁, hNotLP a₂ ha₂, hWLP, hSub a₁ ha₁, hSub a₂ ha₂]
            simp
        · cases hBInfo
    cases hFlag : cpiAddrWritable sPrep.mem proposedMem inv (pdaAcc + ABI.accDataLenOffset) (cpiModeOf sPrep inv) with
    | false =>
      left
      have hEq : s'.readU64 (pdaAcc + ABI.accDataLenOffset) = sPrep.readU64 (pdaAcc + ABI.accDataLenOffset) := by
        refine mem_eq_u64_span (by omega) (fun x hx => ?_)
        have hF := (hConst x (pdaAcc + ABI.accDataLenOffset) hx (by
          unfold inSpan
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega)).trans hFlag
        rw [hMem1 x, hF]
        rfl
      exact hEq.trans hPrepLen0
    | true =>
      right
      have hEq : s'.readU64 (pdaAcc + ABI.accDataLenOffset) =
          memReadU64 proposedMem (pdaAcc + ABI.accDataLenOffset) := by
        rw [← memReadU64_eq_readU64]
        refine memReadU64_eq_span (by omega) (fun x hx => ?_)
        have hT := (hConst x (pdaAcc + ABI.accDataLenOffset) hx (by
          unfold inSpan
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega)).trans hFlag
        rw [hMem1 x, hT]
        rfl
      exact hEq.trans hPropDL
  · intro x hxLo hNotDL hNotData
    have hPropEq : proposedMem x = sPrep.mem x := by
      refine hFr x ?_
      rintro (hInf | hLam | hDat)
      · unfold inSpan at hInf
        have h16 : (16 : UInt64).toNat = 16 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hP : (info0.infoPtr + 16).toNat = b.toNat + 72 := by
          change (b + 56 + 16).toNat = _
          rw [UInt64.toNat_add, h56, h16, Nat.mod_eq_of_lt (by omega)]
        omega
      · exact hNotDL (by rwa [hLam8] at hLam)
      · exact hNotData hDat
    rw [hMem1 x, hPropEq]
    split
    · exact hAbv x hxLo
    · exact hAbv x hxLo

/-- Exact frame for `Token2022.systemAssignWithSeeds` under `defaultCpiHandler`:
    only `AccountView.ownerPtr pdaAcc` (32 bytes) may change above `ACC_MEM_LO`. -/
private theorem systemAssignWithSeeds_step
    {sysProg pdaAcc : AccountView} {newOwner seeds seedCount : UInt64} {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 168 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 < 2 ^ 64)
    (hAccLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat) (hAccNW : pdaAcc.toNat + 88 < 2 ^ 64)
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwner.toNat) (hNewNW : newOwner.toNat + 32 < 2 ^ 64)
    (hOk : Token2022.systemAssignWithSeeds sysProg pdaAcc newOwner seeds seedCount s = .ok () s') :
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.ownerPtr pdaAcc) 32 x →
      s'.mem x = s.mem x := by
  unfold Token2022.systemAssignWithSeeds at hOk
  obtain ⟨_, s0, hSysChk, hOk1⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨hS0, h0, h8, h16, h24⟩ := CPI.checkSystemProg_sound sysProg s s0 hSysChk
  cases hS0
  have hSysId : accKey s sysProg = systemProgId := by
    unfold accKey readPubkey AccountView.keyPtr systemProgId
    unfold AccountView.keyPtr at h0 h8 h16 h24
    have hP0 : sysProg + ABI.accKeyOffset + 0 = sysProg + ABI.accKeyOffset := by simp
    rw [hP0] at h0
    rw [h0, h8, h16, h24]
    rfl
  rcases (bind_ok_iff ..).mp hOk1 with ⟨b, sA, hAlloc, hOk⟩
  have ⟨hB, hBHi, hsA⟩ := SplTokenSpecs.stackAlloc_ok (n := 168) (by decide) hSpLo hAlloc
  have h168 : (168 : UInt64).toNat = 168 := rfl
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold Token2022.writeSignerGroup at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sG1, hGrp, hOk⟩
  rcases (bind_ok_iff ..).mp hGrp with ⟨_, sGR, hGR, hGrp2⟩
  obtain ⟨_, hSGR⟩ := require_ok_elim hGR
  cases hSGR
  rcases (bind_ok_iff ..).mp hGrp2 with ⟨_, sG0, hG0, hG1⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM, hM, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI, hI, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, sPost, hSys, hReq⟩
  obtain ⟨hRc0, rfl⟩ := require_ok_elim hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  have hsG0 := storeU64_ok_elim hG0
  have hsG1 := storeU64_ok_elim hG1
  have hsD0 := storeU32_ok_elim hD0
  have h40 : (b + 40).toNat = b.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have h56 : (b + 56).toNat = b.toNat + 56 := u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
  have h112 : (b + 112).toNat = b.toNat + 112 := u64_add_ofNat_toNat_noWrap (k := 112) (by omega)
  have h152 : (b + 152).toNat = b.toNat + 152 := u64_add_ofNat_toNat_noWrap (k := 152) (by omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h112_4 : (b + 112 + 4).toNat = b.toNat + 116 := by
    rw [UInt64.toNat_add, h112, h4, Nat.mod_eq_of_lt (by omega)]
  have h152_8 : (b + 152 + 8).toNat = b.toNat + 160 := by
    rw [UInt64.toNat_add, h152, h8, Nat.mod_eq_of_lt (by omega)]
  have hDjNew : spansDisjoint (b + 112 + 4) 32 newOwner 32 := by
    unfold spansDisjoint
    exact .inl (by omega)
  have hsD1 := (pubkeyCopy_ok_iff _ _ _ _ hDjNew (by omega) (by omega)).mp hD1
  have hS_M := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM
  have hS_I := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hD1Out : ∀ x : Ptr, ¬ inSpan (b + 112 + 4) 32 x → sD1.mem x = sD0.mem x := by
    intro x hN
    rw [hsD1]
    exact mem_writePubkey_outside_span _ _ x _ (by omega) hN
  have hAbvD1 : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sD1.mem x = s.mem x := by
    intro x hx
    have hxLt := x.toNat_lt
    rw [hD1Out x (fun h => by
        unfold inSpan at h
        omega),
      hsD0, UInt64.add_zero, mem_writeU32_outside _ _ x _ (by omega) (fun h => by
        unfold inSpan at h
        omega),
      hsG1, mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
        unfold inSpan at h
        omega),
      hsG0, UInt64.add_zero, mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
        unfold inSpan at h
        omega), hsA]
  have hAbvM : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = s.mem x := fun x hx => by
    rw [hS_M.2.2.2.2.2.2.2 x (fun hin => by
      unfold inSpanNat at hin
      omega)]
    exact hAbvD1 x hx
  have hAbv : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpanNat at hin
        omega),
      hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpanNat at hin
        omega)]
    exact hAbvM x hx
  have hRS := accHeader_eq_of_above hAccLo (by omega) hAbvM
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI) (s0 := s) (ptr := b + 56) (acc := pdaAcc)
    (by omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
      unfold inSpanNat at hx hin
      omega))
    hS_I.2.2.2.2.1 hS_I.2.2.2.2.2.1 (hS_I.2.2.2.2.2.2.1.trans hRS.1)
    hS_I.2.2.2.2.2.2.2.1 hS_I.2.2.2.2.2.2.2.2.1
    (hS_I.2.2.2.2.2.2.2.2.2.1.trans hRS.2.1) (hS_I.2.2.2.2.2.2.2.2.2.2.1.trans hRS.2.2)
  obtain ⟨_, _, _, proposedMem, hHandCall, _, _, _, _, hMem1, _, _⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 56) 1 (b + 152) 1 sPrep s' hSys
  have hPrepHand : sPrep.cpiHandler = defaultCpiHandler := by
    rw [hS_Ix.2.1, hS_I.2.1, hS_M.2.1, (pubkeyCopy_preserves_meta hD1).1, hsD0, hsG1, hsG0, hsA]
    exact hHand
  rw [hPrepHand] at hHandCall
  let inv := decodeCpiInvocation sPrep.mem b (b + 56) 1 (b + 152) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    show memReadU64 sPrep.mem b = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.1
  have hInvMPtr : inv.metasPtr = b + 40 := by
    show memReadU64 sPrep.mem (b + 8) = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.1
  have hInvMLen : inv.metasLen = 1 := by
    show memReadU64 sPrep.mem (b + 16) = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 112 := by
    show memReadU64 sPrep.mem (b + 24) = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 36 := by
    show memReadU64 sPrep.mem (b + 32) = _
    rw [memReadU64_eq_readU64]
    exact hS_Ix.2.2.2.2.2.2.2.2.1
  have hProgSys : isSystemProgInv sPrep.mem inv := by
    unfold isSystemProgInv
    rw [hInvProg]
    have hK : accKey sPrep sysProg = systemProgId := by
      have hKeyPtr : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 := by
        unfold AccountView.keyPtr
        have h8' : ABI.accKeyOffset.toNat = 8 := rfl
        rw [UInt64.toNat_add, h8', Nat.mod_eq_of_lt (by omega)]
      exact (mem_eq_pubkey_span (by omega) (fun x hx => by
        unfold inSpan at hx
        exact hAbv x (by omega))).trans hSysId
    exact (memIsZero32_iff_readPubkey sPrep (AccountView.keyPtr sysProg)).mpr hK
  have hOp1 : memReadU32 sPrep.mem (b + 112) = 1 := by
    show sPrep.readU32 (b + 112) = 1
    rw [readU32_eq_of_memEqRange (s1 := sPrep) (s2 := sD0) (by omega) (fun x hx => by
      unfold inSpan at hx
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hin
          omega),
        hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hin
          omega),
        hS_M.2.2.2.2.2.2.2 x (fun hin => by
          unfold inSpanNat at hin
          omega),
        hD1Out x (fun hin => by
          unfold inSpan at hin
          omega)]),
      hsD0, UInt64.add_zero, readU32_writeU32_same]
  let info0 := SplTokenSpecs.tcInfo s (b + 56) pdaAcc
  have hMeta0Key : memReadU64 sPrep.mem (b + 40) = AccountView.keyPtr pdaAcc := by
    rw [memReadU64_eq_readU64]
    have hEq : sPrep.readU64 (b + 40) = sM.readU64 (b + 40) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => by
        unfold inSpan at hx
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hin
            omega),
          hS_I.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hin
            omega)])
    exact hEq.trans hS_M.2.2.2.2.1
  have hMPtrNe0 : b + 40 ≠ 0 := by
    intro hZ
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have := congrArg UInt64.toNat hZ
    omega
  have hInvRes : resolveDefaultCpiInfos sPrep.mem inv = some [info0] :=
    resolveDefaultCpiInfos_metas1 sPrep.mem inv info0 [] (congrArg (fun x => [x]) hInfo0) hInvMLen (hInvMPtr ▸ hMPtrNe0)
      (by
        rw [hInvMPtr, hMeta0Key]
        exact memEq32_self sPrep.mem (AccountView.keyPtr pdaAcc))
  have hOwnNW : (AccountView.ownerPtr pdaAcc).toNat + 32 ≤ 2 ^ 64 := by
    unfold AccountView.ownerPtr
    have h40' : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [UInt64.toNat_add, h40', Nat.mod_eq_of_lt (by omega)]
    omega
  have hAssign := defaultCpiHandler_systemAssign_exact_ok sPrep.mem proposedMem inv info0 []
    hProgSys (hInvDL ▸ Nat.le_refl _) (hInvDP ▸ hOp1) hInvRes hHandCall
  intro x hxLo hNotOwn
  have hPropEq : proposedMem x = sPrep.mem x := by
    rcases hAssign with ⟨_, hEq⟩ | ⟨_, _, _, _, hFr⟩
    · rw [hEq]
    · exact hFr hOwnNW x hNotOwn
  rw [hMem1 x, hPropEq]
  split
  · exact hAbv x hxLo
  · exact hAbv x hxLo

/-! ### 2. Op 6 (`AllocVoteRecord`) Step Facts -/

structure AllocVoteStepFacts (c : Chain) (pid : Pubkey)
    (payer voteRec sysProg : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  preservesNonZeroData : ∀ k a, c.accts k = some a → a.data.size ≠ 0 → a.lamports ≠ 0 →
    (runGov c pid (payer :: voteRec :: sysProg :: rest) sg ix).accts k = some a
  voteRecPostNotEscrow : ∀ v',
    (runGov c pid (payer :: voteRec :: sysProg :: rest) sg ix).accts voteRec.key = some v' →
    v'.data.size ≠ VoteEscrow.size.toNat
  payerPostNotNewEscrow : ∀ p',
    (runGov c pid (payer :: voteRec :: sysProg :: rest) sg ix).accts payer.key = some p' →
    p'.data.size = VoteEscrow.size.toNat →
    c.accts payer.key = some p'
  otherPostNotNewEscrow : ∀ k a', k ≠ payer.key → k ≠ voteRec.key →
    (runGov c pid (payer :: voteRec :: sysProg :: rest) sg ix).accts k = some a' →
    c.accts k = some a'

theorem allocVoteRecord_step_facts {c : Chain} {pid : Pubkey}
    {payer voteRec sysProg : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (payer :: voteRec :: sysProg :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 6)
    (hOk : govOk c pid (payer :: voteRec :: sysProg :: rest) sg ix = true) :
    AllocVoteStepFacts c pid payer voteRec sysProg rest sg ix := by
  let ms := payer :: voteRec :: sysProg :: rest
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
    have hCommit : runGov c pid (payer :: voteRec :: sysProg :: rest) sg ix = commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hRun : handleAllocVoteRecord ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    unfold handleAllocVoteRecord allocVotePrefix allocPrefix at hRun
    obtain ⟨args, mid, hPre, hTail⟩ := (bind_ok_iff ..).mp hRun
    svm_symexec hPre
    obtain ⟨buf, sPda, hPda, hPreTail⟩ := (bind_ok_iff ..).mp hPre
    obtain ⟨hPdaCpi, _, hPdaSpLo, hPdaSpHi, hPdaMem⟩ :=
      derivePda_ok (show STACK_MEM_LO.toNat + 104 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hPda
    svm_symexec hPreTail
    rw [hpost] at hTail
    subst hret
    cases hparse.symm.trans (TxForward.fwd_parseIxOnly b).run
    have hVR1 : voteRec_1 = b.slotPtr 1 :=
      (SvmStep.ok.inj (hcursor.symm.trans (TxForward.fwd_nextCursor b (i := 0) (by simp [ms])).run)).1
    subst hVR1
    have hSys2 : sysProg_1 = b.slotPtr 2 :=
      (SvmStep.ok.inj (hcursor_1.symm.trans (TxForward.fwd_nextCursor b (i := 1) (by simp [ms])).run)).1
    subst hSys2
    dsimp only at hTail
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF0 : SlotFacts b 0 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨0, by simp [ms]⟩)
    have hF1 : SlotFacts b 1 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨1, by simp [ms]⟩)
    have hF2 : SlotFacts b 2 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨2, by simp [ms]⟩)
    have hIsDup : ∀ (j : Nat) (hj : j < ms.length),
        ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false :=
      fun _ hj => slot_isDup_false (pid := pid) hB hj
    have hSlotLo : ∀ (j : Nat) (hj : j < ms.length), ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat :=
      fun j hj => (b.slot_info (hNd ⟨j, hj⟩)).1
    have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
    have hAccOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
    have hAccLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
    have hAccLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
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
    have hPreSp : b.sPre.stackSp = STACK_MEM_HI := rfl
    rw [hPreSp] at hPdaSpLo hPdaSpHi
    have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave pid
    have hMidCpi : sPda.cpiHandler = defaultCpiHandler := hPdaCpi
    have hMidSpLo : 512 ≤ sPda.stackSp.toNat := by
      have : 512 + 104 ≤ STACK_MEM_HI.toNat := by decide
      omega
    have hMidSpHi : sPda.stackSp.toNat ≤ STACK_MEM_HI.toNat := hPdaSpHi
    have hSysIdMid : accKey sPda (b.slotPtr 2) = systemProgId := by
      have hF2F := hF2.fits
      have hK := slot_pubkey_eq (off := ABI.accKeyOffset) (sz := 0) (by omega) (by
        have : ABI.accKeyOffset.toNat = 8 := rfl
        omega) (fun x hx1 _ => hPdaMem x (Nat.le_trans (hSlotLo 2 (by simp [ms])) hx1))
      exact hK.trans hsysProg
    -- Peel allocTail: optional systemTransfer, then systemAllocateWithSeeds, then systemAssignWithSeeds
    unfold allocTail at hTail
    have hStep1 : ∃ s1 : SvmState,
        s1.cpiHandler = defaultCpiHandler ∧
        312 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
          ((c.acctOrEmpty payer.key).data.size = 0 → ¬ inSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x) →
          ¬ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x →
          s1.mem x = b.sPre.mem x) ∧
        (∃ s2 : SvmState,
          Token2022.systemAllocateWithSeeds (b.slotPtr 2) (b.slotPtr 1) VoteRecord.size (buf + 8) 4 s1 = .ok () s2 ∧
          Token2022.systemAssignWithSeeds (b.slotPtr 2) (b.slotPtr 1) b.progIdPtr (buf + 8) 4 s2 = .ok () sPost) := by
      by_cases hRent : b.sPre.readU64 ((TxBuilderAuto.ixSlice b).ptr + 1) > 0
      · simp only [hRent, ↓reduceIte] at hTail
        obtain ⟨_, s1, hIf, hAllocAssign⟩ := (bind_ok_iff ..).mp hTail
        obtain ⟨_, s2, hAlloc, hAssign⟩ := (bind_ok_iff ..).mp hAllocAssign
        have hF0F := hF0.fits
        have hF1F := hF1.fits
        have hF2F := hF2.fits
        have hDisj01 : spansDisjoint
            (b.slotPtr 0 + ABI.accLamportsOffset) 8 (b.slotPtr 1 + ABI.accLamportsOffset) 8 := by
          unfold spansDisjoint
          have hP0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := by
            rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
          have hP1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := by
            rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
          have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1
            (by simp [ms] : 0 < ms.length) (by simp [ms] : 1 < ms.length) (by decide)
            (hIsDup 0 (by simp [ms])) (hIsDup 1 (by simp [ms]))
          change ((b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by simp [ms]⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
              (b.slotPtr 1).toNat ∨
            (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by simp [ms]⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
              (b.slotPtr 0).toNat) at hDj
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rcases hDj with h1 | h2
          · exact .inl (by omega)
          · exact .inr (by omega)
        have hDist01 : accKey sPda (b.slotPtr 0) ≠ accKey sPda (b.slotPtr 1) := by
          have hK0 : accKey sPda (b.slotPtr 0) = payer.key :=
            (slot_pubkey_eq (off := ABI.accKeyOffset) (sz := 0) (by omega) (by
              have : ABI.accKeyOffset.toNat = 8 := rfl
              omega) (fun x hx1 _ => hPdaMem x (Nat.le_trans (hSlotLo 0 (by simp [ms])) hx1))).trans hF0.key
          have hK1 : accKey sPda (b.slotPtr 1) = voteRec.key :=
            (slot_pubkey_eq (off := ABI.accKeyOffset) (sz := 0) (by omega) (by
              have : ABI.accKeyOffset.toNat = 8 := rfl
              omega) (fun x hx1 _ => hPdaMem x (Nat.le_trans (hSlotLo 1 (by simp [ms])) hx1))).trans hF1.key
          rw [hK0, hK1]
          have hNdMs := hB.2
          simp only [ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNdMs
          exact hNdMs.1.1
        obtain ⟨hSp1, hCpi1, _, _, _, _, _, _, _, _, _, hTrMem, hPayerLen0⟩ :=
          systemTransfer_ok hPol hMidCpi (by omega) hMidSpHi
            (hSlotLo 2 (by simp [ms])) (by omega) hSysIdMid
            (hSlotLo 0 (by simp [ms])) (by omega)
            (hSlotLo 1 (by simp [ms])) (by omega)
            hDisj01 hDist01 hIf
        have hPayerSz0 : (c.acctOrEmpty payer.key).data.size = 0 := by
          have hPre0 : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 0 :=
            (slot_u64_eq (off := ABI.accDataLenOffset) (sz := 0) (by omega) (by omega)
              (fun x hx1 _ => hPdaMem x (Nat.le_trans (hSlotLo 0 (by simp [ms])) hx1))).symm.trans hPayerLen0
          have hU : UInt64.ofNat (c.acctOrEmpty payer.key).data.size = 0 := hF0.dataLen.symm.trans hPre0
          have hLt := acct_size_lt_pow64 hB.1 (m := payer) (by simp [ms])
          simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
        refine ⟨s1, hCpi1.trans hMidCpi, by
          have h200 : (200 : UInt64).toNat = 200 := rfl
          rw [hSp1, u64_sub_toNat_noWrap (by omega), h200]
          omega, by
          have h200 : (200 : UInt64).toNat = 200 := rfl
          rw [hSp1, u64_sub_toNat_noWrap (by omega), h200]
          omega, fun x hxLo hN0 hN1 => ?_, s2, hAlloc, hAssign⟩
        have h1 : s1.mem x = sPda.mem x := hTrMem x (by
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          rintro (hSt | h0 | h1')
          · omega
          · exact hN0 hPayerSz0 h0
          · exact hN1 h1')
        exact h1.trans (hPdaMem x hxLo)
      · simp only [hRent, ↓reduceIte] at hTail
        obtain ⟨_, s2, hAlloc, hAssign⟩ := (bind_ok_iff ..).mp hTail
        exact ⟨sPda, hMidCpi, by omega, hMidSpHi, fun x hxLo _ _ => hPdaMem x hxLo, s2, hAlloc, hAssign⟩
    obtain ⟨s1, hCpi1, hSp1Lo, hSp1Hi, hS1Mem, s2, hAlloc, hAssign⟩ := hStep1
    have hF1F := hF1.fits
    have hF2F := hF2.fits
    have hVR80 : VoteRecord.size.toNat = 80 := rfl
    obtain ⟨hSp2, hCpi2, hVrLen0S1, hVrLenPostS2, hS2Mem⟩ :=
      systemAllocateWithSeeds_step hCpi1 (by omega) hSp1Hi
        (hSlotLo 2 (by simp [ms])) (by omega)
        (hSlotLo 1 (by simp [ms])) (by omega) hAlloc
    have hVrSz0 : (c.acctOrEmpty voteRec.key).data.size = 0 := by
      have hPre0 : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = 0 := by
        have hEq : s1.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
            b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) := by
          have hP80 : (b.slotPtr 1 + ABI.accDataLenOffset).toNat = (b.slotPtr 1).toNat + 80 := by
            rw [UInt64.toNat_add, hAccLenOff, Nat.mod_eq_of_lt (by omega)]
          have hP72 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := by
            rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
          have hF0F := hF0.fits
          have hP072 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := by
            rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
          refine mem_eq_u64_span (by omega) (fun x hx => by
            unfold inSpan at hx
            have h8 : (8 : UInt64).toNat = 8 := rfl
            refine hS1Mem x (Nat.le_trans (hSlotLo 1 (by simp [ms])) (by omega)) (fun _ h0 => ?_) (fun h1 => ?_)
            · unfold inSpan at h0
              exact hSlotDisj 1 0 (by simp [ms]) (by simp [ms]) (by decide) x
                (by omega) (by omega) (by omega) (by omega)
            · unfold inSpan at h1
              omega)
        exact hEq.symm.trans hVrLen0S1
      have hU : UInt64.ofNat (c.acctOrEmpty voteRec.key).data.size = 0 := hF1.dataLen.symm.trans hPre0
      have hLt := acct_size_lt_pow64 hB.1 (m := voteRec) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hDisjProg := serializeTx_nonDup_disj_progId c ms sg ix pid hB.1
      (by simp [ms] : 0 < ms.length) (hIsDup 0 (by simp [ms]))
    have hProgLo : ACC_MEM_LO.toNat ≤ b.progIdPtr.toNat :=
      Nat.le_trans (hSlotLo 0 (by simp [ms])) (by
        have h1 := hDisjProg.1
        change (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by simp [ms]⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ b.progIdPtr.toNat at h1
        omega)
    have hProgNW : b.progIdPtr.toNat + 32 < 2 ^ 64 := hDisjProg.2
    have hS3Mem := systemAssignWithSeeds_step hCpi2 (by
      have h144 : (144 : UInt64).toNat = 144 := rfl
      rw [hSp2, u64_sub_toNat_noWrap (by omega), h144]
      omega) (by
      have h144 : (144 : UInt64).toNat = 144 := rfl
      rw [hSp2, u64_sub_toNat_noWrap (by omega), h144]
      omega) (hSlotLo 2 (by simp [ms])) (by omega) (hSlotLo 1 (by simp [ms])) (by omega)
      hProgLo hProgNW hAssign
    have hPostMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        ((c.acctOrEmpty payer.key).data.size = 0 → ¬ inSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x) →
        ¬ inSpan (b.slotPtr 1 + ABI.accOwnerOffset) 32 x →
        ¬ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (b.slotPtr 1 + ABI.accDataLenOffset) 8 x →
        ¬ inSpanNat (AccountView.dataPtr (b.slotPtr 1)) VoteRecord.size.toNat x →
        sPost.mem x = b.sPre.mem x := by
      intro x hxLo hN0 hNOwn1 hNLam1 hNLen1 hNDat1
      have h1 : sPost.mem x = s2.mem x := hS3Mem x hxLo (by
        intro hIn
        apply hNOwn1
        unfold inSpanNat at hIn
        unfold inSpan
        have : (32 : UInt64).toNat = 32 := rfl
        exact hIn)
      have h2 : s2.mem x = s1.mem x := hS2Mem x hxLo hNLen1 hNDat1
      have h3 : s1.mem x = b.sPre.mem x := hS1Mem x hxLo hN0 hNLam1
      exact h1.trans (h2.trans h3)
    have hP072 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := by
      have := hF0.fits
      rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
    have hP140 : (b.slotPtr 1 + ABI.accOwnerOffset).toNat = (b.slotPtr 1).toNat + 40 := by
      rw [UInt64.toNat_add, hAccOwnOff, Nat.mod_eq_of_lt (by omega)]
    have hP172 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := by
      rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
    have hP180 : (b.slotPtr 1 + ABI.accDataLenOffset).toNat = (b.slotPtr 1).toNat + 80 := by
      rw [UInt64.toNat_add, hAccLenOff, Nat.mod_eq_of_lt (by omega)]
    have hDp1 : (AccountView.dataPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 88 := by
      unfold AccountView.dataPtr
      rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
    have hSlotUnch : ∀ (j : Nat) (hj : j < ms.length), j ≠ 1 →
        (j = 0 → (c.acctOrEmpty payer.key).data.size ≠ 0) →
        ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
          sPost.mem x = b.sPre.mem x := by
      intro j hj hj1 hP0 x hxLo hxHi
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      refine hPostMem x (Nat.le_trans (hSlotLo j hj) hxLo) ?_ ?_ ?_ ?_ ?_
      · intro hSz0 hIn0
        by_cases hj0 : j = 0
        · exact hP0 hj0 hSz0
        · unfold inSpan at hIn0
          exact hSlotDisj j 0 hj (by simp [ms]) hj0 x hxLo (by omega) (by omega) (by omega)
      · intro hIn
        unfold inSpan at hIn
        exact hSlotDisj j 1 hj (by simp [ms]) hj1 x hxLo (by omega) (by omega) (by omega)
      · intro hIn
        unfold inSpan at hIn
        exact hSlotDisj j 1 hj (by simp [ms]) hj1 x hxLo (by omega) (by omega) (by omega)
      · intro hIn
        unfold inSpan at hIn
        exact hSlotDisj j 1 hj (by simp [ms]) hj1 x hxLo (by omega) (by omega) (by omega)
      · intro hIn
        unfold inSpanNat at hIn
        exact hSlotDisj j 1 hj (by simp [ms]) hj1 x hxLo (by omega) (by omega) (by omega)
    have hSlotEq : ∀ (j : Nat) (hj : j < ms.length), j ≠ 1 →
        (j = 0 → (c.acctOrEmpty payer.key).data.size ≠ 0) →
        ∀ a', (commitTx c ms sg sPost).accts (ms[j]'hj).key = some a' →
        c.accts (ms[j]'hj).key = some a' := by
      intro j hj hj1 hP0 a' hAt
      have hOr := commit_slot_kept_or_reaped (pid := pid) (sPost := sPost) (k := (ms[j]'hj).key) hB
        (fun j' hj' hk' y hy1 hy2 => by
          have hEqJ : j' = j := by
            have hPw := List.pairwise_iff_getElem.mp hB.2
            by_cases h1 : j' < j
            · have hNe := hPw j' j (by simpa using hj') (by simpa using hj) h1
              simp only [List.getElem_map] at hNe
              exact absurd hk' hNe
            · by_cases h2 : j < j'
              · have hNe := hPw j j' (by simpa using hj) (by simpa using hj') h2
                simp only [List.getElem_map] at hNe
                exact absurd hk'.symm hNe
              · omega
          cases hEqJ
          change (b.slotPtr j).toNat + 40 ≤ y.toNat at hy1
          change y.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size at hy2
          exact hSlotUnch j hj hj1 hP0 y (by omega) (by omega))
      rcases hOr with hEq | hNone
      · rw [hEq] at hAt
        exact hAt
      · rw [hNone] at hAt
        cases hAt
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- preservesNonZeroData
      intro k a hOld hSz hLam
      rw [hCommit]
      refine (commit_slot_kept (progId := pid) (hCpi := defaultCpiHandler) (linked := [])
        hB.1 hOld (fun _ => hLam) ?_).1
      intro j hj hk _ x y hy
      have hj1 : j ≠ 1 := by
        intro hEq
        subst hEq
        change voteRec.key = k at hk
        have hEqA : a = c.acctOrEmpty voteRec.key := by
          unfold Chain.acctOrEmpty
          rw [hk, hOld]
        exact hSz (hEqA ▸ hVrSz0)
      have hP0 : j = 0 → (c.acctOrEmpty payer.key).data.size ≠ 0 := by
        intro hEq
        subst hEq
        change payer.key = k at hk
        have hEqA : a = c.acctOrEmpty payer.key := by
          unfold Chain.acctOrEmpty
          rw [hk, hOld]
        exact hEqA ▸ hSz
      have hFj := slotFacts b hj (hNd ⟨j, hj⟩)
      have hEqA : (b.acct ⟨j, hj⟩).data.size = a.data.size := by
        change (c.acctOrEmpty (ms[j]'hj).key).data.size = a.data.size
        rw [hk, Chain.acctOrEmpty, hOld]
      have hP : (x + 40).toNat = (b.slotPtr j).toNat + 40 := by
        change (b.slotPtr j + 40).toNat = _
        have := hFj.fits
        have : (40 : UInt64).toNat = 40 := rfl
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
      unfold inSpanNat at hy
      rw [hP] at hy
      exact hSlotUnch j hj hj1 hP0 y (by omega) (by omega)
    · -- voteRecPostNotEscrow
      intro v' hAt
      rw [hCommit] at hAt
      by_cases hWr : metaIsWritable ms voteRec.key = true
      · have hLam1Nz : sPost.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) ≠ 0 := by
          intro hZ
          have hNone := commitTx_slot_reaped c ms sg sPost hWr (by simp [ms] : 1 < ms.length)
            rfl (hIsDup 1 (by simp [ms])) hZ
          rw [hNone] at hAt
          cases hAt
        have hC1 : WritableSlotCommit c ms sg sPost 1 (by simp [ms]) :=
          commit_writable_slot (by simp [ms]) (hIsDup 1 (by simp [ms])) hWr hLam1Nz
        have hLk := hC1.lookup
        change (commitTx c ms sg sPost).accts voteRec.key = _ at hLk
        rw [hLk] at hAt
        cases Option.some.inj hAt
        have hSz := hC1.size
        rw [hC1.acct] at hSz
        have hLenEq : sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
            s2.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) := by
          have hP80 : (b.slotPtr 1 + ABI.accDataLenOffset).toNat = (b.slotPtr 1).toNat + 80 := by
            rw [UInt64.toNat_add, hAccLenOff, Nat.mod_eq_of_lt (by omega)]
          have hP40 : (AccountView.ownerPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 40 := by
            unfold AccountView.ownerPtr
            rw [UInt64.toNat_add, hAccOwnOff, Nat.mod_eq_of_lt (by omega)]
          refine mem_eq_u64_span (by omega) (fun x hx => by
            unfold inSpan at hx
            have h8 : (8 : UInt64).toNat = 8 := rfl
            exact hS3Mem x (Nat.le_trans (hSlotLo 1 (by simp [ms])) (by omega)) (fun hO => by
              unfold inSpanNat at hO
              omega))
        change (readChainAcctFromSlot _ _ _ _).data.size ≠ VoteEscrow.size.toNat
        rw [hSz]
        change (sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)).toNat ≠ VoteEscrow.size.toNat
        rw [hLenEq]
        rcases hVrLenPostS2 with h0 | h80
        · rw [h0]
          decide
        · rw [h80]
          decide
      · have hKeep := commitTx_readOnly_eq c ms sg sPost (Bool.eq_false_iff.mpr hWr)
        rw [hKeep] at hAt
        have hEq : v' = c.acctOrEmpty voteRec.key := by
          unfold Chain.acctOrEmpty
          rw [hAt]
        rw [hEq, hVrSz0]
        decide
    · -- payerPostNotNewEscrow
      intro p' hAt hSzE
      rw [hCommit] at hAt
      by_cases hP0 : (c.acctOrEmpty payer.key).data.size = 0
      · exfalso
        by_cases hWr : metaIsWritable ms payer.key = true
        · have hLam0Nz : sPost.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) ≠ 0 := by
            intro hZ
            have hNone := commitTx_slot_reaped c ms sg sPost hWr (by simp [ms] : 0 < ms.length)
              rfl (hIsDup 0 (by simp [ms])) hZ
            rw [hNone] at hAt
            cases hAt
          have hC0 : WritableSlotCommit c ms sg sPost 0 (by simp [ms]) :=
            commit_writable_slot (by simp [ms]) (hIsDup 0 (by simp [ms])) hWr hLam0Nz
          have hLk := hC0.lookup
          change (commitTx c ms sg sPost).accts payer.key = _ at hLk
          rw [hLk] at hAt
          cases Option.some.inj hAt
          have hSz := hC0.size
          rw [hC0.acct] at hSz
          have hF0F := hF0.fits
          have hLen0 : sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 0 := by
            have hP80 : (b.slotPtr 0 + ABI.accDataLenOffset).toNat = (b.slotPtr 0).toNat + 80 := by
              rw [UInt64.toNat_add, hAccLenOff, Nat.mod_eq_of_lt (by omega)]
            have hEq : sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) =
                b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) :=
              mem_eq_u64_span (by omega) (fun x hx => by
                unfold inSpan at hx
                have h8 : (8 : UInt64).toNat = 8 := rfl
                have h32 : (32 : UInt64).toNat = 32 := rfl
                have hNo1 : ∀ y : Ptr, (b.slotPtr 0).toNat ≤ y.toNat →
                    y.toNat < (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by simp [ms]⟩).data.size + 10240 →
                    (b.slotPtr 1).toNat ≤ y.toNat →
                    y.toNat < (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by simp [ms]⟩).data.size + 10240 → False :=
                  hSlotDisj 0 1 (by simp [ms]) (by simp [ms]) (by decide)
                exact hPostMem x (Nat.le_trans (hSlotLo 0 (by simp [ms])) (by omega))
                  (fun _ h0 => by unfold inSpan at h0
                                  omega)
                  (fun h1 => by unfold inSpan at h1
                                exact hNo1 x (by omega) (by omega) (by omega) (by omega))
                  (fun h1 => by unfold inSpan at h1
                                exact hNo1 x (by omega) (by omega) (by omega) (by omega))
                  (fun h1 => by unfold inSpan at h1
                                exact hNo1 x (by omega) (by omega) (by omega) (by omega))
                  (fun h1 => by unfold inSpanNat at h1
                                exact hNo1 x (by omega) (by omega) (by omega) (by omega)))
            rw [hEq, hF0.dataLen]
            change UInt64.ofNat (c.acctOrEmpty payer.key).data.size = 0
            rw [hP0]
            rfl
          rw [hSz] at hSzE
          change (sPost.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = VoteEscrow.size.toNat at hSzE
          rw [hLen0] at hSzE
          exact absurd hSzE (by decide)
        · have hKeep := commitTx_readOnly_eq c ms sg sPost (Bool.eq_false_iff.mpr hWr)
          rw [hKeep] at hAt
          have hEq : p' = c.acctOrEmpty payer.key := by
            unfold Chain.acctOrEmpty
            rw [hAt]
          rw [hEq, hP0] at hSzE
          exact absurd hSzE (by decide)
      · exact hSlotEq 0 (by simp [ms]) (by decide) (fun _ => hP0) p' hAt
    · -- otherPostNotNewEscrow
      intro k a' hNe0 hNe1 hAt
      rw [hCommit] at hAt
      by_cases hIn : ∃ j : Nat, ∃ hj : j < ms.length, (ms[j]'hj).key = k
      · rcases hIn with ⟨j, hj, hk⟩
        have hj0 : j ≠ 0 := by
          intro hEq
          subst hEq
          exact hNe0 hk.symm
        have hj1 : j ≠ 1 := by
          intro hEq
          subst hEq
          exact hNe1 hk.symm
        subst hk
        exact hSlotEq j hj hj1 (fun h0 => absurd h0 hj0) a' hAt
      · have hNotWr : metaIsWritable ms k = false := by
          cases hW : metaIsWritable ms k with
          | false => rfl
          | true =>
            exfalso
            apply hIn
            unfold metaIsWritable at hW
            rcases List.any_eq_true.mp hW with ⟨m, hm, hCond⟩
            have hK : m.key = k := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hCond).1
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
            exact ⟨j, hj, hK⟩
        have hKeep := commitTx_readOnly_eq c ms sg sPost hNotWr
        rwa [hKeep] at hAt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
