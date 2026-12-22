import Percolator.Incentives.Proofs.IncentivesAdmin
import LeanSVM.Verify.InputCpiSpecs
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.CpiInvokeAuto

/-!
# Percolator.Incentives.Proofs.IncentivesOp5SysCpi

Kernel-pure `defaultCpiHandler` backward specs for `Token2022.systemAllocateWithSeeds`,
`Token2022.systemAssignWithSeeds`, and `CPI.systemTransfer` privilege preservation.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiCommitAuto

/-! ### 1. Small CPI Helpers -/

private theorem cpiMetaAllowsWrite_of_one {mem : Ptr → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} {m : CpiAccountMeta}
    (hWr : cpiCalleeIsWritable mem inv 0 info = true)
    (hList : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m])
    (hKey : memEq32 mem info.keyPtr m.pubkeyPtr = true) :
    cpiMetaAllowsWrite mem inv info = true := by
  unfold cpiCalleeIsWritable at hWr
  rw [hList] at hWr
  unfold cpiMetaAllowsWrite
  rw [hList]
  simp only [List.getElem?_cons_zero, List.any_cons, List.any_nil,
    Bool.or_false, hKey, Bool.and_true, Bool.true_and] at hWr ⊢
  exact hWr

private theorem u64_or_eq_zero_split {a b : UInt64} (h : (a ||| b) = 0) : a = 0 ∧ b = 0 := by
  have hbv : (a.toBitVec ||| b.toBitVec) = 0 := by
    have := congrArg UInt64.toBitVec h
    simpa [UInt64.toBitVec_or] using this
  have h2 := BitVec.or_eq_zero_iff.mp hbv
  exact ⟨UInt64.eq_of_toBitVec_eq h2.1, UInt64.eq_of_toBitVec_eq h2.2⟩

private theorem memEq32_of_both_zero {s : SvmState} {p : Ptr} {inv : CpiInvocation}
    (hp : memIsZero32 s.mem p = true) (hq : isSystemProgInv s.mem inv) :
    memEq32 s.mem p inv.progKeyPtr = true := by
  rw [memEq32_iff_readPubkey s p inv.progKeyPtr]
  have hZ1 : readPubkey s p = Pubkey.zero := by
    unfold memIsZero32 at hp
    simp only [memReadU64_eq_readU64, beq_iff_eq] at hp
    have h4 := u64_or_eq_zero_split hp
    have h3 := u64_or_eq_zero_split h4.1
    have h2 := u64_or_eq_zero_split h3.1
    unfold readPubkey Pubkey.zero
    simp only [h2.1, h2.2, h3.2, h4.2]
  exact hZ1.trans ((isSystemProgInv_iff_readPubkey s inv).mp hq).symm

private theorem readPubkey_memCopyBytes (s : SvmState) (dst src : Ptr)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64) :
    readPubkey { s with mem := memCopyBytes s.mem dst src 32 } dst = readPubkey s src := by
  have hB : ∀ j < 32,
      memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat j) = s.mem (src + UInt64.ofNat j) := by
    intro j hj
    have hAdd : (dst + UInt64.ofNat j).toNat = dst.toNat + j := by
      have hjL : (UInt64.ofNat j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [u64_add_toNat_noWrap (by omega), hjL]
    have hSub : (dst + UInt64.ofNat j - dst).toNat = j := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hAdd]
      omega
    unfold memCopyBytes
    dsimp only
    rw [hSub, ite_eq_left hj]
  have hW : ∀ o : Nat, o + 8 ≤ 32 →
      ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 (dst + UInt64.ofNat o) =
      s.readU64 (src + UInt64.ofNat o) := by
    intro o ho
    have hEq : ∀ k < 8,
        memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + UInt64.ofNat k) =
        s.mem (src + UInt64.ofNat o + UInt64.ofNat k) := by
      intro k hk
      have ha : dst + UInt64.ofNat o + UInt64.ofNat k = dst + UInt64.ofNat (o + k) := by
        apply UInt64.toNat_inj.mp
        have hoN : (UInt64.ofNat o).toNat = o := Nat.mod_eq_of_lt (by omega)
        have hkN : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have hokN : (UInt64.ofNat (o + k)).toNat = o + k := Nat.mod_eq_of_lt (by omega)
        rw [u64_add_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega), hoN, hkN]
          omega), u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), hoN, hkN, hokN]
        omega
      have hb : src + UInt64.ofNat o + UInt64.ofNat k = src + UInt64.ofNat (o + k) := by
        apply UInt64.toNat_inj.mp
        have hoN : (UInt64.ofNat o).toNat = o := Nat.mod_eq_of_lt (by omega)
        have hkN : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have hokN : (UInt64.ofNat (o + k)).toNat = o + k := Nat.mod_eq_of_lt (by omega)
        rw [u64_add_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega), hoN, hkN]
          omega), u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), hoN, hkN, hokN]
        omega
      rw [ha, hb]
      exact hB (o + k) (by omega)
    unfold SvmState.readU64 SvmState.readU32
    have c0 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o) = s.mem (src + UInt64.ofNat o) := by
      simpa [u64_add_0] using hEq 0 (by decide)
    have c1 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 1) =
        s.mem (src + UInt64.ofNat o + 1) := hEq 1 (by decide)
    have c2 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 2) =
        s.mem (src + UInt64.ofNat o + 2) := hEq 2 (by decide)
    have c3 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 3) =
        s.mem (src + UInt64.ofNat o + 3) := hEq 3 (by decide)
    have c4 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 4) =
        s.mem (src + UInt64.ofNat o + 4) := hEq 4 (by decide)
    have c5 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 4 + 1) =
        s.mem (src + UInt64.ofNat o + 4 + 1) := by
      simpa [UInt64.add_assoc] using hEq 5 (by decide)
    have c6 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 4 + 2) =
        s.mem (src + UInt64.ofNat o + 4 + 2) := by
      simpa [UInt64.add_assoc] using hEq 6 (by decide)
    have c7 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 4 + 3) =
        s.mem (src + UInt64.ofNat o + 4 + 3) := by
      simpa [UInt64.add_assoc] using hEq 7 (by decide)
    simp only [c0, c1, c2, c3, c4, c5, c6, c7]
  unfold readPubkey
  have w0 : ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 dst = s.readU64 src := by
    have h := hW 0 (by decide)
    have h0 : UInt64.ofNat 0 = 0 := rfl
    rw [h0, u64_add_0, u64_add_0] at h
    exact h
  have w8 : ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 (dst + 8) =
      s.readU64 (src + 8) := hW 8 (by decide)
  have w16 : ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 (dst + 16) =
      s.readU64 (src + 16) := hW 16 (by decide)
  have w24 : ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 (dst + 24) =
      s.readU64 (src + 24) := hW 24 (by decide)
  rw [w0, w8, w16, w24]

private theorem writeMeta_meta {dst : Ptr} {acc : AccountView} {w sg : UInt8} {s t : SvmState}
    (h : CPI.writeMeta dst acc w sg s = .ok () t) :
    t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp ∧ t.callerProgramId = s.callerProgramId ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem writeAccountInfo_meta {dst : Ptr} {acc : AccountView} {s t : SvmState}
    (h : CPI.writeAccountInfo dst acc s = .ok () t) :
    t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp ∧ t.callerProgramId = s.callerProgramId ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold CPI.writeAccountInfo storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem writeInstruction_meta {dst pk mp mc dp dl : Ptr} {s t : SvmState}
    (h : CPI.writeInstruction dst pk mp mc dp dl s = .ok () t) :
    t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp ∧ t.callerProgramId = s.callerProgramId ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem sysInvokeSignedC_privs_ok {ip ap al sp sl rc : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ip ap al sp sl s = .ok rc s') :
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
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
                exact ⟨rfl, rfl⟩

theorem systemTransfer_privs {sysProg fromAcc toAcc : AccountView} {lamports : UInt64}
    {s s' : SvmState} (h : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold CPI.systemTransfer at h
  obtain ⟨_, sA, hA, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sD0, hD0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sD1, hD1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sM0, hM0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sM1, hM1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sI0, hI0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sI1, hI1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sIx, hIx, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, sPost, hCpi, hReq⟩ := (bind_ok_iff ..).mp h
  have hReqEq : s' = sPost := by
    unfold SolanaM.require at hReq
    split at hReq
    · cases hReq
      rfl
    · cases hReq
  subst hReqEq
  have hP := sysInvokeSignedC_privs_ok hCpi
  have hIxP := writeInstruction_meta hIx
  have hI1P := writeAccountInfo_meta hI1
  have hI0P := writeAccountInfo_meta hI0
  have hM1P := writeMeta_meta hM1
  have hM0P := writeMeta_meta hM0
  have hD1P : sD1.callerSlotPrivileges = sD0.callerSlotPrivileges ∧
      sD1.callerSlotOrigDataLens = sD0.callerSlotOrigDataLens := by
    unfold storeU64 rawStoreU64 at hD1
    cases hD1
    exact ⟨rfl, rfl⟩
  have hD0P : sD0.callerSlotPrivileges = sA.callerSlotPrivileges ∧
      sD0.callerSlotOrigDataLens = sA.callerSlotOrigDataLens := by
    unfold storeU32 rawStoreU32 at hD0
    cases hD0
    exact ⟨rfl, rfl⟩
  have hAP : sA.callerSlotPrivileges = s.callerSlotPrivileges ∧
      sA.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
    obtain ⟨_, hEq⟩ := (stackAlloc_ok_iff ..).mp hA
    rw [hEq]
    exact ⟨rfl, rfl⟩
  exact ⟨hP.1.trans (hIxP.2.2.2.1.trans (hI1P.2.2.2.1.trans (hI0P.2.2.2.1.trans
    (hM1P.2.2.2.1.trans (hM0P.2.2.2.1.trans (hD1P.1.trans (hD0P.1.trans hAP.1))))))),
    hP.2.trans (hIxP.2.2.2.2.trans (hI1P.2.2.2.2.trans (hI0P.2.2.2.2.trans
    (hM1P.2.2.2.2.trans (hM0P.2.2.2.2.trans (hD1P.2.trans (hD0P.2.trans hAP.2)))))))⟩

/-! ### 2. `Token2022.systemAllocateWithSeeds` Under `defaultCpiHandler` -/

theorem sysAllocWithSeeds_default_ok {sysProg rec : AccountView} {space seeds seedCount : UInt64}
    {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 144 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 ≤ 2 ^ 64)
    (hSysId : accKey s sysProg = systemProgId)
    (hRecLo : ACC_MEM_LO.toNat ≤ rec.toNat) (hRecNW : rec.toNat + 88 + space.toNat ≤ 2 ^ 64)
    (hSpaceLe : space.toNat ≤ 160)
    (hRun : Token2022.systemAllocateWithSeeds sysProg rec space seeds seedCount s = .ok () s') :
    s'.stackSp = s.stackSp - 144 ∧
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
    SplTokenSpecs.accCallerWritable s rec = true ∧
    s'.readU64 (rec + ABI.accDataLenOffset) = space ∧
    s.readU64 (rec + ABI.accDataLenOffset) = 0 ∧
    (∀ x, inSpanNat (AccountView.dataPtr rec) space.toNat x → s'.mem x = 0) ∧
    MemStackOr s s' (fun x =>
      inSpan (rec + ABI.accDataLenOffset) 8 x ∨ inSpanNat (AccountView.dataPtr rec) space.toNat x) := by
  unfold Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup at hRun
  obtain ⟨_, hRun⟩ := PeelFrameAuto.bind_checkSystemProg_ok hRun
  svm_peel_cpi hRun
  have hRcZero : cpi_rc = 0 ∧ s' = cpi_post := by
    unfold SolanaM.require at hRun
    split at hRun
    · next hEq =>
      cases hRun
      exact ⟨beq_iff_eq.mp hEq, rfl⟩
    · cases hRun
  obtain ⟨hRc0, hPostEq⟩ := hRcZero
  have hCpiRun : sysInvokeSignedC buf (buf + 56) 1 (buf + 128) 1 s₈ = .ok 0 s' := by
    rw [hPostEq, ← hRc0]
    exact h_cpi.run
  have hBufEq : buf = s.stackSp - 144 := hbuf
  have hBufNat : buf.toNat = s.stackSp.toNat - 144 := by omega
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hIxM := writeInstruction_meta hwriteInstruction
  have hInM := writeAccountInfo_meta hwriteAccountInfo
  have hMtM := writeMeta_meta hwriteMeta
  have hHand8 : s₈.cpiHandler = defaultCpiHandler := by
    have h1 := hIxM.1.trans (hInM.1.trans hMtM.1)
    rw [hs₅, hs₄, hs₃, hs₂, hs₁] at h1
    exact h1.trans hHand
  have hSp8 : s₈.stackSp = s.stackSp - 144 := by
    have h1 := hIxM.2.1.trans (hInM.2.1.trans hMtM.2.1)
    rw [hs₅, hs₄, hs₃, hs₂, hs₁] at h1
    exact h1.trans hbuf
  have hCid8 : s₈.callerProgramId = s.callerProgramId := by
    have h1 := hIxM.2.2.1.trans (hInM.2.2.1.trans hMtM.2.2.1)
    rw [hs₅, hs₄, hs₃, hs₂, hs₁] at h1
    exact h1
  have hPriv8 : s₈.callerSlotPrivileges = s.callerSlotPrivileges := by
    have h1 := hIxM.2.2.2.1.trans (hInM.2.2.2.1.trans hMtM.2.2.2.1)
    rw [hs₅, hs₄, hs₃, hs₂, hs₁] at h1
    exact h1
  have hOrig8 : s₈.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
    have h1 := hIxM.2.2.2.2.trans (hInM.2.2.2.2.trans hMtM.2.2.2.2)
    rw [hs₅, hs₄, hs₃, hs₂, hs₁] at h1
    exact h1
  have hMemPre : MemStackOr s s₈ (fun _ => False) := by
    intro x hx
    have hAbove : SymExec.MemBelowSpOr s s₈ (fun _ => False) := by svm_frame_close
    exact hAbove x (fun h => h.elim
      (Nat.not_lt_of_le (Nat.le_trans hSpHi (Nat.not_lt.mp (fun hlt => hx (Or.inl hlt))))) id)
  obtain ⟨-, -, hPrivValid, propMem, hDef, hSpOut, hHandOut, hCidOut, -, hMemOut, -, -⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ s₈ s' hCpiRun
  have hCpiPriv := sysInvokeSignedC_privs_ok hCpiRun
  let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + 128) 1
    s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
    s₈.slot s₈.epochStartTimestamp s₈.epoch s₈.leaderScheduleEpoch s₈.unixTimestamp s₈.rent
    s₈.callerSlotOrigDataLens
  change s₈.cpiHandler s₈.mem inv = (0, propMem) at hDef
  change ∀ a : UInt64, s'.mem a =
    if cpiAddrWritable s₈.mem propMem inv a (cpiModeOf s₈ inv) then propMem a else s₈.mem a at hMemOut
  rw [hHand8] at hDef
  have hInstr := hwriteInstruction_1
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    show memReadU64 s₈.mem buf = _
    rw [memReadU64_eq_readU64]
    exact hInstr.program
  have hInvMPtr : inv.metasPtr = buf + 40 := by
    show memReadU64 s₈.mem (buf + 8) = _
    rw [memReadU64_eq_readU64]
    exact hInstr.metas
  have hInvMLen : inv.metasLen = 1 := by
    show memReadU64 s₈.mem (buf + 16) = _
    rw [memReadU64_eq_readU64]
    exact hInstr.count
  have hInvDP : inv.dataPtr = buf + 112 := by
    show memReadU64 s₈.mem (buf + 24) = _
    rw [memReadU64_eq_readU64]
    exact hInstr.data
  have hInvDL : inv.dataLen = 12 := by
    show memReadU64 s₈.mem (buf + 32) = _
    rw [memReadU64_eq_readU64]
    exact hInstr.length
  rw [UInt64.add_zero] at hs₄
  have hOp8 : memReadU32 s₈.mem (buf + 112) = 8 := by
    rw [memReadU32_eq_readU32]
    svm_frame_close
  have hSpace : memReadU64 s₈.mem (buf + 112 + 4) = space := by
    rw [memReadU64_eq_readU64]
    svm_frame_close
  have hOrig : expectedCpiInfo s₆ (buf + 56) rec = expectedCpiInfo s (buf + 56) rec :=
    CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56) (a := rec) ⟨by omega, by omega⟩
      fun x hx => (by svm_frame_close : SymExec.MemBelowSpOr s s₆ (fun _ => False)) x
        (fun h => h.elim (Nat.not_lt_of_le (Nat.le_trans hSpHi hx)) id)
  have hInf := CpiInvokeAuto.infoCons (u := s₈) hwriteAccountInfo (by svm_frame_arith) (by svm_frame_close)
    hOrig (n := 0) rfl
  have hInvInfos : inv.infos = [expectedCpiInfo s (buf + 56) rec] := by
    show decodeCpiInfos s₈.mem (buf + 56) 1 = [expectedCpiInfo s (buf + 56) rec]
    exact hInf
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    rw [hInvMPtr]
    intro h0
    have := congrArg UInt64.toNat h0
    svm_frame_arith
  have hMetaList : decodeCpiMetas s₈.mem inv.metasPtr inv.metasLen.toNat = [expectedCpiMeta rec 1 1] := by
    rw [hInvMPtr, hInvMLen, show (1 : UInt64).toNat = 1 from rfl]
    exact CpiInvokeAuto.metaCons (u := s₈) hwriteMeta (by svm_frame_arith) (by svm_frame_close) (n := 0) rfl
  have hMeta0 : memReadU64 s₈.mem inv.metasPtr = AccountView.keyPtr rec := by
    have h0 := congrArg (fun l => match l with | m :: _ => m.pubkeyPtr | [] => 0) hMetaList
    rw [hInvMLen] at h0
    simpa [decodeCpiMetas, expectedCpiMeta] using h0
  have hInvRes : resolveDefaultCpiInfos s₈.mem inv = some [expectedCpiInfo s (buf + 56) rec] :=
    resolveDefaultCpiInfos_metas1 s₈.mem inv _ [] hInvInfos hInvMLen hMPtrNe0
      (by
        rw [hMeta0]
        exact memEq32_self s₈.mem (AccountView.keyPtr rec))
  have hProgSys : isSystemProgInv s₈.mem inv := by
    rw [isSystemProgInv_iff_readPubkey s₈ inv, hInvProg]
    have hKP : readPubkey s₈ (AccountView.keyPtr sysProg) = readPubkey s (AccountView.keyPtr sysProg) := by
      svm_frame_close
    exact hKP.trans hSysId
  have hLam8 : rec + ABI.accLamportsOffset + 8 = rec + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  obtain ⟨_, hCalleeWr, hPreLen0, hOwnZero, _, _, hZeroData, hFr⟩ :=
    defaultCpiHandler_systemAllocate_frame_ok s₈.mem propMem inv _ [] hProgSys
      (by
        rw [hInvDL]
        decide) (by
          rw [hInvDP]
          exact hOp8) hInvRes
      (by
        dsimp only [expectedCpiInfo]
        svm_frame_arith)
      (by
        dsimp only [expectedCpiInfo]
        rw [hLam8]
        svm_frame_arith)
      (by
        dsimp only [expectedCpiInfo]
        rw [hInvDP, hSpace]
        svm_frame_arith) hDef
  rw [hInvDP, hSpace] at hFr
  have hMem : MemStackOr s s' (fun x =>
      inSpan (rec + ABI.accDataLenOffset) 8 x ∨ inSpanNat (AccountView.dataPtr rec) space.toNat x) := by
    intro x hx
    have hPreX : s₈.mem x = s.mem x := hMemPre x (fun h => hx (Or.imp_right False.elim h))
    rw [hMemOut x]
    split
    · refine (hFr x ?_).trans hPreX
      rintro (h1 | h2 | h3)
      · unfold inSpan at h1
        dsimp only [expectedCpiInfo] at h1
        have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.not_lt.mp (fun hlt => hx (Or.inl hlt))
        svm_frame_arith
      · dsimp only [expectedCpiInfo] at h2
        rw [hLam8] at h2
        exact hx (Or.inr (Or.inl h2))
      · exact hx (Or.inr (Or.inr h3))
    · exact hPreX
  have hLenProp : memReadU64 propMem (rec + ABI.accDataLenOffset) = space := by
    have hSysB : ((memReadU64 s₈.mem inv.progKeyPtr ||| memReadU64 s₈.mem (inv.progKeyPtr + 8) |||
        memReadU64 s₈.mem (inv.progKeyPtr + 16) ||| memReadU64 s₈.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
    unfold defaultCpiHandler at hDef
    simp only [hSysB, hInvDL, hInvDP, hOp8, hInvRes, hSpace, Bool.false_eq_true, ↓reduceIte,
      show ¬ ((12 : UInt64) < 4) by decide, show ¬ ((12 : UInt64) < 12) by decide,
      show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hDef
    split at hDef
    · cases hDef
    · cases hDef
      dsimp only [expectedCpiInfo]
      rw [hLam8]
      have hDisj : ∀ x, inSpan (rec + ABI.accDataLenOffset) 8 x →
          ¬ inSpanNat (AccountView.dataPtr rec) space.toNat x := by
        intro x hx hd
        unfold inSpan at hx
        unfold inSpanNat at hd
        svm_frame_arith
      let m1 := memWriteU64 (memWriteU64 s₈.mem (buf + 56 + 16) space) (rec + ABI.accDataLenOffset) space
      have hEq1 : ({ s₈ with mem := memZeroBytes m1 (AccountView.dataPtr rec) space.toNat }).readU64
          (rec + ABI.accDataLenOffset) = ({ s₈ with mem := m1 }).readU64 (rec + ABI.accDataLenOffset) := by
        apply readU64_eq_of_memEqRange (by svm_frame_arith)
        intro x hx
        exact memZeroBytes_outside m1 (AccountView.dataPtr rec) x space.toNat
          (by svm_frame_arith) (hDisj x hx)
      let sZMem : SvmState := { s₈ with mem := memZeroBytes m1 (AccountView.dataPtr rec) space.toNat }
      rw [memReadU64_eq_readU64 (s := sZMem), hEq1]
      let sTmp := { s₈ with mem := memWriteU64 s₈.mem (buf + 56 + 16) space }
      have hM1 : ({ s₈ with mem := m1 } : SvmState).mem =
          (sTmp.writeU64 (rec + ABI.accDataLenOffset) space).mem :=
        memWriteU64_eq_writeU64_fun sTmp (rec + ABI.accDataLenOffset) space
      have hReadEq : ({ s₈ with mem := m1 } : SvmState).readU64 (rec + ABI.accDataLenOffset) =
          (sTmp.writeU64 (rec + ABI.accDataLenOffset) space).readU64 (rec + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by svm_frame_arith) (fun x _ => congrFun hM1 x)
      rw [hReadEq]
      exact SvmState.readU64_writeU64_same sTmp (rec + ABI.accDataLenOffset) space
  have hWrInfo : cpiMetaAllowsWrite s₈.mem inv (expectedCpiInfo s (buf + 56) rec) = true :=
    cpiMetaAllowsWrite_of_one hCalleeWr hMetaList (memEq32_self _ _)
  have hOwned : memEq32 s₈.mem (expectedCpiInfo s (buf + 56) rec).ownerPtr inv.progKeyPtr = true :=
    memEq32_of_both_zero (s := s₈) hOwnZero hProgSys
  have hDataLenOut : s'.readU64 (rec + ABI.accDataLenOffset) = space := by
    have hInMem : ∀ x, inSpan (rec + ABI.accDataLenOffset) 8 x → s'.mem x = propMem x := by
      intro x hx
      rw [hMemOut x]
      have hSub : x - (rec + ABI.accDataLenOffset) < 8 := by
        unfold inSpan at hx
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hx.1)]
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega
      have hAct : expectedCpiInfo s (buf + 56) rec ∈ cpiActiveInfos s₈.mem inv :=
        mem_cpiActiveInfos_of_writable_head s₈.mem inv _ [] hInvInfos hPrivValid hWrInfo
      have hAny : cpiAddrWritable s₈.mem propMem inv x (cpiModeOf s₈ inv) = true := by
        unfold cpiAddrWritable
        refine List.any_eq_true.mpr ⟨expectedCpiInfo s (buf + 56) rec, hAct, ?_⟩
        unfold cpiAccountWritable cpiWriteWindowOf
        rw [hWrInfo]
        dsimp only [CpiWriteWindow.contains]
        rw [hOwned]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.true_and,
          expectedCpiInfo, hLam8, decide_eq_true hSub, Bool.or_true]
      rw [hAny]
      rfl
    exact (readU64_eq_of_memEqRange (s1 := s') (s2 := { s₈ with mem := propMem })
      (by svm_frame_arith) hInMem).trans
      ((memReadU64_eq_readU64 { s₈ with mem := propMem } (rec + ABI.accDataLenOffset)).symm.trans hLenProp)
  have hInfoLenProp : memReadU64 propMem (buf + 56 + 16) = space := by
    have hSysB : ((memReadU64 s₈.mem inv.progKeyPtr ||| memReadU64 s₈.mem (inv.progKeyPtr + 8) |||
        memReadU64 s₈.mem (inv.progKeyPtr + 16) ||| memReadU64 s₈.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
    unfold defaultCpiHandler at hDef
    simp only [hSysB, hInvDL, hInvDP, hOp8, hInvRes, hSpace, Bool.false_eq_true, ↓reduceIte,
      show ¬ ((12 : UInt64) < 4) by decide, show ¬ ((12 : UInt64) < 12) by decide,
      show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hDef
    split at hDef
    · cases hDef
    · cases hDef
      dsimp only [expectedCpiInfo]
      rw [hLam8]
      have hDisjD : ∀ x, inSpan (buf + 56 + 16) 8 x →
          ¬ inSpanNat (AccountView.dataPtr rec) space.toNat x := by
        intro x hx hd
        unfold inSpan at hx
        unfold inSpanNat at hd
        svm_frame_arith
      have hDisjL : ∀ x, inSpan (buf + 56 + 16) 8 x →
          ¬ inSpan (rec + ABI.accDataLenOffset) 8 x := by
        intro x hx hd
        unfold inSpan at hx hd
        svm_frame_arith
      let m0 := memWriteU64 s₈.mem (buf + 56 + 16) space
      let m1 := memWriteU64 m0 (rec + ABI.accDataLenOffset) space
      let sZMem : SvmState := { s₈ with mem := memZeroBytes m1 (AccountView.dataPtr rec) space.toNat }
      have hEq1 : sZMem.readU64 (buf + 56 + 16) = ({ s₈ with mem := m0 } : SvmState).readU64 (buf + 56 + 16) := by
        apply readU64_eq_of_memEqRange (by svm_frame_arith)
        intro x hx
        exact (memZeroBytes_outside m1 (AccountView.dataPtr rec) x space.toNat
          (by svm_frame_arith) (hDisjD x hx)).trans
          (memWriteU64_outside m0 (rec + ABI.accDataLenOffset) x space
            (by svm_frame_arith) (hDisjL x hx))
      have hM0 : ({ s₈ with mem := m0 } : SvmState).mem = (s₈.writeU64 (buf + 56 + 16) space).mem :=
        memWriteU64_eq_writeU64_fun s₈ (buf + 56 + 16) space
      have hEq2 : ({ s₈ with mem := m0 } : SvmState).readU64 (buf + 56 + 16) =
          (s₈.writeU64 (buf + 56 + 16) space).readU64 (buf + 56 + 16) :=
        readU64_eq_of_memEqRange (by svm_frame_arith) (fun x _ => congrFun hM0 x)
      rw [memReadU64_eq_readU64 (s := sZMem), hEq1, hEq2]
      exact SvmState.readU64_writeU64_same s₈ (buf + 56 + 16) space
  have hDataZeroOut : ∀ x, inSpanNat (AccountView.dataPtr rec) space.toNat x → s'.mem x = 0 := by
    intro x hx
    rw [hMemOut x]
    have hAct : expectedCpiInfo s (buf + 56) rec ∈ cpiActiveInfos s₈.mem inv :=
      mem_cpiActiveInfos_of_writable_head s₈.mem inv _ [] hInvInfos hPrivValid hWrInfo
    have hSub : x - AccountView.dataPtr rec < space := by
      unfold inSpanNat at hx
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hx.1)]
      omega
    have hWbLen : cpiWritebackDataLen (s.readU64 (rec + ABI.accDataLenOffset))
        (memReadU64 propMem (buf + 56 + 16)) = space := by
      have h0 : s.readU64 (rec + ABI.accDataLenOffset) = 0 := hPreLen0
      rw [h0, hInfoLenProp]
      unfold cpiWritebackDataLen cpiCappedDataLen
      have hLe1 : space ≤ MAX_PERMITTED_DATA_INCREASE := UInt64.le_iff_toNat_le.mpr (by
        have hM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
        omega)
      have hLe2 : space ≤ MAX_ACCOUNT_DATA_LEN := UInt64.le_iff_toNat_le.mpr (by
        have hM : MAX_ACCOUNT_DATA_LEN.toNat = 10 * 1024 * 1024 := rfl
        omega)
      have h0Le : (0 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN := by decide
      by_cases hPos : (0 : UInt64) < space
      · simp [hPos, hLe1, hLe2]
      · have hZ : space = 0 := UInt64.toNat_inj.mp (by
          have h := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
          have h0n : (0 : UInt64).toNat = 0 := rfl
          omega)
        simp [h0Le, hZ]
    have hAny : cpiAddrWritable s₈.mem propMem inv x (cpiModeOf s₈ inv) = true := by
      unfold cpiAddrWritable
      refine List.any_eq_true.mpr ⟨expectedCpiInfo s (buf + 56) rec, hAct, ?_⟩
      unfold cpiAccountWritable cpiWriteWindowOf
      rw [hWrInfo]
      dsimp only [CpiWriteWindow.contains]
      rw [hOwned]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.true_and,
        expectedCpiInfo, hWbLen, decide_eq_true hSub, Bool.or_true]
    rw [hAny]
    have hZero' : ∀ y, inSpanNat (AccountView.dataPtr rec) space.toNat y → propMem y = 0 := by
      rw [hInvDP, hSpace] at hZeroData
      exact hZeroData
    exact hZero' x hx
  have hRecWr : SplTokenSpecs.accCallerWritable s rec = true := by
    have hW := SplTokenSpecs.writable_nz_of_cpi hCalleeWr
    change (cpiCallerPrivileges s₈.callerSlotPrivileges s₈.mem (expectedCpiInfo s (buf + 56) rec)).2 = true at hW
    rw [hPriv8] at hW
    exact SplTokenSpecs.accCallerWritable_of_cpi rfl rfl hRecLo (by omega)
      (fun x hx => hMemPre x (fun h => h.elim (by omega) False.elim)) hW
  exact ⟨hSpOut.trans hSp8, hHandOut.trans hHand8, hCidOut.trans hCid8,
    hCpiPriv.1.trans hPriv8, hCpiPriv.2.trans hOrig8, hRecWr, hDataLenOut, hPreLen0,
    hDataZeroOut, hMem⟩

/-! ### 3. `Token2022.systemAssignWithSeeds` Under `defaultCpiHandler` -/

theorem sysAssignWithSeeds_default_ok {sysProg rec : AccountView} {newOwn seeds seedCount : UInt64}
    {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 168 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 ≤ 2 ^ 64)
    (hSysId : accKey s sysProg = systemProgId)
    (hRecLo : ACC_MEM_LO.toNat ≤ rec.toNat) (hRecNW : rec.toNat + 88 ≤ 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ newOwn.toNat) (hOwnNW : newOwn.toNat + 32 ≤ 2 ^ 64)
    (hRun : Token2022.systemAssignWithSeeds sysProg rec newOwn seeds seedCount s = .ok () s') :
    s'.stackSp = s.stackSp - 168 ∧
    readPubkey s' (AccountView.ownerPtr rec) = readPubkey s newOwn ∧
    MemStackOr s s' (fun x => inSpanNat (AccountView.ownerPtr rec) 32 x) := by
  unfold Token2022.systemAssignWithSeeds Token2022.writeSignerGroup at hRun
  obtain ⟨_, hRun⟩ := PeelFrameAuto.bind_checkSystemProg_ok hRun
  svm_peel_cpi hRun
  have hRcZero : cpi_rc = 0 ∧ s' = cpi_post := by
    unfold SolanaM.require at hRun
    split at hRun
    · next hEq =>
      cases hRun
      exact ⟨beq_iff_eq.mp hEq, rfl⟩
    · cases hRun
  obtain ⟨hRc0, hPostEq⟩ := hRcZero
  have hCpiRun : sysInvokeSignedC buf (buf + 56) 1 (buf + 152) 1 s₈ = .ok 0 s' := by
    rw [hPostEq, ← hRc0]
    exact h_cpi.run
  have hBufEq : buf = s.stackSp - 168 := hbuf
  have hBufNat : buf.toNat = s.stackSp.toNat - 168 := by omega
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hIxM := writeInstruction_meta hwriteInstruction
  have hInM := writeAccountInfo_meta hwriteAccountInfo
  have hMtM := writeMeta_meta hwriteMeta
  have hHand8 : s₈.cpiHandler = defaultCpiHandler := by
    have h1 := hIxM.1.trans (hInM.1.trans hMtM.1)
    have hPkH : s₅.cpiHandler = s₄.cpiHandler := by
      unfold pubkeyCopy rawLoadU64 rawStoreU64 at hcopy
      simp only [Bind.bind, SolanaM.bind] at hcopy
      cases hcopy
      rfl
    rw [hPkH, hs₄, hs₃, hs₂, hs₁] at h1
    exact h1.trans hHand
  have hSp8 : s₈.stackSp = s.stackSp - 168 := by
    have h1 := hIxM.2.1.trans (hInM.2.1.trans hMtM.2.1)
    have hPkS : s₅.stackSp = s₄.stackSp := by
      unfold pubkeyCopy rawLoadU64 rawStoreU64 at hcopy
      simp only [Bind.bind, SolanaM.bind] at hcopy
      cases hcopy
      rfl
    rw [hPkS, hs₄, hs₃, hs₂, hs₁] at h1
    exact h1.trans hbuf
  have hMemPre : MemStackOr s s₈ (fun _ => False) := by
    intro x hx
    have hAbove : SymExec.MemBelowSpOr s s₈ (fun _ => False) := by svm_frame_close
    exact hAbove x (fun h => h.elim
      (Nat.not_lt_of_le (Nat.le_trans hSpHi (Nat.not_lt.mp (fun hlt => hx (Or.inl hlt))))) id)
  obtain ⟨-, -, hPrivValid, propMem, hDef, hSpOut, -, -, -, hMemOut, -, -⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ s₈ s' hCpiRun
  let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + 152) 1
    s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
    s₈.slot s₈.epochStartTimestamp s₈.epoch s₈.leaderScheduleEpoch s₈.unixTimestamp s₈.rent
    s₈.callerSlotOrigDataLens
  change s₈.cpiHandler s₈.mem inv = (0, propMem) at hDef
  change ∀ a : UInt64, s'.mem a =
    if cpiAddrWritable s₈.mem propMem inv a (cpiModeOf s₈ inv) then propMem a else s₈.mem a at hMemOut
  rw [hHand8] at hDef
  have hInstr := hwriteInstruction_1
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    show memReadU64 s₈.mem buf = _
    rw [memReadU64_eq_readU64]
    exact hInstr.program
  have hInvMPtr : inv.metasPtr = buf + 40 := by
    show memReadU64 s₈.mem (buf + 8) = _
    rw [memReadU64_eq_readU64]
    exact hInstr.metas
  have hInvMLen : inv.metasLen = 1 := by
    show memReadU64 s₈.mem (buf + 16) = _
    rw [memReadU64_eq_readU64]
    exact hInstr.count
  have hInvDP : inv.dataPtr = buf + 112 := by
    show memReadU64 s₈.mem (buf + 24) = _
    rw [memReadU64_eq_readU64]
    exact hInstr.data
  have hInvDL : inv.dataLen = 36 := by
    show memReadU64 s₈.mem (buf + 32) = _
    rw [memReadU64_eq_readU64]
    exact hInstr.length
  rw [UInt64.add_zero] at hs₄
  have hOp1 : memReadU32 s₈.mem (buf + 112) = 1 := by
    rw [memReadU32_eq_readU32]
    svm_frame_close
  have hOrig : expectedCpiInfo s₆ (buf + 56) rec = expectedCpiInfo s (buf + 56) rec :=
    CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56) (a := rec) ⟨by omega, by omega⟩
      fun x hx => (by svm_frame_close : SymExec.MemBelowSpOr s s₆ (fun _ => False)) x
        (fun h => h.elim (Nat.not_lt_of_le (Nat.le_trans hSpHi hx)) id)
  have hInf := CpiInvokeAuto.infoCons (u := s₈) hwriteAccountInfo (by svm_frame_arith) (by svm_frame_close)
    hOrig (n := 0) rfl
  have hInvInfos : inv.infos = [expectedCpiInfo s (buf + 56) rec] := by
    show decodeCpiInfos s₈.mem (buf + 56) 1 = [expectedCpiInfo s (buf + 56) rec]
    exact hInf
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    rw [hInvMPtr]
    intro h0
    have := congrArg UInt64.toNat h0
    svm_frame_arith
  have hMetaList : decodeCpiMetas s₈.mem inv.metasPtr inv.metasLen.toNat = [expectedCpiMeta rec 1 1] := by
    rw [hInvMPtr, hInvMLen, show (1 : UInt64).toNat = 1 from rfl]
    exact CpiInvokeAuto.metaCons (u := s₈) hwriteMeta (by svm_frame_arith) (by svm_frame_close) (n := 0) rfl
  have hMeta0 : memReadU64 s₈.mem inv.metasPtr = AccountView.keyPtr rec := by
    have h0 := congrArg (fun l => match l with | m :: _ => m.pubkeyPtr | [] => 0) hMetaList
    rw [hInvMLen] at h0
    simpa [decodeCpiMetas, expectedCpiMeta] using h0
  have hInvRes : resolveDefaultCpiInfos s₈.mem inv = some [expectedCpiInfo s (buf + 56) rec] :=
    resolveDefaultCpiInfos_metas1 s₈.mem inv _ [] hInvInfos hInvMLen hMPtrNe0
      (by
        rw [hMeta0]
        exact memEq32_self s₈.mem (AccountView.keyPtr rec))
  have hProgSys : isSystemProgInv s₈.mem inv := by
    rw [isSystemProgInv_iff_readPubkey s₈ inv, hInvProg]
    have hKP : readPubkey s₈ (AccountView.keyPtr sysProg) = readPubkey s (AccountView.keyPtr sysProg) := by
      svm_frame_close
    exact hKP.trans hSysId
  have hDataOwn : readPubkey s₈ (buf + 112 + 4) = readPubkey s newOwn := by
    have hPkEq : readPubkey s₅ (buf + 112 + 4) = readPubkey s₄ newOwn := by
      have hDisj : spansDisjoint (buf + 112 + 4) 32 newOwn 32 := by
        unfold spansDisjoint
        left
        have h32 : (32 : UInt64).toNat = 32 := rfl
        svm_frame_arith
      exact SymExec.readPubkey_of_pubkeyCopy hDisj (by svm_frame_arith) (by omega) hcopy (fun _ _ => rfl)
    have h4s : readPubkey s₄ newOwn = readPubkey s newOwn := by svm_frame_close
    exact ((by svm_frame_close : readPubkey s₈ (buf + 112 + 4) = readPubkey s₅ (buf + 112 + 4)).trans
      hPkEq).trans h4s
  rcases defaultCpiHandler_systemAssign_exact_ok s₈.mem propMem inv _ [] hProgSys
      (by
        rw [hInvDL]
        decide) (by
          rw [hInvDP]
          exact hOp1) hInvRes hDef with
    ⟨hSame, hPropEq⟩ | ⟨_, hCalleeWr, hOwnZero, _, hFrOwn⟩
  · have hMemEq : MemStackOr s s' (fun x => inSpanNat (AccountView.ownerPtr rec) 32 x) := by
      intro x hx
      rw [hMemOut x, hPropEq]
      simp [hMemPre x (fun h => hx (Or.imp_right False.elim h))]
    have hOwnEq : readPubkey s' (AccountView.ownerPtr rec) = readPubkey s newOwn := by
      have hS8Own : readPubkey s₈ (AccountView.ownerPtr rec) = readPubkey s₈ (buf + 112 + 4) := by
        rw [hInvDP] at hSame
        exact (memEq32_iff_readPubkey s₈ (AccountView.ownerPtr rec) (buf + 112 + 4)).mp hSame
      have hOut8 : readPubkey s' (AccountView.ownerPtr rec) = readPubkey s₈ (AccountView.ownerPtr rec) := by
        apply readPubkey_eq_of_memEqRange (by svm_frame_arith)
        intro x _
        rw [hMemOut x, hPropEq]
        simp
      exact (hOut8.trans hS8Own).trans hDataOwn
    exact ⟨hSpOut.trans hSp8, hOwnEq, hMemEq⟩
  · have hFr := hFrOwn (by
      dsimp only [expectedCpiInfo]
      svm_frame_arith)
    have hMem : MemStackOr s s' (fun x => inSpanNat (AccountView.ownerPtr rec) 32 x) := by
      intro x hx
      have hPreX : s₈.mem x = s.mem x := hMemPre x (fun h => hx (Or.imp_right False.elim h))
      rw [hMemOut x]
      split
      · exact (hFr x (fun hp => hx (Or.inr hp))).trans hPreX
      · exact hPreX
    have hPropOwn : readPubkey { s₈ with mem := propMem } (AccountView.ownerPtr rec) = readPubkey s newOwn := by
      have hSysB : ((memReadU64 s₈.mem inv.progKeyPtr ||| memReadU64 s₈.mem (inv.progKeyPtr + 8) |||
          memReadU64 s₈.mem (inv.progKeyPtr + 16) ||| memReadU64 s₈.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
      unfold defaultCpiHandler at hDef
      simp only [hSysB, hInvDL, hInvDP, hOp1, hInvRes, Bool.false_eq_true, ↓reduceIte,
        show ¬ ((36 : UInt64) < 4) by decide, show ¬ ((36 : UInt64) < 36) by decide,
        show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide,
        show ((1 : UInt32) == 1) = true by decide] at hDef
      split at hDef
      · next hEq =>
        cases hDef
        exact ((memEq32_iff_readPubkey s₈ (AccountView.ownerPtr rec) (buf + 112 + 4)).mp hEq).trans hDataOwn
      · split at hDef
        · cases hDef
        · cases hDef
          exact (readPubkey_memCopyBytes s₈ (AccountView.ownerPtr rec) (buf + 112 + 4)
            (by svm_frame_arith) (by svm_frame_arith)).trans hDataOwn
    have hWrInfo : cpiMetaAllowsWrite s₈.mem inv (expectedCpiInfo s (buf + 56) rec) = true :=
      cpiMetaAllowsWrite_of_one hCalleeWr hMetaList (memEq32_self _ _)
    have hOwned : memEq32 s₈.mem (expectedCpiInfo s (buf + 56) rec).ownerPtr inv.progKeyPtr = true :=
      memEq32_of_both_zero (s := s₈) hOwnZero hProgSys
    have hInMem : ∀ x, inSpan (AccountView.ownerPtr rec) 32 x → s'.mem x = propMem x := by
      intro x hx
      rw [hMemOut x]
      have hSub : x - AccountView.ownerPtr rec < 32 := by
        unfold inSpan at hx
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hx.1)]
        have h32 : (32 : UInt64).toNat = 32 := rfl
        omega
      have hAct : expectedCpiInfo s (buf + 56) rec ∈ cpiActiveInfos s₈.mem inv :=
        mem_cpiActiveInfos_of_writable_head s₈.mem inv _ [] hInvInfos hPrivValid hWrInfo
      have hAny : cpiAddrWritable s₈.mem propMem inv x (cpiModeOf s₈ inv) = true := by
        unfold cpiAddrWritable
        refine List.any_eq_true.mpr ⟨expectedCpiInfo s (buf + 56) rec, hAct, ?_⟩
        unfold cpiAccountWritable cpiWriteWindowOf
        rw [hWrInfo]
        dsimp only [CpiWriteWindow.contains]
        rw [hOwned]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.true_and,
          expectedCpiInfo, decide_eq_true hSub, Bool.or_true]
      rw [hAny]
      rfl
    exact ⟨hSpOut.trans hSp8,
      (readPubkey_eq_of_memEqRange (s1 := s') (s2 := { s₈ with mem := propMem })
        (by svm_frame_arith) hInMem).trans hPropOwn, hMem⟩

end Percolator.Incentives.Proofs
