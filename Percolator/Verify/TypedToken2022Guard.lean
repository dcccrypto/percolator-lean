/-
  Percolator.Verify.TypedToken2022Guard
  Canonical Solana runtime isolation guard for Token-2022 (`splToken2022ProgId`).
-/
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.TypedCpiExt

namespace Percolator.Verify.TypedToken2022Guard

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.MathSpecs

/-- The invocation-level frame supplied by the mixed-token policy.
    Its write footprint uses the original data length, with no reallocation allowance. -/
structure Token2022InvocationFrame (mem mem' : UInt64 → UInt8) (inv : CpiInvocation) : Prop where
  metadata : Token2022Cpi.MetadataPreserved mem mem' inv
  dataOnly : ∀ x, (∀ i ∈ inv.infos, cpiMetaAllowsWrite mem inv i = true →
    memEq32 mem i.ownerPtr inv.progKeyPtr = true → ¬ inSpanNat i.dataPtr i.dataLen.toNat x) →
    mem' x = mem x

/-- Successful Token-2022 invocations preserve metadata and write only original account data. -/
def Token2022NoOwnerEscalation (_progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  ∀ mem mem' inv, isToken2022Inv mem inv →
    h mem inv = (0, mem') →
    Token2022InvocationFrame mem mem' inv

theorem defaultCpiHandler_token2022NoOwnerEscalation (progId : Pubkey) :
    Token2022NoOwnerEscalation progId defaultCpiHandler := by
  intro mem mem' inv ⟨h0, h1, h2, h3⟩ hOk
  unfold defaultCpiHandler at hOk
  split at hOk
  · cases hOk
  · simp only [h0, h1, h2, h3] at hOk
    cases hOk

/-- Derive the frame from successful policy-compliant execution, including synthetic aliases.
    Unlike the legacy global guard, this does not assume descriptor length words are consistent. -/
theorem noOwnerEscalation_of_token2022Policy
    {p : Pubkey} {h : VerifyCpiHandler} (hp : CpiPolicyAgaveToken2022 p h)
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) (run : h mem inv = (0, mem')) :
    Token2022InvocationFrame mem mem' inv := by
  have canonical := cpiPolicyAgaveToken2022_agree hp mem mem' inv h22 run
  have hb := (isToken2022InvB_iff mem inv).mpr h22
  simp only [token2022CpiHandler, hb, ↓reduceIte] at canonical
  obtain ⟨ps, finished⟩ := Token2022Cpi.exec_finish canonical
  unfold Token2022Cpi.finish at finished
  split at finished
  next safe =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj finished
    refine ⟨Token2022Cpi.patches_metadata safe, ?_⟩
    intro x outside
    apply Token2022Cpi.applyPatches_frame
    intro patch member inside
    have hs := List.all_eq_true.mp safe patch member
    simp only [Token2022Cpi.safePatch, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hs
    obtain ⟨i, hi, ⟨hw, ho⟩, bounds⟩ := hs.1.2
    apply outside i hi hw ho
    unfold inSpanNat at inside ⊢
    omega
  next => cases finished

/-- Every mixed-token policy supplies the invocation frame. -/
theorem token2022NoOwnerEscalation_of_policy
    {p : Pubkey} {h : VerifyCpiHandler} (hp : CpiPolicyAgaveToken2022 p h) :
    Token2022NoOwnerEscalation p h := by
  intro mem mem' inv h22 run
  exact noOwnerEscalation_of_token2022Policy hp h22 run

/-- Owner preservation becomes non-escalation at any bounded, well-formed account owner slot. -/
theorem Token2022InvocationFrame.owner_ne
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (frame : Token2022InvocationFrame mem mem' inv)
    {i : CpiAccountInfo} (hi : i ∈ inv.infos) (bound : i.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    {p : Pubkey} (old : readPubkey { mem := mem } i.ownerPtr ≠ p) :
    readPubkey { mem := mem' } i.ownerPtr ≠ p := by
  rw [readPubkey_eq_of_memEqRange (s2 := { mem := mem }) bound (frame.metadata i hi).1]
  exact old

/-- Runtime guard facts for a proposed Token-2022 syscall writeback.
    These are checks on inputs and the callee's snapshot, with no execution assumption. -/
structure Token2022SyscallGuards (s : SvmState) (inv : CpiInvocation)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (propMem : UInt64 → UInt8) : Prop where
  ix : ixPtr ≠ 0
  infos : infosLen = 0 ∨ infosPtr ≠ 0
  len : infosLen ≤ 255
  decode : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlotOrigDataLens
  privileges : cpiPrivilegesValid s.mem inv = true
  pinned : cpiAccountInfosValid s.mem inv = true
  baseline : s.cpiBaselineMem.isSome = true →
    cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots = true
  writeback : cpiModeOf s inv = .committed → cpiCommittedWritebackOk s.mem propMem inv = true
  lengths : cpiDataLensValid s.mem propMem inv (cpiActiveInfos s.mem inv) = true
  noWrap : s.txDataAllocated ≤
    s.txDataAllocated + cpiTotalDataIncrease s.mem propMem inv (cpiActiveInfos s.mem inv)
  budget : s.txDataAllocated + cpiTotalDataIncrease s.mem propMem inv (cpiActiveInfos s.mem inv) ≤
    MAX_TX_DATA_ALLOC

/-- Construct the real Agave syscall once the deterministic callee has produced its snapshot. -/
theorem Token2022SyscallGuards.succeeds
    {s : SvmState} {inv : CpiInvocation} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {propMem : UInt64 → UInt8}
    (guards : Token2022SyscallGuards s inv ixPtr infosPtr infosLen seedsPtr seedsLen propMem)
    (call : s.cpiHandler s.mem inv = (0, propMem)) :
    ∃ t, sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t := by
  exact ⟨_, ConstructiveCpiFwd.sysInvokeSignedC_succeeds ixPtr infosPtr infosLen seedsPtr seedsLen
    s inv propMem guards.ix guards.infos guards.len guards.decode guards.privileges guards.pinned
    guards.baseline call guards.writeback guards.lengths guards.noWrap guards.budget⟩

/-- Constructive initialization of the Token-2022 callee followed by actual syscall writeback. -/
theorem initializeAccount3_token2022_syscall_exists
    {s : SvmState} {inv : CpiInvocation} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (handler : s.cpiHandler = token2022CpiHandler) (pre : Init22Pre s.mem inv)
    (runtime : ∀ propMem, Init22Post s.mem inv propMem →
      Token2022SyscallGuards s inv ixPtr infosPtr infosLen seedsPtr seedsLen propMem) :
    ∃ t, sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t := by
  obtain ⟨propMem, call, post⟩ := token2022_initializeAccount3_succeeds pre
  exact (runtime propMem post).succeeds (handler.symm ▸ call)

/-- The same constructive route covers unsigned and PDA-signed transfers through decoded seeds. -/
theorem transferChecked_token2022_syscall_exists
    {s : SvmState} {inv : CpiInvocation} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (handler : s.cpiHandler = token2022CpiHandler) (pre : Transfer22Pre s.mem inv)
    (runtime : ∀ propMem, Transfer22Post s.mem inv propMem →
      Token2022SyscallGuards s inv ixPtr infosPtr infosLen seedsPtr seedsLen propMem) :
    ∃ t, sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t := by
  obtain ⟨propMem, call, post⟩ := token2022_transferChecked_succeeds pre
  exact (runtime propMem post).succeeds (handler.symm ▸ call)

private theorem initAcc3_prep
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState} {hCpi : VerifyCpiHandler}
    (hHand : s0.cpiHandler = hCpi)
    (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splToken2022ProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 88 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 ≤ 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    ∃ (b : Ptr) (sPre : SvmState) (pm : Ptr → UInt8) (inv : CpiInvocation),
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s0.mem x) ∧
      inv.metasLen = 2 ∧
      decodeCpiMetas sPre.mem inv.metasPtr 2 = [expectedCpiMeta acc 1 0, expectedCpiMeta mint 0 0] ∧
      inv.infos = [expectedCpiInfo s0 (b + 72) acc, expectedCpiInfo s0 (b + 72 + 56) mint] ∧
      readPubkey sPre inv.progKeyPtr = splToken2022ProgId ∧
      (memReadU64 sPre.mem inv.progKeyPtr = CPI.TOKEN_2022_W0 ∧
       memReadU64 sPre.mem (inv.progKeyPtr + 8) = CPI.TOKEN_2022_W1 ∧
       memReadU64 sPre.mem (inv.progKeyPtr + 16) = CPI.TOKEN_2022_W2 ∧
       memReadU64 sPre.mem (inv.progKeyPtr + 24) = CPI.TOKEN_2022_W3) ∧
      hCpi sPre.mem inv = (0, pm) ∧
      s1.stackSp = s0.stackSp - 224 ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.slot = s0.slot ∧
      (∀ x, s1.mem x = if cpiAddrWritable sPre.mem pm inv x (cpiModeOf sPre inv) then pm x else sPre.mem x) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h1Off : ABI.accIsSignerOffset.toNat = 1 := rfl
  have h2Off : ABI.accIsWritableOffset.toNat = 2 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold CPI.tokenInitializeAccount3 at hOk
  obtain ⟨b, sA, hAlloc, rest⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, sD0, hD0, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, sD1, hD1, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨hSpA, hbHi, hsA⟩ := stackAlloc_ok (n := 224) (by decide) (by omega) hAlloc
  obtain ⟨h40, h72, h184⟩ : _ ∧ _ ∧ _ :=
    ⟨ptr_add (b := b) 40 40 (by omega), ptr_add (b := b) 72 72 (by omega), ptr_add (b := b) 184 184 (by omega)⟩
  have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by rw [ptr_add 1 1 (by omega), h184]
  have hsD0 := storeU8_ok_elim hD0
  rw [u64_add_0] at hsD0
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) _ sD0 sD1 (Or.inl (by omega)) (by omega) (by omega)).mp hD1
  obtain ⟨sPre, pm, -, -, -, -, -, -, preOut, hProg, -, hMetasP, -, -, -, -, hMetasD,
      hInfos, -, hCall, hSpPost, hHandPost, -, hSlotPost, postMem⟩ :=
    cpi_setup_and_invoke2_require_spec b (b + 40) (b + 72) tokProg.keyPtr (b + 184) 33 0 0 acc mint 1
      0 0 0 (fun r => r) sD1 s1 (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) ⟨hAccLo, hAccNW⟩ ⟨hMintLo, hMintNW⟩ (by simpa only [bind_assoc] using rest)
  let inv := decodeCpiInvocation sPre.mem b (b + 72) 2 0 0 sD1.callerProgramId sD1.txDataAllocated
    sD1.callerSlotPrivileges sD1.slot sD1.epochStartTimestamp sD1.epoch sD1.leaderScheduleEpoch
    sD1.unixTimestamp sD1.rent sD1.callerSlotOrigDataLens
  have hsD1Eq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sD1.mem x = s0.mem x := fun x hx => by
    rw [hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) fun hin => by
      unfold inSpan at hin
      omega, hsD0, mem_writeU8_ne _ _ x _ (fun he => absurd (congrArg UInt64.toNat he) (by omega)), hsA]
  have hdrEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s0.mem x := fun x hx => by
    have out (p : UInt64) (n : Nat) (hp : b.toNat ≤ p.toNat ∧ p.toNat + n ≤ b.toNat + 184)
        (h : inSpanNat p n x) : False := by
      unfold inSpanNat at h
      omega
    rw [preOut x (out b 40 ⟨by omega, by omega⟩) (out (b + 40) 32 ⟨by omega, by omega⟩)
      (out (b + 72) 112 ⟨by omega, by omega⟩)]
    exact hsD1Eq x hx
  have hInfoEq (iPtr : Ptr) (a : AccountView) (haL : ACC_MEM_LO.toNat ≤ a.toNat) (haNW : a.toNat + 88 ≤ 2 ^ 64) :
      expectedCpiInfo sD1 iPtr a = expectedCpiInfo s0 iPtr a := by
    have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
    have h1 : (a + ABI.accIsSignerOffset).toNat = a.toNat + 1 := u64_add_toNat_noWrap (by omega)
    have h2 : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 := u64_add_toNat_noWrap (by omega)
    have hDL : sD1.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hsD1Eq x (by
        unfold inSpan at hx
        omega)
    simp only [expectedCpiInfo, hDL,
      hsD1Eq (a + ABI.accIsSignerOffset) (by omega),
      hsD1Eq (a + ABI.accIsWritableOffset) (by omega)]
  rw [hInfoEq (b + 72) acc hAccLo hAccNW, hInfoEq (b + 72 + 56) mint hMintLo hMintNW] at hInfos
  have hTokKeyPre : readPubkey sPre inv.progKeyPtr = splToken2022ProgId := by
    rw [hProg]
    have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hdrEq x (by
        unfold inSpan at hx
        omega)).trans hTokId
  have hW4 : memReadU64 sPre.mem inv.progKeyPtr = CPI.TOKEN_2022_W0 ∧
      memReadU64 sPre.mem (inv.progKeyPtr + 8) = CPI.TOKEN_2022_W1 ∧
      memReadU64 sPre.mem (inv.progKeyPtr + 16) = CPI.TOKEN_2022_W2 ∧
      memReadU64 sPre.mem (inv.progKeyPtr + 24) = CPI.TOKEN_2022_W3 := by
    have hk := hTokKeyPre
    unfold readPubkey splToken2022ProgId at hk
    exact (Pubkey.mk.injEq ..).mp hk
  have hsD1H : sD1.cpiHandler = hCpi := by
    rw [hsD1, hsD0, hsA]
    exact hHand
  have hsD1Sp : sD1.stackSp = s0.stackSp - 224 := by
    rw [hsD1, hsD0, hsA]
    exact hSpA
  have hsD1Sl : sD1.slot = s0.slot := by
    rw [hsD1, hsD0, hsA]
    rfl
  exact ⟨b, sPre, pm, inv, hdrEq, hMetasP, hMetasD, hInfos, hTokKeyPre, hW4, hsD1H ▸ hCall,
    hSpPost.trans hsD1Sp, hHandPost.trans (hsD1H.trans hHand.symm), hSlotPost.trans hsD1Sl, postMem⟩

/-- `getClockSlot` only moves the stack pointer and writes scratch memory: the CPI handler, the caller privilege and
    original-data-length tables and the CPI trace are the fields of the entry state. -/
theorem getClockSlot_plain {s s' : SvmState} {r : UInt64} (h : LeanSVM.getClockSlot s = .ok r s') :
    ∃ mem sp, s' = { s with mem := mem, stackSp := sp } := by
  unfold LeanSVM.getClockSlot at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff] at h
  rcases h with ⟨_, s1, ⟨-, rfl⟩, rc, s2, hclk, _, s3, ⟨-, rfl⟩, -, rfl⟩
  unfold getClock sysGetClock at hclk
  split at hclk
  all_goals try split at hclk
  all_goals cases hclk
  all_goals exact ⟨_, _, rfl⟩

/-- Token-2022 `InitializeAccount3` CPI frame: under `Token2022NoOwnerEscalation`,
    `dataLen` never grows past 165 and all non-stack writes stay within `ownerPtr .. ownerPtr + 213`. -/
theorem tokenInitializeAccount3_tok22_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (h22 : Token2022NoOwnerEscalation progId hCpi)
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat)
    (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splToken2022ProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hAccLen : s0.readU64 (acc + ABI.accDataLenOffset) = 165)
    (_hAccOwn : accOwner s0 acc = splToken2022ProgId)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hAccNeMint : accKey s0 acc ≠ accKey s0 mint)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    s1.readU64 (acc + ABI.accDataLenOffset) ≤ 165 ∧
      MemStackOr s0 s1 (fun x => inSpan (AccountView.ownerPtr acc) 213 x) ∧
      s1.stackSp = s0.stackSp - 224 ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.slot = s0.slot := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h213 : (213 : UInt64).toNat = 213 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  obtain ⟨b, sPre, pm, inv, hdrEq, hMetasP, hMetasD, hInfos, _, hW4, hHandCall,
    hSpPost, hHandPost, hSlotPost, postMem⟩ :=
    initAcc3_prep hHand hSpLo hSpHi hTokLo hTokNW hTokId hAccLo (by omega) hMintLo (by omega) hOwnLo hOwnNW hOk
  let info0 := expectedCpiInfo s0 (b + 72) acc
  let info1 := expectedCpiInfo s0 (b + 72 + 56) mint
  have frame := h22 sPre.mem pm inv hW4 hHandCall
  have hMeta := (frame.metadata info0 (hInfos ▸ List.mem_cons_self ..)).2.2
  have hInfo0Lam : info0.lamportsPtr + 8 = acc + ABI.accDataLenOffset := by
    change acc + ABI.accLamportsOffset + 8 = acc + ABI.accDataLenOffset
    rw [u64_add_assoc]
    rfl
  have hMintNotWrt : cpiMetaAllowsWrite sPre.mem inv info1 = false := by
    have hKNe : memEq32 sPre.mem info1.keyPtr (AccountView.keyPtr acc) = false := by
      cases hq : memEq32 sPre.mem info1.keyPtr (AccountView.keyPtr acc)
      · rfl
      · exfalso
        have hEq := (memEq32_iff_readPubkey sPre _ _).mp hq
        have hKA := keyPtr_toNat_of_lt (a := acc) (by omega)
        have hKM := keyPtr_toNat_of_lt (a := mint) (by omega)
        have r1 : readPubkey sPre (AccountView.keyPtr acc) = accKey s0 acc :=
          readPubkey_eq_of_memEqRange (by omega) fun x hx => hdrEq x (by
            unfold inSpan at hx
            omega)
        have r2 : readPubkey sPre (AccountView.keyPtr mint) = accKey s0 mint :=
          readPubkey_eq_of_memEqRange (by omega) fun x hx => hdrEq x (by
            unfold inSpan at hx
            omega)
        exact hAccNeMint (r1.symm.trans (hEq.symm.trans r2))
    have hKSame : memEq32 sPre.mem info1.keyPtr (AccountView.keyPtr mint) = true :=
      (memEq32_iff_readPubkey sPre _ _).mpr rfl
    unfold cpiMetaAllowsWrite
    rw [show inv.metasLen.toNat = 2 from congrArg UInt64.toNat hMetasP, hMetasD]
    simp only [List.any_cons, List.any_nil, hKNe, hKSame, expectedCpiMeta]
    split
    · rfl
    · rfl
  have h165N : (165 : UInt64).toNat = 165 := rfl
  have hDP := dataPtr_toNat_of_lt (a := acc) (by omega)
  have hOP := ownerPtr_toNat_of_lt (a := acc) (by omega)
  have hDL : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hMem : MemStackOr s0 s1 (fun x => inSpan (AccountView.ownerPtr acc) 213 x) := fun x hNot => by
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hNot (Or.inl hLt)
    rw [postMem x]
    split
    · refine Eq.trans ?_ (hdrEq x hxLo)
      apply frame.dataOnly x
      intro w hw hW _ hin
      rw [hInfos] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · apply fun hs => hNot (Or.inr hs)
        change inSpanNat (AccountView.dataPtr acc) (s0.readU64 (acc + ABI.accDataLenOffset)).toNat x at hin
        rw [hAccLen, h165N] at hin
        unfold inSpanNat at hin
        unfold inSpan
        omega
      · rw [hMintNotWrt] at hW
        cases hW
    · exact hdrEq x hxLo
  have hLenPost : s1.readU64 (acc + ABI.accDataLenOffset) ≤ 165 := by
    have hSame : s1.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by
        unfold inSpan at hx
        omega
      rw [postMem x]
      split
      · exact (hMeta x (hInfo0Lam.symm ▸ hx)).trans (hdrEq x hxLo)
      · exact hdrEq x hxLo
    rw [hSame, hAccLen]
    exact Nat.le_refl _
  exact ⟨hLenPost, hMem, hSpPost, hHandPost, hSlotPost⟩

/-- `defaultCpiHandler` only accepts `splTokenProgId` or `systemProgId`, so `InitializeAccount3` under
    `defaultCpiHandler` cannot succeed when `tokProg = splToken2022ProgId`. -/
theorem defaultCpiHandler_tokenInitializeAccount3_not_2022
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler)
    (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 88 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 ≤ 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    accKey s0 tokProg ≠ splToken2022ProgId := by
  intro hTokId
  obtain ⟨_, _, _, _, _, _, _, _, _, hW4, hCall, _⟩ :=
    initAcc3_prep hHand hSpLo hSpHi hTokLo hTokNW hTokId hAccLo hAccNW hMintLo hMintNW hOwnLo hOwnNW hOk
  unfold defaultCpiHandler at hCall
  split at hCall
  · cases hCall
  · simp only [hW4.1, hW4.2.1, hW4.2.2.1, hW4.2.2.2] at hCall
    cases hCall

/-- Under `defaultCpiHandler` on classic SPL Token v1, `CPI.tokenInitializeAccount3` zeroes
    the `close_authority` option tag at `data[129..133)` for both native and non-native mints. -/
theorem tokenInitializeAccount3_closeAuthOpt_zero
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler)
    (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 ≤ 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    s1.readU32 (AccountView.dataPtr acc + 129) = 0 := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h1Off : ABI.accIsSignerOffset.toNat = 1 := rfl
  have h2Off : ABI.accIsWritableOffset.toNat = 2 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold CPI.tokenInitializeAccount3 at hOk
  obtain ⟨b, sA, hAlloc, rest⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, sD0, hD0, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, sD1, hD1, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, hbHi, hsA⟩ := stackAlloc_ok (n := 224) (by decide) (by omega) hAlloc
  obtain ⟨h40, h72, h184⟩ : _ ∧ _ ∧ _ :=
    ⟨ptr_add (b := b) 40 40 (by omega), ptr_add (b := b) 72 72 (by omega), ptr_add (b := b) 184 184 (by omega)⟩
  have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by rw [ptr_add 1 1 (by omega), h184]
  have hsD0 := storeU8_ok_elim hD0
  rw [u64_add_0] at hsD0
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) _ sD0 sD1 (Or.inl (by omega)) (by omega) (by omega)).mp hD1
  obtain ⟨sPre, pm, -, -, -, -, -, -, preOut, hProg, hMetasPtr, hMetasLen, hDataPtr, hDataLen, -, -, hMetasD,
      hInfos, hPriv, hCall, -, -, -, -, postMem⟩ :=
    cpi_setup_and_invoke2_require_spec b (b + 40) (b + 72) tokProg.keyPtr (b + 184) 33 0 0 acc mint 1
      0 0 0 (fun r => r) sD1 s1 (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) ⟨hAccLo, by omega⟩ ⟨hMintLo, hMintNW⟩ (by simpa only [bind_assoc] using rest)
  let inv := decodeCpiInvocation sPre.mem b (b + 72) 2 0 0 sD1.callerProgramId sD1.txDataAllocated
    sD1.callerSlotPrivileges sD1.slot sD1.epochStartTimestamp sD1.epoch sD1.leaderScheduleEpoch
    sD1.unixTimestamp sD1.rent sD1.callerSlotOrigDataLens
  have hsD1Eq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sD1.mem x = s0.mem x := fun x hx => by
    rw [hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) fun hin => by
      unfold inSpan at hin
      omega, hsD0, mem_writeU8_ne _ _ x _ (fun he => absurd (congrArg UInt64.toNat he) (by omega)), hsA]
  have hdrEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s0.mem x := fun x hx => by
    have out (p : UInt64) (n : Nat) (hp : b.toNat ≤ p.toNat ∧ p.toNat + n ≤ b.toNat + 184)
        (h : inSpanNat p n x) : False := by
      unfold inSpanNat at h
      omega
    rw [preOut x (out b 40 ⟨by omega, by omega⟩) (out (b + 40) 32 ⟨by omega, by omega⟩)
      (out (b + 72) 112 ⟨by omega, by omega⟩)]
    exact hsD1Eq x hx
  have hInfoEq (iPtr : Ptr) (a : AccountView) (haL : ACC_MEM_LO.toNat ≤ a.toNat) (haNW : a.toNat + 88 ≤ 2 ^ 64) :
      expectedCpiInfo sD1 iPtr a = expectedCpiInfo s0 iPtr a := by
    have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
    have h1 : (a + ABI.accIsSignerOffset).toNat = a.toNat + 1 := u64_add_toNat_noWrap (by omega)
    have h2 : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 := u64_add_toNat_noWrap (by omega)
    have hDL : sD1.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hsD1Eq x (by
        unfold inSpan at hx
        omega)
    simp only [expectedCpiInfo, hDL,
      hsD1Eq (a + ABI.accIsSignerOffset) (by omega),
      hsD1Eq (a + ABI.accIsWritableOffset) (by omega)]
  rw [hInfoEq (b + 72) acc hAccLo (by omega), hInfoEq (b + 72 + 56) mint hMintLo hMintNW] at hInfos
  have hProgSpl : isSplTokenV1Inv sPre.mem inv := by
    have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    have hEq : readPubkey sPre inv.progKeyPtr = splTokenProgId := by
      rw [hProg]
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hdrEq x (by
          unfold inSpan at hx
          omega)).trans hTokId
    unfold isSplTokenV1Inv
    unfold readPubkey splTokenProgId at hEq
    exact (Pubkey.mk.injEq ..).mp hEq
  have hOp18 : sPre.mem inv.dataPtr = 18 := by
    rw [hDataPtr]
    have hOut (p : UInt64) (n : Nat) (hp : p.toNat + n ≤ b.toNat + 184) (h : inSpanNat p n (b + 184)) : False := by
      unfold inSpanNat at h
      omega
    rw [preOut (b + 184) (hOut b 40 (by omega)) (hOut (b + 40) 32 (by omega)) (hOut (b + 72) 112 (by omega)),
      hsD1, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
        unfold inSpan at hin
        omega), hsD0]
    simp only [SvmState.writeU8, beq_self_eq_true, ↓reduceIte]
  have hMPtrNe0 : inv.metasPtr ≠ 0 := fun h => by
    have h0 := congrArg UInt64.toNat h
    rw [hMetasPtr, h40] at h0
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have hMeta0 : memReadU64 sPre.mem inv.metasPtr = AccountView.keyPtr acc := by
    have h0 := congrArg (fun l => l[0]?.map CpiAccountMeta.pubkeyPtr) hMetasD
    simp only [decodeCpiMetas, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, expectedCpiMeta] at h0
    exact h0
  have hMeta1 : memReadU64 sPre.mem (inv.metasPtr + 16) = AccountView.keyPtr mint := by
    have h1 := congrArg (fun l => l[1]?.map CpiAccountMeta.pubkeyPtr) hMetasD
    simp only [decodeCpiMetas, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, expectedCpiMeta] at h1
    exact h1
  obtain ⟨mint', -, -, hInvRes⟩ :=
    resolveDefaultCpiInfos_metas2_any sPre.mem inv _ _ [] hInfos hMetasLen hMPtrNe0
      (by
        rw [hMeta0]
        exact memEq32_self sPre.mem (AccountView.keyPtr acc))
      (by
        rw [hMeta1]
        exact memEq32_self sPre.mem (AccountView.keyPtr mint))
  have hsD1H : sD1.cpiHandler = defaultCpiHandler := by
    rw [hsD1, hsD0, hsA]
    exact hHand
  rcases defaultCpiHandler_splInitializeAccount3_ok sPre.mem pm inv _ mint' [] hProgSpl
      (by
        rw [hDataLen]
        decide) hOp18 hInvRes (hsD1H ▸ hCall) with
    ⟨hW0, hAccOwn, hAccSz, _, _, _, _, hRest⟩
  have hAccD := dataPtr_toNat_of_lt (a := acc) (by omega)
  rcases hRest (by
    dsimp only [expectedCpiInfo]
    omega) with ⟨_, _, hNonNat, hNat, _, _, _⟩
  have hWrtMeta := cpiMetaAllowsWrite_of_calleeWritable sPre.mem inv 0 _ hW0
  have hByteZero (off : UInt64) (hLo : 129 ≤ off.toNat) (hHi : off.toNat < 133) :
      s1.mem (AccountView.dataPtr acc + off) = 0 := by
    have hAdd : (AccountView.dataPtr acc + off).toNat = (AccountView.dataPtr acc).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have h72N : (72 : UInt64).toNat = 72 := rfl
    have h108N : (108 : UInt64).toNat = 108 := rfl
    have h72 : (AccountView.dataPtr acc + 72).toNat = (AccountView.dataPtr acc).toNat + 72 :=
      u64_add_toNat_noWrap (by omega)
    have h108 : (AccountView.dataPtr acc + 108).toNat = (AccountView.dataPtr acc).toNat + 108 :=
      u64_add_toNat_noWrap (by omega)
    have hIn93 : inSpanNat ((expectedCpiInfo s0 (b + 72) acc).dataPtr + 72) 93
        (AccountView.dataPtr acc + off) := by
      dsimp only [expectedCpiInfo]
      unfold inSpanNat
      omega
    have hPm0 : pm (AccountView.dataPtr acc + off) = 0 := by
      cases hNatB : isNativeMintKey sPre.mem mint'.keyPtr
      · exact (hNonNat hNatB).2 _ hIn93 (fun he => by
          dsimp only [expectedCpiInfo] at he
          have := congrArg UInt64.toNat he
          omega)
      · exact (hNat hNatB).2.2.2 _ hIn93 (fun hin => by
          dsimp only [expectedCpiInfo] at hin
          unfold inSpanNat at hin
          omega)
    rw [postMem]
    have hWrt : cpiAddrWritable sPre.mem pm inv (AccountView.dataPtr acc + off)
        (cpiModeOf sPre inv) = true := by
      have hSub : AccountView.dataPtr acc + off - AccountView.dataPtr acc < 165 := by
        rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by omega), hAdd]
        have : (165 : UInt64).toNat = 165 := rfl
        omega
      exact cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_data sPre.mem pm inv _ _
        (mem_cpiActiveInfos_of_writable_head sPre.mem inv _ _ hInfos hPriv hWrtMeta)
        hWrtMeta hAccOwn (by
          rw [hAccSz]
          decide) (by
          rw [hAccSz]
          decide) (by
          change AccountView.dataPtr acc + off - AccountView.dataPtr acc <
            (expectedCpiInfo s0 (b + 72) acc).dataLen
          rw [hAccSz]
          exact hSub))
    change (if cpiAddrWritable sPre.mem pm inv (AccountView.dataPtr acc + off)
        (cpiModeOf sPre inv) = true then pm (AccountView.dataPtr acc + off)
      else sPre.mem (AccountView.dataPtr acc + off)) = 0
    simp only [hWrt, ↓reduceIte, hPm0]
  unfold SvmState.readU32
  rw [u64_add_assoc, u64_add_assoc, u64_add_assoc]
  rw [hByteZero 129 (by decide) (by decide),
    hByteZero (129 + 1) (by decide) (by decide),
    hByteZero (129 + 2) (by decide) (by decide),
    hByteZero (129 + 3) (by decide) (by decide)]
  rfl

/-- Unified `tokenInitializeAccount3` step for `initVaultCpis` covering SPL Token v1,
    `defaultCpiHandler`, and `splToken2022ProgId` under `Token2022NoOwnerEscalation`. -/
theorem tokenInitializeAccount3_initVault_step
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
    (b : TxSlotBundle c metas signers ix p 6) (nd : ∀ i, b.nonDup i = true)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation p hCpi)
    {s2 s3 s4 : SvmState} (hHand : s3.cpiHandler = hCpi)
    (hSpLo : 224 ≤ s3.stackSp.toNat) (hSpHi : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokKey : b.key 4 = splTokenProgId ∨ b.key 4 = splToken2022ProgId)
    (hW3 : MemStackOr b.sPre s3 (fun x => (b.acct 1).data.size = 0 ∧
        inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (AccountView.ownerPtr (b.slotPtr 3)) 213 x))
    (keyAt3 : ∀ i : Fin 6, i.val ∉ [1, 3] → accKey s3 (b.slotPtr i.val) = b.key i)
    (hKeyAt2 : ∀ i : Fin 6, i.val ∉ [1, 3] → accKey s2 (b.slotPtr i.val) = b.key i)
    (s2Len : s2.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165)
    (s3Own : accOwner s3 (b.slotPtr 3) = readPubkey s2 (AccountView.keyPtr (b.slotPtr 4)))
    (assignFr : MemStackOr s2 s3 (fun x => inSpanNat (AccountView.ownerPtr (b.slotPtr 3)) 32 x))
    (hInit : CPI.tokenInitializeAccount3 (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 2)
      (AccountView.keyPtr (b.slotPtr 3)) s3 = .ok () s4) :
    s4.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
      MemStackOr b.sPre s4 (fun x => (b.acct 1).data.size = 0 ∧
        inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (AccountView.ownerPtr (b.slotPtr 3)) 213 x) := by
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) := FrameAuto.slot_subspan (nd i)
    (off := ABI.accLamportsOffset) (w := 8) (by simp [FrameAuto.slotSize, ABI.accLamportsOffset, pad])
  have i2 := b.slot_info (nd ⟨2, by decide⟩)
  have i3 := b.slot_info (nd ⟨3, by decide⟩)
  have i4 := b.slot_info (nd ⟨4, by decide⟩)
  dsimp only at i2 i3 i4
  have k3 := keyPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have own3 := ownerPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have d3 := dataPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have key4 := keyAt3 ⟨4, by decide⟩ (by decide)
  have key2 := keyAt3 ⟨2, by decide⟩ (by decide)
  have key4_2 := hKeyAt2 ⟨4, by decide⟩ (by decide)
  dsimp only at key4 key2 key4_2
  rcases hTokKey with tk1 | tk22
  · obtain ⟨_, _, _, _, _, len, _, _, _, _, _, _, _, initFr⟩ := tokenInitializeAccount3_memStackOr hPol hHand
      hSpLo hSpHi i4.1 (by omega) (key4.trans tk1) i3.1 (by omega)
      i2.1 (by omega) (by omega) (by omega) hInit
    exact ⟨len ▸ Nat.le_refl _, hW3.trans_same (initFr.weaken fun _ hx => Or.inr (by
      simp only [inSpanNat, inSpan, d3, own3, UInt64.reduceToNat] at hx ⊢
      omega))⟩
  · rcases hGuard with rfl | h22
    · exact absurd (key4.trans tk22)
        (defaultCpiHandler_tokenInitializeAccount3_not_2022 hHand hSpLo hSpHi i4.1 (by omega)
          i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit)
    · have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
      have h80 : (b.slotPtr 3 + ABI.accDataLenOffset).toNat = (b.slotPtr 3).toNat + 80 :=
        u64_add_toNat_noWrap (by omega)
      have s3Len : s3.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 :=
        (assignFr.readU64_disjoint (FrameAuto.slot_spanValid (FrameAuto.slot_subspan (nd ⟨3, by decide⟩)
          (off := ABI.accDataLenOffset) (w := 8) (by simp [FrameAuto.slotSize, ABI.accDataLenOffset, pad]))
          (nd ⟨3, by decide⟩))
          fun _ hx hin => by
            simp only [inSpan, inSpanNat, h80, own3, UInt64.reduceToNat] at hx hin
            omega).symm ▸ s2Len
      have d31 := FrameAuto.slots_disjoint (FrameAuto.slot_subspan (nd 3) (off := ABI.accKeyOffset) (w := 32)
        (by simp [FrameAuto.slotSize, ABI.accKeyOffset, pad])) (fits 1) (by decide) (nd 3) (nd 1)
      have vKey3 : accKey s3 (b.slotPtr 3) = b.key 3 :=
        (hW3.readPubkey_disjoint (b.keyPtr_spanValid (i := 3) (nd 3)) fun x hK h => h.elim
          (fun h => not_inSpan_of_spansDisjoint (spansDisjoint_symm d31) hK h.2) fun hv => by
            change inSpan (AccountView.keyPtr (b.slotPtr 3)) 32 x at hK
            simp only [inSpan, k3, own3, UInt64.reduceToNat] at hK hv
            omega).trans (b.lift_read_keyPtr (nd 3))
      have hNe32 : accKey s3 (b.slotPtr 3) ≠ accKey s3 (b.slotPtr 2) := fun eq =>
        b.key_ne (by decide) (nd 3) (nd 2) (vKey3.symm.trans (eq.trans key2))
      obtain ⟨lenLe, initFr, _⟩ := tokenInitializeAccount3_tok22_frame h22 hHand hSpLo hSpHi
        i4.1 (by omega) (key4.trans tk22) i3.1 (by omega) s3Len
        (s3Own.trans (key4_2.trans tk22)) i2.1 (by omega) hNe32 (by omega)
        (by omega) hInit
      exact ⟨lenLe, hW3.trans_same (initFr.weaken fun _ hx => Or.inr hx)⟩

end Percolator.Verify.TypedToken2022Guard

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedToken2022Guard."
