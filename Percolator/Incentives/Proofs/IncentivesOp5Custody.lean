import Percolator.Incentives.Proofs.IncentivesOp5SysCpi

/-!
# Percolator.Incentives.Proofs.IncentivesOp5Custody

Kernel-pure proofs of the `defaultCpiHandler` custody, payer-signer authorization,
record allocate/assign effects, non-target frame, and unsigned funded-payer rejection
for Op 5 (`AllocRecord`).
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiCommitAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.TypedCertifiedIncentivesModule

private theorem defaultCpi_policy (pid : Pubkey) : CpiPolicyAgave pid defaultCpiHandler := by
  refine ⟨fun _ _ _ => rfl, fun mem mem' inv hTok hSys _ h0 => ?_⟩
  unfold defaultCpiHandler at h0
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none =>
    rw [hRes] at h0
    cases h0
  | some resolved =>
    rw [hRes] at h0
    have hS : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
        memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false :=
      Bool.eq_false_iff.mpr hSys
    have hT : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
        memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
        memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
        memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false := by
      rw [Bool.eq_false_iff]
      intro hB
      simp only [Bool.and_eq_true, beq_iff_eq] at hB
      exact hTok ⟨hB.1.1.1, hB.1.1.2, hB.1.2, hB.2⟩
    simp only [hS, hT, Bool.false_eq_true, ↓reduceIte] at h0
    cases h0

private theorem writeBytes_meta (s : SvmState) (p : Ptr) (bs : List UInt8) :
    (s.writeBytes p bs).cpiHandler = s.cpiHandler ∧
    (s.writeBytes p bs).callerProgramId = s.callerProgramId ∧
    (s.writeBytes p bs).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (s.writeBytes p bs).callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
    (s.writeBytes p bs).stackSp = s.stackSp := by
  induction bs generalizing s p with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons b tl ih =>
    unfold SvmState.writeBytes
    exact ih (s.writeU8 p b) (p + 1)

private theorem derivePda_meta {tag : UInt32} {k1 k2 len pid buf : UInt64} {s t : SvmState}
    (hSp : s.stackSp = STACK_MEM_HI)
    (hDer : derivePda tag k1 k2 len pid s = .ok buf t) :
    t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    t.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
    STACK_MEM_HI.toNat - 104 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  unfold derivePda at hDer
  simp only [bind_ok_iff, require_ok_iff, pure_ok_iff,
    storeU32, storeU64, rawStoreU32_ok_iff, rawStoreU64_ok_iff] at hDer
  obtain ⟨b0, t0, hAlloc0,
    _, t1, hW1, _, t2, hW2, _, t3, hW3, _, t4, hW4, _, t5, hW5,
    _, t6, hW6, _, t7, hW7, _, t8, hW8, _, t9, hW9,
    rc, t10', hTry, _, t10, ⟨hRc0, hT10Eq⟩, hBEq, hMEq⟩ := hDer
  have hRcZ : rc = 0 := by simpa using hRc0
  subst hRcZ hT10Eq hMEq
  have hStackBig : 512 ≤ STACK_MEM_HI.toNat := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hAlign104 : ((104 + 7 : UInt64) &&& 0xfffffffffffffff8) = 104 := by decide
  have ⟨hb0, ht0⟩ : b0 = STACK_MEM_HI - 104 ∧ t0 = { s with stackSp := b0 } := by
    unfold stackAlloc rawStackAlloc at hAlloc0
    rw [hSp, hAlign104] at hAlloc0
    cases hAlloc0
    exact ⟨rfl, rfl⟩
  subst ht0
  have hb0Nat : b0.toNat = STACK_MEM_HI.toNat - 104 := by
    rw [hb0, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h104]
  have hSM : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hDstNW : (b0 + 72).toNat + 32 ≤ 2 ^ 64 := by
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), h72]
    omega
  have hTryFields : t.cpiHandler = t9.cpiHandler ∧ t.callerProgramId = t9.callerProgramId ∧
      t.callerSlotPrivileges = t9.callerSlotPrivileges ∧
      t.callerSlotOrigDataLens = t9.callerSlotOrigDataLens ∧ t.stackSp = t9.stackSp := by
    simp only [tryFindProgramAddress, sysTryFindProgramAddress, tryFindPdaDecoded,
      applyPdaResult.eq_def] at hTry
    repeat' split at hTry
    all_goals cases hTry
    exact writeBytes_meta _ _ _
  have hTryMem := WritesWithin.tryFindProgramAddress (b0 + 8) 3 pid (b0 + 72) (b0 + 4) hDstNW
    t9 0 t hTry
  have hW9' : t9 = (((((((((({ s with stackSp := b0 } : SvmState).writeU32 (b0 + 0) tag).writeU64
      (b0 + 8) b0).writeU64 (b0 + 16) 4).writeU64 (b0 + 24) k1).writeU64 (b0 + 32) 32).writeU64
      (b0 + 40) k2).writeU64 (b0 + 48) len).writeU64 (b0 + 56) (b0 + 4)).writeU64
      (b0 + 64) 1) := by
    subst hW9 hW8 hW7 hW6 hW5 hW4 hW3 hW2 hW1
    rfl
  have h9F : t9.cpiHandler = s.cpiHandler ∧ t9.callerProgramId = s.callerProgramId ∧
      t9.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t9.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ t9.stackSp = b0 := by
    rw [hW9']
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hTryFields.1.trans h9F.1, hTryFields.2.1.trans h9F.2.1,
    hTryFields.2.2.1.trans h9F.2.2.1, hTryFields.2.2.2.1.trans h9F.2.2.2.1,
    by
      rw [hTryFields.2.2.2.2, h9F.2.2.2.2]
      omega,
    by
      rw [hTryFields.2.2.2.2, h9F.2.2.2.2]
      omega, fun x hx => ?_⟩
  have hTryEq : t.mem x = t9.mem x := hTryMem x (by
    rintro (h1 | h2)
    · unfold inSpan at h1
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hB72 : (b0 + 72).toNat = b0.toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      omega
    · unfold inSpan at h2
      have hB4 : (b0 + 4).toNat = b0.toNat + 4 := by
        have h4 : (4 : UInt64).toNat = 4 := rfl
        rw [u64_add_toNat_noWrap (by omega), h4]
      have h1n : (1 : UInt64).toNat = 1 := rfl
      omega)
  rw [hTryEq, hW9']
  have hW8 : ∀ (st : SvmState) (p : Ptr) (v : UInt8), p.toNat < STACK_MEM_HI.toNat →
      (st.writeU8 p v).mem x = st.mem x := fun st p v hp => by
    unfold SvmState.writeU8
    dsimp only
    have hNe : x ≠ p := fun hEq => by
      subst hEq
      omega
    simp [hNe]
  have hW16 : ∀ (st : SvmState) (o : UInt64) (v : UInt16), o.toNat + 2 ≤ 104 →
      (st.writeU16 (b0 + o) v).mem x = st.mem x := fun st o v ho => by
    unfold SvmState.writeU16
    have hO : (b0 + o).toNat = b0.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hO1 : (b0 + o + 1).toNat < STACK_MEM_HI.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hO, h1]
      omega
    rw [hW8 _ _ _ hO1, hW8 _ _ _ (by omega)]
  have hW32 : ∀ (st : SvmState) (o : UInt64) (v : UInt32), o.toNat + 4 ≤ 104 →
      (st.writeU32 (b0 + o) v).mem x = st.mem x := fun st o v ho => by
    unfold SvmState.writeU32
    have h2 : (b0 + o + 2) = b0 + (o + 2) := UInt64.add_assoc b0 o 2
    have ho2 : (o + 2).toNat + 2 ≤ 104 := by
      have h2n : (2 : UInt64).toNat = 2 := rfl
      rw [u64_add_toNat_noWrap (by omega), h2n]
      omega
    rw [h2, hW16 _ _ _ ho2]
    exact hW16 _ _ _ (by omega)
  have hW64 : ∀ (st : SvmState) (o : UInt64) (v : UInt64), o.toNat + 8 ≤ 104 →
      (st.writeU64 (b0 + o) v).mem x = st.mem x := fun st o v ho => by
    unfold SvmState.writeU64
    have h4 : (b0 + o + 4) = b0 + (o + 4) := UInt64.add_assoc b0 o 4
    have ho4 : (o + 4).toNat + 4 ≤ 104 := by
      have h4n : (4 : UInt64).toNat = 4 := rfl
      rw [u64_add_toNat_noWrap (by omega), h4n]
      omega
    rw [h4, hW32 _ _ _ ho4]
    exact hW32 _ _ _ (by omega)
  rw [hW64 _ _ _ (by decide), hW64 _ _ _ (by decide), hW64 _ _ _ (by decide),
      hW64 _ _ _ (by decide), hW64 _ _ _ (by decide), hW64 _ _ _ (by decide),
      hW64 _ _ _ (by decide), hW64 _ _ _ (by decide), hW32 _ _ _ (by decide)]

private theorem allocRecPrefix_default_ok {c : Chain} {pid : Pubkey} {payer record sysProg : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pAcc rAcc sAcc : AccountView} {progId recSize lamports buf : Ptr} {sMid : SvmState}
    (S : LocalTxSetup c (payer :: record :: sysProg :: rest) sg ix pid)
    (hLen : 74 ≤ ix.size)
    (hPre : allocRecPrefix ACC_MEM_LO (serializeTx c (payer :: record :: sysProg :: rest) sg ix pid) =
      .ok (pAcc, rAcc, sAcc, progId, recSize, lamports, buf) sMid) :
    let ms := payer :: record :: sysProg :: rest
    let s0 := serializeTx c ms sg ix pid
    let kind := byteArrayRead ix 1
    pAcc = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 ∧
    rAcc = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 ∧
    sAcc = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2 ∧
    progId = afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size ∧
    kind.toNat ≤ 3 ∧ sysProg.key = systemProgId ∧
    lamports = byteArrayReadU64 ix 2 ∧
    recSize = (if kind = 0 then EpochPool.size else if kind = 1 then ReceiptCheckpoint.size
      else if kind = 2 then AppliedProposal.size else IncentiveTarget.size) ∧
    STACK_MEM_HI.toNat - 104 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    sMid.cpiHandler = defaultCpiHandler ∧ sMid.callerProgramId = pubkeyToBytes pid ∧
    sMid.callerSlotPrivileges = s0.callerSlotPrivileges ∧
    sMid.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
    MemStackOr s0 sMid (fun _ => False) := by
  intro ms s0 kind
  change allocRecPrefix ACC_MEM_LO s0 = .ok (pAcc, rAcc, sAcc, progId, recSize, lamports, buf) sMid at hPre
  unfold allocRecPrefix at hPre
  simp only [bind_ok_iff, require_ok_iff, pure_ok_iff, loadU8, loadU64, rawLoadU8_ok_iff,
    rawLoadU64_ok_iff] at hPre
  obtain ⟨⟨n, payerV, ixS, progIdV⟩, s1, hParse, _, s2, ⟨_, hS2Eq⟩,
    recV, s3, hNC1, sysV, s4, hNC2,
    _, s5, hND0, _, s6, hND1, _, s7, hND2,
    kV, s8, ⟨hKindR, hS8Eq⟩, lamV, s9, ⟨hLamR, hS9Eq⟩,
    _, s10, ⟨hKindLe, hS10Eq⟩, bufV, s11, hAllocPre, hArgsEq, hMidEq⟩ := hPre
  have hS1 : s1 = s0 := PureM.parseIxOnly ACC_MEM_LO _ _ _ hParse
  subst hS1 hS2Eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hParse
  have hS3 : s3 = s0 := PureM.nextCursor _ _ _ _ hNC1
  subst hS3
  have hR1 := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp) hNC1
  subst hR1
  have hS4 : s4 = s0 := PureM.nextCursor _ _ _ _ hNC2
  subst hS4
  have hR2 := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp) hNC2
  subst hR2
  have hND_eq : ∀ {a : AccountView} {e : UInt64} {sa sb : SvmState},
      AccountView.requireNonDup a e sa = .ok () sb → sb = sa := by
    intro a e sa sb hND
    unfold AccountView.requireNonDup at hND
    simp only [bind_ok_iff, require_ok_iff, rawLoadU8_ok_iff] at hND
    obtain ⟨_, _, ⟨_, hE1⟩, _, hE2⟩ := hND
    exact hE2.trans hE1
  have hS5 : s5 = s0 := hND_eq hND0
  subst hS5
  have hS6 : s6 = s0 := hND_eq hND1
  subst hS6
  have hS7 : s7 = s0 := hND_eq hND2
  subst hS7 hS8Eq hS9Eq hS10Eq
  cases hArgsEq
  subst hMidEq
  unfold allocPrefix at hAllocPre
  obtain ⟨hSysEq, hAllocPre⟩ := PeelFrameAuto.bind_checkSystemProg_ok hAllocPre
  obtain ⟨bufV', s12, hDerive, hEqPda⟩ := (bind_ok_iff ..).mp hAllocPre
  obtain ⟨_, s13, hPkEq, hReqPda⟩ := (bind_ok_iff ..).mp hEqPda
  have hS13 : s13 = s12 := ((pubkeyEq_ok_iff _ _ _ _ _).mp hPkEq).2
  subst hS13
  simp only [bind_ok_iff, require_ok_iff, pure_ok_iff] at hReqPda
  obtain ⟨_, s14, ⟨_, hS14Eq⟩, _, hS11Eq⟩ := hReqPda
  subst hS14Eq hS11Eq
  have hb1 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = kind :=
    serializeTx_ix_readU8 (progId := pid) S.bounds (s := s0) (fun _ _ => rfl) (off := 1) (by omega)
  have hb2 : s0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2) = byteArrayReadU64 ix 2 :=
    serializeTx_ix_readU64 (progId := pid) S.bounds (s := s0) (fun _ _ => rfl) (off := 2) (by omega)
  have hKV : kV = kind := hKindR.trans hb1
  have hLV : lamports = byteArrayReadU64 ix 2 := hLamR.trans hb2
  subst hKV
  have hISys := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
    (nonDup_of_local S (j := 2) (by simp))
  have hSysKey : sysProg.key = systemProgId := hISys.2.2.2.1.symm.trans hSysEq
  have hDM := derivePda_meta rfl hDerive
  have hKLe : kind.toNat ≤ 3 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hKindLe)
  refine ⟨rfl, rfl, rfl, rfl, hKLe, hSysKey, hLV, ?_,
    hDM.2.2.2.2.1, hDM.2.2.2.2.2.1, hDM.1, hDM.2.1, hDM.2.2.1, hDM.2.2.2.1, ?_⟩
  · by_cases h0 : kind = 0
    · simp [h0]
    · by_cases h1 : kind = 1
      · simp [h1]
      · by_cases h2 : kind = 2
        · simp [h2]
        · simp [h0, h1, h2]
  · intro x hx
    exact hDM.2.2.2.2.2.2 x (Nat.not_lt.mp (fun hlt => hx (Or.inl hlt)))

theorem op5_default_custody_core {c : Chain} {pid : Pubkey} {payer record sysProg : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {post : SvmState}
    (S : LocalTxSetup c (payer :: record :: sysProg :: rest) sg ix pid)
    (hLen : 74 ≤ ix.size)
    (hRun : handleAllocRecord ACC_MEM_LO (serializeTx c (payer :: record :: sysProg :: rest) sg ix pid) =
      .ok () post) :
    let ms := payer :: record :: sysProg :: rest
    let s0 := serializeTx c ms sg ix pid
    let kind := byteArrayRead ix 1
    let lamports := byteArrayReadU64 ix 2
    let recSize := if kind = 0 then EpochPool.size else if kind = 1 then ReceiptCheckpoint.size
      else if kind = 2 then AppliedProposal.size else IncentiveTarget.size
    let pAcc := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
    let rAcc := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
    kind.toNat ≤ 3 ∧ sysProg.key = systemProgId ∧
    (0 < lamports.toNat → payer.key ∈ sg ∧ metaIsWritable ms payer.key = true) ∧
    metaIsWritable ms record.key = true ∧
    lamports.toNat ≤ (s0.readU64 (pAcc + ABI.accLamportsOffset)).toNat ∧
    (s0.readU64 (rAcc + ABI.accLamportsOffset)).toNat + lamports.toNat < 2 ^ 64 ∧
    post.readU64 (pAcc + ABI.accLamportsOffset) = s0.readU64 (pAcc + ABI.accLamportsOffset) - lamports ∧
    post.readU64 (rAcc + ABI.accLamportsOffset) = s0.readU64 (rAcc + ABI.accLamportsOffset) + lamports ∧
    post.readU64 (rAcc + ABI.accDataLenOffset) = recSize ∧
    readPubkey post (AccountView.ownerPtr rAcc) = pid ∧
    (0 < lamports.toNat → s0.readU64 (pAcc + ABI.accDataLenOffset) = 0) ∧
    s0.readU64 (rAcc + ABI.accDataLenOffset) = 0 ∧
    (∀ x, inSpanNat (AccountView.dataPtr rAcc) recSize.toNat x → post.mem x = 0) ∧
    MemStackOr s0 post (fun x =>
      (0 < lamports.toNat ∧ inSpan (pAcc + ABI.accLamportsOffset) 8 x) ∨
      inSpan (rAcc + ABI.accLamportsOffset) 8 x ∨
      inSpan (rAcc + ABI.accDataLenOffset) 8 x ∨
      inSpanNat (AccountView.dataPtr rAcc) recSize.toNat x ∨
      inSpanNat (AccountView.ownerPtr rAcc) 32 x) := by
  dsimp only
  let ms := payer :: record :: sysProg :: rest
  let s0 := serializeTx c ms sg ix pid
  let kind := byteArrayRead ix 1
  let lamports := byteArrayReadU64 ix 2
  let recSize := if kind = 0 then EpochPool.size else if kind = 1 then ReceiptCheckpoint.size
    else if kind = 2 then AppliedProposal.size else IncentiveTarget.size
  let pAcc := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
  let rAcc := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
  unfold handleAllocRecord at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨pA, rA, sA, pId, rSz, lmp, buf⟩, sMid, hPre, hTail⟩
  obtain ⟨rfl, rfl, rfl, rfl, hKindLe, hSysKey, rfl, rfl, hSpMLo, hSpMHi, hHandM, hCidM, hPrivM, hOrigM, hMemM⟩ :=
    allocRecPrefix_default_ok S hLen hPre
  unfold allocTail at hTail
  dsimp only at hTail
  have hSplit : ∃ sTop,
      (if lamports > 0 then systemTransfer (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) pAcc rAcc lamports
        else pure ()) sMid = .ok () sTop ∧
      (do Token2022.systemAllocateWithSeeds (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) rAcc recSize (buf + 8) 4
          Token2022.systemAssignWithSeeds (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) rAcc
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) (buf + 8) 4)
        sTop = .ok () post := by
    by_cases hPos : (0 : UInt64) < lamports
    · rw [ite_eq_left hPos] at hTail
      rcases (bind_ok_iff ..).mp hTail with ⟨_, sTop, hT, hRest⟩
      exact ⟨sTop, by
        rw [ite_eq_left hPos]
        exact hT, hRest⟩
    · rw [ite_eq_right hPos] at hTail
      exact ⟨sMid, by
        rw [ite_eq_right hPos]
        rfl, hTail⟩
  rcases hSplit with ⟨sTop, hTop, hAllocAssign⟩
  rcases (bind_ok_iff ..).mp hAllocAssign with ⟨_, sAlloc, hAlloc, hAssign⟩
  have hIPay := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
    (nonDup_of_local S (j := 0) (by simp))
  have hIRec := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
    (nonDup_of_local S (j := 1) (by simp))
  have hISys := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
    (nonDup_of_local S (j := 2) (by simp))
  have hP0Lo : ACC_MEM_LO.toNat ≤ pAcc.toNat := hIPay.1
  have hP0Hi : pAcc.toNat + 88 + (c.acctOrEmpty payer.key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hIPay.2.1
  have hP1Lo : ACC_MEM_LO.toNat ≤ rAcc.toNat := hIRec.1
  have hP1Hi : rAcc.toNat + 88 + (c.acctOrEmpty record.key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hIRec.2.1
  have hP2Lo := hISys.1
  have hP2Hi := hISys.2.1
  have hP01Disj : pAcc.toNat + 88 + (c.acctOrEmpty payer.key).data.size +
      ABI.maxPermittedDataIncrease.toNat ≤ rAcc.toNat ∨
      rAcc.toNat + 88 + (c.acctOrEmpty record.key).data.size +
      ABI.maxPermittedDataIncrease.toNat ≤ pAcc.toNat :=
    slot_disjoint_ne S (i := 0) (j := 1) (by simp) (by simp) (by decide)
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hRecSizeLe : recSize.toNat ≤ 160 := by
    dsimp only [recSize]
    split
    · decide
    · split
      · decide
      · split
        · decide
        · decide
  have hDisj01 : spansDisjoint (pAcc + ABI.accLamportsOffset) 8 (rAcc + ABI.accLamportsOffset) 8 := by
    unfold spansDisjoint
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hP0 : (pAcc + ABI.accLamportsOffset).toNat = pAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), h72]
    have hP1 : (rAcc + ABI.accLamportsOffset).toNat = rAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), h72]
    rcases hP01Disj with hlt | hgt
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hKeyEq : ∀ (s : SvmState) (j : Nat) (hj : j < ms.length),
      MemStackOr s0 s (fun x =>
        inSpan (pAcc + ABI.accLamportsOffset) 8 x ∨ inSpan (rAcc + ABI.accLamportsOffset) 8 x ∨
        inSpan (rAcc + ABI.accDataLenOffset) 8 x ∨ inSpanNat (AccountView.dataPtr rAcc) recSize.toNat x) →
      accKey s (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) = (ms[j]'hj).key := by
    intro s j hj hM
    have hIJ := serializeTx_slot_info c ms sg ix pid S.bounds (j := j) hj (nonDup_of_local S hj)
    have hIJLo := hIJ.1
    have hIJHi := hIJ.2.1
    have hKP : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) =
        readPubkey s0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) := by
      have hK : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 8 :=
        keyPtr_toNat_eq pid S.bounds hj (nonDup_of_local S hj)
      have hKLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat := hIJLo
      have hKHi : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
          (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hIJHi
      apply readPubkey_eq_of_memEqRange (by omega)
      intro x hx
      apply hM x
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hDP1 : (AccountView.dataPtr rAcc).toNat = rAcc.toNat + 88 :=
        dataPtr_toNat_eq pid S.bounds (j := 1) (by simp)
          (nonDup_of_local S (j := 1) (by simp))
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rintro (hSt | hL0 | hL1 | hD1 | hDa1)
      · unfold inSpan at hx
        omega
      · unfold inSpan at hx hL0
        have hP0 : (pAcc + ABI.accLamportsOffset).toNat = pAcc.toNat + 72 := by
          rw [u64_add_toNat_noWrap (by omega), h72]
        by_cases hj0 : j = 0
        · subst hj0
          have hEq0 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0).toNat = pAcc.toNat := rfl
          omega
        · have hDj : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
              (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ pAcc.toNat ∨
              pAcc.toNat + 88 + (c.acctOrEmpty payer.key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
            slot_disjoint_ne S hj (by simp) hj0
          rcases hDj with hlt | hgt
          · omega
          · omega
      · unfold inSpan at hx hL1
        have hP1 : (rAcc + ABI.accLamportsOffset).toNat = rAcc.toNat + 72 := by
          rw [u64_add_toNat_noWrap (by omega), h72]
        by_cases hj1 : j = 1
        · subst hj1
          have hEq1 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat = rAcc.toNat := rfl
          omega
        · have hDj : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
              (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ rAcc.toNat ∨
              rAcc.toNat + 88 + (c.acctOrEmpty record.key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
            slot_disjoint_ne S hj (by simp) hj1
          rcases hDj with hlt | hgt
          · omega
          · omega
      · unfold inSpan at hx hD1
        have hP1 : (rAcc + ABI.accDataLenOffset).toNat = rAcc.toNat + 80 := by
          rw [u64_add_toNat_noWrap (by omega), h80]
        by_cases hj1 : j = 1
        · subst hj1
          have hEq1 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat = rAcc.toNat := rfl
          omega
        · have hDj : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
              (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ rAcc.toNat ∨
              rAcc.toNat + 88 + (c.acctOrEmpty record.key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
            slot_disjoint_ne S hj (by simp) hj1
          rcases hDj with hlt | hgt
          · omega
          · omega
      · unfold inSpan at hx
        unfold inSpanNat at hDa1
        by_cases hj1 : j = 1
        · subst hj1
          have hEq1 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat = rAcc.toNat := rfl
          omega
        · have hDj : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
              (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ rAcc.toNat ∨
              rAcc.toNat + 88 + (c.acctOrEmpty record.key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
            slot_disjoint_ne S hj (by simp) hj1
          rcases hDj with hlt | hgt
          · omega
          · omega
    exact hKP.trans hIJ.2.2.2.1
  have hPayRecNe : payer.key ≠ record.key := by
    have hNd := S.keys
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hNd
    exact fun hEq => hNd.1 (Or.inl hEq)
  have hTopSpec :
      STACK_MEM_HI.toNat - 304 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      sTop.cpiHandler = defaultCpiHandler ∧ sTop.callerProgramId = pubkeyToBytes pid ∧
      sTop.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sTop.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
      (0 < lamports.toNat → payer.key ∈ sg ∧ metaIsWritable ms payer.key = true ∧
        s0.readU64 (pAcc + ABI.accDataLenOffset) = 0) ∧
      lamports.toNat ≤ (s0.readU64 (pAcc + ABI.accLamportsOffset)).toNat ∧
      (s0.readU64 (rAcc + ABI.accLamportsOffset)).toNat + lamports.toNat < 2 ^ 64 ∧
      sTop.readU64 (pAcc + ABI.accLamportsOffset) = s0.readU64 (pAcc + ABI.accLamportsOffset) - lamports ∧
      sTop.readU64 (rAcc + ABI.accLamportsOffset) = s0.readU64 (rAcc + ABI.accLamportsOffset) + lamports ∧
      MemStackOr s0 sTop (fun x =>
        (0 < lamports.toNat ∧ inSpan (pAcc + ABI.accLamportsOffset) 8 x) ∨
        inSpan (rAcc + ABI.accLamportsOffset) 8 x) := by
    have hMLamP : sMid.readU64 (pAcc + ABI.accLamportsOffset) = s0.readU64 (pAcc + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        rw [u64_add_toNat_noWrap (by omega), h72]
        omega) (fun x hx => hMemM x (fun h => h.elim (by
          unfold inSpan at hx
          have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
          have hP0 : (pAcc + ABI.accLamportsOffset).toNat = pAcc.toNat + 72 := by
            rw [u64_add_toNat_noWrap (by omega), h72]
          omega) id))
    have hMLamR : sMid.readU64 (rAcc + ABI.accLamportsOffset) = s0.readU64 (rAcc + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        rw [u64_add_toNat_noWrap (by omega), h72]
        omega) (fun x hx => hMemM x (fun h => h.elim (by
          unfold inSpan at hx
          have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
          have hP1 : (rAcc + ABI.accLamportsOffset).toNat = rAcc.toNat + 72 := by
            rw [u64_add_toNat_noWrap (by omega), h72]
          omega) id))
    by_cases hPos : (0 : UInt64) < lamports
    · rw [ite_eq_left hPos] at hTop
      have hSysM : accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) = systemProgId :=
        (hKeyEq sMid 2 (by simp [ms])
          (fun x hx => hMemM x (fun h => h.elim (fun hlt => hx (Or.inl hlt)) id))).trans hSysKey
      have hDistM : accKey sMid pAcc ≠ accKey sMid rAcc := by
        rw [hKeyEq sMid 0 (by simp [ms]) (fun x hx => hMemM x (fun h => h.elim (fun hlt => hx (Or.inl hlt)) id)),
          hKeyEq sMid 1 (by simp [ms]) (fun x hx => hMemM x (fun h => h.elim (fun hlt => hx (Or.inl hlt)) id))]
        exact hPayRecNe
      have hStackBig : 512 ≤ STACK_MEM_HI.toNat := by decide
      obtain ⟨hSpT, hHandT, hCidT, -, hSgP, hWrP, -, hBal, hNoOv, hPayL, hRecL, hMemT, hPayDL0⟩ :=
        systemTransfer_ok (defaultCpi_policy pid) hHandM (by omega) hSpMHi
          hISys.1 (by omega) hSysM hIPay.1 (by omega) hIRec.1 (by omega) hDisj01 hDistM hTop
      have hPayDL0' : s0.readU64 (pAcc + ABI.accDataLenOffset) = 0 := by
        have hEq : sMid.readU64 (pAcc + ABI.accDataLenOffset) =
            s0.readU64 (pAcc + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by
            have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
            rw [u64_add_toNat_noWrap (by omega), h80]
            omega) (fun x hx => hMemM x (fun h => h.elim (by
              unfold inSpan at hx
              have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
              have hP0 : (pAcc + ABI.accDataLenOffset).toNat = pAcc.toNat + 80 := by
                rw [u64_add_toNat_noWrap (by omega), h80]
              omega) id))
        exact hEq.symm.trans hPayDL0
      have hPrivT := systemTransfer_privs hTop
      have hPaySg : payer.key ∈ sg := by
        have h := (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid S.bounds hPrivM
          (j := 0) (by simp [ms]) (nonDup_of_local S (j := 0) (by simp))).mp hSgP
        simpa [ms] using h
      have hPayWr : metaIsWritable ms payer.key = true := by
        have h := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hPrivM
          (j := 0) (by simp [ms]) (nonDup_of_local S (j := 0) (by simp))).mp hWrP
        simpa [ms] using h
      rw [hMLamP] at hBal hPayL
      rw [hMLamR] at hNoOv hRecL
      have h200 : (200 : UInt64).toNat = 200 := rfl
      have hSpSub : (sMid.stackSp - 200).toNat = sMid.stackSp.toNat - 200 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h200]
      refine ⟨by
        rw [hSpT, hSpSub]
        omega, by
          rw [hSpT, hSpSub]
          omega,
        hHandT.trans hHandM, hCidT.trans hCidM, hPrivT.1.trans hPrivM, hPrivT.2.trans hOrigM,
        fun _ => ⟨hPaySg, hPayWr, hPayDL0'⟩, hBal, hNoOv, hPayL, hRecL, fun x hx =>
          (hMemT x (by
            rintro (hSt | hL0 | hL1)
            · exact hx (Or.inl hSt)
            · exact hx (Or.inr (Or.inl ⟨UInt64.lt_iff_toNat_lt.mp hPos, hL0⟩))
            · exact hx (Or.inr (Or.inr hL1)))).trans
          (hMemM x (fun h => h.elim (fun hlt => hx (Or.inl hlt)) id))⟩
    · rw [ite_eq_right hPos] at hTop
      have hEq : sTop = sMid := ((pure_ok_iff ..).mp hTop).2
      subst hEq
      have hZ : lamports = 0 := by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
        exact UInt64.toNat_inj.mp (by omega)
      refine ⟨by omega, hSpMHi, hHandM, hCidM, hPrivM, hOrigM,
        fun hLt => absurd (hZ ▸ hLt) (by decide),
        by
          rw [hZ]
          exact Nat.zero_le _, by
          rw [hZ]
          have := (s0.readU64 (rAcc + ABI.accLamportsOffset)).toNat_lt
          have h0 : (0 : UInt64).toNat = 0 := rfl
          omega, by
          rw [hZ, hMLamP, UInt64.sub_zero], by
          rw [hZ, hMLamR, u64_add_0],
        fun x hx => hMemM x (fun h => h.elim (fun hlt => hx (Or.inl hlt)) id)⟩
  obtain ⟨hSpTLo, hSpTHi, hHandT, hCidT, hPrivT, hOrigT, hPayAuth, hBal, hNoOv, hPayLT, hRecLT, hMemT⟩ := hTopSpec
  have hStackBig : 616 ≤ STACK_MEM_HI.toNat := by decide
  have hSysT : accKey sTop (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) = systemProgId :=
    (hKeyEq sTop 2 (by simp [ms]) (fun x hx => hMemT x (by
      rintro (h1 | ⟨_, h2⟩ | h3)
      · exact hx (Or.inl h1)
      · exact hx (Or.inr (Or.inl h2))
      · exact hx (Or.inr (Or.inr (Or.inl h3)))))).trans hSysKey
  obtain ⟨hSpAl, hHandAl, hCidAl, hPrivAl, hOrigAl, hRecWrT, hDataLenAl, hRecPreLen0, hRecZeroAl,
      hMemAl⟩ :=
    sysAllocWithSeeds_default_ok hHandT (by omega) hSpTHi
      hISys.1 (by omega) hSysT hIRec.1 (by
        have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega) hRecSizeLe hAlloc
  have hRecPreLen0' : s0.readU64 (rAcc + ABI.accDataLenOffset) = 0 := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hP1D : (rAcc + ABI.accDataLenOffset).toNat = rAcc.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have hP1L : (rAcc + ABI.accLamportsOffset).toNat = rAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), h72]
    have hP0L : (pAcc + ABI.accLamportsOffset).toNat = pAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), h72]
    have hEq : sTop.readU64 (rAcc + ABI.accDataLenOffset) =
        s0.readU64 (rAcc + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hMemT x (by
        unfold inSpan at hx
        rintro (hSt | ⟨_, hL0⟩ | hL1)
        · omega
        · unfold inSpan at hL0
          rcases hP01Disj with hlt | hgt
          · omega
          · omega
        · unfold inSpan at hL1
          omega)
    exact hEq.symm.trans hRecPreLen0
  have hRecWrS0 : metaIsWritable ms record.key = true := by
    have h := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hPrivT
      (j := 1) (by simp [ms]) (nonDup_of_local S (j := 1) (by simp))).mp hRecWrT
    simpa [ms] using h
  have hMem0Al : MemStackOr s0 sAlloc (fun x =>
      (0 < lamports.toNat ∧ inSpan (pAcc + ABI.accLamportsOffset) 8 x) ∨
      inSpan (rAcc + ABI.accLamportsOffset) 8 x ∨
      inSpan (rAcc + ABI.accDataLenOffset) 8 x ∨
      inSpanNat (AccountView.dataPtr rAcc) recSize.toNat x) := by
    intro x hx
    exact (hMemAl x (fun h => h.elim (fun h1 => hx (Or.inl h1)) (fun h2 =>
      h2.elim (fun h3 => hx (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
        (fun h4 => hx (Or.inr (Or.inr (Or.inr (Or.inr h4)))))))).trans
      (hMemT x (fun h => h.elim (fun h1 => hx (Or.inl h1)) (fun h2 =>
        h2.elim (fun h3 => hx (Or.inr (Or.inl h3)))
          (fun h4 => hx (Or.inr (Or.inr (Or.inl h4)))))))
  have hSysAl : accKey sAlloc (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) = systemProgId :=
    (hKeyEq sAlloc 2 (by simp [ms]) (fun x hx => hMem0Al x (by
      rintro (h1 | ⟨_, h2⟩ | h3 | h4 | h5)
      · exact hx (Or.inl h1)
      · exact hx (Or.inr (Or.inl h2))
      · exact hx (Or.inr (Or.inr (Or.inl h3)))
      · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      · exact hx (Or.inr (Or.inr (Or.inr (Or.inr h5))))))).trans hSysKey
  have hPidDisj0 := serializeTx_nonDup_disj_progId c ms sg ix pid S.bounds (j := 0) (by simp [ms])
    (nonDup_of_local S (j := 0) (by simp))
  have hPidDisj1 := serializeTx_nonDup_disj_progId c ms sg ix pid S.bounds (j := 1) (by simp [ms])
    (nonDup_of_local S (j := 1) (by simp))
  have hPidEq0 := serializeTx_progId_eq c ms sg ix pid S.bounds
  have hPidLo : pAcc.toNat + 88 + (c.acctOrEmpty payer.key).data.size +
      ABI.maxPermittedDataIncrease.toNat ≤
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size).toNat := hPidDisj0.1
  have hPidHi : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size).toNat + 32 <
      2 ^ 64 := hPidDisj0.2
  have hSpAlLo : 168 ≤ sAlloc.stackSp.toNat := by
    have h144 : (144 : UInt64).toNat = 144 := rfl
    rw [hSpAl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h144]
    omega
  have hSpAlHi : sAlloc.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h144 : (144 : UInt64).toNat = 144 := rfl
    rw [hSpAl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h144]
    omega
  have hP0Lo := hIPay.1
  have hP0Hi := hIPay.2.1
  have hP1Hi := hIRec.2.1
  have h32n : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨_, hOwnPost, hMemAs⟩ :=
    sysAssignWithSeeds_default_ok hHandAl hSpAlLo hSpAlHi hISys.1 (by omega) hSysAl
      hIRec.1 (by omega) (by omega) (by omega) hAssign
  have hMemAll : MemStackOr s0 post (fun x =>
      (0 < lamports.toNat ∧ inSpan (pAcc + ABI.accLamportsOffset) 8 x) ∨
      inSpan (rAcc + ABI.accLamportsOffset) 8 x ∨
      inSpan (rAcc + ABI.accDataLenOffset) 8 x ∨
      inSpanNat (AccountView.dataPtr rAcc) recSize.toNat x ∨
      inSpanNat (AccountView.ownerPtr rAcc) 32 x) := by
    intro x hx
    exact (hMemAs x (fun h => h.elim (fun h1 => hx (Or.inl h1))
      (fun h2 => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))))).trans
      (hMem0Al x (fun h => h.elim (fun h1 => hx (Or.inl h1)) (fun h2 =>
        h2.elim (fun h3 => hx (Or.inr (Or.inl h3))) (fun h4 =>
          h4.elim (fun h5 => hx (Or.inr (Or.inr (Or.inl h5)))) (fun h6 =>
            h6.elim (fun h7 => hx (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
              (fun h8 => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))))))
  have hOwnPid : readPubkey sAlloc (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) = pid := by
    have hEq := readPubkey_eq_of_memEqRange (s1 := sAlloc) (s2 := s0)
      (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) (by omega) (fun x hx => by
      apply hMem0Al x
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hDP1 : (AccountView.dataPtr rAcc).toNat = rAcc.toNat + 88 :=
        dataPtr_toNat_eq pid S.bounds (j := 1) (by simp)
          (nonDup_of_local S (j := 1) (by simp))
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hPid0 : pAcc.toNat + 88 + (c.acctOrEmpty payer.key).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size).toNat := hPidDisj0.1
      have hPid1 : rAcc.toNat + 88 + (c.acctOrEmpty record.key).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size).toNat := hPidDisj1.1
      unfold inSpan at hx
      rintro (hSt | hL0 | hL1 | hD1 | hDa1)
      · omega
      · unfold inSpan at hL0
        have hP0 : (pAcc + ABI.accLamportsOffset).toNat = pAcc.toNat + 72 := by
          rw [u64_add_toNat_noWrap (by omega), h72]
        omega
      · unfold inSpan at hL1
        have hP1 : (rAcc + ABI.accLamportsOffset).toNat = rAcc.toNat + 72 := by
          rw [u64_add_toNat_noWrap (by omega), h72]
        omega
      · unfold inSpan at hD1
        have hP1 : (rAcc + ABI.accDataLenOffset).toNat = rAcc.toNat + 80 := by
          rw [u64_add_toNat_noWrap (by omega), h80]
        omega
      · unfold inSpanNat at hDa1
        omega)
    exact hEq.trans hPidEq0
  have hPayLPost : post.readU64 (pAcc + ABI.accLamportsOffset) =
      s0.readU64 (pAcc + ABI.accLamportsOffset) - lamports := by
    have hEq : post.readU64 (pAcc + ABI.accLamportsOffset) = sTop.readU64 (pAcc + ABI.accLamportsOffset) := by
      apply readU64_eq_of_memEqRange (by
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        rw [u64_add_toNat_noWrap (by omega), h72]
        omega)
      intro x hx
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hP0 : (pAcc + ABI.accLamportsOffset).toNat = pAcc.toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      have hP1D : (rAcc + ABI.accDataLenOffset).toNat = rAcc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      have hDP1 : (AccountView.dataPtr rAcc).toNat = rAcc.toNat + 88 :=
        dataPtr_toNat_eq pid S.bounds (j := 1) (by simp)
          (nonDup_of_local S (j := 1) (by simp))
      have hOP1 : (AccountView.ownerPtr rAcc).toNat = rAcc.toNat + 40 := by
        unfold AccountView.ownerPtr
        rw [u64_add_toNat_noWrap (by omega), h40]
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      unfold inSpan at hx
      rw [hP0, h8] at hx
      rcases hP01Disj with hlt | hgt
      · refine (hMemAs x (by
          rintro (hSt | hO)
          · omega
          · unfold inSpanNat at hO
            rw [hOP1] at hO
            omega)).trans (hMemAl x (by
          rintro (hSt | hD | hDa)
          · omega
          · unfold inSpan at hD
            rw [hP1D, h8] at hD
            omega
          · unfold inSpanNat at hDa
            rw [hDP1] at hDa
            omega))
      · refine (hMemAs x (by
          rintro (hSt | hO)
          · omega
          · unfold inSpanNat at hO
            rw [hOP1] at hO
            omega)).trans (hMemAl x (by
          rintro (hSt | hD | hDa)
          · omega
          · unfold inSpan at hD
            rw [hP1D, h8] at hD
            omega
          · unfold inSpanNat at hDa
            rw [hDP1] at hDa
            omega))
    exact hEq.trans hPayLT
  have hRecLPost : post.readU64 (rAcc + ABI.accLamportsOffset) =
      s0.readU64 (rAcc + ABI.accLamportsOffset) + lamports := by
    have hEq : post.readU64 (rAcc + ABI.accLamportsOffset) = sTop.readU64 (rAcc + ABI.accLamportsOffset) := by
      apply readU64_eq_of_memEqRange (by
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        rw [u64_add_toNat_noWrap (by omega), h72]
        omega)
      intro x hx
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hP1L : (rAcc + ABI.accLamportsOffset).toNat = rAcc.toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      have hP1D : (rAcc + ABI.accDataLenOffset).toNat = rAcc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      have hDP1 : (AccountView.dataPtr rAcc).toNat = rAcc.toNat + 88 :=
        dataPtr_toNat_eq pid S.bounds (j := 1) (by simp)
          (nonDup_of_local S (j := 1) (by simp))
      have hOP1 : (AccountView.ownerPtr rAcc).toNat = rAcc.toNat + 40 := by
        unfold AccountView.ownerPtr
        rw [u64_add_toNat_noWrap (by omega), h40]
      unfold inSpan at hx
      rw [hP1L, h8] at hx
      refine (hMemAs x (by
        rintro (hSt | hO)
        · omega
        · unfold inSpanNat at hO
          rw [hOP1] at hO
          omega)).trans (hMemAl x (by
        rintro (hSt | hD | hDa)
        · omega
        · unfold inSpan at hD
          rw [hP1D, h8] at hD
          omega
        · unfold inSpanNat at hDa
          rw [hDP1] at hDa
          omega))
    exact hEq.trans hRecLT
  have hDataLenPost : post.readU64 (rAcc + ABI.accDataLenOffset) = recSize := by
    have hEq : post.readU64 (rAcc + ABI.accDataLenOffset) = sAlloc.readU64 (rAcc + ABI.accDataLenOffset) := by
      apply readU64_eq_of_memEqRange (by
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega), h80]
        omega)
      intro x hx
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hP1D : (rAcc + ABI.accDataLenOffset).toNat = rAcc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      have hOP1 : (AccountView.ownerPtr rAcc).toNat = rAcc.toNat + 40 := by
        unfold AccountView.ownerPtr
        rw [u64_add_toNat_noWrap (by omega), h40]
      unfold inSpan at hx
      rw [hP1D, h8] at hx
      exact hMemAs x (by
        rintro (hSt | hO)
        · omega
        · unfold inSpanNat at hO
          rw [hOP1] at hO
          omega)
    exact hEq.trans hDataLenAl
  have hRecZeroPost : ∀ x, inSpanNat (AccountView.dataPtr rAcc) recSize.toNat x → post.mem x = 0 := by
    intro x hx
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hDP1 : (AccountView.dataPtr rAcc).toNat = rAcc.toNat + 88 :=
      dataPtr_toNat_eq pid S.bounds (j := 1) (by simp)
        (nonDup_of_local S (j := 1) (by simp))
    have hOP1 : (AccountView.ownerPtr rAcc).toNat = rAcc.toNat + 40 := by
      unfold AccountView.ownerPtr
      rw [u64_add_toNat_noWrap (by omega), h40]
    refine (hMemAs x (by
      have hx1 := hx.1
      rw [hDP1] at hx1
      rintro (hSt | hO)
      · omega
      · have hO2 := hO.2
        rw [hOP1] at hO2
        omega)).trans (hRecZeroAl x hx)
  exact ⟨hKindLe, hSysKey, fun h => ⟨(hPayAuth h).1, (hPayAuth h).2.1⟩, hRecWrS0, hBal, hNoOv,
    hPayLPost, hRecLPost, hDataLenPost, hOwnPost.trans hOwnPid,
    fun h => (hPayAuth h).2.2, hRecPreLen0', hRecZeroPost, hMemAll⟩

/-! ### 5. Lift to `Chain` (`commitTx`) -/

theorem op5_default_custody_proved :
    ∀ c pid payer record sysProg rest sg ix,
      let ms := payer :: record :: sysProg :: rest
      LocalTxSetup c ms sg ix pid → IncLive c ms → 74 ≤ ix.size → byteArrayRead ix 0 = 5 →
      incOk c pid ms sg ix = true →
      let kind := byteArrayRead ix 1
      let lamports := byteArrayReadU64 ix 2
      let recSize := if kind = 0 then EpochPool.size else if kind = 1 then ReceiptCheckpoint.size
        else if kind = 2 then AppliedProposal.size else IncentiveTarget.size
      let c' := runInc c pid ms sg ix
      kind.toNat ≤ 3 ∧ sysProg.key = systemProgId ∧
      (0 < lamports.toNat → payer.key ∈ sg) ∧
      (c'.acctOrEmpty payer.key).lamports.toNat + lamports.toNat =
        (c.acctOrEmpty payer.key).lamports.toNat ∧
      (c'.acctOrEmpty record.key).lamports.toNat =
        (c.acctOrEmpty record.key).lamports.toNat + lamports.toNat ∧
      (0 < (c.acctOrEmpty record.key).lamports.toNat + lamports.toNat →
        (c'.acctOrEmpty record.key).owner = pid ∧
        (c'.acctOrEmpty record.key).data.size = recSize.toNat) ∧
      (∀ k, k ≠ payer.key → k ≠ record.key → c'.accts k = c.accts k) := by
  intro c pid payer record sysProg rest sg ix ms S hLive hLen hTag hOk
  dsimp only
  let kind := byteArrayRead ix 1
  let lamports := byteArrayReadU64 ix 2
  let recSize := if kind = 0 then EpochPool.size else if kind = 1 then ReceiptCheckpoint.size
    else if kind = 2 then AppliedProposal.size else IncentiveTarget.size
  let c' := runInc c pid ms sg ix
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleAllocRecord ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 5) (opcodeInput_of_bounds S.bounds 5 (by omega) hTag)).symm.trans hDisp
  obtain ⟨hKindLe, hSysKey, hPayAuth, hRecWr, hBal, hNoOv, hPayL, hRecL, hRecDL, hRecOwn,
    _, _, _, hMemAll⟩ := op5_default_custody_core S hLen hRun
  have hRecSizeLe : recSize.toNat ≤ 160 := by
    dsimp only [recSize]
    split
    · decide
    · split
      · decide
      · split
        · decide
        · decide
  have hPayL0 := (serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
    (nonDup_of_local S (j := 0) (by simp [ms]))).2.2.2.2.2.1
  have hRecL0 := (serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
    (nonDup_of_local S (j := 1) (by simp [ms]))).2.2.2.2.2.1
  simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hPayL0 hRecL0
  rw [hPayL0] at hBal hPayL
  rw [hRecL0] at hNoOv hRecL
  have hMemFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < ms.length),
        ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = false →
        (ms[i]'hi).key = payer.key ∨ (ms[i]'hi).key = record.key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)
            (c.acctOrEmpty (ms[i]'hi).key).data.size x) →
      post.mem x = (serializeTx c ms sg ix pid).mem x := by
    intro x hx hNotIn
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hIPay := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
      (nonDup_of_local S (j := 0) (by simp [ms]))
    have hIRec := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp [ms]))
    have hP0Lo := hIPay.1
    have hP0Hi := hIPay.2.1
    have hP1Lo := hIRec.1
    have hP1Hi := hIRec.2.1
    have hNot0 := hNotIn 0 (by simp [ms]) (nonDup_of_local S (j := 0) (by simp [ms])) (Or.inl rfl)
    have hNot1 := hNotIn 1 (by simp [ms]) (nonDup_of_local S (j := 1) (by simp [ms])) (Or.inr rfl)
    simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hNot0 hNot1 hP0Hi hP1Hi
    apply hMemAll x
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hDP1 := dataPtr_toNat_eq pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp [ms]))
    have hOP1 : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat + 40 := by
      unfold AccountView.ownerPtr
      rw [u64_add_toNat_noWrap (by omega), h40]
    dsimp only [ms, recSize, kind] at hRecSizeLe hNot0 hNot1 hP0Lo hP0Hi hP1Lo hP1Hi hDP1 hOP1 ⊢
    rintro (hSt | ⟨_, hL0⟩ | hL1 | hD1 | hDa1 | hO1)
    · omega
    · apply hNot0
      unfold inSlotFull inSpanNat
      unfold inSpan at hL0
      have hP0 : (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 0 +
          ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 0).toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      rw [hP0, h8] at hL0
      exact ⟨by omega, by omega⟩
    · apply hNot1
      unfold inSlotFull inSpanNat
      unfold inSpan at hL1
      have hP1 : (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1 +
          ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1).toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      rw [hP1, h8] at hL1
      exact ⟨by omega, by omega⟩
    · apply hNot1
      unfold inSlotFull inSpanNat
      unfold inSpan at hD1
      have hP1 : (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1 +
          ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      rw [hP1, h8] at hD1
      exact ⟨by omega, by omega⟩
    · apply hNot1
      unfold inSlotFull inSpanNat
      unfold inSpanNat at hDa1
      rw [hDP1] at hDa1
      exact ⟨by omega, by omega⟩
    · apply hNot1
      unfold inSlotFull inSpanNat
      unfold inSpanNat at hO1
      rw [hOP1] at hO1
      exact ⟨by omega, by omega⟩
  have hcEq : runInc c pid ms sg ix = commitTx c ms sg post := runInc_of_ok hDisp
  rw [hcEq]
  refine ⟨hKindLe, hSysKey, fun hPos => (hPayAuth hPos).1, ?_, ?_, ?_, ?_⟩
  · by_cases hWr0 : metaIsWritable ms payer.key = true
    · have hWL := commitTx_acctOrEmpty_writable_lamports c ms sg post hWr0
        (j := 0) (by simp [ms]) rfl (nonDup_of_local S (j := 0) (by simp [ms]))
      rw [hWL, hPayL, MathAuto.toNat_sub_eq hBal]
      omega
    · have hNotPos : ¬ (0 < lamports.toNat) := fun hPos => hWr0 (hPayAuth hPos).2
      have hZ : lamports.toNat = 0 := by omega
      have hRO : metaIsWritable ms payer.key = false := by
        cases hW : metaIsWritable ms payer.key
        · rfl
        · exact absurd hW hWr0
      have hAccEq : (commitTx c ms sg post).accts payer.key = c.accts payer.key :=
        commitTx_readOnly_eq c ms sg post hRO
      rw [Chain.acctOrEmpty, hAccEq, hZ, Nat.add_zero]
      rfl
  · have hWL := commitTx_acctOrEmpty_writable_lamports c ms sg post hRecWr
      (j := 1) (by simp [ms]) rfl (nonDup_of_local S (j := 1) (by simp [ms]))
    rw [hWL, hRecL, MathAuto.toNat_add_eq hNoOv]
  · intro hAlive
    have hNe0 : post.readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accLamportsOffset) ≠ 0 := by
      rw [hRecL]
      intro hEq
      have h1 := congrArg UInt64.toNat hEq
      rw [MathAuto.toNat_add_eq hNoOv] at h1
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega
    have hLiveR := commitTx_slot_live c ms sg post hRecWr
      (j := 1) (by simp [ms]) rfl (nonDup_of_local S (j := 1) (by simp [ms])) hNe0
    rw [Chain.acctOrEmpty, hLiveR]
    simp only [readChainAcctFromSlot]
    refine ⟨hRecOwn, ?_⟩
    rw [hRecDL]
    exact readByteArray_size post _ _
  · intro k hkP hkR
    exact commitTx_frame_full (DirtyKeys := fun k => k = payer.key ∨ k = record.key)
      S.bounds hLive hMemFrame (fun h => h.elim hkP hkR)

theorem op5_unsigned_funded_rejects_proved :
    ∀ c pid payer record sysProg rest sg ix,
      let ms := payer :: record :: sysProg :: rest
      LocalTxSetup c ms sg ix pid → 74 ≤ ix.size → byteArrayRead ix 0 = 5 →
      0 < (byteArrayReadU64 ix 2).toNat → payer.key ∉ sg → incRejects c pid ms sg ix := by
  intro c pid payer record sysProg rest sg ix ms S hLen hTag hPos hNoSg
  apply incRejects_of_not_ok
  intro post hDisp
  have hRun : handleAllocRecord ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 5) (opcodeInput_of_bounds S.bounds 5 (by omega) hTag)).symm.trans hDisp
  obtain ⟨_, _, hPayAuth, _⟩ := op5_default_custody_core S hLen hRun
  exact hNoSg (hPayAuth hPos).1

theorem op5_epoch_inv_facts {c : Chain} {pid : Pubkey} {payer record sysProg : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c (payer :: record :: sysProg :: rest) sg ix pid)
    (hLive : IncLive c (payer :: record :: sysProg :: rest))
    (hLen : 74 ≤ ix.size) (hTag : byteArrayRead ix 0 = 5)
    (hOk : incOk c pid (payer :: record :: sysProg :: rest) sg ix = true) :
    let ms := payer :: record :: sysProg :: rest
    let c' := runInc c pid ms sg ix
    let lamports := byteArrayReadU64 ix 2
    (0 < lamports.toNat → (c.acctOrEmpty payer.key).data.size = 0) ∧
    (lamports = 0 → c'.accts payer.key = c.accts payer.key) ∧
    (c.acctOrEmpty record.key).data.size = 0 ∧
    byteArrayReadU32 (c'.acctOrEmpty record.key).data 0 = 0 ∧
    (∀ k, k ≠ payer.key → k ≠ record.key → c'.accts k = c.accts k) := by
  let ms := payer :: record :: sysProg :: rest
  have hCust := op5_default_custody_proved c pid payer record sysProg rest sg ix S hLive hLen hTag hOk
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleAllocRecord ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 5) (opcodeInput_of_bounds S.bounds 5 (by omega) hTag)).symm.trans hDisp
  obtain ⟨_, _, _, hRecWr, _, _, _, _, hRecDL, _, hPayDL0, hRecDL0, hRecZero, hMemAll⟩ :=
    op5_default_custody_core S hLen hRun
  have hS0Len0 := slot_dataLen_toNat S (j := 0) (by simp)
  have hS0Len1 := slot_dataLen_toNat S (j := 1) (by simp)
  have hRunEq : runInc c pid ms sg ix = commitTx c ms sg post := by
    unfold runInc executeChainTxn
    change (match Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
      | .ok () post' => commitTx c ms sg post'
      | .err _ _ => c) = commitTx c ms sg post
    rw [hDisp]
  refine ⟨fun hPos => ?_, fun hZ => ?_, ?_, ?_, hCust.2.2.2.2.2.2⟩
  · have h := congrArg UInt64.toNat (hPayDL0 hPos)
    dsimp only [ms, List.getElem_cons_zero] at hS0Len0
    rw [hS0Len0] at h
    exact h
  · change (runInc c pid ms sg ix).accts payer.key = c.accts payer.key
    rw [hRunEq]
    have hPayNeRec : payer.key ≠ record.key := by
      have hNd := S.keys
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hNd
      exact fun hEq => hNd.1 (Or.inl hEq)
    have hMemFrame0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        (∀ (i : Nat) (hi : i < ms.length),
          ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = false →
          (ms[i]'hi).key = record.key →
          ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)
              (c.acctOrEmpty (ms[i]'hi).key).data.size x) →
        post.mem x = (serializeTx c ms sg ix pid).mem x := by
      intro x hx hNotIn
      have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have hIRec := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
        (nonDup_of_local S (j := 1) (by simp))
      have hP1Lo := hIRec.1
      have hP1Hi := hIRec.2.1
      have hNot1 := hNotIn 1 (by simp [ms]) (nonDup_of_local S (j := 1) (by simp)) rfl
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hNot1 hP1Hi
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hDP1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat + 88 :=
        dataPtr_toNat_eq pid S.bounds (j := 1) (by simp)
          (nonDup_of_local S (j := 1) (by simp))
      have hOP1 : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat + 40 := by
        unfold AccountView.ownerPtr
        rw [u64_add_toNat_noWrap (by omega), h40]
      have hRecSizeLe : (if byteArrayRead ix 1 = 0 then EpochPool.size
          else if byteArrayRead ix 1 = 1 then ReceiptCheckpoint.size
          else if byteArrayRead ix 1 = 2 then AppliedProposal.size
          else IncentiveTarget.size).toNat ≤ 160 := by
        split
        · decide
        · split
          · decide
          · split
            · decide
            · decide
      apply hMemAll x
      dsimp only [ms] at hNot1 hP1Lo hP1Hi hDP1 hOP1
      rintro (hSt | ⟨hPosL, _⟩ | hL1 | hD1 | hDa1 | hO1)
      · omega
      · rw [hZ] at hPosL
        exact Nat.lt_irrefl 0 hPosL
      · unfold inSpan at hL1
        have hP1L : (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1 +
            ABI.accLamportsOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1).toNat + 72 := by
          rw [u64_add_toNat_noWrap (by omega), h72]
        exact hNot1 ⟨by omega, by omega⟩
      · unfold inSpan at hD1
        have hP1D : (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1 +
            ABI.accDataLenOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c (payer :: record :: sysProg :: rest) sg) 1).toNat + 80 := by
          rw [u64_add_toNat_noWrap (by omega), h80]
        exact hNot1 ⟨by omega, by omega⟩
      · have h1 := hDa1.1
        have h2 := hDa1.2
        exact hNot1 ⟨by omega, by omega⟩
      · have h1 := hO1.1
        have h2 := hO1.2
        exact hNot1 ⟨by omega, by omega⟩
    exact commitTx_frame_full (DirtyKeys := fun k => k = record.key)
      S.bounds hLive hMemFrame0 hPayNeRec
  · have h := congrArg UInt64.toNat hRecDL0
    dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hS0Len1
    rw [hS0Len1] at h
    exact h
  · change byteArrayReadU32 ((runInc c pid ms sg ix).acctOrEmpty record.key).data 0 = 0
    rw [hRunEq]
    by_cases hAlive : post.readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accLamportsOffset) = 0
    · have hDead := commitTx_slot_reaped c ms sg post hRecWr (j := 1) (by simp [ms]) rfl
        (nonDup_of_local S (j := 1) (by simp)) hAlive
      unfold Chain.acctOrEmpty
      rw [hDead]
      change byteArrayReadU32 ByteArray.empty 0 = 0
      decide
    · have hL := commitTx_slot_live c ms sg post hRecWr (j := 1) (by simp [ms]) rfl
        (nonDup_of_local S (j := 1) (by simp)) hAlive
      unfold Chain.acctOrEmpty
      rw [hL]
      simp only [readChainAcctFromSlot]
      have hRecDL' : post.readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accDataLenOffset) =
          if byteArrayRead ix 1 = 0 then EpochPool.size
          else if byteArrayRead ix 1 = 1 then ReceiptCheckpoint.size
          else if byteArrayRead ix 1 = 2 then AppliedProposal.size
          else IncentiveTarget.size := hRecDL
      rw [hRecDL']
      have hRecSizeGe4 : 4 ≤ (if byteArrayRead ix 1 = 0 then EpochPool.size
          else if byteArrayRead ix 1 = 1 then ReceiptCheckpoint.size
          else if byteArrayRead ix 1 = 2 then AppliedProposal.size
          else IncentiveTarget.size).toNat := by
        split
        · decide
        · split
          · decide
          · split
            · decide
            · decide
      have hI1 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
        (nonDup_of_local S (j := 1) (by simp))
      have h1_1 := hI1.1
      have h2_1 := hI1.2.1
      have hDP1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat + 88 :=
        dataPtr_toNat_eq pid S.bounds (j := 1) (by simp)
          (nonDup_of_local S (j := 1) (by simp))
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hByte0 (k : Nat) (hk : k < 4) :
          byteArrayRead (readByteArray post
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
            (if byteArrayRead ix 1 = 0 then EpochPool.size
             else if byteArrayRead ix 1 = 1 then ReceiptCheckpoint.size
             else if byteArrayRead ix 1 = 2 then AppliedProposal.size
             else IncentiveTarget.size).toNat) k = 0 := by
        rw [byteArrayRead_readByteArray _ _ _ _ (by omega)]
        apply hRecZero
        unfold inSpanNat
        have hK : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) +
            UInt64.ofNat k).toNat =
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)).toNat + k := by
          rw [u64_add_toNat_noWrap (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        dsimp only [ms] at h1_1 h2_1 hDP1 hK ⊢
        omega
      unfold byteArrayReadU32
      rw [hByte0 0 (by decide), hByte0 1 (by decide), hByte0 2 (by decide), hByte0 3 (by decide)]
      rfl

end Percolator.Incentives.Proofs
