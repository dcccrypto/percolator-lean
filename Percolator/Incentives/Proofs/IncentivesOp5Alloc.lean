import Percolator.Incentives.Proofs.IncentivesAdminNV
import Percolator.Incentives.Proofs.IncentivesCpiFwdHelpers

/-!
# Percolator.Incentives.Proofs.IncentivesOp5Alloc

Constructive prefix unpack `allocRecPrefix_spec` for `Op5AllocRecordNV`:
peels `allocRecPrefix` -> `allocPrefix` -> `derivePda` -> `tryFindProgramAddress`
over a generic state `s` (`derivePda_unpack`) so kernel checking never unfolds `serializeTx`.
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

abbrev op5Ms (payer record : Pubkey) : List TxAccMeta :=
  [⟨payer, true⟩, ⟨record, true⟩, ⟨systemProgId, false⟩]

private theorem writeBytes_meta (s : SvmState) (p : Ptr) (bs : List UInt8) :
    let t := s.writeBytes p bs
    CfgKept s t ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
    t.callerProgramId = s.callerProgramId ∧ t.txDataAllocated = s.txDataAllocated ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    t.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
    t.cpiTrace = s.cpiTrace ∧ t.slot = s.slot := by
  induction bs generalizing s p with
  | nil => exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons b rest ih =>
    have h := ih (s.writeU8 p b) (p + 1)
    exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

private theorem tryFind_unpack {a b pid d e : UInt64} {s t : SvmState}
    (h : tryFindProgramAddress a b pid d e s = .ok 0 t) :
    ∃ seeds digest bump,
      decodeSignerSeedGroup s.mem a b.toNat = some seeds ∧
      tryFindPda seeds (s.readBytes pid 32) = some (digest, bump) ∧
      t = (s.writeU8 e bump).writeBytes d digest := by
  simp only [tryFindProgramAddress, sysTryFindProgramAddress, tryFindPdaDecoded,
    applyPdaResult.eq_def] at h
  repeat' split at h
  all_goals cases h
  rename_i _ _ seeds hDec _ _ digest bump hFind _
  exact ⟨seeds, digest, bump, hDec, hFind, rfl⟩

private theorem derivePda_unpack {s mid : SvmState} {tag : UInt32} {k1 k2 pidPtr buf : Ptr}
    (hSp : s.stackSp = STACK_MEM_HI)
    (hK1Lo : STACK_MEM_HI.toNat ≤ k1.toNat) (hK1NW : k1.toNat + 32 < 2 ^ 64)
    (hK2Lo : STACK_MEM_HI.toNat ≤ k2.toNat) (hK2NW : k2.toNat + 32 < 2 ^ 64)
    (hPidLo : STACK_MEM_HI.toNat ≤ pidPtr.toNat) (hPidNW : pidPtr.toNat + 32 < 2 ^ 64)
    (hDer : derivePda tag k1 k2 32 pidPtr s = .ok buf mid) :
    buf = s.stackSp - 104 ∧ mid.stackSp = buf ∧ CfgKept s mid ∧
    mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
    mid.txDataAllocated = s.txDataAllocated ∧
    mid.callerSlotPrivileges = s.callerSlotPrivileges ∧
    mid.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
    mid.cpiTrace = s.cpiTrace ∧ mid.slot = s.slot ∧
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mid.mem x = s.mem x) ∧
    ∃ seeds,
      pdaDerive seeds (memReadBytes s.mem pidPtr 32) = memReadBytes mid.mem (buf + 72) 32 ∧
      Ed25519.isOffCurveBytes (pdaDerive seeds (memReadBytes s.mem pidPtr 32)) = true ∧
      ∀ m, (∀ x, inSpanNat buf 72 x → m x = mid.mem x) →
        (∀ x, inSpanNat k1 32 x → m x = s.mem x) →
        (∀ x, inSpanNat k2 32 x → m x = s.mem x) →
        decodeSignerSeedGroup m (buf + 8) 4 = some seeds := by
  unfold derivePda at hDer
  simp only [bind_ok_iff, require_ok_iff, pure_ok_iff,
    storeU32, storeU64, rawStoreU32_ok_iff, rawStoreU64_ok_iff] at hDer
  obtain ⟨b0, t0, hAlloc0,
    _, t1, hW1, _, t2, hW2, _, t3, hW3, _, t4, hW4, _, t5, hW5,
    _, t6, hW6, _, t7, hW7, _, t8, hW8, _, t9, hW9,
    rc, t10', hTry, _, t10, ⟨hRc0, rfl⟩, hBEq, hMEq⟩ := hDer
  have hRcZ : rc = 0 := by simpa using hRc0
  subst hRcZ
  have hStackBig : 512 ≤ STACK_MEM_HI.toNat := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hAlign104 : ((104 + 7 : UInt64) &&& 0xfffffffffffffff8) = 104 := by decide
  have ⟨hb0, ht0⟩ : b0 = s.stackSp - 104 ∧ t0 = { s with stackSp := b0 } := by
    unfold stackAlloc rawStackAlloc at hAlloc0
    rw [hAlign104] at hAlloc0
    cases hAlloc0
    exact ⟨rfl, rfl⟩
  have hb0Nat : b0.toNat = STACK_MEM_HI.toNat - 104 := by
    rw [hb0, hSp]
    exact u64_sub_toNat_noWrap (by omega)
  have hlt := STACK_MEM_HI.toNat_lt
  have hDstNW : (b0 + 72).toNat + 32 ≤ 2 ^ 64 := by
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), h72]
    omega
  have hW9' : t9 = (((((((((t0.writeU32 (b0 + 0) tag).writeU64 (b0 + 8) b0).writeU64
      (b0 + 16) 4).writeU64 (b0 + 24) k1).writeU64 (b0 + 32) 32).writeU64
      (b0 + 40) k2).writeU64 (b0 + 48) 32).writeU64 (b0 + 56) (b0 + 4)).writeU64
      (b0 + 64) 1) := by
    subst hW9 hW8 hW7 hW6 hW5 hW4 hW3 hW2 hW1
    rfl
  have hTryMem := WritesWithin.tryFindProgramAddress (b0 + 8) 3 pidPtr (b0 + 72) (b0 + 4) hDstNW
    t9 0 t10 hTry
  have hT9Above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t9.mem x = s.mem x := by
    intro x hx
    rw [hW9']
    have hNot (off : UInt64) (ho : off.toNat ≤ 64) : ¬ inSpan (b0 + off) 8 x := fun hIn => by
      unfold inSpan at hIn
      have hO : (b0 + off).toNat = b0.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega
    have hNW (off : UInt64) (ho : off.toNat ≤ 64) : (b0 + off).toNat + 8 ≤ 2 ^ 64 := by
      have hO : (b0 + off).toNat = b0.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      omega
    have hNot4 : ¬ inSpan (b0 + 0) 4 x := fun hIn => by
      unfold inSpan at hIn
      have h4 : (4 : UInt64).toNat = 4 := rfl
      rw [u64_add_0] at hIn
      omega
    have hNW0 : (b0 + 0).toNat + 4 ≤ 2 ^ 64 := by
      rw [u64_add_0]
      omega
    rw [mem_writeU64_outside_span _ _ _ _ (hNW 64 (by decide)) (hNot 64 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hNW 56 (by decide)) (hNot 56 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hNW 48 (by decide)) (hNot 48 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hNW 40 (by decide)) (hNot 40 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hNW 32 (by decide)) (hNot 32 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hNW 24 (by decide)) (hNot 24 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hNW 16 (by decide)) (hNot 16 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hNW 8 (by decide)) (hNot 8 (by decide)),
      mem_writeU32_outside _ _ _ _ hNW0 hNot4, ht0]
  have hT10Above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t10.mem x = s.mem x := by
    intro x hx
    have hOut : ¬ (inSpan (b0 + 72) 32 x ∨ inSpan (b0 + 4) 1 x) := by
      rintro (hA | hB)
      · unfold inSpan at hA
        have h72 : (72 : UInt64).toNat = 72 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hO : (b0 + 72).toNat = b0.toNat + 72 := u64_add_toNat_noWrap (by omega)
        omega
      · unfold inSpan at hB
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hO : (b0 + 4).toNat = b0.toNat + 4 := u64_add_toNat_noWrap (by omega)
        omega
    exact (hTryMem x hOut).trans (hT9Above x hx)
  obtain ⟨seeds3, digest, bump, hDec3, hFindPda, hT10Eq⟩ := tryFind_unpack hTry
  obtain ⟨_, _, hDerDig, hDigLen, hOffDig, _⟩ := tryFindPda_some_spec seeds3 _ hFindPda
  have hT9Cfg : CfgKept s t9 ∧ t9.stackSp = b0 ∧ t9.cpiHandler = s.cpiHandler ∧
      t9.callerProgramId = s.callerProgramId ∧ t9.txDataAllocated = s.txDataAllocated ∧
      t9.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t9.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
      t9.cpiTrace = s.cpiTrace ∧ t9.slot = s.slot := by
    rw [hW9', ht0]
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hT10Meta : CfgKept t9 t10 ∧ t10.stackSp = t9.stackSp ∧ t10.cpiHandler = t9.cpiHandler ∧
      t10.callerProgramId = t9.callerProgramId ∧ t10.txDataAllocated = t9.txDataAllocated ∧
      t10.callerSlotPrivileges = t9.callerSlotPrivileges ∧
      t10.callerSlotOrigDataLens = t9.callerSlotOrigDataLens ∧
      t10.cpiTrace = t9.cpiTrace ∧ t10.slot = t9.slot := by
    rw [hT10Eq]
    exact writeBytes_meta (t9.writeU8 (b0 + 4) bump) (b0 + 72) digest
  have hT10At4 : t10.mem (b0 + 4) = bump := by
    rw [hT10Eq]
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hO72 : (b0 + 72).toNat = b0.toNat + 72 := u64_add_toNat_noWrap (by omega)
    have hO4 : (b0 + 4).toNat = b0.toNat + 4 := u64_add_toNat_noWrap (by omega)
    have h1 := SvmState.writeBytes_mem_outside (t9.writeU8 (b0 + 4) bump) (b0 + 72) digest (b0 + 4)
      (hDigLen ▸ hDstNW) (Or.inl (by omega))
    exact h1.trans (by simp [SvmState.writeU8])
  have hT10At72 : memReadBytes t10.mem (b0 + 72) 32 = digest := by
    rw [hT10Eq]
    have h := SvmState.readBytes_writeBytes_same (t9.writeU8 (b0 + 4) bump) (b0 + 72) digest
      (hDigLen ▸ hDstNW)
    change ((t9.writeU8 (b0 + 4) bump).writeBytes (b0 + 72) digest).readBytes (b0 + 72) 32 = digest
    rw [← hDigLen]
    exact h
  have hPidEq : t9.readBytes pidPtr 32 = memReadBytes s.mem pidPtr 32 :=
    memReadBytes_eq_of_span pidPtr 32 hPidNW fun x hx => by
      unfold inSpanNat at hx
      exact hT9Above x (by omega)
  rw [hPidEq] at hDerDig
  have hSeeds4Eq : ∀ m, (∀ x, inSpanNat b0 72 x → m x = t10.mem x) →
      (∀ x, inSpanNat k1 32 x → m x = s.mem x) →
      (∀ x, inSpanNat k2 32 x → m x = s.mem x) →
      decodeSignerSeedGroup m (b0 + 8) 4 = some (seeds3 ++ [bump]) := by
    intro m hmBuf hmK1 hmK2
    have hT10EqT9 (x : Ptr) (hx : inSpanNat b0 72 x) (hNe4 : x ≠ b0 + 4) :
        t10.mem x = t9.mem x := by
      apply hTryMem x
      rintro (hA | hB)
      · unfold inSpan at hA
        unfold inSpanNat at hx
        have h72 : (72 : UInt64).toNat = 72 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hO : (b0 + 72).toNat = b0.toNat + 72 := u64_add_toNat_noWrap (by omega)
        omega
      · unfold inSpan at hB
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hO : (b0 + 4).toNat = b0.toNat + 4 := u64_add_toNat_noWrap (by omega)
        exact hNe4 (UInt64.toNat_inj.mp (by omega))
    have hRead64 (off : UInt64) (hLo : 8 ≤ off.toNat) (hHi : off.toNat + 8 ≤ 72) :
        memReadU64 m (b0 + off) = t9.readU64 (b0 + off) := by
      have hO : (b0 + off).toNat = b0.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      refine CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => ?_
      have hKVal : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hK : (b0 + off + UInt64.ofNat k).toNat = b0.toNat + off.toNat + k := by
        rw [u64_add_toNat_noWrap (by omega), hO, hKVal]
      have hIn : inSpanNat b0 72 (b0 + off + UInt64.ofNat k) := ⟨by omega, by omega⟩
      have hNe4 : b0 + off + UInt64.ofNat k ≠ b0 + 4 := fun hEq => by
        have hN := congrArg UInt64.toNat hEq
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have hO4 : (b0 + 4).toNat = b0.toNat + 4 := u64_add_toNat_noWrap (by omega)
        omega
      exact (hmBuf _ hIn).trans (hT10EqT9 _ hIn hNe4)
    have hDisj8 (off1 off2 : UInt64) (h1 : off1.toNat ≤ 64) (h2 : off2.toNat ≤ 64)
        (hSep : off1.toNat + 8 ≤ off2.toNat ∨ off2.toNat + 8 ≤ off1.toNat) :
        spansDisjoint (b0 + off1) 8 (b0 + off2) 8 := by
      have hO1 : (b0 + off1).toNat = b0.toNat + off1.toNat := u64_add_toNat_noWrap (by omega)
      have hO2 : (b0 + off2).toNat = b0.toNat + off2.toNat := u64_add_toNat_noWrap (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hSep with hA | hB
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hNW8 (off : UInt64) (ho : off.toNat ≤ 64) : (b0 + off).toNat + 8 ≤ 2 ^ 64 := by
      have hO : (b0 + off).toNat = b0.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      omega
    have hT9Fields : t9.readU64 (b0 + 8) = b0 ∧ t9.readU64 (b0 + 16) = 4 ∧
        t9.readU64 (b0 + 24) = k1 ∧ t9.readU64 (b0 + 32) = 32 ∧
        t9.readU64 (b0 + 40) = k2 ∧ t9.readU64 (b0 + 48) = 32 ∧
        t9.readU64 (b0 + 56) = b0 + 4 ∧ t9.readU64 (b0 + 64) = 1 := by
      rw [hW9']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (hNW8 64 (by decide)) (hNW8 8 (by decide))
            (hDisj8 64 8 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 56 (by decide)) (hNW8 8 (by decide))
            (hDisj8 56 8 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 48 (by decide)) (hNW8 8 (by decide))
            (hDisj8 48 8 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 40 (by decide)) (hNW8 8 (by decide))
            (hDisj8 40 8 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 32 (by decide)) (hNW8 8 (by decide))
            (hDisj8 32 8 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 24 (by decide)) (hNW8 8 (by decide))
            (hDisj8 24 8 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 16 (by decide)) (hNW8 8 (by decide))
            (hDisj8 16 8 (by decide) (by decide) (by decide)),
          readU64_writeU64_same']
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (hNW8 64 (by decide)) (hNW8 16 (by decide))
            (hDisj8 64 16 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 56 (by decide)) (hNW8 16 (by decide))
            (hDisj8 56 16 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 48 (by decide)) (hNW8 16 (by decide))
            (hDisj8 48 16 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 40 (by decide)) (hNW8 16 (by decide))
            (hDisj8 40 16 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 32 (by decide)) (hNW8 16 (by decide))
            (hDisj8 32 16 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 24 (by decide)) (hNW8 16 (by decide))
            (hDisj8 24 16 (by decide) (by decide) (by decide)),
          readU64_writeU64_same']
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (hNW8 64 (by decide)) (hNW8 24 (by decide))
            (hDisj8 64 24 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 56 (by decide)) (hNW8 24 (by decide))
            (hDisj8 56 24 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 48 (by decide)) (hNW8 24 (by decide))
            (hDisj8 48 24 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 40 (by decide)) (hNW8 24 (by decide))
            (hDisj8 40 24 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 32 (by decide)) (hNW8 24 (by decide))
            (hDisj8 32 24 (by decide) (by decide) (by decide)),
          readU64_writeU64_same']
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (hNW8 64 (by decide)) (hNW8 32 (by decide))
            (hDisj8 64 32 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 56 (by decide)) (hNW8 32 (by decide))
            (hDisj8 56 32 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 48 (by decide)) (hNW8 32 (by decide))
            (hDisj8 48 32 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 40 (by decide)) (hNW8 32 (by decide))
            (hDisj8 40 32 (by decide) (by decide) (by decide)),
          readU64_writeU64_same']
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (hNW8 64 (by decide)) (hNW8 40 (by decide))
            (hDisj8 64 40 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 56 (by decide)) (hNW8 40 (by decide))
            (hDisj8 56 40 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 48 (by decide)) (hNW8 40 (by decide))
            (hDisj8 48 40 (by decide) (by decide) (by decide)),
          readU64_writeU64_same']
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (hNW8 64 (by decide)) (hNW8 48 (by decide))
            (hDisj8 64 48 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hNW8 56 (by decide)) (hNW8 48 (by decide))
            (hDisj8 56 48 (by decide) (by decide) (by decide)),
          readU64_writeU64_same']
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (hNW8 64 (by decide)) (hNW8 56 (by decide))
            (hDisj8 64 56 (by decide) (by decide) (by decide)),
          readU64_writeU64_same']
      · exact readU64_writeU64_same' _ _ _
    have hM0 := (hRead64 8 (by decide) (by decide)).trans hT9Fields.1
    have hM1 := (hRead64 16 (by decide) (by decide)).trans hT9Fields.2.1
    have hM2 := (hRead64 24 (by decide) (by decide)).trans hT9Fields.2.2.1
    have hM3 := (hRead64 32 (by decide) (by decide)).trans hT9Fields.2.2.2.1
    have hM4 := (hRead64 40 (by decide) (by decide)).trans hT9Fields.2.2.2.2.1
    have hM5 := (hRead64 48 (by decide) (by decide)).trans hT9Fields.2.2.2.2.2.1
    have hM6 := (hRead64 56 (by decide) (by decide)).trans hT9Fields.2.2.2.2.2.2.1
    have hM7 := (hRead64 64 (by decide) (by decide)).trans hT9Fields.2.2.2.2.2.2.2
    have hDec3' := hDec3
    simp only [UInt64.reduceToNat, decodeSignerSeedGroup, u64_add_assoc, UInt64.reduceAdd,
      memReadU64_eq_readU64, hT9Fields.1, hT9Fields.2.1, hT9Fields.2.2.1, hT9Fields.2.2.2.1,
      hT9Fields.2.2.2.2.1, hT9Fields.2.2.2.2.2.1, List.append_nil] at hDec3'
    have hB0Eq : memReadBytes m b0 4 = memReadBytes t9.mem b0 4 := by
      refine memReadBytes_eq_of_span b0 4 (by omega) fun x hx => ?_
      unfold inSpanNat at hx
      have hIn : inSpanNat b0 72 x := ⟨hx.1, by omega⟩
      have hNe4 : x ≠ b0 + 4 := fun hEq => by
        have hN := congrArg UInt64.toNat hEq
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have hO4 : (b0 + 4).toNat = b0.toNat + 4 := u64_add_toNat_noWrap (by omega)
        omega
      exact (hmBuf x hIn).trans (hT10EqT9 x hIn hNe4)
    have hK1Eq : memReadBytes m k1 32 = memReadBytes t9.mem k1 32 := by
      refine memReadBytes_eq_of_span k1 32 hK1NW fun x hx => ?_
      have hHi : STACK_MEM_HI.toNat ≤ x.toNat := by
        unfold inSpanNat at hx
        omega
      exact (hmK1 x hx).trans (hT9Above x hHi).symm
    have hK2Eq : memReadBytes m k2 32 = memReadBytes t9.mem k2 32 := by
      refine memReadBytes_eq_of_span k2 32 hK2NW fun x hx => ?_
      have hHi : STACK_MEM_HI.toNat ≤ x.toNat := by
        unfold inSpanNat at hx
        omega
      exact (hmK2 x hx).trans (hT9Above x hHi).symm
    have hBumpM : m (b0 + 4) = bump := by
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have hO4 : (b0 + 4).toNat = b0.toNat + 4 := u64_add_toNat_noWrap (by omega)
      exact (hmBuf (b0 + 4) ⟨by omega, by omega⟩).trans hT10At4
    have h0Off : (0 : UInt64).toNat = 0 := rfl
    have hNzB0 : (b0 == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      have hN := congrArg UInt64.toNat h
      omega
    have hNzK1 : (k1 == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      have hN := congrArg UInt64.toNat h
      omega
    have hNzK2 : (k2 == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      have hN := congrArg UInt64.toNat h
      omega
    have hNzB4 : (b0 + 4 == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      have hN := congrArg UInt64.toNat h
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have hO4 : (b0 + 4).toNat = b0.toNat + 4 := u64_add_toNat_noWrap (by omega)
      omega
    have hL4 : decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false := by decide
    have hL32 : decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false := by decide
    have hL1 : decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false := by decide
    simp only [hNzB0, hNzK1, hNzK2, hL4, hL32, show ((4 : UInt64) != 0) = true by decide,
      show ((32 : UInt64) != 0) = true by decide, Bool.true_and, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] at hDec3'
    have hS3 : seeds3 = memReadBytes t9.mem b0 4 ++
        (memReadBytes t9.mem k1 32 ++ memReadBytes t9.mem k2 32) := by
      cases hDec3'
      rfl
    simp only [UInt64.reduceToNat, decodeSignerSeedGroup, u64_add_assoc, UInt64.reduceAdd,
      hM0, hM1, hM2, hM3, hM4, hM5, hM6, hM7, hNzB0, hNzK1, hNzK2, hNzB4,
      hL4, hL32, hL1, show ((4 : UInt64) != 0) = true by decide,
      show ((32 : UInt64) != 0) = true by decide, show ((1 : UInt64) != 0) = true by decide,
      Bool.true_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [hS3, hB0Eq, hK1Eq, hK2Eq]
    simp [memReadBytes, hBumpM]
  rw [hBEq, hMEq]
  refine ⟨hb0, hT10Meta.2.1.trans hT9Cfg.2.1,
    ⟨hT10Meta.1.1.trans hT9Cfg.1.1, hT10Meta.1.2.1.trans hT9Cfg.1.2.1,
     hT10Meta.1.2.2.trans hT9Cfg.1.2.2⟩,
    hT10Meta.2.2.1.trans hT9Cfg.2.2.1, hT10Meta.2.2.2.1.trans hT9Cfg.2.2.2.1,
    hT10Meta.2.2.2.2.1.trans hT9Cfg.2.2.2.2.1, hT10Meta.2.2.2.2.2.1.trans hT9Cfg.2.2.2.2.2.1,
    hT10Meta.2.2.2.2.2.2.1.trans hT9Cfg.2.2.2.2.2.2.1,
    hT10Meta.2.2.2.2.2.2.2.1.trans hT9Cfg.2.2.2.2.2.2.2.1,
    hT10Meta.2.2.2.2.2.2.2.2.trans hT9Cfg.2.2.2.2.2.2.2.2, hT10Above,
    seeds3 ++ [bump], ?_, ?_, hSeeds4Eq⟩
  · change Sha256.hash (seeds3 ++ [bump] ++ memReadBytes s.mem pidPtr 32 ++ pdaMarkerBytes) = _
    rw [← hDerDig, hT10At72]
  · change Ed25519.isOffCurveBytes (Sha256.hash (seeds3 ++ [bump] ++
      memReadBytes s.mem pidPtr 32 ++ pdaMarkerBytes)) = true
    rw [← hDerDig]
    exact hOffDig

theorem allocRecPrefix_spec {c : Chain} {pid payerKey recKey : Pubkey} {ix : ByteArray}
    {args : AccountView × AccountView × AccountView × Ptr × UInt64 × UInt64 × Ptr}
    {mid : SvmState} {lam : UInt64}
    (S : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ix pid)
    (hIxSz : ix.size = 74) (hKind : byteArrayRead ix 1 = 2) (hLam : byteArrayReadU64 ix 2 = lam)
    (hPre : allocRecPrefix ACC_MEM_LO
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ix pid) = .ok args mid) :
    let ms := op5Ms payerKey recKey
    let specs := txAccSpecs c ms [payerKey]
    let s0 := serializeTx c ms [payerKey] ix pid
    let buf := s0.stackSp - 104
    args = (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
      afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size,
      AppliedProposal.size, lam, buf) ∧
    mid.stackSp = buf ∧ CfgKept s0 mid ∧ mid.cpiHandler = defaultCpiHandler ∧
    mid.callerProgramId = s0.callerProgramId ∧ mid.txDataAllocated = 0 ∧
    mid.callerSlotPrivileges = s0.callerSlotPrivileges ∧
    mid.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
    mid.cpiTrace = [] ∧ mid.slot = s0.slot ∧
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mid.mem x = s0.mem x) ∧
    ∃ seeds,
      pdaDerive seeds s0.callerProgramId =
        memReadBytes s0.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) 32 ∧
      Ed25519.isOffCurveBytes (pdaDerive seeds s0.callerProgramId) = true ∧
      ∀ m, (∀ x, inSpanNat buf 72 x → m x = mid.mem x) →
        (∀ x, inSpanNat (afterAccsPtr ACC_MEM_LO specs + 8 + 10) 64 x → m x = s0.mem x) →
        decodeSignerSeedGroup m (buf + 8) 4 = some seeds := by
  let ms := op5Ms payerKey recKey
  let specs := txAccSpecs c ms [payerKey]
  let s0 := serializeTx c ms [payerKey] ix pid
  change allocRecPrefix ACC_MEM_LO s0 = .ok args mid at hPre
  unfold allocRecPrefix at hPre
  simp only [bind_ok_iff, require_ok_iff, pure_ok_iff, loadU8, loadU64, rawLoadU8_ok_iff,
    rawLoadU64_ok_iff] at hPre
  obtain ⟨⟨n, payer, ixS, progId⟩, s1, hParse, _, s2, ⟨_, rfl⟩,
    record, s3, hNC1, sysProg, s4, hNC2,
    _, s5, hND0, _, s6, hND1, _, s7, hND2,
    kind, s8, ⟨hKindR, rfl⟩, lamV, s9, ⟨hLamR, rfl⟩,
    _, s10, ⟨_, rfl⟩, buf, s11, hAllocPre, hArgsEq, hMidEq⟩ := hPre
  have hS2 : s2 = s0 := PureM.parseIxOnly ACC_MEM_LO _ _ _ hParse
  subst hS2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hParse
  have hS3 : s3 = s0 := PureM.nextCursor _ _ _ _ hNC1
  subst hS3
  have hR1 := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [op5Ms]) hNC1
  subst hR1
  have hS4 : s4 = s0 := PureM.nextCursor _ _ _ _ hNC2
  subst hS4
  have hR2 := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [op5Ms]) hNC2
  subst hR2
  have hS5 : s5 = s0 := PureM.requireNonDup _ _ _ _ _ hND0
  subst hS5
  have hS6 : s6 = s0 := PureM.requireNonDup _ _ _ _ _ hND1
  subst hS6
  have hS10 : s10 = s0 := PureM.requireNonDup _ _ _ _ _ hND2
  subst hS10
  have hv0 := S.bounds.valid_input pid
  have hKind2 : kind = 2 := by
    have h1 := serializeTx_ix_readU8 (progId := pid) S.bounds (s := s0) (fun _ _ => rfl) (off := 1)
      (by omega)
    exact hKindR.trans (h1.trans hKind)
  have hLamEq : lamV = lam := by
    have h2 := serializeTx_ix_readU64 (progId := pid) S.bounds (s := s0) (fun _ _ => rfl) (off := 2)
      (by omega)
    exact hLamR.trans (h2.trans hLam)
  subst hKind2
  subst hLamEq
  subst hMidEq
  simp only [show ((2 : UInt8) == 0) = false by decide,
    show ((2 : UInt8) == 1) = false by decide, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at hAllocPre hArgsEq
  unfold allocPrefix at hAllocPre
  simp only [bind_ok_iff, require_ok_iff, pure_ok_iff] at hAllocPre
  obtain ⟨_, s12, hSysChk, buf', s13, hDer, eqB, s14, hPkEq, _, s15, ⟨hEqTrue, rfl⟩,
    hBufEq, hS11Eq⟩ := hAllocPre
  have hS12 : s12 = s0 := by
    have hBind : (CPI.checkSystemProg (accPtr ACC_MEM_LO specs 2) >>= fun _ => Pure.pure ()) s0 =
        .ok () s12 := bind_unit_ok hSysChk rfl
    have h := (PeelFrameAuto.bind_checkSystemProg_ok hBind).2
    cases h
    rfl
  subst hS12
  have hPkSpec := (pubkeyEq_ok_iff _ _ _ _ _).mp hPkEq
  have hPkEqVal : readPubkey s13 (buf' + 72) =
      readPubkey s13 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) := by
    have h := hPkSpec.1
    rw [hEqTrue] at h
    exact of_decide_eq_true h.symm
  have hS15 : s15 = s13 := hPkSpec.2
  subst hS15
  subst hBufEq
  subst hS11Eq
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hEnd : (afterAccsPtr ACC_MEM_LO specs).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length := hv0.accPtr_toNat (Nat.le_refl _)
  have hFits : (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + ix.size + 32 < 2 ^ 64 := by
    have hNW := hv0.noWrap
    have hLe := accOffsetNat_le_total (k := specs.length) (accs := specs) (Nat.le_refl _)
    have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hIxN] at hNW
    dsimp only [specs, ms] at hLe hEnd ⊢
    omega
  have h18Off : (18 : UInt64).toNat = 18 := rfl
  have h50Off : (50 : UInt64).toNat = 50 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have hK1Nat : (afterAccsPtr ACC_MEM_LO specs + 8 + 10).toNat =
      (afterAccsPtr ACC_MEM_LO specs).toNat + 18 := by
    rw [u64_add_assoc, show (8 : UInt64) + 10 = 18 from rfl, u64_add_toNat_noWrap (by omega), h18Off]
  have hK2Nat : (afterAccsPtr ACC_MEM_LO specs + 8 + 42).toNat =
      (afterAccsPtr ACC_MEM_LO specs).toNat + 50 := by
    rw [u64_add_assoc, show (8 : UInt64) + 42 = 50 from rfl, u64_add_toNat_noWrap (by omega), h50Off]
  have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hPidNat : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat =
      (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + ix.size := by
    have hA8 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat =
        (afterAccsPtr ACC_MEM_LO specs).toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), h8Off]
    rw [u64_add_toNat_noWrap (by omega), hA8, hIxN]
  dsimp only [specs, ms] at hK1Nat hK2Nat hPidNat hEnd hFits
  obtain ⟨hBufEq', hMidSp, hMidCfg, hMidCpi, hMidCP, hMidTx, hMidPriv, hMidOrig, hMidTr, hMidSlot,
      hMidAbove, seeds, hPdaDig, hPdaOff, hSeedsDec⟩ :=
    derivePda_unpack (s := s0) rfl (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hDer
  have hPidBytes : memReadBytes s0.mem (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) 32 =
      s0.callerProgramId := by
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes S.progIdRead
  have hRecBytes : memReadBytes mid.mem (buf + 72) 32 =
      memReadBytes s0.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes, hPkEqVal, ← memReadBytes_32_eq_pubkeyToBytes]
    have h1Lt : 1 < ms.length := by simp [ms, op5Ms]
    have hI1 := serializeTx_slot_info c ms [payerKey] ix pid S.bounds (j := 1) h1Lt
      (nonDup_of_local S (j := 1) h1Lt)
    have h1_1 := hI1.1
    have h2_1 := hI1.2.1
    have hkp1 := keyPtr_toNat_eq pid S.bounds (j := 1) h1Lt
      (nonDup_of_local S (j := 1) h1Lt)
    dsimp only [ms, specs] at h1_1 h2_1 ⊢
    refine memReadBytes_eq_of_span _ 32 (by omega) fun x hx => ?_
    unfold inSpanNat at hx
    exact hMidAbove x (by omega)
  rw [hPidBytes] at hPdaDig hPdaOff
  rw [hRecBytes] at hPdaDig
  refine ⟨by
    rw [← hBufEq']
    exact hArgsEq, hBufEq' ▸ hMidSp, hMidCfg, hMidCpi, hMidCP, hMidTx,
    hMidPriv, hMidOrig, hMidTr, hMidSlot, hMidAbove, seeds, hPdaDig, hPdaOff, fun m hmBuf hmIx => ?_⟩
  rw [← hBufEq'] at hmBuf ⊢
  exact hSeedsDec m hmBuf
    (fun x hx => hmIx x (by
      unfold inSpanNat at hx ⊢
      omega))
    (fun x hx => hmIx x (by
      unfold inSpanNat at hx ⊢
      omega))


theorem op5_step1_recZero
    {c : Chain} {pid payerKey recKey : Pubkey} {ixGood : ByteArray}
    (hS1 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixGood pid)
    (hRecData : (c.acctOrEmpty recKey).data = ByteArray.empty)
    (hRecLenS0 : (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1 +
        ABI.accDataLenOffset) = 0) :
    ∀ k, k < 80 →
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem
        (AccountView.dataPtr
          (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1) +
          UInt64.ofNat k) = 0 := by
  let ms := op5Ms payerKey recKey
  let specs := txAccSpecs c ms [payerKey]
  let record := accPtr ACC_MEM_LO specs 1
  have hv0 := hS1.bounds.valid_input pid
  have h1Lt : 1 < ms.length := by simp [ms, op5Ms]
  have hI1 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 1) h1Lt
    (nonDup_of_local hS1 (j := 1) h1Lt)
  have h2_1 : record.toNat + 88 + (c.acctOrEmpty recKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI1.2.1
  have hdp1 : (AccountView.dataPtr record).toNat = record.toNat + 88 :=
    dataPtr_toNat_eq pid hS1.bounds (j := 1) h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)
  intro k hk
  have hLenEq : specs.length = ms.length := txAccSpecs_length c ms [payerKey]
  have hLenS : 1 < specs.length := by omega
  have hNd1 : (specs[1]'hLenS).isDup = false := nonDup_of_local hS1 (j := 1) h1Lt
  have hSlot1 := hv0.slotsValid 1 hLenS
  unfold ValidAccSlot at hSlot1
  rw [hNd1] at hSlot1
  simp only [Bool.false_eq_true, ↓reduceIte] at hSlot1
  have hDlen0 : (specs[1]'hLenS).dataLen = 0 := by
    have hL := hSlot1.2.2.2.2.2.2.2.1
    rw [hRecLenS0] at hL
    exact hL.symm
  have hStrEq : (specs[1]'hLenS).stride = (0 + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hNd1, hDlen0]
  have hOffLt : 88 + k < (specs[1]'hLenS).stride.toNat := by
    rw [hStrEq]
    have hSVal : ((0 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10336 := by decide
    omega
  have hTot := accOffsetNat_add_stride_le_total hLenS
  have hPk : record.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs 1 :=
    hv0.accPtr_toNat (Nat.le_of_lt hLenS)
  have hKVal : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDPk : (AccountView.dataPtr record).toNat + (UInt64.ofNat k).toNat < 2 ^ 64 := by
    rw [hdp1, hKVal]
    omega
  have hAddr : (AccountView.dataPtr record + UInt64.ofNat k).toNat =
      ACC_MEM_LO.toNat + 8 + (accOffsetNat specs 1 + (88 + k)) := by
    rw [u64_add_toNat_noWrap hDPk, hdp1, hPk, hKVal]
    omega
  have hNW := hv0.noWrap
  change serializeMem c ms [payerKey] ixGood pid
    (AccountView.dataPtr record + UInt64.ofNat k) = 0
  unfold serializeMem
  dsimp only
  rw [hAddr]
  have h1 : ¬ (ACC_MEM_LO.toNat + 8 + (accOffsetNat specs 1 + (88 + k)) < ACC_MEM_LO.toNat) := by
    omega
  have hSubLo : ACC_MEM_LO.toNat + 8 + (accOffsetNat specs 1 + (88 + k)) - ACC_MEM_LO.toNat =
      8 + (accOffsetNat specs 1 + (88 + k)) := by omega
  have h2 : ¬ (8 + (accOffsetNat specs 1 + (88 + k)) < 8) := by omega
  have h3 : 8 + (accOffsetNat specs 1 + (88 + k)) < 8 + totalAccsBytes specs := by omega
  have hSub8 : 8 + (accOffsetNat specs 1 + (88 + k)) - 8 = accOffsetNat specs 1 + (88 + k) := by
    omega
  simp only [h1, hSubLo, h2, hSub8, ↓reduceIte]
  have hSp3 : specs.length = 3 := by
    rw [hLenEq]
    simp [ms, op5Ms]
  have hRAt : readAccsMem c (accOffsetNat specs 1 + (88 + k)) (ms.zip specs) =
      slotByte (specs[1]'hLenS) (c.acctOrEmpty (ms[1]'h1Lt).key).data (88 + k) := by
    have hEx3 : ∃ sp0 sp1 sp2, specs = [sp0, sp1, sp2] := by
      cases h0 : specs with
      | nil => simp [h0] at hSp3
      | cons a r1 =>
        cases r1 with
        | nil => simp [h0] at hSp3
        | cons b r2 =>
          cases r2 with
          | nil => simp [h0] at hSp3
          | cons d r3 =>
            cases r3 with
            | nil => exact ⟨a, b, d, rfl⟩
            | cons _ _ => simp [h0] at hSp3
    obtain ⟨sp0, sp1, sp2, hSp⟩ := hEx3
    have hOffLt' : 88 + k < sp1.stride.toNat := by
      have hEq1 : (specs[1]'hLenS) = sp1 := by simp [hSp]
      rw [← hEq1]
      exact hOffLt
    have hEq1 : (specs[1]'hLenS) = sp1 := by simp [hSp]
    rw [hEq1, hSp]
    simp only [ms, op5Ms, List.zip_cons_cons, accOffsetNat, Nat.add_zero, readAccsMem,
      show ¬ (sp0.stride.toNat + (88 + k) < sp0.stride.toNat) by omega, ↓reduceIte,
      show sp0.stride.toNat + (88 + k) - sp0.stride.toNat = 88 + k by omega, hOffLt']
    rfl
  have hIf3 : (if 8 + (accOffsetNat specs 1 + (88 + k)) < 8 + totalAccsBytes specs then
      readAccsMem c (accOffsetNat specs 1 + (88 + k)) (ms.zip specs) else
      if 8 + (accOffsetNat specs 1 + (88 + k)) < 8 + totalAccsBytes specs + 8 then
        u64Byte (UInt64.ofNat ixGood.size)
          (8 + (accOffsetNat specs 1 + (88 + k)) - (8 + totalAccsBytes specs))
      else if 8 + (accOffsetNat specs 1 + (88 + k)) < 8 + totalAccsBytes specs + 8 + ixGood.size then
        byteArrayRead ixGood
          (8 + (accOffsetNat specs 1 + (88 + k)) - (8 + totalAccsBytes specs + 8))
      else if 8 + (accOffsetNat specs 1 + (88 + k)) <
          8 + totalAccsBytes specs + 8 + ixGood.size + 32 then
        pubkeyByte pid
          (8 + (accOffsetNat specs 1 + (88 + k)) - (8 + totalAccsBytes specs + 8 + ixGood.size))
      else 0) = readAccsMem c (accOffsetNat specs 1 + (88 + k)) (ms.zip specs) :=
    ite_eq_left_iff.mpr fun h => False.elim (h h3)
  rw [hIf3, hRAt]
  unfold slotByte
  have hDSz : (c.acctOrEmpty (ms[1]'h1Lt).key).data.size = 0 := by
    simp only [ms, op5Ms, List.getElem_cons_succ, List.getElem_cons_zero, hRecData]
    rfl
  simp [hNd1, hDSz, show ¬ (88 + k < 88) by omega, show ¬ (88 + k < 80) by omega,
    show ¬ (88 + k < 72) by omega, show ¬ (88 + k < 40) by omega,
    show ¬ (88 + k < 8) by omega,
    show ¬ (88 + k = 1) by omega, show ¬ (88 + k = 2) by omega, show ¬ (88 + k = 3) by omega]

theorem op5_step1_reads {b1 buf : Ptr} {s1a u1 : SvmState}
    (hb1Hi : b1.toNat + 144 < 2 ^ 64)
    (hOut1 : ∀ x, ¬ inSpanNat (b1 + 0) 112 x →
      u1.mem x = ((((s1a.writeU64 (b1 + 128 + 0) (buf + 8)).writeU64 (b1 + 128 + 8) 4).writeU32
        (b1 + 112 + 0) 8).writeU64 (b1 + 112 + 4) AppliedProposal.size).mem x) :
    memReadU64 u1.mem (b1 + 128) = buf + 8 ∧
    memReadU64 u1.mem (b1 + 128 + 8) = 4 ∧
    memReadU32 u1.mem (b1 + 112) = 8 ∧
    memReadU64 u1.mem (b1 + 112 + 4) = AppliedProposal.size := by
  let s1b1 := s1a.writeU64 (b1 + 128 + 0) (buf + 8)
  let s1b2 := s1b1.writeU64 (b1 + 128 + 8) 4
  let s1b3 := s1b2.writeU32 (b1 + 112 + 0) 8
  let s1b := s1b3.writeU64 (b1 + 112 + 4) AppliedProposal.size
  have h4Off : (4 : UInt64).toNat = 4 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have h128Off : (128 : UInt64).toNat = 128 := rfl
  have hB1Off (k : Nat) (hk : k ≤ 144) : (b1 + UInt64.ofNat k).toNat = b1.toNat + k := by
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), hK]
  have hB1_112 : (b1 + 112).toNat = b1.toNat + 112 := hB1Off 112 (by decide)
  have hB1_116 : (b1 + 116).toNat = b1.toNat + 116 := hB1Off 116 (by decide)
  have hB1_128 : (b1 + 128).toNat = b1.toNat + 128 := hB1Off 128 (by decide)
  have hB1_136 : (b1 + 136).toNat = b1.toNat + 136 := hB1Off 136 (by decide)
  have hA116 : b1 + 112 + 4 = b1 + 116 := by
    rw [u64_add_assoc]
    rfl
  have hA136 : b1 + 128 + 8 = b1 + 136 := by
    rw [u64_add_assoc]
    rfl
  have h112_0 : (b1 + 112 + 0).toNat = b1.toNat + 112 := by
    rw [u64_add_0]
    exact hB1_112
  have h116_0 : (b1 + 112 + 4).toNat = b1.toNat + 116 := by
    rw [hA116]
    exact hB1_116
  have h136_0 : (b1 + 128 + 8).toNat = b1.toNat + 136 := by
    rw [hA136]
    exact hB1_136
  have hNot112 (off : Nat) (hLo : 112 ≤ off) (hHi : off < 144) :
      ¬ inSpanNat (b1 + 0) 112 (b1 + UInt64.ofNat off) := fun hIn => by
    unfold inSpanNat at hIn
    rw [u64_add_0, hB1Off off (by omega)] at hIn
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hEq : memReadU64 u1.mem (b1 + 128) = s1b.readU64 (b1 + 128) :=
      CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => by
        have hA : b1 + 128 + UInt64.ofNat k = b1 + UInt64.ofNat (128 + k) := by
          rw [u64_add_assoc]
          congr 1
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
          omega
        rw [hA]
        exact hOut1 _ (hNot112 (128 + k) (by omega) (by omega))
    rw [hEq]
    have hEq2 : s1b.readU64 (b1 + 128) = s1b1.readU64 (b1 + 128) := by
      refine readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hN1 : ¬ inSpan (b1 + 112 + 4) 8 x := fun hIn => by
          unfold inSpan at hIn
          rw [hA116] at hIn
          omega
        have hN2 : ¬ inSpan (b1 + 112 + 0) 4 x := fun hIn => by
          unfold inSpan at hIn
          rw [u64_add_0] at hIn
          omega
        have hN3 : ¬ inSpan (b1 + 128 + 8) 8 x := fun hIn => by
          unfold inSpan at hIn
          rw [hA136] at hIn
          omega
        have h1 := mem_writeU64_outside_span s1b3 (b1 + 112 + 4) x AppliedProposal.size (by omega) hN1
        have h2 := mem_writeU32_outside s1b2 (b1 + 112 + 0) x 8 (by omega) hN2
        have h3 := mem_writeU64_outside_span s1b1 (b1 + 128 + 8) x 4 (by omega) hN3
        exact h1.trans (h2.trans h3)
    rw [hEq2]
    dsimp only [s1b1]
    rw [u64_add_0]
    exact readU64_writeU64_same' s1a (b1 + 128) (buf + 8)
  · have hEq : memReadU64 u1.mem (b1 + 128 + 8) = s1b.readU64 (b1 + 128 + 8) :=
      CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => by
        have hA : b1 + 128 + 8 + UInt64.ofNat k = b1 + UInt64.ofNat (136 + k) := by
          rw [u64_add_assoc, u64_add_assoc]
          congr 1
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
          omega
        rw [hA]
        exact hOut1 _ (hNot112 (136 + k) (by omega) (by omega))
    rw [hEq]
    have hEq2 : s1b.readU64 (b1 + 128 + 8) = s1b2.readU64 (b1 + 128 + 8) := by
      refine readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        rw [hA136] at hx
        have hN1 : ¬ inSpan (b1 + 112 + 4) 8 x := fun hIn => by
          unfold inSpan at hIn
          rw [hA116] at hIn
          omega
        have hN2 : ¬ inSpan (b1 + 112 + 0) 4 x := fun hIn => by
          unfold inSpan at hIn
          rw [u64_add_0] at hIn
          omega
        have h1 := mem_writeU64_outside_span s1b3 (b1 + 112 + 4) x AppliedProposal.size (by omega) hN1
        have h2 := mem_writeU32_outside s1b2 (b1 + 112 + 0) x 8 (by omega) hN2
        exact h1.trans h2
    rw [hEq2]
    exact readU64_writeU64_same' s1b1 (b1 + 128 + 8) 4
  · have hEq : memReadU32 u1.mem (b1 + 112) = s1b.readU32 (b1 + 112) :=
      readU32_eq_of_memEqRange (s1 := u1) (s2 := s1b) (by omega) fun x hx =>
        hOut1 x fun hIn => by
          unfold inSpanNat at hIn
          unfold inSpan at hx
          rw [u64_add_0] at hIn
          omega
    rw [hEq]
    have hEq2 : s1b.readU32 (b1 + 112) = s1b3.readU32 (b1 + 112) :=
      readU32_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hN1 : ¬ inSpan (b1 + 112 + 4) 8 x := fun hIn => by
          unfold inSpan at hIn
          rw [hA116] at hIn
          omega
        exact mem_writeU64_outside_span s1b3 (b1 + 112 + 4) x AppliedProposal.size (by omega) hN1
    rw [hEq2]
    dsimp only [s1b3]
    rw [u64_add_0]
    exact readU32_writeU32_same s1b2 (b1 + 112) 8
  · have hEq : memReadU64 u1.mem (b1 + 112 + 4) = s1b.readU64 (b1 + 112 + 4) :=
      CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hOut1 _ fun hIn => by
        unfold inSpanNat at hIn
        have hKVal : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hX : (b1 + 112 + 4 + UInt64.ofNat k).toNat = b1.toNat + 116 + k := by
          rw [hA116, u64_add_toNat_noWrap (by omega), hB1_116, hKVal]
        rw [u64_add_0] at hIn
        omega
    rw [hEq]
    exact readU64_writeU64_same' s1b3 (b1 + 112 + 4) AppliedProposal.size

end Percolator.Incentives.Proofs
