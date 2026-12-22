/-
  Percolator.Verify.Promise6ProgCompanionCpi — Dispatch-level non-Core-CPI `CoreRely` discharge
  across all 7 companion programs (ZERO `CoreRely` premise, #220 Stage 2 / #176 M10).
-/
import Percolator.Verify.Promise6ProgCompanionSteps
import Percolator.Verify.Promise6ProgGovIncSteps
import Percolator.Verify.Promise6ProgGovIncExtra

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgCompanionCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Input
open LeanSVM.Verify.ExitViewAuto Percolator.Verify.TypedChainComposition
open Percolator.Verify.Promise6ProgRg Percolator.Verify.Promise6ProgCompanionKit
open Percolator.Verify.Promise6ProgCompanionSteps Percolator.Verify.Promise6ProgGovIncSteps
open Percolator.Verify.Promise6ProgGovIncExtra

/-! ## 4. Generic `dispatch` non-Core-CPI `CoreRely` lifter across all 7 companions -/

theorem dispatch_coreRely_of_cases {w : TypedWorld} {pid : Pubkey} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {d : Ptr → SolanaM Unit}
    (hSplit : ∀ sPost, d ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () sPost →
      0 < ix.size ∧ ∃ h : Ptr → SolanaM Unit,
        h ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () sPost ∧
        CoreRely w c (executeChainTxnWithCpi c pid h ms sg ix hCpi)) :
    CoreRely w c (executeChainTxnWithCpi c pid d ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun sPost hRun => ?_
  obtain ⟨_, h, hH, hRely⟩ := hSplit sPost hRun
  unfold executeChainTxnWithCpi at hRely
  simpa only [hH] using hRely

private theorem parseIx_op_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} {n : UInt64} {a : AccountView} {ixS : LeanSVM.ByteSlice}
    {pp : Ptr} {op : UInt8} {s1 s2 : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hP : parseIxOnly ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) = .ok (n, a, ixS, pp) s1)
    (hLen : SolanaM.require (ixS.len >= 1) Err.invalidInstructionData s1 = .ok () s2)
    (hOp : loadU8 ixS.ptr 0 s2 = .ok op s2) :
    0 < ix.size ∧ op = byteArrayRead ix 0 ∧ s2 = serializeTxWithCpi c ms sg ix pid hCpi := by
  have hv := hB.valid_input_withCpi pid hCpi
  rw [hv.parseIxOnly_valid] at hP
  cases hP
  obtain ⟨hGe, hS2⟩ := (require_ok_iff ..).mp hLen
  subst hS2
  have hPos : 0 < ix.size := by
    have hGeN : 1 ≤ (UInt64.ofNat ix.size).toNat := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have := of_decide_eq_true (by simpa only [ge_iff_le, UInt64.le_iff_toNat_le] using hGe)
      omega
    have hLt : ix.size < 2 ^ 64 := by
      have := hB.2.2
      omega
    have hNat : (UInt64.ofNat ix.size).toNat = ix.size := by
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    omega
  have hByte : (serializeTxWithCpi c ms sg ix pid hCpi).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat 0) = byteArrayRead ix 0 :=
    serializeTx_ix_byte c ms sg ix pid hB.2.2 hPos
  unfold loadU8 at hOp
  cases hOp
  have hZ : UInt64.ofNat 0 = 0 := rfl
  rw [hZ, u64_add_0] at hByte
  simp only [SvmState.readU8, u64_add_0]
  exact ⟨hPos, hByte, trivial⟩

/-- `InsuranceModule.dispatch` satisfies `CoreRely` on Ops 3, 4, 5, empty `ix`, and invalid ops (`≥ 6`). -/
theorem insurance_nonCpi_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (hOp : ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 0 ∧ byteArrayRead ix 0 ≠ 1 ∧ byteArrayRead ix 0 ≠ 2)) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix hCpi) := by
  refine dispatch_coreRely_of_cases fun sPost hRun => ?_
  unfold Percolator.InsuranceModule.dispatch at hRun
  obtain ⟨⟨n, a, ixS, pp⟩, s1, hP, h1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, hLen, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨op, s3, hL, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 : s3 = s2 := PureM.loadU8 _ _ _ _ _ hL
  subst hS3
  obtain ⟨hPos, hOpEq, hS2⟩ := parseIx_op_eq hB hP hLen hL
  rw [hS2] at h3
  have ⟨hNe0, hNe1, hNe2⟩ : op ≠ 0 ∧ op ≠ 1 ∧ op ≠ 2 := by
    rcases hOp with hz | hne
    · omega
    · rw [hOpEq]
      exact hne
  simp only [beq_false_of_ne hNe0, beq_false_of_ne hNe1, beq_false_of_ne hNe2,
    Bool.false_eq_true, ↓reduceIte] at h3
  by_cases h3' : op = 3
  · subst h3'
    simp only [beq_self_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, insurance_op3_coreRely hNe hSpl hB live⟩
  · by_cases h4' : op = 4
    · subst h4'
      simp only [show ((4 : UInt8) == 3) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
      exact ⟨hPos, _, h3, insurance_op4_coreRely hNe hSys hSpl hB live⟩
    · by_cases h5' : op = 5
      · subst h5'
        simp only [show ((5 : UInt8) == 3) = false from rfl, show ((5 : UInt8) == 4) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
        exact ⟨hPos, _, h3, insurance_op5_coreRely hNe hSys hSpl hB live⟩
      · simp only [beq_false_of_ne h3', beq_false_of_ne h4', beq_false_of_ne h5',
          Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h3
        cases h3

/-- `PercolatorVault.dispatch` satisfies `CoreRely` on Ops 5, 6, empty `ix`, and invalid ops (`≥ 10`). -/
theorem vault_nonCpi_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (hOp : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨ 10 ≤ (byteArrayRead ix 0).toNat) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.PercolatorVault.dispatch ms sg ix hCpi) := by
  refine dispatch_coreRely_of_cases fun sPost hRun => ?_
  unfold Percolator.PercolatorVault.dispatch at hRun
  obtain ⟨⟨n, a, ixS, pp⟩, s1, hP, h1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, hLen, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨op, s3, hL, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 : s3 = s2 := PureM.loadU8 _ _ _ _ _ hL
  subst hS3
  obtain ⟨hPos, hOpEq, hS2⟩ := parseIx_op_eq hB hP hLen hL
  rw [hS2] at h3
  rcases hOp with hz | h5 | h6 | hGe10
  · omega
  · have : op = 5 := hOpEq.trans h5
    subst this
    simp only [show ((5 : UInt8) == 0) = false from rfl, show ((5 : UInt8) == 1) = false from rfl,
      show ((5 : UInt8) == 2) = false from rfl, show ((5 : UInt8) == 3) = false from rfl,
      show ((5 : UInt8) == 4) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, vault_op5_coreRely hNe hSys hSpl hB live⟩
  · have : op = 6 := hOpEq.trans h6
    subst this
    simp only [show ((6 : UInt8) == 0) = false from rfl, show ((6 : UInt8) == 1) = false from rfl,
      show ((6 : UInt8) == 2) = false from rfl, show ((6 : UInt8) == 3) = false from rfl,
      show ((6 : UInt8) == 4) = false from rfl, show ((6 : UInt8) == 5) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, vault_op6_coreRely hNe hSys hSpl hB live⟩
  · have hGe : 10 ≤ op.toNat := hOpEq ▸ hGe10
    have hNeK : ∀ k : UInt8, k.toNat < 10 → (op == k) = false := fun k hk =>
      beq_false_of_ne fun e => by
        subst e
        omega
    simp only [hNeK 0 (by decide), hNeK 1 (by decide), hNeK 2 (by decide), hNeK 3 (by decide),
      hNeK 4 (by decide), hNeK 5 (by decide), hNeK 6 (by decide), hNeK 7 (by decide),
      hNeK 8 (by decide), hNeK 9 (by decide), Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h3
    cases h3

/-- `RewardModule.dispatch` satisfies `CoreRely` on Op 0 (`InitReward`), empty `ix`, and invalid ops (`≥ 5`). -/
theorem reward_nonCpi_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (hOp : ix.size = 0 ∨ byteArrayRead ix 0 = 0 ∨ 5 ≤ (byteArrayRead ix 0).toNat) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.RewardModule.dispatch ms sg ix hCpi) := by
  refine dispatch_coreRely_of_cases fun sPost hRun => ?_
  unfold Percolator.RewardModule.dispatch at hRun
  obtain ⟨⟨n, a, ixS, pp⟩, s1, hP, h1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, hLen, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨op, s3, hL, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 : s3 = s2 := PureM.loadU8 _ _ _ _ _ hL
  subst hS3
  obtain ⟨hPos, hOpEq, hS2⟩ := parseIx_op_eq hB hP hLen hL
  rw [hS2] at h3
  rcases hOp with hz | h0 | hGe5
  · omega
  · have : op = 0 := hOpEq.trans h0
    subst this
    simp only [beq_self_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, reward_op0_coreRely hNe hSys hSpl hB live⟩
  · have hGe : 5 ≤ op.toNat := hOpEq ▸ hGe5
    have hNeK : ∀ k : UInt8, k.toNat < 5 → (op == k) = false := fun k hk =>
      beq_false_of_ne fun e => by
        subst e
        omega
    simp only [hNeK 0 (by decide), hNeK 1 (by decide), hNeK 2 (by decide), hNeK 3 (by decide),
      hNeK 4 (by decide), Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h3
    cases h3

/-- `GovernanceModule.dispatch` satisfies `CoreRely` on Ops 0, 3, 4, 5, 10, empty `ix`, and invalid ops (`≥ 11`). -/
theorem governance_nonCpi_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (hOp : ix.size = 0 ∨ byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 3 ∨
      byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 10 ∨
      11 ≤ (byteArrayRead ix 0).toNat) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.dispatch ms sg ix hCpi) := by
  refine dispatch_coreRely_of_cases fun sPost hRun => ?_
  unfold Percolator.GovernanceModule.dispatch at hRun
  obtain ⟨⟨n, a, ixS, pp⟩, s1, hP, h1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, hLen, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨op, s3, hL, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 : s3 = s2 := PureM.loadU8 _ _ _ _ _ hL
  subst hS3
  obtain ⟨hPos, hOpEq, hS2⟩ := parseIx_op_eq hB hP hLen hL
  rw [hS2] at h3
  rcases hOp with hz | h0 | h3' | h4' | h5' | h10' | hGe11
  · omega
  · have : op = 0 := hOpEq.trans h0
    subst this
    simp only [beq_self_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, gov_op0_coreRely hNe hSys hSpl hB live⟩
  · have : op = 3 := hOpEq.trans h3'
    subst this
    simp only [show ((3 : UInt8) == 0) = false from rfl, show ((3 : UInt8) == 1) = false from rfl,
      show ((3 : UInt8) == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, gov_op3_coreRely hNe hSys hSpl hB live⟩
  · have : op = 4 := hOpEq.trans h4'
    subst this
    simp only [show ((4 : UInt8) == 0) = false from rfl, show ((4 : UInt8) == 1) = false from rfl,
      show ((4 : UInt8) == 2) = false from rfl, show ((4 : UInt8) == 3) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, gov_op4_coreRely hNe hSys hSpl hB live⟩
  · have : op = 5 := hOpEq.trans h5'
    subst this
    simp only [show ((5 : UInt8) == 0) = false from rfl, show ((5 : UInt8) == 1) = false from rfl,
      show ((5 : UInt8) == 2) = false from rfl, show ((5 : UInt8) == 3) = false from rfl,
      show ((5 : UInt8) == 4) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, gov_op5_coreRely hNe hSys hSpl hB live⟩
  · have : op = 10 := hOpEq.trans h10'
    subst this
    simp only [show ((10 : UInt8) == 0) = false from rfl, show ((10 : UInt8) == 1) = false from rfl,
      show ((10 : UInt8) == 2) = false from rfl, show ((10 : UInt8) == 3) = false from rfl,
      show ((10 : UInt8) == 4) = false from rfl, show ((10 : UInt8) == 5) = false from rfl,
      show ((10 : UInt8) == 6) = false from rfl, show ((10 : UInt8) == 7) = false from rfl,
      show ((10 : UInt8) == 8) = false from rfl, show ((10 : UInt8) == 9) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, gov_op10_coreRely hNe hSys hSpl hB live⟩
  · have hGe : 11 ≤ op.toNat := hOpEq ▸ hGe11
    have hNeK : ∀ k : UInt8, k.toNat < 11 → (op == k) = false := fun k hk =>
      beq_false_of_ne fun e => by
        subst e
        omega
    simp only [hNeK 0 (by decide), hNeK 1 (by decide), hNeK 2 (by decide), hNeK 3 (by decide),
      hNeK 4 (by decide), hNeK 5 (by decide), hNeK 6 (by decide), hNeK 7 (by decide),
      hNeK 8 (by decide), hNeK 9 (by decide), hNeK 10 (by decide), Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h3
    cases h3

/-- `IncentivesModule.dispatch` satisfies `CoreRely` on Ops 1, 8, empty `ix`, and invalid ops (`≥ 9`). -/
theorem incentives_nonCpi_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (hOp : ix.size = 0 ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 8 ∨
      9 ≤ (byteArrayRead ix 0).toNat) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.IncentivesModule.dispatch ms sg ix hCpi) := by
  refine dispatch_coreRely_of_cases fun sPost hRun => ?_
  unfold Percolator.IncentivesModule.dispatch at hRun
  obtain ⟨⟨n, a, ixS, pp⟩, s1, hP, h1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, hLen, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨op, s3, hL, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 : s3 = s2 := PureM.loadU8 _ _ _ _ _ hL
  subst hS3
  obtain ⟨hPos, hOpEq, hS2⟩ := parseIx_op_eq hB hP hLen hL
  rw [hS2] at h3
  rcases hOp with hz | h1' | h8' | hGe9
  · omega
  · have : op = 1 := hOpEq.trans h1'
    subst this
    simp only [show ((1 : UInt8) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, inc_op1_coreRely hNe hSys hSpl hB live⟩
  · have : op = 8 := hOpEq.trans h8'
    subst this
    simp only [show ((8 : UInt8) == 0) = false from rfl, show ((8 : UInt8) == 1) = false from rfl,
      show ((8 : UInt8) == 2) = false from rfl, show ((8 : UInt8) == 3) = false from rfl,
      show ((8 : UInt8) == 4) = false from rfl, show ((8 : UInt8) == 5) = false from rfl,
      show ((8 : UInt8) == 6) = false from rfl, show ((8 : UInt8) == 7) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
    exact ⟨hPos, _, h3, inc_op8_coreRely hNe hSpl hB live⟩
  · have hGe : 9 ≤ op.toNat := hOpEq ▸ hGe9
    have hNeK : ∀ k : UInt8, k.toNat < 9 → (op == k) = false := fun k hk =>
      beq_false_of_ne fun e => by
        subst e
        omega
    simp only [hNeK 0 (by decide), hNeK 1 (by decide), hNeK 2 (by decide), hNeK 3 (by decide),
      hNeK 4 (by decide), hNeK 5 (by decide), hNeK 6 (by decide), hNeK 7 (by decide),
      hNeK 8 (by decide), Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h3
    cases h3

/-- Unified non-Core-CPI opcode predicate across the five CPI-bearing programs in `Prog`. -/
def CompanionNonCpiOp (p : Prog) (ix : ByteArray) : Prop := match p with
  | .insurance => ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 0 ∧ byteArrayRead ix 0 ≠ 1 ∧ byteArrayRead ix 0 ≠ 2)
  | .vault => ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨ 10 ≤ (byteArrayRead ix 0).toNat
  | .reward => ix.size = 0 ∨ byteArrayRead ix 0 = 0 ∨ 5 ≤ (byteArrayRead ix 0).toNat
  | .governance => ix.size = 0 ∨ byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 3 ∨
      byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 10 ∨
      11 ≤ (byteArrayRead ix 0).toNat
  | .incentives => ix.size = 0 ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 8 ∨
      9 ≤ (byteArrayRead ix 0).toNat
  | _ => True

/-- **Unified non-Core-CPI companion `CoreRely` discharge** (ZERO `CoreRely` premise!):
    for every non-Core-CPI companion op covered above, `p.dispatch` satisfies `CoreRely` directly
    from its compiled handler footprint under distinct program IDs and funded accounts. -/
theorem companion_nonCpi_coreRely {w : TypedWorld} {extId : Prog → Pubkey} {p : Prog}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hp : p ≠ .core) (hNe : extId p ≠ w.progId) (hSys : extId p ≠ Pubkey.zero) (hSpl : extId p ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) (hOp : CompanionNonCpiOp p ix) :
    CoreRely w c (executeChainTxnWithCpi c (extId p) p.dispatch ms sg ix hCpi) := by
  cases p
  case core => exact absurd rfl hp
  case limitMatcher => exact coreRely_of_external hNe (limitMatcher_external hSys hSpl hB live _ _ _)
  case oracleAmm => exact coreRely_of_external hNe (oracleAmm_external hSys hSpl hB live _ _ _)
  case insurance => exact insurance_nonCpi_coreRely hNe hSys hSpl hB live hOp
  case vault => exact vault_nonCpi_coreRely hNe hSys hSpl hB live hOp
  case reward => exact reward_nonCpi_coreRely hNe hSys hSpl hB live hOp
  case governance => exact governance_nonCpi_coreRely hNe hSys hSpl hB live hOp
  case incentives => exact incentives_nonCpi_coreRely hNe hSys hSpl hB live hOp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "Percolator.Verify.Promise6ProgCompanionCpi.")

end Percolator.Verify.Promise6ProgCompanionCpi
