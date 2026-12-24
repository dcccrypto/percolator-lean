import Percolator.Verify.TypedCertifiedCore
import Percolator.Verify.TypedCertifiedInsuranceModule
import Percolator.Verify.TypedCertifiedRewardModule
import Percolator.Verify.TypedCertifiedGovernanceModule
import Percolator.Verify.TypedCertifiedIncentivesModule
import Percolator.Verify.TypedCertifiedOracleAdapter
import Percolator.Verify.TypedCertifiedEwmaOracle
import Percolator.Verify.TypedCertifiedPropAmm
import Percolator.Verify.TypedCertifiedLimitBook

/-!
Reproducible certified-artifact index across all 9 `TypedCertified*` leaves (Issue #169, M2).
Collects the pinned `(entry, expectedSize, expectedDigest, abiMode, elfFile)` metadata for
the 9 production ELF targets, and proves structural uniqueness and leaf
constant parity inside the Lean kernel.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedIndex

/-- Runtime admissibility ABI mode used by a certified ELF leaf. -/
inductive CertifiedAbiMode
  | cursorScratch
  | directAbi
  deriving DecidableEq, Repr

/-- Enumeration of all 9 certified ELF composition targets. -/
inductive CertifiedTarget
  | core
  | insuranceModule
  | rewardModule
  | governanceModule
  | incentivesModule
  | oracleAdapter
  | ewmaOracle
  | propAmm
  | limitBook
  deriving DecidableEq, Repr

/-- Ordered list of all 9 certified ELF targets. -/
def CertifiedTarget.all : List CertifiedTarget :=
  [.core, .insuranceModule, .rewardModule, .governanceModule, .incentivesModule,
    .oracleAdapter, .ewmaOracle, .propAmm, .limitBook]

/-- Fully-qualified Lean entrypoint declaration name for each certified target. -/
def CertifiedTarget.entry : CertifiedTarget → String
  | .core => "Percolator.Core.program"
  | .insuranceModule => "Percolator.InsuranceModule.entrypoint"
  | .rewardModule => "Percolator.Reward.Handlers.entrypoint"
  | .governanceModule => "Percolator.GovernanceModule.entrypoint"
  | .incentivesModule => "Percolator.IncentivesModule.entrypoint"
  | .oracleAdapter => "Percolator.Oracle.Adapter.entrypoint"
  | .ewmaOracle => "Percolator.EwmaOracle.entrypoint"
  | .propAmm => "Percolator.PropAmm.entry"
  | .limitBook => "Percolator.LimitBook.entry"

/-- Pinned ELF byte size (`expectedElfSize`) for each certified target. -/
def CertifiedTarget.expectedSize : CertifiedTarget → Nat
  | .core => 254608
  | .insuranceModule => 46640
  | .rewardModule => 36752
  | .governanceModule => 30688
  | .incentivesModule => 66976
  | .oracleAdapter => 69448
  | .ewmaOracle => 79296
  | .propAmm => 13656
  | .limitBook => 25960

/-- Pinned lowercase FIPS 180-4 SHA-256 hex digest (`expectedSha256Hex`) for each target. -/
def CertifiedTarget.expectedDigest : CertifiedTarget → String
  | .core => "9b9039207a8c86e3ba671c2215b41b2c43368c0c39640887df68a6de1123f557"
  | .insuranceModule => "9c4d01fa3585b64f334c6bffa59105fbedf78e4e9278c44e01e4fc8e405a7cdb"
  | .rewardModule => "93d033e7fd219c386f15534156644795fe4ffd83cf1fd1fdee65f585dfcc866c"
  | .governanceModule => "4097d42bd8d71b609a0f368597d4e6897f5e482eca1c8d7e46f70fe5992b64ce"
  | .incentivesModule => "e5bf7b8dd4e43b9d4018998b9c69e0f84afd26666767453d265ff92cb866e88b"
  | .oracleAdapter => "51208560e6885952cf21046446ed3ea68bff462ad888ee1e8c9c1e94d367587e"
  | .ewmaOracle => "a43378a8a6071500d786e6f0dd4b33799b5df4930671106c6e69f4ab3cdcd107"
  | .propAmm => "034f6545c924ad90d0b814487cdcbaf87975618d6d8ba8273e7c760cee81ca65"
  | .limitBook => "d32855367165074759799b33c2ae433c7eb13bb31ae6da772a94a2535982da30"

/-- Certified runtime admissibility ABI mode for each target. -/
def CertifiedTarget.abiMode : CertifiedTarget → CertifiedAbiMode
  | _ => .cursorScratch

/-- Compiled sBPF ELF filename emitted by `scripts/build-and-test.sh` for each target. -/
def CertifiedTarget.elfFile : CertifiedTarget → String
  | .core => "percolator.so"
  | .insuranceModule => "insurance_module.so"
  | .rewardModule => "reward_module.so"
  | .governanceModule => "governance_module.so"
  | .incentivesModule => "incentives_module.so"
  | .oracleAdapter => "oracle_adapter.so"
  | .ewmaOracle => "ewma_oracle.so"
  | .propAmm => "propamm.so"
  | .limitBook => "limit_book.so"

/-- Exact count of certified ELF targets in `CertifiedTarget.all`. -/
theorem certifiedTarget_count : CertifiedTarget.all.length = 9 := rfl

/-- `CertifiedTarget.all` covers every constructor of `CertifiedTarget`. -/
theorem certifiedTarget_all_complete (t : CertifiedTarget) : t ∈ CertifiedTarget.all := by
  cases t
  all_goals decide

/-- All 9 certified targets appear at most once in `CertifiedTarget.all`. -/
theorem certifiedTarget_all_nodup : CertifiedTarget.all.Nodup := by
  decide

/-- All 9 certified target digests are pairwise distinct. -/
theorem certifiedTarget_digests_nodup :
    (CertifiedTarget.all.map CertifiedTarget.expectedDigest).Nodup := by
  decide

/-- All 9 certified entrypoint symbols are pairwise distinct. -/
theorem certifiedTarget_entries_nodup :
    (CertifiedTarget.all.map CertifiedTarget.entry).Nodup := by
  decide

/-- All 9 compiled ELF filenames are pairwise distinct. -/
theorem certifiedTarget_elfFiles_nodup :
    (CertifiedTarget.all.map CertifiedTarget.elfFile).Nodup := by
  decide

/-- Every certified target pins a nonzero ELF size and a 64-character SHA-256 hex digest. -/
theorem certifiedTarget_metadata_wellformed :
    ∀ t ∈ CertifiedTarget.all, 0 < t.expectedSize ∧ t.expectedDigest.length = 64 := by
  decide

/-- Every `expectedSize` in the index agrees definitionally with its `TypedCertified*` leaf. -/
theorem certifiedTarget_leaf_size_parity :
    CertifiedTarget.core.expectedSize = TypedCertifiedCore.expectedElfSize ∧
    CertifiedTarget.insuranceModule.expectedSize = TypedCertifiedInsuranceModule.expectedElfSize ∧
    CertifiedTarget.rewardModule.expectedSize = TypedCertifiedRewardModule.expectedElfSize ∧
    CertifiedTarget.governanceModule.expectedSize = TypedCertifiedGovernanceModule.expectedElfSize ∧
    CertifiedTarget.incentivesModule.expectedSize = TypedCertifiedIncentivesModule.expectedElfSize ∧
    CertifiedTarget.oracleAdapter.expectedSize = TypedCertifiedOracleAdapter.expectedElfSize ∧
    CertifiedTarget.ewmaOracle.expectedSize = TypedCertifiedEwmaOracle.expectedElfSize ∧
    CertifiedTarget.propAmm.expectedSize = TypedCertifiedPropAmm.expectedElfSize ∧
    CertifiedTarget.limitBook.expectedSize = TypedCertifiedLimitBook.expectedElfSize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every `expectedDigest` in the index agrees definitionally with its `TypedCertified*` leaf. -/
theorem certifiedTarget_leaf_digest_parity :
    CertifiedTarget.core.expectedDigest = TypedCertifiedCore.expectedSha256Hex ∧
    CertifiedTarget.insuranceModule.expectedDigest = TypedCertifiedInsuranceModule.expectedSha256Hex ∧
    CertifiedTarget.rewardModule.expectedDigest = TypedCertifiedRewardModule.expectedSha256Hex ∧
    CertifiedTarget.governanceModule.expectedDigest = TypedCertifiedGovernanceModule.expectedSha256Hex ∧
    CertifiedTarget.incentivesModule.expectedDigest = TypedCertifiedIncentivesModule.expectedSha256Hex ∧
    CertifiedTarget.oracleAdapter.expectedDigest = TypedCertifiedOracleAdapter.expectedSha256Hex ∧
    CertifiedTarget.ewmaOracle.expectedDigest = TypedCertifiedEwmaOracle.expectedSha256Hex ∧
    CertifiedTarget.propAmm.expectedDigest = TypedCertifiedPropAmm.expectedSha256Hex ∧
    CertifiedTarget.limitBook.expectedDigest = TypedCertifiedLimitBook.expectedSha256Hex :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedCertifiedIndex
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIndex."
