import Percolator.Verify.TypedCertifiedCore
import Percolator.Verify.TypedCertifiedPercolatorVault
import Percolator.Verify.TypedCertifiedInsuranceModule
import Percolator.Verify.TypedCertifiedRewardModule
import Percolator.Verify.TypedCertifiedGovernanceModule
import Percolator.Verify.TypedCertifiedIncentivesModule
import Percolator.Verify.TypedCertifiedOracleAdapter
import Percolator.Verify.TypedCertifiedOracleAmmMatcher
import Percolator.Verify.TypedCertifiedEwmaOracle
import Percolator.Verify.TypedCertifiedMatcher
import Percolator.Verify.TypedCertifiedLimitMatcher
import Percolator.Verify.TypedCertifiedEvilMatcher

/-!
Reproducible certified-artifact index across all 12 `TypedCertified*` leaves (Issue #169, M2).
Collects the pinned `(entry, expectedSize, expectedDigest, abiMode, elfFile)` metadata for
the 11 production ELF targets and `EvilMatcher`, and proves structural uniqueness and leaf
constant parity inside the Lean kernel.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedIndex

/-- Runtime admissibility ABI mode used by a certified ELF leaf. -/
inductive CertifiedAbiMode
  | cursorScratch
  | directAbi
  deriving DecidableEq, Repr

/-- Enumeration of all 12 certified ELF composition targets. -/
inductive CertifiedTarget
  | core
  | percolatorVault
  | insuranceModule
  | rewardModule
  | governanceModule
  | incentivesModule
  | oracleAdapter
  | oracleAmmMatcher
  | ewmaOracle
  | matcher
  | limitMatcher
  | evilMatcher
  deriving DecidableEq, Repr

/-- Ordered list of all 12 certified ELF targets. -/
def CertifiedTarget.all : List CertifiedTarget :=
  [.core, .percolatorVault, .insuranceModule, .rewardModule, .governanceModule, .incentivesModule,
    .oracleAdapter, .oracleAmmMatcher, .ewmaOracle, .matcher, .limitMatcher, .evilMatcher]

/-- Fully-qualified Lean entrypoint declaration name for each certified target. -/
def CertifiedTarget.entry : CertifiedTarget → String
  | .core => "Percolator.Core.entrypoint"
  | .percolatorVault => "Percolator.PercolatorVault.entrypoint"
  | .insuranceModule => "Percolator.InsuranceModule.entrypoint"
  | .rewardModule => "Percolator.RewardModule.entrypoint"
  | .governanceModule => "Percolator.GovernanceModule.entrypoint"
  | .incentivesModule => "Percolator.IncentivesModule.entrypoint"
  | .oracleAdapter => "Percolator.OracleAdapter.entrypoint"
  | .oracleAmmMatcher => "Percolator.OracleAmmMatcher.entrypoint"
  | .ewmaOracle => "Percolator.EwmaOracle.entrypoint"
  | .matcher => "Percolator.Matcher.entrypoint"
  | .limitMatcher => "Percolator.LimitMatcher.entrypoint"
  | .evilMatcher => "Percolator.EvilMatcher.entrypoint"

/-- Pinned ELF byte size (`expectedElfSize`) for each certified target. -/
def CertifiedTarget.expectedSize : CertifiedTarget → Nat
  | .core => 130528
  | .percolatorVault => 72992
  | .insuranceModule => 28744
  | .rewardModule => 38768
  | .governanceModule => 26704
  | .incentivesModule => 38680
  | .oracleAdapter => 25072
  | .oracleAmmMatcher => 35392
  | .ewmaOracle => 26928
  | .matcher => 12176
  | .limitMatcher => 20088
  | .evilMatcher => 1776

/-- Pinned lowercase FIPS 180-4 SHA-256 hex digest (`expectedSha256Hex`) for each target. -/
def CertifiedTarget.expectedDigest : CertifiedTarget → String
  | .core => "a162bb5c38723c24538f550ecce09cf834479f6240da403945945229c587a8a9"
  | .percolatorVault => "0030eca588058c91b90a9953419ef5edc357d18eb82305f53b78b2786809c258"
  | .insuranceModule => "f452cbdca1896fd0ac89e1b3f8accc5215e8b3a9a720dd22b29ff1a28fedde7c"
  | .rewardModule => "166d9b2db200f8ef9ab1cc552feaf97ea31ce876d6bcaed409d220701684a08e"
  | .governanceModule => "327b50f73c69a07915da6420dbb399753774677516a86f3610822cae88804cae"
  | .incentivesModule => "4fc407a4b1f345e4b75f1a47e54785d0bbde15d1c88465f23157016cbc02b8e5"
  | .oracleAdapter => "63d0b133bfbc4d688cad680e520b0a2bdc82116b404998290cb38c8d2390faa4"
  | .oracleAmmMatcher => "2a227b137fe15f0bbadd12fe8c1175fd8eca1bf997227d48914905dc0479286c"
  | .ewmaOracle => "299097d7b1e76558cb739d1d3d43b85fc3b02a741a4ed08d688ee55a032f02a7"
  | .matcher => "70b2b05b3b5290f209f510105d405728abdfdaf50d9ab7bd76181e1f2aa5c009"
  | .limitMatcher => "d32d93141776af41de6a1aeaff27c6a511b5a935f0d73165c89cf4a55848b936"
  | .evilMatcher => "eb1d09e5c2952fee6efdcf7cb5dfe5c937464148d4311fa5566f36c38469d3c1"

/-- Certified runtime admissibility ABI mode for each target. -/
def CertifiedTarget.abiMode : CertifiedTarget → CertifiedAbiMode
  | .evilMatcher => .directAbi
  | _ => .cursorScratch

/-- Compiled sBPF ELF filename emitted by `scripts/build-and-test.sh` for each target. -/
def CertifiedTarget.elfFile : CertifiedTarget → String
  | .core => "percolator.so"
  | .percolatorVault => "percolator_vault.so"
  | .insuranceModule => "insurance_module.so"
  | .rewardModule => "reward_module.so"
  | .governanceModule => "governance_module.so"
  | .incentivesModule => "incentives_module.so"
  | .oracleAdapter => "oracle_adapter.so"
  | .oracleAmmMatcher => "oracle_amm_matcher.so"
  | .ewmaOracle => "ewma_oracle.so"
  | .matcher => "matcher.so"
  | .limitMatcher => "limit_matcher.so"
  | .evilMatcher => "evil_matcher.so"

/-- Exact count of certified ELF targets in `CertifiedTarget.all`. -/
theorem certifiedTarget_count : CertifiedTarget.all.length = 12 := rfl

/-- `CertifiedTarget.all` covers every constructor of `CertifiedTarget`. -/
theorem certifiedTarget_all_complete (t : CertifiedTarget) : t ∈ CertifiedTarget.all := by
  cases t
  all_goals decide

/-- All 12 certified targets appear at most once in `CertifiedTarget.all`. -/
theorem certifiedTarget_all_nodup : CertifiedTarget.all.Nodup := by
  decide

/-- All 12 certified target digests are pairwise distinct. -/
theorem certifiedTarget_digests_nodup :
    (CertifiedTarget.all.map CertifiedTarget.expectedDigest).Nodup := by
  decide

/-- All 12 certified entrypoint symbols are pairwise distinct. -/
theorem certifiedTarget_entries_nodup :
    (CertifiedTarget.all.map CertifiedTarget.entry).Nodup := by
  decide

/-- All 12 compiled ELF filenames are pairwise distinct. -/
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
    CertifiedTarget.percolatorVault.expectedSize = TypedCertifiedPercolatorVault.expectedElfSize ∧
    CertifiedTarget.insuranceModule.expectedSize = TypedCertifiedInsuranceModule.expectedElfSize ∧
    CertifiedTarget.rewardModule.expectedSize = TypedCertifiedRewardModule.expectedElfSize ∧
    CertifiedTarget.governanceModule.expectedSize = TypedCertifiedGovernanceModule.expectedElfSize ∧
    CertifiedTarget.incentivesModule.expectedSize = TypedCertifiedIncentivesModule.expectedElfSize ∧
    CertifiedTarget.oracleAdapter.expectedSize = TypedCertifiedOracleAdapter.expectedElfSize ∧
    CertifiedTarget.oracleAmmMatcher.expectedSize = TypedCertifiedOracleAmmMatcher.expectedElfSize ∧
    CertifiedTarget.ewmaOracle.expectedSize = TypedCertifiedEwmaOracle.expectedElfSize ∧
    CertifiedTarget.matcher.expectedSize = TypedCertifiedMatcher.expectedElfSize ∧
    CertifiedTarget.limitMatcher.expectedSize = TypedCertifiedLimitMatcher.expectedElfSize ∧
    CertifiedTarget.evilMatcher.expectedSize = TypedCertifiedEvilMatcher.expectedElfSize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every `expectedDigest` in the index agrees definitionally with its `TypedCertified*` leaf. -/
theorem certifiedTarget_leaf_digest_parity :
    CertifiedTarget.core.expectedDigest = TypedCertifiedCore.expectedSha256Hex ∧
    CertifiedTarget.percolatorVault.expectedDigest = TypedCertifiedPercolatorVault.expectedSha256Hex ∧
    CertifiedTarget.insuranceModule.expectedDigest = TypedCertifiedInsuranceModule.expectedSha256Hex ∧
    CertifiedTarget.rewardModule.expectedDigest = TypedCertifiedRewardModule.expectedSha256Hex ∧
    CertifiedTarget.governanceModule.expectedDigest = TypedCertifiedGovernanceModule.expectedSha256Hex ∧
    CertifiedTarget.incentivesModule.expectedDigest = TypedCertifiedIncentivesModule.expectedSha256Hex ∧
    CertifiedTarget.oracleAdapter.expectedDigest = TypedCertifiedOracleAdapter.expectedSha256Hex ∧
    CertifiedTarget.oracleAmmMatcher.expectedDigest = TypedCertifiedOracleAmmMatcher.expectedSha256Hex ∧
    CertifiedTarget.ewmaOracle.expectedDigest = TypedCertifiedEwmaOracle.expectedSha256Hex ∧
    CertifiedTarget.matcher.expectedDigest = TypedCertifiedMatcher.expectedSha256Hex ∧
    CertifiedTarget.limitMatcher.expectedDigest = TypedCertifiedLimitMatcher.expectedSha256Hex ∧
    CertifiedTarget.evilMatcher.expectedDigest = TypedCertifiedEvilMatcher.expectedSha256Hex :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedCertifiedIndex
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIndex."
