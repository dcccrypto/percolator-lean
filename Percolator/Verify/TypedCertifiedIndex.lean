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
  | .core => 134240
  | .percolatorVault => 74480
  | .insuranceModule => 32464
  | .rewardModule => 38136
  | .governanceModule => 29312
  | .incentivesModule => 39936
  | .oracleAdapter => 27608
  | .oracleAmmMatcher => 35928
  | .ewmaOracle => 27536
  | .matcher => 12152
  | .limitMatcher => 22296
  | .evilMatcher => 1776

/-- Pinned lowercase FIPS 180-4 SHA-256 hex digest (`expectedSha256Hex`) for each target. -/
def CertifiedTarget.expectedDigest : CertifiedTarget → String
  | .core => "84839615b68bcf70cf7e57a2fa3b7e80a14518e59a11cc38554b3fc4d6bcb405"
  | .percolatorVault => "f0e07408e7b7145f8bf0cee6b6ea0fb8cde92b606cc0d27bfe193cf080fc85a9"
  | .insuranceModule => "da656a1c37731cb10324aaf9ec57f46e4b375f66c96f60e2ddf6b5a65bafec38"
  | .rewardModule => "cc861695513c5fe6db1a8be2cd844d9c61c6bb6108f7b8d6e084f3f02080bb16"
  | .governanceModule => "ff51883430be21ddf846eb0868dc40a0b1a201f2a1d535a4753027065eb35afa"
  | .incentivesModule => "958846372bac6e3b8abc10b4ea2fceaefd5f1915712e1151cc76cfbdd9d5fc46"
  | .oracleAdapter => "72f136fcca96e29807f918f95161423679f4ba691ecb7d5e5f641e984b8dde56"
  | .oracleAmmMatcher => "767549734d3f9ecfc237cc0936a9c65d2fc69ec99903e1e779cf34cc4e068636"
  | .ewmaOracle => "663523d5b0b81f6eff5dc932885dcfec6fe3580dde402be1536d10b9399d1649"
  | .matcher => "5a29230225059d291fa97180012ebd263a885ae7937ce6b0505461ad834c4426"
  | .limitMatcher => "8d988dc79ca1c371a599259597b7e3001ba3a119e2d09f99ad0cfd5f1f13f458"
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
