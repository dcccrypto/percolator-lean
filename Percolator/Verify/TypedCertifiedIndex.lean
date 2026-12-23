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
  [ .core
  , .percolatorVault
  , .insuranceModule
  , .rewardModule
  , .governanceModule
  , .incentivesModule
  , .oracleAdapter
  , .oracleAmmMatcher
  , .ewmaOracle
  , .matcher
  , .limitMatcher
  , .evilMatcher
  ]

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
  | .core => 114528
  | .percolatorVault => 63456
  | .insuranceModule => 28112
  | .rewardModule => 38448
  | .governanceModule => 24912
  | .incentivesModule => 38760
  | .oracleAdapter => 25632
  | .oracleAmmMatcher => 35600
  | .ewmaOracle => 27008
  | .matcher => 12256
  | .limitMatcher => 20168
  | .evilMatcher => 1776

/-- Pinned lowercase FIPS 180-4 SHA-256 hex digest (`expectedSha256Hex`) for each target. -/
def CertifiedTarget.expectedDigest : CertifiedTarget → String
  | .core => "fd9db8c63d8214c68efbeb9ab075af6703a406ba996c17badff74a5b386b9516"
  | .percolatorVault => "84040ad304aa09b585628d507ac0ec3d2c738322bc623a08c9c3c3589cf0fd00"
  | .insuranceModule => "44cb24e7cdbf745e4bbe122c37ececf4c3fe41ad632b106c4b6af5bb799750b9"
  | .rewardModule => "02d536f010946e5459e013f019c017ce9d6feeedc5c049d375aa5068fee8ddb2"
  | .governanceModule => "3fafe1206ad823152c1b6c02e26ac04c38ac6281ef17f78a57b72397faa3fe9b"
  | .incentivesModule => "36c38222afeb5c38f306da7b2a212e22a8621beafdab2c2583535d5f9a721cbe"
  | .oracleAdapter => "1ac67453658119133ef393e7c177f49a6b195662b1895fb96c1993a0478f90b8"
  | .oracleAmmMatcher => "406f95eeba75e8d5ec4a7a3119bb371cd283a510f203c31570a796db69e23ce6"
  | .ewmaOracle => "11bcb45e44836b54aeb7c9ddb47ee4d000dfdfd3f1e0450f1dfadce233a64f5e"
  | .matcher => "54e478a0a3c63238912ce51a9230a515c4d947a391a7354afe4b3e6d4afe994f"
  | .limitMatcher => "43c5788f1d111a35d805523121f6d19ee5a834932f91640a85447cb4e2ed5b76"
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
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIndex."
