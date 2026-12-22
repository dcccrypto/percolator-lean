import Percolator.Vault.Audit.Vault
import Percolator.Vault.Audit.VaultCpi
import Percolator.Vault.Audit.VaultSpotEquity

/-!
# Percolator.Vault.Audit.VaultAll

Standalone user-facing audit surface for `PercolatorVault` (ZERO `Percolator.Core` imports):
- Half 1 (`VaultPromises`): Ops 5, 6, 7, 8 (`RequestWithdrawVault`, `CancelWithdrawVault`,
  `RequestVaultAmmExit`, `CancelVaultAmmExit`) + 8 paired NV witnesses.
- Half 2a (`VaultCpi2aPromises`): Ops 2, 3, 9 (`DepositVault`, `WithdrawVault`,
  `SettleMaturedWithdrawVault`) + 6 paired NV witnesses + standalone `#248` zero-CPI
  witnesses (`WithdrawVaultFullBurnPayZeroNV`, `WithdrawVaultPartialPayZeroNV`).
- Story S03 (`VaultSpotEquityPromises`): `WithdrawVaultSpotEquityCap` (Ops 3 & 9 payout bounded
  by pro-rata spot equity) + `VaultSpotNoDilution` (Op 2 deposit share-minting cap) + paired NV
  witnesses (`WithdrawVaultSpotEquityCapNV`, `VaultSpotNoDilutionNV`).

Cross-program (`PercolatorVault × PercolatorCore × SPL Token`) forward exit-liveness theorems
and linked-Core witnesses live separately in `Percolator/Vault/CrossAudit.lean`.

ZERO imports from `Verify/`, `Proofs/`, `CPI`, `QueryByte`, or `Percolator.Core`.
-/
namespace Percolator.Vault.Audit

/-- Combined Half 1 + Half 2a + Story S03 `PercolatorVault` audit promise bundle. -/
def VaultAllPromises : Prop :=
  VaultPromises ∧ VaultCpi2aPromises ∧ VaultSpotEquityPromises

end Percolator.Vault.Audit
