import Percolator.Oracles.Audit.OracleAdapter
import Percolator.Oracles.Audit.EwmaOracle

/-!
# Percolator.Oracles.Audit.OraclesAll

Combined companion-oracle audit promise bundle covering both deployed oracle
programs (`Percolator.OracleAdapter` and `Percolator.EwmaOracle`) with ZERO
transitive import of `Percolator.Core` / `PercolatorCore`.
-/
namespace Percolator.Oracles.Audit

/-- Combined audit promise bundle: 5 `OracleAdapter` universal promises + 5 `*NV`
    and 7 `EwmaOracle` universal promises + 7 `*NV` (12 universal + 12 `*NV`). -/
@[irreducible] def OraclesAllPromises : Prop :=
  OracleAdapterPromises ∧ EwmaOraclePromises

end Percolator.Oracles.Audit
