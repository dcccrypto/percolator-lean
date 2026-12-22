/-!
# Percolator.AuditCheckerNeg.Proofs.Secret

Intentional negative-test fixture imported ONLY by `Percolator.AuditCheckerNeg.Audit.Bad`
and `Percolator.AuditChecker` to verify that `#audit_check` catches cross-module proof
leaks, forbidden imports, wrong `audit_complete` types, and trivial/missing witnesses.
-/
namespace Percolator.AuditCheckerNeg.Proofs

theorem secretLemma : True := trivial

theorem audit_complete : True := trivial

end Percolator.AuditCheckerNeg.Proofs
