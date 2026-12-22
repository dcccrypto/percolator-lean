import Percolator.AuditCheckerNeg.Proofs.Secret

/-!
# Percolator.AuditCheckerNeg.Audit.Bad

Intentional negative-test fixture exercising all `#audit_check` failure rules:
- Rule 1: forbidden import of `Proofs.Secret`.
- Rule 2: imported-module proof leak inside BOTH a `def` body and a `theorem` value.
- Rule 3: mismatched `Proofs.audit_complete` type (`True` ≠ `AllPromises`).
- Rule 4: missing witness, trivial `True` witness, `False →` witness, and non-`∃` witness.
-/
namespace Percolator.AuditCheckerNeg.Audit

def leakyDef : Nat :=
  let _ : True := Percolator.AuditCheckerNeg.Proofs.secretLemma
  42

theorem leakyThm : True :=
  Percolator.AuditCheckerNeg.Proofs.secretLemma

def MissingWitProm : Prop := 1 = 1
def TrueWitProm : Prop := 1 = 1
def TrueWitPromNV : Prop := True
def FalseWitProm : Prop := 1 = 1
def FalseWitPromNV : Prop := False → ∃ n : Nat, n = 0
def NoExistsProm : Prop := 1 = 1
def NoExistsPromNV : Prop := 2 + 2 = 4

def AllPromises : Prop :=
  MissingWitProm ∧
  TrueWitProm ∧ TrueWitPromNV ∧
  FalseWitProm ∧ FalseWitPromNV ∧
  NoExistsProm ∧ NoExistsPromNV

end Percolator.AuditCheckerNeg.Audit
