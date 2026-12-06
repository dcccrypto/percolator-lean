/-
  Percolator.Verify.HygieneCheck
  **Build-Enforced Statement-Hygiene & Axiom Audit (`LeanSVM.Verify.Hygiene.auditNamespace`)**:

  Imported by the root `Percolator.lean` target so EVERY `lake build` automatically scans
  ALL theorems in `Percolator.Verify.*` and FAILS the build if ANY theorem introduces:
    - an unused or unconstrained existential binder (`∃ x, ...`), OR
    - any axiom outside `[propext, Classical.choice, Quot.sound]`.
-/
import Percolator.Verify.Composition
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.HygieneCheck

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."
  LeanSVM.Verify.Hygiene.auditRecordLinkageMulti ``Percolator.Verify.Spec.SettleRecord
    [``Percolator.Verify.Spec.SettleRecord.valid, ``Percolator.Verify.Spec.SettleRecord.linkedToChain]
  LeanSVM.Verify.Hygiene.auditRecordLinkage ``Percolator.Verify.Spec.MktValueEvent
    ``Percolator.Verify.Spec.MktValueEvent.valid [`mktKey, `effRemoved]
  LeanSVM.Verify.Hygiene.auditRecordLinkage ``Percolator.Verify.Spec.MatcherTradeLeg
    ``Percolator.Verify.Spec.MatcherTradeLeg.valid

end Percolator.Verify.HygieneCheck
