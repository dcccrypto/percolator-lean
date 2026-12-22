import LeanSVM.Verify.Hygiene
import Percolator.Matchers.Audit.MatchersAll
import Percolator.Matchers.Proofs.Matcher
import Percolator.Matchers.Proofs.LimitMatcher
import Percolator.Matchers.Proofs.OracleAmmMatcher
import Percolator.Matchers.Proofs.MatcherCalleeContract

/-!
# Percolator.Matchers.Proofs.MatchersAll

Master proof bundle closing all 14 universal security promises and all 14 concrete
outer-existential (`∃`) non-vacuity witnesses (`*NV`) across all three companion matchers:
- `Percolator.Matcher` (4 universal + 4 `*NV`)
- `Percolator.LimitMatcher` (6 universal + 6 `*NV`)
- `Percolator.OracleAmmMatcher` (4 universal + 4 `*NV`)

Runs `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers."` and verifies zero
transitive imports of `Percolator.Core.*` / `PercolatorCore.*`.
-/
namespace Percolator.Matchers.Proofs

open Percolator.Matchers.Audit

/-- Master closure theorem proving all 14 universal promises + 14 `*NV` witnesses. -/
theorem matchers_all_complete : MatchersAllPromises :=
  ⟨matcher_complete, limitMatcher_complete, oracleAmm_complete⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers."

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let bad := env.header.moduleNames.filter fun n =>
    let s := n.toString
    s.startsWith "Percolator.Core" || s.startsWith "PercolatorCore"
  if !bad.isEmpty then
    throwError "Core import leak detected: {bad}"
  IO.println "[Zero-Core-Leak Audit PASSED] 0 Percolator.Core / PercolatorCore modules imported."

end Percolator.Matchers.Proofs
