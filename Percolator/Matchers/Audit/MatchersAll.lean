import Percolator.Matchers.Audit.Matcher
import Percolator.Matchers.Audit.LimitMatcher
import Percolator.Matchers.Audit.OracleAmmMatcher

/-!
# Percolator.Matchers.Audit.MatchersAll

Combined master audit bundle covering all three companion matcher programs
(`Percolator.Matcher`, `Percolator.LimitMatcher`, `Percolator.OracleAmmMatcher`):
14 universal security promises paired 1-to-1 with 14 concrete outer-existential (`∃`)
non-vacuity witnesses (`*NV`).

Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Audit

/-- Master security bundle across all three companion matchers (14 promises + 14 `*NV`). -/
def MatchersAllPromises : Prop :=
  MatcherPromises ∧ LimitMatcherPromises ∧ OracleAmmPromises

end Percolator.Matchers.Audit
