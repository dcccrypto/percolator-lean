import Percolator.Core.Proofs.TradeOps
import Percolator.Core.Proofs.TradeMatcher
import Percolator.Core.Proofs.TradeMatcherNV
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.TradeAndLiq

Thin aggregator assembling `tradeAndLiq_complete : TradeAndLiqPromises` from
the lazy-split Op 10, Op 11, and Op 23 proof leaves.
-/
namespace Percolator.Core.Proofs

open Percolator.Core.Audit

theorem tradeAndLiq_complete : TradeAndLiqPromises :=
  ⟨refreshLegSafetyAndFrame_proved, refreshLegRejectsResolved_proved,
   tradeAuthSolvencyAndFrame_proved, tradeRejectsUnsignedOrAliased_proved,
   tradeWithMatcherAuthSolvencyAndFrame_proved, tradeWithMatcherRejectsUnsignedOrBadMatcher_proved,
   refreshLegSafetyAndFrameNV_proved, refreshLegRejectsResolvedNV_proved,
   tradeAuthSolvencyAndFrameNV_proved, tradeRejectsUnsignedOrAliasedNV_proved,
   tradeWithMatcherAuthSolvencyAndFrameNV_proved, tradeWithMatcherRejectsUnsignedOrBadMatcherNV_proved⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
