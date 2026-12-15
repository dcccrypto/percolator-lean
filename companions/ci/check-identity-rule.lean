/- CI (FeedRelay fix round 4): the relay root and launcher v8 FeedRegistry apply ONE source-identity rule.
   Kernel-checked equalities: the 176 B entry layout, the Chainlink / Switchboard controller offsets, the drift check `ctlState`
   (definitionally equal), and the relay's accepted source types (Pyth push feeds only). The launcher's own acceptance guards and the
   registration format / PDA code are compared as text by `ci/check-identity-rule.sh`, which runs this file first.
   Run: `lake env lean ci/check-identity-rule.lean` (any mismatch fails). -/
import Companions.FeedRelay
import Companions.Launcher
namespace Companions.IdentityRuleSync
open Companions Percolator
theorem entry_layout_eq :
    FeedRelay.EntOff.size = Launcher.EntOff.size ∧ FeedRelay.EntOff.feedAccount = Launcher.EntOff.feedAccount ∧
    FeedRelay.EntOff.feedOwner = Launcher.EntOff.feedOwner ∧ FeedRelay.EntOff.feedId = Launcher.EntOff.feedId ∧
    FeedRelay.EntOff.ctl1 = Launcher.EntOff.ctl1 ∧ FeedRelay.EntOff.ctl2 = Launcher.EntOff.ctl2 ∧
    FeedRelay.EntOff.feedType = Launcher.EntOff.feedType ∧ FeedRelay.EntOff.status = Launcher.EntOff.status ∧
    FeedRelay.EntOff.shard = Launcher.EntOff.shard ∧ FeedRelay.EntOff.regSlot = Launcher.EntOff.regSlot := by
  decide
theorem controller_offsets_eq :
    FeedRelay.CL_OWNER = Launcher.CL_OWNER ∧ FeedRelay.CL_WRITER = Launcher.CL_WRITER ∧
    FeedRelay.SB_AUTHORITY = Launcher.SB_AUTHORITY ∧ FeedRelay.SB_FEEDHASH = Launcher.SB_FEEDHASH := by
  decide
theorem ctlState_eq : FeedRelay.ctlState = Launcher.ctlState := rfl
/-- The relay registers and serves exactly the type launcher v8 accepts (`RegisterFeed` and `checkRelayOracle` require `FEED_PYTH_V2`;
    the text guards are checked in `check-identity-rule.sh`). -/
theorem accepted_types_eq_pyth (t : UInt8) : FeedRelay.relayAcceptsType t = true ↔ t = OracleAdapter.FEED_PYTH_V2 :=
  FeedRelay.relayAcceptsType_iff t
end Companions.IdentityRuleSync
#print axioms Companions.IdentityRuleSync.entry_layout_eq
#print axioms Companions.IdentityRuleSync.controller_offsets_eq
#print axioms Companions.IdentityRuleSync.ctlState_eq
#print axioms Companions.IdentityRuleSync.accepted_types_eq_pyth
