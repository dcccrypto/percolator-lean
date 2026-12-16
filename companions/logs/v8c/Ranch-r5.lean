import Companions.RiskControllerCapitalV8
open Companions.RiskController Companions.RiskController.CapitalV8 Companions.RiskController.ExitV7b
-- R9S numbers (fund_edge_instance): lock E0 7916.000150 at p0 = 100; W 300, L* 304, LP short 296.
#eval stressReqN 300000000 304000000 100000000 2000 500 1000000 10           -- lock at p0
-- anchor after K +18% (mark +9%): LP equity E0 - 296*18
#eval (7916000150 - 296 * 18000000 : Nat)
#eval stressReqN 300000000 304000000 109000000 2000 500 1000000 10           -- lock the anchor would need
-- after K +3.3% more since the anchor (K +21.5% of p0), mark 110.5: hand-off of alice's 2
#eval handReqN 298000000 2000000 0 0 110500000 500 1000000 10
#eval (7916000150 - 296 * 21500000 : Nat)
/-- The anchor at a case-3 Drain / receiver withdrawal is not a lock: the lock at the anchor mark exceeds the LP's equity there. -/
theorem anchor_not_locked : 2588000150 < stressReqN 300000000 304000000 109000000 2000 500 1000000 10 := by decide
/-- ... and the hand-off at +1.4% mark / +3.3% K since that anchor is not covered by the LP's equity (Core 107). -/
theorem handoff_refused_in_text_window : 1552000150 < handReqN 298000000 2000000 0 0 110500000 500 1000000 10 := by decide
-- The window_path hypothesis that fails for the re-anchored window is hlock at p0 := 109e6 (anchor_not_locked).
-- Literal long-LP reading of "price move + funding the pool's side has paid": LP long, Δp = -20%, longs pay 40%: x_lit = -20 + 40 = +20 (inside),
-- K - p0 = Δp + Σf(to longs) = -20 + (-40) = -60%: far outside the band.
example : let dp : Int := -20; let fToLongs : Int := -40; (dp + (-fToLongs) ≤ 20) ∧ (dp + fToLongs < -20) := by decide
