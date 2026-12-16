-- fix round 11 self-attack P1 (SELF-ATTACK.md in ~/leanmig/lanes/lean-feedrelay-fix11): a kernel-checked example for one hypothesis of T1H
-- (`trk_hold_dist_bound`; the statement is spec §Theorems T1H): the slot below satisfies every hypothesis except the last, `hfar`, and the
-- mark ends beyond H. Run: lake env lean tests/FeedRelaySA11.lean
import Companions.FeedRelay
open Companions.FeedRelay
-- Runtime-consistent slot (farTrackU's own guards hold: 2·fH < fF, fH < hd): H = 10, v = 2, hd = 5, fH = 2, fF = 5, lr = lrH = 0.
-- Numbers: mark 10 from xPrev, target moved 2, fH = 2, fF = 5, hd = 5, H = 10, lr = lrH = 0; only `hfar` fails (10 + 2 > 5 + 5).
def sl0 : GSlot := { x := 1012, fH := 2, rmF := 5, fF := 5, hd := 5, farOk := true, minFundDt := 1, holdDt := 2, fits := true, owes := false, owesW := false, pCap := 0, remBudget := 0, need := 0, capHold := 0, fundE6 := 0 }
-- start: mark 1000, previous target 1010 (dist 10 = H), k = 0 (halved slot)
#eval (gHeld (1000, 0) sl0, gStep (1000, 0) sl0, distNat (gStep (1000, 0) sl0).1 sl0.x)
example : distNat (gStep (1000, 0) sl0).1 sl0.x > 10 := by decide +kernel
