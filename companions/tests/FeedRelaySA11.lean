-- Example for T1H (`trk_hold_dist_bound`, spec §Theorems T1H): a slot that meets every hypothesis except `hfar`. Run: lake env lean tests/FeedRelaySA11.lean
import Companions.FeedRelay
open Companions.FeedRelay
-- slot `sl0`: `farTrackU`'s own guards hold (2·fH < fF, fH < hd); H = 10, v = 2, hd = 5, fH = 2, fF = 5, lr = lrH = 0
def sl0 : GSlot := { x := 1012, fH := 2, rmF := 5, fF := 5, hd := 5, farOk := true, minFundDt := 1, holdDt := 2, fits := true, owes := false, owesW := false, pCap := 0, remBudget := 0, need := 0, capHold := 0, fundE6 := 0 }
-- start: mark 1000, previous target 1010 (distance 10 = H), k = 0 (halved slot)
#eval (gHeld (1000, 0) sl0, gStep (1000, 0) sl0, distNat (gStep (1000, 0) sl0).1 sl0.x)
example : distNat (gStep (1000, 0) sl0).1 sl0.x > 10 := by decide +kernel
