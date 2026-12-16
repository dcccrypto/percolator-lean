/-
  Companions.FeedRelayVerify: proofs about `Companions.FeedRelay` kept OUT of the program module (fix round 10). Adding a theorem to
  FeedRelay.lean changes the relay ELF (measured: 9411878f -> 51dff7cb with the two theorems below in that file, 9411878f again without
  them), so new proofs about the run model live here; the shipped ELF is unchanged.
-/
import Companions.FeedRelay

namespace Companions.FeedRelay

/-- Fix round 10: a landing's step budget never exceeds its move budget `f`. -/
theorem landX_le (f r l d : Nat) : landX f r l d ≤ f := by
  unfold landX; split <;> omega

/-- **far_hold_cost (fix round 10, council r10 #1)**: the cost of a hold at a halved slot (e.g. the far tracking hold). Statement and premises:
    spec §Theorems far_hold_cost. -/
theorem far_hold_cost (s : Nat × Nat) (sl : GSlot) (h0 : s.2 = 0) :
    distNat s.1 sl.x ≤ distNat (moveToward s.1 sl.x (gRoom s sl)) sl.x + sl.fH := by
  have hr : gRoom s sl ≤ sl.fH := by
    unfold gRoom landH; simp only [h0, ite_true]; exact landX_le _ _ _ _
  generalize gRoom s sl = r at hr
  unfold moveToward distNat; split <;> split <;> omega

/-- Fix round 10 (mutant `nodistcap`, an EQUIVALENT mutant since fix round 9): replacing the dt ≥ 2 hold threshold `min(holdCap, room)`
    by `room` (`pricePlanU`'s `thr`) changes no hold decision. A hold needs `near` (G15), and off a halved slot `near` is `dist < holdCap`
    (`nearU`; the far tracking hold `farTrackU` needs `halved`), where `min(holdCap, room) ≤ dist ↔ room ≤ dist`; at a halved slot both
    thresholds are `room`. `fT` is the far-hold test on `(halved, trackLim)` (runtime `farTrackU`, L10), false when not halved. -/
theorem nodistcap_equiv (fT : Bool → Bool → Bool) (hfT : ∀ t, fT false t = false) (dt minDt holdDt : Nat) (pu halved fits ow owW : Bool)
    (pCap rem need capHold fe d h room : Nat) :
    crankHolds dt minDt holdDt (decide (d < h) || fT halved (decide ((if halved then room else min h room) ≤ d))) pu halved
      (decide ((if halved then room else min h room) ≤ d)) fits ow owW pCap rem need capHold fe
    = crankHolds dt minDt holdDt (decide (d < h) || fT halved (decide (room ≤ d))) pu halved (decide (room ≤ d)) fits ow owW pCap rem need
      capHold fe := by
  cases halved with
  | true => simp
  | false =>
    simp only [hfT, Bool.or_false, Bool.false_eq_true, ite_false]
    by_cases hd : d < h
    · have e : decide (min h room ≤ d) = decide (room ≤ d) := by
        apply decide_eq_decide.mpr; omega
      rw [e]
    · simp [crankHolds, hd]

end Companions.FeedRelay
