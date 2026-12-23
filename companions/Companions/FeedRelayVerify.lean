/-
  Companions.FeedRelayVerify: theorems about `Companions.FeedRelay`, kept out of the program module (fix round 10): adding a theorem to
    FeedRelay.lean changes the relay ELF.
-/
import Companions.FeedRelay

namespace Companions.FeedRelay

/-- `landX_le`: the statement is the signature below. -/
theorem landX_le (f r l d : Nat) : landX f r l d ≤ f := by
  unfold landX; split <;> omega

/-- **far_hold_cost (`far_hold_cost`)**: statement and premises: spec §Theorems far_hold_cost. -/
theorem far_hold_cost (s : Nat × Nat) (sl : GSlot) (h0 : s.2 = 0) :
    distNat s.1 sl.x ≤ distNat (moveToward s.1 sl.x (gRoom s sl)) sl.x + sl.fH := by
  have hr : gRoom s sl ≤ sl.fH := by
    unfold gRoom landH; simp only [h0, ite_true]; exact landX_le _ _ _ _
  generalize gRoom s sl = r at hr
  unfold moveToward distNat; split <;> split <;> omega

/-- `nodistcap_equiv`: the statement is the signature below (mutant `nodistcap`). -/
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

def K_SCALE_NAT : Nat := 10_000

def coreFundCapK (oldP maxFundE6 dt remBudget : Nat) : Nat :=
  if min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0 then 0
  else min (oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / Percolator.FUND_DEN_K.toNat) (remBudget * K_SCALE_NAT)

theorem relay_fundK_le_core_cap (oldP maxFundE6 dt remBudget f : Nat)
    (hf : f ≤ coreFundCap oldP maxFundE6 dt remBudget) :
    f * K_SCALE_NAT ≤ coreFundCapK oldP maxFundE6 dt remBudget := by
  have hD : POS_SCALE_NAT * SLOTS_8H_NAT = Percolator.FUND_DEN_K.toNat * K_SCALE_NAT := by decide
  have hpos : 0 < Percolator.FUND_DEN_K.toNat := by decide
  unfold coreFundCap coreMaxFundDelta at hf
  unfold coreFundCapK
  by_cases hz : min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0
  · rw [ite_eq_left hz] at hf ⊢
    rw [Nat.le_zero.mp hf, Nat.zero_mul]; exact Nat.le_refl 0
  · rw [ite_eq_right hz] at hf ⊢
    have h1 := Nat.le_trans hf (Nat.min_le_left _ _)
    have h2 := Nat.le_trans hf (Nat.min_le_right _ _)
    refine Nat.le_min.mpr ⟨?_, Nat.mul_le_mul_right _ h2⟩
    rw [hD, ← Nat.div_div_eq_div_mul] at h1
    exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.div_mul_le_self _ _)

end Companions.FeedRelay
