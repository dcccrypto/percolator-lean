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

def coreFundCapK (oldP maxFundE6 dt remBudget : Nat) : Nat :=
  if min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0 then 0
  else min (oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / Percolator.FUND_DEN_K.toNat) (remBudget * Percolator.K_SCALE.toNat)

/-- The cap the relay works with (`coreFundCap`) is Core's own cap in K units, not a rounding of it. -/
theorem relay_cap_eq_core_cap (oldP maxFundE6 dt remBudget : Nat) :
    coreFundCap oldP maxFundE6 dt remBudget = coreFundCapK oldP maxFundE6 dt remBudget := by
  have hD : POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT = Percolator.FUND_DEN_K.toNat := by decide
  have hK : K_SCALE_NAT = Percolator.K_SCALE.toNat := by decide
  unfold coreFundCap coreMaxFundDelta coreFundCapK
  rw [hD, hK]
  by_cases hz : min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0
  · rw [ite_eq_left hz, ite_eq_left hz, Nat.zero_min]
  · rw [ite_eq_right hz, ite_eq_right hz]

theorem relay_fundK_le_core_cap (oldP maxFundE6 dt remBudget f : Nat)
    (hf : f ≤ coreFundCap oldP maxFundE6 dt remBudget) :
    f ≤ coreFundCapK oldP maxFundE6 dt remBudget := Nat.le_trans hf (Nat.le_of_eq (relay_cap_eq_core_cap oldP maxFundE6 dt remBudget))

/-- `unitsCeil` is `ceilK`: the runtime reserve is the model's. -/
theorem unitsCeil_eq (k : UInt64) : (unitsCeil k).toNat = ceilK k.toNat := by
  have hK : Percolator.K_SCALE.toNat = 10000 := by decide
  have hlt := k.toNat_lt
  unfold unitsCeil ceilK K_SCALE_NAT
  by_cases h : k % Percolator.K_SCALE = 0
  · have h' : k.toNat % 10000 = 0 := by rw [← hK, ← UInt64.toNat_mod, h]; rfl
    simp only [h, beq_self_eq_true, ite_true, UInt64.add_zero, UInt64.toNat_div, hK]; omega
  · have h' : k.toNat % 10000 ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, hK, h0]; rfl))
    have hb : (k % Percolator.K_SCALE == 0) = false := by simpa using h
    rw [hb, UInt64.toNat_add, UInt64.toNat_div, hK]
    show (k.toNat / 10000 + 1) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- `ceilK` against the amount it rounds: the statement is the signature below. -/
theorem ceilK_covers (x : Nat) : x ≤ ceilK x * K_SCALE_NAT ∧ ceilK x * K_SCALE_NAT < x + K_SCALE_NAT := by
  unfold ceilK K_SCALE_NAT; omega

/-- `payerExtra_covers`: the statement is the signature below. -/
theorem payerExtra_covers {oi raw sent r : UInt64} {s t : LeanSVM.SvmState} (hsp : 16 ≤ s.stackSp.toNat)
    (ho : 0 < oi.toNat) (hr : oi.toNat < raw.toNat) (hs : sent ≠ 0) (h : payerExtra oi raw sent s = .ok r t) :
    (oi.toNat * sent.toNat + raw.toNat - 1) / raw.toNat * raw.toNat * FUND_DEN_NAT ≤ (sent.toNat * FUND_DEN_NAT + r.toNat) * oi.toNat ∧
    (sent.toNat * FUND_DEN_NAT + r.toNat) * oi.toNat < (oi.toNat * sent.toNat + raw.toNat - 1) / raw.toNat * raw.toNat * FUND_DEN_NAT + oi.toNat := by
  have hD : FUND_DEN.toNat = FUND_DEN_NAT := by decide
  have hc : ¬ ((sent == 0 || decide (raw ≤ oi) || oi == 0) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, not_or]
    exact ⟨⟨hs, by omega⟩, fun h0 => by rw [h0] at ho; exact absurd ho (by decide)⟩
  unfold payerExtra at h
  rw [ite_eq_right hc] at h
  simp only [Bind.bind, LeanSVM.SolanaM.bind] at h
  split at h
  · rename_i m s1 hm
    obtain ⟨_, hmv, hsp1, _⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega) hm
    have h8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 8 ≤ _; omega))
    obtain ⟨_, hrv, _⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by rcases hsp1 with e | e <;> rw [e] <;> omega) h
    rw [hD] at hrv
    rw [← hmv]
    generalize hX : oi.toNat * sent.toNat = X at hmv
    have hlo : X ≤ m.toNat * raw.toNat := by
      have h1 := Nat.div_add_mod (X + raw.toNat - 1) raw.toNat
      have h2 := Nat.mod_lt (X + raw.toNat - 1) (by omega : 0 < raw.toNat)
      rw [← hmv, Nat.mul_comm] at h1; omega
    have hhi : m.toNat * raw.toNat < X + raw.toNat := by
      have h1 := Nat.div_mul_le_self (X + raw.toNat - 1) raw.toNat
      rw [← hmv] at h1; omega
    have hw : (m * raw - sent * oi).toNat = m.toNat * raw.toNat - X := by
      have hlt := raw.toNat_lt
      rw [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_mul, Nat.mul_comm sent.toNat, hX]
      generalize m.toNat * raw.toNat = Y at hlo hhi ⊢
      omega
    rw [hw] at hrv
    generalize hY : m.toNat * raw.toNat = Y at hlo hhi hrv ⊢
    have h1 := Nat.div_add_mod ((Y - X) * FUND_DEN_NAT + oi.toNat - 1) oi.toNat
    have h2 := Nat.mod_lt ((Y - X) * FUND_DEN_NAT + oi.toNat - 1) ho
    rw [← hrv] at h1
    have e1 : (sent.toNat * FUND_DEN_NAT + r.toNat) * oi.toNat = X * FUND_DEN_NAT + oi.toNat * r.toNat := by
      rw [Nat.add_mul, ← hX, Nat.mul_right_comm, Nat.mul_comm sent.toNat, Nat.mul_comm r.toNat]
    have e2 : Y * FUND_DEN_NAT = X * FUND_DEN_NAT + (Y - X) * FUND_DEN_NAT := by rw [← Nat.add_mul]; congr 1; omega
    rw [e1, e2]; omega
  · exact absurd h (by simp)

/-- `lossyPay_false`: the statement is the signature below. -/
theorem lossyPay_false {sent extra oiR rR : UInt64} (he : extra.toNat < 2 ^ 63) (h : lossyPay sent extra oiR rR = false) :
    16 * (extra.toNat + (if oiR < rR then FUND_DEN_NAT else 0)) < sent.toNat * FUND_DEN_NAT := by
  have hD : FUND_DEN.toNat = FUND_DEN_NAT := by decide
  have hN : FUND_DEN_NAT = 7200000 := by decide
  have h16 : (FUND_DEN / 16).toNat = 450000 := by decide
  unfold lossyPay at h
  rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_div, h16, UInt64.toNat_add] at h
  by_cases hr : oiR < rR
  · simp only [gt_iff_lt, hr, if_true, hD] at h ⊢; rw [hN] at h ⊢; omega
  · simp only [gt_iff_lt, hr, if_false, UInt64.toNat_zero] at h ⊢; rw [hN]; omega

end Companions.FeedRelay
