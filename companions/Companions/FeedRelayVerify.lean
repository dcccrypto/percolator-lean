/-
  Companions.FeedRelayVerify: theorems about `Companions.FeedRelay`, kept out of the program module (fix round 10): adding a theorem to
    FeedRelay.lean changes the relay ELF.
-/
import Companions.FeedRelay
import LeanSVM.Verify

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
  else min (oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / Companions.OldOracle.FUND_DEN.toNat) (remBudget * Percolator.K_SCALE.toNat)

/-- The statement is the signature below. -/
theorem relay_cap_eq_core_cap (oldP maxFundE6 dt remBudget : Nat) :
    coreFundCap oldP maxFundE6 dt remBudget = coreFundCapK oldP maxFundE6 dt remBudget := by
  have hD : POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT = Companions.OldOracle.FUND_DEN.toNat := by decide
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

/-- Reserve and `ceilK`: the statement is the signature below. -/
theorem ceilK_covers (x : Nat) : x ≤ ceilK x * K_SCALE_NAT ∧ ceilK x * K_SCALE_NAT < x + K_SCALE_NAT := by
  unfold ceilK K_SCALE_NAT; omega

/-- `chargeN`: the model of `payerCharge`. -/
def chargeN (oi raw sent mv : Nat) (up : Bool) : Nat :=
  if up then (oi * (mv + sent) + raw - 1) / raw - (oi * mv + raw - 1) / raw
  else if mv < sent then oi * mv / raw + (oi * (sent - mv) + raw - 1) / raw
  else oi * mv / raw - oi * (mv - sent) / raw

/-- `chargeN_near`: the statement is the signature below. -/
theorem chargeN_near (oi raw sent mv : Nat) (up : Bool) (hr : 0 < raw) :
    oi * sent < chargeN oi raw sent mv up * raw + raw ∧ chargeN oi raw sent mv up * raw < oi * sent + raw := by
  have hf (x : Nat) : x / raw * raw ≤ x ∧ x < x / raw * raw + raw := by
    have h1 := Nat.div_add_mod x raw; have h2 := Nat.mod_lt x hr; rw [Nat.mul_comm] at h1; omega
  have hc (x : Nat) : x ≤ (x + raw - 1) / raw * raw ∧ (x + raw - 1) / raw * raw < x + raw := by
    have := hf (x + raw - 1); omega
  unfold chargeN
  split
  · have h1 := hc (oi * (mv + sent)); have h2 := hc (oi * mv)
    rw [Nat.sub_mul]; rw [Nat.mul_add] at h1 ⊢; omega
  · split
    · rename_i h
      have h1 := hf (oi * mv); have h2 := hc (oi * (sent - mv))
      have e : oi * sent = oi * mv + oi * (sent - mv) := by rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.add_mul]; omega
    · have h1 := hf (oi * mv); have h2 := hf (oi * (mv - sent))
      have e : oi * mv = oi * sent + oi * (mv - sent) := by rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.sub_mul]; omega

/-- `payerCharge_eq`: the statement is the signature below. -/
theorem payerCharge_eq {oi raw sent mv r : UInt64} {up : Bool} {s t : LeanSVM.SvmState} (hsp : 16 ≤ s.stackSp.toNat)
    (ho : oi.toNat < raw.toNat) (hw : mv.toNat + sent.toNat < 2 ^ 64) (h : payerCharge oi raw sent mv up s = .ok r t) :
    r.toNat = chargeN oi.toNat raw.toNat sent.toNat mv.toNat up := by
  have hraw := raw.toNat_lt
  have h8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 8 ≤ _; omega))
  have mono {x y : Nat} (h : x ≤ y) : x / raw.toNat ≤ y / raw.toNat := Nat.div_le_div_right h
  unfold payerCharge at h; unfold chargeN
  cases up
  · simp only [Bool.false_eq_true, ite_false, Bind.bind, LeanSVM.SolanaM.bind, Pure.pure, LeanSVM.SolanaM.pure] at h ⊢
    split at h
    · rename_i b s1 hb
      obtain ⟨_, hbv, hs1, _⟩ := LeanSVM.Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hb
      have hs1' : 8 ≤ s1.stackSp.toNat := by rcases hs1 with e | e <;> rw [e] <;> omega
      by_cases hlt : mv < sent
      · have hltN := UInt64.lt_iff_toNat_lt.mp hlt
        rw [ite_eq_left hlt] at h; rw [ite_eq_left hltN]
        simp only [LeanSVM.SolanaM.bind, LeanSVM.SolanaM.pure] at h
        split at h
        · rename_i n s2 hn
          obtain ⟨_, hnv, _⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hs1' hn
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hnv
          simp only [LeanSVM.SvmStep.ok.injEq] at h
          rw [← h.1, UInt64.toNat_add, hbv, hnv, Nat.mod_eq_of_lt]
          have a1 : oi.toNat * mv.toNat / raw.toNat ≤ mv.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
          have a2 : (oi.toNat * (sent.toNat - mv.toNat) + raw.toNat - 1) / raw.toNat ≤ sent.toNat - mv.toNat := by
            have : oi.toNat * (sent.toNat - mv.toNat) + (sent.toNat - mv.toNat) ≤ raw.toNat * (sent.toNat - mv.toNat) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ho
            apply Nat.lt_succ_iff.mp; rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_comm (sent.toNat - mv.toNat)]; omega
          omega
        · exact absurd h (by simp)
      · have hgeN : ¬ mv.toNat < sent.toNat := fun x => hlt (UInt64.lt_iff_toNat_lt.mpr x)
        rw [ite_eq_right hlt] at h; rw [ite_eq_right hgeN]
        simp only [LeanSVM.SolanaM.bind, LeanSVM.SolanaM.pure] at h
        split at h
        · rename_i n s2 hn
          obtain ⟨_, hnv, _⟩ := LeanSVM.Math.mulDiv64_ok_spec _ _ _ _ _ _ hs1' hn
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hnv
          simp only [LeanSVM.SvmStep.ok.injEq] at h
          have hle := mono (Nat.mul_le_mul_left oi.toNat (Nat.sub_le mv.toNat sent.toNat))
          rw [← h.1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hbv, hnv]
        · exact absurd h (by simp)
    · exact absurd h (by simp)
  · simp only [ite_true, Bind.bind, LeanSVM.SolanaM.bind, Pure.pure, LeanSVM.SolanaM.pure] at h ⊢
    split at h
    · rename_i b s1 hb
      obtain ⟨_, hbv, hs1, _⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega) hb
      have hs1' : 8 ≤ s1.stackSp.toNat := by rcases hs1 with e | e <;> rw [e] <;> omega
      split at h
      · rename_i n s2 hn
        obtain ⟨_, hnv, _⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hs1' hn
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hw] at hnv
        simp only [LeanSVM.SvmStep.ok.injEq] at h
        have hle := mono (show oi.toNat * mv.toNat + raw.toNat - 1 ≤ oi.toNat * (mv.toNat + sent.toNat) + raw.toNat - 1 by rw [Nat.mul_add]; omega)
        rw [← h.1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hbv, hnv]
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- `payerExtra_covers`: the statement is the signature below. -/
theorem payerExtra_covers {oi raw sent c r : UInt64} {s t : LeanSVM.SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (ho : 0 < oi.toNat) (hraw : raw.toNat < 2 ^ 63) (hlo : oi.toNat * sent.toNat < c.toNat * raw.toNat + raw.toNat)
    (hhi : c.toNat * raw.toNat < oi.toNat * sent.toNat + raw.toNat) (h : payerExtra oi raw sent c s = .ok r t) :
    let carryLess : Int := if c * raw - sent * oi < raw then sent.toNat * FUND_DEN_NAT + r.toNat else sent.toNat * FUND_DEN_NAT - r.toNat
    (c.toNat * raw.toNat * FUND_DEN_NAT : Int) ≤ carryLess * oi.toNat ∧ carryLess * oi.toNat < c.toNat * raw.toNat * FUND_DEN_NAT + oi.toNat := by
  have hD : FUND_DEN.toNat = FUND_DEN_NAT := by decide
  have h1' : (c * raw - sent * oi).toNat = (c.toNat * raw.toNat + (2 ^ 64 - oi.toNat * sent.toNat % 2 ^ 64)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_mul, Nat.mul_comm sent.toNat]; omega
  have h2' : (sent * oi - c * raw).toNat = (oi.toNat * sent.toNat + (2 ^ 64 - c.toNat * raw.toNat % 2 ^ 64)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_mul, Nat.mul_comm sent.toNat]; omega
  have eX : (sent.toNat * FUND_DEN_NAT : Int) * oi.toNat = (oi.toNat * sent.toNat : Nat) * FUND_DEN_NAT := by push_cast; ac_rfl
  unfold payerExtra at h
  generalize hX : oi.toNat * sent.toNat = X at hlo hhi h1' h2' eX
  generalize hY : c.toNat * raw.toNat = Y at hlo hhi h1' h2'
  have eY : (c.toNat * raw.toNat * FUND_DEN_NAT : Int) = (Y : Nat) * FUND_DEN_NAT := by rw [← hY]; push_cast; rfl
  intro carryLess
  by_cases hb : c * raw - sent * oi < raw
  · have hbN := UInt64.lt_iff_toNat_lt.mp hb
    have hd : X ≤ Y ∧ (c * raw - sent * oi).toNat = Y - X := by rw [h1'] at hbN ⊢; omega
    rw [ite_eq_left hb] at h
    obtain ⟨_, hrv, _⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hsp h
    rw [hD, hd.2] at hrv
    have q1 := Nat.div_add_mod ((Y - X) * FUND_DEN_NAT + oi.toNat - 1) oi.toNat
    have q2 := Nat.mod_lt ((Y - X) * FUND_DEN_NAT + oi.toNat - 1) ho
    rw [← hrv] at q1
    have eZ : (Y - X) * FUND_DEN_NAT = Y * FUND_DEN_NAT - X * FUND_DEN_NAT := Nat.sub_mul _ _ _
    have eZ' : X * FUND_DEN_NAT ≤ Y * FUND_DEN_NAT := Nat.mul_le_mul_right _ hd.1
    have ec : carryLess * oi.toNat = ((X * FUND_DEN_NAT + oi.toNat * r.toNat : Nat) : Int) := by
      simp only [carryLess, ite_eq_left hb]; rw [Int.add_mul, eX]; push_cast; rw [Int.mul_comm (r.toNat : Int)]
    have n1 : Y * FUND_DEN_NAT ≤ X * FUND_DEN_NAT + oi.toNat * r.toNat := by omega
    have n2 : X * FUND_DEN_NAT + oi.toNat * r.toNat < Y * FUND_DEN_NAT + oi.toNat := by omega
    rw [ec, eY]; exact ⟨by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr n1, by rw [← Int.natCast_mul, ← Int.natCast_add]; exact Int.ofNat_lt.mpr n2⟩
  · have hbN : ¬ (c * raw - sent * oi).toNat < raw.toNat := fun x => hb (UInt64.lt_iff_toNat_lt.mpr x)
    have hd : Y < X ∧ (sent * oi - c * raw).toNat = X - Y := by rw [h1'] at hbN; rw [h2']; omega
    rw [ite_eq_right hb] at h
    obtain ⟨_, hrv, _⟩ := LeanSVM.Math.mulDiv64_ok_spec _ _ _ _ _ _ hsp h
    rw [hD, hd.2] at hrv
    have q1 := Nat.div_add_mod ((X - Y) * FUND_DEN_NAT) oi.toNat
    have q2 := Nat.mod_lt ((X - Y) * FUND_DEN_NAT) ho
    rw [← hrv] at q1
    have eZ : (X - Y) * FUND_DEN_NAT = X * FUND_DEN_NAT - Y * FUND_DEN_NAT := Nat.sub_mul _ _ _
    have eZ' : Y * FUND_DEN_NAT ≤ X * FUND_DEN_NAT := Nat.mul_le_mul_right _ (Nat.le_of_lt hd.1)
    have ec : carryLess * oi.toNat = ((X * FUND_DEN_NAT : Nat) : Int) - ((oi.toNat * r.toNat : Nat) : Int) := by
      simp only [carryLess, ite_eq_right hb]; rw [Int.sub_mul, eX]; push_cast; rw [Int.mul_comm (r.toNat : Int)]
    have n1 : Y * FUND_DEN_NAT + oi.toNat * r.toNat ≤ X * FUND_DEN_NAT := by omega
    have n2 : X * FUND_DEN_NAT < Y * FUND_DEN_NAT + oi.toNat + oi.toNat * r.toNat := by omega
    rw [ec, eY]; exact ⟨Int.le_sub_right_of_add_le (by rw [← Int.natCast_mul, ← Int.natCast_add]; exact Int.ofNat_le.mpr n1), Int.sub_right_lt_of_lt_add (by rw [← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_add]; exact Int.ofNat_lt.mpr n2)⟩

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

/-! ### Prices of PushFeed -/

open LeanSVM LeanSVM.Verify Percolator in
/-- **The relay takes no price from a paused feed** (a pause writes price 0), and none that is too old: what `Crank` asks of the record of a
    PushFeed feed before it moves a mark. -/
theorem checkPushFresh_ok {cData fd : Ptr} {cur : UInt64} {s t : SvmState} (h : checkPushFresh cData fd cur s = .ok () t) :
    0 < (s.readU64 (fd + OracleAdapter.FeedOff.price)).toNat ∧ s.readU64 (fd + OracleAdapter.FeedOff.publishSlot) ≤ cur ∧
      cur - s.readU64 (fd + OracleAdapter.FeedOff.publishSlot) ≤ s.readU64 (cData + CfgOff.maxSourceAge) := by
  unfold checkPushFresh at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨h1, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨h2, _⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  exact ⟨by simpa using UInt64.lt_iff_toNat_lt.mp h1.1, h1.2, h2⟩

open LeanSVM LeanSVM.Verify Percolator in
/-- The same, said the other way round. -/
theorem paused_feed_refused {cData fd : Ptr} {cur : UInt64} {s : SvmState} (hp : s.readU64 (fd + OracleAdapter.FeedOff.price) = 0) :
    ∀ t, checkPushFresh cData fd cur s ≠ .ok () t := by
  intro t h; have := (checkPushFresh_ok h).1; rw [hp] at this; exact absurd this (by decide)

end Companions.FeedRelay
