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
/-- What answer 0 of `pushState` says, the one place where it is decided whether a price of our pushers counts: there is one, it is no older than `age` slots, and
    the pushers agreed on it at most `age` seconds ago. -/
theorem pushState_ok {cData fd : Ptr} {cur ts age : UInt64} {s t : SvmState} (h : pushState cData fd cur ts age s = .ok 0 t) :
    s.readU64 (fd + OracleAdapter.FeedOff.price) ≠ 0 ∧ s.readU64 (fd + OracleAdapter.FeedOff.publishSlot) ≤ cur ∧
      cur - s.readU64 (fd + OracleAdapter.FeedOff.publishSlot) ≤ age ∧ ts ≤ s.readU64 (fd + PushFeed.FeedOff.aggTime) + age := by
  unfold pushState at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  rename_i h4
  replace h := SvmPeel.bind_loadU64_ok h
  split at h
  · cases h
  rename_i h5
  have le {a b : UInt64} (x : ¬ a > b) : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun y => x (UInt64.lt_iff_toNat_lt.mpr y))
  exact ⟨by simpa using h1, le h3, le h4, le h5⟩

open LeanSVM LeanSVM.Verify Percolator in
/-- **The relay takes no price from a paused feed** (a pause writes price 0), and none that is too old, by slots or by the clock: what `Crank` asks of the record of
    a PushFeed feed before it moves a mark. -/
theorem checkPushFresh_ok {cData fd : Ptr} {cur ts : UInt64} {s t : SvmState} (h : checkPushFresh cData fd cur ts s = .ok () t) :
    0 < (s.readU64 (fd + OracleAdapter.FeedOff.price)).toNat ∧ s.readU64 (fd + OracleAdapter.FeedOff.publishSlot) ≤ cur ∧
      cur - s.readU64 (fd + OracleAdapter.FeedOff.publishSlot) ≤ s.readU64 (cData + CfgOff.maxSourceAge) ∧
      ts ≤ s.readU64 (fd + PushFeed.FeedOff.aggTime) + s.readU64 (cData + CfgOff.maxSourceAge) := by
  unfold checkPushFresh at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨r, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨c, -⟩ := (require_ok_iff ..).mp h
  have c : r = 0 := by simpa using c
  subst c
  obtain ⟨a, b, c, d⟩ := pushState_ok h1
  exact ⟨Nat.pos_of_ne_zero fun x => a (UInt64.toNat_inj.mp (by simpa using x)), b, c, d⟩

open LeanSVM LeanSVM.Verify Percolator in
/-- The same, said the other way round. -/
theorem paused_feed_refused {cData fd : Ptr} {cur ts : UInt64} {s : SvmState} (hp : s.readU64 (fd + OracleAdapter.FeedOff.price) = 0) :
    ∀ t, checkPushFresh cData fd cur ts s ≠ .ok () t := by
  intro t h; have := (checkPushFresh_ok h).1; rw [hp] at this; exact absurd this (by decide)

/-! ### The mark of a user's market waits, and it never runs -/

/-- **While the pool's closes are due the mark stays where it is.** -/
theorem waits_stays {cData : LeanSVM.Ptr} {mark target waits paid r : UInt64} {s t : LeanSVM.SvmState} (hn : waits ≠ 0)
    (h : pacedTarget cData mark target waits paid s = .ok r t) : r = mark := by
  unfold pacedTarget at h
  rw [if_pos (by simpa using hn)] at h
  obtain ⟨_, _, _, h⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp h
  cases h; rfl

/-- **A crank during a wait does not take the slot from the crank that follows the closes.** Core takes one update a slot. The gate holds every crank that finds the mark waiting
    (`handleCrank` gives it `holdDt` for `minFundDt`, and the price unchanged) until `holdDt` slots after the last one that landed, whatever funding is owed. -/
theorem wait_takes_no_slot {dt holdDt : UInt64} (h : dt.toNat < holdDt.toNat) (ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : UInt64) :
    crankHoldsU dt holdDt holdDt true true ha tl ft ow owW pCap remBudget need capHold fe = true := by
  rw [crankHoldsU_eq]; simp [crankHolds, gateRefuses, h]

/-- **While there are positions the mark goes towards what the pushers agree on, and nothing else.** -/
theorem aimU_open (mark lim raw : UInt64) : aimU mark lim raw 0 = raw := by simp [aimU]

/-- In an empty market it goes to a price between the mark and the one that they agree on: never away from it, never past it. -/
theorem aimU_between {mark lim raw empty : UInt64} (hm : mark ≠ 0) :
    min mark.toNat raw.toNat ≤ (aimU mark lim raw empty).toNat ∧ (aimU mark lim raw empty).toNat ≤ max mark.toNat raw.toNat := by
  unfold aimU
  split
  · omega
  · rw [if_neg (by simpa using hm)]
    simp only
    split <;> rename_i h <;> (first | have h := UInt64.lt_iff_toNat_lt.mp h | have h := Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x)) <;>
      split <;> rename_i g <;> (first | have g := UInt64.lt_iff_toNat_lt.mp g | have g := Nat.le_of_not_lt fun x => g (UInt64.lt_iff_toNat_lt.mpr x)) <;>
      first | omega | (split <;> rename_i k <;> (first | have k := UInt64.lt_iff_toNat_lt.mp k | have k := Nat.le_of_not_lt fun x => k (UInt64.lt_iff_toNat_lt.mpr x)) <;> omega)

/-- An agreement for which the mark was paid already pays nothing: **as long as the pushers do not agree anew, `paidNow` is 0.** -/
theorem paid_once {cData fd : LeanSVM.Ptr} {now r : UInt64} {s t : LeanSVM.SvmState}
    (hs : (s.readU64 (fd + PushFeed.FeedOff.aggCount)).toUInt32 = s.readU32 (cData + CfgOff.paceAgg)) (h : paidNow cData fd now s = .ok r t) : r = 0 := by
  unfold paidNow at h
  obtain ⟨a, s1, ha, h⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp h
  obtain ⟨b, s2, hb, h⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp h
  cases ha; cases hb
  rw [if_pos (by simpa using hs)] at h
  cases h; rfl

/-- An agreement pays for the slots since the crank that paid before, and for 25 at most. -/
theorem paidU_le (now seen : UInt64) : (paidU now seen).toNat ≤ now.toNat - seen.toNat ∧ (paidU now seen).toNat ≤ PAY_SLOTS.toNat := by
  unfold paidU
  split
  · simp
  · rename_i h
    have h := Nat.lt_of_not_le fun x => h (UInt64.le_iff_toNat_le.mpr x)
    have e : (now - seen).toNat = now.toNat - seen.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h))
    split <;> rename_i g
    · have g := UInt64.lt_iff_toNat_lt.mp g; omega
    · have g := Nat.le_of_not_lt fun x => g (UInt64.lt_iff_toNat_lt.mpr x); omega

/-- What cranks in the slots `l` are paid for at most, one after the other, each with a new agreement. -/
def paidIn (seen : UInt64) : List UInt64 → Nat
  | [] => 0
  | now :: l => if now ≤ seen then paidIn seen l else (paidU now seen).toNat + paidIn now l

theorem paidIn_le : ∀ (l : List UInt64) (seen hi : UInt64), (∀ c ∈ l, c ≤ hi) → seen ≤ hi → paidIn seen l ≤ hi.toNat - seen.toNat
  | [], _, _, _, _ => by simp [paidIn]
  | now :: l, seen, hi, h, hs => by
    have h1 := UInt64.le_iff_toNat_le.mp (h now (by simp)); have h2 := UInt64.le_iff_toNat_le.mp hs
    unfold paidIn
    split
    · exact paidIn_le l seen hi (fun c m => h c (by simp [m])) hs
    · rename_i g
      have g := Nat.lt_of_not_le fun x => g (UInt64.le_iff_toNat_le.mpr x)
      have := (paidU_le now seen).1
      have := paidIn_le l now hi (fun c m => h c (by simp [m])) (h now (by simp))
      omega

/-- **In any time, from slot `lo` to slot `hi`, the mark is paid for no more slots than that, and 25**: whatever the pushers did before, however many agreements come. -/
theorem window_pays : ∀ (l : List UInt64) (seen lo hi : UInt64), (∀ c ∈ l, lo ≤ c ∧ c ≤ hi) → paidIn seen l ≤ hi.toNat - lo.toNat + PAY_SLOTS.toNat
  | [], _, _, _, _ => by simp [paidIn]
  | now :: l, seen, lo, hi, h => by
    have h1 := UInt64.le_iff_toNat_le.mp (h now (by simp)).1; have h2 := UInt64.le_iff_toNat_le.mp (h now (by simp)).2
    unfold paidIn
    split
    · exact window_pays l seen lo hi (fun c m => h c (by simp [m]))
    · have := (paidU_le now seen).2
      have := paidIn_le l now hi (fun c m => (h c (by simp [m])).2) (h now (by simp)).2
      omega

/-- Up to the largest price that the relay takes (`MAX_PRICE`) the sums here do not wrap. -/
theorem most_nat {mark : UInt64} (hm : mark.toNat ≤ 1000000000000) : (mark * PAY_SLOTS + PACE_DIV).toNat = mark.toNat * 25 + 1500 := by
  have h1 : PAY_SLOTS.toNat = 25 := rfl
  have h2 : PACE_DIV.toNat = 1500 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_mul, h1, h2]; omega

/-- **The room is never more than one full payment (25 slots, a sixtieth of the mark) and one unit, however long nothing moved, and never more than what was left and what
    the agreement pays now.** -/
theorem paceRoomU_le {mark left paid : UInt64} (hm : mark.toNat ≤ 1000000000000) (hp : paid.toNat ≤ PAY_SLOTS.toNat) :
    (paceRoomU mark left paid).toNat ≤ mark.toNat * 25 + 1500 ∧ (paceRoomU mark left paid).toNat ≤ left.toNat + mark.toNat * paid.toNat := by
  have hm' := most_nat hm
  have h1 : PAY_SLOTS.toNat = 25 := rfl
  have hk : mark.toNat * paid.toNat ≤ mark.toNat * 25 := Nat.mul_le_mul_left _ (by omega)
  unfold paceRoomU
  simp only
  split <;> rename_i h
  · have h := UInt64.lt_iff_toNat_lt.mp h
    have e : (left + mark * paid).toNat = left.toNat + mark.toNat * paid.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; omega
    split <;> rename_i g
    · have g := UInt64.lt_iff_toNat_lt.mp g; omega
    · have g := Nat.le_of_not_lt fun x => g (UInt64.lt_iff_toNat_lt.mpr x); omega
  · have h := Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x); omega

/-- What the mark went and what stays are together no more than the room: **a slot is not paid for twice.** -/
theorem restU_le {room went gap np : UInt64} (hw : went.toNat * 1500 < 18446744073709551616) :
    (restU room went gap np).toNat + (if went.toNat * 1500 < room.toNat then went.toNat * 1500 else 0) ≤ room.toNat := by
  have h2 : PACE_DIV.toNat = 1500 := rfl
  have e : (went * PACE_DIV).toNat = went.toNat * 1500 := by rw [UInt64.toNat_mul, h2]; exact Nat.mod_eq_of_lt hw
  unfold restU
  simp only
  by_cases h : went * PACE_DIV < room
  · have h' := UInt64.lt_iff_toNat_lt.mp h; rw [e] at h'
    have d : (room - went * PACE_DIV).toNat = room.toNat - went.toNat * 1500 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]
    rw [if_pos h, if_pos h']
    split
    · rw [UInt64.toNat_mod, d]; have := Nat.mod_le (room.toNat - went.toNat * 1500) PACE_DIV.toNat; omega
    · rw [d]; omega
  · have h' : ¬ went.toNat * 1500 < room.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr (by rw [e]; exact x))
    rw [if_neg h, if_neg h']
    split <;> simp

/-- **When the mark has arrived less than one unit is left**: a quiet market saves nothing up. -/
theorem nothing_saved {room went gap np : UInt64} (h : gap * 2000 ≤ np) : (restU room went gap np).toNat < 1500 := by
  unfold restU
  simp only [if_pos h]
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (by decide)

/-- **No new agreement, no move**: with less than a unit left the mark stays where it is, whatever `target` is. -/
theorem no_agreement_no_move {mark target left : UInt64} (hl : left.toNat < 1500) :
    towardsU mark target (paceRoomU mark left 0 / PACE_DIV) = mark := by
  have h2 : PACE_DIV.toNat = 1500 := rfl
  have hr : (paceRoomU mark left 0).toNat < 1500 ∨ paceRoomU mark left 0 = left := by
    unfold paceRoomU; simp only [UInt64.mul_zero, UInt64.add_zero]
    split
    · exact Or.inr rfl
    · rename_i g; have g := Nat.le_of_not_lt fun x => g (UInt64.lt_iff_toNat_lt.mpr x); left; omega
  have hz : paceRoomU mark left 0 / PACE_DIV = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, h2]
    rcases hr with h | h
    · simpa using Nat.div_eq_of_lt h
    · rw [h]; simpa using Nat.div_eq_of_lt hl
  rw [hz]; unfold towardsU
  split
  · split
    · rename_i g; exact absurd (UInt64.lt_iff_toNat_lt.mp g) (by simp)
    · simp
  · split
    · rename_i g; exact absurd (UInt64.lt_iff_toNat_lt.mp g) (by simp)
    · simp

/-- The mark goes towards the feed's price, not past it, and by `room` at most. -/
theorem towardsU_near (mark target room : UInt64) :
    (min mark.toNat target.toNat ≤ (towardsU mark target room).toNat ∧ (towardsU mark target room).toNat ≤ max mark.toNat target.toNat) ∧
      (towardsU mark target room).toNat ≤ mark.toNat + room.toNat ∧ mark.toNat ≤ (towardsU mark target room).toNat + room.toNat := by
  have hm := mark.toNat_lt; have ht := target.toNat_lt
  unfold towardsU
  split <;> rename_i h
  · have h := UInt64.lt_iff_toNat_lt.mp h
    have e : (target - mark).toNat = target.toNat - mark.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    split <;> rename_i g
    · have g := UInt64.lt_iff_toNat_lt.mp g; omega
    · have g := Nat.le_of_not_lt fun x => g (UInt64.lt_iff_toNat_lt.mpr x)
      have a : (mark + room).toNat = mark.toNat + room.toNat := by rw [UInt64.toNat_add]; omega
      omega
  · have h := Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    have e : (mark - target).toNat = mark.toNat - target.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)
    split <;> rename_i g
    · have g := UInt64.lt_iff_toNat_lt.mp g; omega
    · have g := Nat.le_of_not_lt fun x => g (UInt64.lt_iff_toNat_lt.mpr x)
      have a : (mark - room).toNat = mark.toNat - room.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      omega

end Companions.FeedRelay
