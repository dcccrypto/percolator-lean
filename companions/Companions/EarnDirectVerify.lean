/-
  Companions.EarnDirectVerify: the `UInt64` money functions of `Companions.EarnDirect` return the numbers of `EarnDirectModel`, and in a state
  that can be reached (`Inv`) they do not fail. Each statement is about the function the entrypoint calls (`exitPlan`, `claimU`, `firmU`,
  `requireCover`), run in any machine state. Not part of the ELF.
-/
import Companions.EarnDirect
import Companions.EarnDirectModel
import LeanSVM.Verify

namespace Companions.EarnDirect.Verify

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify
open Percolator
open Companions.EarnDirect Companions.EarnDirectModel

theorem bps_den : BPS_DEN.toNat = BPS := rfl

/-- `mulDiv64` gives the floor when it fits, and leaves the machine state alone. -/
theorem md (a b d : UInt64) (s : SvmState) (hd : 0 < d.toNat) (h : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ q, mulDiv64 a b d s = .ok q s ∧ q.toNat = a.toNat * b.toNat / d.toNat := by
  have hne : d ≠ 0 := fun h0 => by subst h0; exact absurd hd (by decide)
  refine ⟨_, by rw [mulDiv64_eval, ite_eq_left ⟨hne, h⟩], ?_⟩
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {s : SvmState} (h : m s = .ok a s) : (m >>= f) s = f a s := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

theorem zero_iff (a : UInt64) : a = 0 ↔ a.toNat = 0 :=
  ⟨fun h => by subst h; rfl, fun h => UInt64.toNat_inj.mp (by rw [h]; rfl)⟩

/-- `navU` is `navNat`. -/
theorem navU_ok (R cap T : UInt64) (s : SvmState) (h : R.toNat ≤ T.toNat) :
    ∃ nav, navU R cap T s = .ok nav s ∧ nav.toNat = navNat R.toNat cap.toNat T.toNat := by
  unfold navU navNat
  by_cases h0 : T = 0
  · subst h0; exact ⟨0, rfl, by simp⟩
  · have hT : 0 < T.toNat := by have := mt (zero_iff T).mpr h0; omega
    have hle : R.toNat * cap.toNat / T.toNat ≤ cap.toNat := by
      have := Nat.div_le_div_right (c := T.toNat) (Nat.mul_le_mul_right cap.toNat h)
      rwa [Nat.mul_comm T.toNat, Nat.mul_div_cancel _ hT] at this
    have hb : (T == 0) = false := by simpa using h0
    simp only [hb]
    exact md _ _ _ s hT (Nat.lt_of_le_of_lt hle cap.toNat_lt)

/-- `satMulDiv` is the floor, cut off at the largest `UInt64`, and never fails. -/
theorem satMulDiv_ok (a b d : UInt64) (s : SvmState) :
    ∃ r, satMulDiv a b d s = .ok r s ∧ r.toNat = min (a.toNat * b.toNat / d.toNat) (2 ^ 64 - 1) := by
  unfold satMulDiv
  by_cases h0 : d.toNat = 0
  · have : d = 0 := (zero_iff d).mpr h0
    exact ⟨0, by simp [this, Pure.pure, SolanaM.pure], by simp [h0]⟩
  by_cases h1 : b.toNat = 0
  · have : b = 0 := (zero_iff b).mpr h1
    exact ⟨0, by simp [this, Pure.pure, SolanaM.pure], by simp [h1]⟩
  have b0 : (d == 0) = false := by simpa using mt (zero_iff d).mp h0
  have b1 : (b == 0) = false := by simpa using mt (zero_iff b).mp h1
  simp only [b0, b1, Bool.or_self]
  have hd : 0 < d.toNat := by omega
  have hb : 0 < b.toNat := by omega
  have hm : (a % d).toNat = a.toNat % d.toNat := UInt64.toNat_mod _ _
  have hq : (a / d).toNat = a.toNat / d.toNat := UInt64.toNat_div _ _
  have hr := Nat.mod_lt a.toNat hd
  have ht : (a % d).toNat * b.toNat / d.toNat < b.toNat := by
    rw [hm]; exact (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm b.toNat]; exact Nat.mul_lt_mul_of_pos_right hr hb)
  have nb := b.toNat_lt
  obtain ⟨t, e1, v1⟩ := md (a % d) b d s hd (by omega)
  have key : a.toNat * b.toNat / d.toNat = a.toNat / d.toNat * b.toNat + t.toNat := by
    rw [v1, hm]
    have e : a.toNat * b.toNat = a.toNat % d.toNat * b.toNat + a.toNat / d.toNat * b.toNat * d.toNat := by
      have := Nat.div_add_mod a.toNat d.toNat
      calc a.toNat * b.toNat = (d.toNat * (a.toNat / d.toNat) + a.toNat % d.toNat) * b.toNat := by rw [this]
        _ = _ := by rw [Nat.add_mul]; ac_rfl
    rw [e, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
  have mx : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have nt := t.toNat_lt
  have hs : ((0xffffffffffffffff : UInt64) - t).toNat = 2 ^ 64 - 1 - t.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), mx]
  simp only [Bool.false_eq_true, ite_false]
  rw [bind_ok e1]
  refine ⟨_, rfl, ?_⟩
  by_cases hle : a.toNat / d.toNat * b.toNat ≤ 2 ^ 64 - 1 - t.toNat
  · have hc : a / d ≤ (0xffffffffffffffff - t) / b := by
      rw [UInt64.le_iff_toNat_le, hq, UInt64.toNat_div, hs]
      exact (Nat.le_div_iff_mul_le hb).mpr hle
    rw [ite_eq_left hc, UInt64.toNat_add, UInt64.toNat_mul, hq, key]
    rw [Nat.mod_eq_of_lt (a := _ * _) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have hc : ¬ a / d ≤ (0xffffffffffffffff - t) / b := by
      rw [UInt64.le_iff_toNat_le, hq, UInt64.toNat_div, hs]
      exact fun h => hle ((Nat.le_div_iff_mul_le hb).mp h)
    rw [ite_eq_right hc, mx, key]; omega

theorem min_u (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split
  · next h => have := UInt64.lt_iff_toNat_lt.mp h; omega
  · next h => have := mt UInt64.lt_iff_toNat_lt.mpr h; omega

/-- `claimU` is the claim after `Sync`, for **any** NAV, mark and claim: it never fails. `H` is the mark's value of the tranche's shares before
    `satMulDiv` cuts it off. -/
theorem claimU_ok (nav hw C bps ss sd : UInt64) (H : Nat) (s : SvmState) (hb : bps.toNat ≤ BPS) (hH : hw.toNat = min H (2 ^ 64 - 1)) :
    ∃ c, claimU nav hw C bps ss sd s = .ok c s ∧
      c.toNat = C.toNat + bumpNat nav.toNat H C.toNat bps.toNat ss.toNat sd.toNat := by
  have n1 := nav.toNat_lt
  unfold claimU
  by_cases h1 : ss.toNat ≤ sd.toNat
  · refine ⟨C, ?_, by unfold bumpNat; simp [h1]⟩
    have : (decide (ss ≤ sd)) = true := by simpa using UInt64.le_iff_toNat_le.mpr h1
    simp [this, Pure.pure, SolanaM.pure]
  by_cases h2 : nav.toNat ≤ hw.toNat
  · refine ⟨C, ?_, by rw [bump_zero _ _ _ _ _ _ (by omega)]; rfl⟩
    have : (decide (nav ≤ hw)) = true := by simpa using UInt64.le_iff_toNat_le.mpr h2
    simp [this, Pure.pure, SolanaM.pure]
  have hH' : H = hw.toNat := by omega
  rw [hH']
  by_cases h3 : hw.toNat = 0
  · refine ⟨C, ?_, by unfold bumpNat; simp [h3]⟩
    have : hw = 0 := (zero_iff hw).mpr h3
    simp [this, Pure.pure, SolanaM.pure]
  by_cases h4 : nav.toNat ≤ C.toNat
  · refine ⟨C, ?_, by have := bump_le_room nav.toNat hw.toNat C.toNat bps.toNat ss.toNat sd.toNat; omega⟩
    have : (decide (nav ≤ C)) = true := by simpa using UInt64.le_iff_toNat_le.mpr h4
    simp [this, Pure.pure, SolanaM.pure]
  have b1 : (decide (ss ≤ sd)) = false := by simpa using fun h => h1 (UInt64.le_iff_toNat_le.mp h)
  have b2 : (decide (nav ≤ hw)) = false := by simpa using fun h => h2 (UInt64.le_iff_toNat_le.mp h)
  have b3 : (hw == 0) = false := by simpa using mt (zero_iff hw).mp h3
  have b4 : (decide (nav ≤ C)) = false := by simpa using fun h => h4 (UInt64.le_iff_toNat_le.mp h)
  simp only [b1, b2, b3, b4, Bool.or_self]
  have hs : (nav - hw).toNat = nav.toNat - hw.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have hr : (nav - C).toNat = nav.toNat - C.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  obtain ⟨p, e1, v1⟩ := satMulDiv_ok (nav - hw) C hw s
  have vp := min_u p (nav - hw)
  generalize hu : (if p < nav - hw then p else nav - hw) = u at *
  have hp : u.toNat = min (nav.toNat - hw.toNat) ((nav.toNat - hw.toNat) * C.toNat / hw.toNat) := by
    rw [vp, v1, hs]; omega
  have g2 : u.toNat * bps.toNat / BPS_DEN.toNat ≤ u.toNat := mul_div_le_left _ _ _ hb
  have nu := u.toNat_lt
  obtain ⟨q, e2, v2⟩ := md u bps BPS_DEN s (by decide) (by omega)
  have vq := min_u q (nav - C)
  refine ⟨_, by simp only [Bool.false_eq_true, ite_false]; rw [bind_ok e1, hu, bind_ok e2]; rfl, ?_⟩
  rw [UInt64.toNat_add, vq, hr, Nat.mod_eq_of_lt (by omega), v2, hp, bps_den]
  unfold bumpNat; rw [ite_eq_right h1]

/-- The two class values. -/
def classVal (cls : UInt8) (nav C : Nat) : Nat := if cls = 0 then seniorVal nav C else juniorVal nav C

/-- `valueU` is `valNat` of the class's value. -/
theorem valueU_ok (cls : UInt8) (x n nav C : UInt64) (s : SvmState) (hx : x.toNat ≤ n.toNat) (hn : 0 < n.toNat) :
    ∃ v, valueU cls x n nav C s = .ok v s ∧ v.toNat = valNat x.toNat (classVal cls nav.toNat C.toNat) n.toNat := by
  have hvs : (if nav < C then nav else C).toNat = min nav.toNat C.toNat := by
    split
    · next h => have := UInt64.lt_iff_toNat_lt.mp h; omega
    · next h => have := mt UInt64.lt_iff_toNat_lt.mpr h; omega
  have hsub : (nav - (if nav < C then nav else C)).toNat = nav.toNat - min nav.toNat C.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hvs]
  have hV : (if cls == 0 then (if nav < C then nav else C) else nav - (if nav < C then nav else C)).toNat = classVal cls nav.toNat C.toNat := by
    unfold classVal
    by_cases hc : cls = 0
    · simp only [hc, beq_self_eq_true, ite_true]; exact hvs
    · have hc' : (cls == 0) = false := by simpa using hc
      simp only [hc', hc, ite_false]; exact hsub
  unfold valueU
  have hle := val_le x.toNat (classVal cls nav.toNat C.toNat) n.toNat hx
  obtain ⟨v, e, hv⟩ := md x _ n s hn (by
    rw [hV]; exact Nat.lt_of_le_of_lt hle (by rw [← hV]; exact UInt64.toNat_lt _))
  exact ⟨v, e, by rw [hv, hV]; rfl⟩

/-- **`exitPlan` returns the model's numbers and does not fail**, for a class of value at most the NAV, as long as the exit is worth one atom.
    `σ` is any machine state; it is not changed. -/
theorem exitPlan_ok (cls : UInt8) (x n nav c R T cap : UInt64) (σ : SvmState) (hcap : 0 < cap.toNat)
    (hnav : nav.toNat = navNat R.toNat cap.toNat T.toNat) (hx : x.toNat ≤ n.toNat) (hn : 0 < n.toNat)
    (hv : 0 < valNat x.toNat (classVal cls nav.toNat c.toNat) n.toNat) :
    ∃ v q, exitPlan cls x n nav c T cap σ = .ok (v, q) σ ∧
      v.toNat = valNat x.toNat (classVal cls nav.toNat c.toNat) n.toNat ∧ q.toNat = burnNat v.toNat T.toNat cap.toNat := by
  obtain ⟨v, e3, v3⟩ := valueU_ok cls x n nav c σ hx hn
  rw [← v3] at hv
  have hcv : classVal cls nav.toNat c.toNat ≤ navNat R.toNat cap.toNat T.toNat := by
    rw [← hnav]; unfold classVal seniorVal juniorVal; split <;> omega
  have hq : v.toNat * T.toNat / cap.toNat ≤ R.toNat := by
    have := burn_le_R x.toNat n.toNat _ R.toNat T.toNat cap.toNat hn hx hcap hcv
    rw [← v3] at this; exact this
  obtain ⟨q, e4, v4⟩ := md v T cap σ hcap (Nat.lt_of_le_of_lt hq R.toNat_lt)
  have hv' : decide (v > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hv)
  refine ⟨v, q, ?_, v3, v4⟩
  unfold exitPlan
  rw [bind_ok e3, bind_ok (require_succeeds _ _ _ hv'), bind_ok e4]; rfl

/-- The books as a model state (`jd`, `pj`: the junior side, which `exitPlan` does not read). -/
def stOf (R T cap C mc mt ss sd sj jd pj : UInt64) : St :=
  ⟨R.toNat, T.toNat, cap.toNat, C.toNat, mc.toNat, mt.toNat, ss.toNat, sd.toNat, sj.toNat, jd.toNat, pj.toNat⟩

/-- **What `syncCfg` computes, for any books and any vault price**: the NAV, the mark's value and the claim after it are the model's, and none of
    the three can fail, whatever happened to the price. -/
theorem sync_ok (R T cap C mc mt bps ss sd sj jd pj : UInt64) (σ : SvmState) (hb : bps.toNat ≤ BPS) (hRT : R.toNat ≤ T.toNat) :
    ∃ nav hw c, navU R cap T σ = .ok nav σ ∧ satMulDiv R mc mt σ = .ok hw σ ∧ claimU nav hw C bps ss sd σ = .ok c σ ∧
      nav.toNat = (stOf R T cap C mc mt ss sd sj jd pj).nav ∧ c.toNat = (stOf R T cap C mc mt ss sd sj jd pj).claim bps.toNat ∧
      (nav > hw ↔ (stOf R T cap C mc mt ss sd sj jd pj).hw < (stOf R T cap C mc mt ss sd sj jd pj).nav) := by
  obtain ⟨nav, e1, v1⟩ := navU_ok R cap T σ hRT
  obtain ⟨hw, e2, v2⟩ := satMulDiv_ok R mc mt σ
  obtain ⟨c, e3, v3⟩ := claimU_ok nav hw C bps ss sd _ σ hb v2
  refine ⟨nav, hw, c, e1, e2, e3, v1, by rw [v3, v1]; rfl, ?_⟩
  have n1 := nav.toNat_lt
  show hw < nav ↔ R.toNat * mc.toNat / mt.toNat < navNat R.toNat cap.toNat T.toNat
  rw [UInt64.lt_iff_toNat_lt, ← v1, v2]; omega

/-- **A senior's exit in any state that can be reached**: `exitPlan` succeeds and gives exactly the model's `Ev.sexit x`: value and burn. -/
theorem senior_exitPlan (x R T cap C mc mt bps ss sd sj jd pj nav c : UInt64) (σ : SvmState)
    (hi : Inv (stOf R T cap C mc mt ss sd sj jd pj)) (hcap : 0 < cap.toNat) (h0 : 0 < x.toNat) (hx : x.toNat + sd.toNat ≤ ss.toNat)
    (hn : nav.toNat = (stOf R T cap C mc mt ss sd sj jd pj).nav) (hc : c.toNat = (stOf R T cap C mc mt ss sd sj jd pj).claim bps.toNat)
    (hv : 0 < valNat x.toNat ((stOf R T cap C mc mt ss sd sj jd pj).sv bps.toNat) ss.toNat) :
    ∃ v q, exitPlan 0 x ss nav c T cap σ = .ok (v, q) σ ∧
      v.toNat = valNat x.toNat ((stOf R T cap C mc mt ss sd sj jd pj).sv bps.toNat) ss.toNat ∧
      q.toNat = burnNat v.toNat T.toNat cap.toNat := by
  have _ := hi.1
  have e : classVal 0 nav.toNat c.toNat = (stOf R T cap C mc mt ss sd sj jd pj).sv bps.toNat := by rw [hn, hc]; rfl
  obtain ⟨v, q, e1, v1, v2⟩ := exitPlan_ok 0 x ss nav c R T cap σ hcap hn (by omega) (by omega) (by rw [e]; exact hv)
  exact ⟨v, q, e1, by rw [v1, e], v2⟩

/-- **A junior's exit**, the same: exactly `Ev.jexit x`. -/
theorem junior_exitPlan (x R T cap C mc mt bps ss sd sj jd pj nav c : UInt64) (σ : SvmState)
    (hi : Inv (stOf R T cap C mc mt ss sd sj jd pj)) (hcap : 0 < cap.toNat) (h0 : 0 < x.toNat) (hx : x.toNat ≤ pj.toNat)
    (hn : nav.toNat = (stOf R T cap C mc mt ss sd sj jd pj).nav) (hc : c.toNat = (stOf R T cap C mc mt ss sd sj jd pj).claim bps.toNat)
    (hv : 0 < valNat x.toNat ((stOf R T cap C mc mt ss sd sj jd pj).jv bps.toNat) sj.toNat) :
    ∃ v q, exitPlan 1 x sj nav c T cap σ = .ok (v, q) σ ∧
      v.toNat = valNat x.toNat ((stOf R T cap C mc mt ss sd sj jd pj).jv bps.toNat) sj.toNat ∧
      q.toNat = burnNat v.toNat T.toNat cap.toNat := by
  have h7 : pj.toNat + jd.toNat ≤ sj.toNat := hi.2.2.2.2.2.2
  have e : classVal 1 nav.toNat c.toNat = (stOf R T cap C mc mt ss sd sj jd pj).jv bps.toNat := by rw [hn, hc]; rfl
  obtain ⟨v, q, e1, v1, v2⟩ := exitPlan_ok 1 x sj nav c R T cap σ hcap hn (by omega) (by omega) (by rw [e]; exact hv)
  exact ⟨v, q, e1, by rw [v1, e], v2⟩

/-- `firmU` is `firmNat`. -/
theorem firmU_ok (vj sj pj : UInt64) (s : SvmState) (hp : pj.toNat ≤ sj.toNat) (hj : 0 < sj.toNat) :
    ∃ f, firmU vj sj pj s = .ok f s ∧ f.toNat = firmNat vj.toNat sj.toNat pj.toNat := by
  unfold firmU firmNat
  by_cases h0 : pj = 0
  · subst h0; refine ⟨vj, rfl, ?_⟩
    show _ = (sj.toNat - 0) * vj.toNat / sj.toNat
    rw [Nat.sub_zero, Nat.mul_div_cancel_left _ hj]
  · have hb : (pj == 0) = false := by simpa using h0
    simp only [hb]
    have hs := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hp)
    have hle := val_le (sj - pj).toNat vj.toNat sj.toNat (by omega)
    obtain ⟨f, e, hf⟩ := md (sj - pj) vj sj s hj (Nat.lt_of_le_of_lt hle vj.toNat_lt)
    refine ⟨f, ?_, by rw [hf, hs]⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_ok (checkedSub64_succeeds _ _ _ _ hp)]; exact e

/-- `requireCover` passes exactly when the juniors' value is at least `ceilBps claim minBps`. -/
theorem requireCover_ok_iff (vj C minBps : UInt64) (s : SvmState) (hb : minBps.toNat ≤ BPS) :
    requireCover vj C minBps s = .ok () s ↔ ceilBps C.toNat minBps.toNat ≤ vj.toNat := by
  have hlt : (C.toNat * minBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 := by
    rw [bps_den]
    have h1 : C.toNat * minBps.toNat ≤ C.toNat * BPS := Nat.mul_le_mul_left _ hb
    have h2 := C.toNat_lt
    unfold BPS at *; omega
  unfold requireCover
  rw [bind_ok (by rw [LeanSVM.Verify.DslArith.mulDiv64Ceil_eval, ite_eq_left ⟨by decide, hlt⟩]), require_ok_iff]
  simp only [and_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, bps_den]; rfl

/-- **What `InitTranche` checks is what `lock_over`, `open_soon` and `seniors_first` need**: none of its `UInt64` sums can wrap. -/
theorem init_bounds (wait lockup window every notice : UInt64)
    (h1 : wait > lockup) (h2 : wait ≤ MAX_WAIT) (h3 : every ≤ MAX_WAIT) (h4 : window ≤ every)
    (h5 : 2 * (window + lockup) ≤ every) (h6 : 2 * (wait + every) ≤ notice) :
    lockup.toNat < wait.toNat ∧ 2 * (window.toNat + lockup.toNat) ≤ every.toNat ∧
    2 * (wait.toNat + every.toNat) ≤ notice.toNat := by
  have m : MAX_WAIT.toNat = 1512000 := rfl
  have t : (2 : UInt64).toNat = 2 := rfl
  have h1' := UInt64.lt_iff_toNat_lt.mp h1
  rw [UInt64.le_iff_toNat_le] at h2 h3 h4 h5 h6
  rw [UInt64.toNat_mul, UInt64.toNat_add, t] at h5 h6
  omega

end Companions.EarnDirect.Verify
