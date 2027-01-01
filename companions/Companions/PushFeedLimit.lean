/-
  Companions.PushFeedLimit
    What the limited price of a PushFeed feed can do (`limitU`, `limitSlotU` in Companions/PushFeed.lean; `limitFeed_ok` in
    Companions/PushFeedVerify.lean says that the program stores exactly these).
-/
import Companions.PushFeed

namespace Companions.PushFeed.Limit
open Companions.PushFeed
open Percolator

/-- The slots that count for one step. -/
def cnt (dt : Nat) : Nat := min dt 150

/-- `limitU` on natural numbers. -/
def limitN (lim raw dt : Nat) : Nat :=
  if lim = 0 then (if 10000 ≤ raw then raw else 0)
  else if lim ≤ raw then min raw (lim + lim * cnt dt / 1500) else max raw (lim - lim * cnt dt / 1500)

/-- The program's arithmetic is exact: no wrap for any price Core allows. -/
theorem limitU_eq (lim raw dt : UInt64) (hl : lim.toNat ≤ 1000000000000) (hr : raw.toNat ≤ 1000000000000) :
    (limitU lim raw dt).toNat = limitN lim.toNat raw.toNat dt.toNat := by
  have hd : (if dt < LIM_SLOTS then dt else LIM_SLOTS).toNat = cnt dt.toNat := by
    have e : LIM_SLOTS.toNat = 150 := rfl
    unfold cnt; split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt, e] at h <;> omega
  have hc : cnt dt.toNat ≤ 150 := Nat.min_le_right _ _
  have hm : (lim * (if dt < LIM_SLOTS then dt else LIM_SLOTS) / LIM_DIV).toNat = lim.toNat * cnt dt.toNat / 1500 := by
    have hp : lim.toNat * cnt dt.toNat ≤ 1000000000000 * 150 := Nat.mul_le_mul hl hc
    rw [UInt64.toNat_div, UInt64.toNat_mul, hd, Nat.mod_eq_of_lt (by omega)]; rfl
  have hroom : lim.toNat * cnt dt.toNat / 1500 ≤ lim.toNat := by
    have : lim.toNat * cnt dt.toNat ≤ lim.toNat * 1500 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h0 : (lim == 0) = decide (lim.toNat = 0) := by
    rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
  unfold limitU limitN
  dsimp only
  generalize (lim * (if dt < LIM_SLOTS then dt else LIM_SLOTS) / LIM_DIV) = room at hm ⊢
  generalize lim.toNat * cnt dt.toNat / 1500 = k at hm hroom ⊢
  rw [h0]
  by_cases hz : lim.toNat = 0
  · have e : LIM_FIRST_MIN.toNat = 10000 := rfl
    simp only [hz, decide_true, if_true]
    by_cases h : raw ≥ LIM_FIRST_MIN
    · rw [if_pos h, if_pos (by have := UInt64.le_iff_toNat_le.mp h; omega)]
    · rw [if_neg h, if_neg (by intro h2; exact h (UInt64.le_iff_toNat_le.mpr (by omega)))]; rfl
  · simp only [hz, decide_false, if_false, Bool.false_eq_true]
    by_cases hge : raw ≥ lim
    · have hge' := UInt64.le_iff_toNat_le.mp hge
      rw [if_pos hge, if_pos hge']
      have es : (raw - lim).toNat = raw.toNat - lim.toNat := UInt64.toNat_sub_of_le _ _ hge
      split <;> rename_i h
      · have h' := UInt64.lt_iff_toNat_lt.mp h
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have h' : ¬ room.toNat < (raw - lim).toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
        omega
    · have hge' : ¬ lim.toNat ≤ raw.toNat := fun x => hge (UInt64.le_iff_toNat_le.mpr x)
      rw [if_neg hge, if_neg hge']
      have es : (lim - raw).toNat = lim.toNat - raw.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      split <;> rename_i h
      · have h' := UInt64.lt_iff_toNat_lt.mp h
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
      · have h' : ¬ room.toNat < (lim - raw).toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
        omega

/-- The limited price lies between the old one and the quorum price. -/
theorem limit_between (lim raw dt : Nat) (h : lim ≠ 0) :
    min lim raw ≤ limitN lim raw dt ∧ limitN lim raw dt ≤ max lim raw := by
  unfold limitN; rw [if_neg h]; split <;> omega

/-- One step, up and down: at most `cnt dt` parts in 1,500. -/
theorem limit_step (lim raw dt : Nat) (h : lim ≠ 0) :
    1500 * limitN lim raw dt ≤ lim * (1500 + cnt dt) ∧ lim * (1500 - cnt dt) ≤ 1500 * limitN lim raw dt := by
  have hc : cnt dt ≤ 150 := Nat.min_le_right _ _
  have hk : 1500 * (lim * cnt dt / 1500) ≤ lim * cnt dt := Nat.mul_div_le _ _
  have e1 : lim * (1500 + cnt dt) = 1500 * lim + lim * cnt dt := by rw [Nat.mul_add]; omega
  have e2 : lim * (1500 - cnt dt) = 1500 * lim - lim * cnt dt := by rw [Nat.mul_sub]; omega
  rw [e1, e2]
  unfold limitN; rw [if_neg h]
  generalize lim * cnt dt = m at hk ⊢
  generalize m / 1500 = k at hk ⊢
  split <;> omega

/-- One step is never more than 10 %, whatever the gap, the pause or the price behind it. -/
theorem limit_step_tenth (lim raw dt : Nat) (h : lim ≠ 0) :
    10 * limitN lim raw dt ≤ 11 * lim ∧ 9 * lim ≤ 10 * limitN lim raw dt := by
  obtain ⟨h1, h2⟩ := limit_step lim raw dt h
  have hc : cnt dt ≤ 150 := Nat.min_le_right _ _
  have a1 : lim * (1500 + cnt dt) ≤ lim * 1650 := Nat.mul_le_mul_left _ (by omega)
  have a2 : lim * 1350 ≤ lim * (1500 - cnt dt) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- It gets to the quorum price: while they differ, a step with room for one unit moves. -/
theorem limit_progress (lim raw dt : Nat) (h : lim ≠ 0) (hne : raw ≠ lim) (hr : 1500 ≤ lim * cnt dt) : limitN lim raw dt ≠ lim := by
  have : 1 ≤ lim * cnt dt / 1500 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  unfold limitN; rw [if_neg h]; split <;> omega

/-! ### It never sticks (`limRaw`) -/

theorem limRaw_ge (raw : UInt64) : 10 ≤ (limRaw raw).toNat := by
  have e : LIM_LEAST.toNat = 10 := rfl
  unfold limRaw; split
  · omega
  · rename_i h; exact Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr (by omega))

/-- From 10 units a price of at least 10 units leaves the limited price at 10 or more. -/
theorem limit_floor (lim raw dt : Nat) (h : 10 ≤ lim) (hr : 10 ≤ raw) : 10 ≤ limitN lim raw dt := by
  have := (limit_between lim raw dt (by omega)).1; omega

/-- **The limited price can always move again**: every run of posts as the program takes them (`limRaw`: 10 units or more) leaves it at 10 or
    more, and from there a step after `LIM_SLOTS` slots moves whenever the quorum price differs. -/
theorem limit_never_stuck (lim raw dt : Nat) (h : 10 ≤ lim) (hne : raw ≠ lim) (hd : 150 ≤ dt) : limitN lim raw dt ≠ lim := by
  refine limit_progress lim raw dt (by omega) hne ?_
  have : cnt dt = 150 := Nat.min_eq_right hd
  rw [this]; omega

/-! ### Any run of posts -/

/-- The limited price, the slot from which the limit counts, and (ghost) the slots that were used. -/
structure St where
  lim : Nat
  slot : Nat
  used : Nat

/-- One accepted quorum at slot `now` with the price `raw` (`limitFeed`). -/
def step (s : St) (e : Nat × Nat) : St :=
  let next := limitN s.lim e.1 (e.2 - s.slot)
  if next = s.lim ∧ e.1 ≠ s.lim then s else ⟨next, e.2, s.used + cnt (e.2 - s.slot)⟩

def run (s : St) (l : List (Nat × Nat)) : St := l.foldl step s

theorem step_pos (s : St) (e : Nat × Nat) (h : s.lim ≠ 0) (hr : e.1 ≠ 0) : (step s e).lim ≠ 0 := by
  unfold step; dsimp only; split
  · exact h
  · have := (limit_between s.lim e.1 (e.2 - s.slot) h).1; show limitN _ _ _ ≠ 0; omega

/-- **The move limit over any run** (any number of posts, in any slots, with any quorum prices): with `D` used slots the limited price
    fell by at most `D / 1500` of its start value, and rose at most to `1500 / (1500 - D)` of it. -/
theorem run_bound (l : List (Nat × Nat)) (hr : ∀ e ∈ l, e.1 ≠ 0) : ∀ s : St, s.lim ≠ 0 →
    (run s l).lim ≠ 0 ∧ s.used ≤ (run s l).used ∧
    s.lim * (1500 - ((run s l).used - s.used)) ≤ 1500 * (run s l).lim ∧
    (run s l).lim * (1500 - ((run s l).used - s.used)) ≤ 1500 * s.lim := by
  induction l with
  | nil => intro s h; refine ⟨h, Nat.le_refl _, ?_, ?_⟩ <;> simp [run] <;> omega
  | cons e l ih =>
    intro s h
    have hp := step_pos s e h (hr e (by simp))
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun x hx => hr x (by simp [hx])) (step s e) hp
    have er : run s (e :: l) = run (step s e) l := rfl
    rw [er]
    generalize run (step s e) l = t at h1 h2 h3 h4 ⊢
    by_cases hh : limitN s.lim e.1 (e.2 - s.slot) = s.lim ∧ e.1 ≠ s.lim
    · have : step s e = s := by unfold step; dsimp only; rw [if_pos hh]
      rw [this] at h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    · have es : step s e = ⟨limitN s.lim e.1 (e.2 - s.slot), e.2, s.used + cnt (e.2 - s.slot)⟩ := by unfold step; dsimp only; rw [if_neg hh]
      rw [es] at h2 h3 h4
      obtain ⟨u, d⟩ := limit_step s.lim e.1 (e.2 - s.slot) h
      dsimp only at h2 h3 h4
      have hc : cnt (e.2 - s.slot) ≤ 150 := Nat.min_le_right _ _
      generalize limitN s.lim e.1 (e.2 - s.slot) = m at u d h3 h4
      generalize cnt (e.2 - s.slot) = c at *
      refine ⟨h1, by omega, ?_, ?_⟩
      · by_cases hD : t.used - s.used ≥ 1500
        · have : 1500 - (t.used - s.used) = 0 := by omega
          rw [this]; omega
        · obtain ⟨g, hg⟩ : ∃ g, 1500 - (t.used - s.used) = g := ⟨_, rfl⟩
          have e1 : 1500 - (t.used - (s.used + c)) = g + c := by omega
          have hgc : g + c ≤ 1500 := by omega
          rw [e1] at h3; rw [hg]
          -- lim (1500-c) ≤ 1500 m,  m (g+c) ≤ 1500 t
          have a1 : s.lim * (1500 - c) * (g + c) ≤ 1500 * (1500 * t.lim) := by
            calc s.lim * (1500 - c) * (g + c) ≤ 1500 * m * (g + c) := Nat.mul_le_mul_right _ d
              _ = 1500 * (m * (g + c)) := Nat.mul_assoc _ _ _
              _ ≤ _ := Nat.mul_le_mul_left _ h3
          have a2 : 1500 * g ≤ (1500 - c) * (g + c) := by
            obtain ⟨z, hz⟩ : ∃ z, 1500 = g + c + z := ⟨1500 - (g + c), by omega⟩
            have : 1500 - c = g + z := by omega
            rw [this, hz]
            have : (g + z) * (g + c) = (g + c + z) * g + z * c := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            omega
          have a3 : 1500 * (s.lim * g) ≤ 1500 * (1500 * t.lim) := by
            calc 1500 * (s.lim * g) = s.lim * (1500 * g) := by rw [Nat.mul_left_comm]
              _ ≤ s.lim * ((1500 - c) * (g + c)) := Nat.mul_le_mul_left _ a2
              _ = s.lim * (1500 - c) * (g + c) := (Nat.mul_assoc _ _ _).symm
              _ ≤ _ := a1
          exact Nat.le_of_mul_le_mul_left a3 (by decide)
      · by_cases hD : t.used - s.used ≥ 1500
        · have : 1500 - (t.used - s.used) = 0 := by omega
          rw [this]; omega
        · obtain ⟨g, hg⟩ : ∃ g, 1500 - (t.used - s.used) = g := ⟨_, rfl⟩
          have e1 : 1500 - (t.used - (s.used + c)) = g + c := by omega
          have hgc : g + c ≤ 1500 := by omega
          rw [e1] at h4; rw [hg]
          -- t (g+c) ≤ 1500 m, 1500 m ≤ lim (1500+c)
          have a1 : t.lim * (g + c) ≤ s.lim * (1500 + c) := Nat.le_trans h4 u
          have a2 : g * (1500 + c) ≤ 1500 * (g + c) := by
            have : g * c ≤ 1500 * c := Nat.mul_le_mul_right _ (by omega)
            simp only [Nat.mul_add]; omega
          have hpos : 0 < 1500 + c := by omega
          have a3 : t.lim * g * (1500 + c) ≤ 1500 * s.lim * (1500 + c) := by
            calc t.lim * g * (1500 + c) = t.lim * (g * (1500 + c)) := Nat.mul_assoc _ _ _
              _ ≤ t.lim * (1500 * (g + c)) := Nat.mul_le_mul_left _ a2
              _ = 1500 * (t.lim * (g + c)) := Nat.mul_left_comm _ _ _
              _ ≤ 1500 * (s.lim * (1500 + c)) := Nat.mul_le_mul_left _ a1
              _ = _ := (Nat.mul_assoc _ _ _).symm
          exact Nat.le_of_mul_le_mul_right a3 hpos

theorem run_floor (l : List (Nat × Nat)) (hr : ∀ e ∈ l, 10 ≤ e.1) : ∀ s : St, 10 ≤ s.lim → 10 ≤ (run s l).lim := by
  induction l with
  | nil => intro s h; exact h
  | cons e l ih =>
    intro s h
    refine ih (fun x hx => hr x (by simp [hx])) (step s e) ?_
    unfold step; dsimp only; split
    · exact h
    · exact limit_floor _ _ _ h (hr e (by simp))

/-- The slots of a run never go back. -/
def ordered : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | p, e :: l => p ≤ e.2 ∧ ordered e.2 l

/-- The used slots are real slots: a run that ends by slot `T` uses at most the slots since the clock of its start. -/
theorem run_used (l : List (Nat × Nat)) : ∀ (s : St) (p T : Nat), s.slot ≤ p → p ≤ T → ordered p l → (∀ e ∈ l, e.2 ≤ T) →
    (run s l).used + s.slot ≤ s.used + T ∧ (run s l).slot ≤ T := by
  induction l with
  | nil => intro s p T h1 h2 _ _; simp only [run, List.foldl]; omega
  | cons e l ih =>
    intro s p T h1 h2 ho ht
    obtain ⟨ho1, ho2⟩ := ho
    have he := ht e (by simp)
    have er : run s (e :: l) = run (step s e) l := rfl
    rw [er]
    have hc : cnt (e.2 - s.slot) ≤ e.2 - s.slot := Nat.min_le_left _ _
    have hs : (step s e).slot ≤ e.2 ∧ (step s e).used + s.slot ≤ s.used + (step s e).slot := by
      unfold step; dsimp only; split <;> (try dsimp only) <;> omega
    have := ih (step s e) e.2 T hs.1 he ho2 (fun x hx => ht x (by simp [hx]))
    omega

/-- **The limit in slots.** In any run that starts with a post at slot `a` and ends by slot `b`, the used slots are at most
    `150 + (b - a)`: the first post can use one minute that was saved before it, never more. With `run_bound`: in one minute
    (`b - a = 150`) the limited price falls by at most 20 % and rises by at most 25 %, and a feed that is posted to every few slots
    moves by about 10 %. -/
theorem run_used_window (e : Nat × Nat) (l : List (Nat × Nat)) (s : St) (b : Nat) (_h : s.slot ≤ e.2) (hb : e.2 ≤ b)
    (ho : ordered e.2 l) (ht : ∀ x ∈ l, x.2 ≤ b) :
    (run s (e :: l)).used ≤ s.used + 150 + (b - e.2) ∨ step s e = s := by
  by_cases hh : limitN s.lim e.1 (e.2 - s.slot) = s.lim ∧ e.1 ≠ s.lim
  · right; unfold step; dsimp only; rw [if_pos hh]
  · left
    have es : step s e = ⟨limitN s.lim e.1 (e.2 - s.slot), e.2, s.used + cnt (e.2 - s.slot)⟩ := by unfold step; dsimp only; rw [if_neg hh]
    have er : run s (e :: l) = run (step s e) l := rfl
    have hc : cnt (e.2 - s.slot) ≤ 150 := Nat.min_le_right _ _
    have := run_used l (step s e) e.2 b (by rw [es]; exact Nat.le_refl _) hb ho ht
    rw [er]; rw [es] at this ⊢; dsimp only at this; omega

/-! Examples (the kernel computes them): a price that trebles at once, a rug, a rug after a long silence, one post per slot. -/
example : limitN 1000000 3000000 150 = 1100000 ∧ limitN 1000000 3000000 75 = 1050000 := by decide
example : limitN 1000000 50000 150 = 900000 ∧ limitN 1000000 50000 100000 = 900000 := by decide
example : limitN 9 1000000 100000 = 9 ∧ limitN 10 1000000 150 = 11 := by decide
example : limitN 0 5000 0 = 0 ∧ limitN 0 10000 0 = 10000 := by decide
example : (run ⟨1000000, 0, 0⟩ ((List.range 150).map fun i => (3000000, i + 1))).lim ≤ 1105171 := by decide +kernel

end Companions.PushFeed.Limit
