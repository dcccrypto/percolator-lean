/-
  Companions.FastLaneVerify: what the fast lane's price rule can do (Companions/FastLane.lean), and that the program stores exactly that price.
-/
import Companions.FastLane
import Companions.FeedRelay

namespace Companions.FastLane
open Percolator

/-! ### On natural numbers -/

def midN (lo hi : Nat) : Nat := lo + (hi - lo) / 2
def roomN (p band : Nat) : Nat := p * band / 10000
def targetN (p band lo hi : Nat) : Nat := max (p - roomN p band) (min (midN lo hi) (p + roomN p band))

/-- The program's arithmetic is exact: no wrap for any price Core allows and any band `SetFast` allows. -/
theorem fastTargetU_eq (p band lo hi : UInt64) (hp : p.toNat ≤ 1000000000000) (hb : band.toNat ≤ 200) (hl : lo ≤ hi) (hh : hi.toNat ≤ 1000000000000) :
    (fastTargetU p band lo hi).toNat = targetN p.toNat band.toNat lo.toNat hi.toNat := by
  have hl' := UInt64.le_iff_toNat_le.mp hl
  have hmul : p.toNat * band.toNat ≤ 1000000000000 * 200 := Nat.mul_le_mul hp hb
  have hd : (p * band / BPS_DEN).toNat = roomN p.toNat band.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]; rfl
  have hdle : roomN p.toNat band.toNat ≤ p.toNat := by
    have : p.toNat * band.toNat ≤ p.toNat * 10000 := Nat.mul_le_mul_left _ (by omega)
    unfold roomN; omega
  have hm : (midU lo hi).toNat = midN lo.toNat hi.toNat := by
    have e : (hi - lo).toNat = hi.toNat - lo.toNat := UInt64.toNat_sub_of_le _ _ hl
    have e2 : ((hi - lo) / 2).toNat = (hi.toNat - lo.toNat) / 2 := by rw [UInt64.toNat_div, e]; rfl
    unfold midU midN; rw [UInt64.toNat_add, e2, Nat.mod_eq_of_lt (by omega)]
  have hmle : midN lo.toNat hi.toNat ≤ 1000000000000 := by unfold midN; omega
  unfold fastTargetU holdU targetN
  dsimp only
  generalize p * band / BPS_DEN = d at hd ⊢
  generalize midU lo hi = m at hm ⊢
  rw [← hm] at hmle ⊢
  rw [← hd] at hdle ⊢
  have ha : (p + d).toNat = p.toNat + d.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hs : (p - d).toNat = p.toNat - d.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hdle)
  have hup : (if m > p + d then p + d else m).toNat = min m.toNat (p.toNat + d.toNat) := by
    by_cases h : m > p + d
    · rw [if_pos h, ha]; have h' := UInt64.lt_iff_toNat_lt.mp h; rw [ha] at h'; omega
    · rw [if_neg h]; have h' : ¬ (p + d).toNat < m.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x); rw [ha] at h'; omega
  generalize (if m > p + d then p + d else m) = u at hup ⊢
  by_cases h : u < p - d
  · rw [if_pos h, hs]; rw [UInt64.lt_iff_toNat_lt, hs] at h; omega
  · rw [if_neg h]; rw [UInt64.lt_iff_toNat_lt, hs] at h; omega

/-- Whatever two stolen keys sign, the price stays within the band round the verified Pyth price. -/
theorem target_in_band (p band lo hi : Nat) : p - roomN p band ≤ targetN p band lo hi ∧ targetN p band lo hi ≤ p + roomN p band := by
  unfold targetN; omega

/-- Inside the band it is the mean of the two, between them. -/
theorem target_is_mid (p band lo hi : Nat) (h1 : p - roomN p band ≤ midN lo hi) (h2 : midN lo hi ≤ p + roomN p band) :
    targetN p band lo hi = midN lo hi := by unfold targetN; omega

theorem mid_between (lo hi : Nat) (h : lo ≤ hi) : lo ≤ midN lo hi ∧ midN lo hi ≤ hi := by unfold midN; omega

/-- One lying key moves the price by at most half of what the two may differ (15 bps): with an honest price `x` beside it, the mean is that close to `x`. -/
theorem one_liar (lo hi x : Nat) (hle : lo ≤ hi) (hx : x = lo ∨ x = hi) :
    2 * (max (midN lo hi) x - min (midN lo hi) x) ≤ hi - lo + 1 := by
  unfold midN; rcases hx with rfl | rfl <;> omega

/-! ### Source times never go back -/

/-- One accepted crank: the time of its price in ms, and whether it was a fast one. A fast one is newer than the last fast one and not older than the Pyth price it
    is held to; a Pyth one is not older than the last fast one. `last` is the relay's `fastMs`. -/
inductive Ev where
  | fast (ms pubSec : Nat)
  | pyth (pubSec : Nat)

def accepts (last : Nat) : Ev → Bool
  | .fast ms pub => decide (last < ms) && decide (pub ≤ ms / 1000)
  | .pyth pub => decide (last ≤ pub * 1000)
def next (last : Nat) : Ev → Nat
  | .fast ms _ => ms
  | .pyth _ => last
def timeOf : Ev → Nat
  | .fast ms _ => ms
  | .pyth pub => pub * 1000

/-- The program's test of a Pyth price is the model's. -/
theorem pythNewerU_eq (pub ms : UInt64) : pythNewerU pub ms = decide (ms.toNat ≤ pub.toNat * 1000) := by
  have h1000 : (1000 : UInt64).toNat = 1000 := rfl
  have hlt := ms.toNat_lt
  have hz : (ms % 1000 == 0) = decide (ms.toNat % 1000 = 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, h1000]; rfl
  have hc : (secCeilU ms).toNat = ms.toNat / 1000 + (if ms.toNat % 1000 = 0 then 0 else 1) := by
    unfold secCeilU; rw [hz]
    by_cases h : ms.toNat % 1000 = 0
    · simp only [h, decide_true, if_true, UInt64.toNat_add, UInt64.toNat_div, h1000, UInt64.toNat_zero]; omega
    · simp only [h, decide_false, if_false, Bool.false_eq_true, UInt64.toNat_add, UInt64.toNat_div, h1000]
      show (ms.toNat / 1000 + 1) % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]
  unfold pythNewerU
  apply decide_eq_decide.mpr
  rw [UInt64.le_iff_toNat_le, hc]; split <;> omega

/-- Every accepted crank after a fast one uses a price that is not older than it: nobody can pull the mark back with an old price, fast or Pyth. -/
theorem no_going_back : ∀ (l : List Ev) (last : Nat), (∀ pre e post, l = pre ++ e :: post → accepts (pre.foldl next last) e = true) →
    ∀ e ∈ l, last ≤ timeOf e := by
  intro l
  induction l with
  | nil => intro _ _ e he; cases he
  | cons a tl ih =>
    intro last h e he
    have ha : accepts last a = true := h [] a tl rfl
    have hstep : last ≤ next last a ∧ last ≤ timeOf a := by
      cases a with
      | fast ms pub => simp [accepts] at ha; simp only [next, timeOf]; omega
      | pyth pub => simp [accepts] at ha; simp only [next, timeOf]; omega
    rcases List.mem_cons.mp he with rfl | he'
    · exact hstep.2
    · have := ih (next last a) (fun pre x post hl => by have := h (a :: pre) x post (by rw [hl]; rfl); simpa using this) e he'
      omega

end Companions.FastLane
