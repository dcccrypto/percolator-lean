import Companions.RiskController
import Companions.RiskControllerExitV8

/-! # RC v8: the runtime exit decisions are the proven route

`exitCase` and `splitJ` (Companions/RiskController.lean, called verbatim by Trade / Split / Drain) compute, on the U64 caps the
handlers read (`legCloseCapU64` = `ExitV8.ccap` = `ExitV8.lcc` under the Core invariants, `ExitV8.ccap_eq`), the first step of
`ExitV8.route`. `ExitV8.solo_exit_v8` proves only that, under the Core invariants, that route's Core kernel calls take the holder's leg to
flat; it has no capital hypotheses (settle / fee / IM refusals 107 / 108 and oracle freshness are outside it). -/

namespace ExitV8.Link
open Companions.RiskController

/-- `exitCase` over Nat. -/
def caseN (lpOpp : Bool) (q c : Nat) : Nat :=
  if !lpOpp then 0 else if c = 0 then 1 else if c = q ∨ q + 2 ≤ c then 3 else if c + 2 ≤ q then 4 else 5

/-- `splitJ` over Nat. -/
def splitJN (q c : Nat) : Nat := if 4 ≤ c then q + 2 - c else q

theorem exitCase_toNat (lpOpp : Bool) (q c : UInt64) (hq : q.toNat < 2 ^ 63) (hc : c.toNat < 2 ^ 63) :
    (exitCase lpOpp q c).toNat = caseN lpOpp q.toNat c.toNat := by
  have e2 : (q + 2).toNat = q.toNat + 2 := by
    rw [UInt64.toNat_add]; simp; omega
  have e2c : (c + 2).toNat = c.toNat + 2 := by
    rw [UInt64.toNat_add]; simp; omega
  have b0 : (c == 0) = decide (c.toNat = 0) := by
    by_cases h : c.toNat = 0
    · have : c = 0 := UInt64.toNat_inj.mp (by simpa using h)
      simp [this]
    · have : c ≠ 0 := fun e => h (by simp [e])
      simp [this, h]
  have bq : (c == q) = decide (c.toNat = q.toNat) := by
    by_cases h : c.toNat = q.toNat
    · simp [UInt64.toNat_inj.mp h]
    · have : c ≠ q := fun e => h (by simp [e])
      simp [this, h]
  have g1 : decide (c ≥ q + 2) = decide (q.toNat + 2 ≤ c.toNat) := by
    simp [UInt64.le_iff_toNat_le, e2]
  have g2 : decide (c + 2 ≤ q) = decide (c.toNat + 2 ≤ q.toNat) := by
    simp [UInt64.le_iff_toNat_le, e2c]
  have c0 : ((c == 0) = true) = (c.toNat = 0) := propext (by rw [b0]; simp)
  have c3 : ((c == q || decide (c ≥ q + 2)) = true) = (c.toNat = q.toNat ∨ q.toNat + 2 ≤ c.toNat) :=
    propext (by rw [Bool.or_eq_true, bq, g1]; simp)
  have c4 : (c + 2 ≤ q) = (c.toNat + 2 ≤ q.toNat) := propext (by
    constructor
    · intro h; have := UInt64.le_iff_toNat_le.mp h; omega
    · intro h; exact UInt64.le_iff_toNat_le.mpr (by omega))
  unfold exitCase caseN
  cases lpOpp
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, c0, c3, c4]
    by_cases a : c.toNat = 0
    · simp [a]
    · by_cases b : c.toNat = q.toNat ∨ q.toNat + 2 ≤ c.toNat
      · simp [a, b]
      · by_cases d : c.toNat + 2 ≤ q.toNat
        · simp [a, b, d]
        · simp [a, b, d]

theorem splitJ_toNat (q c : UInt64) (hq : q.toNat < 2 ^ 63) (hc : c.toNat < 2 ^ 63)
    (h5 : caseN true q.toNat c.toNat = 5) : (splitJ q c).toNat = splitJN q.toNat c.toNat := by
  unfold caseN at h5
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h5
  have hcq : c.toNat + 1 = q.toNat ∨ q.toNat + 1 = c.toNat := by
    by_cases a : c.toNat = 0 <;> by_cases b : (c.toNat = q.toNat ∨ q.toNat + 2 ≤ c.toNat) <;>
      by_cases d : c.toNat + 2 ≤ q.toNat <;> simp only [a, b, d, ↓reduceIte] at h5 <;> omega
  unfold splitJ splitJN
  by_cases h4 : 4 ≤ c.toNat
  · have : c ≥ 4 := UInt64.le_iff_toNat_le.mpr (by simpa using h4)
    simp only [this, ↓reduceIte, h4]
    rw [UInt64.toNat_sub_of_le]
    · rw [UInt64.toNat_add]; simp; omega
    · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_add]; simp; omega
  · have : ¬ c ≥ 4 := fun x => h4 (by have := UInt64.le_iff_toNat_le.mp x; simpa using this)
    simp only [this, ↓reduceIte, h4]

/-- The runtime case is the route's first step (lpOpp = the LP holds a leg on the other side). -/
theorem route_of_case (s : St) (q c : Nat) (hqd : lcc s.h s.O s.R = q) (hcd : lcc s.l s.O2 s.R2 = c) (hq : 0 < q) :
    let lpOpp := decide (s.l ≠ 0) && s.lOpp
    (caseN lpOpp q c = 0 → route s = [.handLp q]) ∧
    (caseN lpOpp q c = 1 → route s = [.clearLp, .handLp q]) ∧
    (caseN lpOpp q c = 3 → route s = [.m1 q]) ∧
    (caseN lpOpp q c = 4 → ∃ q2, route s = [.net (c + q2)]) ∧
    (caseN lpOpp q c = 5 → ∃ rest, route s = .handRx (splitJN q c) :: rest) := by
  intro lpOpp
  have hq0 : q ≠ 0 := by omega
  unfold route
  simp only []
  rw [hqd, hcd, ite_f _ _ hq0]
  by_cases hfree : s.l = 0 ∨ s.lOpp = false
  · have hlo : lpOpp = false := by
      rcases hfree with h | h <;> simp [lpOpp, h]
    rw [ite_t _ _ hfree]
    refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [caseN, hlo] at h
  · rw [ite_f _ _ hfree]
    have hlo : lpOpp = true := by
      simp only [not_or] at hfree
      cases e : s.lOpp <;> simp_all [lpOpp]
    have hcase : caseN lpOpp q c = (if c = 0 then 1 else if c = q ∨ q + 2 ≤ c then 3 else if c + 2 ≤ q then 4 else 5) := by
      simp [caseN, hlo]
    rw [hcase]
    by_cases h0 : c = 0
    · simp only [h0, ↓reduceIte]; refine ⟨by omega, fun _ => trivial, by omega, by omega, by omega⟩
    · simp only [h0, ↓reduceIte]
      by_cases h3 : c = q ∨ q + 2 ≤ c
      · simp only [h3, ↓reduceIte]; refine ⟨by omega, by omega, fun _ => trivial, by omega, by omega⟩
      · simp only [h3, ↓reduceIte]
        by_cases h4 : c + 2 ≤ q
        · simp only [h4, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, fun _ => ?_, by omega⟩
          split
          · exact ⟨_, rfl⟩
          · exact ⟨0, by simp⟩
        · simp only [h4, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, by omega, fun _ => ?_⟩
          unfold splitJN
          by_cases h5 : 4 ≤ c
          · simp only [h5, ↓reduceIte]
            split
            · exact ⟨_, rfl⟩
            · exact ⟨[], rfl⟩
          · simp only [h5, ↓reduceIte]; exact ⟨[], rfl⟩

/-- `dynImr` / `utilFee` build exactly the runtime `scaleU` pair from `scaleDiv` (v8 refactor for lean-svm 24dcb46). -/
theorem scaleU_eq_scaleDiv (users n : UInt64) :
    scaleU users n = ((if users < n then users else n) / scaleDiv n, n / scaleDiv n) := by
  unfold scaleU scaleDiv
  by_cases h : n <= NSCALE <;> simp [h]

end ExitV8.Link
