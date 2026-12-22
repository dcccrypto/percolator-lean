/-
  Companions.BufferTrancheRefine: UInt64 = Nat refinement of the GAIN branch of the BufferTranche ledger settle (v5, council
  lean-buffertranche-r4 O8 / Risk: `lossSplitU_refines` stops at the loss branch). `applySettle` stores exactly
  `gainSplitU hs sv claim jv jclaim gain sg` with `sg = mulDiv64 (gainRemU ..) seniorGainBps 10000` (exact, LeanSVM
  `mulDiv64_ok_spec`), after checking that the restore targets did not wrap. This theorem says those bytes are the proven Nat
  model `settle` (theorems 1-6 of BufferTranche.lean), so conservation and the gain order hold of what the program writes, for gains with
  `claim + v` and `jclaim + v` below 2^64 (the theorem's premises; the runtime accepts a slightly wider set, docs/btranche-design.md section 8.3 R5-5d).
  Not part of the ELF.
-/
import Companions.BufferTranche

namespace Companions.BufferTranche.Refine
open Companions.BufferTranche

/-- `gainSplitU_refines`: the statement is the signature below. -/
theorem gainSplitU_refines (hs : Bool) (sv claim jv jclaim v g sg : UInt64)
    (hg : g.toNat ≤ 10000)
    (hle : sv.toNat + jv.toNat ≤ v.toNat)
    (hsg : sg.toNat = (gainRemU hs sv claim jv jclaim (v - (sv + jv))).toNat * g.toNat / 10000)
    (hc : claim.toNat + v.toNat < 2 ^ 64) (hj : jclaim.toNat + v.toNat < 2 ^ 64) :
    (gainSplitU hs sv claim jv jclaim (v - (sv + jv)) sg).1.toNat =
        (settle hs g.toNat ⟨sv.toNat, claim.toNat, jv.toNat, jclaim.toNat⟩ v.toNat).sv ∧
    (gainSplitU hs sv claim jv jclaim (v - (sv + jv)) sg).2.1.toNat =
        (settle hs g.toNat ⟨sv.toNat, claim.toNat, jv.toNat, jclaim.toNat⟩ v.toNat).claim ∧
    (gainSplitU hs sv claim jv jclaim (v - (sv + jv)) sg).2.2.1.toNat =
        (settle hs g.toNat ⟨sv.toNat, claim.toNat, jv.toNat, jclaim.toNat⟩ v.toNat).jv ∧
    (gainSplitU hs sv claim jv jclaim (v - (sv + jv)) sg).2.2.2.toNat =
        (settle hs g.toNat ⟨sv.toNat, claim.toNat, jv.toNat, jclaim.toNat⟩ v.toNat).jclaim := by
  have hsub : ∀ a b : UInt64, (if a > b then a - b else 0).toNat = a.toNat - b.toNat := by
    intro a b
    by_cases h : a > b
    · have h' : b ≤ a := UInt64.le_of_lt h
      simp only [h, ↓reduceIte]
      rw [UInt64.toNat_sub_of_le _ _ h']
    · have h' : a ≤ b := UInt64.not_lt.mp h
      simp only [h, ↓reduceIte]
      have := UInt64.le_iff_toNat_le.mp h'
      simp; omega
  have hmin : ∀ a b : UInt64, (if a <= b then a else b).toNat = min a.toNat b.toNat := by
    intro a b
    by_cases h : a ≤ b
    · simp only [h, ↓reduceIte]; have := UInt64.le_iff_toNat_le.mp h; omega
    · simp only [h, ↓reduceIte]; have := mt UInt64.le_iff_toNat_le.mpr h; omega
  have hadd : (sv + jv).toNat = sv.toNat + jv.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have := v.toNat_lt; omega)
  have hvle : sv + jv ≤ v := by rw [UInt64.le_iff_toNat_le, hadd]; exact hle
  have hgain : (v - (sv + jv)).toNat = v.toNat - (sv.toNat + jv.toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ hvle, hadd]
  have hsgle : sg.toNat ≤ (gainRemU hs sv claim jv jclaim (v - (sv + jv))).toNat := by
    rw [hsg]; exact sgOf_le _ _ hg
  have hcl := claim.toNat_lt
  have hjl := jclaim.toNat_lt
  have hsvl := sv.toNat_lt
  have hjvl := jv.toNat_lt
  have hgl := (v - (sv + jv)).toNat_lt
  have hvl := v.toNat_lt
  have hgg : (v - (sv + jv)).toNat ≤ v.toNat := by omega
  cases hs
  · unfold gainSplitU settle
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hn : ¬ v.toNat < sv.toNat + jv.toNat := by omega
    simp only [hn, ↓reduceIte]
    have hjd := hsub jclaim jv
    generalize (if jclaim > jv then jclaim - jv else 0) = jd at *
    have hr := hmin (v - (sv + jv)) jd
    generalize (if v - (sv + jv) ≤ jd then v - (sv + jv) else jd) = r2 at *
    have hr2le : r2 ≤ v - (sv + jv) := by
      rw [UInt64.le_iff_toNat_le, hr]; omega
    have e1 : (jv + (v - (sv + jv))).toNat = jv.toNat + (v.toNat - (sv.toNat + jv.toNat)) := by
      rw [UInt64.toNat_add, hgain]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : (jclaim + (v - (sv + jv) - r2)).toNat = jclaim.toNat + (v.toNat - (sv.toNat + jv.toNat) - (min (v.toNat - (sv.toNat + jv.toNat)) (jclaim.toNat - jv.toNat))) := by
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hr2le, hr, hjd, hgain]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨trivial, trivial, e1, e2⟩
  · unfold gainSplitU settle
    unfold gainRemU at hsg hsgle
    simp only [↓reduceIte] at *
    have hn : ¬ v.toNat < sv.toNat + jv.toNat := by omega
    simp only [hn, ↓reduceIte]
    have hjd := hsub jclaim jv
    have hdf := hsub claim sv
    generalize (if jclaim > jv then jclaim - jv else 0) = jd at *
    generalize (if claim > sv then claim - sv else 0) = df at *
    have hr1 := hmin (v - (sv + jv)) df
    generalize (if v - (sv + jv) ≤ df then v - (sv + jv) else df) = r1 at *
    have hr1le : r1 ≤ v - (sv + jv) := by
      rw [UInt64.le_iff_toNat_le, hr1]; omega
    have hrem1 : (v - (sv + jv) - r1).toNat = v.toNat - (sv.toNat + jv.toNat) - min (v.toNat - (sv.toNat + jv.toNat)) (claim.toNat - sv.toNat) := by
      rw [UInt64.toNat_sub_of_le _ _ hr1le, hr1, hdf, hgain]
    have hr2 := hmin (v - (sv + jv) - r1) jd
    generalize (if v - (sv + jv) - r1 ≤ jd then v - (sv + jv) - r1 else jd) = r2 at *
    have hr2le : r2 ≤ v - (sv + jv) - r1 := by
      rw [UInt64.le_iff_toNat_le, hr2]; omega
    have hrem : (v - (sv + jv) - r1 - r2).toNat = v.toNat - (sv.toNat + jv.toNat) - min (v.toNat - (sv.toNat + jv.toNat)) (claim.toNat - sv.toNat) - min (v.toNat - (sv.toNat + jv.toNat) - min (v.toNat - (sv.toNat + jv.toNat)) (claim.toNat - sv.toNat)) (jclaim.toNat - jv.toNat) := by
      rw [UInt64.toNat_sub_of_le _ _ hr2le, hr2, hrem1, hjd]
    have hsgle' : sg ≤ v - (sv + jv) - r1 - r2 := by
      rw [UInt64.le_iff_toNat_le, hrem]; omega
    have hrs : (v - (sv + jv) - r1 - r2 - sg).toNat = (v - (sv + jv) - r1 - r2).toNat - sg.toNat := UInt64.toNat_sub_of_le _ _ hsgle'
    have hsgN : sg.toNat = sgOf (v.toNat - (sv.toNat + jv.toNat) - min (v.toNat - (sv.toNat + jv.toNat)) (claim.toNat - sv.toNat) - min (v.toNat - (sv.toNat + jv.toNat) - min (v.toNat - (sv.toNat + jv.toNat)) (claim.toNat - sv.toNat)) (jclaim.toNat - jv.toNat)) g.toNat := by
      rw [← hrem]; exact hsg
    rw [← hsgN]
    have hA : ∀ a b : UInt64, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat := by
      intro a b h; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h
    rw [hgain, hdf] at hr1
    rw [hrem1, hjd] at hr2
    rw [hrem] at hsgle hrs
    rw [hgain] at hgl
    have a1 : (sv + r1).toNat = sv.toNat + r1.toNat := hA _ _ (by omega)
    have a2 : (jv + r2).toNat = jv.toNat + r2.toNat := hA _ _ (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hA _ _ (by omega), a1]; omega
    · rw [hA _ _ (by omega)]
    · rw [hA _ _ (by omega), a2, hrs]; omega
    · rw [hA _ _ (by omega), hrs]

/-! Equivalence of the equal-value boundary mutants of the pure ledger functions (add-on checklist item 4, ci/btranche-mutants-equiv.tsv):
    the generator flips `<=` to `<` in a clamp and `>` to `>=` in a guarded difference; at the boundary both sides return the same value.
    These two theorems are about `UInt64` in general, so they cover every such site (lossSplitU `dj`, gainRemU/gainSplitU `r1` `r2` `jdef` `deficit`). -/
theorem clamp_le_eq_lt (a b : UInt64) : (if a ≤ b then a else b) = (if a < b then a else b) := by
  by_cases h : a < b
  · simp [h, UInt64.le_of_lt h]
  · by_cases h2 : a ≤ b
    · have : a = b := UInt64.le_antisymm h2 (UInt64.not_lt.mp h)
      simp [this]
    · simp [h, h2]

theorem sub_gt_eq_ge (a b : UInt64) : (if a > b then a - b else 0) = (if a ≥ b then a - b else 0) := by
  by_cases h : a > b
  · simp [h, UInt64.le_of_lt h]
  · by_cases h2 : a ≥ b
    · have : a = b := UInt64.le_antisymm (UInt64.not_lt.mp h) h2
      simp [this, UInt64.sub_self]
    · simp [h, h2]

end Companions.BufferTranche.Refine
