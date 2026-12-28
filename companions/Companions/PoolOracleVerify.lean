/-
  Companions.PoolOracleVerify
    Kernel-checked Lean 4 proofs linking the compiled v2 SBF program `Companions.PoolOracle`
    to the pure Nat specification `Companions.PoolOracle.Model`, plus layout & security bounds.
    Zero sorry.
-/
import Companions.PoolOracle
import Companions.PoolOracleModel

namespace Companions.PoolOracle.Verify

open Companions.PoolOracle
open Companions.PoolOracle.Model

/-- `spreadOkU` on UInt64 matches `spreadOkN` on Nat with zero overflow for all valid prices (`≤ 10^12`) and spreads (`≤ 1000` bp). -/
theorem spreadOkU_eq (a b maxSpreadBps : UInt64)
    (ha : a.toNat ≤ 1_000_000_000_000) (hb : b.toNat ≤ 1_000_000_000_000) (hs : maxSpreadBps.toNat ≤ 1_000) :
    spreadOkU a b maxSpreadBps = spreadOkN a.toNat b.toNat maxSpreadBps.toNat := by
  unfold spreadOkU spreadOkN
  by_cases h : a ≤ b
  · have h' := UInt64.le_iff_toNat_le.mp h
    have hmin : min a.toNat b.toNat = a.toNat := Nat.min_eq_left h'
    have hmax : max a.toNat b.toNat = b.toNat := Nat.max_eq_right h'
    have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ h
    have hadd : (a + b).toNat = a.toNat + b.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hlhs : ((b - a) * 20_000).toNat = (b.toNat - a.toNat) * 20_000 := by
      rw [UInt64.toNat_mul, hsub]; change ((b.toNat - a.toNat) * 20_000) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have hrhs : (maxSpreadBps * (a + b)).toNat = maxSpreadBps.toNat * (a.toNat + b.toNat) := by
      rw [UInt64.toNat_mul, hadd]
      have hm : maxSpreadBps.toNat * (a.toNat + b.toNat) ≤ 1_000 * 2_000_000_000_000 :=
        Nat.mul_le_mul hs (by omega)
      exact Nat.mod_eq_of_lt (by omega)
    simp only [h, ite_true, hmin, hmax]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, hlhs, hrhs]
  · have h' : b.toNat < a.toNat := Nat.lt_of_not_le (fun x => h (UInt64.le_iff_toNat_le.mpr x))
    have hle : b ≤ a := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h')
    have hmin : min a.toNat b.toNat = b.toNat := Nat.min_eq_right (Nat.le_of_lt h')
    have hmax : max a.toNat b.toNat = a.toNat := Nat.max_eq_left (Nat.le_of_lt h')
    have hsub : (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ hle
    have hadd : (b + a).toNat = b.toNat + a.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hlhs : ((a - b) * 20_000).toNat = (a.toNat - b.toNat) * 20_000 := by
      rw [UInt64.toNat_mul, hsub]; change ((a.toNat - b.toNat) * 20_000) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have hrhs : (maxSpreadBps * (b + a)).toNat = maxSpreadBps.toNat * (b.toNat + a.toNat) := by
      rw [UInt64.toNat_mul, hadd]
      have hm : maxSpreadBps.toNat * (b.toNat + a.toNat) ≤ 1_000 * 2_000_000_000_000 :=
        Nat.mul_le_mul hs (by omega)
      exact Nat.mod_eq_of_lt (by omega)
    simp only [h, ite_false, hmin, hmax]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, hlhs, hrhs]

/-- `median3U` on UInt64 equals `median3N` on Nat for ALL UInt64 values. -/
theorem median3U_eq (a b c : UInt64) :
    (median3U a b c).toNat = median3N a.toNat b.toNat c.toNat := by
  unfold median3U median3N
  by_cases h1 : a ≤ b
  · have h1' := UInt64.le_iff_toNat_le.mp h1
    simp only [h1, h1', ite_true]
    by_cases h2 : b ≤ c
    · simp only [h2, UInt64.le_iff_toNat_le.mp h2, ite_true]
    · have h2' : ¬ b.toNat ≤ c.toNat := fun x => h2 (UInt64.le_iff_toNat_le.mpr x)
      simp only [h2, h2', ite_false]
      by_cases h3 : a ≤ c
      · simp only [h3, UInt64.le_iff_toNat_le.mp h3, ite_true]
      · have h3' : ¬ a.toNat ≤ c.toNat := fun x => h3 (UInt64.le_iff_toNat_le.mpr x)
        simp only [h3, h3', ite_false]
  · have h1' : ¬ a.toNat ≤ b.toNat := fun x => h1 (UInt64.le_iff_toNat_le.mpr x)
    simp only [h1, h1', ite_false]
    by_cases h2 : a ≤ c
    · simp only [h2, UInt64.le_iff_toNat_le.mp h2, ite_true]
    · have h2' : ¬ a.toNat ≤ c.toNat := fun x => h2 (UInt64.le_iff_toNat_le.mpr x)
      simp only [h2, h2', ite_false]
      by_cases h3 : b ≤ c
      · simp only [h3, UInt64.le_iff_toNat_le.mp h3, ite_true]
      · have h3' : ¬ b.toNat ≤ c.toNat := fun x => h3 (UInt64.le_iff_toNat_le.mpr x)
        simp only [h3, h3', ite_false]

/-- `limitU` on UInt64 equals `limitN` on Nat with zero overflow for all prices ≤ 10^12. -/
theorem limitU_eq (lim raw dt : UInt64) (hl : lim.toNat ≤ 1_000_000_000_000) (hr : raw.toNat ≤ 1_000_000_000_000) :
    (limitU lim raw dt).toNat = limitN lim.toNat raw.toNat dt.toNat := by
  have hd : (if dt < (150 : UInt64) then dt else 150).toNat = min dt.toNat 150 := by
    have e : (150 : UInt64).toNat = 150 := rfl
    split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt, e] at h <;> omega
  have hc : min dt.toNat 150 ≤ 150 := Nat.min_le_right _ _
  have hm : (lim * (if dt < (150 : UInt64) then dt else 150) / 1500).toNat = lim.toNat * min dt.toNat 150 / 1500 := by
    have hp : lim.toNat * min dt.toNat 150 ≤ 1_000_000_000_000 * 150 := Nat.mul_le_mul hl hc
    rw [UInt64.toNat_div, UInt64.toNat_mul, hd, Nat.mod_eq_of_lt (by omega)]; rfl
  have hroom : lim.toNat * min dt.toNat 150 / 1500 ≤ lim.toNat := by
    have : lim.toNat * min dt.toNat 150 ≤ lim.toNat * 1500 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h0 : (lim == 0) = decide (lim.toNat = 0) := by
    rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
  unfold limitU limitN PoolOracle.LIM_SLOTS PoolOracle.LIM_DIV PoolOracle.LIM_FIRST_MIN Model.LIM_SLOTS Model.LIM_DIV Model.LIM_FIRST_MIN
  dsimp only
  rw [h0]
  by_cases hz : lim.toNat = 0
  · simp only [hz, decide_true, ↓reduceIte]
    by_cases h : raw ≥ 10000
    · have h' : 10000 ≤ raw.toNat := UInt64.le_iff_toNat_le.mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ 10000 ≤ raw.toNat := fun x => h (UInt64.le_iff_toNat_le.mpr x)
      simp only [h, h', ↓reduceIte]; rfl
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    generalize (lim * (if dt < (150 : UInt64) then dt else 150) / 1500) = room at hm ⊢
    generalize lim.toNat * min dt.toNat 150 / 1500 = k at hm hroom ⊢
    by_cases hge : raw ≥ lim
    · have hge' := UInt64.le_iff_toNat_le.mp hge
      simp only [hge, hge', ↓reduceIte]
      have es : (raw - lim).toNat = raw.toNat - lim.toNat := UInt64.toNat_sub_of_le _ _ hge
      split <;> rename_i h
      · have h' := UInt64.lt_iff_toNat_lt.mp h
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have h' : ¬ room.toNat < (raw - lim).toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
        omega
    · have hge' : ¬ lim.toNat ≤ raw.toNat := fun x => hge (UInt64.le_iff_toNat_le.mpr x)
      simp only [hge, hge', ↓reduceIte]
      have es : (lim - raw).toNat = lim.toNat - raw.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      split <;> rename_i h
      · have h' := UInt64.lt_iff_toNat_lt.mp h
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
      · have h' : ¬ room.toNat < (lim - raw).toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
        omega

/-- v2 `countedDepthU` on UInt64 equals `countedDepthN` on Nat for realistic depths (`≤ 10^15` USD each). -/
theorem countedDepthU_eq (numCfg d0 d1 d2 : UInt64)
    (h0 : d0.toNat ≤ 10 ^ 15) (h1 : d1.toNat ≤ 10 ^ 15) (h2 : d2.toNat ≤ 10 ^ 15) :
    (countedDepthU numCfg d0 d1 d2).toNat = countedDepthN numCfg.toNat d0.toNat d1.toNat d2.toNat := by
  unfold countedDepthU countedDepthN
  have e1 : (numCfg == 1) = (numCfg.toNat == 1) := by
    apply Bool.eq_iff_iff.mpr; simp [← UInt64.toNat_inj]
  have e2 : (numCfg == 2) = (numCfg.toNat == 2) := by
    apply Bool.eq_iff_iff.mpr; simp [← UInt64.toNat_inj]
  have e3 : (numCfg == 3) = (numCfg.toNat == 3) := by
    apply Bool.eq_iff_iff.mpr; simp [← UInt64.toNat_inj]
  rw [e1, e2, e3]
  split
  · rfl
  · split
    · dsimp only
      by_cases hle : d0 ≤ d1
      · have hle' := UInt64.le_iff_toNat_le.mp hle
        simp only [hle, ↓reduceIte]
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.min_eq_left hle']
        omega
      · have hlt : d1.toNat < d0.toNat := Nat.lt_of_not_le (fun x => hle (UInt64.le_iff_toNat_le.mpr x))
        simp only [hle, ↓reduceIte]
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.min_eq_right (Nat.le_of_lt hlt)]
        omega
    · split
      · have hsum : (d0 + d1 + d2).toNat = d0.toNat + d1.toNat + d2.toNat := by
          rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmx : (if d0 ≥ (if d1 ≥ d2 then d1 else d2) then d0 else (if d1 ≥ d2 then d1 else d2)).toNat =
            max d0.toNat (max d1.toNat d2.toNat) := by
          split <;> split <;> rename_i a b <;>
            simp only [ge_iff_le, UInt64.le_iff_toNat_le] at a b <;> omega
        have hle : (if d0 ≥ (if d1 ≥ d2 then d1 else d2) then d0 else (if d1 ≥ d2 then d1 else d2)) ≤ d0 + d1 + d2 := by
          rw [UInt64.le_iff_toNat_le, hsum, hmx]; omega
        rw [UInt64.toNat_sub_of_le _ _ hle, hsum, hmx]
      · rfl

/-- v2 `capOfUsdU` on UInt64 equals `capOfUsdN` on Nat for all depths ≤ 10^15 USD and `kNeed ≤ 4`. -/
theorem capOfUsdU_eq (depthUsd feeBp kNeed : UInt64)
    (hd : depthUsd.toNat ≤ 10 ^ 15) (hk : kNeed.toNat ≤ 4) :
    (capOfUsdU depthUsd feeBp kNeed).toNat = capOfUsdN depthUsd.toNat feeBp.toNat kNeed.toNat := by
  have e25 : (25 : UInt64).toNat = 25 := rfl
  have e20k : (20000 : UInt64).toNat = 20000 := rfl
  have heff : (if feeBp ≤ (25 : UInt64) then feeBp else 25).toNat = min feeBp.toNat 25 := by
    split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le, e25] at h <;> omega
  have heffLe : min feeBp.toNat 25 ≤ 25 := Nat.min_le_right _ _
  have hmul : (kNeed * (if feeBp ≤ 25 then feeBp else 25) * depthUsd).toNat =
      kNeed.toNat * min feeBp.toNat 25 * depthUsd.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_mul, heff]
    have p1 : kNeed.toNat * min feeBp.toNat 25 ≤ 4 * 25 := Nat.mul_le_mul hk heffLe
    have p1lt : kNeed.toNat * min feeBp.toNat 25 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt p1lt]
    have p2 : kNeed.toNat * min feeBp.toNat 25 * depthUsd.toNat ≤ 100 * 10 ^ 15 :=
      Nat.mul_le_mul p1 hd
    exact Nat.mod_eq_of_lt (by omega)
  have hdiv : (kNeed * (if feeBp ≤ 25 then feeBp else 25) * depthUsd / (25 * 10000)).toNat =
      kNeed.toNat * min feeBp.toNat 25 * depthUsd.toNat / (25 * 10000) := by
    rw [UInt64.toNat_div, hmul]; rfl
  unfold capOfUsdU capOfUsdN PoolOracle.FULL_FEE_BP Percolator.BPS_DEN PoolOracle.CAP_MAX_USD Model.FULL_FEE_BP Model.BPS_DEN Model.CAP_MAX_USD
  dsimp only
  generalize (kNeed * (if feeBp ≤ 25 then feeBp else 25) * depthUsd / (25 * 10000)) = raw at hdiv ⊢
  by_cases h : raw ≤ (20000 : UInt64)
  · have h' : raw.toNat ≤ 20000 := by rw [← e20k]; exact UInt64.le_iff_toNat_le.mp h
    simp only [h, ↓reduceIte]
    rw [hdiv] at h' ⊢
    exact (Nat.min_eq_right h').symm
  · have h' : 20000 < raw.toNat := by
      have := Nat.lt_of_not_le (fun x => h (UInt64.le_iff_toNat_le.mpr x))
      rw [e20k] at this; exact this
    simp only [h, ↓reduceIte]
    rw [hdiv] at h'
    rw [e20k]
    exact (Nat.min_eq_left (Nat.le_of_lt h')).symm

/-- End-to-end v2 90%-LP attack-cost dominance on the compiled UInt64 `capOfUsdU`. -/
theorem compiled_cap_below_lp90_attack_cost (depthUsd feeBp kNeed : UInt64)
    (hd : depthUsd.toNat ≤ 10 ^ 15) (hf : feeBp.toNat ≤ 25) (hk : kNeed.toNat ≤ 4) :
    25 * 10_000 * (capOfUsdU depthUsd feeBp kNeed).toNat ≤ kNeed.toNat * feeBp.toNat * depthUsd.toNat := by
  rw [capOfUsdU_eq depthUsd feeBp kNeed hd hk]
  exact cap_below_lp90_attack_cost depthUsd.toNat feeBp.toNat kNeed.toNat hf

end Companions.PoolOracle.Verify
