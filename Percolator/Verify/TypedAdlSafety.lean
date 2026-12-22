import Percolator.Layout
import Percolator.Core.SimpleOps
import LeanSVM.Verify.StructFrameAuto
namespace Percolator.Verify.TypedAdlSafety
open LeanSVM Percolator LeanSVM.Verify
private def mulDiv64 (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none else let q := (a.toNat * b.toNat) / denom.toNat
    if q < 2 ^ 64 then some (UInt64.ofNat q) else none
private def mulDiv64Ceil (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none else if a == 0 || b == 0 then some 0
  else let q := (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat
    if q < 2 ^ 64 then some (UInt64.ofNat q) else none
private theorem mulDiv64_some {a b d r : UInt64} (h : mulDiv64 a b d = some r) :
    0 < d.toNat ∧ r.toNat = (a.toNat * b.toNat) / d.toNat ∧ r.toNat * d.toNat ≤ a.toNat * b.toNat := by
  unfold mulDiv64 at h
  have := Nat.div_mul_le_self (a.toNat * b.toNat) d.toNat
  grind [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
def ceilDivN (x d : Nat) : Nat := (x + d - 1) / d
theorem le_ceilDivN_mul {x d : Nat} (hd : 0 < d) : x ≤ ceilDivN x d * d := MathAuto.le_ceilDiv_mul x d hd
theorem ceilDivN_le_of_le_mul {x d M : Nat} (hd : 0 < d) (h : x ≤ M * d) : ceilDivN x d ≤ M :=
  (MathAuto.ceilDiv_le_iff x d M hd).mpr h
def effQtyCeilNat (rawB oi raw : Nat) : Nat :=
  if raw = 0 then 0 else if raw ≤ oi then rawB else ceilDivN (rawB * oi) raw
def effQtyCeil (rawB oi raw : UInt64) : Option UInt64 :=
  if raw == 0 then some 0 else if oi >= raw then some rawB else mulDiv64Ceil rawB oi raw
private theorem quot64_some {q : Nat} {r : UInt64} :
    (q < 18446744073709551616 ∧ UInt64.ofNat q = r) ↔ q < 18446744073709551616 ∧ r.toNat = q :=
  and_congr_right fun h => by simp [← UInt64.toNat_inj, Nat.mod_eq_of_lt h, eq_comm]
private theorem pure_mulDiv64Ceil_some_iff (a b d r : UInt64) :
    mulDiv64Ceil a b d = some r ↔
      d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      r.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  by_cases hd : d = 0
  · simp [mulDiv64Ceil, hd]
  have hq : (d.toNat - 1) / d.toNat = 0 := Nat.div_eq_of_lt (by grind [UInt64.toNat_inj])
  by_cases hz : a = 0 ∨ b = 0
  · rcases hz with rfl | rfl
    · simp [mulDiv64Ceil, hd, hq, ← UInt64.toNat_inj]
      omega
    · simp [mulDiv64Ceil, hd, hq, ← UInt64.toNat_inj]
      omega
  · simp [mulDiv64Ceil, hd, hz, quot64_some]
private theorem eff_as_ceil {rawB oi raw : Nat} (hr : 0 < raw) (ho : oi ≤ raw) :
    effQtyCeilNat rawB oi raw = ceilDivN (rawB * oi) raw := by
  grind [effQtyCeilNat, ceilDivN, MathSpecs.ceilDiv, MathAuto.ceilDiv_mul_self rawB raw hr]
theorem effQtyCeil_toNat (rawB oi raw : UInt64) (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat) :
    ∃ eff : UInt64, effQtyCeil rawB oi raw = some eff ∧ eff.toNat = effQtyCeilNat rawB.toNat oi.toNat raw.toNat := by
  have hn : raw ≠ 0 := fun h => by simp [h] at hraw
  by_cases h : raw ≤ oi
  · exact ⟨rawB, by simp [effQtyCeil, hn, h], by grind [effQtyCeilNat, UInt64.le_iff_toNat_le]⟩
  have fit : ceilDivN (rawB.toNat * oi.toNat) raw.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (ceilDivN_le_of_le_mul hraw (Nat.mul_le_mul_left rawB.toNat hoi)) rawB.toNat_lt
  have run := (pure_mulDiv64Ceil_some_iff rawB oi raw (UInt64.ofNat _)).mpr ⟨hn, fit, Nat.mod_eq_of_lt fit⟩
  exact ⟨UInt64.ofNat _, by simpa [effQtyCeil, hn, h, ceilDivN] using run,
    (Nat.mod_eq_of_lt fit).trans (eff_as_ceil hraw hoi).symm⟩
theorem effQtyCeil_covers_true_notional (rawB oi raw : UInt64) (hraw : 0 < raw.toNat)
    (hoi : oi.toNat ≤ raw.toNat) :
    ∃ eff : UInt64, effQtyCeil rawB oi raw = some eff ∧
      rawB.toNat * oi.toNat ≤ eff.toNat * raw.toNat ∧
      eff.toNat ≤ (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat := by
  obtain ⟨r, run, hr⟩ := effQtyCeil_toNat rawB oi raw hraw hoi
  rw [eff_as_ceil hraw hoi] at hr
  exact ⟨r, run, hr ▸ le_ceilDivN_mul hraw, Nat.le_of_eq hr⟩
theorem raw_le_thousand_oi_of_adl_min (oi raw : Nat) (hraw : 0 < raw)
    (hadl : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi / raw) : raw ≤ 1000 * oi := by
  have h : 1000000 * raw ≤ 1000000000 * oi := (Nat.le_div_iff_mul_le hraw).mp hadl
  omega
theorem rawB_le_thousand_eff (rawB oi raw : Nat) (hraw : 0 < raw) (hr : raw ≤ 1000 * oi) :
    rawB ≤ 1000 * effQtyCeilNat rawB oi raw := by
  refine Nat.le_of_mul_le_mul_right ?_ hraw
  grind [effQtyCeilNat, Nat.mul_le_mul_left rawB hr, le_ceilDivN_mul (x := rawB * oi) hraw]
def winnerGainKNat (oiW rW dK : Nat) : Nat := if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW
def loserLossKNat (oiL rL dK : Nat) : Nat := if rL = 0 then dK else ceilDivN (oiL * dK) rL
def winnerGainK (oiW rW dK : UInt64) : Option UInt64 :=
  if rW == 0 || oiW >= rW then some dK else mulDiv64 oiW dK rW
theorem winnerGainK_toNat (oiW rW dK r : UInt64) (h : winnerGainK oiW rW dK = some r) :
    r.toNat = winnerGainKNat oiW.toNat rW.toNat dK.toNat := by
  grind [winnerGainK, winnerGainKNat, UInt64.le_iff_toNat_le, UInt64.toNat_inj, mulDiv64_some]
theorem gain_le_loss_le_gain_add_one (oi r dK : Nat) (hr : 0 < r) (hoi : oi ≤ r) :
    winnerGainKNat oi r dK ≤ loserLossKNat oi r dK ∧ loserLossKNat oi r dK ≤ winnerGainKNat oi r dK + 1 := by
  grind [winnerGainKNat, loserLossKNat, ceilDivN, MathSpecs.ceilDiv, MathAuto.floorDiv_le_ceilDiv (oi * dK) r hr,
    MathAuto.ceilDiv_le_floorDiv_add_one (oi * dK) r hr, Nat.mul_div_cancel_left dK hr]
theorem applySidePay_usd_roundtrip_bleed_bound
    (rawB oi r dK : Nat) (hr : 0 < r) (hoi : oi ≤ r) (hratio : r ≤ 1000 * oi) :
    let gain := winnerGainKNat oi r dK
    let loss := loserLossKNat oi r dK
    let D := POS_SCALE.toNat * K_SCALE.toNat
    gain ≤ loss ∧ loss - gain ≤ 1 ∧ rawB * (loss - gain) ≤ rawB ∧
    rawB * (loss - gain) / D ≤ rawB / D ∧ ceilDivN (rawB * (loss - gain)) D ≤ ceilDivN rawB D ∧
    rawB * (loss - gain) ≤ 1000 * effQtyCeilNat rawB oi r := by
  obtain ⟨h₁, h₂⟩ := gain_le_loss_le_gain_add_one oi r dK hr hoi
  have hB : rawB * (loserLossKNat oi r dK - winnerGainKNat oi r dK) ≤ rawB := by
    simpa using Nat.mul_le_mul_left rawB (show loserLossKNat oi r dK - winnerGainKNat oi r dK ≤ 1 by omega)
  exact ⟨h₁, by omega, hB, Nat.div_le_div_right hB, MathAuto.ceilDiv_mono _ hB,
    Nat.le_trans hB (rawB_le_thousand_eff rawB oi r hr hratio)⟩
def marginReqN (eff p bps : Nat) : Nat :=
  if eff = 0 then 0 else ceilDivN (ceilDivN (eff * p) POS_SCALE.toNat * bps) BPS_DEN.toNat
def marginWithFloorN (eff p bps floor : Nat) : Nat := if eff = 0 then 0 else max (marginReqN eff p bps) floor
def sumTo (δ : Nat → Nat) : Nat → Nat | 0 => 0 | k + 1 => sumTo δ k + δ k
def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
def k5MoveBpsNat (maxMoveBps : Nat) : Nat := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
def liqAtP5Nat (liqFeeBps maxMoveBps : Nat) : Nat := liqFeeBps + (liqFeeBps * k5MoveBpsNat maxMoveBps + 9999) / 10000
private abbrev stepSum (P F : Nat → Nat) (n : Nat) : Nat := sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) n
theorem five_step_cumulative_move_bound (P F : Nat → Nat) (m : Nat) (hm : m ≤ 1500)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * 10000 ≤ P i * m) :
    sumTo (fun i => absDiff (P (i + 1)) (P i) + F i) 5 * 10000 ≤ P 0 * k5MoveBpsNat m := by
  have path : ∀ n ≤ 5, P n ≤ P 0 + stepSum P F n ∧ (P 0 + stepSum P F n) * 10000 ^ n ≤ P 0 * (10000 + m) ^ n := by
    intro n hn
    induction n with
    | zero => simp [stepSum, sumTo]
    | succ n ih =>
      obtain ⟨hp, hs⟩ := ih (by omega)
      simp only [stepSum, sumTo, Nat.pow_succ] at hp hs ⊢
      grind [absDiff, Nat.mul_le_mul_right m hs,
        Nat.mul_le_mul_right (10000 ^ n) (Nat.le_trans (hStep n (by omega)) (Nat.mul_le_mul_right m hp))]
  have poly : (10000 + m) ^ 5 ≤ 10000 ^ 5 + k5MoveBpsNat m * 10000 ^ 4 := by
    grind [k5MoveBpsNat, Nat.mul_le_mul_left (m * m) hm, Nat.mul_le_mul_left (m * m * m) hm,
      Nat.mul_le_mul_left (m * m * m * m) hm]
  grind [Nat.le_trans (path 5 (Nat.le_refl _)).2 (Nat.mul_le_mul_left (P 0) poly)]
private theorem scales : BPS_DEN.toNat = 10000 ∧ K_SCALE.toNat = 10000 ∧ POS_SCALE.toNat = 1000000 := ⟨rfl, rfl, rfl⟩
private theorem move_funded {eff p bps S : Nat} (h : S * BPS_DEN.toNat ≤ p * bps) :
    eff * K_SCALE.toNat * S ≤ marginReqN eff p bps * (POS_SCALE.toNat * K_SCALE.toNat) := by
  by_cases h0 : eff = 0
  · subst h0
    simp
  · unfold marginReqN
    rw [ite_eq_right h0, scales.2.1, scales.2.2]
    rw [scales.1] at h
    calc eff * 10000 * S
        = eff * (S * 10000) := by rw [Nat.mul_assoc, Nat.mul_comm 10000 S]
      _ ≤ eff * (p * bps) := Nat.mul_le_mul_left eff h
      _ = eff * p * bps := (Nat.mul_assoc eff p bps).symm
      _ ≤ ceilDivN (eff * p) 1000000 * 1000000 * bps :=
          Nat.mul_le_mul_right bps (le_ceilDivN_mul (x := eff * p) (d := 1000000) (by decide))
      _ = ceilDivN (eff * p) 1000000 * bps * 1000000 := Nat.mul_right_comm ..
      _ ≤ ceilDivN (ceilDivN (eff * p) 1000000 * bps) 10000 * 10000 * 1000000 :=
          Nat.mul_le_mul_right 1000000
            (le_ceilDivN_mul (x := ceilDivN (eff * p) 1000000 * bps) (d := 10000) (by decide))
      _ = ceilDivN (ceilDivN (eff * p) 1000000 * bps) 10000 * (1000000 * 10000) := by
          rw [Nat.mul_assoc, Nat.mul_comm 10000 1000000]
private theorem loss_mul_le {oi raw : Nat} (Y : Nat) (hr : 0 < raw) (hoi : oi ≤ raw) :
    loserLossKNat oi raw Y * raw ≤ oi * Y + (if oi < raw then 1 else 0) * raw := by
  grind [loserLossKNat, ceilDivN, MathSpecs.ceilDiv, MathAuto.ceilDiv_mul_lt (oi * Y) raw hr,
    MathAuto.ceilDiv_mul_self Y raw hr]
private theorem firewall_core {rawB oi raw dust p bps S' X : Nat} (P F K : Nat → Nat) (hr : 0 < raw) (hoi : oi ≤ raw)
    (hDrop : ∀ i < 5, (K i - K (i + 1)) * raw ≤ oi * K_SCALE.toNat * (absDiff (P (i + 1)) (P i) + F i) + dust * raw)
    (hS : S' * BPS_DEN.toNat ≤ p * bps)
    (hFund : effQtyCeilNat rawB oi raw * K_SCALE.toNat * stepSum P F 5 + 5 * dust * rawB ≤
      effQtyCeilNat rawB oi raw * K_SCALE.toNat * S' + X * (POS_SCALE.toNat * K_SCALE.toNat)) :
    ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat) ≤
      marginReqN (effQtyCeilNat rawB oi raw) p bps + X := by
  have scaled : (K 0 - K 5) * raw ≤ oi * K_SCALE.toNat * stepSum P F 5 + 5 * (dust * raw) := by
    simp only [stepSum, sumTo]
    grind [Nat.mul_le_mul_right raw
      (show K 0 - K 5 ≤ K 0 - K 1 + (K 1 - K 2) + (K 2 - K 3) + (K 3 - K 4) + (K 4 - K 5) by omega)]
  refine ceilDivN_le_of_le_mul (by decide) (Nat.le_trans (Nat.le_of_mul_le_mul_right ?_ hr) (Nat.le_trans hFund
    (Nat.le_trans (Nat.add_le_add_right (move_funded hS) _) (Nat.le_of_eq (Nat.add_mul _ _ _).symm))))
  grind [Nat.mul_le_mul_left rawB scaled, Nat.mul_le_mul_right (K_SCALE.toNat * stepSum P F 5)
    (eff_as_ceil hr hoi ▸ le_ceilDivN_mul (x := rawB * oi) hr)]
theorem reduced_adl_five_move_keeper_firewall_unconditional
    (rawB oi raw p0 mmBps liqFeeBps maxMoveBps minMm : Nat) (P F K : Nat → Nat)
    (hRawB : 0 < rawB) (hoi0 : 0 < oi) (hoi : oi ≤ raw) (hratio : raw ≤ 1000 * oi) (hm : maxMoveBps ≤ 1500)
    (hRules : k5MoveBpsNat maxMoveBps + liqAtP5Nat liqFeeBps maxMoveBps ≤ mmBps) (hP0 : P 0 = p0)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * maxMoveBps)
    (hDrop : ∀ i < 5, K i - K (i + 1) ≤
      loserLossKNat oi raw (absDiff (P (i + 1)) (P i) * K_SCALE.toNat) + loserLossKNat oi raw (F i * K_SCALE.toNat))
    (hHead : 10000 ≤ p0 * liqAtP5Nat liqFeeBps maxMoveBps) :
    let eff := effQtyCeilNat rawB oi raw
    let lockedMm := marginWithFloorN eff p0 mmBps minMm
    let loss := ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat)
    loss ≤ lockedMm := by
  intro eff lockedMm _
  have hr : 0 < raw := Nat.lt_of_lt_of_le hoi0 hoi
  have ratio : rawB ≤ 1000 * eff := rawB_le_thousand_eff rawB oi raw hr hratio
  have hs := hP0 ▸ five_step_cumulative_move_bound P F maxMoveBps hm hStep
  refine Nat.le_trans (firewall_core (dust := 2) (S' := stepSum P F 5 + 1) (X := 0) (p := p0) (bps := mmBps) P F K
    hr hoi (fun i hi => ?_) (by grind [scales, Nat.mul_le_mul_left p0 hRules]) (by grind [scales]))
    (by simpa [lockedMm, marginWithFloorN, show eff ≠ 0 by omega] using Nat.le_max_left _ minMm)
  grind [loss_mul_le (absDiff (P (i + 1)) (P i) * K_SCALE.toNat) hr hoi, loss_mul_le (F i * K_SCALE.toNat) hr hoi,
    Nat.mul_le_mul_right raw (hDrop i hi)]
def adlDustN (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1
def marginWithAdlFloorN (eff oi raw p bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max (marginReqN eff p bps + adlDustN eff oi raw) floor
theorem reduced_adl_five_move_keeper_firewall_zero_hHead
    (rawB oi raw p0 mmBps maxMoveBps minMm : Nat) (P F K : Nat → Nat)
    (hRawB : 0 < rawB) (hoi0 : 0 < oi) (hoi : oi ≤ raw) (hratio : raw ≤ 1000 * oi) (hm : maxMoveBps ≤ 1500)
    (hRules : k5MoveBpsNat maxMoveBps ≤ mmBps) (hP0 : P 0 = p0)
    (hStep : ∀ i < 5, (absDiff (P (i + 1)) (P i) + F i) * BPS_DEN.toNat ≤ P i * maxMoveBps)
    (hDrop : ∀ i < 5, K i - K (i + 1) ≤
      loserLossKNat oi raw ((absDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat)) :
    let eff := effQtyCeilNat rawB oi raw
    let lockedMm := marginWithAdlFloorN eff oi raw p0 mmBps minMm
    let loss := ceilDivN (rawB * (K 0 - K 5)) (POS_SCALE.toNat * K_SCALE.toNat)
    loss ≤ lockedMm := by
  intro eff lockedMm _
  have hr : 0 < raw := Nat.lt_of_lt_of_le hoi0 hoi
  have ratio : rawB ≤ 1000 * eff := rawB_le_thousand_eff rawB oi raw hr hratio
  have h := Nat.le_trans (hP0 ▸ five_step_cumulative_move_bound P F maxMoveBps hm hStep) (Nat.mul_le_mul_left p0 hRules)
  refine Nat.le_trans (firewall_core (dust := if oi < raw then 1 else 0) (X := adlDustN eff oi raw) P F K hr hoi
    (fun i hi => ?_) h (Nat.add_le_add_left (by grind [adlDustN, scales]) _))
    (by simpa [lockedMm, marginWithAdlFloorN, show eff ≠ 0 by omega] using Nat.le_max_left _ minMm)
  grind [loss_mul_le ((absDiff (P (i + 1)) (P i) + F i) * K_SCALE.toNat) hr hoi, Nat.mul_le_mul_right raw (hDrop i hi)]
theorem effQtyCeil_core_refines (rawB oi raw r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s') ↔ effQtyCeil rawB oi raw = some r := by
  unfold Core.Kernels.effQtyCeil effQtyCeil
  have := (Verify.mulDiv64Ceil_exists_ok_iff rawB oi raw r s hsp).trans (pure_mulDiv64Ceil_some_iff rawB oi raw r).symm
  by_cases hz : raw == 0
  · simp [hz, eq_comm, SolanaM.pure, Pure.pure]
  · by_cases hge : oi >= raw
    · simp [hz, hge, SolanaM.pure, Pure.pure]
    · simp [hz, hge, this]
theorem winnerGainK_core_refines (oiW rW dK r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', (DslBranch.condScalar (rW == 0 || oiW >= rW) (Query.Scalar.pure dK)
      (Query.Scalar.mulDiv oiW dK rW)).run s = .ok r s') ↔ winnerGainK oiW rW dK = some r := by
  unfold winnerGainK
  by_cases hg : rW == 0 || oiW >= rW
  · simp [hg, DslBranch.condScalar, Query.Scalar.pure, SolanaM.pure, Pure.pure]
  · simpa [hg, DslBranch.condScalar, Query.Scalar.mulDiv, mulDiv64,
      show rW ≠ 0 by grind, quot64_some] using Verify.mulDiv64_exists_ok_iff oiW dK rW r s hsp
theorem effQtyCeil_core_covers_true_notional (rawB oi raw r : UInt64) (s s' : SvmState)
    (hsp : 8 ≤ s.stackSp.toNat) (hraw : 0 < raw.toNat) (hoi : oi.toNat ≤ raw.toNat)
    (h : Core.Kernels.effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = effQtyCeilNat rawB.toNat oi.toNat raw.toNat ∧ rawB.toNat * oi.toNat ≤ r.toNat * raw.toNat := by
  obtain ⟨eff, he, hn⟩ := effQtyCeil_toNat rawB oi raw hraw hoi
  obtain rfl := Option.some.inj (((effQtyCeil_core_refines rawB oi raw r s hsp).mp ⟨s', h⟩).symm.trans he)
  exact ⟨hn, hn ▸ eff_as_ceil hraw hoi ▸ le_ceilDivN_mul hraw⟩
end Percolator.Verify.TypedAdlSafety
