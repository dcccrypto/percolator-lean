import Percolator.Verify.AbstractKernelSpecs
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedAdlSafety
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.SharePool
open LeanSVM.AccountView (dataPtr)
namespace Percolator.Verify.AbstractCensorshipBounds
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto Percolator
open Percolator.Verify.TypedAdlSafety
def D : Nat := 10000
theorem D_pos : 0 < D := by decide
/-- Moves are counted in half basis points: a full step is `2 * m` of `M`, the step one slot after the last update is `m` of `M`. -/
def M : Nat := 20000
theorem M_pos : 0 < M := by decide
def effMove (m cur last : Nat) : Nat := if cur = last + 1 ∧ 1 < m then m else 2 * m
def absd (p q : Nat) : Nat := if q ≥ p then q - p else p - q
def Within (p q e : Nat) : Prop := absd p q ≤ p * e / M
private theorem stepRatio {p q e : Nat} (h : Within p q e) : p * (M - e) ≤ q * M ∧ q * M ≤ p * (M + e) := by
  have b := (Nat.le_div_iff_mul_le M_pos).mp h
  rw [Nat.mul_sub, Nat.mul_add]
  by_cases hle : q ≥ p
  · have := Nat.mul_le_mul_right M hle
    simp only [absd, hle, ↓reduceIte, Nat.sub_mul] at b
    omega
  · have := Nat.mul_le_mul_right M (show q ≤ p by omega)
    simp only [absd, hle, ↓reduceIte, Nat.sub_mul] at b
    omega
inductive Reach (m E : Nat) : Nat → Nat → Nat → Prop
  | done (s p : Nat) : Reach m E s p p
  | step (s s' p p' q : Nat) : s < s' → s' ≤ E → Within p p' (effMove m s' s) → Reach m E s' p' q → Reach m E s p q
def LegalWindow (m last t K p q : Nat) : Prop :=
  q = p ∨ ∃ s₀ p₁, t ≤ s₀ ∧ s₀ < t + K ∧ Within p p₁ (effMove m s₀ last) ∧ Reach m (t + K - 1) s₀ p₁ q
def hMove (m : Nat) : Nat := effMove m 1 0
theorem effMove_dt1 (m s : Nat) : effMove m (s + 1) s = hMove m := by simp [hMove, effMove]
theorem effMove_ge2 (m s s' : Nat) (h : s + 2 ≤ s') : effMove m s' s = 2 * m := by simp [effMove, show s' ≠ s + 1 by omega]
def pairN (m : Nat) : Nat → Nat × Nat
  | 0 => (1, M + hMove m) | r + 1 => ((pairN m r).2, max ((pairN m r).2 * (M + hMove m)) ((pairN m r).1 * (M + 2 * m) * M))
def Nb (m r : Nat) : Nat := (pairN m r).1
def pairL (m : Nat) : Nat → Nat × Nat
  | 0 => (1, M - hMove m) | r + 1 => ((pairL m r).2, min ((pairL m r).2 * (M - hMove m)) ((pairL m r).1 * (M - 2 * m) * M))
def Lo (m r : Nat) : Nat := (pairL m r).1
private theorem Nb_step1 (m : Nat) : ∀ r, Nb m r * (M + hMove m) ≤ Nb m (r + 1)
  | 0 => Nat.le_of_eq (Nat.one_mul _) | _ + 1 => Nat.le_max_left ..
private theorem Lo_step1 (m : Nat) : ∀ r, Lo m (r + 1) ≤ Lo m r * (M - hMove m)
  | 0 => Nat.le_of_eq (Nat.one_mul _).symm | _ + 1 => Nat.min_le_left ..
private theorem composeRatio {a b c x y z w : Nat} (ab : a * x ≤ b * y) (bc : b * z ≤ c * w) :
    a * (x * z) ≤ c * (y * w) :=
  Nat.le_trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right z ab)
    (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_right y bc)
private def Band (m r p q : Nat) := p * Lo m r ≤ q * M ^ r ∧ q * M ^ r ≤ p * Nb m r
private theorem padBand {m r p q : Nat} (b : Band m r p q) : ∀ k, Band m (r + k) p q
  | 0 => b
  | k + 1 => by
    have ih := padBand b k
    rw [Band, Nat.add_succ, Nat.pow_succ, ← Nat.mul_assoc]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left p (Lo_step1 m _))
        (by simpa only [← Nat.mul_assoc] using Nat.mul_le_mul ih.1 (Nat.sub_le M (hMove m))),
      Nat.le_trans (Nat.mul_le_mul ih.2 (Nat.le_add_right M (hMove m)))
        (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left p (Nb_step1 m _))⟩
private theorem reachBand {m E s p q : Nat} (run : Reach m E s p q) {r : Nat} (hr : E = s + r) : Band m r p q := by
  induction run generalizing r with
  | done s p => simpa using padBand (m := m) (r := 0) (p := p) (q := p) (by simp [Band, Lo, Nb, pairL, pairN]) r
  | step s s' p p' q _ _ hw _ ih =>
    have rest := ih (r := E - s') (by omega)
    by_cases one : s' = s + 1
    · rw [one, effMove_dt1] at hw
      obtain rfl : r = E - s' + 1 := by omega
      exact ⟨Nat.le_trans (Nat.mul_le_mul_left p (Lo_step1 m _))
          (by simpa [Nat.pow_succ, Nat.mul_comm] using composeRatio (stepRatio hw).1 rest.1),
        Nat.le_trans (by simpa only [Nat.pow_succ] using composeRatio rest.2 (stepRatio hw).2)
          (Nat.mul_le_mul_left p (Nb_step1 m _))⟩
    · rw [effMove_ge2 m s s' (by omega)] at hw
      have pad := padBand rest (r - (E - s') - 2)
      rw [show r = E - s' + (r - (E - s') - 2) + 2 by omega]
      exact ⟨Nat.le_trans (Nat.mul_le_mul_left p (Nat.min_le_right ..))
          (by simpa [Lo, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
            Nat.mul_le_mul_right M (composeRatio (stepRatio hw).1 pad.1)),
        Nat.le_trans (by simpa [Nb, Nat.pow_succ, Nat.mul_assoc] using
            Nat.mul_le_mul_right M (composeRatio pad.2 (stepRatio hw).2))
          (Nat.mul_le_mul_left p (Nat.le_max_right ..))⟩
private theorem windowBand {m last t K p q : Nat} (hl : last + 2 ≤ t) (hK : 1 ≤ K) (hw : LegalWindow m last t K p q) :
    p * ((M - 2 * m) * Lo m (K - 1)) ≤ q * M ^ K ∧ q * M ^ K ≤ p * ((M + 2 * m) * Nb m (K - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.pow_succ]
  obtain ⟨start, price, _, _, first, rest⟩ := Or.elim (Or.symm hw) id fun same =>
    ⟨t, p, Nat.le_refl _, by omega, by simp [Within, absd], same.symm ▸ Reach.done t p⟩
  rw [effMove_ge2 m last start (by omega)] at first
  have step := padBand (reachBand rest (r := t + k - start) (by omega)) (k - (t + k - start))
  rw [show t + k - start + (k - (t + k - start)) = k by omega] at step
  exact ⟨by simpa only [Nat.mul_comm M] using composeRatio (stepRatio first).1 step.1,
    by simpa only [Nat.mul_comm (Nb m k)] using composeRatio step.2 (stepRatio first).2⟩
theorem ratio_preserved_close (a b oi rm qq rr : Nat) (hoi : 0 < oi)
    (h0 : a * rm ≤ b * oi) (hc : oi * rr ≤ qq * rm) : a * rr ≤ b * qq := by
  simpa only [Nat.mul_comm rr a] using SharePool.nav_monotone_trans
    (show rr * oi ≤ rm * qq by simpa only [Nat.mul_comm] using hc)
    (show rm * a ≤ b * oi by simpa only [Nat.mul_comm rm a] using h0) hoi
theorem surv_arith {PS qty p q eq₀ liqFee mm liq X R Lw : Nat}
    (hPS : 0 < PS) (hX : 0 < X) (hmm : mm ≤ D) (hliq : liq ≤ D) (hUpW : q * X ≤ p * R) (hDnW : p * Lw ≤ q * X)
    (hUp : R * (D + liq) ≤ X * (D + mm)) (hDn : X * (D - mm) ≤ Lw * (D - liq))
    (hMm : ceilDivN (qty * p) PS * mm / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * liq) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ := by
  have price : absd p q * D + q * liq ≤ p * mm := by
    unfold absd
    split
    · have le := Nat.mul_le_mul_right D (show p ≤ q by omega)
      have up : (D + liq) * q ≤ (D + mm) * p := ratio_preserved_close _ _ _ _ _ _ hX
        (by simpa only [Nat.mul_comm] using hUp) (by simpa only [Nat.mul_comm] using hUpW)
      simp only [Nat.add_mul] at up
      rw [Nat.sub_mul]
      simp only [Nat.mul_comm] at up le ⊢
      omega
    · have := ratio_preserved_close _ _ _ _ _ _ hX hDnW (by simpa only [Nat.mul_comm Lw] using hDn)
      have := Nat.mul_le_mul_right D (show q ≤ p by omega)
      have := Nat.mul_le_mul_left p hmm
      have := Nat.mul_le_mul_left q hliq
      simp only [Nat.sub_mul, Nat.mul_sub] at *
      omega
  have := Nat.mul_le_mul_right D (Nat.div_mul_le_self (qty * absd p q) PS)
  have := Nat.mul_le_mul_right PS ((Nat.le_div_iff_mul_le D_pos).mp hFee)
  have := Nat.mul_le_mul_right liq (Nat.div_mul_le_self (qty * q) PS)
  have := Nat.mul_le_mul_left qty price
  have := Nat.mul_le_mul_right mm (le_ceilDivN_mul (x := qty * p) hPS)
  refine Nat.le_trans ((Nat.le_div_iff_mul_le D_pos).mpr (Nat.le_of_mul_le_mul_right (c := PS) ?_ hPS)) hMm
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] at *
  omega
theorem window_survival {m last t K p q qty PS eq₀ liqFee mm liq : Nat}
    (_hm : m ≤ D) (hPS : 0 < PS) (hmm : mm ≤ D) (hliq : liq ≤ D) (hl : last + 2 ≤ t) (hK : 1 ≤ K)
    (hW : LegalWindow m last t K p q) (hUp : (M + 2 * m) * Nb m (K - 1) * (D + liq) ≤ M ^ K * (D + mm))
    (hDn : M ^ K * (D - mm) ≤ (M - 2 * m) * Lo m (K - 1) * (D - liq))
    (hMm : ceilDivN (qty * p) PS * mm / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * liq) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  surv_arith (R := (M + 2 * m) * Nb m (K - 1)) (Lw := (M - 2 * m) * Lo m (K - 1)) hPS
    (Nat.pow_pos M_pos) hmm hliq (windowBand hl hK hW).2 (windowBand hl hK hW).1 hUp hDn hMm hFee
private theorem okS (m K : Nat)
    (b : m ≤ D ∧ 1 ≤ K ∧ (M + 2 * m) * Nb m (K - 1) * (D + 50) ≤ M ^ K * (D + 1000) ∧
      M ^ K * (D - 1000) ≤ (M - 2 * m) * Lo m (K - 1) * (D - 50))
    {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS) (hl : last + 2 ≤ t) (hW : LegalWindow m last t K p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  window_survival b.1 hPS (by decide) (by decide) hl b.2.1 hW b.2.2.1 b.2.2.2 hMm hFee
theorem censorship_schedule_m25_exact : type_of% (@okS 25 71 (by decide +kernel)) := @okS 25 71 (by decide +kernel)
theorem censorship_schedule_m20_exact : type_of% (@okS 20 89 (by decide +kernel)) := @okS 20 89 (by decide +kernel)
theorem censorship_schedule_m12_exact : type_of% (@okS 12 149 (by decide +kernel)) := @okS 12 149 (by decide +kernel)
theorem censorship_schedule_m8_exact : type_of% (@okS 8 224 (by decide +kernel)) := @okS 8 224 (by decide +kernel)
theorem dp_eq_closed_form : Nb 25 70 = (M + 25) ^ 70 ∧ Nb 25 71 = (M + 25) ^ 71 ∧
    Nb 20 88 = (M + 20) ^ 88 ∧ Nb 12 148 = (M + 12) ^ 148 ∧ Nb 8 223 = (M + 8) ^ 223 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
def climbE (m g : Nat) : Nat := effMove m g 0
def climb (m : Nat) : List Nat → Nat → Nat | [], p => p | g :: gs, p => climb m gs (p + p * climbE m g / M)
theorem reach_climb (m E : Nat) : ∀ (gs : List Nat) (s p : Nat), (∀ g ∈ gs, 1 ≤ g) →
    s + gs.sum ≤ E → Reach m E s p (climb m gs p)
  | [] , s, p, _, _ => Reach.done s p
  | g :: gs, s, p, hg, hs => by
    have := hg g (List.mem_cons_self ..)
    have : (g :: gs).sum = g + gs.sum := List.sum_cons
    exact Reach.step s (s + g) p _ _ (by omega) (by omega) (by simp [climbE, effMove, Within, absd])
      (reach_climb m E gs (s + g) _ (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (by omega))
theorem window_of_climb {m last t K p : Nat} (gs : List Nat) (hgs : ∀ g ∈ gs, 1 ≤ g)
    (hsum : gs.sum + 1 ≤ K) (hl : last + 2 ≤ t) : LegalWindow m last t K p (climb m (2 :: gs) p) :=
  Or.inr ⟨t, p + p * climbE m 2 / M, Nat.le_refl _, by omega,
    by simp [climbE, effMove, show ¬ (t = last + 1 ∧ 1 < m) by omega, Within, absd],
    reach_climb m (t + K - 1) gs t _ hgs (by omega)⟩
private theorem brk (m K : Nat) (gs : List Nat)
    (v : ∀ a ∈ gs, 1 ≤ a := by
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton]
      omega)
    (f : gs.sum + 1 ≤ K := by decide +kernel)
    (l : ceilDivN (1 * 100000000000) 1 * 1000 / D < 1 * absd 100000000000 (climb m (2 :: gs) 100000000000) / 1 +
      (1 * climb m (2 :: gs) 100000000000 / 1 * 50) / D := by decide +kernel) :
    LegalWindow m 0 2 K 100000000000 (climb m (2 :: gs) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D < 1 * absd 100000000000 (climb m (2 :: gs) 100000000000) / 1 +
      (1 * climb m (2 :: gs) 100000000000 / 1 * 50) / D := ⟨window_of_climb _ v f (by decide), l⟩
theorem censorship_schedule_m25_tight : type_of% (brk 25 72 (List.replicate 35 2 ++ [1])) := brk 25 72 _
theorem censorship_schedule_m20_tight : type_of% (brk 20 90 (List.replicate 89 1)) := brk 20 90 _
theorem censorship_schedule_m12_tight : type_of% (brk 12 150 (List.replicate 149 1)) := brk 12 150 _
theorem censorship_schedule_m8_tight : type_of% (brk 8 225 (List.replicate 224 1)) := brk 8 225 _
/-- The compiled limit `⌊p * m / den⌋` (`den` = 20,000 one slot after the last update, else 10,000) is the model's step. -/
theorem effU64_div (p slot l m den : UInt64) (hlt : l < slot)
    (hDen : den = if (slot == l + 1) = true ∧ m > 1 then 2 * BPS_DEN else BPS_DEN) :
    p.toNat * m.toNat / den.toNat = p.toNat * effMove m.toNat slot.toNat l.toNat / M := by
  have h1 : slot = l + 1 ↔ slot.toNat = l.toNat + 1 := by
    rw [← UInt64.toNat_inj, LoopAuto.idx_succ_toNat hlt]
  have h2 : m > 1 ↔ 1 < m.toNat := UInt64.lt_iff_toNat_lt
  simp only [effMove, beq_iff_eq, h1, h2] at hDen ⊢
  split at hDen <;> rename_i h <;> rw [hDen]
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h, Nat.mul_left_comm]
    exact (Nat.mul_div_mul_left (p.toNat * m.toNat) 10000 (by decide : 0 < 2)).symm
abbrev NonEmptyMkt (m : Market) : Prop := ¬ (m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0)
open Percolator.TypedAccounts in
theorem compiled_handleUpdateOracle_effMaxMove_matches (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : Core.SimpleOps.handleUpdateOracle input s = .ok () s') :
    ∃ mkt oracleAuth ix progId, Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (dataPtr mkt) Market.size → (Market.read s (dataPtr mkt)).lastOracleSlot.toNat < s.slot.toNat ∧
        (Market.read s' (dataPtr mkt)).lastOracleSlot = s.slot ∧ (NonEmptyMkt (Market.read s (dataPtr mkt)) →
          Within (Market.read s (dataPtr mkt)).markPrice.toNat (Market.read s' (dataPtr mkt)).markPrice.toNat
            (effMove (Market.read s (dataPtr mkt)).maxMoveBps.toNat s.slot.toNat
              (Market.read s (dataPtr mkt)).lastOracleSlot.toNat))) := by
  obtain ⟨mkt, oracleAuth, ix, progId, hUnpack, _, _, hspec⟩ :=
    TypedOracleAdapterSpecs.core_op4_oracle_auth_and_clamp input s s' hLo hHi hNe h
  refine ⟨mkt, oracleAuth, ix, progId, hUnpack, fun hv => ?_⟩
  obtain ⟨_, _, hLast, hGt, hMark, _, _, hEff, hClamp, -⟩ := hspec hv
  refine ⟨UInt64.lt_iff_toNat_lt.mp hGt, hLast, fun hne => ?_⟩
  rw [Within, ← effU64_div _ _ _ _ _ hGt hEff, hMark]
  change MathSpecs.natAbsDiff _ _ ≤ _
  rw [← UInt64ArithAuto.raw_absDiff]
  exact hClamp.resolve_left hne
open Percolator.TypedAccounts in
theorem compiled_handleUpdateOracle_is_reach_step (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : Core.SimpleOps.handleUpdateOracle input s = .ok () s') (E q : Nat) :
    ∃ mkt oracleAuth ix progId, Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (dataPtr mkt) Market.size → s.slot.toNat ≤ E → NonEmptyMkt (Market.read s (dataPtr mkt)) →
        let m := Market.read s (dataPtr mkt)
        Reach m.maxMoveBps.toNat E s.slot.toNat (Market.read s' (dataPtr mkt)).markPrice.toNat q →
        Reach m.maxMoveBps.toNat E m.lastOracleSlot.toNat m.markPrice.toNat q) :=
  let ⟨mkt, oa, ix, pid, hU, hm⟩ := compiled_handleUpdateOracle_effMaxMove_matches input s s' hLo hHi hNe h
  ⟨mkt, oa, ix, pid, hU, fun hv hE hne hr => Reach.step _ _ _ _ _ (hm hv).1 hE ((hm hv).2.2 hne) hr⟩
theorem ratio_preserved_open (a b oi raw qty r : Nat) (hoi : 0 < oi)
    (h0 : a * raw ≤ b * oi) (hr : r * oi ≤ qty * raw) : a * (raw + r) ≤ b * (oi + qty) := by
  simpa only [Nat.mul_add] using
    Nat.add_le_add h0 (ratio_preserved_close a b oi raw qty r hoi h0 (Nat.mul_comm oi r ▸ hr))
theorem postAdl_open_preserves_adl_min {qty oi raw add : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Core.Kernels.postAdlRawAddU64 qty oi raw s = .ok add s') :
    (raw = 0 → add.toNat = qty.toNat) ∧ (raw ≠ 0 → 0 < oi.toNat ∧ oi.toNat ≤ raw.toNat ∧ qty.toNat ≤ add.toNat ∧
      oi.toNat * (raw.toNat + add.toNat) ≤ (oi.toNat + qty.toNat) * raw.toNat ∧
      (ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat →
        ADL_MIN.toNat ≤ ADL_ONE.toNat * (oi.toNat + qty.toNat) / (raw.toNat + add.toNat))) := by
  obtain ⟨hv, hpos, -⟩ := Core.Kernels.Specs.postAdlRawAddU64_spec hSp h
  refine ⟨fun h0 => by simp [hv, h0], fun hne => ?_⟩
  obtain ⟨hoi, hle⟩ := hpos hne
  have := Nat.div_mul_le_self (qty.toNat * raw.toNat) oi.toNat
  have := Nat.mul_le_mul_left qty.toNat hle
  rw [ite_eq_right hne] at hv
  have ⟨larger, prod⟩ : qty.toNat ≤ add.toNat ∧ add.toNat * oi.toNat ≤ qty.toNat * raw.toNat := by
    rw [hv]
    grind
  have r' : oi.toNat * (raw.toNat + add.toNat) ≤ (oi.toNat + qty.toNat) * raw.toNat :=
    Nat.mul_comm raw.toNat _ ▸ ratio_preserved_open oi.toNat raw.toNat oi.toNat raw.toNat qty.toNat add.toNat hoi
      (Nat.le_of_eq (Nat.mul_comm ..)) prod
  exact ⟨hoi, hle, larger, r', fun hadl => (Nat.le_div_iff_mul_le (by omega)).mpr
    (ratio_preserved_close _ _ _ _ _ _ hoi ((Nat.le_div_iff_mul_le (by omega)).mp hadl) r')⟩
theorem sideCapAndRedU64_spec {oi rMkt rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Core.Kernels.sideCapAndRedU64 oi rMkt rLeg qty s = .ok red s') :
    qty.toNat ≤ oi.toNat ∧ 0 < rMkt.toNat ∧ 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧
    red.toNat ≤ rMkt.toNat ∧ qty.toNat * rMkt.toNat ≤ red.toNat * oi.toNat := by
  unfold Core.Kernels.sideCapAndRedU64 at h
  svm_symexec +split h using [Core.Kernels.proportionalRawRedU64]
  all_goals
    simp only [beq_iff_eq] at hret
    rw [← hret] at hreq_2
    refine ⟨le_iff_toNat.mp hreq.1.1, lt_iff_toNat.mp hreq.2, lt_iff_toNat.mp hreq_2.1.1,
      le_iff_toNat.mp hreq_2.1.2, le_iff_toNat.mp hreq_2.2, ?_⟩
  all_goals try grind only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  all_goals
    have bound : qty.toNat * rMkt.toNat ≤ rLeg.toNat * oi.toNat := (Nat.le_div_iff_mul_le hmulDiv_1).mp (by
      split at hreq_1
      · simp_all [lt_iff_toNat, le_iff_toNat]
      · simp_all [lt_iff_toNat, le_iff_toNat]
        omega)
    first
      | simpa [hret] using bound
      | have ceil := le_ceilDiv_mul (qty.toNat * rMkt.toNat) oi.toNat hmulDiv_1_1
        rw [ceilDiv_eq, ← hmulDiv_2_1] at ceil
        rcases (show red = rLeg ∨ a.toNat ≤ red.toNat by
          grind only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]) with rfl | le
        · exact bound
        · exact Nat.le_trans ceil (Nat.mul_le_mul_right _ le)
theorem postAdl_close_preserves_adl_min {oi raw rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Core.Kernels.sideCapAndRedU64 oi raw rLeg qty s = .ok red s') :
    oi.toNat * (raw.toNat - red.toNat) ≤ (oi.toNat - qty.toNat) * raw.toNat ∧
    (0 < raw.toNat - red.toNat → ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat →
      ADL_MIN.toNat ≤ ADL_ONE.toNat * (oi.toNat - qty.toNat) / (raw.toNat - red.toNat)) := by
  obtain ⟨hqo, hraw, -, -, hrr, hmul⟩ := sideCapAndRedU64_spec hSp h
  have hc : oi.toNat * (raw.toNat - red.toNat) ≤ (oi.toNat - qty.toNat) * raw.toNat := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm oi.toNat red.toNat]
    omega
  refine ⟨hc, fun hpos hadl => (Nat.le_div_iff_mul_le hpos).mpr (ratio_preserved_close _ _ _ _ _ _ ?_
    ((Nat.le_div_iff_mul_le hraw).mp hadl) hc)⟩
  have h0 := (Nat.le_div_iff_mul_le hraw).mp hadl
  exact Nat.pos_of_ne_zero fun h1 => by
    simp [h1, ADL_MIN] at h0
    omega
/-- Funding of one interval in K units at a fixed price and rate (`den = FUND_DEN_K`). -/
def fundingK (price rate slots den : Nat) : Nat := price * (rate * slots) / den

/-- Cranking an interval in two parts instead of one never pays more and loses at most one K unit. -/
theorem fundingK_split (price rate d₁ d₂ den : Nat) (hd : 0 < den) :
    fundingK price rate d₁ den + fundingK price rate d₂ den ≤ fundingK price rate (d₁ + d₂) den ∧
    fundingK price rate (d₁ + d₂) den ≤ fundingK price rate d₁ den + fundingK price rate d₂ den + 1 := by
  unfold fundingK
  rw [Nat.mul_add, Nat.mul_add, Nat.add_div hd]
  split <;> omega

/-- `n` cranks of `d` slots each against one crank of `n * d` slots: at most one K unit apart per update. -/
theorem fundingK_crank_spacing (price rate d den : Nat) (hd : 0 < den) :
    ∀ n, n * fundingK price rate d den ≤ fundingK price rate (n * d) den ∧
      fundingK price rate (n * d) den ≤ n * fundingK price rate d den + n
  | 0 => by simp [fundingK]
  | n + 1 => by
      have ih := fundingK_crank_spacing price rate d den hd n
      have h := fundingK_split price rate (n * d) d den hd
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
/-- A side debit of `dK` K units on a side cut by ADL: the loser pays at most one K unit per raw unit too much, for
    every `dK`. From one whole price atom (`K_SCALE ≤ dK`) on that is at most 10% of the honest charge. -/
theorem active_funding_overcharge_bounded {oi raw dK r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil oi dK raw s = .ok r s')
    (hraw : 0 < raw.toNat) (hadl : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat)
    (rawB : Nat) :
    oi.toNat * dK.toNat ≤ r.toNat * raw.toNat ∧ r.toNat ≤ oi.toNat * dK.toNat / raw.toNat + 1 ∧
    (K_SCALE.toNat ≤ dK.toNat → 10 * r.toNat ≤ 11 * (oi.toNat * dK.toNat / raw.toNat)) ∧
    rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) ≤ rawB ∧
    rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)
      ≤ effQtyCeilNat rawB oi.toNat raw.toNat / 10000000 := by
  obtain ⟨_, _, _, hge, hc2, hc1, _⟩ := UInt64ArithAuto.mulDiv64Ceil_nat hSp.1 h
  have hr1000 := raw_le_thousand_oi_of_adl_min _ _ hraw hadl
  have hid (hd : K_SCALE.toNat ≤ dK.toNat) : 10 ≤ oi.toNat * dK.toNat / raw.toNat :=
    (Nat.le_div_iff_mul_le hraw).mpr (Nat.le_trans (Nat.mul_le_mul_left _ hr1000) (Nat.le_trans
      (Nat.le_of_eq (by rw [show K_SCALE.toNat = 10000 from rfl]; omega)) (Nat.mul_le_mul_left oi.toNat hd)))
  have hB : rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) ≤ rawB := by
    simpa using Nat.mul_le_mul_left rawB (by omega : r.toNat - oi.toNat * dK.toNat / raw.toNat ≤ 1)
  refine ⟨hc1, hc2, fun hd => by have := hid hd; omega, hB, ?_⟩
  rw [show POS_SCALE.toNat * K_SCALE.toNat = 1000 * 10000000 by decide,
    ← Nat.mul_div_mul_left (effQtyCeilNat rawB oi.toNat raw.toNat) 10000000 (by decide : 0 < 1000)]
  exact Nat.div_le_div_right (Nat.le_trans hB (rawB_le_thousand_eff rawB oi.toNat raw.toNat hraw hr1000))
/-- With positions open the mark moves by at most one full step. From a price where a full step is at least one unit it can therefore only reach
    a price where the next unit up has a full step again: the first price below the floor is the only frozen one it can get to. -/
theorem stuck_price_is_first_below (p m s : Nat) (hm : m ≤ 10_000) (hp : 10_000 ≤ p * m) (hs : s ≤ p * m / 10_000) :
    10_000 ≤ (p - s + 1) * m := by
  have h1 : s * 10_000 ≤ p * m := Nat.le_trans (Nat.mul_le_mul_right _ hs) (Nat.div_mul_le_self ..)
  have h2 : s ≤ p := by have := Nat.mul_le_mul_left p hm; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  have e1 : (s + d) * m = s * m + d * m := Nat.add_mul ..
  have e2 : s * 10_000 = s * m + s * k := by rw [hk, Nat.mul_add]
  have e3 : (d + 1) * m = d * m + m := Nat.succ_mul ..
  rcases Nat.eq_zero_or_pos s with rfl | h0
  · omega
  · have : k ≤ s * k := Nat.le_mul_of_pos_left _ h0
    omega
/-- `refusesStuck` in `Nat`: with a staleness limit of two slots or more it holds exactly where the next unit up has a full step. -/
theorem refusesStuck_iff (p m ms : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (hm : m.toNat ≤ 10_000) :
    Percolator.OracleAdapter.refusesStuck p m ms = true ↔ 2 ≤ ms.toNat ∧ 10_000 ≤ (p.toNat + 1) * m.toNat := by
  have h1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change p.toNat + 1 < _; omega)
  have h2 : ((p + 1) * m).toNat = (p.toNat + 1) * m.toNat := by
    rw [UInt64.toNat_mul, h1]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.succ_le_succ hp) hm) (by decide))
  unfold Percolator.OracleAdapter.refusesStuck
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, ge_iff_le, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, h2]
  exact Iff.rfl
/-- `crankStepAndFunding`: funding of at most half the largest step `M` (price units) is served first, the price moves at most the rest.
    Together they stay within Core's limit, and the rest is at least one unit, so funding can never stop the mark. -/
theorem funding_then_step_within_clamp (M F s : Nat) (hM : 2 ≤ M) (hF : F ≤ M / 2 * 10_000) (hs : s ≤ M - M / 2 + (M / 2 * 10_000 - F) / 10_000) :
    s * 10_000 + F ≤ M * 10_000 ∧ 1 ≤ M - M / 2 + (M / 2 * 10_000 - F) / 10_000 := by
  omega
/-- A wait of `a + b` slots at one rate pays, in two cranks, what it pays in one, up to one K unit: a crank in between cannot erase it. -/
theorem split_wait_pays_the_same (p r a b den : Nat) (hd : 0 < den) :
    p * (r * a) / den + p * (r * b) / den ≤ p * (r * (a + b)) / den ∧
    p * (r * (a + b)) / den ≤ p * (r * a) / den + p * (r * b) / den + 1 := by
  rw [Nat.mul_add, Nat.mul_add]
  generalize p * (r * a) = x
  generalize p * (r * b) = y
  have hx := Nat.div_add_mod x den
  have hy := Nat.div_add_mod y den
  have hxl := Nat.mod_lt x hd
  have hyl := Nat.mod_lt y hd
  constructor
  · rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]
    have := Nat.div_mul_le_self x den
    have := Nat.div_mul_le_self y den
    omega
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm] at hx hy
    omega
/-! ### Funding on a side cut by a bankruptcy: `OracleAdapter.wholeFunding` -/
/-- Payer: `p` whole K units per raw unit, and the amount `p * raw / oi` for which Core charges at most `p`. -/
theorem whole_payer (oi raw f : Nat) :
    oi * f / raw * raw / oi ≤ f ∧ oi * f / raw * raw ≤ oi * f ∧
    oi * (oi * f / raw * raw / oi) ≤ oi * f / raw * raw := by
  have h1 : oi * f / raw * raw ≤ oi * f := Nat.div_mul_le_self ..
  exact ⟨Nat.div_le_of_le_mul h1, h1, Nat.mul_div_le ..⟩
/-- Receiver: the least amount that still gives the whole number of K units per raw unit it gets for `f`. -/
theorem whole_receiver (oi raw f : Nat) (ho : 0 < oi) (hr : 0 < raw) :
    (oi * f / raw * raw + oi - 1) / oi ≤ f ∧ oi * ((oi * f / raw * raw + oi - 1) / oi) / raw = oi * f / raw := by
  have h1 : oi * f / raw * raw ≤ oi * f := Nat.div_mul_le_self ..
  have hle : (oi * f / raw * raw + oi - 1) / oi ≤ f := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ho, Nat.succ_mul, Nat.mul_comm f]
    omega
  refine ⟨hle, Nat.le_antisymm (Nat.div_le_div_right (Nat.mul_le_mul_left _ hle)) ?_⟩
  rw [Nat.le_div_iff_mul_le hr]
  have h3 := Nat.div_add_mod (oi * f / raw * raw + oi - 1) oi
  have h4 := Nat.mod_lt (oi * f / raw * raw + oi - 1) ho
  omega
/-- The amount `f`, cut to a whole number of K units per raw unit on the paying side `(oiP, rP)`, then to the least that gives the receiving side
    `(oiR, rR)` the same whole number of K units per raw unit. -/
def wholeNat (f oiP rP oiR rR : Nat) : Nat :=
  let pay := if rP ≤ oiP ∨ oiP = 0 then f else oiP * f / rP * rP / oiP
  if rR ≤ oiR ∨ oiR = 0 then pay else (oiR * pay / rR * rR + oiR - 1) / oiR
private theorem second_cut_le (pay oiR rR : Nat) : (if rR ≤ oiR ∨ oiR = 0 then pay else (oiR * pay / rR * rR + oiR - 1) / oiR) ≤ pay := by
  split
  · exact Nat.le_refl _
  · exact (whole_receiver oiR rR pay (by omega) (by omega)).1
theorem wholeNat_le (f oiP rP oiR rR : Nat) : wholeNat f oiP rP oiR rR ≤ f := by
  unfold wholeNat
  refine Nat.le_trans (second_cut_le ..) ?_
  split
  · exact Nat.le_refl _
  · exact (whole_payer oiP rP f).1
/-- **Nothing is charged that gives the receiver nothing.** An amount above 0 gives a receiver cut by a bankruptcy at least one K unit per raw unit. -/
theorem wholeNat_reaches (f oiP rP oiR rR : Nat) (ho : 0 < oiR) (hr : oiR < rR) (h : wholeNat f oiP rP oiR rR ≠ 0) :
    1 ≤ oiR * wholeNat f oiP rP oiR rR / rR := by
  unfold wholeNat at h ⊢
  dsimp only at h ⊢
  rw [ite_eq_right (by omega : ¬ (rR ≤ oiR ∨ oiR = 0))] at h ⊢
  rw [(whole_receiver oiR rR _ ho (by omega)).2]
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => h ?_
  rw [h0, Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)
/-- What an amount `A ≤ p * raw` costs beside a price move `x` of the same update: at most `p` K units per raw unit, whichever way the price goes. -/
theorem costs_at_most (A p raw : Nat) (hr : 0 < raw) (h : A ≤ p * raw) (x : Nat) :
    (x + A + raw - 1) / raw ≤ (x + raw - 1) / raw + p ∧ (A ≤ x → x / raw ≤ (x - A) / raw + p) ∧ (x ≤ A → x / raw + (A - x + raw - 1) / raw ≤ p) := by
  refine ⟨?_, fun hx => ?_, fun hx => ?_⟩
  · rw [← Nat.add_mul_div_right _ _ hr]
    exact Nat.div_le_div_right (by omega)
  · rw [← Nat.add_mul_div_right _ _ hr]
    exact Nat.div_le_div_right (by omega)
  · have h1 := Nat.div_mul_le_self x raw
    rw [Nat.add_comm, ← Nat.add_mul_div_right _ _ hr, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hr, Nat.succ_mul]
    omega
/-- **No side pays more than the funding due.** A payer cut by a bankruptcy pays, per raw unit and on top of a price move `x` (loss, gain larger than the
    funding, gain smaller than it) of the same update, at most `p` K units, and `p` over all its raw units is at most the funding of its open interest. -/
theorem wholeNat_payer (f oiP rP oiR rR : Nat) (ho : 0 < oiP) (hr : oiP < rP) :
    ∃ p, p * rP ≤ oiP * f ∧
      ∀ x, (x + oiP * wholeNat f oiP rP oiR rR + rP - 1) / rP ≤ (x + rP - 1) / rP + p ∧
        (oiP * wholeNat f oiP rP oiR rR ≤ x → x / rP ≤ (x - oiP * wholeNat f oiP rP oiR rR) / rP + p) ∧
        (x ≤ oiP * wholeNat f oiP rP oiR rR → x / rP + (oiP * wholeNat f oiP rP oiR rR - x + rP - 1) / rP ≤ p) := by
  obtain ⟨_, h2, h3⟩ := whole_payer oiP rP f
  refine ⟨_, h2, costs_at_most _ _ _ (by omega) (Nat.le_trans (Nat.mul_le_mul_left _ ?_) h3)⟩
  unfold wholeNat
  rw [ite_eq_right (by omega : ¬ (rP ≤ oiP ∨ oiP = 0))]
  exact second_cut_le ..
private theorem room_next {s t : SvmState} {n : Nat} (hr : MathSpecs.StackRoom s (n + 8)) (h : t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) :
    MathSpecs.StackRoom t n := by
  obtain ⟨h1, h2⟩ := hr
  have h8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 8 ≤ _; omega))
  rcases h with h | h <;> rw [MathSpecs.StackRoom, h] <;> omega
private theorem floor_step {a b d q : UInt64} {s t : SvmState} {n : Nat} (hr : MathSpecs.StackRoom s (n + 8)) (h : Math.mulDiv64 a b d s = .ok q t) :
    q.toNat = a.toNat * b.toNat / d.toNat ∧ MathSpecs.StackRoom t n := by
  obtain ⟨_, hq, hs, _⟩ := Math.mulDiv64_ok_spec a b d q s t (Nat.le_trans (Nat.le_add_left ..) hr.1) h
  exact ⟨hq, room_next hr hs⟩
private theorem ceil_step {a b d q : UInt64} {s t : SvmState} {n : Nat} (hr : MathSpecs.StackRoom s (n + 8)) (h : Math.mulDiv64Ceil a b d s = .ok q t) :
    q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ MathSpecs.StackRoom t n := by
  obtain ⟨_, hq, hs, _⟩ := Math.mulDiv64Ceil_ok_spec a b d q s t (Nat.le_trans (Nat.le_add_left ..) hr.1) h
  exact ⟨hq, room_next hr hs⟩
private theorem skip_iff (r o : UInt64) : (decide (r ≤ o) || o == 0) = true ↔ r.toNat ≤ o.toNat ∨ o.toNat = 0 := by
  rw [Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  exact Iff.rfl
private theorem sides_ok {f oiP rP oiR rR r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 32)
    (h : (do
      let pay ← if rP <= oiP || oiP == 0 then pure f else Math.mulDiv64 (← Math.mulDiv64 oiP f rP) rP oiP
      if rR <= oiR || oiR == 0 then return pay else Math.mulDiv64Ceil (← Math.mulDiv64 oiR pay rR) rR oiR : SolanaM UInt64) s = .ok r t) :
    r.toNat = wholeNat f.toNat oiP.toNat rP.toNat oiR.toNat rR.toNat := by
  obtain ⟨pay, s1, hg, h2⟩ : ∃ pay s1, (pay.toNat = (if rP.toNat ≤ oiP.toNat ∨ oiP.toNat = 0 then f.toNat
      else oiP.toNat * f.toNat / rP.toNat * rP.toNat / oiP.toNat) ∧ MathSpecs.StackRoom s1 16) ∧
      (if (decide (rR ≤ oiR) || oiR == 0) = true then pure pay
        else Math.mulDiv64 oiR pay rR >>= fun q => Math.mulDiv64Ceil q rR oiR : SolanaM UInt64) s1 = .ok r t := by
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨pay, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h1
      refine ⟨_, _, ⟨?_, room.mono (by decide)⟩, h2⟩
      rw [ite_eq_left ((skip_iff ..).mp hc)]
    · rename_i hc
      obtain ⟨q, s2, h3, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨pay, s1, h4, h2⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hq, r2⟩ := floor_step (n := 24) room h3
      obtain ⟨hc2, r3⟩ := floor_step (n := 16) r2 h4
      refine ⟨_, _, ⟨?_, r3⟩, h2⟩
      rw [ite_eq_right (fun x => hc ((skip_iff ..).mpr x)), hc2, hq]
  obtain ⟨hg, r1⟩ := hg
  unfold wholeNat
  dsimp only
  rw [← hg]
  split at h2
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h2
    rw [ite_eq_left ((skip_iff ..).mp hc)]
  · rename_i hc
    obtain ⟨q, s2, h3, h4⟩ := (bind_ok_iff ..).mp h2
    obtain ⟨hq, r2⟩ := floor_step (n := 8) r1 h3
    obtain ⟨hc2, _⟩ := ceil_step (n := 0) r2 h4
    rw [ite_eq_right (fun x => hc ((skip_iff ..).mpr x)), hc2, hq]
/-- `wholeFunding` computes `wholeNat`: longs pay at sign 0, shorts at any other. -/
theorem wholeFunding_ok {sign : UInt8} {f oiL oiS rL rS r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 32)
    (h : OracleAdapter.wholeFunding sign f oiL oiS rL rS s = .ok r t) :
    r.toNat = if sign == 0 then wholeNat f.toNat oiL.toNat rL.toNat oiS.toNat rS.toNat
      else wholeNat f.toNat oiS.toNat rS.toNat oiL.toNat rL.toNat := by
  unfold OracleAdapter.wholeFunding at h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le] at hc
    rcases hc with hc | ⟨h1, h2⟩
    · subst hc
      split <;> exact (Nat.le_zero.mp (wholeNat_le ..)).symm
    · split <;> simp [wholeNat, h1, h2]
  · cases hs : sign == 0
    · rw [hs] at h
      exact sides_ok room h
    · rw [hs] at h
      exact sides_ok room h
end Percolator.Verify.AbstractCensorshipBounds
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCensorshipBounds."
