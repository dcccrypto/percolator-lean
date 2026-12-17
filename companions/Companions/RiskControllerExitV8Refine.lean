import Percolator.Core.Kernels
import LeanSVM.Verify.MathAuto
import Companions.RiskControllerExitV8

/-! # RC v8: the Nat kernels of `RiskControllerExitV8` refine Toly's runtime (a653dcf)

Every `.ok` run of the runtime `legCloseCap` returns exactly `ExitV8.lcc` (as `Nat`). -/

namespace ExitV8.Refine
open LeanSVM

theorem legCloseCap_ok (rawB oi raw r : UInt64) (s s' : SvmState) (hSp : 8 ≤ s.stackSp.toNat)
    (h : Percolator.Core.Kernels.legCloseCap rawB oi raw s = .ok r s') :
    r.toNat = ExitV8.lcc rawB.toNat oi.toNat raw.toNat := by
  unfold Percolator.Core.Kernels.legCloseCap at h
  unfold ExitV8.lcc
  by_cases h0 : raw = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, pure, SolanaM.pure, SvmStep.ok.injEq] at h
    simp [← h.1]
  · have h0' : (raw == 0) = false := by simpa using h0
    have hn : raw.toNat ≠ 0 := by
      intro e; apply h0; exact UInt64.toNat_inj.mp (by simpa using e)
    simp only [h0', Bool.false_eq_true, ↓reduceIte, hn] at h ⊢
    by_cases hge : oi ≥ raw
    · have hge' : raw.toNat ≤ oi.toNat := UInt64.le_iff_toNat_le.mp hge
      simp only [hge, ↓reduceIte, pure, SolanaM.pure, SvmStep.ok.injEq, hge'] at h ⊢
      rw [h.1]
    · have hge' : ¬ raw.toNat ≤ oi.toNat := fun x => hge (UInt64.le_iff_toNat_le.mpr x)
      simp only [hge, ↓reduceIte, hge'] at h ⊢
      have ⟨_, hq⟩ := LeanSVM.Verify.MathAuto.mulDiv64_lift hSp h
      exact hq.1

theorem toNat_eq_zero_iff (x : UInt64) : x.toNat = 0 ↔ x = 0 := by
  constructor
  · intro e; exact UInt64.toNat_inj.mp (by simpa using e)
  · intro e; subst e; rfl

theorem ite_lt_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  by_cases hl : a < b
  · have := UInt64.lt_iff_toNat_lt.mp hl; simp only [hl, ↓reduceIte]; omega
  · have : ¬ a.toNat < b.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
    simp only [hl, ↓reduceIte]; omega

theorem prr_ok (qty rawLeg rawSide oiSide r : UInt64) (s s' : SvmState) (hSp : 8 ≤ s.stackSp.toNat)
    (h : Percolator.Core.Kernels.proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    r.toNat = ExitV8.prr qty.toNat rawLeg.toNat rawSide.toNat oiSide.toNat := by
  unfold Percolator.Core.Kernels.proportionalRawRedU64 at h
  unfold ExitV8.prr
  simp only [Bind.bind, Pure.pure] at h
  by_cases hz : (oiSide == 0 || rawSide == 0) = true
  · simp only [hz, ↓reduceIte, SolanaM.pure, SvmStep.ok.injEq] at h
    have : oiSide.toNat = 0 ∨ rawSide.toNat = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with e | e <;> simp [e]
    simp [this, ← h.1]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    have hz' : ¬ (oiSide.toNat = 0 ∨ rawSide.toNat = 0) := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
      simp only [not_or, toNat_eq_zero_iff]; exact hz
    simp only [hz', ↓reduceIte]
    by_cases he : (oiSide == rawSide) = true
    · have he' : oiSide.toNat = rawSide.toNat := by simp at he; simp [he]
      simp only [he, ↓reduceIte, SolanaM.pure, SvmStep.ok.injEq] at h
      simp only [he', ↓reduceIte, ← h.1, ite_lt_toNat]
    · have he' : oiSide.toNat ≠ rawSide.toNat := by
        intro e; apply he; simp [UInt64.toNat_inj.mp e]
      simp only [he, Bool.false_eq_true, ↓reduceIte, SolanaM.bind] at h
      simp only [he', ↓reduceIte]
      split at h
      · rename_i c st hc
        have ⟨_, hq, _⟩ := LeanSVM.Verify.MathAuto.mulDiv64Ceil_lift hSp hc
        simp only [SolanaM.pure, SvmStep.ok.injEq] at h
        rw [← h.1, ← hq, ite_lt_toNat]
        congr 1
        by_cases e0 : c = 0
        · subst e0; rfl
        · have h1 : (c == 0) = false := by simpa using e0
          have e0' : c.toNat ≠ 0 := fun x => e0 ((toNat_eq_zero_iff c).mp x)
          simp [h1, e0']
      · cases h

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : SolanaM.bind m f s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  unfold SolanaM.bind at h
  split at h
  · rename_i a s1 hm; exact ⟨a, s1, hm, h⟩
  · cases h

theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : (if c = true then SolanaM.pure () else SolanaM.fail e) s = .ok u s') : c = true ∧ s' = s := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte, SolanaM.pure, SvmStep.ok.injEq] at h; exact ⟨hc, h.2.symm⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

theorem pure_ok {α : Type} {a b : α} {s s' : SvmState} (h : SolanaM.pure a s = .ok b s') : a = b ∧ s' = s := by
  simp only [SolanaM.pure, SvmStep.ok.injEq] at h; exact ⟨h.1, h.2.symm⟩

/-- The tail of `sideCapAndRedU64` after the cap (shared by both cap branches). -/
def scrTail (oi R rLeg qty cap : UInt64) : SolanaM UInt64 :=
  (if decide (qty ≤ cap) = true then SolanaM.pure () else SolanaM.fail Percolator.PErr.invalidParams).bind
    fun __r =>
    (Percolator.Core.Kernels.proportionalRawRedU64 qty rLeg R oi).bind fun red0 =>
      (if (decide ((if (qty == cap) = true then rLeg else red0) > 0) &&
                    decide (rLeg ≥ if (qty == cap) = true then rLeg else red0) &&
                  decide (R ≥ if (qty == cap) = true then rLeg else red0)) = true then
            SolanaM.pure ()
          else SolanaM.fail Percolator.PErr.invalidParams).bind
        fun __r => SolanaM.pure (if (qty == cap) = true then rLeg else red0)

theorem scrTail_ok (oi R rLeg qty cap red : UInt64) (s s' : SvmState) (hSp : 8 ≤ s.stackSp.toNat)
    (c1 : qty.toNat ≤ oi.toNat) (c2 : 0 < rLeg.toNat) (c3 : 0 < R.toNat)
    (hcap : cap.toNat = ExitV8.scap oi.toNat R.toNat rLeg.toNat)
    (h : scrTail oi R rLeg qty cap s = .ok red s') :
    ExitV8.scr oi.toNat R.toNat rLeg.toNat qty.toNat = some red.toNat := by
  unfold scrTail at h
  obtain ⟨_, s3, hq, hB⟩ := bind_ok h
  have ⟨hq1, hs3⟩ := require_ok hq
  subst hs3
  obtain ⟨red0, s4, hp, hC⟩ := bind_ok hB
  have hred0 := prr_ok _ _ _ _ _ _ _ hSp hp
  obtain ⟨_, s5, hr, hD⟩ := bind_ok hC
  have ⟨hr1, hs5⟩ := require_ok hr
  subst hs5
  have ⟨hred, _⟩ := pure_ok hD
  subst hred
  simp only [decide_eq_true_eq] at hq1
  have hq1' : qty.toNat ≤ cap.toNat := UInt64.le_iff_toNat_le.mp hq1
  unfold ExitV8.scr
  rw [← hcap]
  simp only [c1, c2, c3, and_self, ↓reduceIte, hq1']
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr1
  obtain ⟨⟨r1, r2⟩, r3⟩ := hr1
  have hqc : (qty == cap) = true ↔ qty.toNat = cap.toNat := by
    constructor
    · intro e; simp at e; simp [e]
    · intro e; simp [UInt64.toNat_inj.mp e]
  by_cases hq : qty.toNat = cap.toNat
  · have hb := hqc.mpr hq
    simp only [hb, ↓reduceIte] at r1 r2 r3 ⊢
    have := UInt64.lt_iff_toNat_lt.mp r1
    have := UInt64.le_iff_toNat_le.mp r3
    simp only [hq, ↓reduceIte]
    exact ExitV8.ite_t _ _ (by omega)
  · have hb : (qty == cap) = false := by
      cases e : (qty == cap)
      · rfl
      · exact absurd (hqc.mp e) hq
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at r1 r2 r3 ⊢
    have := UInt64.lt_iff_toNat_lt.mp r1
    have := UInt64.le_iff_toNat_le.mp r2
    have := UInt64.le_iff_toNat_le.mp r3
    simp only [hq, ↓reduceIte, ← hred0]
    exact ExitV8.ite_t _ _ (by omega)

theorem scr_ok (oi R rLeg qty red : UInt64) (s s' : SvmState) (hSp : 16 ≤ s.stackSp.toNat)
    (h : Percolator.Core.Kernels.sideCapAndRedU64 oi R rLeg qty s = .ok red s') :
    ExitV8.scr oi.toNat R.toNat rLeg.toNat qty.toNat = some red.toNat := by
  unfold Percolator.Core.Kernels.sideCapAndRedU64 at h
  simp only [Bind.bind, Pure.pure, SolanaM.require] at h
  obtain ⟨_, s1, hc, hA⟩ := bind_ok h
  have ⟨hc1, hs1⟩ := require_ok hc
  subst hs1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc1
  have c1' : qty.toNat ≤ oi.toNat := UInt64.le_iff_toNat_le.mp c1
  have c2' : 0 < rLeg.toNat := UInt64.lt_iff_toNat_lt.mp c2
  have c3' : 0 < R.toNat := UInt64.lt_iff_toNat_lt.mp c3
  by_cases hE : (oi == R) = true
  · simp only [hE, ↓reduceIte] at hA
    obtain ⟨cap, s2, hp, hB⟩ := bind_ok hA
    have ⟨e1, e2⟩ := pure_ok hp
    subst e1 e2
    have hE' : oi.toNat = R.toNat := by simp at hE; simp [hE]
    refine scrTail_ok oi R rLeg qty _ red _ s' (by omega) c1' c2' c3' ?_ hB
    simp only [ExitV8.scap, hE', ↓reduceIte, ite_lt_toNat]
  · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hA
    obtain ⟨q, s2, hm, hB⟩ := bind_ok hA
    have hsp2 : 8 ≤ s2.stackSp.toNat := by
      rcases LeanSVM.Verify.MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hm with e | e
      · rw [e]; omega
      · rw [e, LeanSVM.Verify.writeU64_stackSp]
        show 8 ≤ (s1.stackSp - 8).toNat
        rw [UInt64.toNat_sub_of_le]
        · simp; omega
        · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)
    obtain ⟨cap, s3, hp, hC⟩ := bind_ok hB
    have ⟨e1, e2⟩ := pure_ok hp
    subst e1 e2
    have ⟨_, hq, _⟩ := LeanSVM.Verify.MathAuto.mulDiv64_lift (by omega) hm
    have hE' : oi.toNat ≠ R.toNat := by intro e; apply hE; simp [UInt64.toNat_inj.mp e]
    refine scrTail_ok oi R rLeg qty _ red _ s' hsp2 c1' c2' c3' ?_ hC
    simp only [ExitV8.scap, hE', ↓reduceIte, ite_lt_toNat, hq]

end ExitV8.Refine
