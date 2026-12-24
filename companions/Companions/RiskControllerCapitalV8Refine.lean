import Companions.RiskControllerCapitalV8
import LeanSVM.Verify.MathAuto

namespace Companions.RiskController.CapitalV8.Refine
open LeanSVM

theorem toNat_eq_zero_iff (x : UInt64) : x.toNat = 0 ↔ x = 0 := by
  constructor
  · intro e; exact UInt64.toNat_inj.mp (by simpa using e)
  · intro e; subst e; rfl

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : SolanaM.bind m f s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  unfold SolanaM.bind at h
  split at h
  · rename_i a s1 hm; exact ⟨a, s1, hm, h⟩
  · cases h

theorem pure_ok {α : Type} {a b : α} {s s' : SvmState} (h : SolanaM.pure a s = .ok b s') : a = b ∧ s' = s := by
  simp only [SolanaM.pure, SvmStep.ok.injEq] at h; exact ⟨h.1, h.2.symm⟩

theorem satAdd_toNat (a b : UInt64) :
    (Companions.RiskController.satAdd a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  unfold Companions.RiskController.satAdd
  have h1 : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  by_cases hl : a + b < a
  · have := UInt64.lt_iff_toNat_lt.mp hl
    simp only [hl, ↓reduceIte]
    have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
    rw [this]; omega
  · have := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
    simp only [hl, ↓reduceIte]
    rw [h1]
    have : ¬ (a.toNat + b.toNat) % 2 ^ 64 < a.toNat := by rw [← h1]; exact this
    omega

theorem ite_max (a b : UInt64) : (if a < b then b else a).toNat = max b.toNat a.toNat := by
  by_cases hl : a < b
  · have := UInt64.lt_iff_toNat_lt.mp hl
    simp only [hl, ↓reduceIte]; omega
  · have : ¬ a.toNat < b.toNat := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)
    simp only [hl, ↓reduceIte]; omega

theorem sp_step {a b : UInt64} (h8 : 8 ≤ a.toNat) (h : b = a ∨ b = a - 8) : a.toNat - 8 ≤ b.toNat := by
  rcases h with h | h
  · subst h; omega
  · subst h
    have : (8 : UInt64).toNat = 8 := by decide
    have h2 : (a - 8).toNat = a.toNat - (8 : UInt64).toNat := UInt64.toNat_sub_of_le a 8 (UInt64.le_iff_toNat_le.mpr (by omega))
    omega

theorem stressImFee_sound (w pS im minMm fee r : UInt64) (s s' : SvmState) (hSp : 24 ≤ s.stackSp.toNat)
    (h : Companions.RiskController.stressImFee w pS im minMm fee s = .ok r s') :
    min (imMaxN w.toNat pS.toNat im.toNat minMm.toNat + ExitV7b.mReqN w.toNat pS.toNat fee.toNat) (2 ^ 64 - 1) ≤ r.toNat := by
  unfold Companions.RiskController.stressImFee at h
  obtain ⟨n, s1, h1, h⟩ := bind_ok h
  obtain ⟨r0, s2, h2, h⟩ := bind_ok h
  obtain ⟨fe, s4, h4, h⟩ := bind_ok h
  have sp1 := sp_step (by omega) (Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega) h1).2.2.1
  have sp2 := sp_step (by omega) (Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega : 8 ≤ s1.stackSp.toNat) h2).2.2.1
  have ⟨_, e1, _⟩ := LeanSVM.Verify.MathAuto.mulDiv64Ceil_lift (by omega) h1
  have ⟨_, e2, _⟩ := LeanSVM.Verify.MathAuto.mulDiv64Ceil_lift (by omega : 8 ≤ s1.stackSp.toNat) h2
  have ⟨_, e4, _⟩ := LeanSVM.Verify.MathAuto.mulDiv64Ceil_lift (by omega : 8 ≤ s2.stackSp.toNat) h4
  have hr := (pure_ok h).1
  have hP : Percolator.POS_SCALE.toNat = 1000000 := by decide
  have hB : Percolator.BPS_DEN.toNat = 10000 := by decide
  rw [hP] at e1
  rw [hB] at e2 e4
  by_cases hw : w = 0
  · subst hw
    simp only [beq_self_eq_true, ↓reduceIte] at hr
    rw [← hr]
    simp [imMaxN, ExitV7b.mReqN]
  · have hw' : (w == 0) = false := by simpa using hw
    have hwn : w.toNat ≠ 0 := fun x => hw ((toNat_eq_zero_iff w).mp x)
    simp only [hw', Bool.false_eq_true, ↓reduceIte] at hr
    rw [← hr, satAdd_toNat]
    have h1n : (1:UInt64).toNat = 1 := by decide
    have hd : (w - 1).toNat = w.toNat - 1 := by
      have := UInt64.toNat_sub_of_le w 1 (UInt64.le_iff_toNat_le.mpr (by omega))
      simpa using this
    have hs1 := satAdd_toNat r0 ((w - 1) / 2000000 + 1)
    have hq : ((w - 1) / 2000000 + 1).toNat = (w.toNat - 1) / 2000000 + 1 := by
      have : (w - 1) / 2000000 + 1 = ((w - 1) / 2000000) + 1 := rfl
      rw [UInt64.toNat_add, UInt64.toNat_div, hd]
      have := w.toNat_lt
      have : (w.toNat - 1) / 2000000 < 2 ^ 64 - 1 := by omega
      simp
      omega
    rw [hq] at hs1
    have ite_r := ite_max (satAdd r0 ((w - 1) / 2000000 + 1)) minMm
    rw [ite_r]
    unfold imMaxN ExitV7b.mReqN dustMaxN
    simp only [hwn, ↓reduceIte]
    unfold ExitV7b.cdivN
    rw [← e1]
    generalize (2:Nat) ^ 64 - 1 = M at *
    omega
end Companions.RiskController.CapitalV8.Refine
