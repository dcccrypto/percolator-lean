/-
  Companions.OpenGateVerify: what the open gate is for. About the compiled functions `feedNumbers` (FeedCheck) and `quotePx` (Trade) of
  Companions.RiskController. Not part of an ELF.
-/
import Companions.UserMarketVerify
import LeanSVM.Verify

namespace Companions.RiskController.OpenGate

open LeanSVM LeanSVM.Verify
open Percolator Companions.RiskController Companions.RiskController.UserMarket

/-- Core's band is no narrower than the spread. -/
private theorem slip_bounds {im mm slip : UInt64} {mark sp : Nat} (hband : sp + mm.toNat ≤ im.toNat) (him : im.toNat ≤ 10000)
    (e : slip.toNat = mark * (if im > mm then im - mm else 0).toNat / 10000) : mark * sp / 10000 ≤ slip.toNat ∧ slip.toNat ≤ mark := by
  have ei : (if im > mm then im - mm else 0).toNat = im.toNat - mm.toNat := by
    split
    · rename_i g; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp g)))
    · rename_i g; have : ¬ mm.toNat < im.toNat := fun x => g (UInt64.lt_iff_toNat_lt.mpr x)
      show 0 = _; omega
  rw [ei] at e
  have a : mark * sp ≤ mark * (im.toNat - mm.toNat) := Nat.mul_le_mul_left _ (by omega)
  have b : mark * (im.toNat - mm.toNat) ≤ mark * 10000 := Nat.mul_le_mul_left _ (by omega)
  constructor <;> omega

/-- The price of a fill that is not a covered exit: at least the mark plus the spread for a buyer, at most the mark minus it for a seller, each
    rounded down. The crowd fee moves it further that way, and the clamp to Core's band does not bring it back, because the spread fits into
    the band (`dialsOk`: spread + crowd fee < im - mm).
    `hmem`: the market's account does not lie in the stack slot below the stack pointer. -/
theorem quotePx_open {cData mData sim : Ptr} {exitQ uf px : UInt64} {s t : SvmState}
    (h : quotePx cData mData sim exitQ uf s = .ok px t) (he : exitQ ≠ 1)
    (hsp : 8 ≤ s.stackSp.toNat)
    (hmem : ∀ o, o = MktOff.imBps ∨ o = MktOff.mmBps → (mData + o).toNat + 8 ≤ 2 ^ 64 ∧
      ((mData + o).toNat + 8 ≤ s.stackSp.toNat - 8 ∨ s.stackSp.toNat ≤ (mData + o).toNat))
    (hmark : (s.readU64 (mData + MktOff.markPrice)).toNat ≤ 1000000000000)
    (hfee : (s.readU64 (cData + CfgOff.spreadBps)).toNat + uf.toNat ≤ 10000)
    (hband : (s.readU64 (cData + CfgOff.spreadBps)).toNat + (s.readU64 (mData + MktOff.mmBps)).toNat ≤ (s.readU64 (mData + MktOff.imBps)).toNat)
    (him : (s.readU64 (mData + MktOff.imBps)).toNat ≤ 10000) :
    let mark := (s.readU64 (mData + MktOff.markPrice)).toNat
    let d := mark * (s.readU64 (cData + CfgOff.spreadBps)).toNat / 10000
    if (s.readU64 (sim + Sim.flags) &&& 1) != 0 then mark + d ≤ px.toNat else px.toNat + d ≤ mark := by
  intro mark d
  have eB : BPS_DEN.toNat = 10000 := by decide
  have hx : (exitQ == 1) = false := by simpa using he
  have em : (s.readU64 (mData + MktOff.markPrice)).toNat = mark := rfl
  have ef : (s.readU64 (cData + CfgOff.spreadBps) + uf).toNat = (s.readU64 (cData + CfgOff.spreadBps)).toNat + uf.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  unfold quotePx at h
  replace h := SvmPeel.bind_loadU64_ok h
  dsimp only at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  simp only [hx, Bool.false_eq_true, if_false] at h
  split at h <;> rename_i hb
  · rw [if_pos hb]
    obtain ⟨px0, s1, h0, hz⟩ := (bind_ok_iff ..).mp h
    clear h; have h := hz; clear hz
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨slip, s2, h1, hz⟩ := (bind_ok_iff ..).mp h
    clear h; have h := hz; clear hz
    obtain ⟨-, eslip, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp h1
    obtain ⟨-, e, -, fr⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hsp h0
    have e8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; rfl
    have same : ∀ o, o = MktOff.imBps ∨ o = MktOff.mmBps → s2.readU64 (mData + o) = s.readU64 (mData + o) := by
      intro o ho; obtain ⟨nw, sep⟩ := hmem o ho
      refine LeanSVM.Verify.DslPdaExt.readU64_congr nw fun x hl hr => fr x ?_
      rcases sep with sep | sep
      · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr (by omega))
      · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))
    rw [same _ (Or.inl rfl), same _ (Or.inr rfl), em, eB] at eslip
    obtain ⟨b1, b2⟩ := slip_bounds hband him eslip
    rw [UInt64.toNat_add, ef, em, eB, Nat.mod_eq_of_lt (by omega), Nat.mul_add, Nat.mul_add] at e
    have l2 : mark * (s.readU64 (cData + CfgOff.spreadBps)).toNat + mark * uf.toNat ≤ mark * 10000 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hfee
    have p0 : mark + d ≤ px0.toNat := by show mark + mark * _ / 10000 ≤ _; omega
    have fin : px = if px0 > s.readU64 (mData + MktOff.markPrice) + slip then s.readU64 (mData + MktOff.markPrice) + slip else px0 := by
      split at h
      · obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
        simp only [Pure.pure, SolanaM.pure] at h; injection h with h; exact h.symm
      · simp only [Pure.pure, SolanaM.pure] at h; injection h with h; exact h.symm
    have b1 : d ≤ slip.toNat := b1
    rw [fin]; split
    · rw [UInt64.toNat_add, em, Nat.mod_eq_of_lt (by omega)]; omega
    · exact p0
  · rw [if_neg hb]
    obtain ⟨px0, s1, h0, hz⟩ := (bind_ok_iff ..).mp h
    clear h; have h := hz; clear hz
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨slip, s2, h1, hz⟩ := (bind_ok_iff ..).mp h
    clear h; have h := hz; clear hz
    obtain ⟨-, eslip, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp h1
    obtain ⟨-, e, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp h0
    rw [em, eB] at eslip
    obtain ⟨b1, b2⟩ := slip_bounds hband him eslip
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [ef, eB]; exact hfee)), ef, em, eB] at e
    have l1 : mark * (10000 - ((s2.readU64 (cData + CfgOff.spreadBps)).toNat + uf.toNat)) + (mark * (s2.readU64 (cData + CfgOff.spreadBps)).toNat + mark * uf.toNat) =
        mark * 10000 := by rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    have p0 : px0.toNat + d ≤ mark := by show _ + mark * _ / 10000 ≤ mark; omega
    have fin : px = if px0 + slip < s2.readU64 (mData + MktOff.markPrice) then s2.readU64 (mData + MktOff.markPrice) - slip else px0 := by
      split at h
      · obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
        simp only [Pure.pure, SolanaM.pure] at h; injection h with h; exact h.symm
      · simp only [Pure.pure, SolanaM.pure] at h; injection h with h; exact h.symm
    have b1 : d ≤ slip.toNat := b1
    rw [fin]; split
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [em]; exact b2)), em]; omega
    · exact p0

/-- **The pool never sells below the public price and never buys above it.** The check passed for this mark, this spread and the source price
    `raw`, and the order is not a covered exit. -/
theorem never_behind_the_source {cData mData sim : Ptr} {exitQ uf px raw now cap : UInt64} {s t s0 t0 : SvmState}
    (hc : feedNumbers raw (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (cData + CfgOff.spreadBps)) now cap s0 = .ok () t0)
    (h : quotePx cData mData sim exitQ uf s = .ok px t) (he : exitQ ≠ 1)
    (hsp : 8 ≤ s.stackSp.toNat)
    (hmem : ∀ o, o = MktOff.imBps ∨ o = MktOff.mmBps → (mData + o).toNat + 8 ≤ 2 ^ 64 ∧
      ((mData + o).toNat + 8 ≤ s.stackSp.toNat - 8 ∨ s.stackSp.toNat ≤ (mData + o).toNat))
    (hmark : (s.readU64 (mData + MktOff.markPrice)).toNat ≤ 1000000000000)
    (hfee : (s.readU64 (cData + CfgOff.spreadBps)).toNat + uf.toNat ≤ 10000)
    (hband : (s.readU64 (cData + CfgOff.spreadBps)).toNat + (s.readU64 (mData + MktOff.mmBps)).toNat ≤ (s.readU64 (mData + MktOff.imBps)).toNat)
    (him : (s.readU64 (mData + MktOff.imBps)).toNat ≤ 10000) :
    if (s.readU64 (sim + Sim.flags) &&& 1) != 0 then raw.toNat ≤ px.toNat else px.toNat ≤ raw.toNat := by
  obtain ⟨-, c1, c2, -⟩ := feedNumbers_ok hc
  have q := quotePx_open h he hsp hmem hmark hfee hband him
  have m : (s.readU64 (mData + MktOff.markPrice)).toNat * min (s.readU64 (cData + CfgOff.spreadBps)).toNat 30 / 10000 ≤
      (s.readU64 (mData + MktOff.markPrice)).toNat * (s.readU64 (cData + CfgOff.spreadBps)).toNat / 10000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
  dsimp only at q
  split at q <;> rename_i hb <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- `dialsOk` admits only a spread that fits, with the largest crowd fee, inside Core's price band: on the naturals, no wrap. -/
theorem dialsOk_band (lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 : UInt64)
    (h : dialsOk lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 = true) :
    spread.toNat + util.toNat + mm.toNat < im.toNat ∧ im.toNat ≤ 10000 := by
  unfold dialsOk tieOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, gt_iff_lt, ge_iff_le] at h
  obtain ⟨⟨⟨⟨-, hi⟩, -⟩, -⟩, h⟩ := h
  have hu : util.toNat ≤ 2000 := h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hs : spread.toNat ≤ BPS_DEN.toNat := h.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hm : mm.toNat < im.toNat := h.1.1.1.1.1.1.1.1.1.1.1.2
  have hb : (spread + util).toNat < (im - mm).toNat := h.1.1.1.1.1.1.1.1.1.1.2
  have eB : BPS_DEN.toNat = 10000 := by decide
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hm)), UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at hb
  omega

/-- The conditions `hfee`, `hband` and `him` above hold for every pool: InitRisk and SetDials store only dials that pass `dialsOk`, and the
    crowd fee is at most `util`. -/
theorem dials_fit {lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 uf : UInt64}
    (h : dialsOk lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 = true) (hu : uf ≤ util) :
    spread.toNat + uf.toNat ≤ 10000 ∧ spread.toNat + mm.toNat ≤ im.toNat ∧ im.toNat ≤ 10000 := by
  have := dialsOk_band _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have := UInt64.le_iff_toNat_le.mp hu
  omega

/-- What it leaves for somebody who opens because he sees that the mark is behind: he buys `q` at `px` and leaves for free at a mark that has
    arrived at the source. He gets back at most what he paid, before Core's fee. (Sells: the same with the two exchanged.) -/
theorem no_gain_from_the_lag {raw px q : Nat} (h : raw ≤ px) : raw * q ≤ px * q := Nat.mul_le_mul_right q h

end Companions.RiskController.OpenGate
