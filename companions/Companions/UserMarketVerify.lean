/-
  Companions.UserMarketVerify: what the gate for user markets (tokens priced by PushFeed) does, about the compiled functions of
  Companions.RiskController. Not part of an ELF. The limit of the price itself: Companions.PushFeedLimit.
-/
import Companions.RiskController
import LeanSVM.Verify

namespace Companions.RiskController.UserMarket

open LeanSVM LeanSVM.Verify
open Percolator Companions.RiskController

/-! ### FeedCheck -/

/-- **What a ticket stands for.** A quorum price that is there and at most 100 slots old, and a mark within 2 % of it, on both sides. -/
theorem feedNumbers_ok {raw pub now mark cap : UInt64} {s t : SvmState} (h : feedNumbers raw pub now mark cap s = .ok () t) :
    0 < raw.toNat ∧ pub.toNat ≤ now.toNat ∧ now.toNat ≤ pub.toNat + 100 ∧ 49 * raw.toNat ≤ 50 * mark.toNat ∧ 50 * mark.toNat ≤ 51 * raw.toNat ∧
      now.toNat < 2 ^ 37 ∧ cap.toNat ≤ 100000000000000 := by
  unfold feedNumbers at h
  obtain ⟨h1, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h2, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h3, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h4, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h5, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h6, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h7, h⟩ := SvmPeel.bind_require_ok h
  have h8 : cap ≤ PushFeed.CAP_MAX := by
    by_cases hc : cap ≤ PushFeed.CAP_MAX
    · exact hc
    · simp [SolanaM.require, hc] at h
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h1 h2 h3 h4 h5 h6 h7 h8
  have e0 : raw.toNat ≠ 0 := fun e => h1 (UInt64.toNat_inj.mp e)
  have eM : MAX_PRICE.toNat = 1000000000000 := by decide
  have eA : FEED_AGE.toNat = 100 := by decide
  have eS : TICKET_SLOT_MAX.toNat = 2 ^ 37 - 1 := by decide
  have eC : PushFeed.CAP_MAX.toNat = 100000000000000 := by decide
  have e50 : (raw / 50).toNat = raw.toNat / 50 := by rw [UInt64.toNat_div]; rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h3), eA] at h4
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e50]; omega)), e50] at h5
  rw [UInt64.toNat_add, e50, Nat.mod_eq_of_lt (by omega)] at h6
  rw [eS] at h7; rw [eC] at h8
  refine ⟨by omega, h3, by omega, by omega, by omega, by omega, h8⟩

/-! ### The ticket -/

theorem ticket_toNat {slot cap : UInt64} (hs : slot.toNat < 2 ^ 37) (hc : cap.toNat ≤ 100000000000000) :
    (ticket slot cap).toNat = slot.toNat * 2 ^ 27 + cap.toNat / 1000000 := by
  have e6 : (cap / 1000000).toNat = cap.toNat / 1000000 := by rw [UInt64.toNat_div]; rfl
  have es : (slot <<< 27).toNat = slot.toNat * 2 ^ 27 := by
    rw [UInt64.toNat_shiftLeft]
    have : (27 : UInt64).toNat % 64 = 27 := by decide
    rw [this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  unfold ticket
  rw [UInt64.toNat_or, es, e6, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]

/-- A ticket says its slot. -/
theorem ticket_slot {slot cap : UInt64} (hs : slot.toNat < 2 ^ 37) (hc : cap.toNat ≤ 100000000000000) :
    ticket slot cap >>> 27 = slot := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, ticket_toNat hs hc, show (27 : UInt64).toNat % 64 = 27 from by decide, Nat.shiftRight_eq_div_pow]
  omega

theorem ticketCap_toNat (t : UInt64) : (ticketCap t).toNat = t.toNat % 2 ^ 27 * 1000000 := by
  have ea : (t &&& TICKET_USD).toNat = t.toNat % 2 ^ 27 := by
    rw [UInt64.toNat_and, show TICKET_USD.toNat = 2 ^ 27 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
  unfold ticketCap
  rw [UInt64.toNat_mul, ea, show (1000000 : UInt64).toNat = 1000000 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- A ticket's cap is the feed's, rounded down to a dollar: never more. -/
theorem ticket_cap {slot cap : UInt64} (hs : slot.toNat < 2 ^ 37) (hc : cap.toNat ≤ 100000000000000) :
    (ticketCap (ticket slot cap)).toNat ≤ cap.toNat ∧ cap.toNat < (ticketCap (ticket slot cap)).toNat + 1000000 := by
  rw [ticketCap_toNat, ticket_toNat hs hc]; omega

/-- The numbers that Trade, Crank and InitRisk leave in the same place are leverage ceilings, at most 1,000,000: a ticket of no slot but 0. -/
theorem ceiling_is_no_ticket {t now : UInt64} (ht : t.toNat < 2 ^ 27) (hn : now ≠ 0) : t >>> 27 ≠ now := by
  intro e; apply hn; rw [← e]; apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, show (27 : UInt64).toNat % 64 = 27 from by decide, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt ht

/-! ### The gate in Trade -/

/-- `mulDiv64CeilSat` changes nothing and is never below the true quotient, unless it is the largest number. -/
theorem ceilSat_covers {a b d q : UInt64} {s t : SvmState} (h : OldKernels.mulDiv64CeilSat a b d s = .ok q t) :
    t = s ∧ (q = 0xFFFFFFFFFFFFFFFF ∨ a.toNat * b.toNat ≤ q.toNat * d.toNat) := by
  unfold OldKernels.mulDiv64CeilSat at h
  split at h
  · cases h; exact ⟨rfl, Or.inl rfl⟩
  obtain ⟨p, s1, hp, h'⟩ := (bind_ok_iff ..).mp h
  clear h; have h := h'; clear h'
  obtain ⟨hd, hq, hs⟩ := (Math.mulDiv64_ok_iff ..).mp hp
  subst hs; clear hp
  have hlo : p.toNat * d.toNat ≤ a.toNat * b.toNat := by rw [hq]; exact Nat.div_mul_le_self _ _
  have hhi : a.toNat * b.toNat < p.toNat * d.toNat + d.toNat := by
    rw [hq]; have := Nat.div_add_mod (a.toNat * b.toNat) d.toNat; have := Nat.mod_lt (a.toNat * b.toNat) hd
    rw [Nat.mul_comm (a.toNat * b.toNat / d.toNat)]; omega
  split at h
  · cases h; exact ⟨rfl, Or.inl rfl⟩
  rename_i hmax
  have hp1 : (p + 1).toNat = p.toNat + 1 := by
    have : p.toNat ≠ 2 ^ 64 - 1 := fun e => hmax (by simpa using UInt64.toNat_inj.mp (a := p) (b := 0xFFFFFFFFFFFFFFFF) e)
    have := p.toNat_lt
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show p.toNat + 1 < _; omega)
  have up : a.toNat * b.toNat ≤ (p + 1).toNat * d.toNat := by rw [hp1, Nat.add_mul, Nat.one_mul]; omega
  -- a product that is the same in 64 bits is the same: the two differ by less than `d`
  have same : ∀ x : Nat, x = a.toNat * b.toNat - p.toNat * d.toNat → x % 2 ^ 64 = 0 → a.toNat * b.toNat ≤ p.toNat * d.toNat := by
    intro x hx h0; have := d.toNat_lt; have : x < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this] at h0; omega
  split at h
  · rename_i hsmall
    have hab : a.toNat * b.toNat < 2 ^ 64 := by
      have ho : (a ||| b).toNat ≤ 2 ^ 32 - 1 := by simpa using UInt64.le_iff_toNat_le.mp hsmall
      rw [UInt64.toNat_or] at ho
      have ha : a.toNat ≤ 2 ^ 32 - 1 := Nat.le_trans Nat.left_le_or ho
      have hb : b.toNat ≤ 2 ^ 32 - 1 := Nat.le_trans Nat.right_le_or ho
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hb) (by decide)
    split at h
    · rename_i hz
      cases h; refine ⟨rfl, Or.inr ?_⟩
      have hz := congrArg UInt64.toNat (by simpa using hz : a * b % d = 0)
      rw [UInt64.toNat_mod, UInt64.toNat_mul, Nat.mod_eq_of_lt hab] at hz
      rw [hq]; exact Nat.le_of_eq (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)).symm
    · cases h; exact ⟨rfl, Or.inr up⟩
  · split at h
    · rename_i he
      cases h; refine ⟨rfl, Or.inr (same _ rfl ?_)⟩
      have he := congrArg UInt64.toNat (by simpa using he : p * d = a * b)
      rw [UInt64.toNat_mul, UInt64.toNat_mul] at he
      omega
    · cases h; exact ⟨rfl, Or.inr up⟩

/-- **Closing is never gated.** A covered exit passes in any market and in any state of the feed; so does every fill in a market that is
    not a user market. -/
theorem feedGate_free (cData mData : Ptr) (now exitQ : UInt64) (s : SvmState)
    (h : exitQ = 1 ∨ s.readU64 (mData + MktOff.maxMoveBps) ≠ 90) : feedGate cData mData now exitQ s = .ok () s := by
  unfold feedGate
  have hl : loadU64 mData MktOff.maxMoveBps s = .ok (s.readU64 (mData + MktOff.maxMoveBps)) s := rfl
  simp only [Bind.bind, SolanaM.bind, hl, USER_MOVE_BPS]
  by_cases hm : s.readU64 (mData + MktOff.maxMoveBps) = 90
  · have he : exitQ = 1 := h.resolve_right (fun x => x hm)
    subst he; simp [hm, Pure.pure, SolanaM.pure]
  · simp [hm, Pure.pure, SolanaM.pure]

/-- **Opening is always gated.** Any other fill in a user market passes only with a ticket of this very slot, and the open interest that it
    leaves, at the mark, is inside the ticket's cap on both sides. -/
theorem feedGate_ok {cData mData : Ptr} {now exitQ : UInt64} {s t : SvmState} (h : feedGate cData mData now exitQ s = .ok () t)
    (hm : s.readU64 (mData + MktOff.maxMoveBps) = 90) (he : exitQ ≠ 1) :
    s.readU64 (cData + CfgOff.lastTarget) >>> 27 = now ∧
    (s.readU64 (mData + MktOff.oiLong)).toNat * (s.readU64 (mData + MktOff.markPrice)).toNat ≤
      (ticketCap (s.readU64 (cData + CfgOff.lastTarget))).toNat * 1000000 ∧
    (s.readU64 (mData + MktOff.oiShort)).toNat * (s.readU64 (mData + MktOff.markPrice)).toNat ≤
      (ticketCap (s.readU64 (cData + CfgOff.lastTarget))).toNat * 1000000 := by
  unfold feedGate at h
  replace h := SvmPeel.bind_loadU64_ok h
  rw [hm, if_pos (by decide), if_pos (by simpa using he)] at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨uL, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, c1⟩ := ceilSat_covers h1
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨uS, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, c2⟩ := ceilSat_covers h2
  obtain ⟨g1, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨g2, h⟩ := SvmPeel.bind_require_ok h
  have g3 : uS ≤ ticketCap (s2.readU64 (cData + CfgOff.lastTarget)) := by
    by_cases hc : uS ≤ ticketCap (s2.readU64 (cData + CfgOff.lastTarget))
    · exact hc
    · simp [SolanaM.require, hc] at h
  have cov : ∀ {u x y : UInt64} (tk : UInt64), (u = 0xFFFFFFFFFFFFFFFF ∨ x.toNat * y.toNat ≤ u.toNat * POS_SCALE.toNat) → u ≤ ticketCap tk →
      x.toNat * y.toNat ≤ (ticketCap tk).toNat * 1000000 := by
    intro u x y tk c g
    have g := UInt64.le_iff_toNat_le.mp g
    have hT := ticketCap_toNat tk
    rcases c with c | c
    · subst c; have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
      omega
    · exact Nat.le_trans c (by rw [show POS_SCALE.toNat = 1000000 from by decide]; exact Nat.mul_le_mul_right _ g)
  exact ⟨by simpa using g1, cov _ c1 (by simpa using g2), cov _ c2 g3⟩

end Companions.RiskController.UserMarket
