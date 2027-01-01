/-
  Companions.UserMarketVerify: the numbers of FeedCheck, its ticket, and the gate in Trade, about the compiled functions of
  Companions.RiskController. For all markets; `feedGate_cap` is for user markets (tokens priced by PushFeed) only. What it means for the
  pool: Companions.OpenGateVerify. Not part of an ELF. The limit of PushFeed's price itself: Companions.PushFeedLimit.
-/
import Companions.RiskController
import LeanSVM.Verify

namespace Companions.RiskController.UserMarket

open LeanSVM LeanSVM.Verify
open Percolator Companions.RiskController

/-! ### FeedCheck -/

theorem gapBps_toNat (spread : UInt64) : (gapBps spread).toNat = min spread.toNat 30 := by
  have e : GAP_MAX_BPS.toNat = 30 := by decide
  unfold gapBps
  by_cases h : spread < GAP_MAX_BPS
  · have := UInt64.lt_iff_toNat_lt.mp h; rw [if_pos h]; omega
  · have : ¬ spread.toNat < GAP_MAX_BPS.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    rw [if_neg h]; omega

/-- What `FeedCheck` reads from a PushFeed feed: the price as it stands in the record, at most `FEED_AGE` slots old, and the feed's cap. With
    `feedNumbers_ok` (the price is not 0): **a paused feed gives no ticket, so nobody opens with the pool.** -/
theorem pushSource_ok {rl : Ptr} {feed : AccountView} {now : UInt64} {r : UInt64 × UInt64} {s t : SvmState}
    (h : pushSource rl feed now s = .ok r t) :
    r = (s.readU64 (AccountView.dataPtr feed + OracleAdapter.FeedOff.price), s.readU64 (AccountView.dataPtr feed + PushFeed.FeedOff.capUsd)) ∧
      s.readU64 (AccountView.dataPtr feed + OracleAdapter.FeedOff.publishSlot) ≤ now ∧
      now - s.readU64 (AccountView.dataPtr feed + OracleAdapter.FeedOff.publishSlot) ≤ FEED_AGE := by
  unfold pushSource at h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨h1, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h2, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  cases h
  exact ⟨rfl, by simpa using h1, by simpa using h2⟩

/-- **What a ticket stands for.** There is a source price, and on both sides the mark is no further from it than the pool's spread, at most
    30 bps, in bps of the mark, rounded down. The spread is a real one (no wrapped negative number). -/
theorem feedNumbers_ok {raw mark spread now cap : UInt64} {s t : SvmState} (h : feedNumbers raw mark spread now cap s = .ok () t) :
    0 < raw.toNat ∧ raw.toNat ≤ mark.toNat + mark.toNat * min spread.toNat 30 / 10000 ∧
      mark.toNat ≤ raw.toNat + mark.toNat * min spread.toNat 30 / 10000 ∧ now.toNat < 2 ^ 36 ∧ cap.toNat ≤ 100000000000000 ∧ spread.toNat ≤ 10000 := by
  unfold feedNumbers at h
  obtain ⟨h1, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h2, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h3, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨hs, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h4, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h5, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h6, h⟩ := SvmPeel.bind_require_ok h
  have h7 : cap ≤ PushFeed.CAP_MAX := by
    by_cases hc : cap ≤ PushFeed.CAP_MAX
    · exact hc
    · simp [SolanaM.require, hc] at h
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h1 h2 h3 hs h4 h5 h6 h7
  have e0 : raw.toNat ≠ 0 := fun e => h1 (UInt64.toNat_inj.mp e)
  have eM : MAX_PRICE.toNat = 1000000000000 := by decide
  have eB : BPS_DEN.toNat = 10000 := by decide
  have eS : TICKET_SLOT_MAX.toNat = 2 ^ 36 - 1 := by decide
  have eC : PushFeed.CAP_MAX.toNat = 100000000000000 := by decide
  have hp : mark.toNat * min spread.toNat 30 ≤ 1000000000000 * 30 := Nat.mul_le_mul (by omega) (Nat.min_le_right _ _)
  have ed : (mark * gapBps spread / BPS_DEN).toNat = mark.toNat * min spread.toNat 30 / 10000 := by
    rw [UInt64.toNat_div, UInt64.toNat_mul, gapBps_toNat, eB, Nat.mod_eq_of_lt (by omega)]
  have hd : mark.toNat * min spread.toNat 30 / 10000 ≤ 3000000000 := by omega
  rw [UInt64.toNat_add, ed, Nat.mod_eq_of_lt (by omega)] at h4 h5
  exact ⟨by omega, h4, h5, by omega, by omega, by omega⟩

/-! ### The ticket -/

theorem ticketHead_toNat {now last : UInt64} (hs : now.toNat < 2 ^ 63) :
    (ticketHead now last).toNat = now.toNat * 2 + (if last = now then 1 else 0) := by
  have es : (now <<< 1).toNat = now.toNat * 2 ^ 1 := by
    rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 from by decide, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  unfold ticketHead
  rw [UInt64.toNat_or, es, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by by_cases h : last = now <;> simp [h]), Nat.shiftLeft_eq]
  by_cases h : last = now <;> simp [h]

/-- Equal heads: the same slot, and in both the mark had its price update of the slot, or in both not. -/
theorem ticketHead_inj {n l n' l' : UInt64} (hn : n.toNat < 2 ^ 63) (hn' : n'.toNat < 2 ^ 63) (h : ticketHead n l = ticketHead n' l') :
    n = n' ∧ (l = n ↔ l' = n') := by
  have h := congrArg UInt64.toNat h
  rw [ticketHead_toNat hn, ticketHead_toNat hn'] at h
  have e : n.toNat = n'.toNat := by split at h <;> split at h <;> omega
  refine ⟨UInt64.toNat_inj.mp e, ?_⟩
  by_cases a : l = n <;> by_cases b : l' = n' <;> simp [a, b] at h ⊢ <;> omega

/-- **The mark of the order is the mark of the check.** Core takes a price only in a slot after `lastOracleSlot` and then sets it to the slot
    (`Percolator.Core` NewPrice). So a price between the check (`last ≠ now`) and the order (`last = now`) spoils the ticket, and after a
    check with `last = now` there is no further price in this slot. -/
theorem step_spoils_ticket {now last : UInt64} (hn : now.toNat < 2 ^ 63) (h : last ≠ now) : ticketHead now last ≠ ticketHead now now := by
  intro e; exact h ((ticketHead_inj hn hn e).2.mpr rfl)

theorem ticket_toNat {now last cap : UInt64} (hs : now.toNat < 2 ^ 36) (hc : cap.toNat ≤ 100000000000000) :
    (ticket now last cap).toNat = (ticketHead now last).toNat * 2 ^ 27 + cap.toNat / 1000000 := by
  have e6 : (cap / 1000000).toNat = cap.toNat / 1000000 := by rw [UInt64.toNat_div]; rfl
  have hb : (ticketHead now last).toNat < 2 ^ 37 := by rw [ticketHead_toNat (by omega)]; split <;> omega
  have es : (ticketHead now last <<< 27).toNat = (ticketHead now last).toNat * 2 ^ 27 := by
    rw [UInt64.toNat_shiftLeft]
    have : (27 : UInt64).toNat % 64 = 27 := by decide
    rw [this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  unfold ticket
  rw [UInt64.toNat_or, es, e6, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]

/-- A ticket says its head. -/
theorem ticket_head {now last cap : UInt64} (hs : now.toNat < 2 ^ 36) (hc : cap.toNat ≤ 100000000000000) :
    ticket now last cap >>> 27 = ticketHead now last := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, ticket_toNat hs hc, show (27 : UInt64).toNat % 64 = 27 from by decide, Nat.shiftRight_eq_div_pow]
  omega

theorem ticketCap_toNat (t : UInt64) : (ticketCap t).toNat = t.toNat % 2 ^ 27 * 1000000 := by
  have ea : (t &&& TICKET_USD).toNat = t.toNat % 2 ^ 27 := by
    rw [UInt64.toNat_and, show TICKET_USD.toNat = 2 ^ 27 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
  unfold ticketCap
  rw [UInt64.toNat_mul, ea, show (1000000 : UInt64).toNat = 1000000 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- A ticket's cap is the feed's, rounded down to a dollar: never more. -/
theorem ticket_cap {now last cap : UInt64} (hs : now.toNat < 2 ^ 36) (hc : cap.toNat ≤ 100000000000000) :
    (ticketCap (ticket now last cap)).toNat ≤ cap.toNat ∧ cap.toNat < (ticketCap (ticket now last cap)).toNat + 1000000 := by
  rw [ticketCap_toNat, ticket_toNat hs hc]; omega

/-- The numbers that Trade, Crank and InitRisk leave in the same place are leverage ceilings, at most 1,000,000: a ticket of no slot but 0. -/
theorem ceiling_is_no_ticket {t now last : UInt64} (ht : t.toNat < 2 ^ 27) (hn : now ≠ 0) (hs : now.toNat < 2 ^ 63) :
    t >>> 27 ≠ ticketHead now last := by
  intro e; have e := congrArg UInt64.toNat e
  have h0 : now.toNat ≠ 0 := fun x => hn (UInt64.toNat_inj.mp x)
  rw [ticketHead_toNat hs, UInt64.toNat_shiftRight, show (27 : UInt64).toNat % 64 = 27 from by decide, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt ht] at e
  omega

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
    have : p.toNat ≠ 2 ^ 64 - 1 := fun e => hmax (by rw [UInt64.toNat_inj.mp (show p.toNat = (0xFFFFFFFFFFFFFFFF : UInt64).toNat from e)]; rfl)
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
      have hz := congrArg UInt64.toNat (eq_of_beq hz)
      cases h; refine ⟨rfl, Or.inr ?_⟩
      rw [UInt64.toNat_mod, UInt64.toNat_mul, Nat.mod_eq_of_lt hab] at hz
      rw [hq]; exact Nat.le_of_eq (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)).symm
    · cases h; exact ⟨rfl, Or.inr up⟩
  · split at h
    · rename_i he
      have he := congrArg UInt64.toNat (eq_of_beq he)
      cases h; refine ⟨rfl, Or.inr (same _ rfl ?_)⟩
      rw [UInt64.toNat_mul, UInt64.toNat_mul] at he
      omega
    · cases h; exact ⟨rfl, Or.inr up⟩

/-- **Closing is never gated.** A covered exit passes in any market and in any state of the source, and nothing is read for it. -/
theorem feedGate_free (cData mData : Ptr) (now : UInt64) (s : SvmState) : feedGate cData mData now 1 s = .ok () s := by
  unfold feedGate; simp [Pure.pure, SolanaM.pure]

/-- **Every other fill is gated, in every market.** It passes only with a ticket of this very slot and of this mark. -/
theorem feedGate_ticket {cData mData : Ptr} {now exitQ : UInt64} {s t : SvmState} (h : feedGate cData mData now exitQ s = .ok () t)
    (he : exitQ ≠ 1) : s.readU64 (cData + CfgOff.lastTarget) >>> 27 = ticketHead now (s.readU64 (mData + MktOff.lastOracleSlot)) := by
  unfold feedGate at h
  rw [if_pos (by simpa using he)] at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨g, h⟩ := SvmPeel.bind_require_ok h
  simpa using g

/-- In a user market the open interest that the fill leaves, at the mark, is also inside the ticket's cap on both sides. -/
theorem feedGate_cap {cData mData : Ptr} {now exitQ : UInt64} {s t : SvmState} (h : feedGate cData mData now exitQ s = .ok () t)
    (hm : s.readU64 (mData + MktOff.maxMoveBps) = 90) (he : exitQ ≠ 1) :
    (s.readU64 (mData + MktOff.oiLong)).toNat * (s.readU64 (mData + MktOff.markPrice)).toNat ≤
      (ticketCap (s.readU64 (cData + CfgOff.lastTarget))).toNat * 1000000 ∧
    (s.readU64 (mData + MktOff.oiShort)).toNat * (s.readU64 (mData + MktOff.markPrice)).toNat ≤
      (ticketCap (s.readU64 (cData + CfgOff.lastTarget))).toNat * 1000000 := by
  unfold feedGate at h
  rw [if_pos (by simpa using he)] at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  rw [hm, if_pos (by decide)] at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨uL, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, c1⟩ := ceilSat_covers h1
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨uS, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, c2⟩ := ceilSat_covers h2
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
  exact ⟨cov _ c1 (by simpa using g2), cov _ c2 g3⟩

end Companions.RiskController.UserMarket
