/- Each bundle exposes the original statements. Handler guarantees are conditional on success. -/
import Percolator.Verify.PromiseCoreWaveHandlersSimple
import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.TypedCompanionFixes
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.AbstractGovernanceSpecs
import Percolator.Verify.PromiseCompanionFootprints

namespace Percolator.Verify.PromiseRewardAndOracles

open Percolator Percolator.Verify.TypedRewardModuleSpecs Percolator.Verify.TypedCompanionFixes
open Percolator.Verify.TypedOracleAdapterSpecs Percolator.Verify.TypedEwmaAndOcoSpecs
open Percolator.Verify.TypedMatcherSpecs Percolator.Verify.TypedOracleAmmSpecs
open Percolator.Verify.AbstractCompanionSuite
open Percolator.Verify.PromiseCoreWaveHandlersSimple (core_dispatch_funding_cap)

/-! ## 1. RewardModule -/

/-- Bid caps, claim authorization, mint filtering and payout arithmetic.
    Bid and claim checks follow the parsed account list. Payout identities describe formulas
    before settlement. The extension filter permits a plain transfer-fee configuration. -/
story_theorem reward_module_user_promises := rewardModule_init_pins_authorities ∧
  rewardModule_virtBids_rejects_overcap ∧ rewardModule_deposit_claim_conserved ∧
  rewardModule_token2022_rejects_unsafe_extensions ∧ rewardModule_startEpoch_excess_rollover_conserved ∧
  rewardModule_maxEpochPot_at_maxRate ∧ rewardModule_startEpoch_never_belowMinBatch_at_maxRate ∧
  rewardModule_epoch_layout_valid

/-! ## 2. OracleAdapter and EwmaOracle -/

/-- Core checks the pinned oracle and the mark clamp. On a serialized dispatch, the
    mark distance and funding share one budget. The separate rate cap uses the old market configuration.
    Adapter claims cover feed selection, age and the after-hours horizon. -/
story_theorem oracle_adapter_clamp_promises := core_op4_oracle_auth_and_clamp ∧
  oracleAdapter_crank_respects_pin_and_auth ∧ oracleAdapter_init_pins_feed_and_market ∧
  oracleAdapter_init_pythV2_rejects_zero_feedId ∧ oracleAdapter_init_maxFeedAge_capped ∧
  oracleAdapter_maxOracleStaleness_rejects_extremes ∧ oracleAdapter_hybrid_ah_horizon_bounded ∧
  oracleAdapter_carry_preserves_base_clock ∧ core_dispatch_funding_cap

/-- EWMA price clamp, settlement guards and after-hours band.
    Init checks pre-state pins. The terminal result compares the final fields with the CPI output
    under the stated config span bound. -/
story_theorem ewma_oracle_clamp_promises := ewmaOracle_crank_price_clamp_and_horizon ∧
  ewmaOracle_init_pins_authorities ∧ ewmaOracle_terminal_monotonic ∧
  ewmaOracle_triggerSettle_requires_active_and_fresh_pyth ∧ clampAfterHoursBandU64_within_band ∧
  clampAfterHoursBandU64_step_le ∧ clampAfterHoursBandU64_edge_stalls

/-- **Oracle clamp and authority, both programs.** -/
story_theorem oracle_clamp_and_ewma_promises := oracle_adapter_clamp_promises ∧ ewma_oracle_clamp_promises

/-! ## 3. Matcher, LimitMatcher and OracleAmmMatcher -/

/-- The pinned authority controls configuration. Quotes obey size and price limits.
    The discount lemmas give the exact floor and half-spread bound. -/
story_theorem matcher_user_promises := matcher_init_pins_authorities ∧ matcher_config_requires_authority ∧
  matcher_match_return_header_and_bounds ∧ matcher_notional_weighted_discount_bound ∧ matcher_one_atom_opposite ∧
  matcher_searchDiscount_exact

section Oco
open Percolator.Verify.PromiseCompanionFootprints
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathSpecs Percolator.LimitMatcher
open LeanSVM.Verify.TxCpiFrameAuto
private theorem readAfterFlag {s : SvmState} {a b : Ptr} {v : UInt8}
    (hb : b.toNat + 8 ≤ 2 ^ 64) (h : a.toNat < b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU8 a v).readU64 b = s.readU64 b := by
  apply readU64_eq_of_memEqRange hb
  intro x hx
  exact mem_writeU8_outside _ _ _ _ (by
    simp only [inSpan, UInt64.toNat_ofNat] at hx ⊢
    omega)
private theorem readAfterQuote {s : SvmState} {a b v : Ptr}
    (hb : b.toNat + 8 ≤ 2 ^ 64) (h : a.toNat + 8 ≤ b.toNat) :
    (s.writeU64 a v).readU64 b = s.readU64 b :=
  readU64_writeU64_disjoint_span _ _ _ _ (by omega) hb (.inl h)
private theorem subtractMin (a b : UInt64) :
    (a - if b < a then b else a).toNat = a.toNat - b.toNat := by
  split
  · rename_i h
    exact UInt64.toNat_sub_of_le a b (UInt64.le_of_lt h)
  · rename_i h
    rw [UInt64.toNat_sub_of_le a a (UInt64.le_refl _), Nat.sub_self, Nat.sub_eq_zero_of_le]
    exact Nat.le_of_not_gt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))
private theorem byteAfterFlag {s : SvmState} {a b : Ptr} {v : UInt8} (h : b.toNat ≠ a.toNat) :
    (s.writeU8 a v).readU8 b = s.readU8 b := readU8_writeU8_ne _ _ _ _ (fun e => h (congrArg UInt64.toNat e))
private theorem byteAfterQuote {s : SvmState} {a b v : Ptr} (h : a.toNat + 8 ≤ b.toNat) :
    (s.writeU64 a v).readU8 b = s.readU8 b := by
  have := b.toNat_lt
  exact mem_writeU64_outside_span _ _ _ _ (by omega) (by
    simp only [inSpan, UInt64.toNat_ofNat]
    omega)
local macro "slot_writes" : tactic => `(tactic| (
  apply ActFrame.start
  case h => foot_go
  case hk => decide))
private theorem write_frame {m : SolanaM Unit} {s t : SvmState} {p : Ptr} {n : Nat}
    (h : m s = .ok () t) (fr : ActFrame (Rec p n) 0 m) : ActPost (Rec p n) 0 s t :=
  fr _ _ _ (Nat.zero_le _) h

private theorem slotNat {d i : Ptr} (hv : SpanValid d BookOff.size) (hi : i < MAX_ORDERS) :
    (orderPtrAt d i).toNat = d.toNat + 256 + 80 * i.toNat := by
  have h : d.toNat + 896 < 2 ^ 64 := hv.2
  have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  simp only [orderPtrAt, BookOff.ordersBase, BookOff.orderStride, UInt64.toNat_add, UInt64.toNat_mul,
    UInt64.toNat_ofNat]
  omega
/-- The common terminal writes of a successful sync. The quote lies before both order records. -/
private theorem settle {d q p r x fill rem remNew : UInt64} {z t : SvmState}
    (hq' : q.toNat + 16 ≤ 256) (hd : d.toNat + 896 < 2 ^ 64)
    (vp : SpanValid p 80) (hp : d.toNat + 256 ≤ p.toNat)
    (vr : SpanValid r 80) (hr : d.toNat + 256 ≤ r.toNat)
    (hne : p.toNat + 80 ≤ r.toNat ∨ r.toNat + 80 ≤ p.toNat) (hpos : fill ≠ 0)
    (run : (do
      let after := rem - if fill < rem then fill else rem
      storeU64 r OrdOff.remainingQty after
      if after == 0 then
        storeU8 r OrdOff.active 0
        storeU8 r OrdOff.ocoLink OCO_NONE
        storeU8 p OrdOff.ocoLink OCO_NONE
      else if remNew == 0 then
        storeU8 r OrdOff.ocoLink OCO_NONE
      storeU64 d q x
      storeU64 d (q + 8) fill
      pure true : SolanaM Bool) z = .ok true t) :
    let f := t.readU64 (d + (q + 8))
    f ≠ 0 ∧ (t.readU64 (r + OrdOff.remainingQty)).toNat = rem.toNat - f.toNat ∧
    (rem ≤ f → t.readU8 (r + OrdOff.active) = 0 ∧ t.readU8 (r + OrdOff.ocoLink) = OCO_NONE ∧
      t.readU8 (p + OrdOff.ocoLink) = OCO_NONE) := by
  intro f
  have q1 : (d + q).toNat = d.toNat + q.toNat := u64_add_toNat_noWrap (by omega)
  have q2 : (d + (q + 8)).toNat = d.toNat + (q.toNat + 8) := by
    have e : (q + 8).toNat = q.toNat + 8 := u64_add_toNat_noWrap (by
      change q.toNat + 8 < 2 ^ 64
      omega)
    rw [u64_add_toNat_noWrap (by omega), e]
  have hend : r.toNat + 80 < 2 ^ 64 := vr.2
  have p4 : (p + OrdOff.ocoLink).toNat = p.toNat + 4 := (vp.field_noWrap (w := 1) (by decide)).1
  have r0 : (r + OrdOff.active).toNat = r.toNat := by simp [OrdOff.active]
  have r4 : (r + OrdOff.ocoLink).toNat = r.toNat + 4 := (vr.field_noWrap (w := 1) (by decide)).1
  have r32 : (r + OrdOff.remainingQty).toNat = r.toNat + 32 := (vr.field_noWrap (w := 8) (by decide)).1
  have he := subtractMin rem fill
  svm_peel_step_ext run
  rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨hn, run⟩
  case' inr =>
    have hn' : ¬rem ≤ fill := by
      intro hl
      apply hn
      exact beq_iff_eq.mpr (UInt64.toNat_inj.mp (he.trans (Nat.sub_eq_zero_of_le (UInt64.le_iff_toNat_le.mp hl))))
    rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
  all_goals
    repeat svm_peel_step_ext run
    have ht := ((pure_ok_iff ..).mp run).2
    dsimp only [f]
    rw [ht]
    simp (disch := omega) only [readAfterQuote, readAfterFlag, SvmState.readU64_writeU64_same, he]
    refine ⟨hpos, trivial, ?_⟩
    first
      | exact fun hle => absurd hle hn'
      | intro _
        simp (disch := omega) only [byteAfterQuote, readU8_writeU8_same, byteAfterFlag, and_self]
/-- Every successful fill debits the active same-market partner by the quantity returned in the
    quote, saturating at zero. A covering fill deactivates that partner and clears both links. -/
theorem limitMatcher_oco_fill_decrement {d o q i now : UInt64} {s t : SvmState}
    (hv : SpanValid d BookOff.size) (hr : MathSpecs.StackRoom s 24) (hi : i < MAX_ORDERS)
    (hq : q.toNat + 16 ≤ BookOff.ordersBase.toNat)
    (h : tryFillOrderSlot d o q i now s = .ok true t) :
    let j := (s.readU8 (orderPtrAt d i + OrdOff.ocoLink)).toUInt64
    let r := orderPtrAt d j
    let f := t.readU64 (d + (q + 8))
    let rem := s.readU64 (r + OrdOff.remainingQty)
    j < MAX_ORDERS → j ≠ i → s.readU8 (r + OrdOff.active) ≠ 0 →
    s.readU64 (r + OrdOff.marketId) = s.readU64 (o + 8) →
    f ≠ 0 ∧ (t.readU64 (r + OrdOff.remainingQty)).toNat = rem.toNat - f.toNat ∧
    (rem ≤ f → t.readU8 (r + OrdOff.active) = 0 ∧ t.readU8 (r + OrdOff.ocoLink) = OCO_NONE ∧
      t.readU8 (orderPtrAt d i + OrdOff.ocoLink) = OCO_NONE) := by
  intro j r f rem hj hne ha hm
  unfold tryFillOrderSlot at h
  repeat (first | svm_peel_step_ext h | replace h := (continueOnFill h).2)
  obtain ⟨_, s1, hMax, h⟩ := (bind_ok_iff ..).mp h
  replace h := optionalFillChecks h
  dsimp (config := { zeta := false }) only at h
  extract_lets -underBinder +onlyGivenNames cap jp at h
  suffices ∃ (u : SvmState) (x y : UInt64), ActPost (fun _ => False) 24 s u ∧ jp () x y u = .ok true t by
    obtain ⟨u, x, y, hu, run⟩ := this
    dsimp (config := { zeta := false }) only [jp] at run
    obtain ⟨_, run⟩ := continueOnFill run
    obtain ⟨_, run⟩ := continueOnFill run
    extract_lets -underBinder +onlyGivenNames next at run
    have run : next () u = .ok true t := by
      rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
      · exact (continueOnFill (continueOnFill run).2).2
      · exact run
    dsimp (config := { zeta := false }) only [next] at run
    obtain ⟨_, run⟩ := continueOnFill run
    obtain ⟨hpos, run⟩ := continueOnFill run
    extract_lets -underBinder +onlyGivenNames remNew rest at run
    simp only [joinUnit] at run
    obtain ⟨⟨⟩, v, flags, run⟩ := (bind_ok_iff ..).mp run
    dsimp (config := { zeta := false }) only [rest] at run
    svm_peel_step_ext run
    obtain ⟨⟨⟩, v1, own0, run⟩ := (bind_ok_iff ..).mp run
    dsimp (config := { zeta := false }) only at run
    extract_lets -underBinder +onlyGivenNames afterClear at run
    rw [← bind_assoc, joinUnit] at run
    case a => exact ()
    obtain ⟨⟨⟩, w, own, run⟩ := (bind_ok_iff ..).mp run
    dsimp (config := { zeta := false }) only [afterClear] at run
    extract_lets -underBinder +onlyGivenNames sync at run
    rw [joinUnit] at run
    case a => exact ()
    obtain ⟨⟨⟩, z, twap, run⟩ := (bind_ok_iff ..).mp run
    have hp := slotNat hv hi
    have hjp : r.toNat = d.toNat + 256 + 80 * j.toNat := slotNat hv hj
    have hi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    have hj8 : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hj
    have hneN : j.toNat ≠ i.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    have hd : d.toNat + 896 < 2 ^ 64 := hv.2
    have hsp := Nat.le_trans hr.2 hv.1
    have hb := hv.1
    have vp : SpanValid (orderPtrAt d i) 80 := ⟨by omega, by
      change (orderPtrAt d i).toNat + 80 < 2 ^ 64
      omega⟩
    have vr : SpanValid r 80 := ⟨by omega, by
      change r.toNat + 80 < 2 ^ 64
      omega⟩
    have hv' := (hu.mono (fun _ => False.elim) (Nat.le_refl _)).trans_same
      (write_frame (p := orderPtrAt d i) (n := 4) flags (by slot_writes))
    have link : v.readU8 (orderPtrAt d i + OrdOff.ocoLink) = s.readU8 (orderPtrAt d i + OrdOff.ocoLink) := by
      apply hv'.readU8_preserved
      · exact Nat.le_trans hr.2 (vp.field_noWrap (off := OrdOff.ocoLink) (w := 1) (by decide)).2.2
      · intro a hA hB
        have hC := (SymExec.WSpan.iff_inSpanNat (by omega)).mp hB
        simp only [inSpan, inSpanNat, OrdOff.ocoLink, UInt64.toNat_add, UInt64.toNat_ofNat] at hA hC
        omega
    have ownSlot := hv'.mono (V := Rec (orderPtrAt d i) 80) (fun _ h => h.mono (by decide)) (Nat.le_refl _)
    have hz := ((ownSlot.trans_same (write_frame own0 (by slot_writes))).trans_same
      (write_frame own (by slot_writes))).trans_same (write_frame twap (by slot_writes))
    have keep : AccMemUnchanged z s r 80 := by
      intro a ha
      simp only [inSpan, UInt64.toNat_ofNat] at ha
      apply hz.mem_out _ (by omega)
      intro hx
      have hC := (SymExec.WSpan.iff_inSpanNat (by omega)).mp hx
      unfold inSpanNat at hC
      omega
    have act := keep.readU8 (off := OrdOff.active) vr (by decide)
    have market := (keep.readU64 (off := OrdOff.marketId) vr (by decide)).trans hm
    have qty : z.readU64 (r + OrdOff.remainingQty) = rem := keep.readU64 vr (by decide)
    dsimp (config := { zeta := false }) only [sync] at run
    rw [link] at run
    obtain ⟨_, run⟩ | ⟨bad, _⟩ := (do_ite_ok_iff ..).mp run
    case inr =>
      refine False.elim (bad ?_)
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
      exact ⟨hj, hne⟩
    svm_peel_step_ext run
    svm_peel_step_ext run
    have valid : (z.readU8 (r + OrdOff.active) != 0 && z.readU64 (r + OrdOff.marketId) == s.readU64 (o+8)) = true :=
      by
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, act]
        exact ⟨ha, market⟩
    obtain ⟨_, run⟩ | ⟨bad, _⟩ := (do_ite_ok_iff ..).mp run
    · svm_peel_step_ext run
      have hq' : q.toNat + 16 ≤ 256 := hq
      let fill := if s.readU64 (o + 16) < y then s.readU64 (o + 16) else y
      simp only [beq_iff_eq] at hpos
      simp only [← show r = orderPtrAt d (s.readU8 (orderPtrAt d i + OrdOff.ocoLink)).toUInt64 from rfl,
        qty, ← show fill = (if s.readU64 (o + 16) < y then s.readU64 (o + 16) else y) from rfl] at run
      exact settle (p := orderPtrAt d i) (r := r) (x := x) (fill := fill) (remNew := remNew)
        (z := z) hq' hd vp (by omega) vr (by omega) (by omega) hpos run
    · exact absurd valid bad
  clear_value jp
  have h1 := act_mulDiv (W := fun _ => False) _ _ _ (hr.mono (show 8 ≤ 24 by decide)).1 hMax
  have hr1 := h1.stack.1
  have hr0 := hr.1
  repeat' first
    | replace h := (continueOnFill h).2
    | exact False.elim (absurd ((pure_ok_iff ..).mp h).1 (by decide))
    | exact ⟨_, _, _, h1.start (by decide), h⟩
    | (obtain ⟨_, _, ht, h⟩ := (bind_ok_iff ..).mp h
       exact ⟨_, _, _, (h1.trans_same (computeTrig_Foot _ _ _ (by omega) ht)).start (by decide), h⟩)
    | svm_peel_step_ext h
    | (obtain ⟨_, _, hd, h⟩ := (bind_ok_iff ..).mp h
       have h2 := h1.trans_same (act_mulDivCeil _ _ _ (by omega) hd)
       have := h2.stack.1
       replace h := (continueOnFill h).2
       obtain ⟨_, _, ht, h⟩ := (bind_ok_iff ..).mp h
       exact ⟨_, _, _, h2.trans_same (computeTrig_Foot _ _ _ (by omega) ht), h⟩)
    | rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
end Oco

/-- Owner checks, trigger direction, trailing cranks and OCO fills.
    The last conjunct connects a successful slot fill to the partner bytes and the returned quote.
    It requires valid, distinct slots, an active same-market partner, stack room and a disjoint quote. -/
story_theorem limit_matcher_user_promises := limitMatcher_place_requires_owner_signer ∧
  limitMatcher_match_checks_lpPfl_and_caller ∧ limitMatcher_trigger_price_sound ∧
  limitMatcher_stop_trigger_direction ∧ limitMatcher_trailing_trigger_direction ∧
  tryFillOrderSlot_untriggered_stop_requires_trigger ∧ limitMatcher_oco_cancel_clears_slot ∧
  limitMatcher_oco_fill_cancels_sibling ∧ LimitMatcher.oco_sync_cancels_partner ∧
  limitMatcher_crankTrailing_requires_active ∧ limitMatcher_oco_fill_decrement

/-- AMM initialization, feed, quote and risk bounds. This program has no configuration opcode.
    Init uses parsed accounts and instruction values. Copies refer to intermediate states.
    The quote header needs a valid context span. Feed states are existential and the lookup
    lemma alone does not identify the slot used by the quote. -/
story_theorem oracle_amm_user_promises := oracleAmm_init_pins_lpPfl_and_authorities ∧
  ammMarketSlot ∧ oracleAmm_match_bounds_and_return_header ∧ ammImEntryCap ∧
  quotedFill_le_maxQty ∧ parseOracleFeed_pins_feed ∧ oracleAmm_nonReducing_clamp_exact ∧
  oracleAmm_reducing_clamp_exact_from

/-- **Matcher suite.** The three matchers together. Only `Matcher` has a reconfiguration promise
    (`matcher_config_requires_authority`). `OracleAmmMatcher` has no config opcode, see above. -/
story_theorem matcher_suite_user_promises := matcher_user_promises ∧ limit_matcher_user_promises ∧
  oracle_amm_user_promises

/-! ## 4. Non-vacuous witness -/

/-- Concrete values of the pure kernels the promises bound.
    - Reward epoch with pool 100, real bids 10 and 20, virtual bids 10: the bidders receive 25 and 50, the epoch
      pays 75 and rolls over 25, so nothing is lost and nothing is over-paid.
    - Settle step from mark 1000 toward 2000 with `maxAllowed = 50` moves exactly 50, and toward 1020 stops at
      1020. On an empty market it jumps to the target.
    - After-hours band of 5% around a last live price of 1_000_000: a candidate of 1_200_000 is cut to the band
      edge 1_050_000.
    - Matcher discount with half-spread parameter 100: 3 of 10 matched earns 15, the full side earns 50. -/
theorem companion_kernels_witness :
    RewardModule.batchPayoutNat 100 10 30 10 = 25 ∧ RewardModule.batchPayoutNat 100 20 30 10 = 50 ∧
    RewardModule.epochQuotePaidNat 100 30 10 = 75 ∧ RewardModule.epochRolloverNat 100 30 10 = 25 ∧
    EwmaOracle.computeSettleStepU64 1000 2000 50 false = 1050 ∧
    EwmaOracle.computeSettleStepU64 1000 1020 50 false = 1020 ∧
    EwmaOracle.computeSettleStepU64 1000 2000 50 true = 2000 ∧
    EwmaOracle.clampAfterHoursBandU64 1_000_000 1_200_000 1_000_000 50_000 500 true = 1_050_000 ∧
    Matcher.notionalDiscountNat 100 3 10 = 15 ∧ Matcher.notionalDiscountNat 100 10 10 = 50 := by
  decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseRewardAndOracles."

end Percolator.Verify.PromiseRewardAndOracles
