import Percolator.Core.Proofs.TakeoverSentences

/-! # After a takeover: both portfolios are settled, and the taker can carry the position -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt lacks)
open Percolator.Core.Impl.TradeFill (Book Position Purse Tally fill)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf Stored otherCredit one_record
  settled_record sum_split untraded_sum credit_share)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)
open Percolator.Core.Proofs.TradeEffects (Sound)

/-- The header's initial margin is the sum of the ones stored in the positions. -/
theorem initial_sum {c : Chain} {p : Pubkey} (sound : SumsExact (c.acctOrEmpty p).data) :
    (portfolioAt c p).totalIm.toNat = ((positions c p).map fun q => q.cachedIm.toNat).sum :=
  sound.2.2.1.trans (Proofs.PortfolioThen.active_sum (·.cachedIm) _)

attribute [local irreducible] TradeDone.read TradeDone.purseOf marketAt portfolioAt

/-- A sane market and the positions of two portfolios in it. -/
theorem sound_of {c : Chain} {pid dex a b k : Pubkey} (sane : Sane c pid dex) (isA : PortfolioOf c pid dex a)
    (isB : PortfolioOf c pid dex b) (ne : a ≠ b) (isM : MarketOf c pid dex k) :
    Sound (bookOf (marketAt c k)) (read c a k) (read c b k) := by
  obtain ⟨-, -, -, longCut, shortCut, -⟩ := sane.2.2.1 k isM
  have d : SIDE_LONG ≠ SIDE_SHORT := by decide
  have one (p : Pubkey) : (read c p k).long = 0 ∨ (read c p k).short = 0 := by
    rw [read_is]
    unfold positionOf
    dsimp only
    by_cases h : (positionAt c p k).side = SIDE_LONG
    · exact .inr (by simp only [h, d, ite_false])
    · exact .inl (by simp only [h, ite_false])
  have sums := sane.1 [a, b] (by simpa using ne) (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact isA
    · rw [List.mem_singleton.mp hq]
      exact isB) k isM
  have held (p : Pubkey) (is : PortfolioOf c pid dex p) :
      (read c p k).long.toNat = (((positions c p).filter (·.market = k)).map (Positions.units SIDE_LONG)).sum ∧
      (read c p k).short.toNat = (((positions c p).filter (·.market = k)).map (Positions.units SIDE_SHORT)).sum := by
    have e : (positions c p).filter (·.market = k) = legsIn c p k := rfl
    rw [e, read_is]
    unfold positionAt
    rcases one_record (k := k) sane is with h | ⟨l, h, -, -⟩
    · simp only [h, List.map_nil, List.sum_nil]
      exact ⟨rfl, rfl⟩
    · simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Positions.units,
        positionOf, List.headD_cons]
      exact ⟨by split <;> rfl, by split <;> rfl⟩
  have ha := held a isA
  have hb := held b isB
  unfold heldIn at sums
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at sums
  have l := sums.1
  have s := sums.2.1
  rw [← ha.1, ← hb.1] at l
  rw [← ha.2, ← hb.2] at s
  exact ⟨⟨longCut, shortCut⟩, ⟨one a, one b⟩, l, s⟩

/-- The hand-over as one `fill`, with the buyer first. -/
theorem as_fill {h : Hit} {gains other : UInt64} {o : Output} {b : Between} (done : Done h)
    (sane : Sane h.before h.pid h.dex) (op : Opened h gains other o b) :
    ∃ (u v u' v' : Position) (tu tv : Tally),
      (fill { termsOf h.m with feeBps := 0 } ⟨b.qty, 0⟩ (bookOf h.m) u v).eval = .ok (o.m, (u', tu), (v', tv)) ∧
      Sound (bookOf h.m) u v ∧ (u' = b.x ∧ v' = b.y ∨ u' = b.y ∧ v' = b.x) := by
  have run := op.steps.fill
  have so : Sound (bookOf h.m) (inputOf h gains other).x (inputOf h gains other).y :=
    sound_of sane done.records.1 done.records.2.1 done.two done.records.2.2
  have fee : Sound (bookOf h.m) { (inputOf h gains other).x with lock := (inputOf h gains other).x.lock - b.fee }
      (inputOf h gains other).y := ⟨so.cut, so.oneSide, so.within⟩
  simp only [TradeFill.fillTaker_eq, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Prod.mk.injEq] at run
  obtain ⟨⟨m1, ⟨u', tu⟩, v', tv⟩, run, rfl, h2, h3⟩ := run
  by_cases c : ((inputOf h gains other).x.long != 0) = true
  · simp only [c, ite_true, Prod.mk.injEq] at run h2 h3
    exact ⟨_, _, u', v', tu, tv, run, ⟨fee.cut, ⟨fee.oneSide.2, fee.oneSide.1⟩,
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm ..)) fee.within.1),
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm ..)) fee.within.2)⟩, .inr ⟨h2.1, h3.1⟩⟩
  · simp only [c, Bool.false_eq_true, ite_false, Prod.mk.injEq] at run h2 h3
    exact ⟨_, _, u', v', tu, tv, run, fee, .inl ⟨h3.1, h2.1⟩⟩

/-- A position in another market was there before, and its market is as it was. -/
theorem other_market {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex)
    (only : ∀ k, k ∉ [h.market, h.loser, h.taker] → h.after.acctOrEmpty k = h.before.acctOrEmpty k)
    {p : Pubkey} (is : PortfolioOf h.before h.pid h.dex p)
    (others : ∀ k, k ≠ h.market → legsIn h.after p k = legsIn h.before p k) :
    ∀ l ∈ positions h.after p, l.market ≠ h.market →
      l ∈ positions h.before p ∧ marketAt h.after l.market = marketAt h.before l.market := by
  intro l mem out
  have inLegs : l ∈ legsIn h.after p l.market := List.mem_filter.mpr ⟨mem, decide_eq_true rfl⟩
  rw [others l.market out] at inLegs
  have old : l ∈ positions h.before p := (List.mem_filter.mp inLegs).1
  have isM := ((sane.2.1 p is).2.2.2 l old).1
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  refine ⟨old, ?_⟩
  have keep : h.after.acctOrEmpty l.market = h.before.acctOrEmpty l.market := by
    refine only _ fun e => ?_
    rcases List.mem_cons.mp e with e | e
    · exact out e
    rcases List.mem_cons.mp e with e | e
    · exact sizes ((done.records.1.2.1).symm.trans (e ▸ isM.2.1))
    · exact sizes ((done.records.2.1.2.1).symm.trans (List.mem_singleton.mp e ▸ isM.2.1))
  unfold marketAt
  rw [keep]

/-- Both portfolios are settled everywhere afterwards. -/
theorem settled_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    ∀ p ∈ [h.loser, h.taker], Settled h.after p := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨u, v, u', v', tu, tv, run, so, which⟩ := as_fill done sane op
  have sides := Proofs.TradeEffects.one_side_after run so
  have placed := Proofs.TradeEffects.fill_placed run
  have counts := Proofs.TradeEffects.fill_counts run so
  obtain ⟨⟨_, _, _, _, long⟩, _, _, _, _, short⟩ := Proofs.TradeEffects.sides_moved run so
  have roomL := so.within.1
  have roomS := so.within.2
  have unitsL := counts.2.1
  have unitsS := counts.2.2
  have each : ∀ (p : Pubkey) (w : Purse) (y z : Position), PortfolioOf h.before h.pid h.dex p → UpToDate h.before p →
      Side h p w z → z = { y with lock := z.lock } → y ∈ [u', v'] → Settled h.after p := by
    intro p w y z is up side same mem l hl notFlat
    by_cases here : l.market = h.market
    · have inLegs : l ∈ legsIn h.after p h.market := List.mem_filter.mpr ⟨hl, decide_eq_true here⟩
      have stored := side.here
      unfold Stored at stored
      split at stored
      · rw [stored] at inLegs
        exact absurd inLegs List.not_mem_nil
      obtain ⟨l', e, holds⟩ := stored
      rw [e, List.mem_singleton] at inLegs
      subst inLegs
      have oneSide : y.long = 0 ∨ y.short = 0 := by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact sides.1
        · rw [List.mem_singleton.mp mem]
          exact sides.2
      have room : y.long.toNat ≤ o.m.long.units.toNat ∧ y.short.toNat ≤ o.m.short.units.toNat := by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨by omega, by omega⟩
        · rw [List.mem_singleton.mp mem]
          exact ⟨by omega, by omega⟩
      obtain ⟨entry, hmm, him⟩ := placed y mem
      rw [same] at holds
      rw [here, op.market.2]
      exact settled_record (t := termsOf h.m) holds notFlat oneSide long.index short.index room rfl entry hmm him
    · obtain ⟨old, market⟩ := other_market done sane op.only is side.others l hl here
      rw [market]
      exact up.1 l old notFlat
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact each _ _ b.x _ done.records.1 done.upToDate.1 op.loser op.facts.loser.same (by
      rcases which with ⟨e, -⟩ | ⟨-, e⟩ <;> simp [e])
  · rw [List.mem_singleton.mp hp]
    exact each _ _ b.y _ done.records.2.1 done.upToDate.2 op.taker op.facts.taker.same (by
      rcases which with ⟨-, e⟩ | ⟨e, -⟩ <;> simp [e])

/-- 11. -/
theorem takerCanCarryIt {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    let t := portfolioAt h.after h.taker
    t.totalLockedMm = t.totalMm ∧
      initialMargins h.after h.taker ≤ TakeoverText.cash t + Audit.TradeText.credit h.after h.taker := by
  intro t
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, full, enough⟩ := TakeoverPiece.canCarry_iff.mp op.steps.carries
  have header : t = _ := op.taker.header
  have settled := settled_after done sane h.taker (by simp)
  have hIm : t.totalIm.toNat = ((positions h.after h.taker).map fun q => q.cachedIm.toNat).sum :=
    initial_sum op.taker.sound.2
  -- each margin is the one that is stored
  have margins : initialMargins h.after h.taker ≤ ((positions h.after h.taker).map fun q => q.cachedIm.toNat).sum := by
    unfold initialMargins
    have each : ∀ q ∈ positions h.after h.taker, q.side ≠ SIDE_FLAT →
        im q (marketAt h.after q.market) = q.cachedIm.toNat := fun q mem side => ((settled q mem side).2.2).symm
    revert each
    generalize positions h.after h.taker = z
    intro each
    induction z with
    | nil => exact Nat.le_refl _
    | cons q z ih =>
      have rest := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      split
      · rename_i h
        rw [List.map_cons, List.sum_cons, each q List.mem_cons_self (of_decide_eq_true h)]
        omega
      · omega
  -- the credit of the check is at most the one in words
  have here : b.credit.toNat = share (marketAt h.after h.market) o.y.unpaid.toNat
      (marketAt h.after h.market).totalPosPnl.toNat := by
    rw [op.market.2]
    exact credit_share (old := h.m) op.steps.credit
  have credits : Audit.TradeText.credit h.after h.taker = b.credit.toNat + otherCredit h.before h.taker [h.market] := by
    unfold Audit.TradeText.credit otherCredit
    rw [sum_split (fun l => share (marketAt h.after l.market) l.posPnl.toNat
      (marketAt h.after l.market).totalPosPnl.toNat) [h.market] (by simp) (positions h.after h.taker)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    refine congr (congrArg _ ?_) ?_
    · change ((legsIn h.after h.taker h.market).map _).sum = _
      have stored := op.taker.here
      unfold Stored at stored
      rw [here]
      split at stored
      · rename_i gone
        rw [stored, gone.2.2, List.map_nil, List.sum_nil]
        rfl
      · obtain ⟨l, e, holds⟩ := stored
        rw [e]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [holds.place.2.1, holds.numbers.2.2.1]
    · rw [← untraded_sum (c := h.before) (c' := h.after) (ms := [h.market]) (fun k hk =>
        op.taker.others k (by simpa using hk))]
      refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
      obtain ⟨mem, out⟩ := List.mem_filter.mp hl
      rw [(other_market done sane op.only done.records.2.1 op.taker.others l mem (by simpa using out)).2]
  have plus : (Impl.Settle.plus other b.credit).toNat ≤ other.toNat + b.credit.toNat := by
    unfold Impl.Settle.plus
    have o := other.toNat_lt
    have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
    have s := Settle.sub_toNat (a := Impl.Settle.most) (b := other) (by omega)
    have l := Settle.least_toNat b.credit (Impl.Settle.most - other)
    rw [Settle.add_toNat (by omega)]
    omega
  have otherIs := op.otherIs
  have e1 := congrArg (·.totalIm.toNat) header
  have e2 := congrArg (·.capital.toNat) header
  have e3 := congrArg (·.totalLockedMm.toNat) header
  dsimp only at e1 e2 e3
  refine ⟨by rw [header]; exact full, ?_⟩
  unfold TakeoverText.cash
  have same : (inputOf h gains other).other = other := rfl
  rw [same] at enough
  omega

end Percolator.Core.Proofs.TakeoverDone
