import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.Share
import Percolator.Core.Proofs.ClearPositionPromises
import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.SaneStep

/-! # ClearDeadLeg: the money stays backed, and what the promises assume is true again (sentence 4) -/
namespace Percolator.Core.Proofs.ClearPosition
open Percolator.Core.Proofs.Share Percolator.Core.Audit.Positions
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.SaneStep

variable {r : Call} {i : Nat} {l : Rec.Leg} {n' : Numbers}

/-- The market keeps its name, its dex, its status and its money. -/
theorem market_keeps (f : Facts r i l n') : r.m'.dex = r.m.dex ∧
    r.m'.marketId = r.m.marketId ∧ r.m'.status = r.m.status ∧ r.m'.realizedPool = r.m.realizedPool ∧
    r.m'.insurance = r.m.insurance ∧ r.m'.rewardAccrued = r.m.rewardAccrued ∧ r.m'.buffer = r.m.buffer ∧
    r.m'.totalPosPnl = r.m.totalPosPnl := by
  rw [market_eq f]
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem not_portfolio (f : Facts r i l n') {dx : Pubkey} : ¬ PortfolioOf r.c r.pid dx r.mkt.key := fun p =>
  absurd (f.marketSize.symm.trans p.2.1) (by decide)

theorem not_market (f : Facts r i l n') {dx : Pubkey} : ¬ MarketOf r.c r.pid dx r.pfl.key := fun p =>
  absurd (f.portfolioSize.symm.trans p.2.1) (by decide)

theorem portfolio_same (f : Facts r i l n') (dx q : Pubkey) :
    PortfolioOf r.after r.pid dx q ↔ PortfolioOf r.c r.pid dx q := by
  by_cases e : q = r.mkt.key
  · subst e
    obtain ⟨_, size, -, now⟩ := f.marketData
    refine ⟨fun p => absurd p.2.1 ?_, fun p => absurd p (not_portfolio f)⟩
    rw [now]
    dsimp only
    rw [size]
    decide
  by_cases e' : q = r.pfl.key
  · subst e'
    obtain ⟨data, size, marker, now⟩ := f.portfolioData
    have dex : (portfolioAt r.after r.pfl.key).dex = (portfolioAt r.c r.pfl.key).dex := by
      rw [show portfolioAt r.after r.pfl.key = _ from header_eq f]
      rfl
    unfold PortfolioOf
    rw [dex, now]
    dsimp only
    rw [size, f.portfolioSize, marker]
  · exact (same_records (f.others q (by simp [e, e']))).2.2.2.2

theorem market_same (f : Facts r i l n') (dx q : Pubkey) :
    MarketOf r.after r.pid dx q ↔ MarketOf r.c r.pid dx q := by
  by_cases e : q = r.pfl.key
  · subst e
    obtain ⟨_, size, -, now⟩ := f.portfolioData
    refine ⟨fun p => absurd p.2.1 ?_, fun p => absurd p (not_market f)⟩
    rw [now]
    dsimp only
    rw [size]
    decide
  by_cases e' : q = r.mkt.key
  · subst e'
    obtain ⟨data, size, marker, now⟩ := f.marketData
    unfold MarketOf
    rw [show (marketAt r.after r.mkt.key).dex = _ from (market_keeps f).1, now]
    dsimp only
    rw [size, f.marketSize, marker, f.marketMarker]
    exact Iff.rfl
  · exact (same_records (f.others q (by simp [e, e']))).2.2.2.1

/-- Every market but this one is as before. -/
theorem other_market (f : Facts r i l n') {dx q : Pubkey} (h : MarketOf r.c r.pid dx q) (ne : q ≠ r.mkt.key) :
    marketAt r.after q = marketAt r.c q := by
  have ne' : q ≠ r.pfl.key := fun e => not_market f (e ▸ h)
  exact (same_records (pid := r.pid) (dex := dx) (f.others q (by simp [ne, ne']))).2.2.1

theorem other_portfolio (f : Facts r i l n') {dx q : Pubkey} (h : PortfolioOf r.c r.pid dx q) (ne : q ≠ r.pfl.key) :
    r.after.acctOrEmpty q = r.c.acctOrEmpty q := by
  have ne' : q ≠ r.mkt.key := fun e => not_portfolio f (e ▸ h)
  exact (same_records (pid := r.pid) (dex := dx) (f.others q (by simp [ne, ne']))).1

/-- No token moves, and the market and the portfolio record the same money together. -/
theorem balanced (f : Facts r i l n') (dx vault : Pubkey) (out : vault ∉ [r.mkt.key, r.pfl.key]) :
    MoneyBooked r.pid dx vault [r.mkt.key, r.pfl.key] r.c r.after := by
  constructor
  · have v := (same_records (pid := r.pid) (dex := dx) (f.others vault out)).1
    have a := f.isMarket
    have b := f.ours
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tokens, v]
    rw [Booked.owedBy_market a, Booked.owedBy_market ((market_same f _ _).mpr a), Booked.owedBy_portfolio b,
      Booked.owedBy_portfolio ((portfolio_same f _ _).mpr b)]
    have m := market_keeps f
    have h := header_eq f
    have c1 := f.closed.free
    have c2 := f.closed.locked
    simp only [numbersOf, mineOf] at c1 c2
    rw [show marketAt r.after r.mkt.key = r.m' from rfl, show marketAt r.c r.mkt.key = r.m from rfl,
      show portfolioAt r.after r.pfl.key = r.h' from rfl, show portfolioAt r.c r.pfl.key = r.h from rfl, h,
      m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2.1]
    dsimp only
    split
    · omega
    · rfl
  · intro q hq
    exact Booked.owedBy_same (same_records (pid := r.pid) (dex := dx) (f.others q hq)).1

/-- `sum_change`, when the two agree on the places below the bound only. -/
theorem sum_change_lt {a b : Nat → Nat} {i n : Nat} (hi : i < n) (rest : ∀ j < n, j ≠ i → b j = a j) :
    ((List.range n).map b).sum + a i = ((List.range n).map a).sum + b i := by
  have h := sum_change (a := a) (b := fun j => if j < n then b j else a j) hi fun j ne => by
    split
    · exact rest j ‹_› ne
    · rfl
  have e : (List.range n).map (fun j => if j < n then b j else a j) = (List.range n).map b :=
    List.map_congr_left fun j hj => ite_eq_left (List.mem_range.mp hj)
  rw [e] at h
  simp only [ite_eq_left hi] at h
  exact h

/-- What stays of the position in a sum. -/
def stays (l : Rec.Leg) (f : Rec.Leg → Nat) : Nat := if l.posPnl = 0 then 0 else f (flatOf l)

theorem own_here (f : Facts r i l n') (g : Rec.Leg → Nat) :
    own r.after r.pfl.key r.mkt.key g + g l = own r.c r.pfl.key r.mkt.key g + stays l g := by
  obtain ⟨others, kept, gone⟩ := f.places
  have h := sum_change_lt (a := part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key g)
    (b := part (r.after.acctOrEmpty r.pfl.key).data r.mkt.key g) f.small
    fun j hj ne => by simp only [part, others j hj ne]
  have a : part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key g i = g l := by
    unfold part
    rw [f.here, ite_eq_left ⟨f.used, f.market⟩]
  have b : part (r.after.acctOrEmpty r.pfl.key).data r.mkt.key g i = stays l g := by
    unfold part stays
    by_cases z : l.posPnl = 0
    · rw [ite_eq_left z, ite_eq_right fun h => h.1 (gone z ▸ rfl)]
    · rw [ite_eq_right z, kept z, ite_eq_left ⟨f.used, f.market⟩]
  rw [own_eq, own_eq]
  rw [a, b] at h
  exact h

theorem own_elsewhere (f : Facts r i l n') {q : Pubkey} (ne : q ≠ r.mkt.key) (g : Rec.Leg → Nat) :
    own r.after r.pfl.key q g = own r.c r.pfl.key q g := by
  obtain ⟨others, kept, gone⟩ := f.places
  rw [own_eq, own_eq]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  by_cases e : j = i
  · subst e
    have a : part (r.c.acctOrEmpty r.pfl.key).data q g j = 0 := by
      unfold part
      rw [f.here]
      exact ite_eq_right fun h => ne (h.2.symm.trans f.market)
    rw [a]
    unfold part
    by_cases z : l.posPnl = 0
    · exact ite_eq_right fun h => h.1 (gone z ▸ rfl)
    · rw [kept z]
      exact ite_eq_right fun h => ne (h.2.symm.trans f.market)
  · simp only [part, others j (List.mem_range.mp hj) e]

/-- The sums over all portfolios. -/
theorem sums_after (f : Facts r i l n') (ps : List Pubkey) (once : ps.Nodup)
    (all : ∀ p ∈ ps, PortfolioOf r.after r.pid r.dex p) (q : Pubkey) (hq : MarketOf r.after r.pid r.dex q) :
    let m := marketAt r.after q
    heldIn r.after ps q (units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn r.after ps q (units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn r.after ps q (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn r.after ps q (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  have hq := (market_same f _ _).mp hq
  have all := fun p hp => (portfolio_same f _ _).mp (all p hp)
  have old := fun ps h1 h2 => f.sane.1 ps h1 h2 q hq
  have rest : ∀ p, p ≠ r.pfl.key → PortfolioOf r.c r.pid r.dex p → positions r.after p = positions r.c p :=
    fun p ne h => by simp only [positions, other_portfolio f h ne]
  have go (g : Rec.Leg → Nat) {T T' : Nat}
      (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf r.c r.pid r.dex p) → heldIn r.c ps q g ≤ T)
      (change : own r.after r.pfl.key q g + T ≤ own r.c r.pfl.key q g + T') : heldIn r.after ps q g ≤ T' :=
    held_le f.ours before rest change ps once all
  by_cases e : q = r.mkt.key
  · subst e
    have t := others_keep f
    unfold OthersKeepTheirs at t
    obtain ⟨-, legs, sides⟩ := t
    have pnl := (market_keeps f).2.2.2.2.2.2.2
    have oL := own_here f (units SIDE_LONG)
    have oS := own_here f (units SIDE_SHORT)
    have oP := own_here f (·.posPnl.toNat)
    have oN := own_here f (fun l => if l.side = SIDE_FLAT then 0 else 1)
    have zL : stays l (units SIDE_LONG) = 0 := by
      unfold stays units
      split
      · rfl
      · rfl
    have zS : stays l (units SIDE_SHORT) = 0 := by
      unfold stays units
      split
      · rfl
      · rfl
    have zP : stays l (·.posPnl.toNat) = l.posPnl.toNat := by
      unfold stays
      split
      · next z => rw [z]; rfl
      · rfl
    have zN : stays l (fun l => if l.side = SIDE_FLAT then 0 else 1) = 0 := by
      unfold stays
      split
      · rfl
      · rfl
    rw [zL] at oL
    rw [zS] at oS
    rw [zP] at oP
    rw [zN, ite_eq_right f.open_] at oN
    refine ⟨go _ (fun ps a b => (old ps a b).1) ?_, go _ (fun ps a b => (old ps a b).2.1) ?_,
      go _ (fun ps a b => (old ps a b).2.2.1) ?_, go _ (fun ps a b => (old ps a b).2.2.2) ?_⟩
    · change _ + r.m.rawBasisLong.toNat ≤ _ + r.m'.rawBasisLong.toNat
      by_cases s : l.side = SIDE_LONG
      · simp only [s, ↓reduceIte] at sides
        simp only [units, s, ↓reduceIte] at oL
        have := sides.2.1
        omega
      · simp only [s, ↓reduceIte] at sides
        simp only [units, s, ↓reduceIte] at oL
        rw [sides.2.2.2]
        omega
    · change _ + r.m.rawBasisShort.toNat ≤ _ + r.m'.rawBasisShort.toNat
      by_cases s : l.side = SIDE_LONG
      · have n : l.side ≠ SIDE_SHORT := by
          rw [s]
          decide
        simp only [s, ↓reduceIte] at sides
        simp only [units, n, ↓reduceIte] at oS
        rw [sides.2.2.2]
        omega
      · have n : l.side = SIDE_SHORT :=
          (((f.sane.2.1 r.pfl.key f.ours).2.2.2 l f.member).2.2.2.1.resolve_left f.open_).resolve_left s
        simp only [s, ↓reduceIte] at sides
        simp only [units, n, ↓reduceIte] at oS
        have := sides.2.1
        omega
    · change _ + r.m.totalPosPnl.toNat ≤ _ + r.m'.totalPosPnl.toNat
      rw [pnl]
      omega
    · change _ + r.m.activeLegs.toNat ≤ _ + r.m'.activeLegs.toNat
      omega
  · dsimp only
    rw [other_market f hq e]
    have same (g : Rec.Leg → Nat) {T : Nat} : own r.after r.pfl.key q g + T ≤ own r.c r.pfl.key q g + T :=
      Nat.le_of_eq (congrArg (· + T) (own_elsewhere f e g))
    exact ⟨go _ (fun ps a b => (old ps a b).1) (same _), go _ (fun ps a b => (old ps a b).2.1) (same _),
      go _ (fun ps a b => (old ps a b).2.2.1) (same _), go _ (fun ps a b => (old ps a b).2.2.2) (same _)⟩

/-- Every market keeps its number and its status. -/
theorem rules (f : Facts r i l n') {q : Pubkey} (hq : MarketOf r.c r.pid r.dex q) :
    (marketAt r.after q).marketId = (marketAt r.c q).marketId ∧
    (marketAt r.after q).status = (marketAt r.c q).status := by
  by_cases e : q = r.mkt.key
  · subst e
    exact ⟨(market_keeps f).2.1, (market_keeps f).2.2.1⟩
  · rw [other_market f hq e]
    exact ⟨rfl, rfl⟩

theorem active_used {d : ByteArray} {j : Nat} (g : Rec.Leg → UInt64) (h : (positionIn d j).active ≠ 0) :
    active d g j = (g (positionIn d j)).toNat := ite_eq_right h

theorem active_free {d : ByteArray} {j : Nat} (g : Rec.Leg → UInt64) (h : (positionIn d j).active = 0) :
    active d g j = 0 := ite_eq_left h

/-- Place `i` in a sum of the portfolio's header. -/
theorem header_part (f : Facts r i l n') (g : Rec.Leg → UInt64) (flat : g (flatOf l) = 0) :
    sumOf g (r.after.acctOrEmpty r.pfl.key).data + (g l).toNat =
      sumOf g (r.c.acctOrEmpty r.pfl.key).data := by
  obtain ⟨others, kept, gone⟩ := f.places
  have small := f.small
  have here := f.here
  have used := f.used
  rw [header_sum, header_sum]
  generalize (r.after.acctOrEmpty r.pfl.key).data = d' at *
  generalize (r.c.acctOrEmpty r.pfl.key).data = d at *
  have a : active d g i = (g l).toNat := by rw [active_used g (here ▸ used), here]
  have b : active d' g i = 0 := by
    by_cases z : l.posPnl = 0
    · exact active_free g (gone z ▸ rfl)
    · have k := kept z
      rw [active_used g (by rw [k]; exact used), k, flat]
      rfl
  have h := sum_change_lt (a := active d g) (b := active d' g) small fun j hj ne => by
    simp only [active, others j hj ne]
  omega

theorem totals_after (f : Facts r i l n') : SumsExact (r.after.acctOrEmpty r.pfl.key).data := by
  obtain ⟨t1, t2, t3, t4⟩ := (f.sane.2.1 r.pfl.key f.ours).1
  obtain ⟨others, kept, gone⟩ := f.places
  have h : Rec.Portfolio.readBytes (r.after.acctOrEmpty r.pfl.key).data = _ := header_eq f
  have c1 := f.closed.locked
  have c2 := f.closed.mm
  have c3 := f.closed.im
  have p1 := header_part f Rec.Leg.lockedMm rfl
  have p2 := header_part f Rec.Leg.cachedMm rfl
  have p3 := header_part f Rec.Leg.cachedIm rfl
  simp only [numbersOf, mineOf] at c1 c2 c3
  change r.h.totalLockedMm.toNat = _ at t1
  change r.h.totalMm.toNat = _ at t2
  change r.h.totalIm.toNat = _ at t3
  unfold SumsExact
  rw [h]
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · by_cases e : j = i
    · subst e
      intro x _
      by_cases z : l.posPnl = 0
      · have : x = noPosition := gone z
        rw [this]
        exact ⟨rfl, rfl, rfl⟩
      · have : x = flatOf l := kept z
        rw [this]
        exact ⟨rfl, rfl, rfl⟩
    · rw [others j hj e]
      exact t4 j hj

/-- What the portfolios look like. -/
theorem portfolios_after (f : Facts r i l n') (p : Pubkey) (hp : PortfolioOf r.after r.pid r.dex p) :
    SumsExact (r.after.acctOrEmpty p).data ∧
    (∀ j < 8, (positionIn (r.after.acctOrEmpty p).data j).active = 0 →
      positionIn (r.after.acctOrEmpty p).data j = noPosition) ∧ ((positions r.after p).map (·.marketId)).Nodup ∧
    ∀ x ∈ positions r.after p, MarketOf r.after r.pid r.dex x.market ∧
      x.marketId = (marketAt r.after x.market).marketId ∧ (x.side ≠ SIDE_FLAT ∨ 0 < x.posPnl) ∧
      (x.side = SIDE_FLAT ∨ x.side = SIDE_LONG ∨ x.side = SIDE_SHORT) ∧ (x.side = SIDE_FLAT ↔ x.rawBasis = 0) ∧
      (x.side ≠ SIDE_FLAT → (marketAt r.after x.market).status ≠ STATUS_RESOLVED) ∧
        x.cachedMm.toNat ≤ 2 ^ 57 ∧ x.cachedIm.toNat ≤ 2 ^ 57 := by
  have hp := (portfolio_same f _ _).mp hp
  obtain ⟨totals, free, once, each⟩ := f.sane.2.1 p hp
  have old : ∀ x ∈ positions r.c p, MarketOf r.after r.pid r.dex x.market ∧
      x.marketId = (marketAt r.after x.market).marketId ∧ (x.side ≠ SIDE_FLAT ∨ 0 < x.posPnl) ∧
      (x.side = SIDE_FLAT ∨ x.side = SIDE_LONG ∨ x.side = SIDE_SHORT) ∧ (x.side = SIDE_FLAT ↔ x.rawBasis = 0) ∧
      (x.side ≠ SIDE_FLAT → (marketAt r.after x.market).status ≠ STATUS_RESOLVED) ∧
        x.cachedMm.toNat ≤ 2 ^ 57 ∧ x.cachedIm.toNat ≤ 2 ^ 57 := by
    intro x hx
    obtain ⟨a, b, c⟩ := each x hx
    have same := rules f a
    rw [same.1, same.2]
    exact ⟨(market_same f _ _).mpr a, b, c⟩
  by_cases e : p = r.pfl.key
  · subst e
    refine ⟨totals_after f, fun j hj z => ?_, ?_, fun x hx => ?_⟩
    · obtain ⟨others, kept, gone⟩ := f.places
      by_cases ne : j = i
      · subst ne
        by_cases g : l.posPnl = 0
        · exact gone g
        · rw [kept g] at z
          exact absurd z f.used
      · rw [others j hj ne] at z ⊢
        exact free j hj z
    · obtain ⟨others, kept, gone⟩ := f.places
      have back (j : Nat) (hj : j < 8) (h : (positionIn (r.after.acctOrEmpty r.pfl.key).data j).active ≠ 0) :
          (positionIn (r.c.acctOrEmpty r.pfl.key).data j).active ≠ 0 ∧
          (positionIn (r.after.acctOrEmpty r.pfl.key).data j).marketId =
            (positionIn (r.c.acctOrEmpty r.pfl.key).data j).marketId := by
        by_cases ne : j = i
        · subst ne
          have z : l.posPnl ≠ 0 := fun z => h (gone z ▸ rfl)
          rw [f.here, kept z]
          exact ⟨f.used, rfl⟩
        · rw [others j hj ne] at h ⊢
          exact ⟨h, rfl⟩
      unfold positions
      rw [List.Nodup, List.pairwise_map, List.pairwise_filter, List.pairwise_map, List.pairwise_iff_getElem]
      simp only [List.length_range, List.getElem_range, decide_eq_true_eq]
      intro a b ha hb lt aa ab same
      have xa := back a (by simpa using ha) aa
      have xb := back b (by simpa using hb) ab
      rw [xa.2, xb.2] at same
      exact Nat.ne_of_lt lt (one_place once ha hb xa.1 xb.1 same)
    · rcases ((money_free f).2.2 x).mp hx with ⟨hx, -⟩ | ⟨rfl, gain⟩
      · exact old x hx
      · have mine := old l f.member
        exact ⟨mine.1, mine.2.1, .inr gain, .inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩, fun n => absurd rfl n,
          Nat.zero_le _, Nat.zero_le _⟩
  · have same := other_portfolio f hp e
    simp only [positions, same] at old ⊢
    exact ⟨totals, free, once, old⟩

theorem held_cases (x : Mine) (n : Numbers) : (n.units.toNat ≤ n.contracts.toNat ∧ held x n = x.units.toNat) ∨
    held x n = x.units.toNat * n.contracts.toNat / n.units.toNat := by
  unfold held
  split
  · next c => exact .inl ⟨UInt64.le_iff_toNat_le.mp c, rfl⟩
  · exact .inr rfl

/-- The program's limits. -/
theorem limits_after (f : Facts r i l n') (q : Pubkey) (hq : MarketOf r.after r.pid r.dex q) :
    Limits (marketAt r.after q) := by
  have hq := (market_same f _ _).mp hq
  by_cases e : q = r.mkt.key
  · subst e
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a12, b1, b2, b3, b4, b5, b6, b7, b8, b9, -, b10, b11, keys⟩ := f.sane.2.2.1
      r.mkt.key hq
    change r.m.status = _ → r.m.oiLong = r.m.oiShort at a1
    change r.m.oiLong ≤ _ at a2
    change r.m.oiShort ≤ _ at a3
    change r.m.oiLong ≤ r.m.rawBasisLong at a4
    change r.m.oiShort ≤ r.m.rawBasisShort at a5
    change r.m.rawBasisLong ≤ _ at a6
    change r.m.rawBasisShort ≤ _ at a7
    change max r.m.oiLong.toNat r.m.oiShort.toNat * r.m.markPrice.toNat ≤ _ at a12
    have cl := f.closed
    have h1 := cl.contracts
    have h2 := cl.units
    have less : n'.contracts ≤ n'.units := by
      have whole : sideContracts l r.m ≤ sideUnits l r.m := by
        unfold sideContracts sideUnits
        split
        · exact a4
        · exact a5
      rw [UInt64.le_iff_toNat_le] at whole ⊢
      change _ + l.rawBasis.toNat = (sideUnits l r.m).toNat at h2
      change _ = (sideContracts l r.m).toNat at h1
      rcases held_cases (mineOf l r.m (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (136 + i * 96)))
        (numbersOf l r.m r.h) with ⟨c, e⟩ | e
      · rw [e] at h1
        change (sideUnits l r.m).toNat ≤ (sideContracts l r.m).toNat at c
        change _ + l.rawBasis.toNat = _ at h1
        omega
      · rw [e] at h1
        change _ + l.rawBasis.toNat * (sideContracts l r.m).toNat / (sideUnits l r.m).toNat = _ at h1
        have := side_after whole (show l.rawBasis.toNat ≤ (sideUnits l r.m).toNat by omega)
        omega
    have smaller : n'.contracts ≤ sideContracts l r.m := by
      rw [UInt64.le_iff_toNat_le]
      exact h1 ▸ Nat.le_add_right _ _
    have fewer : n'.units ≤ sideUnits l r.m := by
      rw [UInt64.le_iff_toNat_le]
      exact h2 ▸ Nat.le_add_right _ _
    have hasPrice : r.m.markPrice ≠ 0 := by
      have mine : l ∈ positions r.c r.pfl.key :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr f.small, f.here⟩, by simpa using f.used⟩
      have := SaneStep.priced f.sane f.ours mine
      rw [f.market] at this
      exact this
    have m := market_eq f
    unfold Limits
    rw [show marketAt r.after r.mkt.key = r.m' from rfl, m]
    -- in an active market both sides give up the same contracts, and neither is cut too far
    have both (s : r.m.status = STATUS_ACTIVE) : n'.contracts = n'.others ∧
        ShareKept n'.contracts.toNat n'.units.toNat ∧
        ShareKept n'.others.toNat (if l.side = SIDE_LONG then r.m.rawBasisShort else r.m.rawBasisLong).toNat := by
      have even : (numbersOf l r.m r.h).contracts = (numbersOf l r.m r.h).others := by
        have a1 := a1 s
        simp only [numbersOf, sideContracts]
        split
        · exact a1
        · exact a1.symm
      have h4 := cl.others
      have on : (mineOf l r.m (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (136 + i * 96))).windsDown = false := by
        change (r.m.status == STATUS_WINDDOWN) = false
        rw [s]
        decide
      rw [on, ite_eq_right Bool.false_ne_true, ← even] at h4
      have same : n'.contracts = n'.others := UInt64.toNat_inj.mp (by omega)
      refine ⟨same, ?_⟩
      rw [← same]
      have old := b11 s
      rcases f.reason with w | z | ⟨-, -, live⟩
      · rw [s] at w
        exact absurd w (by decide)
      · have z : held (mineOf l r.m (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (136 + i * 96)))
            (numbersOf l r.m r.h) = 0 := z
        rw [z, Nat.add_zero] at h1
        have unchanged : n'.contracts = sideContracts l r.m := UInt64.toNat_inj.mp h1
        have fewer_ := UInt64.le_iff_toNat_le.mp fewer
        have a1 := a1 s
        rw [unchanged]
        unfold sideContracts sideUnits at *
        by_cases d : l.side = SIDE_LONG
        · simp only [d, beq_self_eq_true, ↓reduceIte] at fewer_ ⊢
          exact ⟨old.1.fewer fewer_, a1 ▸ old.2⟩
        · simp only [d, beq_iff_eq, ↓reduceIte] at fewer_ ⊢
          exact ⟨old.2.fewer fewer_, a1 ▸ old.1⟩
      · have kept := shareKept_of_not_cut live
        have e1 : (sideContracts l r.m).toNat - contracts l r.m = n'.contracts.toNat := by
          change _ + contracts l r.m = (sideContracts l r.m).toNat at h1
          omega
        have e2 : (sideUnits l r.m).toNat - l.rawBasis.toNat = n'.units.toNat := by
          change _ + l.rawBasis.toNat = (sideUnits l r.m).toNat at h2
          omega
        rw [e1, e2] at kept
        exact kept
    have lessOther : n'.others ≤ (numbersOf l r.m r.h).others := by
      rw [UInt64.le_iff_toNat_le]
      exact cl.others ▸ Nat.le_add_right _ _
    have big := UInt64.le_iff_toNat_le.mp smaller
    have big' := UInt64.le_iff_toNat_le.mp lessOther
    by_cases s : l.side = SIDE_LONG
    · simp only [numbersOf, sideContracts, sideUnits, s, beq_self_eq_true, ↓reduceIte] at both smaller fewer big big' lessOther ⊢
      exact ⟨fun h => (both h).1, UInt64.le_trans smaller a2, UInt64.le_trans lessOther a3, less,
        UInt64.le_trans lessOther a5, UInt64.le_trans fewer a6, a7,
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) a12, b1, b2, b3,
        b4, b5, b6, b7, b8, b9, fun z => absurd z hasPrice, b10, fun h => (both h).2, keys⟩
    · simp only [numbersOf, sideContracts, sideUnits, s, beq_iff_eq, ↓reduceIte] at both smaller fewer big big' lessOther ⊢
      exact ⟨fun h => (both h).1.symm, UInt64.le_trans lessOther a2, UInt64.le_trans smaller a3,
        UInt64.le_trans lessOther a4, less, a6, UInt64.le_trans fewer a7,
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) a12, b1, b2, b3,
        b4, b5, b6, b7, b8, b9, fun z => absurd z hasPrice, b10, fun h => ⟨(both h).2.2, (both h).2.1⟩, keys⟩
  · rw [other_market f hq e]
    exact f.sane.2.2.1 q hq

theorem same_sol (f : Facts r i l n') : ∀ q ∈ [r.mkt.key, r.pfl.key],
    (r.after.acctOrEmpty q).lamports = (r.c.acctOrEmpty q).lamports := by
  intro q hq
  obtain ⟨_, -, -, market⟩ := f.marketData
  obtain ⟨_, -, -, portfolio⟩ := f.portfolioData
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [market]
  · rw [portfolio]

theorem rich_after (f : Facts r i l n') (q : Pubkey)
    (hq : MarketOf r.after r.pid r.dex q ∨ PortfolioOf r.after r.pid r.dex q) :
    (r.after.acctOrEmpty q).lamports ≠ 0 := by
  have old := f.sane.2.2.2 q (.inr (hq.imp (market_same f _ _).mp (portfolio_same f _ _).mp))
  by_cases e : q ∈ [r.mkt.key, r.pfl.key]
  · rw [same_sol f q e]
    exact old
  · rw [(same_records (pid := r.pid) (dex := r.dex) (f.others q e)).1]
    exact old

theorem sol_after (f : Facts r i l n') (q : Pubkey)
    (hq : q = r.dex ∧ DexOf r.after r.pid q ∨ MarketOf r.after r.pid r.dex q ∨ PortfolioOf r.after r.pid r.dex q) :
    (r.after.acctOrEmpty q).lamports ≠ 0 := by
  rcases hq with ⟨e, isDex⟩ | hq
  · have mkt : q ≠ r.mkt.key := ne_dex_size isDex ((market_same f _ _).mpr f.isMarket).2.1 (by decide)
    have pfl : q ≠ r.pfl.key := ne_dex_size isDex ((portfolio_same f _ _).mpr f.ours).2.1 (by decide)
    refine dex_rich (f.sane.2.2.2 q) e isDex ?_
    rw [f.others q (by simp [mkt, pfl])]
  exact rich_after f q hq

/-- Sentences 1 to 4. -/
theorem closesOnePosition : ClosesOnePosition := fun r done => by
  obtain ⟨i, l, n', f⟩ := facts r done
  have data := only_data r done.1
  exact ⟨⟨l, only_dead f, money_free f, others_keep f⟩, balanced f, (market_same f _ _).mpr f.isMarket,
    (portfolio_same f _ _).mpr f.ours, data.1, data.2, only r done.1, sums_after f, portfolios_after f,
    limits_after f, sol_after f⟩

end Percolator.Core.Proofs.ClearPosition
