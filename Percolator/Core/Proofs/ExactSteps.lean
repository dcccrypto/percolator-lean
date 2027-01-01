import Percolator.Core.Proofs.ExactCounts
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.ClearPositionSane

/-! # Ops 4, 5, 13, 14, 16, 17, 19, 22 and 26 keep `ExactCounts` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exact
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Resolve (Covered ResolveCall ClaimCall settled)

/-- What one account may do without changing a count. -/
structure Keeps (c c' : Chain) (pid dex k : Pubkey) : Prop where
  holder : PortfolioOf c pid dex k → positions c k ≠ [] →
    PortfolioOf c' pid dex k ∧ ∀ q, SameShares c c' k q
  noNew : PortfolioOf c' pid dex k → positions c' k ≠ [] → PortfolioOf c pid dex k ∧ positions c k ≠ []
  market : MarketOf c' pid dex k →
    let m := marketAt c k
    let m' := marketAt c' k
    (MarketOf c pid dex k ∧ m'.rawBasisLong = m.rawBasisLong ∧ m'.rawBasisShort = m.rawBasisShort ∧
      m'.activeLegs = m.activeLegs ∧ (m'.status = STATUS_RESOLVED → Covered m')) ∨
    (¬ MarketOf c pid dex k ∧ m'.rawBasisLong = 0 ∧ m'.rawBasisShort = 0 ∧ m'.activeLegs = 0 ∧
      m'.status ≠ STATUS_RESOLVED)

/-- Only the accounts in `keys` change, and none of them changes a count. -/
theorem of_accounts {c c' : Chain} {pid dex : Pubkey} (was : ExactCounts c pid dex) (sane : Sane c pid dex)
    (keys : List Pubkey) (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k)
    (each : ∀ k ∈ keys, Keeps c c' pid dex k) : ExactCounts c' pid dex := by
  have all : ∀ k, Keeps c c' pid dex k := by
    intro k
    by_cases mine : k ∈ keys
    · exact each k mine
    have eq := rest k mine
    have pfl : PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := by
      unfold PortfolioOf portfolioAt
      rw [eq]
    have pos : positions c' k = positions c k := by
      unfold positions
      rw [eq]
    have market : marketAt c' k = marketAt c k := by
      unfold marketAt
      rw [eq]
    refine ⟨fun is _ => ⟨pfl.mpr is, fun q f _ => by unfold share; rw [pos]⟩,
      fun is full => ⟨pfl.mp is, pos ▸ full⟩, fun is => .inl ?_⟩
    have old : MarketOf c pid dex k := by
      unfold MarketOf at is ⊢
      rwa [eq, market] at is
    exact ⟨old, by rw [market], by rw [market], by rw [market], fun r => market ▸ was.2 k old (market ▸ r)⟩
  exact of_shares was sane (fun p => (all p).holder) (fun p => (all p).noNew) (fun k => (all k).market)

/-- Neither record afterwards, and no portfolio with a position before. -/
theorem Keeps.gone {c c' : Chain} {pid dex k : Pubkey}
    (before : PortfolioOf c pid dex k → positions c k = [])
    (market : (c'.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat)
    (pfl : (c'.acctOrEmpty k).data.size ≠ Rec.Portfolio.accountSize.toNat) : Keeps c c' pid dex k :=
  ⟨fun is full => absurd (before is) full, fun is _ => absurd is.2.1 pfl, fun is => absurd is.2.1 market⟩

/-- Only lamports moved. -/
theorem Keeps.lamports {c c' : Chain} {pid dex k : Pubkey} (was : ExactCounts c pid dex) {n : UInt64}
    (eq : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := n }) : Keeps c c' pid dex k := by
  have data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by rw [eq]
  have owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by rw [eq]
  have pfl : PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := by
    unfold PortfolioOf portfolioAt
    rw [data, owner]
  have pos : positions c' k = positions c k := by
    unfold positions
    rw [data]
  have market : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  refine ⟨fun is _ => ⟨pfl.mpr is, fun q f _ => by unfold share; rw [pos]⟩,
    fun is full => ⟨pfl.mp is, pos ▸ full⟩, fun is => .inl ?_⟩
  have old : MarketOf c pid dex k := by
    unfold MarketOf at is ⊢
    rwa [data, owner, market] at is
  exact ⟨old, by rw [market], by rw [market], by rw [market], fun r => market ▸ was.2 k old (market ▸ r)⟩

/-- A market before and after, with the same DEX and counts. -/
theorem Keeps.sameCounts {c c' : Chain} {pid dex k : Pubkey}
    (owner : (c.acctOrEmpty k).owner = pid) (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Market.marker)
    (size' : (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (dex' : (marketAt c' k).dex = (marketAt c k).dex)
    (long : (marketAt c' k).rawBasisLong = (marketAt c k).rawBasisLong)
    (short : (marketAt c' k).rawBasisShort = (marketAt c k).rawBasisShort)
    (count : (marketAt c' k).activeLegs = (marketAt c k).activeLegs)
    (covered : MarketOf c pid dex k → (marketAt c' k).status = STATUS_RESOLVED → Covered (marketAt c' k)) :
    Keeps c c' pid dex k := by
  have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
  refine ⟨fun is => absurd (size.symm.trans is.2.1) apart, fun is => absurd (size'.symm.trans is.2.1) apart,
    fun is => .inl ?_⟩
  have old : MarketOf c pid dex k := ⟨owner, size, marker, dex' ▸ is.2.2.2⟩
  exact ⟨old, long, short, count, covered old⟩

/-- A portfolio before and after, with the same DEX and positions. -/
theorem Keeps.samePositions {c c' : Chain} {pid dex k : Pubkey}
    (owner : (c.acctOrEmpty k).owner = pid) (size : (c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Portfolio.marker)
    (owner' : (c'.acctOrEmpty k).owner = pid)
    (size' : (c'.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat)
    (marker' : byteArrayReadU32 (c'.acctOrEmpty k).data 0 = Rec.Portfolio.marker)
    (dex' : (portfolioAt c' k).dex = (portfolioAt c k).dex) (same : ∀ q, SameShares c c' k q)
    (full : positions c' k ≠ [] → positions c k ≠ []) : Keeps c c' pid dex k := by
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  refine ⟨fun is _ => ⟨⟨owner', size', marker', dex'.trans is.2.2.2⟩, same⟩,
    fun is has => ⟨⟨owner, size, marker, dex' ▸ is.2.2.2⟩, full has⟩,
    fun is => absurd (size'.symm.trans is.2.1) apart⟩

open Percolator.Core.Audit.Cranks in
theorem price_keeps (d : Price) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have old := (price_checks d ok).2.2.2.2.2.1
  obtain ⟨_, -, now, -, is, only⟩ := price_written d ok
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  have before : marketAt d.c d.mkt.key = d.mkt.before := rfl
  refine of_accounts was sane [d.mkt.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  refine .sameCounts old.2.1 old.2.2.1 old.2.2.2 is.2.2.1 ?_ ?_ ?_ ?_ fun isM resolved => ?_
  all_goals rw [eq, now]
  all_goals try rfl
  rw [eq, now] at resolved
  exact was.2 _ isM resolved

open Percolator.Core.Audit.Cranks in
theorem windDown_keeps (d : WindDown) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have old := ((windDown_works d).mp ok).2.2.2.1
  obtain ⟨now, -, is, only⟩ := windDown_effect d ok
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  refine of_accounts was sane [d.mkt.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  refine .sameCounts old.2.1 old.2.2.1 old.2.2.2 is.2.2.1 ?_ ?_ ?_ ?_ fun _ resolved => ?_
  all_goals rw [eq, now] at *
  all_goals try rfl
  exact absurd resolved (by change STATUS_WINDDOWN ≠ STATUS_RESOLVED; decide)

open Percolator.Core.Audit.Cranks in
theorem newPfl_keeps (d : NewPfl) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, unused, -⟩ := (init_works d).mp ok
  obtain ⟨-, empty, record, -, only⟩ := init_effect d ok
  refine of_accounts was sane [d.pfl.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  have none : positions d.after d.pfl.key = [] := by
    unfold positions
    refine List.filter_eq_nil_iff.mpr fun l has => ?_
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
    have zero : positionIn (d.after.acctOrEmpty d.pfl.key).data j = noPosition :=
      empty j (List.mem_range.mp within)
    rw [zero]
    decide
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  refine ⟨fun is => absurd (is.2.2.1.symm.trans unused) (by decide), fun _ full => absurd none full,
    fun is => absurd (record.2.2.1.symm.trans is.2.1) apart⟩

open Percolator.Core.Audit.OwnerOps in
theorem matcher_keeps (d : Matcher) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have old := (matcher_onlyIf d ok).2.2.2.2.2.1
  obtain ⟨now, places, -, is, only⟩ := matcher_effect d ok
  refine of_accounts was sane [d.pfl.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  have each : ∀ j < 8, positionIn (d.after.acctOrEmpty d.pfl.key).data j =
      positionIn (d.c.acctOrEmpty d.pfl.key).data j := fun j within => places j within
  have same : positions d.after d.pfl.key = positions d.c d.pfl.key := by
    unfold positions
    exact congrArg _ (List.map_congr_left fun j within => each j (List.mem_range.mp within))
  have shares : ∀ q, SameShares d.c d.after d.pfl.key q := fun q f _ => by
    unfold share
    rw [same]
  have full : positions d.after d.pfl.key ≠ [] → positions d.c d.pfl.key ≠ [] := fun has => same ▸ has
  have dex' : (portfolioAt d.after d.pfl.key).dex = (portfolioAt d.c d.pfl.key).dex := by
    change d.pfl.after.dex = d.pfl.before.dex
    rw [now]
  exact .samePositions old.2.1 old.2.2.1 old.2.2.2 is.2.1 is.2.2.1 is.2.2.2 dex' shares full

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_keeps (d : ClosePfl) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, free, -⟩ := portfolio_onlyIf d ok
  obtain ⟨closed, paid, -, only⟩ := portfolio_closed d ok
  refine of_accounts was sane [d.pfl.key, d.owner.key] (fun k out => d.after_of_onlyChanges ok only out)
    fun k m => ?_
  rcases List.mem_cons.mp m with rfl | m
  · have size := (gone d ok _ closed.2.1 closed.2.2).1
    refine .gone (fun _ => ?_) (fun h => absurd (size.symm.trans h) (by decide))
      (fun h => absurd (size.symm.trans h) (by decide))
    unfold positions
    refine List.filter_eq_nil_iff.mpr fun l has => ?_
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
    have zero : (positionIn (d.c.acctOrEmpty d.pfl.key).data j).active = 0 := free j (List.mem_range.mp within)
    simpa using zero
  obtain rfl := List.mem_singleton.mp m
  exact .lamports was paid

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_keeps (d : CloseMkt) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have old := (market_onlyIf d ok).2.2.2.2.2.1
  obtain ⟨closed, paid, -, only⟩ := market_closed d ok
  refine of_accounts was sane [d.mkt.key, d.dest.key] (fun k out => d.after_of_onlyChanges ok only out)
    fun k m => ?_
  rcases List.mem_cons.mp m with rfl | m
  · have size := (gone d ok _ closed.2.1 closed.2.2).1
    refine .gone (fun is => ?_) (fun h => absurd (size.symm.trans h) (by decide))
      (fun h => absurd (size.symm.trans h) (by decide))
    have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
    exact absurd (old.2.2.1.symm.trans is.2.1) apart
  obtain rfl := List.mem_singleton.mp m
  exact .lamports was paid

open Percolator.Core.Audit.Resolve in
theorem resolve_keeps (d : ResolveCall) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have allowed := resolve_onlyIf d ok
  have old := allowed.2.2.2.1
  obtain ⟨now, -, is, only⟩ := resolve_effect d ok
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  refine of_accounts was sane [d.mkt.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  have moved : d.mkt.after.dex = d.mkt.before.dex ∧ d.mkt.after.rawBasisLong = d.mkt.before.rawBasisLong ∧
      d.mkt.after.rawBasisShort = d.mkt.before.rawBasisShort ∧
      d.mkt.after.activeLegs = d.mkt.before.activeLegs := by
    rw [now]
    unfold settled handOn ResolveCall.resolved
    split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  exact .sameCounts old.2.1 old.2.2.1 old.2.2.2 is.2.2.1 moved.1 moved.2.1 moved.2.2.1 moved.2.2.2
    fun _ _ => resolve_covers d ok

/-- A position that is flat and empty, or an empty place, adds nothing. -/
private theorem adds_nothing {f : Rec.Leg → Nat}
    (listed : f ∈ [units SIDE_LONG, units SIDE_SHORT, fun l => if l.side = SIDE_FLAT then 0 else 1])
    {l : Rec.Leg} (flat : l.side = SIDE_FLAT) : f l = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  have long : SIDE_FLAT ≠ SIDE_LONG := by decide
  have short : SIDE_FLAT ≠ SIDE_SHORT := by decide
  rcases listed with rfl | rfl | rfl <;> simp [units, flat, long, short]

/-- A share, place by place. -/
theorem share_places (c : Chain) (p k : Pubkey) (f : Rec.Leg → Nat) : share c p k f =
    ((List.range 8).map fun j =>
      let l := positionIn (c.acctOrEmpty p).data j
      if l.active ≠ 0 ∧ l.market = k then f l else 0).sum := by
  unfold share positions
  induction List.range 8 with
  | nil => rfl
  | cons j js ih =>
    by_cases used : (positionIn (c.acctOrEmpty p).data j).active ≠ 0 <;>
      by_cases here : (positionIn (c.acctOrEmpty p).data j).market = k <;>
      simp_all

open Percolator.Core.Audit.Resolve in
theorem claim_keeps (d : ClaimCall) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex)
    (was : ExactCounts d.c d.pid dex) : ExactCounts d.after d.pid dex := by
  have allowed := claim_onlyIf d ok
  obtain ⟨-, -, -, -, -, oldM, oldP, -, resolved, -, used, -, flat, -⟩ := allowed
  obtain ⟨pflNow, mktNow, taken, others, -, -, mktRec, pflRec, only⟩ := claim_effect d ok
  refine of_accounts was sane [d.mkt.key, d.pfl.key] (fun k out => d.after_of_onlyChanges ok only out)
    fun k m => ?_
  rcases List.mem_cons.mp m with rfl | m
  · have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
    have moved : d.mkt.after.dex = d.mkt.before.dex ∧ d.mkt.after.rawBasisLong = d.mkt.before.rawBasisLong ∧
        d.mkt.after.rawBasisShort = d.mkt.before.rawBasisShort ∧
        d.mkt.after.activeLegs = d.mkt.before.activeLegs := by
      rw [mktNow]
      unfold settled handOn ClaimCall.paid
      split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl⟩
    exact .sameCounts oldM.2.1 oldM.2.2.1 oldM.2.2.2 mktRec.2.2.1 moved.1 moved.2.1 moved.2.2.1 moved.2.2.2
      fun isM _ => claim_keepsCovered d ok (was.2 _ isM resolved)
  obtain rfl := List.mem_singleton.mp m
  have shares : ∀ q, SameShares d.c d.after d.pfl.key q := by
    intro q f listed
    rw [share_places, share_places]
    refine congrArg List.sum (List.map_congr_left fun j within => ?_)
    by_cases mine : j = d.index
    · subst mine
      have now : positionIn (d.after.acctOrEmpty d.pfl.key).data d.index = noPosition := taken
      have before : positionIn (d.c.acctOrEmpty d.pfl.key).data d.index = d.leg := rfl
      have zero : noPosition.active = 0 := by decide
      simp only [now, before, zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte, adds_nothing listed flat,
        ite_self]
    · have same : positionIn (d.after.acctOrEmpty d.pfl.key).data j =
          positionIn (d.c.acctOrEmpty d.pfl.key).data j := others j (List.mem_range.mp within) mine
      rw [same]
  refine .samePositions oldP.2.1 oldP.2.2.1 oldP.2.2.2 pflRec.2.1 pflRec.2.2.1 pflRec.2.2.2 ?_ shares
    fun _ has => ?_
  · change d.pfl.after.dex = d.pfl.before.dex
    rw [pflNow]
  · have member : d.leg ∈ positions d.c d.pfl.key := by
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d.index, List.mem_range.mpr ?_, rfl⟩, by simpa using used⟩
      exact (claim_onlyIf d ok).2.2.2.2.2.2.2.2.2.1
    rw [has] at member
    exact List.not_mem_nil member

/-- One portfolio of the list changes what it holds. -/
theorem heldIn_moved {c c' : Chain} {p q : Pubkey} {g : Rec.Leg → Nat} :
    ∀ {ps : List Pubkey}, ps.Nodup → p ∈ ps → (∀ x ∈ ps, x ≠ p → share c' x q g = share c x q g) →
      heldIn c' ps q g + share c p q g = heldIn c ps q g + share c' p q g := by
  intro ps
  induction ps with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | cons x xs ih =>
    intro once member others
    have cons (d : Chain) : heldIn d (x :: xs) q g = share d x q g + heldIn d xs q g := rfl
    rw [cons, cons]
    obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
    by_cases e : x = p
    · subst e
      have rest : heldIn c' xs q g = heldIn c xs q g := congrArg List.sum (List.map_congr_left fun y m =>
        others y (List.mem_cons_of_mem _ m) fun h => fresh (h ▸ m))
      omega
    · have here := others x (List.mem_cons_self ..) e
      have rest := ih once ((List.mem_cons.mp member).resolve_left (Ne.symm e))
        fun y m => others y (List.mem_cons_of_mem _ m)
      omega

open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.ClearPosition in
theorem clear_keeps (r : Call) (h : r.Happened) (was : ExactCounts r.c r.pid r.dex) :
    ExactCounts r.after r.pid r.dex := by
  obtain ⟨i, l, n', f⟩ := facts r h
  obtain ⟨⟨ps, once, are, all, counted⟩, covered⟩ := was
  have member := f.member
  have mine : positions r.c r.pfl.key ≠ [] := List.ne_nil_of_mem member
  have held : ∀ p ∈ ps.filter (fun p => !(positions r.c p).isEmpty), p ∈ ps ∧ positions r.c p ≠ [] := by
    intro p m
    obtain ⟨mem, full⟩ := List.mem_filter.mp m
    exact ⟨mem, by simpa using full⟩
  have listed : r.pfl.key ∈ ps.filter fun p => !(positions r.c p).isEmpty :=
    List.mem_filter.mpr ⟨all _ f.ours mine, by simpa using mine⟩
  have rest : ∀ p, PortfolioOf r.c r.pid r.dex p → p ≠ r.pfl.key → positions r.after p = positions r.c p :=
    fun p is ne => by
      unfold positions
      rw [other_portfolio f is ne]
  have others : ∀ q, ∀ g : Rec.Leg → Nat, ∀ p ∈ ps.filter (fun p => !(positions r.c p).isEmpty), p ≠ r.pfl.key →
      share r.after p q g = share r.c p q g := fun q g p m ne => by
    unfold share
    rw [rest p (are p (held p m).1) ne]
  have sum (q : Pubkey) (g : Rec.Leg → Nat) := heldIn_moved (c := r.c) (c' := r.after) (q := q) (g := g)
    (once.filter _) listed (others q g)
  simp only [heldIn_filter] at sum
  have side : ∀ q, MarketOf r.c r.pid r.dex q → q ≠ r.mkt.key → r.after.acctOrEmpty q = r.c.acctOrEmpty q := by
    intro q is ne
    have notPfl : q ≠ r.pfl.key := fun e => by
      have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
      exact apart (is.2.1.symm.trans (e ▸ f.ours).2.1)
    exact f.others q (by simp [ne, notPfl])
  have status : (marketAt r.after r.mkt.key).status ≠ STATUS_RESOLVED := by
    have same : r.m'.status = r.m.status := (market_keeps f).2.2.1
    change r.m'.status ≠ STATUS_RESOLVED
    rw [same]
    rcases f.status with h | h <;> rw [h] <;> decide
  refine ⟨⟨ps.filter fun p => !(positions r.c p).isEmpty, once.filter _, fun p m => ?_, fun p is full => ?_,
    fun q is => ?_⟩, fun q is resolved => ?_⟩
  · exact (portfolio_same f _ _).mpr (are p (held p m).1)
  · have before := (portfolio_same f _ _).mp is
    by_cases e : p = r.pfl.key
    · exact e ▸ listed
    rw [rest p before e] at full
    exact List.mem_filter.mpr ⟨all p before full, by simpa using full⟩
  · have before := (market_same f _ _).mp is
    have old := counted q before
    unfold Counted at old ⊢
    obtain ⟨oldL, oldS, oldN⟩ := old
    have long := sum q (units SIDE_LONG)
    have short := sum q (units SIDE_SHORT)
    have count := sum q (fun l => if l.side = SIDE_FLAT then 0 else 1)
    by_cases e : q = r.mkt.key
    · subst e
      have t := others_keep f
      unfold OthersKeepTheirs at t
      obtain ⟨-, legs, sides⟩ := t
      have oL : share r.after r.pfl.key r.mkt.key _ + _ = share r.c r.pfl.key r.mkt.key _ + _ :=
        own_here f (units SIDE_LONG)
      have oS : share r.after r.pfl.key r.mkt.key _ + _ = share r.c r.pfl.key r.mkt.key _ + _ :=
        own_here f (units SIDE_SHORT)
      have oN : share r.after r.pfl.key r.mkt.key _ + _ = share r.c r.pfl.key r.mkt.key _ + _ :=
        own_here f (fun l => if l.side = SIDE_FLAT then 0 else 1)
      have zL : stays l (units SIDE_LONG) = 0 := by
        unfold stays units
        split <;> rfl
      have zS : stays l (units SIDE_SHORT) = 0 := by
        unfold stays units
        split <;> rfl
      have zN : stays l (fun l => if l.side = SIDE_FLAT then 0 else 1) = 0 := by
        unfold stays
        split <;> rfl
      rw [zL] at oL
      rw [zS] at oS
      rw [zN, ite_eq_right f.open_] at oN
      change _ = r.m.rawBasisLong.toNat at oldL
      change _ = r.m.rawBasisShort.toNat at oldS
      change _ = r.m.activeLegs.toNat at oldN
      change _ = r.m'.rawBasisLong.toNat ∧ _ = r.m'.rawBasisShort.toNat ∧ _ = r.m'.activeLegs.toNat
      refine ⟨?_, ?_, by omega⟩
      · by_cases s : l.side = SIDE_LONG
        · simp only [s, ↓reduceIte] at sides
          simp only [units, s, ↓reduceIte] at oL long ⊢
          have := sides.2.1
          omega
        · simp only [s, ↓reduceIte] at sides
          simp only [units, s, ↓reduceIte] at oL long ⊢
          rw [sides.2.2.2]
          omega
      · by_cases s : l.side = SIDE_LONG
        · have n : l.side ≠ SIDE_SHORT := by
            rw [s]
            decide
          simp only [s, ↓reduceIte] at sides
          simp only [units, n, ↓reduceIte] at oS short ⊢
          rw [sides.2.2.2]
          omega
        · have n : l.side = SIDE_SHORT :=
            (((f.sane.2.1 r.pfl.key f.ours).2.2.2 l member).2.2.2.1.resolve_left f.open_).resolve_left s
          simp only [s, ↓reduceIte] at sides
          simp only [units, n, ↓reduceIte] at oS short ⊢
          have := sides.2.1
          omega
    · have same : marketAt r.after q = marketAt r.c q := by
        unfold marketAt
        rw [side q before e]
      have mineSame (g : Rec.Leg → Nat) : share r.after r.pfl.key q g = share r.c r.pfl.key q g :=
        own_elsewhere f e g
      rw [mineSame] at long short count
      rw [same]
      exact ⟨by omega, by omega, by omega⟩
  · have before := (market_same f _ _).mp is
    by_cases e : q = r.mkt.key
    · exact absurd resolved (e ▸ status)
    have same : marketAt r.after q = marketAt r.c q := by
      unfold marketAt
      rw [side q before e]
    rw [same] at resolved ⊢
    exact covered q before resolved

end Percolator.Core.Proofs.Exact
