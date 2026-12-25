import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.PortfolioWorkable
import Percolator.Core.Proofs.PortfolioMoney
import Percolator.Core.Proofs.PortfolioThen
import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.InitDex

/-!
# Headline 1a: what is covered is not broke

`Stays c c' p`: every live position of `p` is there afterwards. Refresh and mode 0 give it to whoever is covered at the
current prices with no gain waiting (`portfolio_stays`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Covered

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline (booked sided NoGainWaits marginNow worthNow money result)
open Percolator.Core.Proofs.Never

/-- Every live position of `p` is there afterwards, on the same side, with the same units. -/
def Stays (c c' : Chain) (p : Pubkey) : Prop :=
  ∀ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE → contracts l (marketAt c l.market) ≠ 0 →
    ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

/-- What one attempt shows about every portfolio without a matcher whose owner did not sign. -/
def Keeps {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
    (portfolioAt d.c p).owner ∉ d.sg ∧ (portfolioAt d.c p).matcherCtx = Pubkey.zero →
    NoGainWaits d.c p → (marginNow d.c p : Int) ≤ worthNow d.c p → Stays d.c d.after p

def CoveredStep (op : UInt8) : Prop := ∃ run : Ptr → SolanaM Unit,
  Attempt.Routes Percolator.Core.program op run ∧ ∀ d : Attempt run op 0, d.ok → Keeps d

/-- The same, except for a position that is alone under its floor. Only clearing needs the exception. -/
def StaysBut (c c' : Chain) (p : Pubkey) : Prop :=
  ∀ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE → contracts l (marketAt c l.market) ≠ 0 →
    ¬ Headline.AloneUnderFloor c p l →
    ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

def CoveredBut (op : UInt8) : Prop := ∃ run : Ptr → SolanaM Unit,
  Attempt.Routes Percolator.Core.program op run ∧ ∀ d : Attempt run op 0, d.ok →
    ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      (portfolioAt d.c p).owner ∉ d.sg ∧ (portfolioAt d.c p).matcherCtx = Pubkey.zero →
      NoGainWaits d.c p → (marginNow d.c p : Int) ≤ worthNow d.c p → StaysBut d.c d.after p

theorem CoveredStep.but {op : UInt8} (all : CoveredStep op) : CoveredBut op := by
  obtain ⟨run, routes, each⟩ := all
  exact ⟨run, routes, fun d ok dex p sane is alone free covered l listed active live _ =>
    each d ok dex p sane is alone free covered l listed active live⟩

theorem Stays.same {c c' : Chain} {p : Pubkey} (same : positions c' p = positions c p) : Stays c c' p :=
  fun l mem _ _ => ⟨l, by rw [same]; exact (List.mem_filter.mp mem).1, rfl, rfl, rfl⟩

theorem Stays.data {c c' : Chain} {p : Pubkey} (same : (c'.acctOrEmpty p).data = (c.acctOrEmpty p).data) :
    Stays c c' p := .same (by unfold positions; rw [same])

theorem Stays.account {c c' : Chain} {p : Pubkey} (same : c'.acctOrEmpty p = c.acctOrEmpty p) : Stays c c' p :=
  .same (by unfold positions; rw [same])

theorem Stays.places {c c' : Chain} {p : Pubkey} (places : ∀ j < 8,
    positionIn (c'.acctOrEmpty p).data j = positionIn (c.acctOrEmpty p).data j) : Stays c c' p :=
  .same (by
    unfold positions
    exact congrArg _ (List.map_congr_left fun j within => places j (List.mem_range.mp within)))

/-- An account that the call does not list, or one of the listed ones. -/
theorem of_keys {c c' : Chain} {p : Pubkey} (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : p ∈ keys → Stays c c' p) : Stays c c' p := by
  by_cases mine : p ∈ keys
  · exact each mine
  · exact .account (rest p mine)

theorem positions_empty {c : Chain} {p : Pubkey} (empty : (c.acctOrEmpty p).data.size = 0) : positions c p = [] := by
  unfold positions
  rw [ByteArray.size_eq_zero_iff.mp empty]
  decide

/-- A portfolio is no account of another size. -/
theorem not_size {c : Chain} {pid dex p k : Pubkey} {n : Nat} (was : PortfolioOf c pid dex p)
    (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Portfolio.accountSize.toNat) : p ≠ k := fun same =>
  other (size.symm.trans (same ▸ was.2.1))

/-- Nor one without the portfolio's marker. -/
theorem not_blank {c : Chain} {pid dex p k : Pubkey} (was : PortfolioOf c pid dex p)
    (marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 ≠ Rec.Portfolio.marker) : p ≠ k := fun same =>
  marker (same ▸ was.2.2.1)

theorem sizes : (165 : Nat) ≠ Rec.Portfolio.accountSize.toNat ∧
    Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat ∧
    Rec.Dex.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide

/-! ### Refresh and mode 0: what is covered is not broke -/

section Portfolio
open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane
open Percolator.Core.Audit.PortfolioText.Call (sum)

/-- One summand is not among those that a filter which drops it keeps. -/
private theorem with_one {α : Type} (f : α → Nat) (p : α → Bool) {x : α} (out : p x = false) :
    ∀ {L : List α}, x ∈ L → f x + ((L.filter p).map f).sum ≤ (L.map f).sum
  | a :: L, m => by
    have below : ∀ M : List α, ((M.filter p).map f).sum ≤ (M.map f).sum := fun M => by
      induction M with
      | nil => exact Nat.le_refl _
      | cons b M ih =>
        rw [List.filter_cons]
        split <;> simp only [List.map_cons, List.sum_cons] <;> omega
    rcases List.mem_cons.mp m with rfl | m
    · rw [List.filter_cons, out]
      have := below L
      simp only [Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
      omega
    · have := with_one f p out m
      rw [List.filter_cons]
      split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- What the program checked of the accounts, from a successful run alone. -/
private theorem checked {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok) :
    PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
    ∀ a ∈ r.markets, MarketOf r.c r.pid r.dex.key a.key := by
  rcases which with h | h
  · cases h
    obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts Impl.PortfolioProgram.refresh.wellFormed r
      (Proofs.PortfolioRan.refresh_ran ok)
    exact ⟨f.pfl, fun a m => (f.market a m).1⟩
  · cases h
    obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts Impl.PortfolioProgram.closeBroken.wellFormed r
      (Proofs.PortfolioRan.close_ran ok)
    exact ⟨f.pfl, fun a m => (f.market a m).1⟩

theorem one_of {L : List Rec.Leg} (nodup : (L.map (·.marketId)).Nodup) {a b : Rec.Leg} (ha : a ∈ L)
    (hb : b ∈ L) (same : a.marketId = b.marketId) : a = b := by
  induction L with
  | nil => cases ha
  | cons x L ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, hb', same.symm⟩) nodup.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', same⟩) nodup.1
    · exact ih nodup.2 ha' hb'

/-- With no gain waiting, every gain is paid. -/
private theorem all_paid {op : UInt8} (r : PortfolioText.Call op) {l : Rec.Leg} (member : l ∈ r.mine)
    (held : l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat) (free : NoGainWaits r.c r.portfolio.key) :
    r.paid l = r.gain l := by
  have same : booked r.c l = (l.posPnl.toNat : Int) + r.result l := rfl
  unfold PortfolioText.Call.paid
  by_cases gain : r.gain l = 0
  · rw [gain]
    exact ite_self 0
  have positive : 0 < booked r.c l := by
    unfold PortfolioText.Call.gain at gain
    omega
  have can := free l member positive
  have bounded : (r.m l).totalPosPnl.toNat - l.posPnl.toNat + r.gain l < 2 ^ 64 := by
    have top : r.result l ≤ (most - max (r.m l).totalPosPnl.toNat l.posPnl.toNat : Nat) ∨ r.result l ≤ 0 := by
      unfold PortfolioText.Call.result resultOf
      split
      · exact .inr (Int.le_refl _)
      · dsimp only
        omega
    have small := (r.m l).totalPosPnl.toNat_lt
    have big : most = 2 ^ 64 - 1 := rfl
    unfold PortfolioText.Call.gain
    omega
  have value : (booked r.c l).toNat = r.gain l := by
    rw [same]
    rfl
  obtain ⟨active, enough⟩ := can
  refine ite_eq_left ⟨active, ?_⟩
  change (UInt64.ofNat ((r.m l).totalPosPnl.toNat - l.posPnl.toNat + (booked r.c l).toNat)).toNat ≤
    funds (r.m l) at enough
  rwa [value, UInt64.toNat_ofNat_of_lt' bounded] at enough

private theorem legs_sum {op : UInt8} (r : PortfolioText.Call op) : ∀ (L : List Rec.Leg),
    (∀ l ∈ L, r.paid l = r.gain l) →
    ((L.map fun l => r.left l - r.kept l + r.paid l).sum : Int) + (L.map r.kept).sum =
      (L.map (·.lockedMm.toNat)).sum + (L.map (booked r.c)).sum + (L.map r.debt).sum
  | [], _ => rfl
  | l :: L, paid => by
    have rest := legs_sum r L fun x m => paid x (List.mem_cons_of_mem _ m)
    have one := paid l List.mem_cons_self
    have same : booked r.c l = (l.posPnl.toNat : Int) + r.result l := rfl
    have leg : ((r.left l - r.kept l + r.paid l : Nat) : Int) + r.kept l =
        l.lockedMm.toNat + booked r.c l + r.debt l := by
      have small : r.kept l ≤ r.left l := Nat.min_le_left _ _
      rw [one, same]
      unfold PortfolioText.Call.debt PortfolioText.Call.gain
      unfold PortfolioText.Call.left PortfolioText.Call.loss at small ⊢
      omega
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sided_margin (c : Chain) (L : List Rec.Leg)
    (flat : ∀ l ∈ L, l.side = SIDE_FLAT → mm l (marketAt c l.market) = 0) :
    (L.map fun l => mm l (marketAt c l.market)).sum =
      ((L.filter (·.side ≠ SIDE_FLAT)).map fun l => mm l (marketAt c l.market)).sum := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have rest := ih fun x m => flat x (List.mem_cons_of_mem _ m)
    rw [List.filter_cons]
    by_cases f : l.side = SIDE_FLAT
    · simp only [f, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, List.map_cons,
        List.sum_cons]
      rw [flat l List.mem_cons_self f, rest, Nat.zero_add]
    · simp only [f, ne_eq, not_false_eq_true, decide_true, ite_true, List.map_cons, List.sum_cons, rest]

/-- **Covered and no gain waiting: no position is broke.** -/
theorem not_broke {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (free : NoGainWaits r.c r.portfolio.key)
    (covered : (marginNow r.c r.portfolio.key : Int) ≤ worthNow r.c r.portfolio.key) {l : Rec.Leg}
    (member : l ∈ r.mine) : ¬ r.Broke l := by
  have isP := (checked r which h.1).1
  have held : ∀ x ∈ r.mine, x.posPnl.toNat ≤ (r.m x).totalPosPnl.toNat := by
    intro x m
    have is := ((h.2.2.1 _ isP).2.2.2 x m).1
    have sum := (h.2.1 [r.portfolio.key] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      (fun p listed => (List.mem_singleton.mp listed) ▸ isP) x.market is).2.2.1
    refine Nat.le_trans ?_ sum
    simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact Proofs.PortfolioMoney.le_sum (f := fun x : Rec.Leg => x.posPnl.toNat) (List.mem_filter.mpr ⟨m, by simp⟩)
  have paid : ∀ x ∈ r.mine, r.paid x = r.gain x := fun x m => all_paid r m (held x m) free
  have flat : ∀ x ∈ r.mine, x.side = SIDE_FLAT → mm x (marketAt r.c x.market) = 0 := by
    intro x m f
    exact Proofs.PortfolioThen.flat_mm (((h.2.2.1 _ isP).2.2.2 x m).2.2.2.2.1.mp f) _
  have locks : r.h.totalLockedMm.toNat = (r.mine.map (·.lockedMm.toNat)).sum := by
    have exact_ := (h.2.2.1 _ isP).1.1
    rw [Proofs.PortfolioThen.active_sum] at exact_
    exact exact_
  have margins : marginNow r.c r.portfolio.key = (r.mine.map fun x => mm x (marketAt r.c x.market)).sum :=
    (sided_margin r.c r.mine flat).symm
  have kept : (r.mine.map r.kept).sum ≤ (r.mine.map fun x => mm x (marketAt r.c x.market)).sum :=
    Proofs.PortfolioWorkable.sum_le _ fun x _ => Nat.min_le_right _ _
  have total := legs_sum r r.mine paid
  have worth : worthNow r.c r.portfolio.key =
      (r.h.capital.toNat : Int) + r.h.totalLockedMm.toNat + (r.mine.map (booked r.c)).sum := by
    change ((r.h.capital.toNat + r.h.totalLockedMm.toNat : Nat) : Int) + _ = _
    push_cast
    rfl
  have enough : sum r.debt r.mine ≤ r.free := by
    unfold PortfolioText.Call.free PortfolioText.Call.sum
    omega
  have one := with_one r.debt (fun x => decide (x.marketId < l.marketId)) (x := l)
    (decide_eq_false (UInt64.lt_irrefl _)) member
  unfold PortfolioText.Call.Broke PortfolioText.Call.missing
  unfold PortfolioText.Call.sum at enough ⊢
  unfold PortfolioText.Call.older
  omega

theorem portfolio_stays {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    {dex p : Pubkey} (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p) (free : NoGainWaits r.c p)
    (covered : (marginNow r.c p : Int) ≤ worthNow r.c p) : Stays r.c r.after p := by
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  by_cases mine : p = r.portfolio.key
  · have own := (checked r which ok).1
    have here : dex = r.dex.key := by
      rw [mine] at is
      exact is.2.2.2.symm.trans own.2.2.2
    subst mine here
    have h : r.Happened := ⟨ok, sane⟩
    intro l listed _ _
    obtain ⟨member, side⟩ := List.mem_filter.mp listed
    have stays := (Proofs.PortfolioThen.positionsStay r which h).1 l member
      (not_broke r which h free covered member)
    obtain ⟨l', now, eq⟩ := stays.2 fun done => by
      simp only [done.1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true] at side
    refine ⟨l', now, ?_, ?_, ?_⟩ <;> rw [eq]
  · refine of_keys (r.portfolio.key :: r.markets.map (·.key))
      (fun k out => r.after_of_onlyChanges ok only out) fun m => ?_
    rcases List.mem_cons.mp m with first | listed
    · exact absurd first mine
    obtain ⟨market, member, key⟩ := List.mem_map.mp listed
    exact absurd key.symm (not_size is ((checked r which ok).2 market member).2.1 sizes.2.1)

end Portfolio

end Percolator.Core.Proofs.Covered
