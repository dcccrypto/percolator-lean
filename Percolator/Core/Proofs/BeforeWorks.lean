import Percolator.Core.Proofs.CheckedCall
import Percolator.Core.Proofs.TradeFirstPass
import Percolator.Core.Proofs.TradeLooks
import Percolator.Core.Proofs.MarginBound
import Percolator.Core.Proofs.PortfolioLegs
import Percolator.Core.Proofs.TradeCalls

/-!
# When the first pass succeeds

For Op 11, Op 15 and Op 23, the other direction of `TradeBefore.before_ok`. `before_works`: if the named and the passed
accounts are admitted, every record is in a passed market and `look` succeeds in each, then the first pass succeeds.
`listed_of`, `fine_held` and `look_credit` give the records and the up to date checks from `Sane`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.BeforeWorks

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (share)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.TradeRecords (marketAsk upToDate creditOf)
open Percolator.Core.Proofs.TradeDone (positionOf termsOf bookOf)
open Percolator.Core.Proofs.TradeFolds (Trade idAt)
open Percolator.Core.Proofs.TradeFirstPass (IsLook creditIn look_one seen idOf_eq)
open Percolator.Core.Proofs.TradeRows (Good held)
open Percolator.Core.Proofs.CheckedCall (Listed)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)

variable {n : Nat} {len : UInt64} {la : Nat} {L A γ o : Type} {h : Trade n len la L A γ o} {a b : Fin n} {both : Bool}

/-! ### The records -/

theorem good_of {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    Good (c.acctOrEmpty p).data := by
  obtain ⟨-, free, once, -⟩ := sane.2.1 p is
  refine ⟨is.2.1, free, fun i hi j hj ui uj same => ?_⟩
  have sub : positions c p = ((List.range 8).filter
      (fun j => decide ((positionIn (c.acctOrEmpty p).data j).active ≠ 0))).map
      (positionIn (c.acctOrEmpty p).data) := by
    unfold positions
    rw [List.filter_map]
    rfl
  rw [sub, List.map_map] at once
  have mem (k : Nat) (hk : k < 8) (u : (positionIn (c.acctOrEmpty p).data k).active ≠ 0) :
      k ∈ (List.range 8).filter (fun j => decide ((positionIn (c.acctOrEmpty p).data j).active ≠ 0)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true u⟩
  obtain ⟨x, hx, ex⟩ := List.mem_iff_getElem.mp (mem i hi ui)
  obtain ⟨y, hy, ey⟩ := List.mem_iff_getElem.mp (mem j hj uj)
  have : x = y := (List.Nodup.getElem_inj once (hi := by simpa using hx) (hj := by simpa using hy)).mp (by
    simp only [List.getElem_map, Function.comp, ex, ey, same])
  subst this
  exact ex.symm.trans ey

/-- A used record of a table is one of the positions. -/
theorem mem_positions {c : Chain} {p : Pubkey} {j : Nat} (lt : j < 8)
    (used : (positionIn (c.acctOrEmpty p).data j).active ≠ 0) :
    positionIn (c.acctOrEmpty p).data j ∈ positions c p :=
  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr lt, rfl⟩, decide_eq_true used⟩

/-- **The records are in the passed markets**, if these hold every market of a position. -/
theorem listed_of {c : Chain} {pid dex p : Pubkey} (is : IsLook h a b both) (sane : Sane c pid dex)
    (isP : PortfolioOf c pid dex p) {l : List TrailEntry} (ids : (l.map idAt).Nodup)
    (accts : ∀ e ∈ l, e.acct = c.acctOrEmpty e.key)
    (all : ∀ r ∈ positions c p, ∃ e ∈ l, e.key = r.market) : Listed h (c.acctOrEmpty p).data l := by
  have same : h.idOf = idAt := funext (idOf_eq is)
  refine ⟨same ▸ ids, (good_of sane isP).once, fun j lt used => ?_⟩
  have mine := mem_positions lt used
  obtain ⟨e, mem, key⟩ := all _ mine
  refine ⟨e, mem, ?_, key.symm⟩
  rw [same]
  have number := (((sane.2.1 p isP).2.2.2 _ mine).2.1)
  rw [number, ← key]
  unfold idAt
  rw [accts e mem]
  rfl

/-! ### Up to date -/

/-- What `Fresh` of the promises says of one position. -/
structure FreshAt (c : Chain) (p : Pubkey) (l : Rec.Leg) : Prop where
  settled : l.side ≠ SIDE_FLAT → let m := marketAt c l.market
    l.entryK = index m l.side ∧ l.cachedMm.toNat = mm l m ∧ l.cachedIm.toNat = im l m
  lock : l.lockedMm ≤ l.cachedMm
  full : (portfolioAt c p).capital = 0 ∨ l.lockedMm = l.cachedMm

theorem fine_record {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mine : l ∈ positions c p) (at_ : l.market = k) (fresh : FreshAt c p l) :
    TradeLooks.Fine (marketAt c k) (positionOf l) := by
  subst at_
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG := by decide
  have rules := (sane.2.1 p isP).2.2.2 l mine
  have sides := rules.2.2.2.1
  have flat := rules.2.2.2.2.1
  have inside := MarginBound.inside mine sides flat
    (sane.1 [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ isP) l.market rules.1).1
    (sane.1 [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ isP) l.market rules.1).2.1
  by_cases none : l.side = SIDE_FLAT
  · have zero : (positionOf l).long = 0 ∧ (positionOf l).short = 0 := by
      unfold positionOf
      simp only [none, d.1, d.2.1, ite_false, and_self]
    have margins := MarginBound.flat_none (sane.2.1 p isP).1 mine none
    have nothing (s : Impl.Settle.Side) (t : Impl.Settle.Terms) (bps : UInt64) : Settle.marginNat t s 0 bps = 0 := by
      unfold Settle.marginNat
      rw [ite_eq_left rfl]
    have units : (positionOf l).long + (positionOf l).short = 0 := by rw [zero.1, zero.2]; rfl
    refine ⟨?_, ?_, .inl zero.1, ?_, .inl units, fresh.lock⟩
    · rw [units, nothing]
      exact congrArg UInt64.toNat margins.1
    · rw [units, nothing]
      exact congrArg UInt64.toNat margins.2
    · rw [units]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  · obtain ⟨entry, mmIs, imIs⟩ := fresh.settled none
    have held : l.rawBasis.toNat = 0 ∨ (sideUnits l (marketAt c l.market)).toNat ≠ 0 := by omega
    have margin (bps : UInt64) (units : (positionOf l).long + (positionOf l).short = l.rawBasis)
        (shape : sideAt (bookOf (marketAt c l.market)) (positionOf l) =
          (PortfolioLegs.positionOf l (marketAt c l.market) 0).side) :
        Settle.marginNat (termsOf (marketAt c l.market)).toTerms
          (sideAt (bookOf (marketAt c l.market)) (positionOf l)) ((positionOf l).long + (positionOf l).short) bps =
          marginNeeded l (marketAt c l.market) bps := by
      rw [← PortfolioLegs.margin_same (slot := 0) held, units, shape]
      rfl
    have zero : (0 : UInt64).toNat = 0 := rfl
    have facts : (positionOf l).long + (positionOf l).short = l.rawBasis ∧
        ((positionOf l).long = 0 ∨ (positionOf l).short = 0) ∧
        sideAt (bookOf (marketAt c l.market)) (positionOf l) =
          (PortfolioLegs.positionOf l (marketAt c l.market) 0).side ∧
        (sideAt (bookOf (marketAt c l.market)) (positionOf l)).units = sideUnits l (marketAt c l.market) ∧
        (sideAt (bookOf (marketAt c l.market)) (positionOf l)).k = index (marketAt c l.market) l.side := by
      have raw : l.rawBasis ≠ 0 := fun e => none (flat.mpr e)
      rcases sides with e | e | e
      · exact absurd e none
      · have y : (positionOf l).long = l.rawBasis ∧ (positionOf l).short = 0 := by
          unfold positionOf
          simp [e, d.2.2.symm]
        refine ⟨by rw [y.1, y.2, UInt64.add_zero], .inr y.2, ?_, ?_, ?_⟩
        all_goals
          unfold sideAt
          rw [y.1]
          simp [raw, e, d.1.symm, PortfolioLegs.positionOf, sideUnits, sideContracts, index, bookOf]
      · have y : (positionOf l).long = 0 ∧ (positionOf l).short = l.rawBasis := by
          unfold positionOf
          simp [e, d.2.2]
        refine ⟨by rw [y.1, y.2, UInt64.zero_add], .inl y.1, ?_, ?_, ?_⟩
        all_goals
          unfold sideAt
          rw [y.1]
          simp [e, d.2.2, d.2.1.symm, PortfolioLegs.positionOf, sideUnits, sideContracts, index, bookOf]
    obtain ⟨units, oneSide, shape, unitsAre, kIs⟩ := facts
    refine ⟨?_, ?_, oneSide, ?_, .inr ?_, fresh.lock⟩
    · exact mmIs.trans (margin _ units shape).symm
    · exact imIs.trans (margin _ units shape).symm
    · rw [units, unitsAre]
      exact UInt64.le_iff_toNat_le.mpr inside
    · rw [kIs]
      exact entry

/-- **A record that is up to date passes `upToDate`**, and so does a market without one. -/
theorem fresh_held {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    {e : TrailEntry} (acct : e.acct = c.acctOrEmpty e.key) (isM : MarketOf c pid dex e.key)
    (key : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
      (positionIn (c.acctOrEmpty p).data j).marketId = idAt e → (positionIn (c.acctOrEmpty p).data j).market = e.key)
    (fresh : ∀ l ∈ positions c p, l.market = e.key → FreshAt c p l)
    {cap : UInt64} (free : cap = (portfolioAt c p).capital) :
    (upToDate (marketAsk.eval e.acct.data) (held (c.acctOrEmpty p).data (idAt e)) cap).eval = .ok () := by
  have limits := sane.2.2.1 _ isM
  rw [acct]
  change Limits (Rec.Market.readBytes (c.acctOrEmpty e.key).data) at limits
  have found : TradeLooks.Fine (marketAt c e.key) (held (c.acctOrEmpty p).data (idAt e)) ∧
      (cap ≠ 0 → (held (c.acctOrEmpty p).data (idAt e)).lock = (held (c.acctOrEmpty p).data (idAt e)).mm) := by
    unfold held
    split
    · next j first =>
      have is_ := List.find?_some first
      rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at is_
      have lt := List.mem_range.mp (List.mem_of_find?_eq_some first)
      have mine := mem_positions lt is_.1
      have at_ := key j lt is_.1 is_.2
      have f := fresh _ mine at_
      refine ⟨fine_record sane isP mine at_ f, fun some => ?_⟩
      exact f.full.resolve_left (free ▸ some)
    · refine ⟨⟨?_, ?_, .inl rfl, UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), .inl rfl, UInt64.le_refl _⟩,
        fun _ => rfl⟩
      all_goals
        unfold Settle.marginNat
        rfl
  generalize held (c.acctOrEmpty p).data (idAt e) = y at found ⊢
  change TradeLooks.Fine (Rec.Market.readBytes (c.acctOrEmpty e.key).data) y ∧ _ at found
  generalize (c.acctOrEmpty e.key).data = d at found limits ⊢
  exact TradeLooks.upToDate_of limits found.1 found.2

/-- The credit of the gain in a passed market can be computed, and it is `creditIn`. -/
theorem look_credit {c : Chain} {pid dex : Pubkey} (sane : Sane c pid dex) {e : TrailEntry}
    (acct : e.acct = c.acctOrEmpty e.key) (isM : MarketOf c pid dex e.key)
    (money : (marketAt c e.key).insurance.toNat + (marketAt c e.key).realizedPool.toNat < 2 ^ 64) (d : ByteArray) :
    ∃ t, (creditOf (marketAsk.eval e.acct.data) (held d (idAt e)).unpaid).eval = .ok t ∧
      t.toNat = creditIn d e := by
  have limits := sane.2.2.1 _ isM
  have m : marketAt c e.key = Rec.Market.readBytes e.acct.data := by rw [acct]; rfl
  rw [m] at limits money
  obtain ⟨t, ok⟩ := TradeLooks.credit_ok limits money (held d (idAt e)).unpaid
  exact ⟨t, ok, TradeLook.credit_ok ok⟩

/-! ### The money of the passed markets -/

/-- **What the passed markets hold is in the vault**, so its sum fits in 64 bits. -/
theorem money_fits {c : Chain} {pid dex vault : Pubkey} (backed : VaultCovers c pid dex vault) {ks : List Pubkey}
    (once : ks.Nodup) (markets : ∀ k ∈ ks, MarketOf c pid dex k) :
    (ks.map fun k => (marketAt c k).insurance.toNat + (marketAt c k).realizedPool.toNat).sum < 2 ^ 64 := by
  have fit := Proofs.MoneyFits.recorded_fits backed once
  unfold owedByAll at fit
  refine Nat.lt_of_le_of_lt (TradeCalls.sum_mono fun k hk => ?_) fit
  rw [Proofs.Booked.owedBy_market (markets k hk), ite_eq_left rfl]
  omega

/-- What a gain counts is at most what the market holds. -/
theorem credit_le {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    {e : TrailEntry} (acct : e.acct = c.acctOrEmpty e.key) (isM : MarketOf c pid dex e.key)
    (key : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
      (positionIn (c.acctOrEmpty p).data j).marketId = idAt e → (positionIn (c.acctOrEmpty p).data j).market = e.key) :
    creditIn (c.acctOrEmpty p).data e ≤
      (marketAt c e.key).insurance.toNat + (marketAt c e.key).realizedPool.toNat := by
  have m : Rec.Market.readBytes e.acct.data = marketAt c e.key := by rw [acct]; rfl
  unfold creditIn
  dsimp only
  rw [m]
  have gain : (held (c.acctOrEmpty p).data (idAt e)).unpaid.toNat ≤ (marketAt c e.key).totalPosPnl.toNat := by
    unfold held
    split
    · next j first =>
      have is_ := List.find?_some first
      rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at is_
      have mine := mem_positions (List.mem_range.mp (List.mem_of_find?_eq_some first)) is_.1
      have at_ := key j (List.mem_range.mp (List.mem_of_find?_eq_some first)) is_.1 is_.2
      have total := (sane.1 [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ isP) e.key isM).2.2.1
      refine Nat.le_trans ?_ total
      unfold heldIn
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact PortfolioMoney.le_sum (f := fun l : Rec.Leg => l.posPnl.toNat)
        (List.mem_filter.mpr ⟨mine, decide_eq_true at_⟩)
    · exact Nat.zero_le _
  have bound : Positions.funds (marketAt c e.key) ≤
      (marketAt c e.key).insurance.toNat + (marketAt c e.key).realizedPool.toNat := by
    unfold Positions.funds
    omega
  refine Nat.le_trans ?_ bound
  exact Nat.zero_le _

/-! ### The pass -/

/-- One market: the records are found, `look` succeeds, and in a traded market so does `offer`. -/
theorem askOne_works (is : IsLook h a b both) {x : Query.Inputs (Fin n)} (goodT : Good (x.acct a).data)
    (goodM : Good (x.acct b).data) (T : Listed h (x.acct a).data x.rest) (M : Listed h (x.acct b).data x.rest)
    {c : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} {p : TrailEntry × Nat} (mem : p.1 ∈ x.rest)
    (look : ∃ s, (h.asks.look c.state c.read (h.legOf x p.2) (marketAsk.eval p.1.acct.data)
      (held (x.acct a).data (idAt p.1)) (held (x.acct b).data (idAt p.1))).eval = .ok s)
    (offer : h.traded x p.2 = true → ∀ s m q r, ∃ w, (h.asks.offer s c.read (h.legOf x p.2) m q r).eval = .ok w) :
    ∃ c', h.askOne x c p = .ok c' := by
  obtain ⟨e, i⟩ := p
  obtain ⟨r1, f1⟩ := T.find_ok (a := a) mem
  obtain ⟨r2, f2⟩ := M.find_ok (a := b) mem
  have s1 := (seen is.position goodT f1).1
  have s2 := (seen is.position goodM f2).1
  rw [idOf_eq is] at f1 f2 s1 s2
  have tAcc : (Impl.TradeRecords.holdings a).acc = a := rfl
  have mAcc : (Impl.TradeRecords.holdings b).acc = b := rfl
  obtain ⟨s, looked⟩ := look
  unfold OfferCall.askOne
  simp only [is.taker, is.maker, is.row, idOf_eq is, tAcc, mAcc, f1, f2, Bind.bind, Except.bind]
  rw [s1, s2, looked]
  dsimp only
  by_cases t : h.traded x i = true
  · rw [ite_eq_left t]
    obtain ⟨w, ok⟩ := offer t s (marketAsk.eval e.acct.data) (held (x.acct a).data (idAt e))
      (held (x.acct b).data (idAt e))
    exact ⟨_, by rw [ok]; rfl⟩
  · rw [ite_eq_right t]
    exact ⟨_, rfl⟩

/-- The markets that are not traded, and what their gains count for `d`. -/
def credits (h : Trade n len la L A γ o) (x : Query.Inputs (Fin n)) (d : ByteArray) (l : List (TrailEntry × Nat)) :
    Nat :=
  ((l.filter fun p => !h.traded x p.2).map fun p => creditIn d p.1).sum

/-- The pass over all markets, while the two credits fit in 64 bits. -/
theorem walk_works (is : IsLook h a b both) {x : Query.Inputs (Fin n)} (goodT : Good (x.acct a).data)
    (goodM : Good (x.acct b).data) (T : Listed h (x.acct a).data x.rest) (M : Listed h (x.acct b).data x.rest)
    {r : Impl.TradeRecords.Read}
    (step : ∀ p ∈ x.rest.zipIdx, ∀ c : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St, c.read = r →
      (h.traded x p.2 = false → c.state.credT.toNat + creditIn (x.acct a).data p.1 < 2 ^ 64 ∧
        c.state.credM.toNat + creditIn (x.acct b).data p.1 < 2 ^ 64) → ∃ c', h.askOne x c p = .ok c') :
    ∀ (l : List (TrailEntry × Nat)), (∀ p ∈ l, p ∈ x.rest.zipIdx) →
      ∀ c : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St, c.read = r →
      c.state.credT.toNat + credits h x (x.acct a).data l < 2 ^ 64 →
      c.state.credM.toNat + credits h x (x.acct b).data l < 2 ^ 64 →
      ∃ c', l.foldlM (h.askOne x) c = .ok c' ∧ c'.read = r ∧
        c'.offers.length = c.offers.length + (l.filter fun p => h.traded x p.2).length
  | [], _, c, read, _, _ => ⟨c, rfl, read, rfl⟩
  | p :: l, mem, c, read, fitT, fitM => by
    have cons (d : ByteArray) : credits h x d (p :: l) =
        (if h.traded x p.2 then 0 else creditIn d p.1) + credits h x d l := by
      unfold credits
      rw [List.filter_cons]
      cases h.traded x p.2 <;> simp
    rw [cons] at fitT fitM
    obtain ⟨c1, one⟩ := step p (mem p List.mem_cons_self) c read fun no => by
      rw [no] at fitT fitM
      simp only [Bool.false_eq_true, ↓reduceIte] at fitT fitM
      exact ⟨by omega, by omega⟩
    obtain ⟨r1, o1, w⟩ := look_one is goodT goodM one
    have next (d : ByteArray) : ((([p].filter fun q => !h.traded x q.2).map fun q => creditIn d q.1).sum) =
        if h.traded x p.2 then 0 else creditIn d p.1 := by
      rw [List.filter_cons]
      cases h.traded x p.2 <;> simp
    have cT := w.credT.trans (congrArg _ (next _))
    have cM := w.credM.trans (congrArg _ (next _))
    obtain ⟨c2, rest, r2, o2⟩ := walk_works is goodT goodM T M step l (fun q hq => mem q (List.mem_cons_of_mem _ hq))
      c1 (r1.trans read) (by omega) (by omega)
    refine ⟨c2, ?_, r2, ?_⟩
    · rw [List.foldlM_cons, one]
      exact rest
    · rw [o2, o1, List.filter_cons]
      cases h.traded x p.2
      · simp
      · simp only [↓reduceIte, List.length_cons]
        omega

/-- **The first pass succeeds.** -/
theorem before_works (is : IsLook h a b both) (all : h.reads.takerAll = true ∧ h.reads.makerAll = true)
    {x : Query.Inputs (Fin n)} {slot : UInt64} {r : Impl.TradeRecords.Read}
    (passed : x.rest.length ≤ h.reads.max) (data : h.reads.legFirst + x.rest.length * 18 ≤ x.ix.size)
    (read : (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).eval x = .ok r)
    (admitted : ∀ e ∈ x.rest, h.admit x e = .ok ())
    (ids : ∀ e ∈ x.rest, idAt e ≠ 0) (up : (x.rest.map idAt).Pairwise (fun a b => a.toNat < b.toNat))
    (goodT : Good (x.acct a).data) (goodM : Good (x.acct b).data)
    (T : Listed h (x.acct a).data x.rest) (M : Listed h (x.acct b).data x.rest)
    (step : ∀ p ∈ x.rest.zipIdx, ∀ c : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St, c.read = r →
      (h.traded x p.2 = false → c.state.credT.toNat + creditIn (x.acct a).data p.1 < 2 ^ 64 ∧
        c.state.credM.toNat + creditIn (x.acct b).data p.1 < 2 ^ 64) → ∃ c', h.askOne x c p = .ok c')
    (roomT : credits h x (x.acct a).data x.rest.zipIdx < 2 ^ 64)
    (roomM : credits h x (x.acct b).data x.rest.zipIdx < 2 ^ 64)
    (few : (x.rest.zipIdx.filter fun p => h.traded x p.2).length ≤ 8) :
    ∃ asked, h.before x slot = .ok asked := by
  have same : h.idOf = idAt := funext (idOf_eq is)
  have zero : (0 : UInt64).toNat = 0 := rfl
  have start : (h.asks.start r slot).credT = 0 ∧ (h.asks.start r slot).credM = 0 := by
    rw [is.start]
    exact ⟨rfl, rfl⟩
  obtain ⟨c, run, -, offers⟩ := walk_works is goodT goodM T M step x.rest.zipIdx (fun _ h => h)
    ⟨r, [], h.asks.start r slot⟩ rfl (by dsimp only; rw [start.1, zero]; omega)
    (by dsimp only; rw [start.2, zero]; omega)
  have checked : ((x.rest.map idAt).all (· != 0) &&
      decide ((x.rest.map idAt).Pairwise fun a b : UInt64 => a.toNat < b.toNat)) = true := by
    rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun i hi => ?_, up⟩
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hi
    exact bne_iff_ne.mpr (ids e mem)
  have covered := And.intro (CheckedCall.covered_ok (a := a) T) (CheckedCall.covered_ok (a := b) M)
  have admits : x.rest.forM (h.admit x) = .ok () := by
    generalize x.rest = l at admitted
    induction l with
    | nil => rfl
    | cons e l ih =>
      change (h.admit x e >>= fun _ => l.forM (h.admit x)) = .ok ()
      rw [admitted e List.mem_cons_self]
      exact ih fun e he => admitted e (List.mem_cons_of_mem _ he)
  have eight : LeanSVM.Verify.OfferCall.maxOffers = 8 := rfl
  have count : ¬ LeanSVM.Verify.OfferCall.maxOffers < c.offers.length := by
    rw [offers, eight]
    simp only [List.length_nil]
    omega
  refine ⟨c, ?_⟩
  unfold OfferCall.before
  rw [same]
  simp only [all.1, all.2, is.taker, is.maker, ite_eq_right (Nat.not_lt.mpr passed),
    ite_eq_right (Nat.not_lt.mpr data), read, admits, checked, covered.1, covered.2, run, ite_eq_right count,
    Bind.bind, Except.bind,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

end Percolator.Core.Proofs.BeforeWorks
