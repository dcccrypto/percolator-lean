import Percolator.Core.Proofs.TradeReadAllowed
import Percolator.Core.Proofs.MarginBound

/-! # Who can trade by the promises, trades: from `CanTrade` to the calculation

`CanTrade` speaks about accounts, `trade_works` about numbers. `canTrade_works` puts them together: if both traders can
do these trades by the words of the promises, the calculation on the numbers of their accounts succeeds. -/
namespace Percolator.Core.Proofs.TradeRead

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position Book Order Purse pick)
open Percolator.Core.Proofs.TradeBatch (Offer Share buyerShare sellerShare whole trade_works allMoney)

-- nothing here looks into the bytes of an account
attribute [local irreducible] legAt positions portfolioAt marketAt

variable {c : Chain} {pid dex a b p : Pubkey} {f : Fill} {fills : List Fill}

/-! ### One fill, for the first and for the second trader -/

/-- The fill between `a` and `b`, as the calculation gets it. -/
def offerOf (c : Chain) (a b : Pubkey) (f : Fill) : Offer :=
  ⟨termsOf (f.m c), orderOf f, bookOf (f.m c), decide (f.buyer = a), holding (legAt c a f.market),
    holding (legAt c b f.market)⟩

/-- The gain of `p` in this market counts so much towards the initial margins. -/
def tradedCredit (c : Chain) (a b p : Pubkey) (f : Fill) : Nat := share (f.m c) (f.gain c p)
  ((f.m c).totalPosPnl.toNat - unpaid c a f.market - unpaid c b f.market + f.gain c a + f.gain c b).toNat

open Classical in
/-- What the fill means for `p`, in the words of the promises. -/
noncomputable def shareOf (c : Chain) (a b p : Pubkey) (f : Fill) : Share :=
  ⟨holding (legAt c p f.market), f.loss c p, marginOf (f.m c) (f.sizeAfter c p) (f.m c).mmBps,
    marginOf (f.m c) (f.sizeAfter c p) (f.m c).imBps,
    (if p = f.buyer then -f.priceDiff c else f.priceDiff c).toNat, f.cost c p, tradedCredit c a b p f,
    decide (0 < f.adds c p ∨ f.Outside c ∧ 0 < f.cost c p)⟩

theorem share_needs : (shareOf c a b p f).needs = true ↔ 0 < f.adds c p ∨ f.Outside c ∧ 0 < f.cost c p := by
  classical exact decide_eq_true_iff

/-- `a` and `b` are the two sides of this fill. -/
def Between (a b : Pubkey) (f : Fill) : Prop := (f.buyer = a ∧ f.seller = b) ∨ (f.buyer = b ∧ f.seller = a)

open Classical in
theorem Real.shares (r : Real c pid dex f) :
    buyerShare (termsOf (f.m c)) (orderOf f) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) =
      shareOf c f.buyer f.seller f.buyer f ∧
    sellerShare (termsOf (f.m c)) (orderOf f) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) =
      shareOf c f.buyer f.seller f.seller f := by
  have no : ¬ f.seller = f.buyer := fun e => r.two e.symm
  have need (n : UInt64) (cost : Int) : (n != 0 || (decide (TradeFill.Far (termsOf (f.m c)) (priceOf c f)) &&
      decide (0 < cost))) = true ↔ 0 < n.toNat ∨ f.Outside c ∧ 0 < cost := by
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, r.outside, bne_iff_ne, ne_eq,
      ← UInt64.toNat_inj]
    exact or_congr_left Nat.pos_iff_ne_zero.symm
  unfold buyerShare sellerShare shareOf tradedCredit
  constructor
  · rw [r.gain_buyer.2, margin_eq, margin_eq, r.size.1, r.diff, r.cost.1, r.gain_buyer.1, r.credit_eq, ite_eq_left rfl]
    refine congrArg (Share.mk _ _ _ _ _ _ _) ?_
    rw [Bool.eq_iff_iff, need, decide_eq_true_eq]
    change 0 < ((parts c f).charged true).toNat ∨ _ ↔ _
    rw [r.adds.1]
  · rw [r.gain_seller.2, margin_eq, margin_eq, r.size.2, r.diff, r.cost.2, r.gain_seller.1, r.credit_eq,
      ite_eq_right no]
    refine congrArg (Share.mk _ _ _ _ _ _ _) ?_
    rw [Bool.eq_iff_iff, need, decide_eq_true_eq]
    change 0 < ((parts c f).charged false).toNat ∨ _ ↔ _
    rw [r.adds.2]

theorem credit_swap (c : Chain) (a b p : Pubkey) (f : Fill) : tradedCredit c a b p f = tradedCredit c b a p f := by
  unfold tradedCredit
  refine congrArg (share _ _) (congrArg Int.toNat ?_)
  omega

theorem Real.offer (r : Real c pid dex f) (who : Between a b f) : (offerOf c a b f).buyer = buyerHas c f ∧
    (offerOf c a b f).seller = sellerHas c f ∧ (offerOf c a b f).deal.taker = shareOf c a b a f ∧
    (offerOf c a b f).deal.lp = shareOf c a b b f := by
  have two := r.two
  have s := r.shares
  rcases who with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have yes : (offerOf c f.buyer f.seller f).buys = true := decide_eq_true rfl
    unfold Offer.deal Offer.buyer Offer.seller
    simp only [yes, ite_true]
    exact ⟨rfl, rfl, s.1, s.2⟩
  · have no : (offerOf c f.seller f.buyer f).buys = false := decide_eq_false two
    unfold Offer.deal Offer.buyer Offer.seller
    simp only [no, Bool.false_eq_true, ite_false]
    refine ⟨rfl, rfl, s.2.trans ?_, s.1.trans ?_⟩
    · unfold shareOf
      rw [credit_swap]
    · unfold shareOf
      rw [credit_swap]

theorem Real.both_fees (r : Real c pid dex f) (who : Between a b f) :
    (offerOf c a b f).fees = f.fee c f.buyer + f.fee c f.seller := by
  have one (o : Offer) : o.fees =
      TradeStep.feeOf o.terms ((TradeAffords.splitOf o.order o.book o.buyer o.seller).charged true) +
      TradeStep.feeOf o.terms ((TradeAffords.splitOf o.order o.book o.buyer o.seller).charged false) := rfl
  have terms : (offerOf c a b f).terms = termsOf (f.m c) := rfl
  have order : (offerOf c a b f).order = orderOf f := rfl
  have book : (offerOf c a b f).book = bookOf (f.m c) := rfl
  rw [one, terms, order, book, (r.offer who).1, (r.offer who).2.1, r.fees.1, r.fees.2]

/-! ### Sums over the traded markets and over the positions -/

theorem map_twice {α β γ : Type} {h : α → β} {g : β → γ} {k : α → γ} {l : List α} (e : ∀ x ∈ l, g (h x) = k x) :
    (l.map h).map g = l.map k := by
  rw [List.map_map]
  exact List.map_congr_left e

theorem cast_sum {α : Type} (g : α → Nat) (l : List α) : (l.map fun x => (g x : Int)).sum = ((l.map g).sum : Nat) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    exact (Int.natCast_add ..).symm

theorem sum_keys (g : Rec.Leg → Nat) (ps : List Rec.Leg) {ks : List Pubkey} (once : ks.Nodup) :
    (ks.map fun k => ((ps.filter (·.market = k)).map g).sum).sum = ((ps.filter (·.market ∈ ks)).map g).sum := by
  induction ks with
  | nil =>
    rw [List.filter_eq_nil_iff.mpr fun l _ => by simp]
    rfl
  | cons k ks ih =>
    obtain ⟨new, once⟩ := List.nodup_cons.mp once
    rw [List.map_cons, List.sum_cons, ih once]
    clear ih
    induction ps with
    | nil => rfl
    | cons l ps ih =>
      by_cases h : l.market = k
      · have : l.market ∉ ks := h ▸ new
        simp only [List.filter_cons, h, new, decide_true, ite_true, List.mem_cons, true_or, decide_false,
          Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons] at ih ⊢
        omega
      · by_cases h' : l.market ∈ ks
        · simp only [List.filter_cons, h, h', decide_true, ite_true, List.mem_cons, or_true, decide_false,
            Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons] at ih ⊢
          omega
        · simp only [List.filter_cons, h, h', List.mem_cons, or_false, decide_false, Bool.false_eq_true,
            ite_false] at ih ⊢
          exact ih

/-- The sums in the header are those of the traded positions and of the others. -/
theorem header_sums (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (once : (fills.map (·.market)).Nodup)
    (g : Rec.Leg → Nat) (zero : g noPosition = 0) :
    ((positions c p).map g).sum = (fills.map fun f => g (legAt c p f.market)).sum +
      (((positions c p).filter (·.market ∉ fills.map (·.market))).map g).sum := by
  have here : (fills.map fun f => g (legAt c p f.market)).sum =
      (((positions c p).filter (·.market ∈ fills.map (·.market))).map g).sum := by
    rw [← sum_keys g _ once, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun f _ => ?_)
    have one := legs_nat sane isP f.market g zero
    unfold legsIn at one
    exact one.symm
  rw [here]
  exact Booked.sum_split g (·.market ∈ fills.map (·.market)) (positions c p)

theorem header_eq (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) :
    (portfolioAt c p).totalLockedMm.toNat = ((positions c p).map (·.lockedMm.toNat)).sum ∧
    (portfolioAt c p).totalMm.toNat = ((positions c p).map (·.cachedMm.toNat)).sum ∧
    (portfolioAt c p).totalIm.toNat = ((positions c p).map (·.cachedIm.toNat)).sum := by
  obtain ⟨h1, h2, h3, -⟩ := (sane.2.1 p isP).1
  unfold positions portfolioAt
  exact ⟨h1.trans (PortfolioThen.active_sum _ _), h2.trans (PortfolioThen.active_sum _ _),
    h3.trans (PortfolioThen.active_sum _ _)⟩

/-- A flat position asks for no margin, and its record says so. -/
theorem fresh_im (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) {except : List Pubkey}
    (fresh : Fresh c p except) {l : Rec.Leg} (m : l ∈ positions c p) (other : l.market ∉ except) :
    im l (marketAt c l.market) = l.cachedIm.toNat := by
  by_cases flat : l.side = SIDE_FLAT
  · have empty := ((sane.2.1 p isP).2.2.2 _ m).2.2.2.2.1.mp flat
    unfold positions at m
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    have none := ((sane.2.1 _ isP).1.2.2.2 j (List.mem_range.mp inside) (.inr flat)).2.2
    rw [none]
    exact ite_eq_left empty
  · exact ((fresh l m other).1 flat).2.2.symm

/-! ### One trader -/

/-- What the unpaid gains of `p` in the markets that are not traded count. -/
def otherCredit (c : Chain) (p : Pubkey) (fills : List Fill) : Nat :=
  (((positions c p).filter (·.market ∉ fills.map (·.market))).map fun l =>
    share (marketAt c l.market) l.posPnl.toNat (marketAt c l.market).totalPosPnl.toNat).sum

/-- **Who is ready and can afford it by the promises, can pay in the calculation.** `young` and `other` are what the
    handler finds out: that the prices are young, and what the unpaid gains in other markets count. -/
theorem canPay (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (once : (fills.map (·.market)).Nodup)
    (ready : Ready c p fills) (affords : Affords c a b p fills)
    (small : (portfolioAt c p).totalMm.toNat ≤ 2 ^ 62 ∧ (portfolioAt c p).totalIm.toNat ≤ 2 ^ 62)
    {young : Bool} {other : UInt64} (yes : Priced c p → young = true)
    (credit : otherCredit c p fills ≤ other.toNat) :
    TradeBatch.CanPay (purseOf c p) (fills.map (shareOf c a b p)) young other := by
  obtain ⟨h1, h2, h3⟩ := header_eq sane isP
  rw [header_sums sane isP once (·.lockedMm.toNat) rfl] at h1
  rw [header_sums sane isP once (·.cachedMm.toNat) rfl] at h2
  rw [header_sums sane isP once (·.cachedIm.toNat) rfl] at h3
  have sums (g : Share → Nat) : TradeBatch.sumOf (fills.map (shareOf c a b p)) g =
      (fills.map fun f => g (shareOf c a b p f)).sum := by
    unfold TradeBatch.sumOf
    rw [List.map_map]
    rfl
  have costs : ((fills.map (shareOf c a b p)).map (·.cost)).sum = (fills.map (·.cost c p)).sum := by
    rw [List.map_map]
    rfl
  have needs : (∃ w ∈ fills.map (shareOf c a b p), w.needs = true) ↔ NeedsInitial c p fills := by
    constructor
    · rintro ⟨w, m, h⟩
      obtain ⟨f, m', rfl⟩ := List.mem_map.mp m
      exact ⟨f, m', share_needs.mp h⟩
    · rintro ⟨f, m, h⟩
      exact ⟨_, List.mem_map.mpr ⟨f, m, rfl⟩, share_needs.mpr h⟩
  have locks (f : Fill) : ((legsIn c p f.market).map (·.lockedMm.toNat)).sum = (legAt c p f.market).lockedMm.toNat :=
    legs_nat sane isP f.market _ rfl
  refine ⟨⟨?_, ?_, ?_⟩, small, rfl, ?_, ?_⟩
  · rw [sums]
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq h1.symm)
  · rw [sums]
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq h2.symm)
  · rw [sums]
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq h3.symm)
  · rw [sums]
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun f _ => ?_))) ready.2
    unfold Fill.debt
    rw [locks]
    rfl
  · rw [needs, costs]
    intro asked
    obtain ⟨priced, full, initial, maintenance⟩ := affords asked
    have othersMm : (((positions c p).filter (·.market ∉ fills.map (·.market))).map (·.cachedMm.toNat)).sum =
        (((positions c p).filter (·.market ∉ fills.map (·.market))).map (·.lockedMm.toNat)).sum :=
      congrArg List.sum (List.map_congr_left fun l m => by rw [full l m])
    have othersIm : (((positions c p).filter (·.market ∉ fills.map (·.market))).map
        fun l => im l (marketAt c l.market)).sum =
        (((positions c p).filter (·.market ∉ fills.map (·.market))).map (·.cachedIm.toNat)).sum :=
      congrArg List.sum (List.map_congr_left fun l m => fresh_im sane isP ready.1 (List.mem_filter.mp m).1
        (by simpa using (List.mem_filter.mp m).2))
    have here : (((positions c p).filter (·.market ∈ fills.map (·.market))).map (·.lockedMm.toNat)).sum =
        (fills.map fun f => (legAt c p f.market).lockedMm.toNat).sum := by
      rw [← sum_keys _ _ once, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun f _ => locks f)
    simp only at initial maintenance
    rw [othersIm] at initial
    rw [here] at maintenance
    simp only [sums]
    refine ⟨yes priced, ?_, ?_, fun must => ?_⟩
    · change (portfolioAt c p).totalMm.toNat + (fills.map fun f => (legAt c p f.market).lockedMm.toNat).sum =
        (portfolioAt c p).totalLockedMm.toNat + (fills.map fun f => (legAt c p f.market).cachedMm.toNat).sum
      omega
    · exact maintenance
    · have initial := initial must
      change _ + _ + _ + ((portfolioAt c p).totalIm.toNat : Int) ≤ (portfolioAt c p).capital.toNat +
        (portfolioAt c p).totalLockedMm.toNat + (fills.map fun f => (legAt c p f.market).cachedIm.toNat).sum +
          other.toNat + (fills.map (tradedCredit c a b p)).sum
      change _ + _ + _ + _ ≤ ((portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat : Int) +
        otherCredit c p fills + (fills.map (tradedCredit c a b p)).sum at initial
      unfold shareOf
      dsimp only
      omega

/-! ### Both traders -/

/-- **What must be true besides `CanTrade`.** The accounts are real ones of this DEX, `a` and `b` are different, and
    each market is traded once: all of this is checked by the handler (`Pair.Allowed`, `Offer.Allowed`). -/
structure Ground (c : Chain) (pid dex a b : Pubkey) (fills : List Fill) : Prop where
  sane : Sane c pid dex
  first : PortfolioOf c pid dex a
  second : PortfolioOf c pid dex b
  two : a ≠ b
  markets : ∀ f ∈ fills, MarketOf c pid dex f.market ∧ Between a b f
  once : (fills.map (·.market)).Nodup

theorem Ground.real (g : Ground c pid dex a b fills) (can : CanTrade c a b fills) (m : f ∈ fills) :
    Real c pid dex f := by
  obtain ⟨isM, who⟩ := g.markets f m
  have fits := can.1 f m
  rcases who with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨g.sane, g.first, g.second, g.two, isM, fits⟩
  · exact ⟨g.sane, g.second, g.first, fun e => g.two e.symm, isM, fits⟩

/-- At most 8 markets, because each of them needs a place in both portfolios. -/
theorem few (g : Ground c pid dex a b fills) (can : CanTrade c a b fills) : fills.length ≤ 8 := by
  have eight := (can.2.2.2 a List.mem_cons_self).2.2
  have ones {α : Type} (l : List α) : (l.map fun _ => 1).sum = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      omega
  have := Booked.sum_sub (fun _ => 1) g.once
    (r := ((positions c a).map (·.market) ++ fills.map (·.market)).eraseDups)
    fun k m => List.mem_eraseDups.mpr (List.mem_append_right _ m)
  rw [ones, ones, List.length_map] at this
  omega

/-- What a trader gets for the price, on both sides together, is the price difference. -/
theorem gets_eq (who : Between a b f) (two : a ≠ b) :
    (shareOf c a b a f).gets + (shareOf c a b b f).gets = (f.priceDiff c).natAbs := by
  unfold shareOf
  dsimp only
  rcases who with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left rfl, ite_eq_right fun e => two e.symm]
    omega
  · rw [ite_eq_left rfl, ite_eq_right two]
    omega

theorem sum_add {α : Type} (g h : α → Nat) (l : List α) :
    (l.map fun x => g x + h x).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- **If both traders can do these trades by the words of the promises, the calculation succeeds** (17, 18).
    `youngA`, `youngB`, `otherA` and `otherB` are what the handler finds out about the other markets. -/
theorem canTrade_works (g : Ground c pid dex a b fills) (can : CanTrade c a b fills)
    {youngA youngB : Bool} {otherA otherB : UInt64}
    (yA : Priced c a → youngA = true) (yB : Priced c b → youngB = true)
    (cA : otherCredit c a fills ≤ otherA.toNat) (cB : otherCredit c b fills ≤ otherB.toNat)
    -- the credit of the other markets and the money of this call are together in the vault
    (roomA : otherA.toNat + (fills.map fun f => (f.m c).realizedPool.toNat + (f.m c).insurance.toNat +
      (f.m c).rewardAccrued.toNat).sum + (portfolioAt c a).capital.toNat + (portfolioAt c a).totalLockedMm.toNat +
      (portfolioAt c b).capital.toNat + (portfolioAt c b).totalLockedMm.toNat < 2 ^ 64)
    (roomB : otherB.toNat + (fills.map fun f => (f.m c).realizedPool.toNat + (f.m c).insurance.toNat +
      (f.m c).rewardAccrued.toNat).sum + (portfolioAt c a).capital.toNat + (portfolioAt c a).totalLockedMm.toNat +
      (portfolioAt c b).capital.toNat + (portfolioAt c b).totalLockedMm.toNat < 2 ^ 64) :
    ∃ r, (whole youngA youngB otherA otherB (purseOf c a) (purseOf c b) (fills.map (offerOf c a b))).eval = .ok r := by
  obtain ⟨-, room, count, each⟩ := id can
  obtain ⟨readyA, affordsA, -⟩ := each a List.mem_cons_self
  obtain ⟨readyB, affordsB, -⟩ := each b (List.mem_cons_of_mem _ List.mem_cons_self)
  have offers : ∀ f ∈ fills, _ := fun f m => (g.real can m).offer (g.markets f m).2
  have takers : (fills.map (offerOf c a b)).map (·.deal.taker) = fills.map (shareOf c a b a) := by
    rw [List.map_map]
    exact List.map_congr_left fun f m => (offers f m).2.2.1
  have lps : (fills.map (offerOf c a b)).map (·.deal.lp) = fills.map (shareOf c a b b) := by
    rw [List.map_map]
    exact List.map_congr_left fun f m => (offers f m).2.2.2
  have fees : (fills.map (offerOf c a b)).map (·.fees) = fills.map fun f => f.fee c f.buyer + f.fee c f.seller := by
    exact map_twice fun f m => (g.real can m).both_fees (g.markets f m).2
  -- the 64-bit line of `CanTrade`, as one sum of plain numbers
  have line : cash c a + cash c b + ((fills.map fun f => (f.m c).insurance.toNat + (f.m c).realizedPool.toNat +
      (f.m c).rewardAccrued.toNat + (f.priceDiff c).natAbs + (f.fee c f.buyer + f.fee c f.seller)).sum : Nat) <
        2 ^ 64 := by
    rw [← cast_sum]
    refine Int.lt_of_le_of_lt (Int.le_of_eq ?_) room
    refine congrArg (cash c a + cash c b + ·) (congrArg List.sum (List.map_congr_left fun f _ => ?_))
    omega
  have capA : cash c a = (portfolioAt c a).capital.toNat + (portfolioAt c a).totalLockedMm.toNat := rfl
  have capB : cash c b = (portfolioAt c b).capital.toNat + (portfolioAt c b).totalLockedMm.toNat := rfl
  have rooms : TradeBatch.held (purseOf c a) (purseOf c b) ((fills.map (offerOf c a b)).map (·.deal)) =
      (fills.map fun f => (f.m c).realizedPool.toNat + (f.m c).insurance.toNat + (f.m c).rewardAccrued.toNat).sum +
      (portfolioAt c a).capital.toNat + (portfolioAt c a).totalLockedMm.toNat +
      (portfolioAt c b).capital.toNat + (portfolioAt c b).totalLockedMm.toNat := by
    unfold TradeBatch.held
    rw [List.map_map, List.map_map]
    rfl
  refine trade_works (by rw [List.length_map]; exact few g can) ?_ ?_ ?_ ?_ (by omega) (by omega)
  · intro o listed
    obtain ⟨f, m, rfl⟩ := List.mem_map.mp listed
    have r := g.real can m
    obtain ⟨x, y, -, -⟩ := offers f m
    refine ⟨r.inLimits, ?_, ?_⟩
    · rw [x, y]
      exact r.allowed
    · rw [x, y]
      refine r.sums (count f m) ?_
      have := PortfolioMoney.le_sum (f := fun f : Fill => (f.m c).insurance.toNat + (f.m c).realizedPool.toNat +
        (f.m c).rewardAccrued.toNat + (f.priceDiff c).natAbs + (f.fee c f.buyer + f.fee c f.seller)) m
      omega
  · rw [takers]
    exact canPay g.sane g.first g.once readyA affordsA (MarginBound.header_small g.sane g.first) yA cA
  · rw [lps]
    have small := MarginBound.header_small g.sane g.second
    exact canPay g.sane g.second g.once readyB affordsB small yB cB
  · unfold allMoney TradeBatch.sumOf
    have eT : ((fills.map (offerOf c a b)).map (·.deal)).map (·.taker) = fills.map (shareOf c a b a) := by
      rw [← takers, List.map_map]
      rfl
    have eL : ((fills.map (offerOf c a b)).map (·.deal)).map (·.lp) = fills.map (shareOf c a b b) := by
      rw [← lps, List.map_map]
      rfl
    have eP : ((fills.map (offerOf c a b)).map (·.deal)).map (fun d : TradeBatch.Deal =>
        d.offer.book.pool.insurance.toNat + d.offer.book.pool.cash.toNat) =
          fills.map fun f => (f.m c).insurance.toNat + (f.m c).realizedPool.toNat := by
      rw [List.map_map, List.map_map]
      rfl
    have gets : ((fills.map (shareOf c a b a)).map (·.gets)).sum + ((fills.map (shareOf c a b b)).map (·.gets)).sum =
        (fills.map fun f => (f.priceDiff c).natAbs).sum := by
      rw [List.map_map, List.map_map, ← sum_add]
      exact congrArg List.sum (List.map_congr_left fun f m => gets_eq (g.markets f m).2 g.two)
    rw [eT, eL, eP, fees]
    simp only [sum_add] at line ⊢
    change _ + (portfolioAt c a).capital.toNat + (portfolioAt c a).totalLockedMm.toNat +
      (portfolioAt c b).capital.toNat + (portfolioAt c b).totalLockedMm.toNat + _ + _ + _ < _
    omega

/-! ### The credit of the other markets always fits -/

/-- All gains together count at most what their markets can pay, and that is money in the vault. So the handler's sum
    never has to be cut. -/
theorem credit_fits {vault : Pubkey} (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault)
    (isP : PortfolioOf c pid dex p) : otherCredit c p fills < 2 ^ 64 := by
  obtain ⟨-, -, ids, each⟩ := sane.2.1 p isP
  have one (l : Rec.Leg) (m : l ∈ positions c p) : share (marketAt c l.market) l.posPnl.toNat
      (marketAt c l.market).totalPosPnl.toNat ≤ owedBy c pid dex l.market := by
    have isM := (each l m).1
    rw [Booked.owedBy_market isM, ite_eq_left rfl]
    exact Nat.zero_le _
  have differ : (((positions c p).filter (·.market ∉ fills.map (·.market))).map (·.market)).Nodup := by
    rw [List.Nodup, List.pairwise_map] at ids ⊢
    refine (List.Pairwise.imp_of_mem (fun ha hb ne e => ne ?_) ids).filter _
    rw [(each _ ha).2.1, (each _ hb).2.1, e]
  have all := MoneyFits.recorded_fits backed differ
  unfold owedByAll at all
  rw [List.map_map] at all
  exact Nat.lt_of_le_of_lt (PortfolioWorkable.sum_le _ fun l m => one l (List.mem_filter.mp m).1) all

end Percolator.Core.Proofs.TradeRead
