import Percolator.Core.Proofs.TradeJoin
import Percolator.Core.Proofs.TradeDone
import Percolator.Core.Proofs.TradeReducing
import Percolator.Core.Proofs.Booked

/-!
# The calls of a trade: what must pass, so that the program accepts

`Done` says what an accepted call did. `Passes` is the other direction: all that the program checks before it writes.
The proof of the program gives an accepted call from `Passes`, and the sentences "it works" (16 to 18) are proved here
as far as `Passes`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeCalls

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position Book Order Purse)
open Percolator.Core.Proofs.TradeBatch (Offer Result whole)
open Percolator.Core.Proofs.TradeDone (Header YoungFor otherCredit)

open Classical in
/-- What the program checks of a call, on the chain before it: `a` is the buyer (Op 11) or the taker (Op 23), `b` the
    other one, `maker` says that `b` signs nothing and so has to be up to date everywhere. -/
structure Passes (c : Chain) (pid dex a b : Pubkey) (fills : List Fill) (maker : Bool) : Prop where
  two : a ≠ b
  apart : (fills.map (·.market)).Nodup
  few : fills.length ≤ 8
  records : PortfolioOf c pid dex a ∧ PortfolioOf c pid dex b
  markets : ∀ f ∈ fills, MarketOf c pid dex f.market ∧ (f.buyer = a ∧ f.seller = b ∨ f.buyer = b ∧ f.seller = a)
  numbers : ∀ p ∈ [a, b], ∀ f ∈ fills, ∀ l ∈ positions c p, l.market ≠ f.market → l.marketId ≠ (f.m c).marketId
  distinct : (fills.map fun f => (f.m c).marketId).Nodup
  header : ∀ f ∈ fills, Header c f
  fresh : Fresh c a (fills.map (·.market)) ∧ Fresh c b (fills.map (·.market))
  makerFresh : maker = true → Fresh c b []
  calculation : ∃ (otherA otherB : UInt64) (r : List (Offer × Result) × (Purse × List Position) ×
      (Purse × List Position)),
    otherA.toNat = min (otherCredit c a (fills.map (·.market))) (2 ^ 64 - 1) ∧
    otherB.toNat = min (otherCredit c b (fills.map (·.market))) (2 ^ 64 - 1) ∧
    (whole (decide (YoungFor c a fills)) (decide (YoungFor c b fills)) otherA otherB (Proofs.TradeDone.purseOf c a)
      (Proofs.TradeDone.purseOf c b) (fills.map (Proofs.TradeDone.offerOf ⟨c, c, pid, dex, a, b, fills⟩))).eval = .ok r

/-- The markets of a call, as the program asks for them: they are markets of this DEX, their numbers ascend, and they
    are exactly the traded ones and those in which one of the two holds a position. -/
def Listed (c : Chain) (pid dex a b : Pubkey) (fills : List Fill) : Prop :=
  ∃ ms : List Pubkey, (∀ k ∈ ms, MarketOf c pid dex k) ∧
    (ms.map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·) ∧
    ∀ k, k ∈ ms ↔ k ∈ fills.map (·.market) ∨ ∃ p ∈ [a, b], ∃ l ∈ positions c p, l.market = k

/-- Different listed markets have different numbers. -/
theorem number_of {c : Chain} {ms : List Pubkey}
    (up : (ms.map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·)) {j k : Pubkey} (hj : j ∈ ms) (hk : k ∈ ms)
    (same : (marketAt c j).marketId = (marketAt c k).marketId) : j = k := by
  induction ms with
  | nil => cases hj
  | cons x l ih =>
    rw [List.map_cons, List.pairwise_cons] at up
    have no (y : Pubkey) (hy : y ∈ l) (e : (marketAt c x).marketId = (marketAt c y).marketId) : False := by
      have := up.1 _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
      rw [e] at this
      exact Nat.lt_irrefl _ this
    rcases List.mem_cons.mp hj with rfl | hj' <;> rcases List.mem_cons.mp hk with rfl | hk'
    · rfl
    · exact (no k hk' same).elim
    · exact (no j hj' same.symm).elim
    · exact ih up.2 hj' hk'

theorem ids_of {c : Chain} {pid dex a b : Pubkey} {fills : List Fill} (sane : Sane c pid dex)
    (first : PortfolioOf c pid dex a) (second : PortfolioOf c pid dex b)
    (once : (fills.map (·.market)).Nodup) (listed : Listed c pid dex a b fills) :
    (∀ p ∈ [a, b], ∀ f ∈ fills, ∀ l ∈ positions c p, l.market ≠ f.market → l.marketId ≠ (f.m c).marketId) ∧
    (fills.map fun f => (f.m c).marketId).Nodup := by
  obtain ⟨ms, -, up, each⟩ := listed
  have inFills (f : Fill) (hf : f ∈ fills) : f.market ∈ ms := (each _).mpr (.inl (List.mem_map_of_mem hf))
  refine ⟨fun p hp f hf l hl other same => other ?_, ?_⟩
  · have isP : PortfolioOf c pid dex p := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact first
      rcases List.mem_cons.mp hp with rfl | hp
      · exact second
      cases hp
    have id := ((sane.2.1 p isP).2.2.2 l hl).2.1
    refine number_of up ((each _).mpr (.inr ⟨p, hp, l, hl, rfl⟩)) (inFills f hf) ?_
    exact id.symm.trans same
  · have e : (fills.map fun f => (f.m c).marketId) = (fills.map (·.market)).map fun k => (marketAt c k).marketId := by
      rw [List.map_map]
      rfl
    rw [e, List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun hj hk ne same => ne ?_) once
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hj
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
    exact number_of up (inFills f hf) (inFills g hg) same

theorem length_le_of_inside {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, nodup, inside => by
    obtain ⟨notin, rest⟩ := List.nodup_cons.mp nodup
    have ha := inside a List.mem_cons_self
    have := length_le_of_inside (m := m.erase a) rest fun x hx =>
      (List.mem_erase_of_ne fun e : x = a => notin (e ▸ hx)).mpr (inside x (List.mem_cons_of_mem _ hx))
    have := List.length_erase_of_mem ha
    have := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

/-- **Two traders who can trade never need more than 16 markets passed**: each portfolio has 8 places. So a limit of
    16 markets for a call hides nothing; two traders with 15 markets between them are covered. -/
theorem listed_length {c : Chain} {a b : Pubkey} {fills : List Fill} {ms : List Pubkey}
    (can : CanTrade c a b fills) (up : (ms.map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·))
    (each : ∀ k, k ∈ ms → k ∈ fills.map (·.market) ∨ ∃ p ∈ [a, b], ∃ l ∈ positions c p, l.market = k) :
    ms.length ≤ 16 := by
  have nodup : ms.Nodup := by
    rw [List.pairwise_map] at up
    exact up.imp fun {x y} (h : (marketAt c x).marketId.toNat < (marketAt c y).marketId.toNat) (e : x = y) =>
      Nat.lt_irrefl _ (e ▸ h)
  let of (p : Pubkey) := ((positions c p).map (·.market) ++ fills.map (·.market)).eraseDups
  have eight (p : Pubkey) (hp : p ∈ [a, b]) : (of p).length ≤ 8 := (can.2.2.2 p hp).2.2
  have inside : ms ⊆ of a ++ of b := by
    intro k hk
    have in_ (p : Pubkey) (h : k ∈ fills.map (·.market) ∨ ∃ l ∈ positions c p, l.market = k) : k ∈ of p := by
      refine List.mem_eraseDups.mpr (List.mem_append.mpr ?_)
      rcases h with h | ⟨l, hl, e⟩
      · exact .inr h
      · exact .inl (List.mem_map.mpr ⟨l, hl, e⟩)
    refine List.mem_append.mpr ?_
    rcases each k hk with h | ⟨p, hp, h⟩
    · exact .inl (in_ a (.inl h))
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl (in_ _ (.inr h))
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inr (in_ _ (.inr h))
    cases hp
  have := length_le_of_inside nodup fun _ h => inside h
  have := eight a List.mem_cons_self
  have := eight b (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [List.length_append] at *
  omega

/-- The calculation gets the same numbers from `Done`'s reading of the chain as from `CanTrade`'s. -/
theorem offerOf_eq {c : Chain} {pid dex a b : Pubkey} {fills : List Fill} (f : Fill) :
    Proofs.TradeDone.offerOf ⟨c, c, pid, dex, a, b, fills⟩ f = Proofs.TradeRead.offerOf c a b f := by
  have held (p : Pubkey) : Proofs.TradeDone.read c p f.market =
      Proofs.TradeRead.holding (Proofs.TradeRead.legAt c p f.market) := by
    unfold Proofs.TradeDone.read Proofs.TradeRead.legAt
    cases legsIn c p f.market with
    | nil => rfl
    | cons l _ => rfl
  unfold Proofs.TradeDone.offerOf Proofs.TradeRead.offerOf
  rw [held, held]
  rfl

theorem held_of_position {c : Chain} {p k : Pubkey} (some : position c p k ≠ 0) :
    ∃ l ∈ positions c p, l.market = k ∧ l.side ≠ SIDE_FLAT := by
  refine Classical.byContradiction fun none => some ?_
  have zeros : ∀ x ∈ (legsIn c p k).map (fun l => if l.side = SIDE_LONG then (contracts l (marketAt c k) : Int)
      else if l.side = SIDE_SHORT then -(contracts l (marketAt c k) : Int) else 0), x = 0 := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have flat : l.side = SIDE_FLAT := Classical.byContradiction fun ne => by
      have := List.mem_filter.mp hl
      exact none ⟨l, this.1, by simpa using this.2, ne⟩
    rw [flat, ite_eq_right (by decide), ite_eq_right (by decide)]
  have sum (l : List Int) (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.sum_cons, h a List.mem_cons_self, ih fun x m => h x (List.mem_cons_of_mem _ m)]
      rfl
  exact sum _ zeros

/-- A priced trader who can do the trade has young prices also in all active traded markets: what does not only close
    needs a young price anyway, and who only closes holds a position there. -/
theorem youngFor {c : Chain} {a b p : Pubkey} {fills : List Fill} (can : CanTrade c a b fills)
    (who : ∀ f ∈ fills, p = f.buyer ∨ p = f.seller) (priced : Priced c p) : YoungFor c p fills := by
  refine ⟨priced, fun f hf active => ?_⟩
  obtain ⟨some, -, -, -, -, -, -, -, young, -⟩ := can.1 f hf
  by_cases h : f.bothClose c < f.qty
  · exact young h active
  have le : f.qty ≤ (-position c f.buyer f.market).toNat ∧ f.qty ≤ (position c f.seller f.market).toNat := by
    unfold Fill.bothClose at h
    omega
  have nonzero : position c p f.market ≠ 0 := by
    rcases who f hf with rfl | rfl <;> omega
  obtain ⟨l, hl, rfl_, side⟩ : ∃ l ∈ positions c p, l.market = f.market ∧ l.side ≠ SIDE_FLAT :=
    held_of_position nonzero
  have := priced l hl side
  rw [rfl_] at this
  exact this active

/-- An account is not both a market and a portfolio. -/
theorem not_both {c : Chain} {pid dex dex' k : Pubkey} (m : MarketOf c pid dex k) (p : PortfolioOf c pid dex' k) :
    False :=
  absurd (p.2.1.symm.trans m.2.1) (by decide)

theorem sum_mono {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, le => by
    have one := le a List.mem_cons_self
    have rest := sum_mono (l := l) fun x m => le x (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **The credit of the other markets and the money of a call are together in the vault**, so their sum fits in 64
    bits: what `p` counts in markets that are not traded, what the traded markets hold, and what both traders have. -/
theorem room {c : Chain} {pid dex a b p vault : Pubkey} {fills : List Fill} (sane : Sane c pid dex)
    (backed : VaultCovers c pid dex vault) (isP : PortfolioOf c pid dex p) (first : PortfolioOf c pid dex a)
    (second : PortfolioOf c pid dex b) (two : a ≠ b) (markets : ∀ f ∈ fills, MarketOf c pid dex f.market)
    (once : (fills.map (·.market)).Nodup) :
    Proofs.TradeRead.otherCredit c p fills + (fills.map fun f => (f.m c).realizedPool.toNat + (f.m c).insurance.toNat +
      (f.m c).rewardAccrued.toNat).sum + (portfolioAt c a).capital.toNat + (portfolioAt c a).totalLockedMm.toNat +
      (portfolioAt c b).capital.toNat + (portfolioAt c b).totalLockedMm.toNat < 2 ^ 64 := by
  obtain ⟨-, -, ids, each⟩ := sane.2.1 p isP
  have isM : ∀ k ∈ fills.map (·.market), MarketOf c pid dex k := by
    intro k hk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
    exact markets f hf
  let others := (positions c p).filter (·.market ∉ fills.map (·.market))
  have held : ∀ k ∈ others.map (·.market), MarketOf c pid dex k ∧ k ∉ fills.map (·.market) := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    obtain ⟨m, out⟩ := List.mem_filter.mp hl
    exact ⟨(each l m).1, by simpa using out⟩
  have differ : (others.map (·.market)).Nodup := by
    rw [List.Nodup, List.pairwise_map] at ids ⊢
    refine (List.Pairwise.imp_of_mem (fun ha hb ne e => ne ?_) ids).filter _
    rw [(each _ ha).2.1, (each _ hb).2.1, e]
  have all : (others.map (·.market) ++ (fills.map (·.market) ++ [a, b])).Nodup := by
    refine List.nodup_append.mpr ⟨differ, List.nodup_append.mpr ⟨once, List.nodup_cons.mpr ⟨by simpa using two,
      by simp⟩, fun k hk x hx e => ?_⟩, fun k hk x hx e => ?_⟩
    · subst e
      rcases List.mem_cons.mp hx with rfl | hx
      · exact not_both (isM _ hk) first
      rcases List.mem_cons.mp hx with rfl | hx
      · exact not_both (isM _ hk) second
      cases hx
    · subst e
      rcases List.mem_append.mp hx with hx | hx
      · exact (held k hk).2 hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact not_both (held _ hk).1 first
      rcases List.mem_cons.mp hx with rfl | hx
      · exact not_both (held _ hk).1 second
      cases hx
  have fit := Proofs.MoneyFits.recorded_fits backed all
  unfold owedByAll at fit
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append] at fit
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Proofs.Booked.owedBy_portfolio first,
    Proofs.Booked.owedBy_portfolio second, ite_true] at fit
  have credit : Proofs.TradeRead.otherCredit c p fills ≤ ((others.map (·.market)).map (owedBy c pid dex)).sum := by
    rw [List.map_map]
    refine sum_mono fun l hl => ?_
    have m := (List.mem_filter.mp hl).1
    rw [Function.comp_apply, Proofs.Booked.owedBy_market (each l m).1, ite_eq_left rfl]
    exact Nat.zero_le _
  have traded : (fills.map fun f => (f.m c).realizedPool.toNat + (f.m c).insurance.toNat +
      (f.m c).rewardAccrued.toNat).sum ≤ ((fills.map (·.market)).map (owedBy c pid dex)).sum := by
    rw [List.map_map]
    refine sum_mono fun f hf => ?_
    rw [Function.comp_apply, Proofs.Booked.owedBy_market (markets f hf), ite_eq_left rfl]
    change (marketAt c f.market).realizedPool.toNat + (marketAt c f.market).insurance.toNat +
      (marketAt c f.market).rewardAccrued.toNat ≤ _
    omega
  omega

open Classical in
/-- **Sentence 17 as far as the program's checks**: if both can do these trades, everything that the program checks
    holds. -/
theorem passes_of_canTrade {c : Chain} {pid dex a b vault : Pubkey} {fills : List Fill} {maker : Bool}
    (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault)
    (first : PortfolioOf c pid dex a) (second : PortfolioOf c pid dex b) (two : a ≠ b)
    (markets : ∀ f ∈ fills, MarketOf c pid dex f.market ∧ (f.buyer = a ∧ f.seller = b ∨ f.buyer = b ∧ f.seller = a))
    (once : (fills.map (·.market)).Nodup) (listed : Listed c pid dex a b fills)
    (makerFresh : maker = true → Fresh c b []) (can : CanTrade c a b fills) :
    Passes c pid dex a b fills maker := by
  have g : Proofs.TradeRead.Ground c pid dex a b fills :=
    ⟨sane, first, second, two, markets, once⟩
  obtain ⟨numbers, distinct⟩ := ids_of sane first second once listed
  have header (f : Fill) (hf : f ∈ fills) : Header c f := by
    obtain ⟨-, price, priced, status, redA, redB, -, -, young, -⟩ := can.1 f hf
    have small : f.qty < 2 ^ 64 := (g.real can hf).qty
    exact ⟨⟨small, price⟩, ⟨UInt64.pos_iff_ne_zero.mpr (by
      intro z
      rw [z] at priced
      exact absurd priced (by decide)), status⟩, ⟨redA, redB⟩, young⟩
  have ready (p : Pubkey) (hp : p ∈ [a, b]) := (can.2.2.2 p hp).1.1
  have traders (f : Fill) (hf : f ∈ fills) : (a = f.buyer ∨ a = f.seller) ∧ (b = f.buyer ∨ b = f.seller) := by
    rcases (markets f hf).2 with ⟨x, y⟩ | ⟨x, y⟩
    · exact ⟨.inl x.symm, .inr y.symm⟩
    · exact ⟨.inr y.symm, .inl x.symm⟩
  have youngA : Priced c a → decide (YoungFor c a fills) = true := fun h =>
    decide_eq_true (youngFor can (fun f hf => (traders f hf).1) h)
  have youngB : Priced c b → decide (YoungFor c b fills) = true := fun h =>
    decide_eq_true (youngFor can (fun f hf => (traders f hf).2) h)
  refine ⟨two, once, Proofs.TradeRead.few g can, ⟨first, second⟩, markets, numbers, distinct, header,
    ⟨ready a List.mem_cons_self, ready b (List.mem_cons_of_mem _ List.mem_cons_self)⟩, makerFresh, ?_⟩
  have fitsA : otherCredit c a (fills.map (·.market)) < 2 ^ 64 := Proofs.TradeRead.credit_fits sane backed first
  have fitsB : otherCredit c b (fills.map (·.market)) < 2 ^ 64 := Proofs.TradeRead.credit_fits sane backed second
  have word (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = min n (2 ^ 64 - 1) := by
    rw [UInt64.toNat_ofNat_of_lt' h]
    omega
  obtain ⟨r, run⟩ := Proofs.TradeRead.canTrade_works g can (youngA := decide (YoungFor c a fills))
    (youngB := decide (YoungFor c b fills)) (otherA := UInt64.ofNat (otherCredit c a (fills.map (·.market))))
    (otherB := UInt64.ofNat (otherCredit c b (fills.map (·.market)))) youngA youngB
    (by rw [UInt64.toNat_ofNat_of_lt' fitsA]; exact Nat.le_of_eq rfl)
    (by rw [UInt64.toNat_ofNat_of_lt' fitsB]; exact Nat.le_of_eq rfl)
    (by
      rw [UInt64.toNat_ofNat_of_lt' fitsA]
      exact room sane backed first first second two (fun f hf => (markets f hf).1) once)
    (by
      rw [UInt64.toNat_ofNat_of_lt' fitsB]
      exact room sane backed second first second two (fun f hf => (markets f hf).1) once)
  refine ⟨_, _, r, word _ fitsA, word _ fitsB, ?_⟩
  rw [show fills.map (Proofs.TradeDone.offerOf ⟨c, c, pid, dex, a, b, fills⟩) =
      fills.map (Proofs.TradeRead.offerOf c a b) from List.map_congr_left fun f _ => offerOf_eq f]
  exact run

/-- Each fill's market is one of the 8 places of the portfolio that holds a position in it. -/
theorem few_held {c : Chain} {p : Pubkey} {fills : List Fill} (once : (fills.map (·.market)).Nodup)
    (held : ∀ f ∈ fills, position c p f.market ≠ 0) : fills.length ≤ 8 := by
  have inside : ∀ k ∈ fills.map (·.market), k ∈ (positions c p).map (·.market) := by
    intro k hk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
    obtain ⟨l, hl, e, -⟩ := held_of_position (held f hf)
    exact List.mem_map.mpr ⟨l, hl, e⟩
  have := length_le_of_inside once inside
  rw [List.length_map, List.length_map] at this
  refine Nat.le_trans this ?_
  exact Nat.le_trans (List.length_filter_le ..) (by rw [List.length_map, List.length_range]; omega)

/-- A position that is short or long says so in the numbers that the calculation reads. -/
theorem side_of {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) {q : Nat}
    (some : 0 < q) :
    let l := Proofs.TradeRead.legAt c p k
    let m := marketAt c k
    ((q : Int) ≤ -position c p k → l.side = SIDE_SHORT ∧
      q ≤ TradeSides.worth m.rawBasisShort.toNat m.oiShort.toNat l.rawBasis.toNat) ∧
    ((q : Int) ≤ position c p k → l.side = SIDE_LONG ∧
      q ≤ TradeSides.worth m.rawBasisLong.toNat m.oiLong.toNat l.rawBasis.toNat) := by
  intro l m
  have is : position c p k = if l.side = SIDE_LONG then (contracts l m : Int)
      else if l.side = SIDE_SHORT then -(contracts l m : Int) else 0 := by
    unfold position
    refine Proofs.TradeRead.legs_int sane isP k _ ?_
    rfl
  have le (a b : UInt64) : (a ≤ b) = (a.toNat ≤ b.toNat) := propext UInt64.le_iff_toNat_le
  constructor
  · intro h
    rw [is] at h
    by_cases long : l.side = SIDE_LONG
    · rw [ite_eq_left long] at h
      omega
    rw [ite_eq_right long] at h
    by_cases short : l.side = SIDE_SHORT
    · rw [ite_eq_left short] at h
      refine ⟨short, ?_⟩
      have e : contracts l m = TradeSides.worth m.rawBasisShort.toNat m.oiShort.toNat l.rawBasis.toNat := by
        unfold contracts sideUnits sideContracts TradeSides.worth
        rw [short]
        simp only [le, show (SIDE_SHORT == SIDE_LONG) = false by decide, Bool.false_eq_true, ite_false]
      omega
    · rw [ite_eq_right short] at h
      omega
  · intro h
    rw [is] at h
    by_cases long : l.side = SIDE_LONG
    · rw [ite_eq_left long] at h
      refine ⟨long, ?_⟩
      have e : contracts l m = TradeSides.worth m.rawBasisLong.toNat m.oiLong.toNat l.rawBasis.toNat := by
        unfold contracts sideUnits sideContracts TradeSides.worth
        rw [long]
        simp only [le, show (SIDE_LONG == SIDE_LONG) = true by decide, ite_true]
      omega
    rw [ite_eq_right long] at h
    by_cases short : l.side = SIDE_SHORT
    · rw [ite_eq_left short] at h
      omega
    · rw [ite_eq_right short] at h
      omega

section
-- nothing here looks into the bytes of an account
attribute [local irreducible] Proofs.TradeRead.legAt positions portfolioAt marketAt

open Classical in
/-- **Sentence 16 as far as the program's checks**: two who only reduce at the mark, in any number of their markets,
    also cut ones, pass everything that the program checks. -/
theorem reducing_passes {c : Chain} {pid dex a b vault : Pubkey} {fills : List Fill}
    (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault)
    (first : PortfolioOf c pid dex a) (second : PortfolioOf c pid dex b) (two : a ≠ b)
    (markets : ∀ f ∈ fills, MarketOf c pid dex f.market ∧ (f.buyer = a ∧ f.seller = b ∨ f.buyer = b ∧ f.seller = a))
    (once : (fills.map (·.market)).Nodup) (listed : Listed c pid dex a b fills)
    (each : ∀ f ∈ fills, 0 < f.qty ∧ f.price = 0 ∧ 0 < (f.m c).markPrice ∧
      ((f.m c).status = STATUS_ACTIVE ∨ (f.m c).status = STATUS_WINDDOWN) ∧
      (f.qty : Int) ≤ -position c f.buyer f.market ∧ (f.qty : Int) ≤ position c f.seller f.market)
    (readyA : Ready c a fills) (readyB : Ready c b fills) :
    Passes c pid dex a b fills false := by
  obtain ⟨numbers, distinct⟩ := ids_of sane first second once listed
  have portfolio (f : Fill) (hf : f ∈ fills) :
      PortfolioOf c pid dex f.buyer ∧ PortfolioOf c pid dex f.seller := by
    rcases (markets f hf).2 with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [x, y]
    · exact ⟨first, second⟩
    · exact ⟨second, first⟩
  have buys (f : Fill) (hf : f ∈ fills) := (side_of (k := f.market) sane (portfolio f hf).1 (each f hf).1).1
    (each f hf).2.2.2.2.1
  have sells (f : Fill) (hf : f ∈ fills) := (side_of (k := f.market) sane (portfolio f hf).2 (each f hf).1).2
    (each f hf).2.2.2.2.2
  have inside (f : Fill) (hf : f ∈ fills) :=
    Proofs.TradeRead.two_inside (k := f.market) sane first second two (markets f hf).1
  have small (f : Fill) (hf : f ∈ fills) : f.qty < 2 ^ 64 := by
    have le := (buys f hf).2
    have : TradeSides.worth (f.m c).rawBasisShort.toNat (f.m c).oiShort.toNat
        (Proofs.TradeRead.legAt c f.buyer f.market).rawBasis.toNat < 2 ^ 64 := by
      have cut := (sane.2.2.1 _ (markets f hf).1).2.2.2.2.1
      have raw := (Proofs.TradeRead.legAt c f.buyer f.market).rawBasis.toNat_lt
      unfold TradeSides.worth
      split
      · exact raw
      · refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) raw
        rw [Nat.mul_comm (f.m c).rawBasisShort.toNat]
        exact Nat.mul_le_mul_left _ (UInt64.le_iff_toNat_le.mp cut)
    exact Nat.lt_of_le_of_lt le this
  have header (f : Fill) (hf : f ∈ fills) : Header c f := by
    obtain ⟨-, price, priced, status, sold, bought⟩ := each f hf
    refine ⟨⟨small f hf, by rw [price]; exact Nat.zero_le _⟩, ⟨priced, status⟩, ⟨fun _ => by omega, fun _ => bought⟩,
      fun no _ => ?_⟩
    unfold Fill.bothClose at no
    omega
  have held (f : Fill) (hf : f ∈ fills) : position c a f.market ≠ 0 := by
    obtain ⟨some, -, -, -, sold, bought⟩ := each f hf
    rcases (markets f hf).2 with ⟨x, -⟩ | ⟨-, y⟩
    · rw [x] at sold
      omega
    · rw [y] at bought
      omega
  have few : fills.length ≤ 8 := few_held once held
  have reducing (f : Fill) (hf : f ∈ fills) : Proofs.TradeReducing.Reducing (Proofs.TradeRead.offerOf c a b f) := by
    obtain ⟨some, price, -⟩ := each f hf
    obtain ⟨sideA, holdA⟩ := buys f hf
    obtain ⟨sideB, holdB⟩ := sells f hf
    obtain ⟨longs, shorts, owed, legs⟩ := inside f hf
    have q : (Proofs.TradeRead.orderOf f).qty.toNat = f.qty := Proofs.TradeWorks.ofNat_toNat (small f hf)
    have limits := Proofs.TradeRead.inLimits_of (sane.2.2.1 _ (markets f hf).1)
    have pos : (0 : UInt64) < (Proofs.TradeRead.orderOf f).qty := by
      rw [UInt64.lt_iff_toNat_lt, q]
      exact some
    have zero : (Proofs.TradeRead.orderOf f).price = 0 := by
      change UInt64.ofNat f.price = 0
      rw [price]
      rfl
    have nonflat : SIDE_SHORT ≠ SIDE_FLAT ∧ SIDE_LONG ≠ SIDE_FLAT := by decide
    have two_legs (x y : Rec.Leg) (hx : x.side ≠ SIDE_FLAT) (hy : y.side ≠ SIDE_FLAT)
        (h : (if x.side = SIDE_FLAT then 0 else 1) + (if y.side = SIDE_FLAT then 0 else 1) ≤
          (f.m c).activeLegs.toNat) : 2 ≤ (f.m c).activeLegs.toNat := by
      rw [ite_eq_right hx, ite_eq_right hy] at h
      exact h
    have le (x y : UInt64) (h : x.toNat ≤ y.toNat) : x ≤ y := UInt64.le_iff_toNat_le.mpr h
    have short (l : Rec.Leg) (h : l.side = SIDE_SHORT) : (Proofs.TradeRead.holding l).long = 0 ∧
        (Proofs.TradeRead.holding l).short = l.rawBasis := by
      unfold Proofs.TradeRead.holding
      rw [h]
      dsimp only
      exact ⟨ite_eq_right (show ¬ SIDE_SHORT = SIDE_LONG by decide), ite_eq_left rfl⟩
    have long (l : Rec.Leg) (h : l.side = SIDE_LONG) : (Proofs.TradeRead.holding l).short = 0 ∧
        (Proofs.TradeRead.holding l).long = l.rawBasis := by
      unfold Proofs.TradeRead.holding
      rw [h]
      dsimp only
      exact ⟨ite_eq_right (show ¬ SIDE_LONG = SIDE_SHORT by decide), ite_eq_left rfl⟩
    rcases (markets f hf).2 with ⟨x, y⟩ | ⟨x, y⟩
    · have is : Proofs.TradeRead.offerOf c a b f = ⟨Proofs.TradeRead.termsOf (f.m c), Proofs.TradeRead.orderOf f,
          Proofs.TradeRead.bookOf (f.m c), true, Proofs.TradeRead.holding (Proofs.TradeRead.legAt c a f.market),
          Proofs.TradeRead.holding (Proofs.TradeRead.legAt c b f.market)⟩ := by
        unfold Proofs.TradeRead.offerOf
        rw [decide_eq_true x]
      rw [x] at sideA holdA
      rw [y] at sideB holdB
      rw [is]
      refine ⟨limits, pos, zero, ?_, ?_, ?_, ?_, owed, ?_⟩
      all_goals simp only [TradeBatch.Offer.buyer, TradeBatch.Offer.seller, ite_true]
      · exact ⟨(short _ sideA).1, (long _ sideB).1⟩
      · exact ⟨le _ _ (Nat.le_trans (Nat.le_add_right ..) shorts), le _ _ (Nat.le_trans (Nat.le_add_left ..) longs)⟩
      · rw [q, (short _ sideA).2]
        exact holdA
      · rw [q, (long _ sideB).2]
        exact holdB
      · exact two_legs _ _ (sideA ▸ nonflat.1) (sideB ▸ nonflat.2) legs
    · have no : ¬ f.buyer = a := fun e => two (e.symm.trans x)
      have is : Proofs.TradeRead.offerOf c a b f = ⟨Proofs.TradeRead.termsOf (f.m c), Proofs.TradeRead.orderOf f,
          Proofs.TradeRead.bookOf (f.m c), false, Proofs.TradeRead.holding (Proofs.TradeRead.legAt c a f.market),
          Proofs.TradeRead.holding (Proofs.TradeRead.legAt c b f.market)⟩ := by
        unfold Proofs.TradeRead.offerOf
        rw [decide_eq_false no]
      rw [x] at sideA holdA
      rw [y] at sideB holdB
      rw [is]
      refine ⟨limits, pos, zero, ?_, ?_, ?_, ?_, owed, ?_⟩
      all_goals simp only [TradeBatch.Offer.buyer, TradeBatch.Offer.seller, Bool.false_eq_true, ite_false]
      · exact ⟨(short _ sideA).1, (long _ sideB).1⟩
      · exact ⟨le _ _ (Nat.le_trans (Nat.le_add_left ..) shorts), le _ _ (Nat.le_trans (Nat.le_add_right ..) longs)⟩
      · rw [q, (short _ sideA).2]
        exact holdA
      · rw [q, (long _ sideB).2]
        exact holdB
      · exact two_legs _ _ (sideB ▸ nonflat.2) (sideA ▸ nonflat.1) legs
  refine ⟨two, once, few, ⟨first, second⟩, markets, numbers, distinct, header, ⟨readyA.1, readyB.1⟩,
    fun h => absurd h Bool.false_ne_true, ?_⟩
  have fitsA : otherCredit c a (fills.map (·.market)) < 2 ^ 64 := Proofs.TradeRead.credit_fits sane backed first
  have fitsB : otherCredit c b (fills.map (·.market)) < 2 ^ 64 := Proofs.TradeRead.credit_fits sane backed second
  have word (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = min n (2 ^ 64 - 1) := by
    rw [UInt64.toNat_ofNat_of_lt' h]
    omega
  -- what each purse holds
  have sums (p : Pubkey) (isP : PortfolioOf c pid dex p) (ready : Ready c p fills) :
      ((fills.map fun f => (Proofs.TradeRead.legAt c p f.market).lockedMm.toNat).sum ≤
          (portfolioAt c p).totalLockedMm.toNat ∧
        (fills.map fun f => (Proofs.TradeRead.legAt c p f.market).cachedMm.toNat).sum ≤
          (portfolioAt c p).totalMm.toNat ∧
        (fills.map fun f => (Proofs.TradeRead.legAt c p f.market).cachedIm.toNat).sum ≤
          (portfolioAt c p).totalIm.toNat) ∧
      (fills.map fun f => f.debt c p).sum ≤ (portfolioAt c p).capital.toNat := by
    obtain ⟨h1, h2, h3⟩ := Proofs.TradeRead.header_eq sane isP
    rw [Proofs.TradeRead.header_sums sane isP once (·.lockedMm.toNat) rfl] at h1
    rw [Proofs.TradeRead.header_sums sane isP once (·.cachedMm.toNat) rfl] at h2
    rw [Proofs.TradeRead.header_sums sane isP once (·.cachedIm.toNat) rfl] at h3
    exact ⟨⟨by omega, by omega, by omega⟩, ready.2⟩
  have maps (g : TradeBatch.Offer → Nat) (h : Fill → Nat)
      (same : ∀ f ∈ fills, g (Proofs.TradeRead.offerOf c a b f) = h f) :
      ((fills.map (Proofs.TradeRead.offerOf c a b)).map g).sum = (fills.map h).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left same)
  have losses (f : Fill) (hf : f ∈ fills) :
      (Proofs.TradeRead.offerOf c a b f).lossOf (Proofs.TradeRead.offerOf c a b f).x = f.loss c a ∧
      (Proofs.TradeRead.offerOf c a b f).lossOf (Proofs.TradeRead.offerOf c a b f).y = f.loss c b := by
    have acc : Proofs.TradeRead.Two c pid dex f := ⟨sane, (portfolio f hf).1, (portfolio f hf).2,
      (by
        rcases (markets f hf).2 with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [x, y]
        · exact two
        · exact fun e => two e.symm), (markets f hf).1⟩
    have buyer := acc.gain_buyer.2
    have seller := acc.gain_seller.2
    rcases (markets f hf).2 with ⟨x, y⟩ | ⟨x, y⟩
    · rw [x] at buyer
      rw [y] at seller
      unfold Proofs.TradeRead.buyerHas at buyer
      unfold Proofs.TradeRead.sellerHas at seller
      rw [x] at buyer
      rw [y] at seller
      exact ⟨buyer, seller⟩
    · rw [x] at buyer
      rw [y] at seller
      unfold Proofs.TradeRead.buyerHas at buyer
      unfold Proofs.TradeRead.sellerHas at seller
      rw [x] at buyer
      rw [y] at seller
      exact ⟨seller, buyer⟩
  have lossA (f : Fill) (hf : f ∈ fills) :
      (Proofs.TradeRead.offerOf c a b f).lossOf (Proofs.TradeRead.offerOf c a b f).x -
        (Proofs.TradeRead.offerOf c a b f).x.lock.toNat = f.debt c a := by
    rw [(losses f hf).1]
    unfold Fill.debt
    rw [Proofs.TradeRead.legs_nat sane first f.market _ rfl]
    rfl
  have lossB (f : Fill) (hf : f ∈ fills) :
      (Proofs.TradeRead.offerOf c a b f).lossOf (Proofs.TradeRead.offerOf c a b f).y -
        (Proofs.TradeRead.offerOf c a b f).y.lock.toNat = f.debt c b := by
    rw [(losses f hf).2]
    unfold Fill.debt
    rw [Proofs.TradeRead.legs_nat sane second f.market _ rfl]
    rfl
  obtain ⟨partsA, debtA⟩ := sums a first readyA
  obtain ⟨partsB, debtB⟩ := sums b second readyB
  have run := Proofs.TradeReducing.trade_works (youngTaker := decide (YoungFor c a fills))
    (youngLp := decide (YoungFor c b fills))
    (otherTaker := UInt64.ofNat (otherCredit c a (fills.map (·.market))))
    (otherLp := UInt64.ofNat (otherCredit c b (fills.map (·.market))))
    (p := Proofs.TradeRead.purseOf c a) (q := Proofs.TradeRead.purseOf c b)
    (l := fills.map (Proofs.TradeRead.offerOf c a b)) (by rwa [List.length_map])
    (fun o ho => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ho
      exact reducing f hf)
    (by
      rw [maps (·.x.lock.toNat) _ fun _ _ => rfl, maps (·.x.mm.toNat) _ fun _ _ => rfl,
        maps (·.x.im.toNat) _ fun _ _ => rfl]
      exact partsA)
    (by
      rw [maps (·.y.lock.toNat) _ fun _ _ => rfl, maps (·.y.mm.toNat) _ fun _ _ => rfl,
        maps (·.y.im.toNat) _ fun _ _ => rfl]
      exact partsB)
    (MarginBound.header_small sane first) (MarginBound.header_small sane second) rfl rfl
    (by
      rw [maps (fun f => f.lossOf f.x - f.x.lock.toNat) _ lossA]
      exact debtA)
    (by
      rw [maps (fun f => f.lossOf f.y - f.y.lock.toNat) _ lossB]
      exact debtB)
    (by
      rw [UInt64.toNat_ofNat_of_lt' fitsA, maps (fun f => f.book.pool.cash.toNat + f.book.pool.insurance.toNat +
        f.book.fees.toNat) (fun f => (f.m c).realizedPool.toNat + (f.m c).insurance.toNat +
        (f.m c).rewardAccrued.toNat) fun _ _ => rfl]
      exact room sane backed first first second two (fun f hf => (markets f hf).1) once)
    (by
      rw [UInt64.toNat_ofNat_of_lt' fitsB, maps (fun f => f.book.pool.cash.toNat + f.book.pool.insurance.toNat +
        f.book.fees.toNat) (fun f => (f.m c).realizedPool.toNat + (f.m c).insurance.toNat +
        (f.m c).rewardAccrued.toNat) fun _ _ => rfl]
      exact room sane backed second first second two (fun f hf => (markets f hf).1) once)
  obtain ⟨r, run⟩ := run
  refine ⟨_, _, r, word _ fitsA, word _ fitsB, ?_⟩
  rw [show fills.map (Proofs.TradeDone.offerOf ⟨c, c, pid, dex, a, b, fills⟩) =
      fills.map (Proofs.TradeRead.offerOf c a b) from List.map_congr_left fun f _ => offerOf_eq f]
  exact run

end

/-- **An order that may only reduce never opens anything**: in an accepted trade, a trader with that flag neither opens
    nor takes over a contract. -/
theorem onlyReduces {d : Deal} {matcher : List Pubkey} (done : Proofs.TradeDone.Done d matcher) {f : Fill}
    (hf : f ∈ d.fills) :
    (f.buyerOnlyReduces → f.adds d.before f.buyer = 0) ∧
    (f.sellerOnlyReduces → f.seller ≠ f.buyer → f.adds d.before f.seller = 0) := by
  have h := (done.header f hf).reduces
  constructor
  · intro only
    have held := h.1 only
    unfold Fill.adds Fill.bothOpen Fill.handedOver Fill.bothClose
    split <;> rename_i who <;> simp at who <;> omega
  · intro only other
    have held := h.2 only
    unfold Fill.adds Fill.bothOpen Fill.handedOver Fill.bothClose
    split <;> rename_i who <;> simp [other] at who <;> omega

end Percolator.Core.Proofs.TradeCalls
