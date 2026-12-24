import Percolator.Core.Proofs.TradeDone
import Percolator.Core.Proofs.TradeEffects
import Percolator.Core.Proofs.PortfolioLegs
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.TradePurseExact
import Percolator.Core.Proofs.CreditSafe

/-!
# Sentences 1 to 11 of the trade, from `Done`

Each theorem is the body of one sentence of the trade's page, for one deal of a sane DEX.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole batch batch_iff)
open Percolator.Core.Proofs.TradePurse (topAll)
open Percolator.Core.Proofs.TradeFill (fillTaker_eq)

/-! ### Each fill -/

/-- Filling up the locks changes nothing but locks, and no lock gets larger than its maintenance margin. -/
theorem topped {α : Type} {p : Purse} {l : List Position} (short : ∀ x ∈ l, x.lock ≤ x.mm) (as : List α) (a : α)
    (y : Position) (h : (a, y) ∈ as.zip l) :
    ∃ lock, (a, { y with lock }) ∈ as.zip (topAll p l).2 ∧ y.lock ≤ lock ∧ lock ≤ y.mm := by
  induction l generalizing p as with
  | nil => simp at h
  | cons x l ih =>
    cases as with
    | nil => exact absurd h List.not_mem_nil
    | cons c as =>
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have le := UInt64.le_iff_toNat_le.mp (short y List.mem_cons_self)
        have s := Settle.sub_toNat le
        have m := Settle.least_toNat (y.mm - y.lock) p.free
        have b := y.mm.toNat_lt
        have t := Settle.add_toNat (a := y.lock) (b := Impl.Settle.least (y.mm - y.lock) p.free) (by omega)
        refine ⟨y.lock + Impl.Settle.least (y.mm - y.lock) p.free, List.mem_cons_self, ?_, ?_⟩
        · exact UInt64.le_iff_toNat_le.mpr (by omega)
        · exact UInt64.le_iff_toNat_le.mpr (by omega)
      · obtain ⟨lock, mem, low, high⟩ := ih (p := (Impl.TradeFill.topUp p x).1)
          (fun z hz => short z (List.mem_cons_of_mem _ hz)) as h
        exact ⟨lock, List.mem_cons_of_mem _ mem, low, high⟩

/-- What the calculation did in the market of fill `f`, and where it stands afterwards. -/
structure Filled (d : Deal) (f : Fill) (m' : Book) (a' b' : Position) (ta tb : Tally) (lockB lockS : UInt64) :
    Prop where
  run : (fill (termsOf (f.m d.before)) ⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ (bookOf (f.m d.before))
    (read d.before f.buyer f.market) (read d.before f.seller f.market)).eval = .ok (m', (a', ta), (b', tb))
  market : marketAt d.after f.market = marketWith (f.m d.before) m'
  buyer : Stored d.after f.buyer f.market (f.m d.before).marketId { a' with lock := lockB }
  seller : Stored d.after f.seller f.market (f.m d.before).marketId { b' with lock := lockS }
  locks : a'.lock ≤ lockB ∧ lockB ≤ a'.mm ∧ b'.lock ≤ lockS ∧ lockS ≤ b'.mm

theorem filled {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {f : Fill} (mem : f ∈ d.fills) :
    ∃ m' a' b' ta tb lockB lockS, Filled d f m' a' b' ta tb lockB lockS := by
  obtain ⟨oA, oB, rs, a, b, -, -, calc_, written⟩ := done.calculation
  simp only [whole, Scalar.eval_ok_bind] at calc_
  obtain ⟨-, -, cA, -, cB, -, run⟩ := calc_
  obtain ⟨offers, each, ⟨p1, p2, add1, settled1, top1, check1⟩, q1, q2, add2, settled2, top2, check2⟩ :=
    batch_iff.mp run
  have short : ∀ r ∈ rs, r.2.x.lock ≤ r.2.x.mm ∧ r.2.y.lock ≤ r.2.y.mm := by
    intro r hr
    have ran := each r hr
    unfold Offer.run at ran
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, fillTaker_eq] at ran
    obtain ⟨_, ⟨⟨m, u, v⟩, h, e1⟩, e2⟩ := ran
    have locks := (Proofs.TradeEffects.fill_settled h).choose_spec.choose_spec.choose_spec
    obtain ⟨-, -, -, -, -, l1, l2⟩ := locks
    subst e1
    rw [← e2]
    dsimp only
    split
    · exact ⟨l1, l2⟩
    · exact ⟨l2, l1⟩
  have e : rs.map (·.1) = d.fills.map (offerOf d) := offers
  obtain ⟨r, pair⟩ : ∃ r, (f, r) ∈ d.fills.zip rs := by
    obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp mem
    have len : rs.length = d.fills.length := by simpa using congrArg List.length e
    refine ⟨rs[n], List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, ?_⟩⟩
    rw [List.getElem_zip, at_]
  have mine : r ∈ rs ∧ r.1 = offerOf d f := by
    obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp pair
    rw [List.getElem_zip, Prod.mk.injEq] at at_
    rw [List.length_zip] at hn
    refine ⟨at_.2 ▸ List.getElem_mem _, ?_⟩
    have := congrArg (·[n]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show n < rs.length by omega),
      List.getElem?_eq_getElem (show n < d.fills.length by omega), Option.map_some, Option.some.injEq] at this
    rw [← at_.1, ← at_.2]
    exact this
  have written_ := written.markets (f, r) pair
  have ran := each r mine.1
  unfold Offer.run at ran
  rw [mine.2] at ran
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, fillTaker_eq] at ran
  obtain ⟨_, ⟨⟨m', u, v⟩, run_, e1⟩, e2⟩ := ran
  have locks := (Proofs.TradeEffects.fill_settled run_).choose_spec.choose_spec.choose_spec
  obtain ⟨-, -, -, -, -, l1, l2⟩ := locks
  have sides := (done.markets f mem).2
  have shortX : ∀ x ∈ rs.map (·.2.x), x.lock ≤ x.mm := fun x hx => by
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hx
    exact (short r' hr').1
  have shortY : ∀ x ∈ rs.map (·.2.y), x.lock ≤ x.mm := fun x hx => by
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hx
    exact (short r' hr').2
  have zipped (g : Result → Position) : (f, g r.2) ∈ d.fills.zip (rs.map fun r => g r.2) := by
    obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp pair
    rw [List.getElem_zip, Prod.mk.injEq] at at_
    rw [List.length_zip] at hn
    refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip, List.length_map]; omega, ?_⟩
    rw [List.getElem_zip, List.getElem_map, at_.1, at_.2]
  obtain ⟨lx, memX, lowX, highX⟩ := topped (p := p2) shortX d.fills f r.2.x (zipped (·.x))
  obtain ⟨ly, memY, lowY, highY⟩ := topped (p := q2) shortY d.fills f r.2.y (zipped (·.y))
  rw [top1] at memX
  rw [top2] at memY
  have sx := written.first.traded _ memX
  have sy := written.second.traded _ memY
  subst e1
  rw [← e2] at sx sy written_ lowX highX lowY highY
  dsimp only [offerOf] at sx sy written_ lowX highX lowY highY run_
  rcases sides with ⟨hb, hs⟩ | ⟨hb, hs⟩
  · have buys : (decide (f.buyer = d.a)) = true := decide_eq_true hb
    simp only [buys, ite_true] at run_ sx sy written_ lowX highX lowY highY
    rw [← hb] at sx run_
    rw [← hs] at sy run_
    exact ⟨_, _, _, _, _, lx, ly, run_, written_.2, sx, sy, lowX, highX, lowY, highY⟩
  · have buys : (decide (f.buyer = d.a)) = false := decide_eq_false (hb ▸ done.two.symm)
    simp only [buys, Bool.false_eq_true, ite_false] at run_ sx sy written_ lowX highX lowY highY
    rw [← hs] at sx run_
    rw [← hb] at sy run_
    exact ⟨_, _, _, _, _, ly, lx, run_, written_.2, sy, sx, lowY, highY, lowX, highX⟩

/-! ### Positions, as the sentences read them -/

/-- In a sane DEX a portfolio has at most one record for a market. -/
theorem one_record {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    legsIn c p k = [] ∨ ∃ l, legsIn c p k = [l] ∧ l ∈ positions c p ∧ l.market = k := by
  obtain ⟨-, -, once, each⟩ := sane.2.1 p is
  have sub : legsIn c p k = (positions c p).filter (·.market = k) := rfl
  have all : ∀ l ∈ legsIn c p k, l ∈ positions c p ∧ l.market = k := fun l hl => by
    rw [sub, List.mem_filter] at hl
    exact ⟨hl.1, of_decide_eq_true hl.2⟩
  have nodup : ((legsIn c p k).map (·.marketId)).Nodup := by
    rw [sub]
    exact once.sublist (List.filter_sublist.map _)
  cases e : legsIn c p k with
  | nil => exact .inl rfl
  | cons l rest =>
    have ml := all l (e ▸ List.mem_cons_self)
    cases rest with
    | nil => exact .inr ⟨l, rfl, ml⟩
    | cons l' rest =>
      have ml' := all l' (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have i1 := (each l ml.1).2.1
      have i2 := (each l' ml'.1).2.1
      rw [ml.2] at i1
      rw [ml'.2] at i2
      rw [e, List.map_cons, List.map_cons, List.nodup_cons] at nodup
      exact absurd (List.mem_cons.mpr (.inl (i1.trans i2.symm))) nodup.1

/-- The words read a market through the same numbers as the calculation. -/
theorem contracts_eq (l : Rec.Leg) (m : Rec.Market) (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) :
    contracts l m = if l.side = SIDE_LONG then Proofs.TradeEffects.heldOf (bookOf m).long l.rawBasis
      else Proofs.TradeEffects.heldOf (bookOf m).short l.rawBasis := by
  unfold contracts sideUnits sideContracts Proofs.TradeEffects.heldOf Proofs.TradeSides.worth bookOf
  rcases side with h | h
  · simp only [h, beq_self_eq_true, ite_true, UInt64.le_iff_toNat_le]
  · have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
    simp only [h, beq_eq_false_iff_ne.mpr ne, ne, Bool.false_eq_true, ite_false, UInt64.le_iff_toNat_le]

theorem heldOf_nothing (s : Impl.Settle.Side) : Proofs.TradeEffects.heldOf s 0 = 0 := by
  unfold Proofs.TradeEffects.heldOf Proofs.TradeSides.worth
  split
  · rfl
  · rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]

/-- A record that holds the calculation's position reads as that position. -/
theorem position_of_record {l : Rec.Leg} {m : Rec.Market}
    (flat : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) :
    (if l.side = SIDE_LONG then (contracts l m : Int) else if l.side = SIDE_SHORT then -(contracts l m : Int) else 0) =
      Proofs.TradeEffects.position (bookOf m) (positionOf l) := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  unfold Proofs.TradeEffects.position positionOf
  rcases flat with h | h | h
  · simp only [h, d.1, d.2.1, ite_false, heldOf_nothing]
    rfl
  · simp only [h, d.2.2.2, ite_true, ite_false, heldOf_nothing, contracts_eq l m (.inl h)]
    omega
  · simp only [h, d.2.2.1, ite_true, ite_false, heldOf_nothing, contracts_eq l m (.inr h)]
    omega

/-- The position before the trade. -/
theorem position_before {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    position c p k = Proofs.TradeEffects.position (bookOf (marketAt c k)) (read c p k) := by
  unfold position read
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · simp only [e, List.map_nil, List.sum_nil, Proofs.TradeEffects.position, heldOf_nothing]
    rfl
  · have flat := ((sane.2.1 p is).2.2.2 l mem).2.2.2.1
    simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    exact position_of_record flat

/-- The position after the trade, from what is stored. -/
theorem position_after {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} {m : Book} {old : Rec.Market}
    (stored : Stored c p k id y) (market : marketAt c k = marketWith old m) (oneSide : y.long = 0 ∨ y.short = 0) :
    position c p k = Proofs.TradeEffects.position m y := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have long : (bookOf (marketAt c k)).long.contracts = m.long.contracts ∧
      (bookOf (marketAt c k)).long.units = m.long.units ∧
      (bookOf (marketAt c k)).short.contracts = m.short.contracts ∧
      (bookOf (marketAt c k)).short.units = m.short.units := by
    rw [market]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have same (u v : UInt64) : Proofs.TradeEffects.heldOf (bookOf (marketAt c k)).long u =
      Proofs.TradeEffects.heldOf m.long u ∧ Proofs.TradeEffects.heldOf (bookOf (marketAt c k)).short v =
      Proofs.TradeEffects.heldOf m.short v := by
    unfold Proofs.TradeEffects.heldOf
    rw [long.1, long.2.1, long.2.2.1, long.2.2.2]
    exact ⟨rfl, rfl⟩
  unfold Stored at stored
  unfold position
  split at stored
  · rename_i gone
    simp only [stored, List.map_nil, List.sum_nil, Proofs.TradeEffects.position, gone.1, gone.2.1, heldOf_nothing]
    rfl
  · obtain ⟨l, e, holds⟩ := stored
    have flat : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT := by
      rw [holds.side]
      split
      · exact .inr (.inl rfl)
      · split
        · exact .inr (.inr rfl)
        · exact .inl rfl
    have units : (positionOf l).long = y.long ∧ (positionOf l).short = y.short := by
      unfold positionOf
      dsimp only
      rw [holds.side, holds.numbers.1]
      by_cases a : y.long = 0
      · have z : (0 : UInt64) + y.short = y.short := UInt64.zero_add _
        by_cases b : y.short = 0
        · simp only [a, b, ne_eq, not_true_eq_false, ite_false, d.1, d.2.1, and_self]
        · simp only [a, b, ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true, d.2.2.1, z, and_self]
      · have b : y.short = 0 := oneSide.resolve_left a
        simp only [a, b, ne_eq, not_false_eq_true, ite_true, d.2.2.2, ite_false, UInt64.add_zero, and_self]
    simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    rw [position_of_record flat]
    unfold Proofs.TradeEffects.position
    rw [units.1, units.2, (same y.long y.short).1, (same y.long y.short).2]

/-- A sane market and the positions of two portfolios in it. -/
theorem sound_of {c : Chain} {pid dex a b k : Pubkey} (sane : Sane c pid dex) (pa : PortfolioOf c pid dex a)
    (pb : PortfolioOf c pid dex b) (ne : a ≠ b) (isM : MarketOf c pid dex k) :
    Proofs.TradeEffects.Sound (bookOf (marketAt c k)) (read c a k) (read c b k) := by
  have limits := sane.2.2.1 k isM
  obtain ⟨-, -, -, longCut, shortCut, -⟩ := limits
  have one (p : Pubkey) : (read c p k).long = 0 ∨ (read c p k).short = 0 := by
    unfold read
    split
    · rename_i l _ _
      unfold positionOf
      dsimp only
      by_cases h : l.side = SIDE_LONG
      · have ne : SIDE_LONG ≠ SIDE_SHORT := by decide
        exact .inr (by simp only [h, ne, ite_false])
      · exact .inl (by simp only [h, ite_false])
    · exact .inl rfl
  refine ⟨⟨longCut, shortCut⟩, ⟨one _, one _⟩, ?_⟩
  have sums := sane.1 [a, b] (by simpa using ne) (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact pa
    · rw [List.mem_singleton.mp hq]
      exact pb) k isM
  have held (p : Pubkey) (is : PortfolioOf c pid dex p) :
      (read c p k).long.toNat =
        (((positions c p).filter (·.market = k)).map (Positions.units SIDE_LONG)).sum ∧
      (read c p k).short.toNat =
        (((positions c p).filter (·.market = k)).map (Positions.units SIDE_SHORT)).sum := by
    have e : (positions c p).filter (·.market = k) = legsIn c p k := rfl
    rw [e]
    unfold read
    rcases one_record (k := k) sane is with h | ⟨l, h, -, -⟩
    · simp only [h, List.map_nil, List.sum_nil]
      exact ⟨rfl, rfl⟩
    · simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Positions.units,
        positionOf]
      exact ⟨by split <;> rfl, by split <;> rfl⟩
  have a := held a pa
  have b := held b pb
  unfold heldIn at sums
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at sums
  have l := sums.1
  have s := sums.2.1
  rw [← a.1, ← b.1] at l
  rw [← a.2, ← b.2] at s
  exact ⟨l, s⟩

/-- A sane market and the two positions in it. -/
theorem sound {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) : Proofs.TradeEffects.Sound (bookOf (f.m d.before))
      (read d.before f.buyer f.market) (read d.before f.seller f.market) := by
  have isM := (done.markets f mem).1
  rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact sound_of sane done.records.1 done.records.2 done.two isM
  · exact sound_of sane done.records.2 done.records.1 done.two.symm isM

/-! ### The sentences about contracts: 1, 2 and 7 -/

/-- What one fill did to the contracts, in the words of the sentences. -/
structure Contracts (d : Deal) (f : Fill) : Prop where
  moved : ∃ e g : Int, position d.after f.buyer f.market = position d.before f.buyer f.market + f.qty + e ∧
    position d.after f.seller f.market = position d.before f.seller f.market - f.qty + g ∧
    e.natAbs ≤ 1 ∧ g.natAbs ≤ 1 ∧ (f.Uncut d.before → e = 0 ∧ g = 0)
  interest : let m := f.m d.before; let m' := f.m d.after
    m'.oiLong.toNat + f.bothClose d.before = m.oiLong.toNat + f.bothOpen d.before ∧
    m'.oiShort.toNat + f.bothClose d.before = m.oiShort.toNat + f.bothOpen d.before
  reduces : (f.buyerOnlyReduces → position d.after f.buyer f.market ≤ 0) ∧
    (f.sellerOnlyReduces → 0 ≤ position d.after f.seller f.market)

theorem contracts_moved {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) : Contracts d f := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := sound done sane mem
  have header := done.header f mem
  have who := (done.markets f mem).2
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have after := Proofs.TradeEffects.one_side_after fd.run so
  have pb := position_after fd.buyer fd.market after.1
  have ps := position_after fd.seller fd.market after.2
  have eb := position_before (k := f.market) sane isB.1
  have es := position_before (k := f.market) sane isB.2
  have locked (y : Position) (lock : UInt64) :
      Proofs.TradeEffects.position m' { y with lock } = Proofs.TradeEffects.position m' y := rfl
  rw [locked] at pb ps
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  obtain ⟨closes, opens, -, isCloses, isOpens, longs, shorts, e, g, m1, m2, e1, e2, g1, g2, uncut⟩ :=
    Proofs.TradeEffects.moves fd.run so
  dsimp only at isCloses isOpens m1 m2 uncut
  rw [qty] at isCloses isOpens m1 m2
  have buyerShort : (-position d.before f.buyer f.market).toNat =
      Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short := by
    have m : marketAt d.before f.market = f.m d.before := rfl
    rw [eb, m]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.1 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sellerLong : (position d.before f.seller f.market).toNat =
      Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long := by
    have m : marketAt d.before f.market = f.m d.before := rfl
    rw [es, m]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.2 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have bc : f.bothClose d.before = closes := by
    unfold Fill.bothClose
    rw [buyerShort, sellerLong, isCloses]
  have bo : f.bothOpen d.before = opens := by
    unfold Fill.bothOpen Fill.handedOver
    rw [bc, buyerShort, sellerLong, isOpens]
  refine ⟨⟨e, g, ?_, ?_, by omega, by omega, fun u => uncut ?_⟩, ?_, ?_, ?_⟩
  · rw [pb, eb]
    exact m1
  · rw [ps, es]
    exact m2
  · exact u
  · dsimp only
    have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
    rw [now, bc, bo]
    exact ⟨longs, shorts⟩
  · intro only
    have short := header.reduces.1 only
    have only' := (Proofs.TradeEffects.only_reduce fd.run so).1 (by
      rw [qty, ← buyerShort]
      omega)
    rw [pb]
    unfold Proofs.TradeEffects.position
    rw [only', heldOf_nothing]
    omega
  · intro only
    have long := header.reduces.2 only
    have only' := (Proofs.TradeEffects.only_reduce fd.run so).2 (by
      rw [qty, ← sellerLong]
      omega)
    rw [ps]
    unfold Proofs.TradeEffects.position
    rw [only', heldOf_nothing]
    omega

/-! ### Sentence 1, whole -/

theorem divUp_eq (a b : Nat) (hb : 0 < b) : divUp a b = Proofs.Settle.ceilDiv a b := by
  unfold divUp Proofs.Settle.ceilDiv
  split
  · rename_i h
    rcases h with h | h
    · subst h
      rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    · omega
  · rfl

/-- 1. Only what order and market allow. -/
theorem onlyWhatFits {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    ∀ f ∈ d.fills, f.Fits d.before ∧ (f.buyerOnlyReduces → position d.after f.buyer f.market ≤ 0) ∧
      (f.sellerOnlyReduces → 0 ≤ position d.after f.seller f.market) := by
  intro f mem
  obtain ⟨⟨e, g, -⟩, interest, reduces⟩ := contracts_moved done sane mem
  refine ⟨?_, reduces⟩
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have header := done.header f mem
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  have maxPrice : MAX_PRICE.toNat < 2 ^ 64 := MAX_PRICE.toNat_lt
  have price : (UInt64.ofNat f.price).toNat = f.price := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt header.sizes.2 maxPrice)
  obtain ⟨short, long, hs, hl, pos, near, active, limits⟩ := Proofs.TradeEffects.fill_fits fd.run
  dsimp only at near active limits pos
  have so := sound done sane mem
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have market : marketAt d.before f.market = f.m d.before := rfl
  have buyerShort : (-position d.before f.buyer f.market).toNat = short.toNat := by
    rw [position_before sane isB.1, market, hs]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.1 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sellerLong : (position d.before f.seller f.market).toNat = long.toNat := by
    rw [position_before sane isB.2, market, hl]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.2 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have closes : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).closes.toNat = f.bothClose d.before := by
    unfold Fill.bothClose
    rw [(Proofs.TradeMoney.split_ok _ short long).1, qty, buyerShort, sellerLong]
  have all : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).closes = UInt64.ofNat f.qty ↔
      f.bothClose d.before = f.qty := by
    rw [← UInt64.toNat_inj, closes, qty]
  have sum := (Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) short long).2.2
  have over := (Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) short long).2.1
  have opens : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens.toNat = f.bothOpen d.before := by
    unfold Fill.bothOpen Fill.handedOver
    rw [← closes, buyerShort, sellerLong]
    omega
  have noOpens : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens = 0 ↔ f.bothOpen d.before = 0 := by
    rw [← UInt64.toNat_inj, opens]
    rfl
  have active_ : 0 < f.bothOpen d.before → (f.m d.before).status = STATUS_ACTIVE := fun more => by
    have a : (termsOf (f.m d.before)).active = true := active.resolve_left fun z => by
      rw [noOpens] at z
      omega
    exact beq_iff_eq.mp a
  have mark : (termsOf (f.m d.before)).mark = (f.m d.before).markPrice := rfl
  have chosen : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark).toNat =
      if f.price = 0 then f.mark d.before else f.price := by
    unfold pick
    by_cases z : f.price = 0
    · have : UInt64.ofNat f.price = 0 := by rw [z]; rfl
      rw [this, ite_eq_left z]
      rfl
    · have : UInt64.ofNat f.price ≠ 0 := fun h => z (by rw [← price, h]; rfl)
      rw [ite_eq_right z, show (UInt64.ofNat f.price != 0) = true by simpa using this, ite_eq_left rfl, price]
  unfold Fill.Fits
  refine ⟨?_, header.sizes.2, header.market.1, header.market.2, header.reduces.1, header.reduces.2, active_,
    header.young, fun priced more => ?_, fun more oi mem_ => ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, qty] at pos
    exact pos
  · have h := near.resolve_left fun z => by
      rw [all] at z
      omega
    rw [chosen, ite_eq_right priced] at h
    have limits := sane.2.2.1 f.market (done.markets f mem).1
    obtain ⟨-, -, -, -, -, -, -, -, bands, -⟩ := limits
    have width : ((termsOf (f.m d.before)).imBps - (termsOf (f.m d.before)).mmBps).toNat =
        (f.m d.before).imBps.toNat - (f.m d.before).mmBps.toNat :=
      Settle.sub_toNat (UInt64.le_iff_toNat_le.mp bands.2)
    rw [width] at h
    exact h
  · have some : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens ≠ 0 := fun z => by
      rw [noOpens] at z
      omega
    obtain ⟨l1, l2, l3, l4, value⟩ := limits.resolve_left some
    have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
    dsimp only at interest
    rw [now] at interest
    have longs : m'.long.contracts.toNat + f.bothClose d.before = (f.m d.before).oiLong.toNat + f.bothOpen d.before :=
      interest.1
    have shorts : m'.short.contracts.toNat + f.bothClose d.before =
        (f.m d.before).oiShort.toNat + f.bothOpen d.before := interest.2
    have most : (f.m d.before).maxOi = (termsOf (f.m d.before)).maxContracts := rfl
    rw [UInt64.le_iff_toNat_le, ← most] at l1 l2
    rw [UInt64.le_iff_toNat_le] at l3 l4
    have scale : 0 < POS_SCALE.toNat := by decide
    have priced : f.mark d.before = (termsOf (f.m d.before)).mark.toNat := rfl
    have bound (n : Nat) (h : n ≤ max m'.long.contracts.toNat m'.short.contracts.toNat) :
        divUp (n * f.mark d.before) POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat := by
      rw [divUp_eq _ _ scale, priced]
      refine Nat.le_trans ?_ value
      unfold Proofs.Settle.ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _)
    rcases List.mem_cons.mp mem_ with rfl | mem_
    · have e : (f.m d.before).oiLong.toNat + f.bothOpen d.before - f.bothClose d.before =
          m'.long.contracts.toNat := by omega
      dsimp only
      rw [e]
      exact ⟨l1, l3, bound _ (Nat.le_max_left ..)⟩
    · rw [List.mem_singleton.mp mem_]
      have e : (f.m d.before).oiShort.toNat + f.bothOpen d.before - f.bothClose d.before =
          m'.short.contracts.toNat := by omega
      dsimp only
      rw [e]
      exact ⟨l2, l4, bound _ (Nat.le_max_right ..)⟩

/-! ### What the price did, in the words of the sentences -/

theorem loss_in_words {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (pool : Impl.Settle.Pool) (m : Rec.Market) (_hm : m = marketAt c k) (a : Position) (ha : a = read c p k) :
    Proofs.Settle.booked (Proofs.TradeEffects.indexOf (bookOf m) a) pool (Proofs.TradeReduces.asTrader a) =
      ((legsIn c p k).map (Audit.PortfolioText.resultOf m pool.owed.toNat)).sum ∧
    (a.unpaid.toNat : Int) = unpaid c p k := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have small := pool.owed.toNat_lt
  have nothing (k : UInt64) (x : Impl.Settle.Trader) (u : x.units = 0) (g : x.unpaid = 0) :
      Proofs.Settle.booked k pool x = 0 := by
    have z : (0 : UInt64).toNat = 0 := rfl
    have zero : Proofs.Settle.accrued k x = 0 := by
      unfold Proofs.Settle.accrued
      rw [u, z, Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
    unfold Proofs.Settle.booked
    rw [zero, g, z]
    omega
  unfold unpaid
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · have none : a = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
      rw [ha]
      unfold read
      rw [e]
    rw [e, none]
    exact ⟨nothing _ _ (UInt64.add_zero _) rfl, rfl⟩
  · have shape := (sane.2.1 p is).2.2.2 l mem
    have flat := shape.2.2.2.1
    have empty := shape.2.2.2.2.1
    have one : a = positionOf l := by
      rw [ha]
      unfold read
      rw [e]
    rw [e, one]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    refine ⟨?_, rfl⟩
    rcases flat with h | h | h
    · have units : (positionOf l).long + (positionOf l).short = 0 := by
        unfold positionOf
        simp only [h, d.1, d.2.1, ite_false]
        rfl
      have r : Audit.PortfolioText.resultOf m pool.owed.toNat l = 0 := by
        unfold Audit.PortfolioText.resultOf
        simp only [h, ite_true]
      have z : (0 : UInt64).toNat = 0 := rfl
      have zero : Proofs.Settle.accrued (Proofs.TradeEffects.indexOf (bookOf m) (positionOf l))
          (Proofs.TradeReduces.asTrader (positionOf l)) = 0 := by
        unfold Proofs.Settle.accrued Proofs.TradeReduces.asTrader
        dsimp only
        rw [units, z, Int.natCast_zero, Int.zero_mul, Int.zero_ediv]
      have g := (positionOf l).unpaid.toNat_lt
      have own : (Proofs.TradeReduces.asTrader (positionOf l)).unpaid = (positionOf l).unpaid := rfl
      have room : max pool.owed.toNat (positionOf l).unpaid.toNat ≤ 2 ^ 64 - 1 := by omega
      rw [r]
      unfold Proofs.Settle.booked
      rw [zero, own]
      omega
    all_goals
      have some : l.rawBasis ≠ 0 := fun z => by
        have := empty.mpr z
        rw [h] at this
        first | exact d.1 this.symm | exact d.2.1 this.symm
      have notFlat : l.side ≠ SIDE_FLAT := fun z => some (empty.mp z)
      have units : (positionOf l).long + (positionOf l).short = l.rawBasis := by
        unfold positionOf
        simp only [h, d.2.2.1, d.2.2.2, ite_true, ite_false, UInt64.add_zero, UInt64.zero_add]
      have index : Proofs.TradeEffects.indexOf (bookOf m) (positionOf l) = Audit.Positions.index m l.side := by
        unfold Proofs.TradeEffects.indexOf positionOf Audit.Positions.index pick
        simp only [h, d.2.2.1, ite_true, ite_false]
        first
          | rw [show (l.rawBasis != 0) = true by simpa using some, ite_eq_left rfl]
            rfl
          | rfl
      unfold Audit.PortfolioText.resultOf Proofs.Settle.booked Proofs.Settle.accrued Proofs.TradeReduces.asTrader
      rw [ite_eq_right notFlat, index]
      dsimp only
      rw [units]
      have room : ((most - max pool.owed.toNat l.posPnl.toNat : Nat) : Int) =
          2 ^ 64 - 1 - (max pool.owed.toNat l.posPnl.toNat : Nat) := by
        have := l.posPnl.toNat_lt
        unfold most
        omega
      have top : (most : Int) = 2 ^ 64 - 1 := rfl
      rw [room, top]
      rfl

/-- The two pools that `book` sees: the market's for the buyer, and the one after the buyer for the seller. -/
theorem result_in_words {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) :
    let m := f.m d.before
    let a := read d.before f.buyer f.market
    let b := read d.before f.seller f.market
    let owed' : Impl.Settle.Pool := { (bookOf m).pool with
      owed := UInt64.ofNat (m.totalPosPnl.toNat - a.unpaid.toNat +
        Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf m) a) (bookOf m).pool
          (Proofs.TradeReduces.asTrader a)) }
    (f.gain d.before f.buyer = Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf m) a) (bookOf m).pool
        (Proofs.TradeReduces.asTrader a) ∧
      f.loss d.before f.buyer = Proofs.TradeWorks.lossOf (Proofs.TradeEffects.indexOf (bookOf m) a) (bookOf m).pool
        (Proofs.TradeReduces.asTrader a)) ∧
    f.gain d.before f.seller = Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf m) b) owed'
      (Proofs.TradeReduces.asTrader b) ∧
    f.loss d.before f.seller = Proofs.TradeWorks.lossOf (Proofs.TradeEffects.indexOf (bookOf m) b) owed'
      (Proofs.TradeReduces.asTrader b) := by
  intro m a b owed'
  have hm : m = marketAt d.before f.market := rfl
  have ha : a = read d.before f.buyer f.market := rfl
  have hb : b = read d.before f.seller f.market := rfl
  have ho : owed' = { (bookOf m).pool with
      owed := UInt64.ofNat (m.totalPosPnl.toNat - a.unpaid.toNat +
        Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf m) a) (bookOf m).pool
          (Proofs.TradeReduces.asTrader a)) } := rfl
  have so : Proofs.TradeEffects.Sound (bookOf m) a b := sound done sane mem
  have hm' : f.m d.before = m := rfl
  clear_value m a b owed'
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have other : f.seller ≠ f.buyer := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.two.symm
    · exact done.two
  have wa : Proofs.Settle.booked (Proofs.TradeEffects.indexOf (bookOf m) a) (bookOf m).pool
      (Proofs.TradeReduces.asTrader a) = ((legsIn d.before f.buyer f.market).map
        (Audit.PortfolioText.resultOf m (bookOf m).pool.owed.toNat)).sum ∧
      (a.unpaid.toNat : Int) = unpaid d.before f.buyer f.market :=
    loss_in_words (k := f.market) sane isB.1 (bookOf m).pool m hm a ha
  have wb : Proofs.Settle.booked (Proofs.TradeEffects.indexOf (bookOf m) b) owed'
      (Proofs.TradeReduces.asTrader b) = ((legsIn d.before f.seller f.market).map
        (Audit.PortfolioText.resultOf m owed'.owed.toNat)).sum ∧
      (b.unpaid.toNat : Int) = unpaid d.before f.seller f.market :=
    loss_in_words (k := f.market) sane isB.2 owed' m hm b hb
  have market : marketAt d.before f.market = m := hm.symm
  have owedA : (bookOf m).pool.owed.toNat = m.totalPosPnl.toNat := rfl
  have own (x : Position) : (Proofs.TradeReduces.asTrader x).unpaid = x.unpaid := rfl
  have unpaidB : (b.unpaid.toNat : Int) = unpaid d.before f.seller f.market := wb.2
  have buyer : f.result d.before f.buyer =
      Proofs.Settle.booked (Proofs.TradeEffects.indexOf (bookOf m) a) (bookOf m).pool
        (Proofs.TradeReduces.asTrader a) := by
    rw [wa.1]
    unfold Fill.result
    rw [ite_eq_left rfl]
    dsimp only
    rw [hm', owedA]
  have gainBuyer : f.gain d.before f.buyer = Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf m) a)
      (bookOf m).pool (Proofs.TradeReduces.asTrader a) := by
    unfold Fill.gain Proofs.TradeCredit.gainOf
    rw [buyer, ← wa.2, own a]
  have heldA : a.unpaid.toNat ≤ m.totalPosPnl.toNat := by
    have sums := sane.1 [f.buyer] (by simp) (fun q hq => by
      rw [List.mem_singleton.mp hq]; exact isB.1) f.market (done.markets f mem).1
    have owns := sums.2.2.1
    unfold heldIn at owns
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at owns
    have : a.unpaid.toNat = (((positions d.before f.buyer).filter (·.market = f.market)).map
        (·.posPnl.toNat)).sum := by
      rw [ha]
      have e : (positions d.before f.buyer).filter (·.market = f.market) = legsIn d.before f.buyer f.market := rfl
      rw [e]
      unfold read
      rcases one_record (k := f.market) sane isB.1 with h | ⟨l, h, -, -⟩
      · simp only [h, List.map_nil, List.sum_nil]
        rfl
      · simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, positionOf]
    rw [market] at owns
    omega
  have fits : m.totalPosPnl.toNat - a.unpaid.toNat +
      Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf m) a) (bookOf m).pool
        (Proofs.TradeReduces.asTrader a) < 2 ^ 64 := by
    have t := m.totalPosPnl.toNat_lt
    have u := a.unpaid.toNat_lt
    unfold Proofs.TradeCredit.gainOf Proofs.Settle.booked
    rw [own a, owedA]
    omega
  have owedB : owed'.owed.toNat = (m.totalPosPnl.toNat - (unpaid d.before f.buyer f.market).toNat +
      0) - 0 + Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf m) a) (bookOf m).pool
        (Proofs.TradeReduces.asTrader a) := by
    rw [ho]
    change (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits, ← wa.2]
    simp only [Int.toNat_natCast, Nat.add_zero, Nat.sub_zero]
  have seller : f.result d.before f.seller =
      Proofs.Settle.booked (Proofs.TradeEffects.indexOf (bookOf m) b) owed' (Proofs.TradeReduces.asTrader b) := by
    rw [wb.1]
    unfold Fill.result
    rw [ite_eq_right other]
    dsimp only
    have same : (((m.totalPosPnl.toNat : Int) - unpaid d.before f.buyer f.market +
        max 0 (unpaid d.before f.buyer f.market + ((legsIn d.before f.buyer f.market).map
          (Audit.PortfolioText.resultOf m m.totalPosPnl.toNat)).sum)).toNat) = owed'.owed.toNat := by
      have g : (Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf m) a) (bookOf m).pool
          (Proofs.TradeReduces.asTrader a)) = (unpaid d.before f.buyer f.market +
            ((legsIn d.before f.buyer f.market).map
              (Audit.PortfolioText.resultOf m m.totalPosPnl.toNat)).sum).toNat := by
        unfold Proofs.TradeCredit.gainOf
        rw [own a, wa.1, wa.2, owedA]
      have held : (unpaid d.before f.buyer f.market).toNat ≤ m.totalPosPnl.toNat ∧
          0 ≤ unpaid d.before f.buyer f.market := by
        have u := wa.2
        omega
      obtain ⟨h1, h2⟩ := held
      rw [owedB, g]
      generalize unpaid d.before f.buyer f.market = u at h1 h2 ⊢
      generalize ((legsIn d.before f.buyer f.market).map
        (Audit.PortfolioText.resultOf m m.totalPosPnl.toNat)).sum = r
      omega
    rw [hm', same]
  refine ⟨⟨gainBuyer, ?_⟩, ?_, ?_⟩
  · unfold Fill.loss Proofs.TradeWorks.lossOf
    rw [buyer, ← wa.2, own a]
  · unfold Fill.gain Proofs.TradeCredit.gainOf
    rw [seller, ← wb.2, own b]
  · unfold Fill.loss Proofs.TradeWorks.lossOf
    rw [seller, ← wb.2, own b]

/-! ### Sentence 6: gains, both or none -/

theorem unpaid_after {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} (stored : Stored c p k id y) :
    unpaid c p k = (y.unpaid.toNat : Int) := by
  unfold Stored at stored
  unfold unpaid
  split at stored
  · rename_i gone
    rw [stored, gone.2.2]
    rfl
  · obtain ⟨l, e, holds⟩ := stored
    rw [e]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, holds.numbers.2.2.1]

/-- What one fill did to the unpaid gains, for the buyer and the seller. -/
theorem gains_both_or_none {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) :
    ((unpaid d.after f.buyer f.market = 0 ∧ unpaid d.after f.seller f.market = 0) ∨
      (unpaid d.after f.buyer f.market = f.gain d.before f.buyer ∧
        unpaid d.after f.seller f.market = f.gain d.before f.seller)) ∧
    (f.m d.after).totalPosPnl.toNat + unpaid d.before f.buyer f.market + unpaid d.before f.seller f.market =
      (f.m d.before).totalPosPnl.toNat + unpaid d.after f.buyer f.market + unpaid d.after f.seller f.market := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have words := result_in_words done sane mem
  dsimp only at words
  obtain ⟨⟨gainB_, -⟩, gainS_, -⟩ := words
  obtain ⟨p1, x, debt, booked_, both, owed⟩ := Proofs.TradeEffects.fill_gains fd.run
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have beforeB := (loss_in_words (k := f.market) sane isB.1 (bookOf (f.m d.before)).pool (f.m d.before) rfl
    _ rfl).2
  have beforeS := (loss_in_words (k := f.market) sane isB.2 (bookOf (f.m d.before)).pool (f.m d.before) rfl
    _ rfl).2
  have afterB : unpaid d.after f.buyer f.market = (a'.unpaid.toNat : Int) := by
    exact unpaid_after (y := { a' with lock := lockB }) fd.buyer
  have afterS : unpaid d.after f.seller f.market = (b'.unpaid.toNat : Int) := by
    exact unpaid_after (y := { b' with lock := lockS }) fd.seller
  have p1owed := Proofs.CreditSafe.book_owed booked_
  have trader := Proofs.TradeCredit.book_trader booked_
  have market : (f.m d.after).totalPosPnl = m'.pool.owed := by
    have e : f.m d.after = marketWith (f.m d.before) m' := fd.market
    rw [e]
    rfl
  have own (y : Position) : (Proofs.TradeReduces.asTrader y).unpaid = y.unpaid := rfl
  have owedA : (bookOf (f.m d.before)).pool.owed = (f.m d.before).totalPosPnl := rfl
  rw [own, owedA] at p1owed
  rw [trader.1] at p1owed
  have sellerPool (q : Impl.Settle.Pool) (h : q.owed = p1.owed) (k : UInt64) (y : Impl.Settle.Trader) :
      Proofs.TradeCredit.gainOf k q y = Proofs.TradeCredit.gainOf k p1 y := by
    unfold Proofs.TradeCredit.gainOf
    rw [Proofs.TradeCredit.booked_owed h]
  refine ⟨?_, ?_⟩
  · rw [afterB, afterS]
    rcases both with ⟨z1, z2⟩ | ⟨g1, g2⟩
    · exact .inl ⟨by rw [z1]; rfl, by rw [z2]; rfl⟩
    · refine .inr ⟨by rw [gainB_, g1], ?_⟩
      rw [gainS_, g2]
      refine congrArg Nat.cast (sellerPool _ ?_ _ _).symm
      apply UInt64.toNat_inj.mp
      change (UInt64.ofNat _).toNat = _
      rw [UInt64.toNat_ofNat']
      have small := p1.owed.toNat_lt
      have held : (read d.before f.buyer f.market).unpaid.toNat ≤ (f.m d.before).totalPosPnl.toNat := by
        have sums := sane.1 [f.buyer] (by simp) (fun q hq => by
          rw [List.mem_singleton.mp hq]; exact isB.1) f.market (done.markets f mem).1
        have owns := sums.2.2.1
        unfold heldIn at owns
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at owns
        have e : (positions d.before f.buyer).filter (·.market = f.market) = legsIn d.before f.buyer f.market := rfl
        rw [e] at owns
        have : (read d.before f.buyer f.market).unpaid.toNat =
            ((legsIn d.before f.buyer f.market).map (·.posPnl.toNat)).sum := by
          unfold read
          rcases one_record (k := f.market) sane isB.1 with h | ⟨l, h, -, -⟩
          · simp only [h, List.map_nil, List.sum_nil]
            rfl
          · simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, positionOf]
        have same : (marketAt d.before f.market) = f.m d.before := rfl
        rw [same] at owns
        omega
      omega
  · rw [owedA] at owed
    rw [market, ← beforeB, ← beforeS, afterB, afterS]
    omega

/-! ### Sentence 10: nobody else loses a contract -/

/-- A portfolio of the DEX that is not one of the two is not written. -/
theorem stranger_kept {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {rs : List (Offer × Result)}
    {a b : Purse × List Position} (written : Written d matcher rs a b) {p : Pubkey}
    (is : PortfolioOf d.before d.pid d.dex p) (other : p ≠ d.a ∧ p ≠ d.b) :
    d.after.acctOrEmpty p = d.before.acctOrEmpty p := by
  refine written.only p fun h => ?_
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_cons.mp h with h | h
    · exact other.1 h
    rcases List.mem_cons.mp h with h | h
    · exact other.2 h
    exact (written.stranger p h).1 is.1
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    have isM := (done.markets f hf).1
    have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
    exact sizes (is.2.1.symm.trans isM.2.1)

/-- 10. In a cut market another's position may grow by at most 2 of the smallest units, never above its units. -/
theorem othersKeepTheirs {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) : ∀ ps : List Pubkey, ps.Nodup →
    (∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p ∧ p ≠ d.a ∧ p ≠ d.b) → ∀ f ∈ d.fills,
    (∀ p ∈ ps, let old := (position d.before p f.market).natAbs; let new := (position d.after p f.market).natAbs
      old ≤ new ∧ new ≤ old + 2 ∧
      new ≤ onSide d.before SIDE_LONG f.market p + onSide d.before SIDE_SHORT f.market p ∧
      (f.Uncut d.before → new = old)) ∧
    ∀ side ∈ [SIDE_LONG, SIDE_SHORT],
      let all := (ps.map (onSide d.before side f.market)).sum
      let worth (m : Rec.Market) : Nat := contracts { noPosition with side, rawBasis := UInt64.ofNat all } m
      worth (f.m d.after) ≤ worth (f.m d.before) + 2 := by
  intro ps once others f mem
  obtain ⟨_, _, rs, pa, pb, -, -, -, written⟩ := done.calculation
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := sound done sane mem
  obtain ⟨⟨r1, a1, t1, d1, long⟩, r2, a2, t2, d2, short⟩ := Proofs.TradeEffects.sides_moved fd.run so
  have isM := (done.markets f mem).1
  have who := (done.markets f mem).2
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller ∧
      f.buyer ≠ f.seller ∧ (∀ p ∈ ps, p ≠ f.buyer ∧ p ≠ f.seller) := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨done.records.1, done.records.2, done.two, fun p hp => (others p hp).2⟩
    · exact ⟨done.records.2, done.records.1, done.two.symm, fun p hp => (others p hp).2.symm⟩
  have after : f.m d.after = marketWith (f.m d.before) m' := fd.market
  -- units of one side held by `q`, together with those that `who` holds there
  have room (side : UInt8) (q : List Pubkey) (nodup : q.Nodup) (all : ∀ p ∈ q, PortfolioOf d.before d.pid d.dex p) :
      (q.map (onSide d.before side f.market)).sum = heldIn d.before q f.market (Positions.units side) := rfl
  have bound (side : UInt8) (one : Pubkey) (isOne : PortfolioOf d.before d.pid d.dex one)
      (apart : ∀ p ∈ ps, p ≠ one) (w : Pubkey → Nat) (hw : w = onSide d.before side f.market)
      (hs : side = SIDE_LONG ∨ side = SIDE_SHORT) :
      (ps.map w).sum + onSide d.before side f.market one ≤
        (if side = SIDE_LONG then (f.m d.before).rawBasisLong else (f.m d.before).rawBasisShort).toNat := by
    have sums := sane.1 (one :: ps) (List.nodup_cons.mpr ⟨fun h => apart one h rfl, once⟩) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact isOne
      · exact (others p hp).1) f.market isM
    have e : heldIn d.before (one :: ps) f.market (Positions.units side) =
        onSide d.before side f.market one + (ps.map (onSide d.before side f.market)).sum := rfl
    rw [hw]
    have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
    have market : marketAt d.before f.market = f.m d.before := rfl
    rcases hs with rfl | rfl
    · have l := sums.1
      rw [e, market] at l
      rw [ite_eq_left rfl]
      omega
    · have s := sums.2.1
      rw [e, market] at s
      rw [ite_eq_right ne]
      omega
  -- what each of the two holds on a side is what the calculation reads
  have units (p : Pubkey) (is : PortfolioOf d.before d.pid d.dex p) :
      onSide d.before SIDE_LONG f.market p = (read d.before p f.market).long.toNat ∧
      onSide d.before SIDE_SHORT f.market p = (read d.before p f.market).short.toNat := by
    unfold onSide read
    rcases one_record (k := f.market) sane is with h | ⟨l, h, -, -⟩
    · simp only [h, List.map_nil, List.sum_nil]
      exact ⟨rfl, rfl⟩
    · simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Positions.units,
        positionOf]
      exact ⟨by split <;> rfl, by split <;> rfl⟩
  have longRoom (ps_ : Pubkey → Nat) (h : ps_ = onSide d.before SIDE_LONG f.market) :
      (ps.map ps_).sum + (read d.before f.seller f.market).long.toNat ≤ (bookOf (f.m d.before)).long.units.toNat := by
    have := bound SIDE_LONG f.seller isB.2.1 (fun p hp => (isB.2.2.2 p hp).2) ps_ h (.inl rfl)
    rw [ite_eq_left rfl, (units f.seller isB.2.1).1] at this
    exact this
  have shortRoom (ps_ : Pubkey → Nat) (h : ps_ = onSide d.before SIDE_SHORT f.market) :
      (ps.map ps_).sum + (read d.before f.buyer f.market).short.toNat ≤
        (bookOf (f.m d.before)).short.units.toNat := by
    have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
    have := bound SIDE_SHORT f.buyer isB.1 (fun p hp => (isB.2.2.2 p hp).1) ps_ h (.inr rfl)
    rw [ite_eq_right ne, (units f.buyer isB.1).2] at this
    exact this
  have one_of_all (w : Pubkey → Nat) (p : Pubkey) (hp : p ∈ ps) : w p ≤ (ps.map w).sum := by
    have (l : List Pubkey) (mem : p ∈ l) : w p ≤ (l.map w).sum := by
      induction l with
      | nil => cases mem
      | cons q l ih =>
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp mem with rfl | mem
        · omega
        · have := ih mem
          omega
    exact this ps hp
  refine ⟨fun p hp => ?_, fun side hs => ?_⟩
  · dsimp only
    have is := (others p hp).1
    have same := stranger_kept done written is (others p hp).2
    have legs : legsIn d.after p f.market = legsIn d.before p f.market := by
      unfold legsIn positions
      rw [same]
    have wl := Nat.le_trans (Nat.add_le_add_right (one_of_all (onSide d.before SIDE_LONG f.market) p hp) _)
      (longRoom _ rfl)
    have ws := Nat.le_trans (Nat.add_le_add_right (one_of_all (onSide d.before SIDE_SHORT f.market) p hp) _)
      (shortRoom _ rfl)
    have ol := long.others _ wl
    have os := short.others _ ws
    have ul := long.uncut
    have us := short.uncut
    dsimp only at ol os
    unfold position onSide at *
    rw [legs]
    rcases one_record (k := f.market) sane is with h | ⟨l, h, mem_, -⟩
    · simp [h]
    have flat := ((sane.2.1 p is).2.2.2 l mem_).2.2.2.1
    have d_ : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
      decide
    have market : marketAt d.before f.market = f.m d.before := rfl
    have market' : marketAt d.after f.market = marketWith (f.m d.before) m' := fd.market
    simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Int.add_zero,
      Positions.units, market, market'] at ol os ⊢
    rcases flat with side | side | side
    · simp only [side, d_.1, d_.2.1, ite_false]
      exact ⟨Nat.le_refl _, by omega, Nat.zero_le _, fun _ => trivial⟩
    · have c (m : Rec.Market) := contracts_eq l m (.inl side)
      simp only [side, d_.2.2.2, ite_true, ite_false, Nat.add_zero] at ol c ⊢
      rw [c, c]
      simp only [Int.natAbs_natCast]
      have below := Proofs.TradeSides.worth
      refine ⟨ol.1, ol.2, ?_, fun u => ?_⟩
      · have less := long.less
        unfold Proofs.TradeEffects.heldOf Proofs.TradeSides.worth
        change (if m'.long.units.toNat ≤ m'.long.contracts.toNat then l.rawBasis.toNat
          else l.rawBasis.toNat * m'.long.contracts.toNat / m'.long.units.toNat) ≤ l.rawBasis.toNat
        split
        · exact Nat.le_refl _
        · rename_i cut
          exact Nat.div_le_of_le_mul (by
            rw [Nat.mul_comm m'.long.units.toNat]
            exact Nat.mul_le_mul_left _ (by omega))
      · have same_ : (bookOf (f.m d.before)).long.contracts = (bookOf (f.m d.before)).long.units :=
          UInt64.toNat_inj.mp (by
            have := congrArg UInt64.toNat u.1
            exact this)
        have now := (ul same_).1
        have n := congrArg UInt64.toNat now
        have o := congrArg UInt64.toNat same_
        unfold Proofs.TradeEffects.heldOf Proofs.TradeSides.worth
        change (if m'.long.units.toNat ≤ m'.long.contracts.toNat then l.rawBasis.toNat
            else l.rawBasis.toNat * m'.long.contracts.toNat / m'.long.units.toNat) =
          if (bookOf (f.m d.before)).long.units.toNat ≤ (bookOf (f.m d.before)).long.contracts.toNat
          then l.rawBasis.toNat else l.rawBasis.toNat * (bookOf (f.m d.before)).long.contracts.toNat /
            (bookOf (f.m d.before)).long.units.toNat
        rw [ite_eq_left (Nat.le_of_eq n.symm), ite_eq_left (Nat.le_of_eq o.symm)]
    · have c (m : Rec.Market) := contracts_eq l m (.inr side)
      simp only [side, d_.2.2.1, ite_true, ite_false, Nat.zero_add] at os c ⊢
      rw [c, c]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      refine ⟨os.1, os.2, ?_, fun u => ?_⟩
      · have less := short.less
        unfold Proofs.TradeEffects.heldOf Proofs.TradeSides.worth
        change (if m'.short.units.toNat ≤ m'.short.contracts.toNat then l.rawBasis.toNat
          else l.rawBasis.toNat * m'.short.contracts.toNat / m'.short.units.toNat) ≤ l.rawBasis.toNat
        split
        · exact Nat.le_refl _
        · rename_i cut
          exact Nat.div_le_of_le_mul (by
            rw [Nat.mul_comm m'.short.units.toNat]
            exact Nat.mul_le_mul_left _ (by omega))
      · have same_ : (bookOf (f.m d.before)).short.contracts = (bookOf (f.m d.before)).short.units :=
          UInt64.toNat_inj.mp (by
            have := congrArg UInt64.toNat u.2
            exact this)
        have now := (us same_).1
        have n := congrArg UInt64.toNat now
        have o := congrArg UInt64.toNat same_
        unfold Proofs.TradeEffects.heldOf Proofs.TradeSides.worth
        change (if m'.short.units.toNat ≤ m'.short.contracts.toNat then l.rawBasis.toNat
            else l.rawBasis.toNat * m'.short.contracts.toNat / m'.short.units.toNat) =
          if (bookOf (f.m d.before)).short.units.toNat ≤ (bookOf (f.m d.before)).short.contracts.toNat
          then l.rawBasis.toNat else l.rawBasis.toNat * (bookOf (f.m d.before)).short.contracts.toNat /
            (bookOf (f.m d.before)).short.units.toNat
        rw [ite_eq_left (Nat.le_of_eq n.symm), ite_eq_left (Nat.le_of_eq o.symm)]
  · dsimp only
    have d_ : SIDE_SHORT ≠ SIDE_LONG := by decide
    have after' : f.m d.after = marketWith (f.m d.before) m' := after
    have small (w : Nat) (s : Impl.Settle.Side) (h : w ≤ s.units.toNat) : (UInt64.ofNat w).toNat = w := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h s.units.toNat_lt)
    rw [after']
    rcases List.mem_cons.mp hs with rfl | hs
    · have fits := longRoom (onSide d.before SIDE_LONG f.market) rfl
      have o := (long.others (ps.map (onSide d.before SIDE_LONG f.market)).sum fits).2
      rw [contracts_eq _ _ (.inl rfl), contracts_eq _ _ (.inl rfl)]
      change (if SIDE_LONG = SIDE_LONG then _ else _) ≤ (if SIDE_LONG = SIDE_LONG then _ else _) + 2
      rw [ite_eq_left rfl, ite_eq_left rfl]
      unfold Proofs.TradeEffects.heldOf
      change Proofs.TradeSides.worth m'.long.units.toNat m'.long.contracts.toNat (UInt64.ofNat _).toNat ≤
        Proofs.TradeSides.worth (bookOf (f.m d.before)).long.units.toNat
          (bookOf (f.m d.before)).long.contracts.toNat (UInt64.ofNat _).toNat + 2
      rw [small _ (bookOf (f.m d.before)).long (by omega)]
      exact o
    · rw [List.mem_singleton.mp hs]
      have fits := shortRoom (onSide d.before SIDE_SHORT f.market) rfl
      have o := (short.others (ps.map (onSide d.before SIDE_SHORT f.market)).sum fits).2
      rw [contracts_eq _ _ (.inr rfl), contracts_eq _ _ (.inr rfl)]
      change (if SIDE_SHORT = SIDE_LONG then _ else _) ≤ (if SIDE_SHORT = SIDE_LONG then _ else _) + 2
      rw [ite_eq_right d_, ite_eq_right d_]
      unfold Proofs.TradeEffects.heldOf
      change Proofs.TradeSides.worth m'.short.units.toNat m'.short.contracts.toNat (UInt64.ofNat _).toNat ≤
        Proofs.TradeSides.worth (bookOf (f.m d.before)).short.units.toNat
          (bookOf (f.m d.before)).short.contracts.toNat (UInt64.ofNat _).toNat + 2
      rw [small _ (bookOf (f.m d.before)).short (by omega)]
      exact o

/-! ### Sentence 5: no trade with a hidden loss -/

/-- The debts that the purse adds up are the losses that the positions' own locks do not cover. -/
theorem debt_in_words {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) {m' : Book} {a' b' : Position} {ta tb : Tally}
    (run : (fill (termsOf (f.m d.before)) ⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ (bookOf (f.m d.before))
      (read d.before f.buyer f.market) (read d.before f.seller f.market)).eval = .ok (m', (a', ta), (b', tb))) :
    ta.debt.toNat = f.debt d.before f.buyer ∧ tb.debt.toNat = f.debt d.before f.seller := by
  have words := result_in_words done sane mem
  dsimp only at words
  obtain ⟨⟨-, lossB_⟩, -, lossS_⟩ := words
  obtain ⟨p1, x, debt, booked_, da, db, -⟩ := Proofs.TradeEffects.fill_settled run
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have locked (p : Pubkey) (is : PortfolioOf d.before d.pid d.dex p) :
      ((legsIn d.before p f.market).map (·.lockedMm.toNat)).sum = (read d.before p f.market).lock.toNat := by
    unfold read
    rcases one_record (k := f.market) sane is with h | ⟨l, h, -, -⟩
    · simp only [h, List.map_nil, List.sum_nil]
      rfl
    · simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, positionOf]
  have p1owed := Proofs.CreditSafe.book_owed booked_
  have trader := Proofs.TradeCredit.book_trader booked_
  have own (y : Position) : (Proofs.TradeReduces.asTrader y).unpaid = y.unpaid := rfl
  have owedA : (bookOf (f.m d.before)).pool.owed = (f.m d.before).totalPosPnl := rfl
  rw [own, owedA, trader.1] at p1owed
  have sellerPool (q : Impl.Settle.Pool) (h : q.owed = p1.owed) (k : UInt64) (y : Impl.Settle.Trader) :
      Proofs.TradeWorks.lossOf k q y = Proofs.TradeWorks.lossOf k p1 y := by
    unfold Proofs.TradeWorks.lossOf
    rw [Proofs.TradeCredit.booked_owed h]
  refine ⟨?_, ?_⟩
  · unfold Fill.debt
    rw [da, lossB_, locked _ isB.1]
  · unfold Fill.debt
    rw [db, lossS_, locked _ isB.2]
    refine congrArg (fun z : Nat => z - (read d.before f.seller f.market).lock.toNat) (sellerPool _ ?_ _ _).symm
    apply UInt64.toNat_inj.mp
    change (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']
    have small := p1.owed.toNat_lt
    have held : (read d.before f.buyer f.market).unpaid.toNat ≤ (f.m d.before).totalPosPnl.toNat := by
      have sums := sane.1 [f.buyer] (by simp) (fun q hq => by
        rw [List.mem_singleton.mp hq]; exact isB.1) f.market (done.markets f mem).1
      have owns := sums.2.2.1
      unfold heldIn at owns
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at owns
      have e : (positions d.before f.buyer).filter (·.market = f.market) = legsIn d.before f.buyer f.market := rfl
      rw [e] at owns
      have : (read d.before f.buyer f.market).unpaid.toNat =
          ((legsIn d.before f.buyer f.market).map (·.posPnl.toNat)).sum := by
        unfold read
        rcases one_record (k := f.market) sane isB.1 with h | ⟨l, h, -, -⟩
        · simp only [h, List.map_nil, List.sum_nil]
          rfl
        · simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, positionOf]
      have same : (marketAt d.before f.market) = f.m d.before := rfl
      rw [same] at owns
      omega
    omega

theorem addAll_debt {l : List Proofs.TradePurse.Fill} : ∀ {p r : Purse},
    (Proofs.TradePurse.addAll p l).eval = .ok r →
    r.free = p.free ∧ r.sum.debt.toNat = p.sum.debt.toNat + Proofs.TradePurse.total l (·.tally.debt) := by
  induction l with
  | nil =>
    intro p r h
    simp only [Proofs.TradePurse.addAll, Scalar.eval_ok_pure] at h
    subst h
    exact ⟨rfl, rfl⟩
  | cons x l ih =>
    intro p r h
    simp only [Proofs.TradePurse.addAll, Scalar.eval_ok_bind] at h
    obtain ⟨q, one, rest⟩ := h
    simp only [Purse.add, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at one
    obtain ⟨_, -, _, -, _, -, debt, hd, _, -, _, -, _, -, rfl⟩ := one
    obtain ⟨-, rfl, e⟩ := checkedAdd_exact hd
    obtain ⟨h1, h2⟩ := ih rest
    refine ⟨h1, ?_⟩
    rw [h2, Proofs.TradePurse.total_cons]
    dsimp only
    omega

/-- Both traders were ready: up to date elsewhere, and their losses were covered before any gain. -/
theorem ready {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    ∀ p ∈ [d.a, d.b], Ready d.before p d.fills := by
  obtain ⟨oA, oB, rs, a, b, -, -, calc_, written⟩ := done.calculation
  simp only [whole, Scalar.eval_ok_bind] at calc_
  obtain ⟨-, -, cA, -, cB, -, run⟩ := calc_
  obtain ⟨offers, each, ⟨p1, p2, add1, settled1, -⟩, q1, q2, add2, settled2, -⟩ := batch_iff.mp run
  have e : rs.map (·.1) = d.fills.map (offerOf d) := offers
  have len : rs.length = d.fills.length := by simpa using congrArg List.length e
  have per : ∀ n (h : n < rs.length) (h' : n < d.fills.length),
      rs[n].2.taker.debt.toNat = (d.fills[n]).debt d.before d.a ∧
      rs[n].2.lp.debt.toNat = (d.fills[n]).debt d.before d.b := by
    intro n hn hn'
    have mem : d.fills[n] ∈ d.fills := List.getElem_mem _
    have first : rs[n].1 = offerOf d d.fills[n] := by
      have := congrArg (·[n]?) e
      simpa only [List.getElem?_map, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn', Option.map_some,
        Option.some.injEq] using this
    have ran := each rs[n] (List.getElem_mem _)
    unfold Offer.run at ran
    rw [first] at ran
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, fillTaker_eq] at ran
    obtain ⟨_, ⟨⟨m', u, v⟩, run_, e1⟩, e2⟩ := ran
    subst e1
    rw [← e2]
    dsimp only [offerOf] at run_ ⊢
    generalize d.fills[n] = f at mem run_ ⊢
    rcases (done.markets f mem).2 with ⟨hb, hs⟩ | ⟨hb, hs⟩
    · have buys : (decide (f.buyer = d.a)) = true := decide_eq_true hb
      simp only [buys, ite_true] at run_ ⊢
      rw [← hb, ← hs] at run_ ⊢
      exact debt_in_words done sane mem run_
    · have buys : (decide (f.buyer = d.a)) = false := decide_eq_false (hb ▸ done.two.symm)
      simp only [buys, Bool.false_eq_true, ite_false] at run_ ⊢
      rw [← hb, ← hs] at run_ ⊢
      exact (debt_in_words done sane mem run_).symm
  have totals (g : Offer × Result → Proofs.TradePurse.Fill) (who : Pubkey)
      (h : ∀ n (h : n < rs.length) (h' : n < d.fills.length),
        (g rs[n]).tally.debt.toNat = (d.fills[n]).debt d.before who) :
      Proofs.TradePurse.total (rs.map g) (·.tally.debt) = (d.fills.map (·.debt d.before who)).sum := by
    unfold Proofs.TradePurse.total
    rw [List.map_map]
    congr 1
    refine List.ext_getElem (by simpa using len) fun n h1 h2 => ?_
    rw [List.length_map] at h1 h2
    rw [List.getElem_map, List.getElem_map]
    exact h n h1 h2
  have covered (who : Pubkey) (l : List Proofs.TradePurse.Fill) (s t : Purse)
      (add : (Proofs.TradePurse.addAll (purseOf d.before who) l).eval = .ok s) (settled : s.settled.eval = .ok t) :
      Proofs.TradePurse.total l (·.tally.debt) ≤ (portfolioAt d.before who).capital.toNat := by
    obtain ⟨free, debt⟩ := addAll_debt add
    have paid := (Proofs.TradePurse.settled_iff.mp settled).1
    have z : (purseOf d.before who).sum.debt.toNat = 0 := rfl
    have c : (purseOf d.before who).free = (portfolioAt d.before who).capital := rfl
    rw [debt, free, z, c] at paid
    omega
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · refine ⟨done.fresh.1, ?_⟩
    rw [← totals (fun r => ⟨r.1.x, r.2.x, r.2.taker⟩) d.a (fun n h h' => (per n h h').1)]
    exact covered d.a _ p1 p2 add1 settled1
  · rw [List.mem_singleton.mp hp]
    refine ⟨done.fresh.2, ?_⟩
    rw [← totals (fun r => ⟨r.1.y, r.2.y, r.2.lp⟩) d.b (fun n h h' => (per n h h').2)]
    exact covered d.b _ q1 q2 add2 settled2

/-- The record of a traded position is settled at the market as it is now. -/
theorem settled_record {l : Rec.Leg} {k : Pubkey} {id : UInt64} {y : Position} {t : Impl.TradeStep.Terms}
    {old : Rec.Market} {m' : Book} (holds : Holds l k id y) (side : l.side ≠ SIDE_FLAT)
    (oneSide : y.long = 0 ∨ y.short = 0)
    (kl : m'.long.k = old.kLong) (ks : m'.short.k = old.kShort)
    (units : y.long.toNat ≤ m'.long.units.toNat ∧ y.short.toNat ≤ m'.short.units.toNat)
    (terms : t = termsOf old)
    (entry : y.entryK = (Proofs.TradeFill.sideOf m' y.long y.short).k)
    (hmm : y.mm.toNat = Proofs.Settle.marginNat t.toTerms (Proofs.TradeFill.sideOf m' y.long y.short)
      (y.long + y.short) t.mmBps)
    (him : y.im.toNat = Proofs.Settle.marginNat t.toTerms (Proofs.TradeFill.sideOf m' y.long y.short)
      (y.long + y.short) t.imBps) :
    let m := marketWith old m'
    l.entryK = Audit.Positions.index m l.side ∧ l.cachedMm.toNat = Audit.Positions.mm l m ∧
      l.cachedIm.toNat = Audit.Positions.im l m := by
  intro m
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  obtain ⟨raw, entry', -, cmm, cim, -⟩ := holds.numbers
  have which : (y.long ≠ 0 ∧ y.short = 0 ∧ l.side = SIDE_LONG) ∨
      (y.long = 0 ∧ y.short ≠ 0 ∧ l.side = SIDE_SHORT) := by
    have s := holds.side
    by_cases h1 : y.long = 0
    · by_cases h2 : y.short = 0
      · rw [ite_eq_right (fun n => n h1), ite_eq_right (fun n => n h2)] at s
        exact absurd s side
      · rw [ite_eq_right (fun n => n h1), ite_eq_left h2] at s
        exact .inr ⟨h1, h2, s⟩
    · rw [ite_eq_left h1] at s
      exact .inl ⟨h1, oneSide.resolve_left h1, s⟩
  have shape : Proofs.TradeFill.sideOf m' y.long y.short =
      ⟨Audit.Positions.index m l.side, sideContracts l m, sideUnits l m⟩ := by
    unfold Proofs.TradeFill.sideOf Audit.Positions.index sideContracts sideUnits pick
    rcases which with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp [h1, h3, m, marketWith, kl]
    · simp [h1, h2, h3, m, marketWith, ks, d.2.2.1]
  have total : y.long + y.short = l.rawBasis := raw.symm
  have held : l.rawBasis.toNat = 0 ∨ (sideUnits l m).toNat ≠ 0 := by
    rw [raw]
    rcases which with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h2, UInt64.add_zero]
      have : y.long.toNat ≠ 0 := fun z => h1 (UInt64.toNat_inj.mp z)
      have e : sideUnits l m = m'.long.units := by
        unfold sideUnits
        simp [h3, m, marketWith]
      rw [e]
      exact .inr (by omega)
    · rw [h1, UInt64.zero_add]
      have : y.short.toNat ≠ 0 := fun z => h2 (UInt64.toNat_inj.mp z)
      have e : sideUnits l m = m'.short.units := by
        unfold sideUnits
        simp [h3, d.2.2.1, m, marketWith]
      rw [e]
      exact .inr (by omega)
  have notFlat : ¬ l.side = SIDE_FLAT := side
  have margin (bps : UInt64) : Proofs.Settle.marginNat t.toTerms (Proofs.TradeFill.sideOf m' y.long y.short)
      (y.long + y.short) bps = marginNeeded l m bps := by
    rw [← Proofs.PortfolioLegs.margin_same (slot := 0) held, total, shape, terms]
    unfold Proofs.Settle.marginNat Proofs.Settle.contractsNat Proofs.PortfolioLegs.positionOf
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [entry', entry, shape]
  · rw [cmm, hmm, margin, terms]
    rfl
  · rw [cim, him, margin, terms]
    rfl

/-- Both are settled everywhere afterwards. -/
theorem settled_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) : ∀ p ∈ [d.a, d.b], Settled d.after p := by
  intro p hp l mem side
  have is : PortfolioOf d.before d.pid d.dex p := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact done.records.1
    · rw [List.mem_singleton.mp hp]
      exact done.records.2
  have inLegs : l ∈ legsIn d.after p l.market := by
    unfold legsIn
    exact List.mem_filter.mpr ⟨mem, decide_eq_true rfl⟩
  obtain ⟨_, _, rs, pa, pb, -, -, -, written⟩ := done.calculation
  have trader : ∃ w ys, Trader d p w ys := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, _, written.first⟩
    · rw [List.mem_singleton.mp hp]
      exact ⟨_, _, written.second⟩
  obtain ⟨w, ys, trader⟩ := trader
  by_cases traded : l.market ∈ d.fills.map (·.market)
  · obtain ⟨f, hf, hk⟩ := List.mem_map.mp traded
    obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done hf
    have so := sound done sane hf
    have sides := Proofs.TradeEffects.one_side_after fd.run so
    have placed := Proofs.TradeEffects.fill_placed fd.run
    have counts := Proofs.TradeEffects.fill_counts fd.run so
    obtain ⟨⟨_, _, _, _, long⟩, _, _, _, _, short⟩ := Proofs.TradeEffects.sides_moved fd.run so
    have roomL := so.within.1
    have roomS := so.within.2
    have unitsL := counts.2.1
    have unitsS := counts.2.2
    have who : p = f.buyer ∨ p = f.seller := by
      rcases (done.markets f hf).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases List.mem_cons.mp hp with h | h
      · exact .inl (h.trans h1.symm)
      · exact .inr ((List.mem_singleton.mp h).trans h2.symm)
      · exact .inr (h.trans h2.symm)
      · exact .inl ((List.mem_singleton.mp h).trans h1.symm)
    have market : marketAt d.after l.market = marketWith (f.m d.before) m' := by
      rw [← hk]
      exact fd.market
    obtain ⟨y, lock, stored, oneSide, mem', room⟩ : ∃ y lock, Stored d.after p f.market (f.m d.before).marketId
        { y with lock } ∧ (y.long = 0 ∨ y.short = 0) ∧ y ∈ [a', b'] ∧
        (y.long.toNat ≤ m'.long.units.toNat ∧ y.short.toNat ≤ m'.short.units.toNat) := by
      rcases who with rfl | rfl
      · exact ⟨a', lockB, fd.buyer, sides.1, List.mem_cons_self, by omega, by omega⟩
      · exact ⟨b', lockS, fd.seller, sides.2, List.mem_cons_of_mem _ List.mem_cons_self, by omega, by omega⟩
    rw [hk] at stored
    unfold Stored at stored
    split at stored
    · rw [stored] at inLegs
      exact absurd inLegs List.not_mem_nil
    · obtain ⟨l', e, holds⟩ := stored
      rw [e, List.mem_singleton] at inLegs
      subst inLegs
      obtain ⟨entry, hmm, him⟩ := placed y mem'
      rw [market]
      exact settled_record holds side oneSide long.index short.index room rfl entry hmm him
  · have legs := trader.others l.market traded
    rw [legs] at inLegs
    have old : l ∈ positions d.before p := (List.mem_filter.mp inLegs).1
    have isM := ((sane.2.1 p is).2.2.2 l old).1
    have market : marketAt d.after l.market = marketAt d.before l.market := by
      have keep : d.after.acctOrEmpty l.market = d.before.acctOrEmpty l.market := by
        refine written.only _ fun h => ?_
        have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
        rcases List.mem_append.mp h with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact sizes ((done.records.1.2.1).symm.trans (h ▸ isM.2.1))
          rcases List.mem_cons.mp h with h | h
          · exact sizes ((done.records.2.2.1).symm.trans (h ▸ isM.2.1))
          exact (written.stranger _ h).1 isM.1
        · exact traded h
      unfold marketAt
      rw [keep]
    have fresh : Fresh d.before p (d.fills.map (·.market)) := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.fresh.1
      · rw [List.mem_singleton.mp hp]
        exact done.fresh.2
    rw [market]
    exact (fresh l old traded).1 side

/-! ### Sentence 3: what it costs -/

/-- What one fill took from the two traders for the price and the fees, and what it gave the market. -/
theorem cost_in_words {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) {m' : Book} {a' b' : Position} {ta tb : Tally}
    (run : (fill (termsOf (f.m d.before)) ⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ (bookOf (f.m d.before))
      (read d.before f.buyer f.market) (read d.before f.seller f.market)).eval = .ok (m', (a', ta), (b', tb))) :
    (ta.pays.toNat : Int) - ta.gets.toNat = f.cost d.before f.buyer ∧
    (tb.pays.toNat : Int) - tb.gets.toNat = f.cost d.before f.seller ∧
    m'.fees.toNat = (f.m d.before).rewardAccrued.toNat + f.fee d.before f.buyer + f.fee d.before f.seller ∧
    (ta.needsInitial = true ↔ 0 < f.adds d.before f.buyer ∨ f.Outside d.before ∧ 0 < f.cost d.before f.buyer) ∧
    (tb.needsInitial = true ↔ 0 < f.adds d.before f.seller ∨ f.Outside d.before ∧ 0 < f.cost d.before f.seller) := by
  have header := done.header f mem
  have so := sound done sane mem
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  have maxPrice : MAX_PRICE.toNat < 2 ^ 64 := MAX_PRICE.toNat_lt
  have price : (UInt64.ofNat f.price).toNat = f.price := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt header.sizes.2 maxPrice)
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller ∧
      f.seller ≠ f.buyer := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨done.records.1, done.records.2, done.two.symm⟩
    · exact ⟨done.records.2, done.records.1, done.two⟩
  obtain ⟨split_, isSplit, costB, costS, fees⟩ := Proofs.TradeEffects.fill_cost run
  dsimp only at costB costS
  have market : marketAt d.before f.market = f.m d.before := rfl
  have buyerShort : (-position d.before f.buyer f.market).toNat =
      (Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short) := by
    rw [position_before sane isB.1, market]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.1 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sellerLong : (position d.before f.seller f.market).toNat =
      (Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long) := by
    rw [position_before sane isB.2.1, market]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.2 with z | z <;> rw [z, heldOf_nothing] <;> omega
  obtain ⟨short, long, hs, hl, -⟩ := Proofs.TradeEffects.fill_fits run
  have us : short.toNat.toUInt64 = short := UInt64.ofNat_toNat
  have ul : long.toNat.toUInt64 = long := UInt64.ofNat_toNat
  rw [← hs, ← hl, us, ul] at isSplit
  have closes : split_.closes.toNat = f.bothClose d.before := by
    unfold Fill.bothClose
    rw [isSplit, (Proofs.TradeMoney.split_ok _ short long).1, qty, buyerShort, sellerLong, hs, hl]
  have sp := Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) short long
  rw [← isSplit, qty] at sp
  have over : split_.over.toNat = f.handedOver d.before := by
    unfold Fill.handedOver
    rw [← closes, buyerShort, sellerLong, sp.2.1, hs, hl]
  have opens : split_.opens.toNat = f.bothOpen d.before := by
    unfold Fill.bothOpen
    rw [← closes, ← over]
    have := sp.2.2
    omega
  have takes : split_.buyerTakes = decide (f.bothClose d.before < (position d.before f.seller f.market).toNat) := by
    rw [sellerLong, ← closes, ← hl, isSplit]
    change decide (_ < long) = _
    exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  have charged (b : Bool) (who : Pubkey) (h : decide (who = f.buyer) = b) :
      (split_.charged b).toNat = f.adds d.before who := by
    have sum := sp.2.2
    have e : (who = f.buyer) = (b = true) := by
      rw [← h, decide_eq_true_eq]
    unfold Impl.TradeMoney.Split.charged Fill.adds
    rw [← opens, ← over, ← takes]
    have q := f.qty
    have hq := header.sizes.1
    have same : (decide (who = f.buyer) = split_.buyerTakes) = (b = split_.buyerTakes) := by rw [h]
    by_cases c : b = split_.buyerTakes
    · rw [ite_eq_left c, Settle.add_toNat (by omega)]
      have c' : (who = f.buyer) = (split_.buyerTakes : Prop) := by
        rw [e, c]
      simp only [c', ite_true]
    · rw [ite_eq_right c]
      have c' : ¬ (who = f.buyer) = (split_.buyerTakes : Prop) := by
        rw [e]
        intro h'
        exact c (Bool.eq_iff_iff.mpr (by rw [h']))
      simp only [c', ite_false, UInt64.add_zero, Nat.add_zero]
  have fee (b : Bool) (who : Pubkey) (h : decide (who = f.buyer) = b) :
      Proofs.TradeStep.feeOf (termsOf (f.m d.before)) (split_.charged b) = f.fee d.before who := by
    unfold Proofs.TradeStep.feeOf Fill.fee
    rw [charged b who h, divUp_eq _ _ (by decide), divUp_eq _ _ (by decide)]
    rfl
  have diff : Proofs.TradeStep.priceDiff (termsOf (f.m d.before)) (UInt64.ofNat f.qty)
      (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark) = f.priceDiff d.before := by
    have mark : (termsOf (f.m d.before)).mark.toNat = f.mark d.before := rfl
    unfold Proofs.TradeStep.priceDiff Proofs.TradeStep.gap Fill.priceDiff pick
    by_cases z : f.price = 0
    · have z' : UInt64.ofNat f.price = 0 := by rw [z]; rfl
      rw [ite_eq_left z, z', show ((0 : UInt64) != 0) = false from rfl, ite_eq_right Bool.false_ne_true,
        ite_eq_left (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)), Nat.sub_self, Nat.add_zero, Nat.mul_zero]
      rw [show Proofs.Settle.ceilDiv 0 POS_SCALE.toNat = 0 by decide]
      rfl
    · have nz : UInt64.ofNat f.price ≠ 0 := fun h => z (by rw [← price, h]; rfl)
      have le : (termsOf (f.m d.before)).mark ≤ UInt64.ofNat f.price ↔ f.mark d.before ≤ f.price := by
        rw [UInt64.le_iff_toNat_le, mark, price]
      rw [ite_eq_right z, show (UInt64.ofNat f.price != 0) = true by simpa using nz, ite_eq_left rfl, price, mark, qty,
        divUp_eq _ _ (by decide)]
      simp only [le]
      rfl
  have buyerIs : decide (f.buyer = f.buyer) = true := decide_eq_true rfl
  have sellerIs : decide (f.seller = f.buyer) = false := decide_eq_false isB.2.2
  have cb : (ta.pays.toNat : Int) - ta.gets.toNat = f.cost d.before f.buyer := by
    rw [costB, diff, fee true f.buyer buyerIs]
    unfold Fill.cost
    rw [ite_eq_left rfl]
  have cs : (tb.pays.toNat : Int) - tb.gets.toNat = f.cost d.before f.seller := by
    rw [costS, diff, fee false f.seller sellerIs]
    unfold Fill.cost
    rw [ite_eq_right isB.2.2]
  refine ⟨cb, cs, ?_, ?_⟩
  · rw [fees, fee true f.buyer buyerIs, fee false f.seller sellerIs]
    rfl
  obtain ⟨split2, isSplit2, needs⟩ := Proofs.TradeEffects.fill_needs run
  dsimp only at needs
  obtain ⟨na, nb⟩ := needs
  rw [← hs, ← hl, us, ul] at isSplit2
  have same : split2 = split_ := by rw [isSplit2, isSplit]
  rw [same] at na nb
  have bands := (sane.2.2.1 f.market (done.markets f mem).1)
  obtain ⟨-, -, -, -, -, -, -, -, bands, -⟩ := bands
  have far : Proofs.TradeFill.Far (termsOf (f.m d.before))
      (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark) ↔ f.Outside d.before := by
    have width : ((termsOf (f.m d.before)).imBps - (termsOf (f.m d.before)).mmBps).toNat =
        (f.m d.before).imBps.toNat - (f.m d.before).mmBps.toNat :=
      Settle.sub_toNat (UInt64.le_iff_toNat_le.mp bands.2)
    have mark : (termsOf (f.m d.before)).mark.toNat = f.mark d.before := rfl
    unfold Proofs.TradeFill.Far Fill.Outside Fill.far pick
    rw [width]
    by_cases z : f.price = 0
    · have z' : UInt64.ofNat f.price = 0 := by rw [z]; rfl
      rw [z', show ((0 : UInt64) != 0) = false from rfl, ite_eq_right Bool.false_ne_true, mark, Nat.sub_self]
      exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd z h.1⟩
    · have nz : UInt64.ofNat f.price ≠ 0 := fun h => z (by rw [← price, h]; rfl)
      rw [show (UInt64.ofNat f.price != 0) = true by simpa using nz, ite_eq_left rfl, price, mark]
      exact ⟨fun h => ⟨z, h⟩, fun h => h.2⟩
  have one (b : Bool) (who : Pubkey) (h : decide (who = f.buyer) = b) (n : Tally)
      (cost : (n.pays.toNat : Int) - n.gets.toNat = f.cost d.before who)
      (is : n.needsInitial = (split_.charged b != 0 || (decide (Proofs.TradeFill.Far (termsOf (f.m d.before))
        (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark)) &&
        decide (n.gets < n.pays)))) :
      (n.needsInitial = true ↔ 0 < f.adds d.before who ∨ f.Outside d.before ∧ 0 < f.cost d.before who) := by
    have adds : (split_.charged b != 0) = true ↔ 0 < f.adds d.before who := by
      rw [← charged b who h, bne_iff_ne]
      constructor
      · intro ne
        exact Nat.pos_of_ne_zero fun z => ne (UInt64.toNat_inj.mp z)
      · intro pos z
        rw [z] at pos
        exact Nat.lt_irrefl _ pos
    have pays : n.gets < n.pays ↔ 0 < f.cost d.before who := by
      rw [UInt64.lt_iff_toNat_lt, ← cost]
      omega
    rw [is, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, adds, far, pays]
  exact ⟨one true f.buyer buyerIs ta cb na, one false f.seller sellerIs tb cs nb⟩

/-- A sum over the positions: the traded markets one by one, and all the others. -/
theorem sum_split (g : Rec.Leg → Nat) : ∀ (ms : List Pubkey), ms.Nodup → ∀ l : List Rec.Leg,
    (l.map g).sum = (ms.map fun k => ((l.filter (·.market = k)).map g).sum).sum +
      ((l.filter (·.market ∉ ms)).map g).sum := by
  intro ms
  induction ms with
  | nil =>
    intro _ l
    have all : l.filter (·.market ∉ ([] : List Pubkey)) = l :=
      List.filter_eq_self.mpr fun x _ => decide_eq_true List.not_mem_nil
    rw [all, List.map_nil, List.sum_nil, Nat.zero_add]
  | cons k ms ih =>
    intro nodup l
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    have part : ∀ l : List Rec.Leg, (l.map g).sum =
        ((l.filter (·.market = k)).map g).sum + ((l.filter (·.market ≠ k)).map g).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih =>
        by_cases h : x.market = k
        · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h)]
          simp only [List.map_cons, List.sum_cons]
          omega
        · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h)]
          simp only [List.map_cons, List.sum_cons]
          omega
    have inner : (ms.map fun k' => (((l.filter (·.market ≠ k)).filter (·.market = k')).map g).sum) =
        ms.map fun k' => ((l.filter (·.market = k')).map g).sum := by
      refine List.map_congr_left fun k' mem => ?_
      have ne : k' ≠ k := fun h => fresh (h ▸ mem)
      rw [List.filter_filter]
      refine congrArg (fun z => (z.map g).sum) (List.filter_congr fun x _ => ?_)
      by_cases h : x.market = k'
      · simp [h, ne]
      · simp [h]
    have outer : (l.filter (·.market ≠ k)).filter (·.market ∉ ms) = l.filter (·.market ∉ k :: ms) := by
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases h : x.market = k <;> simp [h]
    rw [part l, ih rest (l.filter (·.market ≠ k)), inner, outer, List.map_cons, List.sum_cons]
    omega

/-- What the record of a position holds, as the calculation reads it, summed over the positions of one market. -/
theorem sum_read {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (field : Rec.Leg → UInt64) (got : Position → UInt64) (same : ∀ l, got (positionOf l) = field l)
    (none : got ⟨0, 0, 0, 0, 0, 0, 0⟩ = 0) (k : Pubkey) :
    (((positions c p).filter (·.market = k)).map fun l => (field l).toNat).sum = (got (read c p k)).toNat := by
  change ((legsIn c p k).map fun l => (field l).toNat).sum = _
  unfold read
  rcases one_record (k := k) sane is with h | ⟨l, h, -, -⟩
  · simp only [h, List.map_nil, List.sum_nil, none]
    rfl
  · simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, same]

/-- The positions in the markets that were not traded are the same before and after. -/
theorem untraded_sum {c c' : Chain} {p : Pubkey} {ms : List Pubkey} (same : ∀ k, k ∉ ms → legsIn c' p k = legsIn c p k)
    (g : Rec.Leg → Nat) : (((positions c' p).filter (·.market ∉ ms)).map g).sum =
      (((positions c p).filter (·.market ∉ ms)).map g).sum := by
  have perm : ((positions c' p).filter (·.market ∉ ms)).Perm ((positions c p).filter (·.market ∉ ms)) := by
    refine List.perm_iff_count.mpr fun x => ?_
    by_cases h : x.market ∈ ms
    · have gone (c : Chain) : ((positions c p).filter (·.market ∉ ms)).count x = 0 :=
        List.count_eq_zero.mpr fun m => (of_decide_eq_true (List.mem_filter.mp m).2) h
      rw [gone, gone]
    · have keep (c : Chain) : ((positions c p).filter (·.market ∉ ms)).count x = (legsIn c p x.market).count x := by
        unfold legsIn
        rw [List.count_filter (by exact decide_eq_true h), List.count_filter (by exact decide_eq_true rfl)]
      rw [keep, keep, same _ h]
  exact (perm.map g).sum_nat

theorem cast_sum {α : Type} (f : α → Nat) (l : List α) : (l.map fun x => (f x : Int)).sum = ((l.map f).sum : Int) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

/-- The header's sums, split into the positions of the traded markets, as the calculation reads them, and the rest. -/
theorem purse_split {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {p : Pubkey} (is : PortfolioOf d.before d.pid d.dex p) (fresh : Fresh d.before p (d.fills.map (·.market)))
    (l : List Proofs.TradePurse.Fill) (len : l.length = d.fills.length)
    (old : ∀ x ∈ d.fills.zip l, x.2.old = read d.before p x.1.market) :
    let rest (field : Rec.Leg → UInt64) :=
      (((positions d.before p).filter (·.market ∉ d.fills.map (·.market))).map fun q => (field q).toNat).sum
    sumOf Rec.Leg.lockedMm (d.before.acctOrEmpty p).data = Proofs.TradePurse.total l (·.old.lock) + rest (·.lockedMm) ∧
    sumOf Rec.Leg.cachedMm (d.before.acctOrEmpty p).data = Proofs.TradePurse.total l (·.old.mm) + rest (·.cachedMm) ∧
    sumOf Rec.Leg.cachedIm (d.before.acctOrEmpty p).data = Proofs.TradePurse.total l (·.old.im) + rest (·.cachedIm) ∧
    rest (·.lockedMm) ≤ rest (·.cachedMm) := by
  intro rest
  have first : (d.fills.zip l).map (·.1) = d.fills := List.map_fst_zip (by omega)
  have second : (d.fills.zip l).map (·.2) = l := List.map_snd_zip (by omega)
  have nodup := done.apart
  -- the header's sums, split into the traded markets and the rest
  have split (field : Rec.Leg → UInt64) (got : Position → UInt64) (same : ∀ q, got (positionOf q) = field q)
      (none : got ⟨0, 0, 0, 0, 0, 0, 0⟩ = 0) : sumOf field (d.before.acctOrEmpty p).data =
        Proofs.TradePurse.total l (fun x => got x.old) +
          (((positions d.before p).filter (·.market ∉ d.fills.map (·.market))).map fun q => (field q).toNat).sum := by
    rw [Proofs.PortfolioThen.active_sum]
    unfold Audit.PortfolioText.Call.sum
    have pos : List.filter (fun x => decide (x.active ≠ 0))
        (List.map (positionIn (d.before.acctOrEmpty p).data) (List.range 8)) = positions d.before p := rfl
    rw [pos, sum_split (fun q => (field q).toNat) _ nodup (positions d.before p)]
    refine (Nat.add_right_cancel_iff).mpr ?_
    rw [List.map_map]
    unfold Proofs.TradePurse.total
    conv => rhs; rw [← second]
    conv => lhs; rw [← first]
    rw [List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    simp only [Function.comp_apply]
    rw [sum_read sane is field got same none, old x hx]
  have lockSplit : sumOf Rec.Leg.lockedMm (d.before.acctOrEmpty p).data = Proofs.TradePurse.total l (·.old.lock) +
      (((positions d.before p).filter (·.market ∉ d.fills.map (·.market))).map fun q => q.lockedMm.toNat).sum :=
    split (·.lockedMm) (·.lock) (fun _ => rfl) rfl
  have mmSplit : sumOf Rec.Leg.cachedMm (d.before.acctOrEmpty p).data = Proofs.TradePurse.total l (·.old.mm) +
      (((positions d.before p).filter (·.market ∉ d.fills.map (·.market))).map fun q => q.cachedMm.toNat).sum :=
    split (·.cachedMm) (·.mm) (fun _ => rfl) rfl
  have imSplit : sumOf Rec.Leg.cachedIm (d.before.acctOrEmpty p).data = Proofs.TradePurse.total l (·.old.im) +
      (((positions d.before p).filter (·.market ∉ d.fills.map (·.market))).map fun q => q.cachedIm.toNat).sum :=
    split (·.cachedIm) (·.im) (fun _ => rfl) rfl
  have restLock : (((positions d.before p).filter (·.market ∉ d.fills.map (·.market))).map
      fun q => q.lockedMm.toNat).sum ≤ (((positions d.before p).filter (·.market ∉ d.fills.map (·.market))).map
        fun q => q.cachedMm.toNat).sum := by
    have each : ∀ q ∈ (positions d.before p).filter (·.market ∉ d.fills.map (·.market)),
        q.lockedMm.toNat ≤ q.cachedMm.toNat := by
      intro q hq
      obtain ⟨mem, out⟩ := List.mem_filter.mp hq
      exact UInt64.le_iff_toNat_le.mp (fresh q mem (of_decide_eq_true out)).2.1
    revert each
    generalize (positions d.before p).filter (·.market ∉ d.fills.map (·.market)) = rest
    intro each
    induction rest with
    | nil => exact Nat.le_refl _
    | cons q rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (each q List.mem_cons_self) (ih fun z hz => each z (List.mem_cons_of_mem _ hz))
  exact ⟨lockSplit, mmSplit, imSplit, restLock⟩

theorem offerOf_x (d : Deal) (f : Fill) : (offerOf d f).x = read d.before d.a f.market := by
  unfold offerOf
  dsimp only

theorem offerOf_y (d : Deal) (f : Fill) : (offerOf d f).y = read d.before d.b f.market := by
  unfold offerOf
  dsimp only

theorem sum_add {α : Type} (f g : α → Nat) : ∀ l : List α, (l.map fun x => f x + g x).sum =
    (l.map f).sum + (l.map g).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_three {α : Type} (f g h : α → Nat) (l : List α) : (l.map fun x => f x + g x + h x).sum =
    (l.map f).sum + (l.map g).sum + (l.map h).sum := by
  rw [sum_add (fun x => f x + g x) h, sum_add f g]

/-- What the purse did to the cash of one trader: debts and payments out, freed money, gains and new locks in. -/
theorem cash_step {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {p : Pubkey} (is : PortfolioOf d.before d.pid d.dex p) (fresh : Fresh d.before p (d.fills.map (·.market)))
    (l : List Proofs.TradePurse.Fill) (len : l.length = d.fills.length) {s t : Purse}
    (add : (Proofs.TradePurse.addAll (purseOf d.before p) l).eval = .ok s) (settled : s.settled.eval = .ok t)
    {ys : List Position} (trader : Trader d p (topAll t (l.map (·.new))).1 ys)
    (old : ∀ x ∈ d.fills.zip l, x.2.old = read d.before p x.1.market) (short_ : ∀ y ∈ l, y.new.lock ≤ y.new.mm) :
    (portfolioAt d.after p).capital.toNat + (portfolioAt d.after p).totalLockedMm.toNat +
      Proofs.TradePurse.total l (·.old.lock) + Proofs.TradePurse.total l (·.tally.debt) +
      Proofs.TradePurse.total l (·.tally.pays) =
    (portfolioAt d.before p).capital.toNat + (portfolioAt d.before p).totalLockedMm.toNat +
      Proofs.TradePurse.total l (·.tally.freed) + Proofs.TradePurse.total l (·.tally.gets) +
      Proofs.TradePurse.total l (·.new.lock) := by
  have sums := (sane.2.1 p is).1
  obtain ⟨lockSplit, mmSplit, imSplit, restLock⟩ := purse_split done sane is fresh l len old
  have h1 : (portfolioAt d.before p).totalLockedMm.toNat = sumOf Rec.Leg.lockedMm (d.before.acctOrEmpty p).data :=
    sums.1
  have h2 : (portfolioAt d.before p).totalMm.toNat = sumOf Rec.Leg.cachedMm (d.before.acctOrEmpty p).data :=
    sums.2.1
  have h3 : (portfolioAt d.before p).totalIm.toNat = sumOf Rec.Leg.cachedIm (d.before.acctOrEmpty p).data :=
    sums.2.2.1
  have c1 : (purseOf d.before p).locked = (portfolioAt d.before p).totalLockedMm := rfl
  have c2 : (purseOf d.before p).allMm = (portfolioAt d.before p).totalMm := rfl
  have c3 : (purseOf d.before p).allIm = (portfolioAt d.before p).totalIm := rfl
  have c4 : (purseOf d.before p).free = (portfolioAt d.before p).capital := rfl
  obtain ⟨free, locked, allMm, -, debt, freed, gets, pays, -⟩ := Proofs.TradePurse.addAll_exact add
    (by rw [c1]; omega) (by rw [c2]; omega) (by rw [c3]; omega)
  rw [c1] at locked
  rw [c2] at allMm
  rw [c4] at free
  obtain ⟨-, -, -, shape, money⟩ := Proofs.TradePurse.settled_iff.mp settled
  have z1 : (purseOf d.before p).sum.debt.toNat = 0 := rfl
  have z2 : (purseOf d.before p).sum.freed.toNat = 0 := rfl
  have z3 : (purseOf d.before p).sum.gets.toNat = 0 := rfl
  have z4 : (purseOf d.before p).sum.pays.toNat = 0 := rfl
  rw [z1] at debt
  rw [z2] at freed
  rw [z3] at gets
  rw [z4] at pays
  have tl : t.locked = s.locked := by rw [shape]
  have short : ∀ y ∈ l.map (·.new), y.lock ≤ y.mm := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact short_ x hx
  have miss : Proofs.TradePurse.missing (l.map (·.new)) + Proofs.TradePurse.total l (·.new.lock) =
      Proofs.TradePurse.total l (·.new.mm) := by
    have each : ∀ y ∈ l, y.new.lock.toNat ≤ y.new.mm.toNat := fun y hy => UInt64.le_iff_toNat_le.mp (short_ y hy)
    clear old len add lockSplit mmSplit imSplit locked allMm debt freed gets pays trader short short_
    induction l with
    | nil => rfl
    | cons y l ih =>
      have head := each y List.mem_cons_self
      have rest := ih fun z hz => each z (List.mem_cons_of_mem _ hz)
      have cons : Proofs.TradePurse.missing ((y :: l).map (·.new)) =
          y.new.mm.toNat - y.new.lock.toNat + Proofs.TradePurse.missing (l.map (·.new)) := rfl
      rw [cons, Proofs.TradePurse.total_cons, Proofs.TradePurse.total_cons]
      omega
  have top := Proofs.TradePurse.topAll_keeps (p := t) short (by
    have := s.allMm.toNat_lt
    rw [tl]
    omega)
  dsimp only at top
  have cashAfter := congrArg (fun h => h.capital.toNat + h.totalLockedMm.toNat) trader.header
  dsimp only at cashAfter
  have free' := congrArg UInt64.toNat free
  have tl' := congrArg UInt64.toNat tl
  omega

/-- The money of one trader: what the purse did to cash and unpaid gains is what the fills booked and charged. -/
theorem equity_of {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {p : Pubkey} (is : PortfolioOf d.before d.pid d.dex p) (fresh : Fresh d.before p (d.fills.map (·.market)))
    (l : List Proofs.TradePurse.Fill) (len : l.length = d.fills.length) {s t : Purse}
    (add : (Proofs.TradePurse.addAll (purseOf d.before p) l).eval = .ok s) (settled : s.settled.eval = .ok t)
    {ys : List Position} (trader : Trader d p (topAll t (l.map (·.new))).1 ys)
    (per : ∀ x ∈ d.fills.zip l, x.2.old = read d.before p x.1.market ∧ x.2.new.lock ≤ x.2.new.mm ∧
      x.2.tally.freed.toNat + x.2.new.lock.toNat + x.2.new.unpaid.toNat + x.1.loss d.before p =
        x.2.old.lock.toNat + x.2.tally.debt.toNat + x.1.gain d.before p ∧
      (x.2.tally.pays.toNat : Int) - x.2.tally.gets.toNat = x.1.cost d.before p ∧
      unpaid d.after p x.1.market = x.2.new.unpaid.toNat) :
    equity d.after p = equity d.before p + (d.fills.map (·.result d.before p)).sum -
      (d.fills.map (·.cost d.before p)).sum := by
  have first : (d.fills.zip l).map (·.1) = d.fills := List.map_fst_zip (by omega)
  have second : (d.fills.zip l).map (·.2) = l := List.map_snd_zip (by omega)
  have nodup := done.apart
  have sums := (sane.2.1 p is).1
  have c1 : (purseOf d.before p).locked = (portfolioAt d.before p).totalLockedMm := rfl
  have c2 : (purseOf d.before p).allMm = (portfolioAt d.before p).totalMm := rfl
  have c3 : (purseOf d.before p).allIm = (portfolioAt d.before p).totalIm := rfl
  have c4 : (purseOf d.before p).free = (portfolioAt d.before p).capital := rfl
  obtain ⟨lockSplit, mmSplit, imSplit, restLock⟩ := purse_split done sane is fresh l len fun x hx => (per x hx).1
  have h1 := sums.1
  have h2 := sums.2.1
  have h3 := sums.2.2.1
  have e1 : (Rec.Portfolio.readBytes (d.before.acctOrEmpty p).data) = portfolioAt d.before p := rfl
  rw [e1] at h1 h2 h3
  obtain ⟨free, locked, allMm, -, debt, freed, gets, pays, -⟩ := Proofs.TradePurse.addAll_exact add
    (by rw [c1]; omega) (by rw [c2]; omega) (by rw [c3]; omega)
  rw [c1] at locked
  rw [c2] at allMm
  rw [c4] at free
  obtain ⟨-, -, -, shape, money⟩ := Proofs.TradePurse.settled_iff.mp settled
  have z1 : (purseOf d.before p).sum.debt.toNat = 0 := rfl
  have z2 : (purseOf d.before p).sum.freed.toNat = 0 := rfl
  have z3 : (purseOf d.before p).sum.gets.toNat = 0 := rfl
  have z4 : (purseOf d.before p).sum.pays.toNat = 0 := rfl
  rw [z1] at debt
  rw [z2] at freed
  rw [z3] at gets
  rw [z4] at pays
  have tl : t.locked = s.locked := by rw [shape]
  have short : ∀ y ∈ l.map (·.new), y.lock ≤ y.mm := by
    intro y hy
    rw [← second, List.map_map] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (per x hx).2.1
  have miss : Proofs.TradePurse.missing (l.map (·.new)) + Proofs.TradePurse.total l (·.new.lock) =
      Proofs.TradePurse.total l (·.new.mm) := by
    have each : ∀ y ∈ l, y.new.lock.toNat ≤ y.new.mm.toNat := fun y hy =>
      UInt64.le_iff_toNat_le.mp (short _ (List.mem_map_of_mem hy))
    clear per first second len add lockSplit mmSplit imSplit locked allMm debt freed gets pays trader short
    induction l with
    | nil => rfl
    | cons y l ih =>
      have head := each y List.mem_cons_self
      have rest := ih fun z hz => each z (List.mem_cons_of_mem _ hz)
      have cons : Proofs.TradePurse.missing ((y :: l).map (·.new)) =
          y.new.mm.toNat - y.new.lock.toNat + Proofs.TradePurse.missing (l.map (·.new)) := rfl
      rw [cons, Proofs.TradePurse.total_cons, Proofs.TradePurse.total_cons]
      omega
  have top := Proofs.TradePurse.topAll_keeps (p := t) short (by
    have := s.allMm.toNat_lt
    rw [tl]
    omega)
  dsimp only at top
  have cashAfter := congrArg (fun h => h.capital.toNat + h.totalLockedMm.toNat) trader.header
  dsimp only at cashAfter
  have fill : Proofs.TradePurse.total l (·.tally.freed) + Proofs.TradePurse.total l (·.new.lock) +
        Proofs.TradePurse.total l (·.tally.gets) + ((d.fills.zip l).map fun x => x.2.new.unpaid.toNat).sum =
      Proofs.TradePurse.total l (·.old.lock) + Proofs.TradePurse.total l (·.tally.debt) +
        Proofs.TradePurse.total l (·.tally.pays) +
        (((d.fills.zip l).map fun x => (unpaid d.before p x.1.market)).sum +
          ((d.fills.zip l).map fun x => x.1.result d.before p).sum -
          ((d.fills.zip l).map fun x => x.1.cost d.before p).sum : Int) := by
    have each : ∀ x ∈ d.fills.zip l,
        (x.2.tally.freed.toNat : Int) + x.2.new.lock.toNat + x.2.tally.gets.toNat + x.2.new.unpaid.toNat =
          x.2.old.lock.toNat + x.2.tally.debt.toNat + x.2.tally.pays.toNat +
            (unpaid d.before p x.1.market + x.1.result d.before p - x.1.cost d.before p) := by
      intro x hx
      obtain ⟨-, -, kept, cost, -⟩ := per x hx
      unfold Fill.gain Fill.loss at kept
      generalize unpaid d.before p x.1.market = u at *
      generalize x.1.result d.before p = r at *
      generalize x.1.cost d.before p = co at *
      omega
    have over (g : Proofs.TradePurse.Fill → UInt64) :
        Proofs.TradePurse.total l g = ((d.fills.zip l).map fun x => (g x.2).toNat).sum := by
      unfold Proofs.TradePurse.total
      conv => lhs; rw [← second]
      rw [List.map_map]
      rfl
    rw [over (·.tally.freed), over (·.new.lock), over (·.tally.gets), over (·.old.lock), over (·.tally.debt),
      over (·.tally.pays)]
    revert each
    generalize d.fills.zip l = z
    intro each
    induction z with
    | nil => rfl
    | cons x z ih =>
      have head := each x List.mem_cons_self
      have rest := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons]
      generalize unpaid d.before p x.1.market = u at head ⊢
      generalize x.1.result d.before p = r at head ⊢
      generalize x.1.cost d.before p = co at head ⊢
      omega
  have results : ((d.fills.zip l).map fun x => x.1.result d.before p) = d.fills.map (·.result d.before p) := by
    conv => rhs; rw [← first]
    rw [List.map_map]
    rfl
  have costs : ((d.fills.zip l).map fun x => x.1.cost d.before p) = d.fills.map (·.cost d.before p) := by
    conv => rhs; rw [← first]
    rw [List.map_map]
    rfl
  -- the unpaid gains, before and after
  have gains (c : Chain) (u : Fill × Proofs.TradePurse.Fill → Nat)
      (h : ∀ x ∈ d.fills.zip l, unpaid c p x.1.market = u x) :
      ((((positions c p).map fun q => q.posPnl.toNat).sum : Nat) : Int) = (((d.fills.zip l).map u).sum : Nat) +
        ((((positions c p).filter (·.market ∉ d.fills.map (·.market))).map fun q => q.posPnl.toNat).sum : Nat) := by
    rw [sum_split (fun q => q.posPnl.toNat) _ nodup (positions c p), Int.natCast_add]
    refine (Int.add_left_inj _).mpr (congrArg Nat.cast (congrArg List.sum ?_))
    rw [List.map_map]
    conv => lhs; rw [← first]
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have := h x hx
    unfold unpaid legsIn at this
    rw [cast_sum] at this
    simp only [Function.comp_apply]
    exact Int.ofNat_inj.mp this
  have nonneg (x : Fill × Proofs.TradePurse.Fill) :
      (((unpaid d.before p x.1.market).toNat : Nat) : Int) = unpaid d.before p x.1.market := by
    refine Int.toNat_of_nonneg ?_
    unfold unpaid
    rw [cast_sum]
    exact Int.natCast_nonneg _
  have before := gains d.before (fun x => (unpaid d.before p x.1.market).toNat) fun x _ => (nonneg x).symm
  have after := gains d.after (fun x => x.2.new.unpaid.toNat) fun x hx => (per x hx).2.2.2.2
  rw [untraded_sum (c := d.before) trader.others] at after
  have olds : ((((d.fills.zip l).map fun x => (unpaid d.before p x.1.market).toNat).sum : Nat) : Int) =
      ((d.fills.zip l).map fun x => unpaid d.before p x.1.market).sum := by
    rw [← cast_sum]
    exact congrArg List.sum (List.map_congr_left fun x _ => nonneg x)
  rw [olds] at before
  unfold equity cash
  have free' := congrArg UInt64.toNat free
  have tl' := congrArg UInt64.toNat tl
  have step : (portfolioAt d.after p).capital.toNat + (portfolioAt d.after p).totalLockedMm.toNat +
      Proofs.TradePurse.total l (·.old.lock) + Proofs.TradePurse.total l (·.tally.debt) +
      Proofs.TradePurse.total l (·.tally.pays) =
      (portfolioAt d.before p).capital.toNat + (portfolioAt d.before p).totalLockedMm.toNat +
      Proofs.TradePurse.total l (·.tally.freed) + Proofs.TradePurse.total l (·.tally.gets) +
      Proofs.TradePurse.total l (·.new.lock) := by omega
  rw [after, before, ← results, ← costs]
  omega

theorem poolFunds_toNat {t : Impl.Settle.Terms} {p : Impl.Settle.Pool} {money : UInt64}
    (h : (Impl.Settle.poolFunds t p).eval = .ok money) : money.toNat = Proofs.CreditSafe.fundsNat t p := by
  simp only [Impl.Settle.poolFunds, Scalar.eval_ok_bind] at h
  obtain ⟨limit, hl, h⟩ := h
  obtain ⟨-, limit_, -, -⟩ := bpsFloor_exact hl
  obtain ⟨-, rfl, sum⟩ := checkedAdd_exact h
  have a := p.insurance.toNat_lt
  have s1 := Settle.sub_toNat (a := Impl.Settle.most) (b := p.insurance) (by
    rw [show Impl.Settle.most.toNat = 2 ^ 64 - 1 from rfl]
    omega)
  have l1 := Settle.least_toNat p.lent (Impl.Settle.most - p.insurance)
  rw [show Impl.Settle.most.toNat = 2 ^ 64 - 1 from rfl] at s1
  have a1 := Settle.add_toNat (a := p.insurance) (b := Impl.Settle.least p.lent (Impl.Settle.most - p.insurance))
    (by omega)
  have l2 := Settle.least_toNat p.insurance (Impl.Settle.excess limit p.lent)
  have e := Settle.excess_toNat limit p.lent
  have all : (p.insurance + Impl.Settle.least p.lent (Impl.Settle.most - p.insurance)).toNat =
      min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) := by omega
  rw [all] at limit_
  unfold Proofs.CreditSafe.fundsNat
  omega

/-- What a gain in a traded market counts after the fill is its share. -/
theorem credit_share {old : Rec.Market} {m' : Book} {u c : UInt64}
    (h : (Impl.Settle.credit (termsOf old).toTerms m'.pool u).eval = .ok c) :
    c.toNat = share (marketWith old m') u.toNat (marketWith old m').totalPosPnl.toNat := by
  rw [← Except.ok.inj (show (Except.ok 0 : Except _ UInt64) = .ok c from h)]
  rfl

open Classical in
/-- What the calculation did to one of the two traders: the purse, the check, and one line per fill. -/
structure Run (d : Deal) (p : Pubkey) where
  (l : List Proofs.TradePurse.Fill) (s t : Purse) (ys : List Position) (credit : UInt64)
  len : l.length = d.fills.length
  add : (Proofs.TradePurse.addAll (purseOf d.before p) l).eval = .ok s
  settled : s.settled.eval = .ok t
  trader : Trader d p (topAll t (l.map (·.new))).1 ys
  stored : ∀ x ∈ d.fills.zip (topAll t (l.map (·.new))).2, Stored d.after p x.1.market (x.1.m d.before).marketId x.2
  check : ((topAll t (l.map (·.new))).1.check (decide (YoungFor d.before p d.fills)) credit).eval = .ok ()
  old : ∀ x ∈ d.fills.zip l, x.2.old = read d.before p x.1.market
  short : ∀ x ∈ d.fills.zip l, x.2.new.lock ≤ x.2.new.mm
  kept : ∀ x ∈ d.fills.zip l, x.2.tally.freed.toNat + x.2.new.lock.toNat + x.2.new.unpaid.toNat + x.1.loss d.before p =
    x.2.old.lock.toNat + x.2.tally.debt.toNat + x.1.gain d.before p
  cost : ∀ x ∈ d.fills.zip l, (x.2.tally.pays.toNat : Int) - x.2.tally.gets.toNat = x.1.cost d.before p
  needs : ∀ x ∈ d.fills.zip l,
    (x.2.tally.needsInitial = true ↔ 0 < x.1.adds d.before p ∨ x.1.Outside d.before ∧ 0 < x.1.cost d.before p)
  unpaidAfter : ∀ x ∈ d.fills.zip l, unpaid d.after p x.1.market = x.2.new.unpaid.toNat
  creditLe : credit.toNat ≤ Audit.TradeText.credit d.after p

/-- A position in a market that was not traded was there before, and its market is as it was. -/
theorem untraded_market {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {p : Pubkey} (is : PortfolioOf d.before d.pid d.dex p) {w : Purse} {ys : List Position} (trader : Trader d p w ys) :
    ∀ l ∈ positions d.after p, l.market ∉ d.fills.map (·.market) →
      l ∈ positions d.before p ∧ marketAt d.after l.market = marketAt d.before l.market := by
  intro l mem out
  have inLegs : l ∈ legsIn d.after p l.market := List.mem_filter.mpr ⟨mem, decide_eq_true rfl⟩
  rw [trader.others l.market out] at inLegs
  have old : l ∈ positions d.before p := (List.mem_filter.mp inLegs).1
  have isM := ((sane.2.1 p is).2.2.2 l old).1
  obtain ⟨_, _, rs, pa, pb, -, -, -, written⟩ := done.calculation
  refine ⟨old, ?_⟩
  have keep : d.after.acctOrEmpty l.market = d.before.acctOrEmpty l.market := by
    refine written.only _ fun h => ?_
    have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with h | h
      · exact sizes ((done.records.1.2.1).symm.trans (h ▸ isM.2.1))
      rcases List.mem_cons.mp h with h | h
      · exact sizes ((done.records.2.2.1).symm.trans (h ▸ isM.2.1))
      exact (written.stranger _ h).1 isM.1
    · exact out h
  unfold marketAt
  rw [keep]

/-- The credit of the traded markets is added to the credit elsewhere. -/
theorem credits_le (side : Result → Position) (value : Offer × Result → Fill → Nat) :
    ∀ {rs : List (Offer × Result)} {fills : List Fill} {other c : UInt64},
    (Proofs.TradeBatch.credits side other rs).eval = .ok c → rs.length = fills.length →
    (∀ n (h : n < rs.length) (h' : n < fills.length) (c : UInt64),
      (rs[n].2.credit rs[n].1 (side rs[n].2)).eval = .ok c → c.toNat ≤ value rs[n] fills[n]) →
    c.toNat ≤ other.toNat + (List.zipWith value rs fills).sum := by
  intro rs
  induction rs with
  | nil =>
    intro fills other c h _ _
    simp only [Proofs.TradeBatch.credits, Scalar.eval_ok_pure] at h
    subst h
    exact Nat.le_add_right _ _
  | cons x rs ih =>
    intro fills other c h len each
    cases fills with
    | nil => simp at len
    | cons f fills =>
      obtain ⟨x1, x2⟩ := x
      simp only [Proofs.TradeBatch.credits, Scalar.eval_ok_bind] at h
      obtain ⟨one, h1, h⟩ := h
      obtain ⟨sum, hs, h⟩ := h
      have first : one.toNat ≤ value (x1, x2) f := each 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) one h1
      have rest := ih (fills := fills) h (by simpa using len) fun n a b c hc =>
        each (n + 1) (Nat.succ_lt_succ a) (Nat.succ_lt_succ b) c hc
      have added := (checkedAdd_exact hs).2.2
      rw [List.zipWith_cons_cons, List.sum_cons]
      omega

open Classical in
theorem runs {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    ∀ p ∈ [d.a, d.b], Nonempty (Run d p) := by
  obtain ⟨oA, oB, rs, a, b, hoA, hoB, calc_, written⟩ := done.calculation
  simp only [whole, Scalar.eval_ok_bind] at calc_
  obtain ⟨⟨rs0, u0, v0⟩, hf, cA, hcA, cB, hcB, run⟩ := calc_
  obtain ⟨offers, each, ⟨p1, p2, add1, settled1, top1, check1⟩, q1, q2, add2, settled2, top2, check2⟩ :=
    batch_iff.mp run
  have same : rs0 = rs := by
    obtain ⟨first0, each0, -⟩ := Proofs.TradeBatch.fills_iff.mp hf
    have firsts : rs0.map (·.1) = rs.map (·.1) := first0.trans offers.symm
    have len0 : rs0.length = rs.length := by simpa using congrArg List.length firsts
    refine List.ext_getElem len0 fun n h0 h1 => ?_
    have one : rs0[n].1 = rs[n].1 := by
      have := congrArg (·[n]?) firsts
      simpa only [List.getElem?_map, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, Option.map_some,
        Option.some.injEq] using this
    have r0 := each0 rs0[n] (List.getElem_mem _)
    rw [one] at r0
    exact Prod.ext one (Except.ok.inj (r0.symm.trans (each rs[n] (List.getElem_mem _))))
  dsimp only at hcA hcB
  rw [same] at hcA hcB
  have e : rs.map (·.1) = d.fills.map (offerOf d) := offers
  have len : rs.length = d.fills.length := by simpa using congrArg List.length e
  have short : ∀ r ∈ rs, r.2.x.lock ≤ r.2.x.mm ∧ r.2.y.lock ≤ r.2.y.mm := by
    intro r hr
    have ran := each r hr
    unfold Offer.run at ran
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, fillTaker_eq] at ran
    obtain ⟨_, ⟨⟨m, u, v⟩, h, e1⟩, e2⟩ := ran
    have locks := (Proofs.TradeEffects.fill_settled h).choose_spec.choose_spec.choose_spec
    obtain ⟨-, -, -, -, -, l1, l2⟩ := locks
    subst e1
    rw [← e2]
    dsimp only
    split
    · exact ⟨UInt64.le_iff_toNat_le.mpr l1, UInt64.le_iff_toNat_le.mpr l2⟩
    · exact ⟨UInt64.le_iff_toNat_le.mpr l2, UInt64.le_iff_toNat_le.mpr l1⟩
  -- what one fill did to each of the two
  have per : ∀ n (h : n < rs.length) (h' : n < d.fills.length),
      let f := d.fills[n]
      let one (p : Pubkey) (x y : Position) (tally : Tally) : Prop :=
        x = read d.before p f.market ∧
        tally.freed.toNat + y.lock.toNat + y.unpaid.toNat + f.loss d.before p =
          x.lock.toNat + tally.debt.toNat + f.gain d.before p ∧
        (tally.pays.toNat : Int) - tally.gets.toNat = f.cost d.before p ∧
        (tally.needsInitial = true ↔ 0 < f.adds d.before p ∨ f.Outside d.before ∧ 0 < f.cost d.before p)
      one d.a rs[n].1.x rs[n].2.x rs[n].2.taker ∧ one d.b rs[n].1.y rs[n].2.y rs[n].2.lp := by
    intro n hn hn' f one
    have mem : f ∈ d.fills := List.getElem_mem _
    have isOffer : rs[n].1 = offerOf d f := by
      have := congrArg (·[n]?) e
      simpa only [List.getElem?_map, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn', Option.map_some,
        Option.some.injEq] using this
    have ran := each rs[n] (List.getElem_mem _)
    unfold Offer.run at ran
    rw [isOffer] at ran ⊢
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, fillTaker_eq] at ran
    obtain ⟨_, ⟨⟨m', u, v⟩, run_, e1⟩, e2⟩ := ran
    subst e1
    rw [← e2]
    dsimp only [offerOf] at run_ ⊢
    have pair : (run : (fill (termsOf (f.m d.before)) ⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩
        (bookOf (f.m d.before)) (read d.before f.buyer f.market) (read d.before f.seller f.market)).eval =
          .ok (m', u, v)) →
        one f.buyer (read d.before f.buyer f.market) u.1 u.2 ∧
        one f.seller (read d.before f.seller f.market) v.1 v.2 := by
      intro run
      obtain ⟨u1, u2⟩ := u
      obtain ⟨v1, v2⟩ := v
      have words := result_in_words done sane mem
      dsimp only at words
      obtain ⟨⟨gB, lB⟩, gS, lS⟩ := words
      obtain ⟨p3, x, debt, booked_, kb, ks⟩ := Proofs.TradeEffects.fill_money run
      have costs := cost_in_words done sane mem run
      have trader := Proofs.TradeCredit.book_trader booked_
      have p3owed := Proofs.CreditSafe.book_owed booked_
      have own (y : Position) : (Proofs.TradeReduces.asTrader y).unpaid = y.unpaid := rfl
      have owedA : (bookOf (f.m d.before)).pool.owed = (f.m d.before).totalPosPnl := rfl
      rw [own, owedA, trader.1] at p3owed
      have isB : PortfolioOf d.before d.pid d.dex f.buyer := by
        rcases (done.markets f mem).2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
        · exact done.records.1
        · exact done.records.2
      have held : (read d.before f.buyer f.market).unpaid.toNat ≤ (f.m d.before).totalPosPnl.toNat := by
        have s1 := sane.1 [f.buyer] (by simp) (fun q hq => by
          rw [List.mem_singleton.mp hq]; exact isB) f.market (done.markets f mem).1
        have owns := s1.2.2.1
        unfold heldIn at owns
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at owns
        rw [sum_read sane isB (·.posPnl) (·.unpaid) (fun _ => rfl) rfl] at owns
        exact owns
      have same : (UInt64.ofNat ((f.m d.before).totalPosPnl.toNat - (read d.before f.buyer f.market).unpaid.toNat +
          Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf (f.m d.before))
            (read d.before f.buyer f.market)) (bookOf (f.m d.before)).pool
            (Proofs.TradeReduces.asTrader (read d.before f.buyer f.market)))) = p3.owed := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat']
        have := p3.owed.toNat_lt
        omega
      have gsame (q : Impl.Settle.Pool) (h : q.owed = p3.owed) (k : UInt64) (y : Impl.Settle.Trader) :
          Proofs.TradeCredit.gainOf k q y = Proofs.TradeCredit.gainOf k p3 y ∧
          Proofs.TradeWorks.lossOf k q y = Proofs.TradeWorks.lossOf k p3 y := by
        unfold Proofs.TradeCredit.gainOf Proofs.TradeWorks.lossOf
        rw [Proofs.TradeCredit.booked_owed h]
        exact ⟨rfl, rfl⟩
      unfold Proofs.TradeEffects.Kept at kb ks
      refine ⟨⟨rfl, ?_, costs.1, costs.2.2.2.1⟩, rfl, ?_, costs.2.1, costs.2.2.2.2⟩
      · rw [gB, lB]
        exact kb
      · rw [gS, lS]
        have key (q : Impl.Settle.Pool) (h : q.owed = p3.owed) : v2.freed.toNat + v1.lock.toNat + v1.unpaid.toNat +
            Proofs.TradeWorks.lossOf (Proofs.TradeEffects.indexOf (bookOf (f.m d.before))
              (read d.before f.seller f.market)) q (Proofs.TradeReduces.asTrader (read d.before f.seller f.market)) =
            (read d.before f.seller f.market).lock.toNat + v2.debt.toNat +
            Proofs.TradeCredit.gainOf (Proofs.TradeEffects.indexOf (bookOf (f.m d.before))
              (read d.before f.seller f.market)) q
              (Proofs.TradeReduces.asTrader (read d.before f.seller f.market)) := by
          rw [(gsame q h _ _).1, (gsame q h _ _).2]
          exact ks
        exact key _ same
    rcases (done.markets f mem).2 with ⟨hb, hs⟩ | ⟨hb, hs⟩
    · have buys : (decide (f.buyer = d.a)) = true := decide_eq_true hb
      simp only [buys, ite_true] at run_ ⊢
      rw [← hb, ← hs] at run_ ⊢
      exact pair run_
    · have buys : (decide (f.buyer = d.a)) = false := decide_eq_false (hb ▸ done.two.symm)
      simp only [buys, Bool.false_eq_true, ite_false] at run_ ⊢
      rw [← hb, ← hs] at run_ ⊢
      exact (pair run_).symm
  -- the credit that the check used is at most the credit afterwards
  have bound (who : Pubkey) (is : PortfolioOf d.before d.pid d.dex who) {w : Purse} {ys : List Position}
      (trader : Trader d who w ys) (side : Result → Position) (other cr : UInt64)
      (otherIs : other.toNat = min (otherCredit d.before who (d.fills.map (·.market))) (2 ^ 64 - 1))
      (counted : (Proofs.TradeBatch.credits side other rs).eval = .ok cr) {t : Purse}
      (top : (topAll t (rs.map fun r => side r.2)).2 = ys)
      (shorts : ∀ r ∈ rs, (side r.2).lock ≤ (side r.2).mm) : cr.toNat ≤ Audit.TradeText.credit d.after who := by
    let value (x : Offer × Result) (f : Fill) : Nat :=
      share (f.m d.after) (side x.2).unpaid.toNat (f.m d.after).totalPosPnl.toNat
    have total_ : cr.toNat ≤ other.toNat + (List.zipWith value rs d.fills).sum := by
      refine credits_le side value counted len fun n h h' c hc => ?_
      have isOffer : rs[n].1 = offerOf d d.fills[n] := by
        have := congrArg (·[n]?) e
        simpa only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h', Option.map_some,
          Option.some.injEq] using this
      have pair : (d.fills[n], rs[n]) ∈ d.fills.zip rs := by
        refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, ?_⟩
        rw [List.getElem_zip]
      have now : (d.fills[n]).m d.after = marketWith ((d.fills[n]).m d.before) rs[n].2.book :=
        (written.markets _ pair).2
      unfold Proofs.TradeBatch.Result.credit at hc
      rw [isOffer] at hc
      change _ ≤ share _ _ _
      rw [now]
      exact Nat.le_of_eq (credit_share hc)
    -- the traded positions count after the fills what `value` says
    have traded : (d.fills.map fun f => (((positions d.after who).filter (·.market = f.market)).map fun l =>
        share (marketAt d.after l.market) l.posPnl.toNat (marketAt d.after l.market).totalPosPnl.toNat).sum) =
        List.zipWith value rs d.fills := by
      refine List.ext_getElem (by rw [List.length_map, List.length_zipWith]; omega) fun n h1 h2 => ?_
      rw [List.length_map] at h1
      have h : n < rs.length := by omega
      rw [List.getElem_map, List.getElem_zipWith]
      have zipped : (d.fills[n], side rs[n].2) ∈ d.fills.zip (rs.map fun r => side r.2) := by
        refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip, List.length_map]; omega, ?_⟩
        rw [List.getElem_zip, List.getElem_map]
      have shorts_ : ∀ y ∈ rs.map (fun r => side r.2), y.lock ≤ y.mm := by
        intro y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        exact shorts r hr
      obtain ⟨lock, mem, -, -⟩ := topped (p := t) shorts_ d.fills (d.fills[n]) _ zipped
      rw [top] at mem
      have stored : Stored d.after who (d.fills[n]).market ((d.fills[n]).m d.before).marketId
          { side rs[n].2 with lock := lock } := trader.traded _ mem
      have same (l : Rec.Leg) (hl : l ∈ (positions d.after who).filter (·.market = (d.fills[n]).market)) :
          marketAt d.after l.market = (d.fills[n]).m d.after := by
        rw [of_decide_eq_true (List.mem_filter.mp hl).2]
        rfl
      rw [List.map_congr_left fun l hl => by rw [same l hl]]
      change ((legsIn d.after who (d.fills[n]).market).map _).sum = _
      unfold Stored at stored
      split at stored
      · rename_i gone
        rw [stored]
        have z : (side rs[n].2).unpaid = 0 := gone.2.2
        change 0 = share _ (side rs[n].2).unpaid.toNat _
        rw [z]
        unfold share
        split
        · rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]
        · rfl
      · obtain ⟨l, one, holds⟩ := stored
        have paid : l.posPnl = (side rs[n].2).unpaid := holds.numbers.2.2.1
        rw [one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, paid]
    have rest : (((positions d.after who).filter (·.market ∉ d.fills.map (·.market))).map fun l =>
        share (marketAt d.after l.market) l.posPnl.toNat (marketAt d.after l.market).totalPosPnl.toNat).sum =
        otherCredit d.before who (d.fills.map (·.market)) := by
      rw [List.map_congr_left (g := fun l =>
        share (marketAt d.before l.market) l.posPnl.toNat (marketAt d.before l.market).totalPosPnl.toNat) fun l hl => by
          obtain ⟨mem, out⟩ := List.mem_filter.mp hl
          rw [(untraded_market done sane is trader l mem (of_decide_eq_true out)).2]]
      exact untraded_sum trader.others _
    have all : Audit.TradeText.credit d.after who =
        (List.zipWith value rs d.fills).sum + otherCredit d.before who (d.fills.map (·.market)) := by
      unfold Audit.TradeText.credit
      rw [sum_split (fun l => share (marketAt d.after l.market) l.posPnl.toNat
        (marketAt d.after l.market).totalPosPnl.toNat) _ done.apart (positions d.after who), rest, ← traded,
        List.map_map]
      simp only [Function.comp_def]
    omega
  have one (who : Pubkey) (g : Offer × Result → Proofs.TradePurse.Fill) {s t : Purse} {credit : UInt64}
      (add : (Proofs.TradePurse.addAll (purseOf d.before who) (rs.map g)).eval = .ok s)
      (settled : s.settled.eval = .ok t) {ys : List Position}
      (trader : Trader d who (topAll t ((rs.map g).map (·.new))).1 ys)
      (stored : ∀ x ∈ d.fills.zip (topAll t ((rs.map g).map (·.new))).2,
        Stored d.after who x.1.market (x.1.m d.before).marketId x.2)
      (check : ((topAll t ((rs.map g).map (·.new))).1.check (decide (YoungFor d.before who d.fills)) credit).eval =
        .ok ())
      (creditLe : credit.toNat ≤ Audit.TradeText.credit d.after who)
      (facts : ∀ n (h : n < rs.length) (h' : n < d.fills.length),
        (g rs[n]).old = read d.before who (d.fills[n]).market ∧ (g rs[n]).new.lock ≤ (g rs[n]).new.mm ∧
        (g rs[n]).tally.freed.toNat + (g rs[n]).new.lock.toNat + (g rs[n]).new.unpaid.toNat +
            (d.fills[n]).loss d.before who =
          (g rs[n]).old.lock.toNat + (g rs[n]).tally.debt.toNat + (d.fills[n]).gain d.before who ∧
        ((g rs[n]).tally.pays.toNat : Int) - (g rs[n]).tally.gets.toNat = (d.fills[n]).cost d.before who ∧
        ((g rs[n]).tally.needsInitial = true ↔ 0 < (d.fills[n]).adds d.before who ∨
          (d.fills[n]).Outside d.before ∧ 0 < (d.fills[n]).cost d.before who)) :
      Nonempty (Run d who) := by
    have each_ : ∀ x ∈ d.fills.zip (rs.map g), ∃ n, ∃ (h : n < rs.length) (h' : n < d.fills.length),
        x = (d.fills[n], g rs[n]) := by
      intro x hx
      obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp hx
      rw [List.length_zip, List.length_map] at hn
      rw [List.getElem_zip, List.getElem_map] at at_
      exact ⟨n, by omega, by omega, at_.symm⟩
    have shorts : ∀ y ∈ (rs.map g).map (·.new), y.lock ≤ y.mm := by
      intro y hy
      rw [List.map_map] at hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      exact (facts j hj (by omega)).2.1
    refine ⟨⟨rs.map g, s, t, ys, credit, by simpa using len, add, settled, trader, stored, check,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, creditLe⟩⟩
    all_goals obtain ⟨n, n1, n2, rfl⟩ := each_ x hx
    · exact (facts n n1 n2).1
    · exact (facts n n1 n2).2.1
    · exact (facts n n1 n2).2.2.1
    · exact (facts n n1 n2).2.2.2.1
    · exact (facts n n1 n2).2.2.2.2
    · have zipped : (d.fills[n], (g rs[n]).new) ∈ d.fills.zip ((rs.map g).map (·.new)) := by
        refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip, List.length_map, List.length_map]; omega, ?_⟩
        rw [List.getElem_zip, List.getElem_map, List.getElem_map]
      obtain ⟨lock, mem, -, -⟩ := topped (p := t) shorts d.fills (d.fills[n]) _ zipped
      exact unpaid_after (y := { (g rs[n]).new with lock }) (stored _ mem)
  have news (g : Offer × Result → Proofs.TradePurse.Fill) (y : Offer × Result → Position)
      (h : ∀ r, (g r).new = y r) : (rs.map g).map (·.new) = rs.map y := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => h r
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · have new := news (fun r => ⟨r.1.x, r.2.x, r.2.taker⟩) (·.2.x) fun _ => rfl
    refine one d.a (fun r => ⟨r.1.x, r.2.x, r.2.taker⟩) (credit := cA) add1 settled1
      (ys := a.2) ?_ ?_ ?_
      (bound d.a done.records.1 written.first (·.x) oA cA hoA hcA (congrArg Prod.snd top1) fun r hr => (short r hr).1)
      fun n h h' => ?_
    · rw [new, top1]
      exact written.first
    · rw [new, top1]
      exact written.first.traded
    · rw [new, top1]
      exact check1
    · obtain ⟨⟨o, k, c, nd⟩, -⟩ := per n h h'
      exact ⟨o, (short _ (List.getElem_mem _)).1, k, c, nd⟩
  · rw [List.mem_singleton.mp hp]
    have new := news (fun r => ⟨r.1.y, r.2.y, r.2.lp⟩) (·.2.y) fun _ => rfl
    refine one d.b (fun r => ⟨r.1.y, r.2.y, r.2.lp⟩) (credit := cB) add2 settled2
      (ys := b.2) ?_ ?_ ?_
      (bound d.b done.records.2 written.second (·.y) oB cB hoB hcB (congrArg Prod.snd top2) fun r hr => (short r hr).2)
      fun n h h' => ?_
    · rw [new, top2]
      exact written.second
    · rw [new, top2]
      exact written.second.traded
    · rw [new, top2]
      exact check2
    · obtain ⟨-, o, k, c, nd⟩ := per n h h'
      exact ⟨o, (short _ (List.getElem_mem _)).2, k, c, nd⟩

/-- 3. A side pays the price difference and its own fee, nothing else, and the market gets the fees. -/
theorem exactCost {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    (∀ p ∈ [d.a, d.b], equity d.after p =
      equity d.before p + (d.fills.map (·.result d.before p)).sum - (d.fills.map (·.cost d.before p)).sum) ∧
    ∀ f ∈ d.fills, (f.m d.after).rewardAccrued.toNat =
      (f.m d.before).rewardAccrued.toNat + f.fee d.before f.buyer + f.fee d.before f.seller := by
  refine ⟨fun p hp => ?_, fun f mem => ?_⟩
  · have both : PortfolioOf d.before d.pid d.dex p ∧ Fresh d.before p (d.fills.map (·.market)) := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨done.records.1, done.fresh.1⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨done.records.2, done.fresh.2⟩
    obtain ⟨run⟩ := runs done sane p hp
    exact equity_of done sane both.1 both.2 run.l run.len run.add run.settled run.trader fun x hx =>
      ⟨run.old x hx, run.short x hx, run.kept x hx, run.cost x hx, run.unpaidAfter x hx⟩
  · obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
    have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
    rw [now]
    exact (cost_in_words done sane mem fd.run).2.2.1

/-! ### Sentence 4: at the mark you can always get out -/

/-- A sum that equals the sum of larger numbers has each of them equal. -/
theorem all_full {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum = (l.map g).sum →
    ∀ x ∈ l, f x = g x := by
  intro l
  induction l with
  | nil => exact fun _ _ x h => absurd h List.not_mem_nil
  | cons a l ih =>
    intro le eq x hx
    have le_rest : (l.map f).sum ≤ (l.map g).sum := by
      clear ih eq hx
      induction l with
      | nil => exact Nat.le_refl _
      | cons b l ih =>
        simp only [List.map_cons, List.sum_cons]
        refine Nat.add_le_add (le b (List.mem_cons_of_mem _ List.mem_cons_self)) (ih fun y hy => le y ?_)
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
    have head := le a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at eq
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih (fun y hy => le y (List.mem_cons_of_mem _ hy)) (by omega) x hx

open Classical in
/-- 4. Who pays or opens needs a young price and full locks; who opens needs initial margin for everything. -/
theorem moreNeedsAll {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    ∀ p ∈ [d.a, d.b],
    (NeedsInitial d.before p d.fills ∨ 0 < (d.fills.map (·.cost d.before p)).sum →
      Priced d.before p ∧ Priced d.after p ∧ ∀ l ∈ positions d.after p, l.cachedMm ≤ l.lockedMm) ∧
    (NeedsInitial d.before p d.fills → (initialMargins d.after p : Int) ≤ cash d.after p +
      Audit.TradeText.credit d.after p) := by
  intro p hp
  have both : PortfolioOf d.before d.pid d.dex p ∧ Fresh d.before p (d.fills.map (·.market)) := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨done.records.1, done.fresh.1⟩
    · rw [List.mem_singleton.mp hp]
      exact ⟨done.records.2, done.fresh.2⟩
  obtain ⟨is, fresh⟩ := both
  obtain ⟨run⟩ := runs done sane p hp
  have first : (d.fills.zip run.l).map (·.1) = d.fills := List.map_fst_zip (by have := run.len; omega)
  have second : (d.fills.zip run.l).map (·.2) = run.l := List.map_snd_zip (by have := run.len; omega)
  have sums := (sane.2.1 p is).1
  obtain ⟨lockSplit, mmSplit, imSplit, restLock⟩ := purse_split done sane is fresh run.l run.len run.old
  have h1 : (portfolioAt d.before p).totalLockedMm.toNat = sumOf Rec.Leg.lockedMm (d.before.acctOrEmpty p).data :=
    sums.1
  have h2 : (portfolioAt d.before p).totalMm.toNat = sumOf Rec.Leg.cachedMm (d.before.acctOrEmpty p).data :=
    sums.2.1
  have h3 : (portfolioAt d.before p).totalIm.toNat = sumOf Rec.Leg.cachedIm (d.before.acctOrEmpty p).data :=
    sums.2.2.1
  have c1 : (purseOf d.before p).locked = (portfolioAt d.before p).totalLockedMm := rfl
  have c2 : (purseOf d.before p).allMm = (portfolioAt d.before p).totalMm := rfl
  have c3 : (purseOf d.before p).allIm = (portfolioAt d.before p).totalIm := rfl
  obtain ⟨-, locked, allMm, -, -, -, gets, pays, needs⟩ := Proofs.TradePurse.addAll_exact run.add
    (by rw [c1]; omega) (by rw [c2]; omega) (by rw [c3]; omega)
  rw [c1] at locked
  rw [c2] at allMm
  obtain ⟨-, -, -, shape, -⟩ := Proofs.TradePurse.settled_iff.mp run.settled
  have tl : run.t.locked = run.s.locked := by rw [shape]
  have tmm : run.t.allMm = run.s.allMm := by rw [shape]
  have tsum : run.t.sum = run.s.sum := by rw [shape]
  have short : ∀ y ∈ run.l.map (·.new), y.lock ≤ y.mm := by
    intro y hy
    rw [← second, List.map_map] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact run.short x hx
  have miss : Proofs.TradePurse.missing (run.l.map (·.new)) + Proofs.TradePurse.total run.l (·.new.lock) =
      Proofs.TradePurse.total run.l (·.new.mm) := by
    have each : ∀ y ∈ run.l, y.new.lock.toNat ≤ y.new.mm.toNat := fun y hy =>
      UInt64.le_iff_toNat_le.mp (short _ (List.mem_map_of_mem hy))
    generalize run.l = l at each
    induction l with
    | nil => rfl
    | cons y l ih =>
      have head := each y List.mem_cons_self
      have rest := ih fun z hz => each z (List.mem_cons_of_mem _ hz)
      have cons : Proofs.TradePurse.missing ((y :: l).map (·.new)) =
          y.new.mm.toNat - y.new.lock.toNat + Proofs.TradePurse.missing (l.map (·.new)) := rfl
      rw [cons, Proofs.TradePurse.total_cons, Proofs.TradePurse.total_cons]
      omega
  have tl' := congrArg UInt64.toNat tl
  have top := Proofs.TradePurse.topAll_keeps (p := run.t) short (by
    have := run.s.allMm.toNat_lt
    omega)
  dsimp only at top
  obtain ⟨money, keptMm, keptIm, keptSum⟩ := top
  have checked := (Proofs.TradePurse.check_iff.mp run.check).2
  rw [keptSum, tsum] at checked
  have initial : NeedsInitial d.before p d.fills → run.s.sum.needsInitial = true := by
    rintro ⟨f, hf, h⟩
    rw [← first] at hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact needs.mpr (.inr ⟨x.2, (List.of_mem_zip hx).2, (run.needs x hx).mpr h⟩)
  have paying : 0 < (d.fills.map (·.cost d.before p)).sum → run.s.sum.gets.toNat < run.s.sum.pays.toNat := by
    intro h
    have z1 : (purseOf d.before p).sum.gets.toNat = 0 := rfl
    have z2 : (purseOf d.before p).sum.pays.toNat = 0 := rfl
    rw [z1] at gets
    rw [z2] at pays
    have diff : (Proofs.TradePurse.total run.l (·.tally.pays) : Int) - Proofs.TradePurse.total run.l (·.tally.gets) =
        (d.fills.map (·.cost d.before p)).sum := by
      have each := run.cost
      unfold Proofs.TradePurse.total
      conv => lhs; rw [← second]
      conv => rhs; rw [← first]
      simp only [List.map_map, Function.comp_def]
      revert each
      generalize d.fills.zip run.l = z
      intro each
      induction z with
      | nil => rfl
      | cons x z ih =>
        have head := each x List.mem_cons_self
        have rest := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.sum_cons, Int.natCast_add]
        omega
    omega
  have header := run.trader.header
  have hLocked := congrArg (·.totalLockedMm.toNat) header
  have hCapital := congrArg (·.capital.toNat) header
  have hMm := congrArg (·.totalMm.toNat) header
  have hIm := congrArg (·.totalIm.toNat) header
  dsimp only at hLocked hCapital hMm hIm
  have after := run.trader.sound.2
  have a1 : (portfolioAt d.after p).totalLockedMm.toNat = sumOf Rec.Leg.lockedMm (d.after.acctOrEmpty p).data :=
    after.1
  have a2 : (portfolioAt d.after p).totalMm.toNat = sumOf Rec.Leg.cachedMm (d.after.acctOrEmpty p).data := after.2.1
  have a3 : (portfolioAt d.after p).totalIm.toNat = sumOf Rec.Leg.cachedIm (d.after.acctOrEmpty p).data := after.2.2.1
  have positionsSum (field : Rec.Leg → UInt64) : sumOf field (d.after.acctOrEmpty p).data =
      ((positions d.after p).map fun q => (field q).toNat).sum := Proofs.PortfolioThen.active_sum field _
  refine ⟨fun more => ?_, fun more => ?_⟩
  · have charged : run.s.sum.needsInitial = true ∨ run.s.sum.gets.toNat < run.s.sum.pays.toNat :=
      more.imp initial paying
    obtain ⟨young, full, -⟩ := checked charged
    have young_ : YoungFor d.before p d.fills := of_decide_eq_true young
    refine ⟨young_.1, ?_, ?_⟩
    · intro l mem side
      intro m active
      by_cases traded : l.market ∈ d.fills.map (·.market)
      · obtain ⟨f, hf, hk⟩ := List.mem_map.mp traded
        obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done hf
        have now : m = marketWith (f.m d.before) m' := by
          change marketAt d.after l.market = _
          rw [← hk]
          exact fd.market
        rw [now] at active ⊢
        have old := young_.2 f hf active
        unfold Young at old ⊢
        rw [done.slot]
        exact old
      · obtain ⟨old, same⟩ := untraded_market done sane is run.trader l mem traded
        have e : m = marketAt d.before l.market := same
        rw [e] at active ⊢
        have young__ := young_.1 l old side active
        unfold Young at young__ ⊢
        rw [done.slot]
        exact young__
    · have le : ∀ q ∈ positions d.after p, q.lockedMm.toNat ≤ q.cachedMm.toNat := by
        intro q mem
        by_cases traded : q.market ∈ d.fills.map (·.market)
        · obtain ⟨f, hf, hk⟩ := List.mem_map.mp traded
          have inLegs : q ∈ legsIn d.after p f.market := List.mem_filter.mpr ⟨mem, decide_eq_true hk.symm⟩
          rw [← first] at hf
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
          have zipped : (x.1, x.2.new) ∈ d.fills.zip (run.l.map (·.new)) := by
            rw [List.zip_map_right]
            exact List.mem_map.mpr ⟨x, hx, rfl⟩
          obtain ⟨lock, memT, -, high⟩ := topped (p := run.t) short d.fills x.1 x.2.new zipped
          have stored : Stored d.after p x.1.market (x.1.m d.before).marketId { x.2.new with lock := lock } :=
            run.stored _ memT
          unfold Stored at stored
          split at stored
          · rw [stored] at inLegs
            exact absurd inLegs List.not_mem_nil
          · obtain ⟨l', one, holds⟩ := stored
            rw [one, List.mem_singleton] at inLegs
            subst inLegs
            obtain ⟨-, -, -, cmm, -, locked_⟩ := holds.numbers
            rw [cmm, locked_]
            exact UInt64.le_iff_toNat_le.mp high
        · obtain ⟨old, -⟩ := untraded_market done sane is run.trader q mem traded
          exact UInt64.le_iff_toNat_le.mp (fresh q old traded).2.1
      have equal : ((positions d.after p).map fun q => q.lockedMm.toNat).sum =
          ((positions d.after p).map fun q => q.cachedMm.toNat).sum := by
        have k1 := positionsSum (·.lockedMm)
        have k2 := positionsSum (·.cachedMm)
        have full' := congrArg UInt64.toNat full
        rw [keptMm] at full'
        have k3 : (topAll run.t (run.l.map (·.new))).1.allMm.toNat = run.t.allMm.toNat := by rw [keptMm]
        change sumOf Rec.Leg.lockedMm (d.after.acctOrEmpty p).data = _ at k1
        change sumOf Rec.Leg.cachedMm (d.after.acctOrEmpty p).data = _ at k2
        omega
      intro q mem
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq (all_full le equal q mem).symm)
  · obtain ⟨-, -, enough⟩ := checked (.inl (initial more))
    have enough_ := enough (by rw [keptSum, tsum]; exact initial more)
    have settled := settled_after done sane p hp
    have margins : initialMargins d.after p ≤ ((positions d.after p).map fun q => q.cachedIm.toNat).sum := by
      unfold initialMargins
      have each : ∀ q ∈ positions d.after p, q.side ≠ SIDE_FLAT → im q (marketAt d.after q.market) = q.cachedIm.toNat :=
        fun q mem side => ((settled q mem side).2.2).symm
      revert each
      generalize positions d.after p = z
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
    have k := positionsSum (·.cachedIm)
    change sumOf Rec.Leg.cachedIm (d.after.acctOrEmpty p).data = _ at k
    have bound := run.creditLe
    have k3 : (topAll run.t (run.l.map (·.new))).1.allIm.toNat = run.t.allIm.toNat := by rw [keptIm]
    unfold cash
    omega

/-! ### Sentence 8: the premium average -/

theorem below {base far : Nat} (le : far ≤ base) : (base : Int) + -(far : Int) = ((base - far : Nat) : Int) := by
  omega

theorem premiumMoves {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    ∀ f ∈ d.fills,
    let m := f.m d.before; let old : Int := m.premiumEwma.toNat
    let new : Int := (f.m d.after).premiumEwma.toNat
    let far : Int := min (f.far d.before * 1000000 / f.mark d.before) (m.maxMoveBps.toNat * 100)
    let own : Int := PREM_ZERO.toNat + (if f.price = 0 then 0 else if f.mark d.before ≤ f.price then far else -far)
    (m.tradeFeeBps = 0 ∨ f.bothClose d.before = f.qty → new = old) ∧
    min old own ≤ new ∧ new ≤ max old own ∧ 4 * (new - old).natAbs ≤ (own - old).natAbs ∧
    (new - old).natAbs * max (f.m d.after).oiLong.toNat (f.m d.after).oiShort.toNat ≤
      (own - old).natAbs * (f.handedOver d.before + f.bothOpen d.before) := by
  intro f mem m old new far own
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have header := done.header f mem
  have so := sound done sane mem
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  have maxPrice : MAX_PRICE.toNat < 2 ^ 64 := MAX_PRICE.toNat_lt
  have price : (UInt64.ofNat f.price).toNat = f.price := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt header.sizes.2 maxPrice)
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have now : f.m d.after = marketWith m m' := fd.market
  have newIs : new = (m'.premium.toNat : Int) := by
    change (((f.m d.after).premiumEwma.toNat : Nat) : Int) = _
    rw [now]
    rfl
  have oiL : (f.m d.after).oiLong = m'.long.contracts := by rw [now]; rfl
  have oiS : (f.m d.after).oiShort = m'.short.contracts := by rw [now]; rfl
  have limits := sane.2.2.1 f.market (done.markets f mem).1
  obtain ⟨-, maxL, maxS, subL, subS, -, -, -, bands, -, -, -, -, maxMove, maxMark, premLow, premHigh, -⟩ := limits
  have market : marketAt d.before f.market = m := rfl
  rw [market] at maxL maxS maxMove maxMark premLow premHigh
  -- who holds what before
  obtain ⟨short, long, hs0, hl0, -⟩ := Proofs.TradeEffects.fill_fits fd.run
  have hs : short.toNat = Proofs.TradeEffects.heldOf (bookOf m).short (read d.before f.buyer f.market).short := hs0
  have hl : long.toNat = Proofs.TradeEffects.heldOf (bookOf m).long (read d.before f.seller f.market).long := hl0
  have buyerShort : (-position d.before f.buyer f.market).toNat = short.toNat := by
    rw [position_before sane isB.1, market, hs]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.1 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sellerLong : (position d.before f.seller f.market).toNat = long.toNat := by
    rw [position_before sane isB.2, market, hl]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.2 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have held (side : Impl.Settle.Side) (u : UInt64) (le : u.toNat ≤ side.units.toNat) :
      Proofs.TradeEffects.heldOf side u ≤ side.contracts.toNat := by
    unfold Proofs.TradeEffects.heldOf Proofs.TradeSides.worth
    split
    · omega
    · rename_i cut
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ le)
  have shortLe : short.toNat ≤ m.oiShort.toNat := by
    rw [hs]
    have w := so.within.2
    refine held (bookOf m).short (read d.before f.buyer f.market).short ?_
    change _ ≤ (bookOf (f.m d.before)).short.units.toNat
    omega
  have longLe : long.toNat ≤ m.oiLong.toNat := by
    rw [hl]
    have w := so.within.1
    refine held (bookOf m).long (read d.before f.seller f.market).long ?_
    change _ ≤ (bookOf (f.m d.before)).long.units.toNat
    omega
  have sp := Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) short long
  have closes : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).closes.toNat = f.bothClose d.before := by
    unfold Fill.bothClose
    rw [sp.1, qty, buyerShort, sellerLong]
  have over : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).over.toNat = f.handedOver d.before := by
    unfold Fill.handedOver
    rw [sp.2.1, closes, qty, buyerShort, sellerLong]
  have opens : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens.toNat = f.bothOpen d.before := by
    unfold Fill.bothOpen
    have := sp.2.2
    rw [← closes, ← over]
    omega
  obtain ⟨⟨-, -, -⟩, interest, -⟩ := contracts_moved done sane mem
  dsimp only at interest
  have longs : m'.long.contracts.toNat + f.bothClose d.before = m.oiLong.toNat + f.bothOpen d.before := by
    have := interest.1
    rw [oiL] at this
    exact this
  have shorts : m'.short.contracts.toNat + f.bothClose d.before = m.oiShort.toNat + f.bothOpen d.before := by
    have := interest.2
    rw [oiS] at this
    exact this
  have us : short.toNat.toUInt64 = short := UInt64.ofNat_toNat
  have ul : long.toNat.toUInt64 = long := UInt64.ofNat_toNat
  obtain ⟨split_, isSplit, none, some⟩ := Proofs.TradeEffects.fill_premium fd.run
  have s_eq : split_ = Impl.TradeMoney.split (UInt64.ofNat f.qty) short long := by
    rw [isSplit, ← hs, ← hl, us, ul]
  rw [s_eq, over, opens] at none some
  -- nothing moves: no fee, or both only close
  have stays : f.handedOver d.before + f.bothOpen d.before = 0 → new = old := fun z => by
    rw [newIs, none z]
    rfl
  have still : f.bothClose d.before = f.qty → f.handedOver d.before + f.bothOpen d.before = 0 := by
    intro h
    have := sp.2.2
    rw [closes, over, opens, qty] at this
    omega
  by_cases moved : f.handedOver d.before + f.bothOpen d.before = 0
  · have same := stays moved
    rw [same]
    refine ⟨fun _ => rfl, Int.min_le_left _ _, Int.le_max_left _ _, ?_, ?_⟩
    · rw [Int.sub_self]
      exact Nat.zero_le _
    · rw [Int.sub_self, Int.natAbs_zero, Nat.zero_mul]
      exact Nat.zero_le _
  have bound : f.handedOver d.before + f.bothOpen d.before ≤ 10 ^ 13 := by
    have top : MAX_OI.toNat = 10 ^ 13 := rfl
    have a := UInt64.le_iff_toNat_le.mp maxL
    have b := UInt64.le_iff_toNat_le.mp maxS
    obtain ⟨short2, long2, hs2, hl2, -, -, -, limits2⟩ := Proofs.TradeEffects.fill_fits fd.run
    dsimp only at limits2
    have o : f.handedOver d.before = min (f.qty - f.bothClose d.before)
        (max short.toNat long.toNat - f.bothClose d.before) := by
      unfold Fill.handedOver
      rw [buyerShort, sellerLong]
    have c : f.bothClose d.before = min f.qty (min short.toNat long.toNat) := by
      unfold Fill.bothClose
      rw [buyerShort, sellerLong]
    have sum := sp.2.2
    rw [closes, over, opens, qty] at sum
    by_cases none_ : f.bothOpen d.before = 0
    · omega
    have same2 : short2 = short ∧ long2 = long :=
      ⟨UInt64.toNat_inj.mp (by rw [hs2, hs]), UInt64.toNat_inj.mp (by rw [hl2, hl])⟩
    rw [same2.1, same2.2] at limits2
    have o2 : (Impl.TradeMoney.split (⟨UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ : Order).qty short long).opens ≠
        0 := fun z => none_ (by
      rw [← opens]
      exact congrArg UInt64.toNat z)
    obtain ⟨-, -, l3, l4, -⟩ := limits2.resolve_left o2
    have c3 := UInt64.le_iff_toNat_le.mp l3
    have c4 := UInt64.le_iff_toNat_le.mp l4
    omega
  have mark : (termsOf m).mark.toNat = f.mark d.before := rfl
  have chosen : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark).toNat =
      if f.price = 0 then f.mark d.before else f.price := by
    unfold pick
    by_cases z : f.price = 0
    · have z' : UInt64.ofNat f.price = 0 := by rw [z]; rfl
      rw [z', show ((0 : UInt64) != 0) = false from rfl, ite_eq_right Bool.false_ne_true, ite_eq_left z, mark]
    · have nz : UInt64.ofNat f.price ≠ 0 := fun h => z (by rw [← price, h]; rfl)
      rw [ite_eq_right z, show (UInt64.ofNat f.price != 0) = true by simpa using nz, ite_eq_left rfl, price]
  have p12 : MAX_PRICE.toNat = 10 ^ 12 := rfl
  have markLe := UInt64.le_iff_toNat_le.mp maxMark
  have priceLe : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark).toNat ≤ 10 ^ 12 := by
    rw [chosen]
    have := header.sizes.2
    split
    · change m.markPrice.toNat ≤ _
      omega
    · omega
  have moveLe : (termsOf m).maxMoveBps.toNat ≤ 10000 := by
    have := UInt64.le_iff_toNat_le.mp maxMove
    have e : (1500 : UInt64).toNat = 1500 := rfl
    change m.maxMoveBps.toNat ≤ 10000
    omega
  have pulled := some moveLe priceLe (by change m.markPrice.toNat ≤ _; omega) bound ⟨premLow, premHigh⟩ moved
  have newNat : m'.premium.toNat = m'.premium.toNat := rfl
  have own_ : own = (Proofs.TradeStep.target (termsOf m)
      (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark) : Int) := by
    change (PREM_ZERO.toNat : Int) + _ = _
    have z62 : PREM_ZERO.toNat = 4611686018427387904 := by decide
    have dist : Proofs.TradeStep.distance (termsOf m)
        (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark) ≤ 10 ^ 6 := by
      unfold Proofs.TradeStep.distance
      refine Nat.le_trans (Nat.min_le_right _ _) ?_
      omega
    unfold Proofs.TradeStep.target
    simp only [UInt64.le_iff_toNat_le, mark, chosen]
    by_cases z : f.price = 0
    · rw [ite_eq_left z, ite_eq_left z, ite_eq_left (Nat.le_refl _)]
      have d0 : Proofs.TradeStep.distance (termsOf m)
          (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark) = 0 := by
        unfold Proofs.TradeStep.distance
        rw [chosen, ite_eq_left z, mark, Nat.sub_self, Nat.add_zero, Nat.zero_mul, Nat.zero_div]
        exact Nat.zero_min _
      rw [d0]
      omega
    have farIs : far = (Proofs.TradeStep.distance (termsOf m)
        (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf m).mark) : Int) := by
      change Min.min ((f.far d.before : Int) * 1000000 / (f.mark d.before : Int)) ((m.maxMoveBps.toNat : Int) * 100) = _
      unfold Proofs.TradeStep.distance Fill.far
      rw [chosen, ite_eq_right z, mark]
      change _ = ((min ((f.price - f.mark d.before + (f.mark d.before - f.price)) * 1000000 / f.mark d.before)
        (m.maxMoveBps.toNat * 100) : Nat) : Int)
      have q : ((f.price - f.mark d.before + (f.mark d.before - f.price) : Nat) : Int) * 1000000 /
          (f.mark d.before : Int) =
          (((f.price - f.mark d.before + (f.mark d.before - f.price)) * 1000000 / f.mark d.before : Nat) : Int) := by
        rw [Int.natCast_ediv, Int.natCast_mul]
        rfl
      rw [q]
      generalize (f.price - f.mark d.before + (f.mark d.before - f.price)) * 1000000 / f.mark d.before = v
      omega
    rw [ite_eq_right z, ite_eq_right z, farIs]
    split
    · exact (Int.natCast_add _ _).symm
    · exact below (Nat.le_trans dist (by rw [z62]; decide))
  have contracts : (Impl.Settle.greatest m'.long.contracts m'.short.contracts).toNat =
      max (f.m d.after).oiLong.toNat (f.m d.after).oiShort.toNat := by
    rw [oiL, oiS, Settle.greatest_toNat]
  have movedNat : (split_.over + split_.opens).toNat = f.handedOver d.before + f.bothOpen d.before := by
    rw [s_eq, Settle.add_toNat (by rw [over, opens]; omega), over, opens]
  rw [s_eq] at movedNat
  have prem : (bookOf (f.m d.before)).premium = m.premiumEwma := rfl
  rw [prem] at pulled
  dsimp only at pulled
  have terms : termsOf (f.m d.before) = termsOf m := rfl
  rw [terms] at pulled
  have oldIs : old = (m.premiumEwma.toNat : Int) := rfl
  refine ⟨fun h => ?_, ?_, ?_, ?_, ?_⟩
  · rcases h with h | h
    · rw [newIs, pulled.free (.inl h), oldIs]
    · exact absurd (still h) moved
  · have := pulled.between
    rw [newIs, own_, oldIs]
    omega
  · have := pulled.between
    rw [newIs, own_, oldIs]
    omega
  · have := pulled.quarter
    rw [newIs, own_, oldIs]
    exact this
  · have := pulled.share
    rw [newIs, own_, oldIs, ← contracts, ← movedNat]
    exact this

end Percolator.Core.Proofs.TradeDone
