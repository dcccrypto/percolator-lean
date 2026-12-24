import Percolator.Core.Proofs.TakeoverRan
import Percolator.Core.Proofs.TradeRows
import Percolator.Core.Proofs.MarketWrites
import Percolator.Core.Proofs.PortfolioTable
import Percolator.Core.Proofs.TakeoverMoney
import Percolator.Core.Proofs.TradeSums

/-!
# An accepted `TakeoverProgram.call` is a takeover

`accepted`: the checks and the calculations of `call` succeed, and the runtime writes what `call.after` gives. Then the
chain before and after are a `TakeoverDone.Done` and `Signed`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverRan

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TakeoverProgram
open Percolator.Core.Proofs.TradeTable

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
variable (count : 4 ≤ ms.length)

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf marketAt portfolioAt positionIn

/-! ### What the writes leave in a portfolio -/

/-- The two offsets that the top-up reads of a record give the numbers of its position. -/
theorem top_view (a : Fin 4) (d : ByteArray) (j : Nat) :
    topUp.view.eval (OfferCall.record (Impl.TradeRecords.holdings a) d j) = ⟨(positionIn d j).lockedMm,
      (positionIn d j).cachedMm, (positionIn d j).rawBasis, (positionIn d j).posPnl⟩ := by
  rw [Words.positionIn_eq]
  have e {i : Nat} (h : i + 8 ≤ 96) := PortfolioLegs.extract_u64 (t := d) (a := 136 + j * 96) (n := 96) h
  change Held.mk (byteArrayReadU64 (d.extract (136 + j * 96) (136 + j * 96 + 96)) 88)
    (byteArrayReadU64 (d.extract (136 + j * 96) (136 + j * 96 + 96)) 72)
    (byteArrayReadU64 (d.extract (136 + j * 96) (136 + j * 96 + 96)) 48)
    (byteArrayReadU64 (d.extract (136 + j * 96) (136 + j * 96 + 96)) 64) = _
  rw [e (by decide), e (by decide), e (by decide), e (by decide)]
  rfl

/-- The numbers of the new position, as the takeover leaves them. -/
structure Sound (y : Impl.TradeFill.Position) : Prop where
  oneSide : y.long = 0 ∨ y.short = 0
  flat : y.long = 0 → y.short = 0 → y.mm = 0 ∧ y.im = 0 ∧ y.lock = 0

/-- The record table after the top-up: of the market `key` it holds `y`, or nothing; the rest is as before. -/
structure Table (d₀ F : ByteArray) (key : Pubkey) (id : UInt64) (had y : Impl.TradeFill.Position) : Prop where
  good : TradeRows.Good F
  head : ∀ i < 136, byteArrayRead F i = byteArrayRead d₀ i
  rows : TradeRows.Rows d₀ F [⟨key, id, if y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0 then none else some y⟩]
  sums : ∀ f g, TradeRows.Reads f g → (y.long = 0 → y.short = 0 → g y = 0) →
    TradeRows.sumRec f F + (g had).toNat = TradeRows.sumRec f d₀ + (g y).toNat

theorem table_of {d₀ T F : ByteArray} (good : TradeRows.Good d₀) {a : Fin 4} {key : Pubkey} {id : UInt64} {j : Nat}
    (placed_ : call.place (Impl.TradeRecords.holdings a) d₀ id key = .ok (j, T)) {had y : Impl.TradeFill.Position}
    (read_ : TradeDone.positionOf (positionIn T j) = had) (sound : Sound y)
    {r : Option Nat} (found : call.find (Impl.TradeRecords.holdings a)
      (OfferCall.put T (136 + j * 96) (Impl.TradeRecords.positionWords y)) id key = .ok r)
    (cleared_ : ∀ k, r = some k → F = cleared (OfferCall.put T (136 + j * 96) (Impl.TradeRecords.positionWords y)) k) :
    Table d₀ F key id had y := by
  have fill := TradeRows.Rows.fill (TradeRows.Rows.nil good) good (key := key) (id := id) (by simp) placed_
  obtain ⟨held_, -, -, each⟩ := fill
  obtain ⟨rs, sums⟩ := each y
  have held_is : TradeRows.held d₀ id = had := held_.symm.trans read_
  generalize OfferCall.put T (136 + j * 96) (Impl.TradeRecords.positionWords y) = M at rs sums found cleared_
  obtain ⟨k0, k0lt, k0eq⟩ := rs.each _ (List.mem_singleton.mpr rfl : (⟨key, id, some y⟩ : TradeRows.Row) ∈ _)
  have there : call.find (Impl.TradeRecords.holdings a) M id key = .ok (some k0) :=
    TradeRows.find_there rs.toGood k0lt k0eq
  have some_ : r = some k0 := Except.ok.inj (found.symm.trans there)
  subst some_
  have is := cleared_ k0 rfl
  obtain ⟨lt, used, id_, -⟩ := find_some there
  have rec_ : positionIn M k0 = TradeRows.recordOf key id y := by
    obtain ⟨k, klt, eq⟩ := rs.each _ (List.mem_singleton.mpr rfl : (⟨key, id, some y⟩ : TradeRows.Row) ∈ _)
    have same := rs.once k0 lt k klt used (by
      rw [eq]
      exact TradeRows.recordOf_used _ _ _) (by
      rw [id_, eq]
      rfl)
    rw [same]
    exact eq
  have view := top_view (2 : Fin 4) M k0
  have kept : (positionIn M k0).lockedMm = y.lock ∧ (positionIn M k0).rawBasis = y.long + y.short ∧
      (positionIn M k0).posPnl = y.unpaid := by
    rw [rec_]
    exact ⟨rfl, rfl, rfl⟩
  have upd1 : Upd M M k0 (locked (positionIn M k0) y.lock) :=
    ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, by rw [← kept.1]; rfl⟩
  have empty_iff : (y.lock == 0 && y.long + y.short == 0 && y.unpaid == 0) = true ↔
      (y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0) := by
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨-, total⟩, unpaid⟩
      rcases sound.oneSide with z | z
      · rw [z, UInt64.zero_add] at total
        exact ⟨z, total, unpaid⟩
      · rw [z, UInt64.add_zero] at total
        exact ⟨total, z, unpaid⟩
    · rintro ⟨l, s, unpaid⟩
      exact ⟨⟨(sound.flat l s).2.2, by rw [l, s]; rfl⟩, unpaid⟩
  have upd : ∃ upd : Upd M F k0 (TradeRows.leftOf key id
      (if y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0 then none else some y)), True := by
    refine ⟨?_, trivial⟩
    rw [is]
    unfold cleared
    dsimp only
    rw [view, kept.1, kept.2.1, kept.2.2]
    by_cases empty : y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0
    · rw [ite_eq_left (empty_iff.mpr empty), ite_eq_left empty]
      exact upd1.trans (erased (upd1.size.trans rs.size) lt)
    · rw [ite_eq_right (fun h => empty (empty_iff.mp h)), ite_eq_right empty]
      have same : locked (positionIn M k0) y.lock = TradeRows.recordOf key id y := by
        rw [rec_]
        rfl
      rw [same] at upd1
      exact upd1
  obtain ⟨upd, -⟩ := upd
  have rows := TradeRows.Rows.change (A := []) (B := []) rs (by simp) lt rec_ upd
  refine ⟨rows.toGood, rows.head, rows, fun f g r flat => ?_⟩
  have one := sums f g r
  rw [held_is] at one
  have two := TradeRows.sum_upd upd lt f
  have new_ : f (positionIn M k0) = g y := by rw [rec_, r.new]
  have left_ : f (TradeRows.leftOf key id (if y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0 then none else some y)) =
      g y := by
    by_cases empty : y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0
    · rw [ite_eq_left empty]
      change f noPosition = _
      rw [r.of noPosition, TradeRows.empty_position, r.zero, flat empty.1 empty.2.1]
    · rw [ite_eq_right empty]
      exact r.new _ _ _
  rw [new_, left_] at two
  omega

theorem filter_map_same {α β : Type} (Q : β → Bool) (f g : α → β) : ∀ l : List α,
    (∀ i ∈ l, Q (f i) = true ∨ Q (g i) = true → f i = g i) → (l.map f).filter Q = (l.map g).filter Q
  | [], _ => rfl
  | a :: l, same => by
    have rest := filter_map_same Q f g l fun i m => same i (List.mem_cons_of_mem _ m)
    have one := same a List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.filter_cons, List.filter_cons, rest]
    by_cases hf : Q (f a) = true
    · rw [one (.inl hf)]
    · by_cases hg : Q (g a) = true
      · exact absurd (one (.inr hg) ▸ hg) hf
      · rw [ite_eq_right hf, ite_eq_right hg]

theorem filter_one {p : Nat → Bool} {n j : Nat} (lt : j < n) (at_ : p j = true)
    (only : ∀ i < n, p i = true → i = j) : (List.range n).filter p = [j] := by
  have mem : j ∈ (List.range n).filter p := List.mem_filter.mpr ⟨List.mem_range.mpr lt, at_⟩
  have all : ∀ i ∈ (List.range n).filter p, i = j := fun i m => by
    obtain ⟨r, q⟩ := List.mem_filter.mp m
    exact only i (List.mem_range.mp r) q
  have nodup : ((List.range n).filter p).Nodup := List.nodup_range.sublist List.filter_sublist
  revert mem all nodup
  generalize (List.range n).filter p = l
  intro mem all nodup
  match l, mem, all, nodup with
  | [a], _, all, _ => rw [all a List.mem_cons_self]
  | a :: b :: rest, _, all, nodup =>
    have e : a = b := (all a List.mem_cons_self).trans (all b (List.mem_cons_of_mem _ List.mem_cons_self)).symm
    exact absurd (e ▸ List.mem_cons_self) (List.nodup_cons.mp nodup).1

/-- The records of market `k` in a portfolio with this data. -/
def legsOf (d : ByteArray) (k : Pubkey) : List Rec.Leg :=
  ((List.range 8).map (positionIn d)).filter fun l => decide (l.active ≠ 0) && decide (l.market = k)

theorem legs_is (c : Chain) (p k : Pubkey) : TradeText.legsIn c p k = legsOf (c.acctOrEmpty p).data k := by
  unfold TradeText.legsIn Positions.positions legsOf
  rw [List.filter_filter]
  exact List.filter_congr fun l _ => Bool.and_comm ..

/-- What the table holds, market by market. -/
theorem table_legs {d₀ F : ByteArray} {key : Pubkey} {id : UInt64} {had y : Impl.TradeFill.Position}
    (t : Table d₀ F key id had y)
    (only : ∀ i < 8, (positionIn d₀ i).active ≠ 0 → (positionIn d₀ i).marketId = id → (positionIn d₀ i).market = key)
    (numbered : ∀ i < 8, (positionIn d₀ i).active ≠ 0 → (positionIn d₀ i).market = key →
      (positionIn d₀ i).marketId = id) :
    (∀ k, k ≠ key → legsOf F k = legsOf d₀ k) ∧
      legsOf F key = if y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0 then [] else [TradeRows.recordOf key id y] := by
  have rows := t.rows
  have listed : ∀ now : Option Impl.TradeFill.Position, ([⟨key, id, now⟩] : List TradeRows.Row).map (·.id) = [id] :=
    fun _ => rfl
  -- a record of another market is the record that was there
  have same : ∀ j < 8, (positionIn F j).active ≠ 0 → (positionIn F j).marketId ≠ id →
      positionIn d₀ j = positionIn F j :=
    fun j lt used ne => rows.rest j lt used (by rwa [listed, List.mem_singleton])
  have stays : ∀ j < 8, (positionIn d₀ j).active ≠ 0 → (positionIn d₀ j).marketId ≠ id →
      positionIn F j = positionIn d₀ j :=
    fun j lt used ne => rows.kept j lt used (by rwa [listed, List.mem_singleton])
  have now_in := rows.each _ List.mem_cons_self
  unfold TradeRows.Row.In at now_in
  -- the records with this number are of this market
  have of_key : ∀ j < 8, (positionIn F j).active ≠ 0 → (positionIn F j).marketId = id →
      ¬ (y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0) ∧ positionIn F j = TradeRows.recordOf key id y := by
    intro j lt used is
    by_cases empty : y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0
    · rw [ite_eq_left empty] at now_in
      exact absurd is (now_in j lt used)
    rw [ite_eq_right empty] at now_in
    obtain ⟨k, klt, eq⟩ := now_in
    have used' : (positionIn F k).active ≠ 0 := by
      rw [eq]
      exact TradeRows.recordOf_used _ _ _
    have := t.good.once j lt k klt used used' (by
      rw [is, eq]
      rfl)
    exact ⟨empty, this ▸ eq⟩
  have numbered' : ∀ j < 8, (positionIn F j).active ≠ 0 → (positionIn F j).market = key →
      (positionIn F j).marketId = id := by
    intro j lt used is
    by_cases number : (positionIn F j).marketId = id
    · exact number
    have before := same j lt used number
    rw [← before] at used is ⊢
    exact numbered j lt used is
  refine ⟨fun k ne => ?_, ?_⟩
  · refine filter_map_same _ _ _ _ fun j m q => ?_
    have lt := List.mem_range.mp m
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q
    rcases q with ⟨used, is⟩ | ⟨used, is⟩
    · have number : (positionIn F j).marketId ≠ id := fun h => by
        rw [(of_key j lt used h).2] at is
        exact ne is.symm
      exact (same j lt used number).symm
    · have number : (positionIn d₀ j).marketId ≠ id := fun h => ne (is.symm.trans (only j lt used h))
      exact stays j lt used number
  · unfold legsOf
    by_cases empty : y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0
    · rw [ite_eq_left empty]
      refine List.filter_eq_nil_iff.mpr fun l m q => ?_
      obtain ⟨j, mj, rfl⟩ := List.mem_map.mp m
      have lt := List.mem_range.mp mj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at q
      exact (of_key j lt q.1 (numbered' j lt q.1 q.2)).1 empty
    · rw [ite_eq_right empty]
      rw [ite_eq_right empty] at now_in
      obtain ⟨j, lt, eq⟩ := now_in
      have used : (positionIn F j).active ≠ 0 := by
        rw [eq]
        exact TradeRows.recordOf_used _ _ _
      rw [List.filter_map, filter_one (j := j) lt, List.map_cons, List.map_nil, eq]
      · change (decide ((positionIn F j).active ≠ 0) && decide ((positionIn F j).market = key)) = true
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        refine ⟨used, ?_⟩
        rw [eq]
        rfl
      · intro i ilt q
        change (decide ((positionIn F i).active ≠ 0) && decide ((positionIn F i).market = key)) = true at q
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at q
        exact t.good.once i ilt j lt q.1 used (by
          rw [numbered' i ilt q.1 q.2, eq]
          rfl)

/-! ### The header -/

/-- The data of a portfolio after the call: the records, and the four numbers of the header. -/
def headed (F : ByteArray) (w : Impl.TradeFill.Purse) : ByteArray :=
  Words.put F [(104, w.free), (112, w.locked), (120, w.allMm), (128, w.allIm)]

theorem headed_position (F : ByteArray) (w : Impl.TradeFill.Purse) (j : Nat) :
    positionIn (headed F w) j = positionIn F j := by
  rw [Words.positionIn_eq, Words.positionIn_eq]
  refine Words.leg_other (fun a m => ?_) F
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

theorem header_same {d d' : ByteArray} (same : ∀ i < 136, byteArrayRead d' i = byteArrayRead d i) :
    Rec.Portfolio.readBytes d' = Rec.Portfolio.readBytes d ∧ byteArrayReadU32 d' 0 = byteArrayReadU32 d 0 := by
  have tag : byteArrayReadU32 d' 0 = byteArrayReadU32 d 0 := by
    simp only [byteArrayReadU32, Nat.zero_add]
    simp (discharger := omega) only [same]
  refine ⟨?_, tag⟩
  unfold Rec.Portfolio.readBytes
  simp only [byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32]
  simp (discharger := decide) only [same]

/-- One portfolio of the takeover, from what its table holds and the two header writes. -/
theorem side_done (h : TakeoverText.Hit) {p : Pubkey} (sane : Positions.Sane h.before h.pid h.dex)
    (is : PortfolioOf h.before h.pid h.dex p) {F : ByteArray} {had y : Impl.TradeFill.Position}
    (t : Table (h.before.acctOrEmpty p).data F h.market h.m.marketId had y) (sound : Sound y)
    (only : ∀ i < 8, (positionIn (h.before.acctOrEmpty p).data i).active ≠ 0 →
      (positionIn (h.before.acctOrEmpty p).data i).marketId = h.m.marketId →
      (positionIn (h.before.acctOrEmpty p).data i).market = h.market)
    {w : Impl.TradeFill.Purse}
    (written : h.after.acctOrEmpty p = { h.before.acctOrEmpty p with data := headed F w })
    (locked : w.locked.toNat = TradeRows.sumRec (·.lockedMm) F)
    (mm : w.allMm.toNat = TradeRows.sumRec (·.cachedMm) F) (im : w.allIm.toNat = TradeRows.sumRec (·.cachedIm) F) :
    TakeoverDone.Side h p w y := by
  have good := rows_ok sane is
  have data : (h.after.acctOrEmpty p).data = headed F w := by rw [written]
  have positions_ : ∀ j, positionIn (h.after.acctOrEmpty p).data j = positionIn F j := fun j => by
    rw [data, headed_position]
  have legs : ∀ k, TradeText.legsIn h.after p k = legsOf F k := fun k => by
    rw [legs_is]
    unfold legsOf
    exact congrArg _ (List.map_congr_left fun j _ => positions_ j)
  have numbered : ∀ i < 8, (positionIn (h.before.acctOrEmpty p).data i).active ≠ 0 →
      (positionIn (h.before.acctOrEmpty p).data i).market = h.market →
      (positionIn (h.before.acctOrEmpty p).data i).marketId = h.m.marketId := by
    intro i lt used of
    have mem : positionIn (h.before.acctOrEmpty p).data i ∈ Positions.positions h.before p :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr lt, rfl⟩, decide_eq_true used⟩
    have := ((sane.2.1 p is).2.2.2 _ mem).2.1
    rw [of] at this
    exact this
  have table := table_legs t only numbered
  have head := header_same (d := (h.before.acctOrEmpty p).data) (d' := F) t.head
  have size : F.size = 904 := t.good.size
  have head_is : Rec.Portfolio.readBytes (headed F w) = { portfolioAt h.before p with
      capital := w.free, totalLockedMm := w.locked, totalMm := w.allMm, totalIm := w.allIm } := by
    unfold headed
    rw [PortfolioTable.header_words size, head.1]
    unfold portfolioAt
    rfl
  have account : TradeDone.SameAccount h.before h.after p := by
    unfold TradeDone.SameAccount
    rw [written]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · exact (Words.put_size ..).trans (size.trans good.size.symm)
    · refine (Words.u32_other (fun a m => ?_) F).trans head.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl
      all_goals
        dsimp only
        simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
  refine ⟨account, ?_, ?_, fun k ne => ?_, ?_, ?_⟩
  · unfold portfolioAt at head_is ⊢
    rw [data]
    exact head_is
  · unfold TradeDone.Stored
    rw [legs, table.2]
    split
    · rfl
    · refine ⟨_, rfl, ⟨TradeRows.recordOf_used _ _ _, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [legs, table.1 k ne, legs_is]
  · intro j lt free
    rw [positions_] at free ⊢
    exact t.good.free j lt free
  · have total : ∀ f : Rec.Leg → UInt64, f noPosition = 0 →
        sumOf f (h.after.acctOrEmpty p).data = TradeRows.sumRec f F := by
      intro f zero
      unfold sumOf TradeRows.sumRec
      refine congrArg List.sum (List.map_congr_left fun j m => ?_)
      have lt := List.mem_range.mp m
      dsimp only
      rw [positions_]
      split
      · next free =>
        rw [t.good.free j lt free, zero]
        rfl
      · rfl
    unfold SumsExact
    dsimp only
    rw [data, head_is, ← data]
    refine ⟨?_, ?_, ?_, fun j lt flat => ?_⟩
    · rw [total (·.lockedMm) rfl]
      exact locked
    · rw [total (·.cachedMm) rfl]
      exact mm
    · rw [total (·.cachedIm) rfl]
      exact im
    have lt : j < 8 := lt
    rw [positions_] at flat ⊢
    by_cases used : (positionIn F j).active = 0
    · rw [t.good.free j lt used]
      exact ⟨rfl, rfl, rfl⟩
    have flat := flat.resolve_left used
    by_cases number : (positionIn F j).marketId = h.m.marketId
    · have now_in := t.rows.each _ List.mem_cons_self
      unfold TradeRows.Row.In at now_in
      by_cases empty : y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0
      · rw [ite_eq_left empty] at now_in
        exact absurd number (now_in j lt used)
      rw [ite_eq_right empty] at now_in
      obtain ⟨k, klt, eq⟩ := now_in
      have used' : (positionIn F k).active ≠ 0 := by
        rw [eq]
        exact TradeRows.recordOf_used _ _ _
      have at_ := t.good.once j lt k klt used used' (by
        rw [number, eq]
        rfl)
      rw [at_, eq] at flat ⊢
      change TradeTable.sideByte y = SIDE_FLAT at flat
      have both : y.long = 0 ∧ y.short = 0 := by
        have d : SIDE_LONG ≠ SIDE_FLAT ∧ SIDE_SHORT ≠ SIDE_FLAT := by decide
        unfold TradeTable.sideByte at flat
        by_cases l : y.long = 0
        · by_cases s : y.short = 0
          · exact ⟨l, s⟩
          · rw [ite_eq_right (fun n => n l), ite_eq_left s] at flat
            exact absurd flat d.2
        · rw [ite_eq_left l] at flat
          exact absurd flat d.1
      have zero := sound.flat both.1 both.2
      exact ⟨zero.2.2, zero.1, zero.2.1⟩
    · have old := t.rows.rest j lt used (by
        change (positionIn F j).marketId ∉ [h.m.marketId]
        rwa [List.mem_singleton])
      rw [← old] at flat used ⊢
      exact (sane.2.1 p is).1.2.2.2 j lt (.inr flat)

/-! ### The market -/

theorem market_written {d : ByteArray} (size : d.size = 424) (marker : byteArrayReadU32 d 0 = Rec.Market.marker)
    (b : Impl.TradeFill.Book) :
    let d' := OfferCall.put d 0 (Impl.TradeRecords.bookWords b)
    Rec.Market.readBytes d' = TradeDone.marketWith (Rec.Market.readBytes d) b ∧ d'.size = 424 ∧
      byteArrayReadU32 d' 0 = Rec.Market.marker := by
  intro d'
  let ps : List Rec.Market.Put := [.oiLong b.long.contracts, .rawBasisLong b.long.units, .oiShort b.short.contracts,
    .rawBasisShort b.short.units, .realizedPool b.pool.cash, .insurance b.pool.insurance,
    .totalPosPnl b.pool.owed, .insFronted b.pool.lent, .activeLegs b.openLegs, .rewardAccrued b.fees,
    .premiumEwma b.premium]
  have is : d' = Words.put d (Rec.Market.set ps).words := by
    change OfferCall.put d 0 (Impl.TradeRecords.bookWords b) = _
    rw [put_is]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [is, Words.set_market size ps rfl]
    rfl
  · rw [is, Words.put_size, size]
  · rw [is]
    exact Words.set_marker size marker ps rfl

/-- Only the record of this market has its number. -/
theorem only_of {d T : ByteArray} (good : TradeRows.Good d) {a : Fin 4} {key : Pubkey} {id : UInt64} {j : Nat}
    (placed_ : call.place (Impl.TradeRecords.holdings a) d id key = .ok (j, T)) :
    ∀ i < 8, (positionIn d i).active ≠ 0 → (positionIn d i).marketId = id → (positionIn d i).market = key := by
  intro i lt used is
  rcases TradeTable.placed good.size placed_ with ⟨found, -⟩ | ⟨found, -, -, -⟩
  · obtain ⟨jlt, jused, jid, jkey⟩ := find_some found
    rw [good.once i lt j jlt used jused (is.trans jid.symm)]
    exact jkey
  · exact absurd is (find_none found i lt used)

theorem sum_record {a : Fin 4} {d : ByteArray} {off : Nat} (f : Rec.Leg → UInt64)
    (at_ : ∀ j, byteArrayReadU64 d (136 + j * 96 + off) = f (positionIn d j)) {v : UInt64}
    (ok : OfferCall.sumOf (Impl.TradeRecords.holdings a) d off = .ok v) : v.toNat = TradeRows.sumRec f d := by
  have := PortfolioTable.sum_ok ok
  rw [this]
  unfold TradeRows.sumRec
  exact congrArg List.sum (List.map_congr_left fun j _ => congrArg UInt64.toNat (at_ j))

theorem exists_acct {k : Pubkey} (some_ : (c.acctOrEmpty k).data.size ≠ 0) :
    ∃ a, c.accts k = some a ∧ c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty at some_ ⊢
  cases h : c.accts k with
  | none =>
    rw [h] at some_
    exact absurd rfl some_
  | some a => exact ⟨a, rfl, rfl⟩

/-- A margin for no units is nothing. -/
theorem margin_none {t : Impl.Settle.Terms} {s : Impl.Settle.Side} {bps : UInt64} :
    Proofs.Settle.marginNat t s 0 bps = 0 := by
  unfold Proofs.Settle.marginNat
  rw [ite_eq_left rfl]

theorem sound_of {t : Impl.TradeStep.Terms} {o : Impl.TradeFill.Book} {x y z : Impl.TradeFill.Position}
    {p r : Impl.TradeFill.Purse} {away extra : Nat} {needs : Bool}
    (oneSide : y.long = 0 ∨ y.short = 0)
    (margins : y.mm.toNat = Proofs.Settle.marginNat t.toTerms (Proofs.TradeFill.sideOf o y.long y.short)
        (y.long + y.short) t.mmBps ∧
      y.im.toNat = Proofs.Settle.marginNat t.toTerms (Proofs.TradeFill.sideOf o y.long y.short)
        (y.long + y.short) t.imBps)
    (moved : TakeoverMoney.Moved p r x y z away extra needs) : Sound z := by
  have same := moved.same
  refine ⟨by rw [same]; exact oneSide, fun l s => ?_⟩
  have l' : y.long = 0 := by
    rw [same] at l
    exact l
  have s' : y.short = 0 := by
    rw [same] at s
    exact s
  rw [l', s', UInt64.add_zero, margin_none, margin_none] at margins
  have mm : y.mm = 0 := UInt64.toNat_inj.mp margins.1
  have im : y.im = 0 := UInt64.toNat_inj.mp margins.2
  refine ⟨by rw [same]; exact mm, by rw [same]; exact im, UInt64.toNat_inj.mp ?_⟩
  have := moved.lock.2.1
  rw [mm, UInt64.toNat_zero] at this
  rw [UInt64.toNat_zero]
  omega

theorem same_ite {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : Nat) :
    (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

/-- What is asked: at one passed market, and the data has 8 bytes for each. -/
structure Asked (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (count : 4 ≤ ms.length) (b : OfferCall.Asked Read St) (e : TrailEntry) (i : Nat) : Prop where
  at_ : (e, i) ∈ (inp c ms sg ix pid count).rest.zipIdx
  asked : call.legOf (inp c ms sg ix pid count) i ≠ 0
  only : (inp c ms sg ix pid count).rest.zipIdx.filter (fun a => call.traded (inp c ms sg ix pid count) a.2) =
    [(e, i)]
  len : b.read.len = 1 + 8 * UInt64.ofNat (inp c ms sg ix pid count).rest.length

open Classical in
/-- **An accepted `call` is a takeover.** `c'` is the chain with the replies of the call written. -/
theorem accepted (bounds : AgaveTxBounds c ms sg ix) {b : OfferCall.Asked Read St}
    {out : List (Pubkey × ByteArray)} {c' : Chain}
    (sane : Positions.Sane c pid ((inp c ms sg ix pid count).key 0))
    (did : call.before (inp c ms sg ix pid count) c.slot = .ok b)
    (done : call.after (inp c ms sg ix pid count) (inp c ms sg ix pid count) b () = .ok out)
    (replied : OfferCall.Replied c c c' pid out) :
    ∃ (e : TrailEntry) (i : Nat), Asked c ms sg ix pid count b e i ∧
      let h : TakeoverText.Hit := ⟨c, c', pid, (inp c ms sg ix pid count).key 0, e.key,
        (inp c ms sg ix pid count).key 1, (inp c ms sg ix pid count).key 2, call.legOf (inp c ms sg ix pid count) i⟩
      TakeoverDone.Done h ∧ TakeoverDone.Signed h (.ours ms sg ix []) := by
  have B := before_facts count bounds sane did
  generalize hx : inp c ms sg ix pid count = x at *
  generalize hq : x.key 1 = q at *
  generalize hp : x.key 2 = p at *
  generalize hdex : x.key 0 = dex at *
  -- the counters after the first pass
  have flags : b.state.flags = flagsOf x.rest.length 0 (x.rest.any (staleAt c p)) := by
    have start : (call.asks.start b.read c.slot).flags = flagsOf 0 0 false := rfl
    rw [B.passed.flags, start, flags_passed c p _ 0 false (by have := B.short; omega), Nat.zero_add, Bool.false_or]
  obtain ⟨e, i, A⟩ := after_ok B.short B.short flags done
  have at_ : e ∈ x.rest := (List.mem_zipIdx' A.at_).2 ▸ List.getElem_mem ..
  have acct := B.accts e at_
  have isM := B.market e at_
  obtain ⟨d1, d3, lockT, mmT, imT, lockL, mmL, imL, one, top, -, t1, t2, t3, m1, m2, m3, outIs⟩ := A.after
  obtain ⟨j, T, k, M, v, placedT, placedM, step, d1Is⟩ := one.ran
  have tp : (x.acct 2).data = (c.acctOrEmpty p).data := by rw [← hp, ← hx]; rfl
  have mq : (x.acct 1).data = (c.acctOrEmpty q).data := by rw [← hq, ← hx]; rfl
  dsimp only at placedT placedM step
  rw [tp] at placedT
  rw [mq] at placedM
  rw [placed_read sane B.taker acct 2 placedT, placed_read sane B.loser acct 1 placedM] at step
  -- the takeover itself
  simp only [stepCalc, takeCalc, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure] at step
  obtain ⟨took, ⟨_, active, ⟨m', ⟨x', p'⟩, y', q'⟩, run, took_is⟩, v_is⟩ := step
  -- the market and the numbers that the program carried
  have mis : Rec.Market.readBytes e.acct.data = marketAt c e.key := by
    rw [acct]
    unfold marketAt
    rfl
  have terms : Impl.TradeRecords.termsOf (row.eval e.acct.data).w = TradeDone.termsOf (marketAt c e.key) :=
    (TradeViews.terms_eval e.acct.data).trans (by rw [mis])
  have book : Impl.TradeRecords.bookOf (row.eval e.acct.data).w = TradeDone.bookOf (marketAt c e.key) :=
    (TradeViews.book_eval e.acct.data).trans (by rw [mis])
  have fee : (row.eval e.acct.data).liqFeeBps = (marketAt c e.key).liqFeeBps := by
    rw [← mis]
    rfl
  have last_ : (row.eval e.acct.data).lastSlot = (marketAt c e.key).lastOracleSlot := by
    rw [← mis]
    rfl
  have stale_ : (row.eval e.acct.data).maxStale = (marketAt c e.key).maxStaleness := by
    rw [← mis]
    rfl
  have isActive_ : (marketAt c e.key).status = STATUS_ACTIVE := by
    have a := TradeViews.active_is e.acct.data
    rw [mis] at a
    have w : (row.eval e.acct.data).w.word0 = byteArrayReadU64 e.acct.data 0 := rfl
    rw [w] at active
    exact beq_iff_eq.mp (a.symm.trans active)
  have carried := B.passed.same
  have capT : b.state.capT = (portfolioAt c p).capital := by
    rw [carried]
    exact B.read.1
  have lockT_ : b.state.lockT = (portfolioAt c p).totalLockedMm := by
    rw [carried]
    exact B.read.2.1
  have mmT_ : b.state.mmT = (portfolioAt c p).totalMm := by
    rw [carried]
    exact B.read.2.2.1
  have imT_ : b.state.imT = (portfolioAt c p).totalIm := by
    rw [carried]
    exact B.read.2.2.2.1
  have capL : b.state.capL = (portfolioAt c q).capital := by
    rw [carried]
    exact B.read.2.2.2.2.1
  have lockL_ : b.state.lockL = (portfolioAt c q).totalLockedMm := by
    rw [carried]
    exact B.read.2.2.2.2.2.1
  have mmL_ : b.state.mmL = (portfolioAt c q).totalMm := by
    rw [carried]
    exact B.read.2.2.2.2.2.2.1
  have imL_ : b.state.imL = (portfolioAt c q).totalIm := by
    rw [carried]
    exact B.read.2.2.2.2.2.2.2
  have slot_ : b.state.slot = c.slot := by
    rw [carried]
    rfl
  have purseP : (⟨b.state.capT, b.state.lockT, b.state.mmT, b.state.imT, ⟨0, 0, 0, 0, false⟩⟩ :
      Impl.TradeFill.Purse) = TradeDone.purseOf c p := by
    rw [capT, lockT_, mmT_, imT_]
    unfold TradeDone.purseOf
    rfl
  have purseQ : (⟨b.state.capL, b.state.lockL, b.state.mmL, b.state.imL, ⟨0, 0, 0, 0, false⟩⟩ :
      Impl.TradeFill.Purse) = TradeDone.purseOf c q := by
    rw [capL, lockL_, mmL_, imL_]
    unfold TradeDone.purseOf
    rfl
  -- up to date before, and the prices are young
  have upP : Positions.UpToDate c p := by
    refine up_to_date sane B.taker (a := 2) (x := x) B.read.1 B.accts B.coveredT fun f mem => ?_
    have L := B.passed.looked f mem
    exact ⟨L.taker, _, L.paid, fun zero => (or_zero zero).1⟩
  have upQ : Positions.UpToDate c q := by
    refine up_to_date sane B.loser (a := 1) (x := x) B.read.2.2.2.2.1 B.accts B.coveredL fun f mem => ?_
    have L := B.passed.looked f mem
    exact ⟨L.loser, _, L.paid, fun zero => (or_zero zero).2⟩
  have young_ : (b.state.flags >>> 32 &&& 1 == 0 &&
      Impl.Portfolio.young (Impl.TradeRecords.termsOf (row.eval e.acct.data).w).mark b.state.slot
        (row.eval e.acct.data).lastSlot (row.eval e.acct.data).maxStale) =
      decide (Positions.Young c (marketAt c e.key) ∧ Positions.Priced c p) := by
    have short := B.short
    have fresh := (flags_read ⟨x.rest.length, by omega⟩ 0 (x.rest.any (staleAt c p))).2
    have flags' : b.state.flags = flagsOf x.rest.length 0 (x.rest.any (staleAt c p)) := flags
    dsimp only [Fin.val_zero] at fresh
    have young : Impl.Portfolio.young (Impl.TradeRecords.termsOf (row.eval e.acct.data).w).mark b.state.slot
        (row.eval e.acct.data).lastSlot (row.eval e.acct.data).maxStale = youngM c (marketAt c e.key) := by
      rw [terms, slot_, last_, stale_]
      rfl
    rw [flags', fresh, young, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      priced_iff sane B.taker B.accts B.coveredT, young_iff]
    exact and_comm
  have once : (x.rest.map (·.key)).Nodup := by
    refine List.pairwise_map.mpr ((List.pairwise_map.mp B.rising).imp_of_mem fun {f g} mf mg lt same => ?_)
    have : call.idOf f = call.idOf g := by
      rw [id_is (B.accts f mf), id_is (B.accts g mg), same]
    rw [this] at lt
    exact Nat.lt_irrefl _ lt
  have ids : (x.rest.map call.idOf).Nodup :=
    B.rising.imp fun {u v} (lt : u.toNat < v.toNat) (same : u = v) => Nat.lt_irrefl v.toNat (same ▸ lt)
  -- what was added up in the first pass
  have gains_ : b.state.gains.toNat = min (TakeoverText.Hit.gains ⟨c, c', pid, dex, e.key, q, p, call.legOf x i⟩ q)
      (2 ^ 64 - 1) := by
    have zero : (call.asks.start b.read c.slot).gains = 0 := rfl
    rw [B.passed.gains (by rw [zero]; exact Nat.zero_le _), zero, UInt64.toNat_zero, Nat.zero_add]
    refine congrArg (Nat.min · _) ?_
    have passed_ := sum_passed sane B.loser (a := 1) (x := x) B.accts once B.coveredL
      (fun k u => if (marketAt c k).status = STATUS_ACTIVE ∧ Positions.Young c (marketAt c k) then u.toNat else 0)
      (fun k => by split <;> rfl)
    unfold TakeoverText.Hit.gains
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun f _ => ?_)) (passed_.trans
      (congrArg List.sum (List.map_congr_left fun l _ => ?_)))
    · unfold gainOf mkt
      refine same_ite ?_ _ _
      rw [Bool.and_eq_true, beq_iff_eq, young_iff]
    · exact same_ite Iff.rfl _ _
  have other_ : b.state.other.toNat = min (TradeDone.otherCredit c p [e.key]) (2 ^ 64 - 1) := by
    have zero : (call.asks.start b.read c.slot).other = 0 := rfl
    rw [B.passed.other (by rw [zero]; exact Nat.zero_le _), zero, UInt64.toNat_zero, Nat.zero_add]
    refine congrArg (Nat.min · _) ?_
    let F : Pubkey → UInt64 → Nat := fun k u => if k = e.key then 0
      else TradeText.share (marketAt c k) u.toNat (marketAt c k).totalPosPnl.toNat
    have asked : ∀ y ∈ x.rest.zipIdx, (call.legOf x y.2 = 0 ↔ y.1.key ≠ e.key) := by
      rintro ⟨f, k⟩ mem
      have fAt := List.mem_zipIdx' mem
      have eAt := List.mem_zipIdx' A.at_
      constructor
      · intro zero same
        have : f = e := inj_of_nodup _ once f (fAt.2 ▸ List.getElem_mem ..) e at_ same
        have nodup : x.rest.Nodup := (List.pairwise_map.mp once).imp fun {u v} (ne : u.key ≠ v.key) (h : u = v) =>
          ne (congrArg TrailEntry.key h)
        have : k = i := (List.Nodup.getElem_inj nodup).mp
          (fAt.2.symm.trans (this.trans eAt.2))
        exact A.asked (this ▸ zero)
      · intro ne
        by_cases zero : call.legOf x k = 0
        · exact zero
        have : (f, k) ∈ x.rest.zipIdx.filter fun a => call.traded x a.2 :=
          List.mem_filter.mpr ⟨mem, bne_iff_ne.mpr zero⟩
        rw [A.only, List.mem_singleton, Prod.mk.injEq] at this
        exact absurd (congrArg TrailEntry.key this.1) ne
    have passed_ := sum_passed sane B.taker (a := 2) (x := x) B.accts once B.coveredT F (fun k => by
      dsimp only [F]
      split
      · rfl
      rfl)
    have over : (x.rest.zipIdx.map fun y => if call.legOf x y.2 = 0 then creditAt c p y.1 else 0) =
        x.rest.zipIdx.map fun y => F y.1.key (TradeDone.read c p y.1.key).unpaid := by
      refine List.map_congr_left fun y mem => ?_
      dsimp only [F]
      by_cases same : y.1.key = e.key
      · rw [ite_eq_left same, ite_eq_right fun zero => (asked y mem).mp zero same]
      · rw [ite_eq_right same, ite_eq_left ((asked y mem).mpr same)]
        rfl
    have firsts : (x.rest.zipIdx.map fun y => F y.1.key (TradeDone.read c p y.1.key).unpaid) =
        x.rest.map fun f => F f.key (TradeDone.read c p f.key).unpaid := by
      conv => rhs; rw [← List.zipIdx_map_fst 0 x.rest]
      rw [List.map_map]
      rfl
    rw [over, firsts, passed_]
    unfold TradeDone.otherCredit
    exact sum_without e.key fun l => TradeText.share (marketAt c l.market) l.posPnl.toNat
      (marketAt c l.market).totalPosPnl.toNat
  -- the takeover, in the words of the records
  rw [terms, book, fee] at run
  rw [terms] at young_
  rw [young_, purseP, purseQ] at run
  generalize b.state.gains = gains at run gains_
  generalize b.state.other = other at run other_
  have facts_ := TakeoverSteps.steps_iff (i := ⟨TradeDone.termsOf (marketAt c e.key), (marketAt c e.key).liqFeeBps,
    call.legOf x i, gains, decide (Positions.Young c (marketAt c e.key) ∧ Positions.Priced c p), other,
    TradeDone.bookOf (marketAt c e.key), TradeDone.read c q e.key, TradeDone.read c p e.key, TradeDone.purseOf c q,
    TradeDone.purseOf c p⟩) (o := ⟨m', x', p', y', q'⟩) |>.mp run
  obtain ⟨between, steps⟩ := facts_
  have young := steps.young
  have priced : (marketAt c e.key).markPrice ≠ 0 := (of_decide_eq_true young).1.1
  have fine : TakeoverMoney.Fine ⟨TradeDone.termsOf (marketAt c e.key), (marketAt c e.key).liqFeeBps,
      call.legOf x i, gains, decide (Positions.Young c (marketAt c e.key) ∧ Positions.Priced c p), other,
      TradeDone.bookOf (marketAt c e.key), TradeDone.read c q e.key, TradeDone.read c p e.key, TradeDone.purseOf c q,
      TradeDone.purseOf c p⟩ :=
    ⟨TakeoverDone.limits_of (sane.2.2.1 _ isM),
      TakeoverDone.mark_of (marketAt c e.key) ▸ UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun z =>
        priced (UInt64.toNat_inj.mp z)),
      TakeoverDone.numbers sane B.loser isM upQ, TakeoverDone.numbers sane B.taker isM upP,
      TakeoverDone.holds_of sane B.loser upQ e.key, TakeoverDone.holds_of sane B.taker upP e.key⟩
  have F := TakeoverMoney.facts fine steps
  obtain ⟨s', took_, added, hand, -⟩ := F.hand
  have oneSides : (between.x.long = 0 ∨ between.x.short = 0) ∧ (between.y.long = 0 ∨ between.y.short = 0) := by
    have sides := hand.sides
    split at sides
    · exact ⟨.inr sides.2.2.2.1, .inr sides.2.2.2.2.2⟩
    · exact ⟨.inl sides.2.2.2.1, .inl sides.2.2.2.2.2⟩
  have soundX : Sound x' := sound_of oneSides.1 (hand.placed _ List.mem_cons_self).2 F.loser
  have soundY : Sound y' := sound_of oneSides.2
    (hand.placed _ (List.mem_cons_of_mem _ List.mem_cons_self)).2 F.taker
  -- the two tables
  have id_ := id_is (c := c) acct
  have goodP := rows_ok sane B.taker
  have goodQ := rows_ok sane B.loser
  subst v_is took_is
  obtain ⟨T2, M2, s1, s2, topT, topM, d3Is⟩ := top.ran
  obtain ⟨s1is, rT, findT, clearT⟩ := top_record topT
  obtain ⟨s2is, rM, findM, clearM⟩ := top_record topM
  have d1taker : d1.taker = OfferCall.put T (136 + j * 96) (Impl.TradeRecords.positionWords y') := by
    rw [d1Is]
  have d1maker : d1.maker = OfferCall.put M (136 + k * 96) (Impl.TradeRecords.positionWords x') := by
    rw [d1Is]
  have d3taker : d3.taker = T2 := by rw [d3Is]
  have d3maker : d3.maker = M2 := by rw [d3Is]
  have readP : TradeDone.positionOf (positionIn T j) = TradeDone.read c p e.key := by
    rw [← TradeViews.position_eval (2 : Fin 4)]
    exact placed_read sane B.taker acct 2 placedT
  have readQ : TradeDone.positionOf (positionIn M k) = TradeDone.read c q e.key := by
    rw [← TradeViews.position_eval (1 : Fin 4)]
    exact placed_read sane B.loser acct 1 placedM
  rw [d1taker] at findT clearT
  rw [d1maker] at findM clearM
  have tableP := table_of (F := T2) goodP placedT readP soundY findT clearT
  have tableQ := table_of (F := M2) goodQ placedM readQ soundX findM clearM
  -- the headers
  have header : ∀ (r : Pubkey), PortfolioOf c pid dex r →
      (portfolioAt c r).totalLockedMm.toNat = TradeRows.sumRec (·.lockedMm) (c.acctOrEmpty r).data ∧
      (portfolioAt c r).totalMm.toNat = TradeRows.sumRec (·.cachedMm) (c.acctOrEmpty r).data ∧
      (portfolioAt c r).totalIm.toNat = TradeRows.sumRec (·.cachedIm) (c.acctOrEmpty r).data := by
    intro r is
    have exact_ := (sane.2.1 r is).1
    have good := rows_ok sane is
    have total : ∀ f : Rec.Leg → UInt64, f noPosition = 0 →
        sumOf f (c.acctOrEmpty r).data = TradeRows.sumRec f (c.acctOrEmpty r).data := by
      intro f zero
      unfold sumOf TradeRows.sumRec
      refine congrArg List.sum (List.map_congr_left fun n m => ?_)
      have lt := List.mem_range.mp m
      dsimp only
      split
      · next free =>
        rw [good.free n lt free, zero]
        rfl
      · rfl
    unfold portfolioAt
    exact ⟨exact_.1.trans (total _ rfl), exact_.2.1.trans (total _ rfl), exact_.2.2.1.trans (total _ rfl)⟩
  have words : ∀ (d : ByteArray) (n : Nat), byteArrayReadU64 d (136 + n * 96 + 88) = (positionIn d n).lockedMm ∧
      byteArrayReadU64 d (136 + n * 96 + 72) = (positionIn d n).cachedMm ∧
      byteArrayReadU64 d (136 + n * 96 + 80) = (positionIn d n).cachedIm := fun d n => by
    rw [Words.positionIn_eq]
    exact ⟨rfl, rfl, rfl⟩
  have sumT1 := sum_record (·.lockedMm) (fun n => (words _ n).1) t1
  have sumT2 := sum_record (·.cachedMm) (fun n => (words _ n).2.1) t2
  have sumT3 := sum_record (·.cachedIm) (fun n => (words _ n).2.2) t3
  have sumM1 := sum_record (·.lockedMm) (fun n => (words _ n).1) m1
  have sumM2 := sum_record (·.cachedMm) (fun n => (words _ n).2.1) m2
  have sumM3 := sum_record (·.cachedIm) (fun n => (words _ n).2.2) m3
  rw [d3taker] at sumT1 sumT2 sumT3
  rw [d3maker] at sumM1 sumM2 sumM3
  have flat : ∀ z : Impl.TradeFill.Position, Sound z → z.long = 0 → z.short = 0 →
      z.lock = 0 ∧ z.mm = 0 ∧ z.im = 0 := fun z sound l s =>
    ⟨(sound.flat l s).2.2, (sound.flat l s).1, (sound.flat l s).2.1⟩
  have eqP : lockT = q'.locked ∧ mmT = q'.allMm ∧ imT = q'.allIm := by
    have one := tableP.sums _ _ TradeRows.reads_lock fun l s => (flat y' soundY l s).1
    have two := tableP.sums _ _ TradeRows.reads_mm fun l s => (flat y' soundY l s).2.1
    have three := tableP.sums _ _ TradeRows.reads_im fun l s => (flat y' soundY l s).2.2
    have h := header p B.taker
    have a := F.taker.locked
    have b' := F.taker.allMm
    have d := F.taker.allIm
    have pl : (TradeDone.purseOf c p).locked = (portfolioAt c p).totalLockedMm := by
      unfold TradeDone.purseOf
      rfl
    have pm : (TradeDone.purseOf c p).allMm = (portfolioAt c p).totalMm := by
      unfold TradeDone.purseOf
      rfl
    have pi : (TradeDone.purseOf c p).allIm = (portfolioAt c p).totalIm := by
      unfold TradeDone.purseOf
      rfl
    dsimp only at a b' d
    rw [pl] at a
    rw [pm] at b'
    rw [pi] at d
    refine ⟨UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_⟩ <;> omega
  have eqQ : lockL = p'.locked ∧ mmL = p'.allMm ∧ imL = p'.allIm := by
    have one := tableQ.sums _ _ TradeRows.reads_lock fun l s => (flat x' soundX l s).1
    have two := tableQ.sums _ _ TradeRows.reads_mm fun l s => (flat x' soundX l s).2.1
    have three := tableQ.sums _ _ TradeRows.reads_im fun l s => (flat x' soundX l s).2.2
    have h := header q B.loser
    have a := F.loser.locked
    have b' := F.loser.allMm
    have d := F.loser.allIm
    have pl : (TradeDone.purseOf c q).locked = (portfolioAt c q).totalLockedMm := by
      unfold TradeDone.purseOf
      rfl
    have pm : (TradeDone.purseOf c q).allMm = (portfolioAt c q).totalMm := by
      unfold TradeDone.purseOf
      rfl
    have pi : (TradeDone.purseOf c q).allIm = (portfolioAt c q).totalIm := by
      unfold TradeDone.purseOf
      rfl
    dsimp only at a b' d
    rw [pl] at a
    rw [pm] at b'
    rw [pi] at d
    refine ⟨UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_⟩ <;> omega
  -- the writes
  have states : d3.state = d1.state := by
    rw [d3Is]
    exact s2is.trans s1is
  have freeT : d3.state.capT = q'.free := by
    rw [states, d1Is]
  have freeL : d3.state.capL = p'.free := by
    rw [states, d1Is]
  have markets : d3.markets = [(e.key, OfferCall.put e.acct.data 0 (Impl.TradeRecords.bookWords m'))] := by
    rw [d3Is, d1Is]
    rfl
  have written : ∀ k data, (k, data) ∈ out → (c.acctOrEmpty k).data.size ≠ 0 →
      c'.acctOrEmpty k = { c.acctOrEmpty k with data := data } := by
    intro k data mem some_
    obtain ⟨a, is, same⟩ := exists_acct some_
    have now := replied.written (k, data) mem a is
    rw [same]
    unfold Chain.acctOrEmpty
    rw [now]
  have headP : OfferCall.put d3.taker 0 (atEnd.takerHead ⟨d3.state.capT, lockT, mmT, imT, d3.state.capL, lockL, mmL,
      imL⟩) = headed T2 q' := by
    rw [d3taker, put_is, freeT, eqP.1, eqP.2.1, eqP.2.2]
    rfl
  have headQ : OfferCall.put d3.maker 0 (atEnd.makerHead ⟨d3.state.capT, lockT, mmT, imT, d3.state.capL, lockL, mmL,
      imL⟩) = headed M2 p' := by
    rw [d3maker, put_is, freeL, eqQ.1, eqQ.2.1, eqQ.2.2]
    rfl
  rw [markets, headP, headQ] at outIs
  have mSize : (c.acctOrEmpty e.key).data.size = 424 := isM.2.1
  have nowP := written p (headed T2 q') (by
    rw [outIs, hp]
    exact List.mem_cons_of_mem _ List.mem_cons_self) (by rw [goodP.size]; omega)
  have nowQ := written q (headed M2 p') (by
    rw [outIs, hq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by rw [goodQ.size]; omega)
  have nowM := written e.key (OfferCall.put e.acct.data 0 (Impl.TradeRecords.bookWords m')) (by
    rw [outIs]
    exact List.mem_cons_self) (by rw [mSize]; omega)
  have market := market_written (d := (c.acctOrEmpty e.key).data) mSize isM.2.2.1 m'
  dsimp only at market
  rw [← acct] at market
  have sidesP : TakeoverDone.Side ⟨c, c', pid, dex, e.key, q, p, call.legOf x i⟩ p q' y' := by
    refine side_done _ sane B.taker (F := T2) (had := TradeDone.read c p e.key) ?_ soundY ?_ nowP ?_ ?_ ?_
    · rw [id_] at tableP
      exact tableP
    · rw [id_] at placedT
      exact only_of goodP placedT
    · have := tableP.sums _ _ TradeRows.reads_lock fun l s => (flat y' soundY l s).1
      rw [← eqP.1]
      exact sumT1
    · rw [← eqP.2.1]
      exact sumT2
    · rw [← eqP.2.2]
      exact sumT3
  have sidesQ : TakeoverDone.Side ⟨c, c', pid, dex, e.key, q, p, call.legOf x i⟩ q p' x' := by
    refine side_done _ sane B.loser (F := M2) (had := TradeDone.read c q e.key) ?_ soundX ?_ nowQ ?_ ?_ ?_
    · rw [id_] at tableQ
      exact tableQ
    · rw [id_] at placedM
      exact only_of goodQ placedM
    · rw [← eqQ.1]
      exact sumM1
    · rw [← eqQ.2.1]
      exact sumM2
    · rw [← eqQ.2.2]
      exact sumM3
  refine ⟨e, i, ?_, ?_, ?_⟩
  · rw [← hx] at A
    exact ⟨A.at_, A.asked, A.only, A.len⟩
  · refine
      { two := B.two
        slot := replied.slot
        records := ⟨B.loser, B.taker, isM⟩
        active := ⟨?_, A.asked⟩
        upToDate := ⟨upQ, upP⟩
        calculation := ⟨gains, other, m', x', y', p', q', gains_, other_, ?_, ?_, ?_, sidesQ, sidesP, ?_⟩ }
    · exact isActive_
    · unfold TakeoverText.Hit.m
      exact run
    · unfold TradeDone.SameAccount
      dsimp only
      rw [nowM]
      refine ⟨rfl, rfl, market.2.1.trans mSize.symm, market.2.2.trans isM.2.2.1.symm⟩
    · unfold TakeoverText.Hit.m marketAt
      dsimp only
      rw [nowM]
      refine market.1.trans ?_
      rw [acct]
    · intro k out_
      refine replied.others k (fun mem => out_ ?_) (by omega)
      rw [outIs, hp, hq] at mem
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at mem
      rcases List.mem_cons.mp mem with h | h
      · exact h ▸ List.mem_cons_self
      rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_singleton.mp h ▸ List.mem_cons_of_mem _ List.mem_cons_self
  · refine ⟨⟨ms, sg, ix, [], rfl, B.owner, fun k mem => ?_⟩, fun r mem l at_l ne same => ?_⟩
    · have declared : ∀ n : Fin 4, ∃ m ∈ ms, m.key = x.key n := fun n => by
        rw [← hx]
        exact ⟨_, List.getElem_mem _, rfl⟩
      rcases List.mem_cons.mp mem with h | h
      · rw [h]
        exact hq ▸ declared 1
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact hp ▸ declared 2
      · rw [List.mem_singleton.mp h]
        exact B.named e at_
    · have found : ∃ f ∈ x.rest, f.key = l.market ∧ f.acct.data = (c.acctOrEmpty l.market).data ∧
          call.idOf f = l.marketId := by
        rcases List.mem_cons.mp mem with h | h
        · have h' : r = q := h
          rw [h'] at at_l
          exact covered_position B.accts B.coveredL at_l
        · have h' : r = p := List.mem_singleton.mp h
          rw [h'] at at_l
          exact covered_position B.accts B.coveredT at_l
      obtain ⟨f, mf, key, -, number⟩ := found
      have : f = e := inj_of_nodup _ ids f mf e at_ (number.trans (same.trans (by
        unfold TakeoverText.Hit.m
        exact id_.symm)))
      exact ne (key.symm.trans (this ▸ rfl))

/-- **A run that succeeded is a takeover**, for every entry of which `RanDirect` holds. -/
theorem ran_accepted {entry : Ptr → SolanaM Unit} (ran : call.RanDirect entry ()) {c' : Chain}
    {calls : List CpiCall} (cpi : VerifyCpiHandler) (bounds : AgaveTxBounds c ms sg ix)
    (run : RanWith cpi entry c ms sg ix pid c' calls)
    (sane : ∀ d ∈ ms.head?, Positions.Sane c pid d.key) :
    calls = [] ∧ ∃ h : TakeoverText.Hit, h.before = c ∧ h.after = c' ∧ h.pid = pid ∧ TakeoverDone.Done h ∧
      TakeoverDone.Signed h (.ours ms sg ix []) := by
  obtain ⟨count, b, out, did, none_, done, replied⟩ := ran c c' ms sg ix pid calls cpi bounds (by decide) run
  have dex : (inp c ms sg ix pid count).key 0 = (ms[0]'(Nat.lt_of_lt_of_le (by decide) count)).key := rfl
  have saneHere := sane (ms[0]'(Nat.lt_of_lt_of_le (by decide) count)) (by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
    rfl)
  obtain ⟨e, i, -, done_⟩ := accepted count bounds (dex ▸ saneHere) did done replied
  exact ⟨none_, _, rfl, rfl, rfl, done_⟩

end Percolator.Core.Proofs.TakeoverRan
