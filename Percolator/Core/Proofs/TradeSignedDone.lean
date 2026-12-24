import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Proofs.TradeBefore
import Percolator.Core.Proofs.PortfolioLegs
import Percolator.Core.Proofs.TradeBridge
import Percolator.Core.Proofs.PortfolioMoney
import Percolator.Core.Proofs.TradeCame
import Percolator.Core.Proofs.TradeSentences
import Percolator.Core.Proofs.TradeFine
import Percolator.Core.Proofs.MarginBound
import Percolator.Core.Proofs.TradePage
import Percolator.Core.Proofs.TradeSignedAfter
import Percolator.Core.Proofs.TradeSignedRead
import Percolator.Core.Proofs.TradeViews
import Percolator.Core.Proofs.Program

/-!
# An accepted Op 11 is `Done`

`done`: from a successful `Call` in a sane DEX, the first pass (`TradeBefore`), the second pass (`TradeAfter`) and the
accounts that are written (`TradeCame`), and both owners signed. `whatItDoes` follows.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open LeanSVM.Verify.OfferCall (OfferCall)
open LeanSVM.Verify.OfferCall.OfferCall (Replied)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp11 (Call)
open Percolator.Core.Impl.Trade (call Order)
open Percolator.Core.Impl.TradeFill (Position Purse)
open Percolator.Core.Impl.TradeRecords (holdings)
open Percolator.Core.Proofs.TradeDone (positionOf termsOf bookOf purseOf YoungFor Header Written)
open Percolator.Core.Proofs.TradeFolds (idAt One ok_bind)
open Percolator.Core.Proofs.TradeRows (Good Rows held)
open Percolator.Core.Proofs.TradeBefore (Checked before_ok guard)
open Percolator.Core.Proofs.TradeSignedRead (Read read_ok)
open Percolator.Core.Proofs.TradeBatch (Offer)

/-! ### What the handler saw -/

/-- The inputs of the call, as the handler reads them. -/
def seen (t : Call) (count : 5 ≤ t.metas.length) : Query.Inputs (Fin 5) :=
  trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 5 count) 5

theorem ran (t : Call) (ok : t.ok) : ∃ count : 5 ≤ t.metas.length, ∃ b out,
    call.before (seen t count) t.c.slot = .ok b ∧ t.calls = [] ∧
    call.after (seen t count) (seen t count) b () = .ok out ∧ Replied t.c t.c t.committed t.pid out := by
  obtain ⟨post, run⟩ := ok
  have committed : t.committed = commitIx t.c t.metas t.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : t.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  exact Percolator.Core.Impl.Trade.ran t.c t.committed t.metas t.sg t.ix t.pid t.calls t.start.cpiHandler t.fits
    (by decide) ⟨t.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, t.policy, t.unlinked,
        (t.at_start Percolator.Core.routes_trade).symm.trans run,
      committed, calls.symm⟩

theorem before_read {x : Query.Inputs (Fin 5)} {slot : UInt64}
    {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} (ok : call.before x slot = .ok b) :
    ∃ a, (guardedRead call.reads.specs Err.invalidAccountData call.reads.distinct call.reads.read).eval x = .ok a := by
  unfold OfferCall.OfferCall.before at ok
  obtain ⟨-, ok⟩ := guard ok
  obtain ⟨-, ok⟩ := guard ok
  obtain ⟨a, read, -⟩ := ok_bind ok
  exact ⟨a, read⟩

theorem size_lt (t : Call) (i : Fin t.metas.length) : (t.c.acctOrEmpty t.metas[i].key).data.size < 2 ^ 64 := by
  have room := t.fits.2.1 _ (List.getElem_mem i.isLt)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room

theorem size_is {size : Nat} {n : UInt64} (small : size < 2 ^ 64) (is : UInt64.ofNat size = n) : size = n.toNat := by
  have := congrArg UInt64.toNat is
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this

/-- A passed account: what it held, and it is a market of this DEX. -/
structure Passed_ (t : Call) (x : Query.Inputs (Fin 5)) (e : TrailEntry) : Prop where
  acct : e.acct = t.c.acctOrEmpty e.key
  market : MarketOf t.c t.pid (x.key 0) e.key

theorem passed_ok (t : Call) (count : 5 ≤ t.metas.length) {e : TrailEntry} (mem : e ∈ (seen t count).rest)
    (admit : call.admit (seen t count) e = .ok ()) : Passed_ t (seen t count) e := by
  obtain ⟨j, -, is⟩ := mem_trailingEntries mem
  have acct : e.acct = t.c.acctOrEmpty e.key := by
    rw [is]
    rfl
  have small : e.acct.data.size < 2 ^ 64 := by
    rw [is]
    exact size_lt t j
  unfold OfferCall.OfferCall.admit at admit
  split at admit
  · cases admit
  obtain ⟨_, check, admit⟩ := ok_bind admit
  have sat := (AccountSpec.check_eval_ok_iff ..).mp check
  have size : e.acct.data.size = Rec.Market.size.toNat := size_is small (sat.exactSize Rec.Market.size rfl)
  have marker : byteArrayReadU32 e.acct.data 0 = MAGIC_MARKET := sat.tag 0 MAGIC_MARKET rfl
  have owner : e.acct.owner = t.pid := by exact sat.owner
  have dex : byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat = (seen t count).key 0 := by
    refine Decidable.byContradiction fun no => ?_
    have refs : call.reads.backRefs = [(Rec.Market.dexOff, 0)] := rfl
    have ne : (byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat != (seen t count).key 0) = true :=
      bne_iff_ne.mpr no
    rw [refs, List.forIn_cons] at admit
    simp only [ne, ite_true] at admit
    cases admit
  exact ⟨acct, by rw [← acct]; exact owner, by rw [← acct]; exact size, by rw [← acct]; exact marker,
    by unfold marketAt; rw [← acct]; exact dex⟩

theorem portfolio_ok (t : Call) (count : 5 ≤ t.metas.length) {a : Impl.TradeRecords.Read}
    (r : Read (seen t count) a) (i : Fin 5) (is : i = 1 ∨ i = 2) :
    PortfolioOf t.c t.pid ((seen t count).key 0) ((seen t count).key i) := by
  have sat : Impl.TradeRecords.portfolioSpec.Sat (seen t count) i := by
    have one : (1, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have two : (2, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases is with h | h <;> rw [h]
    · exact r.specs _ one
    · exact r.specs _ two
  have owner : ((seen t count).acct i).owner = t.pid := sat.owner
  have marker : byteArrayReadU32 ((seen t count).acct i).data 0 = Rec.Portfolio.marker := sat.tag 0 MAGIC_PORTFOLIO rfl
  have dex : byteArrayReadPubkey ((seen t count).acct i).data Rec.Portfolio.dexOff.toNat = (seen t count).key 0 := by
    rcases is with h | h <;> rw [h]
    · exact r.dex.1
    · exact r.dex.2
  have at_ : (seen t count).acct i = t.c.acctOrEmpty t.metas[(prefixIndex 5 count i).val].key := rfl
  have small : ((seen t count).acct i).data.size < 2 ^ 64 := by
    rw [at_]
    exact size_lt t ⟨(prefixIndex 5 count i).val, (prefixIndex 5 count i).isLt⟩
  have size : ((seen t count).acct i).data.size = Rec.Portfolio.accountSize.toNat :=
    size_is small (sat.exactSize Rec.Portfolio.accountSize rfl)
  exact ⟨owner, size, marker, dex⟩

/-! ### What the sane state says -/

/-- The side and the units of a record belong together. -/
theorem kind_of {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mem : l ∈ positions c p) : TradeLook.Kind (marketAt c l.market) l := by
  obtain ⟨-, -, -, each⟩ := sane.2.1 p is
  obtain ⟨isM, -, -, side, flat, -⟩ := each l mem
  refine ⟨side, flat, fun some => ?_⟩
  have sums := sane.1 [p] (by simp) (fun q hq => by rwa [List.mem_singleton.mp hq]) l.market isM
  have here : l ∈ (positions c p).filter (·.market = l.market) := List.mem_filter.mpr ⟨mem, by simp⟩
  have part (s : UInt8) (side_ : l.side = s) : l.rawBasis.toNat ≤
      (((positions c p).filter (·.market = l.market)).map (Positions.units s)).sum := by
    have one : Positions.units s l = l.rawBasis.toNat := by
      unfold Positions.units
      rw [ite_eq_left side_]
    exact one ▸ PortfolioMoney.le_sum (f := Positions.units s) here
  unfold heldIn at sums
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at sums
  unfold sideUnits
  rcases side.resolve_left some with h | h
  · rw [ite_eq_left (beq_iff_eq.mpr h)]
    exact Nat.le_trans (part _ h) sums.1
  · rw [ite_eq_right (by rw [h]; decide)]
    exact Nat.le_trans (part _ h) sums.2.1

theorem within_of {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (isM : MarketOf c pid dex k) :
    TradeFine.Within (termsOf (marketAt c k)) (bookOf (marketAt c k)) := by
  obtain ⟨-, oiL, oiS, -, -, -, -, notional, ⟨-, mmim⟩, imb, -, -, minm, -⟩ := sane.2.2.1 k isM
  have maxOi : MAX_OI.toNat = 10 ^ 13 := by decide
  have most : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := by decide
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have bps : BPS_DEN.toNat = 10000 := by decide
  have l := UInt64.le_iff_toNat_le.mp oiL
  have s := UInt64.le_iff_toNat_le.mp oiS
  have mm := UInt64.le_iff_toNat_le.mp minm
  have i := UInt64.le_iff_toNat_le.mp imb
  have m := UInt64.le_iff_toNat_le.mp mmim
  rw [most, pos] at notional
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by change (marketAt c k).oiLong.toNat ≤ _; omega, by change (marketAt c k).oiShort.toNat ≤ _; omega⟩
  · exact notional
  · change (marketAt c k).minMm.toNat ≤ _
    omega
  · exact ⟨by change (marketAt c k).mmBps.toNat ≤ _; omega, by change (marketAt c k).imBps.toNat ≤ _; omega⟩

/-! ### Lists -/

theorem same_entry {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l →
    f a = f b → a = b
  | [], _, _, _, no, _, _ => absurd no List.not_mem_nil
  | x :: l, nodup, a, b, ha, hb, same => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · rw [h1, h2]
    · exact absurd (List.mem_map.mpr ⟨b, h2, by rw [← same, h1]⟩) nodup.1
    · exact absurd (List.mem_map.mpr ⟨a, h1, by rw [same, h2]⟩) nodup.1
    · exact same_entry nodup.2 h1 h2 same

theorem sum_split {α : Type} (g : α → Nat) (p q r : α → Bool) (both : ∀ x, r x = (p x || q x))
    (not : ∀ x, ¬ (p x = true ∧ q x = true)) : ∀ l : List α,
    ((l.filter r).map g).sum = ((l.filter p).map g).sum + ((l.filter q).map g).sum
  | [] => rfl
  | x :: l => by
    have ih := sum_split g p q r both not l
    have nx := not x
    have bx := both x
    simp only [List.filter_cons, bx]
    cases hp : p x <;> cases hq : q x
    all_goals simp only [hp, hq, Bool.or_false, Bool.or_true, ite_true, Bool.false_eq_true, ite_false,
      List.map_cons, List.sum_cons] at nx ⊢
    · exact ih
    · omega
    · omega
    · exact (nx ⟨trivial, trivial⟩).elim

/-- Position by position is market by market, if no market is listed twice. -/
theorem sum_by_key {α : Type} (key : α → Pubkey) (g : α → Nat) (l : List α) : ∀ {K : List Pubkey}, K.Nodup →
    (K.map fun k => ((l.filter fun x => key x = k).map g).sum).sum =
      ((l.filter fun x => key x ∈ K).map g).sum
  | [], _ => by
    have none_ : (l.filter fun x => key x ∈ ([] : List Pubkey)) = [] :=
      List.filter_eq_nil_iff.mpr fun x _ => by simp
    rw [none_]
    rfl
  | k :: K, nodup => by
    rw [List.nodup_cons] at nodup
    rw [List.map_cons, List.sum_cons, sum_by_key key g l nodup.2]
    refine (sum_split g _ _ _ (fun x => ?_) (fun x both => ?_) l).symm
    · simp only [List.mem_cons, Bool.decide_or]
    · simp only [decide_eq_true_eq] at both
      exact nodup.1 (both.1 ▸ both.2)

theorem nodup_keys {α : Type} (key : α → Pubkey) : ∀ {l : List α},
    (∀ k, (l.filter fun x => key x = k).length ≤ 1) → (l.map key).Nodup
  | [], _ => List.nodup_nil
  | x :: l, one => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun again => ?_, nodup_keys key fun k => Nat.le_trans ?_ (one k)⟩
    · obtain ⟨y, mem, same⟩ := List.mem_map.mp again
      have := one (key x)
      rw [List.filter_cons_of_pos (by simp), List.length_cons] at this
      have pos : 0 < (l.filter fun z => key z = key x).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨mem, decide_eq_true same⟩)
      omega
    · rw [List.filter_cons]
      split
      · exact Nat.le_succ _
      · exact Nat.le_refl _

/-! ### Positions -/

/-- A position is the one that its market reads. -/
theorem leg_read {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mem : l ∈ positions c p) :
    legsIn c p l.market = [l] ∧ TradeDone.read c p l.market = positionOf l := by
  have here : l ∈ legsIn c p l.market := List.mem_filter.mpr ⟨mem, by simp⟩
  have one : legsIn c p l.market = [l] := by
    rcases TradeDone.one_record (k := l.market) sane is with h | ⟨l', h, -, -⟩
    · rw [h] at here
      exact absurd here List.not_mem_nil
    · rw [h] at here ⊢
      rw [List.mem_singleton.mp here]
  refine ⟨one, ?_⟩
  unfold TradeDone.read
  rw [one]

theorem read_units {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (some : ((TradeDone.read c p k).long != 0 || (TradeDone.read c p k).short != 0) = true) :
    ∃ l ∈ positions c p, l.market = k ∧ l.side ≠ SIDE_FLAT := by
  unfold TradeDone.read at some
  split at some
  · next l rest eq =>
    have here : l ∈ legsIn c p k := eq ▸ List.mem_cons_self
    obtain ⟨mem, market⟩ := List.mem_filter.mp here
    have market := of_decide_eq_true market
    refine ⟨l, mem, market, fun flat => ?_⟩
    have units := TradeLook.units_of (kind_of sane is mem)
    have zero := (kind_of sane is mem).flat.mp flat
    rw [zero] at units
    have none_ : (positionOf l).long = 0 ∧ (positionOf l).short = 0 := by
      unfold positionOf
      dsimp only
      rw [flat]
      exact ⟨ite_eq_right (by decide), ite_eq_right (by decide)⟩
    rw [none_.1, none_.2] at some
    exact absurd some (by decide)
  · exact absurd some (by decide)

theorem units_read {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mem : l ∈ positions c p) (some : l.side ≠ SIDE_FLAT) :
    ((TradeDone.read c p l.market).long != 0 || (TradeDone.read c p l.market).short != 0) = true := by
  rw [(leg_read sane is mem).2]
  have units := TradeLook.units_of (kind_of sane is mem)
  have flat := (kind_of sane is mem).flat
  refine Decidable.byContradiction fun no => ?_
  rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne] at no
  have l0 : (positionOf l).long = 0 := Decidable.byContradiction fun h => no (.inl h)
  have s0 : (positionOf l).short = 0 := Decidable.byContradiction fun h => no (.inr h)
  rw [l0, s0] at units
  exact some (flat.mpr units.symm)

theorem share_none (m : Rec.Market) (total : Nat) : share m 0 total = 0 := rfl

/-! ### The calculation -/

theorem top_fine : ∀ (l : List Position) (p : Purse), (∀ x ∈ l, TradeTops.Fine x) →
    ∀ y ∈ (TradePurse.topAll p l).2, TradeTops.Fine y
  | [], _, _, _, no => absurd no List.not_mem_nil
  | x :: l, p, fine, y, mem => by
    have here := fine x List.mem_cons_self
    change y ∈ (Impl.TradeFill.topUp p x).2 :: (TradePurse.topAll (Impl.TradeFill.topUp p x).1 l).2 at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have lock := UInt64.le_iff_toNat_le.mp here.short
      have more : (Impl.Settle.least (x.mm - x.lock) p.free).toNat ≤ x.mm.toNat - x.lock.toNat := by
        rw [Proofs.Settle.least_toNat, UInt64.toNat_sub_of_le _ _ here.short]
        exact Nat.min_le_left _ _
      refine ⟨here.one, here.flat, UInt64.le_iff_toNat_le.mpr ?_⟩
      change (x.lock + Impl.Settle.least (x.mm - x.lock) p.free).toNat ≤ x.mm.toNat
      have := x.mm.toNat_lt
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact top_fine l _ (fun z hz => fine z (List.mem_cons_of_mem _ hz)) y mem

theorem top_sum : ∀ (l : List Position) (p : Purse), (TradePurse.topAll p l).1.sum = p.sum
  | [], _ => rfl
  | x :: l, p => top_sum l (Impl.TradeFill.topUp p x).1

/-- Whoever adds in one fill has added. -/
theorem needs_added : ∀ {l : List TradePurse.Fill} {p r : Purse}, (TradePurse.addAll p l).eval = .ok r →
    (p.sum.needsInitial = true ∨ ∃ x ∈ l, x.tally.needsInitial = true) → r.sum.needsInitial = true
  | [], p, r, run, needs => by
    simp only [TradePurse.addAll, Scalar.eval_ok_pure] at run
    subst run
    rcases needs with h | ⟨_, no, -⟩
    · exact h
    · exact absurd no List.not_mem_nil
  | x :: l, p, r, run, needs => by
    simp only [TradePurse.addAll, Scalar.eval_ok_bind] at run
    obtain ⟨q, one, rest⟩ := run
    have now : q.sum.needsInitial = (p.sum.needsInitial || x.tally.needsInitial) := by
      simp only [Impl.TradeFill.Purse.add, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at one
      obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := one
      rfl
    refine needs_added rest ?_
    rcases needs with h | ⟨y, mem, h⟩
    · exact .inl (by rw [now, h]; rfl)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (by rw [now, h, Bool.or_true])
      · exact .inr ⟨y, mem, h⟩

/-- What the data says of the traded market in place `i`. -/
theorem leg_of (x : Query.Inputs (Fin 5)) (i : Nat) : call.legOf x i =
    ⟨byteArrayRead x.ix (1 + 18 * i), byteArrayRead x.ix (1 + 18 * i + 1), byteArrayReadU64 x.ix (1 + 18 * i + 2),
      byteArrayReadU64 x.ix (1 + 18 * i + 10)⟩ := by
  have at_ : 1 + i * 18 = 1 + 18 * i := by rw [Nat.mul_comm]
  change Impl.Trade.order.eval (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) = _
  change Order.mk (byteArrayRead (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) 0)
    (byteArrayRead (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) 1)
    (byteArrayReadU64 (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) 2)
    (byteArrayReadU64 (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) 10) = _
  rw [PortfolioLegs.extract_byte (by omega), PortfolioLegs.extract_byte (by omega),
    PortfolioLegs.extract_u64 (by omega), PortfolioLegs.extract_u64 (by omega), at_, Nat.add_zero]

/-- The fill of the traded market in place `p.2`. -/
def fillOf (x : Query.Inputs (Fin 5)) (p : TrailEntry × Nat) : Fill :=
  let o := call.legOf x p.2
  { market := p.1.key, buyer := x.key 1, seller := x.key 2, qty := o.qty.toNat, price := o.price.toNat,
    buyerOnlyReduces := decide (o.buyerOnly ≠ 0), sellerOnlyReduces := decide (o.sellerOnly ≠ 0) }

theorem rest_keys (t : Call) (count : 5 ≤ t.metas.length) : (seen t count).rest.map (·.key) = t.keys := by
  have all : (List.finRange t.metas.length).map (fun j => t.metas[j].key) = t.metas.map (·.key) := by
    refine List.ext_getElem (by simp) fun i _ _ => by simp
  have left : (seen t count).rest.map (·.key) = (t.metas.map (·.key)).drop 5 := by
    rw [← all, ← List.map_drop]
    change ((List.drop 5 (List.finRange t.metas.length)).map (trailingEntry t.c t.metas t.sg)).map (·.key) = _
    rw [List.map_map]
    rfl
  rw [left, ← List.map_drop]
  change _ = ((t.metas.drop 5).map fun m => t.accountAt m Rec.Market.readBytes).map (·.key)
  rw [List.map_map]
  rfl

theorem fills_are (t : Call) (count : 5 ≤ t.metas.length) :
    t.fills = ((seen t count).rest.zipIdx.filter fun p => call.traded (seen t count) p.2).map
      (fillOf (seen t count)) := by
  have key1 : t.buyer.key = (seen t count).key 1 := rfl
  have key2 : t.seller.key = (seen t count).key 2 := rfl
  have data : t.ix = (seen t count).ix := rfl
  let line : TrailEntry × Nat → OrderLine := fun p =>
    ⟨p.1.key, byteArrayRead t.ix (1 + 18 * p.2) ≠ 0, byteArrayRead t.ix (1 + 18 * p.2 + 1) ≠ 0,
      byteArrayReadU64 t.ix (1 + 18 * p.2 + 2), byteArrayReadU64 t.ix (1 + 18 * p.2 + 10)⟩
  have lines : orders t.keys t.ix = (seen t count).rest.zipIdx.map line := by
    unfold orders
    rw [← rest_keys t count, List.zipIdx_map, List.map_map]
    rfl
  have same : (fun p : TrailEntry × Nat => decide ((line p).qty ≠ 0)) =
      fun p => call.traded (seen t count) p.2 := by
    funext p
    unfold OfferCall.OfferCall.traded
    change _ = ((call.legOf (seen t count) p.2).qty != 0)
    rw [leg_of, ← data]
    exact (Bool.eq_iff_iff).mpr (by simp [line])
  unfold TradeOp11.Call.fills traded
  rw [lines, List.filter_map, List.map_map]
  have : ((fun o : OrderLine => decide (o.qty ≠ 0)) ∘ line) = fun p => call.traded (seen t count) p.2 := same
  rw [this]
  refine List.map_congr_left fun p _ => ?_
  unfold fillOf
  rw [leg_of, ← data, key1, key2]
  rfl

/-- What the second pass asks of one passed market, from what a sane market says of it. -/
theorem market_fine {T M : ByteArray} {e : TrailEntry} {t : Impl.TradeStep.Terms} {book : Impl.TradeFill.Book}
    {p q : Position} (terms : Impl.TradeRecords.termsOf (Impl.TradeRecords.market.eval e.acct.data) = t)
    (books : Impl.TradeRecords.bookOf (Impl.TradeRecords.market.eval e.acct.data) = book)
    (mine : held T (idAt e) = p) (theirs : held M (idAt e) = q) (sound : TradeEffects.Sound book p q)
    (within : TradeFine.Within t book) : TradeAfter.MarketFine TradeSignedAfter.offer T M e := by
  have is (o : Order) : TradeSignedAfter.offer o () (Impl.TradeRecords.market.eval e.acct.data) (held T (idAt e))
      (held M (idAt e)) = ⟨t, ⟨o.qty, o.price⟩, book, true, p, q⟩ := by
    unfold TradeSignedAfter.offer TradeSignedFill.offerOf
    rw [terms, books, mine, theirs]
  refine ⟨fun o u => ?_, fun o u res run => ?_⟩
  · have := is o
    cases u
    exact this ▸ (sound : TradeAfter.SoundFor ⟨t, ⟨o.qty, o.price⟩, book, true, p, q⟩)
  · cases u
    rw [is o] at run
    simp only [TradeBatch.Offer.run, TradeFill.fillTaker_eq, ite_true, Scalar.eval_ok_bind,
      Scalar.eval_ok_pure] at run
    obtain ⟨_, ⟨⟨m, a, b⟩, run, rfl⟩, rfl⟩ := run
    exact TradeFine.small run sound within

/-- A side with an old price passes its check only if none of its fills adds. -/
theorem quiet_side {w p1 p2 : Purse} {l : List TradePurse.Fill} {ys : List Position} {X : Purse × List Position}
    {young : Bool} {credit : UInt64} (added : (TradePurse.addAll w l).eval = .ok p1)
    (settled : p1.settled.eval = .ok p2) (top : TradePurse.topAll p2 ys = X)
    (check : (X.1.check young credit).eval = .ok ()) (old : young = false) {f : TradePurse.Fill} (mem : f ∈ l) :
    ¬ f.tally.needsInitial = true := fun adds => by
  have needs := needs_added added (.inr ⟨f, mem, adds⟩)
  have later : X.1.sum.needsInitial = true := by
    rw [← top, top_sum, (TradePurse.settled_iff.mp settled).2.2.2.1]
    exact needs
  have young_ := ((TradePurse.check_iff.mp check).2 (.inl later)).1
  rw [old] at young_
  exact Bool.noConfusion young_

/-! ### The passed markets and the two portfolios -/

/-- What the passed accounts are, and which of them are traded. -/
structure Passing (t : Call) (x : Query.Inputs (Fin 5)) (done_ : List One) : Prop where
  sane : Sane t.c t.pid t.dex.key
  marketAll : ∀ e ∈ x.rest, e.acct = t.c.acctOrEmpty e.key ∧ MarketOf t.c t.pid t.dex.key e.key
  idIs : ∀ e ∈ x.rest, idAt e = (marketAt t.c e.key).marketId
  keysNodup : (x.rest.map (·.key)).Nodup
  apart : ∀ m ∈ x.rest.map (·.key), ∀ m' ∈ x.rest.map (·.key),
    (marketAt t.c m).marketId = (marketAt t.c m').marketId → m = m'
  which : (done_.map fun z => (z.e, z.i)) = x.rest.zipIdx.filter fun p => call.traded x p.2
  fills : t.fills = done_.map fun z => fillOf x (z.e, z.i)

/-- One of the two portfolios, read in the named account `c`. -/
structure Owner (t : Call) (x : Query.Inputs (Fin 5)) (p : Pubkey) (c : Fin 5) : Prop where
  is : PortfolioOf t.c t.pid t.dex.key p
  acct : x.acct c = t.c.acctOrEmpty p
  all : ∀ l ∈ positions t.c p, l.market ∈ x.rest.map (·.key)

section
variable {t : Call} {x : Query.Inputs (Fin 5)} {done_ : List One} {p : Pubkey} {c : Fin 5}

theorem Passing.mine (P : Passing t x done_) : ∀ m ∈ x.rest.map (·.key), MarketOf t.c t.pid t.dex.key m := by
  intro m mem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
  exact (P.marketAll e he).2

theorem Passing.member (P : Passing t x done_) : ∀ z ∈ done_, (z.e, z.i) ∈ x.rest.zipIdx ∧
    call.traded x z.i = true := fun z hz => by
  have : (z.e, z.i) ∈ done_.map fun z => (z.e, z.i) := List.mem_map_of_mem hz
  rw [P.which] at this
  exact List.mem_filter.mp this

theorem Passing.inRest (P : Passing t x done_) : ∀ z ∈ done_, z.e ∈ x.rest := fun z hz =>
  List.fst_mem_of_mem_zipIdx (P.member z hz).1

theorem Passing.markets (P : Passing t x done_) : t.fills.map (·.market) = done_.map (·.e.key) := by
  rw [P.fills, List.map_map]
  rfl

theorem Passing.heldIs (P : Passing t x done_) (O : Owner t x p c) (e : TrailEntry) (mem : e ∈ x.rest) :
    held (x.acct c).data (idAt e) = TradeDone.read t.c p e.key := by
  rw [O.acct, P.idIs e mem]
  exact TradeBridge.held_read P.sane O.is P.mine P.apart O.all (List.mem_map_of_mem mem)

theorem Passing.viewIs (P : Passing t x done_) (e : TrailEntry) (mem : e ∈ x.rest) :
    Impl.TradeRecords.termsOf (Impl.TradeRecords.market.eval e.acct.data) = termsOf (marketAt t.c e.key) ∧
    Impl.TradeRecords.bookOf (Impl.TradeRecords.market.eval e.acct.data) = bookOf (marketAt t.c e.key) := by
  unfold marketAt
  rw [← (P.marketAll e mem).1]
  exact ⟨TradeViews.terms_eval _, TradeViews.book_eval _⟩

theorem entry_of : ∀ e ∈ x.rest, ∃ i, (e, i) ∈ x.rest.zipIdx := fun e mem => by
  obtain ⟨i, lt, is⟩ := List.getElem_of_mem mem
  exact ⟨i, List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem lt, is])⟩

theorem Passing.tradedIn (P : Passing t x done_) : ∀ e i, (e, i) ∈ x.rest.zipIdx → call.traded x i = true →
    ∃ f ∈ t.fills, f.market = e.key := fun e i mem traded => by
  have : (e, i) ∈ done_.map fun z => (z.e, z.i) := by
    rw [P.which]
    exact List.mem_filter.mpr ⟨mem, traded⟩
  obtain ⟨z, hz, is⟩ := List.mem_map.mp this
  refine ⟨fillOf x (z.e, z.i), ?_, congrArg (fun p => p.1.key) is⟩
  rw [P.fills]
  exact List.mem_map_of_mem hz

theorem Passing.staleIs (P : Passing t x done_) : ∀ e ∈ x.rest,
    Impl.TradeRecords.staleOf (Impl.TradeRecords.marketAsk.eval e.acct.data) t.c.slot != 0 ↔
      TradeLook.Stale t.c (marketAt t.c e.key) := by
  intro e mem
  have d : Decidable (TradeLook.Stale t.c (Rec.Market.readBytes e.acct.data)) := Classical.propDecidable _
  have is := TradeLook.stale_is t.c e.acct.data
  have same : marketAt t.c e.key = Rec.Market.readBytes e.acct.data := by
    unfold marketAt
    rw [← (P.marketAll e mem).1]
  rw [is, same]
  split
  · next stale => exact ⟨fun _ => stale, fun _ => by decide⟩
  · next fresh_ => exact ⟨fun no => absurd no (by decide), fun stale => absurd stale fresh_⟩

open Classical in
theorem youngs (P : Passing t x done_) (O : Owner t x p c) (old : Bool)
    (isOld : old = x.rest.zipIdx.any (TradeFirstPass.old (x.acct c).data t.c.slot (call.traded x))) :
    decide (YoungFor t.c p t.fills) = !old := by
  have key : old = false ↔ YoungFor t.c p t.fills := by
    rw [isOld, List.any_eq_false]
    constructor
    · intro none_
      have here (e : TrailEntry) (mem : e ∈ x.rest) (i : Nat) (at_ : (e, i) ∈ x.rest.zipIdx)
          (counts_ : ((held (x.acct c).data (idAt e)).long != 0 || (held (x.acct c).data (idAt e)).short != 0 ||
            call.traded x i) = true)
          (active : (marketAt t.c e.key).status = STATUS_ACTIVE) : Young t.c (marketAt t.c e.key) := by
        refine Decidable.byContradiction fun no => none_ (e, i) at_ ?_
        unfold TradeFirstPass.old
        rw [Bool.and_eq_true]
        exact ⟨(P.staleIs e mem).mpr ⟨active, no⟩, counts_⟩
      refine ⟨fun l mem some active => ?_, fun f mem active => ?_⟩
      · obtain ⟨e, he, market⟩ := List.mem_map.mp (O.all l mem)
        obtain ⟨i, at_⟩ := entry_of e he
        rw [← market] at active ⊢
        refine here e he i at_ ?_ active
        rw [P.heldIs O e he, market, units_read P.sane O.is mem some, Bool.true_or]
      · rw [P.fills] at mem
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
        refine here z.e (P.inRest z hz) z.i (P.member z hz).1 ?_ active
        rw [(P.member z hz).2, Bool.or_true]
    · rintro ⟨priced, traded_⟩ ⟨e, i⟩ at_ old_
      have he : e ∈ x.rest := List.fst_mem_of_mem_zipIdx at_
      unfold TradeFirstPass.old at old_
      rw [Bool.and_eq_true, Bool.or_eq_true] at old_
      obtain ⟨stale, counts_⟩ := old_
      obtain ⟨active, notYoung⟩ := (P.staleIs e he).mp stale
      refine notYoung ?_
      rcases counts_ with units | traded
      · rw [P.heldIs O e he] at units
        obtain ⟨l, mem, market, some⟩ := read_units P.sane O.is units
        have := priced l mem some
        rw [market] at this
        exact this active
      · obtain ⟨f, mem, market⟩ := P.tradedIn e i at_ traded
        have := traded_ f mem
        unfold TradeText.Fill.m at this
        rw [market] at this
        exact this active
  cases old with
  | false => exact decide_eq_true (key.mp rfl)
  | true => exact decide_eq_false fun young => Bool.noConfusion (key.mpr young)

theorem freshFor (P : Passing t x done_) (O : Owner t x p c)
    (seen_ : ∀ q ∈ x.rest.zipIdx,
      TradeFirstPass.Seen (x.acct c).data (portfolioAt t.c p).capital (!call.traded x q.2) q.1) :
    Fresh t.c p (t.fills.map (·.market)) := by
  intro l mem notTraded
  obtain ⟨e, he, market⟩ := List.mem_map.mp (O.all l mem)
  obtain ⟨i, at_⟩ := entry_of e he
  have still : call.traded x i = false := by
    refine Bool.eq_false_iff.mpr fun traded => ?_
    obtain ⟨f, hf, is_⟩ := P.tradedIn e i at_ traded
    exact notTraded (List.mem_map.mpr ⟨f, hf, is_.trans market⟩)
  have upTo := (seen_ (e, i) at_).fresh (by rw [still]; rfl)
  rw [P.heldIs O e he, market, (leg_read P.sane O.is mem).2] at upTo
  have same : marketAt t.c l.market = Rec.Market.readBytes e.acct.data := by
    unfold marketAt
    rw [← market, ← (P.marketAll e he).1]
  have kind := kind_of P.sane O.is mem
  rw [same] at kind
  have fresh_ := TradeLook.fresh_ok kind upTo
  rw [← same] at fresh_
  exact fresh_

theorem creditFor (P : Passing t x done_) (O : Owner t x p c) :
    ((x.rest.zipIdx.filter fun q => !call.traded x q.2).map fun q =>
      TradeFirstPass.creditIn (x.acct c).data q.1).sum = TradeDone.otherCredit t.c p (t.fills.map (·.market)) := by
  let g : Rec.Leg → Nat := fun l =>
    share (marketAt t.c l.market) l.posPnl.toNat (marketAt t.c l.market).totalPosPnl.toNat
  let K := (x.rest.zipIdx.filter fun q => !call.traded x q.2).map fun q => q.1.key
  have one (e : TrailEntry) (he : e ∈ x.rest) : TradeFirstPass.creditIn (x.acct c).data e =
      (((positions t.c p).filter fun l => l.market = e.key).map g).sum := by
    have same : marketAt t.c e.key = Rec.Market.readBytes e.acct.data := by
      unfold marketAt
      rw [← (P.marketAll e he).1]
    unfold TradeFirstPass.creditIn
    dsimp only
    rw [P.heldIs O e he, ← same]
    change _ = ((legsIn t.c p e.key).map g).sum
    unfold TradeDone.read
    rcases TradeDone.one_record (k := e.key) P.sane O.is with h | ⟨l, h, -, -⟩
    · rw [h]
      exact share_none _ _
    · have at_ : l.market = e.key := by
        have : l ∈ legsIn t.c p e.key := h ▸ List.mem_cons_self
        exact of_decide_eq_true (List.mem_filter.mp this).2
      rw [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      change _ = share (marketAt t.c l.market) l.posPnl.toNat (marketAt t.c l.market).totalPosPnl.toNat
      rw [at_]
      rfl
  have allKeys : x.rest.zipIdx.map (fun q => q.1.key) = x.rest.map (·.key) := by
    have := List.zipIdx_map_fst 0 x.rest
    conv => rhs; rw [← this, List.map_map]
    rfl
  have zipNodup : (x.rest.zipIdx.map fun q => q.1.key).Nodup := allKeys ▸ P.keysNodup
  have KNodup : K.Nodup := zipNodup.sublist (List.filter_sublist.map _)
  have left : ((x.rest.zipIdx.filter fun q => !call.traded x q.2).map fun q =>
        TradeFirstPass.creditIn (x.acct c).data q.1) =
      K.map fun k => (((positions t.c p).filter fun l => l.market = k).map g).sum := by
    rw [List.map_map]
    refine List.map_congr_left fun q hq => ?_
    have inList : q ∈ x.rest.zipIdx := (List.mem_filter.mp hq).1
    have inRest_ : q.1 ∈ x.rest := List.fst_mem_of_mem_zipIdx inList
    rw [Function.comp_apply]
    exact one q.1 inRest_
  rw [left, sum_by_key (fun l : Rec.Leg => l.market) g _ KNodup]
  unfold TradeDone.otherCredit
  refine congrArg (fun L => (L.map g).sum) (List.filter_congr fun l mem => decide_eq_decide.mpr ?_)
  constructor
  · intro inK traded
    obtain ⟨q, hq, qKey⟩ := List.mem_map.mp inK
    obtain ⟨qIn, still⟩ := List.mem_filter.mp hq
    rw [P.markets] at traded
    obtain ⟨z, hz, zKey⟩ := List.mem_map.mp traded
    have same : q = (z.e, z.i) :=
      same_entry zipNodup qIn (P.member z hz).1 (qKey.trans zKey.symm)
    rw [same, (P.member z hz).2] at still
    exact Bool.noConfusion still
  · intro notTraded
    obtain ⟨e, he, market⟩ := List.mem_map.mp (O.all l mem)
    obtain ⟨i, at_⟩ := entry_of e he
    have still : call.traded x i = false := by
      refine Bool.eq_false_iff.mpr fun traded => ?_
      obtain ⟨f, hf, is_⟩ := P.tradedIn e i at_ traded
      exact notTraded (List.mem_map.mpr ⟨f, hf, is_.trans market⟩)
    exact List.mem_map.mpr ⟨(e, i), List.mem_filter.mpr ⟨at_, by rw [still]; rfl⟩, market⟩

theorem once (P : Passing t x done_) (O : Owner t x p c) (w : Purse) (ys : List Position)
    (len : ys.length = done_.length) (trader : TradeDone.Trader t.deal p w ys) :
    ((positions t.after p).map (·.marketId)).Nodup := by
  have at_ (k : Pubkey) : (legsIn t.after p k).length ≤ 1 ∧ ∀ l ∈ legsIn t.after p k,
      k ∈ x.rest.map (·.key) ∧ l.marketId = (marketAt t.c k).marketId := by
    by_cases traded : k ∈ t.fills.map (·.market)
    · obtain ⟨f, hf, fKey⟩ := List.mem_map.mp traded
      obtain ⟨n, lt, isF⟩ := List.getElem_of_mem hf
      have lenF : t.fills.length = done_.length := by rw [P.fills, List.length_map]
      have pair : (f, ys[n]'(by omega)) ∈ t.fills.zip ys := by
        refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, ?_⟩
        rw [List.getElem_zip, isF]
      have stored : TradeDone.Stored t.after p f.market (marketAt t.c f.market).marketId (ys[n]'(by omega)) :=
        trader.traded _ pair
      rw [fKey] at stored
      have passed : k ∈ x.rest.map (·.key) := by
        rw [P.markets] at traded
        obtain ⟨z, hz, zKey⟩ := List.mem_map.mp traded
        exact List.mem_map.mpr ⟨z.e, P.inRest z hz, zKey⟩
      unfold TradeDone.Stored at stored
      split at stored
      · rw [stored]
        exact ⟨Nat.zero_le _, fun _ no => absurd no List.not_mem_nil⟩
      · obtain ⟨l, is_, holds⟩ := stored
        rw [is_]
        refine ⟨Nat.le_refl _, fun l' mem => ⟨passed, ?_⟩⟩
        rw [List.mem_singleton.mp mem]
        exact holds.place.2.2
    · have same : legsIn t.after p k = legsIn t.c p k := trader.others k traded
      rw [same]
      refine ⟨?_, fun l mem => ?_⟩
      · rcases TradeDone.one_record (k := k) P.sane O.is with h | ⟨l, h, -, -⟩
        · rw [h]
          exact Nat.zero_le _
        · rw [h]
          exact Nat.le_refl _
      · obtain ⟨before_, market⟩ := List.mem_filter.mp mem
        have market := of_decide_eq_true market
        refine ⟨market ▸ O.all l before_, ?_⟩
        rw [← market]
        exact ((P.sane.2.1 p O.is).2.2.2 l before_).2.1
  have each : ∀ l ∈ positions t.after p,
      l.market ∈ x.rest.map (·.key) ∧ l.marketId = (marketAt t.c l.market).marketId := fun l mem =>
    (at_ l.market).2 l (List.mem_filter.mpr ⟨mem, by simp⟩)
  have keys := nodup_keys (fun l : Rec.Leg => l.market) (l := positions t.after p) fun k => (at_ k).1
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {l l'} hl hl' ne same => ne ?_)
    (List.pairwise_map.mp keys))
  rw [(each l hl).2, (each l' hl').2] at same
  exact P.apart _ (each l hl).1 _ (each l' hl').1 same

open Classical in
/-- The header checks of one traded market. `quiet`: with old prices nobody adds. -/
theorem header_of (P : Passing t x done_) {A B : Pubkey} (OA : Owner t x A 1) (OB : Owner t x B 2) (two : A ≠ B)
    (isA : x.key 1 = A) (isB : x.key 2 = B) (z : One) (hz : z ∈ done_) (i : Nat)
    (well : TradeSignedAfter.Good (call.legOf x z.i) () (Impl.TradeRecords.market.eval z.e.acct.data)
      (held (x.acct 1).data (idAt z.e)) (held (x.acct 2).data (idAt z.e)) z.v)
    (run : (TradeAfter.offerAt call TradeSignedAfter.offer x x (x.acct 1).data (x.acct 2).data (z, i)).run.eval =
      .ok (TradeSums.resultOf z.v))
    (quiet : ¬ YoungFor t.c A t.fills → ¬ YoungFor t.c B t.fills →
      ¬ (TradeSums.resultOf z.v).taker.needsInitial = true ∧ ¬ (TradeSums.resultOf z.v).lp.needsInitial = true) :
    Header t.c (fillOf x (z.e, z.i)) := by
  have he := P.inRest z hz
  have isM := (P.marketAll _ he).2
  have mine_ : held (x.acct 1).data (idAt z.e) = TradeDone.read t.c A z.e.key := P.heldIs OA _ he
  have theirs : held (x.acct 2).data (idAt z.e) = TradeDone.read t.c B z.e.key := P.heldIs OB _ he
  have so : TradeEffects.Sound (bookOf (marketAt t.c z.e.key)) (TradeDone.read t.c A z.e.key)
      (TradeDone.read t.c B z.e.key) := TradeDone.sound_of P.sane OA.is OB.is two isM
  have same : marketAt t.c z.e.key = Rec.Market.readBytes z.e.acct.data := by
    unfold marketAt
    rw [← (P.marketAll _ he).1]
  have book := (P.viewIs _ he).2
  have buyerAt : (fillOf x (z.e, z.i)).buyer = A := isA
  have sellerAt : (fillOf x (z.e, z.i)).seller = B := isB
  have marketIs : (fillOf x (z.e, z.i)).market = z.e.key := rfl
  have qty : (fillOf x (z.e, z.i)).qty = (call.legOf x z.i).qty.toNat := rfl
  have positive : 0 < (call.legOf x z.i).qty.toNat := by
    refine Nat.pos_of_ne_zero fun zero => ?_
    have traded : ((call.legOf x z.i).qty != 0) = true := (P.member z hz).2
    rw [bne_iff_ne] at traded
    exact traded (UInt64.toNat_inj.mp zero)
  -- the two positions, in contracts
  obtain ⟨short, shortIs, onlyB⟩ := well.buyer
  obtain ⟨long, longIs, onlyS⟩ := well.seller
  rw [book] at shortIs longIs
  have shortNat := TradeFill.worth_ok shortIs
  have longNat := TradeFill.worth_ok longIs
  rw [mine_] at shortNat
  rw [theirs] at longNat
  have buyerPos : position t.c A z.e.key = TradeEffects.position (bookOf (marketAt t.c z.e.key))
      (TradeDone.read t.c A z.e.key) := TradeDone.position_before P.sane OA.is
  have sellerPos : position t.c B z.e.key = TradeEffects.position (bookOf (marketAt t.c z.e.key))
      (TradeDone.read t.c B z.e.key) := TradeDone.position_before P.sane OB.is
  have shortHeld : TradeEffects.heldOf (bookOf (marketAt t.c z.e.key)).short
      (TradeDone.read t.c A z.e.key).short = short.toNat := shortNat.symm
  have longHeld : TradeEffects.heldOf (bookOf (marketAt t.c z.e.key)).long
      (TradeDone.read t.c B z.e.key).long = long.toNat := longNat.symm
  refine ⟨⟨?_, ?_⟩, ?_, ⟨fun only => ?_, fun only => ?_⟩, fun opens active => ?_⟩
  · exact (call.legOf x z.i).qty.toNat_lt
  · exact UInt64.le_iff_toNat_le.mp well.price_le
  · have market := well.market
    change 0 < (marketAt t.c z.e.key).markPrice ∧ ((marketAt t.c z.e.key).status = STATUS_ACTIVE ∨
      (marketAt t.c z.e.key).status = STATUS_WINDDOWN)
    rw [same]
    refine ⟨?_, ?_⟩
    · exact UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun zero => market.1 (UInt64.toNat_inj.mp zero))
    · have status := market.2
      change (byteArrayReadU64 z.e.acct.data 0 >>> 32) &&& 0xFF ≤ 1 at status
      rw [TradeViews.byte4_of] at status
      change (Rec.Market.readBytes z.e.acct.data).status.toUInt64 ≤ 1 at status
      have small : ∀ s : UInt8, s.toUInt64 ≤ 1 → s = STATUS_ACTIVE ∨ s = STATUS_WINDDOWN := by decide
      exact small _ status
  · change position t.c (fillOf x (z.e, z.i)).buyer z.e.key ≤ -((fillOf x (z.e, z.i)).qty : Int)
    rw [buyerAt, qty, buyerPos]
    have flag : (call.legOf x z.i).buyerOnly.toUInt64 ≠ 0 := by
      have ne : (call.legOf x z.i).buyerOnly ≠ 0 := of_decide_eq_true only
      intro zero
      exact ne (UInt8.toUInt64_inj.mp zero)
    have le := UInt64.le_iff_toNat_le.mp (onlyB.resolve_left flag)
    change (call.legOf x z.i).qty.toNat ≤ short.toNat at le
    unfold TradeEffects.position
    rcases so.oneSide.1 with none_ | none_
    · rw [shortHeld, none_, TradeDone.heldOf_nothing]
      omega
    · rw [none_, TradeDone.heldOf_nothing] at shortHeld ⊢
      omega
  · change ((fillOf x (z.e, z.i)).qty : Int) ≤ position t.c (fillOf x (z.e, z.i)).seller z.e.key
    rw [sellerAt, qty, sellerPos]
    have flag : (call.legOf x z.i).sellerOnly.toUInt64 ≠ 0 := by
      have ne : (call.legOf x z.i).sellerOnly ≠ 0 := of_decide_eq_true only
      intro zero
      exact ne (UInt8.toUInt64_inj.mp zero)
    have le := UInt64.le_iff_toNat_le.mp (onlyS.resolve_left flag)
    change (call.legOf x z.i).qty.toNat ≤ long.toNat at le
    unfold TradeEffects.position
    rcases so.oneSide.2 with none_ | none_
    · rw [none_, TradeDone.heldOf_nothing] at longHeld ⊢
      omega
    · rw [longHeld, none_, TradeDone.heldOf_nothing]
      omega
  · -- somebody adds, so the price has to be young
    refine Decidable.byContradiction fun notYoung => ?_
    have notFor (p : Pubkey) : ¬ YoungFor t.c p t.fills := fun young => by
      have := young.2 (fillOf x (z.e, z.i)) (by rw [P.fills]; exact List.mem_map_of_mem hz)
      exact notYoung (this active)
    have noAdd := quiet (notFor A) (notFor B)
    have filled := TradeBatch.run_ok run
    have buys : (TradeAfter.offerAt call TradeSignedAfter.offer x x (x.acct 1).data (x.acct 2).data (z, i)).buys =
        true := rfl
    rw [buys, ite_eq_left rfl] at filled
    have terms := (P.viewIs _ he).1
    obtain ⟨heldShort, heldLong, -, -, -, -, -, -, -, hs, hl, -, -, -, adds, -⟩ := filled.parts
    change heldShort.toNat = TradeSides.worth
      (Impl.TradeRecords.bookOf (Impl.TradeRecords.market.eval z.e.acct.data)).short.units.toNat
      (Impl.TradeRecords.bookOf (Impl.TradeRecords.market.eval z.e.acct.data)).short.contracts.toNat
      (held (x.acct 1).data (idAt z.e)).short.toNat at hs
    change heldLong.toNat = TradeSides.worth
      (Impl.TradeRecords.bookOf (Impl.TradeRecords.market.eval z.e.acct.data)).long.units.toNat
      (Impl.TradeRecords.bookOf (Impl.TradeRecords.market.eval z.e.acct.data)).long.contracts.toNat
      (held (x.acct 2).data (idAt z.e)).long.toNat at hl
    rw [book, mine_] at hs
    rw [book, theirs] at hl
    have eShort : heldShort = short := UInt64.toNat_inj.mp (hs.trans shortNat.symm)
    have eLong : heldLong = long := UInt64.toNat_inj.mp (hl.trans longNat.symm)
    have buyerShort : (-position t.c A z.e.key).toNat = short.toNat := by
      rw [buyerPos]
      unfold TradeEffects.position
      rcases so.oneSide.1 with none_ | none_
      · rw [shortHeld, none_, TradeDone.heldOf_nothing]
        omega
      · rw [none_, TradeDone.heldOf_nothing] at shortHeld ⊢
        omega
    have sellerLong : (position t.c B z.e.key).toNat = long.toNat := by
      rw [sellerPos]
      unfold TradeEffects.position
      rcases so.oneSide.2 with none_ | none_
      · rw [none_, TradeDone.heldOf_nothing] at longHeld ⊢
        omega
      · rw [longHeld, none_, TradeDone.heldOf_nothing]
        omega
    have closes := (TradeMoney.split_ok (call.legOf x z.i).qty heldShort heldLong).1
    have notAll : ¬ (Impl.TradeMoney.split (call.legOf x z.i).qty heldShort heldLong).closes =
        (call.legOf x z.i).qty := by
      intro all_
      rw [all_, eShort, eLong] at closes
      unfold TradeText.Fill.bothClose at opens
      rw [buyerAt, sellerAt, marketIs, qty, buyerShort, sellerLong, ← closes] at opens
      exact Nat.lt_irrefl _ opens
    have somebody := adds.resolve_left notAll
    rcases somebody with taker | lp
    · exact noAdd.1 taker
    · exact noAdd.2 lp

end

/-! ### What the program asked of the accounts -/

theorem nodup_dups (l : List Pubkey) : l.eraseDups.Nodup := by
  match l with
  | [] => exact List.nodup_nil
  | a :: l =>
    have short : (l.filter fun b => !b == a).length < l.length + 1 := Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun mem => ?_, nodup_dups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at mem
    simp at mem
termination_by l.length

/-- **Eight places are enough**: one for each market that is held or traded. -/
theorem eightPlaces {t : Call} {x : Query.Inputs (Fin 5)} {done_ : List One} {p : Pubkey} {c : Fin 5}
    (P : Passing t x done_) (O : Owner t x p c) {T₁ : ByteArray}
    (new : One → Position) (mid : Rows (x.acct c).data T₁ (done_.map fun z => ⟨z.e.key, idAt z.e, some (new z)⟩)) :
    EightPlaces t.c p (t.fills.map (·.market)) := by
  unfold EightPlaces
  generalize isU : ((positions t.c p).map (·.market) ++ t.fills.map (·.market)).eraseDups = U
  let S : List UInt64 := (List.range 8).filterMap fun j =>
    if (positionIn T₁ j).active = 0 then none else some (positionIn T₁ j).marketId
  have short : S.length ≤ 8 := by
    refine Nat.le_trans (List.length_filterMap_le _ _) ?_
    rw [List.length_range]
    exact Nat.le_refl _
  have placed (id : UInt64) (j : Nat) (lt : j < 8) (used : (positionIn T₁ j).active ≠ 0)
      (is : (positionIn T₁ j).marketId = id) : id ∈ S :=
    List.mem_filterMap.mpr ⟨j, List.mem_range.mpr lt, by rw [ite_eq_right used, is]⟩
  have passed : ∀ k ∈ U, k ∈ x.rest.map (·.key) := fun k mem => by
    rw [← isU, List.mem_eraseDups, List.mem_append] at mem
    rcases mem with mem | mem
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp mem
      exact O.all l hl
    · rw [P.markets] at mem
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
      exact List.mem_map_of_mem (P.inRest z hz)
  have traded : ∀ z ∈ done_, (marketAt t.c z.e.key).marketId ∈ S := fun z hz => by
    have here := mid.each ⟨z.e.key, idAt z.e, some (new z)⟩ (List.mem_map.mpr ⟨z, hz, rfl⟩)
    obtain ⟨j, lt, is⟩ : ∃ j < 8, positionIn T₁ j = TradeRows.recordOf z.e.key (idAt z.e) (new z) := here
    rw [← P.idIs z.e (P.inRest z hz)]
    exact placed _ j lt (by rw [is]; exact TradeRows.recordOf_used _ _ _) (by rw [is]; rfl)
  have inside : ∀ k ∈ U, (marketAt t.c k).marketId ∈ S := fun k mem => by
    by_cases isTraded : k ∈ t.fills.map (·.market)
    · rw [P.markets] at isTraded
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp isTraded
      exact traded z hz
    · have inPassed := passed k mem
      rw [← isU, List.mem_eraseDups, List.mem_append] at mem
      obtain ⟨l, hl, market⟩ := List.mem_map.mp (mem.resolve_right isTraded)
      obtain ⟨j, lt, is, used⟩ := TradeBridge.mem_positions.mp hl
      rw [← O.acct] at is
      have named : l.marketId = (marketAt t.c k).marketId := by
        rw [← market]
        exact ((P.sane.2.1 p O.is).2.2.2 l hl).2.1
      have other : (positionIn (x.acct c).data j).marketId ∉
          (done_.map fun z => (⟨z.e.key, idAt z.e, some (new z)⟩ : TradeRows.Row)).map (·.id) := by
        intro again
        rw [is, named, List.map_map] at again
        obtain ⟨z, hz, same⟩ := List.mem_map.mp again
        have zKey := P.inRest z hz
        have same : (marketAt t.c z.e.key).marketId = (marketAt t.c k).marketId :=
          (P.idIs z.e zKey).symm.trans same
        have := P.apart _ (List.mem_map_of_mem zKey) k inPassed same
        refine isTraded ?_
        rw [P.markets]
        exact List.mem_map.mpr ⟨z, hz, this⟩
      have kept := mid.kept j lt (by rw [is]; exact used) other
      exact placed _ j lt (by rw [kept, is]; exact used) (by rw [kept, is, named])
  have nodup : (U.map fun k => (marketAt t.c k).marketId).Nodup := by
    have U_ : U.Nodup := isU ▸ nodup_dups _
    exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun hk hk' ne same => ne (P.apart _ (passed _ hk) _ (passed _ hk') same)) U_)
  have := TradeCalls.length_le_of_inside nodup fun id mem => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    exact inside k hk
  rw [List.length_map] at this
  exact Nat.le_trans this short

theorem dex_ok (t : Call) (count : 5 ≤ t.metas.length) {a : Impl.TradeRecords.Read} (r : Read (seen t count) a) :
    DexOf t.c t.pid ((seen t count).key 0) := by
  have sat : Impl.TradeRecords.dexSpec.Sat (seen t count) 0 := r.specs _ List.mem_cons_self
  have owner : ((seen t count).acct 0).owner = t.pid := sat.owner
  have marker : byteArrayReadU32 ((seen t count).acct 0).data 0 = Rec.Dex.marker := sat.tag 0 MAGIC_DEX rfl
  have at_ : (seen t count).acct 0 = t.c.acctOrEmpty t.metas[(prefixIndex 5 count 0).val].key := rfl
  have small : ((seen t count).acct 0).data.size < 2 ^ 64 := by
    rw [at_]
    exact size_lt t ⟨(prefixIndex 5 count 0).val, (prefixIndex 5 count 0).isLt⟩
  have size : ((seen t count).acct 0).data.size = Rec.Dex.size.toNat :=
    size_is small (sat.exactSize Rec.Dex.size rfl)
  exact ⟨owner, size, marker⟩

/-- The accounts and the data are what `Audit` says (`Accounts`). -/
theorem accounts_of (t : Call) (count : 5 ≤ t.metas.length) {x : Query.Inputs (Fin 5)} (isX : seen t count = x)
    {a : Impl.TradeRecords.Read} (r : Read x a) (passed : x.rest.length ≤ call.reads.max)
    (data : call.reads.legFirst + x.rest.length * 18 ≤ x.ix.size) (admitted : ∀ e ∈ x.rest, call.admit x e = .ok ())
    (numbers : (∀ e ∈ x.rest, idAt e ≠ 0) ∧ (x.rest.map idAt).Pairwise fun u v => u.toNat < v.toNat)
    (two : t.buyer.key ≠ t.seller.key ∧ PortfolioOf t.c t.pid t.dex.key t.buyer.key ∧
      PortfolioOf t.c t.pid t.dex.key t.seller.key)
    (markets : ∀ e ∈ x.rest, e.acct = t.c.acctOrEmpty e.key ∧ MarketOf t.c t.pid t.dex.key e.key)
    (idIs : ∀ e ∈ x.rest, idAt e = (marketAt t.c e.key).marketId)
    (allA : ∀ l ∈ positions t.c t.buyer.key, l.market ∈ x.rest.map (·.key))
    (allB : ∀ l ∈ positions t.c t.seller.key, l.market ∈ x.rest.map (·.key)) : t.Accounts := by
  subst isX
  have keys : t.keys = (seen t count).rest.map (·.key) := by
    change (((t.metas.drop 5).map fun m => t.accountAt m Rec.Market.readBytes).map fun a => a.key) = _
    change _ = (trailingEntries t.c t.metas t.sg 5).map (·.key)
    unfold trailingEntries
    rw [List.map_map, List.map_map]
    have all : t.metas.drop 5 = ((List.finRange t.metas.length).drop 5).map (fun j => t.metas[j]) := by
      rw [List.map_drop]
      congr 1
      exact (List.ext_getElem (by simp) (fun i h₁ h₂ => by simp)).symm
    rw [all, List.map_map]
    rfl
  have length : t.markets.length = (seen t count).rest.length := by
    have := congrArg List.length keys
    change (t.markets.map (·.key)).length = _ at this
    rwa [List.length_map, List.length_map] at this
  have sats (i : Fin 5) (spec : AccountSpec (Fin 5)) (mem : (i, spec) ∈ call.reads.specs) :
      spec.Sat (seen t count) i := r.specs _ mem
  have writable (i : Fin 5) (mem : (i, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs) :
      (seen t count).writable i = true := (sats i _ mem).writable rfl
  have dex : DexOf t.c t.pid t.dex.key := dex_ok t count r
  have entry (m : TxAccMeta) (mem : m ∈ t.metas.drop 5) : ∃ e ∈ (seen t count).rest, ∃ j : Fin t.metas.length,
      5 ≤ j.val ∧ e = trailingEntry t.c t.metas t.sg j ∧ e.key = m.key := by
    have : m.key ∈ t.keys := by
      change m.key ∈ (((t.metas.drop 5).map fun m => t.accountAt m Rec.Market.readBytes).map fun a => a.key)
      rw [List.map_map]
      exact List.mem_map_of_mem mem
    rw [keys] at this
    obtain ⟨e, he, same⟩ := List.mem_map.mp this
    obtain ⟨j, late, is⟩ := mem_trailingEntries he
    exact ⟨e, he, j, late, is, same⟩
  have admit (e : TrailEntry) (he : e ∈ (seen t count).rest) : e.dup = false ∧ e.writable = true := by
    have admit := admitted e he
    unfold OfferCall.OfferCall.admit at admit
    split at admit
    · cases admit
    next fresh =>
    obtain ⟨_, check, -⟩ := ok_bind admit
    have sat := (AccountSpec.check_eval_ok_iff ..).mp check
    exact ⟨Bool.eq_false_iff.mpr fresh, sat.writable rfl⟩
  refine ⟨two.1, r.people, fun k mem => ?_, writable 1 (List.mem_cons_of_mem _ List.mem_cons_self),
    writable 2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), fun m mem => ?_, ?_, dex,
    two.2.1, two.2.2, ?signsA, r.owners.1, ?signsB, r.owners.2, ?_, ?_, ?_, ?_⟩
  case signsA =>
    have := r.signed.1
    change decide (t.buyerOwner.key ∈ t.sg) = true at this
    change t.buyerOwner.key ∈ t.sg
    exact of_decide_eq_true this
  case signsB =>
    have := r.signed.2
    change decide (t.sellerOwner.key ∈ t.sg) = true at this
    change t.sellerOwner.key ∈ t.sg
    exact of_decide_eq_true this
  · rw [keys] at mem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, late, is⟩ := mem_trailingEntries he
    have fresh := (admit e he).1
    have no (i : Fin 5) (at_ : i.val < 5) : e.key ≠ (seen t count).key i := fun same => by
      rw [is] at fresh same
      refine of_decide_eq_false fresh (List.mem_map.mpr ⟨t.metas[i.val]'(by omega), ?_, same.symm⟩)
      exact List.mem_take_iff_getElem.mpr ⟨i.val, by omega, rfl⟩
    exact ⟨no 3 (by decide), no 4 (by decide)⟩
  · obtain ⟨meta_, inMetas, rfl⟩ := List.mem_map.mp mem
    obtain ⟨e, he, j, -, is, same⟩ := entry meta_ inMetas
    have := (admit e he).2
    rw [is] at this same
    change metaIsWritable t.metas meta_.key = true
    rw [← same]
    exact this
  · rw [length]
    change 1 + (seen t count).rest.length * 18 ≤ t.ix.size at data
    omega
  · rw [keys, List.length_map]
    exact passed
  · intro k mem
    rw [keys] at mem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    exact ⟨(markets e he).2, idIs e he ▸ numbers.1 e he⟩
  · rw [keys, List.map_map]
    have : (seen t count).rest.map ((fun k => (marketAt t.c k).marketId.toNat) ∘ fun e => e.key) =
        ((seen t count).rest.map idAt).map UInt64.toNat := by
      rw [List.map_map]
      exact List.map_congr_left fun e he => congrArg UInt64.toNat (idIs e he).symm
    rw [this]
    exact List.pairwise_map.mpr numbers.2
  · intro p mem l hl
    rw [keys]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact allA l hl
    · rw [List.mem_singleton.mp mem] at hl
      exact allB l hl

/-! ### All of it -/

open Classical in
/-- **An accepted call is `Done`,** and it changes only the two portfolios and the traded markets. -/
theorem done (t : Call) (ok : t.ok) (sane : Sane t.c t.pid t.dex.key) :
    TradeDone.Done t.deal [] ∧ Signed t.deal (.ours t.metas t.sg t.ix t.calls) ∧ t.Accounts ∧
      (∀ p ∈ [t.buyer.key, t.seller.key], EightPlaces t.c p (t.fills.map (·.market))) ∧
      t.OnlyChanges (t.deal.a :: t.deal.b :: t.fills.map (·.market)) := by
  obtain ⟨count, b, out, before, calls, after, replied⟩ := ran t ok
  have key1 : t.buyer.key = (seen t count).key 1 := rfl
  have key2 : t.seller.key = (seen t count).key 2 := rfl
  have keyDex : t.dex.key = (seen t count).key 0 := rfl
  have fillsAre := fills_are t count
  generalize isX : seen t count = x at before after key1 key2 keyDex fillsAre
  generalize isA : x.key 1 = A at key1
  generalize isB : x.key 2 = B at key2
  obtain ⟨a0, read0⟩ := before_read before
  have r0 := read_ok read0
  have pa : PortfolioOf t.c t.pid t.dex.key A := by
    have := portfolio_ok t count (isX ▸ r0) 1 (.inl rfl)
    rwa [isX, ← keyDex, isA] at this
  have pb : PortfolioOf t.c t.pid t.dex.key B := by
    have := portfolio_ok t count (isX ▸ r0) 2 (.inr rfl)
    rwa [isX, ← keyDex, isB] at this
  have acctA : x.acct 1 = t.c.acctOrEmpty A := by rw [← isA, ← isX]; rfl
  have acctB : x.acct 2 = t.c.acctOrEmpty B := by rw [← isB, ← isX]; rfl
  have goodT : Good (x.acct 1).data := acctA ▸ TradeBridge.good_of sane pa
  have goodM : Good (x.acct 2).data := acctB ▸ TradeBridge.good_of sane pb
  have checked := before_ok TradeSignedAfter.isLook ⟨rfl, rfl⟩ goodT goodM before
  have r := read_ok checked.read
  have two : A ≠ B := by
    have := r.apart
    rwa [isA, isB] at this
  -- the passed markets
  have marketAll : ∀ e ∈ x.rest, e.acct = t.c.acctOrEmpty e.key ∧ MarketOf t.c t.pid t.dex.key e.key := by
    intro e mem
    have := passed_ok t count (isX.symm ▸ mem) (isX.symm ▸ checked.admitted e mem)
    have market := this.market
    rw [isX, ← keyDex] at market
    exact ⟨this.acct, market⟩
  have idIs : ∀ e ∈ x.rest, idAt e = (marketAt t.c e.key).marketId := fun e mem => by
    unfold marketAt
    rw [← (marketAll e mem).1]
    rfl
  have mine : ∀ m ∈ x.rest.map (·.key), MarketOf t.c t.pid t.dex.key m := fun m mem => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    exact (marketAll e he).2
  have apart : ∀ m ∈ x.rest.map (·.key), ∀ m' ∈ x.rest.map (·.key),
      (marketAt t.c m).marketId = (marketAt t.c m').marketId → m = m' := by
    intro m hm m' hm' same
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm'
    rw [← idIs e he, ← idIs e' he'] at same
    exact congrArg _ (same_entry checked.nodup he he' same)
  have keysNodup : (x.rest.map (·.key)).Nodup := by
    have ids : (x.rest.map (·.key)).map (fun k => (marketAt t.c k).marketId) = x.rest.map idAt := by
      rw [List.map_map]
      exact List.map_congr_left fun e he => (idIs e he).symm
    have nodup := checked.nodup
    rw [← ids] at nodup
    exact List.Pairwise.of_map _ (fun _ _ ne eq => ne (congrArg (fun k => (marketAt t.c k).marketId) eq)) nodup
  have allOf (p : Pubkey) (c : Fin 5) (acct : x.acct c = t.c.acctOrEmpty p)
      (first : ∀ j < 8, (positionIn (x.acct c).data j).active ≠ 0 → ∃ e ∈ x.rest,
        (positionIn (x.acct c).data j).marketId = idAt e ∧ (positionIn (x.acct c).data j).market = e.key) :
      ∀ l ∈ positions t.c p, l.market ∈ x.rest.map (·.key) := fun l mem => by
    obtain ⟨j, lt, is, used⟩ := TradeBridge.mem_positions.mp mem
    rw [← acct] at is
    obtain ⟨e, he, -, market⟩ := first j lt (is ▸ used)
    exact List.mem_map.mpr ⟨e, he, (market.symm.trans (congrArg _ is))⟩
  have allA := allOf A 1 acctA checked.first
  have allB := allOf B 2 acctB checked.second
  have heldIs (p : Pubkey) (is : PortfolioOf t.c t.pid t.dex.key p)
      (all : ∀ l ∈ positions t.c p, l.market ∈ x.rest.map (·.key)) (e : TrailEntry) (mem : e ∈ x.rest) :
      held (t.c.acctOrEmpty p).data (idAt e) = TradeDone.read t.c p e.key := by
    rw [idIs e mem]
    exact TradeBridge.held_read sane is mine apart all (List.mem_map_of_mem mem)
  -- the second pass
  have sound : ∀ e ∈ x.rest, TradeEffects.Sound (bookOf (marketAt t.c e.key)) (TradeDone.read t.c A e.key)
      (TradeDone.read t.c B e.key) := fun e mem => TradeDone.sound_of sane pa pb two (marketAll e mem).2
  have viewIs : ∀ e ∈ x.rest,
      Impl.TradeRecords.termsOf (Impl.TradeRecords.market.eval e.acct.data) = termsOf (marketAt t.c e.key) ∧
      Impl.TradeRecords.bookOf (Impl.TradeRecords.market.eval e.acct.data) = bookOf (marketAt t.c e.key) :=
    fun e mem => by
      unfold marketAt
      rw [← (marketAll e mem).1]
      exact ⟨TradeViews.terms_eval _, TradeViews.book_eval _⟩
  have fine : ∀ e ∈ x.rest, TradeAfter.MarketFine TradeSignedAfter.offer (x.acct 1).data (x.acct 2).data e :=
    fun e mem => market_fine (viewIs e mem).1 (viewIs e mem).2 (acctA ▸ heldIs A pa allA e mem)
      (acctB ▸ heldIs B pb allB e mem) (sound e mem) (within_of sane (marketAll e mem).2)
  have purse (p : Pubkey) (is : PortfolioOf t.c t.pid t.dex.key p) (good : Good (t.c.acctOrEmpty p).data)
      (room : (portfolioAt t.c p).totalMm.toNat ≤ 2 ^ 62 ∧ (portfolioAt t.c p).totalIm.toNat ≤ 2 ^ 62) :
      TradeAfter.PurseOf (purseOf t.c p) (portfolioAt t.c p).capital (t.c.acctOrEmpty p).data := by
    obtain ⟨locked, mm, im, -⟩ := (sane.2.1 p is).1
    have l := locked.trans (TradeCame.sumOf_eq good rfl)
    have m := mm.trans (TradeCame.sumOf_eq good rfl)
    have i := im.trans (TradeCame.sumOf_eq good rfl)
    exact ⟨rfl, rfl, l, ⟨m, room.1⟩, ⟨i, room.2⟩⟩
  have capT : b.read.capT = (portfolioAt t.c A).capital := by
    rw [r.capital.1, acctA]
    rfl
  have capM : b.read.capM = (portfolioAt t.c B).capital := by
    rw [r.capital.2, acctB]
    rfl
  have purseT : TradeAfter.PurseOf (purseOf t.c A) b.read.capT (x.acct 1).data := by
    rw [capT, acctA]
    exact purse A pa (acctA ▸ goodT) (MarginBound.header_small sane pa)
  have purseM : TradeAfter.PurseOf (purseOf t.c B) b.read.capM (x.acct 2).data := by
    rw [capM, acctB]
    exact purse B pb (acctB ▸ goodM) (MarginBound.header_small sane pb)
  have state := checked.walked.state
  have zero : b.state.dT = 0 ∧ b.state.fT = 0 ∧ b.state.gT = 0 ∧ b.state.pT = 0 ∧ b.state.dM = 0 ∧
      b.state.fM = 0 ∧ b.state.gM = 0 ∧ b.state.pM = 0 := by
    rw [state]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have counts := checked.walked.counts false false rfl
  rw [Bool.false_or, Bool.false_or] at counts
  have countsNat := congrArg UInt64.toNat counts
  rw [TradeFirstPass.flags_nat] at countsNat
  dsimp only at countsNat
  obtain ⟨done_, X, Y, T', M', came⟩ := TradeAfter.after_ok TradeSignedAfter.isTrade TradeSignedAfter.atEnd
    TradeSignedAfter.runs goodT goodM checked.nodup checked.few fine purseT purseM zero countsNat after
  have member : ∀ z ∈ done_, (z.e, z.i) ∈ x.rest.zipIdx ∧ call.traded x z.i = true := fun z hz => by
    have : (z.e, z.i) ∈ done_.map fun z => (z.e, z.i) := List.mem_map_of_mem hz
    rw [came.which] at this
    exact List.mem_filter.mp this
  have inRest : ∀ z ∈ done_, z.e ∈ x.rest := fun z hz => List.fst_mem_of_mem_zipIdx (member z hz).1
  have fills : t.fills = done_.map fun z => fillOf x (z.e, z.i) := by
    rw [fillsAre, ← came.which, List.map_map]
    rfl
  have markets : t.fills.map (·.market) = done_.map (·.e.key) := by
    rw [fills, List.map_map]
    rfl
  have fillKeys : (t.fills.map (·.market)).Nodup := by
    rw [markets]
    have sub : (done_.map (·.e.key)).Sublist (x.rest.map (·.key)) := by
      have := (List.filter_sublist (l := x.rest.zipIdx) (p := fun p => call.traded x p.2)).map fun p => p.1.key
      rw [← came.which, List.map_map] at this
      have all : x.rest.zipIdx.map (fun p => p.1.key) = x.rest.map (·.key) := by
        have := List.zipIdx_map_fst 0 x.rest
        conv => rhs; rw [← this, List.map_map]
        rfl
      rw [all] at this
      exact this
    exact keysNodup.sublist sub
  have few : t.fills.length ≤ 8 := by
    rw [fills, List.length_map]
    have := congrArg List.length came.which
    rw [List.length_map] at this
    exact this ▸ checked.few
  -- what is written, and what stays
  have alive (k : Pubkey) (is : MarketOf t.c t.pid t.dex.key k ∨ PortfolioOf t.c t.pid t.dex.key k) :
      (t.c.acctOrEmpty k).lamports ≠ 0 := sane.2.2.2 k (.inr is)
  have outAlive : ∀ w ∈ out, (t.c.acctOrEmpty w.1).lamports ≠ 0 := by
    intro w mem
    rw [came.out] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
      exact alive _ (.inl (marketAll _ (inRest z hz)).2)
    · rcases List.mem_cons.mp mem with rfl | mem
      · change (t.c.acctOrEmpty (x.key 1)).lamports ≠ 0
        rw [isA]
        exact alive _ (.inr pa)
      · rw [List.mem_singleton.mp mem]
        change (t.c.acctOrEmpty (x.key 2)).lamports ≠ 0
        rw [isB]
        exact alive _ (.inr pb)
  have replied' : Replied t.c t.c t.after t.pid out := by
    refine ⟨replied.owned, fun w mem a found => ?_, fun k no long => ?_, ?_⟩
    · have now := replied.written w mem a found
      have lives : a.lamports ≠ 0 := by
        have := outAlive w mem
        unfold Chain.acctOrEmpty at this
        rwa [found] at this
      have keep : ¬ (a.lamports = 0 ∧ ¬ SameAcct (t.committed.acctOrEmpty w.1) (t.c.acctOrEmpty w.1)) :=
        fun no => lives no.1
      rw [t.after_eq ok]
      simp only [removeEmptied, now]
      exact ite_eq_right keep
    · have same := replied.others k no long
      rw [t.after_acct ok (.inr same)]
      exact same
    · rw [t.after_eq ok]
      exact replied.slot
  have wrote : TradeCame.Wrote t.deal [] done_ t.c out X.1 Y.1 T' M' := by
    refine ⟨replied', ?_, fun _ _ => rfl⟩
    rw [came.out, isA, isB, ← key1, ← key2]
    rfl
  -- the fills of the calculation
  have runOf : ∀ p ∈ done_.zipIdx,
      (TradeAfter.offerAt call TradeSignedAfter.offer x x (x.acct 1).data (x.acct 2).data p).run.eval =
        .ok (TradeSums.resultOf p.1.v) := fun p hp =>
    (TradeSignedAfter.runs.run _ _ _ _ _ _ (came.good p hp)).1
  have whole_ := came.whole
  have calculated := came.whole
  simp only [TradeBatch.whole, Scalar.eval_ok_bind] at calculated
  obtain ⟨-, -, cA, -, cB, -, batched⟩ := calculated
  obtain ⟨-, -, ⟨p1, p2, addT, settledT, topT, checkT⟩, q1, q2, addM, settledM, topM, checkM⟩ :=
    TradeBatch.batch_iff.mp batched
  have runsFine : ∀ r ∈ done_.zipIdx.map (fun p =>
      (TradeAfter.offerAt call TradeSignedAfter.offer x x (x.acct 1).data (x.acct 2).data p,
        TradeSums.resultOf p.1.v)), TradeTops.Fine r.2.x ∧ TradeTops.Fine r.2.y := by
    intro r mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    have z := List.fst_mem_of_mem_zipIdx hp
    exact TradeAfter.run_fine (runOf p hp) ((fine _ (inRest _ z)).sound _ _)
  have fineX : ∀ y ∈ X.2, TradeTops.Fine y := by
    rw [← topT]
    refine top_fine _ _ fun y mem => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact (runsFine r hr).1
  have fineY : ∀ y ∈ Y.2, TradeTops.Fine y := by
    rw [← topM]
    refine top_fine _ _ fun y mem => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact (runsFine r hr).2
  have written : Written t.deal [] (done_.zipIdx.map (fun p =>
      (TradeAfter.offerAt call TradeSignedAfter.offer x x (x.acct 1).data (x.acct 2).data p,
        TradeSums.resultOf p.1.v))) X Y := by
    have ms : TradeCame.Markets t.deal (x.rest.map (·.key)) done_ :=
      ⟨markets, fun z hz => ⟨List.mem_map_of_mem (inRest z hz), (marketAll _ (inRest z hz)).1,
        idIs _ (inRest z hz)⟩, mine, apart⟩
    have sa : TradeCame.Left t.deal t.deal.a X.1 X.2 done_ T' := by
      change TradeCame.Left t.deal t.buyer.key X.1 X.2 done_ T'
      rw [key1]
      exact ⟨pa, came.lengths.1, acctA ▸ came.rowsA, came.sumsA, fineX⟩
    have sb : TradeCame.Left t.deal t.deal.b Y.1 Y.2 done_ M' := by
      change TradeCame.Left t.deal t.seller.key Y.1 Y.2 done_ M'
      rw [key2]
      exact ⟨pb, came.lengths.2, acctB ▸ came.rowsB, came.sumsB, fineY⟩
    refine TradeCame.written sane ms ?_ sa sb ?_ ?_ ?_ (fun _ no => nomatch no) (fun _ no => nomatch no) wrote
    · change t.buyer.key ≠ t.seller.key
      rw [key1, key2]
      exact two
    · change ∀ l ∈ positions t.c t.buyer.key, _
      rw [key1]
      exact allA
    · change ∀ l ∈ positions t.c t.seller.key, _
      rw [key2]
      exact allB
    · rw [List.map_map]
      have : done_.zipIdx.map (fun p => p.1.v.book) = done_.map (·.v.book) := by
        have := List.zipIdx_map_fst 0 done_
        conv => rhs; rw [← this, List.map_map]
        rfl
      exact this
  have offers : done_.zipIdx.map
      (TradeAfter.offerAt call TradeSignedAfter.offer x x (x.acct 1).data (x.acct 2).data) =
      t.fills.map (TradeDone.offerOf t.deal) := by
    have each : ∀ z ∈ done_, ∀ i : Nat,
        TradeAfter.offerAt call TradeSignedAfter.offer x x (x.acct 1).data (x.acct 2).data (z, i) =
          TradeDone.offerOf t.deal (fillOf x (z.e, z.i)) := by
      intro z hz i
      have mem := inRest z hz
      have yes : decide ((fillOf x (z.e, z.i)).buyer = t.deal.a) = true := decide_eq_true (isA.trans key1.symm)
      unfold TradeAfter.offerAt TradeSignedAfter.offer TradeSignedFill.offerOf TradeDone.offerOf
      have mine_ : held (x.acct 1).data (idAt z.e) = TradeDone.read t.c A z.e.key := acctA ▸ heldIs A pa allA _ mem
      have theirs : held (x.acct 2).data (idAt z.e) = TradeDone.read t.c B z.e.key := acctB ▸ heldIs B pb allB _ mem
      rw [(viewIs _ mem).1, (viewIs _ mem).2, yes, mine_, theirs]
      unfold fillOf
      dsimp only [TradeText.Fill.m]
      rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat]
      change _ = Offer.mk _ _ _ true (TradeDone.read t.c t.buyer.key z.e.key)
        (TradeDone.read t.c t.seller.key z.e.key)
      rw [← key1, ← key2]
      exact rfl
    rw [fills, List.map_map]
    have : done_.map (TradeDone.offerOf t.deal ∘ fun z => fillOf x (z.e, z.i)) =
        done_.zipIdx.map (fun p => TradeDone.offerOf t.deal (fillOf x (p.1.e, p.1.i))) := by
      have := List.zipIdx_map_fst 0 done_
      conv => lhs; rw [← this, List.map_map]
      rfl
    rw [this]
    exact List.map_congr_left fun p hp => each _ (List.fst_mem_of_mem_zipIdx hp) _
  have P : Passing t x done_ := ⟨sane, marketAll, idIs, keysNodup, apart, came.which, fills⟩
  have OA : Owner t x A 1 := ⟨pa, acctA, allA⟩
  have OB : Owner t x B 2 := ⟨pb, acctB, allB⟩
  have youngA := youngs P OA _ rfl
  have youngB := youngs P OB _ rfl
  have header : ∀ f ∈ t.fills, Header t.c f := by
    intro f mem
    rw [fills] at mem
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, lt, is⟩ := List.getElem_of_mem hz
    have at_ : (z, i) ∈ done_.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem lt, is])
    refine header_of P OA OB two isA isB z hz i (came.good (z, i) at_) (runOf (z, i) at_) fun oldA oldB => ?_
    have offA := youngA.symm.trans (decide_eq_false oldA)
    have offB := youngB.symm.trans (decide_eq_false oldB)
    exact ⟨quiet_side addT settledT topT checkT offA (List.mem_map_of_mem (List.mem_map_of_mem at_)),
      quiet_side addM settledM topM checkM offB (List.mem_map_of_mem (List.mem_map_of_mem at_))⟩
  have freshA := freshFor P OA fun q hq => by
    have := checked.walked.first q hq
    rwa [capT] at this
  have freshB := freshFor P OB fun q hq => by
    have := checked.walked.second q hq
    rw [capM, Bool.or_false] at this
    exact this
  have creditA : b.state.credT.toNat =
      min (TradeDone.otherCredit t.c A (t.fills.map (·.market))) (2 ^ 64 - 1) := by
    have is := checked.walked.credT
    rw [creditFor P OA] at is
    change b.state.credT.toNat = 0 + _ at is
    have := b.state.credT.toNat_lt
    omega
  have creditB : b.state.credM.toNat =
      min (TradeDone.otherCredit t.c B (t.fills.map (·.market))) (2 ^ 64 - 1) := by
    have is := checked.walked.credM
    rw [creditFor P OB] at is
    change b.state.credM.toNat = 0 + _ at is
    have := b.state.credM.toNat_lt
    omega
  -- afterwards no market is held twice
  have lenX : X.2.length = done_.length := came.lengths.1
  have lenY : Y.2.length = done_.length := came.lengths.2
  have keyA : t.deal.a = A := key1
  have keyB : t.deal.b = B := key2
  -- what the program asked of the accounts
  obtain ⟨midT, midM⟩ := came.mid
  obtain ⟨T₁, midT⟩ := midT
  obtain ⟨M₁, midM⟩ := midM
  have places : ∀ p ∈ [t.buyer.key, t.seller.key], EightPlaces t.c p (t.fills.map (·.market)) := by
    intro p mem
    rw [key1, key2] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact eightPlaces P OA (·.v.a) midT
    · rw [List.mem_singleton.mp mem]
      exact eightPlaces P OB (·.v.b) midM
  have accounts : t.Accounts := accounts_of t count isX r (checked.passed) checked.data checked.admitted
    checked.numbers (by rw [key1, key2] at *; exact ⟨two, pa, pb⟩) marketAll idIs (by rw [key1]; exact allA)
    (by rw [key2]; exact allB)
  refine ⟨⟨?two, fillKeys, few, ?slot, ?records, ?markets, ?once, (fun _ no => nomatch no), header, ?fresh,
    (fun no => absurd rfl no), ?calculation⟩, ⟨?consent, ?named⟩, accounts, places, ?only⟩
  case two =>
    rw [keyA, keyB]
    exact two
  case only =>
    intro k no
    refine replied.others k (fun mem => no ?_) (Nat.le_add_right _ _)
    rw [came.out, List.map_append, isA, isB, ← keyA, ← keyB] at mem
    rw [markets]
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hz))
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_self
      · rw [List.mem_singleton.mp mem]
        exact List.mem_cons_of_mem _ List.mem_cons_self
  case slot => exact replied'.slot
  case records =>
    rw [keyA, keyB]
    exact ⟨pa, pb⟩
  case markets =>
    intro f mem
    change f ∈ t.fills at mem
    rw [fills] at mem
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
    exact ⟨(marketAll _ (inRest z hz)).2, .inl ⟨isA.trans keyA.symm, isB.trans keyB.symm⟩⟩
  case once =>
    intro p mem
    rw [keyA, keyB] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact once P OA X.1 X.2 lenX (keyA ▸ written.first)
    · rw [List.mem_singleton.mp mem]
      exact once P OB Y.1 Y.2 lenY (keyB ▸ written.second)
  case fresh =>
    rw [keyA, keyB]
    exact ⟨freshA, freshB⟩
  case calculation =>
    refine ⟨b.state.credT, b.state.credM, _, X, Y, ?_, ?_, ?_, written⟩
    · rw [keyA]
      exact creditA
    · rw [keyB]
      exact creditB
    · change (TradeBatch.whole (decide (YoungFor t.c t.deal.a t.fills)) (decide (YoungFor t.c t.deal.b t.fills))
        b.state.credT b.state.credM (purseOf t.c t.deal.a) (purseOf t.c t.deal.b)
        (t.fills.map (TradeDone.offerOf t.deal))).eval = _
      rw [keyA, keyB, youngA, youngB, ← offers]
      exact whole_
  case consent =>
    have signs (i : Fin 5) (yes : x.signer i = true) : x.key i ∈ t.sg := by
      rw [← isX] at yes ⊢
      exact of_decide_eq_true yes
    have one (p : Pubkey) (acct i : Fin 5) (at_ : x.acct acct = t.c.acctOrEmpty p)
        (owner : byteArrayReadPubkey (x.acct acct).data Rec.Portfolio.ownerOff.toNat = x.key i)
        (yes : x.signer i = true) : Never.Consented t.c p (.ours t.metas t.sg t.ix t.calls) := by
      refine ⟨t.metas, t.sg, t.ix, t.calls, rfl, .inl ?_⟩
      have is : (Never.portfolioNow t.c p).owner = x.key i := by
        rw [← owner, at_]
        rfl
      rw [is]
      exact signs i yes
    constructor
    · change Never.Consented t.c t.deal.a _
      rw [keyA]
      exact one A 1 3 acctA r.owners.1 r.signed.1
    · change Never.Consented t.c t.deal.b _
      rw [keyB]
      exact one B 2 4 acctB r.owners.2 r.signed.2
  case named =>
    refine ⟨t.metas, t.sg, t.ix, t.calls, rfl, ⟨t.metas[1]'(by omega), List.getElem_mem _, rfl⟩,
      ⟨t.metas[2]'(by omega), List.getElem_mem _, rfl⟩⟩

/-- **What every accepted call did** (`Audit/TradeOp11.WhatItDoes`). -/
theorem whatItDoes (t : Call) (h : t.Happened) :
    Sentences t.deal [] ∧ Signed t.deal (.ours t.metas t.sg t.ix t.calls) := by
  obtain ⟨done_, signed, -⟩ := done t h.1 h.2.1
  exact ⟨TradePage.sentences done_ h.2.1 h.2.2, signed⟩

/-- **Every accepted call was allowed** (`Audit/TradeOp11.OnlyIf`). -/
theorem onlyIf (t : Call) (h : t.Happened) : t.Allowed := by
  obtain ⟨done_, -, accounts, places, -⟩ := done t h.1 h.2.1
  have s := TradePage.sentences done_ h.2.1 h.2.2
  have fits : OnlyWhatFits t.deal := s.1
  have more : MoreNeedsAll t.deal := s.2.2.2.1
  have hidden : NoHiddenLoss t.deal := s.2.2.2.2.1
  refine ⟨accounts, done_.few, fun f mem => (fits f mem).1, fun p mem => ?_⟩
  exact ⟨(hidden p mem).1, places p mem, fun needs => ((more p mem).1 needs).1⟩

end Percolator.Core.Proofs.TradeSignedDone
