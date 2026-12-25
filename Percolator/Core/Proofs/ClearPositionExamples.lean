import LeanSVM.Verify.WitnessAuto
import Percolator.Core.Proofs.ClearPositionWorks

/-! # ClearDeadLeg: examples (sentence 7) -/
namespace Percolator.Core.Proofs.ClearPosition.Examples
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.ClearPosition

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

/-- `size` bytes, zero except for the listed ones. -/
def bytes (size : Nat) (at_ : List (Nat × UInt8)) : ByteArray :=
  ⟨⟨(List.range size).map fun i => (at_.lookup i).getD 0⟩⟩

/-- A market with `oi` contracts on each side and a young price. The long side has `units` units and owes `gain`. A position
    there needs `least` of margin. -/
def market (status oi units least gain : UInt8) : ChainAcct :=
  ⟨key 11, key 1, 1, bytes 424 [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, status), (8, 7), (16, 10), (112, 9), (256, least),
    (280, 100), (288, 1), (303, 0x40), (320, oi), (328, oi), (336, units), (344, oi), (352, 1), (376, gain)], false⟩

/-- A portfolio with 3 free, and one long position of 1 unit in that market with 5 locked and `gain` unpaid. -/
def portfolio (gain : UInt8) : ChainAcct :=
  ⟨key 12, key 1, 1, bytes 904 [(0, 0x50), (1, 0x46), (2, 0x4C), (3, 0x4F), (8, 10), (104, 3), (112, 5), (136, 1),
    (137, SIDE_LONG), (144, 7), (152, 11), (184, 1), (200, gain), (224, 5)], false⟩

/-- The DEX's vault with 8 tokens: 3 free and 5 locked. -/
def vault : ChainAcct := ⟨key 13, splTokenProgId, 1, bytes 165 [(64, 8)], false⟩

def chain (status oi units least gain : UInt8) : Chain :=
  WitnessAuto.mkChain 1 [market status oi units least gain, portfolio gain, vault]

def mkt : TxAccMeta := { key := key 11, isWritable := true }
def pfl : TxAccMeta := { key := key 12, isWritable := true }
def data : ByteArray := ⟨#[IxOp.clearDeadLeg]⟩

/-! Reading through a function is much faster for the kernel than walking the list of bytes each time. -/

def byte (size : Nat) (at_ : List (Nat × UInt8)) (i : Nat) : UInt8 := if i < size then (at_.lookup i).getD 0 else 0

theorem read_byte (size : Nat) (at_ : List (Nat × UInt8)) (i : Nat) :
    byteArrayRead (bytes size at_) i = byte size at_ i := by
  unfold byteArrayRead bytes byte
  simp only [ByteArray.size, List.size_toArray, List.length_map, List.length_range]
  split
  · next h =>
    change (List.map _ (List.range size))[i]'(by simpa using h) = _
    rw [List.getElem_map, List.getElem_range]
  · rfl

def half (g : Nat → UInt8) (o : Nat) : UInt32 := (g o).toUInt32 ||| ((g (o + 1)).toUInt32 <<< 8) |||
  ((g (o + 2)).toUInt32 <<< 16) ||| ((g (o + 3)).toUInt32 <<< 24)
def word (g : Nat → UInt8) (o : Nat) : UInt64 := (half g o).toUInt64 ||| ((half g (o + 4)).toUInt64 <<< 32)

def leg (g : Nat → UInt8) (o : Nat) : Rec.Leg :=
  ⟨g o, g (o + 1), (g (o + 2)).toUInt16 ||| ((g (o + 3)).toUInt16 <<< 8), half g (o + 4), word g (o + 8),
    ⟨word g (o + 16), word g (o + 24), word g (o + 32), word g (o + 40)⟩, word g (o + 48), word g (o + 56),
    word g (o + 64), word g (o + 72), word g (o + 80), word g (o + 88)⟩

theorem fast (size : Nat) (at_ : List (Nat × UInt8)) (j : Nat) :
    positionIn (bytes size at_) j = leg (byte size at_) (136 + j * 96) := by
  have h (o : Nat) : byteArrayReadU32 (bytes size at_) o = half (byte size at_) o := by
    simp only [byteArrayReadU32, read_byte, half]
  have w (o : Nat) : byteArrayReadU64 (bytes size at_) o = word (byte size at_) o := by
    simp only [byteArrayReadU64, h, word]
  rw [Words.positionIn_eq]
  simp only [Words.legFrom, leg, byteArrayReadPubkey, byteArrayReadU16, h, w, read_byte, Nat.add_assoc]

theorem elsewhere (status oi units least gain : UInt8) {k : Pubkey} (a : k ≠ key 11) (b : k ≠ key 12) :
    ((chain status oi units least gain).acctOrEmpty k).owner ≠ key 1 := by
  have h1 : (key 11 == k) = false := beq_false_of_ne (Ne.symm a)
  have h2 : (key 12 == k) = false := beq_false_of_ne (Ne.symm b)
  by_cases v : key 13 = k
  · have h3 : (key 13 == k) = true := beq_iff_eq.mpr v
    simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, portfolio, vault, h1, h2, h3]
    decide
  · have h3 : (key 13 == k) = false := beq_false_of_ne v
    simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, portfolio, vault, h1, h2, h3]
    decide

/-- What has to be true of the two accounts. -/
structure Good (status oi units least gain : UInt8) : Prop where
  isMarket : MarketOf (chain status oi units least gain) (key 1) (key 10) (key 11)
  isPortfolio : PortfolioOf (chain status oi units least gain) (key 1) (key 10) (key 12)
  size : ((chain status oi units least gain).acctOrEmpty (key 11)).data.size ≠ Rec.Portfolio.accountSize.toNat
  size' : ((chain status oi units least gain).acctOrEmpty (key 12)).data.size ≠ Rec.Market.size.toNat
  sums : let m := marketAt (chain status oi units least gain) (key 11)
    heldIn (chain status oi units least gain) [key 12] (key 11) (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn (chain status oi units least gain) [key 12] (key 11) (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn (chain status oi units least gain) [key 12] (key 11) (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn (chain status oi units least gain) [key 12] (key 11) (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤
      m.activeLegs.toNat
  totals : SumsExact ((chain status oi units least gain).acctOrEmpty (key 12)).data
  free : ∀ j < 8, (positionIn ((chain status oi units least gain).acctOrEmpty (key 12)).data j).active = 0 →
    positionIn ((chain status oi units least gain).acctOrEmpty (key 12)).data j = noPosition
  one : positions (chain status oi units least gain) (key 12) =
    [positionIn ((chain status oi units least gain).acctOrEmpty (key 12)).data 0]
  leg : let l := positionIn ((chain status oi units least gain).acctOrEmpty (key 12)).data 0
    l.market = key 11 ∧ l.marketId = (marketAt (chain status oi units least gain) (key 11)).marketId ∧ l.side = SIDE_LONG ∧
    l.rawBasis = 1 ∧ (marketAt (chain status oi units least gain) (key 11)).status ≠ STATUS_RESOLVED ∧
    l.entryK = index (marketAt (chain status oi units least gain) (key 11)) l.side ∧ l.posPnl = gain.toUInt64
  small : let l := positionIn ((chain status oi units least gain).acctOrEmpty (key 12)).data 0
    l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57
  limits : Limits (marketAt (chain status oi units least gain) (key 11))
  owed : owedBy (chain status oi units least gain) (key 1) (key 10) (key 11) = 0 ∧
    owedBy (chain status oi units least gain) (key 1) (key 10) (key 12) = 8 ∧ tokens (chain status oi units least gain) (key 13) = 8
  bounds : AgaveTxBounds (chain status oi units least gain) [mkt, pfl] [] data

variable {status oi units least gain : UInt8}

theorem Good.only_market (g : Good status oi units least gain) {k : Pubkey}
    (h : MarketOf (chain status oi units least gain) (key 1) (key 10) k) : k = key 11 := by
  refine Classical.byContradiction fun a => ?_
  by_cases b : k = key 12
  · exact g.size' (b ▸ h.2.1)
  · exact elsewhere status oi units least gain a b h.1

theorem Good.only_portfolio (g : Good status oi units least gain) {k : Pubkey}
    (h : PortfolioOf (chain status oi units least gain) (key 1) (key 10) k) : k = key 12 := by
  refine Classical.byContradiction fun b => ?_
  by_cases a : k = key 11
  · exact g.size (a ▸ h.2.1)
  · exact elsewhere status oi units least gain a b h.1

/-- Every account holds SOL. -/
theorem rich {k : Pubkey} {a : ChainAcct} (h : (chain status oi units least gain).accts k = some a) : a.lamports = 1 := by
  have h : [market status oi units least gain, portfolio gain, vault].find? (fun a => a.key == k) = some a := h
  have all : ∀ b ∈ [market status oi units least gain, portfolio gain, vault], b.lamports = 1 := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
  exact all a (List.mem_of_find?_eq_some h)

theorem rich_of {k : Pubkey} {n : Nat} (h : ((chain status oi units least gain).acctOrEmpty k).data.size = n + 1) :
    ((chain status oi units least gain).acctOrEmpty k).lamports ≠ 0 := by
  cases e : (chain status oi units least gain).accts k with
  | some a =>
    simp only [Chain.acctOrEmpty, e, rich e]
    decide
  | none =>
    simp only [Chain.acctOrEmpty, e] at h
    exact absurd h (Nat.succ_ne_zero _).symm

theorem Good.sane (g : Good status oi units least gain) : Sane (chain status oi units least gain) (key 1) (key 10) := by
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain rfl := g.only_market hk
    match ps, once, all with
    | [], _, _ => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | [p], _, all =>
      obtain rfl := g.only_portfolio (all p List.mem_cons_self)
      exact g.sums
    | p :: q :: ps, once, all =>
      have hp := g.only_portfolio (all p List.mem_cons_self)
      have hq := g.only_portfolio (all q (List.mem_cons_of_mem _ List.mem_cons_self))
      exact absurd (hp.trans hq.symm) fun e => (List.nodup_cons.mp once).1 (e ▸ List.mem_cons_self)
  · obtain rfl := g.only_portfolio hp
    obtain ⟨l1, l2, l3, l4, l5, -⟩ := g.leg
    refine ⟨g.totals, g.free, by rw [g.one]; simp, fun l hl => ?_⟩
    rw [g.one] at hl
    obtain rfl := List.mem_singleton.mp hl
    have open_ : SIDE_LONG ≠ SIDE_FLAT := by decide
    rw [l1, l2, l3, l4]
    exact ⟨g.isMarket, rfl, .inl open_, .inr (.inl rfl), ⟨fun h => absurd h open_, fun h => absurd h (by decide)⟩,
      fun _ => l5, g.small.1, g.small.2⟩
  · obtain rfl := g.only_market hk
    exact g.limits
  · rcases hk with ⟨-, hk⟩ | hk | hk
    · exact rich_of (n := 79) hk.2.1
    · exact rich_of (n := 423) hk.2.1
    · exact rich_of (n := 903) hk.2.1

theorem Good.backed (g : Good status oi units least gain) : VaultCovers (chain status oi units least gain) (key 1) (key 10) (key 13) := by
  intro ks once
  have others : ∀ k ∈ ks.erase (key 12), owedBy (chain status oi units least gain) (key 1) (key 10) k = 0 := by
    intro k hk
    have ne : k ≠ key 12 := fun e => once.not_mem_erase (e ▸ hk)
    by_cases e : k = key 11
    · exact e ▸ g.owed.1
    · unfold owedBy
      rw [ite_eq_right fun h => e (g.only_market h), ite_eq_right fun h => ne (g.only_portfolio h)]
  have h := SaneStep.sum_erase (owedBy (chain status oi units least gain) (key 1) (key 10)) (key 12) ks
  rw [List.map_congr_left others, g.owed.2.1] at h
  have zero (xs : List Pubkey) : (xs.map fun _ => 0).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.sum_cons, ih]
  rw [zero] at h
  rw [g.owed.2.2]
  exact h

/-- The call, with no signer. -/
def Good.call (g : Good status oi units least gain) : Call where
  c := chain status oi units least gain
  pid := key 1
  sg := []
  ix := data
  metas := [mkt, pfl]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl _
  fits := g.bounds
  opcode := ⟨show 0 < 1 by decide, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- It succeeds, by sentence 6. -/
theorem Good.happened (g : Good status oi units least gain)
    (allowed : let m := marketAt (chain status oi units least gain) (key 11)
      let l := positionIn ((chain status oi units least gain).acctOrEmpty (key 12)).data 0
      m.status = STATUS_WINDDOWN ∨ (m.status = STATUS_ACTIVE ∧ (contracts l m = 0 ∨
        (UnderFloor g.call l ∧ Young (chain status oi units least gain) m ∧ BothSidesLive g.call l)))) :
    g.call.Happened := by
  have dex : g.call.dex = key 10 := g.isPortfolio.2.2.2
  have sane : Sane g.call.c g.call.pid g.call.dex := dex ▸ g.sane
  refine ⟨itWorks g.call (positionIn ((chain status oi units least gain).acctOrEmpty (key 12)).data 0) (key 13) rfl rfl rfl
    sane (dex ▸ g.backed) (dex ▸ g.isPortfolio) ⟨rfl, dex ▸ g.isMarket, ?_, g.leg.1, ?_, g.leg.2.2.2.2.2.1, allowed⟩,
    sane⟩
  · change _ ∈ positions (chain status oi units least gain) (key 12)
    rw [g.one]
    exact List.mem_cons_self
  · rw [g.leg.2.2.1]
    decide

theorem portfolio_data : ((chain status oi units least gain).acctOrEmpty (key 12)).data = (portfolio gain).data := by
  have h : (key 11 == key 12) = false := by decide
  simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, portfolio, h, beq_self_eq_true]

theorem market_data : ((chain status oi units least gain).acctOrEmpty (key 11)).data = (market status oi units least gain).data := by
  simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, beq_self_eq_true]

local macro "fast!" : tactic => `(tactic| (
  simp only [SumsExact, sumOf, heldIn, positions, marketAt, market_data, portfolio_data, portfolio,
    fast]
  decide +kernel))

local macro "good!" : term => `(⟨by unfold MarketOf; decide +kernel, by unfold PortfolioOf; decide +kernel,
  by decide +kernel, by decide +kernel, by fast!, by fast!, by fast!, by fast!, by fast!, by fast!,
  by unfold Limits; decide +kernel,
  by unfold owedBy MarketOf PortfolioOf tokens; decide +kernel,
  by unfold AgaveTxBounds; decide +kernel⟩)

/-- 2 units stand for 1 contract, so 1 unit is worth none. -/
theorem dead : Good STATUS_ACTIVE 1 2 0 0 := good!
/-- 3 free and 5 locked are less than three fifths of 20. -/
theorem low : Good STATUS_ACTIVE 2 2 20 0 := good!
theorem ends : Good STATUS_WINDDOWN 1 1 0 0 := good!
theorem endsWithGain : Good STATUS_WINDDOWN 1 1 0 7 := good!

theorem low_allowed : let l := positionIn ((chain STATUS_ACTIVE 2 2 20 0).acctOrEmpty (key 12)).data 0
    UnderFloor low.call l ∧ Young (chain STATUS_ACTIVE 2 2 20 0) (marketAt (chain STATUS_ACTIVE 2 2 20 0) (key 11)) ∧
      BothSidesLive low.call l := by
  refine ⟨?_, ?_, ?_⟩
  · unfold UnderFloor
    decide +kernel
  · unfold Young
    decide +kernel
  · unfold BothSidesLive CutTooFar
    decide +kernel

/-- The long side loses the contracts of the position. -/
theorem Good.fewer (g : Good status oi units least gain) (done : g.call.Happened) :
    g.call.m'.oiLong.toNat + contracts (positionIn ((chain status oi units least gain).acctOrEmpty (key 12)).data 0)
      (marketAt (chain status oi units least gain) (key 11)) = g.call.m.oiLong.toNat := by
  obtain ⟨⟨l, closed, -, -, -, sides⟩, -⟩ := closesOnePosition _ done
  have hl : l ∈ positions (chain status oi units least gain) (key 12) := closed.2.2.1
  rw [g.one] at hl
  obtain rfl := List.mem_singleton.mp hl
  have long := g.leg.2.2.1
  rw [ite_eq_left long] at sides
  exact sides.1

/-- Sentence 7. -/
theorem examples : Audit.ClearPosition.Examples := by
  have deadDone := dead.happened (.inr ⟨by decide +kernel, .inl (by decide +kernel)⟩)
  have lowDone := low.happened (.inr ⟨by decide +kernel, .inr low_allowed⟩)
  refine ⟨⟨dead.call, deadDone, rfl, by decide +kernel, ?_⟩, ⟨low.call, lowDone, rfl, by decide +kernel, ?_⟩,
    ⟨endsWithGain.call, endsWithGain.happened (.inl (by decide +kernel)), rfl, by decide +kernel, ?_⟩,
    ⟨ends.call, ends.happened (.inl (by decide +kernel)), rfl, by decide +kernel, ?_⟩⟩
  · have h := dead.fewer deadDone
    rw [show contracts _ _ = 0 by decide +kernel, Nat.add_zero] at h
    exact UInt64.toNat_inj.mp h
  · have h := low.fewer lowDone
    rw [show contracts _ _ = 1 by decide +kernel] at h
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  · obtain ⟨⟨l, closed, money, -⟩, -⟩ := closesOnePosition _ (endsWithGain.happened (.inl (by decide +kernel)))
    have hl : l ∈ positions (chain STATUS_WINDDOWN 1 1 0 7) (key 12) := closed.2.2.1
    rw [endsWithGain.one] at hl
    have gain : 0 < l.posPnl := by
      rw [List.mem_singleton.mp hl]
      decide +kernel
    exact List.ne_nil_of_mem ((money.2.2 _).mpr (.inr ⟨rfl, gain⟩))
  · obtain ⟨⟨l, closed, money, -⟩, -⟩ := closesOnePosition _ (ends.happened (.inl (by decide +kernel)))
    have hl : l ∈ positions (chain STATUS_WINDDOWN 1 1 0 0) (key 12) := closed.2.2.1
    rw [ends.one] at hl
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
    rcases (money.2.2 x).mp hx with ⟨old, other⟩ | ⟨-, gain⟩
    · have old : x ∈ positions (chain STATUS_WINDDOWN 1 1 0 0) (key 12) := old
      rw [ends.one] at old
      rw [List.mem_singleton.mp old, List.mem_singleton.mp hl] at other
      exact other rfl
    · rw [List.mem_singleton.mp hl] at gain
      exact absurd gain (by decide +kernel)

end Percolator.Core.Proofs.ClearPosition.Examples
