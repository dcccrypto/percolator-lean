import Percolator.Core.Impl.Portfolio
import Percolator.Core.Proofs.TradeManyWorks

/-! # An example in numbers of what a trade over two markets needs

The trader has 10 dollars free and holds 1000 contracts in A and 1000 in B, bought at 1 dollar. For each position 50
dollars are locked, 5% of its value. Nothing changed in A, and the price of B fell. One call closes both positions. -/
namespace Percolator.Core.Proofs.TradeBatch.Example

open LeanSVM.Verify.Query Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradePurse

def dollars (n : UInt64) : UInt64 := n * 1000000

/-- A market in which the price fell so far that 1000 contracts lost `n` dollars. -/
def fell (n : UInt64) : Book :=
  ⟨⟨1000000000000 - n * 10000000, dollars 1000, dollars 1000⟩, ⟨1000000000000, dollars 1000, dollars 1000⟩,
    ⟨dollars 1000, 0, 0, 0⟩, 2, 0, 0⟩
def terms : Impl.TradeStep.Terms := ⟨⟨1000000, 1000, 500, 0, 0, true⟩, 0, 10000000000000, 100, false⟩
def held (long short : UInt64) : Position :=
  ⟨dollars long, dollars short, 1000000000000, 0, dollars 50, dollars 100, dollars 50⟩
/-- The trader sells 1000 contracts at the mark. The LP is short and buys them. -/
def close (n : UInt64) : Offer := ⟨terms, ⟨dollars 1000, 0⟩, fell n, false, held 1000 0, held 0 1000⟩
def purse (free : UInt64) : Purse := ⟨dollars free, dollars 100, dollars 100, dollars 200, ⟨0, 0, 0, 0, false⟩⟩

/-- A loss of 55 is paid: 50 come from the lock and 5 from the free money. All that `trade_works` asks for holds. -/
theorem small_loss : ∃ r, (whole false false 0 0 (purse 10) (purse 1000) [close 0, close 55]).eval = .ok r := by
  refine trade_works (by decide) ?_ ?_ ?_ (by decide) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_,
        ⟨by decide, by decide, by decide, by decide⟩⟩
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        .inl (by decide)⟩
  · exact ⟨by decide, by decide, rfl, by decide, by decide⟩
  · exact ⟨by decide, by decide, rfl, by decide, by decide⟩

/-- A market without positions, and an order that opens 100 contracts there, 1% above the mark. -/
def opening : Offer :=
  ⟨terms, ⟨dollars 100, 1010000⟩, ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩, true, ⟨0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Two newcomers with 100 dollars each open positions in two markets with one call. -/
theorem both_open : ∃ r, (whole true true 0 0 ⟨dollars 100, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩
    ⟨dollars 100, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ [opening, opening]).eval = .ok r := by
  refine trade_works (by decide) ?_ ?_ ?_ (by decide) (by decide) (by decide)
  · intro f hf
    obtain rfl : f = opening := by simpa using hf
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_,
      ⟨by decide, by decide, by decide, by decide⟩⟩
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      .inr fun oi h => ?_⟩
    simp only [opening, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide
  · exact ⟨by decide, by decide, rfl, by decide, by decide⟩
  · exact ⟨by decide, by decide, rfl, by decide, by decide⟩

/-- A market that owes this trader a gain of 100 dollars and has `cash` to pay it. -/
def owes (cash : UInt64) : Book := { fell 0 with pool := ⟨dollars cash, 0, dollars 100, 0⟩ }
/-- With 10 dollars free and 50 locked he buys 100 contracts more. All 1100 then need 110 dollars of initial margin. -/
def more (cash : UInt64) : Offer :=
  ⟨terms, ⟨dollars 100, 0⟩, owes cash, true, { held 1000 0 with unpaid := dollars 100 }, held 0 1000⟩
def holder : Purse := ⟨dollars 10, dollars 50, dollars 50, dollars 100, ⟨0, 0, 0, 0, false⟩⟩

/-- An unpaid gain opens nothing. The market has 99 of the 100 dollars, so it pays him nothing now, and the order is
refused: only 60 dollars are his. -/
theorem gain_opens_nothing :
    (whole true true 0 0 holder (purse 1000) [more 99]).eval = .error PErr.insufficientMargin := by
  rfl

/-- With 60 dollars free and 50 locked, all 110 paid, the same order works, although the market has nothing for him. -/
theorem paid_money_opens :
    ∃ r, (whole true true 0 0 { holder with free := dollars 60 } (purse 1000) [more 0]).eval = .ok r := by
  refine trade_works (by decide) ?_ ?_ ?_ (by decide) (by decide) (by decide)
  · intro f hf
    obtain rfl : f = more 0 := by simpa using hf
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_,
      ⟨by decide, by decide, by decide, by decide⟩⟩
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      .inr fun oi h => ?_⟩
    simp only [more, owes, fell, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide
  · exact ⟨by decide, by decide, rfl, by decide, by decide⟩
  · exact ⟨by decide, by decide, rfl, by decide, by decide⟩

/-- A trader who only reduces: they sell 100 of 1000 contracts at `price`, which is below the mark. -/
def reduce (price : UInt64) : Offer := ⟨terms, ⟨dollars 100, price⟩, fell 0, false, held 1000 0, held 0 1000⟩
/-- All locks are full, but 6 dollars free are far less than the initial margins need. -/
def short : Purse := ⟨dollars 6, dollars 100, dollars 100, dollars 200, ⟨0, 0, 0, 0, false⟩⟩

/-- 5% below the mark is inside the band. The sale costs 5 dollars, and maintenance margins are enough. -/
theorem out_inside_the_band : ∃ r, (whole true false 0 0 short (purse 1000) [reduce 950000]).eval = .ok r := by
  refine trade_works (by decide) ?_ ?_ ?_ (by decide) (by decide) (by decide)
  · intro f hf
    obtain rfl : f = reduce 950000 := by simpa using hf
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_,
      ⟨by decide, by decide, by decide, by decide⟩⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      .inl (by decide)⟩
  · exact ⟨by decide, by decide, rfl, by decide, by decide⟩
  · exact ⟨by decide, by decide, rfl, by decide, by decide⟩

/-- One step outside the band the same sale asks for the initial margins, and is refused. -/
theorem out_outside_the_band :
    (whole true false 0 0 short (purse 1000) [reduce 949999]).eval = .error PErr.insufficientMargin := by
  rfl

/-- A loss of 80 is refused, although closing A frees 50: the lock of one market does not help in another. -/
theorem large_loss :
    (whole false false 0 0 (purse 10) (purse 1000) [close 0, close 80]).eval = .error PErr.insufficientMargin := by
  rfl

/-- The same positions in a refresh. -/
def position (n : UInt64) : Impl.Portfolio.Position :=
  ⟨terms.toTerms, (fell n).long, (fell n).pool, ⟨0, 0, 0, 0, false⟩,
    ⟨dollars 50, dollars 1000, 1000000000000, 0, 0, 0⟩, 0⟩

/-- Two calls do not help either. A trade in A alone needs B up to date, and the refresh is refused too. -/
theorem no_refresh :
    (Impl.Portfolio.refreshAll (dollars 10) [position 0, position 80]).eval = .error PErr.insufficientMargin := by
  rfl

end Percolator.Core.Proofs.TradeBatch.Example
