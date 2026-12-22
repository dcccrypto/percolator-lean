import Percolator.Core.Impl.Withdraw
namespace Percolator.Verify.AdlDustBoundary
open Percolator Percolator.Core.Impl
/-- The first unit of open interest taken off a side by auto-deleveraging raises a leg's maintenance margin by one atom (from 100 to 101
here): the rounding cushion starts. This holds for every leg and market with these sizes, whatever the other fields are. -/
theorem adlDust_jump_boundary {l : Leg} {m m' : Market} (hside : l.side = SIDE_LONG) (hbasis : l.rawBasis = 1_000_000)
    (hraw : m.rawBasisLong = 1_000_000) (hprice : m.markPrice = 1_000) (hmin : m.minMm = 10) (hoi : m.oiLong = 1_000_000)
    (hraw' : m'.rawBasisLong = 1_000_000) (hprice' : m'.markPrice = 1_000) (hmin' : m'.minMm = 10) (hoi' : m'.oiLong = 999_999) :
    legMarginNat l m 1_000 = 100 ∧ legMarginNat l m' 1_000 = 101 := by
  constructor <;> (simp only [legMarginNat, legEffQtyNat, legOi, legRaw, *, beq_self_eq_true, ite_true]; decide +kernel)
end Percolator.Verify.AdlDustBoundary
