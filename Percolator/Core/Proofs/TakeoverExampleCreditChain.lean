import Percolator.Core.Proofs.TakeoverExample

/-! The accounts of the example where the taker has an unpaid gain, and what is always true there. -/

set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Credit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords


def accounts : List ChainAcct :=
  [dex,
    portfolio 20 30 0 40000000 50000000 100000000 (leg SIDE_LONG 1 11 10000000 0 50000000 100000000 40000000),
    portfolio 21 31 35000000 0 0 0 (leg SIDE_FLAT 3 13 0 20000000 0 0 0),
    portfolio 22 32 100000000 50000000 50000000 100000000
      (leg SIDE_SHORT 1 11 10000000 0 50000000 100000000 50000000),
    market 11 1 10000000 10000000 2 0 0, market 13 3 0 0 1 10000000 20000000]

abbrev chain : Chain := chainOf accounts
def passed : List Pubkey := [key 11, key 13]
def asked : UInt64 := 100000000

theorem isMarket : ∀ a ∈ accounts, MarketOf chain (key 1) (key 10) a.key → a.key ∈ passed := by
  kernel_facts
theorem isPortfolio : ∀ a ∈ accounts, PortfolioOf chain (key 1) (key 10) a.key → a.key ∈ portfolios := by
  kernel_facts
theorem sums : ∀ k ∈ passed, let m := marketAt chain k
    heldIn chain portfolios k (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn chain portfolios k (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn chain portfolios k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn chain portfolios k (fun p => if p.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  kernel_facts
theorem totals : ∀ p ∈ portfolios, SumsExact (chain.acctOrEmpty p).data := by
  kernel_facts
theorem free : ∀ p ∈ portfolios, ∀ j < 8, (positionIn (chain.acctOrEmpty p).data j).active = 0 →
    positionIn (chain.acctOrEmpty p).data j = noPosition := by
  kernel_facts
theorem once : ∀ p ∈ portfolios, ((positions chain p).map (·.marketId)).Nodup := by
  kernel_facts
theorem real : ∀ p ∈ portfolios, ∀ q ∈ positions chain p,
    MarketOf chain (key 1) (key 10) q.market ∧ q.marketId = (marketAt chain q.market).marketId ∧
    (q.side ≠ SIDE_FLAT ∨ 0 < q.posPnl) ∧ (q.side = SIDE_FLAT ∨ q.side = SIDE_LONG ∨ q.side = SIDE_SHORT) ∧
    (q.side = SIDE_FLAT ↔ q.rawBasis = 0) ∧
    (q.side ≠ SIDE_FLAT → (marketAt chain q.market).status ≠ STATUS_RESOLVED) ∧
    q.cachedMm.toNat ≤ 2 ^ 57 ∧ q.cachedIm.toNat ≤ 2 ^ 57 := by
  kernel_facts
theorem limits : ∀ k ∈ passed, Limits (marketAt chain k) := by
  kernel_facts [Limits]
theorem held : ∀ k ∈ passed ++ portfolios ++ [key 10], (chain.acctOrEmpty k).lamports ≠ 0 := by
  decide +kernel
theorem sane : Sane chain (key 1) (key 10) :=
  Fine.sane (l := accounts) (markets := passed) ⟨isMarket, isPortfolio, sums, totals, free, once, real, limits, held⟩

theorem fits : AgaveTxBounds chain (metas passed) signers (data asked passed) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

end Percolator.Core.Proofs.TakeoverExample.Credit
