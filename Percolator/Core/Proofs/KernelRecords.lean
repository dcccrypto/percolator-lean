import Percolator.Core.Audit.Trade
import Percolator.Core.Proofs.KernelRead
import Percolator.Core.Proofs.Words

/-!
# The records of the pages, read in a way the kernel can run

For concrete examples only. `kernel_facts [defs]` proves a statement about a given chain by computing it. It unfolds the
words of the pages down to the bytes, and `defs` besides, and reads each word in one pass (`KernelRead`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.KernelRecords
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Proofs Percolator.Core.Proofs.KernelRead

/-- `Rec.Market.readBytes`, with `KernelRead`. -/
def marketFast : { f : ByteArray → Rec.Market // ∀ d, Rec.Market.readBytes d = f d } := by
  refine ⟨?f, fun d => ?is⟩
  case is =>
    simp only [Rec.Market.readBytes, byteArrayReadU16, read_byte, read_word, read_pubkey]
    exact rfl

def portfolioFast : { f : ByteArray → Rec.Portfolio // ∀ d, Rec.Portfolio.readBytes d = f d } := by
  refine ⟨?f, fun d => ?is⟩
  case is =>
    simp only [Rec.Portfolio.readBytes, read_half, read_word, read_pubkey]
    exact rfl

def legFast : { f : ByteArray → Nat → Rec.Leg // ∀ d j, positionIn d j = f d j } := by
  refine ⟨?f, fun d j => (Words.positionIn_eq d j).trans ?is⟩
  case is =>
    simp only [Words.legFrom, byteArrayReadU16, read_byte, read_half, read_word, read_pubkey]
    exact rfl

theorem legs_fast : positionIn = legFast.1 := funext fun d => funext (legFast.2 d)

/-- A portfolio has exactly its initial margins in cash, and unpaid gains besides. -/
def exactFast : { f : Chain → Pubkey → Bool //
    ∀ c p, decide (TradeText.cash c p = TradeText.initialMargins c p ∧ TradeText.cash c p < TradeText.equity c p) =
      f c p } := by
  refine ⟨?f, fun c p => ?is⟩
  case is =>
    simp only [TradeText.cash, TradeText.equity, TradeText.initialMargins, portfolioAt, marketAt, Positions.positions, portfolioFast.2,
      legs_fast, marketFast.2]
    exact rfl

syntax "kernel_facts" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| kernel_facts) => `(tactic| kernel_facts [])
  | `(tactic| kernel_facts [$defs,*]) => do
    let own ← defs.getElems.mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
    `(tactic| (
      simp only [marketAt, portfolioAt, Positions.positions, Positions.heldIn, MarketOf, PortfolioOf,
        SumsExact, sumOf, marketFast.2, portfolioFast.2, legs_fast, read_byte, read_half, read_word, $own,*]
      decide +kernel))

end Percolator.Core.Proofs.KernelRecords
