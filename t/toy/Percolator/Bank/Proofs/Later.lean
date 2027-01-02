import Percolator.Bank.Proofs.Gate
namespace Percolator.Bank
/-- a name that stands with its type keeps its fact -/
theorem make (p : Pool) (a : p.cash = 7) (b : p.feeBps = 1) (c : p.oldAge = 2) : Ready p := by
  have cash : p.cash = 7 := a
  have fee : p.feeBps = 1 := b
  have age : p.oldAge = 2 := c
  exact ⟨cash, fee, age⟩
theorem ready_both (p : Pool) (h : Ready p) : p.cash = 7 ∧ p.feeBps = 1 := ⟨ready_cash p h, ready_fee p h⟩
end Percolator.Bank
