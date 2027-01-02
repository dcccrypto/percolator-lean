set_option autoImplicit false
namespace Percolator.Bank
structure Pool where
  oldAge : Nat
  feeBps : Nat
  cash : Nat
def Open (p : Pool) : Prop := p.oldAge = 0 ∧ p.feeBps < 100 ∧ 5 ≤ p.cash
def Ready (p : Pool) : Prop := p.cash = 7 ∧ p.feeBps = 1 ∧ p.oldAge = 2
theorem open_mono (p : Pool) (h : Open p) : Open { p with cash := p.cash + 1 } := ⟨h.1, h.2.1, Nat.le_succ_of_le h.2.2⟩
end Percolator.Bank
