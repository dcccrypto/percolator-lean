import Percolator.Bank.Impl.Gate
namespace Percolator.Bank
theorem ready_cash (p : Pool) (h : Ready p) : p.cash = 7 := by
  obtain ⟨cash, fee, age⟩ := h
  exact cash

theorem ready_fee (p : Pool) (h : Ready p) : p.feeBps = 1 := by
  obtain ⟨cash, fee, age⟩ := h
  exact fee

/-- a statement with a name that goes -/
theorem age_zero (p : Pool) (h : Open p) : p.oldAge = 0 := by
  obtain ⟨age, _, _⟩ := h
  exact age

/-- the fee stays under one percent: a change of the bound must stay red -/
theorem fee_small (p : Pool) (h : Open p) (_ha : p.oldAge = 0) : p.feeBps < 100 := by
  obtain ⟨_, fee, _⟩ := h
  exact fee

theorem needs_thought (p : Pool) (h : Open p) : p.cash ≠ 4 ∧ p.feeBps ≠ 100 := by
  obtain ⟨_, fee, cash⟩ := h
  constructor
  · exact Nat.ne_of_gt cash
  · exact Nat.ne_of_lt fee
end Percolator.Bank
