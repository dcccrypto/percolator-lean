/-- a slow step first, then two branches -/
theorem slow (a b c : Nat) (h : a = 1 ∧ b = 2 ∧ c = 3) (k : a < 5) : (b = 2 ∧ a = 1) ∧ (c = 3 ∧ b = 2) := by
  have big : (List.range 3000).length = 3000 := by simp
  have slow_ : ∀ x : Fin 200, ∀ y : Fin 12, x.val + y.val = y.val + x.val := by decide +revert
  obtain ⟨x, y, z⟩ := h
  constructor
  · exact ⟨x, y⟩
  · exact ⟨y, z⟩
