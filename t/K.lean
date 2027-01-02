/-- a slow step first, then two branches -/
theorem slow (a b c : Nat) (h : a = 1 ∧ b = 2 ∧ c = 3) (k : a < 5) : (b = 2 ∧ a = 1) ∧ (c = 3 ∧ b = 2) := by
  have big : (List.range 30).length = 30 := by simp
  iterate 300 (have : a + b + 3 * c = 3 * c + b + a := by omega)
  obtain ⟨x, y, z⟩ := h
  constructor
  · exact ⟨x, y⟩
  · exact ⟨y, z⟩
