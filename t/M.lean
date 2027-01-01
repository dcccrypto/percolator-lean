set_option autoImplicit false
namespace T
structure R where
  a : Nat
  b : Nat
  c : Nat
theorem good (x : Nat) : x + 0 = x := rfl
theorem bad (r : R) (h : r.a = 1 ∧ r.b = 2 ∧ r.c = 3) : r.c = 3 := by
  obtain ⟨_, hc⟩ := h
  exact hc
theorem later (r : R) (h : r.a = 1 ∧ r.b = 2 ∧ r.c = 3) : r.c + 0 = 3 := bad r h
end T
