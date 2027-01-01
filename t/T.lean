/-! small -/
set_option autoImplicit false
namespace T
def f (n : Nat) : Nat := n + 1
theorem a (n : Nat) : f n = n + 1 := rfl
private theorem b (n : Nat) (h : 3 < n) : 2 < f n := by
  unfold f
  omega
theorem c : ∀ n : Nat, 3 < n → 2 < f n + 0
  | n, h => b n h
theorem hard (x y : Nat) (h : x * y = 7) : y * x = 7 := by rw [Nat.mul_comm]; exact h
end T
