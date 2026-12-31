import Percolator.Reward.Audit.Program
import Percolator.Reward.Proofs.HistoryStep

/-! # The reward program accepts only its six instructions -/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.Program
open LeanSVM LeanSVM.Verify

theorem onlyListed : Percolator.Reward.Audit.Program.OnlyListed := by
  intro c c' ms sg ix pid bounds ran
  obtain ⟨st, post, same, -, -, ok, -⟩ := ran
  obtain ⟨long, op⟩ := Percolator.Reward.Proofs.History.opcode_of_ok bounds same ok
  refine ⟨long, ?_⟩
  simp only [Percolator.Reward.Audit.Program.opcodes, List.mem_cons, List.not_mem_nil, or_false]
  exact op

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Program."

end Percolator.Reward.Proofs.Program
