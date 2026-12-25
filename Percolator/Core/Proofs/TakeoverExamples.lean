import Percolator.Core.Proofs.TakeoverExampleCredit
import Percolator.Core.Proofs.TakeoverExamplePieces
import Percolator.Core.Proofs.TakeoverExampleFloor
import Percolator.Core.Proofs.TakeoverExampleFull

/-! # Takeover: the sentences are about something (`PromisesNV` of the page) -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExamples
open Percolator Percolator.Core.Audit Percolator.Core.Audit.TakeoverText Percolator.Core.Proofs.TakeoverExample

theorem _root_.Percolator.Core.Audit.TakeoverText.promisesNV : PromisesNV := by
  obtain ⟨piece, two⟩ := Pieces.examples
  obtain ⟨r, happened, all, left, full, alone⟩ := Credit.example_
  obtain ⟨whole, floor, second⟩ := Floor.examples
  obtain ⟨happened', flat, ready, distinct, backed⟩ := whole
  have money : 0 < tokens Floor.call_.c (key 40) := by decide +kernel
  exact ⟨piece, ⟨r, happened, all, left, full⟩, ⟨_, happened', flat, ready, distinct, _, money, backed⟩, floor,
    ⟨r, happened, alone⟩, second, two, Full.refused⟩

end Percolator.Core.Proofs.TakeoverExamples

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Audit.TakeoverText."
