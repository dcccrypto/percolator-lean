import Percolator.Matchers.Proofs.CertBytes.MachSpecs0
import Percolator.Matchers.Proofs.CertBytes.MachSpecs1
import Percolator.Matchers.Proofs.CertBytes.MachSpecs2
import Percolator.Matchers.Proofs.CertBytes.WholeInsns
import LeanSVM.Compiler.MachineReplay

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.CertifiedEmission LeanSVM.Compiler.MachineReplay
open LeanSVM.Compiler.MachineReplayFast LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.ProgramRefinement

def checkFastPre (s : FuncCertSpec) (prog : Program) (whole codeLit : Array LeanSVM.SBPF.Insn)
    (offset : Nat) : Bool :=
  let ls := s.locs.reverse
  blocksLookupEquiv s.func.blocks.toList s.orderedBlocks.toList &&
  listNoDup (s.orderedBlocks.toList.map (·.id)) &&
  blocksLookupEquiv s.func.blocks.toList s.func.blocks.toList &&
  validateFuncRefinementFullL prog.helpers.toList s.func s.orderedBlocks s.totalStackBytes
    ls s.inCert s.outCert &&
  (if s.func.isEntry then checkEntryPrologueL s.func codeLit ls
   else checkHelperPrologueL s.func s.totalStackBytes codeLit ls) &&
  checkParametersL s.func s.totalStackBytes ls &&
  checkPlaced whole codeLit offset &&
  checkLabels whole codeLit offset &&
  s.func.blocks.toList.all (fun b => s.orderedBlocks.toList.any (fun b' => decide (b = b')))

theorem checkFast_of_parts (s : FuncCertSpec) (prog : Program) (whole : Array LeanSVM.SBPF.Insn)
    (func : Func) (offset : Nat) (codeLit : Array LeanSVM.SBPF.Insn)
    (hFunc : func = s.func)
    (hCode : s.codeL = codeLit)
    (hPre : checkFastPre s prog whole codeLit offset = true)
    (hBlks : s.orderedBlocks.toList.all
      (checkBlockReplayFast prog whole s.func s.orderedBlocks s.totalStackBytes
        s.inCert s.outCert s.locs.reverse codeLit true true offset) = true) :
    s.checkFast prog whole func offset = true := by
  subst hFunc
  unfold checkFastPre at hPre
  simp only [Bool.and_eq_true] at hPre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hBEq, hNoDup⟩, hSelf⟩, hRef⟩, hProl⟩, hPar⟩, hPl⟩, hLbl⟩, hIn⟩ := hPre
  unfold FuncCertSpec.checkFast checkFunctionReplayFast
  dsimp only
  have hGen : generateFuncCodeL s.func s.orderedBlocks s.locs.reverse = codeLit := hCode
  rw [hGen, hBEq, hNoDup]
  simp only [decide_true, Bool.true_and, hSelf, hRef, hProl, hPar, hPl, hLbl, hIn, hBlks]

theorem list_all_split_2 {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, h1, h2]
  rfl

theorem list_all_split_4 {α : Type} (p : α → Bool) (xs : List α) (k1 k2 k3 : Nat)
    (h1 : (xs.take k1).all p = true)
    (h2 : ((xs.drop k1).take k2).all p = true)
    (h3 : (((xs.drop k1).drop k2).take k3).all p = true)
    (h4 : (((xs.drop k1).drop k2).drop k3).all p = true) :
    xs.all p = true :=
  list_all_split_2 p xs k1 h1
    (list_all_split_2 p (xs.drop k1) k2 h2
      (list_all_split_2 p ((xs.drop k1).drop k2) k3 h3 h4))

end Percolator.Matchers.Proofs.CertBytes
