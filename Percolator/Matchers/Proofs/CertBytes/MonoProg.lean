import Percolator.Matchers.Proofs.CertBytes.MonoProg0
import Percolator.Matchers.Proofs.CertBytes.MonoProg1
import LeanSVM.Compiler.LowerSemantics

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics

def monoProg : MonoProgram :=
  { entry := `Percolator.Matcher.entrypoint, decls := [monoDecl_0, monoDecl_1, monoDecl_2, monoDecl_3, monoDecl_4,
    monoDecl_5, monoDecl_6, monoDecl_7, monoDecl_8, monoDecl_9, monoDecl_10, monoDecl_11, monoDecl_12, monoDecl_13,
    monoDecl_14, monoDecl_15, monoDecl_16, monoDecl_17] }

def monoRodata : MonoRodata := []

end Percolator.Matchers.Proofs.CertBytes
