import Percolator.Matchers.Proofs.CertBytes.MonoProg
import LeanSVM.Compiler.LowerCertificate

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate

def subCode : MonoCode → List Nat → MonoCode
  | c, [] => c
  | .letBind _ _ body, 0 :: ps => subCode body ps
  | .jp _ _ jb _, 0 :: ps => subCode jb ps
  | .jp _ _ _ body, 1 :: ps => subCode body ps
  | .cases _ alts _, (k + 1) :: ps =>
    match alts[k]? with | some (_, _, b) => subCode b ps | none => .unreach
  | .cases _ _ (some d), 0 :: ps => subCode d ps
  | _, _ => .unreach

end Percolator.Matchers.Proofs.CertBytes
