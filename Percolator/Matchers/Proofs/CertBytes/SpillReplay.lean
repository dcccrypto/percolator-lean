import Percolator.Matchers.Proofs.CertBytes.OptProg
import Percolator.Matchers.Proofs.CertBytes.LowerReplay
import Percolator.Matchers.Proofs.CertBytes.MachReplay
import Percolator.Matchers.Proofs.CertBytes.SpillCert0
import Percolator.Matchers.Proofs.CertBytes.SpillCert1
import Percolator.Matchers.Proofs.CertBytes.SpillCert2
import Percolator.Matchers.Proofs.CertBytes.SpillCert3
import Percolator.Matchers.Proofs.CertBytes.SpillCert4
import Percolator.Matchers.Proofs.CertBytes.SpillCert5
import LeanSVM.Compiler.SpillReachability

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.SpillReachability
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.ExecutionContract

def spillCert : SpillProgCert :=
  { entry := spillEntry,
    helpers :=
      [spillHelper_0, spillHelper_1, spillHelper_2, spillHelper_3, spillHelper_4, spillHelper_5,
       spillHelper_6, spillHelper_7, spillHelper_8, spillHelper_9, spillHelper_10, spillHelper_11],
    frameLo := 8589934592,
    useAccWalk := true }

theorem hFrameLayout : checkFrameLayout cursorBundle.frame optProg = true := by
  decide +kernel

theorem hCertFrames :
    checkCertFrames cursorBundle.frame entryCertSpec.toFuncCert (helperCertSpecs.map (·.toFuncCert)) = true := by
  decide +kernel

theorem hSpillProgFrame :
    checkSpillProgFrame cursorBundle.frame entryCertSpec.toFuncCert (helperCertSpecs.map (·.toFuncCert))
      (sbpfInitStackSp.toNat : Int) spillCert optProg = true := by
  decide +kernel

end Percolator.Matchers.Proofs.CertBytes
