import Percolator.Matchers.Proofs.CertBytes.LowerTables

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

theorem hLower_fn8 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_8_" || lPredLit n) = true := by
  decide +kernel
theorem hLower_fn9 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_10_" || lPredLit n) = true := by
  decide +kernel
theorem hLower_fn10 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_11_" || lPredLit n) = true := by
  decide +kernel
theorem hLower_fn11 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_9_" || lPredLit n) = true := by
  decide +kernel

end Percolator.Matchers.Proofs.CertBytes
