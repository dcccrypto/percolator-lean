import Percolator.Matchers.Proofs.CertBytes.LowerTables

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

theorem hLower_fn4 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_7_" || lPredLit n) = true := by
  decide +kernel
theorem hLower_fn5 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_6_" || lPredLit n) = true := by
  decide +kernel
theorem hLower_fn6 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_4_" || lPredLit n) = true := by
  decide +kernel

end Percolator.Matchers.Proofs.CertBytes
