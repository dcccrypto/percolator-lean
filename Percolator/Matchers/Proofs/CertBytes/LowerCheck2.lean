import Percolator.Matchers.Proofs.CertBytes.LowerTables

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

theorem hLower_fn7 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_2_" || lPredLit n) = true := by
  decide +kernel

end Percolator.Matchers.Proofs.CertBytes
