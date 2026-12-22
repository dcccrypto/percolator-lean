import Percolator.Matchers.Proofs.CertBytes.MachCheck3a

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

theorem hBlkH7_2 : ((helperCertSpec_7.orderedBlocks.toList.drop 18).take 18).all pH7 = true := by
  decide +kernel

end Percolator.Matchers.Proofs.CertBytes
