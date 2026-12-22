import Percolator.Matchers.Proofs.CertBytes.OptProg0

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler

def optProg : Program :=
  { entry := optEntry, helpers := #[optHelper_0, optHelper_1, optHelper_2, optHelper_3, optHelper_4, optHelper_5,
    optHelper_6, optHelper_7, optHelper_8, optHelper_9, optHelper_10, optHelper_11], rodata := ByteArray.mk #[],
    rodataTables := #[] }

end Percolator.Matchers.Proofs.CertBytes
