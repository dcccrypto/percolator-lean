import Percolator.Matchers.Proofs.CertBytes.RawProg0
import Percolator.Matchers.Proofs.CertBytes.RawProg1

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler

def rawProg : Program :=
  { entry := rawEntry, helpers := #[rawHelper_0, rawHelper_1, rawHelper_2, rawHelper_3, rawHelper_4, rawHelper_5,
    rawHelper_6, rawHelper_7, rawHelper_8, rawHelper_9, rawHelper_10, rawHelper_11], rodata := ByteArray.mk #[],
    rodataTables := #[] }

end Percolator.Matchers.Proofs.CertBytes
