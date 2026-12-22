import Percolator.Matchers.Proofs.CertBytes.WholeInsns0
import Percolator.Matchers.Proofs.CertBytes.WholeInsns1
import Percolator.Matchers.Proofs.CertBytes.WholeInsns2
import Percolator.Matchers.Proofs.CertBytes.WholeInsns3

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.SBPF

def wholeInsnsList : List Insn := insnChunk_0 ++ insnChunk_1 ++ insnChunk_2 ++ insnChunk_3 ++ insnChunk_4 ++
  insnChunk_5 ++ insnChunk_6 ++ insnChunk_7 ++ insnChunk_8 ++ insnChunk_9

def wholeInsns : Array Insn := wholeInsnsList.toArray

end Percolator.Matchers.Proofs.CertBytes
