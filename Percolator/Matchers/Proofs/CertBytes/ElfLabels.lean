import Percolator.Matchers.Proofs.CertBytes.ElfLabels0
import Percolator.Matchers.Proofs.CertBytes.ElfLabels1

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.ElfReplay

private def lbl01 := LabelTableWitness.compose lblW_0 lblW_1 rfl rfl
private def lbl02 := LabelTableWitness.compose lbl01 lblW_2 rfl rfl
private def lbl03 := LabelTableWitness.compose lbl02 lblW_3 rfl rfl
private def lbl04 := LabelTableWitness.compose lbl03 lblW_4 rfl rfl
private def lbl05 := LabelTableWitness.compose lbl04 lblW_5 rfl rfl
private def lbl06 := LabelTableWitness.compose lbl05 lblW_6 rfl rfl
private def lbl07 := LabelTableWitness.compose lbl06 lblW_7 rfl rfl
private def lbl08 := LabelTableWitness.compose lbl07 lblW_8 rfl rfl

def labelWitness : LabelTableWitness :=
  LabelTableWitness.compose lbl08 lblW_9 rfl rfl

end Percolator.Matchers.Proofs.CertBytes
