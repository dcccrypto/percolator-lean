import Percolator.Matchers.Proofs.CertBytes.OptProg
import Percolator.Matchers.Proofs.CertBytes.ElfText0
import Percolator.Matchers.Proofs.CertBytes.ElfText1
import Percolator.Matchers.Proofs.CertBytes.ElfText2
import Percolator.Matchers.Proofs.CertBytes.ElfText3
import Percolator.Matchers.Proofs.CertBytes.ElfText4
import LeanSVM.Compiler.ElfReplay

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.ElfReplay

private def txt01 := TextChunkWitness.compose txtGrp_0 txtGrp_1 rfl
private def txt02 := TextChunkWitness.compose txt01 txtGrp_2 rfl
private def txt03 := TextChunkWitness.compose txt02 txtGrp_3 rfl

def textWitness : TextChunkWitness labelWitness.finalLabels 0 0 :=
  TextChunkWitness.compose txt03 txtGrp_4 rfl

def elfBytes : ByteArray :=
  elfHeaderPrefix optProg.rodata textWitness.bytes.size ++ textWitness.bytes ++
    elfSectionSuffix optProg.rodata textWitness.bytes.size

private theorem hLblInsns : labelWitness.insns = wholeInsns.toList := by decide +kernel
private theorem hTxtInsns : textWitness.insns = wholeInsns.toList := by decide +kernel

def elfReplay : ElfReplay wholeInsns optProg.rodata elfBytes :=
  ⟨labelWitness, textWitness, rfl, rfl, hLblInsns, rfl, hTxtInsns, rfl⟩

private theorem hRb1 : 0 < elfReplay.textChunk.bytes.size := by decide +kernel
private theorem hRb2 : elfReplay.textChunk.bytes.size % 8 = 0 := by decide +kernel
private theorem hRb3 : optProg.rodata.size + elfReplay.textChunk.bytes.size + 512 < 2 ^ 64 := by
  decide +kernel

theorem hReadback :
    LeanSVM.Compiler.verifyCertifiedElfBytes elfBytes elfReplay.textChunk.bytes optProg.rodata =
      .ok () :=
  elfReplay.readback_universal hRb1 hRb2 hRb3

end Percolator.Matchers.Proofs.CertBytes
