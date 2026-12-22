import Percolator.Matchers.Proofs.CertBytes.ElfTextBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.ElfReplay

private abbrev sl_30 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 720).take 24
private def tb_30 : ByteArray :=
  ByteArray.mk #[
  123, 16, 40, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0,
  0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 123, 80, 40, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0,
  149, 0, 0, 0, 0, 0, 0, 0, 121, 161, 248, 255, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0, 0, 123, 16, 40, 0, 0,
  0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 161, 248, 255, 0, 0, 0, 0, 121, 160, 224,
  255, 0, 0, 0, 0, 123, 16, 40, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160,
  224, 255, 0, 0, 0, 0, 122, 0, 40, 0, 103, 0, 0, 0]
private theorem hTxt_30 : encSegEq labelWitness.finalLabels 578 sl_30 tb_30 599 = true := by
  decide +kernel
def txtSub_30 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_30, 578, 599, tb_30, encSegEq_sound hTxt_30⟩

private abbrev sl_31 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 744).take 24
private def tb_31 : ByteArray :=
  ByteArray.mk #[
  183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0, 0, 122, 0, 40, 0, 106, 0, 0,
  0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0, 0, 122, 0, 32, 0, 0, 0, 0,
  0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 123, 26, 128, 255, 0, 0, 0, 0, 123, 42, 136, 255, 0, 0,
  0, 0, 121, 168, 128, 255, 0, 0, 0, 0, 121, 136, 0, 0, 0, 0, 0, 0, 121, 161, 128, 255, 0, 0, 0, 0, 7, 1, 0, 0,
  8, 0, 0, 0, 191, 130, 0, 0, 0, 0, 0, 0, 133, 16, 0, 0, 230, 253, 255, 255, 123, 10, 160, 255, 0, 0, 0, 0, 121,
  162, 160, 255, 0, 0, 0, 0, 121, 34, 0, 0, 0, 0, 0, 0]
private theorem hTxt_31 : encSegEq labelWitness.finalLabels 599 sl_31 tb_31 620 = true := by
  decide +kernel
def txtSub_31 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_31, 599, 620, tb_31, encSegEq_sound hTxt_31⟩

private abbrev sl_32 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 768).take 24
private def tb_32 : ByteArray :=
  ByteArray.mk #[
  165, 8, 251, 1, 1, 0, 0, 0, 165, 2, 250, 1, 80, 0, 0, 0, 121, 163, 128, 255, 0, 0, 0, 0, 113, 51, 8, 0, 0, 0,
  0, 0, 85, 3, 243, 1, 255, 0, 0, 0, 121, 163, 128, 255, 0, 0, 0, 0, 113, 51, 10, 0, 0, 0, 0, 0, 21, 3, 234, 1,
  0, 0, 0, 0, 121, 160, 160, 255, 0, 0, 0, 0, 7, 0, 0, 0, 8, 0, 0, 0, 123, 10, 192, 255, 0, 0, 0, 0, 121, 163,
  192, 255, 0, 0, 0, 0, 15, 35, 0, 0, 0, 0, 0, 0, 121, 164, 128, 255, 0, 0, 0, 0, 121, 68, 48, 0, 0, 0, 0, 0,
  121, 53, 0, 0, 0, 0, 0, 0, 183, 9, 0, 0, 1, 0, 0, 0, 29, 84, 1, 0, 0, 0, 0, 0, 183, 9, 0, 0, 0, 0, 0, 0]
private theorem hTxt_32 : encSegEq labelWitness.finalLabels 620 sl_32 tb_32 639 = true := by
  decide +kernel
def txtSub_32 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_32, 620, 639, tb_32, encSegEq_sound hTxt_32⟩

private abbrev sl_33 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 792).take 24
private def tb_33 : ByteArray :=
  ByteArray.mk #[
  29, 84, 1, 0, 0, 0, 0, 0, 5, 0, 20, 0, 0, 0, 0, 0, 121, 164, 128, 255, 0, 0, 0, 0, 121, 68, 56, 0, 0, 0, 0, 0,
  121, 53, 8, 0, 0, 0, 0, 0, 29, 84, 2, 0, 0, 0, 0, 0, 183, 9, 0, 0, 0, 0, 0, 0, 5, 0, 14, 0, 0, 0, 0, 0, 121,
  164, 128, 255, 0, 0, 0, 0, 121, 68, 64, 0, 0, 0, 0, 0, 121, 53, 16, 0, 0, 0, 0, 0, 29, 84, 2, 0, 0, 0, 0, 0,
  183, 9, 0, 0, 0, 0, 0, 0, 5, 0, 8, 0, 0, 0, 0, 0, 121, 164, 128, 255, 0, 0, 0, 0, 121, 68, 72, 0, 0, 0, 0, 0,
  121, 51, 24, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0]
private theorem hTxt_33 : encSegEq labelWitness.finalLabels 639 sl_33 tb_33 657 = true := by
  decide +kernel
def txtSub_33 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_33, 639, 657, tb_33, encSegEq_sound hTxt_33⟩

private abbrev sl_34 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 816).take 24
private def tb_34 : ByteArray :=
  ByteArray.mk #[
  29, 52, 1, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 191, 3, 0, 0, 0, 0, 0, 0, 191, 57, 0, 0, 0, 0, 0, 0, 21,
  9, 194, 1, 0, 0, 0, 0, 121, 163, 128, 255, 0, 0, 0, 0, 121, 51, 88, 0, 0, 0, 0, 0, 85, 3, 185, 1, 16, 1, 0, 0,
  121, 160, 128, 255, 0, 0, 0, 0, 7, 0, 0, 0, 96, 0, 0, 0, 123, 10, 200, 255, 0, 0, 0, 0, 121, 163, 128, 255, 0,
  0, 0, 0, 97, 51, 96, 0, 0, 0, 0, 0, 85, 3, 175, 1, 77, 82, 69, 84, 121, 163, 128, 255, 0, 0, 0, 0, 113, 51,
  40, 1, 0, 0, 0, 0, 85, 3, 168, 1, 0, 0, 0, 0]
private theorem hTxt_34 : encSegEq labelWitness.finalLabels 657 sl_34 tb_34 674 = true := by
  decide +kernel
def txtSub_34 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_34, 657, 674, tb_34, encSegEq_sound hTxt_34⟩

private abbrev sl_35 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 840).take 24
private def tb_35 : ByteArray :=
  ByteArray.mk #[
  121, 160, 160, 255, 0, 0, 0, 0, 113, 0, 9, 0, 0, 0, 0, 0, 123, 10, 152, 255, 0, 0, 0, 0, 121, 160, 152, 255,
  0, 0, 0, 0, 165, 0, 157, 1, 1, 0, 0, 0, 121, 160, 152, 255, 0, 0, 0, 0, 37, 0, 149, 1, 8, 0, 0, 0, 121, 163,
  152, 255, 0, 0, 0, 0, 39, 3, 0, 0, 48, 0, 0, 0, 7, 3, 0, 0, 32, 0, 0, 0, 45, 35, 139, 1, 0, 0, 0, 0, 121, 160,
  128, 255, 0, 0, 0, 0, 113, 0, 41, 1, 0, 0, 0, 0, 123, 10, 176, 255, 0, 0, 0, 0, 121, 160, 176, 255, 0, 0, 0,
  0, 165, 0, 130, 1, 1, 0, 0, 0, 121, 160, 176, 255, 0, 0, 0, 0, 37, 0, 124, 1, 8, 0, 0, 0, 121, 160, 160, 255,
  0, 0, 0, 0]
private theorem hTxt_35 : encSegEq labelWitness.finalLabels 674 sl_35 tb_35 693 = true := by
  decide +kernel
def txtSub_35 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_35, 674, 693, tb_35, encSegEq_sound hTxt_35⟩

private abbrev sl_36 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 864).take 24
private def tb_36 : ByteArray :=
  ByteArray.mk #[
  121, 0, 32, 0, 0, 0, 0, 0, 123, 10, 184, 255, 0, 0, 0, 0, 121, 160, 128, 255, 0, 0, 0, 0, 121, 0, 16, 1, 0, 0,
  0, 0, 123, 10, 168, 255, 0, 0, 0, 0, 121, 160, 168, 255, 0, 0, 0, 0, 37, 0, 112, 1, 16, 39, 0, 0, 121, 168,
  128, 255, 0, 0, 0, 0, 121, 136, 32, 1, 0, 0, 0, 0, 121, 160, 152, 255, 0, 0, 0, 0, 21, 0, 77, 1, 1, 0, 0, 0,
  183, 2, 0, 0, 0, 0, 0, 0, 183, 3, 0, 0, 0, 0, 0, 0, 183, 4, 0, 0, 0, 0, 0, 0, 183, 1, 0, 0, 0, 0, 0, 0, 183,
  9, 0, 0, 0, 0, 0, 0, 121, 165, 152, 255, 0, 0, 0, 0, 61, 82, 178, 0, 0, 0, 0, 0, 121, 160, 160, 255, 0, 0, 0,
  0, 7, 0, 0, 0, 40, 0, 0, 0]
private theorem hTxt_36 : encSegEq labelWitness.finalLabels 693 sl_36 tb_36 713 = true := by
  decide +kernel
def txtSub_36 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_36, 693, 713, tb_36, encSegEq_sound hTxt_36⟩

private abbrev sl_37 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 888).take 24
private def tb_37 : ByteArray :=
  ByteArray.mk #[
  123, 10, 144, 255, 0, 0, 0, 0, 191, 37, 0, 0, 0, 0, 0, 0, 39, 5, 0, 0, 48, 0, 0, 0, 121, 167, 144, 255, 0, 0,
  0, 0, 15, 87, 0, 0, 0, 0, 0, 0, 113, 112, 0, 0, 0, 0, 0, 0, 123, 10, 144, 255, 0, 0, 0, 0, 113, 112, 1, 0, 0,
  0, 0, 0, 123, 10, 120, 255, 0, 0, 0, 0, 121, 118, 16, 0, 0, 0, 0, 0, 121, 119, 32, 0, 0, 0, 0, 0, 24, 5, 0, 0,
  0, 16, 165, 212, 0, 0, 0, 0, 232, 0, 0, 0, 45, 87, 156, 0, 0, 0, 0, 0, 173, 134, 2, 0, 0, 0, 0, 0, 191, 134,
  0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 121, 160, 144, 255, 0, 0, 0, 0, 21, 0, 3, 0, 1, 0, 0, 0, 121, 160,
  120, 255, 0, 0, 0, 0]
private theorem hTxt_37 : encSegEq labelWitness.finalLabels 713 sl_37 tb_37 733 = true := by
  decide +kernel
def txtSub_37 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_37, 713, 733, tb_37, encSegEq_sound hTxt_37⟩

private abbrev sl_38 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 912).take 24
private def tb_38 : ByteArray :=
  ByteArray.mk #[
  85, 0, 91, 0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 121, 160, 120, 255, 0, 0, 0, 0, 21, 0, 88, 0, 0, 0, 0, 0,
  191, 32, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 123, 10, 144, 255, 0, 0, 0, 0, 191, 101, 0, 0, 0, 0, 0, 0,
  47, 117, 0, 0, 0, 0, 0, 0, 191, 144, 0, 0, 0, 0, 0, 0, 15, 80, 0, 0, 0, 0, 0, 0, 123, 10, 120, 255, 0, 0, 0,
  0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 96, 0, 0, 0, 0, 0, 0, 95, 80, 0, 0, 0, 0, 0, 0, 123, 10, 112, 255,
  0, 0, 0, 0, 191, 96, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 32, 0, 0, 0, 123, 10, 104, 255, 0, 0, 0, 0, 180, 5, 0, 0,
  255, 255, 255, 255, 191, 112, 0, 0, 0, 0, 0, 0, 95, 80, 0, 0, 0, 0, 0, 0]
private theorem hTxt_38 : encSegEq labelWitness.finalLabels 733 sl_38 tb_38 755 = true := by
  decide +kernel
def txtSub_38 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_38, 733, 755, tb_38, encSegEq_sound hTxt_38⟩

private abbrev sl_39 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 936).take 24
private def tb_39 : ByteArray :=
  ByteArray.mk #[
  123, 10, 96, 255, 0, 0, 0, 0, 191, 112, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 32, 0, 0, 0, 123, 10, 88, 255, 0, 0,
  0, 0, 121, 160, 112, 255, 0, 0, 0, 0, 121, 165, 96, 255, 0, 0, 0, 0, 47, 80, 0, 0, 0, 0, 0, 0, 123, 10, 80,
  255, 0, 0, 0, 0, 121, 160, 112, 255, 0, 0, 0, 0, 121, 165, 88, 255, 0, 0, 0, 0, 47, 80, 0, 0, 0, 0, 0, 0, 123,
  10, 112, 255, 0, 0, 0, 0, 121, 160, 104, 255, 0, 0, 0, 0, 121, 165, 96, 255, 0, 0, 0, 0, 47, 80, 0, 0, 0, 0,
  0, 0, 123, 10, 96, 255, 0, 0, 0, 0, 121, 160, 104, 255, 0, 0, 0, 0, 121, 165, 88, 255, 0, 0, 0, 0, 47, 80, 0,
  0, 0, 0, 0, 0, 123, 10, 104, 255, 0, 0, 0, 0, 121, 160, 80, 255, 0, 0, 0, 0, 119, 0, 0, 0, 32, 0, 0, 0, 123,
  10, 88, 255, 0, 0, 0, 0, 121, 160, 112, 255, 0, 0, 0, 0]
private theorem hTxt_39 : encSegEq labelWitness.finalLabels 755 sl_39 tb_39 779 = true := by
  decide +kernel
def txtSub_39 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_39, 755, 779, tb_39, encSegEq_sound hTxt_39⟩

private abbrev sl_40 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 960).take 24
private def tb_40 : ByteArray :=
  ByteArray.mk #[
  180, 5, 0, 0, 255, 255, 255, 255, 95, 80, 0, 0, 0, 0, 0, 0, 123, 10, 80, 255, 0, 0, 0, 0, 121, 160, 88, 255,
  0, 0, 0, 0, 121, 165, 80, 255, 0, 0, 0, 0, 15, 80, 0, 0, 0, 0, 0, 0, 123, 10, 88, 255, 0, 0, 0, 0, 121, 160,
  96, 255, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 95, 80, 0, 0, 0, 0, 0, 0, 123, 10, 80, 255, 0, 0, 0, 0,
  121, 160, 88, 255, 0, 0, 0, 0, 121, 165, 80, 255, 0, 0, 0, 0, 15, 80, 0, 0, 0, 0, 0, 0, 123, 10, 88, 255, 0,
  0, 0, 0, 121, 165, 112, 255, 0, 0, 0, 0, 119, 5, 0, 0, 32, 0, 0, 0, 121, 160, 104, 255, 0, 0, 0, 0, 15, 80, 0,
  0, 0, 0, 0, 0, 123, 10, 80, 255, 0, 0, 0, 0, 121, 165, 96, 255, 0, 0, 0, 0, 119, 5, 0, 0, 32, 0, 0, 0, 121,
  160, 80, 255, 0, 0, 0, 0, 15, 80, 0, 0, 0, 0, 0, 0]
private theorem hTxt_40 : encSegEq labelWitness.finalLabels 779 sl_40 tb_40 803 = true := by
  decide +kernel
def txtSub_40 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_40, 779, 803, tb_40, encSegEq_sound hTxt_40⟩

private abbrev sl_41 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 984).take 24
private def tb_41 : ByteArray :=
  ByteArray.mk #[
  123, 10, 112, 255, 0, 0, 0, 0, 121, 165, 88, 255, 0, 0, 0, 0, 119, 5, 0, 0, 32, 0, 0, 0, 121, 160, 112, 255,
  0, 0, 0, 0, 15, 80, 0, 0, 0, 0, 0, 0, 123, 10, 104, 255, 0, 0, 0, 0, 121, 165, 104, 255, 0, 0, 0, 0, 191, 16,
  0, 0, 0, 0, 0, 0, 15, 80, 0, 0, 0, 0, 0, 0, 123, 10, 96, 255, 0, 0, 0, 0, 121, 160, 120, 255, 0, 0, 0, 0, 173,
  144, 2, 0, 0, 0, 0, 0, 183, 5, 0, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 183, 5, 0, 0, 1, 0, 0, 0, 121, 160,
  96, 255, 0, 0, 0, 0, 15, 80, 0, 0, 0, 0, 0, 0, 123, 10, 80, 255, 0, 0, 0, 0, 121, 162, 144, 255, 0, 0, 0, 0,
  121, 161, 80, 255, 0, 0, 0, 0, 121, 169, 120, 255, 0, 0, 0, 0]
private theorem hTxt_41 : encSegEq labelWitness.finalLabels 803 sl_41 tb_41 824 = true := by
  decide +kernel
def txtSub_41 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_41, 803, 824, tb_41, encSegEq_sound hTxt_41⟩

private abbrev sl_42 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1008).take 24
private def tb_42 : ByteArray :=
  ByteArray.mk #[
  5, 0, 140, 255, 0, 0, 0, 0, 191, 32, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 123, 10, 88, 255, 0, 0, 0, 0,
  191, 101, 0, 0, 0, 0, 0, 0, 47, 117, 0, 0, 0, 0, 0, 0, 191, 64, 0, 0, 0, 0, 0, 0, 15, 80, 0, 0, 0, 0, 0, 0,
  123, 10, 112, 255, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 98, 0, 0, 0, 0, 0, 0, 95, 82, 0, 0, 0,
  0, 0, 0, 191, 96, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 32, 0, 0, 0, 123, 10, 104, 255, 0, 0, 0, 0, 180, 5, 0, 0,
  255, 255, 255, 255, 191, 118, 0, 0, 0, 0, 0, 0, 95, 86, 0, 0, 0, 0, 0, 0, 119, 7, 0, 0, 32, 0, 0, 0, 191, 37,
  0, 0, 0, 0, 0, 0, 47, 101, 0, 0, 0, 0, 0, 0, 47, 114, 0, 0, 0, 0, 0, 0, 121, 160, 104, 255, 0, 0, 0, 0]
private theorem hTxt_42 : encSegEq labelWitness.finalLabels 824 sl_42 tb_42 847 = true := by
  decide +kernel
def txtSub_42 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_42, 824, 847, tb_42, encSegEq_sound hTxt_42⟩

private abbrev sl_43 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1032).take 24
private def tb_43 : ByteArray :=
  ByteArray.mk #[
  47, 6, 0, 0, 0, 0, 0, 0, 121, 160, 104, 255, 0, 0, 0, 0, 47, 112, 0, 0, 0, 0, 0, 0, 123, 10, 96, 255, 0, 0, 0,
  0, 191, 87, 0, 0, 0, 0, 0, 0, 119, 7, 0, 0, 32, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 32, 0, 0, 0,
  0, 0, 0, 95, 80, 0, 0, 0, 0, 0, 0, 123, 10, 144, 255, 0, 0, 0, 0, 121, 165, 144, 255, 0, 0, 0, 0, 15, 87, 0,
  0, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 96, 0, 0, 0, 0, 0, 0, 95, 80, 0, 0, 0, 0, 0, 0, 123, 10,
  120, 255, 0, 0, 0, 0, 121, 165, 120, 255, 0, 0, 0, 0, 15, 87, 0, 0, 0, 0, 0, 0, 119, 2, 0, 0, 32, 0, 0, 0,
  121, 160, 96, 255, 0, 0, 0, 0, 15, 2, 0, 0, 0, 0, 0, 0, 119, 6, 0, 0, 32, 0, 0, 0, 15, 98, 0, 0, 0, 0, 0, 0,
  119, 7, 0, 0, 32, 0, 0, 0]
private theorem hTxt_43 : encSegEq labelWitness.finalLabels 847 sl_43 tb_43 871 = true := by
  decide +kernel
def txtSub_43 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_43, 847, 871, tb_43, encSegEq_sound hTxt_43⟩

private abbrev sl_44 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1056).take 24
private def tb_44 : ByteArray :=
  ByteArray.mk #[
  15, 114, 0, 0, 0, 0, 0, 0, 15, 50, 0, 0, 0, 0, 0, 0, 121, 160, 112, 255, 0, 0, 0, 0, 173, 64, 2, 0, 0, 0, 0,
  0, 183, 5, 0, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 183, 5, 0, 0, 1, 0, 0, 0, 15, 82, 0, 0, 0, 0, 0, 0, 191,
  35, 0, 0, 0, 0, 0, 0, 121, 162, 88, 255, 0, 0, 0, 0, 121, 164, 112, 255, 0, 0, 0, 0, 5, 0, 82, 255, 0, 0, 0,
  0, 183, 1, 0, 0, 1, 0, 0, 0, 122, 10, 104, 255, 103, 0, 0, 0, 183, 7, 0, 0, 0, 0, 0, 0, 122, 10, 80, 255, 0,
  0, 0, 0, 183, 9, 0, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 123, 58, 104, 255, 0, 0, 0, 0]
private theorem hTxt_44 : encSegEq labelWitness.finalLabels 871 sl_44 tb_44 890 = true := by
  decide +kernel
def txtSub_44 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_44, 871, 890, tb_44, encSegEq_sound hTxt_44⟩

private def tc_2_31 := TextChunkWitness.compose txtSub_30 txtSub_31 rfl
private def tc_2_32 := TextChunkWitness.compose tc_2_31 txtSub_32 rfl
private def tc_2_33 := TextChunkWitness.compose tc_2_32 txtSub_33 rfl
private def tc_2_34 := TextChunkWitness.compose tc_2_33 txtSub_34 rfl
private def tc_2_35 := TextChunkWitness.compose tc_2_34 txtSub_35 rfl
private def tc_2_36 := TextChunkWitness.compose tc_2_35 txtSub_36 rfl
private def tc_2_37 := TextChunkWitness.compose tc_2_36 txtSub_37 rfl
private def tc_2_38 := TextChunkWitness.compose tc_2_37 txtSub_38 rfl
private def tc_2_39 := TextChunkWitness.compose tc_2_38 txtSub_39 rfl
private def tc_2_40 := TextChunkWitness.compose tc_2_39 txtSub_40 rfl
private def tc_2_41 := TextChunkWitness.compose tc_2_40 txtSub_41 rfl
private def tc_2_42 := TextChunkWitness.compose tc_2_41 txtSub_42 rfl
private def tc_2_43 := TextChunkWitness.compose tc_2_42 txtSub_43 rfl
private def tc_2_44 := TextChunkWitness.compose tc_2_43 txtSub_44 rfl

def txtGrp_2 : TextChunkWitness labelWitness.finalLabels 0 0 := tc_2_44

end Percolator.Matchers.Proofs.CertBytes
