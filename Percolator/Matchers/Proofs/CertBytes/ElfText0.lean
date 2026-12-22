import Percolator.Matchers.Proofs.CertBytes.ElfTextBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.ElfReplay

private abbrev sl_0 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 0).take 24
private def tb_0 : ByteArray :=
  ByteArray.mk #[
  191, 22, 0, 0, 0, 0, 0, 0, 121, 98, 0, 0, 0, 0, 0, 0, 191, 97, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 8, 0, 0, 0, 133,
  16, 0, 0, 74, 0, 0, 0, 191, 1, 0, 0, 0, 0, 0, 0, 121, 18, 0, 0, 0, 0, 0, 0, 53, 2, 4, 0, 1, 0, 0, 0, 183, 1,
  0, 0, 1, 0, 0, 0, 24, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 5, 0, 45, 0, 0, 0, 0, 0, 113, 17, 8, 0, 0,
  0, 0, 0, 21, 1, 31, 0, 0, 0, 0, 0, 21, 1, 17, 0, 1, 0, 0, 0, 21, 1, 3, 0, 2, 0, 0, 0, 183, 1, 0, 0, 1, 0, 0,
  0, 183, 2, 0, 0, 123, 0, 0, 0, 5, 0, 38, 0, 0, 0, 0, 0]
private theorem hTxt_0 : encSegEq labelWitness.finalLabels 0 sl_0 tb_0 19 = true := by
  decide +kernel
def txtSub_0 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_0, 0, 19, tb_0, encSegEq_sound hTxt_0⟩

private abbrev sl_1 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 24).take 24
private def tb_1 : ByteArray :=
  ByteArray.mk #[
  191, 162, 0, 0, 0, 0, 0, 0, 7, 2, 0, 0, 240, 255, 255, 255, 191, 97, 0, 0, 0, 0, 0, 0, 133, 16, 0, 0, 74, 2,
  0, 0, 191, 1, 0, 0, 0, 0, 0, 0, 85, 1, 3, 0, 0, 0, 0, 0, 183, 1, 0, 0, 0, 0, 0, 0, 183, 2, 0, 0, 0, 0, 0, 0,
  5, 0, 29, 0, 0, 0, 0, 0, 121, 161, 248, 255, 0, 0, 0, 0, 191, 18, 0, 0, 0, 0, 0, 0, 183, 1, 0, 0, 1, 0, 0, 0,
  5, 0, 25, 0, 0, 0, 0, 0, 191, 162, 0, 0, 0, 0, 0, 0, 7, 2, 0, 0, 240, 255, 255, 255, 191, 97, 0, 0, 0, 0, 0,
  0, 133, 16, 0, 0, 74, 4, 0, 0, 191, 1, 0, 0, 0, 0, 0, 0, 85, 1, 3, 0, 0, 0, 0, 0]
private theorem hTxt_1 : encSegEq labelWitness.finalLabels 19 sl_1 tb_1 38 = true := by
  decide +kernel
def txtSub_1 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_1, 19, 38, tb_1, encSegEq_sound hTxt_1⟩

private abbrev sl_2 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 48).take 24
private def tb_2 : ByteArray :=
  ByteArray.mk #[
  183, 1, 0, 0, 0, 0, 0, 0, 183, 2, 0, 0, 0, 0, 0, 0, 5, 0, 16, 0, 0, 0, 0, 0, 121, 161, 248, 255, 0, 0, 0, 0,
  191, 18, 0, 0, 0, 0, 0, 0, 183, 1, 0, 0, 1, 0, 0, 0, 5, 0, 12, 0, 0, 0, 0, 0, 191, 162, 0, 0, 0, 0, 0, 0, 7,
  2, 0, 0, 240, 255, 255, 255, 191, 97, 0, 0, 0, 0, 0, 0, 133, 16, 0, 0, 227, 4, 0, 0, 191, 1, 0, 0, 0, 0, 0, 0,
  85, 1, 3, 0, 0, 0, 0, 0, 183, 1, 0, 0, 0, 0, 0, 0, 183, 2, 0, 0, 0, 0, 0, 0, 5, 0, 3, 0, 0, 0, 0, 0, 121, 161,
  248, 255, 0, 0, 0, 0, 191, 18, 0, 0, 0, 0, 0, 0, 183, 1, 0, 0, 1, 0, 0, 0]
private theorem hTxt_2 : encSegEq labelWitness.finalLabels 38 sl_2 tb_2 57 = true := by
  decide +kernel
def txtSub_2 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_2, 38, 57, tb_2, encSegEq_sound hTxt_2⟩

private abbrev sl_3 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 72).take 24
private def tb_3 : ByteArray :=
  ByteArray.mk #[
  21, 1, 7, 0, 0, 0, 0, 0, 21, 2, 3, 0, 0, 0, 0, 0, 191, 33, 0, 0, 0, 0, 0, 0, 191, 16, 0, 0, 0, 0, 0, 0, 149,
  0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0,
  0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 113, 18, 0, 0, 0, 0, 0, 0, 21, 2, 4, 0, 255, 0, 0, 0, 191, 18, 0, 0, 0,
  0, 0, 0, 7, 2, 0, 0, 8, 0, 0, 0, 191, 32, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 18, 80, 0, 0, 0, 0,
  0, 7, 2, 0, 0, 103, 40, 0, 0]
private theorem hTxt_3 : encSegEq labelWitness.finalLabels 57 sl_3 tb_3 75 = true := by
  decide +kernel
def txtSub_3 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_3, 57, 75, tb_3, encSegEq_sound hTxt_3⟩

private abbrev sl_4 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 96).take 24
private def tb_4 : ByteArray :=
  ByteArray.mk #[
  87, 2, 0, 0, 248, 255, 255, 255, 15, 33, 0, 0, 0, 0, 0, 0, 191, 16, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0,
  0, 191, 38, 0, 0, 0, 0, 0, 0, 21, 6, 4, 0, 0, 0, 0, 0, 133, 16, 0, 0, 241, 255, 255, 255, 191, 1, 0, 0, 0, 0,
  0, 0, 7, 6, 0, 0, 255, 255, 255, 255, 5, 0, 251, 255, 0, 0, 0, 0, 191, 16, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0,
  0, 0, 0, 123, 26, 248, 255, 0, 0, 0, 0, 123, 58, 216, 255, 0, 0, 0, 0, 123, 74, 240, 255, 0, 0, 0, 0, 121, 80,
  0, 0, 0, 0, 0, 0, 123, 10, 232, 255, 0, 0, 0, 0, 121, 87, 8, 0, 0, 0, 0, 0, 121, 85, 16, 0, 0, 0, 0, 0]
private theorem hTxt_4 : encSegEq labelWitness.finalLabels 75 sl_4 tb_4 94 = true := by
  decide +kernel
def txtSub_4 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_4, 75, 94, tb_4, encSegEq_sound hTxt_4⟩

private abbrev sl_5 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 120).take 24
private def tb_5 : ByteArray :=
  ByteArray.mk #[
  191, 88, 0, 0, 0, 0, 0, 0, 37, 8, 2, 0, 0, 0, 0, 0, 191, 113, 0, 0, 0, 0, 0, 0, 5, 0, 62, 0, 0, 0, 0, 0, 191,
  121, 0, 0, 0, 0, 0, 0, 15, 137, 0, 0, 0, 0, 0, 0, 121, 165, 232, 255, 0, 0, 0, 0, 189, 89, 1, 0, 0, 0, 0, 0,
  5, 0, 55, 0, 0, 0, 0, 0, 121, 160, 248, 255, 0, 0, 0, 0, 47, 144, 0, 0, 0, 0, 0, 0, 123, 10, 224, 255, 0, 0,
  0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 36, 0, 0, 0, 0, 0, 0, 95, 84, 0, 0, 0, 0, 0, 0, 191, 38, 0, 0, 0,
  0, 0, 0, 119, 6, 0, 0, 32, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 145, 0, 0, 0, 0, 0, 0]
private theorem hTxt_5 : encSegEq labelWitness.finalLabels 94 sl_5 tb_5 113 = true := by
  decide +kernel
def txtSub_5 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_5, 94, 113, tb_5, encSegEq_sound hTxt_5⟩

private abbrev sl_6 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 144).take 24
private def tb_6 : ByteArray :=
  ByteArray.mk #[
  95, 81, 0, 0, 0, 0, 0, 0, 191, 147, 0, 0, 0, 0, 0, 0, 119, 3, 0, 0, 32, 0, 0, 0, 191, 69, 0, 0, 0, 0, 0, 0,
  47, 21, 0, 0, 0, 0, 0, 0, 47, 52, 0, 0, 0, 0, 0, 0, 47, 97, 0, 0, 0, 0, 0, 0, 191, 80, 0, 0, 0, 0, 0, 0, 119,
  0, 0, 0, 32, 0, 0, 0, 123, 10, 208, 255, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 64, 0, 0, 0, 0, 0,
  0, 95, 80, 0, 0, 0, 0, 0, 0, 123, 10, 200, 255, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 16, 0, 0,
  0, 0, 0, 0, 95, 80, 0, 0, 0, 0, 0, 0, 123, 10, 192, 255, 0, 0, 0, 0, 119, 4, 0, 0, 32, 0, 0, 0, 119, 1, 0, 0,
  32, 0, 0, 0, 47, 54, 0, 0, 0, 0, 0, 0, 121, 163, 208, 255, 0, 0, 0, 0, 121, 165, 200, 255, 0, 0, 0, 0, 15, 83,
  0, 0, 0, 0, 0, 0]
private theorem hTxt_6 : encSegEq labelWitness.finalLabels 113 sl_6 tb_6 137 = true := by
  decide +kernel
def txtSub_6 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_6, 113, 137, tb_6, encSegEq_sound hTxt_6⟩

private abbrev sl_7 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 168).take 24
private def tb_7 : ByteArray :=
  ByteArray.mk #[
  121, 165, 192, 255, 0, 0, 0, 0, 15, 83, 0, 0, 0, 0, 0, 0, 15, 70, 0, 0, 0, 0, 0, 0, 15, 22, 0, 0, 0, 0, 0, 0,
  119, 3, 0, 0, 32, 0, 0, 0, 15, 54, 0, 0, 0, 0, 0, 0, 121, 161, 224, 255, 0, 0, 0, 0, 15, 97, 0, 0, 0, 0, 0, 0,
  121, 165, 216, 255, 0, 0, 0, 0, 173, 81, 10, 0, 0, 0, 0, 0, 121, 165, 216, 255, 0, 0, 0, 0, 29, 81, 1, 0, 0,
  0, 0, 0, 5, 0, 8, 0, 0, 0, 0, 0, 191, 33, 0, 0, 0, 0, 0, 0, 47, 145, 0, 0, 0, 0, 0, 0, 121, 165, 240, 255, 0,
  0, 0, 0, 189, 81, 1, 0, 0, 0, 0, 0, 5, 0, 3, 0, 0, 0, 0, 0, 191, 151, 0, 0, 0, 0, 0, 0]
private theorem hTxt_7 : encSegEq labelWitness.finalLabels 137 sl_7 tb_7 156 = true := by
  decide +kernel
def txtSub_7 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_7, 137, 156, tb_7, encSegEq_sound hTxt_7⟩

private abbrev sl_8 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 192).take 24
private def tb_8 : ByteArray :=
  ByteArray.mk #[
  5, 0, 1, 0, 0, 0, 0, 0, 191, 151, 0, 0, 0, 0, 0, 0, 119, 8, 0, 0, 1, 0, 0, 0, 5, 0, 191, 255, 0, 0, 0, 0, 191,
  16, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 61, 67, 11, 0, 0, 0, 0, 0, 191, 54, 0, 0, 0, 0, 0, 0, 103, 6,
  0, 0, 3, 0, 0, 0, 7, 6, 0, 0, 208, 0, 0, 0, 15, 22, 0, 0, 0, 0, 0, 0, 121, 102, 0, 0, 0, 0, 0, 0, 29, 38, 2,
  0, 0, 0, 0, 0, 7, 3, 0, 0, 1, 0, 0, 0, 5, 0, 247, 255, 0, 0, 0, 0, 122, 5, 0, 0, 0, 0, 0, 0]
private theorem hTxt_8 : encSegEq labelWitness.finalLabels 156 sl_8 tb_8 172 = true := by
  decide +kernel
def txtSub_8 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_8, 156, 172, tb_8, encSegEq_sound hTxt_8⟩

private abbrev sl_9 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 216).take 24
private def tb_9 : ByteArray :=
  ByteArray.mk #[
  183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 5, 8, 0, 201, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149,
  0, 0, 0, 0, 0, 0, 0, 123, 74, 240, 255, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 22, 0, 0, 0, 0, 0,
  0, 95, 86, 0, 0, 0, 0, 0, 0, 119, 1, 0, 0, 32, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 39, 0, 0, 0, 0,
  0, 0, 95, 87, 0, 0, 0, 0, 0, 0, 119, 2, 0, 0, 32, 0, 0, 0, 191, 104, 0, 0, 0, 0, 0, 0, 47, 120, 0, 0, 0, 0, 0,
  0, 47, 38, 0, 0, 0, 0, 0, 0, 47, 23, 0, 0, 0, 0, 0, 0, 47, 33, 0, 0, 0, 0, 0, 0, 191, 130, 0, 0, 0, 0, 0, 0,
  119, 2, 0, 0, 32, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255]
private theorem hTxt_9 : encSegEq labelWitness.finalLabels 172 sl_9 tb_9 194 = true := by
  decide +kernel
def txtSub_9 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_9, 172, 194, tb_9, encSegEq_sound hTxt_9⟩

private abbrev sl_10 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 240).take 24
private def tb_10 : ByteArray :=
  ByteArray.mk #[
  191, 105, 0, 0, 0, 0, 0, 0, 95, 89, 0, 0, 0, 0, 0, 0, 15, 146, 0, 0, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255,
  255, 191, 121, 0, 0, 0, 0, 0, 0, 95, 89, 0, 0, 0, 0, 0, 0, 15, 146, 0, 0, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255,
  255, 255, 95, 88, 0, 0, 0, 0, 0, 0, 191, 37, 0, 0, 0, 0, 0, 0, 103, 5, 0, 0, 32, 0, 0, 0, 191, 128, 0, 0, 0,
  0, 0, 0, 79, 80, 0, 0, 0, 0, 0, 0, 123, 10, 232, 255, 0, 0, 0, 0, 119, 6, 0, 0, 32, 0, 0, 0, 15, 97, 0, 0, 0,
  0, 0, 0, 119, 7, 0, 0, 32, 0, 0, 0, 15, 113, 0, 0, 0, 0, 0, 0, 119, 2, 0, 0, 32, 0, 0, 0, 15, 33, 0, 0, 0, 0,
  0, 0, 21, 1, 163, 0, 0, 0, 0, 0, 61, 49, 156, 0, 0, 0, 0, 0]
private theorem hTxt_10 : encSegEq labelWitness.finalLabels 194 sl_10 tb_10 216 = true := by
  decide +kernel
def txtSub_10 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_10, 194, 216, tb_10, encSegEq_sound hTxt_10⟩

private abbrev sl_11 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 264).take 24
private def tb_11 : ByteArray :=
  ByteArray.mk #[
  24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 173, 83, 3, 0, 0, 0, 0, 0, 183, 2, 0, 0, 0, 0, 0, 0, 191, 54,
  0, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 191, 50, 0, 0, 0, 0, 0, 0, 103, 2, 0, 0, 32, 0, 0, 0, 191, 38, 0, 0,
  0, 0, 0, 0, 183, 2, 0, 0, 32, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 173, 86, 1, 0, 0, 0,
  0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 7, 2, 0, 0, 16, 0, 0, 0, 103, 6, 0, 0, 16, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 173, 86, 1, 0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0]
private theorem hTxt_11 : encSegEq labelWitness.finalLabels 216 sl_11 tb_11 236 = true := by
  decide +kernel
def txtSub_11 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_11, 216, 236, tb_11, encSegEq_sound hTxt_11⟩

private abbrev sl_12 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 288).take 24
private def tb_12 : ByteArray :=
  ByteArray.mk #[
  7, 2, 0, 0, 8, 0, 0, 0, 103, 6, 0, 0, 8, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 173, 86,
  1, 0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 7, 2, 0, 0, 4, 0, 0, 0, 103, 6, 0, 0, 4, 0, 0, 0, 24, 5, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 173, 86, 1, 0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 7, 2, 0, 0, 2, 0, 0, 0, 103,
  6, 0, 0, 2, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 173, 86, 1, 0, 0, 0, 0, 0, 5, 0, 2, 0,
  0, 0, 0, 0]
private theorem hTxt_12 : encSegEq labelWitness.finalLabels 236 sl_12 tb_12 254 = true := by
  decide +kernel
def txtSub_12 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_12, 236, 254, tb_12, encSegEq_sound hTxt_12⟩

private abbrev sl_13 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 312).take 24
private def tb_13 : ByteArray :=
  ByteArray.mk #[
  7, 2, 0, 0, 1, 0, 0, 0, 103, 6, 0, 0, 1, 0, 0, 0, 21, 2, 11, 0, 0, 0, 0, 0, 191, 21, 0, 0, 0, 0, 0, 0, 111,
  37, 0, 0, 0, 0, 0, 0, 183, 7, 0, 0, 64, 0, 0, 0, 31, 39, 0, 0, 0, 0, 0, 0, 121, 160, 232, 255, 0, 0, 0, 0,
  191, 0, 0, 0, 0, 0, 0, 0, 127, 112, 0, 0, 0, 0, 0, 0, 191, 7, 0, 0, 0, 0, 0, 0, 79, 117, 0, 0, 0, 0, 0, 0,
  191, 81, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 121, 160, 232, 255, 0, 0, 0, 0, 111, 32, 0, 0, 0, 0, 0, 0,
  123, 10, 248, 255, 0, 0, 0, 0, 191, 103, 0, 0, 0, 0, 0, 0, 119, 7, 0, 0, 32, 0, 0, 0]
private theorem hTxt_13 : encSegEq labelWitness.finalLabels 254 sl_13 tb_13 273 = true := by
  decide +kernel
def txtSub_13 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_13, 254, 273, tb_13, encSegEq_sound hTxt_13⟩

private abbrev sl_14 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 336).take 24
private def tb_14 : ByteArray :=
  ByteArray.mk #[
  180, 5, 0, 0, 255, 255, 255, 255, 191, 105, 0, 0, 0, 0, 0, 0, 95, 89, 0, 0, 0, 0, 0, 0, 121, 162, 248, 255, 0,
  0, 0, 0, 119, 2, 0, 0, 32, 0, 0, 0, 121, 160, 248, 255, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 95, 80,
  0, 0, 0, 0, 0, 0, 123, 10, 248, 255, 0, 0, 0, 0, 21, 7, 4, 0, 0, 0, 0, 0, 191, 21, 0, 0, 0, 0, 0, 0, 63, 117,
  0, 0, 0, 0, 0, 0, 191, 84, 0, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 183, 4, 0, 0, 0, 0, 0, 0, 21, 7, 4, 0, 0,
  0, 0, 0, 191, 21, 0, 0, 0, 0, 0, 0, 159, 117, 0, 0, 0, 0, 0, 0, 191, 88, 0, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0,
  0, 0]
private theorem hTxt_14 : encSegEq labelWitness.finalLabels 273 sl_14 tb_14 293 = true := by
  decide +kernel
def txtSub_14 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_14, 273, 293, tb_14, encSegEq_sound hTxt_14⟩

private def tc_0_1 := TextChunkWitness.compose txtSub_0 txtSub_1 rfl
private def tc_0_2 := TextChunkWitness.compose tc_0_1 txtSub_2 rfl
private def tc_0_3 := TextChunkWitness.compose tc_0_2 txtSub_3 rfl
private def tc_0_4 := TextChunkWitness.compose tc_0_3 txtSub_4 rfl
private def tc_0_5 := TextChunkWitness.compose tc_0_4 txtSub_5 rfl
private def tc_0_6 := TextChunkWitness.compose tc_0_5 txtSub_6 rfl
private def tc_0_7 := TextChunkWitness.compose tc_0_6 txtSub_7 rfl
private def tc_0_8 := TextChunkWitness.compose tc_0_7 txtSub_8 rfl
private def tc_0_9 := TextChunkWitness.compose tc_0_8 txtSub_9 rfl
private def tc_0_10 := TextChunkWitness.compose tc_0_9 txtSub_10 rfl
private def tc_0_11 := TextChunkWitness.compose tc_0_10 txtSub_11 rfl
private def tc_0_12 := TextChunkWitness.compose tc_0_11 txtSub_12 rfl
private def tc_0_13 := TextChunkWitness.compose tc_0_12 txtSub_13 rfl
private def tc_0_14 := TextChunkWitness.compose tc_0_13 txtSub_14 rfl

def txtGrp_0 : TextChunkWitness labelWitness.finalLabels 0 0 := tc_0_14

end Percolator.Matchers.Proofs.CertBytes
