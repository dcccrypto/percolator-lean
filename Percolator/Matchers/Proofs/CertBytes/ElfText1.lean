import Percolator.Matchers.Proofs.CertBytes.ElfTextBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.ElfReplay

private abbrev sl_15 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 360).take 24
private def tb_15 : ByteArray :=
  ByteArray.mk #[
  191, 24, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 189, 64, 10, 0, 0, 0, 0, 0, 191,
  133, 0, 0, 0, 0, 0, 0, 103, 5, 0, 0, 32, 0, 0, 0, 191, 80, 0, 0, 0, 0, 0, 0, 15, 32, 0, 0, 0, 0, 0, 0, 123,
  10, 224, 255, 0, 0, 0, 0, 191, 69, 0, 0, 0, 0, 0, 0, 47, 149, 0, 0, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0,
  0, 173, 80, 1, 0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 7, 4, 0, 0, 255, 255, 255, 255, 15, 120, 0, 0, 0, 0, 0,
  0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 173, 88, 1, 0, 0, 0, 0, 0]
private theorem hTxt_15 : encSegEq labelWitness.finalLabels 293 sl_15 tb_15 312 = true := by
  decide +kernel
def txtSub_15 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_15, 293, 312, tb_15, encSegEq_sound hTxt_15⟩

private abbrev sl_16 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 384).take 24
private def tb_16 : ByteArray :=
  ByteArray.mk #[
  5, 0, 10, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 189, 64, 6, 0, 0, 0, 0, 0, 103, 8,
  0, 0, 32, 0, 0, 0, 15, 40, 0, 0, 0, 0, 0, 0, 191, 69, 0, 0, 0, 0, 0, 0, 47, 149, 0, 0, 0, 0, 0, 0, 173, 88, 1,
  0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 7, 4, 0, 0, 255, 255, 255, 255, 103, 1, 0, 0, 32, 0, 0, 0, 15, 33, 0,
  0, 0, 0, 0, 0, 191, 66, 0, 0, 0, 0, 0, 0, 47, 98, 0, 0, 0, 0, 0, 0, 31, 33, 0, 0, 0, 0, 0, 0, 21, 7, 3, 0, 0,
  0, 0, 0, 191, 18, 0, 0, 0, 0, 0, 0, 63, 114, 0, 0, 0, 0, 0, 0]
private theorem hTxt_16 : encSegEq labelWitness.finalLabels 312 sl_16 tb_16 331 = true := by
  decide +kernel
def txtSub_16 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_16, 312, 331, tb_16, encSegEq_sound hTxt_16⟩

private abbrev sl_17 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 408).take 24
private def tb_17 : ByteArray :=
  ByteArray.mk #[
  5, 0, 1, 0, 0, 0, 0, 0, 183, 2, 0, 0, 0, 0, 0, 0, 21, 7, 4, 0, 0, 0, 0, 0, 191, 21, 0, 0, 0, 0, 0, 0, 159,
  117, 0, 0, 0, 0, 0, 0, 191, 81, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 189, 32, 8, 0, 0, 0, 0, 0, 191, 22, 0, 0, 0, 0, 0, 0, 103, 6, 0, 0, 32, 0, 0, 0, 121, 165, 248,
  255, 0, 0, 0, 0, 15, 86, 0, 0, 0, 0, 0, 0, 191, 37, 0, 0, 0, 0, 0, 0, 47, 149, 0, 0, 0, 0, 0, 0, 173, 86, 1,
  0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0]
private theorem hTxt_17 : encSegEq labelWitness.finalLabels 331 sl_17 tb_17 349 = true := by
  decide +kernel
def txtSub_17 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_17, 331, 349, tb_17, encSegEq_sound hTxt_17⟩

private abbrev sl_18 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 432).take 24
private def tb_18 : ByteArray :=
  ByteArray.mk #[
  7, 2, 0, 0, 255, 255, 255, 255, 15, 113, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  173, 81, 1, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 189, 32,
  7, 0, 0, 0, 0, 0, 103, 1, 0, 0, 32, 0, 0, 0, 121, 165, 248, 255, 0, 0, 0, 0, 15, 81, 0, 0, 0, 0, 0, 0, 191,
  37, 0, 0, 0, 0, 0, 0, 47, 149, 0, 0, 0, 0, 0, 0, 173, 81, 1, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 7, 2, 0,
  0, 255, 255, 255, 255, 103, 4, 0, 0, 32, 0, 0, 0]
private theorem hTxt_18 : encSegEq labelWitness.finalLabels 349 sl_18 tb_18 367 = true := by
  decide +kernel
def txtSub_18 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_18, 349, 367, tb_18, encSegEq_sound hTxt_18⟩

private abbrev sl_19 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 456).take 24
private def tb_19 : ByteArray :=
  ByteArray.mk #[
  79, 36, 0, 0, 0, 0, 0, 0, 121, 160, 240, 255, 0, 0, 0, 0, 123, 64, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0,
  149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 240, 255, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0,
  123, 80, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 21, 3, 3, 0, 0, 0, 0, 0, 121,
  161, 232, 255, 0, 0, 0, 0, 63, 49, 0, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 183, 1, 0, 0, 0, 0, 0, 0, 121,
  160, 240, 255, 0, 0, 0, 0, 123, 16, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0]
private theorem hTxt_19 : encSegEq labelWitness.finalLabels 367 sl_19 tb_19 387 = true := by
  decide +kernel
def txtSub_19 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_19, 367, 387, tb_19, encSegEq_sound hTxt_19⟩

private abbrev sl_20 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 480).take 24
private def tb_20 : ByteArray :=
  ByteArray.mk #[
  191, 22, 0, 0, 0, 0, 0, 0, 191, 39, 0, 0, 0, 0, 0, 0, 191, 56, 0, 0, 0, 0, 0, 0, 191, 73, 0, 0, 0, 0, 0, 0,
  21, 8, 36, 0, 0, 0, 0, 0, 21, 6, 32, 0, 0, 0, 0, 0, 21, 7, 28, 0, 0, 0, 0, 0, 191, 97, 0, 0, 0, 0, 0, 0, 79,
  113, 0, 0, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 189, 81, 16, 0, 0, 0, 0, 0, 191, 164, 0, 0, 0, 0, 0,
  0, 7, 4, 0, 0, 240, 255, 255, 255, 191, 97, 0, 0, 0, 0, 0, 0, 191, 114, 0, 0, 0, 0, 0, 0, 191, 131, 0, 0, 0,
  0, 0, 0, 133, 16, 0, 0, 29, 255, 255, 255, 191, 1, 0, 0, 0, 0, 0, 0, 85, 1, 4, 0, 0, 0, 0, 0]
private theorem hTxt_20 : encSegEq labelWitness.finalLabels 387 sl_20 tb_20 406 = true := by
  decide +kernel
def txtSub_20 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_20, 387, 406, tb_20, encSegEq_sound hTxt_20⟩

private abbrev sl_21 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 504).take 24
private def tb_21 : ByteArray :=
  ByteArray.mk #[
  121, 161, 240, 255, 0, 0, 0, 0, 123, 25, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0,
  121, 161, 248, 255, 0, 0, 0, 0, 123, 25, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0,
  47, 118, 0, 0, 0, 0, 0, 0, 21, 8, 2, 0, 0, 0, 0, 0, 63, 134, 0, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 183, 6,
  0, 0, 0, 0, 0, 0, 123, 105, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 9, 0,
  0, 0, 0, 0, 0]
private theorem hTxt_21 : encSegEq labelWitness.finalLabels 406 sl_21 tb_21 423 = true := by
  decide +kernel
def txtSub_21 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_21, 406, 423, tb_21, encSegEq_sound hTxt_21⟩

private abbrev sl_22 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 528).take 24
private def tb_22 : ByteArray :=
  ByteArray.mk #[
  183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 9, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149,
  0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 123, 89, 8, 0, 0, 0, 0, 0, 183, 0, 0,
  0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 191, 22, 0, 0, 0, 0, 0, 0, 123, 42, 232, 255, 0, 0, 0, 0, 123, 58,
  184, 255, 0, 0, 0, 0, 123, 74, 176, 255, 0, 0, 0, 0, 123, 90, 224, 255, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0,
  0, 0, 121, 0, 0, 0, 0, 0, 0, 0, 123, 10, 200, 255, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0, 0, 121, 0, 8, 0,
  0, 0, 0, 0, 123, 10, 216, 255, 0, 0, 0, 0, 121, 161, 224, 255, 0, 0, 0, 0]
private theorem hTxt_22 : encSegEq labelWitness.finalLabels 423 sl_22 tb_22 445 = true := by
  decide +kernel
def txtSub_22 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_22, 423, 445, tb_22, encSegEq_sound hTxt_22⟩

private abbrev sl_23 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 552).take 24
private def tb_23 : ByteArray :=
  ByteArray.mk #[
  121, 17, 16, 0, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0, 0, 121, 0, 24, 0, 0, 0, 0, 0, 123, 10, 208, 255, 0,
  0, 0, 0, 191, 23, 0, 0, 0, 0, 0, 0, 121, 165, 208, 255, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 173, 87, 1, 0,
  0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 123, 10, 192, 255, 0, 0, 0, 0, 121, 165, 208, 255, 0, 0, 0, 0, 61, 87,
  148, 0, 0, 0, 0, 0, 121, 161, 232, 255, 0, 0, 0, 0, 7, 1, 0, 0, 32, 0, 0, 0, 191, 114, 0, 0, 0, 0, 0, 0, 39,
  2, 0, 0, 48, 0, 0, 0, 15, 33, 0, 0, 0, 0, 0, 0, 113, 24, 0, 0, 0, 0, 0, 0, 113, 16, 1, 0, 0, 0, 0, 0, 123, 10,
  168, 255, 0, 0, 0, 0, 113, 18, 2, 0, 0, 0, 0, 0]
private theorem hTxt_23 : encSegEq labelWitness.finalLabels 445 sl_23 tb_23 466 = true := by
  decide +kernel
def txtSub_23 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_23, 445, 466, tb_23, encSegEq_sound hTxt_23⟩

private abbrev sl_24 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 576).take 24
private def tb_24 : ByteArray :=
  ByteArray.mk #[
  121, 19, 8, 0, 0, 0, 0, 0, 121, 16, 16, 0, 0, 0, 0, 0, 123, 10, 160, 255, 0, 0, 0, 0, 121, 25, 32, 0, 0, 0, 0,
  0, 121, 16, 40, 0, 0, 0, 0, 0, 123, 10, 152, 255, 0, 0, 0, 0, 87, 2, 0, 0, 1, 0, 0, 0, 85, 2, 127, 0, 0, 0, 0,
  0, 21, 8, 2, 0, 0, 0, 0, 0, 21, 8, 1, 0, 1, 0, 0, 0, 85, 8, 120, 0, 4, 0, 0, 0, 121, 160, 160, 255, 0, 0, 0,
  0, 181, 0, 118, 0, 0, 0, 0, 0, 181, 9, 117, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 16, 165, 212, 0, 0, 0, 0, 232, 0,
  0, 0, 45, 89, 114, 0, 0, 0, 0, 0, 191, 165, 0, 0, 0, 0, 0, 0]
private theorem hTxt_24 : encSegEq labelWitness.finalLabels 466 sl_24 tb_24 484 = true := by
  decide +kernel
def txtSub_24 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_24, 466, 484, tb_24, encSegEq_sound hTxt_24⟩

private abbrev sl_25 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 600).take 24
private def tb_25 : ByteArray :=
  ByteArray.mk #[
  7, 5, 0, 0, 240, 255, 255, 255, 191, 97, 0, 0, 0, 0, 0, 0, 191, 50, 0, 0, 0, 0, 0, 0, 183, 3, 0, 0, 0, 0, 0,
  0, 121, 164, 216, 255, 0, 0, 0, 0, 133, 16, 0, 0, 184, 254, 255, 255, 191, 1, 0, 0, 0, 0, 0, 0, 85, 1, 100, 0,
  0, 0, 0, 0, 121, 160, 160, 255, 0, 0, 0, 0, 121, 165, 200, 255, 0, 0, 0, 0, 173, 80, 3, 0, 0, 0, 0, 0, 121,
  165, 200, 255, 0, 0, 0, 0, 123, 90, 160, 255, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 183, 5, 0, 0, 1, 0, 0, 0,
  183, 1, 0, 0, 1, 0, 0, 0, 29, 88, 1, 0, 0, 0, 0, 0, 183, 1, 0, 0, 0, 0, 0, 0, 21, 8, 7, 0, 1, 0, 0, 0]
private theorem hTxt_25 : encSegEq labelWitness.finalLabels 484 sl_25 tb_25 503 = true := by
  decide +kernel
def txtSub_25 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_25, 484, 503, tb_25, encSegEq_sound hTxt_25⟩

private abbrev sl_26 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 624).take 24
private def tb_26 : ByteArray :=
  ByteArray.mk #[
  121, 160, 168, 255, 0, 0, 0, 0, 21, 0, 2, 0, 0, 0, 0, 0, 121, 168, 184, 255, 0, 0, 0, 0, 5, 0, 15, 0, 0, 0, 0,
  0, 123, 26, 192, 255, 0, 0, 0, 0, 121, 168, 176, 255, 0, 0, 0, 0, 5, 0, 12, 0, 0, 0, 0, 0, 121, 160, 168, 255,
  0, 0, 0, 0, 183, 5, 0, 0, 0, 0, 0, 0, 183, 1, 0, 0, 1, 0, 0, 0, 29, 80, 1, 0, 0, 0, 0, 0, 183, 1, 0, 0, 0, 0,
  0, 0, 121, 160, 168, 255, 0, 0, 0, 0, 21, 0, 3, 0, 0, 0, 0, 0, 123, 26, 192, 255, 0, 0, 0, 0, 121, 168, 176,
  255, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0]
private theorem hTxt_26 : encSegEq labelWitness.finalLabels 503 sl_26 tb_26 520 = true := by
  decide +kernel
def txtSub_26 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_26, 503, 520, tb_26, encSegEq_sound hTxt_26⟩

private abbrev sl_27 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 648).take 24
private def tb_27 : ByteArray :=
  ByteArray.mk #[
  123, 26, 192, 255, 0, 0, 0, 0, 121, 168, 184, 255, 0, 0, 0, 0, 121, 98, 184, 0, 0, 0, 0, 0, 191, 164, 0, 0, 0,
  0, 0, 0, 7, 4, 0, 0, 240, 255, 255, 255, 121, 161, 160, 255, 0, 0, 0, 0, 183, 3, 0, 0, 64, 66, 15, 0, 133, 16,
  0, 0, 115, 255, 255, 255, 191, 1, 0, 0, 0, 0, 0, 0, 85, 1, 57, 0, 0, 0, 0, 0, 121, 161, 240, 255, 0, 0, 0, 0,
  15, 129, 0, 0, 0, 0, 0, 0, 45, 24, 48, 0, 0, 0, 0, 0, 121, 160, 152, 255, 0, 0, 0, 0, 173, 16, 2, 0, 0, 0, 0,
  0, 191, 18, 0, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 121, 162, 152, 255, 0, 0, 0, 0]
private theorem hTxt_27 : encSegEq labelWitness.finalLabels 520 sl_27 tb_27 538 = true := by
  decide +kernel
def txtSub_27 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_27, 520, 538, tb_27, encSegEq_sound hTxt_27⟩

private abbrev sl_28 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 672).take 24
private def tb_28 : ByteArray :=
  ByteArray.mk #[
  191, 164, 0, 0, 0, 0, 0, 0, 7, 4, 0, 0, 240, 255, 255, 255, 191, 145, 0, 0, 0, 0, 0, 0, 183, 3, 0, 0, 16, 39,
  0, 0, 133, 16, 0, 0, 100, 255, 255, 255, 191, 1, 0, 0, 0, 0, 0, 0, 85, 1, 31, 0, 0, 0, 0, 0, 121, 161, 240,
  255, 0, 0, 0, 0, 121, 160, 192, 255, 0, 0, 0, 0, 85, 0, 7, 0, 0, 0, 0, 0, 173, 145, 2, 0, 0, 0, 0, 0, 183, 1,
  0, 0, 1, 0, 0, 0, 5, 0, 6, 0, 0, 0, 0, 0, 191, 146, 0, 0, 0, 0, 0, 0, 31, 18, 0, 0, 0, 0, 0, 0, 191, 33, 0, 0,
  0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 15, 145, 0, 0, 0, 0, 0, 0, 45, 25, 13, 0, 0, 0, 0, 0]
private theorem hTxt_28 : encSegEq labelWitness.finalLabels 538 sl_28 tb_28 557 = true := by
  decide +kernel
def txtSub_28 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_28, 538, 557, tb_28, encSegEq_sound hTxt_28⟩

private abbrev sl_29 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 696).take 24
private def tb_29 : ByteArray :=
  ByteArray.mk #[
  191, 114, 0, 0, 0, 0, 0, 0, 103, 2, 0, 0, 4, 0, 0, 0, 191, 35, 0, 0, 0, 0, 0, 0, 7, 3, 0, 0, 16, 0, 0, 0, 15,
  99, 0, 0, 0, 0, 0, 0, 123, 19, 0, 0, 0, 0, 0, 0, 7, 2, 0, 0, 24, 0, 0, 0, 191, 97, 0, 0, 0, 0, 0, 0, 15, 33,
  0, 0, 0, 0, 0, 0, 121, 165, 160, 255, 0, 0, 0, 0, 123, 81, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 1, 0, 0, 0, 5, 0,
  136, 255, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 123,
  80, 40, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 161, 248, 255, 0, 0, 0, 0,
  121, 160, 224, 255, 0, 0, 0, 0]
private theorem hTxt_29 : encSegEq labelWitness.finalLabels 557 sl_29 tb_29 578 = true := by
  decide +kernel
def txtSub_29 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_29, 557, 578, tb_29, encSegEq_sound hTxt_29⟩

private def tc_1_16 := TextChunkWitness.compose txtSub_15 txtSub_16 rfl
private def tc_1_17 := TextChunkWitness.compose tc_1_16 txtSub_17 rfl
private def tc_1_18 := TextChunkWitness.compose tc_1_17 txtSub_18 rfl
private def tc_1_19 := TextChunkWitness.compose tc_1_18 txtSub_19 rfl
private def tc_1_20 := TextChunkWitness.compose tc_1_19 txtSub_20 rfl
private def tc_1_21 := TextChunkWitness.compose tc_1_20 txtSub_21 rfl
private def tc_1_22 := TextChunkWitness.compose tc_1_21 txtSub_22 rfl
private def tc_1_23 := TextChunkWitness.compose tc_1_22 txtSub_23 rfl
private def tc_1_24 := TextChunkWitness.compose tc_1_23 txtSub_24 rfl
private def tc_1_25 := TextChunkWitness.compose tc_1_24 txtSub_25 rfl
private def tc_1_26 := TextChunkWitness.compose tc_1_25 txtSub_26 rfl
private def tc_1_27 := TextChunkWitness.compose tc_1_26 txtSub_27 rfl
private def tc_1_28 := TextChunkWitness.compose tc_1_27 txtSub_28 rfl
private def tc_1_29 := TextChunkWitness.compose tc_1_28 txtSub_29 rfl

def txtGrp_1 : TextChunkWitness labelWitness.finalLabels 0 0 := tc_1_29

end Percolator.Matchers.Proofs.CertBytes
