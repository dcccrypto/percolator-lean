import Percolator.Matchers.Proofs.CertBytes.ElfTextBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.ElfReplay

private abbrev sl_60 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1440).take 24
private def tb_60 : ByteArray :=
  ByteArray.mk #[
  121, 99, 0, 1, 0, 0, 0, 0, 29, 50, 2, 0, 0, 0, 0, 0, 183, 4, 0, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 0, 121,
  146, 32, 0, 0, 0, 0, 0, 121, 99, 8, 1, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 29, 50, 1, 0, 0, 0, 0, 0, 183, 0,
  0, 0, 0, 0, 0, 0, 191, 2, 0, 0, 0, 0, 0, 0, 191, 36, 0, 0, 0, 0, 0, 0, 21, 4, 16, 0, 0, 0, 0, 0, 113, 18, 9,
  0, 0, 0, 0, 0, 121, 19, 12, 0, 0, 0, 0, 0, 121, 20, 20, 0, 0, 0, 0, 0, 121, 17, 28, 0, 0, 0, 0, 0, 37, 3, 8,
  0, 16, 39, 0, 0]
private theorem hTxt_60 : encSegEq labelWitness.finalLabels 1204 sl_60 tb_60 1221 = true := by
  decide +kernel
def txtSub_60 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_60, 1204, 1221, tb_60, encSegEq_sound hTxt_60⟩

private abbrev sl_61 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1464).take 24
private def tb_61 : ByteArray :=
  ByteArray.mk #[
  181, 1, 7, 0, 0, 0, 0, 0, 115, 38, 40, 1, 0, 0, 0, 0, 123, 54, 16, 1, 0, 0, 0, 0, 123, 70, 24, 1, 0, 0, 0, 0,
  123, 22, 32, 1, 0, 0, 0, 0, 122, 7, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122,
  7, 8, 0, 103, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 7, 8, 0, 111, 0, 0, 0, 183, 0,
  0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 7, 8, 0, 100, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0,
  0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0]
private theorem hTxt_61 : encSegEq labelWitness.finalLabels 1221 sl_61 tb_61 1241 = true := by
  decide +kernel
def txtSub_61 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_61, 1221, 1241, tb_61, encSegEq_sound hTxt_61⟩

private abbrev sl_62 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1488).take 24
private def tb_62 : ByteArray :=
  ByteArray.mk #[
  183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 123, 87,
  8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
  0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 8, 0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24,
  5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0,
  0, 0, 0, 0, 0, 122, 7, 8, 0, 109, 0, 0, 0]
private theorem hTxt_62 : encSegEq labelWitness.finalLabels 1241 sl_62 tb_62 1264 = true := by
  decide +kernel
def txtSub_62 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_62, 1241, 1264, tb_62, encSegEq_sound hTxt_62⟩

private abbrev sl_63 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1512).take 24
private def tb_63 : ByteArray :=
  ByteArray.mk #[
  183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 7, 8, 0, 109, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149,
  0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0, 183, 0, 0,
  0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 21, 3, 6, 0, 0, 0, 0, 0, 191, 20, 0, 0, 0, 0, 0, 0, 15, 36, 0, 0, 0,
  0, 0, 0, 122, 4, 0, 0, 0, 0, 0, 0, 7, 2, 0, 0, 8, 0, 0, 0, 7, 3, 0, 0, 255, 255, 255, 255, 5, 0, 249, 255, 0,
  0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0]
private theorem hTxt_63 : encSegEq labelWitness.finalLabels 1264 sl_63 tb_63 1283 = true := by
  decide +kernel
def txtSub_63 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_63, 1264, 1283, tb_63, encSegEq_sound hTxt_63⟩

private abbrev sl_64 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1536).take 24
private def tb_64 : ByteArray :=
  ByteArray.mk #[
  61, 67, 13, 0, 0, 0, 0, 0, 191, 54, 0, 0, 0, 0, 0, 0, 103, 6, 0, 0, 3, 0, 0, 0, 191, 39, 0, 0, 0, 0, 0, 0, 15,
  103, 0, 0, 0, 0, 0, 0, 121, 119, 0, 0, 0, 0, 0, 0, 181, 7, 4, 0, 0, 0, 0, 0, 15, 22, 0, 0, 0, 0, 0, 0, 123,
  118, 0, 0, 0, 0, 0, 0, 7, 3, 0, 0, 1, 0, 0, 0, 5, 0, 245, 255, 0, 0, 0, 0, 122, 5, 8, 0, 103, 0, 0, 0, 183, 0,
  0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 5, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0,
  0, 0, 0, 0]
private theorem hTxt_64 : encSegEq labelWitness.finalLabels 1283 sl_64 tb_64 1300 = true := by
  decide +kernel
def txtSub_64 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_64, 1283, 1300, tb_64, encSegEq_sound hTxt_64⟩

private abbrev sl_65 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1560).take 24
private def tb_65 : ByteArray :=
  ByteArray.mk #[
  191, 22, 0, 0, 0, 0, 0, 0, 191, 39, 0, 0, 0, 0, 0, 0, 121, 104, 0, 0, 0, 0, 0, 0, 165, 8, 171, 0, 2, 0, 0, 0,
  191, 97, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 8, 0, 0, 0, 133, 16, 0, 0, 40, 251, 255, 255, 191, 9, 0, 0, 0, 0, 0, 0,
  191, 145, 0, 0, 0, 0, 0, 0, 133, 16, 0, 0, 37, 251, 255, 255, 191, 1, 0, 0, 0, 0, 0, 0, 191, 130, 0, 0, 0, 0,
  0, 0, 7, 2, 0, 0, 254, 255, 255, 255, 133, 16, 0, 0, 45, 251, 255, 255, 191, 8, 0, 0, 0, 0, 0, 0, 121, 129, 0,
  0, 0, 0, 0, 0, 113, 98, 8, 0, 0, 0, 0, 0, 85, 2, 154, 0, 255, 0, 0, 0, 113, 146, 0, 0, 0, 0, 0, 0, 85, 2, 149,
  0, 255, 0, 0, 0, 165, 1, 143, 0, 36, 0, 0, 0]
private theorem hTxt_65 : encSegEq labelWitness.finalLabels 1300 sl_65 tb_65 1321 = true := by
  decide +kernel
def txtSub_65 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_65, 1300, 1321, tb_65, encSegEq_sound hTxt_65⟩

private abbrev sl_66 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1584).take 24
private def tb_66 : ByteArray :=
  ByteArray.mk #[
  113, 98, 9, 0, 0, 0, 0, 0, 21, 2, 136, 0, 0, 0, 0, 0, 113, 146, 1, 0, 0, 0, 0, 0, 21, 2, 129, 0, 0, 0, 0, 0,
  113, 98, 10, 0, 0, 0, 0, 0, 21, 2, 122, 0, 0, 0, 0, 0, 191, 130, 0, 0, 0, 0, 0, 0, 7, 2, 0, 0, 8, 0, 0, 0, 15,
  18, 0, 0, 0, 0, 0, 0, 121, 99, 48, 0, 0, 0, 0, 0, 121, 36, 0, 0, 0, 0, 0, 0, 183, 5, 0, 0, 1, 0, 0, 0, 29, 67,
  1, 0, 0, 0, 0, 0, 183, 5, 0, 0, 0, 0, 0, 0, 29, 67, 1, 0, 0, 0, 0, 0, 5, 0, 17, 0, 0, 0, 0, 0, 121, 99, 56, 0,
  0, 0, 0, 0]
private theorem hTxt_66 : encSegEq labelWitness.finalLabels 1321 sl_66 tb_66 1338 = true := by
  decide +kernel
def txtSub_66 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_66, 1321, 1338, tb_66, encSegEq_sound hTxt_66⟩

private abbrev sl_67 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1608).take 24
private def tb_67 : ByteArray :=
  ByteArray.mk #[
  121, 36, 8, 0, 0, 0, 0, 0, 29, 67, 2, 0, 0, 0, 0, 0, 183, 5, 0, 0, 0, 0, 0, 0, 5, 0, 12, 0, 0, 0, 0, 0, 121,
  99, 64, 0, 0, 0, 0, 0, 121, 36, 16, 0, 0, 0, 0, 0, 29, 67, 2, 0, 0, 0, 0, 0, 183, 5, 0, 0, 0, 0, 0, 0, 5, 0,
  7, 0, 0, 0, 0, 0, 121, 99, 72, 0, 0, 0, 0, 0, 121, 34, 24, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 29, 35, 1,
  0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 191, 2, 0, 0, 0, 0, 0, 0, 191, 37, 0, 0, 0, 0, 0, 0, 21, 5, 89, 0, 0,
  0, 0, 0]
private theorem hTxt_67 : encSegEq labelWitness.finalLabels 1338 sl_67 tb_67 1355 = true := by
  decide +kernel
def txtSub_67 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_67, 1338, 1355, tb_67, encSegEq_sound hTxt_67⟩

private abbrev sl_68 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1632).take 24
private def tb_68 : ByteArray :=
  ByteArray.mk #[
  121, 98, 88, 0, 0, 0, 0, 0, 85, 2, 82, 0, 16, 1, 0, 0, 191, 98, 0, 0, 0, 0, 0, 0, 7, 2, 0, 0, 96, 0, 0, 0, 97,
  99, 96, 0, 0, 0, 0, 0, 85, 3, 73, 0, 0, 0, 0, 0, 113, 128, 9, 0, 0, 0, 0, 0, 123, 10, 232, 255, 0, 0, 0, 0,
  113, 128, 10, 0, 0, 0, 0, 0, 123, 10, 224, 255, 0, 0, 0, 0, 121, 128, 12, 0, 0, 0, 0, 0, 123, 10, 216, 255, 0,
  0, 0, 0, 121, 128, 20, 0, 0, 0, 0, 0, 123, 10, 208, 255, 0, 0, 0, 0, 121, 128, 28, 0, 0, 0, 0, 0, 123, 10,
  200, 255, 0, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0, 0, 165, 0, 58, 0, 1, 0, 0, 0, 121, 160, 224, 255, 0, 0, 0,
  0, 37, 0, 56, 0, 8, 0, 0, 0]
private theorem hTxt_68 : encSegEq labelWitness.finalLabels 1355 sl_68 tb_68 1375 = true := by
  decide +kernel
def txtSub_68 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_68, 1355, 1375, tb_68, encSegEq_sound hTxt_68⟩

private abbrev sl_69 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1656).take 24
private def tb_69 : ByteArray :=
  ByteArray.mk #[
  121, 163, 224, 255, 0, 0, 0, 0, 103, 3, 0, 0, 3, 0, 0, 0, 7, 3, 0, 0, 28, 0, 0, 0, 45, 19, 52, 0, 0, 0, 0, 0,
  121, 160, 216, 255, 0, 0, 0, 0, 37, 0, 47, 0, 16, 39, 0, 0, 121, 160, 200, 255, 0, 0, 0, 0, 181, 0, 42, 0, 0,
  0, 0, 0, 191, 33, 0, 0, 0, 0, 0, 0, 183, 2, 0, 0, 0, 0, 0, 0, 183, 3, 0, 0, 34, 0, 0, 0, 133, 16, 0, 0, 143,
  255, 255, 255, 98, 6, 96, 0, 77, 82, 69, 84, 98, 6, 100, 0, 0, 0, 0, 0, 121, 145, 8, 0, 0, 0, 0, 0, 123, 22,
  240, 0, 0, 0, 0, 0, 121, 145, 16, 0, 0, 0, 0, 0, 123, 22, 248, 0, 0, 0, 0, 0, 121, 145, 24, 0, 0, 0, 0, 0,
  123, 22, 0, 1, 0, 0, 0, 0]
private theorem hTxt_69 : encSegEq labelWitness.finalLabels 1375 sl_69 tb_69 1395 = true := by
  decide +kernel
def txtSub_69 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_69, 1375, 1395, tb_69, encSegEq_sound hTxt_69⟩

private abbrev sl_70 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1680).take 24
private def tb_70 : ByteArray :=
  ByteArray.mk #[
  121, 145, 32, 0, 0, 0, 0, 0, 123, 22, 8, 1, 0, 0, 0, 0, 121, 165, 216, 255, 0, 0, 0, 0, 123, 86, 16, 1, 0, 0,
  0, 0, 121, 165, 208, 255, 0, 0, 0, 0, 123, 86, 24, 1, 0, 0, 0, 0, 121, 165, 200, 255, 0, 0, 0, 0, 123, 86, 32,
  1, 0, 0, 0, 0, 121, 165, 232, 255, 0, 0, 0, 0, 115, 86, 40, 1, 0, 0, 0, 0, 121, 165, 224, 255, 0, 0, 0, 0,
  115, 86, 41, 1, 0, 0, 0, 0, 191, 97, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 48, 1, 0, 0, 191, 130, 0, 0, 0, 0, 0, 0, 7,
  2, 0, 0, 36, 0, 0, 0, 191, 165, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 240, 255, 255, 255, 183, 3, 0, 0, 0, 0, 0, 0,
  121, 164, 224, 255, 0, 0, 0, 0, 133, 16, 0, 0, 123, 255, 255, 255, 191, 1, 0, 0, 0, 0, 0, 0, 85, 1, 3, 0, 0,
  0, 0, 0]
private theorem hTxt_70 : encSegEq labelWitness.finalLabels 1395 sl_70 tb_70 1418 = true := by
  decide +kernel
def txtSub_70 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_70, 1395, 1418, tb_70, encSegEq_sound hTxt_70⟩

private abbrev sl_71 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1704).take 24
private def tb_71 : ByteArray :=
  ByteArray.mk #[
  122, 7, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 161, 248, 255, 0, 0, 0, 0,
  123, 23, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 7, 8, 0, 103, 0, 0, 0,
  183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 7, 8, 0, 103, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149,
  0, 0, 0, 0, 0, 0, 0, 122, 7, 8, 0, 103, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24, 5, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0]
private theorem hTxt_71 : encSegEq labelWitness.finalLabels 1418 sl_71 tb_71 1437 = true := by
  decide +kernel
def txtSub_71 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_71, 1418, 1437, tb_71, encSegEq_sound hTxt_71⟩

private abbrev sl_72 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1728).take 24
private def tb_72 : ByteArray :=
  ByteArray.mk #[
  183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 123, 87,
  8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18,
  0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 4, 0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24,
  5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0,
  0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0]
private theorem hTxt_72 : encSegEq labelWitness.finalLabels 1437 sl_72 tb_72 1461 = true := by
  decide +kernel
def txtSub_72 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_72, 1437, 1461, tb_72, encSegEq_sound hTxt_72⟩

private abbrev sl_73 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1752).take 24
private def tb_73 : ByteArray :=
  ByteArray.mk #[
  123, 87, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 3, 0, 0, 0, 123, 87, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 7, 8, 0,
  109, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 122, 7, 8, 0, 109, 0, 0, 0, 183, 0, 0, 0, 1,
  0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 123, 87, 8, 0, 0, 0, 0,
  0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0]
private theorem hTxt_73 : encSegEq labelWitness.finalLabels 1461 sl_73 tb_73 1480 = true := by
  decide +kernel
def txtSub_73 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_73, 1461, 1480, tb_73, encSegEq_sound hTxt_73⟩

private def tc_4_61 := TextChunkWitness.compose txtSub_60 txtSub_61 rfl
private def tc_4_62 := TextChunkWitness.compose tc_4_61 txtSub_62 rfl
private def tc_4_63 := TextChunkWitness.compose tc_4_62 txtSub_63 rfl
private def tc_4_64 := TextChunkWitness.compose tc_4_63 txtSub_64 rfl
private def tc_4_65 := TextChunkWitness.compose tc_4_64 txtSub_65 rfl
private def tc_4_66 := TextChunkWitness.compose tc_4_65 txtSub_66 rfl
private def tc_4_67 := TextChunkWitness.compose tc_4_66 txtSub_67 rfl
private def tc_4_68 := TextChunkWitness.compose tc_4_67 txtSub_68 rfl
private def tc_4_69 := TextChunkWitness.compose tc_4_68 txtSub_69 rfl
private def tc_4_70 := TextChunkWitness.compose tc_4_69 txtSub_70 rfl
private def tc_4_71 := TextChunkWitness.compose tc_4_70 txtSub_71 rfl
private def tc_4_72 := TextChunkWitness.compose tc_4_71 txtSub_72 rfl
private def tc_4_73 := TextChunkWitness.compose tc_4_72 txtSub_73 rfl

def txtGrp_4 : TextChunkWitness labelWitness.finalLabels 0 0 := tc_4_73

end Percolator.Matchers.Proofs.CertBytes
