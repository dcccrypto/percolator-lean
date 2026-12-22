import Percolator.Matchers.Proofs.CertBytes.ElfTextBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.ElfReplay

private abbrev sl_45 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1080).take 24
private def tb_45 : ByteArray :=
  ByteArray.mk #[
  191, 71, 0, 0, 0, 0, 0, 0, 123, 26, 80, 255, 0, 0, 0, 0, 183, 1, 0, 0, 0, 0, 0, 0, 85, 1, 138, 0, 0, 0, 0, 0,
  121, 161, 104, 255, 0, 0, 0, 0, 79, 113, 0, 0, 0, 0, 0, 0, 21, 1, 132, 0, 0, 0, 0, 0, 121, 161, 80, 255, 0, 0,
  0, 0, 79, 145, 0, 0, 0, 0, 0, 0, 21, 1, 126, 0, 0, 0, 0, 0, 121, 166, 168, 255, 0, 0, 0, 0, 119, 6, 0, 0, 1,
  0, 0, 0, 121, 160, 104, 255, 0, 0, 0, 0, 121, 165, 80, 255, 0, 0, 0, 0, 173, 80, 62, 0, 0, 0, 0, 0, 121, 160,
  104, 255, 0, 0, 0, 0, 121, 165, 80, 255, 0, 0, 0, 0, 93, 80, 1, 0, 0, 0, 0, 0]
private theorem hTxt_45 : encSegEq labelWitness.finalLabels 890 sl_45 tb_45 908 = true := by
  decide +kernel
def txtSub_45 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_45, 890, 908, tb_45, encSegEq_sound hTxt_45⟩

private abbrev sl_46 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1104).take 24
private def tb_46 : ByteArray :=
  ByteArray.mk #[
  189, 151, 58, 0, 0, 0, 0, 0, 121, 160, 80, 255, 0, 0, 0, 0, 47, 96, 0, 0, 0, 0, 0, 0, 123, 10, 144, 255, 0, 0,
  0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 146, 0, 0, 0, 0, 0, 0, 95, 82, 0, 0, 0, 0, 0, 0, 191, 147, 0, 0,
  0, 0, 0, 0, 119, 3, 0, 0, 32, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 100, 0, 0, 0, 0, 0, 0, 95, 84,
  0, 0, 0, 0, 0, 0, 191, 101, 0, 0, 0, 0, 0, 0, 119, 5, 0, 0, 32, 0, 0, 0, 191, 33, 0, 0, 0, 0, 0, 0, 47, 65, 0,
  0, 0, 0, 0, 0, 47, 82, 0, 0, 0, 0, 0, 0, 47, 52, 0, 0, 0, 0, 0, 0, 191, 48, 0, 0, 0, 0, 0, 0, 47, 80, 0, 0, 0,
  0, 0, 0, 123, 10, 120, 255, 0, 0, 0, 0, 119, 1, 0, 0, 32, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255]
private theorem hTxt_46 : encSegEq labelWitness.finalLabels 908 sl_46 tb_46 931 = true := by
  decide +kernel
def txtSub_46 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_46, 908, 931, tb_46, encSegEq_sound hTxt_46⟩

private abbrev sl_47 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1128).take 24
private def tb_47 : ByteArray :=
  ByteArray.mk #[
  191, 35, 0, 0, 0, 0, 0, 0, 95, 83, 0, 0, 0, 0, 0, 0, 15, 49, 0, 0, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255,
  255, 191, 67, 0, 0, 0, 0, 0, 0, 95, 83, 0, 0, 0, 0, 0, 0, 15, 49, 0, 0, 0, 0, 0, 0, 119, 2, 0, 0, 32, 0, 0, 0,
  121, 160, 120, 255, 0, 0, 0, 0, 15, 2, 0, 0, 0, 0, 0, 0, 119, 4, 0, 0, 32, 0, 0, 0, 15, 66, 0, 0, 0, 0, 0, 0,
  119, 1, 0, 0, 32, 0, 0, 0, 15, 18, 0, 0, 0, 0, 0, 0, 121, 163, 144, 255, 0, 0, 0, 0, 15, 35, 0, 0, 0, 0, 0, 0,
  191, 148, 0, 0, 0, 0, 0, 0, 47, 100, 0, 0, 0, 0, 0, 0, 191, 165, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 232, 255, 255,
  255, 123, 106, 232, 255, 0, 0, 0, 0, 122, 10, 240, 255, 0, 0, 0, 0, 122, 10, 248, 255, 0, 16, 0, 0, 121, 161,
  104, 255, 0, 0, 0, 0]
private theorem hTxt_47 : encSegEq labelWitness.finalLabels 931 sl_47 tb_47 955 = true := by
  decide +kernel
def txtSub_47 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_47, 931, 955, tb_47, encSegEq_sound hTxt_47⟩

private abbrev sl_48 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1152).take 24
private def tb_48 : ByteArray :=
  ByteArray.mk #[
  191, 114, 0, 0, 0, 0, 0, 0, 133, 16, 0, 0, 154, 252, 255, 255, 191, 1, 0, 0, 0, 0, 0, 0, 121, 160, 168, 255,
  0, 0, 0, 0, 191, 0, 0, 0, 0, 0, 0, 0, 31, 16, 0, 0, 0, 0, 0, 0, 191, 1, 0, 0, 0, 0, 0, 0, 121, 162, 168, 255,
  0, 0, 0, 0, 31, 98, 0, 0, 0, 0, 0, 0, 191, 19, 0, 0, 0, 0, 0, 0, 191, 36, 0, 0, 0, 0, 0, 0, 5, 0, 72, 0, 0, 0,
  0, 0, 121, 160, 168, 255, 0, 0, 0, 0, 31, 96, 0, 0, 0, 0, 0, 0, 123, 10, 96, 255, 0, 0, 0, 0, 121, 160, 104,
  255, 0, 0, 0, 0, 47, 96, 0, 0, 0, 0, 0, 0, 123, 10, 160, 255, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255,
  191, 114, 0, 0, 0, 0, 0, 0, 95, 82, 0, 0, 0, 0, 0, 0, 191, 115, 0, 0, 0, 0, 0, 0, 119, 3, 0, 0, 32, 0, 0, 0]
private theorem hTxt_48 : encSegEq labelWitness.finalLabels 955 sl_48 tb_48 978 = true := by
  decide +kernel
def txtSub_48 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_48, 955, 978, tb_48, encSegEq_sound hTxt_48⟩

private abbrev sl_49 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1176).take 24
private def tb_49 : ByteArray :=
  ByteArray.mk #[
  180, 5, 0, 0, 255, 255, 255, 255, 191, 100, 0, 0, 0, 0, 0, 0, 95, 84, 0, 0, 0, 0, 0, 0, 191, 101, 0, 0, 0, 0,
  0, 0, 119, 5, 0, 0, 32, 0, 0, 0, 191, 33, 0, 0, 0, 0, 0, 0, 47, 65, 0, 0, 0, 0, 0, 0, 47, 82, 0, 0, 0, 0, 0,
  0, 47, 52, 0, 0, 0, 0, 0, 0, 191, 48, 0, 0, 0, 0, 0, 0, 47, 80, 0, 0, 0, 0, 0, 0, 123, 10, 88, 255, 0, 0, 0,
  0, 119, 1, 0, 0, 32, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 35, 0, 0, 0, 0, 0, 0, 95, 83, 0, 0, 0, 0,
  0, 0, 15, 49, 0, 0, 0, 0, 0, 0, 180, 5, 0, 0, 255, 255, 255, 255, 191, 67, 0, 0, 0, 0, 0, 0, 95, 83, 0, 0, 0,
  0, 0, 0, 15, 49, 0, 0, 0, 0, 0, 0, 119, 2, 0, 0, 32, 0, 0, 0, 121, 160, 88, 255, 0, 0, 0, 0, 15, 2, 0, 0, 0,
  0, 0, 0]
private theorem hTxt_49 : encSegEq labelWitness.finalLabels 978 sl_49 tb_49 1002 = true := by
  decide +kernel
def txtSub_49 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_49, 978, 1002, tb_49, encSegEq_sound hTxt_49⟩

private abbrev sl_50 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1200).take 24
private def tb_50 : ByteArray :=
  ByteArray.mk #[
  119, 4, 0, 0, 32, 0, 0, 0, 15, 66, 0, 0, 0, 0, 0, 0, 119, 1, 0, 0, 32, 0, 0, 0, 15, 18, 0, 0, 0, 0, 0, 0, 121,
  163, 160, 255, 0, 0, 0, 0, 15, 35, 0, 0, 0, 0, 0, 0, 191, 116, 0, 0, 0, 0, 0, 0, 47, 100, 0, 0, 0, 0, 0, 0,
  191, 165, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 232, 255, 255, 255, 123, 106, 232, 255, 0, 0, 0, 0, 122, 10, 240, 255,
  0, 0, 0, 0, 122, 10, 248, 255, 0, 16, 0, 0, 121, 161, 80, 255, 0, 0, 0, 0, 191, 146, 0, 0, 0, 0, 0, 0, 133,
  16, 0, 0, 93, 252, 255, 255, 191, 1, 0, 0, 0, 0, 0, 0, 121, 160, 168, 255, 0, 0, 0, 0, 191, 0, 0, 0, 0, 0, 0,
  0, 31, 16, 0, 0, 0, 0, 0, 0, 191, 1, 0, 0, 0, 0, 0, 0, 121, 163, 96, 255, 0, 0, 0, 0, 191, 20, 0, 0, 0, 0, 0,
  0, 5, 0, 13, 0, 0, 0, 0, 0]
private theorem hTxt_50 : encSegEq labelWitness.finalLabels 1002 sl_50 tb_50 1026 = true := by
  decide +kernel
def txtSub_50 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_50, 1002, 1026, tb_50, encSegEq_sound hTxt_50⟩

private abbrev sl_51 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1224).take 24
private def tb_51 : ByteArray :=
  ByteArray.mk #[
  121, 163, 168, 255, 0, 0, 0, 0, 121, 164, 168, 255, 0, 0, 0, 0, 5, 0, 10, 0, 0, 0, 0, 0, 121, 163, 168, 255,
  0, 0, 0, 0, 121, 164, 168, 255, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 121, 165,
  104, 255, 0, 0, 0, 0, 123, 80, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 163,
  168, 255, 0, 0, 0, 0, 121, 164, 168, 255, 0, 0, 0, 0, 191, 165, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 208, 255, 255,
  255, 123, 138, 208, 255, 0, 0, 0, 0, 121, 160, 176, 255, 0, 0, 0, 0, 123, 10, 216, 255, 0, 0, 0, 0, 122, 10,
  224, 255, 0, 0, 0, 0]
private theorem hTxt_51 : encSegEq labelWitness.finalLabels 1026 sl_51 tb_51 1045 = true := by
  decide +kernel
def txtSub_51 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_51, 1026, 1045, tb_51, encSegEq_sound hTxt_51⟩

private abbrev sl_52 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1248).take 24
private def tb_52 : ByteArray :=
  ByteArray.mk #[
  121, 160, 152, 255, 0, 0, 0, 0, 123, 10, 232, 255, 0, 0, 0, 0, 121, 161, 200, 255, 0, 0, 0, 0, 121, 162, 192,
  255, 0, 0, 0, 0, 133, 16, 0, 0, 151, 253, 255, 255, 191, 1, 0, 0, 0, 0, 0, 0, 85, 1, 11, 0, 0, 0, 0, 0, 121,
  160, 128, 255, 0, 0, 0, 0, 98, 0, 96, 0, 77, 82, 69, 84, 121, 160, 128, 255, 0, 0, 0, 0, 98, 0, 100, 0, 0, 0,
  0, 0, 121, 160, 128, 255, 0, 0, 0, 0, 121, 165, 184, 255, 0, 0, 0, 0, 123, 80, 104, 0, 0, 0, 0, 0, 121, 160,
  136, 255, 0, 0, 0, 0, 122, 0, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 161,
  248, 255, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 123, 16, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0]
private theorem hTxt_52 : encSegEq labelWitness.finalLabels 1045 sl_52 tb_52 1067 = true := by
  decide +kernel
def txtSub_52 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_52, 1045, 1067, tb_52, encSegEq_sound hTxt_52⟩

private abbrev sl_53 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1272).take 24
private def tb_53 : ByteArray :=
  ByteArray.mk #[
  149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 122, 0, 8, 0, 103, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0,
  0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 122, 0, 8, 0, 201, 0, 0, 0, 183, 0, 0, 0, 1, 0,
  0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 122, 0, 8, 0, 201, 0, 0, 0, 183, 0, 0, 0, 1,
  0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0,
  0, 0, 123, 80, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0,
  0, 0]
private theorem hTxt_53 : encSegEq labelWitness.finalLabels 1067 sl_53 tb_53 1087 = true := by
  decide +kernel
def txtSub_53 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_53, 1067, 1087, tb_53, encSegEq_sound hTxt_53⟩

private abbrev sl_54 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1296).take 24
private def tb_54 : ByteArray :=
  ByteArray.mk #[
  24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 123, 80, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0,
  0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 123, 80, 8,
  0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 122, 0, 8,
  0, 200, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 122, 0,
  8, 0, 100, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 24, 5,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 123, 80, 8, 0, 0, 0, 0, 0]
private theorem hTxt_54 : encSegEq labelWitness.finalLabels 1087 sl_54 tb_54 1110 = true := by
  decide +kernel
def txtSub_54 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_54, 1087, 1110, tb_54, encSegEq_sound hTxt_54⟩

private abbrev sl_55 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1320).take 24
private def tb_55 : ByteArray :=
  ByteArray.mk #[
  183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18, 0, 0, 0, 123, 80, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121,
  160, 136, 255, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 123, 80, 8, 0, 0, 0, 0, 0, 183, 0,
  0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 122, 0, 8, 0, 109, 0, 0, 0, 183,
  0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 121, 160, 136, 255, 0, 0, 0, 0, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 3, 0, 0, 0, 123, 80, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0]
private theorem hTxt_55 : encSegEq labelWitness.finalLabels 1110 sl_55 tb_55 1133 = true := by
  decide +kernel
def txtSub_55 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_55, 1110, 1133, tb_55, encSegEq_sound hTxt_55⟩

private abbrev sl_56 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1344).take 24
private def tb_56 : ByteArray :=
  ByteArray.mk #[
  149, 0, 0, 0, 0, 0, 0, 0, 191, 22, 0, 0, 0, 0, 0, 0, 191, 39, 0, 0, 0, 0, 0, 0, 121, 104, 0, 0, 0, 0, 0, 0,
  165, 8, 131, 0, 2, 0, 0, 0, 191, 97, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 8, 0, 0, 0, 133, 16, 0, 0, 206, 251, 255,
  255, 191, 9, 0, 0, 0, 0, 0, 0, 191, 145, 0, 0, 0, 0, 0, 0, 133, 16, 0, 0, 203, 251, 255, 255, 191, 1, 0, 0, 0,
  0, 0, 0, 191, 130, 0, 0, 0, 0, 0, 0, 7, 2, 0, 0, 254, 255, 255, 255, 133, 16, 0, 0, 211, 251, 255, 255, 191,
  1, 0, 0, 0, 0, 0, 0, 121, 18, 0, 0, 0, 0, 0, 0, 113, 99, 8, 0, 0, 0, 0, 0, 85, 3, 114, 0, 255, 0, 0, 0, 113,
  147, 0, 0, 0, 0, 0, 0, 85, 3, 109, 0, 255, 0, 0, 0]
private theorem hTxt_56 : encSegEq labelWitness.finalLabels 1133 sl_56 tb_56 1154 = true := by
  decide +kernel
def txtSub_56 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_56, 1133, 1154, tb_56, encSegEq_sound hTxt_56⟩

private abbrev sl_57 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1368).take 24
private def tb_57 : ByteArray :=
  ByteArray.mk #[
  165, 2, 103, 0, 28, 0, 0, 0, 113, 147, 1, 0, 0, 0, 0, 0, 21, 3, 96, 0, 0, 0, 0, 0, 113, 99, 10, 0, 0, 0, 0, 0,
  21, 3, 89, 0, 0, 0, 0, 0, 191, 19, 0, 0, 0, 0, 0, 0, 7, 3, 0, 0, 8, 0, 0, 0, 15, 35, 0, 0, 0, 0, 0, 0, 121,
  98, 48, 0, 0, 0, 0, 0, 121, 52, 0, 0, 0, 0, 0, 0, 183, 5, 0, 0, 1, 0, 0, 0, 29, 66, 1, 0, 0, 0, 0, 0, 183, 5,
  0, 0, 0, 0, 0, 0, 29, 66, 1, 0, 0, 0, 0, 0, 5, 0, 17, 0, 0, 0, 0, 0, 121, 98, 56, 0, 0, 0, 0, 0, 121, 52, 8,
  0, 0, 0, 0, 0]
private theorem hTxt_57 : encSegEq labelWitness.finalLabels 1154 sl_57 tb_57 1171 = true := by
  decide +kernel
def txtSub_57 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_57, 1154, 1171, tb_57, encSegEq_sound hTxt_57⟩

private abbrev sl_58 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1392).take 24
private def tb_58 : ByteArray :=
  ByteArray.mk #[
  29, 66, 2, 0, 0, 0, 0, 0, 183, 5, 0, 0, 0, 0, 0, 0, 5, 0, 12, 0, 0, 0, 0, 0, 121, 98, 64, 0, 0, 0, 0, 0, 121,
  52, 16, 0, 0, 0, 0, 0, 29, 66, 2, 0, 0, 0, 0, 0, 183, 5, 0, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 0, 121, 98,
  72, 0, 0, 0, 0, 0, 121, 51, 24, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 29, 50, 1, 0, 0, 0, 0, 0, 183, 0, 0,
  0, 0, 0, 0, 0, 191, 2, 0, 0, 0, 0, 0, 0, 191, 37, 0, 0, 0, 0, 0, 0, 21, 5, 56, 0, 0, 0, 0, 0]
private theorem hTxt_58 : encSegEq labelWitness.finalLabels 1171 sl_58 tb_58 1187 = true := by
  decide +kernel
def txtSub_58 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_58, 1171, 1187, tb_58, encSegEq_sound hTxt_58⟩

private abbrev sl_59 : List LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1416).take 24
private def tb_59 : ByteArray :=
  ByteArray.mk #[
  121, 98, 88, 0, 0, 0, 0, 0, 85, 2, 49, 0, 16, 1, 0, 0, 97, 98, 96, 0, 0, 0, 0, 0, 85, 2, 44, 0, 77, 82, 69,
  84, 121, 146, 8, 0, 0, 0, 0, 0, 121, 99, 240, 0, 0, 0, 0, 0, 183, 4, 0, 0, 1, 0, 0, 0, 29, 50, 1, 0, 0, 0, 0,
  0, 183, 4, 0, 0, 0, 0, 0, 0, 29, 50, 1, 0, 0, 0, 0, 0, 5, 0, 17, 0, 0, 0, 0, 0, 121, 146, 16, 0, 0, 0, 0, 0,
  121, 99, 248, 0, 0, 0, 0, 0, 29, 50, 2, 0, 0, 0, 0, 0, 183, 4, 0, 0, 0, 0, 0, 0, 5, 0, 12, 0, 0, 0, 0, 0, 121,
  146, 24, 0, 0, 0, 0, 0]
private theorem hTxt_59 : encSegEq labelWitness.finalLabels 1187 sl_59 tb_59 1204 = true := by
  decide +kernel
def txtSub_59 : TextChunkWitness labelWitness.finalLabels 0 0 :=
  ⟨sl_59, 1187, 1204, tb_59, encSegEq_sound hTxt_59⟩

private def tc_3_46 := TextChunkWitness.compose txtSub_45 txtSub_46 rfl
private def tc_3_47 := TextChunkWitness.compose tc_3_46 txtSub_47 rfl
private def tc_3_48 := TextChunkWitness.compose tc_3_47 txtSub_48 rfl
private def tc_3_49 := TextChunkWitness.compose tc_3_48 txtSub_49 rfl
private def tc_3_50 := TextChunkWitness.compose tc_3_49 txtSub_50 rfl
private def tc_3_51 := TextChunkWitness.compose tc_3_50 txtSub_51 rfl
private def tc_3_52 := TextChunkWitness.compose tc_3_51 txtSub_52 rfl
private def tc_3_53 := TextChunkWitness.compose tc_3_52 txtSub_53 rfl
private def tc_3_54 := TextChunkWitness.compose tc_3_53 txtSub_54 rfl
private def tc_3_55 := TextChunkWitness.compose tc_3_54 txtSub_55 rfl
private def tc_3_56 := TextChunkWitness.compose tc_3_55 txtSub_56 rfl
private def tc_3_57 := TextChunkWitness.compose tc_3_56 txtSub_57 rfl
private def tc_3_58 := TextChunkWitness.compose tc_3_57 txtSub_58 rfl
private def tc_3_59 := TextChunkWitness.compose tc_3_58 txtSub_59 rfl

def txtGrp_3 : TextChunkWitness labelWitness.finalLabels 0 0 := tc_3_59

end Percolator.Matchers.Proofs.CertBytes
