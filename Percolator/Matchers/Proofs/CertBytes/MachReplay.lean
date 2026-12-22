import Percolator.Matchers.Proofs.CertBytes.MachCheck0
import Percolator.Matchers.Proofs.CertBytes.MachCheck1
import Percolator.Matchers.Proofs.CertBytes.MachCheck2
import Percolator.Matchers.Proofs.CertBytes.MachCheck3b
import Percolator.Matchers.Proofs.CertBytes.MachCheck3c
import Percolator.Matchers.Proofs.CertBytes.MachCheck4
import Percolator.Matchers.Proofs.CertBytes.MachCheck5

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.CertifiedEmission LeanSVM.Compiler.MachineReplay
open LeanSVM.Compiler.MachineReplayFast

def helperCertSpecs : List FuncCertSpec :=
  [helperCertSpec_0, helperCertSpec_1, helperCertSpec_2, helperCertSpec_3,
   helperCertSpec_4, helperCertSpec_5, helperCertSpec_6, helperCertSpec_7,
   helperCertSpec_8, helperCertSpec_9, helperCertSpec_10, helperCertSpec_11]

private theorem hFastH7 :
    helperCertSpec_7.checkFast optProg wholeInsns optProg.helpers[7]! 756 = true :=
  checkFast_of_parts helperCertSpec_7 optProg wholeInsns optProg.helpers[7]! 756 codeLitH7
    rfl hCodeH7 hPreH7 (list_all_split_4 pH7 _ 18 18 18 hBlkH7_1 hBlkH7_2 hBlkH7_3 hBlkH7_4)

private def mrEntry : FunctionReplay :=
  entryCertSpec.toFunctionReplay optProg wholeInsns optProg.entry 0 hFastEntry
private def mrH0 : FunctionReplay :=
  helperCertSpec_0.toFunctionReplay optProg wholeInsns optProg.helpers[0]! 85 hFastH0
private def mrH1 : FunctionReplay :=
  helperCertSpec_1.toFunctionReplay optProg wholeInsns optProg.helpers[1]! 100 hFastH1
private def mrH2 : FunctionReplay :=
  helperCertSpec_2.toFunctionReplay optProg wholeInsns optProg.helpers[2]! 112 hFastH2
private def mrH3 : FunctionReplay :=
  helperCertSpec_3.toFunctionReplay optProg wholeInsns optProg.helpers[3]! 201 hFastH3
private def mrH4 : FunctionReplay :=
  helperCertSpec_4.toFunctionReplay optProg wholeInsns optProg.helpers[4]! 222 hFastH4
private def mrH5 : FunctionReplay :=
  helperCertSpec_5.toFunctionReplay optProg wholeInsns optProg.helpers[5]! 480 hFastH5
private def mrH6 : FunctionReplay :=
  helperCertSpec_6.toFunctionReplay optProg wholeInsns optProg.helpers[6]! 539 hFastH6
private def mrH7 : FunctionReplay :=
  helperCertSpec_7.toFunctionReplay optProg wholeInsns optProg.helpers[7]! 756 hFastH7
private def mrH8 : FunctionReplay :=
  helperCertSpec_8.toFunctionReplay optProg wholeInsns optProg.helpers[8]! 1345 hFastH8
private def mrH9 : FunctionReplay :=
  helperCertSpec_9.toFunctionReplay optProg wholeInsns optProg.helpers[9]! 1523 hFastH9
private def mrH10 : FunctionReplay :=
  helperCertSpec_10.toFunctionReplay optProg wholeInsns optProg.helpers[10]! 1536 hFastH10
private def mrH11 : FunctionReplay :=
  helperCertSpec_11.toFunctionReplay optProg wholeInsns optProg.helpers[11]! 1559 hFastH11

private theorem hWholeLen : wholeInsnsList.length = 1773 := by decide +kernel

private theorem len_slice {α : Type} (xs : List α) (a b : Nat) (h : a + b ≤ xs.length) :
    ((xs.drop a).take b).toArray.size = b := by
  simp only [List.size_toArray, List.length_take, List.length_drop]
  omega

private theorem slice_append {α : Type} (xs : List α) (a b c : Nat) :
    (xs.drop a).take b ++ (xs.drop (a + b)).take c = (xs.drop a).take (b + c) := by
  rw [List.take_add, List.drop_drop, Nat.add_comm a b]

private theorem array_append_toArray {α : Type} (l1 l2 : List α) :
    l1.toArray ++ l2.toArray = (l1 ++ l2).toArray := by
  apply Array.ext'
  simp

private theorem lenEntry :
    (generateFuncCodeWithAlloc mrEntry.fc.func mrEntry.fc.alloc).size = 85 := by
  simp only [mrEntry, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    entryCertSpec.code_eq_codeL, hCodeEntry]
  exact len_slice wholeInsnsList 0 85 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH0 : (generateFuncCodeWithAlloc mrH0.fc.func mrH0.fc.alloc).size = 15 := by
  simp only [mrH0, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_0.code_eq_codeL, hCodeH0]
  exact len_slice wholeInsnsList 85 15 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH1 : (generateFuncCodeWithAlloc mrH1.fc.func mrH1.fc.alloc).size = 12 := by
  simp only [mrH1, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_1.code_eq_codeL, hCodeH1]
  exact len_slice wholeInsnsList 100 12 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH2 : (generateFuncCodeWithAlloc mrH2.fc.func mrH2.fc.alloc).size = 89 := by
  simp only [mrH2, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_2.code_eq_codeL, hCodeH2]
  exact len_slice wholeInsnsList 112 89 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH3 : (generateFuncCodeWithAlloc mrH3.fc.func mrH3.fc.alloc).size = 21 := by
  simp only [mrH3, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_3.code_eq_codeL, hCodeH3]
  exact len_slice wholeInsnsList 201 21 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH4 : (generateFuncCodeWithAlloc mrH4.fc.func mrH4.fc.alloc).size = 258 := by
  simp only [mrH4, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_4.code_eq_codeL, hCodeH4, codeLitH4]
  exact len_slice wholeInsnsList 222 258 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH5 : (generateFuncCodeWithAlloc mrH5.fc.func mrH5.fc.alloc).size = 59 := by
  simp only [mrH5, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_5.code_eq_codeL, hCodeH5]
  exact len_slice wholeInsnsList 480 59 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH6 : (generateFuncCodeWithAlloc mrH6.fc.func mrH6.fc.alloc).size = 217 := by
  simp only [mrH6, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_6.code_eq_codeL, hCodeH6, codeLitH6]
  exact len_slice wholeInsnsList 539 217 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH7 : (generateFuncCodeWithAlloc mrH7.fc.func mrH7.fc.alloc).size = 589 := by
  simp only [mrH7, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_7.code_eq_codeL, hCodeH7, codeLitH7]
  exact len_slice wholeInsnsList 756 589 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH8 : (generateFuncCodeWithAlloc mrH8.fc.func mrH8.fc.alloc).size = 178 := by
  simp only [mrH8, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_8.code_eq_codeL, hCodeH8, codeLitH8]
  exact len_slice wholeInsnsList 1345 178 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH9 : (generateFuncCodeWithAlloc mrH9.fc.func mrH9.fc.alloc).size = 13 := by
  simp only [mrH9, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_9.code_eq_codeL, hCodeH9]
  exact len_slice wholeInsnsList 1523 13 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem lenH10 : (generateFuncCodeWithAlloc mrH10.fc.func mrH10.fc.alloc).size = 23 := by
  simp only [mrH10, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    helperCertSpec_10.code_eq_codeL, hCodeH10]
  exact len_slice wholeInsnsList 1536 23 (Nat.le_trans (by decide) (Nat.le_of_eq hWholeLen.symm))

private theorem hLblH0 : Proofs.findLabelIdx wholeInsns mrH0.func.labelPrefix = some 85 := by decide +kernel
private theorem hLblH1 : Proofs.findLabelIdx wholeInsns mrH1.func.labelPrefix = some 100 := by decide +kernel
private theorem hLblH2 : Proofs.findLabelIdx wholeInsns mrH2.func.labelPrefix = some 112 := by decide +kernel
private theorem hLblH3 : Proofs.findLabelIdx wholeInsns mrH3.func.labelPrefix = some 201 := by decide +kernel
private theorem hLblH4 : Proofs.findLabelIdx wholeInsns mrH4.func.labelPrefix = some 222 := by decide +kernel
private theorem hLblH5 : Proofs.findLabelIdx wholeInsns mrH5.func.labelPrefix = some 480 := by decide +kernel
private theorem hLblH6 : Proofs.findLabelIdx wholeInsns mrH6.func.labelPrefix = some 539 := by decide +kernel
private theorem hLblH7 : Proofs.findLabelIdx wholeInsns mrH7.func.labelPrefix = some 756 := by decide +kernel
private theorem hLblH8 : Proofs.findLabelIdx wholeInsns mrH8.func.labelPrefix = some 1345 := by decide +kernel
private theorem hLblH9 : Proofs.findLabelIdx wholeInsns mrH9.func.labelPrefix = some 1523 := by decide +kernel
private theorem hLblH10 : Proofs.findLabelIdx wholeInsns mrH10.func.labelPrefix = some 1536 := by decide +kernel
private theorem hLblH11 : Proofs.findLabelIdx wholeInsns mrH11.func.labelPrefix = some 1559 := by decide +kernel

private theorem hWholeInsns :
    wholeInsns = certifiedInsns optProg mrEntry.fc
      ([mrH0, mrH1, mrH2, mrH3, mrH4, mrH5, mrH6, mrH7, mrH8, mrH9, mrH10, mrH11].map (·.fc)) := by
  symm
  simp only [certifiedInsns, mrEntry, mrH0, mrH1, mrH2, mrH3, mrH4, mrH5, mrH6, mrH7, mrH8,
    mrH9, mrH10, mrH11, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
    List.map, List.zip, List.zipWith, List.foldl,
    show optProg.entry = entryCertSpec.toFuncCert.func from rfl, entryCertSpec.code_eq_codeL,
    hCodeEntry,
    show optProg.helpers.toList =
      [helperCertSpec_0.toFuncCert.func, helperCertSpec_1.toFuncCert.func,
       helperCertSpec_2.toFuncCert.func, helperCertSpec_3.toFuncCert.func,
       helperCertSpec_4.toFuncCert.func, helperCertSpec_5.toFuncCert.func,
       helperCertSpec_6.toFuncCert.func, helperCertSpec_7.toFuncCert.func,
       helperCertSpec_8.toFuncCert.func, helperCertSpec_9.toFuncCert.func,
       helperCertSpec_10.toFuncCert.func, helperCertSpec_11.toFuncCert.func] from rfl,
    helperCertSpec_0.code_eq_codeL, hCodeH0, helperCertSpec_1.code_eq_codeL, hCodeH1,
    helperCertSpec_2.code_eq_codeL, hCodeH2, helperCertSpec_3.code_eq_codeL, hCodeH3,
    helperCertSpec_4.code_eq_codeL, hCodeH4, codeLitH4,
    helperCertSpec_5.code_eq_codeL, hCodeH5,
    helperCertSpec_6.code_eq_codeL, hCodeH6, codeLitH6,
    helperCertSpec_7.code_eq_codeL, hCodeH7, codeLitH7,
    helperCertSpec_8.code_eq_codeL, hCodeH8, codeLitH8,
    helperCertSpec_9.code_eq_codeL, hCodeH9,
    helperCertSpec_10.code_eq_codeL, hCodeH10,
    helperCertSpec_11.code_eq_codeL, hCodeH11, codeLitH11]
  simp only [array_append_toArray]
  have h1 : (wholeInsnsList.drop 0).take 85 ++ (wholeInsnsList.drop 85).take 15 =
      (wholeInsnsList.drop 0).take 100 := slice_append wholeInsnsList 0 85 15
  have h2 : (wholeInsnsList.drop 0).take 100 ++ (wholeInsnsList.drop 100).take 12 =
      (wholeInsnsList.drop 0).take 112 := slice_append wholeInsnsList 0 100 12
  have h3 : (wholeInsnsList.drop 0).take 112 ++ (wholeInsnsList.drop 112).take 89 =
      (wholeInsnsList.drop 0).take 201 := slice_append wholeInsnsList 0 112 89
  have h4 : (wholeInsnsList.drop 0).take 201 ++ (wholeInsnsList.drop 201).take 21 =
      (wholeInsnsList.drop 0).take 222 := slice_append wholeInsnsList 0 201 21
  have h5 : (wholeInsnsList.drop 0).take 222 ++ (wholeInsnsList.drop 222).take 258 =
      (wholeInsnsList.drop 0).take 480 := slice_append wholeInsnsList 0 222 258
  have h6 : (wholeInsnsList.drop 0).take 480 ++ (wholeInsnsList.drop 480).take 59 =
      (wholeInsnsList.drop 0).take 539 := slice_append wholeInsnsList 0 480 59
  have h7 : (wholeInsnsList.drop 0).take 539 ++ (wholeInsnsList.drop 539).take 217 =
      (wholeInsnsList.drop 0).take 756 := slice_append wholeInsnsList 0 539 217
  have h8 : (wholeInsnsList.drop 0).take 756 ++ (wholeInsnsList.drop 756).take 589 =
      (wholeInsnsList.drop 0).take 1345 := slice_append wholeInsnsList 0 756 589
  have h9 : (wholeInsnsList.drop 0).take 1345 ++ (wholeInsnsList.drop 1345).take 178 =
      (wholeInsnsList.drop 0).take 1523 := slice_append wholeInsnsList 0 1345 178
  have h10 : (wholeInsnsList.drop 0).take 1523 ++ (wholeInsnsList.drop 1523).take 13 =
      (wholeInsnsList.drop 0).take 1536 := slice_append wholeInsnsList 0 1523 13
  have h11 : (wholeInsnsList.drop 0).take 1536 ++ (wholeInsnsList.drop 1536).take 23 =
      (wholeInsnsList.drop 0).take 1559 := slice_append wholeInsnsList 0 1536 23
  have h12 : (wholeInsnsList.drop 0).take 1559 ++ (wholeInsnsList.drop 1559).take 214 =
      (wholeInsnsList.drop 0).take 1773 := slice_append wholeInsnsList 0 1559 214
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, List.drop_zero,
    List.take_of_length_le (Nat.le_of_eq hWholeLen)]
  rfl

private theorem hProgCFG : checkProgramCFG optProg = true := by decide +kernel

def machReplay : MachineReplay :=
  ⟨optProg, wholeInsns, mrEntry,
   [mrH0, mrH1, mrH2, mrH3, mrH4, mrH5, mrH6, mrH7, mrH8, mrH9, mrH10, mrH11],
   hProgCFG, rfl, rfl, rfl, rfl, rfl, rfl,
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry]
         rfl),
     (by rw [lenEntry]
         exact hLblH0),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0]
         rfl),
     (by rw [lenEntry, lenH0]
         exact hLblH1),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1]
         rfl),
     (by rw [lenEntry, lenH0, lenH1]
         exact hLblH2),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1, lenH2]
         rfl),
     (by rw [lenEntry, lenH0, lenH1, lenH2]
         exact hLblH3),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3]
         rfl),
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3]
         exact hLblH4),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4]
         rfl),
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4]
         exact hLblH5),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5]
         rfl),
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5]
         exact hLblH6),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6]
         rfl),
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6]
         exact hLblH7),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6, lenH7]
         rfl),
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6, lenH7]
         exact hLblH8),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6, lenH7, lenH8]
         rfl),
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6, lenH7, lenH8]
         exact hLblH9),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6, lenH7, lenH8, lenH9]
         rfl),
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6, lenH7, lenH8, lenH9]
         exact hLblH10),
   ⟨rfl, rfl, rfl,
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6, lenH7, lenH8, lenH9, lenH10]
         rfl),
     (by rw [lenEntry, lenH0, lenH1, lenH2, lenH3, lenH4, lenH5, lenH6, lenH7, lenH8, lenH9, lenH10]
         exact hLblH11),
   trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
   hWholeInsns⟩

end Percolator.Matchers.Proofs.CertBytes
