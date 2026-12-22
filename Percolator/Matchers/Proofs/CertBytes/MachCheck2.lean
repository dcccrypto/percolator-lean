import Percolator.Matchers.Proofs.CertBytes.MachReplayBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.MachineReplayFast

-- Helper 6 (`quoteBatchOffersLoop`, 41 blocks, 217 insns @ offset 539)
def codeLitH6 : Array LeanSVM.SBPF.Insn := (wholeInsnsList.drop 539 |>.take 217).toArray

theorem hCodeH6 : helperCertSpec_6.codeL = codeLitH6 := by decide +kernel

private theorem hPreH6 : checkFastPre helperCertSpec_6 optProg wholeInsns codeLitH6 539 = true := by
  decide +kernel

private abbrev pH6 :=
  checkBlockReplayFast optProg wholeInsns helperCertSpec_6.func helperCertSpec_6.orderedBlocks
    helperCertSpec_6.totalStackBytes helperCertSpec_6.inCert helperCertSpec_6.outCert
    helperCertSpec_6.locs.reverse codeLitH6 true true 539

private theorem hBlkH6_1 : (helperCertSpec_6.orderedBlocks.toList.take 14).all pH6 = true := by
  decide +kernel
private theorem hBlkH6_2 :
    ((helperCertSpec_6.orderedBlocks.toList.drop 14).take 14).all pH6 = true := by decide +kernel
private theorem hBlkH6_3 :
    (((helperCertSpec_6.orderedBlocks.toList.drop 14).drop 14).take 14).all pH6 = true := by
  decide +kernel
private theorem hBlkH6_4 :
    (((helperCertSpec_6.orderedBlocks.toList.drop 14).drop 14).drop 14).all pH6 = true := by
  decide +kernel

theorem hFastH6 : helperCertSpec_6.checkFast optProg wholeInsns optProg.helpers[6]! 539 = true :=
  checkFast_of_parts helperCertSpec_6 optProg wholeInsns optProg.helpers[6]! 539 codeLitH6
    rfl hCodeH6 hPreH6 (list_all_split_4 pH6 _ 14 14 14 hBlkH6_1 hBlkH6_2 hBlkH6_3 hBlkH6_4)

end Percolator.Matchers.Proofs.CertBytes
