import Percolator.Matchers.Proofs.CertBytes.MachReplayBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.MachineReplayFast

-- Helper 4 (`mulDiv128Slow`, 61 blocks, 258 insns @ offset 222)
def codeLitH4 : Array LeanSVM.SBPF.Insn := (wholeInsnsList.drop 222 |>.take 258).toArray

theorem hCodeH4 : helperCertSpec_4.codeL = codeLitH4 := by decide +kernel

private theorem hPreH4 : checkFastPre helperCertSpec_4 optProg wholeInsns codeLitH4 222 = true := by
  decide +kernel

private abbrev pH4 :=
  checkBlockReplayFast optProg wholeInsns helperCertSpec_4.func helperCertSpec_4.orderedBlocks
    helperCertSpec_4.totalStackBytes helperCertSpec_4.inCert helperCertSpec_4.outCert
    helperCertSpec_4.locs.reverse codeLitH4 true true 222

private theorem hBlkH4_1 : (helperCertSpec_4.orderedBlocks.toList.take 16).all pH4 = true := by
  decide +kernel
private theorem hBlkH4_2 :
    ((helperCertSpec_4.orderedBlocks.toList.drop 16).take 16).all pH4 = true := by decide +kernel
private theorem hBlkH4_3 :
    (((helperCertSpec_4.orderedBlocks.toList.drop 16).drop 16).take 16).all pH4 = true := by
  decide +kernel
private theorem hBlkH4_4 :
    (((helperCertSpec_4.orderedBlocks.toList.drop 16).drop 16).drop 16).all pH4 = true := by
  decide +kernel

theorem hFastH4 : helperCertSpec_4.checkFast optProg wholeInsns optProg.helpers[4]! 222 = true :=
  checkFast_of_parts helperCertSpec_4 optProg wholeInsns optProg.helpers[4]! 222 codeLitH4
    rfl hCodeH4 hPreH4 (list_all_split_4 pH4 _ 16 16 16 hBlkH4_1 hBlkH4_2 hBlkH4_3 hBlkH4_4)

end Percolator.Matchers.Proofs.CertBytes
