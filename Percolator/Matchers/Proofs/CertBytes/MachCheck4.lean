import Percolator.Matchers.Proofs.CertBytes.MachReplayBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.MachineReplayFast

-- Helper 8 (`handleUpdatePropAmm`, 40 blocks, 178 insns @ offset 1345)
def codeLitH8 : Array LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1345 |>.take 178).toArray

theorem hCodeH8 : helperCertSpec_8.codeL = codeLitH8 := by decide +kernel

private theorem hPreH8 : checkFastPre helperCertSpec_8 optProg wholeInsns codeLitH8 1345 = true := by
  decide +kernel

private abbrev pH8 :=
  checkBlockReplayFast optProg wholeInsns helperCertSpec_8.func helperCertSpec_8.orderedBlocks
    helperCertSpec_8.totalStackBytes helperCertSpec_8.inCert helperCertSpec_8.outCert
    helperCertSpec_8.locs.reverse codeLitH8 true true 1345

private theorem hBlkH8_1 : (helperCertSpec_8.orderedBlocks.toList.take 20).all pH8 = true := by
  decide +kernel
private theorem hBlkH8_2 : (helperCertSpec_8.orderedBlocks.toList.drop 20).all pH8 = true := by
  decide +kernel

theorem hFastH8 : helperCertSpec_8.checkFast optProg wholeInsns optProg.helpers[8]! 1345 = true :=
  checkFast_of_parts helperCertSpec_8 optProg wholeInsns optProg.helpers[8]! 1345 codeLitH8
    rfl hCodeH8 hPreH8 (list_all_split_2 pH8 _ 20 hBlkH8_1 hBlkH8_2)

end Percolator.Matchers.Proofs.CertBytes
