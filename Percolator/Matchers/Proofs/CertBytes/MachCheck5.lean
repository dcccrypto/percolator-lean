import Percolator.Matchers.Proofs.CertBytes.MachReplayBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.MachineReplayFast

-- Helper 11 (`handleInitPropAmm`, 40 blocks, 214 insns @ offset 1559)
def codeLitH11 : Array LeanSVM.SBPF.Insn := (wholeInsnsList.drop 1559 |>.take 214).toArray

theorem hCodeH11 : helperCertSpec_11.codeL = codeLitH11 := by decide +kernel

private theorem hPreH11 :
    checkFastPre helperCertSpec_11 optProg wholeInsns codeLitH11 1559 = true := by
  decide +kernel

private abbrev pH11 :=
  checkBlockReplayFast optProg wholeInsns helperCertSpec_11.func helperCertSpec_11.orderedBlocks
    helperCertSpec_11.totalStackBytes helperCertSpec_11.inCert helperCertSpec_11.outCert
    helperCertSpec_11.locs.reverse codeLitH11 true true 1559

private theorem hBlkH11_1 : (helperCertSpec_11.orderedBlocks.toList.take 20).all pH11 = true := by
  decide +kernel
private theorem hBlkH11_2 : (helperCertSpec_11.orderedBlocks.toList.drop 20).all pH11 = true := by
  decide +kernel

theorem hFastH11 : helperCertSpec_11.checkFast optProg wholeInsns optProg.helpers[11]! 1559 = true :=
  checkFast_of_parts helperCertSpec_11 optProg wholeInsns optProg.helpers[11]! 1559 codeLitH11
    rfl hCodeH11 hPreH11 (list_all_split_2 pH11 _ 20 hBlkH11_1 hBlkH11_2)

end Percolator.Matchers.Proofs.CertBytes
