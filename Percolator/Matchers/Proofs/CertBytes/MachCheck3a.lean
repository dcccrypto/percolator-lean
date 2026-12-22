import Percolator.Matchers.Proofs.CertBytes.MachReplayBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.MachineReplayFast

-- Helper 7 (`handlePropAmmQuote`, 70 blocks, 589 insns @ offset 756) — code + header
def codeLitH7 : Array LeanSVM.SBPF.Insn := (wholeInsnsList.drop 756 |>.take 589).toArray

theorem hCodeH7 : helperCertSpec_7.codeL = codeLitH7 := by decide +kernel

theorem hPreH7 : checkFastPre helperCertSpec_7 optProg wholeInsns codeLitH7 756 = true := by
  decide +kernel

abbrev pH7 :=
  checkBlockReplayFast optProg wholeInsns helperCertSpec_7.func helperCertSpec_7.orderedBlocks
    helperCertSpec_7.totalStackBytes helperCertSpec_7.inCert helperCertSpec_7.outCert
    helperCertSpec_7.locs.reverse codeLitH7 true true 756

theorem hBlkH7_1 : (helperCertSpec_7.orderedBlocks.toList.take 18).all pH7 = true := by
  decide +kernel

end Percolator.Matchers.Proofs.CertBytes
