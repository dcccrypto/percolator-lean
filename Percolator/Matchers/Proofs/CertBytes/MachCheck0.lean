import Percolator.Matchers.Proofs.CertBytes.MachReplayBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.MachineReplayFast

-- Fast helpers (entry + H0, H1, H2, H3, H5, H9, H10)
theorem hFastEntry :
    entryCertSpec.checkFast optProg wholeInsns optProg.entry 0 = true := by decide +kernel
theorem hFastH0 :
    helperCertSpec_0.checkFast optProg wholeInsns optProg.helpers[0]! 85 = true := by decide +kernel
theorem hFastH1 :
    helperCertSpec_1.checkFast optProg wholeInsns optProg.helpers[1]! 100 = true := by decide +kernel
theorem hFastH2 :
    helperCertSpec_2.checkFast optProg wholeInsns optProg.helpers[2]! 112 = true := by decide +kernel
theorem hFastH3 :
    helperCertSpec_3.checkFast optProg wholeInsns optProg.helpers[3]! 201 = true := by decide +kernel
theorem hFastH5 :
    helperCertSpec_5.checkFast optProg wholeInsns optProg.helpers[5]! 480 = true := by decide +kernel
theorem hFastH9 :
    helperCertSpec_9.checkFast optProg wholeInsns optProg.helpers[9]! 1523 = true := by decide +kernel
theorem hFastH10 :
    helperCertSpec_10.checkFast optProg wholeInsns optProg.helpers[10]! 1536 = true := by decide +kernel

theorem hCodeEntry : entryCertSpec.codeL = (wholeInsnsList.drop 0 |>.take 85).toArray := by decide +kernel
theorem hCodeH0 : helperCertSpec_0.codeL = (wholeInsnsList.drop 85 |>.take 15).toArray := by decide +kernel
theorem hCodeH1 : helperCertSpec_1.codeL = (wholeInsnsList.drop 100 |>.take 12).toArray := by decide +kernel
theorem hCodeH2 : helperCertSpec_2.codeL = (wholeInsnsList.drop 112 |>.take 89).toArray := by decide +kernel
theorem hCodeH3 : helperCertSpec_3.codeL = (wholeInsnsList.drop 201 |>.take 21).toArray := by decide +kernel
theorem hCodeH5 : helperCertSpec_5.codeL = (wholeInsnsList.drop 480 |>.take 59).toArray := by decide +kernel
theorem hCodeH9 : helperCertSpec_9.codeL = (wholeInsnsList.drop 1523 |>.take 13).toArray := by decide +kernel
theorem hCodeH10 : helperCertSpec_10.codeL = (wholeInsnsList.drop 1536 |>.take 23).toArray := by decide +kernel

end Percolator.Matchers.Proofs.CertBytes
