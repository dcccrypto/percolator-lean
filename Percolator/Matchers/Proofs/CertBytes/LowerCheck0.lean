import Percolator.Matchers.Proofs.CertBytes.LowerTables

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerProgramReplay

theorem hLower_mono : checkMonoProgram monoProg = true := by decide +kernel
theorem hLower_cfg : checkProgramCFG rawProg = true := by decide +kernel
theorem hLower_cert : OptimizeProofs.certifyLoweredProg rawProg = true := by decide +kernel
theorem hLower_rodata : checkRodataCert rawProg rawProg.rodataTables = true := by decide +kernel
theorem hLower_kinds : checkFunctionKinds rawProg = true := by decide +kernel
theorem hLower_root : checkRootBindingABI monoProg monoRodata rawProg lowerCert = true := by
  decide +kernel
theorem hLower_links : checkNodeLinksABI lctx = true := by decide +kernel
theorem hLower_cov :
    checkNodeCoverage lowerCert
      [none, some "fn_1_", some "fn_0_", some "fn_3_", some "fn_5_", some "fn_7_",
       some "fn_6_", some "fn_4_", some "fn_2_", some "fn_8_", some "fn_10_",
       some "fn_11_", some "fn_9_"] = true := by
  decide +kernel

theorem hLower_fnEntry :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != none || lPredLit n) = true := by
  decide +kernel
theorem hLower_fn0 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_1_" || lPredLit n) = true := by
  decide +kernel
theorem hLower_fn1 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_0_" || lPredLit n) = true := by
  decide +kernel
theorem hLower_fn2 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_3_" || lPredLit n) = true := by
  decide +kernel
theorem hLower_fn3 :
    lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != some "fn_5_" || lPredLit n) = true := by
  decide +kernel

end Percolator.Matchers.Proofs.CertBytes
