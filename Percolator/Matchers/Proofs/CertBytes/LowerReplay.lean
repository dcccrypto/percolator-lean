import Percolator.Matchers.Proofs.CertBytes.LowerCheck0
import Percolator.Matchers.Proofs.CertBytes.LowerCheck1
import Percolator.Matchers.Proofs.CertBytes.LowerCheck2
import Percolator.Matchers.Proofs.CertBytes.LowerCheck3
import Percolator.Matchers.Proofs.CertBytes.LowerCheckBundle

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerProgramReplay

private theorem funcNodes_all_of_all_or {cert : LowerCert} {lbl : Option String}
    {pred : LowerNode → Bool}
    (h : cert.nodes.toList.all (fun n => n.irLoc.helperLabel? != lbl || pred n) = true) :
    (funcNodes cert lbl).all pred = true := by
  unfold funcNodes
  rw [List.all_eq_true] at h ⊢
  intro n hn
  obtain ⟨hMem, hEq⟩ := List.mem_filter.mp hn
  have hOr := h n hMem
  have hNe : (n.irLoc.helperLabel? != lbl) = false := by
    simp [bne, hEq]
  simpa [hNe] using hOr

private def mkFnRep (lbl : Option String)
    (h : lowerCert.nodes.toList.all (fun n => n.irLoc.helperLabel? != lbl || lPredLit n) = true) :
    LowerFunctionReplay lowerCert
      (replayNodePred .cursorScratch (LeanSVM.Compiler.LowerABIEndToEnd.buildABITables lctx)
        (LeanSVM.Compiler.LowerNarrowMask.helperOutSummaries rawProg narrowFactsCert)
        regFactsCert narrowFactsCert lctx) :=
  ⟨lbl, by
    rw [lPred_eq]
    exact funcNodes_all_of_all_or h⟩

def lowerReplay : LowerProgramReplay .cursorScratch :=
  ⟨monoProg, monoRodata, rawProg, lowerCert, checkedRegFacts, checkedNarrowFacts,
   hLower_mono, hLower_cfg, hLower_cert, hLower_rodata, hLower_kinds, hLower_root,
   hLower_links, mkFnRep none hLower_fnEntry,
   [mkFnRep (some "fn_1_") hLower_fn0, mkFnRep (some "fn_0_") hLower_fn1,
    mkFnRep (some "fn_3_") hLower_fn2, mkFnRep (some "fn_5_") hLower_fn3,
    mkFnRep (some "fn_7_") hLower_fn4, mkFnRep (some "fn_6_") hLower_fn5,
    mkFnRep (some "fn_4_") hLower_fn6, mkFnRep (some "fn_2_") hLower_fn7,
    mkFnRep (some "fn_8_") hLower_fn8, mkFnRep (some "fn_10_") hLower_fn9,
    mkFnRep (some "fn_11_") hLower_fn10, mkFnRep (some "fn_9_") hLower_fn11],
   rfl, hLower_cov⟩

end Percolator.Matchers.Proofs.CertBytes
