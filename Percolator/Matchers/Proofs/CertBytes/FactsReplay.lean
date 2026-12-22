import Percolator.Matchers.Proofs.CertBytes.RawProg
import Percolator.Matchers.Proofs.CertBytes.FactsReg0
import Percolator.Matchers.Proofs.CertBytes.FactsReg1
import Percolator.Matchers.Proofs.CertBytes.FactsNarrow0
import Percolator.Matchers.Proofs.CertBytes.FactsNarrow1
import LeanSVM.Compiler.LowerFactsReplay

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.LowerFactsReplay LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerNarrowMask

def regFactsCert : RegFactsCert := regFactsCert0 ++ regFactsCert1

def narrowFactsCert : NarrowFactsCert := narrowFactsCert0 ++ narrowFactsCert1

private abbrev rSites := sites rawProg regFactsCert

private theorem hReg_e0 : (entryFacts regFactsCert rawProg.entry 0).isEmpty = true := by decide +kernel
private theorem hReg_e1 : checkFunc regFactsCert rawProg.entry = true := by decide +kernel
private theorem hReg_0a : checkFunc regFactsCert rawProg.helpers[0]! = true := by decide +kernel
private theorem hReg_0b : checkHelperEntry rSites regFactsCert rawProg.helpers[0]! = true := by decide +kernel
private theorem hReg_1a : checkFunc regFactsCert rawProg.helpers[1]! = true := by decide +kernel
private theorem hReg_1b : checkHelperEntry rSites regFactsCert rawProg.helpers[1]! = true := by decide +kernel
private theorem hReg_2a : checkFunc regFactsCert rawProg.helpers[2]! = true := by decide +kernel
private theorem hReg_2b : checkHelperEntry rSites regFactsCert rawProg.helpers[2]! = true := by decide +kernel
private theorem hReg_3a : checkFunc regFactsCert rawProg.helpers[3]! = true := by decide +kernel
private theorem hReg_3b : checkHelperEntry rSites regFactsCert rawProg.helpers[3]! = true := by decide +kernel
private theorem hReg_4a : checkFunc regFactsCert rawProg.helpers[4]! = true := by decide +kernel
private theorem hReg_4b : checkHelperEntry rSites regFactsCert rawProg.helpers[4]! = true := by decide +kernel
private theorem hReg_5a : checkFunc regFactsCert rawProg.helpers[5]! = true := by decide +kernel
private theorem hReg_5b : checkHelperEntry rSites regFactsCert rawProg.helpers[5]! = true := by decide +kernel
private theorem hReg_6a : checkFunc regFactsCert rawProg.helpers[6]! = true := by decide +kernel
private theorem hReg_6b : checkHelperEntry rSites regFactsCert rawProg.helpers[6]! = true := by decide +kernel
private theorem hReg_7a : checkFunc regFactsCert rawProg.helpers[7]! = true := by decide +kernel
private theorem hReg_7b : checkHelperEntry rSites regFactsCert rawProg.helpers[7]! = true := by decide +kernel
private theorem hReg_8a : checkFunc regFactsCert rawProg.helpers[8]! = true := by decide +kernel
private theorem hReg_8b : checkHelperEntry rSites regFactsCert rawProg.helpers[8]! = true := by decide +kernel
private theorem hReg_9a : checkFunc regFactsCert rawProg.helpers[9]! = true := by decide +kernel
private theorem hReg_9b : checkHelperEntry rSites regFactsCert rawProg.helpers[9]! = true := by decide +kernel
private theorem hReg_10a : checkFunc regFactsCert rawProg.helpers[10]! = true := by decide +kernel
private theorem hReg_10b : checkHelperEntry rSites regFactsCert rawProg.helpers[10]! = true := by decide +kernel
private theorem hReg_11a : checkFunc regFactsCert rawProg.helpers[11]! = true := by decide +kernel
private theorem hReg_11b : checkHelperEntry rSites regFactsCert rawProg.helpers[11]! = true := by decide +kernel

def checkedRegFacts : CheckedRegFacts rawProg :=
  CheckedRegFacts.ofParts rawProg regFactsCert hReg_e0 hReg_e1
    [⟨rawProg.helpers[0]!, hReg_0a, hReg_0b⟩,
     ⟨rawProg.helpers[1]!, hReg_1a, hReg_1b⟩,
     ⟨rawProg.helpers[2]!, hReg_2a, hReg_2b⟩,
     ⟨rawProg.helpers[3]!, hReg_3a, hReg_3b⟩,
     ⟨rawProg.helpers[4]!, hReg_4a, hReg_4b⟩,
     ⟨rawProg.helpers[5]!, hReg_5a, hReg_5b⟩,
     ⟨rawProg.helpers[6]!, hReg_6a, hReg_6b⟩,
     ⟨rawProg.helpers[7]!, hReg_7a, hReg_7b⟩,
     ⟨rawProg.helpers[8]!, hReg_8a, hReg_8b⟩,
     ⟨rawProg.helpers[9]!, hReg_9a, hReg_9b⟩,
     ⟨rawProg.helpers[10]!, hReg_10a, hReg_10b⟩,
     ⟨rawProg.helpers[11]!, hReg_11a, hReg_11b⟩] rfl

private abbrev nSum := helperOutSummaries rawProg narrowFactsCert
private abbrev nSites := narrowSites rawProg narrowFactsCert

private theorem hNar_e0 : (entryNarrowFacts narrowFactsCert rawProg.entry 0).isEmpty = true := by decide +kernel
private theorem hNar_e1 : checkNarrowFuncWith nSum narrowFactsCert rawProg.entry = true := by decide +kernel
private theorem hNar_0a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[0]! = true := by decide +kernel
private theorem hNar_0b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[0]! = true := by decide +kernel
private theorem hNar_1a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[1]! = true := by decide +kernel
private theorem hNar_1b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[1]! = true := by decide +kernel
private theorem hNar_2a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[2]! = true := by decide +kernel
private theorem hNar_2b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[2]! = true := by decide +kernel
private theorem hNar_3a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[3]! = true := by decide +kernel
private theorem hNar_3b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[3]! = true := by decide +kernel
private theorem hNar_4a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[4]! = true := by decide +kernel
private theorem hNar_4b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[4]! = true := by decide +kernel
private theorem hNar_5a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[5]! = true := by decide +kernel
private theorem hNar_5b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[5]! = true := by decide +kernel
private theorem hNar_6a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[6]! = true := by decide +kernel
private theorem hNar_6b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[6]! = true := by decide +kernel
private theorem hNar_7a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[7]! = true := by decide +kernel
private theorem hNar_7b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[7]! = true := by decide +kernel
private theorem hNar_8a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[8]! = true := by decide +kernel
private theorem hNar_8b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[8]! = true := by decide +kernel
private theorem hNar_9a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[9]! = true := by decide +kernel
private theorem hNar_9b : checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[9]! = true := by decide +kernel
private theorem hNar_10a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[10]! = true := by decide +kernel
private theorem hNar_10b :
    checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[10]! = true := by decide +kernel
private theorem hNar_11a : checkNarrowFuncWith nSum narrowFactsCert rawProg.helpers[11]! = true := by decide +kernel
private theorem hNar_11b :
    checkHelperEntryNarrow nSites narrowFactsCert rawProg.helpers[11]! = true := by decide +kernel

def checkedNarrowFacts : CheckedNarrowFacts rawProg :=
  CheckedNarrowFacts.ofParts rawProg narrowFactsCert hNar_e0 hNar_e1
    [⟨rawProg.helpers[0]!, hNar_0a, hNar_0b⟩,
     ⟨rawProg.helpers[1]!, hNar_1a, hNar_1b⟩,
     ⟨rawProg.helpers[2]!, hNar_2a, hNar_2b⟩,
     ⟨rawProg.helpers[3]!, hNar_3a, hNar_3b⟩,
     ⟨rawProg.helpers[4]!, hNar_4a, hNar_4b⟩,
     ⟨rawProg.helpers[5]!, hNar_5a, hNar_5b⟩,
     ⟨rawProg.helpers[6]!, hNar_6a, hNar_6b⟩,
     ⟨rawProg.helpers[7]!, hNar_7a, hNar_7b⟩,
     ⟨rawProg.helpers[8]!, hNar_8a, hNar_8b⟩,
     ⟨rawProg.helpers[9]!, hNar_9a, hNar_9b⟩,
     ⟨rawProg.helpers[10]!, hNar_10a, hNar_10b⟩,
     ⟨rawProg.helpers[11]!, hNar_11a, hNar_11b⟩] rfl

end Percolator.Matchers.Proofs.CertBytes
