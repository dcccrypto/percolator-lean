import Percolator.Matchers.Proofs.CertBytes.RawProg
import Percolator.Matchers.Proofs.CertBytes.OptProg
import Percolator.Matchers.Proofs.CertBytes.OptCert0
import Percolator.Matchers.Proofs.CertBytes.OptCert1a
import Percolator.Matchers.Proofs.CertBytes.OptCert1b
import Percolator.Matchers.Proofs.CertBytes.OptCert2
import Percolator.Matchers.Proofs.CertBytes.OptCert3a
import Percolator.Matchers.Proofs.CertBytes.OptCert3b
import Percolator.Matchers.Proofs.CertBytes.OptCert4a
import Percolator.Matchers.Proofs.CertBytes.OptCert4b
import Percolator.Matchers.Proofs.CertBytes.OptCert5
import Percolator.Matchers.Proofs.CertBytes.OptCert6
import LeanSVM.Compiler.OptimizeReplay

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs LeanSVM.Compiler.OptimizeReplay

def optTraceEntry : List (OptStep × OptStepCert) := decodeOptTrace rawProg.entry encOptEntry
def optTraceH0 : List (OptStep × OptStepCert) := decodeOptTrace rawProg.helpers[0]! encOptHelper_0
def optTraceH1 : List (OptStep × OptStepCert) := decodeOptTrace rawProg.helpers[1]! encOptHelper_1
def optTraceH2 : List (OptStep × OptStepCert) := decodeOptTrace rawProg.helpers[2]! encOptHelper_2
def optTraceH3 : List (OptStep × OptStepCert) := decodeOptTrace rawProg.helpers[3]! encOptHelper_3
def optTraceH4 : List (OptStep × OptStepCert) :=
  decodeOptTrace rawProg.helpers[4]! (encOptHelper_4A ++ encOptHelper_4B)
def optTraceH5 : List (OptStep × OptStepCert) := decodeOptTrace rawProg.helpers[5]! encOptHelper_5
def optTraceH6 : List (OptStep × OptStepCert) :=
  decodeOptTrace rawProg.helpers[6]! (encOptHelper_6A ++ encOptHelper_6B)
def optTraceH7 : List (OptStep × OptStepCert) :=
  decodeOptTrace rawProg.helpers[7]! (encOptHelper_7A ++ encOptHelper_7B)
def optTraceH8 : List (OptStep × OptStepCert) := decodeOptTrace rawProg.helpers[8]! encOptHelper_8
def optTraceH9 : List (OptStep × OptStepCert) := decodeOptTrace rawProg.helpers[9]! encOptHelper_9
def optTraceH10 : List (OptStep × OptStepCert) := decodeOptTrace rawProg.helpers[10]! encOptHelper_10
def optTraceH11 : List (OptStep × OptStepCert) := decodeOptTrace rawProg.helpers[11]! encOptHelper_11

def optCert : OptProgramCert :=
  { entryTrace := optTraceEntry,
    optHelpers := optProg.helpers,
    helperTraces :=
      [optTraceH0, optTraceH1, optTraceH2, optTraceH3, optTraceH4, optTraceH5,
       optTraceH6, optTraceH7, optTraceH8, optTraceH9, optTraceH10, optTraceH11] }

private def optRepEntry :=
  FunctionOptReplay.ofTrace rawProg.entry optProg.entry optTraceEntry
    (by decide +kernel) (by decide +kernel)
private def optRepH0 :=
  FunctionOptReplay.ofTrace rawProg.helpers[0]! optProg.helpers[0]! optTraceH0
    (by decide +kernel) (by decide +kernel)
private def optRepH1 :=
  FunctionOptReplay.ofTrace rawProg.helpers[1]! optProg.helpers[1]! optTraceH1
    (by decide +kernel) (by decide +kernel)
private def optRepH2 :=
  FunctionOptReplay.ofTrace rawProg.helpers[2]! optProg.helpers[2]! optTraceH2
    (by decide +kernel) (by decide +kernel)
private def optRepH3 :=
  FunctionOptReplay.ofTrace rawProg.helpers[3]! optProg.helpers[3]! optTraceH3
    (by decide +kernel) (by decide +kernel)
private def optRepH4 :=
  FunctionOptReplay.ofTrace rawProg.helpers[4]! optProg.helpers[4]! optTraceH4
    (by decide +kernel) (by decide +kernel)
private def optRepH5 :=
  FunctionOptReplay.ofTrace rawProg.helpers[5]! optProg.helpers[5]! optTraceH5
    (by decide +kernel) (by decide +kernel)
private def optRepH6 :=
  FunctionOptReplay.ofTrace rawProg.helpers[6]! optProg.helpers[6]! optTraceH6
    (by decide +kernel) (by decide +kernel)
private def optRepH7 :=
  FunctionOptReplay.ofTrace rawProg.helpers[7]! optProg.helpers[7]! optTraceH7
    (by decide +kernel) (by decide +kernel)
private def optRepH8 :=
  FunctionOptReplay.ofTrace rawProg.helpers[8]! optProg.helpers[8]! optTraceH8
    (by decide +kernel) (by decide +kernel)
private def optRepH9 :=
  FunctionOptReplay.ofTrace rawProg.helpers[9]! optProg.helpers[9]! optTraceH9
    (by decide +kernel) (by decide +kernel)
private def optRepH10 :=
  FunctionOptReplay.ofTrace rawProg.helpers[10]! optProg.helpers[10]! optTraceH10
    (by decide +kernel) (by decide +kernel)
private def optRepH11 :=
  FunctionOptReplay.ofTrace rawProg.helpers[11]! optProg.helpers[11]! optTraceH11
    (by decide +kernel) (by decide +kernel)

def optReplay : OptProgramReplay :=
  ⟨rawProg, optProg, optCert, optRepEntry,
   [optRepH0, optRepH1, optRepH2, optRepH3, optRepH4, optRepH5,
    optRepH6, optRepH7, optRepH8, optRepH9, optRepH10, optRepH11],
   rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl⟩

end Percolator.Matchers.Proofs.CertBytes
