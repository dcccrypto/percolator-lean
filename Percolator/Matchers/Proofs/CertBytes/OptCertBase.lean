import LeanSVM.Compiler.OptimizeEndToEnd

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs

structure EncOptStep where
  kind : OptPassKind
  order : List BlockId
  patches : List Block
  nextVReg : VReg
  cert : OptStepCert

def applyBlockDiff (f : Func) (order : List BlockId) (patches : List Block) (nextVReg : VReg) : Func :=
  let getBlk (id : BlockId) : Option Block :=
    match patches.find? (·.id == id) with
    | some b => some b
    | none => f.blocks.find? (·.id == id)
  { f with blocks := (order.filterMap getBlk).toArray, nextVReg := nextVReg }

def decodeOptTrace (f0 : Func) (steps : List EncOptStep) : List (OptStep × OptStepCert) :=
  let rec go (cur : Func) : List EncOptStep → List (OptStep × OptStepCert)
    | [] => []
    | s :: rest =>
      let nxt := applyBlockDiff cur s.order s.patches s.nextVReg
      (⟨s.kind, cur, nxt⟩, s.cert) :: go nxt rest
  go f0 steps

end Percolator.Matchers.Proofs.CertBytes
