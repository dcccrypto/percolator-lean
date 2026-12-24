import LeanSVM.Verify.CheckedDispatch
import Percolator.Insurance.Proofs.WithdrawPromises

/- Checked InsuranceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedInsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify
open LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.InsuranceModule LeanSVM.Verify.CheckedDispatch
open Percolator.Insurance.Audit (Withdraw)
open Percolator.Insurance.Proofs.WithdrawPromises (onlyAndAlways)

def expectedElfSize : Nat := 46696
def expectedSha256Hex : String := "62992005dfdf1f7936d62b2f9c8a6919b740a2936081d32318906abf2037766b"

/-- One row for each opcode, the program's own table. -/
def rows : OpcodeRows := InsuranceModule.rows

checked_dispatch dispatch_eq_of_opcode for InsuranceModule.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_insuranceModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 9 as certified_insuranceModule_unknown_opcode_rejects

variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- A run of the program on a withdrawal that succeeds, from the serialized accounts of `c`, is one `Withdraw` in the
    words of the promises, it is allowed, and the state it commits is this run's. The called program behaves as Solana
    allows (`CpiPolicyNested`). -/
theorem withdraw_of_run {kind : PoolKind} {pid : Pubkey} {signers : List Pubkey} {metas : List TxAccMeta}
    {data : ByteArray} {c : Chain} {cpi : VerifyCpiHandler} (policy : CpiPolicyNested pid cpi)
    (bounds : AgaveTxBounds c metas signers data) (opcode : 0 < data.size ∧ byteArrayRead data 0 = kind.withdrawOp)
    (ok : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers data pid cpi) = .ok () post) :
    ∃ d : Withdraw kind, d.c = c ∧ d.metas = metas ∧ d.sg = signers ∧ d.ix = data ∧ d.pid = pid ∧
      d.committed = commitIx c metas signers post ∧ d.ok ∧ d.Allowed := by
  let start := serializeTxWithCpi c metas signers data pid cpi
  let any : Attempt dispatch kind.withdrawOp 0 :=
    { c := c, pid := pid, sg := signers, ix := data, metas := metas, cpi := cpi, linked := start.linkedCalleeProgs,
      returns := start.cpiReturnDataHandler, enough := Nat.zero_le _, fits := bounds, opcode := opcode,
      policy := policy, unlinked := unlinked_nil }
  have count := onlyAndAlways.1 kind any ⟨post, ok⟩
  let d : Withdraw kind := { any with enough := Nat.le_of_eq count.symm }
  have run : dispatch ACC_MEM_LO d.start = .ok () post := ok
  have after : d.committed = commitIx c metas signers post := by
    show (match dispatch ACC_MEM_LO d.start with
      | .ok _ post => commitIx d.c d.metas d.sg post
      | .err _ _ => d.c) = _
    rw [run]
  exact ⟨d, rfl, rfl, rfl, rfl, rfl, after, ⟨post, run⟩, (onlyAndAlways.2 d).1 ⟨post, run⟩⟩

/-- Certified-ELF `Withdraw` (Op 2 for insurance, Op 8 for a buffer): the deployed program ends with the state of this
    run, which is that of an allowed `Withdraw`. Everything else about it is in `Withdraw.Promises`. -/
theorem certified_insuranceModule_withdraw_sound {kind : PoolKind}
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    {pid : Pubkey} {signers : List Pubkey} {metas : List TxAccMeta} {data : ByteArray} {c : Chain}
    {cpi : VerifyCpiHandler} (atInput : x.ptr = ACC_MEM_LO)
    (start : s = serializeTxWithCpi c metas signers data pid cpi) (policy : CpiPolicyNested pid cpi)
    (bounds : AgaveTxBounds c metas signers data)
    (opcode : 0 < data.size ∧ byteArrayRead data 0 = kind.withdrawOp) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee InsuranceModule.entrypoint obs post
      (withdraw_of_run policy bounds opcode (start ▸ atInput ▸ ok)) :=
  .of_dispatch ok

end Percolator.Verify.TypedCertifiedInsuranceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedInsuranceModule."
