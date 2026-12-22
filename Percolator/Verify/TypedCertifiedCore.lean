import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.PromiseCoreWaveHandlersLiq

/-!
Certified-ELF composition leaf for `Percolator.Core` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`CheckedDispatch`) with `Core.entrypoint` / `Core.dispatch`
refinement, dead-opcode / empty-ix rejection, `Chain` commit lifting, and full `TypedWorld`
invariant preservation (`PromiseCoreWaveHandlersLiq.core_wave_handlers`, no handler premise) on
`machineSvmState z`.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedCore
open LeanSVM LeanSVM.Input LeanSVM.Verify
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator LeanSVM.Verify.CheckedDispatch
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
def expectedElfSize : Nat := 130528
def expectedSha256Hex : String := "a162bb5c38723c24538f550ecce09cf834479f6240da403945945229c587a8a9"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    Percolator.Core.entrypoint input s = (0, post) ↔
      Percolator.Core.dispatch input s = .ok () post :=
  runEntry_ok_iff

/-- Protocol facts of one committed Core transaction `c → cZ` of kind `k`: it is a typed step that preserves
    the full `TypedWorld` invariant, freezes authorities, keeps the vault ledger backed and non-outflow steps
    never lower the vault's SPL balance. -/
abbrev CoreStepFacts (w : TypedWorld) (k : StepKind) (c cZ : AccountDb) : Prop :=
  TypedChainStep w k c cZ ∧
  w.Inv cZ ∧ TypedChainGlobalInv cZ w.dexKey ∧ w.Frozen c cZ ∧
  w.liabilities cZ = w.vaultBal cZ ∧ w.vaultBal cZ ≤ w.splBal cZ ∧
  w.splBal c + w.vaultBal cZ ≤ w.splBal cZ + w.vaultBal c ∧
  (k.isOutflow = false → w.splBal c ≤ w.splBal cZ)

/-- Shared tail of both preservation headlines: a final state `m` agreeing on account memory with the
    `initSp` run commits exactly the canonical transaction, which is a typed step with `CoreStepFacts`. -/
theorem commit_step_facts {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {initSp : UInt64}
    {m sPost sPostSp : SvmState} (hMem : AccMemEq m sPostSp) (hAccSp : AccMemEq sPostSp sPost)
    (hDispSp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix w.progId hCpi initSp) = .ok () sPostSp)
    (hOk : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (hFit : CommitSlotsInAccMem c metas signers sPost) (hInv : w.Inv c)
    (hTyped : ∃ k, TypedChainStep w k c
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi)) :
    ∃ k : StepKind,
      let cZ := commitTx c metas signers m
      cZ = executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi ∧
      cZ = executeChainTxnWithCpiSp c w.progId Percolator.Core.dispatch metas signers ix hCpi initSp ∧
      CoreStepFacts w k c cZ := by
  have hCommitCanon := (hMem.trans hAccSp).commitTx_eq hFit
  have hExecCanon : commitTx c metas signers m =
      executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi := by
    rw [hCommitCanon]
    simp only [executeChainTxnWithCpi, hOk]
  have hExecSp : commitTx c metas signers m =
      executeChainTxnWithCpiSp c w.progId Percolator.Core.dispatch metas signers ix hCpi initSp := by
    rw [hCommitCanon, ← hAccSp.commitTx_eq hFit]
    simp only [executeChainTxnWithCpiSp, hDispSp]
  obtain ⟨k, hStepExec⟩ := hTyped
  have hStep : TypedChainStep w k c (commitTx c metas signers m) := by
    rwa [← hExecCanon] at hStepExec
  obtain ⟨hInvZ, hFrozen, hSurplus, hNoOut⟩ := hStep.facts (PromiseCoreWaveHandlersLiq.core_wave_handlers w) hInv
  obtain ⟨hLiab, hBack⟩ := TypedWorld.inv_ledger hInvZ
  exact ⟨k, hExecCanon, hExecSp, hStep, hInvZ, hInvZ.toInv, hFrozen, hLiab, hBack, hSurplus, hNoOut⟩

/-- Headline checked-ELF Core protocol preservation theorem across all 21 live Core opcodes. -/
theorem certified_core_chain_step_preserves_globalInv
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {initSp : UInt64} {x : Input} {sPost : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art Percolator.Core.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix w.progId hCpi initSp))
    (hSp : StackSpAccAgreement Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi)
      (serializeTxWithCpiSp c metas signers ix w.progId hCpi initSp))
    (hOk : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (hFit : CommitSlotsInAccMem c metas signers sPost)
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi) :
    ∃ (a : LoadedArtifact) (z : Output) (k : StepKind),
      CheckedElfExec art x a z ∧
      let cZ := commitTx c metas signers (machineSvmState z)
      cZ = executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi ∧
      cZ = executeChainTxnWithCpiSp c w.progId Percolator.Core.dispatch metas signers ix hCpi initSp ∧
      CoreStepFacts w k c cZ := by
  obtain ⟨sPostSp, hDispSp, hAccSp⟩ := hSp sPost hOk
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, _, hMemZ, hFault, hDet⟩ :=
    checked_cursor_refines_dispatch_ok art obs (hPtr ▸ hDispSp)
  obtain ⟨k, hFacts⟩ := commit_step_facts hMemZ hAccSp hDispSp hOk hFit hInv
    (typed_of_exec w hB hPol h22 hSign hScope)
  exact ⟨a, z, k, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hFault, hDet⟩, hFacts⟩

/-- Full replay-certificate Core protocol preservation theorem directly from
    `FullCursorReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_core_full_cursor_replay_chain_step
    (cert : FullCursorReplayCertificate)
    (hRegFacts :
      cert.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts cert.lowerReplay.target)
    (hNarrowFacts :
      cert.lowerReplay.narrowFacts.cert =
        LowerNarrowMask.computeNarrowFacts cert.lowerReplay.target)
    (hSz : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      Percolator.Core.dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {x : Input} {sPost : SvmState}
    (hIn : CursorRuntimeInput cert x) (contract : RuntimeInputContract x
      (serializeTxWithCpiSp c metas signers ix w.progId hCpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hSp : StackSpAccAgreement Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi)
      (serializeTxWithCpiSp c metas signers ix w.progId hCpi sbpfInitStackSp))
    (hOk : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (hFit : CommitSlotsInAccMem c metas signers sPost)
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi) :
    ∃ (a : LoadedArtifact) (z : Output) (k : StepKind),
      CheckedElfExec (cert.toCheckedArtifact hRegFacts hNarrowFacts) x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
      let cZ := commitTx c metas signers (machineSvmState z)
      cZ = executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi ∧
      cZ = executeChainTxnWithCpiSp c w.progId Percolator.Core.dispatch metas signers ix hCpi
        sbpfInitStackSp ∧
      CoreStepFacts w k c cZ := by
  obtain ⟨sPostSp, hDispSp, hAccSp⟩ := hSp sPost hOk
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, _, hMemZ, hFault, hDet⟩ :=
    checkedCursor_halts_of_spec cert hRegFacts hNarrowFacts w.progId Percolator.Core.dispatch
      hSource contract hIn hSrc (contract.ptrEq ▸ runEntry_ok_iff.mpr hDispSp)
  obtain ⟨k, hFacts⟩ := commit_step_facts hMemZ hAccSp hDispSp hOk hFit hInv
    (typed_of_exec w hB hPol h22 hSign hScope)
  exact ⟨a, z, k, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hFault, hDet⟩,
    hSzE.trans hSz, hSha.trans hHex, hFacts⟩

variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- Headline certified-ELF dispatch-success refinement for `Percolator.Core.entrypoint`
    over environment-independent `CheckedArtifact`. -/
theorem certified_core_refines_dispatch_ok
    (obs : CheckedCursorRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hOk : Percolator.Core.dispatch x.ptr s = .ok () post) :
    Percolator.Core.entrypoint x.ptr s = (0, post) ∧
      CheckedCursorMachineOutcome art x 0 post :=
  ⟨entry_ok_iff.mpr hOk, checked_cursor_refines_dispatch_ok art obs hOk⟩

/-- Headline certified-ELF dispatch-error refinement for `Percolator.Core.entrypoint`
    over environment-independent `CheckedArtifact`. -/
theorem certified_core_refines_dispatch_err {code : UInt64}
    (obs : CheckedCursorRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hErr : Percolator.Core.dispatch x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CheckedCursorMachineOutcome art x norm post ∧ norm ≠ 0 :=
  checked_cursor_refines_dispatch_err art obs hErr

/-- Dead and unassigned opcodes halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_core_unknown_opcode_rejects {s1 : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CheckedCursorRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hParse : parseIxOnly x.ptr s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat) (hDead : isDeadOp (s.readU8 ix.ptr)) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧
      PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs (dispatch_invalid_opcodes_err hParse hLen hDead)
    (by decide)

/-- Empty instruction buffers halt with `Err.invalidInstructionData` (`≠ 0`) on the checked ELF. -/
theorem certified_core_empty_ix_rejects {s1 : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CheckedCursorRuntimeObligations art Percolator.Core.dispatch lowerPriv x s)
    (hParse : parseIxOnly x.ptr s = .ok (n, acc0, ix, progId) s1)
    (hEmpty : ¬ 1 ≤ ix.len.toNat) :
    CheckedCursorMachineOutcome art x Err.invalidInstructionData s ∧
      Err.invalidInstructionData ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs (dispatch_empty_ix_err hParse hEmpty) (by decide)

/-- Persistent `Chain` commit lift for any succeeding `Percolator.Core.dispatch` transaction. -/
theorem certified_core_chain_txn_commit : CursorChainCommit art Percolator.Core.dispatch :=
  lift_chain_txn_cursor_to_checked_elf art

end Percolator.Verify.TypedCertifiedCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedCore."
