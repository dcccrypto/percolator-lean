import LeanSVM.Verify.CheckedDispatch
import Percolator.EvilMatcher

/-!
Certified-ELF composition leaf for `Percolator.EvilMatcher` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `DirectRuntimeObligations` and
`FullReplayCertificate` (`CheckedDispatch`) for `EvilMatcher.handleEvil`,
unknown-attackMode rejection (`attackMode ≥ 8`), and `Chain` commits.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedEvilMatcher
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.RuntimeHostSafety
open Percolator Percolator.EvilMatcher LeanSVM.Verify.CheckedDispatch
def expectedElfSize : Nat := 1776
def expectedSha256Hex : String := "eb1d09e5c2952fee6efdcf7cb5dfe5c937464148d4311fa5566f36c38469d3c1"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    EvilMatcher.entrypoint input s = (0, post) ↔ EvilMatcher.handleEvil input s = .ok () post :=
  runEntry_ok_iff

/-- Core direct-ABI refinement bridge for `EvilMatcher.entrypoint` (`handleEvil`)
    over environment-independent `CheckedArtifact`. -/
theorem certified_evilMatcher_refines_runEntry
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState} {rc : UInt64}
    (obs : DirectRuntimeObligations art EvilMatcher.handleEvil lowerPriv x s)
    (hRun : EvilMatcher.entrypoint x.ptr s = (rc, post)) :
    CheckedExactMachineOutcome art x rc post :=
  checked_refines_runEntry art obs hRun

/-- Unknown attack modes (`attackMode ≥ 8`) halt with `PErr.invalidInstruction` (`≠ 0`). -/
theorem certified_evilMatcher_unknown_attackMode_rejects
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s : SvmState}
    {n : UInt64} {ctx : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (obs : DirectRuntimeObligations art EvilMatcher.handleEvil lowerPriv x s)
    (hParse : parseIxOnly x.ptr s = .ok (n, ctx, ix, pid) s)
    (hN : 1 ≤ n.toNat) (hLen : 80 ≤ ix.len.toNat)
    (hGe : 8 ≤ (s.readU8 (dataPtr ctx + 48)).toNat) :
    CheckedExactMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hNe : ∀ k : UInt8, k.toNat < 8 → (s.readU8 (dataPtr ctx + 48) == k) = false :=
    fun k hk => beq_false_of_ne (op_ne_of_lt_le hGe hk)
  have hReq : SolanaM.require (n >= 1 && ix.len >= 80) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr hN),
       decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen)⟩)
  have hErr : EvilMatcher.handleEvil x.ptr s = .err PErr.invalidInstruction s := by
    unfold EvilMatcher.handleEvil
    rw [bind_ok hParse]
    dsimp only
    rw [bind_ok hReq]
    change (if (s.readU8 (dataPtr ctx + 48) == 0) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 1) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 2) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 3) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 4) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 5) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 6) = true then _
      else if (s.readU8 (dataPtr ctx + 48) == 7) = true then _
      else SolanaM.fail PErr.invalidInstruction) s = .err PErr.invalidInstruction s
    simp only [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide),
      hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide), hNe 7 (by decide),
      Bool.false_eq_true, ↓reduceIte]
    rfl
  exact checked_refines_err_nonzero art obs hErr (by decide)

/-- Persistent `Chain` commit lift for any succeeding `EvilMatcher.handleEvil` transaction. -/
theorem certified_evilMatcher_chain_txn_commit
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    {initSp : UInt64} {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : DirectRuntimeObligations art EvilMatcher.handleEvil lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : EvilMatcher.handleEvil ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec art x a z ∧ z.finalHost = post.toMeta ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId EvilMatcher.handleEvil metas signers ix cpi initSp := by
  have hRun : EvilMatcher.entrypoint x.ptr
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = (0, post) := by
    rw [hPtr]
    exact entry_ok_iff.mpr hOk
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, hMem, hFault, hDet⟩ :=
    certified_evilMatcher_refines_runEntry art obs hRun
  refine ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hFault, hDet⟩, hHost, ?_⟩
  rw [hMem.commitTx_eq hFit]
  simp only [executeChainTxnWithCpiSp, hOk]

/-- Full replay-certificate `Chain` commit lift for `EvilMatcher.handleEvil` directly from
    `FullReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_evilMatcher_full_replay_chain_commit
    (cert : FullReplayCertificate)
    (hSz : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      EvilMatcher.handleEvil cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input} {post : SvmState}
    (hContract : RuntimeInputContract x
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = spillRegion cert x)
    (hRodata : RodataMirror x.initMem x.rodataBase cert.optReplay.optProg.rodata)
    (hBelow : x.rodataBase.toNat + cert.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (spillRegion cert x) x.hostState.cpiHandler
      x.hostState.cpiReturnDataHandler)
    (hLower : CertifiedEndToEnd.LowerEvidence.RefinementConditions
      cert.toLowerEvidence cert.lowerReplay.target (abiObservationInput x))
    (hOk : EvilMatcher.handleEvil ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
      z.finalHost = post.toMeta ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId EvilMatcher.handleEvil metas signers ix cpi
          sbpfInitStackSp := by
  obtain ⟨a, z, hExec, hHost, hCommit⟩ :=
    fullReplay_chain_step cert c progId EvilMatcher.handleEvil hSource
      hContract hSp hPriv hRodata hBelow hCpiPriv hLower hOk hFit
  exact ⟨a, z, hExec, hExec.2.1.trans hSz, hExec.2.2.1.trans hHex, hHost, hCommit⟩

end Percolator.Verify.TypedCertifiedEvilMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedEvilMatcher."
