import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedInsWithdrawPayment

/-!
Certified-ELF composition leaf for `Percolator.InsuranceModule` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `InsuranceModule.entrypoint` /
`InsuranceModule.dispatch` withdrawal payment closure (`poolKind = 0, 1`), unknown-opcode
rejection, and `Chain` lifting.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedInsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedInsWithdrawPayment
def expectedElfSize : Nat := 28112
def expectedSha256Hex : String :=
  "44cb24e7cdbf745e4bbe122c37ececf4c3fe41ad632b106c4b6af5bb799750b9"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    InsuranceModule.entrypoint input s = (0, post) ↔
      InsuranceModule.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    InsuranceModule.dispatch input s =
      (if op == 0 then handleInitPool input
       else if op == 1 then handleDeposit input
       else if op == 2 then handleWithdraw input
       else if op == 3 then handleCloseReceipt input
       else if op == 4 then handleRequestWithdraw input
       else if op == 5 then handleCancelWithdraw input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  unfold InsuranceModule.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Final-state insurance/buffer payment postcondition (burned shares and exact SPL/cash deltas). -/
def InsuranceWithdrawPost (kind : UInt8) (s post : SvmState)
    (pool receipt mkt destTok vault : AccountView) (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop :=
  post.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
    s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
  post.readU64 (receipt.dataPtr + InsRecOff.shares) =
    s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
  (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
    payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
    splBalance post destTok = splBalance s destTok + payout ∧
    splBalance post vault = splBalance s vault - payout ∧
    post.readU64 (mkt.dataPtr + poolCashOff kind) =
      s.readU64 (mkt.dataPtr + poolCashOff kind) - payout)
private theorem peek_kind {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (byte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
    peekPoolKind input s = .ok kind s := by
  have n10 := of_decide_eq_true (Bool.and_eq_true_iff.mp H.parsed.ok).1
  have hn : n ≥ 1 := UInt64.le_trans (by decide : (1 : UInt64) ≤ 10) n10
  have hl : s.readU64 (pool + ABI.accDataLenOffset) > InsPoolOff.poolKind :=
    UInt64.lt_of_lt_of_le (by decide : InsPoolOff.poolKind < InsPoolOff.size) H.guards.poolLen
  unfold peekPoolKind
  rw [bind_ok H.parsed.parse]
  dsimp only
  rw [bind_ok (show AccountView.dataLen pool s =
    .ok (s.readU64 (pool + ABI.accDataLenOffset)) s from rfl)]
  simp only [hn, hl, decide_true, Bool.true_and, ↓reduceIte]
  exact congrArg (SvmStep.ok · s) byte

/-- Headline certified-ELF withdrawal payment closure (`poolKind = 0` insurance pool). -/
theorem certified_insuranceModule_withdraw_insurance_payment_exists
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s : SvmState} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (H : WdHyps 0 s x.ptr n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 0 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (hOp : OpcodeInput 2 x.ptr s) (hKind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 0)
    (hLink : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    ∃ post, InsuranceModule.entrypoint x.ptr s = (0, post) ∧
      CheckedCursorMachineOutcome art x 0 post ∧
      InsuranceWithdrawPost 0 s post pool receipt mkt destTok vault ix ins := by
  obtain ⟨post, hRun, hPost⟩ := handleWithdrawInsurance_payment_exists H X hLink
  have hDisp : InsuranceModule.dispatch x.ptr s = .ok () post := by
    rw [dispatch_eq_of_opcode hOp]
    simpa [handleWithdraw, bind_ok (peek_kind H hKind)] using hRun
  exact ⟨post, entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp, hPost⟩

/-- Headline certified-ELF withdrawal payment closure (`poolKind = 1` buffer pool). -/
theorem certified_insuranceModule_withdraw_buffer_payment_exists
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s : SvmState} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (H : WdHyps 1 s x.ptr n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 1 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (hOp : OpcodeInput 2 x.ptr s) (hKind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
    (hLink : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    ∃ post, InsuranceModule.entrypoint x.ptr s = (0, post) ∧
      CheckedCursorMachineOutcome art x 0 post ∧
      InsuranceWithdrawPost 1 s post pool receipt mkt destTok vault ix ins := by
  obtain ⟨post, hRun, hPost⟩ := handleWithdrawBuffer_payment_exists H X hLink
  have hDisp : InsuranceModule.dispatch x.ptr s = .ok () post := by
    rw [dispatch_eq_of_opcode hOp]
    simpa [handleWithdraw, bind_ok (peek_kind H hKind)] using hRun
  exact ⟨post, entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp, hPost⟩

/-- Unknown opcodes (`op ≥ 6`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_insuranceModule_unknown_opcode_rejects
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 6 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hErr : InsuranceModule.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [op_ne_of_lt_le hGe (k := 0) (by decide), op_ne_of_lt_le hGe (k := 1) (by decide),
      op_ne_of_lt_le hGe (k := 2) (by decide), op_ne_of_lt_le hGe (k := 3) (by decide),
      op_ne_of_lt_le hGe (k := 4) (by decide), op_ne_of_lt_le hGe (k := 5) (by decide),
      SolanaM.fail]
  exact checked_cursor_refines_err_nonzero art obs hErr (by decide)

/-- Persistent `Chain` commit lift for any succeeding `InsuranceModule.dispatch` transaction. -/
theorem certified_insuranceModule_chain_txn_commit
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CheckedChainCommitOutcome art c progId InsuranceModule.dispatch metas signers ix cpi
      initSp x :=
  lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit

/-- Full replay-certificate `Chain` commit lift for `InsuranceModule.dispatch` directly from
    `FullCursorReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_insuranceModule_full_cursor_replay_chain_commit
    (cert : FullCursorReplayCertificate)
    (hSz : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      InsuranceModule.dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input} {post : SvmState}
    (hIn : CursorRuntimeInput cert x
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hOk : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId InsuranceModule.dispatch metas signers ix cpi
          sbpfInitStackSp := by
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId InsuranceModule.dispatch hSource hIn hSrc hOk hFit
  exact ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩,
    hSzE.trans hSz, hSha.trans hHex, hCommit⟩

end Percolator.Verify.TypedCertifiedInsuranceModule
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedInsuranceModule."
