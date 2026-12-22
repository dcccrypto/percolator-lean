import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedVaultWithdrawFull

/-!
Certified-ELF composition leaf for `Percolator.PercolatorVault` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `PercolatorVault.entrypoint` /
`PercolatorVault.dispatch` delayed-exit request (Op 5) and withdrawal (Op 3) theorems,
unknown-opcode rejection, and `Chain` commit lifting.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedPercolatorVault
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.PercolatorVault Percolator.Verify.TypedCertifiedElfBridge
open Percolator.Verify.TypedVaultWithdrawFull Percolator.Verify.TypedVaultWithdrawFinal
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyForwardStep
def expectedElfSize : Nat := 69120
def expectedSha256Hex : String :=
  "abffc0196a2bdc86a626a7eb5907c8e02cafad9fe3747482a328303d870ec4e2"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    PercolatorVault.entrypoint input s = (0, post) ↔
      PercolatorVault.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    PercolatorVault.dispatch input s =
      (if op == 0 then handleInitVault input
       else if op == 1 then handleSetVaultMatcher input
       else if op == 2 then handleDepositVault input
       else if op == 3 then handleWithdrawVault input
       else if op == 4 then handleVaultTakeoverLiquidate input
       else if op == 5 then handleRequestWithdrawVault input
       else if op == 6 then handleCancelWithdrawVault input
       else if op == 7 then handleRequestVaultAmmExit input
       else if op == 8 then handleCancelVaultAmmExit input
       else if op == 9 then handleSettleMaturedWithdrawVault input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  unfold PercolatorVault.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Headline certified-ELF constructive delayed-withdrawal request theorem (Op 5). -/
theorem certified_percolatorVault_request_delayed_exists
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} (r : ReqAccs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s)
    (hDelay : s.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdr : ReqHdr (11 - 6 + UInt64.ofNat mkts.length) x.ptr r ix progId s)
    (room : StackRoom s 400) (align : s.stackSp.toNat % 8 = 0)
    (lay : ReqLay r ix mkts) (rh : ReqHyp r ix s)
    (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s.slot 2 s)
    (hOp : OpcodeInput 5 x.ptr s) :
    ∃ post, PercolatorVault.entrypoint x.ptr s = (0, post) ∧
      CheckedCursorMachineOutcome art x 0 post ∧ ReqPost r ix s post := by
  obtain ⟨post, hRun, hPost⟩ := handleRequestWithdrawVault_delayed_exists
    x.ptr r mkts ix progId s hDelay hdr room align lay rh fh
  have hDisp : PercolatorVault.dispatch x.ptr s = .ok () post := by
    rw [dispatch_eq_of_opcode hOp]
    simpa using hRun
  exact ⟨post, entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp, hPost⟩

/-- Headline certified-ELF constructive delayed-withdrawal settlement theorem (Op 3). -/
theorem certified_percolatorVault_withdraw_delayed_exists
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {nAccounts : UInt64} {x : Input}
    (a : Accs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts x.ptr a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s)
    (hOp : OpcodeInput 3 x.ptr s) :
    ∃ post, PercolatorVault.entrypoint x.ptr s = (0, post) ∧
      CheckedCursorMachineOutcome art x 0 post ∧
      WithdrawPostFull a ix s post (fun p => Wall a p ∨ CpiFoot s (WViews a mkts) p) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) =
          s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap) ∧
        post.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        post.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        post.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        post.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  obtain ⟨post, hRun, hPost⟩ := handleWithdrawVault_delayed_exists
    x.ptr a mkts ix progId s hDelay hPendPos hBurnLe hMatured safe hdr room align layT nh fh h BH PH C
  have hDisp : PercolatorVault.dispatch x.ptr s = .ok () post := by
    rw [dispatch_eq_of_opcode hOp]
    simpa using hRun
  exact ⟨post, entry_ok_iff.mpr hDisp, checked_cursor_refines_dispatch_ok art obs hDisp, hPost⟩

/-- Unknown opcodes (`op ≥ 10`) halt with `PErr.invalidInstruction` (`≠ 0`) on the checked ELF. -/
theorem certified_percolatorVault_unknown_opcode_rejects
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 10 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hErr : PercolatorVault.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [op_ne_of_lt_le hGe (k := 0) (by decide), op_ne_of_lt_le hGe (k := 1) (by decide),
      op_ne_of_lt_le hGe (k := 2) (by decide), op_ne_of_lt_le hGe (k := 3) (by decide),
      op_ne_of_lt_le hGe (k := 4) (by decide), op_ne_of_lt_le hGe (k := 5) (by decide),
      op_ne_of_lt_le hGe (k := 6) (by decide), op_ne_of_lt_le hGe (k := 7) (by decide),
      op_ne_of_lt_le hGe (k := 8) (by decide), op_ne_of_lt_le hGe (k := 9) (by decide), SolanaM.fail]
  exact checked_cursor_refines_err_nonzero art obs hErr (by decide)

/-- Persistent `Chain` commit lift for any succeeding `PercolatorVault.dispatch` transaction. -/
theorem certified_percolatorVault_chain_txn_commit
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CheckedChainCommitOutcome art c progId PercolatorVault.dispatch metas signers ix cpi initSp x :=
  lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit

/-- Full replay-certificate `Chain` commit lift for `PercolatorVault.dispatch` directly from
    `FullCursorReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_percolatorVault_full_cursor_replay_chain_commit
    (cert : FullCursorReplayCertificate)
    (hSz : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      PercolatorVault.dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input} {post : SvmState}
    (hIn : CursorRuntimeInput cert x
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hOk : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId PercolatorVault.dispatch metas signers ix cpi
          sbpfInitStackSp := by
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId PercolatorVault.dispatch hSource hIn hSrc hOk hFit
  exact ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩,
    hSzE.trans hSz, hSha.trans hHex, hCommit⟩

end Percolator.Verify.TypedCertifiedPercolatorVault
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedPercolatorVault."
