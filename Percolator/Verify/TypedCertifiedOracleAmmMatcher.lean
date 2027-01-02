import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.TypedOracleAmmSpecs

/- Checked OracleAmmMatcher handlers. Commit lifting is shared in PromiseCertifiedForward. -/

-- Keep `readU8` opaque to `simp`; the SDK tags `readU8 = mem` as `@[simp]`.
attribute [-simp] LeanSVM.Verify.MemBytes.readU8_mem_byte
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedOracleAmmMatcher
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedOracleAmmSpecs
def expectedElfSize : Nat := 36008
def expectedSha256Hex : String := "580eeece1aaf591cbb1b7412c15308503d7c0b25e234cdbf63d47f1fa6894bd1"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    OracleAmmMatcher.entrypoint input s = (0, post) ↔
      OracleAmmMatcher.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, handleInitOracleAmm), (2, handleOracleAmmQuote),
    (3, handleRequestAmmExit), (4, handleCancelAmmExit)]
checked_dispatch dispatch_eq_of_opcode for OracleAmmMatcher.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_oracleAmm_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Headline certified-ELF quote security theorem for `OracleAmmMatcher.entrypoint` (Op 2). -/
theorem certified_oracleAmm_quote_sound
    (obs : CheckedCursorRuntimeObligations art OracleAmmMatcher.dispatch lowerPriv x s) (hOp : OpcodeInput 2 x.ptr s)
    (hEntry : OracleAmmMatcher.entrypoint x.ptr s = (0, post)) :
    CheckedCursorMachineOutcome art x 0 post ∧
      type_of% (oracleAmm_match_bounds_and_return_header
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  ⟨checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry),
    oracleAmm_match_bounds_and_return_header
      (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩
private theorem init_parsed_authority {input : Ptr} {s post : SvmState}
    (h : handleInitOracleAmm input s = .ok () post) :
    ∃ (n : UInt64) (ctx lpPflAcc percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, ctx, ix, progId) s ∧
      nextCursor ctx s = .ok lpPflAcc s ∧ nextCursor lpPflAcc s = .ok percProg s ∧
      AccountView.isSigner ctx s = .ok true s ∧ AccountView.isWritable ctx s = .ok true s ∧
      (∃ nz, ammPubkeyIsZero (keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      AccountView.isExecutable percProg s = .ok true s := by
  unfold handleInitOracleAmm at h
  svm_symexec h
  obtain ⟨nz, hNz, h⟩ :=
    (do_bind_pure_ok_iff (by simp only [ammPubkeyIsZero, SvmPeel.PureOp.pureM]) ..).mp h
  svm_symexec h
  exact ⟨n, ctx, lpPflAcc, percProg, ix, progId, hparse, hcursor, hcursor_1,
    by simp [AccountView.isSigner, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_2],
    by simp [AccountView.isWritable, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_3],
    ⟨nz, hNz, by simpa using hreq_8⟩,
    by simp [AccountView.isExecutable, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_9]⟩

/-- Headline certified-ELF dispatcher authorization theorem for `OracleAmmMatcher.entrypoint`. -/
theorem certified_oracleAmm_config_requires_authority
    (obs : CheckedCursorRuntimeObligations art OracleAmmMatcher.dispatch lowerPriv x s) (hOp : OpcodeInput op x.ptr s)
    (hEntry : OracleAmmMatcher.entrypoint x.ptr s = (0, post)) :
    CheckedCursorMachineOutcome art x 0 post ∧
      (op = 0 ∨ op = 2 ∨ op = 3 ∨ op = 4) ∧
      (op = 0 → ∃ (n : UInt64) (ctx lpPflAcc percProg : AccountView) (ix : LeanSVM.ByteSlice)
        (progId : Ptr),
        parseIxOnly x.ptr s = .ok (n, ctx, ix, progId) s ∧
        nextCursor ctx s = .ok lpPflAcc s ∧ nextCursor lpPflAcc s = .ok percProg s ∧
        AccountView.isSigner ctx s = .ok true s ∧ AccountView.isWritable ctx s = .ok true s ∧
        (∃ nz, ammPubkeyIsZero (keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
        AccountView.isExecutable percProg s = .ok true s) ∧
      (op = 2 → ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr)
        (reqSeq maxQty : UInt64),
        Input.parseStrict3 x.ptr PErr.aliasedAccounts s =
          .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
        d = dataPtr ctx ∧ reqSeq = s.readU64 (ix.ptr + 24) ∧
        maxQty = s.readU64 (ix.ptr + 32 + 16) ∧ s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
        readPubkey s (keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
        (SpanValid d AmmOff.size →
          post.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
          post.readU32 (d + AmmOff.status) = 0 ∧
          post.readU64 (d + AmmOff.seq) = reqSeq ∧
          post.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty)) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hEq := dispatch_eq_of_opcode hOp
  refine ⟨checked_cursor_refines_dispatch_ok art obs hDisp, ?_, ?_, ?_⟩
  · obtain ⟨h, mem, _⟩ := (selectOp_iff (rows := rows) (by decide)).mp (hEq.symm.trans hDisp)
    have : op ∈ rows.map Prod.fst := List.mem_map.mpr ⟨(op, h), mem, rfl⟩
    simpa [rows] using this
  · intro h0
    subst h0
    exact init_parsed_authority (by simpa [hEq, selectOp, rows] using hDisp)
  · intro h2
    subst h2
    obtain ⟨ctx, feed, lp, ix, prog, d, seq, qty, hP, hD, hS, hQ, hM, hK, hPost⟩ :=
      oracleAmm_match_bounds_and_return_header (by simpa [hEq, selectOp, rows] using hDisp)
    exact ⟨ctx, feed, lp, ix, prog, d, seq, qty, hP, hD, hS, hQ, hM, hK, fun hv =>
      let ⟨m, st, sq, fl, _⟩ := hPost hv
      ⟨m, st, sq, fl⟩⟩

/-- Unknown/retired opcodes (`op ∉ {0, 2, 3, 4}`) halt with `PErr.invalidInstruction` (`≠ 0`). -/
theorem certified_oracleAmm_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art OracleAmmMatcher.dispatch lowerPriv x s) (hOp : OpcodeInput op x.ptr s)
    (hNe0 : op ≠ 0) (hNe2 : op ≠ 2) (hNe3 : op ≠ 3) (hNe4 : op ≠ 4) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs
    (by simp [dispatch_eq_of_opcode hOp, selectOp, rows, hNe0, hNe2, hNe3, hNe4, SolanaM.fail]) (by decide)

end Percolator.Verify.TypedCertifiedOracleAmmMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedOracleAmmMatcher."
