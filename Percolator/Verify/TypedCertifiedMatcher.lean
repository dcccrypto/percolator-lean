import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.TypedMatcherSpecs

/- Checked Matcher handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedMatcher
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.Matcher
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedMatcherSpecs
def expectedElfSize : Nat := 12176
def expectedSha256Hex : String := "70b2b05b3b5290f209f510105d405728abdfdaf50d9ab7bd76181e1f2aa5c009"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    Matcher.entrypoint input s = (0, post) ↔ Matcher.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, handleInitPropAmm), (1, handleUpdatePropAmm), (2, handlePropAmmQuote)]
checked_dispatch dispatch_eq_of_opcode for Matcher.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_matcher_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 3 as certified_matcher_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Transparent post-state config-update readback predicate shared by `post` and `machineSvmState z`. -/
abbrev MatcherConfigFields (s t : SvmState) (ctx : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : Prop :=
  t.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
  readPubkey t (dataPtr ctx + PropOff.owner) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
  readPubkey t (ownerPtr ctx) = readPubkey s progId ∧
  t.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
  t.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
  t.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20)

/-- Headline certified-ELF config authorization theorem for `Matcher.entrypoint` (Op 1):
lifts `matcher_config_requires_authority` and explicit `machineSvmState z` readback to the ELF. -/
theorem certified_matcher_config_requires_authority
    {ctx authority : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CheckedCursorRuntimeObligations art Matcher.dispatch lowerPriv x s) (hOp : OpcodeInput 1 x.ptr s)
    (hParse : Input.parseStrict2 x.ptr PErr.aliasedAccounts s = .ok (ctx, authority, ix, progId) s)
    (hEntry : Matcher.entrypoint x.ptr s = (0, post)) (hCtx : ctx.toNat + 360 < 2 ^ 64) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (keyPtr authority) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
      readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
      s.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
      28 ≤ ix.len.toNat ∧ (s.readU64 (ix.ptr + 4)).toNat ≤ 10000 ∧
      0 < (s.readU64 (ix.ptr + 20)).toNat ∧
      MatcherConfigFields s post ctx ix progId ∧
      memEqOutside post.mem s.mem (inSpanNat (dataPtr ctx + 176) 25) ∧
      (ACC_MEM_LO.toNat ≤ ctx.toNat →
        MatcherConfigFields s (machineSvmState z) ctx ix progId ∧
        (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → ¬ inSpanNat (dataPtr ctx + 176) 25 y →
          (machineSvmState z).mem y = s.mem y)) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleUpdatePropAmm x.ptr s = .ok () post := handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry
  obtain ⟨a, z, hW⟩ := checked_cursor_refines_dispatch_ok art obs hDisp
  obtain ⟨hS, hWr, hAuth, hOwn, hMag, hLen, hIx, hSp, hFill,
    hPMag, hPOwn, hPProg, hPSp, hPImp, hPFill, hFrame⟩ :=
    matcher_config_requires_authority x.ptr s post ctx authority ix progId hParse hRun hCtx
  refine ⟨a, z, hW, hS, hWr, hAuth, hOwn, hMag, hLen, hIx, hSp, hFill,
    ⟨hPMag, hPOwn, hPProg, hPSp, hPImp, hPFill⟩, hFrame, fun hAcc => ?_⟩
  have hMem := hW.2.2.2.2.2.2.2.1
  have hD : (dataPtr ctx).toNat = ctx.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  refine ⟨?_, fun y hy hOut => (hMem y hy).trans (hFrame y hOut)⟩
  have lo : ACC_MEM_LO.toNat ≤ (dataPtr ctx).toNat := by omega
  have hi : (dataPtr ctx).toNat + 272 ≤ 2 ^ 64 := by omega
  simp (disch := first | assumption | exact fieldFits hi (by decide) | exact fieldFits (Nat.le_of_lt hCtx) (by decide))
    only [MatcherConfigFields, ownerPtr, accMemEq_readU32_off hMem, accMemEq_readPubkey_off hMem,
      accMemEq_readU64_off hMem]
  exact ⟨hPMag, hPOwn, hPProg, hPSp, hPImp, hPFill⟩

/-- Headline certified-ELF quote security theorem for `Matcher.entrypoint` (Op 2):
lifts `matcher_match_return_header_and_bounds` directly to `machineSvmState z` on the ELF. -/
theorem certified_matcher_quote_bounds
    {n : UInt64} {ctx : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CheckedCursorRuntimeObligations art Matcher.dispatch lowerPriv x s) (hOp : OpcodeInput 2 x.ptr s)
    (hParse : Input.parseIxOnly x.ptr s = .ok (n, ctx, ix, progId) s)
    (hEntry : Matcher.entrypoint x.ptr s = (0, post))
    (hCtx : ctx.toNat + 360 < 2 ^ 64) (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hIxA : ACC_MEM_LO.toNat ≤ ix.ptr.toNat) (hIxW : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr ctx) PropOff.size ix.ptr ix.len)
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      let mz := machineSvmState z
      s.mem ctx = ABI.nonDupMarker ∧ s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
      s.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
      s.readU8 (dataPtr ctx + PropOff.paused) = 0 ∧ 1 ≤ n.toNat ∧ 80 ≤ ix.len.toNat ∧
      1 ≤ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ∧ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 ∧
      1 ≤ (s.readU8 (dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ∧
      (s.readU8 (dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ≤ 8 ∧
      mz.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
      mz.readU32 (dataPtr ctx + PropOff.status) = 0 ∧
      mz.readU64 (dataPtr ctx + PropOff.seq) = s.readU64 (ix.ptr + 24) ∧
      (∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 → QuoteLeg s mz (dataPtr ctx) ix.ptr j) ∧
      readPubkey mz (dataPtr ctx + PropOff.owner) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
      mz.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (dataPtr ctx + PropOff.halfSpreadBps) ∧
      mz.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (dataPtr ctx + PropOff.impactBps) ∧
      mz.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (dataPtr ctx + PropOff.maxFillQty) ∧
      mz.readU8 (dataPtr ctx + PropOff.paused) = s.readU8 (dataPtr ctx + PropOff.paused) ∧
      mz.readU8 (dataPtr ctx + PropOff.allowedCount) = s.readU8 (dataPtr ctx + PropOff.allowedCount) ∧
      (∀ i : UInt64, i.toNat < 8 →
        mz.readU64 (dataPtr ctx + (PropOff.allowedMarkets + i * 8)) =
          s.readU64 (dataPtr ctx + (PropOff.allowedMarkets + i * 8))) ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → ¬ inSpanNat (dataPtr ctx) 144 y → mz.mem y = s.mem y) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handlePropAmmQuote x.ptr s = .ok () post := handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry
  obtain ⟨a, z, hW⟩ := checked_cursor_refines_dispatch_ok art obs hDisp
  obtain ⟨hND, hWr, hOwn, hLen, hMag, hPau, hN, hIx, hL1, hL8, hA1, hA8,
    hPMag, hPSt, hPSeq, hLegs, hPOwn, hPSp, hPImp, hPFill, hPPau, hPAlc, hPMkts, hFrame⟩ :=
    matcher_match_return_header_and_bounds x.ptr s post n ctx ix progId
      hParse hRun hCtx hAcc hIxA hIxW hDisj hLo hHi
  have hMem := hW.2.2.2.2.2.2.2.1
  have hD : (dataPtr ctx).toNat = ctx.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  refine ⟨a, z, hW, hND, hWr, hOwn, hLen, hMag, hPau, hN, hIx, hL1, hL8, hA1, hA8, ?_⟩
  have lo : ACC_MEM_LO.toNat ≤ (dataPtr ctx).toNat := by omega
  have hi : (dataPtr ctx).toNat + 272 ≤ 2 ^ 64 := by omega
  simp (disch := first
    | assumption
    | apply fieldFits hi
      decide
    | apply byteFits hi
      decide)
    only [accMemEq_readU32_off hMem, accMemEq_readPubkey_off hMem, accMemEq_readU64_off hMem, accMemEq_readU8_off hMem]
  refine ⟨hPMag, hPSt, hPSeq, ?_, hPOwn, hPSp, hPImp, hPFill, hPPau, hPAlc,
    ?_, fun y hy hOut => (hMem y hy).trans (hFrame y hy hOut)⟩
  · intro j hj
    have hj8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) hL8
    have hO1 : (PropOff.quotesBase + j * 16).toNat = 16 + j.toNat * 16 :=
      u64_add_mul_toNat_noWrap (show 16 + j.toNat * 16 < 2 ^ 64 from by omega)
    have hO2 : ((PropOff.quotesBase + j * 16) + 8).toNat = 16 + j.toNat * 16 + 8 :=
      (u64_add_ofNat_toNat_noWrap (k := 8) (by omega)).trans (by omega)
    have hEq1 := accMemEq_readU64_off hMem (dataPtr ctx) (PropOff.quotesBase + j * 16)
      (by omega) (by omega)
    have hEq2 := accMemEq_readU64_off hMem (dataPtr ctx)
      ((PropOff.quotesBase + j * 16) + 8) (by omega) (by omega)
    simpa only [QuoteLeg, hEq1, hEq2] using hLegs j hj
  · intro i hi
    have hO : (PropOff.allowedMarkets + i * 8).toNat = 208 + i.toNat * 8 :=
      u64_add_mul_toNat_noWrap (show 208 + i.toNat * 8 < 2 ^ 64 from by omega)
    exact (accMemEq_readU64_off hMem (dataPtr ctx) (PropOff.allowedMarkets + i * 8)
      (by omega) (by omega)).trans (hPMkts i hi)

end Percolator.Verify.TypedCertifiedMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedMatcher."
