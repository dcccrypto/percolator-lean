import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedEwmaAndOcoSpecs

/-!
Certified-ELF composition leaf for `Percolator.EwmaOracle` (Issues #105, #169).
Composes environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` and
`FullCursorReplayCertificate` (`TypedCertifiedElfBridge`) with `EwmaOracle.entrypoint` /
`EwmaOracle.dispatch` specs, explicit `machineSvmState z` readback, unknown-opcode rejection,
and `Chain` commit lifting.
Zero `Lean.Environment`, zero `StrictElfArtifact`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedEwmaOracle
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView LeanSVM.Math
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.EwmaOracle
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedEwmaAndOcoSpecs
def expectedElfSize : Nat := 27008
def expectedSha256Hex : String :=
  "11bcb45e44836b54aeb7c9ddb47ee4d000dfdfd3f1e0450f1dfadce233a64f5e"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    EwmaOracle.entrypoint input s = (0, post) ↔ EwmaOracle.dispatch input s = .ok () post :=
  runEntry_ok_iff
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    EwmaOracle.dispatch input s =
      (if op == 0 then handleInitEwmaOracle input
       else if op == 1 then handleCrank input
       else if op == 2 then handleTriggerSettle input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  unfold EwmaOracle.dispatch
  simp only [bind_ok hP, bind_ok hR, bind_ok hL]

/-- Headline certified-ELF initialization theorem for `EwmaOracle.entrypoint` (Op 0). -/
theorem certified_ewmaOracle_init_pins_authorities
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput 0 x.ptr s) (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      ∃ (cfg ewo perc mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : UInt64)
        (mode : UInt8) (s1 : SvmState),
        s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
        readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
        s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧
        s.readU32 (dataPtr cfg + EwoOff.magic) = 0 ∧
        s.readU8 (perc + ABI.accIsExecutableOffset) ≠ 0 ∧
        readPubkey s (keyPtr perc) ≠ readPubkey s progId ∧ mode = s.readU8 (ix.ptr + 2) ∧
        verifyEwoPda cfg ewo (s.readU8 (ix.ptr + 1)) progId s = .ok () s1 ∧
        readPubkey s1 (ownerPtr mkt) = readPubkey s1 (keyPtr perc) ∧
        s1.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
        s1.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        s1.readU8 (dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
        readPubkey s1 (dataPtr mkt + MktOff.oracleAuth) = readPubkey s1 (keyPtr ewo) ∧
        (mode == MODE_AFTER_HOURS || mode == MODE_TERMINAL) = true := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleInitEwmaOracle x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  obtain ⟨a, z, hW⟩ := checked_cursor_refines_dispatch_ok art obs hDisp
  exact ⟨a, z, hW, hW.2.2.2.2.2.2.2.1, ewmaOracle_init_pins_authorities x.ptr s post hRun⟩

/-- Price-step clamp bound matching `TypedEwmaAndOcoSpecs.ewmaOracle_crank_price_clamp_and_horizon`. -/
def EwmaPriceStep (cur next step : UInt64) (empty : Bool) : Prop :=
  (∃ target, next = computeSettleStepU64 cur target step empty ∧ (empty = true → next = target) ∧
      (empty = false → target ≥ cur →
        next = cur + (if target - cur < step then target - cur else step)) ∧
      (empty = false → ¬ target ≥ cur →
        next = cur - (if cur - target < step then cur - target else step))) ∨ next = cur ∨
    (∃ nudge, nudge.toNat ≤ step.toNat ∧
      ((next = (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE) ∨
        next = (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)) ∨
       (∃ (lastLive bandDelta : UInt64) (ahBandBps : UInt16) (premUp : Bool),
        let cand := if premUp then (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE)
          else (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)
        next = clampAfterHoursBandU64 cur cand lastLive bandDelta ahBandBps premUp)))

/-- Transparent crank post-state readback shared by `post` and `machineSvmState z`. -/
abbrev EwmaCrankPost (sC t : SvmState) (d : Ptr) (nextMark curSlot : UInt64) : Prop :=
  t.readU64 (d + EwoOff.ewmaPrice) = nextMark ∧ t.readU64 (d + EwoOff.lastCrankSlot) = curSlot ∧
  t.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
  readPubkey t (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧
  readPubkey t (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧
  (t.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
    t.readU8 (d + EwoOff.state) = STATE_TERMINATED)

/-- Headline certified-ELF crank security theorem for `EwmaOracle.entrypoint` (Op 1):
lifts `ewmaOracle_crank_price_clamp_and_horizon` and explicit `machineSvmState z` readback. -/
theorem certified_ewmaOracle_crank_sound
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput 1 x.ptr s) (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
        (mkt live ewo perc : AccountView) (st : UInt8),
        parseIxOnly x.ptr s = .ok (n, cfg, ix, progId) s ∧
        nextCursor cfg s = .ok mkt s ∧ nextCursor mkt s = .ok live s ∧
        nextCursor live s = .ok ewo s ∧ nextCursor ewo s = .ok perc s ∧
        let d := dataPtr cfg
        let m := dataPtr mkt
        s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
        readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
        s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧
        s.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
        (st == STATE_LIVE || st == STATE_SETTLING) = true ∧ st = s.readU8 (d + EwoOff.state) ∧
        readPubkey s (keyPtr perc) = readPubkey s (d + EwoOff.percProg) ∧
        readPubkey s (keyPtr mkt) = readPubkey s (d + EwoOff.market) ∧
        readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr perc) ∧
        s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
        s.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        (d.toNat + 376 ≤ 2 ^ 64 →
          ∃ (curSlot curTs maxAllowed nextMark : UInt64) (sClk sMd sB sC : SvmState),
            OracleAdapter.getClockSlotAndTs s = .ok (curSlot, curTs) sClk ∧
            let curMark := sClk.readU64 (m + MktOff.markPrice)
            let lastSlot := sClk.readU64 (m + MktOff.lastOracleSlot)
            let rawMax := sClk.readU64 (m + MktOff.maxMoveBps)
            let isEmpty := sClk.readU64 (m + MktOff.oiLong) == 0 &&
              sClk.readU64 (m + MktOff.oiShort) == 0 &&
              sClk.readU64 (m + MktOff.rawBasisLong) == 0 &&
              sClk.readU64 (m + MktOff.rawBasisShort) == 0
            let moveDen := if (curSlot == lastSlot + 1 && decide (rawMax > 1)) = true
              then 2 * BPS_DEN else BPS_DEN
            mulDiv64 curMark rawMax moveDen sClk = .ok maxAllowed sMd ∧
            (8 ≤ sClk.stackSp.toNat → maxAllowed.toNat = curMark.toNat * rawMax.toNat / moveDen.toNat) ∧
            EwmaPriceStep curMark nextMark maxAllowed isEmpty ∧
            cpiUpdateOracle cfg mkt ewo perc nextMark (sMd.readU8 (d + EwoOff.pdaBump)) sB =
              .ok () sC ∧
            EwmaCrankPost sC post d nextMark curSlot ∧
            (ACC_MEM_LO.toNat ≤ d.toNat →
              EwmaCrankPost sC (machineSvmState z) d nextMark curSlot)) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleCrank x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  obtain ⟨a, z, hW⟩ := checked_cursor_refines_dispatch_ok art obs hDisp
  have hMem := hW.2.2.2.2.2.2.2.1
  obtain ⟨n, cfg, ix, progId, mkt, live, ewo, perc, st, hP, h1, h2, h3, h4,
    hWrt, hOwn, hLen, hMag, hStOk, hStEq, hPerc, hMkt, hMktOwn, hMktLen, hMktMag, hTail⟩ :=
    ewmaOracle_crank_price_clamp_and_horizon x.ptr s post hRun
  refine ⟨a, z, hW, n, cfg, ix, progId, mkt, live, ewo, perc, st, hP, h1, h2, h3, h4,
    hWrt, hOwn, hLen, hMag, hStOk, hStEq, hPerc, hMkt, hMktOwn, hMktLen, hMktMag, fun hD => ?_⟩
  obtain ⟨sC, curSlot, curTs, maxAllowed, nextMark, sClk, sMd, sB,
    hClk, hMd, hQuot, hStep, hCpi, ⟨hEwma, hSlot, hSet, hPerc', hMkt', hSt'⟩, _⟩ := hTail hD
  exact ⟨curSlot, curTs, maxAllowed, nextMark, sClk, sMd, sB, sC,
    hClk, hMd, hQuot, hStep, hCpi, ⟨hEwma, hSlot, hSet, hPerc', hMkt', hSt'⟩, fun hAcc =>
    ⟨(accMemEq_readU64_off hMem (dataPtr cfg) EwoOff.ewmaPrice hAcc
        (show (dataPtr cfg).toNat + 336 + 8 ≤ 2 ^ 64 from by omega)).trans hEwma,
     (accMemEq_readU64_off hMem (dataPtr cfg) EwoOff.lastCrankSlot hAcc
        (show (dataPtr cfg).toNat + 352 + 8 ≤ 2 ^ 64 from by omega)).trans hSlot,
     (accMemEq_readU64_off hMem (dataPtr cfg) EwoOff.settledPrice hAcc
        (show (dataPtr cfg).toNat + 344 + 8 ≤ 2 ^ 64 from by omega)).trans hSet,
     (accMemEq_readPubkey_off hMem (dataPtr cfg) EwoOff.percProg hAcc
        (show (dataPtr cfg).toNat + 16 + 32 ≤ 2 ^ 64 from by omega)).trans hPerc',
     (accMemEq_readPubkey_off hMem (dataPtr cfg) EwoOff.market hAcc
        (show (dataPtr cfg).toNat + 48 + 32 ≤ 2 ^ 64 from by omega)).trans hMkt',
     (accMemEq_readU8_off hMem (dataPtr cfg) EwoOff.state hAcc
        (show (dataPtr cfg).toNat + 4 < 2 ^ 64 from by omega)).symm ▸ hSt'⟩⟩
theorem certified_ewmaOracle_unknown_opcode_rejects
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 3 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hErr : EwmaOracle.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [op_ne_of_lt_le hGe (k := 0) (by decide), op_ne_of_lt_le hGe (k := 1) (by decide),
      op_ne_of_lt_le hGe (k := 2) (by decide), SolanaM.fail]
  exact checked_cursor_refines_err_nonzero art obs hErr (by decide)
theorem certified_ewmaOracle_chain_txn_commit
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : EwmaOracle.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    CheckedChainCommitOutcome art c progId EwmaOracle.dispatch metas signers ix cpi initSp x :=
  lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit

/-- Full replay-certificate `Chain` commit lift for `EwmaOracle.dispatch` directly from
    `FullCursorReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
theorem certified_ewmaOracle_full_cursor_replay_chain_commit
    (cert : FullCursorReplayCertificate)
    (hSz : cert.expectedSize = expectedElfSize) (hHex : cert.expectedSha256Hex = expectedSha256Hex)
    (hSource : SourceCorrespondenceOn RuntimeInputContract
      EwmaOracle.dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata)
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input} {post : SvmState}
    (hIn : CursorRuntimeInput cert x
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hOk : EwmaOracle.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = expectedElfSize ∧ a.sha256Hex = expectedSha256Hex ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId EwmaOracle.dispatch metas signers ix cpi
          sbpfInitStackSp := by
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId EwmaOracle.dispatch hSource hIn hSrc hOk hFit
  exact ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩,
    hSzE.trans hSz, hSha.trans hHex, hCommit⟩

end Percolator.Verify.TypedCertifiedEwmaOracle
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedEwmaOracle."
