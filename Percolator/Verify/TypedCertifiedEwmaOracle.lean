import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.TypedEwmaAndOcoSpecs

/- Checked EwmaOracle handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedEwmaOracle
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView LeanSVM.Math
open Percolator Percolator.EwmaOracle
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedEwmaAndOcoSpecs
def expectedElfSize : Nat := 26928
def expectedSha256Hex : String := "299097d7b1e76558cb739d1d3d43b85fc3b02a741a4ed08d688ee55a032f02a7"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    EwmaOracle.entrypoint input s = (0, post) ↔ EwmaOracle.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, handleInitEwmaOracle), (1, handleCrank),
    (2, handleTriggerSettle)]
checked_dispatch dispatch_eq_of_opcode for EwmaOracle.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_ewmaOracle_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 3 as certified_ewmaOracle_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Headline certified-ELF initialization theorem for `EwmaOracle.entrypoint` (Op 0). -/
theorem certified_ewmaOracle_init_pins_authorities
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput 0 x.ptr s) (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      type_of% (ewmaOracle_init_pins_authorities x.ptr s post
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1,
      ewmaOracle_init_pins_authorities x.ptr s post (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩
/-- Price-step clamp bound matching `TypedEwmaAndOcoSpecs.ewmaOracle_crank_price_clamp_and_horizon`. -/
def EwmaPriceStep (cur next step : UInt64) (empty : Bool) : Prop :=
  PriceStep cur next step empty
/-- Transparent crank post-state readback shared by `post` and `machineSvmState z`. -/
abbrev EwmaCrankPost (sC t : SvmState) (d : Ptr) (nextMark curSlot : UInt64) : Prop :=
  Readback t sC d nextMark curSlot

/-- Headline certified-ELF crank security theorem for `EwmaOracle.entrypoint` (Op 1):
lifts `ewmaOracle_crank_price_clamp_and_horizon` and explicit `machineSvmState z` readback. -/
theorem certified_ewmaOracle_crank_sound
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput 1 x.ptr s) (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      CrankAccounts x.ptr s fun cfg mkt _live ewo perc _st =>
        ∃ (curSlot curTs maxAllowed nextMark : UInt64) (sClk sMd sB sC : SvmState),
          CrankTrace s post cfg mkt ewo perc curSlot curTs maxAllowed nextMark sClk sMd sB sC fun _ _ _ _ =>
            ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat →
              EwmaCrankPost sC (machineSvmState z) (dataPtr cfg) nextMark curSlot := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleCrank x.ptr s = .ok () post := handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry
  obtain ⟨a, z, hW⟩ := checked_cursor_refines_dispatch_ok art obs hDisp
  have hMem := hW.2.2.2.2.2.2.2.1
  obtain ⟨n, cfg, ix, progId, mkt, live, ewo, perc, st, hP, h1, h2, h3, h4,
    hWrt, hOwn, hLen, hMag, hStOk, hStEq, hPerc, hMkt, hMktOwn, hMktLen, hMktMag, hTail⟩ :=
    ewmaOracle_crank_price_clamp_and_horizon x.ptr s post hRun
  refine ⟨a, z, hW, n, cfg, ix, progId, mkt, live, ewo, perc, st, hP, h1, h2, h3, h4,
    hWrt, hOwn, hLen, hMag, hStOk, hStEq, hPerc, hMkt, hMktOwn, hMktLen, hMktMag, fun hD => ?_⟩
  obtain ⟨sC, curSlot, curTs, maxAllowed, nextMark, sClk, sMd, sB,
    hClk, hMd, hQuot, hStep, hCpi, hPost, _⟩ := hTail hD
  refine ⟨curSlot, curTs, maxAllowed, nextMark, sClk, sMd, sB, sC,
    hClk, hMd, hQuot, hStep, hCpi, hPost, fun hAcc => ?_⟩
  simp (disch := first | assumption | exact fieldFits hD (by decide) | exact byteFits hD (by decide))
    only [EwmaCrankPost, Readback, accMemEq_readU64_off hMem, accMemEq_readPubkey_off hMem, accMemEq_readU8_off hMem]
  exact hPost

end Percolator.Verify.TypedCertifiedEwmaOracle
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedEwmaOracle."
