import Percolator.Governance.Audit.Governance
import LeanSVM.Verify.StrictInput
import LeanSVM.Verify.HandlerStore
import LeanSVM.Verify.DslLedger
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Governance.Proofs.Helpers

Kernel-checked universal proofs of all 7 protocol promises in `Percolator.Governance.Audit`:
1. `FinalizeProposalStrictMajority` & `FinalizeProposalRejectsNoMajorityOrLate` (Op 5, `#128` `VerifiedHandlerEv`)
2. `VetoProposalAtomicFlip` & `VetoProposalRejectsInsufficientOrUnpassed` (Op 10, `#128` `VerifiedHandlerNEv 2`)
3. `EscrowLedgerPreservedAcrossLocalOps` (`DslLedger.LedgerSpec` solvency over Ops 5 & 10)
4. `GovernanceRejectsUnknownOpcode` (complete dispatch rejection for `ix.size = 0 ∨ op ≥ 11`)
5. `UnlockVoteCoinsRejectsUnsignedOrLocked` (Op 2 owner-auth, amount, and time-lock rejection)
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslLedger
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

/-! ### 1. Exact `dsl_entry` Identities & DSL `Safe`/`Bounded` Lemmas -/

theorem handleFinalizeProposal_eq :
    handleFinalizeProposal = finalizeProposalHandler.entry getClockSlot GErr.aliased :=
  funext fun _ => verifiedBody_eq _ _

theorem handleVetoProposal_eq :
    handleVetoProposal = vetoProposalHandler.entry getClockSlot GErr.aliased :=
  funext fun _ => verifiedBody_eq _ _

theorem finalizeProposalHandler_safe : finalizeProposalHandler.toUpdateEv.Safe :=
  finalizeProposalHandler.safe (specT := propWritableSpec) (by simp [finalizeProposalHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [finalizeProposalHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_singleton] at hf
      rw [hf]
      dsimp only [propWritableSpec]
      decide)

theorem finalizeProposalHandler_bounded : finalizeProposalHandler.toUpdateEv.Bounded :=
  finalizeProposalHandler.bounded
    (fun p hp => by
      simp only [finalizeProposalHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 := hSat (0, propWritableSpec) (by simp [finalizeProposalHandler])
      have h1 := hSat (1, realmReadSpec) (by simp [finalizeProposalHandler])
      have h2 := hSat (2, mintMinSpec) (by simp [finalizeProposalHandler])
      simp only [finalizeProposalHandler]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨h0.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨h1.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ =>
        ⟨h2.fits (by decide) (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

theorem vetoProposalHandler_safe : vetoProposalHandler.toUpdateNEv.Safe :=
  vetoProposalHandler.safe
    (tSpecs := fun _ => propWritableSpec)
    (fun i j hij => by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => simp [vetoProposalHandler, DslBranch.vec2]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [vetoProposalHandler, DslBranch.vec2])
    (fun i => by
      match i with
      | ⟨0, _⟩ => simp [vetoProposalHandler, DslBranch.vec2]
      | ⟨1, _⟩ => simp [vetoProposalHandler, DslBranch.vec2])
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ i f hf => by
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ =>
        simp only [vetoProposalHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
          List.mem_singleton] at hf
        rw [hf]
        dsimp only [propWritableSpec]
        decide)

theorem vetoProposalHandler_bounded : vetoProposalHandler.toUpdateNEv.Bounded :=
  vetoProposalHandler.bounded
    (fun p hp => by
      simp only [vetoProposalHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 := hSat (0, propWritableSpec) (by simp [vetoProposalHandler])
      have h1 := hSat (1, propWritableSpec) (by simp [vetoProposalHandler])
      have h2 := hSat (2, realmReadSpec) (by simp [vetoProposalHandler])
      have h3 := hSat (3, mintMinSpec) (by simp [vetoProposalHandler])
      simp only [vetoProposalHandler]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨h0.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨h1.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨h2.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨h0.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h2.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ =>
        ⟨h3.fits (by decide) (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ### 2. Byte-Level `patchPassedWord0` / `GovProposal.readBytes` Bridge -/

private theorem bv_u8_lane (b0 b1 b2 b3 b4 b5 b6 b7 st : UInt8) :
    let w : UInt64 :=
      b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    let w' := patchPassedWord0 w st
    w'.toUInt8 = b0 ∧ (w' >>> 8).toUInt8 = b1 ∧ (w' >>> 16).toUInt8 = b2 ∧
    (w' >>> 24).toUInt8 = b3 ∧ (w' >>> 32).toUInt8 = st ∧ (w' >>> 40).toUInt8 = b5 ∧
    (w' >>> 48).toUInt8 = b6 ∧ (w' >>> 56).toUInt8 = b7 := by
  simp only [patchPassedWord0, GovProposal.passedOff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_or, UInt64.toBitVec_and,
      UInt64.toBitVec_not, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
    | i + 8 => omega

private theorem u32_pair_eq_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
    ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32) =
    b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt8.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  have hGe : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  by_cases h32 : i < 32
  · by_cases h16 : i < 16
    · by_cases h8 : i < 8
      · simp [hi, h8, h16, h32, show i < 24 by omega, show i < 40 by omega,
          show i < 48 by omega, show i < 56 by omega]
      · simp [hi, h8, h16, h32, hGe _ i (by omega), show i < 24 by omega,
          show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
          show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [hi, h16, h24, h32, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          show ¬ i < 8 by omega, show i - 16 < 8 by omega,
          show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
      · simp [hi, h16, h24, h32, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), show ¬ i < 8 by omega,
          show i - 24 < 8 by omega, show i < 40 by omega,
          show i < 48 by omega, show i < 56 by omega]
  · by_cases h48 : i < 48
    · by_cases h40 : i < 40
      · simp [hi, h32, h40, h48, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), hGe _ (i - 24) (by omega), show ¬ i < 8 by omega,
          show ¬ i < 16 by omega, show ¬ i < 24 by omega, show i < 56 by omega,
          show i - 32 < 8 by omega, show i - 32 < 32 by omega, show i - 32 < 16 by omega,
          show i - 32 < 24 by omega]
      · simp [hi, h32, h40, h48, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), hGe _ (i - 24) (by omega), hGe _ (i - 32) (by omega),
          show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega,
          show i < 56 by omega, show ¬ i - 32 < 8 by omega, show i - 40 < 8 by omega,
          show i - 32 < 32 by omega, show i - 32 < 16 by omega, show i - 32 < 24 by omega,
          show i - 32 - 8 = i - 40 by omega]
    · by_cases h56 : i < 56
      · simp [hi, h32, h48, h56, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), hGe _ (i - 24) (by omega), hGe _ (i - 32) (by omega),
          hGe _ (i - 40) (by omega), hGe _ (i - 32 - 8) (by omega), show ¬ i < 8 by omega,
          show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 40 by omega,
          show ¬ i - 32 < 8 by omega, show i - 48 < 8 by omega, show i - 32 < 32 by omega,
          show ¬ i - 32 < 16 by omega, show i - 32 < 24 by omega,
          show i - 32 - 16 = i - 48 by omega]
      · simp [hi, h32, h48, h56, hGe _ i (by omega), hGe _ (i - 8) (by omega),
          hGe _ (i - 16) (by omega), hGe _ (i - 24) (by omega), hGe _ (i - 32) (by omega),
          hGe _ (i - 40) (by omega), hGe _ (i - 48) (by omega), hGe _ (i - 32 - 8) (by omega),
          hGe _ (i - 32 - 16) (by omega), show ¬ i < 8 by omega, show ¬ i < 16 by omega,
          show ¬ i < 24 by omega, show ¬ i < 40 by omega, show ¬ i - 32 < 8 by omega,
          show i - 56 < 8 by omega, show i - 32 < 32 by omega, show ¬ i - 32 < 16 by omega,
          show ¬ i - 32 < 24 by omega, show i - 32 - 24 = i - 56 by omega]

private theorem byteArrayReadU64_eq_bytes (data : ByteArray) (off : Nat) :
    byteArrayReadU64 data off =
      (byteArrayRead data off).toUInt64 ||| ((byteArrayRead data (off + 1)).toUInt64 <<< 8) |||
      ((byteArrayRead data (off + 2)).toUInt64 <<< 16) ||| ((byteArrayRead data (off + 3)).toUInt64 <<< 24) |||
      ((byteArrayRead data (off + 4)).toUInt64 <<< 32) ||| ((byteArrayRead data (off + 5)).toUInt64 <<< 40) |||
      ((byteArrayRead data (off + 6)).toUInt64 <<< 48) ||| ((byteArrayRead data (off + 7)).toUInt64 <<< 56) := by
  unfold byteArrayReadU64 byteArrayReadU32
  simp only [Nat.add_assoc]
  exact u32_pair_eq_bytes _ _ _ _ _ _ _ _

theorem readBytes_patchPassedWord0 {data : ByteArray} {status : UInt8}
    (hsz : data.size = GovProposal.size.toNat) :
    let w0 := byteArrayReadU64 data 0
    GovProposal.readBytes (HandlerContract.patch data 0 (u64ToLeBytes (patchPassedWord0 w0 status))) =
      { GovProposal.readBytes data with passed := status } := by
  intro w0
  have hSz144 : data.size = 144 := hsz
  have hParts := bv_u8_lane
    (byteArrayRead data 0) (byteArrayRead data 1) (byteArrayRead data 2) (byteArrayRead data 3)
    (byteArrayRead data 4) (byteArrayRead data 5) (byteArrayRead data 6) (byteArrayRead data 7)
    status
  have hByte : ∀ j < 8,
      byteArrayRead (HandlerContract.patch data 0 (u64ToLeBytes (patchPassedWord0 w0 status))) j =
      if j = 4 then status else byteArrayRead data j := by
    intro j hj
    rw [HandlerContract.patch_byte (by omega)]
    have hW : w0 =
        (byteArrayRead data 0).toUInt64 ||| ((byteArrayRead data 1).toUInt64 <<< 8) |||
        ((byteArrayRead data 2).toUInt64 <<< 16) ||| ((byteArrayRead data 3).toUInt64 <<< 24) |||
        ((byteArrayRead data 4).toUInt64 <<< 32) ||| ((byteArrayRead data 5).toUInt64 <<< 40) |||
        ((byteArrayRead data 6).toUInt64 <<< 48) ||| ((byteArrayRead data 7).toUInt64 <<< 56) :=
      byteArrayReadU64_eq_bytes data 0
    rw [hW]
    match j with
    | 0 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, u64ToLeBytes, List.getElem?_cons_zero,
        Option.getD_some]
      exact hParts.1
    | 1 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, u64ToLeBytes, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact hParts.2.1
    | 2 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, u64ToLeBytes, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact hParts.2.2.1
    | 3 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, u64ToLeBytes, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact hParts.2.2.2.1
    | 4 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, u64ToLeBytes, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact hParts.2.2.2.2.1
    | 5 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, u64ToLeBytes, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact hParts.2.2.2.2.2.1
    | 6 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, u64ToLeBytes, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact hParts.2.2.2.2.2.2.1
    | 7 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, u64ToLeBytes, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact hParts.2.2.2.2.2.2.2
    | j + 8 => omega
  have hRest : ∀ j, 8 ≤ j → j < data.size →
      byteArrayRead (HandlerContract.patch data 0 (u64ToLeBytes (patchPassedWord0 w0 status))) j =
      byteArrayRead data j := by
    intro j hj hlt
    rw [HandlerContract.patch_byte hlt]
    have hNone : (u64ToLeBytes (patchPassedWord0 w0 status))[j - 0]? = none :=
      List.getElem?_eq_none (by
        simp only [u64ToLeBytes, List.length_cons, List.length_nil]
        omega)
    simp only [Nat.zero_le, ↓reduceIte, hNone, Option.getD_none]
    unfold byteArrayRead
    simp [hlt]
  have hU32 : byteArrayReadU32
      (HandlerContract.patch data 0 (u64ToLeBytes (patchPassedWord0 w0 status))) 0 =
      byteArrayReadU32 data 0 := by
    unfold byteArrayReadU32
    have h0 := hByte 0 (by decide)
    have h1 := hByte 1 (by decide)
    have h2 := hByte 2 (by decide)
    have h3 := hByte 3 (by decide)
    rw [h0, h1, h2, h3]
    rfl
  have hU64 : ∀ off, 8 ≤ off → off + 8 ≤ data.size →
      byteArrayReadU64
        (HandlerContract.patch data 0 (u64ToLeBytes (patchPassedWord0 w0 status))) off =
      byteArrayReadU64 data off := fun off hlo hhi => by
    unfold byteArrayReadU64 byteArrayReadU32
    rw [hRest off (by omega) (by omega), hRest (off + 1) (by omega) (by omega),
      hRest (off + 2) (by omega) (by omega), hRest (off + 3) (by omega) (by omega),
      hRest (off + 4) (by omega) (by omega), hRest (off + 4 + 1) (by omega) (by omega),
      hRest (off + 4 + 2) (by omega) (by omega), hRest (off + 4 + 3) (by omega) (by omega)]
  have hPk : ∀ off, 8 ≤ off → off + 32 ≤ data.size →
      byteArrayReadPubkey
        (HandlerContract.patch data 0 (u64ToLeBytes (patchPassedWord0 w0 status))) off =
      byteArrayReadPubkey data off := fun off hlo hhi => by
    unfold byteArrayReadPubkey
    rw [hU64 off (by omega) (by omega), hU64 (off + 8) (by omega) (by omega),
      hU64 (off + 16) (by omega) (by omega), hU64 (off + 24) (by omega) (by omega)]
  unfold GovProposal.readBytes
  simp only [GovProposal.magicOff, GovProposal.passedOff, GovProposal.actionKindOff,
    GovProposal.targetKindOff, GovProposal.realmOff, GovProposal.proposalIdOff,
    GovProposal.targetKeyOff, GovProposal.receiptProgramOff, GovProposal.newValueOff,
    GovProposal.votingEndSlotOff, GovProposal.snapshotSupplyOff, GovProposal.yesVotesOff,
    UInt64.toNat_zero, UInt64.reduceToNat]
  rw [hU32, hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide),
    hPk 8 (by decide) (by omega), hU64 40 (by decide) (by omega),
    hPk 48 (by decide) (by omega), hPk 80 (by decide) (by omega),
    hU64 112 (by decide) (by omega), hU64 120 (by decide) (by omega),
    hU64 128 (by decide) (by omega), hU64 136 (by decide) (by omega)]
  rfl

theorem splAmount_patch_word0 {a : ChainAcct} {val : UInt64} :
    ({ a with data := HandlerContract.patch a.data 0 (u64ToLeBytes val) } : ChainAcct).splAmount =
      a.splAmount := by
  have hByte : ∀ j, 8 ≤ j →
      byteArrayRead (HandlerContract.patch a.data 0 (u64ToLeBytes val)) j = byteArrayRead a.data j := by
    intro j hj
    by_cases hlt : j < a.data.size
    · rw [HandlerContract.patch_byte hlt]
      have hNone : (u64ToLeBytes val)[j - 0]? = none :=
        List.getElem?_eq_none (by
          simp only [u64ToLeBytes, List.length_cons, List.length_nil]
          omega)
      simp only [Nat.zero_le, ↓reduceIte, hNone, Option.getD_none]
      unfold byteArrayRead
      simp [hlt]
    · unfold byteArrayRead
      simp [HandlerContract.patch_size, hlt]
  unfold ChainAcct.splAmount byteArrayReadU64 byteArrayReadU32
  simp only [hByte 64 (by decide), hByte 65 (by decide), hByte 66 (by decide), hByte 67 (by decide),
    hByte 68 (by decide), hByte 69 (by decide), hByte 70 (by decide), hByte 71 (by decide)]

/-! ### 3. Dispatch Routing, Clock Execution & `GovTxBounds → StrictInput.Prefix` -/

theorem strictPrefix {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (h : GovTxBounds c ms sg ix) :
    StrictInput.Prefix n c ms sg ix pid :=
  ⟨h.1, by
    rw [List.map_take]
    exact h.2.take⟩

theorem numAccounts_sPre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) :
    Input.numAccounts ACC_MEM_LO (canonical hB pid).sPre =
      .ok (UInt64.ofNat ms.length) (canonical hB pid).sPre := by
  have hP := (TxForward.fwd_parseIxOnly (canonical hB pid)).run
  unfold Input.parseIxOnly at hP
  obtain ⟨num, s1, hNum, hRest⟩ := (bind_ok_iff _ _ _ _ _).mp hP
  have hNumEq : Input.numAccounts ACC_MEM_LO (canonical hB pid).sPre =
      .ok ((canonical hB pid).sPre.readU64 ACC_MEM_LO) (canonical hB pid).sPre := rfl
  rw [hNumEq] at hNum
  cases hNum
  obtain ⟨_, _, _, hRest2⟩ := (bind_ok_iff _ _ _ _ _).mp hRest
  obtain ⟨_, _, _, hRest3⟩ := (bind_ok_iff _ _ _ _ _).mp hRest2
  dsimp only [Pure.pure, SolanaM.pure] at hRest3
  have hEq : (canonical hB pid).sPre.readU64 ACC_MEM_LO = UInt64.ofNat ms.length :=
    congrArg (fun t => t.1) (SvmStep.ok.inj hRest3).1
  rw [hNumEq, hEq]

theorem dispatch_eq_of_tag {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    (hPos : 0 < ix.size) :
    let b := canonical hB pid
    GovernanceModule.dispatch ACC_MEM_LO b.sPre =
      let op := byteArrayRead ix 0
      (if op == 0 then handleInitGovRealm ACC_MEM_LO
       else if op == 1 then handleLockVoteCoins ACC_MEM_LO
       else if op == 2 then handleUnlockVoteCoins ACC_MEM_LO
       else if op == 3 then handleCreateProposal ACC_MEM_LO
       else if op == 4 then handleCastVote ACC_MEM_LO
       else if op == 5 then handleFinalizeProposal ACC_MEM_LO
       else if op == 6 then handleAllocVoteRecord ACC_MEM_LO
       else if op == 7 then handleCloseVoteEscrow ACC_MEM_LO
       else if op == 8 then handleCloseVoteRecord ACC_MEM_LO
       else if op == 9 then handleCloseProposal ACC_MEM_LO
       else if op == 10 then handleVetoProposal ACC_MEM_LO
       else SolanaM.fail GErr.badOp) b.sPre := by
  intro b
  have hParse := (TxForward.fwd_parseIxOnly b).run
  have hLen : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := b.ixSlice_len_toNat
  have hGe : decide ((TxBuilderAuto.ixSlice b).len ≥ 1) = true := by
    rw [decide_eq_true_eq]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [hLen]
      exact hPos)
  have hByte : loadU8 (TxBuilderAuto.ixSlice b).ptr 0 b.sPre = .ok (byteArrayRead ix 0) b.sPre := by
    have h0 := TxBuilderAuto.readIxByte b 0 hPos
    change SvmStep.ok (b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0)) b.sPre = _
    have h0' : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 := h0
    rw [h0']
  unfold GovernanceModule.dispatch
  simp only [Bind.bind, SolanaM.bind, SolanaM.pure, hParse, SolanaM.require, hGe,
    ↓reduceIte, hByte]

theorem dispatch_eq_op5 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5) :
    GovernanceModule.dispatch ACC_MEM_LO (canonical hB pid).sPre =
      finalizeProposalHandler.entry getClockSlot GErr.aliased ACC_MEM_LO (canonical hB pid).sPre := by
  rw [dispatch_eq_of_tag hB hPos, hOp]
  change handleFinalizeProposal ACC_MEM_LO (canonical hB pid).sPre = _
  rw [handleFinalizeProposal_eq]

theorem dispatch_eq_op10 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 10) :
    GovernanceModule.dispatch ACC_MEM_LO (canonical hB pid).sPre =
      vetoProposalHandler.entry getClockSlot GErr.aliased ACC_MEM_LO (canonical hB pid).sPre := by
  rw [dispatch_eq_of_tag hB hPos, hOp]
  change handleVetoProposal ACC_MEM_LO (canonical hB pid).sPre = _
  rw [handleVetoProposal_eq]

theorem clock_exec {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) :
    ∃ w, TxExecState (fun _ => False) getClockSlot (canonical hB pid).sPre c.slot w := by
  have hRoom : MathSpecs.StackRoom (canonical hB pid).sPre 41 := by
    constructor
    · change 41 ≤ STACK_MEM_HI.toNat
      decide
    · exact Nat.le_refl _
  have hAlign : (canonical hB pid).sPre.stackSp.toNat % 8 = 0 := by
    change STACK_MEM_HI.toNat % 8 = 0
    decide
  obtain ⟨r, w, hExec, hr, _⟩ := TxForward.fwd_getClockSlot (canonical hB pid).sPre hRoom hAlign
  have hSlot : r = c.slot := hr
  exact ⟨w, hSlot ▸ hExec⟩

/-! ### 4. Model-to-Dispatch `Outcome` Theorems (Ops 5 & 10) -/

theorem finalize_outcome {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : GovTxBounds c ms sg ix) (hLen : 3 ≤ ms.length)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 3 hLen)
    (finalizeProposalHandler.model x c.slot).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (govOk c pid ms sg ix) (runGov c pid ms sg ix).accts := by
  intro x
  let S : StrictInput.Prefix 3 c ms sg ix pid := strictPrefix hB
  obtain ⟨w, hClk⟩ := clock_exec (pid := pid) hB.1
  have hVer := finalizeProposalHandler.verify_prefix finalizeProposalHandler_safe
    finalizeProposalHandler_bounded S GErr.aliased STACK_MEM_HI c.slot hLen hClk
  have hEq : GovernanceModule.dispatch ACC_MEM_LO S.slots.sPre =
      finalizeProposalHandler.entry getClockSlot GErr.aliased ACC_MEM_LO S.slots.sPre :=
    dispatch_eq_op5 hB.1 hPos hOp
  have hVal : Contract.Validates (finalizeProposalHandler.model x c.slot) (fun _ _ => False)
      ⟨pid, ms, sg⟩ c (GovernanceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) := by
    have hv := hVer.valid
    have hPre : { S.slots.sPre with stackSp := STACK_MEM_HI } = S.slots.sPre := rfl
    rw [hPre, ← hEq] at hv
    exact hv
  exact Contract.refines (prog := GovernanceModule.dispatch) (ix := ix) hVal

theorem veto_outcome {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : GovTxBounds c ms sg ix) (hLen : 4 ≤ ms.length)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 10) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 4 hLen)
    (vetoProposalHandler.model x c.slot).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (govOk c pid ms sg ix) (runGov c pid ms sg ix).accts := by
  intro x
  let S : StrictInput.Prefix 4 c ms sg ix pid := strictPrefix hB
  obtain ⟨w, hClk⟩ := clock_exec (pid := pid) hB.1
  have hVer := vetoProposalHandler.verify_prefix vetoProposalHandler_safe
    vetoProposalHandler_bounded S GErr.aliased STACK_MEM_HI c.slot hLen hClk
  have hEq : GovernanceModule.dispatch ACC_MEM_LO S.slots.sPre =
      vetoProposalHandler.entry getClockSlot GErr.aliased ACC_MEM_LO S.slots.sPre :=
    dispatch_eq_op10 hB.1 hPos hOp
  have hVal : Contract.Validates (vetoProposalHandler.model x c.slot) (fun _ _ => False)
      ⟨pid, ms, sg⟩ c (GovernanceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) := by
    have hv := hVer.valid
    have hPre : { S.slots.sPre with stackSp := STACK_MEM_HI } = S.slots.sPre := rfl
    rw [hPre, ← hEq] at hv
    exact hv
  exact Contract.refines (prog := GovernanceModule.dispatch) (ix := ix) hVal

/-! ### 5. Shared DSL Eval Extractors & Commit Helpers -/

theorem strictMajority_iff_nat (yes snapshot live : UInt64) :
    strictMajority yes snapshot live = true ↔ max snapshot.toNat live.toNat < 2 * yes.toNat := by
  simp only [strictMajority, gt_iff_lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div,
    UInt64.reduceToNat, maxU64_toNat]
  omega

theorem commit_apply_nonTarget {a : Contract} {s : Scope} {c : Chain} {k : Pubkey}
    {acct : ChainAcct} (hUnch : a.apply c.acctOrEmpty k = c.acctOrEmpty k)
    (hOld : c.accts k = some acct) (hLam : acct.lamports ≠ 0) :
    a.commit s c k = some acct := by
  unfold Contract.commit
  split
  · rw [hUnch]
    have hEq : c.acctOrEmpty k = acct := by simp [Chain.acctOrEmpty, hOld]
    rw [hEq]
    simp [hLam]
  · exact hOld

theorem acct_size_lt_pow64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) {m : TxAccMeta} (hm : m ∈ ms) :
    (c.acctOrEmpty m.key).data.size < 2 ^ 64 := by
  have h := hB.2.1 m hm
  omega

private theorem except_check_ok {cond : Bool} {err : UInt64} {α : Type} {k : Unit → Except UInt64 α}
    {v : α} (h : ((if cond then Except.ok () else Except.error err) >>= k) = .ok v) :
    cond = true ∧ k () = .ok v := by
  cases cond with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem scalar_require_ok {cond : Bool} {err : UInt64} {α : Type}
    {k : Unit → Except UInt64 α} {v : α}
    (h : ((Scalar.require cond err).eval >>= k) = .ok v) :
    cond = true ∧ k () = .ok v := by
  unfold Scalar.require at h
  cases cond with
  | false => cases h
  | true => exact ⟨rfl, h⟩

structure FinalizeFacts (c : Chain) (pid : Pubkey) (prop realm mint : TxAccMeta) : Prop where
  propOwn  : (c.acctOrEmpty prop.key).owner = pid
  propSz   : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat
  propMag  : byteArrayReadU32 (c.acctOrEmpty prop.key).data 0 = GOV_PROP_MAGIC
  realmEq  : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).realm = realm.key
  mintEq   : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).mint = mint.key
  addOk    : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).votingEndSlot.toNat +
             (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat < 2 ^ 64
  slotLt   : c.slot.toNat <
             (GovProposal.readBytes (c.acctOrEmpty prop.key).data).votingEndSlot.toNat +
             (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat
  actNe    : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).actionKind ≠ 3
  passed0  : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).passed = 0
  majOk    : strictMajority
               (GovProposal.readBytes (c.acctOrEmpty prop.key).data).yesVotes
               (GovProposal.readBytes (c.acctOrEmpty prop.key).data).snapshotSupply
               (byteArrayReadU64 (c.acctOrEmpty mint.key).data 36) = true

theorem finalize_eval_extract {c : Chain} {pid : Pubkey} {prop realm mint : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (prop :: realm :: mint :: rest) sg ix)
    {fs : Contract.Words} {ev : DeclEvent}
    (hEv : finalizeProposalHandler.toUpdateEv.eval
      (Query.inputs c (prop :: realm :: mint :: rest) sg ix pid
        (prefixIndex 3 (by simp : 3 ≤ (prop :: realm :: mint :: rest).length))) c.slot =
      .ok (fs, ev)) :
    FinalizeFacts c pid prop realm mint ∧
    metaIsWritable (prop :: realm :: mint :: rest) prop.key = true ∧
    fs = [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty prop.key).data 0) 1)] := by
  let ms := prop :: realm :: mint :: rest
  obtain ⟨_, a, hFull, b, hComp, hFs, _⟩ :=
    (finalizeProposalHandler.toUpdateEv.eval_ok_iff _ _ _ _).mp hEv
  obtain ⟨hSatAll, _, hReadOk⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ a).mp hFull
  have hSat0 := hSatAll (0, propWritableSpec) (by simp [finalizeProposalHandler])
  change ((if UInt64.ofNat (c.acctOrEmpty prop.key).data.size == GovProposal.size
      then Except.ok () else Except.error Err.invalidAccountData) >>= _) = .ok a at hReadOk
  obtain ⟨hSz0, hReadOk⟩ := except_check_ok hReadOk
  obtain ⟨hSz1, hReadOk⟩ := except_check_ok hReadOk
  obtain ⟨hRealmEq, hReadOk⟩ := except_check_ok hReadOk
  obtain ⟨hMintEq, hReadOk⟩ := except_check_ok hReadOk
  cases hReadOk
  simp only [VerifiedHandlerEv.toUpdateEv, finalizeProposalHandler, checkedAdd, requireLt,
    Bind.bind, Scalar.bind, Pure.pure, Scalar.pure, Query.inputs, prefixIndex,
    List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one, Fin.val_two] at hComp
  by_cases hAdd : (byteArrayReadU64 (c.acctOrEmpty prop.key).data
        GovProposal.votingEndSlotOff.toNat).toNat +
      (byteArrayReadU64 (c.acctOrEmpty realm.key).data
        GovRealm.votingPeriodSlotsOff.toNat).toNat < 2 ^ 64
  · simp only [hAdd, ↓reduceIte, Except.bind] at hComp
    obtain ⟨hSlotLt, hComp⟩ := scalar_require_ok hComp
    obtain ⟨hActNe, hComp⟩ := scalar_require_ok hComp
    obtain ⟨hPass0, hComp⟩ := scalar_require_ok hComp
    obtain ⟨hMaj, hComp⟩ := scalar_require_ok hComp
    cases hComp
    have hPropSz : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat := by
      have hU := of_decide_eq_true hSz0
      have hLt := acct_size_lt_pow64 hB.1 (m := prop) (by simp)
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hAddNat : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).votingEndSlot.toNat +
        (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat < 2 ^ 64 := hAdd
    have hSlotNat : c.slot.toNat <
        (GovProposal.readBytes (c.acctOrEmpty prop.key).data).votingEndSlot.toNat +
        (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat := by
      have hLt := of_decide_eq_true hSlotLt
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt hAdd] at hLt
      exact hLt
    have hSat0Own : (c.acctOrEmpty prop.key).owner = pid := by
      simpa [propWritableSpec, Query.inputs, prefixIndex, List.getElem_cons_zero] using hSat0.owner
    have hSat0Mag : byteArrayReadU32 (c.acctOrEmpty prop.key).data 0 = GOV_PROP_MAGIC := by
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, propWritableSpec,
        GovProposal.magicOff] using hSat0.tag
    have hSat0Wr : metaIsWritable (prop :: realm :: mint :: rest) prop.key = true := by
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero] using hSat0.writable rfl
    refine ⟨⟨hSat0Own, hPropSz, hSat0Mag,
      by simpa [Key.get, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
        GovProposal.readBytes, GovProposal.realmOff] using of_decide_eq_true hRealmEq,
      by simpa [Key.get, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
        show (3 : Fin 4).val = 3 from rfl, GovRealm.readBytes, GovRealm.mintOff] using
          of_decide_eq_true hMintEq,
      hAddNat, hSlotNat,
      by simpa [GovProposal.readBytes, GovProposal.actionKindOff] using of_decide_eq_true hActNe,
      by simpa [GovProposal.readBytes, GovProposal.passedOff] using of_decide_eq_true hPass0,
      by simpa [GovProposal.readBytes, GovProposal.yesVotesOff,
        GovProposal.snapshotSupplyOff] using hMaj⟩,
      hSat0Wr, ?_⟩
    simpa [VerifiedHandlerEv.toUpdateEv, finalizeProposalHandler, LeanSVM.Writes.put,
      LeanSVM.Writes.nil, Query.inputs, prefixIndex, List.getElem_cons_zero] using hFs.symm
  · simp only [hAdd, ↓reduceIte, Except.bind] at hComp
    cases hComp

structure VetoFacts (c : Chain) (pid : Pubkey)
    (vetoProp origProp realm mint : TxAccMeta) : Prop where
  ne01     : vetoProp.key ≠ origProp.key
  vpOwn    : (c.acctOrEmpty vetoProp.key).owner = pid
  opOwn    : (c.acctOrEmpty origProp.key).owner = pid
  vpSz     : (c.acctOrEmpty vetoProp.key).data.size = GovProposal.size.toNat
  opSz     : (c.acctOrEmpty origProp.key).data.size = GovProposal.size.toNat
  vpMag    : byteArrayReadU32 (c.acctOrEmpty vetoProp.key).data 0 = GOV_PROP_MAGIC
  opMag    : byteArrayReadU32 (c.acctOrEmpty origProp.key).data 0 = GOV_PROP_MAGIC
  vpRealm  : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).realm = realm.key
  opRealm  : (GovProposal.readBytes (c.acctOrEmpty origProp.key).data).realm = realm.key
  mintEq   : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).mint = mint.key
  tgtEq    : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).targetKey = origProp.key
  vpKind   : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).actionKind = 3
  opKind   : (GovProposal.readBytes (c.acctOrEmpty origProp.key).data).actionKind ≠ 3
  vpPassed : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).passed = 0
  opPassed : (GovProposal.readBytes (c.acctOrEmpty origProp.key).data).passed = 1
  addOk    : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).votingEndSlot.toNat +
             (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat < 2 ^ 64
  slotLt   : c.slot.toNat <
             (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).votingEndSlot.toNat +
             (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat
  majOk    : strictVetoMajority
               (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).yesVotes
               (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).snapshotSupply
               (byteArrayReadU64 (c.acctOrEmpty mint.key).data 36)
               (GovProposal.readBytes (c.acctOrEmpty origProp.key).data).yesVotes = true

theorem veto_eval_extract {c : Chain} {pid : Pubkey}
    {vetoProp origProp realm mint : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (vetoProp :: origProp :: realm :: mint :: rest) sg ix)
    {fs : Fin 2 → Contract.Words} {ev : DeclEvent}
    (hEv : vetoProposalHandler.toUpdateNEv.eval
      (Query.inputs c (vetoProp :: origProp :: realm :: mint :: rest) sg ix pid
        (prefixIndex 4 (by simp : 4 ≤ (vetoProp :: origProp :: realm :: mint :: rest).length)))
      c.slot = .ok (fs, ev)) :
    VetoFacts c pid vetoProp origProp realm mint ∧
    metaIsWritable (vetoProp :: origProp :: realm :: mint :: rest) vetoProp.key = true ∧
    metaIsWritable (vetoProp :: origProp :: realm :: mint :: rest) origProp.key = true ∧
    fs 0 = [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)] ∧
    fs 1 = [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty origProp.key).data 0) 2)] := by
  obtain ⟨_, a, hFull, b, hComp, hFs, _⟩ :=
    (vetoProposalHandler.toUpdateNEv.eval_ok_iff _ _ _ _).mp hEv
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ a).mp hFull
  have hSat0 := hSatAll (0, propWritableSpec) (by simp [vetoProposalHandler])
  have hSat1 := hSatAll (1, propWritableSpec) (by simp [vetoProposalHandler])
  have hNe01 : vetoProp.key ≠ origProp.key := by
    have hd := hDistAll (0, 1) (by simp [vetoProposalHandler])
    simpa [Query.inputs, prefixIndex] using hd
  change ((if UInt64.ofNat (c.acctOrEmpty vetoProp.key).data.size == GovProposal.size
      then Except.ok () else Except.error Err.invalidAccountData) >>= _) = .ok a at hReadOk
  obtain ⟨hSz0, hReadOk⟩ := except_check_ok hReadOk
  obtain ⟨hSz1, hReadOk⟩ := except_check_ok hReadOk
  obtain ⟨hSz2, hReadOk⟩ := except_check_ok hReadOk
  obtain ⟨hVpR, hReadOk⟩ := except_check_ok hReadOk
  obtain ⟨hOpR, hReadOk⟩ := except_check_ok hReadOk
  obtain ⟨hMintEq, hReadOk⟩ := except_check_ok hReadOk
  obtain ⟨hTgtEq, hReadOk⟩ := except_check_ok hReadOk
  cases hReadOk
  simp only [VerifiedHandlerNEv.toUpdateNEv, vetoProposalHandler, checkedAdd, requireLt,
    Bind.bind, Scalar.bind, Pure.pure, Scalar.pure, Query.inputs, prefixIndex,
    List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl] at hComp
  obtain ⟨hVpKind, hComp⟩ := scalar_require_ok hComp
  obtain ⟨hOpKind, hComp⟩ := scalar_require_ok hComp
  obtain ⟨hVpPass, hComp⟩ := scalar_require_ok hComp
  obtain ⟨hOpPass, hComp⟩ := scalar_require_ok hComp
  by_cases hAdd : (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data
        GovProposal.votingEndSlotOff.toNat).toNat +
      (byteArrayReadU64 (c.acctOrEmpty realm.key).data
        GovRealm.votingPeriodSlotsOff.toNat).toNat < 2 ^ 64
  · simp only [hAdd, ↓reduceIte, Except.bind] at hComp
    obtain ⟨hSlotLt, hComp⟩ := scalar_require_ok hComp
    obtain ⟨hMaj, hComp⟩ := scalar_require_ok hComp
    cases hComp
    have hVpSz : (c.acctOrEmpty vetoProp.key).data.size = GovProposal.size.toNat := by
      have hU := of_decide_eq_true hSz0
      have hLt := acct_size_lt_pow64 hB.1 (m := vetoProp) (by simp)
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hOpSz : (c.acctOrEmpty origProp.key).data.size = GovProposal.size.toNat := by
      have hU := of_decide_eq_true hSz1
      have hLt := acct_size_lt_pow64 hB.1 (m := origProp) (by simp)
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hAddNat : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).votingEndSlot.toNat +
        (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat < 2 ^ 64 := hAdd
    have hSlotNat : c.slot.toNat <
        (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).votingEndSlot.toNat +
        (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat := by
      have hLt := of_decide_eq_true hSlotLt
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt hAdd] at hLt
      exact hLt
    have hFs0 := congrFun hFs 0
    have hFs1 := congrFun hFs 1
    have hSat0Own : (c.acctOrEmpty vetoProp.key).owner = pid := by
      simpa [propWritableSpec, Query.inputs, prefixIndex, List.getElem_cons_zero] using hSat0.owner
    have hSat1Own : (c.acctOrEmpty origProp.key).owner = pid := by
      simpa [propWritableSpec, Query.inputs, prefixIndex, List.getElem_cons_zero,
        List.getElem_cons_succ] using hSat1.owner
    have hSat0Mag : byteArrayReadU32 (c.acctOrEmpty vetoProp.key).data 0 = GOV_PROP_MAGIC := by
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, propWritableSpec,
        GovProposal.magicOff] using hSat0.tag
    have hSat1Mag : byteArrayReadU32 (c.acctOrEmpty origProp.key).data 0 = GOV_PROP_MAGIC := by
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
        propWritableSpec, GovProposal.magicOff] using hSat1.tag
    have hSat0Wr : metaIsWritable (vetoProp :: origProp :: realm :: mint :: rest) vetoProp.key = true := by
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero] using hSat0.writable rfl
    have hSat1Wr : metaIsWritable (vetoProp :: origProp :: realm :: mint :: rest) origProp.key = true := by
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ] using hSat1.writable rfl
    refine ⟨⟨hNe01, hSat0Own, hSat1Own, hVpSz, hOpSz, hSat0Mag, hSat1Mag,
      by simpa [Key.get, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
        GovProposal.readBytes, GovProposal.realmOff] using of_decide_eq_true hVpR,
      by simpa [Key.get, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
        GovProposal.readBytes, GovProposal.realmOff] using of_decide_eq_true hOpR,
      by simpa [Key.get, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
        show (3 : Fin 4).val = 3 from rfl, GovRealm.readBytes, GovRealm.mintOff] using
          of_decide_eq_true hMintEq,
      by simpa [Key.get, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
        GovProposal.readBytes, GovProposal.targetKeyOff] using of_decide_eq_true hTgtEq,
      by simpa [GovProposal.readBytes, GovProposal.actionKindOff] using of_decide_eq_true hVpKind,
      by simpa [GovProposal.readBytes, GovProposal.actionKindOff] using of_decide_eq_true hOpKind,
      by simpa [GovProposal.readBytes, GovProposal.passedOff] using of_decide_eq_true hVpPass,
      by simpa [GovProposal.readBytes, GovProposal.passedOff] using of_decide_eq_true hOpPass,
      hAddNat, hSlotNat,
      by simpa [GovProposal.readBytes, GovProposal.yesVotesOff,
        GovProposal.snapshotSupplyOff] using hMaj⟩,
      hSat0Wr, hSat1Wr,
      by simpa [VerifiedHandlerNEv.toUpdateNEv, vetoProposalHandler, LeanSVM.Writes.put,
        LeanSVM.Writes.nil, Query.inputs, prefixIndex, List.getElem_cons_zero] using hFs0.symm,
      by simpa [VerifiedHandlerNEv.toUpdateNEv, vetoProposalHandler, LeanSVM.Writes.put,
        LeanSVM.Writes.nil, Query.inputs, prefixIndex, List.getElem_cons_zero,
        List.getElem_cons_succ] using hFs1.symm⟩
  · simp only [hAdd, ↓reduceIte, Except.bind] at hComp
    cases hComp

theorem apply_words_single (k : Pubkey) (val : UInt64) (db : AccountDb) :
    (Contract.words k [(0, val)]).apply db k =
      { db k with data := HandlerContract.patch (db k).data 0 (u64ToLeBytes val) } := by
  simp [Contract.words, Contract.apply]

theorem apply_words_single_ne {k x : Pubkey} (hNe : x ≠ k) (val : UInt64) (db : AccountDb) :
    (Contract.words k [(0, val)]).apply db x = db x := by
  simp [Contract.words, Contract.apply, hNe]

theorem commit_eq_of_apply {a : Contract} {s : Scope} {c : Chain} {k : Pubkey} {r : ChainAcct}
    (hApp : a.apply c.acctOrEmpty k = r) :
    a.commit s c k = if metaIsWritable s.metas k then
      (if r.lamports == 0 then none else some r) else c.accts k := by
  unfold Contract.commit
  dsimp only
  rw [hApp]

theorem finalize_model_eq {x : Query.Inputs (Fin 3)} {slot : UInt64}
    {fs : Contract.Words} {ev : DeclEvent}
    (hEv : finalizeProposalHandler.toUpdateEv.eval x slot = .ok (fs, ev)) :
    finalizeProposalHandler.model x slot = Contract.words (x.key 0) fs := by
  unfold VerifiedHandlerEv.model UpdateEv.model UpdateEv.evalWords
  rw [hEv]
  rfl

theorem veto_model_eq {x : Query.Inputs (Fin 4)} {slot : UInt64}
    {fs : Fin 2 → Contract.Words} {ev : DeclEvent}
    (hEv : vetoProposalHandler.toUpdateNEv.eval x slot = .ok (fs, ev)) :
    vetoProposalHandler.model x slot =
      Contract.seq (Contract.seq (.require true) (Contract.words (x.key 0) (fs 0)))
        (Contract.words (x.key 1) (fs 1)) := by
  unfold VerifiedHandlerNEv.model UpdateNEv.model UpdateNEv.evalWords
  rw [hEv]
  rfl


#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
