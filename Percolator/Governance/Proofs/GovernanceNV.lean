import Percolator.Governance.Proofs.Governance
import Percolator.Governance.Proofs.GovernanceUnlockFwd
import Percolator.Governance.Proofs.GovernanceLock
import Percolator.Governance.Proofs.GovernanceEscrowLedger
import Percolator.Governance.Proofs.GovernanceKernelWitnesses
import Percolator.Governance.Abi.Governance
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Governance.Proofs.GovernanceNV

Concrete outer-existential (`∃`) 1-to-1 non-vacuity witnesses (`*NV`) for all 8 universal
promises in `Percolator.Governance.Audit.AllPromises`, reusing the exact real-entrypoint
fixtures from `Percolator.Governance.Abi.Governance` via kernel-checked `decide +kernel` +
the universal proofs in `Percolator.Governance.Proofs.*`.
Assembles `audit_complete : Percolator.Governance.Audit.AllPromises` and runs full namespace
hygiene & axiom audits (`[propext, Classical.choice, Quot.sound]`).
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Svm.WitnessKit
open LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.DslLedger
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit
open Percolator.Governance.Abi

/-! ### 1. Concrete `GovTxBounds` & Real-Dispatch `govOk` Certificates (`decide +kernel`) -/

private theorem initRealm_bounds :
    GovTxBounds initRealmChain initRealmMs [abiRealmKey] initRealmIx50 :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem finPass_bounds :
    GovTxBounds finalizePassChain finMs [] finalizeProposalIx :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem finNoMaj_bounds :
    GovTxBounds finalizeNoMajChain finMs [] finalizeProposalIx :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem vetoPass_bounds :
    GovTxBounds vetoPassChain vetoMs [] vetoProposalIx :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem vetoLow_bounds :
    GovTxBounds vetoLowVotesChain vetoMs [] vetoProposalIx :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem badOp_bounds :
    GovTxBounds finalizePassChain finMs [] (ByteArray.mk #[11]) :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem unlockNoSig_bounds :
    GovTxBounds unlockPassChain unlockMs [] (unlockVoteIx 200) :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem unlockWrongOwner_bounds :
    GovTxBounds unlockPassChain unlockWrongOwnerMs [abiOtherKey] (unlockVoteIx 200) :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem unlockSig_bounds :
    GovTxBounds unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 200) :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem lockSig_bounds :
    GovTxBounds lockPassChain lockMs [abiOwnerKey] (lockVoteIx 100) :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem finPass_ok :
    govOk finalizePassChain abiGovPid finMs [] finalizeProposalIx = true := by
  decide +kernel

private theorem vetoPass_ok :
    govOk vetoPassChain abiGovPid vetoMs [] vetoProposalIx = true := by
  decide +kernel

private theorem unlockSig_fwd :
    let ms := unlockVoteMetas abiRealmKey abiEscrowKey abiOwnerKey abiOwnTokKey
      abiMintKey abiVaultKey abiEscAuthKey
    let c' := runGov unlockPassChain abiGovPid ms [abiOwnerKey] (unlockVoteIx 200)
    govOk unlockPassChain abiGovPid ms [abiOwnerKey] (unlockVoteIx 200) = true ∧
    (∃ e', c'.accts abiEscrowKey = some e' ∧
      e'.owner = abiGovPid ∧ e'.data.size = VoteEscrow.size.toNat ∧
      VoteEscrow.readBytes e'.data =
        { VoteEscrow.readBytes (unlockPassChain.acctOrEmpty abiEscrowKey).data with
          amount := (VoteEscrow.readBytes (unlockPassChain.acctOrEmpty abiEscrowKey).data).amount - 200 }) ∧
    (c'.acctOrEmpty abiVaultKey).splAmount = (unlockPassChain.acctOrEmpty abiVaultKey).splAmount - 200 ∧
    (c'.acctOrEmpty abiOwnTokKey).splAmount = (unlockPassChain.acctOrEmpty abiOwnTokKey).splAmount + 200 ∧
    (∀ k a, k ≠ abiEscrowKey → k ≠ abiVaultKey → k ≠ abiOwnTokKey →
      unlockPassChain.accts k = some a → a.lamports ≠ 0 → c'.accts k = some a) := by
  have hS : LocalTxSetup unlockPassChain
      (unlockVoteMetas abiRealmKey abiEscrowKey abiOwnerKey abiOwnTokKey
        abiMintKey abiVaultKey abiEscAuthKey)
      [abiOwnerKey] (unlockVoteIx 200) abiGovPid := by
    refine ⟨?_, by decide, by decide +kernel, unlockSig_bounds.2⟩
    intro m hm
    simp only [unlockVoteMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have hSpl : SplTransferFacts (unlockPassChain.acctOrEmpty abiVaultKey)
      (unlockPassChain.acctOrEmpty abiMintKey) (unlockPassChain.acctOrEmpty abiOwnTokKey)
      abiMintKey abiEscAuthKey 200 6 :=
    ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel),
     by decide +kernel, by decide +kernel, rfl, rfl⟩
  have hPda : pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW abiRealmKey
      (GovRealm.readBytes (unlockPassChain.acctOrEmpty abiRealmKey).data).escAuthBump)
      (pubkeyToBytes abiGovPid) = pubkeyToBytes abiEscAuthKey := by
    decide +kernel
  have hOff : ConcreteIsOffCurvePda abiEscAuthKey := by
    unfold ConcreteIsOffCurvePda
    decide +kernel
  exact unlockVoteCoinsForward_proved unlockPassChain abiGovPid abiRealmKey abiEscrowKey
    abiOwnerKey abiOwnTokKey abiMintKey abiVaultKey abiEscAuthKey [abiOwnerKey] 200 6
    hS (by simp) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hSpl hPda hOff

private theorem unlockSig_ok :
    govOk unlockPassChain abiGovPid unlockMs [abiOwnerKey] (unlockVoteIx 200) = true :=
  unlockSig_fwd.1

/-! ### 2. Paired 1-to-1 Outer-Existential `*NV` Witnesses (8 of 8) -/

theorem finalizeProposalIffNV_proved : FinalizeProposalIffNV := by
  have hGood := finalizeProposalIff_proved finalizePassChain abiGovPid
    ⟨abiPropKey, true⟩ ⟨abiRealmKey, false⟩ ⟨abiMintKey, false⟩ [] [] finalizeProposalIx
    finPass_bounds (by decide) (by decide)
  have hBad := finalizeProposalIff_proved finalizeNoMajChain abiGovPid
    ⟨abiPropKey, true⟩ ⟨abiRealmKey, false⟩ ⟨abiMintKey, false⟩ [] [] finalizeProposalIx
    finNoMaj_bounds (by decide) (by decide)
  have hBadFalse : govOk finalizeNoMajChain abiGovPid finMs [] finalizeProposalIx = false := by
    decide +kernel
  have hBadAccts := hBad.2.1 hBadFalse
  obtain ⟨⟨p', hAt, hCon, _⟩, hOther⟩ := hGood.2.2 finPass_ok (by decide)
  have hO := hOther abiOtherKey abiOtherAcct (by decide) rfl (by decide)
  exact ⟨finalizeNoMajChain, finalizePassChain, abiGovPid, abiPropKey, abiRealmKey, abiMintKey,
    abiOtherKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 600, p', abiOtherAcct,
    finNoMaj_bounds, finPass_bounds, rfl, rfl, by decide, by decide, by decide +kernel,
    hBadFalse, hBadAccts, finPass_ok, hAt, hCon, hO⟩

theorem vetoProposalIffNV_proved : VetoProposalIffNV := by
  have hGood := vetoProposalIff_proved vetoPassChain abiGovPid
    ⟨abiVetoKey, true⟩ ⟨abiPropKey, true⟩ ⟨abiRealmKey, false⟩ ⟨abiMintKey, false⟩ [] []
    vetoProposalIx vetoPass_bounds (by decide) (by decide)
  have hBad := vetoProposalIff_proved vetoLowVotesChain abiGovPid
    ⟨abiVetoKey, true⟩ ⟨abiPropKey, true⟩ ⟨abiRealmKey, false⟩ ⟨abiMintKey, false⟩ [] []
    vetoProposalIx vetoLow_bounds (by decide) (by decide)
  have hBadFalse : govOk vetoLowVotesChain abiGovPid vetoMs [] vetoProposalIx = false := by
    decide +kernel
  have hBadAccts := hBad.2.1 hBadFalse
  obtain ⟨⟨vp', op', hAtVp, hAtOp, hConVp, hConOp, _, _⟩, hOther⟩ :=
    hGood.2.2 vetoPass_ok (by decide) (by decide)
  have hO := hOther abiOtherKey abiOtherAcct (by decide) (by decide) rfl (by decide)
  have hOpCon : ProposalPassedContract abiGovPid abiRealmKey
      (mkProposalAcct abiPropKey 1 0 0 1 abiOtherKey 100 1000 600) :=
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact ⟨vetoLowVotesChain, vetoPassChain, abiGovPid, abiVetoKey, abiPropKey, abiRealmKey,
    abiMintKey, abiOtherKey,
    mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 700,
    mkProposalAcct abiPropKey 1 0 0 1 abiOtherKey 100 1000 600,
    vp', op', abiOtherAcct,
    vetoLow_bounds, vetoPass_bounds, rfl, rfl, rfl, by decide, by decide, by decide,
    by decide +kernel, hOpCon, hBadFalse, hBadAccts, vetoPass_ok, hAtVp, hAtOp, hConVp, hConOp, hO⟩

theorem governanceRejectsUnknownOpcodeNV_proved : GovernanceRejectsUnknownOpcodeNV := by
  have hRej := governanceRejectsUnknownOpcode_proved finalizePassChain abiGovPid finMs []
    (ByteArray.mk #[11]) badOp_bounds (.inr (by decide))
  exact ⟨finalizePassChain, abiGovPid, abiPropKey, abiRealmKey, abiMintKey,
    badOp_bounds, finPass_bounds, hRej.1, hRej.2, finPass_ok⟩

theorem escrowBytesOnlyOwnerOrVoteLockNV_proved : EscrowBytesOnlyOwnerOrVoteLockNV := by
  have hEx := escrowBytesOnlyOwnerOrVoteLock_proved finalizePassChain abiGovPid finMs []
    finalizeProposalIx abiEscrowKey (mkEscrowAcct abiOwnerKey 500 100)
    finPass_bounds rfl rfl (by decide +kernel) (by decide +kernel) (by decide)
  rcases hEx with ⟨a', hAt, _, hDat, _⟩ | ⟨hIn, _, _⟩
  · exact ⟨finalizePassChain, abiGovPid, abiPropKey, abiRealmKey, abiMintKey, abiEscrowKey,
      mkEscrowAcct abiOwnerKey 500 100, a',
      finPass_bounds, rfl, rfl, by decide +kernel, by decide +kernel, by decide, finPass_ok, hAt, hDat⟩
  · cases hIn

theorem escrowGenesisAndPreservationNV_proved : EscrowGenesisAndPreservationNV := by
  have hZeroInit : ∀ k, escrowContrib abiGovPid abiRealmKey k (initRealmChain.accts k) = 0 := by
    intro k
    unfold initRealmChain mkChain
    dsimp only
    by_cases h0 : k = abiRealmKey
    · subst h0
      change escrowContrib abiGovPid abiRealmKey abiRealmKey (initRealmChain.accts abiRealmKey) = 0
      rw [show initRealmChain.accts abiRealmKey = some mkFreshRealmAcct from rfl]
      decide +kernel
    · by_cases h1 : k = abiMintKey
      · subst h1
        change escrowContrib abiGovPid abiRealmKey abiMintKey (initRealmChain.accts abiMintKey) = 0
        rw [show initRealmChain.accts abiMintKey = some (mkMintAcct 1000) from rfl]
        decide +kernel
      · by_cases h2 : k = abiVaultKey
        · subst h2
          change escrowContrib abiGovPid abiRealmKey abiVaultKey (initRealmChain.accts abiVaultKey) = 0
          rw [show initRealmChain.accts abiVaultKey = some (mkSplTokAcct abiVaultKey abiEscAuthKey 0) from rfl]
          decide +kernel
        · by_cases h3 : k = splTokenProgId
          · subst h3
            change escrowContrib abiGovPid abiRealmKey splTokenProgId (initRealmChain.accts splTokenProgId) = 0
            rw [show initRealmChain.accts splTokenProgId = some abiSplProgAcct from rfl]
            decide +kernel
          · simp [List.find?, beq_false_of_ne (Ne.symm h0), beq_false_of_ne (Ne.symm h1),
              beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3), escrowContrib]
  have hGenRaw := escrowGenesisAndPreservation_proved.1 initRealmChain abiGovPid
    ⟨abiRealmKey, true⟩ ⟨abiMintKey, false⟩ ⟨abiVaultKey, false⟩ ⟨splTokenProgId, false⟩ []
    [abiRealmKey] initRealmIx50 initRealm_bounds (by decide) (by decide) initRealm_ok
    (by decide) (by decide) (by decide +kernel) hZeroInit
  have hSplOwn : (initRealmChain.acctOrEmpty abiVaultKey).splOwner = abiEscAuthKey := by decide +kernel
  rw [hSplOwn] at hGenRaw
  have hNd : [abiEscrowKey].Nodup := by decide
  have hCovFin : ∀ k, escrowContrib abiGovPid abiRealmKey k (finalizePassChain.accts k) ≠ 0 →
      k ∈ [abiEscrowKey] := by
    intro k hNz
    by_cases hk : k = abiEscrowKey
    · exact hk ▸ List.mem_cons_self
    · exfalso
      by_cases h0 : k = abiPropKey
      · subst h0
        have hZ : escrowContrib abiGovPid abiRealmKey abiPropKey (finalizePassChain.accts abiPropKey) = 0 := by
          decide +kernel
        exact hNz hZ
      · by_cases h1 : k = abiRealmKey
        · subst h1
          have hZ : escrowContrib abiGovPid abiRealmKey abiRealmKey (finalizePassChain.accts abiRealmKey) = 0 := by
            decide +kernel
          exact hNz hZ
        · by_cases h2 : k = abiMintKey
          · subst h2
            have hZ : escrowContrib abiGovPid abiRealmKey abiMintKey (finalizePassChain.accts abiMintKey) = 0 := by
              decide +kernel
            exact hNz hZ
          · by_cases h3 : k = abiVaultKey
            · subst h3
              have hZ : escrowContrib abiGovPid abiRealmKey abiVaultKey (finalizePassChain.accts abiVaultKey) = 0 := by
                decide +kernel
              exact hNz hZ
            · by_cases h4 : k = abiOtherKey
              · subst h4
                have hZ : escrowContrib abiGovPid abiRealmKey abiOtherKey
                    (finalizePassChain.accts abiOtherKey) = 0 := by
                  decide +kernel
                exact hNz hZ
              · have hNone : finalizePassChain.accts k = none := by
                  unfold finalizePassChain mkChain
                  simp [List.find?, beq_false_of_ne (Ne.symm h0), beq_false_of_ne (Ne.symm h1),
                    beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3),
                    beq_false_of_ne (Ne.symm hk), beq_false_of_ne (Ne.symm h4)]
                rw [hNone, escrowContrib_none] at hNz
                exact hNz rfl
  have hSolvFin : RealmEscrowSolvent abiGovPid abiRealmKey abiVaultKey abiEscAuthKey
      finalizePassChain.accts :=
    ⟨⟨mkRealmAcct 50 abiEscBump 1, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩,
     ⟨mkSplTokAcct abiVaultKey abiEscAuthKey 500, rfl, rfl, by decide +kernel, by decide +kernel,
       by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩,
     [abiEscrowKey], hNd, hCovFin, by
       unfold LedgerSpec.Solvent KeyedLedger.total escrowLedger sumKeys
       dsimp only
       decide +kernel⟩
  have hNoCollFin : NoEscrowPdaCollision finalizePassChain abiGovPid abiRealmKey abiEscAuthKey finMs := by
    intro m hm hNe a hOwn hSz _ _ _
    simp only [finMs, finalizeProposalMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hS : (finalizePassChain.acctOrEmpty abiPropKey).data.size = 144 := by decide +kernel
      change (finalizePassChain.acctOrEmpty abiPropKey).data.size = GovRealm.size.toNat at hSz
      rw [hS] at hSz
      exact absurd hSz (by decide)
    · exact absurd rfl hNe
    · have hO : (finalizePassChain.acctOrEmpty abiMintKey).owner = splTokenProgId := rfl
      change (finalizePassChain.acctOrEmpty abiMintKey).owner = abiGovPid at hOwn
      rw [hO] at hOwn
      exact absurd hOwn (by decide)
  have hSolvFinPost := escrowGenesisAndPreservation_proved.2 finalizePassChain abiGovPid
    abiRealmKey abiVaultKey abiEscAuthKey finMs [] finalizeProposalIx
    finPass_bounds (by simp) hNoCollFin hSolvFin
  exact ⟨initRealmChain, finalizePassChain, abiGovPid, abiRealmKey, abiMintKey, abiVaultKey,
    abiEscAuthKey, abiPropKey,
    initRealm_bounds, initRealm_ok, by decide, by decide, by decide +kernel, hSplOwn, hZeroInit, hGenRaw,
    finPass_bounds, finPass_ok, by simp, hNoCollFin, hSolvFin, hSolvFinPost⟩

theorem unlockVoteCoinsRejectsUnsignedOrLockedNV_proved :
    UnlockVoteCoinsRejectsUnsignedOrLockedNV := by
  have hRejNoSig := unlockVoteCoinsRejectsUnsignedOrLocked_proved unlockPassChain abiGovPid
    ⟨abiRealmKey, false⟩ ⟨abiEscrowKey, true⟩ ⟨abiOwnerKey, false⟩ ⟨abiOwnTokKey, true⟩
    ⟨abiMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨abiEscAuthKey, false⟩ ⟨splTokenProgId, false⟩
    [] [] (unlockVoteIx 200) unlockNoSig_bounds (by decide) (by decide) (.inl (by simp))
  have hRejWrong := unlockVoteCoinsRejectsUnsignedOrLocked_proved unlockPassChain abiGovPid
    ⟨abiRealmKey, false⟩ ⟨abiEscrowKey, true⟩ ⟨abiOtherKey, false⟩ ⟨abiOwnTokKey, true⟩
    ⟨abiMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨abiEscAuthKey, false⟩ ⟨splTokenProgId, false⟩
    [] [abiOtherKey] (unlockVoteIx 200) unlockWrongOwner_bounds (by decide) (by decide)
    (.inr (.inl (by decide +kernel)))
  exact ⟨unlockPassChain, abiGovPid, abiRealmKey, abiEscrowKey, abiOwnerKey, abiOtherKey,
    abiOwnTokKey, abiMintKey, abiVaultKey, abiEscAuthKey, 200,
    unlockNoSig_bounds, unlockWrongOwner_bounds, unlockSig_bounds, by decide,
    hRejNoSig.1, hRejNoSig.2, hRejWrong.1, hRejWrong.2, unlockSig_ok⟩

theorem unlockVoteCoinsForwardNV_proved : UnlockVoteCoinsForwardNV := by
  obtain ⟨hOk, ⟨e', hAt, _, _, hRd⟩, hV, hT, _⟩ := unlockSig_fwd
  have hAmt : (VoteEscrow.readBytes e'.data).amount =
      (VoteEscrow.readBytes (unlockPassChain.acctOrEmpty abiEscrowKey).data).amount - 200 := by
    rw [hRd]
  exact ⟨unlockPassChain, abiGovPid, abiRealmKey, abiEscrowKey, abiOwnerKey, abiOwnTokKey,
    abiMintKey, abiVaultKey, abiEscAuthKey, 200, e',
    unlockSig_bounds, by decide, hOk, hAt, hAmt, hV, hT⟩

theorem lockVoteCoinsExactCreditNV_proved : LockVoteCoinsExactCreditNV := by
  have hLive : LiveKeys lockPassChain [abiEscrowKey, abiOwnTokKey, abiVaultKey] := by
    intro k hk a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · have hEq : lockPassChain.accts abiEscrowKey = some (mkEscrowAcct abiOwnerKey 500 100) := rfl
      rw [hEq] at ha
      cases ha
      decide
    · have hEq : lockPassChain.accts abiOwnTokKey =
          some (mkSplTokAcct abiOwnTokKey abiOwnerKey 250) := rfl
      rw [hEq] at ha
      cases ha
      decide
    · have hEq : lockPassChain.accts abiVaultKey =
          some (mkSplTokAcct abiVaultKey abiEscAuthKey 500) := rfl
      rw [hEq] at ha
      cases ha
      decide
  have hLock := lockVoteCoinsExactCredit_proved lockPassChain abiGovPid
    ⟨abiRealmKey, false⟩ ⟨abiEscrowKey, true⟩ ⟨abiOwnerKey, false⟩ ⟨abiOwnTokKey, true⟩
    ⟨abiMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [abiOwnerKey]
    (lockVoteIx 100) lockSig_bounds hLive (by decide) (by decide) lockSig_ok
  obtain ⟨_, _, _, _, _, _, _, hEsc, _, _, _, hVt, hVault, _⟩ := hLock
  obtain ⟨e', hAt, _, _, _, _, _, _, hAmt⟩ := hEsc (by decide)
  have hMagNe : (VoteEscrow.readBytes (lockPassChain.acctOrEmpty abiEscrowKey).data).magic ≠ 0 := by
    decide +kernel
  simp only [hMagNe, ↓reduceIte] at hAmt
  have hIxAmt : byteArrayReadU64 (lockVoteIx 100) 1 = 100 := by decide +kernel
  rw [hIxAmt] at hAmt hVt hVault
  exact ⟨lockPassChain, abiGovPid, abiRealmKey, abiEscrowKey, abiOwnerKey, abiOwnTokKey,
    abiMintKey, abiVaultKey, 100, e',
    lockSig_bounds, by decide, lockSig_ok, hAt, hAmt,
    hVt (by decide +kernel) (by decide), hVault (by decide)⟩

/-! ### 3. Master Audited Theorem (`audit_complete`) & Strict Hygiene/Axiom Audits -/

/-- Master kernel-checked proof of all 8 universal governance promises + all 8 paired 1-to-1
    concrete outer-existential `*NV` witnesses. -/
theorem audit_complete : Percolator.Governance.Audit.AllPromises := by
  unfold Percolator.Governance.Audit.AllPromises
  exact ⟨finalizeProposalIff_proved, finalizeProposalIffNV_proved,
    vetoProposalIff_proved, vetoProposalIffNV_proved,
    governanceRejectsUnknownOpcode_proved, governanceRejectsUnknownOpcodeNV_proved,
    escrowBytesOnlyOwnerOrVoteLock_proved, escrowBytesOnlyOwnerOrVoteLockNV_proved,
    escrowGenesisAndPreservation_proved, escrowGenesisAndPreservationNV_proved,
    unlockVoteCoinsRejectsUnsignedOrLocked_proved, unlockVoteCoinsRejectsUnsignedOrLockedNV_proved,
    unlockVoteCoinsForward_proved, unlockVoteCoinsForwardNV_proved,
    lockVoteCoinsExactCredit_proved, lockVoteCoinsExactCreditNV_proved⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Audit." (allowEmpty := true)
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."
#print axioms Percolator.Governance.Proofs.audit_complete

end Percolator.Governance.Proofs
