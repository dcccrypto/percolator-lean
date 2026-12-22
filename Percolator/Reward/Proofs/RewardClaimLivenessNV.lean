import Percolator.Reward.Proofs.RewardClaimLiveness
import Percolator.Reward.Abi.Reward

/-!
# Percolator.Reward.Proofs.RewardClaimLivenessNV

Concrete paired non-vacuity witness (`ClaimQuoteForwardLivenessNV`) for Promise 12
(`ClaimQuoteForwardLiveness`), exercising positive payout (`pay = 75 > 0`), permanent receipt
closure (`c'.accts rec = none`), 100% rent refund to `bidder`, and exact SPL vault debit /
bidder credit over REAL `Percolator.RewardModule.dispatch`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

private abbrev clvCfg0 : ChainAcct := mkRewardCfgAcct 1 0 25 75 1_000 1_000_000 7
private abbrev clvEp0 : ChainAcct := mkEpochAcct 1 1 100 10 30 75 50 150 0 0
private abbrev clvRec0 : ChainAcct := mkBidReceiptAcct 1 30 5_000
private abbrev clvBid0 : ChainAcct := mkBidderAcct 10_000
private abbrev clvQV0 : ChainAcct := mkSplTokAcct rewQuoteVaultKey rewQuoteMintKey rewAuthKey 100
private abbrev clvDst0 : ChainAcct := mkSplTokAcct rewBidderQuoteTokKey rewQuoteMintKey rewBidderKey 0
private abbrev clvQM0 : ChainAcct := mkSplMintAcct rewQuoteMintKey 6
private abbrev clvChain : Chain := WitnessAuto.mkChain 160 (claimQuoteAccts 1)

private theorem clv_props_cfg :
    clvCfg0.owner = rewPid ∧ clvCfg0.data.size = RewOff.size.toNat ∧ clvCfg0.lamports ≠ 0 ∧
    rewMagic clvCfg0.data = MAGIC_REWARD ∧
    rewQuoteVault clvCfg0.data = rewQuoteVaultKey ∧
    rewQuoteMint clvCfg0.data = rewQuoteMintKey ∧
    rewActiveQuote clvCfg0.data = 0 ∧
    rewRolloverQuote clvCfg0.data = 25 ∧
    rewPendingClaims clvCfg0.data = 75 ∧
    rewQuoteDecimals clvCfg0.data = 6 ∧
    rewPdaBump clvCfg0.data = rewBump := by
  decide +kernel

private theorem clv_props_ep :
    clvEp0.owner = rewPid ∧ clvEp0.data.size = EpochOff.size.toNat ∧ clvEp0.lamports ≠ 0 ∧
    epMagic clvEp0.data = MAGIC_EPOCH ∧ epCfg clvEp0.data = rewCfgKey ∧
    epSettled clvEp0.data = 1 ∧ epEpochId clvEp0.data = 1 ∧
    epQuotePot clvEp0.data = 100 ∧ epVirtBids clvEp0.data = 10 ∧
    epTotalBids clvEp0.data = 30 ∧ epQuotePaid clvEp0.data = 75 ∧
    epClaimedQuote clvEp0.data = 0 ∧ epClaimedBids clvEp0.data = 0 := by
  decide +kernel

private theorem clv_props_rec :
    clvRec0.owner = rewPid ∧ clvRec0.data.size = BidOff.size.toNat ∧ clvRec0.lamports = 5_000 ∧
    bidMagic clvRec0.data = MAGIC_BID ∧ bidCfg clvRec0.data = rewCfgKey ∧
    bidEpochAcc clvRec0.data = rewEpochKey ∧ bidBidder clvRec0.data = rewBidderKey ∧
    bidEpochId clvRec0.data = 1 ∧ bidAmount clvRec0.data = 30 := by
  decide +kernel

private theorem clv_props_spl :
    clvBid0.data.size = 0 ∧ clvBid0.lamports = 10_000 ∧
    clvQV0.owner = splTokenProgId ∧ clvQV0.data.size = 165 ∧ clvQV0.lamports ≠ 0 ∧
    clvQV0.executable = false ∧ clvQV0.splState = 1 ∧ clvQV0.splMint = rewQuoteMintKey ∧
    clvQV0.splIsNative = 0 ∧ clvQV0.splOwner = rewAuthKey ∧ clvQV0.splDelegateOpt = 0 ∧
    clvQV0.splAmount = 100 ∧
    clvDst0.owner = splTokenProgId ∧ clvDst0.data.size = 165 ∧ clvDst0.lamports ≠ 0 ∧
    clvDst0.executable = false ∧ clvDst0.splState = 1 ∧ clvDst0.splMint = rewQuoteMintKey ∧
    clvDst0.splIsNative = 0 ∧ clvDst0.splAmount = 0 ∧
    clvQM0.owner = splTokenProgId ∧ clvQM0.data.size = 82 ∧ clvQM0.lamports ≠ 0 ∧
    clvQM0.executable = false ∧ splMintInit clvQM0.data = 1 ∧ splMintDecimals clvQM0.data = 6 := by
  decide +kernel

private theorem clv_setup :
    LocalTxSetup clvChain
      (claimQuoteMetas rewCfgKey rewEpochKey rewReceiptKey rewBidderKey rewAuthKey
        rewQuoteVaultKey rewBidderQuoteTokKey rewQuoteMintKey splTokenProgId)
      [rewBidderKey] claimQuoteIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [clvChain, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [claimQuoteAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [clv_props_cfg.2.1]
    decide
  · rw [clv_props_ep.2.1]
    decide
  · rw [clv_props_rec.2.1]
    decide
  · rw [clv_props_spl.1]
    decide
  · rw [clv_props_spl.2.2.2.1]
    decide
  · rw [clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    decide
  · rw [clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    decide

private theorem clv_live :
    RewardLive clvChain
      (claimQuoteMetas rewCfgKey rewEpochKey rewReceiptKey rewBidderKey rewAuthKey
        rewQuoteVaultKey rewBidderQuoteTokKey rewQuoteMintKey splTokenProgId) := by
  intro k _ a ha
  simp only [clvChain, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [claimQuoteAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem clv_pda :
    RewPdaReady rewCfgKey rewAuthKey rewPid rewBump := by
  have hP := createProgramAddress_isValidPda (pda3SeedsBytes TAG_REW_AUTH rewCfgKey rewBump)
    rewPid rewAuthKey (by decide +kernel) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · unfold expectedRewAuthPda
    have hDer := hP.1
    unfold pdaDerive at hDer
    have hEq := congrArg bytesToPubkey hDer
    rw [bytesToPubkey_pubkeyToBytes] at hEq
    exact hEq.symm
  · exact hP.2

/-- Paired concrete non-vacuity witness for Promise 12 (`pay = 75 > 0`). -/
theorem claimQuoteForwardLivenessNV_proved : ClaimQuoteForwardLivenessNV := by
  have hAc : clvChain.accts rewCfgKey = some clvCfg0 ∧ clvChain.accts rewEpochKey = some clvEp0 ∧
      clvChain.accts rewReceiptKey = some clvRec0 ∧ clvChain.accts rewBidderKey = some clvBid0 ∧
      clvChain.accts rewQuoteVaultKey = some clvQV0 ∧
      clvChain.accts rewBidderQuoteTokKey = some clvDst0 ∧
      clvChain.accts rewQuoteMintKey = some clvQM0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPayVal : UInt64.ofNat
      (batchPayoutNat (epQuotePot clvEp0.data).toNat (bidAmount clvRec0.data).toNat
        (epTotalBids clvEp0.data).toNat (epVirtBids clvEp0.data).toNat) = 75 := by
    rw [clv_props_ep.2.2.2.2.2.2.2.1, clv_props_rec.2.2.2.2.2.2.2.2,
      clv_props_ep.2.2.2.2.2.2.2.2.2.1, clv_props_ep.2.2.2.2.2.2.2.2.1]
    decide
  have hPayPos : (0 : UInt64) < UInt64.ofNat
      (batchPayoutNat (epQuotePot clvEp0.data).toNat (bidAmount clvRec0.data).toNat
        (epTotalBids clvEp0.data).toNat (epVirtBids clvEp0.data).toNat) := by
    rw [hPayVal]
    decide
  have hMain := claimQuoteForwardLiveness_proved clvChain rewPid rewCfgKey rewEpochKey
    rewReceiptKey rewBidderKey rewAuthKey rewQuoteVaultKey rewBidderQuoteTokKey rewQuoteMintKey
    clvCfg0 clvEp0 clvRec0 clvBid0 clvQV0 clvDst0 clvQM0 clv_setup clv_live hAc
    ⟨clv_props_cfg.1, clv_props_cfg.2.1, clv_props_cfg.2.2.1,
      clv_props_ep.1, clv_props_ep.2.1, clv_props_ep.2.2.1,
      clv_props_rec.1, clv_props_rec.2.1, by
        rw [clv_props_spl.2.1]
        decide⟩
    ⟨clv_props_cfg.2.2.2.1, clv_props_ep.2.2.2.1, clv_props_ep.2.2.2.2.1,
      clv_props_ep.2.2.2.2.2.1, clv_props_rec.2.2.2.1, clv_props_rec.2.2.2.2.1,
      clv_props_rec.2.2.2.2.2.1, clv_props_rec.2.2.2.2.2.2.1,
      by rw [clv_props_rec.2.2.2.2.2.2.2.1, clv_props_ep.2.2.2.2.2.2.1],
      clv_props_cfg.2.2.2.2.1.symm, clv_props_cfg.2.2.2.2.2.1.symm⟩
    ⟨clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, clv_props_spl.2.2.1⟩
    ⟨⟨by
        rw [clv_props_cfg.2.2.2.2.2.2.1, clv_props_cfg.2.2.2.2.2.2.2.1,
          clv_props_cfg.2.2.2.2.2.2.2.2.1, clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.1]
        decide,
      by
        rw [clv_props_ep.2.2.2.2.2.2.2.2.2.2.2.2, clv_props_rec.2.2.2.2.2.2.2.2,
          clv_props_ep.2.2.2.2.2.2.2.2.2.1]
        decide,
      by
        unfold claimPayU64
        rw [hPayVal, clv_props_ep.2.2.2.2.2.2.2.2.2.2.2.1, clv_props_ep.2.2.2.2.2.2.2.2.2.2.1]
        decide,
      by
        rw [clv_props_ep.2.2.2.2.2.2.2.2.2.2.1, clv_props_ep.2.2.2.2.2.2.2.2.2.2.2.1,
          clv_props_cfg.2.2.2.2.2.2.2.2.1]
        decide,
      by
        rw [clv_props_ep.2.2.2.2.2.2.2.2.2.1, clv_props_ep.2.2.2.2.2.2.2.2.1]
        decide⟩,
      by
        unfold claimDustU64 claimPayU64
        rw [hPayVal, clv_props_cfg.2.2.2.2.2.2.2.1, clv_props_ep.2.2.2.2.2.2.2.2.2.1,
          clv_props_ep.2.2.2.2.2.2.2.2.2.2.2.2, clv_props_rec.2.2.2.2.2.2.2.2,
          clv_props_ep.2.2.2.2.2.2.2.2.2.2.1, clv_props_ep.2.2.2.2.2.2.2.2.2.2.2.1]
        decide,
      by
        rw [clv_props_spl.2.1, clv_props_rec.2.2.1]
        decide⟩
    (fun _ =>
      ⟨clv_props_cfg.2.2.2.2.2.2.2.2.2.2.symm ▸ clv_pda,
        ⟨clv_props_spl.2.2.1, clv_props_spl.2.2.2.1, clv_props_spl.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.1, clv_props_spl.2.2.2.2.2.2.1, clv_props_spl.2.2.2.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.2.2.2.1, clv_props_spl.2.2.2.2.2.2.2.2.2.1,
          Or.inl (by
            rw [clv_props_spl.2.2.2.2.2.2.2.2.2.2.1]
            decide)⟩,
        ⟨clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
            clv_props_cfg.2.2.2.2.2.2.2.2.2.1]⟩,
        ⟨clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.1, clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        by
          unfold claimPayU64
          rw [hPayVal, clv_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          decide⟩)
  obtain ⟨hOk, hNone, ⟨cfg', ep', bid', hCfg', hEp', hBid', hLam', _⟩, hPosOut, _⟩ := hMain
  obtain ⟨v', dst', hV', hDst', hVBal, hDstBal, _⟩ := hPosOut hPayPos
  exact ⟨clvChain, rewPid, rewCfgKey, rewEpochKey, rewReceiptKey, rewBidderKey, rewAuthKey,
    rewQuoteVaultKey, rewBidderQuoteTokKey, rewQuoteMintKey, clvCfg0, clvEp0, clvRec0, clvBid0,
    clvQV0, clvDst0, clvQM0, cfg', ep', bid', v', dst',
    clv_setup, hAc.1, hAc.2.1, hAc.2.2.1, hAc.2.2.2.1, hAc.2.2.2.2.1, hAc.2.2.2.2.2.1,
    hAc.2.2.2.2.2.2, hPayPos, hOk, hNone, hCfg', hEp', hBid', hV', hDst', hLam', hVBal, hDstBal⟩

end Percolator.Reward.Proofs
