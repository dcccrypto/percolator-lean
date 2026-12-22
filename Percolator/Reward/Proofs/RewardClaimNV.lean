import Percolator.Reward.Audit.Reward
import Percolator.Reward.Abi.Reward
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.SplTransport
import Percolator.Reward.Proofs.RewardHelpers
import Percolator.Reward.Proofs.RewardClaimCore
import Percolator.Reward.Proofs.RewardClaim
import Percolator.Reward.Proofs.RewardClaimFwd

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

private abbrev claimCfg0 : ChainAcct := mkRewardCfgAcct 1 0 25 75 1_000 1_000_000 7
private abbrev claimEp0 : ChainAcct := mkEpochAcct 1 1 100 10 30 75 50 150 0 0
private abbrev claimRec0 : ChainAcct := mkBidReceiptAcct 1 30 5_000
private abbrev claimBid0 : ChainAcct := mkBidderAcct 10_000
private abbrev claimQV0 : ChainAcct := mkSplTokAcct rewQuoteVaultKey rewQuoteMintKey rewAuthKey 100
private abbrev claimDst0 : ChainAcct := mkSplTokAcct rewBidderQuoteTokKey rewQuoteMintKey rewBidderKey 0
private abbrev claimQM0 : ChainAcct := mkSplMintAcct rewQuoteMintKey 6
private abbrev claimChain160 : Chain := WitnessAuto.mkChain 160 (claimQuoteAccts 1)

private theorem claim_props_cfg :
    claimCfg0.data.size = 408 ∧ claimCfg0.owner = rewPid ∧
    rewMagic claimCfg0.data = MAGIC_REWARD ∧
    rewQuoteVault claimCfg0.data = rewQuoteVaultKey ∧
    rewQuoteMint claimCfg0.data = rewQuoteMintKey ∧
    rewPendingClaims claimCfg0.data = 75 ∧
    rewRolloverQuote claimCfg0.data = 25 ∧
    byteArrayRead claimCfg0.data RewOff.quoteDecimals.toNat = 6 ∧
    rewPdaBump claimCfg0.data = rewBump := by
  decide +kernel

private theorem claim_props_ep :
    claimEp0.data.size = 112 ∧ claimEp0.owner = rewPid ∧
    epMagic claimEp0.data = MAGIC_EPOCH ∧
    epCfg claimEp0.data = rewCfgKey ∧
    epSettled claimEp0.data = 1 ∧
    epEpochId claimEp0.data = 1 ∧
    epQuotePot claimEp0.data = 100 ∧
    epVirtBids claimEp0.data = 10 ∧
    epTotalBids claimEp0.data = 30 ∧
    epQuotePaid claimEp0.data = 75 ∧
    epClaimedQuote claimEp0.data = 0 ∧
    epClaimedBids claimEp0.data = 0 := by
  decide +kernel

private theorem claim_props_rec :
    claimRec0.data.size = 120 ∧ claimRec0.owner = rewPid ∧
    claimRec0.lamports = 5_000 ∧
    bidMagic claimRec0.data = MAGIC_BID ∧
    bidCfg claimRec0.data = rewCfgKey ∧
    bidEpochAcc claimRec0.data = rewEpochKey ∧
    bidBidder claimRec0.data = rewBidderKey ∧
    bidEpochId claimRec0.data = 1 ∧
    bidAmount claimRec0.data = 30 := by
  decide +kernel

private theorem claim_props_spl :
    claimBid0.data.size = 0 ∧ claimBid0.lamports = 10_000 ∧
    claimQV0.data.size = 165 ∧ claimQV0.owner = splTokenProgId ∧
    claimDst0.data.size = 165 ∧ claimDst0.owner = splTokenProgId ∧
    claimQM0.data.size = 82 ∧ claimQM0.owner = splTokenProgId ∧
    byteArrayRead claimQM0.data 45 = 1 ∧ byteArrayRead claimQM0.data 44 = 6 ∧
    claimQV0.splState = 1 ∧ claimDst0.splState = 1 ∧
    claimQV0.splMint = rewQuoteMintKey ∧ claimDst0.splMint = rewQuoteMintKey ∧
    claimQV0.splIsNative = 0 ∧ claimDst0.splIsNative = 0 ∧
    claimQV0.splOwner = rewAuthKey ∧
    claimQV0.splDelegateOpt = 0 ∧
    claimQV0.splAmount = 100 ∧ claimDst0.splAmount = 0 ∧
    claimQV0.executable = false ∧ claimDst0.executable = false := by
  decide +kernel

private theorem claim160_spl_facts :
    SplTransferFacts claimQV0 claimQM0 claimDst0 rewQuoteMintKey rewAuthKey 75 6 :=
  { srcOwner := claim_props_spl.2.2.2.1
    mintOwner := claim_props_spl.2.2.2.2.2.2.2.1
    dstOwner := claim_props_spl.2.2.2.2.2.1
    srcSize := claim_props_spl.2.2.1
    mintSize := claim_props_spl.2.2.2.2.2.2.1
    dstSize := claim_props_spl.2.2.2.2.1
    mintInit := claim_props_spl.2.2.2.2.2.2.2.2.1
    mintDecimals := claim_props_spl.2.2.2.2.2.2.2.2.2.1
    srcInit := claim_props_spl.2.2.2.2.2.2.2.2.2.2.1
    dstInit := claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.1
    srcMint := claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.1
    dstMint := claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    srcNative := claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dstNative := claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    srcAuthority := claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    noMatchingDelegate := Or.inl (by
          rw [claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          decide)
    debit := by
      rw [claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide
    credit := by
      rw [claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide
    srcNonExec := claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dstNonExec := claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

private theorem claim160_pda :
    pdaDerive (pda3SeedsBytes TAG_REW_AUTH rewCfgKey rewBump) (pubkeyToBytes rewPid) =
      pubkeyToBytes rewAuthKey ∧ ConcreteIsOffCurvePda rewAuthKey :=
  createProgramAddress_isValidPda (pda3SeedsBytes TAG_REW_AUTH rewCfgKey rewBump)
    rewPid rewAuthKey (by decide +kernel) (by decide +kernel)

private theorem claim160_setup :
    LocalTxSetup claimChain160 claimQuoteMetasAbi [rewBidderKey] claimQuoteIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [claimChain160, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [claimQuoteAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [claim_props_cfg.1]
    decide
  · rw [claim_props_ep.1]
    decide
  · rw [claim_props_rec.1]
    decide
  · rw [claim_props_spl.1]
    decide
  · rw [claim_props_spl.2.2.1]
    decide
  · rw [claim_props_spl.2.2.2.2.1]
    decide
  · rw [claim_props_spl.2.2.2.2.2.2.1]
    decide

private theorem claim160_setup_nosig :
    LocalTxSetup claimChain160 claimQuoteMetasAbi [] claimQuoteIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [claimChain160, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [claimQuoteAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [claim_props_cfg.1]
    decide
  · rw [claim_props_ep.1]
    decide
  · rw [claim_props_rec.1]
    decide
  · rw [claim_props_spl.1]
    decide
  · rw [claim_props_spl.2.2.1]
    decide
  · rw [claim_props_spl.2.2.2.2.1]
    decide
  · rw [claim_props_spl.2.2.2.2.2.2.1]
    decide

private theorem claim160_live : RewardSplLive claimChain160 claimQuoteMetasAbi := by
  apply rewardSplLive_of_mkChain
  · intro a ha
    simp only [claimQuoteAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro a ha hOwn hSz hNat
    simp only [claimQuoteAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by
          rw [claim_props_cfg.2.1]
          decide)
    · exact absurd hOwn (by
          rw [claim_props_ep.2.1]
          decide)
    · exact absurd hOwn (by
          rw [claim_props_rec.2.1]
          decide)
    · exact absurd hOwn (by
          change Pubkey.zero ≠ splTokenProgId
          decide)
    · exact absurd claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNat
    · exact absurd claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNat
    · exact absurd hSz (by
          rw [claim_props_spl.2.2.2.2.2.2.1]
          decide)

private theorem claim160_lookups :
    claimChain160.accts rewCfgKey = some claimCfg0 ∧
    claimChain160.accts rewEpochKey = some claimEp0 ∧
    claimChain160.accts rewReceiptKey = some claimRec0 ∧
    claimChain160.accts rewBidderKey = some claimBid0 ∧
    claimChain160.accts rewQuoteVaultKey = some claimQV0 ∧
    claimChain160.accts rewBidderQuoteTokKey = some claimDst0 ∧
    claimChain160.accts rewQuoteMintKey = some claimQM0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


private theorem claim160_ok :
    rewardOk claimChain160 rewPid claimQuoteMetasAbi [rewBidderKey] claimQuoteIx = true := by
  have S := claim160_setup
  have hD := dispatch_eq_handler S (by decide)
  have hOp : byteArrayRead claimQuoteIx 0 = 4 := by decide
  rw [hOp] at hD
  have hDispEq : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre =
      handleClaimQuote ACC_MEM_LO S.slots.sPre := by
    have h0 : ¬ ((4 : UInt8) == 0) = true := by decide
    have h1 : ¬ ((4 : UInt8) == 1) = true := by decide
    have h2 : ¬ ((4 : UInt8) == 2) = true := by decide
    have h3 : ¬ ((4 : UInt8) == 3) = true := by decide
    have h4 : ((4 : UInt8) == 4) = true := by decide
    dsimp only at hD
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at hD
    exact hD
  apply rewardOk_iff_ok.mpr
  change ∃ sPost, Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost
  rw [hDispEq]
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have f6 := S.facts 6 (by decide)
  have f7 := S.facts 7 (by decide)
  have f8 := S.facts 8 (by decide)
  have hAc0 : S.slots.acct ⟨0, by decide⟩ = claimCfg0 := acctOrEmpty_of_lookup claim160_lookups.1
  have hAc1 : S.slots.acct ⟨1, by decide⟩ = claimEp0 := acctOrEmpty_of_lookup claim160_lookups.2.1
  have hAc2 : S.slots.acct ⟨2, by decide⟩ = claimRec0 := acctOrEmpty_of_lookup claim160_lookups.2.2.1
  have hAc3 : S.slots.acct ⟨3, by decide⟩ = claimBid0 := acctOrEmpty_of_lookup claim160_lookups.2.2.2.1
  have hAc5 : S.slots.acct ⟨5, by decide⟩ = claimQV0 := acctOrEmpty_of_lookup claim160_lookups.2.2.2.2.1
  have hAc6 : S.slots.acct ⟨6, by decide⟩ = claimDst0 := acctOrEmpty_of_lookup claim160_lookups.2.2.2.2.2.1
  have hAc7 : S.slots.acct ⟨7, by decide⟩ = claimQM0 := acctOrEmpty_of_lookup claim160_lookups.2.2.2.2.2.2
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = 408 := by
    rw [hAc0]
    exact claim_props_cfg.1
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = 112 := by
    rw [hAc1]
    exact claim_props_ep.1
  have hSz2 : (S.slots.acct ⟨2, by decide⟩).data.size = 120 := by
    rw [hAc2]
    exact claim_props_rec.1
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by decide⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by decide⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by decide⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by decide⟩)
  dsimp only at hInfo0 hInfo1 hInfo2 hInfo3
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hL3 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hP := (fwd_parseIxOnly S.slots).run
  have hN1 := (fwd_nextCursor S.slots (i := 0) (by decide)).run
  have hN2 := (fwd_nextCursor S.slots (i := 1) (by decide)).run
  have hN3 := (fwd_nextCursor S.slots (i := 2) (by decide)).run
  have hN4 := (fwd_nextCursor S.slots (i := 3) (by decide)).run
  have hN5 := (fwd_nextCursor S.slots (i := 4) (by decide)).run
  have hN6 := (fwd_nextCursor S.slots (i := 5) (by decide)).run
  have hN7 := (fwd_nextCursor S.slots (i := 6) (by decide)).run
  have hN8 := (fwd_nextCursor S.slots (i := 7) (by decide)).run
  have hNe23 : pubkeyEq (keyPtr (S.slots.slotPtr 2)) (keyPtr (S.slots.slotPtr 3)) S.slots.sPre =
      .ok false S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (keyPtr (S.slots.slotPtr 2)) (keyPtr (S.slots.slotPtr 3))).run
    have hne : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 2)) ≠
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 3)) := by
      change accKey S.slots.sPre (S.slots.slotPtr 2) ≠ accKey S.slots.sPre (S.slots.slotPtr 3)
      rw [f2.key, f3.key]
      change rewReceiptKey ≠ rewBidderKey
      decide
    simpa [hne] using h
  have hOwn0 : pubkeyEq (ownerPtr (S.slots.slotPtr 0)) S.slots.progIdPtr S.slots.sPre =
      .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (ownerPtr (S.slots.slotPtr 0)) S.slots.progIdPtr).run
    simpa [f0.owned (by
          rw [hAc0]
          exact claim_props_cfg.2.1)] using h
  have hOwn1 : pubkeyEq (ownerPtr (S.slots.slotPtr 1)) S.slots.progIdPtr S.slots.sPre =
      .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (ownerPtr (S.slots.slotPtr 1)) S.slots.progIdPtr).run
    simpa [f1.owned (by
          rw [hAc1]
          exact claim_props_ep.2.1)] using h
  have hOwn2 : pubkeyEq (ownerPtr (S.slots.slotPtr 2)) S.slots.progIdPtr S.slots.sPre =
      .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (ownerPtr (S.slots.slotPtr 2)) S.slots.progIdPtr).run
    simpa [f2.owned (by
          rw [hAc2]
          exact claim_props_rec.2.1)] using h
  have hEpCfg : pubkeyEq (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) (keyPtr (S.slots.slotPtr 0))
      S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg)
      (keyPtr (S.slots.slotPtr 0))).run
    have heq : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) := by
      change readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) =
        accKey S.slots.sPre (S.slots.slotPtr 0)
      rw [f1.readPubkey EpochOff.cfg (by
            rw [hSz1]
            decide), f0.key, hAc1]
      exact claim_props_ep.2.2.2.1
    simpa [heq] using h
  have hRecCfg : pubkeyEq (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) (keyPtr (S.slots.slotPtr 0))
      S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (dataPtr (S.slots.slotPtr 2) + BidOff.cfg)
      (keyPtr (S.slots.slotPtr 0))).run
    have heq : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) := by
      change readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) =
        accKey S.slots.sPre (S.slots.slotPtr 0)
      rw [f2.readPubkey BidOff.cfg (by
            rw [hSz2]
            decide), f0.key, hAc2]
      exact claim_props_rec.2.2.2.2.1
    simpa [heq] using h
  have hRecEp : pubkeyEq (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) (keyPtr (S.slots.slotPtr 1))
      S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc)
      (keyPtr (S.slots.slotPtr 1))).run
    have heq : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 1)) := by
      change readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) =
        accKey S.slots.sPre (S.slots.slotPtr 1)
      rw [f2.readPubkey BidOff.epochAcc (by
            rw [hSz2]
            decide), f1.key, hAc2]
      exact claim_props_rec.2.2.2.2.2.1
    simpa [heq] using h
  have hRecBid : pubkeyEq (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) (keyPtr (S.slots.slotPtr 3))
      S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (dataPtr (S.slots.slotPtr 2) + BidOff.bidder)
      (keyPtr (S.slots.slotPtr 3))).run
    have heq : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 3)) := by
      change readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) =
        accKey S.slots.sPre (S.slots.slotPtr 3)
      rw [f2.readPubkey BidOff.bidder (by
            rw [hSz2]
            decide), f3.key, hAc2]
      exact claim_props_rec.2.2.2.2.2.2.1
    simpa [heq] using h
  have hQV : pubkeyEq (keyPtr (S.slots.slotPtr 5)) (dataPtr (S.slots.slotPtr 0) + RewOff.quoteVault)
      S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (keyPtr (S.slots.slotPtr 5))
      (dataPtr (S.slots.slotPtr 0) + RewOff.quoteVault)).run
    have heq : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteVault) := by
      change accKey S.slots.sPre (S.slots.slotPtr 5) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteVault)
      rw [f5.key, f0.readPubkey RewOff.quoteVault (by
            rw [hSz0]
            decide), hAc0]
      exact claim_props_cfg.2.2.2.1.symm
    simpa [heq] using h
  have hQM : pubkeyEq (keyPtr (S.slots.slotPtr 7)) (dataPtr (S.slots.slotPtr 0) + RewOff.quoteMint)
      S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (keyPtr (S.slots.slotPtr 7))
      (dataPtr (S.slots.slotPtr 0) + RewOff.quoteMint)).run
    have heq : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 7)) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteMint) := by
      change accKey S.slots.sPre (S.slots.slotPtr 7) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteMint)
      rw [f7.key, f0.readPubkey RewOff.quoteMint (by
            rw [hSz0]
            decide), hAc0]
      exact claim_props_cfg.2.2.2.2.1.symm
    simpa [heq] using h
  have hNe56 : pubkeyEq (keyPtr (S.slots.slotPtr 5)) (keyPtr (S.slots.slotPtr 6)) S.slots.sPre =
      .ok false S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (keyPtr (S.slots.slotPtr 5)) (keyPtr (S.slots.slotPtr 6))).run
    have hne : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) ≠
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 6)) := by
      change accKey S.slots.sPre (S.slots.slotPtr 5) ≠ accKey S.slots.sPre (S.slots.slotPtr 6)
      rw [f5.key, f6.key]
      change rewQuoteVaultKey ≠ rewBidderQuoteTokKey
      decide
    simpa [hne] using h
  have hTok : LeanSVM.Token2022.checkTokenOr2022ProgWithErr (S.slots.slotPtr 8) PErr.invalidTokenProg
      S.slots.sPre = .ok () S.slots.sPre :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff _ _ _ _).mpr ⟨rfl, Or.inl f8.key⟩
  have hOwn7 : pubkeyEq (ownerPtr (S.slots.slotPtr 7)) (keyPtr (S.slots.slotPtr 8)) S.slots.sPre =
      .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (ownerPtr (S.slots.slotPtr 7)) (keyPtr (S.slots.slotPtr 8))).run
    have heq : readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 7)) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 8)) := by
      change accOwner S.slots.sPre (S.slots.slotPtr 7) = accKey S.slots.sPre (S.slots.slotPtr 8)
      rw [f7.owner, f8.key, hAc7]
      exact claim_props_spl.2.2.2.2.2.2.2.1
    simpa [heq] using h
  have hOwn5 : pubkeyEq (ownerPtr (S.slots.slotPtr 5)) (keyPtr (S.slots.slotPtr 8)) S.slots.sPre =
      .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (ownerPtr (S.slots.slotPtr 5)) (keyPtr (S.slots.slotPtr 8))).run
    have heq : readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 5)) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 8)) := by
      change accOwner S.slots.sPre (S.slots.slotPtr 5) = accKey S.slots.sPre (S.slots.slotPtr 8)
      rw [f5.owner, f8.key, hAc5]
      exact claim_props_spl.2.2.2.1
    simpa [heq] using h
  have hMag0 : S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) = MAGIC_REWARD := by
    rw [f0.readU32 RewOff.magic (by
          rw [hSz0]
          decide), hAc0]
    exact claim_props_cfg.2.2.1
  have hMag1 : S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) = MAGIC_EPOCH := by
    rw [f1.readU32 EpochOff.magic (by
          rw [hSz1]
          decide), hAc1]
    exact claim_props_ep.2.2.1
  have hMag2 : S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) = MAGIC_BID := by
    rw [f2.readU32 BidOff.magic (by
          rw [hSz2]
          decide), hAc2]
    exact claim_props_rec.2.2.2.1
  have hSet1 : S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) = 1 := by
    rw [f1.readU8 EpochOff.settled (by
          rw [hSz1]
          decide), hAc1]
    exact claim_props_ep.2.2.2.2.1
  have hEpId1 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId) = 1 := by
    rw [f1.readU64 EpochOff.epochId (by
          rw [hSz1]
          decide), hAc1]
    exact claim_props_ep.2.2.2.2.2.1
  have hEpId2 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.epochId) = 1 := by
    rw [f2.readU64 BidOff.epochId (by
          rw [hSz2]
          decide), hAc2]
    exact claim_props_rec.2.2.2.2.2.2.2.1
  have hQPot : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot) = 100 := by
    rw [f1.readU64 EpochOff.quotePot (by
          rw [hSz1]
          decide), hAc1]
    exact claim_props_ep.2.2.2.2.2.2.1
  have hVirt : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) = 10 := by
    rw [f1.readU64 EpochOff.virtBids (by
          rw [hSz1]
          decide), hAc1]
    exact claim_props_ep.2.2.2.2.2.2.2.1
  have hTot : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) = 30 := by
    rw [f1.readU64 EpochOff.totalBids (by
          rw [hSz1]
          decide), hAc1]
    exact claim_props_ep.2.2.2.2.2.2.2.2.1
  have hQP : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) = 75 := by
    rw [f1.readU64 EpochOff.quotePaid (by
          rw [hSz1]
          decide), hAc1]
    exact claim_props_ep.2.2.2.2.2.2.2.2.2.1
  have hCQ0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) = 0 := by
    rw [f1.readU64 EpochOff.claimedQuote (by
          rw [hSz1]
          decide), hAc1]
    exact claim_props_ep.2.2.2.2.2.2.2.2.2.2.1
  have hCB0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) = 0 := by
    rw [f1.readU64 EpochOff.claimedBids (by
          rw [hSz1]
          decide), hAc1]
    exact claim_props_ep.2.2.2.2.2.2.2.2.2.2.2
  have hBidAmt : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount) = 30 := by
    rw [f2.readU64 BidOff.amount (by
          rw [hSz2]
          decide), hAc2]
    exact claim_props_rec.2.2.2.2.2.2.2.2
  have hPend0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) = 75 := by
    rw [f0.readU64 RewOff.pendingClaims (by
          rw [hSz0]
          decide), hAc0]
    exact claim_props_cfg.2.2.2.2.2.1
  have hDec0 : S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.quoteDecimals) = 6 := by
    rw [f0.readU8 RewOff.quoteDecimals (by
          rw [hSz0]
          decide), hAc0]
    exact claim_props_cfg.2.2.2.2.2.2.2.1
  have hBump0 : S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump) = rewBump := by
    rw [f0.readU8 RewOff.pdaBump (by
          rw [hSz0]
          decide), hAc0]
    exact claim_props_cfg.2.2.2.2.2.2.2.2
  have hLam2 : S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 5_000 := by
    rw [f2.lamports, hAc2]
    exact claim_props_rec.2.2.1
  have hLam3 : S.slots.sPre.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = 10_000 := by
    rw [f3.lamports, hAc3]
    exact claim_props_spl.2.1
  have hMul75 : Math.mulDiv64 100 30 40 S.slots.sPre = .ok 75 S.slots.sPre :=
    fwd_mulDiv64_100_30_40 S.slots.sPre
  have h15 : (BidOff.size >>> 3).toNat = 15 := rfl
  have h0N : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨m1, hZW, hFrZW⟩ := fwd_zeroWords_plain (dataPtr (S.slots.slotPtr 2)) 15 0 (BidOff.size >>> 3)
    S.slots.sPre h15 (by omega)
  let s1 : SvmState := { S.slots.sPre with mem := m1 }
  let s2 : SvmState := s1.writeU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) MAGIC_CLOSED
  let s3 : SvmState := s2.writeU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) 15_000
  let s4 : SvmState := s3.writeU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) 0
  let s5 : SvmState := s4.writeU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) 30
  let s6 : SvmState := s5.writeU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) 75
  let sEff : SvmState := s6.writeU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) 0
  have hWr64Out {st : SvmState} {p v x : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64)
      (h : ¬ inSpan p 8 x) : (st.writeU64 p v).mem x = st.mem x :=
    mem_writeU64_outside_span st p x v hp h
  have hWr32Out {st : SvmState} {p x : UInt64} {v : UInt32} (hp : p.toNat + 4 ≤ 2 ^ 64)
      (h : ¬ inSpan p 4 x) : (st.writeU32 p v).mem x = st.mem x :=
    mem_writeU32_outside_span st p x v hp h
  have hInSlot {j : Nat} (hj : j < 9) {p : Ptr} {w : UInt64} {x : Ptr}
      (h1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
      (h2 : p.toNat + w.toNat ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size)
      (hx : inSpan p w x) : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x := by
    unfold inSlotFull inSpanNat
    unfold inSpan at hx
    omega
  have hP0 : (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat =
      (dataPtr (S.slots.slotPtr 0)).toNat + 376 := u64_add_ofNat_toNat_noWrap (k := 376) (by omega)
  have hP1Q : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat =
      (dataPtr (S.slots.slotPtr 1)).toNat + 96 := u64_add_ofNat_toNat_noWrap (k := 96) (by omega)
  have hP1B : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat =
      (dataPtr (S.slots.slotPtr 1)).toNat + 104 := u64_add_ofNat_toNat_noWrap (k := 104) (by omega)
  have hP1P : (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid).toNat =
      (dataPtr (S.slots.slotPtr 1)).toNat + 72 := u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hEffFr : ∀ x,
      ¬ (inSpan (dataPtr (S.slots.slotPtr 2)) 120 x ∨
         inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x ∨
         inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨
         inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) 8 x ∨
         inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) 8 x ∨
         inSpan (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) 8 x) →
      sEff.mem x = S.slots.sPre.mem x := by
    intro x hx
    have h6 : sEff.mem x = s6.mem x := hWr64Out (by omega) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    have h5 : s6.mem x = s5.mem x := hWr64Out (by omega) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have h4 : s5.mem x = s4.mem x := hWr64Out (by omega) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have h3 : s4.mem x = s3.mem x := hWr64Out (by omega) (fun h => hx (Or.inr (Or.inr (Or.inl h))))
    have h2 : s3.mem x = s2.mem x := hWr64Out (by omega) (fun h => hx (Or.inr (Or.inl h)))
    have h1 : s2.mem x = s1.mem x := hWr32Out (by
          rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]
          omega)
      (fun h => hx (Or.inl (by
        unfold inSpan at h ⊢
        rw [show BidOff.magic = 0 from rfl, UInt64.add_zero] at h
        change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧ x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 4 at h
        change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧ x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120
        omega)))
    have h0 : s1.mem x = S.slots.sPre.mem x := hFrZW x (fun h => hx (Or.inl (by
      unfold inSpanNat at h
      rw [UInt64.add_zero] at h
      exact h)))
    rw [h6, h5, h4, h3, h2, h1, h0]
  have hDisjSlot {i j : Nat} (hi : i < 9) (hj : j < 9) (hNe : i ≠ j) {x : Ptr}
      (hInI : inSlotFull (S.slots.slotPtr i) (S.slots.acct ⟨i, hi⟩).data.size x)
      (hInJ : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x) : False :=
    slot_inSlotFull_disjoint S hi hj hNe hInI hInJ
  have hEffOutside03 {j : Nat} (hj4 : 4 ≤ j) (hj9 : j < 9) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj9⟩).data.size x →
        sEff.mem x = S.slots.sPre.mem x := by
    intro x hx
    apply hEffFr x
    rintro (h2 | h3L | h2L | h1B | h1Q | h0P)
    · exact hDisjSlot (j := 2) hj9 (by decide) (by omega) hx
        (hInSlot (j := 2) (by decide) (by omega) (by
              change _ + 120 ≤ _
              omega) h2)
    · exact hDisjSlot (j := 3) hj9 (by decide) (by omega) hx
        (hInSlot (j := 3) (by decide) (by omega) (by
              change _ + 8 ≤ _
              omega) h3L)
    · exact hDisjSlot (j := 2) hj9 (by decide) (by omega) hx
        (hInSlot (j := 2) (by decide) (by omega) (by
              change _ + 8 ≤ _
              omega) h2L)
    · exact hDisjSlot (j := 1) hj9 (by decide) (by omega) hx
        (hInSlot (j := 1) (by decide) (by omega) (by
              change _ + 8 ≤ _
              omega) h1B)
    · exact hDisjSlot (j := 1) hj9 (by decide) (by omega) hx
        (hInSlot (j := 1) (by decide) (by omega) (by
              change _ + 8 ≤ _
              omega) h1Q)
    · exact hDisjSlot (j := 0) hj9 (by decide) (by omega) hx
        (hInSlot (j := 0) (by decide) (by omega) (by
              change _ + 8 ≤ _
              omega) h0P)
  have hAccUnch {j : Nat} (hj4 : 4 ≤ j) (hj9 : j < 9) (w : UInt64)
      (hw : w.toNat ≤ 88 + (S.slots.acct ⟨j, hj9⟩).data.size) :
      AccMemUnchanged sEff S.slots.sPre (S.slots.slotPtr j) w := by
    intro x hx
    exact hEffOutside03 hj4 hj9 x (by
          unfold inSlotFull inSpanNat
          unfold inSpan at hx
          omega)
  have hRdS1_23 (p : Ptr) (hp : p.toNat + 8 ≤ 2 ^ 64)
      (hOut : ∀ x, inSpan p 8 x → ¬ inSpan (dataPtr (S.slots.slotPtr 2)) 120 x) :
      s2.readU64 p = S.slots.sPre.readU64 p := by
    apply readU64_eq_of_memEqRange hp
    intro x hx
    have h2 : s2.mem x = s1.mem x := hWr32Out (by
          rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]
          omega)
      (fun h => hOut x hx (by
        unfold inSpan at h ⊢
        rw [show BidOff.magic = 0 from rfl, UInt64.add_zero] at h
        change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧ x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 4 at h
        change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧ x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120
        omega))
    rw [h2]
    exact hFrZW x (fun h => hOut x hx (by
          unfold inSpanNat at h
          rw [UInt64.add_zero] at h
          exact h))
  have hLam2S2 : s2.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 5_000 := by
    rw [hRdS1_23 _ (by omega) (fun x hx h2 => by
      unfold inSpan at hx h2
      change (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8 at hx
      change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120 at h2
      omega)]
    exact hLam2
  have hLam3S2 : s2.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = 10_000 := by
    rw [hRdS1_23 _ (by omega) (fun x hx h2 =>
      hDisjSlot (i := 3) (j := 2) (by decide) (by decide) (by decide)
        (hInSlot (j := 3) (by decide) (by omega) (by
              change _ + 8 ≤ _
              omega) hx)
        (hInSlot (j := 2) (by decide) (by omega) (by
              change _ + 120 ≤ _
              omega) h2))]
    exact hLam3
  have hS4EqPre {x : Ptr} (hx1 : inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by decide⟩).data.size x) :
      s4.mem x = S.slots.sPre.mem x := by
    have h4 : s4.mem x = s3.mem x := hWr64Out (by omega) (fun h =>
      hDisjSlot (i := 1) (j := 2) (by decide) (by decide) (by decide) hx1
        (hInSlot (j := 2) (by decide) (by omega) (by
              change _ + 8 ≤ _
              omega) h))
    have h3 : s3.mem x = s2.mem x := hWr64Out (by omega) (fun h =>
      hDisjSlot (i := 1) (j := 3) (by decide) (by decide) (by decide) hx1
        (hInSlot (j := 3) (by decide) (by omega) (by
              change _ + 8 ≤ _
              omega) h))
    have h2 : s2.mem x = s1.mem x := hWr32Out (by
          rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]
          omega)
      (fun h => hDisjSlot (i := 1) (j := 2) (by decide) (by decide) (by decide) hx1
        (hInSlot (j := 2) (by decide) (by
              rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]
              omega)
          (by
                rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]
                change _ + 4 ≤ _
                omega) h))
    rw [h4, h3, h2]
    exact hFrZW x (fun h => hDisjSlot (i := 1) (j := 2) (by decide) (by decide) (by decide) hx1 (by
      unfold inSlotFull inSpanNat
      unfold inSpanNat at h
      rw [UInt64.add_zero] at h
      omega))
  have hCB_S4 : s4.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) = 0 := by
    have hEq : s4.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx =>
        hS4EqPre (hInSlot (j := 1) (by decide) (by omega) (by
              change _ + 8 ≤ _
              omega) hx))
    rw [hEq]
    exact hCB0
  have hCQ_S5 : s5.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) = 0 := by
    have hEq : s5.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      have h5 : s5.mem x = s4.mem x := hWr64Out (by omega) (fun h => by
        unfold inSpan at hx h
        change (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat + 8 at hx
        change (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat + 8 at h
        omega)
      rw [h5]
      exact hS4EqPre (hInSlot (j := 1) (by decide) (by omega) (by
            change _ + 8 ≤ _
            omega) hx)
    rw [hEq]
    exact hCQ0
  have hQP_S5 : s5.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) = 75 := by
    have hEq : s5.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      have h5 : s5.mem x = s4.mem x := hWr64Out (by omega) (fun h => by
        unfold inSpan at hx h
        change (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid).toNat + 8 at hx
        change (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat + 8 at h
        omega)
      rw [h5]
      exact hS4EqPre (hInSlot (j := 1) (by decide) (by omega) (by
            change _ + 8 ≤ _
            omega) hx)
    rw [hEq]
    exact hQP
  have hPend_S6 : s6.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) = 75 := by
    have hEq : s6.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      have hx0 := hInSlot (j := 0) (by decide) (by omega) (by
            change _ + 8 ≤ _
            omega) hx
      have h6 : s6.mem x = s5.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 0) (j := 1) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h5 : s5.mem x = s4.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 0) (j := 1) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h4 : s4.mem x = s3.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 0) (j := 2) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 2) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h3 : s3.mem x = s2.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 0) (j := 3) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 3) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h2 : s2.mem x = s1.mem x := hWr32Out (by
            rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]
            omega)
        (fun h => hDisjSlot (i := 0) (j := 2) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 2) (by decide) (by
                rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]
                omega)
            (by
                  rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]
                  change _ + 4 ≤ _
                  omega) h))
      rw [h6, h5, h4, h3, h2]
      exact hFrZW x (fun h => hDisjSlot (i := 0) (j := 2) (by decide) (by decide) (by decide) hx0 (by
        unfold inSlotFull inSpanNat
        unfold inSpanNat at h
        rw [UInt64.add_zero] at h
        omega))
    rw [hEq]
    exact hPend0
  have hCQ_Eff : sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) = 75 := by
    have hEq : sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) =
        s6.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 1) (j := 0) (by decide) (by decide) (by decide)
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) hx)
          (hInSlot (j := 0) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h)))
    rw [hEq]
    exact readU64_writeU64_same' s5 _ 75
  have hQP_Eff : sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) = 75 := by
    have hEq : sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) =
        s5.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      have h6 : sEff.mem x = s6.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 1) (j := 0) (by decide) (by decide) (by decide)
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) hx)
          (hInSlot (j := 0) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h5 : s6.mem x = s5.mem x := hWr64Out (by omega) (fun h => by
        unfold inSpan at hx h
        change (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid).toNat + 8 at hx
        change (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat + 8 at h
        omega)
      rw [h6, h5]
    rw [hEq]
    exact hQP_S5
  have hDec_Eff : sEff.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.quoteDecimals) = 6 := by
    have hP6 : (dataPtr (S.slots.slotPtr 0) + RewOff.quoteDecimals).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + 6 := u64_add_ofNat_toNat_noWrap (k := 6) (by omega)
    have hEq : sEff.mem (dataPtr (S.slots.slotPtr 0) + RewOff.quoteDecimals) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + RewOff.quoteDecimals) := by
      apply hEffFr _
      have hx0 : inSlotFull (S.slots.slotPtr 0) (S.slots.acct ⟨0, by decide⟩).data.size
          (dataPtr (S.slots.slotPtr 0) + RewOff.quoteDecimals) := by
        unfold inSlotFull inSpanNat
        omega
      rintro (h2 | h3L | h2L | h1B | h1Q | h0P)
      · exact hDisjSlot (i := 0) (j := 2) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 2) (by decide) (by omega) (by
                change _ + 120 ≤ _
                omega) h2)
      · exact hDisjSlot (i := 0) (j := 3) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 3) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h3L)
      · exact hDisjSlot (i := 0) (j := 2) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 2) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h2L)
      · exact hDisjSlot (i := 0) (j := 1) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h1B)
      · exact hDisjSlot (i := 0) (j := 1) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h1Q)
      · unfold inSpan at h0P
        change (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat ≤ _ ∧ _ at h0P
        omega
    exact hEq.trans hDec0
  have hBump_Eff : sEff.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump) = rewBump := by
    have hP4 : (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + 4 := u64_add_ofNat_toNat_noWrap (k := 4) (by omega)
    have hEq : sEff.mem (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump) := by
      apply hEffFr _
      have hx0 : inSlotFull (S.slots.slotPtr 0) (S.slots.acct ⟨0, by decide⟩).data.size
          (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump) := by
        unfold inSlotFull inSpanNat
        omega
      rintro (h2 | h3L | h2L | h1B | h1Q | h0P)
      · exact hDisjSlot (i := 0) (j := 2) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 2) (by decide) (by omega) (by
                change _ + 120 ≤ _
                omega) h2)
      · exact hDisjSlot (i := 0) (j := 3) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 3) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h3L)
      · exact hDisjSlot (i := 0) (j := 2) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 2) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h2L)
      · exact hDisjSlot (i := 0) (j := 1) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h1B)
      · exact hDisjSlot (i := 0) (j := 1) (by decide) (by decide) (by decide) hx0
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h1Q)
      · unfold inSpan at h0P
        change (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat ≤ _ ∧ _ at h0P
        omega
    exact hEq.trans hBump0
  have hLam2_Eff : sEff.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 0 := by
    have hEq : sEff.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) =
        s4.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      have hx2 := hInSlot (j := 2) (by decide) (by omega) (by
            change _ + 8 ≤ _
            omega) hx
      have h6 : sEff.mem x = s6.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 2) (j := 0) (by decide) (by decide) (by decide) hx2
          (hInSlot (j := 0) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h5 : s6.mem x = s5.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 2) (j := 1) (by decide) (by decide) (by decide) hx2
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h4 : s5.mem x = s4.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 2) (j := 1) (by decide) (by decide) (by decide) hx2
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      rw [h6, h5, h4]
    rw [hEq]
    exact readU64_writeU64_same' s3 _ 0
  have hLam3_Eff : sEff.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = 15_000 := by
    have hEq : sEff.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) =
        s3.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      have hx3 := hInSlot (j := 3) (by decide) (by omega) (by
            change _ + 8 ≤ _
            omega) hx
      have h6 : sEff.mem x = s6.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 3) (j := 0) (by decide) (by decide) (by decide) hx3
          (hInSlot (j := 0) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h5 : s6.mem x = s5.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 3) (j := 1) (by decide) (by decide) (by decide) hx3
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h4 : s5.mem x = s4.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 3) (j := 1) (by decide) (by decide) (by decide) hx3
          (hInSlot (j := 1) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      have h3 : s4.mem x = s3.mem x := hWr64Out (by omega) (fun h =>
        hDisjSlot (i := 3) (j := 2) (by decide) (by decide) (by decide) hx3
          (hInSlot (j := 2) (by decide) (by omega) (by
                change _ + 8 ≤ _
                omega) h))
      rw [h6, h5, h4, h3]
    rw [hEq]
    exact readU64_writeU64_same' s2 _ 15_000
  have hPreI : ConstructiveAuto.TransferInputsGeneral S.slots.sPre (S.slots.slotPtr 8) (S.slots.slotPtr 5)
      (S.slots.slotPtr 7) (S.slots.slotPtr 6) (S.slots.slotPtr 4) 75 6 :=
    ConstructivePdaTransferAuto.pdaTransferInputs S (tok := ⟨8, by decide⟩) (src := ⟨5, by decide⟩)
      (mint := ⟨7, by decide⟩) (dst := ⟨6, by decide⟩) (auth := ⟨4, by decide⟩)
      (by decide)
      (by
            change metaIsWritable claimQuoteMetasAbi rewQuoteVaultKey = true
            decide)
      (by
            change metaIsWritable claimQuoteMetasAbi rewBidderQuoteTokKey = true
            decide)
      (by
            rw [hAc5, hAc7, hAc6]
            exact claim160_spl_facts) rfl
  have hSz5 : (S.slots.acct ⟨5, by decide⟩).data.size = 165 := by
    rw [hAc5]
    exact claim_props_spl.2.2.1
  have hSz6 : (S.slots.acct ⟨6, by decide⟩).data.size = 165 := by
    rw [hAc6]
    exact claim_props_spl.2.2.2.2.1
  have hSz7 : (S.slots.acct ⟨7, by decide⟩).data.size = 82 := by
    rw [hAc7]
    exact claim_props_spl.2.2.2.2.2.2.1
  have hEqEff : sEff = { S.slots.sPre with mem := sEff.mem } := sEff_eq_with_mem
  have hUniqKeys : ∀ i j (hi : i < claimQuoteMetasAbi.length) (hj : j < claimQuoteMetasAbi.length),
      i ≠ j → (claimQuoteMetasAbi[i]'hi).key ≠ (claimQuoteMetasAbi[j]'hj).key := by
    have hFin : ∀ i j : Fin 9, i.val ≠ j.val →
        (claimQuoteMetasAbi[i.val]'i.isLt).key ≠ (claimQuoteMetasAbi[j.val]'j.isLt).key := by
      decide
    intro i j hi hj hne
    exact hFin ⟨i, hi⟩ ⟨j, hj⟩ hne
  obtain ⟨hEffI, hSeedEff, hAuthEff⟩ := claim_eff_transfer_inputs S rfl hUniqKeys
    hSz0 hSz1 hSz2 hSz5 hSz6 hSz7 hEqEff hEffFr hLam2_Eff hLam3_Eff hPreI
  have hRoomEff : StackRoom sEff 449 :=
    ⟨by
        rw [hEqEff]
        change 449 ≤ STACK_MEM_HI.toNat
        decide,
     by
        rw [hEqEff]
        change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
        decide⟩
  obtain ⟨sCpi, hTcs, _⟩ := ConstructiveAuto.tokenTransferCheckedSigned_exec_ok_general
    (tag := TAG_REW_AUTH) (seed := keyPtr (S.slots.slotPtr 0)) (bump := rewBump)
    hEffI hRoomEff
    (by
      have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hK0 : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      exact ⟨by omega, by omega⟩)
    (by
          rw [hEqEff]
          change (pubkeyToBytes rewPid).length = 32
          decide)
    (by
      rw [hSeedEff, hAuthEff, hEqEff]
      exact claim160_pda.1)
    (by
      rw [hAuthEff]
      exact claim160_pda.2)
  have hLog := (fwd_log64 EVT_CLAIM_QUOTE 1 30 75
    (sCpi.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote)) sCpi).run
  have hNd (j : Nat) (hj : j < 9) : S.slots.sPre.mem (S.slots.slotPtr j) = ABI.nonDupMarker :=
    (S.slots.slot_info (S.nonDup ⟨j, hj⟩)).2.2.1
  have hStU32 (p o : Ptr) (v : UInt32) (s : SvmState) :
      storeU32 p o v s = .ok () (s.writeU32 (p + o) v) := rfl
  have hStU64 (p o : Ptr) (v : UInt64) (s : SvmState) :
      storeU64 p o v s = .ok () (s.writeU64 (p + o) v) := rfl
  have hSetLam (p v : UInt64) (s : SvmState) :
      AccountView.setLamports p v s = .ok () (s.writeU64 (p + ABI.accLamportsOffset) v) := rfl
  exact ⟨_, fwd_handleClaimQuote_step hP hN1 hN2 hN3 hN4 hN5 hN6 hN7 hN8
    (hNd 0 (by decide)) (hNd 1 (by decide)) (hNd 2 (by decide)) (hNd 3 (by decide))
    (hNd 4 (by decide)) (hNd 5 (by decide)) (hNd 6 (by decide)) (hNd 7 (by decide)) (hNd 8 (by decide))
    (bne_iff_ne.mpr (f3.signer.mpr (by
          change rewBidderKey ∈ [rewBidderKey]
          decide)))
    (bne_iff_ne.mpr (f0.writable.mpr (by
          change metaIsWritable claimQuoteMetasAbi rewCfgKey = true
          decide)))
    (bne_iff_ne.mpr (f1.writable.mpr (by
          change metaIsWritable claimQuoteMetasAbi rewEpochKey = true
          decide)))
    (bne_iff_ne.mpr (f2.writable.mpr (by
          change metaIsWritable claimQuoteMetasAbi rewReceiptKey = true
          decide)))
    (bne_iff_ne.mpr (f3.writable.mpr (by
          change metaIsWritable claimQuoteMetasAbi rewBidderKey = true
          decide)))
    hNe23 hOwn0 hOwn1 hOwn2 hEpCfg hRecCfg hRecEp hRecBid hQV hQM hNe56 hTok hOwn7 hOwn5
    (by
          rw [f0.dataLen, hSz0]
          rfl) (by
          rw [f1.dataLen, hSz1]
          rfl) (by
          rw [f2.dataLen, hSz2]
          rfl)
    hMag0 hMag1 hMag2 hSet1 hEpId1 hEpId2 hQPot hVirt hTot hBidAmt
    hZW (hStU32 _ _ _ s1) hLam2S2 hLam3S2 (hSetLam _ _ s2) (hSetLam _ _ s3)
    hCB_S4 (hStU64 _ _ _ s4) hCQ_S5 hQP_S5 (hStU64 _ _ _ s5) hPend_S6 (hStU64 _ _ _ s6)
    hCQ_Eff hQP_Eff hDec_Eff hBump_Eff hTcs hLog⟩

theorem claimQuotePayoutAndReceiptCloseNV_proved : ClaimQuotePayoutAndReceiptCloseNV := by
  have hOk := claim160_ok
  have hP := claimQuotePayoutAndReceiptClose_proved claimChain160 rewPid claimQuoteMetasAbi
    [rewBidderKey] claimQuoteIx claim160_setup claim160_live (by decide) (by decide) (by decide) hOk
  rcases hP with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, rest, cfg', ep', bid', hMs,
    _, _, _, _, _, _, _, _, _, hReap, hBid, hLam, _, hCfg', hEp', _, _, _, _, _, _, _, _, hSpl, _⟩
  simp only [claimQuoteMetasAbi, claimQuoteMetas, List.cons.injEq] at hMs
  rcases hMs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPay : batchPayoutNat (epQuotePot (claimChain160.acctOrEmpty rewEpochKey).data).toNat
      (bidAmount (claimChain160.acctOrEmpty rewReceiptKey).data).toNat
      (epTotalBids (claimChain160.acctOrEmpty rewEpochKey).data).toNat
      (epVirtBids (claimChain160.acctOrEmpty rewEpochKey).data).toNat = 75 := by
    rw [acctOrEmpty_of_lookup claim160_lookups.2.1, acctOrEmpty_of_lookup claim160_lookups.2.2.1,
      claim_props_ep.2.2.2.2.2.2.1, claim_props_rec.2.2.2.2.2.2.2.2,
      claim_props_ep.2.2.2.2.2.2.2.2.1, claim_props_ep.2.2.2.2.2.2.2.1]
    decide
  rcases hSpl rfl (by
        rw [hPay]
        decide) with ⟨⟨v', hV', _, hVSub⟩, ⟨dst', hDst', _, hDstAdd⟩⟩
  refine ⟨claimChain160, rewPid, rewCfgKey, rewEpochKey, rewReceiptKey, rewBidderKey, rewAuthKey,
    rewQuoteVaultKey, rewBidderQuoteTokKey, rewQuoteMintKey,
    claimCfg0, claimEp0, claimRec0, claimBid0, claimQV0, claimDst0, cfg', ep', bid', v', dst',
    claim160_setup, claim160_live, by decide, by decide, by decide,
    claim160_lookups.1, claim160_lookups.2.1, claim160_lookups.2.2.1, claim160_lookups.2.2.2.1,
    claim160_lookups.2.2.2.2.1, claim160_lookups.2.2.2.2.2.1,
    hOk, hReap, hBid, ?_, hCfg', hEp', hV', hDst', ?_, ?_⟩
  · rw [acctOrEmpty_of_lookup claim160_lookups.2.2.2.1, acctOrEmpty_of_lookup claim160_lookups.2.2.1] at hLam
    exact hLam
  · rw [hVSub, hPay, acctOrEmpty_of_lookup claim160_lookups.2.2.2.2.1,
      claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    decide
  · rw [hDstAdd, hPay, acctOrEmpty_of_lookup claim160_lookups.2.2.2.2.2.1,
      claim_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    decide

theorem claimQuoteRejectsUnauthorizedOrUnsettledNV_proved : ClaimQuoteRejectsUnauthorizedOrUnsettledNV := by
  have hFail := claimQuoteRejectsUnauthorizedOrUnsettled_proved.1 claimChain160 rewPid
    ⟨rewCfgKey, true⟩ ⟨rewEpochKey, true⟩ ⟨rewReceiptKey, true⟩ ⟨rewBidderKey, true⟩
    [⟨rewAuthKey, false⟩, ⟨rewQuoteVaultKey, true⟩, ⟨rewBidderQuoteTokKey, true⟩,
     ⟨rewQuoteMintKey, false⟩, ⟨splTokenProgId, false⟩]
    [] claimQuoteIx claim160_setup_nosig (by decide) (by decide)
    (Or.inl (by decide))
  refine ⟨claimChain160, rewPid, rewCfgKey, rewEpochKey, rewReceiptKey, rewBidderKey, rewAuthKey,
    rewQuoteVaultKey, rewBidderQuoteTokKey, rewQuoteMintKey, claimRec0,
    claim160_setup_nosig, claim160_setup, by decide, by decide,
    claim160_lookups.2.2.1, claim_props_rec.2.2.2.2.2.2.1, hFail.1, hFail.2, claim160_ok⟩


end Percolator.Reward.Proofs
