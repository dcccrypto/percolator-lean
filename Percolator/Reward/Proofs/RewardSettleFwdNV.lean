import Percolator.Reward.Proofs.RewardSettleFwd
import Percolator.Reward.Abi.Reward

/-!
# Percolator.Reward.Proofs.RewardSettleFwdNV

Concrete outer-existential non-vacuity witness (`SettleEpochForwardLivenessNV`) for
Promise 11 (`SettleEpochForwardLiveness`), exercising REAL `Percolator.RewardModule.dispatch`
+ `defaultCpiHandler` with `totBids = 30 > 0` in BOTH:
1. `burnMode = 0` (SPL Token v1 `Burn`, op 8): debits `targetEscrow` by `30` and reduces
   `targetMint` supply by `30`.
2. `burnMode = 1` (SPL Token v1 `TransferChecked`, op 12): debits `targetEscrow` by `30` and
   credits `burnSinkTok` by `30`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

private abbrev rewBurnSinkKey : Pubkey := ⟨160, 161, 162, 163⟩

private def mkSplMintWithSupply (key : Pubkey) (supply : UInt64) (dec : UInt8) : ChainAcct :=
  ⟨key, splTokenProgId, 1_000, ⟨⟨List.replicate 36 0 ++ u64ToLeBytes supply ++
    [dec, 1] ++ List.replicate 36 0⟩⟩, false⟩

private def mkRewardCfgSinkAcct (activeEpochId activeQuote rolloverQuote pendingClaims
    minBatchQuote reserveRateE6 marketId : UInt64) : ChainAcct :=
  ⟨rewCfgKey, rewPid, 1_000, ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [rewBump, 1, 6, 6] ++
    pubkeyToBytes rewPercProgKey ++ pubkeyToBytes rewDexKey ++ pubkeyToBytes rewMktKey ++
    pubkeyToBytes rewQuoteMintKey ++ pubkeyToBytes rewQuoteVaultKey ++
    pubkeyToBytes rewTargetMintKey ++ pubkeyToBytes rewTargetEscrowKey ++
    pubkeyToBytes splTokenProgId ++ pubkeyToBytes rewBurnSinkKey ++
    pubkeyToBytes rewEpochKey ++ u64ToLeBytes 100 ++ u64ToLeBytes minBatchQuote ++
    u64ToLeBytes reserveRateE6 ++ u64ToLeBytes activeEpochId ++ u64ToLeBytes activeQuote ++
    u64ToLeBytes rolloverQuote ++ u64ToLeBytes pendingClaims ++
    u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes marketId⟩⟩, false⟩

private abbrev settleBurnCfg0 : ChainAcct := mkRewardCfgAcct 1 100 20 0 1_000 1_000_000 7
private abbrev settleSinkCfg0 : ChainAcct := mkRewardCfgSinkAcct 1 100 20 0 1_000 1_000_000 7
private abbrev settlePosEp0 : ChainAcct := mkEpochAcct 0 1 100 10 30 0 50 150 0 0
private abbrev settlePosEsc0 : ChainAcct :=
  mkSplTokAcct rewTargetEscrowKey rewTargetMintKey rewAuthKey 30
private abbrev settlePosMint0 : ChainAcct := mkSplMintWithSupply rewTargetMintKey 100 6
private abbrev settlePosSink0 : ChainAcct :=
  mkSplTokAcct rewBurnSinkKey rewTargetMintKey rewAdminKey 5

private abbrev settleBurnMetasNV : List TxAccMeta :=
  settleEpochMetas rewCfgKey rewEpochKey rewAuthKey rewTargetEscrowKey rewTargetMintKey
    splTokenProgId

private abbrev settleSinkMetasNV : List TxAccMeta :=
  settleEpochSinkMetas rewCfgKey rewEpochKey rewAuthKey rewTargetEscrowKey rewTargetMintKey
    splTokenProgId rewBurnSinkKey

private abbrev settleBurnChain : Chain :=
  WitnessAuto.mkChain 150 [settleBurnCfg0, settlePosEp0, settlePosEsc0, settlePosMint0]

private abbrev settleSinkChain : Chain :=
  WitnessAuto.mkChain 150
    [settleSinkCfg0, settlePosEp0, settlePosEsc0, settlePosMint0, settlePosSink0]

private theorem settle_pda_ready : RewPdaReady rewCfgKey rewAuthKey rewPid rewBump := by
  have h := createProgramAddress_isValidPda (pda3SeedsBytes TAG_REW_AUTH rewCfgKey rewBump)
    rewPid rewAuthKey (by decide +kernel) (by decide +kernel)
  refine ⟨?_, h.2⟩
  unfold expectedRewAuthPda
  have h1 : pdaDerive (pda3SeedsBytes TAG_REW_AUTH rewCfgKey rewBump) (pubkeyToBytes rewPid) =
      pubkeyToBytes rewAuthKey := h.1
  unfold pdaDerive pda3SeedsBytes at h1
  rw [h1, bytesToPubkey_pubkeyToBytes]

private theorem settleBurn_cfg_props :
    settleBurnCfg0.data.size = RewOff.size.toNat ∧ settleBurnCfg0.lamports ≠ 0 ∧
    rewMagic settleBurnCfg0.data = MAGIC_REWARD ∧
    0 < rewActiveQuote settleBurnCfg0.data ∧
    rewEpochKey = rewActiveEpochAcc settleBurnCfg0.data ∧
    rewTargetEscrowKey = rewTargetEscrow settleBurnCfg0.data ∧
    rewTargetMintKey = rewTargetMint settleBurnCfg0.data ∧
    splTokenProgId = rewTargetTokProg settleBurnCfg0.data ∧
    rewBurnMode settleBurnCfg0.data = 0 ∧
    rewPdaBump settleBurnCfg0.data = rewBump ∧
    rewTargetDecimals settleBurnCfg0.data = 6 ∧
    rewRolloverQuote settleBurnCfg0.data = 20 ∧
    rewPendingClaims settleBurnCfg0.data = 0 := by
  decide +kernel

private theorem settleSink_cfg_props :
    settleSinkCfg0.data.size = RewOff.size.toNat ∧ settleSinkCfg0.lamports ≠ 0 ∧
    rewMagic settleSinkCfg0.data = MAGIC_REWARD ∧
    0 < rewActiveQuote settleSinkCfg0.data ∧
    rewEpochKey = rewActiveEpochAcc settleSinkCfg0.data ∧
    rewTargetEscrowKey = rewTargetEscrow settleSinkCfg0.data ∧
    rewTargetMintKey = rewTargetMint settleSinkCfg0.data ∧
    splTokenProgId = rewTargetTokProg settleSinkCfg0.data ∧
    rewBurnMode settleSinkCfg0.data = 1 ∧
    rewBurnSinkKey = rewBurnSinkTok settleSinkCfg0.data ∧
    rewPdaBump settleSinkCfg0.data = rewBump ∧
    rewTargetDecimals settleSinkCfg0.data = 6 ∧
    rewRolloverQuote settleSinkCfg0.data = 20 ∧
    rewPendingClaims settleSinkCfg0.data = 0 := by
  decide +kernel

private theorem settlePos_ep_props :
    settlePosEp0.data.size = EpochOff.size.toNat ∧ settlePosEp0.lamports ≠ 0 ∧
    epMagic settlePosEp0.data = MAGIC_EPOCH ∧
    epCfg settlePosEp0.data = rewCfgKey ∧
    epSettled settlePosEp0.data = 0 ∧
    epEndSlot settlePosEp0.data = 150 ∧
    epQuotePot settlePosEp0.data = 100 ∧
    epVirtBids settlePosEp0.data = 10 ∧
    epTotalBids settlePosEp0.data = 30 := by
  decide +kernel

private theorem settlePos_spl_props :
    settlePosEsc0.data.size = 165 ∧ settlePosEsc0.lamports ≠ 0 ∧
    settlePosEsc0.splState = 1 ∧ settlePosEsc0.splMint = rewTargetMintKey ∧
    settlePosEsc0.splIsNative = 0 ∧ settlePosEsc0.splOwner = rewAuthKey ∧
    settlePosEsc0.splDelegateOpt = 0 ∧ settlePosEsc0.splAmount = 30 ∧
    settlePosMint0.data.size = 82 ∧ settlePosMint0.lamports ≠ 0 ∧
    splMintInit settlePosMint0.data = 1 ∧ splMintDecimals settlePosMint0.data = 6 ∧
    splMintSupply settlePosMint0.data = 100 ∧
    settlePosSink0.data.size = 165 ∧ settlePosSink0.lamports ≠ 0 ∧
    settlePosSink0.splState = 1 ∧ settlePosSink0.splMint = rewTargetMintKey ∧
    settlePosSink0.splIsNative = 0 ∧ settlePosSink0.splAmount = 5 := by
  decide +kernel

private theorem settleBurn_setup :
    LocalTxSetup settleBurnChain settleBurnMetasNV [] settleEpochIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [settleBurnChain, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  · rw [settleBurn_cfg_props.1]
    decide
  · rw [settlePos_ep_props.1]
    decide
  · rw [settlePos_spl_props.1]
    decide
  · rw [settlePos_spl_props.2.2.2.2.2.2.2.2.1]
    decide

private theorem settleSink_setup :
    LocalTxSetup settleSinkChain settleSinkMetasNV [] settleEpochIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [settleSinkChain, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl
  · rw [settleSink_cfg_props.1]
    decide
  · rw [settlePos_ep_props.1]
    decide
  · rw [settlePos_spl_props.1]
    decide
  · rw [settlePos_spl_props.2.2.2.2.2.2.2.2.1]
    decide
  · rw [settlePos_spl_props.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    decide

private theorem settleBurn_live : RewardLive settleBurnChain settleBurnMetasNV := by
  intro k _ a ha
  simp only [settleBurnChain, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  · exact settleBurn_cfg_props.2.1
  · exact settlePos_ep_props.2.1
  · exact settlePos_spl_props.2.1
  · exact settlePos_spl_props.2.2.2.2.2.2.2.2.2.1

private theorem settleSink_live : RewardLive settleSinkChain settleSinkMetasNV := by
  intro k _ a ha
  simp only [settleSinkChain, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl
  · exact settleSink_cfg_props.2.1
  · exact settlePos_ep_props.2.1
  · exact settlePos_spl_props.2.1
  · exact settlePos_spl_props.2.2.2.2.2.2.2.2.2.1
  · exact settlePos_spl_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem settleBurn_pre :
    SettlePreReady settleBurnChain rewPid rewCfgKey rewEpochKey rewTargetEscrowKey
      rewTargetMintKey settleBurnCfg0 settlePosEp0 := by
  have hC := settleBurn_cfg_props
  have hE := settlePos_ep_props
  refine ⟨rfl, rfl, rfl, hC.1, hC.2.1, rfl, hE.1, hE.2.1, hC.2.2.1, hE.2.2.1,
    hE.2.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hE.2.2.2.2.1, ?_,
    hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hE.2.2.2.2.2.1]
    decide
  · rw [hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2]
    decide
  · unfold settleQpU64
    rw [hC.2.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2]
    decide
  · unfold settleQpU64
    rw [hC.2.2.2.2.2.2.2.2.2.2.2.2, hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2]
    decide

private theorem settleSink_pre :
    SettlePreReady settleSinkChain rewPid rewCfgKey rewEpochKey rewTargetEscrowKey
      rewTargetMintKey settleSinkCfg0 settlePosEp0 := by
  have hC := settleSink_cfg_props
  have hE := settlePos_ep_props
  refine ⟨rfl, rfl, rfl, hC.1, hC.2.1, rfl, hE.1, hE.2.1, hC.2.2.1, hE.2.2.1,
    hE.2.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hE.2.2.2.2.1, ?_,
    hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hE.2.2.2.2.2.1]
    decide
  · rw [hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2]
    decide
  · unfold settleQpU64
    rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2]
    decide
  · unfold settleQpU64
    rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.2, hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2]
    decide

theorem settleEpochForwardLivenessNV_proved : SettleEpochForwardLivenessNV := by
  have hC0 := settleBurn_cfg_props
  have hC1 := settleSink_cfg_props
  have hE := settlePos_ep_props
  have hS := settlePos_spl_props
  have hPos : 0 < epTotalBids settlePosEp0.data := by
    rw [hE.2.2.2.2.2.2.2.2]
    decide
  have hEscR : RewSplSrcReady settlePosEsc0 rewTargetMintKey rewAuthKey :=
    ⟨rfl, hS.1, hS.2.1, rfl, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      Or.inl (by
        rw [hS.2.2.2.2.2.2.1]
        decide)⟩
  have hMintR : RewSplMintReady settlePosMint0 6 :=
    ⟨rfl, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1, rfl,
      hS.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hSinkR : RewSplDstReady settlePosSink0 rewTargetMintKey :=
    ⟨rfl, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  constructor
  · have hBm0 : rewBurnMode settleBurnCfg0.data = 0 := hC0.2.2.2.2.2.2.2.2.1
    have hRes := settleEpochForwardLiveness_proved.1 settleBurnChain rewPid rewCfgKey
      rewEpochKey rewAuthKey rewTargetEscrowKey rewTargetMintKey
      settleBurnCfg0 settlePosEp0 settlePosEsc0 settlePosMint0
      settleBurn_setup settleBurn_live settleBurn_pre hBm0 (fun _ =>
        ⟨rfl, rfl, hC0.2.2.2.2.2.2.2.2.2.1.symm ▸ settle_pda_ready, hEscR,
          hC0.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hMintR,
          by
            rw [hE.2.2.2.2.2.2.2.2, hS.2.2.2.2.2.2.2.1]
            decide,
          by
            rw [hE.2.2.2.2.2.2.2.2, hS.2.2.2.2.2.2.2.2.2.2.2.2.1]
            decide⟩)
    obtain ⟨hOk, hBook, hPosOut, _⟩ := hRes
    obtain ⟨esc', mint', hEsc', hMint', hEscAmt, hMintSup, _⟩ := hPosOut hPos
    exact ⟨settleBurnChain, rewPid, rewCfgKey, rewEpochKey, rewAuthKey,
      rewTargetEscrowKey, rewTargetMintKey, settleBurnCfg0, settlePosEp0,
      settlePosEsc0, settlePosMint0, esc', mint',
      settleBurn_setup, settleBurn_pre, hBm0, hPos, rfl, rfl,
      hOk, hBook, hEsc', hMint', hEscAmt, hMintSup⟩
  · have hBm1 : rewBurnMode settleSinkCfg0.data = 1 := hC1.2.2.2.2.2.2.2.2.1
    have hSinkEq : rewBurnSinkKey = rewBurnSinkTok settleSinkCfg0.data := hC1.2.2.2.2.2.2.2.2.2.1
    have hRes := settleEpochForwardLiveness_proved.2 settleSinkChain rewPid rewCfgKey
      rewEpochKey rewAuthKey rewTargetEscrowKey rewTargetMintKey rewBurnSinkKey
      settleSinkCfg0 settlePosEp0 settlePosEsc0 settlePosMint0 settlePosSink0
      settleSink_setup settleSink_live settleSink_pre hBm1 hSinkEq (fun _ =>
        ⟨rfl, rfl, rfl, hC1.2.2.2.2.2.2.2.2.2.2.1.symm ▸ settle_pda_ready, hEscR,
          hC1.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hMintR, hSinkR,
          by
            rw [hE.2.2.2.2.2.2.2.2, hS.2.2.2.2.2.2.2.1]
            decide,
          by
            rw [hE.2.2.2.2.2.2.2.2, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            decide⟩)
    obtain ⟨hOk, hBook, hPosOut, _⟩ := hRes
    obtain ⟨esc', sink', hEsc', hSink', hEscAmt, hSinkAmt, _⟩ := hPosOut hPos
    exact ⟨settleSinkChain, rewPid, rewCfgKey, rewEpochKey, rewAuthKey,
      rewTargetEscrowKey, rewTargetMintKey, rewBurnSinkKey, settleSinkCfg0, settlePosEp0,
      settlePosEsc0, settlePosMint0, settlePosSink0, esc', sink',
      settleSink_setup, settleSink_pre, hBm1, hSinkEq, hPos,
      rfl, rfl, rfl, hOk, hBook, hEsc', hSink', hEscAmt, hSinkAmt⟩

end Percolator.Reward.Proofs
