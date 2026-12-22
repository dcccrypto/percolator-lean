import Percolator.Oracles.Proofs.EwmaOracleCrankPost
import Percolator.Oracles.Proofs.EwmaOracleSettle
import Percolator.Oracles.Abi.EwmaOracle

/-!
# Percolator.Oracles.Proofs.EwmaPythNV

Kernel-checked non-vacuity witnesses (`*NV`) for `EwmaOracle`:
1. `ewmaCrankPythLoadedNV_proved` — Pyth V2 `expo = -8`, pinned `liveFeedId`, loaded OI (`oiLong ≠ 0`),
   nonzero price movement `cpiNewP ≠ curMark`.
2. `ewmaCrankSettlingNV_proved` — `STATE_SETTLING`, loaded OI, preserves `settledPrice` and stays
   `STATE_SETTLING` across `commitTx`.
3. `ewmaCrankAfterHoursNV_proved` — `MODE_AFTER_HOURS` with stale Pyth V2 (`¬ pythFreshOk`) and
   loaded OI + nonzero `premiumEwma` driving `cpiNewP ≠ curMark`.
4. `ewmaTriggerSettlePythNV_proved` — `MODE_TERMINAL`, `FEED_PYTH_V2` with `FLAG_PIN_SETTLE_FID`,
   `expo = -8`, `#50` fresh `publishTime`, latching `STATE_SETTLING`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Svm.Decl
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle
open Percolator.Oracles.Audit Percolator.Oracles.Abi

private abbrev ewoPythFid : Pubkey := ⟨0xB1C2D3E4F5061728, 0x8877665544332211, 3, 4⟩

private def mkEwoPythFeedAcct (feedId : Pubkey) (rawPrice rawConf : UInt64) (rawExpo : UInt32)
    (pubTime postSlot : UInt64) : ChainAcct :=
  let data := patchFieldList PythOff.minSize.toNat
    [ (0,                         u64ToLeBytes DISC_PYTH_V2)
    , (PythOff.verLevel.toNat,    [1])
    , (PythOff.feedId.toNat,      pubkeyToBytes feedId)
    , (PythOff.price.toNat,       u64ToLeBytes rawPrice)
    , (PythOff.conf.toNat,        u64ToLeBytes rawConf)
    , (PythOff.expo.toNat,        u32ToLeBytes rawExpo)
    , (PythOff.publishTime.toNat, u64ToLeBytes pubTime)
    , (PythOff.postedSlot.toNat,  u64ToLeBytes postSlot) ]
  ⟨ewoLiveKey, ewoFeedOwn, 1, data, false⟩

private def mkEwoPythCfgAcct (state mode : UInt8) (flags : UInt8) (expirySlot settledPrice : UInt64)
    (markHorizon : UInt64 := 1_000) (ewmaPrice : UInt64 := 100_000_000) : ChainAcct :=
  let data := patchFieldList EwoOff.size.toNat
    [ (EwoOff.magic.toNat,            u32ToLeBytes MAGIC_EWMA_ORACLE)
    , (EwoOff.state.toNat,            [state])
    , (EwoOff.pdaBump.toNat,          [ewoPdaBump])
    , (EwoOff.feedKind.toNat,         [FEED_PYTH_V2])
    , (EwoOff.settleFeedKind.toNat,   [FEED_PYTH_V2])
    , (EwoOff.flags.toNat,            [flags])
    , (EwoOff.mode.toNat,             [mode])
    , (EwoOff.ahBandBps.toNat,        Abi.u16ToLeBytes 500)
    , (EwoOff.percProg.toNat,         pubkeyToBytes ewoPercKey)
    , (EwoOff.market.toNat,           pubkeyToBytes ewoMktKey)
    , (EwoOff.liveFeed.toNat,         pubkeyToBytes ewoLiveKey)
    , (EwoOff.liveFeedOwner.toNat,    pubkeyToBytes ewoFeedOwn)
    , (EwoOff.liveFeedId.toNat,       pubkeyToBytes ewoPythFid)
    , (EwoOff.settleFeed.toNat,       pubkeyToBytes ewoLiveKey)
    , (EwoOff.settleFeedOwner.toNat,  pubkeyToBytes ewoFeedOwn)
    , (EwoOff.settleFeedId.toNat,     pubkeyToBytes ewoPythFid)
    , (EwoOff.maxFeedAge.toNat,       u64ToLeBytes 100)
    , (EwoOff.maxConfBps.toNat,       u64ToLeBytes 500)
    , (EwoOff.markHorizonSlots.toNat, u64ToLeBytes markHorizon)
    , (EwoOff.expirySlot.toNat,       u64ToLeBytes expirySlot)
    , (EwoOff.minSettlePrice.toNat,   u64ToLeBytes 50_000_000)
    , (EwoOff.maxSettlePrice.toNat,   u64ToLeBytes 200_000_000)
    , (EwoOff.settleMaxAge.toNat,     u64ToLeBytes 100)
    , (EwoOff.settleMaxConfBps.toNat, u64ToLeBytes 500)
    , (EwoOff.ewmaPrice.toNat,        u64ToLeBytes ewmaPrice)
    , (EwoOff.settledPrice.toNat,     u64ToLeBytes settledPrice)
    , (EwoOff.lastCrankSlot.toNat,    u64ToLeBytes 100)
    , (EwoOff.decaySlots.toNat,       u64ToLeBytes 200)
    , (EwoOff.lastLivePrice.toNat,    u64ToLeBytes ewmaPrice) ]
  ⟨ewoCfgKey, ewoPid, 1, data, false⟩

private def mkEwoLoadedMarketAcct (markPrice lastSlot oiLong premEwma : UInt64) : ChainAcct :=
  let data := patchFieldList MktOff.size.toNat
    [ (MktOff.magic.toNat,          u32ToLeBytes MAGIC_MARKET)
    , (MktOff.status.toNat,         [STATUS_ACTIVE])
    , (MktOff.oracleAuth.toNat,     pubkeyToBytes ewoPdaKey)
    , (MktOff.markPrice.toNat,      u64ToLeBytes markPrice)
    , (MktOff.lastOracleSlot.toNat, u64ToLeBytes lastSlot)
    , (MktOff.maxMoveBps.toNat,     u64ToLeBytes 500)
    , (MktOff.maxStaleness.toNat,   u64ToLeBytes 500)
    , (MktOff.oiLong.toNat,         u64ToLeBytes oiLong)
    , (MktOff.premiumEwma.toNat,    u64ToLeBytes premEwma)
    , (MktOff.fundingCfg.toNat,     u64ToLeBytes ewoFundingCfg) ]
  ⟨ewoMktKey, ewoPercKey, 1, data, false⟩

private def ewoPythLoadedChain : Chain :=
  { WitnessAuto.mkChain 200
      [ mkEwoPythCfgAcct STATE_LIVE MODE_TERMINAL (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 500 0
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 PREM_ZERO
      , mkEwoPythFeedAcct ewoPythFid 10_200_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_090 190
      , ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

private def ewoSettlingChain : Chain :=
  { WitnessAuto.mkChain 600
      [ mkEwoPythCfgAcct STATE_SETTLING MODE_TERMINAL (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID)
          500 110_000_000
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 PREM_ZERO
      , mkEwoPythFeedAcct ewoPythFid 10_200_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_090 590
      , ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

private def ewoAfterHoursChain : Chain :=
  { WitnessAuto.mkChain 200
      [ mkEwoPythCfgAcct STATE_LIVE MODE_AFTER_HOURS (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID)
          500 0 100 100_000_000
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 (PREM_ZERO + 10_000)
      , mkEwoPythFeedAcct ewoPythFid 10_200_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_090 190
      , ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_300 }

private def ewoSettlePythChain : Chain :=
  { WitnessAuto.mkChain 230
      [ mkEwoPythCfgAcct STATE_LIVE MODE_TERMINAL (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 200 0
      , mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 PREM_ZERO
      , mkEwoPythFeedAcct ewoPythFid 11_000_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_095 210
      , ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

private theorem ewoCrankLive_of_chain (c : Chain)
    (hCfg : ∀ a, c.accts ewoCfgKey = some a → a.lamports ≠ 0)
    (hMkt : ∀ a, c.accts ewoMktKey = some a → a.lamports ≠ 0) :
    EwmaLive c ewoCrankMetas := by
  intro k hW a hA
  simp only [ewoCrankMetas, crankEwmaMetas, metaIsWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.and_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq] at hW
  rcases hW with rfl | rfl
  · exact hCfg a hA
  · exact hMkt a hA

private theorem ewoPythLoadedBounds :
    AgaveTxBounds ewoPythLoadedChain ewoCrankMetas [] ewoCrankIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoCrankMetas, crankEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoPythLoadedLive : EwmaLive ewoPythLoadedChain ewoCrankMetas :=
  ewoCrankLive_of_chain ewoPythLoadedChain
    (fun a hA => by
      have hEq : ewoPythLoadedChain.accts ewoCfgKey =
          some (mkEwoPythCfgAcct STATE_LIVE MODE_TERMINAL
            (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 500 0) := rfl
      rw [hEq] at hA
      cases hA
      decide)
    (fun a hA => by
      have hEq : ewoPythLoadedChain.accts ewoMktKey =
          some (mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 PREM_ZERO) := rfl
      rw [hEq] at hA
      cases hA
      decide)

private theorem ewoPythLoaded_exec :
    (match ewmaDispatchWith ewoPythLoadedChain ewoPid ewoCrankMetas [] ewoCrankIx acceptOracleCpi with
    | .ok () post =>
      match post.cpiTrace with
      | [inv] =>
        post.readU64 (inv.dataPtr + 1) !=
          byteArrayReadU64 (ewoPythLoadedChain.acctOrEmpty ewoMktKey).data MktOff.markPrice.toNat
      | _ => false
    | .err _ _ => false) = true := by
  decide +kernel

/-- Concrete Pyth V2 `expo = -8`, pinned `liveFeedId`, loaded-market EWMA crank NV witness. -/
theorem ewmaCrankPythLoadedNV_proved : EwmaCrankPythLoadedNV := by
  have hEx := ewoPythLoaded_exec
  cases hD : ewmaDispatchWith ewoPythLoadedChain ewoPid ewoCrankMetas [] ewoCrankIx acceptOracleCpi with
  | err _ _ =>
    rw [hD] at hEx
    cases hEx
  | ok u post =>
    cases u
    rw [hD] at hEx
    dsimp only at hEx
    cases hTr : post.cpiTrace with
    | nil =>
      rw [hTr] at hEx
      cases hEx
    | cons inv rest =>
      cases rest with
      | cons _ _ =>
        rw [hTr] at hEx
        cases hEx
      | nil =>
        rw [hTr] at hEx
        dsimp only at hEx
        exact ⟨ewoPythLoadedChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPdaKey, ewoPercKey,
          acceptOracleCpi, post, inv, ewoPythLoadedBounds, ewoPythLoadedLive,
          by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel,
          hD, hTr, bne_iff_ne.mp hEx⟩

private theorem ewoSettlingBounds :
    AgaveTxBounds ewoSettlingChain ewoCrankMetas [] ewoCrankIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoCrankMetas, crankEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoSettlingLive : EwmaLive ewoSettlingChain ewoCrankMetas :=
  ewoCrankLive_of_chain ewoSettlingChain
    (fun a hA => by
      have hEq : ewoSettlingChain.accts ewoCfgKey =
          some (mkEwoPythCfgAcct STATE_SETTLING MODE_TERMINAL
            (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 500 110_000_000) := rfl
      rw [hEq] at hA
      cases hA
      decide)
    (fun a hA => by
      have hEq : ewoSettlingChain.accts ewoMktKey =
          some (mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 PREM_ZERO) := rfl
      rw [hEq] at hA
      cases hA
      decide)

private theorem ewoSettling_exec :
    (match ewmaDispatchWith ewoSettlingChain ewoPid ewoCrankMetas [] ewoCrankIx acceptOracleCpi with
    | .ok () post =>
      match post.cpiTrace with
      | [_] =>
        match (commitTx ewoSettlingChain ewoCrankMetas [] post).accts ewoCfgKey with
        | some a' =>
          (readEwma a'.data).settledPrice ==
            (readEwma (ewoSettlingChain.acctOrEmpty ewoCfgKey).data).settledPrice &&
          (readEwma a'.data).state == STATE_SETTLING
        | none => false
      | _ => false
    | .err _ _ => false) = true := by
  decide +kernel

/-- Concrete `STATE_SETTLING` loaded-market crank preserving `settledPrice` and `STATE_SETTLING`. -/
theorem ewmaCrankSettlingNV_proved : EwmaCrankSettlingNV := by
  have hEx := ewoSettling_exec
  cases hD : ewmaDispatchWith ewoSettlingChain ewoPid ewoCrankMetas [] ewoCrankIx acceptOracleCpi with
  | err _ _ =>
    rw [hD] at hEx
    cases hEx
  | ok u post =>
    cases u
    rw [hD] at hEx
    dsimp only at hEx
    cases hTr : post.cpiTrace with
    | nil =>
      rw [hTr] at hEx
      cases hEx
    | cons inv rest =>
      cases rest with
      | cons _ _ =>
        rw [hTr] at hEx
        cases hEx
      | nil =>
        rw [hTr] at hEx
        dsimp only at hEx
        cases hAc : (commitTx ewoSettlingChain ewoCrankMetas [] post).accts ewoCfgKey with
        | none =>
          rw [hAc] at hEx
          cases hEx
        | some a' =>
          rw [hAc] at hEx
          dsimp only at hEx
          simp only [Bool.and_eq_true, beq_iff_eq] at hEx
          obtain ⟨cfg, mkt, liveFeed, ewoPda, percProg, rest, inv', hMs, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, hPost⟩ :=
            ewmaCrankGuardAndBounds_proved ewoSettlingChain ewoPid ewoCrankMetas [] ewoCrankIx
              acceptOracleCpi post ewoSettlingBounds (by decide) rfl hD
          simp only [ewoCrankMetas, crankEwmaMetas, List.cons.injEq] at hMs
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
          obtain ⟨a'', hAc', hImm, _⟩ := hPost ewoSettlingLive
          rw [hAc] at hAc'
          cases hAc'
          exact ⟨ewoSettlingChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPdaKey, ewoPercKey,
            acceptOracleCpi, post, inv, a', ewoSettlingBounds, ewoSettlingLive,
            by decide +kernel, by decide +kernel, hD, hTr, hAc, hImm, hEx.1, hEx.2⟩

private theorem ewoAfterHoursBounds :
    AgaveTxBounds ewoAfterHoursChain ewoCrankMetas [] ewoCrankIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoCrankMetas, crankEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoAfterHoursLive : EwmaLive ewoAfterHoursChain ewoCrankMetas :=
  ewoCrankLive_of_chain ewoAfterHoursChain
    (fun a hA => by
      have hEq : ewoAfterHoursChain.accts ewoCfgKey =
          some (mkEwoPythCfgAcct STATE_LIVE MODE_AFTER_HOURS
            (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 500 0 100 100_000_000) := rfl
      rw [hEq] at hA
      cases hA
      decide)
    (fun a hA => by
      have hEq : ewoAfterHoursChain.accts ewoMktKey =
          some (mkEwoLoadedMarketAcct 100_000_000 100 1_000_000 (PREM_ZERO + 10_000)) := rfl
      rw [hEq] at hA
      cases hA
      decide)

private theorem ewoAfterHours_exec :
    (match ewmaDispatchWith ewoAfterHoursChain ewoPid ewoCrankMetas [] ewoCrankIx acceptOracleCpi with
    | .ok () post =>
      match post.cpiTrace with
      | [inv] =>
        post.readU64 (inv.dataPtr + 1) !=
          byteArrayReadU64 (ewoAfterHoursChain.acctOrEmpty ewoMktKey).data MktOff.markPrice.toNat
      | _ => false
    | .err _ _ => false) = true := by
  decide +kernel

/-- Concrete `MODE_AFTER_HOURS` stale Pyth V2 + nonzero `premiumEwma` drift NV witness. -/
theorem ewmaCrankAfterHoursNV_proved : EwmaCrankAfterHoursNV := by
  have hEx := ewoAfterHours_exec
  cases hD : ewmaDispatchWith ewoAfterHoursChain ewoPid ewoCrankMetas [] ewoCrankIx acceptOracleCpi with
  | err _ _ =>
    rw [hD] at hEx
    cases hEx
  | ok u post =>
    cases u
    rw [hD] at hEx
    dsimp only at hEx
    cases hTr : post.cpiTrace with
    | nil =>
      rw [hTr] at hEx
      cases hEx
    | cons inv rest =>
      cases rest with
      | cons _ _ =>
        rw [hTr] at hEx
        cases hEx
      | nil =>
        rw [hTr] at hEx
        dsimp only at hEx
        have hNotFresh : ¬ pythFreshOk (readPythV2 (ewoAfterHoursChain.acctOrEmpty ewoLiveKey).data)
            ewoAfterHoursChain.slot ewoAfterHoursChain.unixTimestamp
            (readEwma (ewoAfterHoursChain.acctOrEmpty ewoCfgKey).data).maxFeedAge := by
          intro hF
          rcases hF with ⟨_, _, hWin, _⟩
          rcases hWin with ⟨_, hAge⟩ | ⟨hFut, _⟩
          · exact absurd hAge (by decide +kernel)
          · exact absurd hFut (by decide +kernel)
        exact ⟨ewoAfterHoursChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPdaKey, ewoPercKey,
          acceptOracleCpi, post, inv, ewoAfterHoursBounds, ewoAfterHoursLive,
          by decide +kernel, by decide +kernel, by decide +kernel, hNotFresh,
          by decide +kernel, by decide +kernel, hD, hTr, bne_iff_ne.mp hEx⟩

private theorem ewoSettlePythBounds :
    AgaveTxBounds ewoSettlePythChain ewoSettleMetas [] ewoSettleIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoSettleMetas, triggerSettleMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoSettlePythLive : EwmaLive ewoSettlePythChain ewoSettleMetas := by
  intro k hW a hA
  simp only [ewoSettleMetas, triggerSettleMetas, metaIsWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.and_false, Bool.and_true, beq_iff_eq] at hW
  subst hW
  have hEq : ewoSettlePythChain.accts ewoCfgKey =
      some (mkEwoPythCfgAcct STATE_LIVE MODE_TERMINAL
        (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) 200 0) := rfl
  rw [hEq] at hA
  cases hA
  decide

private theorem ewoSettlePyth_ok :
    ewmaOk ewoSettlePythChain ewoPid ewoSettleMetas [] ewoSettleIx = true := by
  decide +kernel

private theorem ewoSettlePyth_post :
    (match (runEwma ewoSettlePythChain ewoPid ewoSettleMetas [] ewoSettleIx).accts ewoCfgKey with
    | some a' => (readEwma a'.data).state == STATE_SETTLING
    | none => false) = true := by
  decide +kernel

/-- Concrete `MODE_TERMINAL` Pyth V2 `expo = -8`, pinned `settleFeedId` `TriggerSettle` NV witness. -/
theorem ewmaTriggerSettlePythNV_proved : EwmaTriggerSettlePythNV := by
  obtain ⟨cfg, mkt, settleFeed, percProg, rest, a', hMs, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hAc, hImm, _, _, _, _, _, _, hCust, hPyth, _⟩ :=
    ewmaTriggerSettleMonotonicAndFrame_proved ewoSettlePythChain ewoPid ewoSettleMetas []
      ewoSettleIx ewoSettlePythBounds ewoSettlePythLive (by decide) rfl ewoSettlePyth_ok
  simp only [ewoSettleMetas, triggerSettleMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hMs
  have hP := ewoSettlePyth_post
  rw [hAc] at hP
  dsimp only at hP
  exact ⟨ewoSettlePythChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPercKey, a',
    ewoSettlePythBounds, ewoSettlePythLive, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ewoSettlePyth_ok, hAc, hImm, beq_iff_eq.mp hP⟩

end Percolator.Oracles.Proofs
