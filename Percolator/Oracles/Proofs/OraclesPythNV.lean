import Percolator.Oracles.Proofs.OracleAdapterCrankPost
import Percolator.Oracles.Abi.OracleAdapter

/-!
# Percolator.Oracles.Proofs.OraclesPythNV

Kernel-checked non-vacuity witnesses (`*NV`) for Pyth V2 `expo = -8`, pinned `feedId`,
loaded-market (`oiLong ≠ 0`, `fundingCfg ≠ 0`, `0 < cpiFundK`), and Hybrid After-Hours
328-byte fresh + carry-forward crank paths over REAL compiled `OracleAdapter.dispatch`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Svm.Decl
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit Percolator.Oracles.Abi

private abbrev oaPythFid : Pubkey := ⟨0xA1B2C3D4E5F60718, 0x1122334455667788, 1, 2⟩

private def mkPythV2FeedAcct (feedId : Pubkey) (rawPrice rawConf : UInt64) (rawExpo : UInt32)
    (pubTime postSlot : UInt64) (owner : Pubkey := oaFeedOwn) : ChainAcct :=
  let data := patchFieldList PythOff.minSize.toNat
    [ (0,                         u64ToLeBytes DISC_PYTH_V2)
    , (PythOff.verLevel.toNat,    [1])
    , (PythOff.feedId.toNat,      pubkeyToBytes feedId)
    , (PythOff.price.toNat,       u64ToLeBytes rawPrice)
    , (PythOff.conf.toNat,        u64ToLeBytes rawConf)
    , (PythOff.expo.toNat,        u32ToLeBytes rawExpo)
    , (PythOff.publishTime.toNat, u64ToLeBytes pubTime)
    , (PythOff.postedSlot.toNat,  u64ToLeBytes postSlot) ]
  ⟨oaFeedKey, owner, 1, data, false⟩

private def mkPythAdapterAcct (sz : Nat) (flags : UInt8) (maxAge maxConf fundBps alphaBps
    ewmaPrice lastValidSlot lastBaseId : UInt64) : ChainAcct :=
  let data := patchFieldList sz
    [ (AdpOff.magic.toNat,             u32ToLeBytes MAGIC_ADAPTER)
    , (AdpOff.pdaBump.toNat,           [252])
    , (AdpOff.feedType.toNat,          [FEED_PYTH_V2])
    , (AdpOff.flags.toNat,             [flags])
    , (AdpOff.percProg.toNat,          pubkeyToBytes oaPercKey)
    , (AdpOff.market.toNat,            pubkeyToBytes oaMktKey)
    , (AdpOff.feedAccount.toNat,       pubkeyToBytes oaFeedKey)
    , (AdpOff.maxFeedAge.toNat,        u64ToLeBytes maxAge)
    , (AdpOff.maxConfBps.toNat,        u64ToLeBytes maxConf)
    , (AdpOff.fundingBpsPerStep.toNat, u64ToLeBytes fundBps)
    , (AdpOff.feedOwner.toNat,         pubkeyToBytes oaFeedOwn)
    , (AdpOff.feedId.toNat,            pubkeyToBytes oaPythFid)
    , (AdpOff.ewmaAlphaBps.toNat,      u64ToLeBytes alphaBps)
    , (AdpOff.ewmaPrice.toNat,         u64ToLeBytes ewmaPrice)
    , (AdpOff.lastValidBaseSlot.toNat, u64ToLeBytes lastValidSlot)
    , (AdpOff.lastBaseId.toNat,        u64ToLeBytes lastBaseId) ]
  ⟨oaAdpKey, oaPid, 1, data, false⟩

private def mkLoadedMarketAcct (markPrice lastSlot maxMoveBps maxStaleness oiLong fundingCfg premium : UInt64) :
    ChainAcct :=
  let data := patchFieldList MktOff.size.toNat
    [ (MktOff.magic.toNat,          u32ToLeBytes MAGIC_MARKET)
    , (MktOff.status.toNat,         [STATUS_ACTIVE])
    , (MktOff.oracleAuth.toNat,     pubkeyToBytes oaOracPda)
    , (MktOff.markPrice.toNat,      u64ToLeBytes markPrice)
    , (MktOff.lastOracleSlot.toNat, u64ToLeBytes lastSlot)
    , (MktOff.maxMoveBps.toNat,     u64ToLeBytes maxMoveBps)
    , (MktOff.maxStaleness.toNat,   u64ToLeBytes maxStaleness)
    , (MktOff.oiLong.toNat,         u64ToLeBytes oiLong)
    , (MktOff.fundingCfg.toNat,     u64ToLeBytes fundingCfg)
    , (MktOff.premiumEwma.toNat,    u64ToLeBytes premium) ]
  ⟨oaMktKey, oaPercKey, 1, data, false⟩

private def oaPythLoadedChain : Chain :=
  { WitnessAuto.mkChain 72_040
      [ mkPythAdapterAcct AdpOff.size.toNat FLAG_PIN_FID 100 500 50 0 0 0 0
      , mkLoadedMarketAcct 100_000_000 40 500 200 1_000_000 ((1000 : UInt64) <<< 32) (PREM_ZERO + 1000)
      , mkPythV2FeedAcct oaPythFid 10_200_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_090 72_030
      , ⟨oaOracPda, Pubkey.zero, 1, ByteArray.empty, false⟩
      , ⟨oaPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := 1_700_000_100 }

private def oaHybridChain (curTs : UInt64) : Chain :=
  { WitnessAuto.mkChain 72_040
      [ mkPythAdapterAcct AdpOff.hybridSize.toNat (FLAG_PIN_FID ||| FLAG_HYBRID_AH)
          100 500 0 2000 100_000_000 72_000 1_700_000_050
      , mkLoadedMarketAcct 100_000_000 40 500 200 0 0 PREM_ZERO
      , mkPythV2FeedAcct oaPythFid 10_200_000_000 10_000_000 (0 - 8 : UInt32) 1_700_000_090 72_030
      , ⟨oaOracPda, Pubkey.zero, 1, ByteArray.empty, false⟩
      , ⟨oaPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ] with
    unixTimestamp := curTs }

private def oaHybridFreshChain : Chain := oaHybridChain 1_700_000_100
private def oaHybridCarryChain : Chain := oaHybridChain 1_700_000_300

private theorem oaCrankLive_of_chain (c : Chain)
    (hAdp : ∀ a, c.accts oaAdpKey = some a → a.lamports ≠ 0)
    (hMkt : ∀ a, c.accts oaMktKey = some a → a.lamports ≠ 0) :
    AdapterLive c oaCrankMetas := by
  intro k hW a hA
  simp only [oaCrankMetas, crankAdapterMetas, metaIsWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.and_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq] at hW
  rcases hW with rfl | rfl
  · exact hAdp a hA
  · exact hMkt a hA

private theorem oaPythLoadedBounds :
    AgaveTxBounds oaPythLoadedChain oaCrankMetas [] crankAdapterIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [oaCrankMetas, crankAdapterMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem oaPythLoadedLive : AdapterLive oaPythLoadedChain oaCrankMetas :=
  oaCrankLive_of_chain oaPythLoadedChain
    (fun a hA => by
      have hEq : oaPythLoadedChain.accts oaAdpKey =
          some (mkPythAdapterAcct AdpOff.size.toNat FLAG_PIN_FID 100 500 50 0 0 0 0) := rfl
      rw [hEq] at hA
      cases hA
      decide)
    (fun a hA => by
      have hEq : oaPythLoadedChain.accts oaMktKey =
          some (mkLoadedMarketAcct 100_000_000 40 500 200 1_000_000 ((1000 : UInt64) <<< 32) (PREM_ZERO + 1000)) := rfl
      rw [hEq] at hA
      cases hA
      decide)

private theorem oaPythLoaded_exec :
    (match adapterDispatchWith oaPythLoadedChain oaPid oaCrankMetas [] crankAdapterIx acceptOracleCpi with
    | .ok () post =>
      match post.cpiTrace with
      | [inv] =>
        post.readU64 (inv.dataPtr + 1) !=
          byteArrayReadU64 (oaPythLoadedChain.acctOrEmpty oaMktKey).data MktOff.markPrice.toNat &&
        decide (0 < post.readU64 (inv.dataPtr + 10))
      | _ => false
    | .err _ _ => false) = true := by
  decide +kernel

/-- Concrete Pyth V2 `expo = -8`, pinned `feedId`, loaded-market + nonzero funding NV witness. -/
theorem adapterCrankPythLoadedNV_proved : AdapterCrankPythLoadedNV := by
  have hEx := oaPythLoaded_exec
  cases hD : adapterDispatchWith oaPythLoadedChain oaPid oaCrankMetas [] crankAdapterIx acceptOracleCpi with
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
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hEx
        exact ⟨oaPythLoadedChain, oaPid, oaAdpKey, oaMktKey, oaFeedKey, oaOracPda, oaPercKey,
          acceptOracleCpi, post, inv, oaPythLoadedBounds, oaPythLoadedLive,
          by decide, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel,
          hD, hTr, hEx.1, hEx.2⟩

private theorem oaHybridFreshBounds :
    AgaveTxBounds oaHybridFreshChain oaCrankMetas [] crankAdapterIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [oaCrankMetas, crankAdapterMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem oaHybridCarryBounds :
    AgaveTxBounds oaHybridCarryChain oaCrankMetas [] crankAdapterIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [oaCrankMetas, crankAdapterMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem oaHybridLive (ts : UInt64) : AdapterLive (oaHybridChain ts) oaCrankMetas :=
  oaCrankLive_of_chain (oaHybridChain ts)
    (fun a hA => by
      have hEq : (oaHybridChain ts).accts oaAdpKey =
          some (mkPythAdapterAcct AdpOff.hybridSize.toNat (FLAG_PIN_FID ||| FLAG_HYBRID_AH)
            100 500 0 2000 100_000_000 72_000 1_700_000_050) := rfl
      rw [hEq] at hA
      cases hA
      decide)
    (fun a hA => by
      have hEq : (oaHybridChain ts).accts oaMktKey =
          some (mkLoadedMarketAcct 100_000_000 40 500 200 0 0 PREM_ZERO) := rfl
      rw [hEq] at hA
      cases hA
      decide)

private theorem oaHybridFresh_exec :
    (match adapterDispatchWith oaHybridFreshChain oaPid oaCrankMetas [] crankAdapterIx acceptOracleCpi with
    | .ok () post =>
      match (commitTx oaHybridFreshChain oaCrankMetas [] post).accts oaAdpKey with
      | some aF =>
        decide ((readAdapter (oaHybridFreshChain.acctOrEmpty oaAdpKey).data).lastBaseId <
          (readAdapter aF.data).lastBaseId)
      | none => false
    | .err _ _ => false) = true := by
  decide +kernel

private theorem oaHybridCarry_exec :
    (match adapterDispatchWith oaHybridCarryChain oaPid oaCrankMetas [] crankAdapterIx acceptOracleCpi with
    | .ok () post =>
      match (commitTx oaHybridCarryChain oaCrankMetas [] post).accts oaAdpKey with
      | some aC =>
        (readAdapter aC.data).lastBaseId ==
          (readAdapter (oaHybridCarryChain.acctOrEmpty oaAdpKey).data).lastBaseId
      | none => false
    | .err _ _ => false) = true := by
  decide +kernel

/-- Concrete Hybrid AH 328-byte Pyth V2 fresh-publication + stale carry-forward NV witness. -/
theorem adapterCrankHybridNV_proved : AdapterCrankHybridNV := by
  have hExF := oaHybridFresh_exec
  have hExC := oaHybridCarry_exec
  cases hDF : adapterDispatchWith oaHybridFreshChain oaPid oaCrankMetas [] crankAdapterIx acceptOracleCpi with
  | err _ _ =>
    rw [hDF] at hExF
    cases hExF
  | ok uF postF =>
    cases uF
    rw [hDF] at hExF
    dsimp only at hExF
    cases hAF : (commitTx oaHybridFreshChain oaCrankMetas [] postF).accts oaAdpKey with
    | none =>
      rw [hAF] at hExF
      cases hExF
    | some aF =>
      rw [hAF] at hExF
      dsimp only at hExF
      cases hDC : adapterDispatchWith oaHybridCarryChain oaPid oaCrankMetas [] crankAdapterIx acceptOracleCpi with
      | err _ _ =>
        rw [hDC] at hExC
        cases hExC
      | ok uC postC =>
        cases uC
        rw [hDC] at hExC
        dsimp only at hExC
        cases hAC : (commitTx oaHybridCarryChain oaCrankMetas [] postC).accts oaAdpKey with
        | none =>
          rw [hAC] at hExC
          cases hExC
        | some aC =>
          rw [hAC] at hExC
          dsimp only at hExC
          have hNotFresh : ¬ pythFreshOk (readPythV2 (oaHybridCarryChain.acctOrEmpty oaFeedKey).data)
              oaHybridCarryChain.slot oaHybridCarryChain.unixTimestamp
              (readAdapter (oaHybridCarryChain.acctOrEmpty oaAdpKey).data).maxFeedAge := by
            intro hF
            rcases hF with ⟨_, _, hWin, _⟩
            rcases hWin with ⟨_, hAge⟩ | ⟨hFut, _⟩
            · exact absurd hAge (by decide +kernel)
            · exact absurd hFut (by decide +kernel)
          exact ⟨oaHybridFreshChain, oaHybridCarryChain, oaPid, oaAdpKey, oaMktKey, oaFeedKey,
            oaOracPda, oaPercKey, acceptOracleCpi, postF, postC, aF, aC,
            oaHybridFreshBounds, oaHybridLive 1_700_000_100,
            oaHybridCarryBounds, oaHybridLive 1_700_000_300,
            by decide +kernel, by decide +kernel, hDF, hAF, of_decide_eq_true hExF,
            by decide +kernel, by decide +kernel, hNotFresh, hDC, hAC, beq_iff_eq.mp hExC⟩

end Percolator.Oracles.Proofs
