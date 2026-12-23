import Percolator.Verify.AbstractWinnerPayoutData
import LeanSVM.Verify.Hygiene

/-!
Concrete Stage A execution (`Op 6 Deposit -> Op 11 Open -> tick -> Op 4 UpdateOracle ->
Op 11 Close mode 2`) on `wChain` (`principal = 1000`, `qty = POS_SCALE`, `p0 = 1000 -> p1 = 1020`,
`openFee = 10`, `closeFee = 11`, `realisedPnL = 20`, `fW4.capital = 990`, `fW4[0].posPnl = 20`).
-/

namespace Percolator.Verify.AbstractWinnerPayoutStageA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedDepositStep Percolator.Verify.TypedDepositChain
open Percolator.Verify.TypedOracleChain Percolator.Verify.TypedTradeChainHelpers
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedTradeOpenChain
open Percolator.Verify.TypedTradeCloseStep Percolator.Verify.TypedTradeCloseChain
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.TypedWinnerPayoutBytes
open Percolator.Verify.TypedExactTrace Percolator.Verify.AbstractWinnerPayoutData

private theorem wOpenData :
    OpenMode0Data wD1Rec wMktRec { wPflRec wOwnerW 0 with capital := 1000 } (wPflRec wOwnerS 500)
      POS_SCALE 1 :=
  ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, by decide, by decide,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem wCloseData :
    CloseMode2Data (openedDex wD1Rec 10) wM3Rec
      (openedHdr { wPflRec wOwnerW 0 with capital := 1000 } 10 220 280) (wPflRec wOwnerC 500)
      (openedLeg wMktRec wMkt SIDE_LONG POS_SCALE 220 280 1) wMkt POS_SCALE 2 :=
  ⟨rfl, by decide, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by decide, by decide,
    ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide,
    by decide, ⟨rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private theorem wM2_oracle_facts :
    wM2Rec.magic = MAGIC_MARKET ∧ wM2Rec.status = STATUS_ACTIVE ∧ wM2Rec.oracleAuth = wOracle ∧
    wM2Rec.lastOracleSlot < 2 ∧ wM2Rec.markPrice < 1020 ∧ (1020 : UInt64) ≤ MAX_PRICE ∧
    (0 < wM2Rec.oiLong.toNat ∧ wM2Rec.oiLong = wM2Rec.rawBasisLong) ∧
    (0 < wM2Rec.oiShort.toNat ∧ wM2Rec.oiShort = wM2Rec.rawBasisShort) ∧ wM2Rec.fundingCfg = 0 ∧
    (let moveDen := if (2 : UInt64) == wM2Rec.lastOracleSlot + 1 && wM2Rec.maxMoveBps > 1
       then 2 * BPS_DEN else BPS_DEN
     wM2Rec.markPrice.toNat * wM2Rec.maxMoveBps.toNat / moveDen.toNat < 2 ^ 64 ∧
     (1020 - wM2Rec.markPrice).toNat ≤ wM2Rec.markPrice.toNat * wM2Rec.maxMoveBps.toNat / moveDen.toNat) ∧
    (let maxOi := if wM2Rec.oiLong > wM2Rec.oiShort then wM2Rec.oiLong else wM2Rec.oiShort
     (maxOi.toNat * 1020 + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat) ∧
    (let diff := 1020 - wM2Rec.markPrice
     diff.toNat * K_SCALE.toNat < 2 ^ 64 ∧ wM2Rec.kLong.toNat + diff.toNat * K_SCALE.toNat < 2 ^ 64 ∧
     diff.toNat * K_SCALE.toNat ≤ wM2Rec.kShort.toNat ∧
     wM2Rec.oiShort.toNat * (diff.toNat * K_SCALE.toNat) / wM2Rec.rawBasisShort.toNat < 2 ^ 64) := by
  decide

private abbrev WCtx :=
  CompiledTxStep wKeys.pid concreteTypedWorld.isOffCurve (fun k => k = concreteTypedWorld.vaultKey)
    concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)

abbrev StageAConcretePost (cClose : Chain) (d4 m4 fW4 fS2 tokW1 vlt1 : ChainAcct) : Prop :=
  StageATrace wKeys concreteTypedWorld.isOffCurve (fun k => k = concreteTypedWorld.vaultKey)
    concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
    1000 POS_SCALE 1000 1020 wChain cClose ∧ ChainDataBounded cClose ∧ cClose.slot = 2 ∧
  cClose.accts wKeys.dexKey = some d4 ∧ cClose.accts wKeys.mktKey = some m4 ∧
  cClose.accts wKeys.pflWKey = some fW4 ∧ cClose.accts wKeys.pflSKey = some fS2 ∧
  cClose.accts wKeys.tokWKey = some tokW1 ∧ cClose.accts wKeys.mintKey = some wMintAcct ∧
  cClose.accts wKeys.vaultKey = some vlt1 ∧ d4.owner = wKeys.pid ∧ m4.owner = wKeys.pid ∧
  fW4.owner = wKeys.pid ∧ fS2.owner = wKeys.pid ∧ tokW1.owner = splTokenProgId ∧
  vlt1.owner = splTokenProgId ∧ d4.data.size = Dex.size.toNat ∧ m4.data.size = Market.size.toNat ∧
  fW4.data.size = portfolioLayout.totalSize.toNat ∧ fS2.data.size = portfolioLayout.totalSize.toNat ∧
  tokW1.data.size = 165 ∧ vlt1.data.size = 165 ∧ Dex.readBytes d4.data = wD4Rec ∧
  Market.readBytes m4.data = wM4Rec ∧ PortfolioHeader.readBytes fW4.data = wHW4Rec ∧
  portfolioLayout.readSlotBytes fW4.data 0 = wLW4Rec ∧
  (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fW4.data j = zeroLeg) ∧
  PortfolioHeader.readBytes fS2.data = wHS2Rec ∧ portfolioLayout.readSlotBytes fS2.data 0 = wLS2Rec ∧
  tokW1.splAmount = 1000 ∧ vlt1.splAmount = 2000 ∧
  (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
    byteArrayRead tokW1.data off = byteArrayRead wTokWAcct.data off) ∧
  (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
    byteArrayRead vlt1.data off = byteArrayRead wVltAcct.data off)

theorem winner_concrete_stageA :
    ∃ cClose d4 m4 fW4 fS2 tokW1 vlt1, StageAConcretePost cClose d4 m4 fW4 fS2 tokW1 vlt1 := by
  have kn (i j : Nat) (hi : i < 13 := by decide) (hj : j < 13 := by decide)
      (hne : i ≠ j := by decide) := nodup_getElem_ne wDistinct (i := i) (j := j) hi hj hne
  obtain ⟨hD0, hM0, hFW0, hFS0, hFC0, hTok0, hMnt0, hVlt0⟩ := wChain_accts
  have hB1 : AgaveTxBounds wChain (depositMetas wKeys.dexKey wKeys.pflWKey wKeys.ownerWKey
      wKeys.tokWKey wKeys.mintKey wKeys.vaultKey wKeys.tokProgKey) [wKeys.ownerWKey] (depositIx 1000) :=
    agaveTxBounds_of_chainDataBounded wChain _ _ _ wCdb0 (by decide) (by decide)
  have hDist1 := nodup_of_map wDistinct (idxs := [⟨0, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩,
    ⟨9, by simp⟩, ⟨10, by simp⟩, ⟨11, by simp⟩, ⟨12, by simp⟩]) (by decide)
  have hDFit : wDexRec.vaultBalance.toNat + 1000 < 2 ^ 64 ∧ wDexRec.totalCapital.toNat + 1000 < 2 ^ 64 ∧
      (wPflRec wOwnerW 0).capital.toNat + 1000 < 2 ^ 64 := by decide
  obtain ⟨t1, hDisp1, hSt1, hFr1, d1, fW1, tokW1, vlt1, hd1, hfW1, htok1, hvlt1,
      od1, ofW1, otok1, ovlt1, sd1, sfW1, stok1, svlt1, rD1, rHW1, rLW1, aTok1, aVlt1, bTok1, bVlt1⟩ :=
    op6_depositCollateral_constructive wChain wKeys.pid wKeys.dexKey wKeys.pflWKey wKeys.ownerWKey
      wKeys.tokWKey wKeys.mintKey wKeys.vaultKey wKeys.tokProgKey wDexAcct wPflWAcct wTokWAcct
      wMintAcct wVltAcct 1000 hB1 hDist1 hD0 hFW0 hTok0 hMnt0 hVlt0 ⟨rfl, rfl⟩
      ⟨wSparse_size 136 _, wSparse_size 976 _⟩ ⟨wDex_read.symm ▸ rfl, wPflW_read.symm ▸ rfl⟩
      (wPflW_read.symm ▸ rfl) (wDex_read.symm ▸ hDFit.1) (wDex_read.symm ▸ hDFit.2.1)
      (wPflW_read.symm ▸ hDFit.2.2) wDepSpl
  let c1 := commitTx wChain (depositMetas wKeys.dexKey wKeys.pflWKey wKeys.ownerWKey
    wKeys.tokWKey wKeys.mintKey wKeys.vaultKey wKeys.tokProgKey) [wKeys.ownerWKey] t1
  have hStep1 : WCtx (depositMetas wKeys.dexKey wKeys.pflWKey wKeys.ownerWKey wKeys.tokWKey wKeys.mintKey
      wKeys.vaultKey wKeys.tokProgKey) [wKeys.ownerWKey] (depositIx 1000) IxOp.depositCollateral wChain c1 :=
    ⟨hSt1 _ _ _ _ _ wSigOf, hB1, by decide, depositIx_op 1000, ⟨t1, hDisp1, rfl⟩⟩
  have hc1 := cdb_update4 wCdb0 hD0 hFW0 hTok0 hVlt0 hd1 hfW1 htok1 hvlt1 sd1 sfW1 stok1 svlt1 hFr1
  have hSlot1 : c1.slot = 1 := commitTx_slot _ _ _ _
  have rD1' : Dex.readBytes d1.data = wD1Rec := rD1.trans (wDex_read.symm ▸ rfl)
  have rHW1' : PortfolioHeader.readBytes fW1.data = { wPflRec wOwnerW 0 with capital := 1000 } :=
    rHW1.trans (wPflW_read.symm ▸ rfl)
  have hm1 := (hFr1 wKeys.mktKey (kn 1 0) (kn 1 3) (kn 1 9) (kn 1 11)).trans hM0
  have hfS1 := (hFr1 wKeys.pflSKey (kn 5 0) (kn 5 3) (kn 5 9) (kn 5 11)).trans hFS0
  have hfC1 := (hFr1 wKeys.pflCKey (kn 7 0) (kn 7 3) (kn 7 9) (kn 7 11)).trans hFC0
  have hmnt1 := (hFr1 wKeys.mintKey (kn 10 0) (kn 10 3) (kn 10 9) (kn 10 11)).trans hMnt0
  have hPx0 : (Market.readBytes wMktAcct.data).markPrice = 1000 := wMkt_read.symm ▸ rfl
  have hB2 : AgaveTxBounds c1 (tradeMetas wKeys.dexKey wKeys.mktKey wKeys.pflWKey wKeys.ownerWKey
      wKeys.pflSKey wKeys.ownerSKey) [wKeys.ownerWKey, wKeys.ownerSKey]
      (tradeIx 0 POS_SCALE (Market.readBytes wMktAcct.data).markPrice) :=
    agaveTxBounds_of_chainDataBounded c1 _ _ _ hc1 (by decide) (by decide)
  have hDist2 := nodup_of_map wDistinct (idxs := [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨3, by simp⟩,
    ⟨4, by simp⟩, ⟨5, by simp⟩, ⟨6, by simp⟩]) (by decide)
  obtain ⟨t2, hDisp2, hSt2, hFr2, d2, m2, fW2, fS2, hd2, hm2, hfW2, hfS2,
      od2, om2, ofW2, ofS2, sd2, sm2, sfW2, sfS2, rD2, rM2, rHW2, rHS2, rLW2, rLS2, roW2, _⟩ :=
    op11_trade_open_constructive c1 wKeys.pid wKeys.dexKey wKeys.mktKey wKeys.pflWKey
      wKeys.ownerWKey wKeys.pflSKey wKeys.ownerSKey d1 wMktAcct fW1 wPflSAcct POS_SCALE hB2 hDist2
      hd1 hm1 hfW1 hfS1 ⟨od1, rfl, ofW1, rfl⟩
      ⟨sd1.trans (wSparse_size 136 _), wSparse_size 464 _, sfW1.trans (wSparse_size 976 _),
        wSparse_size 976 _⟩
      ⟨rD1'.symm ▸ rfl, wMkt_read.symm ▸ rfl, rHW1'.symm ▸ rfl, wPflS_read.symm ▸ rfl⟩
      ⟨wMkt_read.symm ▸ rfl, rHW1'.symm ▸ rfl, wPflS_read.symm ▸ rfl, rHW1'.symm ▸ rfl, wPflS_read.symm ▸ rfl⟩
      (wMkt_read.symm ▸ by decide)
      (fun j hj => (rLW1 j hj).trans (wPfl_flat concreteTypedWorld.dexKey wOwnerW 0 j hj))
      (wPfl_flat concreteTypedWorld.dexKey wOwnerS 500)
      (by rw [rD1', wMkt_read, rHW1', wPflS_read, hSlot1]
          exact wOpenData)
  let c2 := commitTx c1 (tradeMetas wKeys.dexKey wKeys.mktKey wKeys.pflWKey wKeys.ownerWKey
    wKeys.pflSKey wKeys.ownerSKey) [wKeys.ownerWKey, wKeys.ownerSKey] t2
  have hStep2 : WCtx (tradeMetas wKeys.dexKey wKeys.mktKey wKeys.pflWKey wKeys.ownerWKey wKeys.pflSKey wKeys.ownerSKey)
      [wKeys.ownerWKey, wKeys.ownerSKey] (tradeIx 0 POS_SCALE 1000) IxOp.trade c1 c2 :=
    ⟨hSt2 _ _ _ _ _ wSigOf wSigOf, hPx0 ▸ hB2, by decide, tradeIx_op 0 POS_SCALE 1000, ⟨t2, hPx0 ▸ hDisp2, rfl⟩⟩
  have hc2 := cdb_update4 hc1 hd1 hm1 hfW1 hfS1 hd2 hm2 hfW2 hfS2 sd2 sm2 sfW2 sfS2 hFr2
  let c2t : Chain := { c2 with slot := 2 }
  have hSlot2 : c2.slot = 1 := (commitTx_slot _ _ _ _).trans hSlot1
  have hTick : CompiledTickStep wKeys.pid concreteTypedWorld.isOffCurve (fun k => k = concreteTypedWorld.vaultKey)
      concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True) c2 c2t :=
    ⟨.tick (show c2.slot ≤ 2 from hSlot2.symm ▸ by decide) rfl, show c2.slot ≤ 2 from hSlot2.symm ▸ by decide, rfl⟩
  have hB3 : AgaveTxBounds c2t (updateOracleMetas wKeys.mktKey wKeys.oracleKey) [wKeys.oracleKey]
      (updateOracleIx 1020) :=
    agaveTxBounds_of_chainDataBounded c2t _ _ _ (cdb_tick hc2) (by decide) (by decide)
  have rM2' : Market.readBytes m2.data = wM2Rec := by
    rw [rM2, wMkt_read]
    decide
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12⟩ := wM2_oracle_facts
  obtain ⟨t3, hDisp3, hSt3, ⟨m3, hm3, om3, sm3, rM3⟩, hFr3⟩ :=
    op4_updateOracle_up_constructive c2t wKeys.pid wKeys.mktKey wKeys.oracleKey m2 1020 hB3
      (kn 1 2) hm2 om2 (sm2.trans (wSparse_size 464 _)) (rM2'.symm ▸ ho1) (rM2'.symm ▸ ho2)
      (rM2'.symm ▸ ho3) (rM2'.symm ▸ ho4) (rM2'.symm ▸ ho5) ho6 (rM2'.symm ▸ ho7)
      (rM2'.symm ▸ ho8) (rM2'.symm ▸ ho9) (rM2'.symm ▸ ho10) (rM2'.symm ▸ ho11) (rM2'.symm ▸ ho12)
  let c3 := commitTx c2t (updateOracleMetas wKeys.mktKey wKeys.oracleKey) [wKeys.oracleKey] t3
  have hStep3 : WCtx (updateOracleMetas wKeys.mktKey wKeys.oracleKey) [wKeys.oracleKey]
      (updateOracleIx 1020) IxOp.updateOracle c2t c3 :=
    ⟨hSt3 _ _ _ _ _ wSigOf, hB3, by decide, updateOracleIx_op 1020, ⟨t3, hDisp3, rfl⟩⟩
  have hc3 := cdb_update1 (cdb_tick hc2) hm2 hm3 sm3 hFr3
  have hSlot3 : c3.slot = 2 := commitTx_slot _ _ _ _
  have rM3' : Market.readBytes m3.data = wM3Rec := rM3.trans (congrArg (fun m => { m with
    kLong := m.kLong + (1020 - m.markPrice) * K_SCALE, kShort := m.kShort - (1020 - m.markPrice) * K_SCALE
    markPrice := 1020, lastOracleSlot := 2 }) rM2')
  have rD2' : Dex.readBytes d2.data = openedDex wD1Rec 10 := by
    rw [rD2, rD1', wMkt_read]
    decide
  have rHW2' : PortfolioHeader.readBytes fW2.data =
      openedHdr { wPflRec wOwnerW 0 with capital := 1000 } 10 220 280 := by
    rw [rHW2, rHW1', wMkt_read]
    decide
  have rLW2' : portfolioLayout.readSlotBytes fW2.data 0 = openedLeg wMktRec wMkt SIDE_LONG POS_SCALE 220 280 1 := by
    rw [rLW2, wMkt_read, hSlot1]
    decide
  have hd3 := (hFr3 wKeys.dexKey (kn 0 1)).trans hd2
  have hfW3 := (hFr3 wKeys.pflWKey (kn 3 1)).trans hfW2
  have hfS3 := (hFr3 wKeys.pflSKey (kn 5 1)).trans hfS2
  have hfC3 := (hFr3 wKeys.pflCKey (kn 7 1)).trans
    ((hFr2 wKeys.pflCKey (kn 7 0) (kn 7 1) (kn 7 3) (kn 7 5)).trans hfC1)
  have htok3 := (hFr3 wKeys.tokWKey (kn 9 1)).trans
    ((hFr2 wKeys.tokWKey (kn 9 0) (kn 9 1) (kn 9 3) (kn 9 5)).trans htok1)
  have hmnt3 := (hFr3 wKeys.mintKey (kn 10 1)).trans
    ((hFr2 wKeys.mintKey (kn 10 0) (kn 10 1) (kn 10 3) (kn 10 5)).trans hmnt1)
  have hvlt3 := (hFr3 wKeys.vaultKey (kn 11 1)).trans
    ((hFr2 wKeys.vaultKey (kn 11 0) (kn 11 1) (kn 11 3) (kn 11 5)).trans hvlt1)
  have hPx3 : (Market.readBytes m3.data).markPrice = 1020 := rM3'.symm ▸ rfl
  have hDist4 := nodup_of_map wDistinct (idxs := [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨3, by simp⟩,
    ⟨4, by simp⟩, ⟨7, by simp⟩, ⟨8, by simp⟩]) (by decide)
  have hB4 : AgaveTxBounds c3 (tradeMetas wKeys.dexKey wKeys.mktKey wKeys.pflWKey wKeys.ownerWKey
      wKeys.pflCKey wKeys.ownerCKey) [wKeys.ownerWKey, wKeys.ownerCKey]
      (tradeIx 2 POS_SCALE (Market.readBytes m3.data).markPrice) :=
    agaveTxBounds_of_chainDataBounded c3 _ _ _ hc3 (by decide) ((tradeIx_size 2 POS_SCALE _).symm ▸ by decide)
  obtain ⟨t4, hDisp4, hSt4, hFr4, d4, m4, fW4, fC4, hd4, hm4, hfW4, hfC4,
      od4, om4, ofW4, _, sd4, sm4, sfW4, sfC4, rD4, rM4, rHW4, _, rLW4, _, roW4, _⟩ :=
    op11_trade_close_long_handoff_constructive c3 wKeys.pid wKeys.dexKey wKeys.mktKey wKeys.pflWKey
      wKeys.ownerWKey wKeys.pflCKey wKeys.ownerCKey d2 m3 fW2 wPflCAcct POS_SCALE hB4 hDist4
      hd3 hm3 hfW3 hfC3 ⟨od2, om3, ofW2, rfl⟩
      ⟨sd2.trans (sd1.trans (wSparse_size 136 _)), sm3.trans (sm2.trans (wSparse_size 464 _)),
        sfW2.trans (sfW1.trans (wSparse_size 976 _)), wSparse_size 976 _⟩
      ⟨rD2'.symm ▸ rfl, rM3'.symm ▸ rfl, rHW2'.symm ▸ rfl, wPflC_read.symm ▸ rfl⟩
      ⟨rM3'.symm ▸ rfl, rHW2'.symm ▸ rfl, wPflC_read.symm ▸ rfl, rHW2'.symm ▸ rfl, wPflC_read.symm ▸ rfl⟩
      (rM3'.symm ▸ by decide) roW2 (wPfl_flat concreteTypedWorld.dexKey wOwnerC 500)
      (by rw [rD2', rM3', rHW2', rLW2', wPflC_read, hSlot3]
          exact wCloseData)
  let cClose := commitTx c3 (tradeMetas wKeys.dexKey wKeys.mktKey wKeys.pflWKey wKeys.ownerWKey
    wKeys.pflCKey wKeys.ownerCKey) [wKeys.ownerWKey, wKeys.ownerCKey] t4
  have hStep4 : WCtx (tradeMetas wKeys.dexKey wKeys.mktKey wKeys.pflWKey wKeys.ownerWKey wKeys.pflCKey wKeys.ownerCKey)
      [wKeys.ownerWKey, wKeys.ownerCKey] (tradeIx 2 POS_SCALE 1020) IxOp.trade c3 cClose :=
    ⟨hSt4 _ _ _ _ _ wSigOf wSigOf, hPx3 ▸ hB4, by decide, tradeIx_op 2 POS_SCALE 1020, ⟨t4, hPx3 ▸ hDisp4, rfl⟩⟩
  have rD4' : Dex.readBytes d4.data = wD4Rec := by
    rw [rD4, rD2', rM3']
    decide
  have rM4' : Market.readBytes m4.data = wM4Rec := by
    rw [rM4, rM3', rLW2']
    decide
  have rHW4' : PortfolioHeader.readBytes fW4.data = wHW4Rec := by
    rw [rHW4, rHW2', rLW2']
    decide
  have rLW4' : portfolioLayout.readSlotBytes fW4.data 0 = wLW4Rec := by
    rw [rLW4, rM3', rLW2', hSlot3]
    decide
  have rHS2' : PortfolioHeader.readBytes fS2.data = wHS2Rec := by
    rw [rHS2, wPflS_read, wMkt_read]
    decide
  have rLS2' : portfolioLayout.readSlotBytes fS2.data 0 = wLS2Rec := by
    rw [rLS2, wMkt_read, hSlot1]
    decide
  exact ⟨cClose, d4, m4, fW4, fS2, tokW1, vlt1, ⟨c3, ⟨c1, c2, c2t, hStep1, hStep2, hTick, hStep3⟩, hStep4⟩,
    cdb_update4 hc3 hd3 hm3 hfW3 hfC3 hd4 hm4 hfW4 hfC4 sd4 sm4 sfW4 sfC4 hFr4,
    (commitTx_slot _ _ _ _).trans hSlot3, hd4, hm4, hfW4,
    (hFr4 wKeys.pflSKey (kn 5 0) (kn 5 1) (kn 5 3) (kn 5 7)).trans hfS3,
    (hFr4 wKeys.tokWKey (kn 9 0) (kn 9 1) (kn 9 3) (kn 9 7)).trans htok3,
    (hFr4 wKeys.mintKey (kn 10 0) (kn 10 1) (kn 10 3) (kn 10 7)).trans hmnt3,
    (hFr4 wKeys.vaultKey (kn 11 0) (kn 11 1) (kn 11 3) (kn 11 7)).trans hvlt3,
    od4, om4, ofW4, ofS2, otok1, ovlt1,
    sd4.trans (sd2.trans (sd1.trans (wSparse_size 136 _))), sm4.trans (sm3.trans (sm2.trans (wSparse_size 464 _))),
    sfW4.trans (sfW2.trans (sfW1.trans (wSparse_size 976 _))), sfS2.trans (wSparse_size 976 _),
    stok1.trans (wSparse_size 165 _), svlt1.trans (wSparse_size 165 _), rD4', rM4', rHW4', rLW4', roW4, rHS2',
    rLS2', aTok1.trans (wTokW_spl.symm ▸ rfl), aVlt1.trans (wVlt_spl.symm ▸ rfl), bTok1, bVlt1⟩

end Percolator.Verify.AbstractWinnerPayoutStageA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerPayoutStageA."
