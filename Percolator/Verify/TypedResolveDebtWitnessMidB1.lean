import Percolator.Verify.TypedResolveDebtWitnessMidA
/-! Setup Chain `c1 → c4` (`InitDex`, `CreateMarket`, `DepositInsurance 2000`, `InitPortfolio wPflW`). -/
namespace Percolator.Verify.TypedResolveDebtWitnessMidB1
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTrace
open Percolator.Verify.TypedResolveDebtWitnessFixture Percolator.Verify.TypedResolveDebtWitnessInit
open Percolator.Verify.TypedResolveDebtWitnessDepInsA Percolator.Verify.TypedResolveDebtWitnessDepIns
open Percolator.Verify.TypedResolveDebtWitnessMktPfl Percolator.Verify.TypedResolveDebtWitnessPfl
open Percolator.Verify.TypedDepositStep Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedResolveDebtWitnessMidA
theorem mkTok_wIns :
    let d := mkTokData wInsAuth 5000
    d.size = 165 ∧ byteArrayRead d 108 = 1 ∧ byteArrayReadPubkey d 0 = wMint ∧
    byteArrayReadU32 d 109 = 0 ∧ byteArrayReadPubkey d 32 = wInsAuth ∧
    byteArrayReadU32 d 72 = 0 ∧ byteArrayReadU64 d 64 = 5000 := by decide +kernel
theorem zeros_u32_zero (n : Nat) : byteArrayReadU32 (zeros n) 0 = 0 := by
  have hb (i : Nat) : byteArrayRead (zeros n) i = 0 := by
    unfold byteArrayRead zeros
    split
    · exact Array.getElem_replicate _
    · rfl
  unfold byteArrayReadU32
  simp only [hb]
  rfl
def wCreateMktIx : ByteArray :=
  ByteArray.mk #[2] ++ encU64 1000 ++ encU64 7200 ++ encU64 6200 ++ encU64 0 ++ encU64 0 ++
    encU64 1000 ++ encU64 10_000_000 ++ encU64 0 ++ encU64 100 ++ encU64 1 ++ zeros 32 ++
    encU64 0 ++ encU16 5000
theorem mkMint_facts :
    mkMintData.size = 82 ∧ byteArrayRead mkMintData 45 = 1 ∧ byteArrayRead mkMintData 44 = 0 := by decide +kernel
private theorem noPfl_of_dex_vlt_mkt {c : Chain} {d m v : ChainAcct}
    (hd : c.accts wDex = some d) (hm : c.accts wMkt = some m) (hv : c.accts wVlt = some v)
    (hdm : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (hmm : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (hvo : v.owner = splTokenProgId)
    (hNo0 : ∀ k a, k ≠ wDex → k ≠ wMkt → k ≠ wVlt → c.accts k = some a → ¬ IsPflAcct wPid a) :
    ∀ k a, c.accts k = some a → ¬ IsPflAcct wPid a := by
  intro k a ha hp
  by_cases h1 : k = wDex
  · subst h1
    rw [hd] at ha
    cases ha
    exact (by decide : MAGIC_DEX ≠ MAGIC_PORTFOLIO) (hdm.symm.trans hp.2.2)
  · by_cases h2 : k = wMkt
    · subst h2
      rw [hm] at ha
      cases ha
      exact (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO) (hmm.symm.trans hp.2.2)
    · by_cases h3 : k = wVlt
      · subst h3
        rw [hv] at ha
        cases ha
        exact (by decide : splTokenProgId ≠ wPid) (hvo.symm.trans hp.1)
      · exact hNo0 k a h1 h2 h3 ha hp

/-- Post-`c4` state summary (after `InitDex`, `CreateMarket`, `DepositInsurance 2000`, `InitPortfolio wPflW`). -/
structure SetupC4 (c : Chain) : Prop where
  slot : c.slot = 1
  db : NonPayerBounded c
  dex : ∃ d, c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size = Dex.size.toNat ∧
    (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Dex.readBytes d.data).decimals = 0 ∧
    (Dex.readBytes d.data).quoteMint = wMint ∧ (Dex.readBytes d.data).vaultPda = wVlt ∧
    (Dex.readBytes d.data).vaultBalance = 2000 ∧ (Dex.readBytes d.data).totalCapital = 0 ∧
    (Dex.readBytes d.data).totalInsurance = 2000 ∧ (Dex.readBytes d.data).totalResidual = 0 ∧
    (Dex.readBytes d.data).totalRewards = 0 ∧ (Dex.readBytes d.data).totalBuffer = 0
  mkt : ∃ m, c.accts wMkt = some m ∧ m.owner = wPid ∧ m.data.size = Market.size.toNat ∧
    Market.readBytes m.data = { wMktInit with insurance := 2000 }
  pflW : ∃ fW, c.accts wPflW = some fW ∧ fW.owner = wPid ∧ fW.data.size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes fW.data =
      { zeroPflHdr with magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerW } ∧
    ∀ j, j < 8 → portfolioLayout.readSlotBytes fW.data j = zeroLeg
  vlt : ∃ v, c.accts wVlt = some v ∧ v.owner = splTokenProgId ∧ v.data.size = 165 ∧
    v.splMint = wMint ∧ v.splOwner = wVlt ∧ v.splAmount = 2000 ∧
    v.splState = 1 ∧ v.splDelegateOpt = 0 ∧ byteArrayReadU32 v.data 109 = 0
  onlyPfl : ∀ pk pA, c.accts pk = some pA → IsPflAcct wPid pA → pk = wPflW
  onlyMkt : ∀ mk mA, c.accts mk = some mA → IsMktAcct wPid mA → mk = wMkt
  clean : ∀ k, k ≠ wDex → k ≠ wVlt → k ≠ wPayer → k ≠ wMkt → k ≠ wPflW →
    k ≠ wTokIns → c.accts k = wC0.accts k

theorem wSetup_to_c4 :
    ∃ c1 c4 log4,
      InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧
      DebtChainTrace wW log4 c1 c4 ∧
      (∀ r ∈ log4, AllActiveNoSatLoss wPid r.pre) ∧
      traceUncoveredDebt log4 wMkt = 0 ∧
      SetupC4 c4 := by
  obtain ⟨t0, hInit, hGen1, hInv1, hSlot1, ⟨d1, v1, hd1, hv1, hd1O, hd1S, hd1M, hd1Dec,
      hv1O, hv1S, hv1M, hv1Own, hv1A, hv1St, hv1Del, hv1NN⟩, hCl1⟩ := wInitDex_step
  let c1 := commitTx wC0 initMetas [wPayer] t0
  have hd1Or : c1.acctOrEmpty wDex = d1 := by rw [Chain.acctOrEmpty, hd1]
  have hd1QM : (Dex.readBytes d1.data).quoteMint = wMint := hd1Or ▸ hGen1.quoteMint
  have hd1NM : (Dex.readBytes d1.data).nextMarketId = 1 := hd1Or ▸ hGen1.nextMarketId
  have hd1VB : (Dex.readBytes d1.data).vaultBalance = 0 := hd1Or ▸ hGen1.vaultBalance
  have hd1TC : (Dex.readBytes d1.data).totalCapital = 0 := hd1Or ▸ hGen1.capital
  have hd1TI : (Dex.readBytes d1.data).totalInsurance = 0 := hd1Or ▸ hGen1.insurance
  have hd1TR : (Dex.readBytes d1.data).totalResidual = 0 := hd1Or ▸ hGen1.residual
  have hd1TW : (Dex.readBytes d1.data).totalRewards = 0 := hd1Or ▸ hGen1.rewards
  have hd1TB : (Dex.readBytes d1.data).totalBuffer = 0 := hd1Or ▸ hGen1.buffer
  have hd1VP : (Dex.readBytes d1.data).vaultPda = wVlt := by
    obtain ⟨d1', _, hd1', _, hd1VP', -⟩ := hInv1
    rw [hd1] at hd1'
    cases hd1'
    exact hd1VP'
  have hDb1 : NonPayerBounded c1 := npb_step wC0_nonPayerBounded (ks := [wDex, wPayer, wVlt])
    (fun k hk => hCl1 k (by simp_all) (by simp_all) (by simp_all)) (fun k a hk hnp ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hd1] at ha
        cases ha
        rw [hd1S]
        decide
      · exact absurd rfl hnp
      · rw [hv1] at ha
        cases ha
        rw [hv1S]
        decide)
  have hM1 : c1.accts wMkt = some ⟨wMkt, wPid, 1, zeros Market.size.toNat, false⟩ :=
    (hCl1 wMkt (by decide) (by decide) (by decide)).trans wC0_acct_mkt
  have hB2 : AgaveTxBounds c1 (cmMetas wDex wMkt wMint wOracle) [] wCreateMktIx :=
    wBounds hDb1 (by decide) (by decide) (by decide +kernel)
  have hRoom1 : (Dex.readBytes d1.data).nextMarketId.toNat + 1 < 2 ^ 64 := hd1NM ▸ (by decide)
  have hParams : MarketParamsOk 1000 7200 6200 0 1000 10_000_000 100 1 := by
    unfold MarketParamsOk
    decide
  obtain ⟨t2, hDisp2, ⟨d2, m2, hd2, hm2, hd2O, hd2S, hm2O, hm2S, hd2R, hm2R⟩, hCl2⟩ :=
    op2_createMarket_front_constructive c1 wPid wDex wMkt wMint wOracle d1 _
      (by decide) hd1 hM1 hd1O rfl hd1S Array.size_replicate hd1M (zeros_u32_zero _) (by decide) hd1QM hRoom1
      wCreateMktIx (by decide +kernel) (by decide +kernel) 1000 7200 6200 0 1000 10_000_000 100 1 5000 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hParams hB2
  let c2 := commitTx c1 (cmMetas wDex wMkt wMint wOracle) [] t2
  have hT2 := wStep_append (.refl c1) rfl rfl
    (wLiveStep (o := .createMarket) hB2 (by decide +kernel) (by decide +kernel)
      (fun _ h => by cases h) (fun h => by cases h) hDisp2)
    (fun _ h => by cases h) (noSat_of_noPfl hGen1.noPortfolio) rfl rfl
  have hm2Eq : Market.readBytes m2.data = wMktInit := by
    rw [hm2R, hd1NM, hSlot1]
    rfl
  have hd2M : (Dex.readBytes d2.data).magic = MAGIC_DEX := hd2R ▸ hd1M
  have hd2Dec : (Dex.readBytes d2.data).decimals = 0 := hd2R ▸ hd1Dec
  have hd2QM : (Dex.readBytes d2.data).quoteMint = wMint := hd2R ▸ hd1QM
  have hd2VP : (Dex.readBytes d2.data).vaultPda = wVlt := hd2R ▸ hd1VP
  have hDb2 : NonPayerBounded c2 := npb_step hDb1 (ks := [wDex, wMkt])
    (fun k hk => hCl2 k (by simp_all) (by simp_all)) (fun k a hk _ ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rw [hd2] at ha
        cases ha
        rw [hd2S]
        decide
      · rw [hm2] at ha
        cases ha
        rw [hm2S]
        decide)
  have hNoPfl2 : ∀ k a, c2.accts k = some a → ¬ IsPflAcct wPid a :=
    noPfl_of_dex_vlt_mkt hd2 hm2 ((hCl2 wVlt (by decide) (by decide)).trans hv1)
      hd2M (hm2Eq ▸ rfl) hv1O (fun k a h1 h2 _ ha => hGen1.noPortfolio k a ((hCl2 k h1 h2).symm.trans ha))
  have hV2 : c2.accts wVlt = some v1 := (hCl2 wVlt (by decide) (by decide)).trans hv1
  let mntA : ChainAcct := ⟨wMint, splTokenProgId, 1, mkMintData, false⟩
  let srcA : ChainAcct := ⟨wTokIns, splTokenProgId, 1, mkTokData wInsAuth 5000, false⟩
  have hMnt2 : c2.accts wMint = some mntA :=
    (hCl2 wMint (by decide) (by decide)).trans ((hCl1 wMint (by decide) (by decide) (by decide)).trans wC0_acct_mint)
  have hSrc2 : c2.accts wTokIns = some srcA :=
    (hCl2 wTokIns (by decide) (by decide)).trans
      ((hCl1 wTokIns (by decide) (by decide) (by decide)).trans wC0_acct_tokIns)
  have hB3 : AgaveTxBounds c2 (depositMetas wDex wMkt wInsAuth wTokIns wMint wVlt splTokenProgId)
      [wInsAuth] (depInsIxOf 2000) := wBounds hDb2 (by decide) (by decide) (by decide)
  have hSpl3 : DepositSplFacts wDex wMint wVlt splTokenProgId wInsAuth d2 srcA mntA v1 2000 :=
    ⟨by decide, rfl, hd2QM, hd2VP, ⟨hv1O, rfl, rfl⟩, ⟨hv1S, mkMint_facts.1, mkTok_wIns.1⟩,
      mkMint_facts.2.1, mkMint_facts.2.2.trans hd2Dec.symm, mkTok_wIns.2.1, hv1St, mkTok_wIns.2.2.1, hv1M,
      mkTok_wIns.2.2.2.1, hv1NN, mkTok_wIns.2.2.2.2.1,
      Or.inl (mkTok_wIns.2.2.2.2.2.1 ▸ (by decide : (0 : UInt32) ≠ 1)),
      by change (2000 : Nat) ≤ (byteArrayReadU64 (mkTokData wInsAuth 5000) 64).toNat
         rw [mkTok_wIns.2.2.2.2.2.2]
         decide,
      hv1A ▸ (by decide : (0 : UInt64).toNat + (2000 : UInt64).toNat < 2 ^ 64)⟩
  obtain ⟨t3, hDisp3, hCl3, d3, m3, s3, v3, hd3, hm3, hs3, hv3, hd3O, hm3O, hs3O, hv3O,
      hd3S, hm3S, hs3S, hv3S, hd3R, hm3R, _, hv3A, _, hv3Eq⟩ :=
    op8_depositInsurance_constructive c2 wPid wDex wMkt wInsAuth wTokIns wMint wVlt splTokenProgId
      d2 m2 srcA mntA v1 2000 hB3 (by decide) hd2 hm2 hSrc2 hMnt2 hV2 ⟨hd2O, hm2O⟩ ⟨hd2S, hm2S⟩
      ⟨hd2M, hm2Eq ▸ rfl⟩ (hm2Eq ▸ rfl) (hm2Eq ▸ rfl)
      (hm2Eq ▸ (by decide : (0 : UInt64).toNat + (2000 : UInt64).toNat < 2 ^ 64))
      (by rw [hd2R, hd1TI]
          decide)
      (by rw [hd2R, hd1VB]
          decide) hSpl3
  let c3 := commitTx c2 (depositMetas wDex wMkt wInsAuth wTokIns wMint wVlt splTokenProgId) [wInsAuth] t3
  have hT3 := wStep_append hT2.1 rfl rfl
    (wLiveStep (o := .depositInsurance) hB3 (by decide) (by decide) (by decide) (fun h => by cases h) hDisp3)
    hT2.2.1 (noSat_of_noPfl hNoPfl2) hT2.2.2 rfl
  have hDb3 : NonPayerBounded c3 := npb_step hDb2 (ks := [wDex, wMkt, wTokIns, wVlt])
    (fun k hk => hCl3 k (by simp_all) (by simp_all) (by simp_all) (by simp_all)) (fun k a hk _ ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · rw [hd3] at ha
        cases ha
        exact (hd3S.trans hd2S) ▸ (by decide)
      · rw [hm3] at ha
        cases ha
        exact (hm3S.trans hm2S) ▸ (by decide)
      · rw [hs3] at ha
        cases ha
        exact (hs3S.trans mkTok_wIns.1) ▸ (by decide)
      · rw [hv3] at ha
        cases ha
        exact (hv3S.trans hv1S) ▸ (by decide))
  have hv3P := splNonAmt_pres hv3Eq
  have hd3M : (Dex.readBytes d3.data).magic = MAGIC_DEX := hd3R ▸ hd2M
  have hNoPfl3 : ∀ k a, c3.accts k = some a → ¬ IsPflAcct wPid a :=
    noPfl_of_dex_vlt_mkt hd3 hm3 hv3 hd3M (hm3R ▸ hm2Eq ▸ rfl) (hv3O.trans hv1O)
      (fun k a h1 h2 h3 ha hp => by
        by_cases h4 : k = wTokIns
        · subst h4
          rw [hs3] at ha
          cases ha
          exact (by decide : splTokenProgId ≠ wPid) (hs3O.symm.trans hp.1)
        · exact hNoPfl2 k a ((hCl3 k h1 h2 h4 h3).symm.trans ha) hp)
  have hFW3 : c3.accts wPflW = some ⟨wPflW, wPid, 1, zeros PflOff.size.toNat, false⟩ :=
    (hCl3 wPflW (by decide) (by decide) (by decide) (by decide)).trans
      ((hCl2 wPflW (by decide) (by decide)).trans
        ((hCl1 wPflW (by decide) (by decide) (by decide)).trans wC0_acct_pflW))
  have hB4 : AgaveTxBounds c3 (initPflMetasOf wDex wPflW wOwnerW) [wOwnerW] initPflIxOf :=
    wBounds hDb3 (by decide) (by decide) (by decide)
  obtain ⟨t4, hDisp4, ⟨fW4, hfW4, hfW4O, hfW4S, hfW4H, hfW4L⟩, hCl4⟩ :=
    op5_initPortfolio_constructive c3 wPid wDex wPflW wOwnerW d3 _ (by decide) hd3 hFW3
      hd3O rfl (hd3S.trans hd2S) Array.size_replicate hd3M (zeros_u32_zero _) (by decide) hB4
  let c4 := commitTx c3 (initPflMetasOf wDex wPflW wOwnerW) [wOwnerW] t4
  have hT4 := wStep_append hT3.1 rfl rfl
    (wLiveStep (o := .initPortfolio) hB4 (by decide) (by decide) (by decide) (fun h => by cases h) hDisp4)
    hT3.2.1 (noSat_of_noPfl hNoPfl3) hT3.2.2 rfl
  have hDb4 : NonPayerBounded c4 := npb_step hDb3 (ks := [wPflW])
    (fun k hk => hCl4 k (by simp_all)) (fun k a hk _ ha => by
      simp at hk
      subst hk
      rw [hfW4] at ha
      cases ha
      rw [hfW4S]
      decide)
  have hd3VB : (Dex.readBytes d3.data).vaultBalance = 2000 := by
    rw [hd3R, hd2R, hd1VB]
    rfl
  have hd3TI : (Dex.readBytes d3.data).totalInsurance = 2000 := by
    rw [hd3R, hd2R, hd1TI]
    rfl
  have hm3Eq : Market.readBytes m3.data = { wMktInit with insurance := 2000 } := by
    rw [hm3R, hm2Eq]
    rfl
  have hv3Amt : v3.splAmount = 2000 := by
    rw [hv3A, hv1A]
    rfl
  refine ⟨c1, c4, _, hInit, hT4.1, hT4.2.1, hT4.2.2, ⟨hSlot1, hDb4,
    ⟨d3, (hCl4 wDex (by decide)).trans hd3, hd3O, hd3S.trans hd2S, hd3M, hd3R ▸ hd2Dec, hd3R ▸ hd2QM,
      hd3R ▸ hd2VP, hd3VB, hd3R ▸ hd2R ▸ hd1TC, hd3TI, hd3R ▸ hd2R ▸ hd1TR, hd3R ▸ hd2R ▸ hd1TW, hd3R ▸ hd2R ▸ hd1TB⟩,
    ⟨m3, (hCl4 wMkt (by decide)).trans hm3, hm3O, hm3S.trans hm2S, hm3Eq⟩,
    ⟨fW4, hfW4, hfW4O, hfW4S, hfW4H, hfW4L⟩,
    ⟨v3, (hCl4 wVlt (by decide)).trans hv3, hv3O.trans hv1O, hv3S.trans hv1S,
      hv3P.1.trans hv1M, hv3P.2.1.trans hv1Own, hv3Amt,
      hv3P.2.2.1.trans hv1St, hv3P.2.2.2.2.trans hv1Del, hv3P.2.2.2.1.trans hv1NN⟩,
    fun pk pA ha hp => if hW : pk = wPflW then hW else absurd hp (hNoPfl3 pk pA ((hCl4 pk hW).symm.trans ha)),
    fun mk mA ha hm => by
      by_cases hM : mk = wMkt
      · exact hM
      · by_cases hW : mk = wPflW
        · subst hW
          rw [hfW4] at ha
          cases ha
          exact absurd ((congrArg PortfolioHeader.magic hfW4H).symm.trans hm.2.2) (by decide)
        · have ha3 := (hCl4 mk hW).symm.trans ha
          by_cases hD : mk = wDex
          · subst hD
            rw [hd3] at ha3
            cases ha3
            exact absurd (hd3M.symm.trans hm.2.2) (by decide)
          · by_cases hV : mk = wVlt
            · subst hV
              rw [hv3] at ha3
              cases ha3
              exact absurd ((hv3O.trans hv1O).symm.trans hm.1) (by decide)
            · by_cases hTI : mk = wTokIns
              · subst hTI
                rw [hs3] at ha3
                cases ha3
                exact absurd (hs3O.symm.trans hm.1) (by decide)
              · exact absurd hm (hGen1.noMarket mk mA ((hCl2 mk hD hM).symm.trans
                  ((hCl3 mk hD hM hTI hV).symm.trans ha3)))
    , fun k hD hV hP hM hW hI =>
      (hCl4 k hW).trans ((hCl3 k hD hM hI hV).trans ((hCl2 k hD hM).trans (hCl1 k hD hP hV)))⟩⟩
#print axioms wSetup_to_c4
end Percolator.Verify.TypedResolveDebtWitnessMidB1
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessMidB1."
