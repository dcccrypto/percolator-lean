import Percolator.Verify.TypedResolveDebtWitnessMidB1
/-! Setup Chain `c4 → c7` (`InitPortfolio wPflL`, `DepositCollateral` 800/720). -/
namespace Percolator.Verify.TypedResolveDebtWitnessMidB
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness Percolator
open Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTrace Percolator.Verify.TypedResolveDebtWitnessFixture
open Percolator.Verify.TypedResolveDebtWitnessPfl Percolator.Verify.TypedDepositStep
open Percolator.Verify.TypedDepositChain Percolator.Verify.TypedResolveDebtWitnessMidA
open Percolator.Verify.TypedResolveDebtWitnessMidB1
private theorem mkTok_wW : let d := mkTokData wOwnerW 5000
    d.size = 165 ∧ byteArrayRead d 108 = 1 ∧ byteArrayReadPubkey d 0 = wMint ∧ byteArrayReadU32 d 109 = 0 ∧
    byteArrayReadPubkey d 32 = wOwnerW ∧ byteArrayReadU32 d 72 = 0 ∧ byteArrayReadU64 d 64 = 5000 := by decide +kernel
private theorem mkTok_wL : let d := mkTokData wOwnerL 5000
    d.size = 165 ∧ byteArrayRead d 108 = 1 ∧ byteArrayReadPubkey d 0 = wMint ∧ byteArrayReadU32 d 109 = 0 ∧
    byteArrayReadPubkey d 32 = wOwnerL ∧ byteArrayReadU32 d 72 = 0 ∧ byteArrayReadU64 d 64 = 5000 := by decide +kernel
private theorem not_mkt_of_eq {c : Chain} {k1 k2 : Pubkey} {a b : ChainAcct}
    (hk : k2 = k1) (h1 : c.accts k1 = some a) (h2 : c.accts k2 = some b) (hn : ¬ IsMktAcct wPid a) :
    ¬ IsMktAcct wPid b := by
  subst hk
  rw [h1] at h2
  cases h2
  exact hn
/-- Concrete setup trace `c1 → c7` from `InitDex` genesis through `DepositCollateral` (800/720). -/
theorem wSetup_to_c7 :
    ∃ c1 c7 logA,
      InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧
      DebtChainTrace wW logA c1 c7 ∧
      (∀ r ∈ logA, AllActiveNoSatLoss wPid r.pre) ∧
      traceUncoveredDebt logA wMkt = 0 ∧
      SetupC7 c7 := by
  obtain ⟨c1, c4, log4, hInit, hTr4, hNo4, hU4, s4⟩ := wSetup_to_c4
  obtain ⟨d4, hd4, hd4O, hd4S, hd4M, hd4Dec, hd4QM, hd4VP, hd4VB, hd4TC, hd4TI, hd4TR, hd4TW, hd4TB⟩ := s4.dex
  obtain ⟨m4, hm4, hm4O, hm4S, hm4R⟩ := s4.mkt
  obtain ⟨fW4, hfW4, hfW4O, hfW4S, hfW4H, hfW4L⟩ := s4.pflW
  obtain ⟨v4, hv4, hv4O, hv4S, hv4M, hv4Own, hv4A, hv4St, hv4Del, hv4NN⟩ := s4.vlt
  have hFlat4 : ∀ pk pA, c4.accts pk = some pA → IsPflAcct wPid pA →
      ∀ j, j < 8 → portfolioLayout.readSlotBytes pA.data j = zeroLeg := fun pk pA ha hp => by
    have hEq := s4.onlyPfl pk pA ha hp
    subst hEq
    rw [hfW4] at ha
    cases ha
    exact hfW4L
  -- Step 4: InitPortfolio wPflL (`c4 → c5`)
  have hFL4 : c4.accts wPflL = some ⟨wPflL, wPid, 1, zeros PflOff.size.toNat, false⟩ :=
    (s4.clean wPflL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wC0_acct_pflL
  have hB5 : AgaveTxBounds c4 (initPflMetasOf wDex wPflL wOwnerL) [wOwnerL] initPflIxOf :=
    wBounds s4.db (by decide) (by decide) (by decide)
  obtain ⟨t5, hDisp5, ⟨fL5, hfL5, hfL5O, hfL5S, hfL5H, hfL5L⟩, hCl5⟩ :=
    op5_initPortfolio_constructive c4 wPid wDex wPflL wOwnerL d4 _ (by decide) hd4 hFL4
      hd4O rfl hd4S Array.size_replicate hd4M (zeros_u32_zero _) (by decide) hB5
  let c5 := commitTx c4 (initPflMetasOf wDex wPflL wOwnerL) [wOwnerL] t5
  have hT5 := wStep_append hTr4 rfl rfl
    (wLiveStep (o := .initPortfolio) hB5 (by decide) (by decide) (by decide) (fun h => by cases h) hDisp5)
    hNo4 (noSat_of_flat hFlat4) hU4 rfl
  have hDb5 : NonPayerBounded c5 := npb_step s4.db (ks := [wPflL])
    (fun k hk => hCl5 k (by simp_all)) (fun k a hk _ ha => by
      simp at hk
      subst hk
      rw [hfL5] at ha
      cases ha
      rw [hfL5S]
      decide)
  have hFlat5 : ∀ pk pA, c5.accts pk = some pA → IsPflAcct wPid pA →
      ∀ j, j < 8 → portfolioLayout.readSlotBytes pA.data j = zeroLeg := fun pk pA ha hp => by
    by_cases hL : pk = wPflL
    · subst hL
      rw [hfL5] at ha
      cases ha
      exact hfL5L
    · exact hFlat4 pk pA ((hCl5 pk hL).symm.trans ha) hp
  -- Step 5: DepositCollateral 800 to W (`c5 → c6`)
  have hD5 : c5.accts wDex = some d4 := (hCl5 wDex (by decide)).trans hd4
  have hFW5 : c5.accts wPflW = some fW4 := (hCl5 wPflW (by decide)).trans hfW4
  have hV5 : c5.accts wVlt = some v4 := (hCl5 wVlt (by decide)).trans hv4
  let mntA : ChainAcct := ⟨wMint, splTokenProgId, 1, mkMintData, false⟩
  let srcWA : ChainAcct := ⟨wTokW, splTokenProgId, 1, mkTokData wOwnerW 5000, false⟩
  have hMnt5 : c5.accts wMint = some mntA :=
    (hCl5 wMint (by decide)).trans
      ((s4.clean wMint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wC0_acct_mint)
  have hSrc5 : c5.accts wTokW = some srcWA :=
    (hCl5 wTokW (by decide)).trans
      ((s4.clean wTokW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wC0_acct_tokW)
  have hB6 : AgaveTxBounds c5 (depositMetas wDex wPflW wOwnerW wTokW wMint wVlt splTokenProgId)
      [wOwnerW] (depositIx 800) := wBounds hDb5 (by decide) (by decide) (by decide)
  have hSpl6 : DepositSplFacts wDex wMint wVlt splTokenProgId wOwnerW d4 srcWA mntA v4 800 :=
    ⟨by decide, rfl, hd4QM, hd4VP, ⟨hv4O, rfl, rfl⟩, ⟨hv4S, mkMint_facts.1, mkTok_wW.1⟩,
      mkMint_facts.2.1, mkMint_facts.2.2.trans hd4Dec.symm, mkTok_wW.2.1, hv4St, mkTok_wW.2.2.1, hv4M,
      mkTok_wW.2.2.2.1, hv4NN, mkTok_wW.2.2.2.2.1,
      Or.inl (mkTok_wW.2.2.2.2.2.1 ▸ (by decide : (0 : UInt32) ≠ 1)),
      by change (800 : Nat) ≤ (byteArrayReadU64 (mkTokData wOwnerW 5000) 64).toNat
         rw [mkTok_wW.2.2.2.2.2.2]
         decide,
      hv4A ▸ (by decide : (2000 : UInt64).toNat + (800 : UInt64).toNat < 2 ^ 64)⟩
  obtain ⟨t6, hDisp6, _, hCl6, d6, fW6, s6, v6, hd6, hfW6, hs6, hv6, hd6O, hfW6O, hs6O, hv6O,
      hd6S, hfW6S, hs6S, hv6S, hd6R, hfW6H, hfW6L, _, hv6A, _, hv6Eq⟩ :=
    op6_depositCollateral_constructive c5 wPid wDex wPflW wOwnerW wTokW wMint wVlt splTokenProgId
      d4 fW4 srcWA mntA v4 800 hB6 (by decide) hD5 hFW5 hSrc5 hMnt5 hV5 ⟨hd4O, hfW4O⟩ ⟨hd4S, hfW4S⟩
      ⟨hd4M, hfW4H ▸ rfl⟩ (hfW4H ▸ rfl)
      (hd4VB ▸ (by decide : (2000 : UInt64).toNat + (800 : UInt64).toNat < 2 ^ 64))
      (hd4TC ▸ (by decide : (0 : UInt64).toNat + (800 : UInt64).toNat < 2 ^ 64))
      (hfW4H ▸ (by decide : (0 : UInt64).toNat + (800 : UInt64).toNat < 2 ^ 64)) hSpl6
  let c6 := commitTx c5 (depositMetas wDex wPflW wOwnerW wTokW wMint wVlt splTokenProgId) [wOwnerW] t6
  have hT6 := wStep_append hT5.1 rfl rfl
    (wLiveStep (o := .depositCollateral) hB6 (by decide) (by decide) (by decide) (fun h => by cases h) hDisp6)
    hT5.2.1 (noSat_of_flat hFlat5) hT5.2.2 rfl
  have hDb6 : NonPayerBounded c6 := npb_step hDb5 (ks := [wDex, wPflW, wTokW, wVlt])
    (fun k hk => hCl6 k (by simp_all) (by simp_all) (by simp_all) (by simp_all)) (fun k a hk _ ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · rw [hd6] at ha
        cases ha
        exact (hd6S.trans hd4S) ▸ (by decide)
      · rw [hfW6] at ha
        cases ha
        exact (hfW6S.trans hfW4S) ▸ (by decide)
      · rw [hs6] at ha
        cases ha
        exact (hs6S.trans mkTok_wW.1) ▸ (by decide)
      · rw [hv6] at ha
        cases ha
        exact (hv6S.trans hv4S) ▸ (by decide))
  have hv6P := splNonAmt_pres hv6Eq
  have hd6M : (Dex.readBytes d6.data).magic = MAGIC_DEX := hd6R ▸ hd4M
  have hFlat6 : ∀ pk pA, c6.accts pk = some pA → IsPflAcct wPid pA →
      ∀ j, j < 8 → portfolioLayout.readSlotBytes pA.data j = zeroLeg := fun pk pA ha hp => by
    by_cases h1 : pk = wDex
    · subst h1
      rw [hd6] at ha
      cases ha
      exact absurd (hd6M.symm.trans hp.2.2) (by decide)
    · by_cases h2 : pk = wPflW
      · subst h2
        rw [hfW6] at ha
        cases ha
        exact fun j hj => (hfW6L j hj).trans (hfW4L j hj)
      · by_cases h3 : pk = wTokW
        · subst h3
          rw [hs6] at ha
          cases ha
          exact absurd (hs6O.symm.trans hp.1) (by decide)
        · by_cases h4 : pk = wVlt
          · subst h4
            rw [hv6] at ha
            cases ha
            exact absurd ((hv6O.trans hv4O).symm.trans hp.1) (by decide)
          · exact hFlat5 pk pA ((hCl6 pk h1 h2 h3 h4).symm.trans ha) hp
  -- Step 6: DepositCollateral 720 to L (`c6 → c7`)
  have hFL6 : c6.accts wPflL = some fL5 := (hCl6 wPflL (by decide) (by decide) (by decide) (by decide)).trans hfL5
  let srcLA : ChainAcct := ⟨wTokL, splTokenProgId, 1, mkTokData wOwnerL 5000, false⟩
  have hMnt6 : c6.accts wMint = some mntA :=
    (hCl6 wMint (by decide) (by decide) (by decide) (by decide)).trans hMnt5
  have hSrc6 : c6.accts wTokL = some srcLA :=
    (hCl6 wTokL (by decide) (by decide) (by decide) (by decide)).trans ((hCl5 wTokL (by decide)).trans
      ((s4.clean wTokL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wC0_acct_tokL))
  have hB7 : AgaveTxBounds c6 (depositMetas wDex wPflL wOwnerL wTokL wMint wVlt splTokenProgId)
      [wOwnerL] (depositIx 720) := wBounds hDb6 (by decide) (by decide) (by decide)
  have hSpl7 : DepositSplFacts wDex wMint wVlt splTokenProgId wOwnerL d6 srcLA mntA v6 720 :=
    ⟨by decide, rfl, hd6R ▸ hd4QM, hd6R ▸ hd4VP, ⟨hv6O.trans hv4O, rfl, rfl⟩,
      ⟨hv6S.trans hv4S, mkMint_facts.1, mkTok_wL.1⟩, mkMint_facts.2.1,
      mkMint_facts.2.2.trans ((congrArg Dex.decimals hd6R).trans hd4Dec).symm,
      mkTok_wL.2.1, hv6P.2.2.1.trans hv4St, mkTok_wL.2.2.1, hv6P.1.trans hv4M, mkTok_wL.2.2.2.1,
      hv6P.2.2.2.1.trans hv4NN, mkTok_wL.2.2.2.2.1,
      Or.inl (mkTok_wL.2.2.2.2.2.1 ▸ (by decide : (0 : UInt32) ≠ 1)),
      by change (720 : Nat) ≤ (byteArrayReadU64 (mkTokData wOwnerL 5000) 64).toNat
         rw [mkTok_wL.2.2.2.2.2.2]
         decide,
      by rw [hv6A, hv4A]
         decide⟩
  obtain ⟨t7, hDisp7, _, hCl7, d7, fL7, s7, v7, hd7, hfL7, hs7, hv7, hd7O, hfL7O, hs7O, hv7O,
      hd7S, hfL7S, hs7S, hv7S, hd7R, hfL7H, hfL7L, _, hv7A, _, hv7Eq⟩ :=
    op6_depositCollateral_constructive c6 wPid wDex wPflL wOwnerL wTokL wMint wVlt splTokenProgId
      d6 fL5 srcLA mntA v6 720 hB7 (by decide) hd6 hFL6 hSrc6 hMnt6 hv6 ⟨hd6O, hfL5O⟩
      ⟨hd6S.trans hd4S, hfL5S⟩ ⟨hd6M, hfL5H ▸ rfl⟩ (hfL5H ▸ rfl)
      (by rw [hd6R, hd4VB]
          dsimp only
          decide)
      (by rw [hd6R, hd4TC]
          dsimp only
          decide)
      (hfL5H ▸ (by decide : (0 : UInt64).toNat + (720 : UInt64).toNat < 2 ^ 64)) hSpl7
  let c7 := commitTx c6 (depositMetas wDex wPflL wOwnerL wTokL wMint wVlt splTokenProgId) [wOwnerL] t7
  have hT7 := wStep_append hT6.1 rfl rfl
    (wLiveStep (o := .depositCollateral) hB7 (by decide) (by decide) (by decide) (fun h => by cases h) hDisp7)
    hT6.2.1 (noSat_of_flat hFlat6) hT6.2.2 rfl
  have hDb7 : NonPayerBounded c7 := npb_step hDb6 (ks := [wDex, wPflL, wTokL, wVlt])
    (fun k hk => hCl7 k (by simp_all) (by simp_all) (by simp_all) (by simp_all)) (fun k a hk _ ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · rw [hd7] at ha
        cases ha
        exact (hd7S.trans (hd6S.trans hd4S)) ▸ (by decide)
      · rw [hfL7] at ha
        cases ha
        exact (hfL7S.trans hfL5S) ▸ (by decide)
      · rw [hs7] at ha
        cases ha
        exact (hs7S.trans mkTok_wL.1) ▸ (by decide)
      · rw [hv7] at ha
        cases ha
        exact (hv7S.trans (hv6S.trans hv4S)) ▸ (by decide))
  have hv7P := splNonAmt_pres hv7Eq
  have hd7M : (Dex.readBytes d7.data).magic = MAGIC_DEX := hd7R ▸ hd6M
  have hd7VB : (Dex.readBytes d7.data).vaultBalance = 3520 := by
    rw [hd7R, hd6R, hd4VB]
    rfl
  have hd7TC : (Dex.readBytes d7.data).totalCapital = 1520 := by
    rw [hd7R, hd6R, hd4TC]
    rfl
  have hfW6Eq : PortfolioHeader.readBytes fW6.data =
      { zeroPflHdr with magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerW, capital := 800 } := by
    rw [hfW6H, hfW4H]
    rfl
  have hfL7Eq : PortfolioHeader.readBytes fL7.data =
      { zeroPflHdr with magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerL, capital := 720 } := by
    rw [hfL7H, hfL5H]
    rfl
  have hv7Amt : v7.splAmount = 3520 := by
    rw [hv7A, hv6A, hv4A]
    rfl
  refine ⟨c1, c7, _, hInit, hT7.1, hT7.2.1, hT7.2.2, ⟨s4.slot, hDb7,
    ⟨d7, hd7, hd7O, hd7S.trans (hd6S.trans hd4S), hd7M, hd7R ▸ hd6R ▸ hd4Dec, hd7R ▸ hd6R ▸ hd4QM,
      hd7R ▸ hd6R ▸ hd4VP, hd7VB, hd7TC, hd7R ▸ hd6R ▸ hd4TI, hd7R ▸ hd6R ▸ hd4TR,
      hd7R ▸ hd6R ▸ hd4TW, hd7R ▸ hd6R ▸ hd4TB⟩,
    ⟨m4, (hCl7 wMkt (by decide) (by decide) (by decide) (by decide)).trans
      ((hCl6 wMkt (by decide) (by decide) (by decide) (by decide)).trans ((hCl5 wMkt (by decide)).trans hm4)),
      hm4O, hm4S, hm4R⟩,
    ⟨fW6, (hCl7 wPflW (by decide) (by decide) (by decide) (by decide)).trans hfW6, hfW6O, hfW6S.trans hfW4S,
      hfW6Eq, fun j hj => (hfW6L j hj).trans (hfW4L j hj)⟩,
    ⟨fL7, hfL7, hfL7O, hfL7S.trans hfL5S, hfL7Eq, fun j hj => (hfL7L j hj).trans (hfL5L j hj)⟩,
    ⟨v7, hv7, hv7O.trans (hv6O.trans hv4O), hv7S.trans (hv6S.trans hv4S),
      hv7P.1.trans (hv6P.1.trans hv4M), hv7P.2.1.trans (hv6P.2.1.trans hv4Own), hv7Amt,
      hv7P.2.2.1.trans (hv6P.2.2.1.trans hv4St),
      hv7P.2.2.2.2.trans (hv6P.2.2.2.2.trans hv4Del), hv7P.2.2.2.1.trans (hv6P.2.2.2.1.trans hv4NN)⟩,
    fun pk pA ha hp => by
      by_cases hW : pk = wPflW
      · exact Or.inl hW
      · by_cases hL : pk = wPflL
        · exact Or.inr hL
        · by_cases hD : pk = wDex
          · subst hD
            rw [hd7] at ha
            cases ha
            exact absurd (hd7M.symm.trans hp.2.2) (by decide)
          · by_cases hV : pk = wVlt
            · subst hV
              rw [hv7] at ha
              cases ha
              exact absurd ((hv7O.trans (hv6O.trans hv4O)).symm.trans hp.1) (by decide)
            · by_cases hTL : pk = wTokL
              · subst hTL
                rw [hs7] at ha
                cases ha
                exact absurd (hs7O.symm.trans hp.1) (by decide)
              · have ha6 := (hCl7 pk hD hL hTL hV).symm.trans ha
                by_cases hTW : pk = wTokW
                · subst hTW
                  rw [hs6] at ha6
                  cases ha6
                  exact absurd (hs6O.symm.trans hp.1) (by decide)
                · exact Or.inl (s4.onlyPfl pk pA ((hCl5 pk hL).symm.trans ((hCl6 pk hD hW hTW hV).symm.trans ha6)) hp)
    , fun mk mA ha hm => by
      by_cases hM : mk = wMkt
      · exact hM
      · by_cases hD : mk = wDex
        · exact absurd hm (not_mkt_of_eq hD hd7 ha
            fun h => (by decide : MAGIC_DEX ≠ MAGIC_MARKET) (hd7M.symm.trans h.2.2))
        · by_cases hV : mk = wVlt
          · exact absurd hm (not_mkt_of_eq hV hv7 ha
              fun h => (by decide : splTokenProgId ≠ wPid) ((hv7O.trans (hv6O.trans hv4O)).symm.trans h.1))
          · by_cases hW : mk = wPflW
            · exact absurd hm (not_mkt_of_eq hW
                ((hCl7 wPflW (by decide) (by decide) (by decide) (by decide)).trans hfW6) ha
                fun h => (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET)
                  ((congrArg PortfolioHeader.magic hfW6Eq).symm.trans h.2.2))
            · by_cases hL : mk = wPflL
              · exact absurd hm (not_mkt_of_eq hL hfL7 ha
                  fun h => (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET)
                    ((congrArg PortfolioHeader.magic hfL7Eq).symm.trans h.2.2))
              · by_cases hTL : mk = wTokL
                · exact absurd hm (not_mkt_of_eq hTL hs7 ha
                    fun h => (by decide : splTokenProgId ≠ wPid) (hs7O.symm.trans h.1))
                · by_cases hTW : mk = wTokW
                  · exact absurd hm (not_mkt_of_eq hTW
                      ((hCl7 wTokW (by decide) (by decide) (by decide) (by decide)).trans hs6) ha
                      fun h => (by decide : splTokenProgId ≠ wPid) (hs6O.symm.trans h.1))
                  · exact s4.onlyMkt mk mA ((hCl5 mk hL).symm.trans ((hCl6 mk hD hW hTW hV).symm.trans
                      ((hCl7 mk hD hL hTL hV).symm.trans ha))) hm
    , fun k hD hV hP hM hW hL hI hTW hTL =>
      (hCl7 k hD hL hTL hV).trans ((hCl6 k hD hW hTW hV).trans
        ((hCl5 k hL).trans (s4.clean k hD hV hP hM hW hI)))⟩⟩
#print axioms wSetup_to_c7
end Percolator.Verify.TypedResolveDebtWitnessMidB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessMidB."
