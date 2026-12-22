import Percolator.Core.Proofs.LedgerNVHelpers

/-!
# Percolator.Core.Proofs.LedgerNV

Concrete outer-existential non-vacuity witnesses for C13 (`CoreBucketVaultLedgerNV`) and
C14 (`PflMarginHeaderLedgerNV`) over REAL compiled `Percolator.Core.dispatch`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.SplExitAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Abi Percolator.Core.SimpleOps Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreFlatWithdrawFwd (FlatReady op7_flat_withdraw_exists)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (witPolicy)

/-! ### 1. Polymorphic Helpers (Zero Concrete-Array Unfolding) -/

private theorem foldl_count_ge (p : Nat → Prop) [DecidablePred p] :
    ∀ (ls : List Nat) (acc : Nat),
      acc ≤ ls.foldl (fun s j => if p j then s else s + 1) acc := by
  intro ls
  induction ls with
  | nil =>
    intro acc
    exact Nat.le_refl _
  | cons j rest ih =>
    intro acc
    rw [List.foldl_cons]
    by_cases hj : p j
    · simp only [hj, ↓reduceIte]
      exact ih acc
    · simp only [hj, ↓reduceIte]
      exact Nat.le_trans (Nat.le_succ acc) (ih (acc + 1))

private theorem activeLegCount_pos_of_leg0 {d : ByteArray} (h : (legAt d 0).active ≠ 0) :
    0 < activeLegCount d := by
  unfold activeLegCount
  have hR : List.range MAX_LEGS.toNat = 0 :: [1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hR, List.foldl_cons]
  simp only [h, ↓reduceIte]
  have hGe := foldl_count_ge (fun j => (legAt d j).active = 0) [1, 2, 3, 4, 5, 6, 7] (0 + 1)
  exact Nat.lt_of_lt_of_le (by decide) hGe

private theorem hdr_fields_of_cap_update {h1 h2 : PortfolioHeader} {c : UInt64}
    (h : h2 = { h1 with capital := c }) :
    h2.magic = h1.magic ∧ h2.dex = h1.dex ∧
    h2.totalLockedMm = h1.totalLockedMm ∧ h2.totalMm = h1.totalMm ∧ h2.totalIm = h1.totalIm := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem dex_readBytes_readByteArray (s : SvmState) (base : Ptr)
    (hNW : base.toNat + Dex.size.toNat < UInt64.size) :
    Dex.readBytes (readByteArray s base Dex.size.toNat) = Dex.read s base := by
  have hSz : Dex.size.toNat = 136 := rfl
  have hU64 : UInt64.size = 18446744073709551616 := rfl
  have rU32 (o : UInt64) (ho : o.toNat + 4 ≤ Dex.size.toNat) :
      byteArrayReadU32 (readByteArray s base Dex.size.toNat) o.toNat = s.readU32 (base + o) := by
    have h := byteArrayReadU32_readByteArray s base Dex.size.toNat o.toNat ho (by omega)
    simpa [UInt64.ofNat_toNat] using h
  have rU8 (o : UInt64) (ho : o.toNat < Dex.size.toNat) :
      byteArrayRead (readByteArray s base Dex.size.toNat) o.toNat = s.readU8 (base + o) := by
    have h := byteArrayRead_readByteArray s base Dex.size.toNat o.toNat ho
    rw [UInt64.ofNat_toNat] at h
    exact h
  have rU64 (o : UInt64) (ho : o.toNat + 8 ≤ Dex.size.toNat) :
      byteArrayReadU64 (readByteArray s base Dex.size.toNat) o.toNat = s.readU64 (base + o) := by
    have h := byteArrayReadU64_readByteArray s base Dex.size.toNat o.toNat ho (by omega)
    simpa [UInt64.ofNat_toNat] using h
  have rPk (o : UInt64) (ho : o.toNat + 32 ≤ Dex.size.toNat) :
      byteArrayReadPubkey (readByteArray s base Dex.size.toNat) o.toNat = readPubkey s (base + o) := by
    have h := byteArrayReadPubkey_readByteArray s base Dex.size.toNat o.toNat ho (by omega)
    simpa [UInt64.ofNat_toNat] using h
  unfold Dex.readBytes Dex.read
  rw [rU32 Dex.magicOff (by decide), rU8 Dex.versionOff (by decide), rU8 Dex.vaultBumpOff (by decide),
    rU8 Dex.decimalsOff (by decide), rU8 Dex.allowFreezeOff (by decide), rPk Dex.quoteMintOff (by decide),
    rPk Dex.vaultPdaOff (by decide), rU64 Dex.nextMarketIdOff (by decide), rU64 Dex.nextPortfolioIdOff (by decide),
    rU64 Dex.vaultBalanceOff (by decide), rU64 Dex.totalCapitalOff (by decide),
    rU64 Dex.totalInsuranceOff (by decide), rU64 Dex.totalResidualOff (by decide),
    rU64 Dex.totalRewardsOff (by decide), rU64 Dex.totalBufferOff (by decide)]

/-! ### 2. C14 Non-Vacuity Witness (`PflMarginHeaderLedgerNV`) -/

private theorem openPfl_nv_props :
    openPflAcct.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes openPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes openPflAcct.data).dex = abiDexKey ∧
    (PortfolioHeader.readBytes openPflAcct.data).totalIm = 500_000 ∧
    (PortfolioHeader.readBytes openPflAcct.data).totalMm = 280_000 ∧
    (PortfolioHeader.readBytes openPflAcct.data).totalLockedMm = 280_000 ∧
    (legAt openPflAcct.data 0).active = 1 := by
  decide +kernel

private theorem pflMarginHeaderLedgerNV_of_open {cAct : Chain}
    (hWInv : concreteTypedWorld.Inv cAct)
    (hSAct : LocalTxSetup cAct
      (withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey
        abiVaultKey splTokenProgId [abiWMktKey])
      [abiWOwnerKey] (withdrawIx 40_000) abiVaultPid)
    (hLAct : VaultLive cAct
      (withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey
        abiVaultKey splTokenProgId [abiWMktKey]))
    (hOkAct : coreOk cAct abiVaultPid
      (withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey
        abiVaultKey splTokenProgId [abiWMktKey])
      [abiWOwnerKey] (withdrawIx 40_000) = true)
    (hpPre : cAct.accts abiWPflKey = some openPflAcct) : PflMarginHeaderLedgerNV := by
  obtain ⟨cInit, pid0, dex0, pfl0, owner0, _, _, hS0, hL0, _, _, _, _, hOk0, _⟩ :=
    initPortfolioFreshAndZeroLegsNV_proved
  obtain ⟨dex0M, pfl0M, owner0M, rest0, p0', hMs0, hp0', _, _, hLc0, hAct0, _, _, _, _, hEx0⟩ :=
    pflMarginHeaderLedger_proved.1 cInit pid0 (initPortfolioMetas dex0 pfl0 owner0) [owner0]
      initPortfolioIx hS0 hL0 (by decide) (by decide) hOk0
  simp only [initPortfolioMetas, List.cons.injEq] at hMs0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hMs0
  dsimp only at hp0'
  let msAct := withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey
    abiVaultKey splTokenProgId [abiWMktKey]
  let ixAct := withdrawIx 40_000
  have hInvAct : coreChainLedgerInv cAct abiVaultPid abiDexKey abiVaultKey :=
    (coreChainLedgerInv_iff_custodyInv cAct abiVaultPid abiDexKey abiVaultKey).mpr hWInv
  have hScAct : vaultPdaScoped abiVaultPid abiDexKey abiVaultKey 255 msAct :=
    abi_vaultPdaScoped fun m hm => by
      simp [msAct, withdrawMetas] at hm
      exact congrArg TxAccMeta.key hm.symm
  have hNoSg : abiVaultKey ∉ [abiWOwnerKey] := by decide
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide
  obtain ⟨dexB, pflB, ownerB, destB, mintB, vaultB, tokB, restB, _, pPost,
    hMsB, _, _, _, _, _, _, _, _, _, hpPost, ⟨hHdrPost, hLegsPost⟩, _, _⟩ :=
    withdrawCollateralBooksAndOwner_proved cAct abiVaultPid msAct [abiWOwnerKey] ixAct
      hSAct hLAct hNe22 (by decide) (by decide) hOkAct
  simp only [msAct, withdrawMetas, stdVaultMs] at hMsB
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMsB
  dsimp only at hpPost
  have hEqPre : cAct.acctOrEmpty abiWPflKey = openPflAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hpPre
  obtain ⟨hPflSz, hPflMag, hPflDex, hPflIm, hPflMm, hPflLk, hLeg0Act⟩ := openPfl_nv_props
  have hPreAct : 0 < activeLegCount openPflAcct.data :=
    activeLegCount_pos_of_leg0 (by
      rw [hLeg0Act]
      decide)
  have hPostAct : 0 < activeLegCount pPost.data := by
    rw [activeLegCount_congr (fun j hj => hLegsPost j hj), hEqPre]
    exact hPreAct
  have hHdrP : PortfolioHeader.readBytes pPost.data =
      { PortfolioHeader.readBytes openPflAcct.data with
        capital := (PortfolioHeader.readBytes openPflAcct.data).capital - byteArrayReadU64 ixAct 1 } := by
    dsimp only at hHdrPost
    rw [hEqPre] at hHdrPost
    exact hHdrPost
  obtain ⟨hMagEq, hDexEq, hLkEq, hMmEq, hImEq⟩ := hdr_fields_of_cap_update hHdrP
  have hPostIm : 0 < (PortfolioHeader.readBytes pPost.data).totalIm.toNat := by
    rw [hImEq, hPflIm]
    decide
  have hPostMm : 0 < (PortfolioHeader.readBytes pPost.data).totalMm.toNat := by
    rw [hMmEq, hPflMm]
    decide
  have hPostLk : 0 < (PortfolioHeader.readBytes pPost.data).totalLockedMm.toNat := by
    rw [hLkEq, hPflLk]
    decide
  have hPreExact : pflTotalsExact openPflAcct.data :=
    hInvAct.2.2 abiWPflKey openPflAcct hpPre rfl hPflSz hPflMag hPflDex
  have hPostOwnSz : pPost.owner = abiVaultPid ∧ pPost.data.size = PflOff.size.toNat := by
    obtain ⟨tAct, hDispAct⟩ := coreOk_eq_true_elim hOkAct
    have hHAct : handleWithdrawCollateral ACC_MEM_LO
        (LeanSVM.Verify.CpiReadback.withFrame .empty
          (serializeTxWithCpi cAct msAct [abiWOwnerKey] ixAct abiVaultPid defaultCpiHandler)) =
        .ok () tAct :=
      (Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route hSAct (by decide)).symm.trans hDispAct
    obtain ⟨b', _, _, _, _, _, _, hRes, _, _, _, _, _⟩ :=
      Percolator.Verify.AbstractVaultSpecs.handleWithdrawCollateral_complete hSAct.bounds
        (defaultCpiHandler_satisfies_cpiPolicyAgave abiVaultPid) hNe22 ⟨hLAct.1, hLAct.2⟩ .empty hHAct
    obtain ⟨p', hpFound, hpOwn, hpSz, _⟩ := hRes.1.stateCommit
    have hEqP : p' = pPost := Option.some.inj (hpFound.symm.trans ((runCore_of_dispatch_ok hDispAct).symm ▸ hpPost))
    subst hEqP
    have hPreOwn : (b'.acct 1).owner = abiVaultPid := by
      change (cAct.acctOrEmpty abiWPflKey).owner = abiVaultPid
      rw [hEqPre]
      rfl
    have hPreSz : (b'.acct 1).data.size = PflOff.size.toNat := by
      change (cAct.acctOrEmpty abiWPflKey).data.size = PflOff.size.toNat
      rw [hEqPre]
      exact hPflSz
    exact ⟨hpOwn.trans hPreOwn, hpSz.trans hPreSz⟩
  have hPostExact : pflTotalsExact pPost.data :=
    pflMarginHeaderLedger_proved.2.1 cAct abiVaultPid abiDexKey abiVaultKey 255
      msAct [abiWOwnerKey] ixAct defaultCpiHandler hInvAct hSAct.bounds hLAct
      (defaultCpiHandler_satisfies_cpiPolicyAgave abiVaultPid) token2022CpiIsolated_default
      hNe22 hNoSg hScAct
      abiWPflKey pPost hpPost hPostOwnSz.1 hPostOwnSz.2 (hMagEq.trans hPflMag) (hDexEq.trans hPflDex)
  exact ⟨cInit, pid0, dex0, pfl0, owner0, p0',
    cAct, abiVaultPid, abiDexKey, abiVaultKey, 255, abiWPflKey, abiWOwnerKey, abiWDestKey,
    abiWMintKey, abiWMktKey, 40_000, openPflAcct, pPost,
    hS0, hL0, hOk0, hp0', hAct0, hLc0, hEx0,
    hNe22, hInvAct, hSAct, hLAct, hNoSg, hScAct,
    by decide, by decide, hOkAct, hpPre, hpPost,
    hPreAct, hPostAct, hPostIm, hPostMm, hPostLk, hPreExact, hPostExact⟩

theorem pflMarginHeaderLedgerNV_proved : PflMarginHeaderLedgerNV :=
  let ⟨h1, h2, h3, h4, h5⟩ := openWithdraw_ledger_facts
  pflMarginHeaderLedgerNV_of_open h1 h2 h3 h4 h5

/-! ### 3. Factored 4-Step Chain Helpers for `CoreBucketVaultLedgerNV` (C13) -/

private structure Step0State (c1 : Chain) (d1 v1 : ChainAcct) : Prop where
  hd1 : c1.accts abiDexKey = some d1
  hv1 : c1.accts abiVaultKey = some v1
  hD1Own : d1.owner = abiVaultPid
  hD1Sz : d1.data.size = Dex.size.toNat
  hD1Lam : d1.lamports = 1
  hD1Struct : Dex.readBytes d1.data = { Dex.readBytes ByteArray.empty with
    magic := MAGIC_DEX, vaultBump := 255, decimals := 6,
    nextMarketId := 1, quoteMint := abiWMintKey, vaultPda := abiVaultKey }
  hV1Own : v1.owner = splTokenProgId
  hV1Sz : v1.data.size = 165
  hV1Lam : v1.lamports ≠ 0
  hV1Mint : v1.splMint = abiWMintKey
  hV1SOwn : v1.splOwner = abiVaultKey
  hV1St : v1.splState = 1
  hV1Nat : v1.splIsNative = 0
  hV1Amt0 : v1.splAmount = 0
  hV1Exec : v1.executable = false
  hAdmFacts : ∀ aA, c1.accts abiWOwnerKey = some aA → aA.data.size = 0 ∧ aA.owner = systemProgId
  hc1Pfl : c1.accts abiWPflKey = some nvFreshPfl
  hc1Usr : c1.accts abiWDestKey = some openUserTokAcct
  hc1Mnt : c1.accts abiWMintKey = some abiMintAcct
  hc1TokNone : c1.accts splTokenProgId = none
  hInv1 : coreChainLedgerInv c1 abiVaultPid abiDexKey abiVaultKey

private structure Step1State (c2 : Chain) (d1 v1 p2 : ChainAcct) : Prop where
  hp2 : c2.accts abiWPflKey = some p2
  hP2Own : p2.owner = abiVaultPid
  hP2Sz : p2.data.size = PflOff.size.toNat
  hP2Lam : p2.lamports = 1
  hP2Mag : (PortfolioHeader.readBytes p2.data).magic = MAGIC_PORTFOLIO
  hP2Dex : (PortfolioHeader.readBytes p2.data).dex = abiDexKey
  hP2Owner : (PortfolioHeader.readBytes p2.data).owner = abiWOwnerKey
  hP2Cap : (PortfolioHeader.readBytes p2.data).capital = 0
  hP2Lk : (PortfolioHeader.readBytes p2.data).totalLockedMm = 0
  hP2Mm : (PortfolioHeader.readBytes p2.data).totalMm = 0
  hP2Im : (PortfolioHeader.readBytes p2.data).totalIm = 0
  hP2Legs : ∀ j, j < MAX_LEGS.toNat → (legAt p2.data j).active = 0
  hc2Dex : c2.accts abiDexKey = some d1
  hc2Vlt : c2.accts abiVaultKey = some v1
  hc2Usr : c2.accts abiWDestKey = some openUserTokAcct
  hc2Mnt : c2.accts abiWMintKey = some abiMintAcct
  hc2TokNone : c2.accts splTokenProgId = none
  hc2AdmSz : ∀ aA, c2.accts abiWOwnerKey = some aA → aA.data.size = 0
  hInv2 : coreChainLedgerInv c2 abiVaultPid abiDexKey abiVaultKey

private structure Step2State (c3 : Chain) (d1 v1 p2 d3 p3 u3 v3 : ChainAcct) : Prop where
  hd3 : c3.accts abiDexKey = some d3
  hp3 : c3.accts abiWPflKey = some p3
  hu3 : c3.accts abiWDestKey = some u3
  hv3 : c3.accts abiVaultKey = some v3
  hD3Eq : Dex.readBytes d3.data =
    { Dex.readBytes d1.data with vaultBalance := 100_000, totalCapital := 100_000 }
  hSum3 : dexBucketSum (Dex.readBytes d3.data) = 100_000
  hV3AmtEq : v3.splAmount = 100_000
  hU3AmtEq : u3.splAmount = 100_000
  hP3HdrEq : PortfolioHeader.readBytes p3.data =
    { PortfolioHeader.readBytes p2.data with capital := 100_000 }
  hP3Legs : ∀ j, j < MAX_LEGS.toNat → (legAt p3.data j).active = 0
  hD3Lam : d3.lamports = d1.lamports
  hD3Own : d3.owner = d1.owner
  hD3Sz : d3.data.size = d1.data.size
  hP3Lam : p3.lamports = p2.lamports
  hP3Own : p3.owner = p2.owner
  hP3Sz : p3.data.size = p2.data.size
  hU3Lam : u3.lamports = openUserTokAcct.lamports
  hU3Exec : u3.executable = openUserTokAcct.executable
  hU3Own : u3.owner = openUserTokAcct.owner
  hU3Sz : u3.data.size = openUserTokAcct.data.size
  hU3Nat : u3.splIsNative = 0
  hU3St : u3.splState = 1
  hU3Mint : u3.splMint = abiWMintKey
  hV3Lam : v3.lamports = v1.lamports
  hV3Exec : v3.executable = v1.executable
  hV3Own : v3.owner = v1.owner
  hV3Sz : v3.data.size = v1.data.size
  hV3Nat : v3.splIsNative = 0
  hc3Mnt : c3.accts abiWMintKey = some abiMintAcct
  hc3AdmSz : ∀ aA, c3.accts abiWOwnerKey = some aA → aA.data.size = 0
  hc3TokSz : ∀ aT, c3.accts splTokenProgId = some aT → aT.data.size = 0
  hInv3 : coreChainLedgerInv c3 abiVaultPid abiDexKey abiVaultKey

private theorem nv_step0_run :
    let c1 := runCore nvC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0
    coreOk nvC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0 = true ∧
    ∃ d1 v1, dexBucketSum (Dex.readBytes d1.data) = 0 ∧ Step0State c1 d1 v1 := by
  intro c1
  obtain ⟨t0, hDisp0, hD0Read, hLam0T, hNat0T, hAdmSz0T, hAdmOwn0T⟩ := nvStep0_ok_state
  have hOk0 : coreOk nvC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0 = true := coreOk_of_ok hDisp0
  have hC1Commit : c1 = commitTx nvC0 nvMs0 [abiWOwnerKey] t0 := runCore_of_dispatch_ok hDisp0
  obtain ⟨dex0, admin0, mint0, vault0, tok0, sys0, rest0, d1, v1, hMs0,
    hd1, hv1, _, _, _, _, _, _, hSum1, _, _, hGenInv⟩ :=
    coreBucketVaultLedger_proved.1 nvC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0
      nvS0 nvL0 (by decide) (by decide) hOk0
  simp only [nvMs0, initDexMetas, List.cons.injEq] at hMs0
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs0
  obtain ⟨dex0', admin0', mint0', vault0', tok0', sys0', rest0', _, d1', v1', hMs0',
    _, _, _, _, _, _, _, hd1', hD1Own, hD1Sz, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hv1', hV1Own, hV1Sz, hV1Lam, hV1Mint, hV1SOwn, hV1St, _, _,
    hV1AmtFn, hFr0⟩ :=
    initDexGenesisAndVault_proved nvC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0
      nvS0 nvL0 (by decide) (by decide) hOk0
  simp only [nvMs0, initDexMetas, List.cons.injEq] at hMs0'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs0'
  have hD1Eq : d1' = d1 := Option.some.inj (hd1'.symm.trans hd1)
  have hV1Eq : v1' = v1 := Option.some.inj (hv1'.symm.trans hv1)
  subst d1'
  subst v1'
  have hV1Amt0 : v1.splAmount = 0 := hV1AmtFn (by decide)
  have hD1Commit : d1 = readChainAcctFromSlot t0 abiDexKey
      (accPtr ACC_MEM_LO (txAccSpecs nvC0 nvMs0 [abiWOwnerKey]) 0)
      (nvC0.acctOrEmpty abiDexKey).executable := by
    obtain ⟨j, hj, hkj, hndj, hCom⟩ := commitTx_writable_slot nvC0 nvMs0 [abiWOwnerKey] t0 (k := abiDexKey) (by decide)
    have hjk : j = 0 := Classical.byContradiction fun hne =>
      absurd hkj (txAccSpecs_nonDup_key_ne nvC0 nvMs0 [abiWOwnerKey] hj (by decide) hne hndj
        (nvS0.slots.hNonDup ⟨0, by decide⟩ (nvS0.nonDup ⟨0, by decide⟩)))
    subst hjk
    have hd1c : (commitTx nvC0 nvMs0 [abiWOwnerKey] t0).accts abiDexKey = some d1 := hC1Commit ▸ hd1
    rw [hd1c] at hCom
    dsimp only at hCom
    split at hCom
    · cases hCom
    · exact Option.some.inj hCom
  have hV1Commit : v1 = readChainAcctFromSlot t0 abiVaultKey
      (accPtr ACC_MEM_LO (txAccSpecs nvC0 nvMs0 [abiWOwnerKey]) 3)
      (nvC0.acctOrEmpty abiVaultKey).executable := by
    obtain ⟨j, hj, hkj, hndj, hCom⟩ :=
      commitTx_writable_slot nvC0 nvMs0 [abiWOwnerKey] t0 (k := abiVaultKey) (by decide)
    have hjk : j = 3 := Classical.byContradiction fun hne =>
      absurd hkj (txAccSpecs_nonDup_key_ne nvC0 nvMs0 [abiWOwnerKey] hj (by decide) hne hndj
        (nvS0.slots.hNonDup ⟨3, by decide⟩ (nvS0.nonDup ⟨3, by decide⟩)))
    subst hjk
    have hv1c : (commitTx nvC0 nvMs0 [abiWOwnerKey] t0).accts abiVaultKey = some v1 := hC1Commit ▸ hv1
    rw [hv1c] at hCom
    dsimp only at hCom
    split at hCom
    · cases hCom
    · exact Option.some.inj hCom
  have hD1Lam : d1.lamports = 1 := by
    rw [hD1Commit]
    exact hLam0T
  have hD1Struct : Dex.readBytes d1.data = { Dex.readBytes ByteArray.empty with
      magic := MAGIC_DEX, vaultBump := 255, decimals := 6,
      nextMarketId := 1, quoteMint := abiWMintKey, vaultPda := abiVaultKey } := by
    have hD1Data : d1.data = readByteArray t0 (nvS0.slots.dataPtr 0) Dex.size.toNat := by
      have h0 : d1.data = readByteArray t0 (nvS0.slots.dataPtr 0)
          (t0.readU64 (nvS0.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat := by
        rw [hD1Commit]
        rfl
      have hL : (t0.readU64 (nvS0.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat = Dex.size.toNat := by
        have hS := congrArg ByteArray.size h0
        rw [readByteArray_size] at hS
        exact hS.symm.trans hD1Sz
      rw [h0, hL]
    have hD1Base := (nvS0.facts 0 (by decide)).dataSpan
    have hPreSz0 : (nvS0.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := by
      have hLook0 : nvC0.accts abiDexKey = some nvFreshDex := rfl
      have hEq0 : nvC0.acctOrEmpty abiDexKey = nvFreshDex := AgaveAuto.acctOrEmpty_eq_of_lookup hLook0
      change (nvC0.acctOrEmpty abiDexKey).data.size = Dex.size.toNat
      rw [hEq0]
      decide +kernel
    have hNW0 : (nvS0.slots.dataPtr 0).toNat + Dex.size.toNat < UInt64.size := by
      have h2 := hD1Base.2
      rw [hPreSz0] at h2
      change (AccountView.dataPtr (nvS0.slots.slotPtr 0)).toNat + Dex.size.toNat < UInt64.size
      have hSz1 : (UInt64.ofNat Dex.size.toNat).toNat = 136 := rfl
      have hSz2 : Dex.size.toNat = 136 := rfl
      have hU64 : UInt64.size = 18446744073709551616 := rfl
      omega
    rw [hD1Data, dex_readBytes_readByteArray t0 (nvS0.slots.dataPtr 0) hNW0]
    exact hD0Read
  have hV1Nat : v1.splIsNative = 0 := by
    have hV1Data : v1.data = readByteArray t0 (nvS0.slots.dataPtr 3) 165 := by
      have h0 : v1.data = readByteArray t0 (nvS0.slots.dataPtr 3)
          (t0.readU64 (nvS0.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat := by
        rw [hV1Commit]
        rfl
      have hL : (t0.readU64 (nvS0.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 := by
        have hS := congrArg ByteArray.size h0
        rw [readByteArray_size] at hS
        exact hS.symm.trans hV1Sz
      rw [h0, hL]
    have hi3 := nvS0.slots.slot_info (nvS0.nonDup ⟨3, by decide⟩)
    dsimp only at hi3
    have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hD3ToNat : (nvS0.slots.dataPtr 3).toNat = (nvS0.slots.slotPtr 3).toNat + 88 :=
      dataPtr_toNat_of_lt (a := nvS0.slots.slotPtr 3) (by omega)
    unfold ChainAcct.splIsNative
    rw [hV1Data, byteArrayReadU32_readByteArray t0 (nvS0.slots.dataPtr 3) 165 109 (by decide) (by omega)]
    exact hNat0T
  have hV1Exec : v1.executable = false := by
    rw [hV1Commit]
    have hV0None : nvC0.accts abiVaultKey = none := rfl
    change (nvC0.acctOrEmpty abiVaultKey).executable = false
    simp [Chain.acctOrEmpty, hV0None]
  have hAdmFacts : ∀ aA, c1.accts abiWOwnerKey = some aA → aA.data.size = 0 ∧ aA.owner = systemProgId := by
    intro aA haA
    obtain ⟨j, hj, hkj, hndj, hCom⟩ :=
      commitTx_writable_slot nvC0 nvMs0 [abiWOwnerKey] t0 (k := abiWOwnerKey) (by decide)
    have hjk : j = 1 := Classical.byContradiction fun hne =>
      absurd hkj (txAccSpecs_nonDup_key_ne nvC0 nvMs0 [abiWOwnerKey] hj (by decide) hne hndj
        (nvS0.slots.hNonDup ⟨1, by decide⟩ (nvS0.nonDup ⟨1, by decide⟩)))
    subst hjk
    have haAc : (commitTx nvC0 nvMs0 [abiWOwnerKey] t0).accts abiWOwnerKey = some aA := hC1Commit ▸ haA
    rw [haAc] at hCom
    dsimp only at hCom
    have hAEq : aA = readChainAcctFromSlot t0 abiWOwnerKey
        (accPtr ACC_MEM_LO (txAccSpecs nvC0 nvMs0 [abiWOwnerKey]) 1)
        (nvC0.acctOrEmpty abiWOwnerKey).executable := by
      split at hCom
      · cases hCom
      · exact Option.some.inj hCom
    rw [hAEq]
    refine ⟨?_, hAdmOwn0T⟩
    change (readByteArray t0 (nvS0.slots.dataPtr 1)
      (t0.readU64 (nvS0.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat).size = 0
    rw [readByteArray_size, hAdmSz0T]
    rfl
  have hInv1 : coreChainLedgerInv c1 abiVaultPid abiDexKey abiVaultKey := by
    refine hGenInv ?_ ?_ ?_
    · intro k a hkd hka hkv ha hOwn
      have hKeyA : a.key = k := by
        have hs := List.find?_some ha
        simpa using hs
      have hMem := List.mem_of_find?_eq_some ha
      simp only [nvAccts0, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl
      · exact absurd hKeyA.symm hkd
      · exact absurd hKeyA.symm hka
      · exact absurd hOwn (by decide)
      · refine ⟨fun ⟨hSz, _⟩ => ?_, fun ⟨_, hMag⟩ => ?_⟩
        · have hS : nvFreshPfl.data.size = PflOff.size.toNat := by decide +kernel
          rw [hS] at hSz
          exact absurd hSz (by decide)
        · have hM : (PortfolioHeader.readBytes nvFreshPfl.data).magic = 0 := by decide +kernel
          rw [hM] at hMag
          exact absurd hMag (by decide)
      · exact absurd hOwn (by decide)
    · intro k hkd hka hkv _
      unfold nvMs0 initDexMetas metaIsWritable
      simp [Ne.symm hkd, Ne.symm hka, Ne.symm hkv]
    · cases hA : c1.accts abiWOwnerKey with
      | none => exact Or.inl rfl
      | some aA =>
        refine Or.inr fun aB hB => ?_
        have hEqA : aA = aB := Option.some.inj hB
        subst aB
        rw [(hAdmFacts aA hA).2]
        decide
  have hc1Pfl : c1.accts abiWPflKey = some nvFreshPfl :=
    (hFr0 abiWPflKey (by decide) (by decide) (by decide) (fun h => by cases h)).trans rfl
  have hc1Usr : c1.accts abiWDestKey = some openUserTokAcct :=
    (hFr0 abiWDestKey (by decide) (by decide) (by decide) (fun h => by cases h)).trans rfl
  have hc1Mnt : c1.accts abiWMintKey = some abiMintAcct :=
    (hFr0 abiWMintKey (by decide) (by decide) (by decide) (fun h => by cases h)).trans rfl
  have hc1TokNone : c1.accts splTokenProgId = none :=
    (hFr0 splTokenProgId (by decide) (by decide) (by decide) (fun _ => by
      unfold nvMs0 initDexMetas metaIsWritable
      decide)).trans rfl
  have hV1LamNe : v1.lamports ≠ 0 := by
    intro hZ
    rw [hZ] at hV1Lam
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
  exact ⟨hOk0, d1, v1, hSum1, ⟨hd1, hv1, hD1Own, hD1Sz, hD1Lam, hD1Struct,
    hV1Own, hV1Sz, hV1LamNe, hV1Mint, hV1SOwn, hV1St, hV1Nat, hV1Amt0, hV1Exec,
    hAdmFacts, hc1Pfl, hc1Usr, hc1Mnt, hc1TokNone, hInv1⟩⟩

private theorem nv_step1_run {c1 : Chain} {d1 v1 : ChainAcct} (st0 : Step0State c1 d1 v1) :
    let c2 := runCore c1 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1
    LocalTxSetup c1 nvMs1 [abiWOwnerKey] nvIx1 abiVaultPid ∧
    VaultLive c1 nvMs1 ∧
    vaultPdaScoped abiVaultPid abiDexKey abiVaultKey 255 nvMs1 ∧
    coreOk c1 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1 = true ∧
    ∃ p2, Step1State c2 d1 v1 p2 := by
  intro c2
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide
  have hNoSg : abiVaultKey ∉ [abiWOwnerKey] := by decide
  have hS1 : LocalTxSetup c1 nvMs1 [abiWOwnerKey] nvIx1 abiVaultPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide +kernel)
    intro m hm a ha
    simp only [nvMs1, initPortfolioMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [Option.some.inj (ha.symm.trans st0.hd1), st0.hD1Sz]
      decide
    · rw [Option.some.inj (ha.symm.trans st0.hc1Pfl)]
      decide +kernel
    · rw [(st0.hAdmFacts a ha).1]
      decide
  have hL1 : VaultLive c1 nvMs1 := by
    refine ⟨?_, ?_⟩
    · intro k hWr a ha
      have hk : k = abiWPflKey := by
        simp [nvMs1, initPortfolioMetas, metaIsWritable] at hWr
        exact hWr.symm
      subst hk
      rw [Option.some.inj (ha.symm.trans st0.hc1Pfl)]
      decide
    · intro k hWr a ha hOwn _ _
      have hk : k = abiWPflKey := by
        simp [nvMs1, initPortfolioMetas, metaIsWritable] at hWr
        exact hWr.symm
      subst hk
      rw [Option.some.inj (ha.symm.trans st0.hc1Pfl)] at hOwn
      exact absurd hOwn (by decide)
  have hSc1 : vaultPdaScoped abiVaultPid abiDexKey abiVaultKey 255 nvMs1 :=
    abi_vaultPdaScoped fun m hm => by
      simp only [nvMs1, initPortfolioMetas, List.getElem?_cons_zero, Option.some.injEq] at hm
      exact congrArg TxAccMeta.key hm.symm
  have hD1Mag0 : byteArrayReadU32 d1.data 0 = MAGIC_DEX := congrArg Dex.magic st0.hD1Struct
  obtain ⟨t1, hDisp1⟩ := nv_initPortfolio_fwd hS1 st0.hd1 st0.hD1Own st0.hD1Sz hD1Mag0 st0.hc1Pfl rfl
    (by decide +kernel) (by decide +kernel)
  have hOk1 : coreOk c1 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1 = true := coreOk_of_ok hDisp1
  have hInv2 : coreChainLedgerInv c2 abiVaultPid abiDexKey abiVaultKey :=
    (core_step_preserves_ledger st0.hInv1 hS1 hL1 hNe22 hNoSg hSc1).1
  obtain ⟨dex1, pfl1, own1, rest1, _, p2, hMs1, _, _, _, _, hp2, hP2Own, hP2Sz,
    hP2Hdr, hP2Legs, hFr1⟩ :=
    initPortfolioFreshAndZeroLegs_proved.2 c1 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1
      hS1 hL1.1 (by decide) (by decide) hOk1
  simp only [nvMs1, initPortfolioMetas, List.cons.injEq] at hMs1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hMs1
  have hP2Mag : (PortfolioHeader.readBytes p2.data).magic = MAGIC_PORTFOLIO := by rw [hP2Hdr]
  have hP2Dex : (PortfolioHeader.readBytes p2.data).dex = abiDexKey := by rw [hP2Hdr]
  have hP2Owner : (PortfolioHeader.readBytes p2.data).owner = abiWOwnerKey := by rw [hP2Hdr]
  have hP2Cap : (PortfolioHeader.readBytes p2.data).capital = 0 := by
    rw [hP2Hdr]
    decide
  have hP2Lk : (PortfolioHeader.readBytes p2.data).totalLockedMm = 0 := by
    rw [hP2Hdr]
    decide
  have hP2Mm : (PortfolioHeader.readBytes p2.data).totalMm = 0 := by
    rw [hP2Hdr]
    decide
  have hP2Im : (PortfolioHeader.readBytes p2.data).totalIm = 0 := by
    rw [hP2Hdr]
    decide
  have hP2Lam : p2.lamports = 1 := by
    have hRun1 : handleInitPortfolio ACC_MEM_LO (serializeTx c1 nvMs1 [abiWOwnerKey] nvIx1 abiVaultPid) = .ok () t1 :=
      (Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route hS1 (by decide)).symm.trans hDisp1
    obtain ⟨⟨bP, _, _, _⟩, hEff⟩ := Percolator.Verify.AbstractSimpleSpecs.initPortfolio_effect hS1.bounds hL1.1 hRun1
    obtain ⟨old, hOld, hOldSz, _, hFrP⟩ := hEff bP
    have hFrDirty : MemStackOr hS1.slots.sPre t1 (TxCommitFrame.dirtyData hS1.slots [⟨1, by decide⟩]) :=
      hFrP.weaken fun a ha => ⟨⟨1, by decide⟩, List.mem_singleton_self _, hS1.nonDup ⟨1, by decide⟩, by
        have hEqO : hS1.slots.acct ⟨1, by decide⟩ = old := AgaveAuto.acctOrEmpty_eq_of_lookup hOld
        have hEqD : bP.pflData = hS1.slots.dataPtr 1 := rfl
        rw [hEqD] at ha
        unfold inSpan at ha
        unfold inSpanNat
        dsimp only
        rw [hEqO, hOldSz]
        omega⟩
    have hHdr := commitTx_hdr_preserved hS1 hFrDirty ⟨1, by decide⟩ (by decide) st0.hc1Pfl
      (runCore_of_dispatch_ok hDisp1 ▸ hp2)
    exact hHdr.1
  have hc2Dex : c2.accts abiDexKey = some d1 :=
    (hFr1 abiDexKey (by decide) (fun h => by
      rw [st0.hd1] at h
      cases h)).trans st0.hd1
  have hc2Vlt : c2.accts abiVaultKey = some v1 :=
    (hFr1 abiVaultKey (by decide) (fun h => by
      rw [st0.hv1] at h
      cases h)).trans st0.hv1
  have hc2Usr : c2.accts abiWDestKey = some openUserTokAcct :=
    (hFr1 abiWDestKey (by decide) (fun h => by
      rw [st0.hc1Usr] at h
      cases h)).trans st0.hc1Usr
  have hc2Mnt : c2.accts abiWMintKey = some abiMintAcct :=
    (hFr1 abiWMintKey (by decide) (fun h => by
      rw [st0.hc1Mnt] at h
      cases h)).trans st0.hc1Mnt
  have hc2TokNone : c2.accts splTokenProgId = none :=
    (hFr1 splTokenProgId (by decide) (fun _ => by
      unfold nvMs1 initPortfolioMetas metaIsWritable
      decide)).trans st0.hc1TokNone
  have hc2AdmSz : ∀ aA, c2.accts abiWOwnerKey = some aA → aA.data.size = 0 := by
    intro aA haA
    have hA1 : c1.accts abiWOwnerKey = some aA :=
      (hFr1 abiWOwnerKey (by decide) (fun _ => by
        unfold nvMs1 initPortfolioMetas metaIsWritable
        decide)).symm.trans haA
    exact (st0.hAdmFacts aA hA1).1
  exact ⟨hS1, hL1, hSc1, hOk1, p2, ⟨hp2, hP2Own, hP2Sz, hP2Lam, hP2Mag, hP2Dex, hP2Owner,
    hP2Cap, hP2Lk, hP2Mm, hP2Im, fun j hj => by
      rw [hP2Legs j hj]
      decide,
    hc2Dex, hc2Vlt, hc2Usr, hc2Mnt, hc2TokNone, hc2AdmSz, hInv2⟩⟩

private theorem nv_step2_run {c1 c2 : Chain} {d1 v1 p2 : ChainAcct}
    (st0 : Step0State c1 d1 v1) (st1 : Step1State c2 d1 v1 p2) :
    let c3 := runCore c2 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2
    LocalTxSetup c2 nvMs2 [abiWOwnerKey] nvIx2 abiVaultPid ∧
    VaultLive c2 nvMs2 ∧
    vaultPdaScoped abiVaultPid abiDexKey abiVaultKey 255 nvMs2 ∧
    coreOk c2 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2 = true ∧
    ∃ d3 p3 u3 v3, Step2State c3 d1 v1 p2 d3 p3 u3 v3 := by
  intro c3
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide
  have hNoSg : abiVaultKey ∉ [abiWOwnerKey] := by decide
  have hS2 : LocalTxSetup c2 nvMs2 [abiWOwnerKey] nvIx2 abiVaultPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide +kernel)
    intro m hm a ha
    simp only [nvMs2, vault7Metas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Option.some.inj (ha.symm.trans st1.hc2Dex), st0.hD1Sz]
      decide
    · rw [Option.some.inj (ha.symm.trans st1.hp2), st1.hP2Sz]
      decide
    · rw [st1.hc2AdmSz a ha]
      decide
    · rw [Option.some.inj (ha.symm.trans st1.hc2Usr)]
      decide +kernel
    · rw [Option.some.inj (ha.symm.trans st1.hc2Mnt)]
      decide +kernel
    · rw [Option.some.inj (ha.symm.trans st1.hc2Vlt), st0.hV1Sz]
      decide
    · rw [st1.hc2TokNone] at ha
      cases ha
  have hL2 : VaultLive c2 nvMs2 := by
    refine ⟨?_, ?_⟩
    · intro k hWr a ha
      simp [nvMs2, vault7Metas, metaIsWritable] at hWr
      rcases hWr with rfl | rfl | rfl | rfl
      · rw [Option.some.inj (ha.symm.trans st1.hc2Dex), st0.hD1Lam]
        decide
      · rw [Option.some.inj (ha.symm.trans st1.hp2), st1.hP2Lam]
        decide
      · rw [Option.some.inj (ha.symm.trans st1.hc2Usr)]
        decide +kernel
      · rw [Option.some.inj (ha.symm.trans st1.hc2Vlt)]
        exact st0.hV1Lam
    · intro k hWr a ha hOwn _ hNat
      simp [nvMs2, vault7Metas, metaIsWritable] at hWr
      rcases hWr with rfl | rfl | rfl | rfl
      · rw [Option.some.inj (ha.symm.trans st1.hc2Dex), st0.hD1Own] at hOwn
        exact absurd hOwn (by decide)
      · rw [Option.some.inj (ha.symm.trans st1.hp2), st1.hP2Own] at hOwn
        exact absurd hOwn (by decide)
      · rw [Option.some.inj (ha.symm.trans st1.hc2Usr)] at hNat
        exact absurd (by decide +kernel : openUserTokAcct.splIsNative = 0) hNat
      · rw [Option.some.inj (ha.symm.trans st1.hc2Vlt)] at hNat
        exact absurd st0.hV1Nat hNat
  have hSc2 : vaultPdaScoped abiVaultPid abiDexKey abiVaultKey 255 nvMs2 :=
    abi_vaultPdaScoped fun m hm => by
      simp only [nvMs2, vault7Metas, List.getElem?_cons_zero, Option.some.injEq] at hm
      exact congrArg TxAccMeta.key hm.symm
  have hSpl2 : SplTransferFacts openUserTokAcct abiMintAcct v1 abiWMintKey abiWOwnerKey 100_000 6 :=
    ⟨by decide +kernel, by decide +kernel, st0.hV1Own, by decide +kernel, by decide +kernel, st0.hV1Sz,
      by decide +kernel, by decide +kernel, by decide +kernel, st0.hV1St,
      by decide +kernel, st0.hV1Mint, by decide +kernel, st0.hV1Nat, by decide +kernel,
      Or.inl (by decide +kernel), by decide +kernel,
      by
        rw [st0.hV1Amt0]
        decide,
      by decide +kernel, st0.hV1Exec⟩
  obtain ⟨t2, hDisp2, hFr2Dirty, hNonBal2⟩ :=
    nv_depositCol_fwd hS2 st1.hc2Dex st1.hp2 st1.hc2Vlt st1.hc2Usr st1.hc2Mnt st0.hD1Own st0.hD1Sz st0.hD1Struct
      st1.hP2Own st1.hP2Sz st1.hP2Mag st1.hP2Dex st1.hP2Cap hSpl2
  have hOk2 : coreOk c2 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2 = true := coreOk_of_ok hDisp2
  have hInv3 : coreChainLedgerInv c3 abiVaultPid abiDexKey abiVaultKey :=
    (core_step_preserves_ledger st1.hInv2 hS2 hL2 hNe22 hNoSg hSc2).1
  obtain ⟨dex2, pfl2, auth2, tokA2, mint2, vault2, tok2, rest2, d3, p3,
    hMs2, _, _, _, _, _, _, hd3, hD3Read, _, hp3, ⟨hP3Hdr, hP3Legs⟩, hFr2, hSpl2Post⟩ :=
    depositCollateralBooksAndOwner_proved c2 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2
      hS2 hL2 hNe22 (by decide) (by decide) hOk2
  simp only [nvMs2, vault7Metas, stdVaultMs, List.cons.injEq] at hMs2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs2
  obtain ⟨_, ⟨⟨u3, hu3, _, hU3Amt⟩, ⟨v3, hv3, _, hV3Amt⟩⟩, hSplFr2⟩ := hSpl2Post rfl
  simp only [↓reduceIte] at hu3 hU3Amt hv3 hV3Amt hSplFr2
  have hAmt2 : byteArrayReadU64 nvIx2 1 = 100_000 := by decide +kernel
  have hVb1 : (Dex.readBytes d1.data).vaultBalance = 0 := congrArg Dex.vaultBalance st0.hD1Struct
  have hTc1 : (Dex.readBytes d1.data).totalCapital = 0 := congrArg Dex.totalCapital st0.hD1Struct
  have hTi1 : (Dex.readBytes d1.data).totalInsurance = 0 := congrArg Dex.totalInsurance st0.hD1Struct
  have hTr1 : (Dex.readBytes d1.data).totalResidual = 0 := congrArg Dex.totalResidual st0.hD1Struct
  have hTf1 : (Dex.readBytes d1.data).totalRewards = 0 := congrArg Dex.totalRewards st0.hD1Struct
  have hTb1 : (Dex.readBytes d1.data).totalBuffer = 0 := congrArg Dex.totalBuffer st0.hD1Struct
  have hD3Eq : Dex.readBytes d3.data =
      { Dex.readBytes d1.data with vaultBalance := 100_000, totalCapital := 100_000 } := by
    dsimp only at hD3Read
    rw [hD3Read, AgaveAuto.acctOrEmpty_eq_of_lookup st1.hc2Dex, hAmt2, hVb1, hTc1]
    rfl
  have hSum3 : dexBucketSum (Dex.readBytes d3.data) = 100_000 := by
    unfold dexBucketSum
    rw [hD3Eq]
    dsimp only
    rw [hTi1, hTr1, hTf1, hTb1]
    decide
  have hV3AmtEq : v3.splAmount = 100_000 := by
    rw [hV3Amt, AgaveAuto.acctOrEmpty_eq_of_lookup st1.hc2Vlt, st0.hV1Amt0, hAmt2]
    rfl
  have hU3AmtEq : u3.splAmount = 100_000 := by
    rw [hU3Amt, AgaveAuto.acctOrEmpty_eq_of_lookup st1.hc2Usr, hAmt2]
    decide +kernel
  have hP3HdrEq : PortfolioHeader.readBytes p3.data =
      { PortfolioHeader.readBytes p2.data with capital := 100_000 } := by
    dsimp only at hP3Hdr
    rw [hP3Hdr, AgaveAuto.acctOrEmpty_eq_of_lookup st1.hp2, st1.hP2Cap, hAmt2]
    rfl
  have hC3EqCommit : c3 = commitTx c2 nvMs2 [abiWOwnerKey] t2 := runCore_of_dispatch_ok hDisp2
  have hd3c : c3.accts abiDexKey = some d3 := hd3
  have hp3c : c3.accts abiWPflKey = some p3 := hp3
  have hu3c : c3.accts abiWDestKey = some u3 := hu3
  have hv3c : c3.accts abiVaultKey = some v3 := hv3
  have hD3Hdr := commitTx_hdr_preserved hS2 hFr2Dirty ⟨0, by decide⟩ (by decide) st1.hc2Dex (hC3EqCommit ▸ hd3c)
  have hP3HdrInfo := commitTx_hdr_preserved hS2 hFr2Dirty ⟨1, by decide⟩ (by decide) st1.hp2 (hC3EqCommit ▸ hp3c)
  have hU3Hdr := commitTx_hdr_preserved hS2 hFr2Dirty ⟨3, by decide⟩ (by decide) st1.hc2Usr (hC3EqCommit ▸ hu3c)
  have hV3Hdr := commitTx_hdr_preserved hS2 hFr2Dirty ⟨5, by decide⟩ (by decide) st1.hc2Vlt (hC3EqCommit ▸ hv3c)
  have hU3Spl := commitTx_nonBal_spl_preserved hS2 hFr2Dirty ⟨3, by decide⟩ (by decide) st1.hc2Usr
    (hC3EqCommit ▸ hu3c) (by decide +kernel) (hNonBal2 ⟨3, by decide⟩ (Or.inl rfl))
  have hV3Spl := commitTx_nonBal_spl_preserved hS2 hFr2Dirty ⟨5, by decide⟩ (by decide) st1.hc2Vlt
    (hC3EqCommit ▸ hv3c) st0.hV1Sz (hNonBal2 ⟨5, by decide⟩ (Or.inr rfl))
  have hc3Mnt : c3.accts abiWMintKey = some abiMintAcct :=
    hSplFr2 abiWMintKey abiMintAcct (by decide) (by decide) (by decide) (by decide) st1.hc2Mnt
  have hc3AdmSz : ∀ aA, c3.accts abiWOwnerKey = some aA → aA.data.size = 0 := by
    intro aA haA
    cases hA2 : c2.accts abiWOwnerKey with
    | none => exact (hFr2.2 abiWOwnerKey (by decide) (by decide) (by decide) (by decide) hA2 aA haA).2
    | some a2 =>
      obtain ⟨a', ha', _, hDataEq⟩ := hFr2.1 abiWOwnerKey a2 (by decide) (by decide) (by decide) (by decide) hA2
      rw [Option.some.inj (haA.symm.trans ha'), hDataEq, st1.hc2AdmSz a2 hA2]
  have hc3TokSz : ∀ aT, c3.accts splTokenProgId = some aT → aT.data.size = 0 := fun aT haT =>
    (hFr2.2 splTokenProgId (by decide) (by decide) (by decide) (by decide) st1.hc2TokNone aT haT).2
  exact ⟨hS2, hL2, hSc2, hOk2, d3, p3, u3, v3,
    ⟨hd3c, hp3c, hu3c, hv3c, hD3Eq, hSum3, hV3AmtEq, hU3AmtEq, hP3HdrEq,
      fun j hj => by
        rw [hP3Legs j hj, AgaveAuto.acctOrEmpty_eq_of_lookup st1.hp2]
        exact st1.hP2Legs j hj,
      hD3Hdr.1, hD3Hdr.2.2.1, hD3Hdr.2.2.2,
      hP3HdrInfo.1, hP3HdrInfo.2.2.1, hP3HdrInfo.2.2.2,
      hU3Hdr.1, hU3Hdr.2.1, hU3Hdr.2.2.1, hU3Hdr.2.2.2,
      hU3Spl.1.trans (by decide +kernel), hU3Spl.2.1.trans (by decide +kernel), hU3Spl.2.2.trans (by decide +kernel),
      hV3Hdr.1, hV3Hdr.2.1, hV3Hdr.2.2.1, hV3Hdr.2.2.2, hV3Spl.1.trans st0.hV1Nat,
      hc3Mnt, hc3AdmSz, hc3TokSz, hInv3⟩⟩

private theorem nv_step3_run {c1 c2 c3 : Chain} {d1 v1 p2 d3 p3 u3 v3 : ChainAcct}
    (st0 : Step0State c1 d1 v1) (st1 : Step1State c2 d1 v1 p2) (st2 : Step2State c3 d1 v1 p2 d3 p3 u3 v3) :
    let c4 := runCore c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx3
    LocalTxSetup c3 nvMs2 [abiWOwnerKey] nvIx3 abiVaultPid ∧
    VaultLive c3 nvMs2 ∧
    coreOk c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx3 = true ∧
    coreChainLedgerInv c4 abiVaultPid abiDexKey abiVaultKey ∧
    ∃ d4 v4, c4.accts abiDexKey = some d4 ∧ c4.accts abiVaultKey = some v4 ∧
      dexBucketSum (Dex.readBytes d4.data) = 60_000 ∧
      dexBucketSum (Dex.readBytes d4.data) ≤ v4.splAmount.toNat := by
  intro c4
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide
  have hNoSg : abiVaultKey ∉ [abiWOwnerKey] := by decide
  have hSc2 : vaultPdaScoped abiVaultPid abiDexKey abiVaultKey 255 nvMs2 :=
    abi_vaultPdaScoped fun m hm => by
      simp only [nvMs2, vault7Metas, List.getElem?_cons_zero, Option.some.injEq] at hm
      exact congrArg TxAccMeta.key hm.symm
  have hS3 : LocalTxSetup c3 nvMs2 [abiWOwnerKey] nvIx3 abiVaultPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide +kernel)
    intro m hm a ha
    simp only [nvMs2, vault7Metas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Option.some.inj (ha.symm.trans st2.hd3), st2.hD3Sz, st0.hD1Sz]
      decide
    · rw [Option.some.inj (ha.symm.trans st2.hp3), st2.hP3Sz, st1.hP2Sz]
      decide
    · rw [st2.hc3AdmSz a ha]
      decide
    · rw [Option.some.inj (ha.symm.trans st2.hu3), st2.hU3Sz]
      decide +kernel
    · rw [Option.some.inj (ha.symm.trans st2.hc3Mnt)]
      decide +kernel
    · rw [Option.some.inj (ha.symm.trans st2.hv3), st2.hV3Sz, st0.hV1Sz]
      decide
    · rw [st2.hc3TokSz a ha]
      decide
  have hL3 : VaultLive c3 nvMs2 := by
    refine ⟨?_, ?_⟩
    · intro k hWr a ha
      simp [nvMs2, vault7Metas, metaIsWritable] at hWr
      rcases hWr with rfl | rfl | rfl | rfl
      · rw [Option.some.inj (ha.symm.trans st2.hd3), st2.hD3Lam, st0.hD1Lam]
        decide
      · rw [Option.some.inj (ha.symm.trans st2.hp3), st2.hP3Lam, st1.hP2Lam]
        decide
      · rw [Option.some.inj (ha.symm.trans st2.hu3), st2.hU3Lam]
        decide +kernel
      · rw [Option.some.inj (ha.symm.trans st2.hv3), st2.hV3Lam]
        exact st0.hV1Lam
    · intro k hWr a ha hOwn _ hNat
      simp [nvMs2, vault7Metas, metaIsWritable] at hWr
      rcases hWr with rfl | rfl | rfl | rfl
      · rw [Option.some.inj (ha.symm.trans st2.hd3), st2.hD3Own, st0.hD1Own] at hOwn
        exact absurd hOwn (by decide)
      · rw [Option.some.inj (ha.symm.trans st2.hp3), st2.hP3Own, st1.hP2Own] at hOwn
        exact absurd hOwn (by decide)
      · rw [Option.some.inj (ha.symm.trans st2.hu3)] at hNat
        exact absurd st2.hU3Nat hNat
      · rw [Option.some.inj (ha.symm.trans st2.hv3)] at hNat
        exact absurd st2.hV3Nat hNat
  obtain ⟨d3', v3', hd3', _, _, _, _, _, hv3', hV3Own', hV3Sz', hV3St', hV3Mint', hV3SOwn', hV3Del', _, _, _⟩ :=
    st2.hInv3.1
  have hD3Eq' : d3' = d3 := Option.some.inj (hd3'.symm.trans st2.hd3)
  have hV3Eq' : v3' = v3 := Option.some.inj (hv3'.symm.trans st2.hv3)
  subst d3'
  subst v3'
  have hD1Mag : (Dex.readBytes d1.data).magic = MAGIC_DEX := congrArg Dex.magic st0.hD1Struct
  have hD1Mint : (Dex.readBytes d1.data).quoteMint = abiWMintKey := congrArg Dex.quoteMint st0.hD1Struct
  have hD1Vp : (Dex.readBytes d1.data).vaultPda = abiVaultKey := congrArg Dex.vaultPda st0.hD1Struct
  have hD1Dec : (Dex.readBytes d1.data).decimals = 6 := congrArg Dex.decimals st0.hD1Struct
  have hD1Bump : (Dex.readBytes d1.data).vaultBump = 255 := congrArg Dex.vaultBump st0.hD1Struct
  have hTi1 : (Dex.readBytes d1.data).totalInsurance = 0 := congrArg Dex.totalInsurance st0.hD1Struct
  have hTr1 : (Dex.readBytes d1.data).totalResidual = 0 := congrArg Dex.totalResidual st0.hD1Struct
  have hTf1 : (Dex.readBytes d1.data).totalRewards = 0 := congrArg Dex.totalRewards st0.hD1Struct
  have hTb1 : (Dex.readBytes d1.data).totalBuffer = 0 := congrArg Dex.totalBuffer st0.hD1Struct
  have hReady3 : FlatReady abiVaultPid abiDexKey abiWOwnerKey abiWMintKey abiVaultKey
      d3 p3 v3 abiMintAcct u3 40_000 6 255 := by
    refine ⟨st2.hD3Own.trans st0.hD1Own, st2.hD3Sz.trans st0.hD1Sz,
      (congrArg Dex.magic st2.hD3Eq).trans hD1Mag,
      (congrArg Dex.quoteMint st2.hD3Eq).trans hD1Mint,
      (congrArg Dex.vaultPda st2.hD3Eq).trans hD1Vp,
      (congrArg Dex.decimals st2.hD3Eq).trans hD1Dec,
      (congrArg Dex.vaultBump st2.hD3Eq).trans hD1Bump,
      by
        rw [st2.hD3Eq]
        dsimp only
        decide,
      by
        rw [st2.hD3Eq]
        dsimp only
        decide,
      st2.hP3Own.trans st1.hP2Own, st2.hP3Sz.trans st1.hP2Sz,
      (congrArg PortfolioHeader.magic st2.hP3HdrEq).trans st1.hP2Mag,
      (congrArg PortfolioHeader.dex st2.hP3HdrEq).trans st1.hP2Dex,
      (congrArg PortfolioHeader.owner st2.hP3HdrEq).trans st1.hP2Owner,
      by decide,
      by
        rw [st2.hP3HdrEq]
        dsimp only
        decide,
      by
        rw [st2.hP3HdrEq]
        dsimp only
        rw [st1.hP2Lk]
        decide,
      by
        rw [st2.hP3HdrEq]
        dsimp only
        rw [st1.hP2Im, st1.hP2Lk]
        decide,
      fun j hj => st2.hP3Legs j hj,
      ⟨hV3Own', by decide +kernel, st2.hU3Own.trans (by decide +kernel),
        hV3Sz', by decide +kernel, st2.hU3Sz.trans (by decide +kernel),
        by decide +kernel, by decide +kernel, hV3St', st2.hU3St,
        hV3Mint'.trans ((congrArg Dex.quoteMint st2.hD3Eq).trans hD1Mint), st2.hU3Mint,
        st2.hV3Nat, st2.hU3Nat, hV3SOwn', Or.inl (by
          rw [hV3Del']
          decide),
        by
          rw [st2.hV3AmtEq]
          decide,
        by
          rw [st2.hU3AmtEq]
          decide,
        st2.hV3Exec.trans st0.hV1Exec, st2.hU3Exec.trans (by decide +kernel)⟩,
      concreteTypedWorld.hVaultDerived, concreteTypedWorld.hVaultOff⟩
  have hFunded3 : ExitViewAuto.Funded c3 nvMs2 := by
    intro i hWr
    rcases i with ⟨iv, hi⟩
    have hCases : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 := by
      simp [nvMs2, vault7Metas] at hi
      omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (c3.acctOrEmpty abiDexKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup st2.hd3, st2.hD3Lam, st0.hD1Lam]
      decide
    · change (c3.acctOrEmpty abiWPflKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup st2.hp3, st2.hP3Lam, st1.hP2Lam]
      decide
    · exact absurd hWr (by simp [nvMs2, vault7Metas, metaIsWritable])
    · change (c3.acctOrEmpty abiWDestKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup st2.hu3, st2.hU3Lam]
      decide +kernel
    · change metaIsWritable nvMs2 abiWMintKey = true at hWr
      exact absurd hWr (by decide)
    · change (c3.acctOrEmpty abiVaultKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup st2.hv3, st2.hV3Lam]
      exact st0.hV1Lam
    · change metaIsWritable nvMs2 splTokenProgId = true at hWr
      exact absurd hWr (by decide)
  have hReady3C : FlatReady abiVaultPid abiDexKey abiWOwnerKey abiWMintKey abiVaultKey
      (c3.acctOrEmpty abiDexKey) (c3.acctOrEmpty abiWPflKey) (c3.acctOrEmpty abiVaultKey)
      (c3.acctOrEmpty abiWMintKey) (c3.acctOrEmpty abiWDestKey) 40_000 6 255 := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup st2.hd3, AgaveAuto.acctOrEmpty_eq_of_lookup st2.hp3,
      AgaveAuto.acctOrEmpty_eq_of_lookup st2.hv3, AgaveAuto.acctOrEmpty_eq_of_lookup st2.hc3Mnt,
      AgaveAuto.acctOrEmpty_eq_of_lookup st2.hu3]
    exact hReady3
  have hMsW : nvMs2 = Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas
      abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey := rfl
  have hS3W : LocalTxSetup c3
      (Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas
        abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
      [abiWOwnerKey] nvIx3 abiVaultPid := hMsW ▸ hS3
  have hFunded3W : ExitViewAuto.Funded c3
      (Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas
        abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey) := hMsW ▸ hFunded3
  obtain ⟨t3, hExit3, _, _, _, _, _, _⟩ :=
    op7_flat_withdraw_exists (P := witPolicy) hS3W (fun _ _ => ⟨trivial, id⟩) hFunded3W
      hReady3C (by decide) (by decide) (by decide +kernel)
  have hOk3 : coreOk c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx3 = true := by
    rw [hMsW]
    exact coreOk_of_ok hExit3.run
  have hInv4 : coreChainLedgerInv c4 abiVaultPid abiDexKey abiVaultKey :=
    (core_step_preserves_ledger st2.hInv3 hS3 hL3 hNe22 hNoSg hSc2).1
  obtain ⟨dex3, pfl3, auth3, tokA3, mint3, vault3, tok3, rest3, d4, _,
    hMs3, _, _, _, _, _, _, hd4, hD4Read, _, _, _, _, hSpl3Post⟩ :=
    withdrawCollateralBooksAndOwner_proved c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx3
      hS3 hL3 hNe22 (by decide) (by decide) hOk3
  simp only [nvMs2, vault7Metas, stdVaultMs, List.cons.injEq] at hMs3
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs3
  obtain ⟨_, ⟨⟨v4, hv4, _, _⟩, _⟩, _⟩ := hSpl3Post rfl
  have hAmt3 : byteArrayReadU64 nvIx3 1 = 40_000 := by decide +kernel
  have hD4Eq : Dex.readBytes d4.data =
      { Dex.readBytes d1.data with vaultBalance := 60_000, totalCapital := 60_000 } := by
    dsimp only at hD4Read
    rw [hD4Read, AgaveAuto.acctOrEmpty_eq_of_lookup st2.hd3, st2.hD3Eq, hAmt3]
    dsimp only
    rfl
  have hSum4 : dexBucketSum (Dex.readBytes d4.data) = 60_000 := by
    unfold dexBucketSum
    rw [hD4Eq]
    dsimp only
    rw [hTi1, hTr1, hTf1, hTb1]
    decide
  have hV4Le : dexBucketSum (Dex.readBytes d4.data) ≤ v4.splAmount.toNat := by
    obtain ⟨d4', v4', hd4', _, _, _, _, _, hv4', _, _, _, _, _, _, _, _, hLe4⟩ := hInv4.1
    rw [Option.some.inj (hd4'.symm.trans hd4), Option.some.inj (hv4'.symm.trans hv4)] at hLe4
    exact hLe4
  exact ⟨hS3, hL3, hOk3, hInv4, d4, v4, hd4, hv4, hSum4, hV4Le⟩

/-! ### 4. C13 Non-Vacuity Witness (`CoreBucketVaultLedgerNV`) -/

theorem coreBucketVaultLedgerNV_proved : CoreBucketVaultLedgerNV := by
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide
  have hNoSg : abiVaultKey ∉ [abiWOwnerKey] := by decide
  obtain ⟨hOk0, d1, v1, hSum1, st0⟩ := nv_step0_run
  obtain ⟨hS1, hL1, hSc1, hOk1, p2, st1⟩ := nv_step1_run st0
  obtain ⟨hS2, hL2, hSc2, hOk2, d3, p3, u3, v3, st2⟩ := nv_step2_run st0 st1
  obtain ⟨hS3, hL3, hOk3, hInv4, d4, v4, hd4, hv4, hSum4, hV4Le⟩ := nv_step3_run st0 st1 st2
  refine ⟨nvC0, abiVaultPid, abiDexKey, abiWOwnerKey, abiWMintKey, abiVaultKey, 255,
    abiWPflKey, abiWOwnerKey, abiWDestKey, systemProgId,
    nvIx0, nvIx1, nvIx2, nvIx3, d1, v1, d3, v3, d4, v4, ?_⟩
  have hMs0Eq : initDexMetas abiDexKey abiWOwnerKey abiWMintKey abiVaultKey splTokenProgId systemProgId = nvMs0 := rfl
  have hMs1Eq : initPortfolioMetas abiDexKey abiWPflKey abiWOwnerKey = nvMs1 := rfl
  have hMs2Eq : vault7Metas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey = nvMs2 := rfl
  dsimp only
  rw [hMs0Eq, hMs1Eq, hMs2Eq]
  exact ⟨hNe22, nvS0, nvL0, by decide, by decide, hOk0, st0.hd1, st0.hv1, hSum1, st0.hV1Amt0, st0.hInv1,
    hS1, hL1, hNoSg, hSc1, by decide, by decide, hOk1, st1.hInv2,
    hS2, hL2, hNoSg, hSc2, by decide, by decide, hOk2, st2.hd3, st2.hv3, by
      have h := st2.hSum3
      omega,
    st2.hInv3,
    hS3, hL3, hNoSg, hSc2, by decide, by decide, hOk3, hd4, hv4, by omega, by
      have h := st2.hSum3
      omega,
    hV4Le, hInv4⟩

end Percolator.Core.Proofs
