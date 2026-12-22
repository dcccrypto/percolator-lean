import Percolator.Verify.CoreGenesisTraceWitnessBase

/-!
# Concrete Multi-Step Genesis Witnesses on `CorePostGenesisTrace` (`percolator-lean#229`, `#247`)

Two end-to-end concrete witnesses over REAL compiled `Percolator.Core.dispatch` on
`concreteTypedWorld`:
1. **`coreGenesisTrace_5step_witness`:** Live 5-transaction chain from pre-Genesis `gwC0`:
   `InitDex` (Op 0, `CoreGenesisInit`) → `CreateMarket` (Op 2, `MAGIC_MARKET`, `STATUS_ACTIVE`) →
   `InitPortfolio` (Op 5, `activeLegCount = 0`) → `DepositCollateral 100_000` (Op 6, buckets =
   SPL = `100_000`) → `WithdrawCollateral 40_000` (Op 7, buckets = SPL = `60_000`), instantiating
   `coreGenesisTrace_safety` end-to-end with zero per-step reserve or `NativeAccounting` premises.
2. **`corePostGenesisTrace_active_leg_witness`:** Live active-1-leg portfolio chain (`openChain`,
   `activeLegCount = 1`, `totalIm = 500_000`, `totalMm = 280_000`, `totalLockedMm = 280_000`)
   executing `WithdrawCollateral 40_000` (Op 7 with live open-leg IM mark check) followed by an
   `.idle` clock tick on `CorePostGenesisTrace`, instantiating `CorePostGenesisTrace.safety_nonNative`.
-/

set_option autoImplicit false

namespace Percolator.Verify.CoreGenesisTraceWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.TypedAccounts Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Proofs Percolator.Core.Abi
open Percolator.Core.SimpleOps Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.AbstractSimpleSpecs (zeroDex)
open Percolator.Verify.PromiseCoreWaveHandlers (slotKey TokenOp DirectOp)
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.LedgerTraceNonNative
open Percolator.Verify.CoreGenesisLedgerTrace
open Percolator.Verify.CoreGenesisTraceWitnessBase
open Percolator.Verify.PromiseCoreFlatWithdrawFwd (FlatReady op7_flat_withdraw_exists)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (witPolicy)

/-! ## 1. Step 2 (`InitPortfolio`) & Step 3 (`DepositCollateral 100_000`) on `CorePostGenesisTrace` -/

private structure GwStep2State (c : Chain) (d v p : ChainAcct) : Prop where
  hp : c.accts abiWPflKey = some p
  hPOwn : p.owner = abiVaultPid
  hPSz : p.data.size = PflOff.size.toNat
  hPLam : p.lamports = 1
  hPMag : (PortfolioHeader.readBytes p.data).magic = MAGIC_PORTFOLIO
  hPDex : (PortfolioHeader.readBytes p.data).dex = abiDexKey
  hPOwner : (PortfolioHeader.readBytes p.data).owner = abiWOwnerKey
  hPCap : (PortfolioHeader.readBytes p.data).capital = 0
  hPLk : (PortfolioHeader.readBytes p.data).totalLockedMm = 0
  hPMm : (PortfolioHeader.readBytes p.data).totalMm = 0
  hPIm : (PortfolioHeader.readBytes p.data).totalIm = 0
  hPLegs : ∀ j, j < MAX_LEGS.toNat → (legAt p.data j).active = 0
  hDex : c.accts abiDexKey = some d
  hVlt : c.accts abiVaultKey = some v
  hUsr : c.accts abiWDestKey = some openUserTokAcct
  hMnt : c.accts abiWMintKey = some abiMintAcct
  hTokNone : c.accts splTokenProgId = none
  hAdmSz : ∀ aA, c.accts abiWOwnerKey = some aA → aA.data.size = 0

private structure GwStep3State (c : Chain) (d2 v1 p3 d4 p4 u4 v4 : ChainAcct) : Prop where
  hd4 : c.accts abiDexKey = some d4
  hp4 : c.accts abiWPflKey = some p4
  hu4 : c.accts abiWDestKey = some u4
  hv4 : c.accts abiVaultKey = some v4
  hD4Eq : Dex.readBytes d4.data =
    { Dex.readBytes d2.data with vaultBalance := 100_000, totalCapital := 100_000 }
  hSum4 : dexBucketSum (Dex.readBytes d4.data) = 100_000
  hV4AmtEq : v4.splAmount = 100_000
  hU4AmtEq : u4.splAmount = 100_000
  hP4HdrEq : PortfolioHeader.readBytes p4.data =
    { PortfolioHeader.readBytes p3.data with capital := 100_000 }
  hP4Legs : ∀ j, j < MAX_LEGS.toNat → (legAt p4.data j).active = 0
  hD4Lam : d4.lamports = d2.lamports
  hD4Own : d4.owner = d2.owner
  hD4Sz : d4.data.size = d2.data.size
  hP4Lam : p4.lamports = p3.lamports
  hP4Own : p4.owner = p3.owner
  hP4Sz : p4.data.size = p3.data.size
  hU4Lam : u4.lamports = openUserTokAcct.lamports
  hU4Exec : u4.executable = openUserTokAcct.executable
  hU4Own : u4.owner = openUserTokAcct.owner
  hU4Sz : u4.data.size = openUserTokAcct.data.size
  hU4Nat : u4.splIsNative = 0
  hU4St : u4.splState = 1
  hU4Mint : u4.splMint = abiWMintKey
  hV4Lam : v4.lamports = v1.lamports
  hV4Exec : v4.executable = v1.executable
  hV4Own : v4.owner = v1.owner
  hV4Sz : v4.data.size = v1.data.size
  hV4Nat : v4.splIsNative = 0
  hMnt : c.accts abiWMintKey = some abiMintAcct
  hAdmSz : ∀ aA, c.accts abiWOwnerKey = some aA → aA.data.size = 0
  hTokSz : ∀ aT, c.accts splTokenProgId = some aT → aT.data.size = 0

private theorem gw_step2_initPortfolio {c1 c2 : Chain} {log1 : List StepRec} {d2 v1 : ChainAcct}
    (tr1 : CorePostGenesisTrace concreteTypedWorld c1 log1 c2)
    (st2 : GwStep1State c2 d2 v1 2) :
    ∃ t2 p3,
      let c3 := commitTx c2 nvMs1 [abiWOwnerKey] t2
      coreOk c2 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1 = true ∧
      c3 = runCore c2 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1 ∧
      CorePostGenesisTrace concreteTypedWorld c1 (log1 ++ [⟨.live .initPortfolio, c2, c3⟩]) c3 ∧
      GwStep2State c3 d2 v1 p3 := by
  have hS2 : LocalTxSetup c2 nvMs1 [abiWOwnerKey] nvIx1 abiVaultPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide +kernel)
    intro m hm a ha
    simp only [nvMs1, initPortfolioMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [Option.some.inj (ha.symm.trans st2.hd), st2.hDSz]
      decide
    · rw [Option.some.inj (ha.symm.trans st2.hPfl)]
      decide +kernel
    · rw [st2.hAdmSz a ha]
      decide
  have hL2 : Live c2 nvMs1 := by
    intro k hWr a ha
    have hk : k = abiWPflKey := by
      simp [nvMs1, initPortfolioMetas, metaIsWritable] at hWr
      exact hWr.symm
    subst hk
    rw [Option.some.inj (ha.symm.trans st2.hPfl)]
    decide
  have hD2Mag0 : byteArrayReadU32 d2.data 0 = MAGIC_DEX := congrArg Dex.magic st2.hDStruct
  obtain ⟨t2, hDisp2⟩ := nv_initPortfolio_fwd hS2 st2.hd st2.hDOwn st2.hDSz hD2Mag0 st2.hPfl rfl
    (by decide +kernel) (by decide +kernel)
  have hRun2 : handleInitPortfolio ACC_MEM_LO
      (serializeTx c2 nvMs1 [abiWOwnerKey] nvIx1 abiVaultPid) = .ok () t2 :=
    (Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route hS2 (by decide)).symm.trans hDisp2
  have hOk2 : coreOk c2 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1 = true := coreOk_of_ok hDisp2
  have hRc2 : runCore c2 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1 = commitTx c2 nvMs1 [abiWOwnerKey] t2 :=
    runCore_of_dispatch_ok hDisp2
  have hTr2 := CorePostGenesisTrace.core .initPortfolio tr1 hS2.bounds
    (defaultCpiHandler_satisfies_cpiPolicyAgave concreteTypedWorld.progId)
    (defaultCpiHandler_token2022NoOwnerEscalation concreteTypedWorld.progId)
    (gw_signed_ok fun k hk => by
      rw [List.mem_singleton.mp hk]
      decide)
    hRun2 (fun h => by cases h) (Or.inl ⟨by decide, by decide, by decide, by decide⟩)
  obtain ⟨_, _, _, _, _, p3, hMs1, _, _, _, _, hp3, hP3Own, hP3Sz, hP3Hdr, hP3Legs, hFr2⟩ :=
    initPortfolioFreshAndZeroLegs_proved.2 c2 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1
      hS2 hL2 (by decide) (by decide) hOk2
  simp only [nvMs1, initPortfolioMetas, List.cons.injEq] at hMs1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hMs1
  rw [hRc2] at hp3 hFr2
  have hP3Lam : p3.lamports = 1 := by
    obtain ⟨⟨bP, _, _, _⟩, hEff⟩ := Percolator.Verify.AbstractSimpleSpecs.initPortfolio_effect hS2.bounds hL2 hRun2
    obtain ⟨old, hOld, hOldSz, _, hFrP⟩ := hEff bP
    have hFrDirty : MemStackOr hS2.slots.sPre t2 (TxCommitFrame.dirtyData hS2.slots [⟨1, by decide⟩]) :=
      hFrP.weaken fun a ha => ⟨⟨1, by decide⟩, List.mem_singleton_self _, hS2.nonDup ⟨1, by decide⟩, by
        have hEqO : hS2.slots.acct ⟨1, by decide⟩ = old := AgaveAuto.acctOrEmpty_eq_of_lookup hOld
        have hEqD : bP.pflData = hS2.slots.dataPtr 1 := rfl
        rw [hEqD] at ha
        unfold inSpan at ha
        unfold inSpanNat
        dsimp only
        rw [hEqO, hOldSz]
        omega⟩
    exact (commitTx_hdr_preserved hS2 hFrDirty ⟨1, by decide⟩ (by decide) st2.hPfl hp3).1
  refine ⟨t2, p3, hOk2, hRc2.symm, hTr2, ⟨hp3, hP3Own, hP3Sz, hP3Lam,
    by rw [hP3Hdr], by rw [hP3Hdr], by rw [hP3Hdr],
    by
      rw [hP3Hdr]
      decide,
    by
      rw [hP3Hdr]
      decide,
    by
      rw [hP3Hdr]
      decide,
    by
      rw [hP3Hdr]
      decide,
    fun j hj => by
      rw [hP3Legs j hj]
      decide,
    (hFr2 abiDexKey (by decide) fun h => by
      rw [st2.hd] at h
      cases h).trans st2.hd,
    (hFr2 abiVaultKey (by decide) fun h => by
      rw [st2.hv] at h
      cases h).trans st2.hv,
    (hFr2 abiWDestKey (by decide) fun h => by
      rw [st2.hUsr] at h
      cases h).trans st2.hUsr,
    (hFr2 abiWMintKey (by decide) fun h => by
      rw [st2.hMnt] at h
      cases h).trans st2.hMnt,
    (hFr2 splTokenProgId (by decide) fun _ => by
      unfold nvMs1 initPortfolioMetas metaIsWritable
      decide).trans st2.hTokNone,
    fun aA haA => st2.hAdmSz aA ((hFr2 abiWOwnerKey (by decide) fun _ => by
      unfold nvMs1 initPortfolioMetas metaIsWritable
      decide).symm.trans haA)⟩⟩

private theorem gw_step3_deposit {c1 c2 c3 : Chain} {log2 : List StepRec} {d2 v1 p3 : ChainAcct}
    (tr2 : CorePostGenesisTrace concreteTypedWorld c1 log2 c3)
    (hInv3 : coreChainLedgerInv c3 abiVaultPid abiDexKey abiVaultKey)
    (st2 : GwStep1State c2 d2 v1 2) (st3 : GwStep2State c3 d2 v1 p3) :
    ∃ t3 d4 p4 u4 v4,
      let c4 := commitTx c3 nvMs2 [abiWOwnerKey] t3
      coreOk c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2 = true ∧
      c4 = runCore c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2 ∧
      CorePostGenesisTrace concreteTypedWorld c1 (log2 ++ [⟨.live .depositCollateral, c3, c4⟩]) c4 ∧
      GwStep3State c4 d2 v1 p3 d4 p4 u4 v4 := by
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide
  have hS3 : LocalTxSetup c3 nvMs2 [abiWOwnerKey] nvIx2 abiVaultPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide +kernel)
    intro m hm a ha
    simp only [nvMs2, vault7Metas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Option.some.inj (ha.symm.trans st3.hDex), st2.hDSz]
      decide
    · rw [Option.some.inj (ha.symm.trans st3.hp), st3.hPSz]
      decide
    · rw [st3.hAdmSz a ha]
      decide
    · rw [Option.some.inj (ha.symm.trans st3.hUsr)]
      decide +kernel
    · rw [Option.some.inj (ha.symm.trans st3.hMnt)]
      decide +kernel
    · rw [Option.some.inj (ha.symm.trans st3.hVlt), st2.hVSz]
      decide
    · rw [st3.hTokNone] at ha
      cases ha
  have hL3 : VaultLive c3 nvMs2 := by
    refine ⟨?_, ?_⟩
    · intro k hWr a ha
      simp [nvMs2, vault7Metas, metaIsWritable] at hWr
      rcases hWr with rfl | rfl | rfl | rfl
      · rw [Option.some.inj (ha.symm.trans st3.hDex), st2.hDLam]
        decide
      · rw [Option.some.inj (ha.symm.trans st3.hp), st3.hPLam]
        decide
      · rw [Option.some.inj (ha.symm.trans st3.hUsr)]
        decide +kernel
      · rw [Option.some.inj (ha.symm.trans st3.hVlt)]
        exact st2.hVLam
    · intro k hWr a ha hOwn _ hNat
      simp [nvMs2, vault7Metas, metaIsWritable] at hWr
      rcases hWr with rfl | rfl | rfl | rfl
      · rw [Option.some.inj (ha.symm.trans st3.hDex), st2.hDOwn] at hOwn
        exact absurd hOwn (by decide)
      · rw [Option.some.inj (ha.symm.trans st3.hp), st3.hPOwn] at hOwn
        exact absurd hOwn (by decide)
      · rw [Option.some.inj (ha.symm.trans st3.hUsr)] at hNat
        exact absurd (by decide +kernel : openUserTokAcct.splIsNative = 0) hNat
      · rw [Option.some.inj (ha.symm.trans st3.hVlt)] at hNat
        exact absurd st2.hVNat hNat
  obtain ⟨d3', v3', hd3', _, _, _, _, _, hv3', hV3Own, hV3Sz, hV3St, hV3Mint, _, _, _, _, _⟩ := hInv3.1
  have hD3Eq : d3' = d2 := Option.some.inj (hd3'.symm.trans st3.hDex)
  have hV3Eq : v3' = v1 := Option.some.inj (hv3'.symm.trans st3.hVlt)
  subst d3'
  subst v3'
  have hSpl3 : SplTransferFacts openUserTokAcct abiMintAcct v1 abiWMintKey abiWOwnerKey 100_000 6 :=
    ⟨by decide +kernel, by decide +kernel, hV3Own, by decide +kernel, by decide +kernel, hV3Sz,
      by decide +kernel, by decide +kernel, by decide +kernel, hV3St, by decide +kernel,
      hV3Mint.trans (congrArg Dex.quoteMint st2.hDStruct), by decide +kernel, st2.hVNat,
      by decide +kernel, Or.inl (by decide +kernel), by decide +kernel,
      by
        rw [st2.hVAmt0]
        decide,
      by decide +kernel, st2.hVExec⟩
  obtain ⟨t3, hDisp3, hFr3Dirty, hNonBal3⟩ := nv_depositCol_fwd hS3 st3.hDex st3.hp st3.hVlt
    st3.hUsr st3.hMnt st2.hDOwn st2.hDSz st2.hDStruct st3.hPOwn st3.hPSz st3.hPMag st3.hPDex
    st3.hPCap hSpl3
  have hRun3 : handleDepositCollateral ACC_MEM_LO
      (serializeTx c3 nvMs2 [abiWOwnerKey] nvIx2 abiVaultPid) = .ok () t3 :=
    (Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route hS3 (by decide)).symm.trans hDisp3
  have hOk3 : coreOk c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2 = true := coreOk_of_ok hDisp3
  have hRc3 : runCore c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2 = commitTx c3 nvMs2 [abiWOwnerKey] t3 :=
    runCore_of_dispatch_ok hDisp3
  have hTr3 := CorePostGenesisTrace.core .depositCollateral tr2 hS3.bounds
    (defaultCpiHandler_satisfies_cpiPolicyAgave concreteTypedWorld.progId)
    (defaultCpiHandler_token2022NoOwnerEscalation concreteTypedWorld.progId)
    (gw_signed_ok fun k hk => by
      rw [List.mem_singleton.mp hk]
      decide)
    hRun3 (fun h => by cases h) (Or.inr (Or.inl ⟨by
      unfold TokenOp
      decide, Or.inl rfl⟩))
  obtain ⟨dex3, pfl3, auth3, tokA3, mint3, vault3, tok3, rest3, d4, p4, hMs3, _, _, _, _, _, _, hd4, hD4Read,
    _, hp4, ⟨hP4Hdr, hP4Legs⟩, hFr3, hSpl3Post⟩ :=
    depositCollateralBooksAndOwner_proved c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2
      hS3 hL3 hNe22 (by decide) (by decide) hOk3
  simp only [nvMs2, vault7Metas, stdVaultMs, List.cons.injEq] at hMs3
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs3
  obtain ⟨_, ⟨⟨u4, hu4, _, hU4Amt⟩, ⟨v4, hv4, _, hV4Amt⟩⟩, hSplFr3⟩ := hSpl3Post rfl
  simp only [↓reduceIte] at hu4 hU4Amt hv4 hV4Amt hSplFr3
  rw [hRc3] at hd4 hp4 hu4 hv4 hFr3 hSplFr3
  have hAmt : byteArrayReadU64 nvIx2 1 = 100_000 := by decide +kernel
  have hVb2 : (Dex.readBytes d2.data).vaultBalance = 0 := congrArg Dex.vaultBalance st2.hDStruct
  have hTc2 : (Dex.readBytes d2.data).totalCapital = 0 := congrArg Dex.totalCapital st2.hDStruct
  have hTi2 : (Dex.readBytes d2.data).totalInsurance = 0 := congrArg Dex.totalInsurance st2.hDStruct
  have hTr2 : (Dex.readBytes d2.data).totalResidual = 0 := congrArg Dex.totalResidual st2.hDStruct
  have hTf2 : (Dex.readBytes d2.data).totalRewards = 0 := congrArg Dex.totalRewards st2.hDStruct
  have hTb2 : (Dex.readBytes d2.data).totalBuffer = 0 := congrArg Dex.totalBuffer st2.hDStruct
  have hD4Eq : Dex.readBytes d4.data =
      { Dex.readBytes d2.data with vaultBalance := 100_000, totalCapital := 100_000 } := by
    dsimp only at hD4Read
    rw [hD4Read, AgaveAuto.acctOrEmpty_eq_of_lookup st3.hDex, hAmt, hVb2, hTc2]
    rfl
  have hSum4 : dexBucketSum (Dex.readBytes d4.data) = 100_000 := by
    unfold dexBucketSum
    rw [hD4Eq]
    dsimp only
    rw [hTi2, hTr2, hTf2, hTb2]
    decide
  have hV4AmtEq : v4.splAmount = 100_000 := by
    rw [hV4Amt, AgaveAuto.acctOrEmpty_eq_of_lookup st3.hVlt, st2.hVAmt0, hAmt]
    rfl
  have hU4AmtEq : u4.splAmount = 100_000 := by
    rw [hU4Amt, AgaveAuto.acctOrEmpty_eq_of_lookup st3.hUsr, hAmt]
    decide +kernel
  have hP4HdrEq : PortfolioHeader.readBytes p4.data =
      { PortfolioHeader.readBytes p3.data with capital := 100_000 } := by
    dsimp only at hP4Hdr
    rw [hP4Hdr, AgaveAuto.acctOrEmpty_eq_of_lookup st3.hp, st3.hPCap, hAmt]
    rfl
  have hD4Hdr := commitTx_hdr_preserved hS3 hFr3Dirty ⟨0, by decide⟩ (by decide) st3.hDex hd4
  have hP4HdrI := commitTx_hdr_preserved hS3 hFr3Dirty ⟨1, by decide⟩ (by decide) st3.hp hp4
  have hU4Hdr := commitTx_hdr_preserved hS3 hFr3Dirty ⟨3, by decide⟩ (by decide) st3.hUsr hu4
  have hV4Hdr := commitTx_hdr_preserved hS3 hFr3Dirty ⟨5, by decide⟩ (by decide) st3.hVlt hv4
  have hU4Spl := commitTx_nonBal_spl_preserved hS3 hFr3Dirty ⟨3, by decide⟩ (by decide) st3.hUsr hu4
    (by decide +kernel) (hNonBal3 ⟨3, by decide⟩ (Or.inl rfl))
  have hV4Spl := commitTx_nonBal_spl_preserved hS3 hFr3Dirty ⟨5, by decide⟩ (by decide) st3.hVlt hv4
    st2.hVSz (hNonBal3 ⟨5, by decide⟩ (Or.inr rfl))
  have hMnt4 := hSplFr3 abiWMintKey abiMintAcct (by decide) (by decide) (by decide) (by decide) st3.hMnt
  have hAdm4 : ∀ aA, (commitTx c3 nvMs2 [abiWOwnerKey] t3).accts abiWOwnerKey = some aA →
      aA.data.size = 0 := by
    intro aA haA
    cases hA3 : c3.accts abiWOwnerKey with
    | none => exact (hFr3.2 abiWOwnerKey (by decide) (by decide) (by decide) (by decide) hA3 aA haA).2
    | some a3 =>
      obtain ⟨a', ha', _, hDataEq⟩ := hFr3.1 abiWOwnerKey a3 (by decide) (by decide) (by decide) (by decide) hA3
      rw [Option.some.inj (haA.symm.trans ha'), hDataEq, st3.hAdmSz a3 hA3]
  have hTok4 : ∀ aT, (commitTx c3 nvMs2 [abiWOwnerKey] t3).accts splTokenProgId = some aT →
      aT.data.size = 0 := fun aT haT =>
    (hFr3.2 splTokenProgId (by decide) (by decide) (by decide) (by decide) st3.hTokNone aT haT).2
  exact ⟨t3, d4, p4, u4, v4, hOk3, hRc3.symm, hTr3,
    ⟨hd4, hp4, hu4, hv4, hD4Eq, hSum4, hV4AmtEq, hU4AmtEq, hP4HdrEq,
      fun j hj => by
        rw [hP4Legs j hj, AgaveAuto.acctOrEmpty_eq_of_lookup st3.hp]
        exact st3.hPLegs j hj,
      hD4Hdr.1, hD4Hdr.2.2.1, hD4Hdr.2.2.2,
      hP4HdrI.1, hP4HdrI.2.2.1, hP4HdrI.2.2.2,
      hU4Hdr.1, hU4Hdr.2.1, hU4Hdr.2.2.1, hU4Hdr.2.2.2,
      hU4Spl.1.trans (by decide +kernel), hU4Spl.2.1.trans (by decide +kernel),
      hU4Spl.2.2.trans (by decide +kernel),
      hV4Hdr.1, hV4Hdr.2.1, hV4Hdr.2.2.1, hV4Hdr.2.2.2, hV4Spl.1.trans st2.hVNat,
      hMnt4, hAdm4, hTok4⟩⟩

/-! ## 2. End-to-End 5-Step Genesis Witness (`coreGenesisTrace_5step_witness`) -/

private theorem coreGenesisTrace_safety_proj {w : TypedWorld} {c0 c1 cN : Chain} {log : List StepRec}
    (funded0 : LedgerFunds c0) (gen : CoreGenesisInit w c0 c1)
    (hist : CorePostGenesisTrace w c1 log cN) :
    LedgerFunds cN ∧ coreChainLedgerInv cN w.progId w.dexKey w.vaultKey ∧
    dexBucketVaultSolvent cN w.progId w.dexKey w.vaultKey :=
  let h := coreGenesisTrace_safety funded0 gen hist
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem postGenesis_safety_nonNative_proj {w : TypedWorld} {c1 cN : Chain} {log : List StepRec}
    (hist : CorePostGenesisTrace w c1 log cN)
    (live : LiveLedger c1) (nonNative : NonNativeSplLedger c1) (inv1 : w.Inv c1) :
    NonNativeVault w c1 ∧ LedgerFunds cN ∧
    coreChainLedgerInv cN w.progId w.dexKey w.vaultKey :=
  let h := CorePostGenesisTrace.safety_nonNative hist live nonNative inv1
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem mkCoreWithdrawStep {w : TypedWorld} {c1 c : Chain} {log : List StepRec}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {t : SvmState}
    (tr : CorePostGenesisTrace w c1 log c)
    (hB : AgaveTxBounds c ms sg ix)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hRun : handleWithdrawCollateral ACC_MEM_LO (serializeTx c ms sg ix w.progId) = .ok () t)
    (hSeed : w.VaultSeedScope .withdrawCollateral ms)
    (hTok : slotKey ms 6 = splTokenProgId) :
    CorePostGenesisTrace w c1 (log ++ [⟨.live .withdrawCollateral, c, commitTx c ms sg t⟩])
      (commitTx c ms sg t) :=
  CorePostGenesisTrace.core .withdrawCollateral tr hB
    (defaultCpiHandler_satisfies_cpiPolicyAgave w.progId)
    (defaultCpiHandler_token2022NoOwnerEscalation w.progId)
    hSig hRun hSeed (Or.inr (Or.inl ⟨by
      unfold TokenOp
      decide, Or.inl hTok⟩))

/-- **5-Step Concrete Genesis-to-Trace Witness (`percolator-lean#229`, `#247`):**
    Executes `InitDex` (Op 0, `CoreGenesisInit`) → `CreateMarket` (Op 2, active market) →
    `InitPortfolio` (Op 5, zero-leg portfolio) → `DepositCollateral 100_000` (Op 6) →
    `WithdrawCollateral 40_000` (Op 7) on REAL compiled `Percolator.Core.dispatch`, and
    instantiates `coreGenesisTrace_safety` end-to-end with zero per-step reserve or
    `NativeAccounting` premises. -/
theorem coreGenesisTrace_5step_witness :
    let c1 := runCore gwC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0
    ∃ (gen : CoreGenesisInit concreteTypedWorld gwC0 c1)
      (c2 c3 c4 c5 : Chain) (m2 d4 d5 v5 : ChainAcct),
      let log : List StepRec :=
        [⟨.live .createMarket, c1, c2⟩,
         ⟨.live .initPortfolio, c2, c3⟩,
         ⟨.live .depositCollateral, c3, c4⟩,
         ⟨.live .withdrawCollateral, c4, c5⟩]
      gen.ms = nvMs0 ∧
      CorePostGenesisTrace concreteTypedWorld c1 log c5 ∧
      c2.accts abiWMktKey = some m2 ∧
      (Market.readBytes m2.data).magic = MAGIC_MARKET ∧
      (Market.readBytes m2.data).status = STATUS_ACTIVE ∧
      coreOk c2 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1 = true ∧
      c3 = runCore c2 abiVaultPid nvMs1 [abiWOwnerKey] nvIx1 ∧
      coreOk c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2 = true ∧
      c4 = runCore c3 abiVaultPid nvMs2 [abiWOwnerKey] nvIx2 ∧
      byteArrayReadU64 nvIx2 1 = 100_000 ∧
      c4.accts abiDexKey = some d4 ∧
      dexBucketSum (Dex.readBytes d4.data) = 100_000 ∧
      coreOk c4 abiVaultPid nvMs2 [abiWOwnerKey] nvIx3 = true ∧
      c5 = runCore c4 abiVaultPid nvMs2 [abiWOwnerKey] nvIx3 ∧
      byteArrayReadU64 nvIx3 1 = 40_000 ∧
      c5.accts abiDexKey = some d5 ∧
      c5.accts abiVaultKey = some v5 ∧
      dexBucketSum (Dex.readBytes d5.data) = 60_000 ∧
      dexBucketSum (Dex.readBytes d5.data) ≤ v5.splAmount.toNat ∧
      LedgerFunds c5 ∧
      coreChainLedgerInv c5 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey ∧
      dexBucketVaultSolvent c5 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey := by
  intro c1
  obtain ⟨hGen, d1, v1, hGenMs, st1, hc1Mkt⟩ := gw_step0_gen
  obtain ⟨t1, d2, m2, tr1, st2, hm2, hM2Mag, hM2St, _, _⟩ := gw_step1_createMarket st1 hc1Mkt
  let c2 := commitTx c1 gwMsCm [] t1
  obtain ⟨t2, p3, hOk2, hC3Eq, tr2, st3⟩ := gw_step2_initPortfolio tr1 st2
  let c3 := commitTx c2 nvMs1 [abiWOwnerKey] t2
  have hSafe3 := coreGenesisTrace_safety_proj gwC0_ledgerFunds hGen tr2
  obtain ⟨t3, d4, p4, u4, v4, hOk3, hC4Eq, tr3, st4⟩ := gw_step3_deposit tr2 hSafe3.2.1 st2 st3
  let c4 := commitTx c3 nvMs2 [abiWOwnerKey] t3
  have hSafe4 := coreGenesisTrace_safety_proj gwC0_ledgerFunds hGen tr3
  have hS4 : LocalTxSetup c4 nvMs2 [abiWOwnerKey] nvIx3 abiVaultPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide +kernel)
    intro m hm a ha
    simp only [nvMs2, vault7Metas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Option.some.inj (ha.symm.trans st4.hd4), st4.hD4Sz, st2.hDSz]
      decide
    · rw [Option.some.inj (ha.symm.trans st4.hp4), st4.hP4Sz, st3.hPSz]
      decide
    · rw [st4.hAdmSz a ha]
      decide
    · rw [Option.some.inj (ha.symm.trans st4.hu4), st4.hU4Sz]
      decide +kernel
    · rw [Option.some.inj (ha.symm.trans st4.hMnt)]
      decide +kernel
    · rw [Option.some.inj (ha.symm.trans st4.hv4), st4.hV4Sz, st2.hVSz]
      decide
    · rw [st4.hTokSz a ha]
      decide
  have hL4 : VaultLive c4 nvMs2 := by
    refine ⟨?_, ?_⟩
    · intro k hWr a ha
      simp [nvMs2, vault7Metas, metaIsWritable] at hWr
      rcases hWr with rfl | rfl | rfl | rfl
      · rw [Option.some.inj (ha.symm.trans st4.hd4), st4.hD4Lam, st2.hDLam]
        decide
      · rw [Option.some.inj (ha.symm.trans st4.hp4), st4.hP4Lam, st3.hPLam]
        decide
      · rw [Option.some.inj (ha.symm.trans st4.hu4), st4.hU4Lam]
        decide +kernel
      · rw [Option.some.inj (ha.symm.trans st4.hv4), st4.hV4Lam]
        exact st2.hVLam
    · intro k hWr a ha hOwn _ hNat
      simp [nvMs2, vault7Metas, metaIsWritable] at hWr
      rcases hWr with rfl | rfl | rfl | rfl
      · rw [Option.some.inj (ha.symm.trans st4.hd4), st4.hD4Own, st2.hDOwn] at hOwn
        exact absurd hOwn (by decide)
      · rw [Option.some.inj (ha.symm.trans st4.hp4), st4.hP4Own, st3.hPOwn] at hOwn
        exact absurd hOwn (by decide)
      · rw [Option.some.inj (ha.symm.trans st4.hu4)] at hNat
        exact absurd st4.hU4Nat hNat
      · rw [Option.some.inj (ha.symm.trans st4.hv4)] at hNat
        exact absurd st4.hV4Nat hNat
  obtain ⟨d4', v4', hd4', _, _, _, _, _, hv4', hV4Own', hV4Sz', hV4St', hV4Mint', hV4SOwn', hV4Del', _, _, _⟩ :=
    hSafe4.2.1.1
  have hD4Eq' : d4' = d4 := Option.some.inj (hd4'.symm.trans st4.hd4)
  have hV4Eq' : v4' = v4 := Option.some.inj (hv4'.symm.trans st4.hv4)
  subst d4'
  subst v4'
  have hReady4 : FlatReady abiVaultPid abiDexKey abiWOwnerKey abiWMintKey abiVaultKey
      d4 p4 v4 abiMintAcct u4 40_000 6 255 := by
    refine ⟨st4.hD4Own.trans st2.hDOwn, st4.hD4Sz.trans st2.hDSz,
      (congrArg Dex.magic st4.hD4Eq).trans (congrArg Dex.magic st2.hDStruct),
      (congrArg Dex.quoteMint st4.hD4Eq).trans (congrArg Dex.quoteMint st2.hDStruct),
      (congrArg Dex.vaultPda st4.hD4Eq).trans (congrArg Dex.vaultPda st2.hDStruct),
      (congrArg Dex.decimals st4.hD4Eq).trans (congrArg Dex.decimals st2.hDStruct),
      (congrArg Dex.vaultBump st4.hD4Eq).trans (congrArg Dex.vaultBump st2.hDStruct),
      by
        rw [st4.hD4Eq]
        dsimp only
        decide,
      by
        rw [st4.hD4Eq]
        dsimp only
        decide,
      st4.hP4Own.trans st3.hPOwn, st4.hP4Sz.trans st3.hPSz,
      (congrArg PortfolioHeader.magic st4.hP4HdrEq).trans st3.hPMag,
      (congrArg PortfolioHeader.dex st4.hP4HdrEq).trans st3.hPDex,
      (congrArg PortfolioHeader.owner st4.hP4HdrEq).trans st3.hPOwner,
      by decide,
      by
        rw [st4.hP4HdrEq]
        dsimp only
        decide,
      by
        rw [st4.hP4HdrEq]
        dsimp only
        rw [st3.hPLk]
        decide,
      by
        rw [st4.hP4HdrEq]
        dsimp only
        rw [st3.hPIm, st3.hPLk]
        decide,
      fun j hj => st4.hP4Legs j hj,
      ⟨hV4Own', by decide +kernel, st4.hU4Own.trans (by decide +kernel),
        hV4Sz', by decide +kernel, st4.hU4Sz.trans (by decide +kernel),
        by decide +kernel, by decide +kernel, hV4St', st4.hU4St,
        hV4Mint'.trans ((congrArg Dex.quoteMint st4.hD4Eq).trans (congrArg Dex.quoteMint st2.hDStruct)),
        st4.hU4Mint, st4.hV4Nat, st4.hU4Nat, hV4SOwn',
        Or.inl (by
          rw [hV4Del']
          decide),
        by
          rw [st4.hV4AmtEq]
          decide,
        by
          rw [st4.hU4AmtEq]
          decide,
        st4.hV4Exec.trans st2.hVExec, st4.hU4Exec.trans (by decide +kernel)⟩,
      concreteTypedWorld.hVaultDerived, concreteTypedWorld.hVaultOff⟩
  have hFunded4 : ExitViewAuto.Funded c4 nvMs2 := by
    intro i hWr
    rcases i with ⟨iv, hi⟩
    have hCases : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 := by
      simp [nvMs2, vault7Metas] at hi
      omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (c4.acctOrEmpty abiDexKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup st4.hd4, st4.hD4Lam, st2.hDLam]
      decide
    · change (c4.acctOrEmpty abiWPflKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup st4.hp4, st4.hP4Lam, st3.hPLam]
      decide
    · exact absurd hWr (by simp [nvMs2, vault7Metas, metaIsWritable])
    · change (c4.acctOrEmpty abiWDestKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup st4.hu4, st4.hU4Lam]
      decide +kernel
    · change metaIsWritable nvMs2 abiWMintKey = true at hWr
      exact absurd hWr (by decide)
    · change (c4.acctOrEmpty abiVaultKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup st4.hv4, st4.hV4Lam]
      exact st2.hVLam
    · change metaIsWritable nvMs2 splTokenProgId = true at hWr
      exact absurd hWr (by decide)
  have hReady4C : FlatReady abiVaultPid abiDexKey abiWOwnerKey abiWMintKey abiVaultKey
      (c4.acctOrEmpty abiDexKey) (c4.acctOrEmpty abiWPflKey) (c4.acctOrEmpty abiVaultKey)
      (c4.acctOrEmpty abiWMintKey) (c4.acctOrEmpty abiWDestKey) 40_000 6 255 := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup st4.hd4, AgaveAuto.acctOrEmpty_eq_of_lookup st4.hp4,
      AgaveAuto.acctOrEmpty_eq_of_lookup st4.hv4, AgaveAuto.acctOrEmpty_eq_of_lookup st4.hMnt,
      AgaveAuto.acctOrEmpty_eq_of_lookup st4.hu4]
    exact hReady4
  have hMsW : nvMs2 = Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas
      abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey := rfl
  obtain ⟨t4, hExit4, _, _, _, _, _, _⟩ :=
    op7_flat_withdraw_exists (P := witPolicy) (hMsW ▸ hS4) (fun _ _ => ⟨trivial, id⟩)
      (hMsW ▸ hFunded4) hReady4C (by decide) (by decide) (by decide +kernel)
  have hDisp4 : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c4 nvMs2 [abiWOwnerKey] nvIx3 abiVaultPid) = .ok () t4 := hExit4.run
  have hRun4 : handleWithdrawCollateral ACC_MEM_LO
      (serializeTx c4 nvMs2 [abiWOwnerKey] nvIx3 abiVaultPid) = .ok () t4 :=
    (Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route hS4 (by decide)).symm.trans hDisp4
  have hOk4 : coreOk c4 abiVaultPid nvMs2 [abiWOwnerKey] nvIx3 = true := coreOk_of_ok hDisp4
  have hRc4 : runCore c4 abiVaultPid nvMs2 [abiWOwnerKey] nvIx3 = commitTx c4 nvMs2 [abiWOwnerKey] t4 :=
    runCore_of_dispatch_ok hDisp4
  have hTr4 := mkCoreWithdrawStep tr3 hS4.bounds
    (gw_signed_ok fun k hk => by
      rw [List.mem_singleton.mp hk]
      decide)
    hRun4 (fun _ _ bump => ⟨bump, rfl⟩) rfl
  have hSafe5 := coreGenesisTrace_safety_proj gwC0_ledgerFunds hGen hTr4
  obtain ⟨dex4, pfl4, auth4, tokA4, mint4, vault4, tok4, rest4, d5, _, hMs4, _, _, _, _, _, _, hd5, hD5Read,
    _, _, _, _, hSpl4⟩ :=
    withdrawCollateralBooksAndOwner_proved c4 abiVaultPid nvMs2 [abiWOwnerKey] nvIx3
      hS4 hL4 (by decide) (by decide) (by decide) hOk4
  simp only [nvMs2, vault7Metas, stdVaultMs, List.cons.injEq] at hMs4
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs4
  obtain ⟨_, ⟨⟨v5, hv5, _, _⟩, _⟩, _⟩ := hSpl4 rfl
  rw [hRc4] at hd5 hv5
  have hAmt4 : byteArrayReadU64 nvIx3 1 = 40_000 := by decide +kernel
  have hD5Eq : Dex.readBytes d5.data =
      { Dex.readBytes d2.data with vaultBalance := 60_000, totalCapital := 60_000 } := by
    dsimp only at hD5Read
    rw [hD5Read, AgaveAuto.acctOrEmpty_eq_of_lookup st4.hd4, st4.hD4Eq, hAmt4]
    dsimp only
    rfl
  have hSum5 : dexBucketSum (Dex.readBytes d5.data) = 60_000 := by
    unfold dexBucketSum
    rw [hD5Eq]
    dsimp only
    rw [congrArg Dex.totalInsurance st2.hDStruct, congrArg Dex.totalResidual st2.hDStruct,
      congrArg Dex.totalRewards st2.hDStruct, congrArg Dex.totalBuffer st2.hDStruct]
    decide
  have hV5Le : dexBucketSum (Dex.readBytes d5.data) ≤ v5.splAmount.toNat := by
    obtain ⟨d5', v5', hd5', _, _, _, _, _, hv5', _, _, _, _, _, _, _, _, hLe5⟩ := hSafe5.2.2
    rw [Option.some.inj (hd5'.symm.trans hd5), Option.some.inj (hv5'.symm.trans hv5)] at hLe5
    exact hLe5
  exact ⟨hGen, c2, c3, c4, commitTx c4 nvMs2 [abiWOwnerKey] t4, m2, d4, d5, v5, hGenMs, hTr4,
    hm2, hM2Mag, hM2St, hOk2, hC3Eq, hOk3, hC4Eq, by decide +kernel, st4.hd4, st4.hSum4,
    hOk4, hRc4.symm, hAmt4, hd5, hv5, hSum5, hV5Le, hSafe5.1, hSafe5.2.1, hSafe5.2.2⟩

/-! ## 3. Active-1-Leg Portfolio Witness on `CorePostGenesisTrace` -/

private theorem openPfl_leg0_im :
    (legAt openPflAcct.data 0).active = 1 ∧
    (PortfolioHeader.readBytes openPflAcct.data).totalIm = 500_000 := by
  decide +kernel

private theorem active_leg_trace_of_facts {c0 : Chain}
    (hInv0 : concreteTypedWorld.Inv c0)
    (hS0 : LocalTxSetup c0
      (Impl.withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey
        abiVaultKey splTokenProgId [abiWMktKey])
      [abiWOwnerKey] (withdrawIx 40_000) concreteTypedWorld.progId)
    (hOk0 : coreOk c0 concreteTypedWorld.progId
      (Impl.withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey
        abiVaultKey splTokenProgId [abiWMktKey])
      [abiWOwnerKey] (withdrawIx 40_000) = true)
    (hPfl0 : c0.accts abiWPflKey = some openPflAcct)
    (hLive0 : LiveLedger c0) (hNonNat0 : NonNativeSplLedger c0) :
    let ms := Impl.withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey
      abiVaultKey splTokenProgId [abiWMktKey]
    let ix := withdrawIx 40_000
    ∃ (c1 c2 : Chain),
      let log : List StepRec :=
        [⟨.live .withdrawCollateral, c0, c1⟩, ⟨.idle, c1, c2⟩]
      c0.accts abiWPflKey = some openPflAcct ∧
      (legAt openPflAcct.data 0).active = 1 ∧
      (PortfolioHeader.readBytes openPflAcct.data).totalIm = 500_000 ∧
      coreOk c0 concreteTypedWorld.progId ms [abiWOwnerKey] ix = true ∧
      c1 = runCore c0 concreteTypedWorld.progId ms [abiWOwnerKey] ix ∧
      c2.accts = c1.accts ∧
      c2.slot = c1.slot + 1 ∧
      CorePostGenesisTrace concreteTypedWorld c0 log c2 ∧
      NonNativeVault concreteTypedWorld c0 ∧
      LedgerFunds c2 ∧
      coreChainLedgerInv c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey := by
  let ms := Impl.withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey
    abiVaultKey splTokenProgId [abiWMktKey]
  let ix := withdrawIx 40_000
  obtain ⟨t, hDisp⟩ := coreOk_eq_true_elim hOk0
  have hRc : runCore c0 concreteTypedWorld.progId ms [abiWOwnerKey] ix =
      commitTx c0 ms [abiWOwnerKey] t := runCore_of_dispatch_ok hDisp
  have hRun : handleWithdrawCollateral ACC_MEM_LO
      (serializeTx c0 ms [abiWOwnerKey] ix concreteTypedWorld.progId) = .ok () t :=
    (Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route hS0 (by decide)).symm.trans hDisp
  have hTr1 : CorePostGenesisTrace concreteTypedWorld c0
      [⟨.live .withdrawCollateral, c0, commitTx c0 ms [abiWOwnerKey] t⟩]
      (commitTx c0 ms [abiWOwnerKey] t) :=
    mkCoreWithdrawStep .start hS0.bounds
      (gw_signed_ok fun k hk => by
        rw [List.mem_singleton.mp hk]
        decide)
      hRun (fun _ _ bump => ⟨bump, rfl⟩) rfl
  let c1 := commitTx c0 ms [abiWOwnerKey] t
  let c2 : Chain := { c1 with slot := c1.slot + 1 }
  have hTr2 : CorePostGenesisTrace concreteTypedWorld c0
      ([⟨.live .withdrawCollateral, c0, c1⟩] ++ [⟨.idle, c1, c2⟩]) c2 :=
    CorePostGenesisTrace.idle hTr1 rfl
  have hSafe := postGenesis_safety_nonNative_proj hTr2 hLive0 hNonNat0 hInv0
  exact ⟨c1, c2, hPfl0, openPfl_leg0_im.1, openPfl_leg0_im.2, hOk0, hRc.symm, rfl, rfl, hTr2,
    hSafe.1, hSafe.2.1, hSafe.2.2⟩

/-- **Active-1-Leg Portfolio Trace Witness (`percolator-lean#229`, `#247`):**
    Starts from `openChain` (`activeLegCount openPflAcct.data = 1`, `totalIm = 500_000`,
    `totalMm = 280_000`, `totalLockedMm = 280_000`), runs Op 7 (`WithdrawCollateral 40_000`
    with live open-leg IM mark check) followed by an `.idle` clock tick (`c2.slot = c1.slot + 1`)
    on `CorePostGenesisTrace`, and instantiates `CorePostGenesisTrace.safety_nonNative`. -/
theorem corePostGenesisTrace_active_leg_witness :
    let c0 := WitnessAuto.mkChain 1 Core.Abi.openWithdrawAccts
    let ms := Impl.withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey
      abiVaultKey splTokenProgId [abiWMktKey]
    let ix := withdrawIx 40_000
    ∃ (c1 c2 : Chain),
      let log : List StepRec :=
        [⟨.live .withdrawCollateral, c0, c1⟩, ⟨.idle, c1, c2⟩]
      c0.accts abiWPflKey = some openPflAcct ∧
      (legAt openPflAcct.data 0).active = 1 ∧
      (PortfolioHeader.readBytes openPflAcct.data).totalIm = 500_000 ∧
      coreOk c0 concreteTypedWorld.progId ms [abiWOwnerKey] ix = true ∧
      c1 = runCore c0 concreteTypedWorld.progId ms [abiWOwnerKey] ix ∧
      c2.accts = c1.accts ∧
      c2.slot = c1.slot + 1 ∧
      CorePostGenesisTrace concreteTypedWorld c0 log c2 ∧
      NonNativeVault concreteTypedWorld c0 ∧
      LedgerFunds c2 ∧
      coreChainLedgerInv c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey := by
  intro c0
  obtain ⟨hInv0, hS0, _, hOk0, hPfl0⟩ := openWithdraw_ledger_facts
  have hAcMem : ∀ {k : Pubkey} {a : ChainAcct}, c0.accts k = some a → a ∈ Core.Abi.openWithdrawAccts := by
    intro k a ha
    have hf : Core.Abi.openWithdrawAccts.find? (fun x => x.key == k) = some a := ha
    exact List.mem_of_find?_eq_some hf
  have hLive0 : LiveLedger c0 := by
    intro k a ha
    have hMem := hAcMem ha
    simp only [Core.Abi.openWithdrawAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hNonNat0 : NonNativeSplLedger c0 := by
    intro k a ha hNat
    have hMem := hAcMem ha
    simp only [Core.Abi.openWithdrawAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNat.1 (by decide)
    · exact absurd hNat.1 (by decide)
    · exact hNat.2.2 (by decide +kernel)
    · exact hNat.2.2 (by decide +kernel)
    · exact absurd hNat.2.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide)
  exact active_leg_trace_of_facts hInv0 hS0 hOk0 hPfl0 hLive0 hNonNat0

end Percolator.Verify.CoreGenesisTraceWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.CoreGenesisTraceWitness."
