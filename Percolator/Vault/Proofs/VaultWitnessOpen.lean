import Percolator.Vault.Proofs.VaultWitnessMatured

/-!
# Percolator.Vault.Proofs.VaultWitnessOpen

Half 2a open-portfolio & delayed-exit non-vacuity witnesses (`#248` complete closure +
remaining paired Op 2 / Op 3 / Op 9 NV witnesses):
- `maturedQueuedExitFlatNV_proved : MaturedQueuedExitFlatNV`
- `delayedExitOpenLegWithRefreshNV_proved : DelayedExitOpenLegWithRefreshNV`
- `withdrawVaultSafetyAndExitGateNV_proved : WithdrawVaultSafetyAndExitGateNV`
- `settleMaturedWithdrawGuardNV_proved : SettleMaturedWithdrawGuardNV`
- `settleMaturedWithdrawRejectsPrematureOrSpoofedNV_proved : SettleMaturedWithdrawRejectsPrematureOrSpoofedNV`
- `depositVaultSafetyAndAuthNV_proved : DepositVaultSafetyAndAuthNV`
- `depositVaultRejectsUnsignedOrZeroNV_proved : DepositVaultRejectsUnsignedOrZeroNV`
- `vaultCpi2a_complete : VaultCpi2aPromises`
-/
namespace Percolator.Vault.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.ExitViewAuto (Funded)
open scoped LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.PercolatorVault Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Vault.Audit Percolator.Vault.CrossAudit Percolator.Vault.Proofs.Witness248
open Percolator.Verify
open Percolator.Verify.PromiseVaultPayFwd
open Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseInsBufWithdrawFwd
open Percolator.Verify.PromiseCoreDebitFwd
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.PromiseCoreCranksFwd
open scoped Percolator.Verify.PromiseCoreCranksFwd
open Percolator.Verify.TypedChainComposition (route)

/-! ### 3. Issue `#248(a)/(b)` 4-Step Open-Leg Delayed Exit (`Op 5` -> `advance` -> `Core Op 10` -> `Op 3`) -/

private def openPflFields : List (Nat × List UInt8) :=
  let b := PflOff.headerSize.toNat
  [(PortfolioHeader.magicOff.toNat, u32Le MAGIC_PORTFOLIO),
   (PortfolioHeader.totalMmOff.toNat, u64ToLeBytes 50000),
   (PortfolioHeader.totalLockedMmOff.toNat, u64ToLeBytes 50000),
   (PortfolioHeader.dexOff.toNat, pkToLeBytes wDexPk),
   (PortfolioHeader.ownerOff.toNat, pkToLeBytes wAuthPk),
   (PortfolioHeader.capitalOff.toNat, u64ToLeBytes 1000000),
   (PortfolioHeader.totalImOff.toNat, u64ToLeBytes 100000),
   (PortfolioHeader.matcherCtxOff.toNat, pkToLeBytes wAmmPk),
   (b + Leg.activeOff.toNat, [1]),
   (b + Leg.sideOff.toNat, [SIDE_LONG]),
   (b + Leg.postOracleOff.toNat, [1]),
   (b + Leg.marketIdOff.toNat, u64ToLeBytes 1),
   (b + Leg.marketOff.toNat, pkToLeBytes wMktPk),
   (b + Leg.rawBasisOff.toNat, u64ToLeBytes 1000000),
   (b + Leg.entryKOff.toNat, u64ToLeBytes K_ZERO),
   (b + Leg.lastRefreshSlotOff.toNat, u64ToLeBytes 32),
   (b + Leg.cachedMmOff.toNat, u64ToLeBytes 50000),
   (b + Leg.cachedImOff.toNat, u64ToLeBytes 100000),
   (b + Leg.lockedMmOff.toNat, u64ToLeBytes 50000)]

private def mkOpenMktFields (oracleSlot : UInt64) : List (Nat × List UInt8) :=
  [(Market.magicOff.toNat, u32Le MAGIC_MARKET),
   (Market.statusOff.toNat, [STATUS_ACTIVE]),
   (Market.dexOff.toNat, pkToLeBytes wDexPk),
   (Market.marketIdOff.toNat, u64ToLeBytes 1),
   (Market.lastOracleSlotOff.toNat, u64ToLeBytes oracleSlot),
   (Market.markPriceOff.toNat, u64ToLeBytes 1000000),
   (Market.kLongOff.toNat, u64ToLeBytes K_ZERO),
   (Market.oiLongOff.toNat, u64ToLeBytes 1000000),
   (Market.rawBasisLongOff.toNat, u64ToLeBytes 1000000),
   (Market.mmBpsOff.toNat, u64ToLeBytes 500),
   (Market.imBpsOff.toNat, u64ToLeBytes 1000),
   (Market.minMmOff.toNat, u64ToLeBytes 1000)]

private def openAmmFields : List (Nat × List UInt8) :=
  let sOff := OracleAmmMatcher.AmmOff.slotsBase.toNat
  [(0, u32Le MAGIC_MRET),
   (OracleAmmMatcher.AmmOff.allowedCount.toNat, [1]),
   (OracleAmmMatcher.AmmOff.allowedMarkets.toNat, u64ToLeBytes 1),
   (sOff + OracleAmmMatcher.AmmSlotOff.feedType.toNat, [OracleAdapter.FEED_PYTH_V2]),
   (sOff + OracleAmmMatcher.AmmSlotOff.flags.toNat, [1]),
   (sOff + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat, u64ToLeBytes 100),
   (sOff + OracleAmmMatcher.AmmSlotOff.maxConfBps.toNat, u64ToLeBytes 500),
   (sOff + OracleAmmMatcher.AmmSlotOff.feedAccount.toNat, pkToLeBytes wFeedPk),
   (sOff + OracleAmmMatcher.AmmSlotOff.feedOwner.toNat, pkToLeBytes wFeedProgPk),
   (sOff + OracleAmmMatcher.AmmSlotOff.feedId.toNat, pkToLeBytes wFeedIdPk)]

private def openFeedFields : List (Nat × List UInt8) :=
  [(0, u64ToLeBytes OracleAdapter.DISC_PYTH_V2),
   (OracleAdapter.PythOff.verLevel.toNat, [1]),
   (OracleAdapter.PythOff.feedId.toNat, pkToLeBytes wFeedIdPk),
   (OracleAdapter.PythOff.price.toNat, u64ToLeBytes 100000000),
   (OracleAdapter.PythOff.conf.toNat, u64ToLeBytes 501),
   (OracleAdapter.PythOff.expo.toNat, u32Le ((0 : UInt32) - 8)),
   (OracleAdapter.PythOff.publishTime.toNat, u64ToLeBytes 1000),
   (OracleAdapter.PythOff.postedSlot.toNat, u64ToLeBytes 42)]

private abbrev openPflA : ChainAcct :=
  { key := wPflPk, owner := wCorePid, lamports := 1000000,
    data := mkBytes PflOff.size.toNat openPflFields, executable := false }

private abbrev mkOpenMktA (oracleSlot : UInt64) : ChainAcct :=
  { key := wMktPk, owner := wCorePid, lamports := 1000000,
    data := mkBytes Market.size.toNat (mkOpenMktFields oracleSlot), executable := false }

private abbrev openAmmA : ChainAcct :=
  { key := wAmmPk, owner := wMatcherPk, lamports := 1000000,
    data := mkBytes OracleAmmMatcher.AmmOff.size.toNat openAmmFields, executable := false }

private abbrev openFeedA : ChainAcct :=
  { key := wFeedPk, owner := wFeedProgPk, lamports := 1000000,
    data := mkBytes OracleAdapter.PythOff.minSize.toNat openFeedFields, executable := false }

private def openAccts0 : List ChainAcct :=
  [mkVaultA 10, wRecA, wOwnA, wDestA, wDexA, openPflA, wMintA, wDexVaultA,
   mkOpenMktA 32, openAmmA, openFeedA]

/-- Open-leg fixture: a vault portfolio with one fresh open leg. -/
def openChain0 : Chain :=
  { accts := acctLookup openAccts0
    slot := 32
    unixTimestamp := 1000
    keysConsistent := acctLookup_key openAccts0 }

/-- Op 5 accounts of the open-leg fixture. -/
def openReqMetas0 : List TxAccMeta :=
  requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid [wMktPk]

private def openRefMetas0 : List TxAccMeta :=
  coreRefreshLegMetas wDexPk wMktPk wPflPk

def openWMetas0 : List TxAccMeta :=
  withdrawVaultMetas wVaultPk wRecPk wOwnPk wDestPk wDexPk wPflPk wAuthPk wMintPk
    wDexVaultPk splTokenProgId wCorePid [wMktPk, wAmmPk, wFeedPk]

private theorem open0_A0 : openChain0.acctOrEmpty wVaultPk = mkVaultA 10 := rfl
private theorem open0_A1 : openChain0.acctOrEmpty wRecPk = wRecA := rfl
private theorem open0_A2 : openChain0.acctOrEmpty wOwnPk = wOwnA := rfl
private theorem open0_A3 : openChain0.acctOrEmpty wDestPk = wDestA := rfl
private theorem open0_A4 : openChain0.acctOrEmpty wDexPk = wDexA := rfl
private theorem open0_A5 : openChain0.acctOrEmpty wPflPk = openPflA := rfl
private theorem open0_A6 : openChain0.acctOrEmpty wAuthPk =
    ChainAcct.mk wAuthPk ⟨0, 0, 0, 0⟩ 0 ByteArray.empty false := rfl
private theorem open0_A7 : openChain0.acctOrEmpty wMintPk = wMintA := rfl
private theorem open0_A8 : openChain0.acctOrEmpty wDexVaultPk = wDexVaultA := rfl
private theorem open0_A9 : openChain0.acctOrEmpty splTokenProgId =
    ChainAcct.mk splTokenProgId ⟨0, 0, 0, 0⟩ 0 ByteArray.empty false := rfl
private theorem open0_A10 : openChain0.acctOrEmpty wCorePid =
    ChainAcct.mk wCorePid ⟨0, 0, 0, 0⟩ 0 ByteArray.empty false := rfl
private theorem open0_A11 : openChain0.acctOrEmpty wMktPk = mkOpenMktA 32 := rfl
private theorem open0_A12 : openChain0.acctOrEmpty wAmmPk = openAmmA := rfl
private theorem open0_A13 : openChain0.acctOrEmpty wFeedPk = openFeedA := rfl

theorem openW_K0 : (openWMetas0[0]'(by decide)).key = wVaultPk := rfl
theorem openW_K1 : (openWMetas0[1]'(by decide)).key = wRecPk := rfl
theorem openW_K2 : (openWMetas0[2]'(by decide)).key = wOwnPk := rfl
theorem openW_K3 : (openWMetas0[3]'(by decide)).key = wDestPk := rfl
theorem openW_K4 : (openWMetas0[4]'(by decide)).key = wDexPk := rfl
theorem openW_K5 : (openWMetas0[5]'(by decide)).key = wPflPk := rfl
theorem openW_K6 : (openWMetas0[6]'(by decide)).key = wAuthPk := rfl
theorem openW_K7 : (openWMetas0[7]'(by decide)).key = wMintPk := rfl
theorem openW_K8 : (openWMetas0[8]'(by decide)).key = wDexVaultPk := rfl
theorem openW_K9 : (openWMetas0[9]'(by decide)).key = splTokenProgId := rfl
theorem openW_K10 : (openWMetas0[10]'(by decide)).key = wCorePid := rfl
theorem openW_K11 : (openWMetas0[11]'(by decide)).key = wMktPk := rfl
theorem openW_K12 : (openWMetas0[12]'(by decide)).key = wAmmPk := rfl
theorem openW_K13 : (openWMetas0[13]'(by decide)).key = wFeedPk := rfl
private theorem openW_lenM : 11 + 1 ≤ openWMetas0.length := by decide
private theorem openW_lenEq : openWMetas0.length = 11 + 3 * 1 := by decide

private theorem openPflHdrRead :
    let H := PortfolioHeader.readBytes openPflA.data
    H.magic = MAGIC_PORTFOLIO ∧ H.totalMm = 50000 ∧ H.totalLockedMm = 50000 ∧
    H.dex = wDexPk ∧ H.owner = wAuthPk ∧ H.capital = 1000000 ∧ H.totalIm = 100000 ∧
    H.matcherCtx = wAmmPk := by
  dsimp only [PortfolioHeader.readBytes]
  exact ⟨mkBytes_readU32 PortfolioHeader.magicOff.toNat (by decide) MAGIC_PORTFOLIO (by decide),
    mkBytes_readU64 PortfolioHeader.totalMmOff.toNat (by decide) 50000 (by decide),
    mkBytes_readU64 PortfolioHeader.totalLockedMmOff.toNat (by decide) 50000 (by decide),
    mkBytes_readPubkey PortfolioHeader.dexOff.toNat (by decide) wDexPk (by decide),
    mkBytes_readPubkey PortfolioHeader.ownerOff.toNat (by decide) wAuthPk (by decide),
    mkBytes_readU64 PortfolioHeader.capitalOff.toNat (by decide) 1000000 (by decide),
    mkBytes_readU64 PortfolioHeader.totalImOff.toNat (by decide) 100000 (by decide),
    mkBytes_readPubkey PortfolioHeader.matcherCtxOff.toNat (by decide) wAmmPk (by decide)⟩

private theorem openPflL0Read :
    let L := TypedChainComposition.legOf openPflA 0
    L.active = 1 ∧ L.side = SIDE_LONG ∧ L.postOracle = 1 ∧ L.marketId = 1 ∧
    L.market = wMktPk ∧ L.rawBasis = 1000000 ∧ L.entryK = K_ZERO ∧ L.posPnl = 0 ∧
    L.lastRefreshSlot = 32 ∧ L.cachedMm = 50000 ∧ L.cachedIm = 100000 ∧
    L.lockedMm = 50000 ∧ L.bankruptMark = 0 := by
  dsimp only
  dsimp only [TypedChainComposition.legOf, TypedStructArray.readSlotBytes, portfolioLayout,
    TypedStructArray.slotOffNat, Leg.readBytes, PflOff.headerSize, PflOff.legStride, Leg.size]
  refine ⟨by
      rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
      decide,
    by
      rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
      decide,
    by
      rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_slice_readU64 (by decide) Leg.marketIdOff.toNat (by decide) 1 (by decide),
    mkBytes_slice_readPubkey (by decide) Leg.marketOff.toNat (by decide) wMktPk (by decide),
    mkBytes_slice_readU64 (by decide) Leg.rawBasisOff.toNat (by decide) 1000000 (by decide),
    mkBytes_slice_readU64 (by decide) Leg.entryKOff.toNat (by decide) K_ZERO (by decide),
    mkBytes_slice_readU64 (by decide) Leg.posPnlOff.toNat (by decide) 0 (by decide),
    mkBytes_slice_readU64 (by decide) Leg.lastRefreshSlotOff.toNat (by decide) 32 (by decide),
    mkBytes_slice_readU64 (by decide) Leg.cachedMmOff.toNat (by decide) 50000 (by decide),
    mkBytes_slice_readU64 (by decide) Leg.cachedImOff.toNat (by decide) 100000 (by decide),
    mkBytes_slice_readU64 (by decide) Leg.lockedMmOff.toNat (by decide) 50000 (by decide),
    by
      rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
      decide⟩

private theorem openPfl_restIdle :
    ∀ i < 8, i ≠ 0 → (TypedChainComposition.legOf openPflA i).active = 0 := by
  intro i hi hne
  change (Leg.readBytes (sliceBytes openPflA.data (portfolioLayout.slotOffNat i) Leg.size.toNat)).active = 0
  dsimp only [Leg.readBytes]
  rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by
    change 144 + i * 104 + 0 < 976
    omega)]
  have hZ : ∀ x : Fin 8, x.val ≠ 0 → putFieldList openPflFields (144 + x.val * 104 + 0) = 0 := by decide
  exact hZ ⟨i, hi⟩ hne

private theorem openMktRead (s : UInt64) (hs : s = 32 ∨ s = 42) :
    let M := Market.readBytes (mkOpenMktA s).data
    M.magic = MAGIC_MARKET ∧ M.status = STATUS_ACTIVE ∧ M.dex = wDexPk ∧ M.marketId = 1 ∧
    M.lastOracleSlot = s ∧ M.markPrice = 1000000 ∧ M.kLong = K_ZERO ∧
    M.oiLong = 1000000 ∧ M.rawBasisLong = 1000000 ∧ M.mmBps = 500 ∧ M.imBps = 1000 ∧
    M.minMm = 1000 := by
  rcases hs with rfl | rfl
  · dsimp only [Market.readBytes]
    exact ⟨mkBytes_readU32 Market.magicOff.toNat (by decide) MAGIC_MARKET (by decide),
      by
        rw [mkBytes_read _ _ _ (by decide)]
        decide,
      mkBytes_readPubkey Market.dexOff.toNat (by decide) wDexPk (by decide),
      mkBytes_readU64 Market.marketIdOff.toNat (by decide) 1 (by decide),
      mkBytes_readU64 Market.lastOracleSlotOff.toNat (by decide) 32 (by decide),
      mkBytes_readU64 Market.markPriceOff.toNat (by decide) 1000000 (by decide),
      mkBytes_readU64 Market.kLongOff.toNat (by decide) K_ZERO (by decide),
      mkBytes_readU64 Market.oiLongOff.toNat (by decide) 1000000 (by decide),
      mkBytes_readU64 Market.rawBasisLongOff.toNat (by decide) 1000000 (by decide),
      mkBytes_readU64 Market.mmBpsOff.toNat (by decide) 500 (by decide),
      mkBytes_readU64 Market.imBpsOff.toNat (by decide) 1000 (by decide),
      mkBytes_readU64 Market.minMmOff.toNat (by decide) 1000 (by decide)⟩
  · dsimp only [Market.readBytes]
    exact ⟨mkBytes_readU32 Market.magicOff.toNat (by decide) MAGIC_MARKET (by decide),
      by
        rw [mkBytes_read _ _ _ (by decide)]
        decide,
      mkBytes_readPubkey Market.dexOff.toNat (by decide) wDexPk (by decide),
      mkBytes_readU64 Market.marketIdOff.toNat (by decide) 1 (by decide),
      mkBytes_readU64 Market.lastOracleSlotOff.toNat (by decide) 42 (by decide),
      mkBytes_readU64 Market.markPriceOff.toNat (by decide) 1000000 (by decide),
      mkBytes_readU64 Market.kLongOff.toNat (by decide) K_ZERO (by decide),
      mkBytes_readU64 Market.oiLongOff.toNat (by decide) 1000000 (by decide),
      mkBytes_readU64 Market.rawBasisLongOff.toNat (by decide) 1000000 (by decide),
      mkBytes_readU64 Market.mmBpsOff.toNat (by decide) 500 (by decide),
      mkBytes_readU64 Market.imBpsOff.toNat (by decide) 1000 (by decide),
      mkBytes_readU64 Market.minMmOff.toNat (by decide) 1000 (by decide)⟩

private theorem openAmmRead :
    let d := openAmmA.data
    let sOff := OracleAmmMatcher.AmmOff.slotsBase.toNat
    byteArrayReadU32 d 0 = MAGIC_MRET ∧
    byteArrayRead d OracleAmmMatcher.AmmOff.allowedCount.toNat = 1 ∧
    byteArrayReadU64 d OracleAmmMatcher.AmmOff.allowedMarkets.toNat = 1 ∧
    byteArrayRead d (sOff + OracleAmmMatcher.AmmSlotOff.feedType.toNat) = OracleAdapter.FEED_PYTH_V2 ∧
    byteArrayRead d (sOff + OracleAmmMatcher.AmmSlotOff.flags.toNat) = 1 ∧
    byteArrayReadU64 d (sOff + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat) = 100 ∧
    byteArrayReadU64 d (sOff + OracleAmmMatcher.AmmSlotOff.maxConfBps.toNat) = 500 ∧
    byteArrayReadPubkey d (sOff + OracleAmmMatcher.AmmSlotOff.feedAccount.toNat) = wFeedPk ∧
    byteArrayReadPubkey d (sOff + OracleAmmMatcher.AmmSlotOff.feedOwner.toNat) = wFeedProgPk ∧
    byteArrayReadPubkey d (sOff + OracleAmmMatcher.AmmSlotOff.feedId.toNat) = wFeedIdPk := by
  dsimp only
  refine ⟨mkBytes_readU32 0 (by decide) MAGIC_MRET (by decide),
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readU64 _ (by decide) 1 (by decide),
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readU64 _ (by decide) 100 (by decide),
    mkBytes_readU64 _ (by decide) 500 (by decide),
    mkBytes_readPubkey _ (by decide) wFeedPk (by decide),
    mkBytes_readPubkey _ (by decide) wFeedProgPk (by decide),
    mkBytes_readPubkey _ (by decide) wFeedIdPk (by decide)⟩

private theorem openFeedRead :
    let d := openFeedA.data
    byteArrayReadU64 d 0 = OracleAdapter.DISC_PYTH_V2 ∧
    byteArrayRead d OracleAdapter.PythOff.verLevel.toNat = 1 ∧
    byteArrayReadPubkey d OracleAdapter.PythOff.feedId.toNat = wFeedIdPk ∧
    byteArrayReadU64 d OracleAdapter.PythOff.price.toNat = 100000000 ∧
    byteArrayReadU64 d OracleAdapter.PythOff.conf.toNat = 501 ∧
    byteArrayReadU32 d OracleAdapter.PythOff.expo.toNat = (0 : UInt32) - 8 ∧
    byteArrayReadU64 d OracleAdapter.PythOff.publishTime.toNat = 1000 ∧
    byteArrayReadU64 d OracleAdapter.PythOff.postedSlot.toNat = 42 := by
  dsimp only
  exact ⟨mkBytes_readU64 0 (by decide) OracleAdapter.DISC_PYTH_V2 (by decide),
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readPubkey OracleAdapter.PythOff.feedId.toNat (by decide) wFeedIdPk (by decide),
    mkBytes_readU64 _ (by decide) 100000000 (by decide),
    mkBytes_readU64 _ (by decide) 501 (by decide),
    mkBytes_readU32 OracleAdapter.PythOff.expo.toNat (by decide) ((0 : UInt32) - 8) (by decide),
    mkBytes_readU64 _ (by decide) 1000 (by decide),
    mkBytes_readU64 _ (by decide) 42 (by decide)⟩

private theorem open0_funded : LedgerFunds openChain0 := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := acctLookup_mem openAccts0 k a ha
    simp only [openAccts0, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  · exfalso
    have hm := acctLookup_mem openAccts0 k a ha
    simp only [openAccts0, List.mem_cons, List.not_mem_nil, or_false] at hm
    have hSz165 := hNat.2.1
    have hNatNz := hNat.2.2
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd hSz165 (by decide)
    · exact hNatNz (mkBytes_readU32 109 (by decide) 0 (by decide))
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact hNatNz (mkBytes_readU32 109 (by decide) 0 (by decide))
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)

/-- The open-leg Op 5 transaction is within Agave bounds with distinct keys. -/
theorem open0_reqSetup :
    LocalTxSetup openChain0 openReqMetas0 wSg (requestWithdrawIx 100000) wPid := by
  refine ⟨fun m0 hm => ?_, by decide, by decide, by decide⟩
  simp only [openReqMetas0, requestWithdrawMetas, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [open0_A0, mkBytes_size]
    decide
  · rw [open0_A1, mkBytes_size]
    decide
  · rw [open0_A2]
    decide
  · rw [open0_A5, mkBytes_size]
    decide
  · rw [open0_A10]
    decide
  · rw [open0_A11, mkBytes_size]
    decide

private theorem open0_reqFunded : Funded openChain0 openReqMetas0 := by
  intro i hi
  have hFin : ∀ x : Fin 6,
      metaIsWritable openReqMetas0 (openReqMetas0[x.val]'x.isLt).key = true →
      (openChain0.acctOrEmpty (openReqMetas0[x.val]'x.isLt).key).lamports ≠ 0 := by
    intro x hx
    match x with
    | ⟨0, _⟩ =>
      change (mkVaultA 10).lamports ≠ 0
      decide
    | ⟨1, _⟩ =>
      change wRecA.lamports ≠ 0
      decide
    | ⟨2, _⟩ =>
      have hF : metaIsWritable openReqMetas0 wOwnPk = false := by decide
      exact absurd (hF ▸ hx) Bool.false_ne_true
    | ⟨3, _⟩ =>
      have hF : metaIsWritable openReqMetas0 wPflPk = false := by decide
      exact absurd (hF ▸ hx) Bool.false_ne_true
    | ⟨4, _⟩ =>
      have hF : metaIsWritable openReqMetas0 wCorePid = false := by decide
      exact absurd (hF ▸ hx) Bool.false_ne_true
    | ⟨5, _⟩ =>
      have hF : metaIsWritable openReqMetas0 wMktPk = false := by decide
      exact absurd (hF ▸ hx) Bool.false_ne_true
  exact hFin i hi

private theorem openPfl_legSum_zero : TypedChainComposition.legSum Leg.posPnl openPflA = 0 := by
  have hRng : List.range MAX_LEGS.toNat = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold TypedChainComposition.legSum
  rw [hRng]
  simp [openPflL0Read.2.2.2.2.2.2.2.1,
    openPfl_restIdle 1 (by omega) (by omega), openPfl_restIdle 2 (by omega) (by omega),
    openPfl_restIdle 3 (by omega) (by omega), openPfl_restIdle 4 (by omega) (by omega),
    openPfl_restIdle 5 (by omega) (by omega), openPfl_restIdle 6 (by omega) (by omega),
    openPfl_restIdle 7 (by omega) (by omega)]

private theorem legOf_eq_typedLegOf (c : Chain) (k : Pubkey) (j : Nat) :
    PromiseCoreCranksFwd.legOf c k j = TypedChainComposition.legOf (c.acctOrEmpty k) j := rfl

private theorem readLegAt_eq_typedLegOf (b : ByteArray) (j : Nat) :
    readLegAt b j = TypedChainComposition.legOf ⟨Pubkey.zero, Pubkey.zero, 0, b, false⟩ j := rfl

/-- Leg 0 is the only active leg of the fixture's vault portfolio. -/
theorem open0_idle (i : Nat) (hi : i < 8) (ne : i ≠ 0) :
    (TypedChainComposition.legOf (openChain0.acctOrEmpty wPflPk) i).active = 0 := by
  rw [open0_A5]
  exact openPfl_restIdle i hi ne

/-- Leg 0 of the fixture's vault portfolio is active, long and trades on the fixture market. -/
theorem open0_leg :
    (TypedChainComposition.legOf (openChain0.acctOrEmpty wPflPk) 0).active = 1 ∧
      (TypedChainComposition.legOf (openChain0.acctOrEmpty wPflPk) 0).market = wMktPk ∧
      (TypedChainComposition.legOf (openChain0.acctOrEmpty wPflPk) 0).side = SIDE_LONG := by
  rw [open0_A5]
  exact ⟨openPflL0Read.1, openPflL0Read.2.2.2.2.1, openPflL0Read.2.1⟩

/-- The open-leg fixture binds its receipt. -/
theorem open0_bound : Bound wPid wVaultPk wRecPk wOwnPk openChain0 := by
  have hV0 := mkVaultRead 10 (Or.inr rfl)
  have hR0 := wRecRead
  exact
  { vOwner := by rw [open0_A0]
    vSize := by
      rw [open0_A0]
      exact mkBytes_size ..
    vMagic := by
      rw [vaultOf, open0_A0]
      exact hV0.1
    rOwner := by rw [open0_A1]
    rSize := by
      rw [open0_A1]
      exact mkBytes_size ..
    rMagic := by
      rw [recOf, open0_A1]
      exact hR0.1
    rVault := by
      rw [recOf, open0_A1]
      exact hR0.2.1
    rMine := by
      rw [recOf, open0_A1]
      exact hR0.2.2.1 }

/-- The open-leg fixture pins its vault portfolio. -/
theorem open0_pinned : Pinned wVaultPk wPflPk wCorePid openChain0 := by
  have hV0 := mkVaultRead 10 (Or.inr rfl)
  have hP0 := openPflHdrRead
  exact
  { percKey := by
      rw [vaultOf, open0_A0]
      exact hV0.2.1
    pflKey := by
      rw [vaultOf, open0_A0]
      exact hV0.2.2.1
    owner := by rw [open0_A5]
    size := by
      rw [open0_A5]
      exact mkBytes_size ..
    magic := by
      rw [pflOf, open0_A5]
      exact hP0.1
    fits := by
      rw [pflOf, open0_A5, hP0.2.2.2.2.2.1, hP0.2.2.1]
      decide }

/-- The open leg of the fixture is ready: fresh market, settled marks, margin met. -/
theorem open0_ready : PortfolioReady openChain0 openReqMetas0 wPflPk wCorePid 0 := by
  have hL0 := openPflL0Read
  have hM32 := openMktRead 32 (Or.inl rfl)
  refine ⟨by
      rw [open0_A5, openPfl_legSum_zero]
      rfl,
    fun i hi hAct hSide => ?_⟩
  by_cases hi0 : i = 0
  · subst hi0
    unfold OpenLegReady MarketReady MarginReady
    rw [open0_A5]
    refine ⟨hL0.2.2.2.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.2.2,
      ⟨5, by decide, by decide, by
        rw [hL0.2.2.2.2.1]
        rfl⟩,
      by rw [hL0.2.2.2.2.1, open0_A11],
      by
        rw [hL0.2.2.2.2.1, open0_A11]
        exact mkBytes_size ..,
      by
        rw [hL0.2.2.2.2.1, open0_A11]
        exact hM32.1,
      by
        rw [hL0.2.2.2.2.1, open0_A11]
        simp only [Percolator.Core.Kernels.Specs.kSideOf, hL0.2.1, hL0.2.2.2.2.2.2.1,
          hM32.2.2.2.2.2.2.1, beq_self_eq_true, ↓reduceIte],
      fun _ => by
        rw [hL0.2.2.2.2.1, open0_A11]
        exact hM32.2.2.2.2.1,
      fun _ => hL0.2.2.1,
      by
        rw [hL0.2.2.2.2.1, open0_A11]
        simp only [effNat, oiOf, rawOf, marginReqNat, adlDustNat, newMarginNat, marginAdlFloorNat,
          hL0.2.1, hL0.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.1, hM32.2.2.2.2.2.1,
          hM32.2.2.2.2.2.2.2.1, hM32.2.2.2.2.2.2.2.2.1, hM32.2.2.2.2.2.2.2.2.2.1,
          hM32.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
        decide⟩
  · rw [open0_A5] at hAct
    exact absurd (openPfl_restIdle i hi hi0) hAct

/-- **Issue `#248(a)/(b)` Crown Jewel — 4-Step Open-Leg Delayed Exit (`delay = 10 > 0`):**
    1. REAL Op 5 (`RequestWithdrawVault`) at slot 32 on an open long-leg vault (`totalIm = 100_000`),
       queuing `pending = 100_000`, `unlock = 42`, `exitCap = 105_000`,
    2. Slot advances to `42` with updated market oracle (`lastOracleSlot = 42`), vault & receipt untouched,
    3. REAL Core Op 10 (`RefreshLeg`) at slot 42 stamps `L0.lastRefreshSlot := 42`, preserving legs `1..7`
       and keeping vault & receipt untouched,
    4. REAL Op 3 (`WithdrawVault`) settles matured queued receipt (`Or.inr` branch) via real Core +
       SPL Token CPI with `m = 1` live expo `-8` pinned Pyth V2 feed, paying `pay = 105_000`! -/
theorem delayedExitOpenLegWithRefreshNV_proved : DelayedExitOpenLegWithRefreshNV := by
  have hV0 := mkVaultRead 10 (Or.inr rfl)
  have hR0 := wRecRead
  have hP0 := openPflHdrRead
  have hL0 := openPflL0Read
  have hM32 := openMktRead 32 (Or.inl rfl)
  have hM42 := openMktRead 42 (Or.inr rfl)
  have hBound0 := open0_bound
  have hPin0 := open0_pinned
  have hReady0 := open0_ready
  -- Step 1: REAL Op 5 RequestWithdrawVault at slot 32
  obtain ⟨hOkReq, hReqSlot, hReqTs, hRecReq, hVaultReq, hVDataReq, hFrameReq, hShapeReq, hLedgerReq⟩ :=
    op5_request_exact (c := openChain0) (mkts := [TxAccMeta.mk wMktPk false]) (pnl := 0)
      open0_reqSetup open0_reqFunded open0_funded hBound0 hPin0 hReady0
      (by
        rw [equity, pflOf, open0_A5, hP0.2.2.2.2.2.1, hP0.2.2.1]
        decide)
      (requestWithdrawIx_tag 100000) (by decide)
      (by
        rw [requestWithdrawIx_req100k]
        decide)
      (by
        rw [requestWithdrawIx_req100k, recOf, open0_A1, hR0.2.2.2.1]
        decide)
      (by
        rw [recOf, vaultOf, open0_A0, open0_A1, hR0.2.2.2.1, hV0.2.2.2.1]
        decide)
      (by
        rw [requestWithdrawIx_req100k, vaultOf, open0_A0, hV0.2.2.2.1]
        decide)
      (by
        rw [recOf, open0_A1]
        exact hR0.2.2.2.2.2.1)
      (by
        rw [vaultOf, open0_A0, hV0.2.2.2.2.1]
        decide)
      (by
        rw [requestWithdrawIx_req100k, vaultOf, open0_A0, hV0.2.2.2.2.2.1]
        decide)
  let cReq := runVault openChain0 wPid openReqMetas0 wSg (requestWithdrawIx 100000)
  -- Step 2: Advance slot to 42 and update market oracle to slot 42 (vault & receipt bit-for-bit untouched)
  let c1 : Chain :=
    { cReq with
      slot := 42
      accts := fun k => if k = wMktPk then some (mkOpenMktA 42) else cReq.accts k
      keysConsistent := fun k a ha => by
        by_cases hm : k = wMktPk
        · subst hm
          simp only [↓reduceIte, Option.some.injEq] at ha
          rw [← ha]
        · simp only [hm, ↓reduceIte] at ha
          exact cReq.keysConsistent k a ha }
  have hC1Slot : c1.slot = 42 := rfl
  have hC1Ts : c1.unixTimestamp = 1000 := hReqTs
  have hC1V : c1.accts wVaultPk = cReq.accts wVaultPk := by
    change (if wVaultPk = wMktPk then some (mkOpenMktA 42) else cReq.accts wVaultPk) = _
    simp only [show wVaultPk ≠ wMktPk by decide, ↓reduceIte]
  have hC1R : c1.accts wRecPk = cReq.accts wRecPk := by
    change (if wRecPk = wMktPk then some (mkOpenMktA 42) else cReq.accts wRecPk) = _
    simp only [show wRecPk ≠ wMktPk by decide, ↓reduceIte]
  have hC1Mkt : c1.acctOrEmpty wMktPk = mkOpenMktA 42 := by
    unfold Chain.acctOrEmpty
    have hEq : c1.accts wMktPk = some (mkOpenMktA 42) := by
      change (if wMktPk = wMktPk then some (mkOpenMktA 42) else cReq.accts wMktPk) = _
      simp only [↓reduceIte]
    rw [hEq]
  have hC1Other (k : Pubkey) (hV : k ≠ wVaultPk) (hR : k ≠ wRecPk) (hM : k ≠ wMktPk) :
      c1.accts k = openChain0.accts k := by
    change (if k = wMktPk then some (mkOpenMktA 42) else cReq.accts k) = _
    simp only [hM, ↓reduceIte]
    exact hFrameReq k hV hR
  have hC1OtherAcct (k : Pubkey) (hV : k ≠ wVaultPk) (hR : k ≠ wRecPk) (hM : k ≠ wMktPk) :
      c1.acctOrEmpty k = openChain0.acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [hC1Other k hV hR hM]
  have hLedgerFunds1 : LedgerFunds c1 := by
    refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
    · by_cases hm : k = wMktPk
      · subst hm
        change (if wMktPk = wMktPk then some (mkOpenMktA 42) else cReq.accts wMktPk) = some a at ha
        simp only [↓reduceIte, Option.some.injEq] at ha
        rw [← ha]
        decide
      · change (if k = wMktPk then some (mkOpenMktA 42) else cReq.accts k) = some a at ha
        simp only [hm, ↓reduceIte] at ha
        exact hLedgerReq.1 k a ha
    · by_cases hm : k = wMktPk
      · subst hm
        change (if wMktPk = wMktPk then some (mkOpenMktA 42) else cReq.accts wMktPk) = some a at ha
        simp only [↓reduceIte, Option.some.injEq] at ha
        have hSz165 := hNat.2.1
        rw [← ha, mkBytes_size] at hSz165
        exact absurd hSz165 (by decide)
      · change (if k = wMktPk then some (mkOpenMktA 42) else cReq.accts k) = some a at ha
        simp only [hm, ↓reduceIte] at ha
        exact hLedgerReq.2 k a ha hNat
  -- Step 3: REAL Core Op 10 RefreshLeg at slot 42
  have hRefSetup : LocalTxSetup c1 openRefMetas0 [] coreRefreshLegIx wCorePid := by
    refine ⟨fun m0 hm => ?_, by decide, by decide, by decide⟩
    simp only [openRefMetas0, coreRefreshLegMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4, mkBytes_size]
      decide
    · rw [hC1Mkt, mkBytes_size]
      decide
    · rw [hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5, mkBytes_size]
      decide
  have hRefFunded : Funded c1 openRefMetas0 := by
    intro i hi
    have hFin : ∀ x : Fin 3,
        (c1.acctOrEmpty (openRefMetas0[x.val]'x.isLt).key).lamports ≠ 0 := by
      intro x
      match x with
      | ⟨0, _⟩ =>
        change (c1.acctOrEmpty wDexPk).lamports ≠ 0
        rw [hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4]
        decide
      | ⟨1, _⟩ =>
        change (c1.acctOrEmpty wMktPk).lamports ≠ 0
        rw [hC1Mkt]
        decide
      | ⟨2, _⟩ =>
        change (c1.acctOrEmpty wPflPk).lamports ≠ 0
        rw [hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
        decide
    exact hFin i
  have hCrankWire : CrankWire c1 wCorePid wDexPk wMktPk wPflPk 0 :=
    { own := fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · rw [hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4]
        · rw [hC1Mkt]
        · rw [hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
      size := ⟨by
          rw [hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4]
          exact mkBytes_size ..,
        by
          rw [hC1Mkt]
          exact mkBytes_size ..,
        by
          rw [hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
          exact mkBytes_size ..⟩
      magic := ⟨by
          rw [dexOf, hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4]
          exact wDexRead.1,
        by
          rw [mktOf, hC1Mkt]
          exact hM42.1,
        by
          rw [hdrOf, hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
          exact hP0.1⟩
      link := ⟨by
          rw [mktOf, hC1Mkt]
          exact hM42.2.2.1,
        by
          rw [hdrOf, hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
          exact hP0.2.2.2.1,
        by
          rw [legOf_eq_typedLegOf, hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
          exact hL0.2.2.2.2.1⟩
      slot := by decide
      hit := ⟨by
          change (TypedChainComposition.legOf (c1.acctOrEmpty wPflPk) 0).active ≠ 0
          rw [hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5, hL0.1]
          decide,
        by
          change (TypedChainComposition.legOf (c1.acctOrEmpty wPflPk) 0).marketId = (mktOf c1 wMktPk).marketId
          rw [mktOf, hC1OtherAcct wPflPk (by decide) (by decide) (by decide),
            open0_A5, hC1Mkt, hL0.2.2.2.1, hM42.2.2.2.1]⟩
      first := fun _ hj => absurd hj (Nat.not_lt_zero _) }
  have hSyncFits : SyncFits (PromiseCoreCranksFwd.legOf c1 wPflPk 0) (mktOf c1 wMktPk) (hdrOf c1 wPflPk) := by
    rw [legOf_eq_typedLegOf, mktOf, hdrOf, hC1OtherAcct wPflPk (by decide) (by decide) (by decide),
      open0_A5, hC1Mkt]
    refine ⟨by
        simp only [effNat, hL0.2.1, hL0.2.2.2.2.2.1, hM42.2.2.2.2.2.1,
          hM42.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.1, ↓reduceIte]
        decide,
      fun bps hbps => by
        rcases hbps with rfl | rfl
        · simp only [effNat, oiOf, rawOf, marginReqNat, adlDustNat, hL0.2.1, hL0.2.2.2.2.2.1,
            hM42.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.1,
            hM42.2.2.2.2.2.2.2.2.2.1, ↓reduceIte]
          decide
        · simp only [effNat, oiOf, rawOf, marginReqNat, adlDustNat, hL0.2.1, hL0.2.2.2.2.2.1,
            hM42.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.1,
            hM42.2.2.2.2.2.2.2.2.2.2.1, ↓reduceIte]
          decide,
      by
        simp only [effNat, marginReqNat, adlDustNat, newMarginNat, marginAdlFloorNat,
          hP0.2.1, hL0.2.1, hL0.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.1,
          hM42.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.2.1,
          hM42.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
        decide,
      by
        simp only [effNat, marginReqNat, adlDustNat, newMarginNat, marginAdlFloorNat,
          hP0.2.2.2.2.2.2.1, hL0.2.1, hL0.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.1,
          hM42.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.2.2.1,
          hM42.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
        decide,
      by
        rw [hL0.2.2.2.2.2.2.2.2.2.2.2.1, hP0.2.2.1]
        decide,
      by
        rw [hP0.2.2.2.2.2.1, hP0.2.2.1]
        decide⟩
  obtain ⟨hOkRef, hC2SlotRaw, hC2TsRaw, nM, nI, hNM, hNI, hLanded, hOtherLegs, hFrameRef, hShapeRef, hLedgerFunds2⟩ :=
    op10_refreshLeg_with_rest (ch := c1) (i := 0) hRefSetup hRefFunded hLedgerFunds1
      ⟨rfl, rfl⟩ hCrankWire (Or.inl (by
        rw [mktOf, hC1Mkt]
        exact hM42.2.1))
      hSyncFits
      ⟨by
          change (TypedChainComposition.legOf (c1.acctOrEmpty wPflPk) 0).posPnl = 0
          rw [hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
          exact hL0.2.2.2.2.2.2.2.1,
        fun _ _ => by
          change (TypedChainComposition.legOf (c1.acctOrEmpty wPflPk) 0).entryK =
            Percolator.Core.Kernels.Specs.kSideOf (mktOf c1 wMktPk)
              (TypedChainComposition.legOf (c1.acctOrEmpty wPflPk) 0).side
          rw [mktOf, hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5, hC1Mkt]
          simp only [Percolator.Core.Kernels.Specs.kSideOf, hL0.2.1, hL0.2.2.2.2.2.2.1,
            hM42.2.2.2.2.2.2.1, beq_self_eq_true, ↓reduceIte]⟩
  let c2 := runCore c1 wCorePid openRefMetas0 [] coreRefreshLegIx
  have hC2Slot : c2.slot = 42 := hC2SlotRaw.trans hC1Slot
  have hC2Ts : c2.unixTimestamp = 1000 := hC2TsRaw.trans hC1Ts
  have hNM50k : nM = 50000 := by
    apply UInt64.toNat_inj.mp
    rw [hNM, show (0 : UInt64).toNat = 0 from rfl, legOf_eq_typedLegOf, mktOf,
      hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5, hC1Mkt]
    simp only [effNat, marginReqNat, adlDustNat, newMarginNat, marginAdlFloorNat,
      hL0.2.1, hL0.2.2.2.2.2.1, hM42.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.1,
      hM42.2.2.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
    decide
  have hNI100k : nI = 100000 := by
    apply UInt64.toNat_inj.mp
    rw [hNI, show (0 : UInt64).toNat = 0 from rfl, legOf_eq_typedLegOf, mktOf,
      hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5, hC1Mkt]
    simp only [effNat, marginReqNat, adlDustNat, newMarginNat, marginAdlFloorNat,
      hL0.2.1, hL0.2.2.2.2.2.1, hM42.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.1,
      hM42.2.2.2.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
    decide
  have hC2Hdr : hdrOf c2 wPflPk = PortfolioHeader.readBytes openPflA.data := by
    have hH : hdrOf c2 wPflPk =
        syncHdr (hdrOf c1 wPflPk) (PromiseCoreCranksFwd.legOf c1 wPflPk 0) nM nI := hLanded.2.2.1
    rw [hH, hNM50k, hNI100k, legOf_eq_typedLegOf, hdrOf,
      hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
    unfold syncHdr lockRebal
    cases hEqH : PortfolioHeader.readBytes openPflA.data with
    | mk mag tmm tlmm dx ow cap lim tim mc =>
      rw [hEqH] at hP0
      dsimp only at hP0
      rw [hP0.2.1, hP0.2.2.1, hP0.2.2.2.2.2.1, hP0.2.2.2.2.2.2.1,
        hL0.2.2.2.2.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.2.1]
      simp only [show ¬ ((50000 : UInt64) > 50000) by decide,
        show (50000 : UInt64) ≥ 50000 by decide,
        show (100000 : UInt64) ≥ 100000 by decide,
        show (50000 : UInt64) - 50000 + 50000 = 50000 by decide,
        show (100000 : UInt64) - 100000 + 100000 = 100000 by decide, ↓reduceIte]
  have hC2Dex : dexOf c2 wDexPk = Dex.readBytes wDexA.data := by
    have hD : dexOf c2 wDexPk = dexOf c1 wDexPk := hLanded.1
    rw [hD, dexOf, hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4]
  have hC2Mkt : mktOf c2 wMktPk = Market.readBytes (mkOpenMktA 42).data := by
    have hM : mktOf c2 wMktPk = mktOf c1 wMktPk := hLanded.2.1
    rw [hM, mktOf, hC1Mkt]
  have hC2L0 : TypedChainComposition.legOf (c2.acctOrEmpty wPflPk) 0 =
      { TypedChainComposition.legOf openPflA 0 with lastRefreshSlot := 42 } := by
    have hL : PromiseCoreCranksFwd.legOf c2 wPflPk 0 =
        PromiseCoreCranksFwd.released (syncLeg (hdrOf c1 wPflPk)
          (PromiseCoreCranksFwd.legOf c1 wPflPk 0) (mktOf c1 wMktPk) c1.slot nM nI) := hLanded.2.2.2
    rw [← legOf_eq_typedLegOf, hL, hNM50k, hNI100k, legOf_eq_typedLegOf, hdrOf, mktOf,
      hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5, hC1Mkt, hC1Slot]
    unfold PromiseCoreCranksFwd.released syncLeg lockRebal
    rw [ite_eq_right (fun hr => by
      have hS := hr.2.1
      change (TypedChainComposition.legOf openPflA 0).side = SIDE_FLAT at hS
      rw [hL0.2.1] at hS
      exact absurd hS (by decide))]
    simp only [hP0.2.2.1, hP0.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.2.1, hM42.2.2.2.2.1,
      show ¬ ((50000 : UInt64) > 50000) by decide, ↓reduceIte, beq_self_eq_true]
    cases hEqL : TypedChainComposition.legOf openPflA 0 with
    | mk act side bm po mid mk rawB ek pnl cmm cim lrs lmm =>
      rw [hEqL] at hL0
      dsimp only at hL0
      rw [hL0.2.2.1, hL0.2.2.2.2.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.1,
        hL0.2.2.2.2.2.2.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.2.2]
  have hC2RestIdle (i : Nat) (hi : i < 8) (hne : i ≠ 0) :
      (TypedChainComposition.legOf (c2.acctOrEmpty wPflPk) i).active = 0 := by
    have hJ : PromiseCoreCranksFwd.legOf c2 wPflPk (UInt64.ofNat i).toNat =
        PromiseCoreCranksFwd.legOf c1 wPflPk (UInt64.ofNat i).toNat :=
      hOtherLegs (UInt64.ofNat i) (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
        exact hi) (fun h => hne (by
          have h1 := congrArg UInt64.toNat h
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)] at h1
          exact h1))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)] at hJ
    rw [← legOf_eq_typedLegOf, hJ, legOf_eq_typedLegOf,
      hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
    exact openPfl_restIdle i hi hne
  have hC2Rest (k : Pubkey) (hD : k ≠ wDexPk) (hM : k ≠ wMktPk) (hP : k ≠ wPflPk) :
      c2.accts k = c1.accts k := hFrameRef k hD hM hP
  have hC2RestAcct (k : Pubkey) (hD : k ≠ wDexPk) (hM : k ≠ wMktPk) (hP : k ≠ wPflPk) :
      c2.acctOrEmpty k = c1.acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [hC2Rest k hD hM hP]
  have hC2OrigAcct (k : Pubkey) (hV : k ≠ wVaultPk) (hR : k ≠ wRecPk) (hD : k ≠ wDexPk)
      (hM : k ≠ wMktPk) (hP : k ≠ wPflPk) :
      c2.acctOrEmpty k = openChain0.acctOrEmpty k :=
    (hC2RestAcct k hD hM hP).trans (hC1OtherAcct k hV hR hM)
  have hC2VAcct : c2.acctOrEmpty wVaultPk = cReq.acctOrEmpty wVaultPk := by
    unfold Chain.acctOrEmpty
    rw [hC2Rest wVaultPk (by decide) (by decide) (by decide), hC1V]
  have hC2RAcct : c2.acctOrEmpty wRecPk = cReq.acctOrEmpty wRecPk := by
    unfold Chain.acctOrEmpty
    rw [hC2Rest wRecPk (by decide) (by decide) (by decide), hC1R]
  have hVData2 : (c2.acctOrEmpty wVaultPk).data =
      patch (mkVaultA 10).data PvOff.totalPendingShares.toNat (u64ToLeBytes 100000) := by
    rw [hC2VAcct]
    have hD : (cReq.acctOrEmpty wVaultPk).data =
        patch (openChain0.acctOrEmpty wVaultPk).data PvOff.totalPendingShares.toNat
          (u64ToLeBytes ((vaultOf openChain0 wVaultPk).totalPending + ixReq (requestWithdrawIx 100000))) :=
      hVDataReq
    rw [hD, open0_A0, vaultOf, open0_A0, hV0.2.2.2.2.2.1, requestWithdrawIx_req100k]
    rfl
  have hV2 : vaultOf c2 wVaultPk = { vaultOf openChain0 wVaultPk with totalPending := 100000 } := by
    rw [vaultOf, hC2VAcct]
    have hV' : vaultOf cReq wVaultPk =
        { vaultOf openChain0 wVaultPk with
          totalPending := (vaultOf openChain0 wVaultPk).totalPending + ixReq (requestWithdrawIx 100000) } :=
      hVaultReq
    rw [← vaultOf, hV', vaultOf, open0_A0, hV0.2.2.2.2.2.1, requestWithdrawIx_req100k]
    rfl
  have hR2_eq : recOf c2 wRecPk =
      requested openChain0 wVaultPk wPflPk (requestWithdrawIx 100000) (recOf openChain0 wRecPk) := by
    rw [recOf, hC2RAcct]
    exact hRecReq
  have hR2_shares : (recOf c2 wRecPk).shares = 500000 := by
    rw [hR2_eq]
    change (recOf openChain0 wRecPk).shares = 500000
    rw [recOf, open0_A1]
    exact hR0.2.2.2.1
  have hR2_owner : (recOf c2 wRecPk).owner = wOwnPk := by
    rw [hR2_eq]
    change (recOf openChain0 wRecPk).owner = wOwnPk
    rw [recOf, open0_A1]
    exact hR0.2.2.1
  have hR2_vault : (recOf c2 wRecPk).vault = wVaultPk := by
    rw [hR2_eq]
    change (recOf openChain0 wRecPk).vault = wVaultPk
    rw [recOf, open0_A1]
    exact hR0.2.1
  have hR2_magic : (recOf c2 wRecPk).magic = MAGIC_PVREC := by
    rw [hR2_eq]
    change (recOf openChain0 wRecPk).magic = MAGIC_PVREC
    rw [recOf, open0_A1]
    exact hR0.1
  have hR2_lastDep : (recOf c2 wRecPk).lastDeposit = 0 := by
    rw [hR2_eq]
    change (recOf openChain0 wRecPk).lastDeposit = 0
    rw [recOf, open0_A1]
    exact hR0.2.2.2.2.1
  have hR2_pend : (recOf c2 wRecPk).pending = 100000 := by
    rw [hR2_eq]
    exact requestWithdrawIx_req100k
  have hR2_unlock : (recOf c2 wRecPk).unlock = 42 := by
    rw [hR2_eq]
    change openChain0.slot + (vaultOf openChain0 wVaultPk).delay = 42
    rw [vaultOf, open0_A0, hV0.2.2.2.2.1]
    rfl
  have hR2_exitCap : (recOf c2 wRecPk).exitCap = 105000 := by
    rw [hR2_eq]
    change UInt64.ofNat (floorMulDiv (ixReq (requestWithdrawIx 100000)).toNat
      (equity (pflOf openChain0 wPflPk)).toNat (vaultOf openChain0 wVaultPk).totalShares.toNat) = 105000
    rw [requestWithdrawIx_req100k, equity, pflOf, vaultOf, open0_A5, open0_A0,
      hP0.2.2.2.2.2.1, hP0.2.2.1, hV0.2.2.2.1]
    decide
  have hV2_dex : byteArrayReadPubkey (c2.acctOrEmpty wVaultPk).data PvOff.dex.toNat = wDexPk := by
    rw [hVData2, patch_pubkey_lt (by
      rw [mkBytes_size]
      decide) (by decide)]
    exact hV0.2.2.2.2.2.2.1
  have hV2_matcher : byteArrayReadPubkey (c2.acctOrEmpty wVaultPk).data PvOff.allowedMatcherProg.toNat =
      wMatcherPk := by
    rw [hVData2, patch_pubkey_lt (by
      rw [mkBytes_size]
      decide) (by decide)]
    exact hV0.2.2.2.2.2.2.2.1
  have hV2_bump : byteArrayRead (c2.acctOrEmpty wVaultPk).data PvOff.pdaBump.toNat = 255 := by
    rw [hVData2, patch_byte_lt (by
      rw [mkBytes_size]
      decide) (by decide)]
    exact hV0.2.2.2.2.2.2.2.2.1
  have hV2_lockup : byteArrayReadU64 (c2.acctOrEmpty wVaultPk).data PvOff.lockupSlots.toNat = 0 := by
    rw [hVData2, patch_u64_lt (by
      rw [mkBytes_size]
      decide) (by decide)]
    exact hV0.2.2.2.2.2.2.2.2.2
  have hShapeReq' (k : Pubkey) :
      (cReq.acctOrEmpty k).owner = (openChain0.acctOrEmpty k).owner ∧
      (cReq.acctOrEmpty k).executable = (openChain0.acctOrEmpty k).executable ∧
      (cReq.acctOrEmpty k).data.size = (openChain0.acctOrEmpty k).data.size := hShapeReq k
  have hShape2 (k : Pubkey) :
      (c2.acctOrEmpty k).owner = (c1.acctOrEmpty k).owner ∧
      (c2.acctOrEmpty k).executable = (c1.acctOrEmpty k).executable ∧
      (c2.acctOrEmpty k).data.size = (c1.acctOrEmpty k).data.size := hShapeRef k
  -- Step 4: REAL Op 3 WithdrawVault at slot 42 with m = 1 live expo -8 pinned Pyth V2 feed
  have hPref2 : Prefix 12 c2 openWMetas0 wSg (withdrawVaultIx 100000) wPid := by
    refine ⟨agaveTxBounds_of_le c2 openWMetas0 wSg (withdrawVaultIx 100000) (by decide)
      (withdrawVaultIx_le64 100000) (fun m0 hm => ?_), by decide⟩
    rw [(hShape2 m0.key).2.2]
    simp only [openWMetas0, withdrawVaultMetas, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show c1.acctOrEmpty wVaultPk = cReq.acctOrEmpty wVaultPk by
        unfold Chain.acctOrEmpty
        rw [hC1V], (hShapeReq' wVaultPk).2.2, open0_A0, mkBytes_size]
      decide
    · rw [show c1.acctOrEmpty wRecPk = cReq.acctOrEmpty wRecPk by
        unfold Chain.acctOrEmpty
        rw [hC1R], (hShapeReq' wRecPk).2.2, open0_A1, mkBytes_size]
      decide
    · rw [hC1OtherAcct wOwnPk (by decide) (by decide) (by decide), open0_A2]
      decide
    · rw [hC1OtherAcct wDestPk (by decide) (by decide) (by decide), open0_A3, mkBytes_size]
      decide
    · rw [hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4, mkBytes_size]
      decide
    · rw [hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5, mkBytes_size]
      decide
    · rw [hC1OtherAcct wAuthPk (by decide) (by decide) (by decide), open0_A6]
      decide
    · rw [hC1OtherAcct wMintPk (by decide) (by decide) (by decide), open0_A7, mkBytes_size]
      decide
    · rw [hC1OtherAcct wDexVaultPk (by decide) (by decide) (by decide), open0_A8, mkBytes_size]
      decide
    · rw [hC1OtherAcct splTokenProgId (by decide) (by decide) (by decide), open0_A9]
      decide
    · rw [hC1OtherAcct wCorePid (by decide) (by decide) (by decide), open0_A10]
      decide
    · rw [hC1Mkt, mkBytes_size]
      decide
    · rw [hC1OtherAcct wAmmPk (by decide) (by decide) (by decide), open0_A12, mkBytes_size]
      decide
    · rw [hC1OtherAcct wFeedPk (by decide) (by decide) (by decide), open0_A13, mkBytes_size]
      decide
  have hReqW : ixReq (withdrawVaultIx 100000) = 100000 := withdrawVaultIx_req 100000 (Or.inr rfl)
  have hBase2 : VaultWithdrawBase c2 openWMetas0 wSg (withdrawVaultIx 100000) wPid
      (Nat.le_trans (Nat.le_add_right 11 1) openW_lenM) :=
    { ixLen := by
        rw [withdrawVaultIx_size]
        decide
      signed := List.mem_cons_self
      wrVault := by
        rw [openW_K0]
        decide
      wrRec := by
        rw [openW_K1]
        decide
      wrOwner := by
        rw [openW_K2]
        decide
      vaultOwner := by rw [openW_K0, hC2VAcct, (hShapeReq' wVaultPk).1, open0_A0]
      vaultSize := by
        rw [openW_K0, hC2VAcct, (hShapeReq' wVaultPk).2.2, open0_A0]
        exact mkBytes_size ..
      vaultMagic := by
        rw [openW_K0, hV2]
        change (vaultOf openChain0 wVaultPk).magic = MAGIC_PVAULT
        rw [vaultOf, open0_A0]
        exact hV0.1
      vaultPerc := by
        rw [openW_K0, openW_K10, hV2]
        change (vaultOf openChain0 wVaultPk).percProg = wCorePid
        rw [vaultOf, open0_A0]
        exact hV0.2.1
      vaultDex := by
        rw [openW_K0, openW_K4]
        exact hV2_dex
      vaultPfl := by
        rw [openW_K0, openW_K5, hV2]
        change (vaultOf openChain0 wVaultPk).portfolio = wPflPk
        rw [vaultOf, open0_A0]
        exact hV0.2.2.1
      tokProg := Or.inl rfl
      recOwner := by rw [openW_K1, hC2RAcct, (hShapeReq' wRecPk).1, open0_A1]
      recSize := by
        rw [openW_K1, hC2RAcct, (hShapeReq' wRecPk).2.2, open0_A1]
        exact mkBytes_size ..
      recMagic := by
        rw [openW_K1]
        exact hR2_magic
      recVault := by
        rw [openW_K0, openW_K1]
        exact hR2_vault
      recHolder := by
        rw [openW_K1, openW_K2]
        exact hR2_owner
      lockupFit := by
        rw [openW_K0, openW_K1, hR2_lastDep, hV2_lockup]
        decide
      lockupDone := by
        rw [openW_K0, openW_K1, hR2_lastDep, hV2_lockup, hC2Slot]
        decide
      pflOwner := by
        rw [openW_K5, openW_K10, (hShape2 wPflPk).1,
          hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
      pflSize := by
        rw [openW_K5, (hShape2 wPflPk).2.2,
          hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
        exact mkBytes_size ..
      pflMagic := by
        rw [openW_K5, pflOf, ← hdrOf, hC2Hdr]
        exact hP0.1
      sameSlotOk := Or.inr (by
        rw [openW_K1, hR2_lastDep, hC2Slot]
        decide)
      burnPos := by
        rw [hReqW]
        decide
      pendCover := by
        rw [openW_K0, openW_K1, hV2, hR2_pend, hReqW]
        decide
      totCover := by
        rw [openW_K0, openW_K1, hV2, hR2_shares]
        change (500000 : UInt64) ≤ (vaultOf openChain0 wVaultPk).totalShares
        rw [vaultOf, open0_A0, hV0.2.2.2.1]
        decide
      deadKeep := by
        rw [openW_K0, hV2, hReqW]
        change DEAD_PV_SHARES ≤ (vaultOf openChain0 wVaultPk).totalShares - 100000
        rw [vaultOf, open0_A0, hV0.2.2.2.1]
        decide
      capFit := by
        rw [openW_K5, pflOf, ← hdrOf, hC2Hdr, hP0.2.2.2.2.2.1, hP0.2.2.1]
        decide
      liveFit := by
        rw [openW_K0, openW_K5, hV2, pflOf, ← hdrOf, hC2Hdr, hP0.2.2.2.2.2.1, hP0.2.2.1, hReqW]
        have hTot : (vaultOf openChain0 wVaultPk).totalShares = 1000000 := by
          rw [vaultOf, open0_A0]
          exact hV0.2.2.2.1
        rw [hTot]
        decide
      capQuotFit := by
        dsimp only
        rw [openW_K0, openW_K1, hV2, hR2_shares, hReqW, hR2_pend, hR2_exitCap]
        have hDel : (vaultOf openChain0 wVaultPk).delay = 10 := by
          rw [vaultOf, open0_A0]
          exact hV0.2.2.2.2.1
        rw [hDel]
        decide }
  have hPayEq2 : (105000 : UInt64) = vaultWithdrawPayout c2 wVaultPk wRecPk wPflPk (withdrawVaultIx 100000) := by
    unfold vaultWithdrawPayout
    rw [hV2, hR2_pend, hR2_exitCap, pflOf, ← hdrOf, hC2Hdr, hReqW, hP0.2.2.2.2.2.1, hP0.2.2.1]
    change (105000 : UInt64) = _
    rw [vaultOf, open0_A0, hV0.2.2.2.1, hV0.2.2.2.2.1]
    decide
  have hOpenLegs2 : ∀ i < 8, let L := TypedChainComposition.legOf (c2.acctOrEmpty (openWMetas0[5]'(by decide)).key) i
      L.active ≠ 0 → L.side ≠ SIDE_FLAT → OpenCoreLegFresh c2 openWMetas0 1 openW_lenM L := by
    intro i hi L hAct hSide
    by_cases hi0 : i = 0
    · subst hi0
      unfold OpenCoreLegFresh
      dsimp only [L]
      rw [openW_K5, openW_K10, hC2L0]
      generalize hLDef : TypedChainComposition.legOf openPflA 0 = L0 at hL0 ⊢
      have hMktEq : Market.readBytes (c2.acctOrEmpty wMktPk).data =
          Market.readBytes (mkOpenMktA 42).data := hC2Mkt
      generalize hMDef : Market.readBytes (mkOpenMktA 42).data = M42 at hM42 hMktEq
      refine ⟨by
          change (42 : UInt64) = c2.slot
          rw [hC2Slot],
        hL0.2.2.2.2.2.2.2.2.2.2.2.2,
        by
          change L0.cachedMm ≤ L0.lockedMm
          rw [hL0.2.2.2.2.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.2.1]
          decide,
        ⟨⟨0, by decide⟩, hL0.2.2.2.2.1.symm⟩,
        by
          change (c2.acctOrEmpty L0.market).owner = wCorePid
          rw [hL0.2.2.2.2.1, (hShape2 wMktPk).1, hC1Mkt],
        by
          change (c2.acctOrEmpty L0.market).data.size = Market.size.toNat
          rw [hL0.2.2.2.2.1, (hShape2 wMktPk).2.2, hC1Mkt]
          exact mkBytes_size ..,
        by
          change (Market.readBytes (c2.acctOrEmpty L0.market).data).magic = MAGIC_MARKET
          rw [hL0.2.2.2.2.1, hMktEq]
          exact hM42.1,
        by
          change L0.entryK = Percolator.Core.Kernels.Specs.kSideOf
            (Market.readBytes (c2.acctOrEmpty L0.market).data) L0.side
          rw [hL0.2.2.2.2.1, hMktEq]
          simp only [Percolator.Core.Kernels.Specs.kSideOf, hL0.2.1, hL0.2.2.2.2.2.2.1,
            hM42.2.2.2.2.2.2.1, beq_self_eq_true, ↓reduceIte],
        fun _ => hL0.2.2.1,
        by
          change MarginReady { L0 with lastRefreshSlot := 42 }
            (Market.readBytes (c2.acctOrEmpty L0.market).data)
          rw [hL0.2.2.2.2.1, hMktEq]
          simp only [MarginReady, effNat, oiOf, rawOf, marginReqNat, adlDustNat, newMarginNat,
            marginAdlFloorNat, hL0.2.1, hL0.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.1,
            hM42.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.1,
            hM42.2.2.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
          decide,
        by
          have hMk : L0.market = wMktPk := hL0.2.2.2.2.1
          simp only [hMk, hMktEq, effNat, oiOf, rawOf, marginReqNat, adlDustNat, newMarginNat,
            marginAdlFloorNat, hL0.2.1, hL0.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.1,
            hM42.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.1,
            hM42.2.2.2.2.2.2.2.2.2.2.1, hM42.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
          decide⟩
    · dsimp only [L] at hAct
      rw [openW_K5] at hAct
      exact absurd (hC2RestIdle i hi hi0) hAct
  have hPnlSum2 : TypedChainComposition.legSum Leg.posPnl (c2.acctOrEmpty wPflPk) = 0 := by
    have hRng : List.range MAX_LEGS.toNat = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    unfold TypedChainComposition.legSum
    rw [hRng]
    simp [hC2L0, hL0.2.2.2.2.2.2.2.1,
      hC2RestIdle 1 (by omega) (by omega), hC2RestIdle 2 (by omega) (by omega),
      hC2RestIdle 3 (by omega) (by omega), hC2RestIdle 4 (by omega) (by omega),
      hC2RestIdle 5 (by omega) (by omega), hC2RestIdle 6 (by omega) (by omega),
      hC2RestIdle 7 (by omega) (by omega)]
  have hLedger2 : VaultCoreLedger (m := 1) hPref2 openW_lenM wStack wLinked 105000 :=
    { noReentry := List.not_mem_nil
      directToken := by decide
      tokenProg := rfl
      wrDest := by
        rw [openW_K3]
        decide
      wrDex := by
        rw [openW_K4]
        decide
      wrPfl := by
        rw [openW_K5]
        decide
      wrDexVault := by
        rw [openW_K8]
        decide
      authMax := by
        rw [openW_K6, hC2OrigAcct wAuthPk (by decide) (by decide) (by decide) (by decide) (by decide), open0_A6]
        decide
      tokenMax := by
        rw [openW_K9, hC2OrigAcct splTokenProgId (by decide) (by decide) (by decide) (by decide) (by decide), open0_A9]
        decide
      trailMax := fun k => by
        have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by omega)
        subst hk0
        dsimp only
        rw [openW_K11, (hShape2 wMktPk).2.2, hC1Mkt, mkBytes_size]
        decide
      authPda := by
        rw [openW_K0, openW_K6, hV2_bump]
        exact wAuthPk_valid.1
      authCurve := by
        rw [openW_K6]
        exact wAuthPk_valid.2
      dexOwner := by
        rw [openW_K4, openW_K10, (hShape2 wDexPk).1,
          hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4]
      dexNonExec := by
        rw [openW_K4, (hShape2 wDexPk).2.1,
          hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4]
      dexSize := by
        rw [openW_K4, (hShape2 wDexPk).2.2,
          hC1OtherAcct wDexPk (by decide) (by decide) (by decide), open0_A4]
        exact mkBytes_size ..
      dexMagic := by
        rw [openW_K4]
        change (dexOf c2 wDexPk).magic = MAGIC_DEX
        rw [hC2Dex]
        exact wDexRead.1
      dexMint := by
        rw [openW_K4, openW_K7]
        change (dexOf c2 wDexPk).quoteMint = wMintPk
        rw [hC2Dex]
        exact wDexRead.2.2.2.1
      dexVault := by
        rw [openW_K4, openW_K8]
        change (dexOf c2 wDexPk).vaultPda = wDexVaultPk
        rw [hC2Dex]
        exact wDexRead.2.2.2.2.1
      dexTotalCap := by
        rw [openW_K4]
        change (105000 : UInt64) ≤ (dexOf c2 wDexPk).totalCapital
        rw [hC2Dex, wDexRead.2.2.2.2.2.2]
        decide
      dexBalance := by
        rw [openW_K4]
        change (105000 : UInt64) ≤ (dexOf c2 wDexPk).vaultBalance
        rw [hC2Dex, wDexRead.2.2.2.2.2.1]
        decide
      pflNonExec := by
        rw [openW_K5, (hShape2 wPflPk).2.1,
          hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
      pflDex := by
        rw [openW_K4, openW_K5]
        change (hdrOf c2 wPflPk).dex = wDexPk
        rw [hC2Hdr]
        exact hP0.2.2.2.1
      pflOwner := by
        rw [openW_K5, openW_K6]
        change (hdrOf c2 wPflPk).owner = wAuthPk
        rw [hC2Hdr]
        exact hP0.2.2.2.2.1
      pflCapital := by
        rw [openW_K5]
        change (105000 : UInt64) ≤ (hdrOf c2 wPflPk).capital
        rw [hC2Hdr, hP0.2.2.2.2.2.1]
        decide
      pflExitGate := Or.inr (by
        rw [openW_K5]
        change (hdrOf c2 wPflPk).totalIm ≤ ((hdrOf c2 wPflPk).capital - 105000 + (hdrOf c2 wPflPk).totalLockedMm) / 5
        rw [hC2Hdr, hP0.2.2.2.2.2.2.1, hP0.2.2.2.2.2.1, hP0.2.2.1]
        decide)
      destOwner := by
        rw [openW_K3, openW_K2,
          hC2OrigAcct wDestPk (by decide) (by decide) (by decide) (by decide) (by decide), open0_A3]
        exact mkBytes_readPubkey 32 (by decide) _ (by decide)
      transfer := by
        rw [openW_K3, openW_K4, openW_K7, openW_K8,
          hC2OrigAcct wDestPk (by decide) (by decide) (by decide) (by decide) (by decide),
          hC2OrigAcct wMintPk (by decide) (by decide) (by decide) (by decide) (by decide),
          hC2OrigAcct wDexVaultPk (by decide) (by decide) (by decide) (by decide) (by decide),
          open0_A3, open0_A7, open0_A8]
        change SplTransferFacts wDexVaultA wMintA wDestA wMintPk wDexVaultPk 105000 (dexOf c2 wDexPk).decimals
        rw [hC2Dex]
        exact wSplTransfer (by decide)
      vaultPda := by
        have hB : (Dex.readBytes (c2.acctOrEmpty wDexPk).data).vaultBump = 254 := by
          change (dexOf c2 wDexPk).vaultBump = 254
          rw [hC2Dex]
          exact wDexRead.2.1
        rw [openW_K4, openW_K10, openW_K8, hB]
        exact wDexVaultPk_valid.1
      vaultCurve := by
        rw [openW_K8]
        exact wDexVaultPk_valid.2
      mktCountEq := by
        have hIm : (PortfolioHeader.readBytes (c2.acctOrEmpty wPflPk).data).totalIm = 100000 := by
          change (hdrOf c2 wPflPk).totalIm = 100000
          rw [hC2Hdr]
          exact hP0.2.2.2.2.2.2.1
        rw [openW_K5, hIm]
        decide
      mktLimit := by decide
      collatFresh := collatFresh_of_open openW_lenM
        (by
          rw [openW_K5, (hShape2 wPflPk).2.2,
            hC1OtherAcct wPflPk (by decide) (by decide) (by decide), open0_A5]
          exact mkBytes_size ..)
        hOpenLegs2 }
  have hSpot2 : ∀ k : Fin 1, MarketSpotReady c2 openWMetas0 1 openW_lenM openW_lenEq k := by
    intro k
    have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hk0
    have hAmm := openAmmRead
    have hFd := openFeedRead
    have hA12 : c2.acctOrEmpty wAmmPk = openAmmA :=
      (hC2OrigAcct wAmmPk (by decide) (by decide) (by decide) (by decide) (by decide)).trans open0_A12
    have hA13 : c2.acctOrEmpty wFeedPk = openFeedA :=
      (hC2OrigAcct wFeedPk (by decide) (by decide) (by decide) (by decide) (by decide)).trans open0_A13
    refine ⟨?_, fun _ j hj => by
      have hFin : ∀ x : Fin 13,
          (openWMetas0[x.val]'(Nat.lt_trans x.isLt (by decide))).key ≠ wFeedPk := by decide
      exact hFin ⟨j, hj⟩⟩
    dsimp only [AuditMarketSpotReady]
    rw [openW_K0, openW_K10, openW_K11, openW_K12, openW_K13]
    refine ⟨by rw [(hShape2 wMktPk).1, hC1Mkt],
      by
        rw [(hShape2 wMktPk).2.2, hC1Mkt]
        exact mkBytes_size ..,
      by
        change (mktOf c2 wMktPk).magic = MAGIC_MARKET
        rw [hC2Mkt]
        exact hM42.1,
      by
        change (mktOf c2 wMktPk).dex = byteArrayReadPubkey (c2.acctOrEmpty wVaultPk).data PvOff.dex.toNat
        rw [hC2Mkt, hM42.2.2.1, hV2_dex],
      Or.inr (Or.inr ?_)⟩
    refine ⟨by
        change (mktOf c2 wMktPk).status = STATUS_ACTIVE
        rw [hC2Mkt]
        exact hM42.2.1,
      by
        rw [hA12, hAmm.2.1]
        decide,
      by
        rw [hA12, hAmm.2.1]
        decide,
      ⟨⟨0, by
          rw [hA12, hAmm.2.1]
          decide⟩,
        by
          dsimp only
          rw [Nat.zero_mul, Nat.add_zero, hA12, hAmm.2.2.1]
          change (1 : UInt64) = (mktOf c2 wMktPk).marketId
          rw [hC2Mkt, hM42.2.2.2.1],
        fun j hj => by
          change j < 0 at hj
          omega,
        by
          dsimp only
          rw [Nat.zero_mul, Nat.add_zero, hA12, hA13]
          refine ⟨hAmm.2.2.2.1, fun _ => hFd.2.2.1.trans hAmm.2.2.2.2.2.2.2.2.2.symm,
            hAmm.2.2.2.2.2.2.2.1.symm, hAmm.2.2.2.2.2.2.2.2.1.symm,
            by
              rw [mkBytes_size]
              decide,
            hFd.1,
            by rw [hFd.2.1],
            by
              rw [hFd.2.2.2.1]
              decide,
            by
              rw [hFd.2.2.2.1]
              decide,
            by
              rw [hFd.2.2.2.2.2.2.1]
              decide,
            by
              rw [hC2Ts]
              decide,
            Or.inl ⟨by
                rw [hFd.2.2.2.2.2.2.1, hC2Ts]
                decide,
              by
                rw [hFd.2.2.2.2.2.2.1, hAmm.2.2.2.2.2.1, hC2Ts]
                decide⟩,
            by
              rw [hFd.2.2.2.2.2.2.2, hC2Slot]
              decide,
            1000000, 6, ?_,
            by
              rw [hAmm.2.2.2.2.2.2.1]
              decide,
            by
              rw [hAmm.2.2.2.2.2.2.1]
              decide,
            by
              change (mktOf c2 wMktPk).markPrice = 1000000
              rw [hC2Mkt]
              exact hM42.2.2.2.2.2.1⟩
          rw [hFd.2.2.2.1, hFd.2.2.2.2.1, hFd.2.2.2.2.2.1]
          unfold pythScaleOk
          have hPow2 : OracleAdapter.pow10Loop 1 (((0 : UInt32) - ((0 : UInt32) - 8)).toUInt64 - 6) = 100 := by
            simp [OracleAdapter.pow10Loop]
          simp only [hPow2]
          decide⟩⟩
  have hClk2 : VaultClockReady c2 openWMetas0 1 openW_lenM :=
    VaultClockReady.of_open openW_lenM
      (by
        rw [openW_K5]
        change (hdrOf c2 wPflPk).totalIm ≠ 0
        rw [hC2Hdr, hP0.2.2.2.2.2.2.1]
        decide)
      (by decide) (by decide) openW_lenEq hOpenLegs2
      (by
        rw [openW_K5, hPnlSum2]
        decide)
      (by
        rw [openW_K5]
        change (hdrOf c2 wPflPk).capital.toNat + (hdrOf c2 wPflPk).totalLockedMm.toNat < 2 ^ 64
        rw [hC2Hdr, hP0.2.2.2.2.2.1, hP0.2.2.1]
        decide)
      (by
        have hCap : (PortfolioHeader.readBytes (c2.acctOrEmpty wPflPk).data).capital = 1000000 := by
          change (hdrOf c2 wPflPk).capital = 1000000
          rw [hC2Hdr]
          exact hP0.2.2.2.2.2.1
        have hLmm : (PortfolioHeader.readBytes (c2.acctOrEmpty wPflPk).data).totalLockedMm = 50000 := by
          change (hdrOf c2 wPflPk).totalLockedMm = 50000
          rw [hC2Hdr]
          exact hP0.2.2.1
        rw [openW_K5, hPnlSum2, hCap, hLmm]
        decide)
      (fun j hj => by
        rw [openW_K12]
        have hFin : ∀ x : Fin 12,
            (openWMetas0[x.val]'(Nat.lt_trans x.isLt (by decide))).key ≠ wAmmPk := by decide
        exact hFin ⟨j, hj⟩)
      (by
        rw [openW_K5, openW_K12]
        change wAmmPk = (hdrOf c2 wPflPk).matcherCtx
        rw [hC2Hdr]
        exact hP0.2.2.2.2.2.2.2.symm)
      (by
        rw [openW_K0, openW_K12,
          hC2OrigAcct wAmmPk (by decide) (by decide) (by decide) (by decide) (by decide), open0_A12]
        exact hV2_matcher.symm)
      (by
        rw [openW_K12,
          hC2OrigAcct wAmmPk (by decide) (by decide) (by decide) (by decide) (by decide), open0_A12]
        exact mkBytes_size ..)
      (by
        rw [openW_K12,
          hC2OrigAcct wAmmPk (by decide) (by decide) (by decide) (by decide) (by decide), open0_A12]
        exact openAmmRead.1)
      hSpot2
  have hSettled2 := poly_cpi_settled c2 openWMetas0 wSg (withdrawVaultIx 100000) wPid 1 openW_lenM
    hPref2 (withdrawVaultIx_tag 100000) hBase2
    (by
      rw [openW_K1, hReqW, hR2_shares]
      decide)
    (Or.inr ⟨by
        rw [openW_K1, hR2_pend]
        decide,
      by
        rw [openW_K1, hReqW, hR2_pend]
        decide,
      by
        rw [openW_K1, hR2_unlock, hC2Slot]
        decide⟩)
    105000 (by decide) hPayEq2
    (by
      rw [openW_K1, hReqW, hR2_shares]
      decide)
    hLedgerFunds2 hLedger2 wCfg List.mem_cons_self hClk2 (by decide)
  have hRecLive2 : (c2.acctOrEmpty wRecPk).lamports ≠ 0 := by
    cases hLk : c2.accts wRecPk with
    | none =>
      exfalso
      have hSz := (hShape2 wRecPk).2.2
      rw [Chain.acctOrEmpty, hLk] at hSz
      have hSz1 : (c1.acctOrEmpty wRecPk).data.size = PvRecOff.size.toNat := by
        rw [show c1.acctOrEmpty wRecPk = cReq.acctOrEmpty wRecPk by
          unfold Chain.acctOrEmpty
          rw [hC1R], (hShapeReq' wRecPk).2.2, open0_A1]
        exact mkBytes_size ..
      rw [hSz1] at hSz
      exact absurd hSz (by decide)
    | some a =>
      rw [Chain.acctOrEmpty, hLk]
      exact hLedgerFunds2.1 wRecPk a hLk
  obtain ⟨hOkW2, hEffW2⟩ := withdrawPayEffects_of_settled (owner := wOwnPk)
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hRecLive2 (by decide) hLedgerFunds2
    (by
      have hSz := (hShape2 wVaultPk).2.2
      have hSz1 : (c1.acctOrEmpty wVaultPk).data.size = PvOff.size.toNat := by
        rw [show c1.acctOrEmpty wVaultPk = cReq.acctOrEmpty wVaultPk by
          unfold Chain.acctOrEmpty
          rw [hC1V], (hShapeReq' wVaultPk).2.2, open0_A0]
        exact mkBytes_size ..
      exact hSz.trans hSz1)
    (by
      have hSz := (hShape2 wRecPk).2.2
      have hSz1 : (c1.acctOrEmpty wRecPk).data.size = PvRecOff.size.toNat := by
        rw [show c1.acctOrEmpty wRecPk = cReq.acctOrEmpty wRecPk by
          unfold Chain.acctOrEmpty
          rw [hC1R], (hShapeReq' wRecPk).2.2, open0_A1]
        exact mkBytes_size ..
      exact hSz.trans hSz1)
    (by
      rw [hReqW]
      decide)
    (by
      rw [hReqW]
      change (100000 : UInt64) ≠ (recOf c2 wRecPk).shares
      rw [hR2_shares]
      decide)
    hSettled2
  rw [hReqW] at hEffW2
  have hDelay0 : (readVault (openChain0.acctOrEmpty wVaultPk).data).withdrawDelaySlots = 10 := by
    rw [open0_A0]
    exact hV0.2.2.2.2.1
  have hC1NonMkt (k : Pubkey) (hNe : k ≠ wMktPk) : c1.accts k = cReq.accts k := by
    change (if k = wMktPk then some (mkOpenMktA 42) else cReq.accts k) = cReq.accts k
    simp only [hNe, ↓reduceIte]
  have hC2Legs17 (j : Nat) (hGe : 1 ≤ j) (hLt : j < MAX_LEGS.toNat) :
      readLegAt (c2.acctOrEmpty wPflPk).data j = readLegAt (c1.acctOrEmpty wPflPk).data j := by
    have hLt8 : j < 8 := hLt
    have hJ : PromiseCoreCranksFwd.legOf c2 wPflPk (UInt64.ofNat j).toNat =
        PromiseCoreCranksFwd.legOf c1 wPflPk (UInt64.ofNat j).toNat :=
      hOtherLegs (UInt64.ofNat j) (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
        exact hLt8) (fun h => by
          have h1 := congrArg UInt64.toNat h
          have h0 : (0 : UInt64).toNat = 0 := rfl
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h1
          omega)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hJ
    exact hJ
  exact ⟨openChain0, c1, c2, wPid, wCorePid, wVaultPk, wRecPk, wOwnPk, wDestPk, wDexPk, wPflPk,
    wAuthPk, wMintPk, wDexVaultPk, splTokenProgId, wMktPk, wAmmPk, wFeedPk,
    100000, 100000, 105000,
    by
      rw [hDelay0]
      decide,
    by
      change (TypedChainComposition.legOf (openChain0.acctOrEmpty wPflPk) 0).active ≠ 0
      rw [open0_A5, hL0.1]
      decide,
    by
      change (TypedChainComposition.legOf (openChain0.acctOrEmpty wPflPk) 0).side ≠ SIDE_FLAT
      rw [open0_A5, hL0.2.1]
      decide,
    by
      change (0 : UInt64) < (TypedChainComposition.legOf (openChain0.acctOrEmpty wPflPk) 0).rawBasis
      rw [open0_A5, hL0.2.2.2.2.2.1]
      decide,
    by
      rw [open0_A5, hP0.2.2.2.2.2.2.1]
      decide,
    hOkReq,
    by
      change (recOf cReq wRecPk).pending = 100000
      have hR' : recOf cReq wRecPk =
          requested openChain0 wVaultPk wPflPk (requestWithdrawIx 100000) (recOf openChain0 wRecPk) := hRecReq
      rw [hR']
      exact requestWithdrawIx_req100k,
    by
      change (recOf cReq wRecPk).unlock =
        openChain0.slot + (readVault (openChain0.acctOrEmpty wVaultPk).data).withdrawDelaySlots
      have hR' : recOf cReq wRecPk =
          requested openChain0 wVaultPk wPflPk (requestWithdrawIx 100000) (recOf openChain0 wRecPk) := hRecReq
      rw [hR', hDelay0]
      change openChain0.slot + (vaultOf openChain0 wVaultPk).delay = 32 + 10
      rw [vaultOf, open0_A0, hV0.2.2.2.2.1]
      rfl,
    by
      rw [hC1Slot, hDelay0]
      rfl,
    by
      rw [hC1Slot]
      decide,
    hC1NonMkt, hOkRef, rfl,
    by
      change (TypedChainComposition.legOf (c2.acctOrEmpty wPflPk) 0).lastRefreshSlot = c1.slot
      rw [hC2L0, hC1Slot]
    , hC2Legs17, hC2Rest,
    by decide, hOkW2, hEffW2⟩


end Percolator.Vault.Proofs
