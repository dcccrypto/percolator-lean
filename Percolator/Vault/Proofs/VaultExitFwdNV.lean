import Percolator.Vault.Proofs.VaultExitFwd
import Percolator.Vault.Proofs.VaultSettleFwd
import Percolator.Vault.Proofs.VaultWitnessOpen

/-!
# Percolator.Vault.Proofs.VaultExitFwdNV

Concrete outer-existential (`∃`) non-vacuity witnesses for the `#253` cross-program universal
forward exit-liveness promises (`Percolator.Vault.CrossAudit`), paired 1-to-1 with
`WithdrawVaultSettles` and `SettleMaturedWithdrawSettles`:
- Re-pairs W1–W5 (`DelayedExitOpenLegWithRefreshNV`, `MaturedQueuedExitFlatNV`,
  `WithdrawVaultFullBurnPayPosNV`, `WithdrawVaultFullBurnPayZeroNV`,
  `WithdrawVaultPartialPayZeroNV`) to `WithdrawVaultSettles`,
- Adds a concrete **full-burn open-leg exit witness** (`burn = receipt.shares = 100_000`,
  `totalIm = 100_000 > 0`, `pay = 105_000 > 0`, live expo `-8` Pyth V2 feed, receipt reaped
  with `+1_000_000` lamports rent refund to `owner`) by directly applying
  `withdrawVaultSettles_proved`,
- Adds a concrete **`_checked` witness** (`withdrawVaultFullOpenChecked_proved`) instantiating
  `withdrawVault_full_cpi_checked` (`VaultClockReady.of_open`) on the exact same full-burn
  open-leg chain,
- Adds a concrete **Op 9 permissionless (`sg = []`) settlement witness**
  (`settleMaturedWithdrawSettlesNV_proved`) by directly applying
  `settleMaturedWithdrawSettles_proved` (`burn = 200_000`, `pay = 200_000 > 0`, `#194`
  recipient pinning, real `coreSplCpiHandler`),
- Discharges the complete `VaultCrossAuditPromises` bundle (`vaultCrossAudit_complete`).
-/
namespace Percolator.Vault.Proofs.ExitFwdNV

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.LinkedCpiAuto
open LeanSVM.Compiler.ProgramMachine LeanSVM.Verify.CertifiedProgramAuto
open Percolator Percolator.PercolatorVault Percolator.Core.Kernels.Specs
open Percolator.Vault.Audit Percolator.Vault.CrossAudit
open Percolator.Vault.Proofs Percolator.Vault.Proofs.Witness248
open Percolator.Vault.Proofs.ExitFwd Percolator.Vault.Proofs.SettleFwd
open Percolator.Verify Percolator.Verify.PromiseVaultPayFwd
open Percolator.Verify.PromiseVaultDelayedExitFwd Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.TypedCertifiedPercolatorVault

/-! ### 1. Shared Fixture Helpers -/

private theorem ledgerFunds_of_all_pos (l : List ChainAcct) (s u : UInt64)
    (hPos : ∀ a ∈ l, a.lamports ≠ 0) (hNoNat : ∀ a ∈ l, ¬ NativeAccount a) :
    LedgerFunds
      ({ accts := acctLookup l
         slot := s
         unixTimestamp := u
         keysConsistent := acctLookup_key l } : Chain) :=
  ⟨fun _ a ha => hPos a (acctLookup_mem l _ a ha),
   fun _ a ha hN => absurd hN (hNoNat a (acctLookup_mem l _ a ha))⟩

private theorem not_native_of_owner {a : ChainAcct} (h : a.owner ≠ splTokenProgId) : ¬ NativeAccount a :=
  fun hN => h hN.1

private theorem not_native_of_isNative {a : ChainAcct} (h : a.splIsNative = 0) : ¬ NativeAccount a :=
  fun hN => hN.2.2 h

private theorem vaultCoreLedger_of_audit {c : Chain}
    {pid corePid vault receipt owner destTok dex pfl auth mint dexVault : Pubkey}
    {trail : List Pubkey} {sg : List Pubkey} {ix : ByteArray} {m : Nat} {pay : UInt64}
    (hLenM : 11 + m ≤ (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail).length)
    (S : Prefix (11 + m) c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) sg ix pid)
    (hSz1856 : ∀ a ∈ withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail, (c.acctOrEmpty a.key).data.size ≤ 1856)
    (hCoreNotTok : corePid ≠ splTokenProgId)
    (hPflSz : (c.acctOrEmpty pfl).data.size = PflOff.size.toNat)
    (hFresh : AuditPortfolioFresh c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint
      dexVault splTokenProgId corePid trail) vault pfl corePid m hLenM)
    (hCS : AuditCoreSplFacts c pid corePid vault owner destTok dex pfl auth mint dexVault pay) :
    VaultCoreLedger S hLenM [] [pubkeyToBytes corePid] pay := by
  let wm := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
    splTokenProgId corePid trail
  have hWr (j : Nat) (hj : j < wm.length) (hw : (wm[j]'hj).isWritable = true) :
      metaIsWritable wm (wm[j]'hj).key = true :=
    List.any_eq_true.mpr ⟨wm[j]'hj, List.getElem_mem hj, by simp [hw]⟩
  have hLen11 : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  have hMkt := auditPortfolioFresh_mktCount (hK5 := rfl) (auditPortfolioFresh_len_le64 hFresh) hFresh
  exact
    { noReentry := by simp
      directToken := by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
        intro hEq
        exact hCoreNotTok (pubkeyToBytes_injective hEq).symm
      tokenProg := rfl
      wrDest := hWr 3 (by omega) rfl
      wrDex := hWr 4 (by omega) rfl
      wrPfl := hWr 5 (by omega) rfl
      wrDexVault := hWr 8 (by omega) rfl
      authMax := Nat.le_trans (hSz1856 ⟨auth, false⟩ (by simp [withdrawVaultMetas])) (by decide)
      tokenMax := Nat.le_trans
        (hSz1856 ⟨splTokenProgId, false⟩ (by simp [withdrawVaultMetas])) (by decide)
      trailMax := fun k => Nat.le_trans (hSz1856 (wm[11 + k.val]'(by
        have hK := k.isLt
        change 11 + m ≤ wm.length at hLenM
        omega)) (List.getElem_mem _)) (by decide)
      authPda := hCS.authPda
      authCurve := hCS.authOffCurve
      dexOwner := hCS.dexOwner
      dexNonExec := hCS.dexNonExec
      dexSize := hCS.dexSize
      dexMagic := hCS.dexMagic
      dexMint := hCS.dexMint
      dexVault := hCS.dexVaultPda
      dexTotalCap := hCS.dexTotalCap
      dexBalance := hCS.dexBalance
      pflNonExec := hCS.pflNonExec
      pflDex := hCS.pflDex
      pflOwner := hCS.pflOwner
      pflCapital := hCS.pflCapital
      pflExitGate := hCS.pflExitGate
      destOwner := hCS.destOwner
      transfer := hCS.transfer
      vaultPda := hCS.vaultPda
      vaultCurve := hCS.vaultOffCurve
      mktCountEq := hMkt.1
      mktLimit := hMkt.2
      collatFresh := auditPortfolioFresh_to_collatFresh rfl rfl hPflSz hFresh }

private theorem readVault_mkBytes {fs : List (Nat × List UInt8)}
    {totSh delay totPend : UInt64} {bump : UInt8}
    (hMag : putU32 fs PvOff.magic.toNat = MAGIC_PVAULT)
    (hPerc : putPk fs PvOff.percProg.toNat = wCorePid)
    (hDex : putPk fs PvOff.dex.toNat = wDexPk)
    (hPfl : putPk fs PvOff.vaultPortfolio.toNat = wPflPk)
    (hTot : putU64 fs PvOff.totalShares.toNat = totSh)
    (hMat : putPk fs PvOff.allowedMatcherProg.toNat = wMatcherPk)
    (hDel : putU64 fs PvOff.withdrawDelaySlots.toNat = delay)
    (hPend : putU64 fs PvOff.totalPendingShares.toNat = totPend)
    (hLock : putU64 fs PvOff.lockupSlots.toNat = 0)
    (hBump : putFieldList fs PvOff.pdaBump.toNat = bump) :
    let ba := mkBytes PvOff.size.toNat fs
    let V := readVault ba
    V.magic = MAGIC_PVAULT ∧ V.percProg = wCorePid ∧ readVaultDex ba = wDexPk ∧
    V.vaultPortfolio = wPflPk ∧ V.totalShares = totSh ∧ V.allowedMatcherProg = wMatcherPk ∧
    V.withdrawDelaySlots = delay ∧ V.totalPendingShares = totPend ∧
    readVaultLockup ba = 0 ∧ V.pdaBump = bump := by
  dsimp only [readVault, readVaultDex, readVaultLockup]
  exact ⟨mkBytes_readU32 _ (by decide) _ hMag, mkBytes_readPubkey _ (by decide) _ hPerc,
    mkBytes_readPubkey _ (by decide) _ hDex, mkBytes_readPubkey _ (by decide) _ hPfl,
    mkBytes_readU64 _ (by decide) _ hTot, mkBytes_readPubkey _ (by decide) _ hMat,
    mkBytes_readU64 _ (by decide) _ hDel, mkBytes_readU64 _ (by decide) _ hPend,
    mkBytes_readU64 _ (by decide) _ hLock,
    by
      rw [mkBytes_read _ _ _ (by decide)]
      exact hBump⟩

private theorem readReceipt_mkBytes {fs : List (Nat × List UInt8)}
    {shares pend unlock cap : UInt64}
    (hMag : putU32 fs PvRecOff.magic.toNat = MAGIC_PVREC)
    (hV : putPk fs PvRecOff.vault.toNat = wVaultPk)
    (hO : putPk fs PvRecOff.owner.toNat = wOwnPk)
    (hSh : putU64 fs PvRecOff.shares.toNat = shares)
    (hDep : putU64 fs PvRecOff.lastDepositSlot.toNat = 0)
    (hPend : putU64 fs PvRecOff.pendingWithdrawShares.toNat = pend)
    (hUnl : putU64 fs PvRecOff.withdrawUnlockSlot.toNat = unlock)
    (hCap : putU64 fs PvRecOff.exitCapPayout.toNat = cap) :
    let R := readReceipt (mkBytes PvRecOff.size.toNat fs)
    R.magic = MAGIC_PVREC ∧ R.vault = wVaultPk ∧ R.owner = wOwnPk ∧ R.shares = shares ∧
    R.lastDepositSlot = 0 ∧ R.pendingWithdrawShares = pend ∧
    R.withdrawUnlockSlot = unlock ∧ R.exitCapPayout = cap := by
  dsimp only [readReceipt]
  exact ⟨mkBytes_readU32 _ (by decide) _ hMag, mkBytes_readPubkey _ (by decide) _ hV,
    mkBytes_readPubkey _ (by decide) _ hO, mkBytes_readU64 _ (by decide) _ hSh,
    mkBytes_readU64 _ (by decide) _ hDep, mkBytes_readU64 _ (by decide) _ hPend,
    mkBytes_readU64 _ (by decide) _ hUnl, mkBytes_readU64 _ (by decide) _ hCap⟩

/-! ### 2. Concrete Full-Burn Open-Leg Exit Fixture (`burn = shares = 100_000`, `pay = 105_000`) -/

private def foVaultFields : List (Nat × List UInt8) :=
  [(PvOff.magic.toNat, u32Le MAGIC_PVAULT), (PvOff.percProg.toNat, pkToLeBytes wCorePid),
   (PvOff.dex.toNat, pkToLeBytes wDexPk), (PvOff.vaultPortfolio.toNat, pkToLeBytes wPflPk),
   (PvOff.totalShares.toNat, u64ToLeBytes 1000000),
   (PvOff.allowedMatcherProg.toNat, pkToLeBytes wMatcherPk),
   (PvOff.withdrawDelaySlots.toNat, u64ToLeBytes 10),
   (PvOff.totalPendingShares.toNat, u64ToLeBytes 100000),
   (PvOff.pdaBump.toNat, [255])]

private def foRecFields : List (Nat × List UInt8) :=
  [(PvRecOff.magic.toNat, u32Le MAGIC_PVREC), (PvRecOff.vault.toNat, pkToLeBytes wVaultPk),
   (PvRecOff.owner.toNat, pkToLeBytes wOwnPk), (PvRecOff.shares.toNat, u64ToLeBytes 100000),
   (PvRecOff.pendingWithdrawShares.toNat, u64ToLeBytes 100000),
   (PvRecOff.withdrawUnlockSlot.toNat, u64ToLeBytes 42),
   (PvRecOff.exitCapPayout.toNat, u64ToLeBytes 105000)]

private def foPflFields : List (Nat × List UInt8) :=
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
   (b + Leg.lastRefreshSlotOff.toNat, u64ToLeBytes 42),
   (b + Leg.cachedMmOff.toNat, u64ToLeBytes 50000),
   (b + Leg.cachedImOff.toNat, u64ToLeBytes 100000),
   (b + Leg.lockedMmOff.toNat, u64ToLeBytes 50000)]

private def foMktFields : List (Nat × List UInt8) :=
  [(Market.magicOff.toNat, u32Le MAGIC_MARKET),
   (Market.statusOff.toNat, [STATUS_ACTIVE]),
   (Market.dexOff.toNat, pkToLeBytes wDexPk),
   (Market.marketIdOff.toNat, u64ToLeBytes 1),
   (Market.lastOracleSlotOff.toNat, u64ToLeBytes 42),
   (Market.markPriceOff.toNat, u64ToLeBytes 1000000),
   (Market.kLongOff.toNat, u64ToLeBytes K_ZERO),
   (Market.oiLongOff.toNat, u64ToLeBytes 1000000),
   (Market.rawBasisLongOff.toNat, u64ToLeBytes 1000000),
   (Market.mmBpsOff.toNat, u64ToLeBytes 500),
   (Market.imBpsOff.toNat, u64ToLeBytes 1000),
   (Market.minMmOff.toNat, u64ToLeBytes 1000)]

private def foAmmFields : List (Nat × List UInt8) :=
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

private def foFeedFields : List (Nat × List UInt8) :=
  [(0, u64ToLeBytes OracleAdapter.DISC_PYTH_V2),
   (OracleAdapter.PythOff.verLevel.toNat, [1]),
   (OracleAdapter.PythOff.feedId.toNat, pkToLeBytes wFeedIdPk),
   (OracleAdapter.PythOff.price.toNat, u64ToLeBytes 100000000),
   (OracleAdapter.PythOff.conf.toNat, u64ToLeBytes 501),
   (OracleAdapter.PythOff.expo.toNat, u32Le ((0 : UInt32) - 8)),
   (OracleAdapter.PythOff.publishTime.toNat, u64ToLeBytes 1000),
   (OracleAdapter.PythOff.postedSlot.toNat, u64ToLeBytes 42)]

private abbrev foVaultA : ChainAcct :=
  { key := wVaultPk, owner := wPid, lamports := 1000000,
    data := mkBytes PvOff.size.toNat foVaultFields, executable := false }

private abbrev foRecA : ChainAcct :=
  { key := wRecPk, owner := wPid, lamports := 1000000,
    data := mkBytes PvRecOff.size.toNat foRecFields, executable := false }

private abbrev foPflA : ChainAcct :=
  { key := wPflPk, owner := wCorePid, lamports := 1000000,
    data := mkBytes PflOff.size.toNat foPflFields, executable := false }

private abbrev foMktA : ChainAcct :=
  { key := wMktPk, owner := wCorePid, lamports := 1000000,
    data := mkBytes Market.size.toNat foMktFields, executable := false }

private abbrev foAmmA : ChainAcct :=
  { key := wAmmPk, owner := wMatcherPk, lamports := 1000000,
    data := mkBytes OracleAmmMatcher.AmmOff.size.toNat foAmmFields, executable := false }

private abbrev foFeedA : ChainAcct :=
  { key := wFeedPk, owner := wFeedProgPk, lamports := 1000000,
    data := mkBytes OracleAdapter.PythOff.minSize.toNat foFeedFields, executable := false }

private def foAccts : List ChainAcct :=
  [foVaultA, foRecA, wOwnA, wDestA, wDexA, foPflA, wMintA, wDexVaultA, foMktA, foAmmA, foFeedA]

private def foChain : Chain :=
  { accts := acctLookup foAccts
    slot := 42
    unixTimestamp := 1000
    keysConsistent := acctLookup_key foAccts }

private theorem fo_A0 : foChain.acctOrEmpty wVaultPk = foVaultA := rfl
private theorem fo_A1 : foChain.acctOrEmpty wRecPk = foRecA := rfl
private theorem fo_A2 : foChain.acctOrEmpty wOwnPk = wOwnA := rfl
private theorem fo_A3 : foChain.acctOrEmpty wDestPk = wDestA := rfl
private theorem fo_A4 : foChain.acctOrEmpty wDexPk = wDexA := rfl
private theorem fo_A5 : foChain.acctOrEmpty wPflPk = foPflA := rfl
private theorem fo_A6 : foChain.acctOrEmpty wAuthPk = emptyChainAcct wAuthPk := rfl
private theorem fo_A7 : foChain.acctOrEmpty wMintPk = wMintA := rfl
private theorem fo_A8 : foChain.acctOrEmpty wDexVaultPk = wDexVaultA := rfl
private theorem fo_A9 : foChain.acctOrEmpty splTokenProgId = emptyChainAcct splTokenProgId := rfl
private theorem fo_A10 : foChain.acctOrEmpty wCorePid = emptyChainAcct wCorePid := rfl
private theorem fo_A11 : foChain.acctOrEmpty wMktPk = foMktA := rfl
private theorem fo_A12 : foChain.acctOrEmpty wAmmPk = foAmmA := rfl
private theorem fo_A13 : foChain.acctOrEmpty wFeedPk = foFeedA := rfl

private theorem foVaultRead :
    let V := readVault foVaultA.data
    V.magic = MAGIC_PVAULT ∧ V.percProg = wCorePid ∧ readVaultDex foVaultA.data = wDexPk ∧
    V.vaultPortfolio = wPflPk ∧ V.totalShares = 1000000 ∧ V.allowedMatcherProg = wMatcherPk ∧
    V.withdrawDelaySlots = 10 ∧ V.totalPendingShares = 100000 ∧
    readVaultLockup foVaultA.data = 0 ∧ V.pdaBump = 255 :=
  readVault_mkBytes (fs := foVaultFields) (totSh := 1000000) (delay := 10) (totPend := 100000)
    (bump := 255) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem foRecRead :
    let R := readReceipt foRecA.data
    R.magic = MAGIC_PVREC ∧ R.vault = wVaultPk ∧ R.owner = wOwnPk ∧ R.shares = 100000 ∧
    R.lastDepositSlot = 0 ∧ R.pendingWithdrawShares = 100000 ∧
    R.withdrawUnlockSlot = 42 ∧ R.exitCapPayout = 105000 :=
  readReceipt_mkBytes (fs := foRecFields) (shares := 100000) (pend := 100000) (unlock := 42)
    (cap := 105000) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem foPflHdrRead :
    let H := PortfolioHeader.readBytes foPflA.data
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

private theorem foPflL0Read :
    let L := readLegAt foPflA.data 0
    L.active = 1 ∧ L.side = SIDE_LONG ∧ L.postOracle = 1 ∧ L.marketId = 1 ∧
    L.market = wMktPk ∧ L.rawBasis = 1000000 ∧ L.entryK = K_ZERO ∧ L.posPnl = 0 ∧
    L.lastRefreshSlot = 42 ∧ L.cachedMm = 50000 ∧ L.cachedIm = 100000 ∧
    L.lockedMm = 50000 ∧ L.bankruptMark = 0 := by
  dsimp only [readLegAt, Leg.readBytes, PflOff.headerSize, PflOff.legStride, Leg.size]
  refine ⟨by
      rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
      decide,
    by
      rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
      decide,
    by
      rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_slice_readU64 (by decide) _ (by decide) _ (by decide),
    mkBytes_slice_readPubkey (by decide) _ (by decide) _ (by decide),
    mkBytes_slice_readU64 (by decide) _ (by decide) _ (by decide),
    mkBytes_slice_readU64 (by decide) _ (by decide) _ (by decide),
    mkBytes_slice_readU64 (by decide) _ (by decide) _ (by decide),
    mkBytes_slice_readU64 (by decide) _ (by decide) _ (by decide),
    mkBytes_slice_readU64 (by decide) _ (by decide) _ (by decide),
    mkBytes_slice_readU64 (by decide) _ (by decide) _ (by decide),
    mkBytes_slice_readU64 (by decide) _ (by decide) _ (by decide),
    by
      rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
      decide⟩

private theorem foPflOtherInactive (i : Nat) (hi : i < 8) (hne : i ≠ 0) :
    (readLegAt foPflA.data i).active = 0 := by
  have hCase : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [readLegAt, Leg.readBytes, PflOff.headerSize, PflOff.legStride, Leg.size]
    rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
    decide

private theorem foMktRead :
    let M := Market.readBytes foMktA.data
    M.magic = MAGIC_MARKET ∧ M.status = STATUS_ACTIVE ∧ M.dex = wDexPk ∧ M.marketId = 1 ∧
    M.lastOracleSlot = 42 ∧ M.markPrice = 1000000 ∧ M.kLong = K_ZERO ∧
    M.oiLong = 1000000 ∧ M.rawBasisLong = 1000000 ∧
    M.mmBps = 500 ∧ M.imBps = 1000 ∧ M.minMm = 1000 := by
  dsimp only [Market.readBytes]
  refine ⟨mkBytes_readU32 _ (by decide) _ (by decide),
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readPubkey _ (by decide) _ (by decide),
    mkBytes_readU64 _ (by decide) _ (by decide),
    mkBytes_readU64 _ (by decide) _ (by decide),
    mkBytes_readU64 _ (by decide) _ (by decide),
    mkBytes_readU64 _ (by decide) _ (by decide),
    mkBytes_readU64 _ (by decide) _ (by decide),
    mkBytes_readU64 _ (by decide) _ (by decide),
    mkBytes_readU64 _ (by decide) _ (by decide),
    mkBytes_readU64 _ (by decide) _ (by decide),
    mkBytes_readU64 _ (by decide) _ (by decide)⟩

private theorem fo_szLe : ∀ a ∈ openWMetas0, (foChain.acctOrEmpty a.key).data.size ≤ 1856 := by
  intro a ha
  simp only [openWMetas0, withdrawVaultMetas, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [fo_A0, mkBytes_size]
    decide
  · rw [fo_A1, mkBytes_size]
    decide
  · rw [fo_A2]
    decide
  · rw [fo_A3, mkBytes_size]
    decide
  · rw [fo_A4, mkBytes_size]
    decide
  · rw [fo_A5, mkBytes_size]
    decide
  · rw [fo_A6]
    decide
  · rw [fo_A7, mkBytes_size]
    decide
  · rw [fo_A8, mkBytes_size]
    decide
  · rw [fo_A9]
    decide
  · rw [fo_A10]
    decide
  · rw [fo_A11, mkBytes_size]
    decide
  · rw [fo_A12, mkBytes_size]
    decide
  · rw [fo_A13, mkBytes_size]
    decide

private theorem fo_localSetup :
    LocalTxSetup foChain openWMetas0 [wOwnPk] (withdrawVaultIx 100000) wPid :=
  ⟨fun a ha => Nat.le_trans (fo_szLe a ha) (by decide), by decide, by decide, by decide⟩

private theorem fo_ledgerFunds : LedgerFunds foChain :=
  ledgerFunds_of_all_pos foAccts 42 1000
    (fun a ha => by
      simp only [foAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide)
    (fun a ha => by
      simp only [foAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_native_of_owner (by decide)
      · exact not_native_of_owner (by decide)
      · exact not_native_of_owner (by decide)
      · exact not_native_of_isNative (by
          unfold ChainAcct.splIsNative
          exact mkBytes_readU32 109 (by decide) 0 (by decide))
      · exact not_native_of_owner (by decide)
      · exact not_native_of_owner (by decide)
      · exact fun hN => absurd hN.2.1 (by
          rw [mkBytes_size]
          decide)
      · exact not_native_of_isNative (by
          unfold ChainAcct.splIsNative
          exact mkBytes_readU32 109 (by decide) 0 (by decide))
      · exact not_native_of_owner (by decide)
      · exact not_native_of_owner (by decide)
      · exact not_native_of_owner (by decide))

private theorem fo_payEq : auditWithdrawPayout foChain wVaultPk wRecPk wPflPk 100000 = 105000 := by
  unfold auditWithdrawPayout auditProRata
  dsimp only
  rw [fo_A0, fo_A1, fo_A5, foVaultRead.2.2.2.2.1, foVaultRead.2.2.2.2.2.2.1,
    foRecRead.2.2.2.1, foRecRead.2.2.2.2.2.1, foRecRead.2.2.2.2.2.2.2,
    foPflHdrRead.2.2.2.2.2.1, foPflHdrRead.2.2.1]
  decide

private theorem fo_exitPre :
    AuditVaultExitPre foChain wPid wCorePid wVaultPk wRecPk wOwnPk wDexPk wPflPk 100000 := by
  have hV := foVaultRead
  have hR := foRecRead
  have hP := foPflHdrRead
  refine
    { pidNotTok := by decide
      pidNotSys := by decide
      coreNotTok := by decide
      coreNot22 := by decide
      coreNotSys := by decide
      coreNotPid := by decide
      ledgerFunds := fo_ledgerFunds
      vaultOwner := rfl
      vaultSize := by rw [fo_A0, mkBytes_size]
      vaultMagic := by
                      rw [fo_A0]
                      exact hV.1
      vaultPerc := by
                     rw [fo_A0]
                     exact hV.2.1
      vaultDex := by
                    rw [fo_A0]
                    exact hV.2.2.1
      vaultPfl := by
                    rw [fo_A0]
                    exact hV.2.2.2.1
      recOwner := rfl
      recSize := by rw [fo_A1, mkBytes_size]
      recMagic := by
                    rw [fo_A1]
                    exact hR.1
      recVault := by
                    rw [fo_A1]
                    exact hR.2.1
      recHolder := by
                     rw [fo_A1]
                     exact hR.2.2.1
      pflOwner := rfl
      pflSize := by rw [fo_A5, mkBytes_size]
      pflMagic := by
                    rw [fo_A5]
                    exact hP.1
      lockupFit := by
                     rw [fo_A0, fo_A1, hV.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.1]
                     decide
      lockupDone := by
                      rw [fo_A0, fo_A1, hV.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.1]
                      decide
      sameSlotOk := Or.inr (by
                              rw [fo_A1, hR.2.2.2.2.1]
                              decide)
      burnPos := by decide
      burnLeShares := by
                        rw [fo_A1, hR.2.2.2.1]
                        decide
      totCover := by
                    rw [fo_A0, fo_A1, hR.2.2.2.1, hV.2.2.2.2.1]
                    decide
      deadKeep := by
                    rw [fo_A0, hV.2.2.2.2.1]
                    decide
      pendCover := by
                     rw [fo_A0, fo_A1, hR.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1]
                     decide
      capFit := by
                  rw [fo_A5, hP.2.2.2.2.2.1, hP.2.2.1]
                  decide
      liveFit := by
                   rw [fo_A0, fo_A5, hP.2.2.2.2.2.1, hP.2.2.1, hV.2.2.2.2.1]
                   decide
      fullLamFit := fun _ => by
                               rw [fo_A1, fo_A2]
                               decide }

private theorem fo_pnlSum : auditLegPosPnlSum foPflA.data = 0 := by
  unfold auditLegPosPnlSum
  change (List.map (fun j => if (readLegAt foPflA.data j).active = 0 then 0
    else (readLegAt foPflA.data j).posPnl.toNat) [0, 1, 2, 3, 4, 5, 6, 7]).sum = 0
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [foPflL0Read.1, foPflL0Read.2.2.2.2.2.2.2.1,
    foPflOtherInactive 1 (by decide) (by decide), foPflOtherInactive 2 (by decide) (by decide),
    foPflOtherInactive 3 (by decide) (by decide), foPflOtherInactive 4 (by decide) (by decide),
    foPflOtherInactive 5 (by decide) (by decide), foPflOtherInactive 6 (by decide) (by decide),
    foPflOtherInactive 7 (by decide) (by decide)]
  decide

private theorem foAmmRead :
    let d := foAmmA.data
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

private theorem foFeedRead :
    let d := foFeedA.data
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

private theorem fo_openLeg0 :
    AuditOpenLegFresh foChain openWMetas0 wCorePid 1 (by decide)
      (readLegAt (foChain.acctOrEmpty wPflPk).data 0) := by
  have hL0 := foPflL0Read
  have hM0 := foMktRead
  dsimp only [AuditOpenLegFresh]
  rw [fo_A5]
  generalize readLegAt foPflA.data 0 = L0 at hL0 ⊢
  rw [hL0.2.2.2.2.1, fo_A11]
  generalize Market.readBytes foMktA.data = M0 at hM0 ⊢
  unfold auditKSideOf auditNewMarginNat auditMarginAdlFloorNat auditMarginReqNat
    auditAdlDustNat auditEffNat auditOiOf auditRawOf
  dsimp only
  rw [hL0.2.2.2.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.2.2, hL0.2.2.2.2.2.2.2.2.2.1,
    hL0.2.2.2.2.2.2.2.2.2.2.2.1, hL0.2.2.2.2.2.2.1, hL0.2.1, hL0.2.2.1,
    hL0.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.1, hM0.1, hM0.2.2.2.2.1, hM0.2.2.2.2.2.1,
    hM0.2.2.2.2.2.2.1, hM0.2.2.2.2.2.2.2.1, hM0.2.2.2.2.2.2.2.2.1, hM0.2.2.2.2.2.2.2.2.2.1,
    hM0.2.2.2.2.2.2.2.2.2.2.1, hM0.2.2.2.2.2.2.2.2.2.2.2]
  have hSL : (if SIDE_LONG = SIDE_LONG then (1000000 : UInt64) else M0.oiShort) = 1000000 :=
    ite_eq_left rfl
  have hSR : (if SIDE_LONG = SIDE_LONG then (1000000 : UInt64) else M0.rawBasisShort) = 1000000 :=
    ite_eq_left rfl
  rw [hSL, hSR]
  refine ⟨rfl, rfl, by decide, ⟨⟨0, by decide⟩, rfl⟩, rfl, mkBytes_size .., rfl, rfl,
    fun _ => rfl,
    by
      change (1000000 * 1000000 + 1000000 - 1) / 1000000 < 2 ^ 64
      omega,
    by
      change (((1000000 * 1000000 + 1000000 - 1) / 1000000) * 500 + 10000 - 1) / 10000 + 0 < 2 ^ 64
      omega,
    by
      change 50000 = max 1000 ((((1000000 * 1000000 + 1000000 - 1) / 1000000) * 500 + 10000 - 1) / 10000 + 0)
      omega,
    by
      change (((1000000 * 1000000 + 1000000 - 1) / 1000000) * 1000 + 10000 - 1) / 10000 + 0 < 2 ^ 64
      omega,
    by
      change 100000 = max 1000 ((((1000000 * 1000000 + 1000000 - 1) / 1000000) * 1000 + 10000 - 1) / 10000 + 0)
      omega⟩

private theorem fo_mktSpot0 :
    AuditMarketSpotReady foChain openWMetas0 wVaultPk wCorePid 1 (by decide) (by decide) ⟨0, by decide⟩ := by
  have hV := foVaultRead
  have hM := foMktRead
  have hAmm := foAmmRead
  have hFd := foFeedRead
  have hFdSz : OracleAdapter.PythOff.minSize.toNat ≤ foFeedA.data.size := by
    rw [mkBytes_size]
    decide
  dsimp only [AuditMarketSpotReady]
  rw [openW_K11, openW_K12, openW_K13, fo_A0, fo_A11, fo_A12, fo_A13, hV.2.2.1,
    hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.2.1]
  refine ⟨rfl, mkBytes_size .., rfl, rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
  dsimp only
  dsimp only [foAmmA, foFeedA] at hAmm hFd hFdSz
  generalize mkBytes OracleAmmMatcher.AmmOff.size.toNat foAmmFields = dAmm at hAmm ⊢
  generalize mkBytes OracleAdapter.PythOff.minSize.toNat foFeedFields = dFd at hFd hFdSz ⊢
  rw [hAmm.2.1]
  refine ⟨by decide, by decide, ⟨0, by decide⟩,
    by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact hAmm.2.2.1,
    fun j hj => absurd hj (Nat.not_lt_zero j),
    by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact hAmm.2.2.2.1,
    fun _ => by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact hFd.2.2.1.trans hAmm.2.2.2.2.2.2.2.2.2.symm,
    by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact hAmm.2.2.2.2.2.2.2.1.symm,
    by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact hAmm.2.2.2.2.2.2.2.2.1.symm,
    hFdSz,
    hFd.1, hFd.2.1,
    by
      rw [hFd.2.2.2.1]
      decide,
    by
      rw [hFd.2.2.2.1]
      decide,
    by
      rw [hFd.2.2.2.2.2.2.1]
      decide,
    by decide,
    Or.inl (by
      simp only [Nat.zero_mul, Nat.add_zero]
      rw [hFd.2.2.2.2.2.2.1, hAmm.2.2.2.2.2.1]
      decide),
    by
      rw [hFd.2.2.2.2.2.2.2]
      decide,
    1000000, 6, ?_,
    by
      simp only [Nat.zero_mul, Nat.add_zero]
      rw [hAmm.2.2.2.2.2.2.1]
      decide,
    by
      simp only [Nat.zero_mul, Nat.add_zero]
      rw [hAmm.2.2.2.2.2.2.1]
      decide, rfl⟩
  rw [hFd.2.2.2.1, hFd.2.2.2.2.1, hFd.2.2.2.2.2.1]
  unfold pythScaleOk
  have hNeg : ((((0 : UInt32) - 8) &&& 0x80000000) != 0) = true := by decide
  have hNe6 : ((0 - ((0 : UInt32) - 8)).toUInt64 == 6) = false := by decide
  have hGt6 : (0 - ((0 : UInt32) - 8)).toUInt64 > 6 := by decide
  have hPow2 : OracleAdapter.pow10Loop 1 (((0 : UInt32) - ((0 : UInt32) - 8)).toUInt64 - 6) = 100 := by
    simp [OracleAdapter.pow10Loop]
  rw [ite_eq_left hNeg]
  dsimp only
  rw [ite_eq_right (by
    rw [hNe6]
    decide), ite_eq_left hGt6]
  rw [hPow2]
  decide

private theorem fo_fresh :
    AuditPortfolioFresh foChain openWMetas0 wVaultPk wPflPk wCorePid 1 (by decide) := by
  have hV := foVaultRead
  have hP := foPflHdrRead
  have hAmm := foAmmRead
  refine AuditPortfolioFresh.openPfl
    (by
       rw [fo_A5, hP.2.2.2.2.2.2.1]
       decide) (by decide) (by decide) (by decide)
    (fun i hi hAct _ => ?_)
    (by
       rw [fo_A5, fo_pnlSum]
       decide)
    (by
       rw [fo_A5, hP.2.2.2.2.2.1, hP.2.2.1]
       decide)
    (by
       rw [fo_A5, hP.2.2.2.2.2.1, hP.2.2.1, fo_pnlSum]
       decide)
    (by
       rw [fo_A5, hP.2.2.2.2.2.2.2]
       rfl)
    (by
       rw [openW_K12, fo_A12, fo_A0, hV.2.2.2.2.2.1])
    (by rw [openW_K12, fo_A12, mkBytes_size])
    (by
       rw [openW_K12, fo_A12]
       exact hAmm.1)
    (fun k => ?_)
  · have hI0 : i = 0 := by
      by_cases h0 : i = 0
      · exact h0
      · exact absurd (by
          rw [fo_A5]
          exact foPflOtherInactive i hi h0) hAct
    subst hI0
    exact fo_openLeg0
  · have hK0 : k = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hK0
    exact fo_mktSpot0

private theorem fo_coreSpl :
    AuditCoreSplFacts foChain wPid wCorePid wVaultPk wOwnPk wDestPk wDexPk wPflPk wAuthPk
      wMintPk wDexVaultPk 105000 := by
  have hV := foVaultRead
  have hD := wDexRead
  have hP := foPflHdrRead
  refine
    { authPda := by
                   rw [fo_A0, hV.2.2.2.2.2.2.2.2.2]
                   exact wAuthPk_valid.1
      authOffCurve := wAuthPk_valid.2
      dexOwner := rfl
      dexNonExec := rfl
      dexSize := by rw [fo_A4, mkBytes_size]
      dexMagic := by
                    rw [fo_A4]
                    exact hD.1
      dexMint := by
                   rw [fo_A4]
                   exact hD.2.2.2.1
      dexVaultPda := by
                       rw [fo_A4]
                       exact hD.2.2.2.2.1
      dexTotalCap := by
                       rw [fo_A4, hD.2.2.2.2.2.2]
                       decide
      dexBalance := by
                      rw [fo_A4, hD.2.2.2.2.2.1]
                      decide
      pflNonExec := rfl
      pflDex := by
                  rw [fo_A5]
                  exact hP.2.2.2.1
      pflOwner := by
                    rw [fo_A5]
                    exact hP.2.2.2.2.1
      pflCapital := by
                      rw [fo_A5, hP.2.2.2.2.2.1]
                      decide
      pflExitGate := Or.inr (by
                               rw [fo_A5, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.1]
                               decide)
      destOwner := by
        rw [fo_A3]
        exact mkBytes_readPubkey 32 (by decide) wOwnPk (by decide)
      transfer := by
                    rw [fo_A8, fo_A7, fo_A3, fo_A4]
                    exact wSplTransfer (by decide)
      vaultPda := by
                    rw [fo_A4, hD.2.1]
                    exact wDexVaultPk_valid.1
      vaultOffCurve := wDexVaultPk_valid.2 }

/-- Non-vacuity of the serialized transaction prefix on the full-burn open-leg chain `foChain`. -/
theorem fo_prefix_nonempty :
    Nonempty (Prefix (11 + 1) foChain openWMetas0 [wOwnPk] (withdrawVaultIx 100000) wPid) :=
  ⟨prefix_of_localSetup (by decide) fo_localSetup (by decide) (by decide) fo_szLe⟩

/-- Concrete certified-style `_checked` witness on the full-burn open-leg chain (`foChain`):
    instantiates `withdrawVault_full_cpi_checked` with `VaultClockReady.of_open` and live expo `-8`
    Pyth V2 feed (`burn = shares = 100_000`, `totalIm = 100_000`, `pay = 105_000`). -/
theorem withdrawVaultFullOpenChecked_proved
    {c : Chain} (hC : c = foChain)
    (S : Prefix (11 + 1) c openWMetas0 [wOwnPk] (withdrawVaultIx 100000) wPid)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex)
    (lowerPriv : Input → Ptr → Prop) (inp : Input) (cpiH : VerifyCpiHandler)
    (hCpi : cpiH = coreSplCpiHandler wCorePid wPid)
    (ptr : inp.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv inp
      (swapCpi cpiH [pubkeyToBytes wCorePid] (vEntry S STACK_MEM_HI))) :
    Contract.CheckedResult art inp
      (vaultWithdrawFullBurn (m := 1) c openWMetas0 [wOwnPk] (withdrawVaultIx 100000) wPid
        (by decide) 105000)
      (vaultWithdrawPda wPid wCorePid wAuthPk wDexVaultPk) ⟨wPid, openWMetas0, [wOwnPk]⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata inp z →
      (z.retCode == 0) = Contract.succeeded
        (PercolatorVault.dispatch ACC_MEM_LO
          (serializeTxWithLinkedCpi c openWMetas0 [wOwnPk] (withdrawVaultIx 100000) wPid
            cpiH [pubkeyToBytes wCorePid])) ∧
      Contract.machineAccounts c ⟨wPid, openWMetas0, [wOwnPk]⟩ z =
        (runVaultCoreSpl c wPid wCorePid openWMetas0 [wOwnPk] (withdrawVaultIx 100000)).accts := by
  subst hC
  subst hCpi
  have hClk := auditPortfolioFresh_to_clockReady (by decide) openW_K0 openW_K5 openW_K10 fo_fresh
  have hLedger := vaultCoreLedger_of_audit (by decide) S fo_szLe (by decide)
    (by rw [fo_A5, mkBytes_size]) fo_fresh fo_coreSpl
  exact withdrawVault_full_cpi_checked (d := 0) (caller := wPid) (stack := []) S (by decide)
    (by decide) (by decide)
    (by
      change (105000 : UInt64) = vaultWithdrawPayout foChain wVaultPk wRecPk wPflPk (withdrawVaultIx 100000)
      rw [← auditWithdrawPayout_eq foChain wVaultPk wRecPk wPflPk 100000]
      exact fo_payEq.symm)
    (by
      change ixReq (withdrawVaultIx 100000) = (readReceipt (foChain.acctOrEmpty wRecPk).data).shares
      rw [ixReq_withdrawVaultIx, fo_A1, foRecRead.2.2.2.1])
    (by
      change (foChain.acctOrEmpty wOwnPk).lamports.toNat +
        (foChain.acctOrEmpty wRecPk).lamports.toNat < 2 ^ 64
      rw [fo_A2, fo_A1]
      decide)
    hLedger (coreSplRegistered (by decide) (by decide) (by decide) (by decide) (by decide))
    (List.mem_singleton.mpr rfl) art ptr hClk (by decide) (by decide) obs

/-- **W6 (`#253`):** Concrete full-burn open-leg exit witness (`burn = shares = 100_000`,
    `pay = 105_000`, `totalIm = 100_000`, live expo `-8` Pyth V2 feed, receipt reaped with
    `+1_000_000` rent refund to `owner`) directly instantiating `withdrawVaultSettles_proved`. -/
theorem withdrawVaultFullBurnOpenLegNV_proved : WithdrawVaultFullBurnOpenLegNV := by
  have hS :
      vaultCoreSplOk foChain wPid wCorePid openWMetas0 [wOwnPk] (withdrawVaultIx 100000) = true ∧
      WithdrawPayEffects foChain
        (runVaultCoreSpl foChain wPid wCorePid openWMetas0 [wOwnPk] (withdrawVaultIx 100000))
        wVaultPk wRecPk wOwnPk wDestPk wDexPk wPflPk wDexVaultPk 100000 105000 true := by
    have hRes := withdrawVaultSettles_proved foChain wPid wCorePid wVaultPk wRecPk wOwnPk wDestPk
      wDexPk wPflPk wAuthPk wMintPk wDexVaultPk [wMktPk, wAmmPk, wFeedPk] [wOwnPk] 100000 1
      (by decide) fo_localSetup fo_szLe (List.mem_cons_self) fo_exitPre
      (Or.inr ⟨by
          rw [fo_A1, foRecRead.2.2.2.2.2.1]
          decide,
        by
          rw [fo_A1, foRecRead.2.2.2.2.2.1]
          decide,
        by
          rw [fo_A1, foRecRead.2.2.2.2.2.2.1]
          decide⟩)
      (by
        rw [fo_A0, fo_A1, foVaultRead.2.2.2.2.2.2.1, foRecRead.2.2.2.1,
          foRecRead.2.2.2.2.2.1, foRecRead.2.2.2.2.2.2.2]
        decide)
      fo_fresh (fun _ => fo_payEq.symm ▸ fo_coreSpl)
    have hPos : (0 : UInt64) < 105000 := by decide
    have hFullB : ((100000 : UInt64) == (readReceipt (foChain.acctOrEmpty wRecPk).data).shares) = true := by
      rw [fo_A1, foRecRead.2.2.2.1]
      decide
    dsimp only at hRes
    rw [fo_payEq, ite_eq_left hPos, hFullB] at hRes
    exact hRes
  refine ⟨foChain, wPid, wCorePid, wVaultPk, wRecPk, wOwnPk, wDestPk, wDexPk, wPflPk,
    wAuthPk, wMintPk, wDexVaultPk, wMktPk, wAmmPk, wFeedPk, 100000, 105000, ?_⟩
  refine ⟨by
      rw [fo_A5, foPflL0Read.1]
      decide,
    by
      rw [fo_A5, foPflL0Read.2.1]
      decide,
    by
      rw [fo_A5, foPflL0Read.2.2.2.2.2.1]
      decide,
    by
      rw [fo_A5, foPflHdrRead.2.2.2.2.2.2.1]
      decide,
    by
      rw [fo_A1, foRecRead.2.2.2.1],
    by decide,
    by
      rw [fo_A1]
      decide,
    fo_payEq.symm,
    by decide,
    hS.1, hS.2⟩

/-! ### 3. Concrete Op 9 Permissionless (`sg = []`) Settlement Witness (`pay = 200_000`) -/

private def op9VaultFields : List (Nat × List UInt8) :=
  [(PvOff.magic.toNat, u32Le MAGIC_PVAULT), (PvOff.percProg.toNat, pkToLeBytes wCorePid),
   (PvOff.dex.toNat, pkToLeBytes wDexPk), (PvOff.vaultPortfolio.toNat, pkToLeBytes wPflPk),
   (PvOff.totalShares.toNat, u64ToLeBytes 1000000),
   (PvOff.allowedMatcherProg.toNat, pkToLeBytes wMatcherPk),
   (PvOff.withdrawDelaySlots.toNat, u64ToLeBytes 10),
   (PvOff.totalPendingShares.toNat, u64ToLeBytes 200000),
   (PvOff.pdaBump.toNat, [255])]

private def op9RecFields : List (Nat × List UInt8) :=
  [(PvRecOff.magic.toNat, u32Le MAGIC_PVREC), (PvRecOff.vault.toNat, pkToLeBytes wVaultPk),
   (PvRecOff.owner.toNat, pkToLeBytes wOwnPk), (PvRecOff.shares.toNat, u64ToLeBytes 500000),
   (PvRecOff.pendingWithdrawShares.toNat, u64ToLeBytes 200000),
   (PvRecOff.withdrawUnlockSlot.toNat, u64ToLeBytes 42),
   (PvRecOff.exitCapPayout.toNat, u64ToLeBytes 200000)]

private abbrev op9VaultA : ChainAcct :=
  { key := wVaultPk, owner := wPid, lamports := 1000000,
    data := mkBytes PvOff.size.toNat op9VaultFields, executable := false }

private abbrev op9RecA : ChainAcct :=
  { key := wRecPk, owner := wPid, lamports := 1000000,
    data := mkBytes PvRecOff.size.toNat op9RecFields, executable := false }

private def op9Accts : List ChainAcct :=
  [op9VaultA, op9RecA, wOwnA, wDestA, wDexA, mkFlatPflA 1000000, wMintA, wDexVaultA]

private def op9Chain : Chain :=
  { accts := acctLookup op9Accts
    slot := 42
    unixTimestamp := 1000
    keysConsistent := acctLookup_key op9Accts }

private theorem op9_A0 : op9Chain.acctOrEmpty wVaultPk = op9VaultA := rfl
private theorem op9_A1 : op9Chain.acctOrEmpty wRecPk = op9RecA := rfl
private theorem op9_A2 : op9Chain.acctOrEmpty wOwnPk = wOwnA := rfl
private theorem op9_A3 : op9Chain.acctOrEmpty wDestPk = wDestA := rfl
private theorem op9_A4 : op9Chain.acctOrEmpty wDexPk = wDexA := rfl
private theorem op9_A5 : op9Chain.acctOrEmpty wPflPk = mkFlatPflA 1000000 := rfl
private theorem op9_A6 : op9Chain.acctOrEmpty wAuthPk = emptyChainAcct wAuthPk := rfl
private theorem op9_A7 : op9Chain.acctOrEmpty wMintPk = wMintA := rfl
private theorem op9_A8 : op9Chain.acctOrEmpty wDexVaultPk = wDexVaultA := rfl
private theorem op9_A9 : op9Chain.acctOrEmpty splTokenProgId = emptyChainAcct splTokenProgId := rfl
private theorem op9_A10 : op9Chain.acctOrEmpty wCorePid = emptyChainAcct wCorePid := rfl

private theorem op9VaultRead :
    let V := readVault op9VaultA.data
    V.magic = MAGIC_PVAULT ∧ V.percProg = wCorePid ∧ readVaultDex op9VaultA.data = wDexPk ∧
    V.vaultPortfolio = wPflPk ∧ V.totalShares = 1000000 ∧ V.allowedMatcherProg = wMatcherPk ∧
    V.withdrawDelaySlots = 10 ∧ V.totalPendingShares = 200000 ∧
    readVaultLockup op9VaultA.data = 0 ∧ V.pdaBump = 255 :=
  readVault_mkBytes (fs := op9VaultFields) (totSh := 1000000) (delay := 10) (totPend := 200000)
    (bump := 255) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem op9RecRead :
    let R := readReceipt op9RecA.data
    R.magic = MAGIC_PVREC ∧ R.vault = wVaultPk ∧ R.owner = wOwnPk ∧ R.shares = 500000 ∧
    R.lastDepositSlot = 0 ∧ R.pendingWithdrawShares = 200000 ∧
    R.withdrawUnlockSlot = 42 ∧ R.exitCapPayout = 200000 :=
  readReceipt_mkBytes (fs := op9RecFields) (shares := 500000) (pend := 200000) (unlock := 42)
    (cap := 200000) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem op9PflHdrRead :
    let H := PortfolioHeader.readBytes (mkFlatPflA 1000000).data
    H.magic = MAGIC_PORTFOLIO ∧ H.dex = wDexPk ∧ H.owner = wAuthPk ∧
    H.capital = 1000000 ∧ H.totalLockedMm = 0 ∧ H.totalIm = 0 := by
  dsimp only [PortfolioHeader.readBytes]
  exact ⟨mkBytes_readU32 _ (by decide) MAGIC_PORTFOLIO (by decide),
    mkBytes_readPubkey _ (by decide) wDexPk (by decide),
    mkBytes_readPubkey _ (by decide) wAuthPk (by decide),
    mkBytes_readU64 _ (by decide) 1000000 (by decide),
    mkBytes_readU64 _ (by decide) 0 (by decide),
    mkBytes_readU64 _ (by decide) 0 (by decide)⟩

private theorem op9PflInactive (i : Nat) (hi : i < 8) :
    (readLegAt (mkFlatPflA 1000000).data i).active = 0 := by
  have hCase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [readLegAt, Leg.readBytes, PflOff.headerSize, PflOff.legStride, Leg.size]
    rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
    decide

private theorem op9_szLe : ∀ a ∈ wFlatMetas, (op9Chain.acctOrEmpty a.key).data.size ≤ 1856 := by
  intro a ha
  simp only [wFlatMetas, withdrawVaultMetas, List.map_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [op9_A0, mkBytes_size]
    decide
  · rw [op9_A1, mkBytes_size]
    decide
  · rw [op9_A2]
    decide
  · rw [op9_A3, mkBytes_size]
    decide
  · rw [op9_A4, mkBytes_size]
    decide
  · rw [op9_A5, mkBytes_size]
    decide
  · rw [op9_A6]
    decide
  · rw [op9_A7, mkBytes_size]
    decide
  · rw [op9_A8, mkBytes_size]
    decide
  · rw [op9_A9]
    decide
  · rw [op9_A10]
    decide

private theorem op9_ledgerFunds : LedgerFunds op9Chain :=
  ledgerFunds_of_all_pos op9Accts 42 1000
    (fun a ha => by
      simp only [op9Accts, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide)
    (fun a ha => by
      simp only [op9Accts, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_native_of_owner (by decide)
      · exact not_native_of_owner (by decide)
      · exact not_native_of_owner (by decide)
      · exact not_native_of_isNative (by
          unfold ChainAcct.splIsNative
          exact mkBytes_readU32 109 (by decide) 0 (by decide))
      · exact not_native_of_owner (by decide)
      · exact not_native_of_owner (by decide)
      · exact fun hN => absurd hN.2.1 (by
          rw [mkBytes_size]
          decide)
      · exact not_native_of_isNative (by
          unfold ChainAcct.splIsNative
          exact mkBytes_readU32 109 (by decide) 0 (by decide)))

private theorem op9_payEq : auditSettleMaturedPayout op9Chain wVaultPk wRecPk wPflPk = 200000 := by
  unfold auditSettleMaturedPayout auditProRata
  dsimp only
  rw [op9_A0, op9_A1, op9_A5, op9VaultRead.2.2.2.2.1, op9RecRead.2.2.2.2.2.1,
    op9RecRead.2.2.2.2.2.2.2, op9PflHdrRead.2.2.2.1, op9PflHdrRead.2.2.2.2.1]
  decide

private theorem op9_pnlSum : auditLegPosPnlSum (mkFlatPflA 1000000).data = 0 := by
  unfold auditLegPosPnlSum
  change (List.map (fun j => if (readLegAt (mkFlatPflA 1000000).data j).active = 0 then 0
    else (readLegAt (mkFlatPflA 1000000).data j).posPnl.toNat) [0, 1, 2, 3, 4, 5, 6, 7]).sum = 0
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [op9PflInactive 0 (by decide), op9PflInactive 1 (by decide), op9PflInactive 2 (by decide),
    op9PflInactive 3 (by decide), op9PflInactive 4 (by decide), op9PflInactive 5 (by decide),
    op9PflInactive 6 (by decide), op9PflInactive 7 (by decide)]
  decide

/-- Paired NV witness for `SettleMaturedWithdrawSettles` (`#253`): permissionless (`sg = []`)
    Op 9 settlement on REAL `PercolatorVault.dispatch` linked via `coreSplCpiHandler`
    (`burn = 200_000`, `pay = 200_000 > 0`, `#194` recipient pinning). -/
theorem settleMaturedWithdrawSettlesNV_proved : SettleMaturedWithdrawSettlesNV := by
  have hV := op9VaultRead
  have hR := op9RecRead
  have hP := op9PflHdrRead
  have hD := wDexRead
  have hBurn : (readReceipt (op9Chain.acctOrEmpty wRecPk).data).pendingWithdrawShares = 200000 := by
    rw [op9_A1]
    exact hR.2.2.2.2.2.1
  have hExitPre : AuditVaultExitPre op9Chain wPid wCorePid wVaultPk wRecPk wOwnPk wDexPk wPflPk
      (readReceipt (op9Chain.acctOrEmpty wRecPk).data).pendingWithdrawShares := by
    rw [hBurn]
    refine
      { pidNotTok := by decide
        pidNotSys := by decide
        coreNotTok := by decide
        coreNot22 := by decide
        coreNotSys := by decide
        coreNotPid := by decide
        ledgerFunds := op9_ledgerFunds
        vaultOwner := rfl
        vaultSize := by rw [op9_A0, mkBytes_size]
        vaultMagic := by
                        rw [op9_A0]
                        exact hV.1
        vaultPerc := by
                       rw [op9_A0]
                       exact hV.2.1
        vaultDex := by
                      rw [op9_A0]
                      exact hV.2.2.1
        vaultPfl := by
                      rw [op9_A0]
                      exact hV.2.2.2.1
        recOwner := rfl
        recSize := by rw [op9_A1, mkBytes_size]
        recMagic := by
                      rw [op9_A1]
                      exact hR.1
        recVault := by
                      rw [op9_A1]
                      exact hR.2.1
        recHolder := by
                       rw [op9_A1]
                       exact hR.2.2.1
        pflOwner := rfl
        pflSize := by rw [op9_A5, mkBytes_size]
        pflMagic := by
                      rw [op9_A5]
                      exact hP.1
        lockupFit := by
                       rw [op9_A0, op9_A1, hV.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.1]
                       decide
        lockupDone := by
                        rw [op9_A0, op9_A1, hV.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.1]
                        decide
        sameSlotOk := Or.inl (by
                                rw [op9_A5]
                                exact hP.2.2.2.2.2)
        burnPos := by decide
        burnLeShares := by
                          rw [op9_A1, hR.2.2.2.1]
                          decide
        totCover := by
                      rw [op9_A0, op9_A1, hR.2.2.2.1, hV.2.2.2.2.1]
                      decide
        deadKeep := by
                      rw [op9_A0, hV.2.2.2.2.1]
                      decide
        pendCover := by
                       rw [op9_A0, op9_A1, hR.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1]
                       decide
        capFit := by
                    rw [op9_A5, hP.2.2.2.1, hP.2.2.2.2.1]
                    decide
        liveFit := by
                     rw [op9_A0, op9_A5, hP.2.2.2.1, hP.2.2.2.2.1, hV.2.2.2.2.1]
                     decide
        fullLamFit := fun _ => by
                                 rw [op9_A1, op9_A2]
                                 decide }
  have hFresh : AuditPortfolioFresh op9Chain wFlatMetas wVaultPk wPflPk wCorePid 0 (by decide) :=
    AuditPortfolioFresh.flat
      (by
         rw [op9_A5]
         exact hP.2.2.2.2.2)
      (fun i hi hAct => absurd (by
                                  rw [op9_A5]
                                  exact op9PflInactive i hi) hAct)
      (by
         rw [op9_A5, op9_pnlSum]
         decide)
      (by
         rw [op9_A5, hP.2.2.2.1, hP.2.2.2.2.1]
         decide)
      (by
         rw [op9_A5, hP.2.2.2.1, hP.2.2.2.2.1, op9_pnlSum]
         decide)
      rfl (by decide)
  have hCS : AuditCoreSplFacts op9Chain wPid wCorePid wVaultPk wOwnPk wDestPk wDexPk wPflPk wAuthPk
      wMintPk wDexVaultPk 200000 :=
    { authPda := by
                   rw [op9_A0, hV.2.2.2.2.2.2.2.2.2]
                   exact wAuthPk_valid.1
      authOffCurve := wAuthPk_valid.2
      dexOwner := rfl
      dexNonExec := rfl
      dexSize := by rw [op9_A4, mkBytes_size]
      dexMagic := by
                    rw [op9_A4]
                    exact hD.1
      dexMint := by
                   rw [op9_A4]
                   exact hD.2.2.2.1
      dexVaultPda := by
                       rw [op9_A4]
                       exact hD.2.2.2.2.1
      dexTotalCap := by
                       rw [op9_A4, hD.2.2.2.2.2.2]
                       decide
      dexBalance := by
                      rw [op9_A4, hD.2.2.2.2.2.1]
                      decide
      pflNonExec := rfl
      pflDex := by
                  rw [op9_A5]
                  exact hP.2.1
      pflOwner := by
                    rw [op9_A5]
                    exact hP.2.2.1
      pflCapital := by
                      rw [op9_A5, hP.2.2.2.1]
                      decide
      pflExitGate := Or.inl (by
                               rw [op9_A5]
                               exact hP.2.2.2.2.2)
      destOwner := by
                     rw [op9_A3]
                     exact mkBytes_readPubkey 32 (by decide) wOwnPk (by decide)
      transfer := by
                    rw [op9_A8, op9_A7, op9_A3, op9_A4]
                    exact wSplTransfer (by decide)
      vaultPda := by
                    rw [op9_A4, hD.2.1]
                    exact wDexVaultPk_valid.1
      vaultOffCurve := wDexVaultPk_valid.2 }
  have hRes := settleMaturedWithdrawSettles_proved op9Chain wPid wCorePid wVaultPk wRecPk wOwnPk
    wDestPk wDexPk wPflPk wAuthPk wMintPk wDexVaultPk [] 0 (by decide)
    ⟨fun a ha => Nat.le_trans (op9_szLe a ha) (by decide), by decide, by decide, by decide⟩
    op9_szLe hExitPre
    (by
       rw [op9_A1, hR.2.2.2.2.2.2.1]
       decide)
    rfl (by
           rw [op9_A3, mkBytes_size]
           decide)
    (by
      unfold readSplState
      rw [op9_A3, mkBytes_read _ _ _ (by decide)]
      decide)
    (by
       rw [op9_A3]
       exact mkBytes_readPubkey 32 (by decide) wOwnPk (by decide))
    (by rw [op9_A4, mkBytes_size])
    (by
      rw [op9_A3, op9_A4, hD.2.2.2.1]
      exact mkBytes_readPubkey 0 (by decide) wMintPk (by decide))
    hFresh (fun _ => op9_payEq.symm ▸ hCS)
  have hPos : (0 : UInt64) < 200000 := by decide
  dsimp only at hRes
  rw [op9_payEq, ite_eq_left hPos, hBurn] at hRes
  refine ⟨op9Chain, wPid, wCorePid, wVaultPk, wRecPk, wOwnPk, wDestPk, wDexPk, wPflPk,
    wAuthPk, wMintPk, wDexVaultPk, [], 200000, 200000, hBurn.symm, by decide,
    by
      rw [op9_A1, hR.2.2.2.2.2.2.1]
      decide,
    by
      rw [op9_A3, op9_A1, hR.2.2.1]
      exact mkBytes_readPubkey 32 (by decide) wOwnPk (by decide),
    op9_payEq.symm, hPos, hRes.1, ?_⟩
  simpa only [hBurn] using hRes.2

/-- Complete cross-program universal forward exit-liveness & real-CPI witness bundle (`#248` + `#253`),
    pairing `WithdrawVaultSettles` with W1–W6 and `SettleMaturedWithdrawSettles` with W7. -/
theorem vaultCrossAudit_complete : VaultCrossAuditPromises :=
  { withdrawVaultSettles := withdrawVaultSettles_proved
    settleMaturedWithdrawSettles := settleMaturedWithdrawSettles_proved
    delayedExitOpenLegWithRefreshNV := delayedExitOpenLegWithRefreshNV_proved
    maturedQueuedExitFlatNV := maturedQueuedExitFlatNV_proved
    withdrawVaultFullBurnPayPosNV := withdrawVaultFullBurnPayPosNV_proved
    withdrawVaultFullBurnPayZeroNV := withdrawVaultFullBurnPayZeroNV_proved
    withdrawVaultPartialPayZeroNV := withdrawVaultPartialPayZeroNV_proved
    withdrawVaultFullBurnOpenLegNV := withdrawVaultFullBurnOpenLegNV_proved
    settleMaturedWithdrawSettlesNV := settleMaturedWithdrawSettlesNV_proved }

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.ExitFwdNV."

end Percolator.Vault.Proofs.ExitFwdNV
