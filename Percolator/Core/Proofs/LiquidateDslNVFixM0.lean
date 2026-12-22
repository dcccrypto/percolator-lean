import Percolator.Core.Proofs.LiquidateDslNVFixRej

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.PromiseCoreKernelFwd (SyncFits refHdr refLeg)

/-! ## Frozen H2 Fixtures (Part 2): Mode 0 Arms (`cA` Proportional-ADL/Multi-Leg & `cF4` F-04 Wind-Down) -/

def liqDexA : ChainAcct := mkLiqDexAcct 2_000_000 500_000 1_000_000 500_000
def liqVaultA : ChainAcct := Core.Abi.mkTokAcct liqVaultK liqVaultK 2_000_000
def liqMktA : ChainAcct := mkLiqMktCustom liqMktK 0 0 1_000_000 4_000_000 4_000_000 500_000
def liqPflA : ChainAcct :=
  mkLiqVic2LegPflAcct 2_000_000 1_000_000 2_000_000 0 (K_ZERO + 1_000_000_000) 2
def liqAcctsA : List ChainAcct :=
  [liqDexA, liqMktA, liqPflA, liq0DestAcct, Core.Abi.abiMintAcct, liqVaultA, liqMkt2Acct]
def liqChainA : Chain := WitnessAuto.mkChain 2 liqAcctsA
def liqMetasA : List TxAccMeta :=
  liquidateMetas liqDexK liqMktK liqPflK liqDestK liqMintK liqVaultK splTokenProgId none [liqMkt2K]

def liqMktF4 : ChainAcct := mkLiqMktCustom liqMktK 0 0 1_000_000 2_000_000 1_000_000 500_000
def liqPflF4 : ChainAcct :=
  mkLiqVic1LegCustom 1_500_000 750_000 1_500_000 0 (K_ZERO + 1_000_000_000)
def liqAcctsF4 : List ChainAcct :=
  [liqDexA, liqMktF4, liqPflF4, liq0DestAcct, Core.Abi.abiMintAcct, liqVaultA]
def liqChainF4 : Chain := WitnessAuto.mkChain 2 liqAcctsF4

theorem liqA_setup :
    LocalTxSetup liqChainA liqMetasA [] (liquidateIx 0 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liqF4_setup :
    LocalTxSetup liqChainF4 liq0Metas [] (liquidateIx 0 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liqA_vaultLive : VaultLive liqChainA liqMetasA := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : liq0DestAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : liqVaultA.splIsNative = 0) hNat
    · exact absurd hOwn (by decide +kernel)

theorem liqF4_vaultLive : VaultLive liqChainF4 liq0Metas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liqAcctsF4, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liqAcctsF4, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : liq0DestAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : liqVaultA.splIsNative = 0) hNat

theorem liqDexA_solvent : dexSolvent (Dex.readBytes liqDexA.data) := by
  unfold dexSolvent
  decide +kernel

def liqMktAAfterSettle : Market :=
  let m := Market.readBytes liqMktA.data
  { m with buffer := 300_000, cumBadDebtPaid := 200_000, realizedPool := 200_000 }

def liqMktF4AfterSettle : Market :=
  let m := Market.readBytes liqMktF4.data
  { m with buffer := 350_000, cumBadDebtPaid := 150_000, realizedPool := 150_000 }

theorem liqA_data_props :
    liqDexA.data.size = Dex.size.toNat ∧ liqMktA.data.size = Market.size.toNat ∧
    liqPflA.data.size = PflOff.size.toNat ∧
    (Dex.readBytes liqDexA.data).magic = MAGIC_DEX ∧
    (Dex.readBytes liqDexA.data).quoteMint = liqMintK ∧
    (Dex.readBytes liqDexA.data).vaultPda = liqVaultK ∧
    (Dex.readBytes liqDexA.data).totalBuffer = 500_000 ∧
    (Dex.readBytes liqDexA.data).totalResidual = 0 ∧
    (Market.readBytes liqMktA.data).magic = MAGIC_MARKET ∧
    (Market.readBytes liqMktA.data).dex = liqDexK ∧
    (Market.readBytes liqMktA.data).status = STATUS_ACTIVE ∧
    (Market.readBytes liqMktA.data).marketId = 0 ∧
    (Market.readBytes liqMktA.data).lastOracleSlot = 1 ∧
    (Market.readBytes liqMktA.data).maxStaleness = 10 ∧
    (Market.readBytes liqMktA.data).buffer = 500_000 ∧
    (Market.readBytes liqMktA.data).insFronted = 0 ∧
    (Market.readBytes liqMktA.data).kLong = K_ZERO ∧
    (Market.readBytes liqMktA.data).oiLong = 4_000_000 ∧
    (Market.readBytes liqMktA.data).oiShort = 4_000_000 ∧
    (Market.readBytes liqMktA.data).rawBasisLong = 4_000_000 ∧
    (Market.readBytes liqMktA.data).rawBasisShort = 4_000_000 ∧
    (PortfolioHeader.readBytes liqPflA.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes liqPflA.data).dex = liqDexK ∧
    (PortfolioHeader.readBytes liqPflA.data).capital = 0 ∧
    (legAt liqPflA.data 0).active = 1 ∧ (legAt liqPflA.data 0).side = SIDE_LONG ∧
    (legAt liqPflA.data 0).marketId = 0 ∧ (legAt liqPflA.data 0).market = liqMktK ∧
    (legAt liqPflA.data 0).rawBasis = 2_000_000 ∧
    (legAt liqPflA.data 0).entryK = K_ZERO + 1_000_000_000 ∧
    (legAt liqPflA.data 0).posPnl = 0 ∧ (legAt liqPflA.data 0).lockedMm = 0 ∧
    (legAt liqPflA.data 1).active = 1 ∧ (legAt liqPflA.data 1).side = SIDE_LONG ∧
    (legAt liqPflA.data 1).market = liqMkt2K ∧ (legAt liqPflA.data 1).rawBasis = 500_000 ∧
    (legAt liqPflA.data 1).entryK = K_ZERO ∧ (legAt liqPflA.data 1).cachedMm = 250_000 ∧
    (legAt liqPflA.data 1).cachedIm = 500_000 ∧ (legAt liqPflA.data 1).lastRefreshSlot = 2 ∧
    (legAt liqPflA.data 2).active = 0 ∧ (legAt liqPflA.data 3).active = 0 ∧
    (legAt liqPflA.data 4).active = 0 ∧ (legAt liqPflA.data 5).active = 0 ∧
    (legAt liqPflA.data 6).active = 0 ∧ (legAt liqPflA.data 7).active = 0 := by
  decide +kernel

def liqAH0 : PortfolioHeader := PortfolioHeader.readBytes liqPflA.data
def liqAL0 : Leg :=
  let l := legAt liqPflA.data 0
  { l with entryK := K_ZERO }
def liqAH1 : PortfolioHeader := refHdr liqAH0 liqAL0 liqMktAAfterSettle
def liqAL1 : Leg := refLeg liqAH0 liqAL0 liqMktAAfterSettle 2
def liqAMktPost : Market :=
  { liqMktAAfterSettle with
    oiLong := 2_000_000, oiShort := 2_000_000,
    rawBasisLong := 2_000_000, adlLong := ADL_ONE, adlShort := 500_000_000 }

theorem liqA_sf0 : SyncFits liqAL0 liqMktAAfterSettle liqAH0 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liqA_sf1 :
    SyncFits ({ liqAL1 with rawBasis := 0, side := SIDE_FLAT } : Leg) liqAMktPost liqAH1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liqA_sync_props :
    liqAL1.cachedMm = 1_000_000 ∧ liqAL1.cachedIm = 2_000_000 ∧ liqAL1.lockedMm = 0 ∧
    liqAL1.rawBasis = 2_000_000 ∧ liqAL1.side = SIDE_LONG ∧ liqAL1.entryK = K_ZERO ∧
    liqAL1.lastRefreshSlot = 2 ∧ liqAL1.bankruptMark = 0 ∧ liqAH1.capital = 0 := by
  decide +kernel

theorem liqF4_data_props :
    liqMktF4.data.size = Market.size.toNat ∧ liqPflF4.data.size = PflOff.size.toNat ∧
    (Market.readBytes liqMktF4.data).magic = MAGIC_MARKET ∧
    (Market.readBytes liqMktF4.data).dex = liqDexK ∧
    (Market.readBytes liqMktF4.data).status = STATUS_ACTIVE ∧
    (Market.readBytes liqMktF4.data).marketId = 0 ∧
    (Market.readBytes liqMktF4.data).lastOracleSlot = 1 ∧
    (Market.readBytes liqMktF4.data).maxStaleness = 10 ∧
    (Market.readBytes liqMktF4.data).buffer = 500_000 ∧
    (Market.readBytes liqMktF4.data).insFronted = 0 ∧
    (Market.readBytes liqMktF4.data).kLong = K_ZERO ∧
    (Market.readBytes liqMktF4.data).oiLong = 2_000_000 ∧
    (Market.readBytes liqMktF4.data).oiShort = 1_000_000 ∧
    (Market.readBytes liqMktF4.data).rawBasisLong = 2_000_000 ∧
    (Market.readBytes liqMktF4.data).rawBasisShort = 1_000_000 ∧
    (PortfolioHeader.readBytes liqPflF4.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes liqPflF4.data).dex = liqDexK ∧
    (PortfolioHeader.readBytes liqPflF4.data).capital = 0 ∧
    (legAt liqPflF4.data 0).active = 1 ∧ (legAt liqPflF4.data 0).side = SIDE_LONG ∧
    (legAt liqPflF4.data 0).marketId = 0 ∧ (legAt liqPflF4.data 0).market = liqMktK ∧
    (legAt liqPflF4.data 0).rawBasis = 1_500_000 ∧
    (legAt liqPflF4.data 0).entryK = K_ZERO + 1_000_000_000 ∧
    (legAt liqPflF4.data 0).posPnl = 0 ∧ (legAt liqPflF4.data 0).lockedMm = 0 ∧
    (legAt liqPflF4.data 1).active = 0 ∧ (legAt liqPflF4.data 2).active = 0 ∧
    (legAt liqPflF4.data 3).active = 0 ∧ (legAt liqPflF4.data 4).active = 0 ∧
    (legAt liqPflF4.data 5).active = 0 ∧ (legAt liqPflF4.data 6).active = 0 ∧
    (legAt liqPflF4.data 7).active = 0 := by
  decide +kernel

def liqF4H0 : PortfolioHeader := PortfolioHeader.readBytes liqPflF4.data
def liqF4L0 : Leg :=
  let l := legAt liqPflF4.data 0
  { l with entryK := K_ZERO }
def liqF4H1 : PortfolioHeader := refHdr liqF4H0 liqF4L0 liqMktF4AfterSettle
def liqF4L1 : Leg := refLeg liqF4H0 liqF4L0 liqMktF4AfterSettle 2
def liqF4MktPost : Market :=
  { liqMktF4AfterSettle with
    status := STATUS_WINDDOWN, oiLong := 500_000,
    rawBasisLong := 500_000, adlLong := ADL_ONE }

theorem liqF4_sf0 : SyncFits liqF4L0 liqMktF4AfterSettle liqF4H0 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liqF4_sf1 :
    SyncFits ({ liqF4L1 with rawBasis := 0, side := SIDE_FLAT } : Leg) liqF4MktPost liqF4H1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liqF4_sync_props :
    liqF4L1.cachedMm = 750_000 ∧ liqF4L1.cachedIm = 1_500_000 ∧ liqF4L1.lockedMm = 0 ∧
    liqF4L1.rawBasis = 1_500_000 ∧ liqF4L1.side = SIDE_LONG ∧ liqF4L1.entryK = K_ZERO ∧
    liqF4L1.lastRefreshSlot = 2 ∧ liqF4L1.bankruptMark = 0 ∧ liqF4H1.capital = 0 := by
  decide +kernel

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
