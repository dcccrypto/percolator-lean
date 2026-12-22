import Percolator.Core.Proofs.LiquidateDslNVFix

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.PromiseCoreKernelFwd (SyncFits refHdr refLeg)

/-! ## Frozen H2 Fixtures (Part 1): Shared Builders & Healthy/Stale Reject Chains -/

abbrev liqMkt2K : Pubkey := ⟨13, 13, 13, 13⟩

def mkLiqDexAcct (vBal totCap totIns totBuf : UInt64) : ChainAcct :=
  ⟨liqDexK, liqPid, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58, 0, 255, 6, 0] ++
    pubkeyToBytes liqMintK ++ pubkeyToBytes liqVaultK ++ List.replicate 16 0 ++
    u64ToLeBytes vBal ++ u64ToLeBytes totCap ++ u64ToLeBytes totIns ++
    List.replicate 16 0 ++ u64ToLeBytes totBuf⟩⟩, false⟩

def mkLiqMktCustom (k : Pubkey) (mid liqFee ins oiL oiS buf : UInt64) : ChainAcct :=
  ⟨k, liqPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, 0, 0, 0, 0] ++ u64ToLeBytes mid ++
    pubkeyToBytes liqDexK ++ List.replicate 32 0 ++
    u64ToLeBytes 10_000_000 ++ u64ToLeBytes 1 ++ List.replicate 16 0 ++
    u64ToLeBytes 10 ++ List.replicate 8 0 ++
    u64ToLeBytes 1000 ++ u64ToLeBytes 500 ++ u64ToLeBytes liqFee ++ List.replicate 32 0 ++
    u64ToLeBytes ins ++ List.replicate 16 0 ++
    u64ToLeBytes oiL ++ u64ToLeBytes oiS ++
    u64ToLeBytes oiL ++ u64ToLeBytes oiS ++
    u64ToLeBytes ADL_ONE ++ u64ToLeBytes ADL_ONE ++
    u64ToLeBytes K_ZERO ++ u64ToLeBytes K_ZERO ++ List.replicate 16 0 ++
    u64ToLeBytes 1 ++ u64ToLeBytes 100 ++ List.replicate 96 0 ++
    u64ToLeBytes buf ++ List.replicate 56 0⟩⟩, false⟩

def mkLiqVic2LegPflAcct (raw0 mm0 im0 lockedMm0 entryK0 slot1 : UInt64) : ChainAcct :=
  ⟨liqPflK, liqPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 2] ++ List.replicate 11 0 ++
    u64ToLeBytes (lockedMm0 + 250_000) ++ pubkeyToBytes liqDexK ++ pubkeyToBytes liqOwnK ++
    u64ToLeBytes 0 ++ u64ToLeBytes (mm0 + 250_000) ++ u64ToLeBytes (im0 + 500_000) ++
    List.replicate 32 0 ++
    [1, 1, 0, 1] ++ List.replicate 12 0 ++ pubkeyToBytes liqMktK ++
    u64ToLeBytes raw0 ++ u64ToLeBytes entryK0 ++ u64ToLeBytes 0 ++
    u64ToLeBytes mm0 ++ u64ToLeBytes im0 ++ u64ToLeBytes 1 ++
    u64ToLeBytes lockedMm0 ++
    [1, 1, 0, 0] ++ List.replicate 4 0 ++ u64ToLeBytes 1 ++ pubkeyToBytes liqMkt2K ++
    u64ToLeBytes 500_000 ++ u64ToLeBytes K_ZERO ++ u64ToLeBytes 0 ++
    u64ToLeBytes 250_000 ++ u64ToLeBytes 500_000 ++ u64ToLeBytes slot1 ++
    u64ToLeBytes 250_000 ++ List.replicate 624 0⟩⟩, false⟩

def mkLiqVic1LegCustom (raw0 mm0 im0 lockedMm0 entryK0 : UInt64) : ChainAcct :=
  ⟨liqPflK, liqPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 1] ++ List.replicate 11 0 ++
    u64ToLeBytes lockedMm0 ++ pubkeyToBytes liqDexK ++ pubkeyToBytes liqOwnK ++
    u64ToLeBytes 0 ++ u64ToLeBytes mm0 ++ u64ToLeBytes im0 ++ List.replicate 32 0 ++
    [1, 1, 0, 1] ++ List.replicate 12 0 ++ pubkeyToBytes liqMktK ++
    u64ToLeBytes raw0 ++ u64ToLeBytes entryK0 ++ u64ToLeBytes 0 ++
    u64ToLeBytes mm0 ++ u64ToLeBytes im0 ++ u64ToLeBytes 1 ++
    u64ToLeBytes lockedMm0 ++ List.replicate 728 0⟩⟩, false⟩

def liqMkt2Acct : ChainAcct :=
  mkLiqMktCustom liqMkt2K 1 0 0 2_000_000 2_000_000 0

theorem liqMkt2_props :
    liqMkt2Acct.data.size = Market.size.toNat ∧
    (Market.readBytes liqMkt2Acct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes liqMkt2Acct.data).dex = liqDexK ∧
    (Market.readBytes liqMkt2Acct.data).marketId = 1 ∧
    (Market.readBytes liqMkt2Acct.data).markPrice = 10_000_000 ∧
    (Market.readBytes liqMkt2Acct.data).lastOracleSlot = 1 ∧
    (Market.readBytes liqMkt2Acct.data).imBps = 1000 ∧
    (Market.readBytes liqMkt2Acct.data).mmBps = 500 ∧
    (Market.readBytes liqMkt2Acct.data).minMm = 100 ∧
    (Market.readBytes liqMkt2Acct.data).oiLong = 2_000_000 ∧
    (Market.readBytes liqMkt2Acct.data).rawBasisLong = 2_000_000 ∧
    (Market.readBytes liqMkt2Acct.data).kLong = K_ZERO := by
  decide +kernel

def liqOracChain : Chain := WitnessAuto.mkChain 20 liq1Accts

def liqStaleLegPflAcct : ChainAcct :=
  mkLiqVic2LegPflAcct 2_000_000 1_000_000 2_000_000 900_000 K_ZERO 1
def liqStaleLegAccts : List ChainAcct :=
  [liq1DexAcct, mkLiq1MktAcct, liqStaleLegPflAcct, liq0DestAcct, Core.Abi.abiMintAcct,
   liq1VaultAcct, liqTakPflAcct, liqTakOwnAcct]
def liqStaleLegChain : Chain := WitnessAuto.mkChain 2 liqStaleLegAccts

def liqHlthPflAcct : ChainAcct := mkLiqVicPflAcct 1_000_000 K_ZERO
def liqHlthAccts : List ChainAcct :=
  [liq1DexAcct, mkLiq1MktAcct, liqHlthPflAcct, liq0DestAcct, Core.Abi.abiMintAcct,
   liq1VaultAcct, liqTakPflAcct, liqTakOwnAcct]
def liqHlthChain : Chain := WitnessAuto.mkChain 2 liqHlthAccts

theorem liqOrac_setup :
    LocalTxSetup liqOracChain liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liqStaleLeg_setup :
    LocalTxSetup liqStaleLegChain liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liqHlth_setup :
    LocalTxSetup liqHlthChain liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liqStaleLeg_sf0 :
    SyncFits (legAt liqStaleLegPflAcct.data 0) liq1M0
      (PortfolioHeader.readBytes liqStaleLegPflAcct.data) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liqStaleLeg_props :
    liqStaleLegPflAcct.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes liqStaleLegPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes liqStaleLegPflAcct.data).dex = liqDexK ∧
    (legAt liqStaleLegPflAcct.data 0).active = 1 ∧
    (legAt liqStaleLegPflAcct.data 0).side = SIDE_LONG ∧
    (legAt liqStaleLegPflAcct.data 0).marketId = 0 ∧
    (legAt liqStaleLegPflAcct.data 0).market = liqMktK ∧
    (legAt liqStaleLegPflAcct.data 0).rawBasis = 2_000_000 ∧
    (legAt liqStaleLegPflAcct.data 0).entryK = K_ZERO ∧
    (legAt liqStaleLegPflAcct.data 0).posPnl = 0 ∧
    (refHdr (PortfolioHeader.readBytes liqStaleLegPflAcct.data)
      (legAt liqStaleLegPflAcct.data 0) liq1M0).capital = 0 ∧
    (refLeg (PortfolioHeader.readBytes liqStaleLegPflAcct.data)
      (legAt liqStaleLegPflAcct.data 0) liq1M0 2).lockedMm = 900_000 ∧
    (refLeg (PortfolioHeader.readBytes liqStaleLegPflAcct.data)
      (legAt liqStaleLegPflAcct.data 0) liq1M0 2).cachedMm = 1_000_000 ∧
    (refLeg (PortfolioHeader.readBytes liqStaleLegPflAcct.data)
      (legAt liqStaleLegPflAcct.data 0) liq1M0 2).cachedIm = 2_000_000 ∧
    (legAt liqStaleLegPflAcct.data 1).active = 1 ∧
    (legAt liqStaleLegPflAcct.data 1).side = SIDE_LONG ∧
    (legAt liqStaleLegPflAcct.data 1).lastRefreshSlot = 1 := by
  decide +kernel

theorem liqHlth_sf0 :
    SyncFits (legAt liqHlthPflAcct.data 0) liq1M0
      (PortfolioHeader.readBytes liqHlthPflAcct.data) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liqHlth_props :
    liqHlthPflAcct.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes liqHlthPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes liqHlthPflAcct.data).dex = liqDexK ∧
    (legAt liqHlthPflAcct.data 0).active = 1 ∧
    (legAt liqHlthPflAcct.data 0).side = SIDE_LONG ∧
    (legAt liqHlthPflAcct.data 0).marketId = 0 ∧
    (legAt liqHlthPflAcct.data 0).market = liqMktK ∧
    (legAt liqHlthPflAcct.data 0).rawBasis = 2_000_000 ∧
    (legAt liqHlthPflAcct.data 0).entryK = K_ZERO ∧
    (legAt liqHlthPflAcct.data 0).posPnl = 0 ∧
    (refHdr (PortfolioHeader.readBytes liqHlthPflAcct.data)
      (legAt liqHlthPflAcct.data 0) liq1M0).capital = 0 ∧
    (refLeg (PortfolioHeader.readBytes liqHlthPflAcct.data)
      (legAt liqHlthPflAcct.data 0) liq1M0 2).lockedMm = 1_000_000 ∧
    (refLeg (PortfolioHeader.readBytes liqHlthPflAcct.data)
      (legAt liqHlthPflAcct.data 0) liq1M0 2).cachedMm = 1_000_000 ∧
    (refLeg (PortfolioHeader.readBytes liqHlthPflAcct.data)
      (legAt liqHlthPflAcct.data 0) liq1M0 2).cachedIm = 2_000_000 ∧
    (legAt liqHlthPflAcct.data 1).active = 0 ∧
    (legAt liqHlthPflAcct.data 2).active = 0 ∧ (legAt liqHlthPflAcct.data 3).active = 0 ∧
    (legAt liqHlthPflAcct.data 4).active = 0 ∧ (legAt liqHlthPflAcct.data 5).active = 0 ∧
    (legAt liqHlthPflAcct.data 6).active = 0 ∧ (legAt liqHlthPflAcct.data 7).active = 0 := by
  decide +kernel

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
