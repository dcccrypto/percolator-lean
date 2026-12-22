import Percolator.Core.Proofs.LiquidateDslNVBase

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx Wall legLayout legLayout_ptr inFieldSpans_inSpan)
open Percolator.Verify.PromiseCoreKernelFootprints (Rec)
open Percolator.Verify.PromiseCoreKernelFwd
  (Synced SyncFits refHdr refLeg freeLegIfEmpty_fwd syncLegMargins_fwd settleAndRefreshLeg_fwd
   debitLegRaw_fwd findLegLoop_fwd debitLeg debitMkt clock_eq room_sub40 allocAt so64 soSp
   leg_in_pfl wall_sub other_of)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route)
open Percolator.Core.Proofs.LiqHelpers

/-! ### Frozen `decide +kernel` Fixture Properties (Mode 0 + Mode 1) -/

theorem liq0_data_props :
    liq0DexAcct.data.size = Dex.size.toNat ∧
    mkLiqMktAcct.data.size = Market.size.toNat ∧
    liq0PflAcct.data.size = PflOff.size.toNat ∧
    (Dex.readBytes liq0DexAcct.data).magic = MAGIC_DEX ∧
    (Dex.readBytes liq0DexAcct.data).quoteMint = liqMintK ∧
    (Dex.readBytes liq0DexAcct.data).vaultPda = liqVaultK ∧
    (Market.readBytes mkLiqMktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes mkLiqMktAcct.data).dex = liqDexK ∧
    (Market.readBytes mkLiqMktAcct.data).status = STATUS_ACTIVE ∧
    (Market.readBytes mkLiqMktAcct.data).marketId = 0 ∧
    (Market.readBytes mkLiqMktAcct.data).markPrice = 10_000_000 ∧
    (Market.readBytes mkLiqMktAcct.data).lastOracleSlot = 1 ∧
    (Market.readBytes mkLiqMktAcct.data).maxStaleness = 10 ∧
    (Market.readBytes mkLiqMktAcct.data).imBps = 1000 ∧
    (Market.readBytes mkLiqMktAcct.data).mmBps = 500 ∧
    (Market.readBytes mkLiqMktAcct.data).liqFeeBps = 0 ∧
    (Market.readBytes mkLiqMktAcct.data).oiLong = 2_000_000 ∧
    (Market.readBytes mkLiqMktAcct.data).oiShort = 2_000_000 ∧
    (Market.readBytes mkLiqMktAcct.data).rawBasisLong = 2_000_000 ∧
    (Market.readBytes mkLiqMktAcct.data).rawBasisShort = 2_000_000 ∧
    (Market.readBytes mkLiqMktAcct.data).adlLong = ADL_ONE ∧
    (Market.readBytes mkLiqMktAcct.data).adlShort = ADL_ONE ∧
    (Market.readBytes mkLiqMktAcct.data).kLong = K_ZERO ∧
    (Market.readBytes mkLiqMktAcct.data).kShort = K_ZERO ∧
    (Market.readBytes mkLiqMktAcct.data).activeLegs = 1 ∧
    (Market.readBytes mkLiqMktAcct.data).minMm = 100 ∧
    (Market.readBytes mkLiqMktAcct.data).buffer = 0 ∧
    (PortfolioHeader.readBytes liq0PflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes liq0PflAcct.data).dex = liqDexK ∧
    (PortfolioHeader.readBytes liq0PflAcct.data).capital = 0 ∧
    (PortfolioHeader.readBytes liq0PflAcct.data).totalLockedMm = 0 ∧
    (PortfolioHeader.readBytes liq0PflAcct.data).totalMm = 1_000_000 ∧
    (PortfolioHeader.readBytes liq0PflAcct.data).totalIm = 2_000_000 ∧
    (legAt liq0PflAcct.data 0).active = 1 ∧
    (legAt liq0PflAcct.data 0).side = SIDE_LONG ∧
    (legAt liq0PflAcct.data 0).bankruptMark = 0 ∧
    (legAt liq0PflAcct.data 0).marketId = 0 ∧
    (legAt liq0PflAcct.data 0).market = liqMktK ∧
    (legAt liq0PflAcct.data 0).rawBasis = 2_000_000 ∧
    (legAt liq0PflAcct.data 0).entryK = K_ZERO + 1_000_000_000 ∧
    (legAt liq0PflAcct.data 0).posPnl = 0 ∧
    (legAt liq0PflAcct.data 0).cachedMm = 1_000_000 ∧
    (legAt liq0PflAcct.data 0).cachedIm = 2_000_000 ∧
    (legAt liq0PflAcct.data 0).lastRefreshSlot = 1 ∧
    (legAt liq0PflAcct.data 0).lockedMm = 0 ∧
    (∀ j : Fin 7, (legAt liq0PflAcct.data (j.val + 1)).active = 0) := by
  decide +kernel

theorem liq0_sync_fits :
    let M0 := Market.readBytes mkLiqMktAcct.data
    let H0 := PortfolioHeader.readBytes liq0PflAcct.data
    let L0 := legAt liq0PflAcct.data 0
    let M1 : Market := { M0 with status := STATUS_WINDDOWN }
    let L1 : Leg := { L0 with entryK := K_ZERO }
    let H1 := refHdr H0 L1 M1
    let L1' := refLeg H0 L1 M1 2
    let M2 : Market := { M1 with oiLong := 0, rawBasisLong := 0, adlLong := ADL_ONE }
    SyncFits L1 M1 H0 ∧
    SyncFits (debitLeg L1' 2_000_000) M2 H1 ∧
    L1'.side = SIDE_LONG ∧ L1'.rawBasis = 2_000_000 ∧ L1'.entryK = K_ZERO ∧
    L1'.bankruptMark = 0 ∧ L1'.cachedMm = 1_000_000 ∧ L1'.cachedIm = 2_000_000 ∧
    L1'.lastRefreshSlot = 2 ∧ L1'.lockedMm = 0 ∧ L1'.posPnl = 0 ∧ L1'.market = liqMktK ∧
    H1.capital = 0 ∧
    (refLeg H1 (debitLeg L1' 2_000_000) M2 2).rawBasis = 0 := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  · refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    intro bps h
    rcases h with rfl | rfl
    all_goals decide +kernel
  · refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    intro bps h
    rcases h with rfl | rfl
    all_goals decide +kernel


theorem liq1_mkt_props :
    mkLiq1MktAcct.data.size = Market.size.toNat ∧
    (Market.readBytes mkLiq1MktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes mkLiq1MktAcct.data).dex = liqDexK ∧
    (Market.readBytes mkLiq1MktAcct.data).status = STATUS_ACTIVE ∧
    (Market.readBytes mkLiq1MktAcct.data).marketId = 0 ∧
    (Market.readBytes mkLiq1MktAcct.data).markPrice = 10_000_000 ∧
    (Market.readBytes mkLiq1MktAcct.data).lastOracleSlot = 1 ∧
    (Market.readBytes mkLiq1MktAcct.data).maxStaleness = 10 ∧
    (Market.readBytes mkLiq1MktAcct.data).imBps = 1000 ∧
    (Market.readBytes mkLiq1MktAcct.data).mmBps = 500 ∧
    (Market.readBytes mkLiq1MktAcct.data).liqFeeBps = 100 ∧
    (Market.readBytes mkLiq1MktAcct.data).oiLong = 2_000_000 ∧
    (Market.readBytes mkLiq1MktAcct.data).rawBasisLong = 2_000_000 ∧
    (Market.readBytes mkLiq1MktAcct.data).kLong = K_ZERO ∧
    (Market.readBytes mkLiq1MktAcct.data).activeLegs = 1 ∧
    (Market.readBytes mkLiq1MktAcct.data).minMm = 100 := by
  decide +kernel

theorem liq1_dex_fee_props :
    (Dex.readBytes liq1DexAcct.data).totalCapital = 5_900_000 ∧
    (Dex.readBytes liq1DexAcct.data).vaultBalance = 5_900_000 ∧
    (Dex.readBytes liq1DexAcct.data).decimals = 6 ∧
    (Dex.readBytes liq1DexAcct.data).vaultBump = 255 := by
  decide +kernel

theorem liq1_spl_facts_full :
    SplTransferFacts liq1VaultAcct Core.Abi.abiMintAcct liq0DestAcct liqMintK liqVaultK 200_000 6 := by
  constructor
  all_goals decide +kernel

theorem liq1_spl_facts_part :
    SplTransferFacts liq1VaultAcct Core.Abi.abiMintAcct liq0DestAcct liqMintK liqVaultK 50_000 6 := by
  constructor
  all_goals decide +kernel

theorem liq1_data_props :
    liq1DexAcct.data.size = Dex.size.toNat ∧
    mkLiq1MktAcct.data.size = Market.size.toNat ∧
    liq1PflAcct.data.size = PflOff.size.toNat ∧
    liqTakPflAcct.data.size = PflOff.size.toNat ∧
    (Dex.readBytes liq1DexAcct.data).magic = MAGIC_DEX ∧
    (Dex.readBytes liq1DexAcct.data).quoteMint = liqMintK ∧
    (Dex.readBytes liq1DexAcct.data).vaultPda = liqVaultK ∧
    (PortfolioHeader.readBytes liq1PflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes liq1PflAcct.data).dex = liqDexK ∧
    (PortfolioHeader.readBytes liq1PflAcct.data).capital = 0 ∧
    (PortfolioHeader.readBytes liq1PflAcct.data).totalLockedMm = 900_000 ∧
    (PortfolioHeader.readBytes liq1PflAcct.data).totalMm = 1_000_000 ∧
    (PortfolioHeader.readBytes liq1PflAcct.data).totalIm = 2_000_000 ∧
    (legAt liq1PflAcct.data 0).active = 1 ∧
    (legAt liq1PflAcct.data 0).side = SIDE_LONG ∧
    (legAt liq1PflAcct.data 0).bankruptMark = 0 ∧
    (legAt liq1PflAcct.data 0).marketId = 0 ∧
    (legAt liq1PflAcct.data 0).market = liqMktK ∧
    (legAt liq1PflAcct.data 0).rawBasis = 2_000_000 ∧
    (legAt liq1PflAcct.data 0).entryK = K_ZERO ∧
    (legAt liq1PflAcct.data 0).posPnl = 0 ∧
    (legAt liq1PflAcct.data 0).cachedMm = 1_000_000 ∧
    (legAt liq1PflAcct.data 0).cachedIm = 2_000_000 ∧
    (legAt liq1PflAcct.data 0).lastRefreshSlot = 1 ∧
    (legAt liq1PflAcct.data 0).lockedMm = 900_000 ∧
    (∀ j : Fin 7, (legAt liq1PflAcct.data (j.val + 1)).active = 0) ∧
    (PortfolioHeader.readBytes liqTakPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes liqTakPflAcct.data).dex = liqDexK ∧
    (PortfolioHeader.readBytes liqTakPflAcct.data).owner = liqTakOwnK ∧
    (PortfolioHeader.readBytes liqTakPflAcct.data).capital = 5_000_000 ∧
    (∀ j : Fin 8, (legAt liqTakPflAcct.data j.val).active = 0) := by
  decide +kernel

def liq1D0 : Dex := Dex.readBytes liq1DexAcct.data
def liq1M0 : Market := Market.readBytes mkLiq1MktAcct.data
def liq1H0 : PortfolioHeader := PortfolioHeader.readBytes liq1PflAcct.data
def liq1L0 : Leg := legAt liq1PflAcct.data 0
def liq1HT0 : PortfolioHeader := PortfolioHeader.readBytes liqTakPflAcct.data
def liq1LT0 : Leg := legAt liqTakPflAcct.data 0
def liq1LT1 : Leg :=
  { liq1LT0 with
    active := 1
    side := SIDE_FLAT
    marketId := 0
    market := liqMktK
    rawBasis := 0
    entryK := K_ZERO
    posPnl := 0
    cachedMm := 0
    cachedIm := 0
    lastRefreshSlot := 0
    lockedMm := 0 }
def liq1H1 : PortfolioHeader := refHdr liq1H0 liq1L0 liq1M0
def liq1L1 : Leg := refLeg liq1H0 liq1L0 liq1M0 2
def liq1Fee (q : UInt64) : UInt64 := if q = 2_000_000 then 200_000 else 50_000
def liq1DFee (q : UInt64) : Dex :=
  { liq1D0 with
    totalCapital := liq1D0.totalCapital - liq1Fee q
    vaultBalance := liq1D0.vaultBalance - liq1Fee q }
def liq1HFee (q : UInt64) : PortfolioHeader :=
  { liq1H1 with totalLockedMm := liq1H1.totalLockedMm - liq1Fee q }
def liq1LFee (q : UInt64) : Leg :=
  { liq1L1 with lockedMm := liq1L1.lockedMm - liq1Fee q }
def liq1HT1 : PortfolioHeader := refHdr liq1HT0 liq1LT1 liq1M0
def liq1LT2 : Leg := refLeg liq1HT0 liq1LT1 liq1M0 2
def liq1M1 : Market := { liq1M0 with activeLegs := liq1M0.activeLegs + 1 }
def liq1LT3 (q : UInt64) : Leg :=
  { liq1LT2 with side := SIDE_LONG, entryK := liq1M0.kLong, rawBasis := q }
def liq1HT2 (q : UInt64) : PortfolioHeader := refHdr liq1HT1 (liq1LT3 q) liq1M1
def liq1LT4 (q : UInt64) : Leg := refLeg liq1HT1 (liq1LT3 q) liq1M1 2

theorem liq1_sf0 : SyncFits liq1L0 liq1M0 liq1H0 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1_sf1 : SyncFits liq1LT1 liq1M0 liq1HT0 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1_vic_props :
    liq1L1.side = SIDE_LONG ∧ liq1L1.rawBasis = 2_000_000 ∧ liq1L1.entryK = K_ZERO ∧
    liq1L1.bankruptMark = 0 ∧ liq1L1.cachedMm = 1_000_000 ∧ liq1L1.cachedIm = 2_000_000 ∧
    liq1L1.lastRefreshSlot = 2 ∧ liq1L1.lockedMm = 900_000 ∧ liq1L1.posPnl = 0 ∧
    liq1L1.market = liqMktK ∧ liq1H1.capital = 0 ∧ liq1H1.totalLockedMm = 900_000 := by
  decide +kernel

theorem liq1_sf2_full : SyncFits (liq1LT3 2_000_000) liq1M1 liq1HT1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1_sf3_full : SyncFits (debitLeg (liq1LFee 2_000_000) 2_000_000) liq1M1 (liq1HFee 2_000_000) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1_tak_full_props :
    liq1LT2.side = SIDE_FLAT ∧ liq1LT2.rawBasis = 0 ∧
    (liq1LT4 2_000_000).side = SIDE_LONG ∧ (liq1LT4 2_000_000).rawBasis = 2_000_000 ∧
    (liq1LT4 2_000_000).entryK = K_ZERO ∧ (liq1LT4 2_000_000).bankruptMark = 0 ∧
    (liq1LT4 2_000_000).lastRefreshSlot = 2 ∧ (liq1LT4 2_000_000).market = liqMktK ∧
    (liq1LT4 2_000_000).cachedMm ≤ (liq1LT4 2_000_000).lockedMm ∧
    (liq1HT2 2_000_000).capital.toNat + (liq1HT2 2_000_000).totalLockedMm.toNat < 2 ^ 64 ∧
    (liq1HT2 2_000_000).totalIm.toNat ≤
      (liq1HT2 2_000_000).capital.toNat + (liq1HT2 2_000_000).totalLockedMm.toNat ∧
    (((liq1LT4 2_000_000).rawBasis = 2_000_000 ∧ (liq1LT4 2_000_000).cachedMm = 1_000_000 ∧
      (liq1LT4 2_000_000).cachedIm = 2_000_000) ∨
     ((liq1LT4 2_000_000).rawBasis = 500_000 ∧ (liq1LT4 2_000_000).cachedMm = 250_000 ∧
      (liq1LT4 2_000_000).cachedIm = 500_000)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel)⟩

theorem liq1_deb_full_raw :
    (refLeg (liq1HFee 2_000_000) (debitLeg (liq1LFee 2_000_000) 2_000_000) liq1M1 2).rawBasis =
      2_000_000 - 2_000_000 := by
  decide +kernel

theorem liq1_sf2_part : SyncFits (liq1LT3 500_000) liq1M1 liq1HT1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1_sf3_part : SyncFits (debitLeg (liq1LFee 500_000) 500_000) liq1M1 (liq1HFee 500_000) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1_tak_part_props :
    liq1LT2.side = SIDE_FLAT ∧ liq1LT2.rawBasis = 0 ∧
    (liq1LT4 500_000).side = SIDE_LONG ∧ (liq1LT4 500_000).rawBasis = 500_000 ∧
    (liq1LT4 500_000).entryK = K_ZERO ∧ (liq1LT4 500_000).bankruptMark = 0 ∧
    (liq1LT4 500_000).lastRefreshSlot = 2 ∧ (liq1LT4 500_000).market = liqMktK ∧
    (liq1LT4 500_000).cachedMm ≤ (liq1LT4 500_000).lockedMm ∧
    (liq1HT2 500_000).capital.toNat + (liq1HT2 500_000).totalLockedMm.toNat < 2 ^ 64 ∧
    (liq1HT2 500_000).totalIm.toNat ≤
      (liq1HT2 500_000).capital.toNat + (liq1HT2 500_000).totalLockedMm.toNat ∧
    (((liq1LT4 500_000).rawBasis = 2_000_000 ∧ (liq1LT4 500_000).cachedMm = 1_000_000 ∧
      (liq1LT4 500_000).cachedIm = 2_000_000) ∨
     ((liq1LT4 500_000).rawBasis = 500_000 ∧ (liq1LT4 500_000).cachedMm = 250_000 ∧
      (liq1LT4 500_000).cachedIm = 500_000)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, Or.inr (by decide +kernel)⟩

theorem liq1_deb_part_raw :
    (refLeg (liq1HFee 500_000) (debitLeg (liq1LFee 500_000) 500_000) liq1M1 2).rawBasis =
      2_000_000 - 500_000 := by
  decide +kernel

theorem liq1_sync_fits (q : UInt64) (hq : q = 2_000_000 ∨ q = 500_000) :
    SyncFits liq1L0 liq1M0 liq1H0 ∧
    SyncFits liq1LT1 liq1M0 liq1HT0 ∧
    SyncFits (liq1LT3 q) liq1M1 liq1HT1 ∧
    SyncFits (debitLeg (liq1LFee q) q) liq1M1 (liq1HFee q) ∧
    (liq1L1.side = SIDE_LONG ∧ liq1L1.rawBasis = 2_000_000 ∧ liq1L1.entryK = K_ZERO ∧
     liq1L1.bankruptMark = 0 ∧ liq1L1.cachedMm = 1_000_000 ∧ liq1L1.cachedIm = 2_000_000 ∧
     liq1L1.lastRefreshSlot = 2 ∧ liq1L1.lockedMm = 900_000 ∧ liq1L1.posPnl = 0 ∧
     liq1L1.market = liqMktK ∧ liq1H1.capital = 0 ∧ liq1H1.totalLockedMm = 900_000) ∧
    (liq1LT2.side = SIDE_FLAT ∧ liq1LT2.rawBasis = 0 ∧
     (liq1LT4 q).side = SIDE_LONG ∧ (liq1LT4 q).rawBasis = q ∧ (liq1LT4 q).entryK = K_ZERO ∧
     (liq1LT4 q).bankruptMark = 0 ∧ (liq1LT4 q).lastRefreshSlot = 2 ∧ (liq1LT4 q).market = liqMktK ∧
     (liq1LT4 q).cachedMm ≤ (liq1LT4 q).lockedMm ∧
     (liq1HT2 q).capital.toNat + (liq1HT2 q).totalLockedMm.toNat < 2 ^ 64 ∧
     (liq1HT2 q).totalIm.toNat ≤
       (liq1HT2 q).capital.toNat + (liq1HT2 q).totalLockedMm.toNat ∧
     (((liq1LT4 q).rawBasis = 2_000_000 ∧ (liq1LT4 q).cachedMm = 1_000_000 ∧
       (liq1LT4 q).cachedIm = 2_000_000) ∨
      ((liq1LT4 q).rawBasis = 500_000 ∧ (liq1LT4 q).cachedMm = 250_000 ∧
       (liq1LT4 q).cachedIm = 500_000))) ∧
    (refLeg (liq1HFee q) (debitLeg (liq1LFee q) q) liq1M1 2).rawBasis = 2_000_000 - q := by
  rcases hq with rfl | rfl
  · exact ⟨liq1_sf0, liq1_sf1, liq1_sf2_full, liq1_sf3_full, liq1_vic_props,
      liq1_tak_full_props, liq1_deb_full_raw⟩
  · exact ⟨liq1_sf0, liq1_sf1, liq1_sf2_part, liq1_sf3_part, liq1_vic_props,
      liq1_tak_part_props, liq1_deb_part_raw⟩

end Percolator.Core.Proofs
