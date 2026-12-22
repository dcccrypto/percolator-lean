import Percolator.Core.Proofs.LiquidateDslNVFixRej

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.PromiseCoreKernelFwd (SyncFits refHdr refLeg debitLeg)

/-! ## Frozen H2 Fixtures (Part 3): Mode 1 Arms (`cF` Multi-Leg, `cCap` Fee-Cap, `cEq` Taker IM Eq) -/

def liq1Pfl2LegAcct : ChainAcct :=
  mkLiqVic2LegPflAcct 2_000_000 1_000_000 2_000_000 900_000 K_ZERO 2
def liq1AcctsF : List ChainAcct :=
  [liq1DexAcct, mkLiq1MktAcct, liq1Pfl2LegAcct, liq0DestAcct, Core.Abi.abiMintAcct,
   liq1VaultAcct, liqTakPflAcct, liqTakOwnAcct, liqMkt2Acct]
def liq1ChainF : Chain := WitnessAuto.mkChain 2 liq1AcctsF
def liq1MetasF : List TxAccMeta :=
  liquidateMetas liqDexK liqMktK liqPflK liqDestK liqMintK liqVaultK splTokenProgId
    (some (liqTakPflK, liqTakOwnK)) [liqMkt2K]

def liq1CapPflAcct : ChainAcct := mkLiqVicPflAcct 100_000 K_ZERO
def liq1AcctsCap : List ChainAcct :=
  [liq1DexAcct, mkLiq1MktAcct, liq1CapPflAcct, liq0DestAcct, Core.Abi.abiMintAcct,
   liq1VaultAcct, liqTakPflAcct, liqTakOwnAcct]
def liq1ChainCap : Chain := WitnessAuto.mkChain 2 liq1AcctsCap

def liq1TakEqPflAcct : ChainAcct :=
  ⟨liqTakPflK, liqPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F] ++ List.replicate 20 0 ++
    pubkeyToBytes liqDexK ++ pubkeyToBytes liqTakOwnK ++
    u64ToLeBytes 2_000_000 ++ List.replicate 880 0⟩⟩, false⟩
def liq1AcctsEq : List ChainAcct :=
  [liq1DexAcct, mkLiq1MktAcct, liq1PflAcct, liq0DestAcct, Core.Abi.abiMintAcct,
   liq1VaultAcct, liq1TakEqPflAcct, liqTakOwnAcct]
def liq1ChainEq : Chain := WitnessAuto.mkChain 2 liq1AcctsEq

theorem liq1F_setup :
    LocalTxSetup liq1ChainF liq1MetasF [liqTakOwnK] (liquidateIx 1 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liq1Cap_setup :
    LocalTxSetup liq1ChainCap liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liq1Eq_setup :
    LocalTxSetup liq1ChainEq liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liq1F_vaultLive : VaultLive liq1ChainF liq1MetasF := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq1AcctsF, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq1AcctsF, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : liq0DestAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : liq1VaultAcct.splIsNative = 0) hNat
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)

theorem liq1Cap_vaultLive : VaultLive liq1ChainCap liq1Metas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq1AcctsCap, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq1AcctsCap, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : liq0DestAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : liq1VaultAcct.splIsNative = 0) hNat
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)

theorem liq1Eq_vaultLive : VaultLive liq1ChainEq liq1Metas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq1AcctsEq, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq1AcctsEq, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : liq0DestAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : liq1VaultAcct.splIsNative = 0) hNat
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)

def liq1FH0 : PortfolioHeader := PortfolioHeader.readBytes liq1Pfl2LegAcct.data
def liq1FL0 : Leg := legAt liq1Pfl2LegAcct.data 0
def liq1FH1 : PortfolioHeader := refHdr liq1FH0 liq1FL0 liq1M0
def liq1FL1 : Leg := refLeg liq1FH0 liq1FL0 liq1M0 2

theorem liq1F_sf0 : SyncFits liq1FL0 liq1M0 liq1FH0 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1F_sf3 :
    SyncFits (debitLeg ({ liq1FL1 with lockedMm := 700_000 } : Leg) 2_000_000) liq1M1
      ({ liq1FH1 with totalLockedMm := 950_000 } : PortfolioHeader) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1F_props :
    liq1Pfl2LegAcct.data.size = PflOff.size.toNat ∧
    liq1FH0.magic = MAGIC_PORTFOLIO ∧ liq1FH0.dex = liqDexK ∧
    liq1FL0.active = 1 ∧ liq1FL0.side = SIDE_LONG ∧ liq1FL0.marketId = 0 ∧
    liq1FL0.market = liqMktK ∧ liq1FL0.rawBasis = 2_000_000 ∧
    liq1FL0.entryK = K_ZERO ∧ liq1FL0.posPnl = 0 ∧
    liq1FH1.capital = 0 ∧ liq1FH1.totalLockedMm = 1_150_000 ∧
    liq1FL1.lockedMm = 900_000 ∧ liq1FL1.cachedMm = 1_000_000 ∧ liq1FL1.cachedIm = 2_000_000 ∧
    (legAt liq1Pfl2LegAcct.data 1).active = 1 ∧ (legAt liq1Pfl2LegAcct.data 1).side = SIDE_LONG ∧
    (legAt liq1Pfl2LegAcct.data 1).market = liqMkt2K ∧
    (legAt liq1Pfl2LegAcct.data 1).rawBasis = 500_000 ∧
    (legAt liq1Pfl2LegAcct.data 1).entryK = K_ZERO ∧
    (legAt liq1Pfl2LegAcct.data 1).cachedMm = 250_000 ∧
    (legAt liq1Pfl2LegAcct.data 1).cachedIm = 500_000 ∧
    (legAt liq1Pfl2LegAcct.data 1).lastRefreshSlot = 2 ∧
    (legAt liq1Pfl2LegAcct.data 2).active = 0 ∧ (legAt liq1Pfl2LegAcct.data 3).active = 0 ∧
    (legAt liq1Pfl2LegAcct.data 4).active = 0 ∧ (legAt liq1Pfl2LegAcct.data 5).active = 0 ∧
    (legAt liq1Pfl2LegAcct.data 6).active = 0 ∧ (legAt liq1Pfl2LegAcct.data 7).active = 0 := by
  decide +kernel

def liq1CapH0 : PortfolioHeader := PortfolioHeader.readBytes liq1CapPflAcct.data
def liq1CapL0 : Leg := legAt liq1CapPflAcct.data 0
def liq1CapH1 : PortfolioHeader := refHdr liq1CapH0 liq1CapL0 liq1M0
def liq1CapL1 : Leg := refLeg liq1CapH0 liq1CapL0 liq1M0 2

theorem liq1Cap_sf0 : SyncFits liq1CapL0 liq1M0 liq1CapH0 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1Cap_sf3 :
    SyncFits (debitLeg ({ liq1CapL1 with lockedMm := 0 } : Leg) 2_000_000) liq1M1
      ({ liq1CapH1 with totalLockedMm := 0 } : PortfolioHeader) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1Cap_props :
    liq1CapPflAcct.data.size = PflOff.size.toNat ∧
    liq1CapH0.magic = MAGIC_PORTFOLIO ∧ liq1CapH0.dex = liqDexK ∧
    liq1CapL0.active = 1 ∧ liq1CapL0.side = SIDE_LONG ∧ liq1CapL0.marketId = 0 ∧
    liq1CapL0.market = liqMktK ∧ liq1CapL0.rawBasis = 2_000_000 ∧
    liq1CapL0.entryK = K_ZERO ∧ liq1CapL0.posPnl = 0 ∧
    liq1CapH1.capital = 0 ∧ liq1CapH1.totalLockedMm = 100_000 ∧
    liq1CapL1.lockedMm = 100_000 ∧ liq1CapL1.cachedMm = 1_000_000 ∧ liq1CapL1.cachedIm = 2_000_000 ∧
    (legAt liq1CapPflAcct.data 1).active = 0 ∧ (legAt liq1CapPflAcct.data 2).active = 0 ∧
    (legAt liq1CapPflAcct.data 3).active = 0 ∧ (legAt liq1CapPflAcct.data 4).active = 0 ∧
    (legAt liq1CapPflAcct.data 5).active = 0 ∧ (legAt liq1CapPflAcct.data 6).active = 0 ∧
    (legAt liq1CapPflAcct.data 7).active = 0 ∧
    liq1VaultAcct.splAmount = 5_900_000 ∧ (100_000 : UInt64) ≤ liq1VaultAcct.splAmount ∧
    liq0DestAcct.splAmount = 0 ∧ liq0DestAcct.splAmount.toNat + 100_000 < 2 ^ 64 := by
  decide +kernel

def liq1HTEq0 : PortfolioHeader := PortfolioHeader.readBytes liq1TakEqPflAcct.data
def liq1HTEq1 : PortfolioHeader := refHdr liq1HTEq0 liq1LT1 liq1M0
def liq1HTEq2 : PortfolioHeader := refHdr liq1HTEq1 (liq1LT3 2_000_000) liq1M1
def liq1LTEq4 : Leg := refLeg liq1HTEq1 (liq1LT3 2_000_000) liq1M1 2

theorem liq1Eq_sf1 : SyncFits liq1LT1 liq1M0 liq1HTEq0 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1Eq_sf2 : SyncFits (liq1LT3 2_000_000) liq1M1 liq1HTEq1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

theorem liq1Eq_props :
    liq1TakEqPflAcct.data.size = PflOff.size.toNat ∧
    liq1HTEq0.magic = MAGIC_PORTFOLIO ∧ liq1HTEq0.dex = liqDexK ∧ liq1HTEq0.owner = liqTakOwnK ∧
    (legAt liq1TakEqPflAcct.data 0).active = 0 ∧ (legAt liq1TakEqPflAcct.data 1).active = 0 ∧
    (legAt liq1TakEqPflAcct.data 2).active = 0 ∧ (legAt liq1TakEqPflAcct.data 3).active = 0 ∧
    (legAt liq1TakEqPflAcct.data 4).active = 0 ∧ (legAt liq1TakEqPflAcct.data 5).active = 0 ∧
    (legAt liq1TakEqPflAcct.data 6).active = 0 ∧ (legAt liq1TakEqPflAcct.data 7).active = 0 ∧
    liq1HTEq2.capital = 1_000_000 ∧ liq1HTEq2.totalLockedMm = 1_000_000 ∧
    liq1HTEq2.totalIm = 2_000_000 ∧
    liq1LTEq4.active = 1 ∧ liq1LTEq4.side = SIDE_LONG ∧ liq1LTEq4.market = liqMktK ∧
    liq1LTEq4.rawBasis = 2_000_000 ∧ liq1LTEq4.entryK = K_ZERO ∧
    liq1LTEq4.cachedMm = 1_000_000 ∧ liq1LTEq4.cachedIm = 2_000_000 ∧
    liq1LTEq4.lockedMm = 1_000_000 ∧ liq1LTEq4.lastRefreshSlot = 2 ∧
    liq1LTEq4.bankruptMark = 0 := by
  decide +kernel

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
