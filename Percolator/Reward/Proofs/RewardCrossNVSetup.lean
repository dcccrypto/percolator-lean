import Percolator.Reward.CrossAudit
import Percolator.Reward.Abi.Reward
import Percolator.Core.Abi.BufferAndIns
import Percolator.Verify.TypedChainComposition

/-!
# Percolator.Reward.Proofs.RewardCrossNVSetup

Concrete Core + Reward fixture chain (`crossChain`) for `FeeFundedStartEpochViaCoreNV`:
- `rolloverQuote = 0`, `quoteVault.splAmount = 0`, `mkt.rewardAccrued = 40_000 > 0`.
- `RewardLedger crossChain rewPid rewCfgKey []`, `dexSolvent (Dex.readBytes crossDex0.data)`,
  `FeeFundedStartPreReady`, `LocalTxSetup`, `RewardLive`, `VaultLive`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Core.Abi Percolator.Verify.TypedChainComposition

/-- Concrete `RewardConfig` pointing to Core (`abiVaultPid`, `abiDexKey`, `abiWMktKey`,
    `abiWMintKey`), with `rolloverQuote = 0`, `activeQuote = 0`, `minBatchQuote = 1_000`,
    `reserveRateE6 = 1_000_000` (`MAX_RATE_E6`), `marketId = 0`. -/
def crossCfg0 : ChainAcct :=
  ⟨rewCfgKey, rewPid, 1_000, ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [rewBump, 0, 6, 6] ++
    pubkeyToBytes abiVaultPid ++ pubkeyToBytes abiDexKey ++ pubkeyToBytes abiWMktKey ++
    pubkeyToBytes abiWMintKey ++ pubkeyToBytes rewQuoteVaultKey ++
    pubkeyToBytes rewTargetMintKey ++ pubkeyToBytes rewTargetEscrowKey ++
    pubkeyToBytes splTokenProgId ++ pubkeyToBytes Pubkey.zero ++
    pubkeyToBytes Pubkey.zero ++ u64ToLeBytes 100 ++ u64ToLeBytes 1_000 ++
    u64ToLeBytes 1_000_000 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++
    u64ToLeBytes 0 ++ u64ToLeBytes 0 ++
    u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0⟩⟩, false⟩

/-- Fresh zero-initialized `EpochState` account (`112` bytes, `epMagic = 0`). -/
def crossEp0 : ChainAcct :=
  ⟨rewEpochKey, rewPid, 1_000, ⟨⟨List.replicate 112 0⟩⟩, false⟩

/-- Concrete solvent Core `Dex` (`vaultBalance = 1_000_000`, `totalRewards = 200_000`). -/
abbrev crossDex0 : ChainAcct := bufInsDexAcct

/-- Concrete active Core `Market` with `rewardAccrued = 40_000` and `rewardRecipient = rewAuthKey`. -/
def crossMkt0 : ChainAcct :=
  mkBufInsMktAcct STATUS_ACTIVE 200_000 40_000 200_000 abiWOwnerKey rewAuthKey abiWOwnerKey

/-- Concrete SPL quote vault owned by `rewAuthKey` starting at `0` balance. -/
def crossQv0 : ChainAcct :=
  mkSplTokAcct rewQuoteVaultKey abiWMintKey rewAuthKey 0

/-- Concrete SPL DEX vault (`abiVaultKey`, `1_000_000` tokens). -/
abbrev crossDv0 : ChainAcct := openVaultAcct

/-- Concrete SPL quote mint (`abiWMintKey`, decimals `6`). -/
abbrev crossMint0 : ChainAcct := abiMintAcct

abbrev crossStartMetas : List TxAccMeta :=
  startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey abiWMintKey
    abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid

abbrev crossCoreMetas : List TxAccMeta :=
  claimRewardMetas abiDexKey abiWMktKey rewAuthKey abiWMintKey abiVaultKey rewQuoteVaultKey

/-- Concrete Core + Reward chain at slot `50`. -/
def crossChain : Chain :=
  WitnessAuto.mkChain 50 [crossCfg0, crossEp0, crossDex0, crossMkt0, crossMint0, crossDv0, crossQv0]

theorem cross_lookups :
    crossChain.accts rewCfgKey = some crossCfg0 ∧
    crossChain.accts rewEpochKey = some crossEp0 ∧
    crossChain.accts abiDexKey = some crossDex0 ∧
    crossChain.accts abiWMktKey = some crossMkt0 ∧
    crossChain.accts abiWMintKey = some crossMint0 ∧
    crossChain.accts abiVaultKey = some crossDv0 ∧
    crossChain.accts rewQuoteVaultKey = some crossQv0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cross_pda_ready : RewPdaReady rewCfgKey rewAuthKey rewPid rewBump := by
  have h := createProgramAddress_isValidPda (pda3SeedsBytes TAG_REW_AUTH rewCfgKey rewBump)
    rewPid rewAuthKey (by decide +kernel) (by decide +kernel)
  refine ⟨?_, h.2⟩
  unfold expectedRewAuthPda
  have h1 : pdaDerive (pda3SeedsBytes TAG_REW_AUTH rewCfgKey rewBump) (pubkeyToBytes rewPid) =
      pubkeyToBytes rewAuthKey := h.1
  unfold pdaDerive pda3SeedsBytes at h1
  rw [h1, bytesToPubkey_pubkeyToBytes]

structure CrossDataProps : Prop where
  cfgSz      : crossCfg0.data.size = RewOff.size.toNat
  epSz       : crossEp0.data.size = EpochOff.size.toNat
  dexSz      : crossDex0.data.size = Dex.size.toNat
  mktSz      : crossMkt0.data.size = Market.size.toNat
  mintSz     : crossMint0.data.size = 82
  dvSz       : crossDv0.data.size = 165
  qvSz       : crossQv0.data.size = 165
  cfgMag     : rewMagic crossCfg0.data = MAGIC_REWARD
  cfgBump    : rewPdaBump crossCfg0.data = rewBump
  cfgBm      : rewBurnMode crossCfg0.data = 0
  cfgPerc    : rewPercProg crossCfg0.data = abiVaultPid
  cfgDex     : rewDex crossCfg0.data = abiDexKey
  cfgMkt     : rewMarket crossCfg0.data = abiWMktKey
  cfgQMint   : rewQuoteMint crossCfg0.data = abiWMintKey
  cfgQV      : rewQuoteVault crossCfg0.data = rewQuoteVaultKey
  cfgTE      : rewTargetEscrow crossCfg0.data = rewTargetEscrowKey
  cfgMktId   : rewMarketId crossCfg0.data = 0
  cfgAct     : rewActiveQuote crossCfg0.data = 0
  cfgRoll    : rewRolloverQuote crossCfg0.data = 0
  cfgPend    : rewPendingClaims crossCfg0.data = 0
  cfgMinB    : rewMinBatch crossCfg0.data = 1_000
  cfgRate    : rewReserveRate crossCfg0.data = 1_000_000
  cfgEpId    : rewActiveEpochId crossCfg0.data = 0
  cfgEpSlots : rewEpochSlots crossCfg0.data = 100
  epMag      : epMagic crossEp0.data = 0
  dexMag     : (Dex.readBytes crossDex0.data).magic = MAGIC_DEX
  dexQMint   : (Dex.readBytes crossDex0.data).quoteMint = abiWMintKey
  dexVPda    : (Dex.readBytes crossDex0.data).vaultPda = abiVaultKey
  dexVBal    : (Dex.readBytes crossDex0.data).vaultBalance = 1_000_000
  dexTotCap  : (Dex.readBytes crossDex0.data).totalCapital = 400_000
  dexTotIns  : (Dex.readBytes crossDex0.data).totalInsurance = 200_000
  dexTotRew  : (Dex.readBytes crossDex0.data).totalRewards = 200_000
  dexTotBuf  : (Dex.readBytes crossDex0.data).totalBuffer = 200_000
  dexDec     : (Dex.readBytes crossDex0.data).decimals = 6
  dexBump    : (Dex.readBytes crossDex0.data).vaultBump = 255
  mktMag     : (Market.readBytes crossMkt0.data).magic = MAGIC_MARKET
  mktDex     : (Market.readBytes crossMkt0.data).dex = abiDexKey
  mktId      : (Market.readBytes crossMkt0.data).marketId = 0
  mktStat    : (Market.readBytes crossMkt0.data).status = STATUS_ACTIVE
  mktRew     : (Market.readBytes crossMkt0.data).rewardAccrued = 40_000
  mktRec     : (Market.readBytes crossMkt0.data).rewardRecipient = rewAuthKey
  qvAuth     : byteArrayReadPubkey crossQv0.data 32 = rewAuthKey
  qvSpl      : crossQv0.splAmount = 0
  dvSpl      : crossDv0.splAmount = 1_000_000
  solvent    : dexSolvent (Dex.readBytes crossDex0.data)

theorem cross_data_props : CrossDataProps :=
  { cfgSz      := by decide +kernel
    epSz       := by decide +kernel
    dexSz      := by decide +kernel
    mktSz      := by decide +kernel
    mintSz     := by decide +kernel
    dvSz       := by decide +kernel
    qvSz       := by decide +kernel
    cfgMag     := by decide +kernel
    cfgBump    := by decide +kernel
    cfgBm      := by decide +kernel
    cfgPerc    := by decide +kernel
    cfgDex     := by decide +kernel
    cfgMkt     := by decide +kernel
    cfgQMint   := by decide +kernel
    cfgQV      := by decide +kernel
    cfgTE      := by decide +kernel
    cfgMktId   := by decide +kernel
    cfgAct     := by decide +kernel
    cfgRoll    := by decide +kernel
    cfgPend    := by decide +kernel
    cfgMinB    := by decide +kernel
    cfgRate    := by decide +kernel
    cfgEpId    := by decide +kernel
    cfgEpSlots := by decide +kernel
    epMag      := by decide +kernel
    dexMag     := by decide +kernel
    dexQMint   := by decide +kernel
    dexVPda    := by decide +kernel
    dexVBal    := by decide +kernel
    dexTotCap  := by decide +kernel
    dexTotIns  := by decide +kernel
    dexTotRew  := by decide +kernel
    dexTotBuf  := by decide +kernel
    dexDec     := by decide +kernel
    dexBump    := by decide +kernel
    mktMag     := by decide +kernel
    mktDex     := by decide +kernel
    mktId      := by decide +kernel
    mktStat    := by decide +kernel
    mktRew     := by decide +kernel
    mktRec     := by decide +kernel
    qvAuth     := by decide +kernel
    qvSpl      := by decide +kernel
    dvSpl      := by decide +kernel
    solvent    := by
      unfold dexSolvent
      decide +kernel }

theorem cross_start_localSetup :
    LocalTxSetup crossChain crossStartMetas [] startEpochIx rewPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem cross_core_localSetup :
    LocalTxSetup crossChain crossCoreMetas [rewAuthKey] (claimRewardIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem cross_rewardLive : RewardLive crossChain crossStartMetas := by
  intro k _ a ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem cross_vaultLive : VaultLive crossChain crossCoreMetas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : crossDv0.splIsNative = 0) hNat
    · exact absurd (by decide +kernel : crossQv0.splIsNative = 0) hNat

theorem cross_preReady :
    FeeFundedStartPreReady crossChain rewPid abiVaultPid rewCfgKey rewEpochKey abiDexKey
      abiWMktKey rewAuthKey abiWMintKey abiVaultKey rewQuoteVaultKey
      crossCfg0 crossEp0 crossDex0 crossMkt0 crossDv0 crossQv0 := by
  have hL := cross_lookups
  have hP := cross_data_props
  have hMintOr : crossChain.acctOrEmpty abiWMintKey = crossMint0 := by
    simp [Chain.acctOrEmpty, hL.2.2.2.2.1]
  refine ⟨by decide, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2,
    rfl, hP.cfgSz, hP.cfgMag, hP.cfgPerc, hP.cfgDex, hP.cfgMkt, hP.cfgQMint, hP.cfgQV,
    hP.cfgMktId.trans hP.mktId.symm, hP.cfgAct,
    by
      rw [hP.cfgMinB]
      decide,
    by
      rw [hP.cfgRate]
      decide,
    by
      rw [hP.cfgRate]
      decide,
    by
      rw [hP.cfgEpId]
      decide,
    by
      have hSlot : crossChain.slot = 50 := rfl
      rw [hSlot, hP.cfgEpSlots]
      decide,
    rfl, hP.epSz, hP.epMag, rfl, hP.dexSz, rfl, rfl, hP.mktSz, rfl,
    hP.mktMag, hP.mktDex, hP.mktRec, hP.mktStat,
    by
      rw [hP.mktRew]
      decide,
    by
      rw [hMintOr]
      rfl,
    by
      rw [hMintOr]
      exact hP.mintSz,
    rfl, hP.dvSz, rfl, rfl, hP.qvSz, rfl, hP.qvAuth,
    by
      rw [hP.qvSpl, hP.mktRew]
      decide,
    by
      rw [hP.cfgRoll, hP.mktRew]
      decide,
    by
      rw [hP.cfgMinB, hP.cfgRoll, hP.mktRew]
      decide,
    by
      rw [hP.cfgBump]
      exact cross_pda_ready⟩

theorem cross_ledger0 : RewardLedger crossChain rewPid rewCfgKey [] := by
  have hL := cross_lookups
  have hP := cross_data_props
  refine ⟨crossCfg0, hL.1, rfl, hP.cfgSz, hP.cfgMag,
    by
      rw [hP.cfgBm]
      decide,
    by
      rw [hP.cfgMinB]
      decide,
    by
      rw [hP.cfgRate]
      decide,
    by
      rw [hP.cfgRate]
      decide,
    by
      rw [hP.cfgQV, hP.cfgTE]
      decide,
    by
      rw [hP.cfgAct, hP.cfgRoll, hP.cfgPend]
      exact Nat.zero_le _,
    List.nodup_nil, by simp, by simp, (fun _ h => by cases h), (fun _ h => by cases h),
    fun hPos => by
      rw [hP.cfgAct] at hPos
      exact absurd hPos (by decide),
    by simp, ?_⟩
  intro k r0 hLk _ hSz _ _
  have hMem := List.mem_of_find?_eq_some hLk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd hSz (by decide +kernel)

theorem cross_splFacts :
    SplTransferFacts crossDv0 crossMint0 crossQv0 abiWMintKey abiVaultKey 40_000 6 := by
  constructor
  all_goals decide +kernel

end Percolator.Reward.Proofs
