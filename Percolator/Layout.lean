/-
  Percolator.Layout
  Shared constants, pinned canonical SPL Token Program ID, error codes, and exact
  zero-copy byte layouts for `percolator-lean` v2 (Realizable Shared Cross-Margin
  with Provable Per-Market Risk Isolation).

  Single unified codebase: zero engine/program separation.
-/
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedProgram

namespace Percolator

/-! ### Protocol Scales & Hard Bounds -/

def POS_SCALE        : UInt64 := 1_000_000          -- 10^6 (size & price fixed-point scale)
def ADL_ONE          : UInt64 := 1_000_000_000      -- 10^9 (derived side ADL index scale)
/-- Minimum live derived ADL index (0.1% remaining scale ⇒ `rawSide ≤ 1000 · oiSide` on every live side;
    matches `MAX_RAW = 1000 · MAX_OI`). Wipeouts deeper than this snap the dust OI to 0. -/
def ADL_MIN          : UInt64 := 1_000_000          -- 10^6 (99.9% ADL wipeout floor)
/-- Extra 4 decimal digits in `kLong`/`kShort` accumulators: cuts post-ADL reduced-side
    rounding bleed by 10,000× while preserving ~42 yr of max-cap funding room at $100k BTC
    (~4.2 yr at $1M `MAX_PRICE`). -/
def K_SCALE          : UInt64 := 10_000             -- 10^4 (extra precision digits in kLong/kShort)
def BPS_DEN          : UInt64 := 10_000             -- basis points denominator
def K_ZERO           : UInt64 := 0x4000000000000000 -- 2^62 unbiased zero for cumulative K_side
def MAX_PRICE        : UInt64 := 1_000_000_000_000      -- $1,000,000 at E6
def MAX_OI           : UInt64 := 10_000_000_000_000     -- 10,000,000 units at E6
def MAX_MKT_NOTIONAL : UInt64 := 100_000_000_000_000_000 -- $100B notional cap per market (`8 * 10^17 << 2^64`)
def MAX_RAW          : UInt64 := 10_000_000_000_000_000 -- 1000x MAX_OI post-ADL rawBasis cap
def MIN_EXIT_WINDOW  : UInt64 := 10                 -- minimum wind-down exit window (slots)
def MAX_EXIT_WINDOW  : UInt64 := 216_000            -- maximum wind-down exit window (~24h at 400ms/slot)
def MAX_STALENESS    : UInt64 := 9_000              -- maximum oracle staleness (~1h at 400ms/slot)
def MAX_LEGS         : UInt64 := 8                  -- max cross-margin legs per Portfolio
def SLOTS_PER_8H          : UInt64 := 72_000        -- 8 hours at 400ms/slot (Percolator funding normalization window)
def FUND_DEN_K            : UInt64 := 7_200_000     -- `POS_SCALE * SLOTS_PER_8H / K_SCALE`: funding is counted in K units (1/10,000 price atom)
def PREM_ZERO             : UInt64 := 0x4000000000000000 -- 2^62 biased zero for signed E6 perp premium (100 = 1 bps = 0.01%)
def MAX_FUND_8H_BPS       : UInt64 := 1_000         -- hard cap on maxFunding8hBps (±10% per 8h)
def MAX_FUND_DEADBAND_E6  : UInt64 := 50_000        -- hard cap on deadbandE6 (±5%)
def MAX_PREM_WEIGHT_E6    : UInt64 := 250_000       -- max 25% EWMA weight per single trade (anti-manipulation)

/-! ### Pinned Canonical SPL Token Program ID (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`) -/

def SPL_TOK_W0 : UInt64 := 0x93A165D7E1F6DD06
def SPL_TOK_W1 : UInt64 := 0xAC79EBCE46E1CBD9
def SPL_TOK_W2 : UInt64 := 0x91375B5FED85B41C
def SPL_TOK_W3 : UInt64 := 0xA900FF7E85F58C3A

/-! ### Account Type Magics (4-byte little-endian ASCII) -/

def MAGIC_DEX        : UInt32 := 0x58454450         -- "PDEX"
def MAGIC_MARKET     : UInt32 := 0x50544B4D         -- "MKTP"
def MAGIC_PORTFOLIO  : UInt32 := 0x4F4C4650         -- "PFLO"
def MAGIC_CLOSED     : UInt32 := 0x44454144         -- "DEAD" (permanent tombstone; blocks same-tx revival!)
def MAGIC_MRET       : UInt32 := 0x5445524D         -- "MRET" (CPI-Out external PropAMM return header)

/-! ### PDA Seed Tag (4-byte little-endian ASCII: "dvlt") -/

def TAG_DEX_VAULT    : UInt32 := 0x746C7664         -- "dvlt"

/-! ### Market Lifecycle Statuses -/

def STATUS_ACTIVE     : UInt8 := 0
def STATUS_WINDDOWN   : UInt8 := 1
def STATUS_RESOLVED   : UInt8 := 2
def STATUS_TOMBSTONED : UInt8 := 3

/-! ### Position Sides -/

def SIDE_FLAT  : UInt8 := 0
def SIDE_LONG  : UInt8 := 1
def SIDE_SHORT : UInt8 := 2

/-! ### Program Error Codes (custom >= 100) -/

namespace PErr
  def invalidMagic       : UInt64 := 100
  def invalidStatus      : UInt64 := 101
  def unauthorized       : UInt64 := 102
  def invalidParams      : UInt64 := 103
  def oracleClamp        : UInt64 := 104
  def oracleNotStale     : UInt64 := 105
  def oracleStale        : UInt64 := 106
  def insufficientMargin : UInt64 := 107
  def insufficientFunds  : UInt64 := 108
  def aliasedAccounts    : UInt64 := 109
  def marketMismatch     : UInt64 := 110
  def ownerMismatch      : UInt64 := 111
  def mintMismatch       : UInt64 := 112
  def vaultMismatch      : UInt64 := 113
  def oiLimitExceeded    : UInt64 := 114
  def adlHaircutActive   : UInt64 := 115
  def positionHealthy    : UInt64 := 116
  def exitWindowActive   : UInt64 := 117
  def nonzeroOi          : UInt64 := 118
  def nonzeroState       : UInt64 := 119
  def invalidTokenProg   : UInt64 := 120
  def invalidSide        : UInt64 := 121
  def stalePortfolioLeg  : UInt64 := 122
  def invalidInstruction : UInt64 := 123
  def portfolioFull      : UInt64 := 124
  def legNotFound        : UInt64 := 125
  def oracleSameSlot     : UInt64 := 126
  def dexMismatch        : UInt64 := 127
  def invalidVaultState  : UInt64 := 128
  def invalidSysProg       : UInt64 := 129
  def execPriceClamp       : UInt64 := 130
  def invalidMatcher       : UInt64 := 131
end PErr

/-! ### Typed Zero-Copy Struct Layouts (`svm_struct` with Exact `@ off` ABI) -/

/-- Global DEX state (`136` bytes — 5-bucket conservation `C + I + R + F + B = V`). -/
svm_struct Dex where
  magic           : u32    @ 0
  version         : u8     @ 4
  vaultBump       : u8     @ 5
  decimals        : u8     @ 6
  allowFreeze     : u8     @ 7
  quoteMint       : pubkey @ 8
  vaultPda        : pubkey @ 40
  nextMarketId    : u64    @ 72
  nextPortfolioId : u64    @ 80
  vaultBalance    : u64    @ 88
  totalCapital    : u64    @ 96
  totalInsurance  : u64    @ 104
  totalResidual   : u64    @ 112
  totalRewards    : u64    @ 120
  totalBuffer     : u64    @ 128

/-- Per-market isolated risk, buffer, funding, fronting & reward domain (`464` bytes;
    preserves reserved zero holes at byte `5` and bytes `120..128`). -/
svm_struct Market where
  magic           : u32    @ 0
  status          : u8     @ 4
  maxFrontBps     : u16    @ 6
  marketId        : u64    @ 8
  dex             : pubkey @ 16
  oracleAuth      : pubkey @ 48
  markPrice       : u64    @ 80
  lastOracleSlot  : u64    @ 88
  windDownSlot    : u64    @ 96
  exitWindow      : u64    @ 104
  maxStaleness    : u64    @ 112
  imBps           : u64    @ 128
  mmBps           : u64    @ 136
  liqFeeBps       : u64    @ 144
  tradeFeeBps     : u64    @ 152
  maxMoveBps      : u64    @ 160
  maxOi           : u64    @ 168
  realizedPool    : u64    @ 176
  insurance       : u64    @ 184
  totalPosPnl     : u64    @ 192
  totalInsShares  : u64    @ 200
  oiLong          : u64    @ 208
  oiShort         : u64    @ 216
  rawBasisLong    : u64    @ 224
  rawBasisShort   : u64    @ 232
  adlLong         : u64    @ 240
  adlShort        : u64    @ 248
  kLong           : u64    @ 256
  kShort          : u64    @ 264
  resolvedNum     : u64    @ 272
  resolvedDen     : u64    @ 280
  activeLegs      : u64    @ 288
  minMm           : u64    @ 296
  rewardAccrued   : u64    @ 304
  rewardRecipient : pubkey @ 312
  fundingCfg      : u64    @ 344
  premiumEwma     : u64    @ 352
  insFronted      : u64    @ 360
  insuranceAuth   : pubkey @ 368
  buffer          : u64    @ 400
  bufferAuth      : pubkey @ 408
  cumFronted      : u64    @ 440
  cumRepaid       : u64    @ 448
  cumBadDebtPaid  : u64    @ 456

/-- Portfolio account header (`144` bytes; preserves reserved zero padding at bytes `5..8`). -/
svm_struct PortfolioHeader where
  magic         : u32    @ 0
  legCount      : u8     @ 4
  portfolioId   : u64    @ 8
  totalLockedMm : u64    @ 16
  dex           : pubkey @ 24
  owner         : pubkey @ 56
  capital       : u64    @ 88
  totalMm       : u64    @ 96
  totalIm       : u64    @ 104
  matcherCtx    : pubkey @ 112

/-- Per-market portfolio leg slot (`104` bytes; preserves reserved zero padding at bytes `4..8`). -/
svm_struct Leg where
  active          : u8     @ 0
  side            : u8     @ 1
  bankruptMark    : u8     @ 2
  postOracle      : u8     @ 3
  marketId        : u64    @ 8
  market          : pubkey @ 16
  rawBasis        : u64    @ 48
  entryK          : u64    @ 56
  posPnl          : u64    @ 64
  cachedMm        : u64    @ 72
  cachedIm        : u64    @ 80
  lastRefreshSlot : u64    @ 88
  lockedMm        : u64    @ 96

/-- Combined `Portfolio` account layout: `144`-byte `PortfolioHeader` + `8 × 104`-byte `Leg` array (`976` bytes). -/
def portfolioLayout : LeanSVM.Verify.TypedStructArray PortfolioHeader Leg where
  hdr      := svm_codec PortfolioHeader
  elem     := svm_codec Leg
  stride   := Leg.size
  count    := MAX_LEGS
  hElemFit := by decide
  hTotNW   := by unfold MAX_LEGS; decide

/-- External SPL Token `Mint` header fields read by `InitDex` (`decimals @ 44`, `isInitialized @ 45`, `freezeAuthOpt @ 46`). -/
svm_struct SplMintHeader where
  decimals      : u8  @ 44
  isInitialized : u8  @ 45
  freezeAuthOpt : u32 @ 46

/-- External CPI-Out PropAMM matcher return header (`magic @ 0`, `status @ 4`, `seq @ 8`). -/
svm_struct MatcherRetHeader where
  magic  : u32 @ 0
  status : u32 @ 4
  seq    : u64 @ 8

/-! ### Exact Byte Offsets: `Dex` (136 bytes — 5-Bucket Conservation `C + I + R + F + B = V`, Zero DEX Admin!) -/

namespace DexOff
  abbrev size            : UInt64 := Dex.size
  abbrev magic           : UInt64 := Dex.magicOff           -- u32 ("PDEX")
  abbrev version         : UInt64 := Dex.versionOff         -- u8  (2)
  abbrev vaultBump       : UInt64 := Dex.vaultBumpOff       -- u8
  abbrev decimals        : UInt64 := Dex.decimalsOff        -- u8
  abbrev allowFreeze     : UInt64 := Dex.allowFreezeOff     -- u8  (0 = forbid freeze_authority; 1 = allow blessed issuer mint)
  abbrev quoteMint       : UInt64 := Dex.quoteMintOff       -- Pubkey (32)
  abbrev vaultPda        : UInt64 := Dex.vaultPdaOff        -- Pubkey (32)
  abbrev nextMarketId    : UInt64 := Dex.nextMarketIdOff    -- u64
  abbrev nextPortfolioId : UInt64 := Dex.nextPortfolioIdOff -- u64
  abbrev vaultBalance    : UInt64 := Dex.vaultBalanceOff    -- u64 (V)
  abbrev totalCapital    : UInt64 := Dex.totalCapitalOff    -- u64 (C_tot)
  abbrev totalInsurance  : UInt64 := Dex.totalInsuranceOff  -- u64 (I_tot)
  abbrev totalResidual   : UInt64 := Dex.totalResidualOff   -- u64 (R_tot)
  abbrev totalRewards    : UInt64 := Dex.totalRewardsOff    -- u64 (F_tot = Σ m.rewardAccrued; disjoint from C, I, R, B!)
  abbrev totalBuffer     : UInt64 := Dex.totalBufferOff     -- u64 (B_tot = Σ m.buffer; 5-bucket conservation C + I + R + F + B = V!)
end DexOff

/-! ### Exact Byte Offsets: `Market` (464 bytes — Per-Market Isolated Risk, Buffer, Funding, Fronting & Reward Domain) -/

namespace MktOff
  abbrev size            : UInt64 := Market.size
  abbrev magic           : UInt64 := Market.magicOff           -- u32 ("MKTP")
  abbrev status          : UInt64 := Market.statusOff          -- u8
  -- byte 5: reserved zero (`deficitMode` removed; replaced by per-market bad-debt buffer + immediate wind-down on empty buffer)
  abbrev maxFrontBps     : UInt64 := Market.maxFrontBpsOff     -- u16 (immutable birth cap 0..10000 on bounded I_m fronting; fits in bytes 6..7)
  abbrev marketId        : UInt64 := Market.marketIdOff        -- u64
  abbrev dex             : UInt64 := Market.dexOff             -- Pubkey (32)
  abbrev oracleAuth      : UInt64 := Market.oracleAuthOff      -- Pubkey (32)
  abbrev markPrice       : UInt64 := Market.markPriceOff       -- u64 (E6)
  abbrev lastOracleSlot  : UInt64 := Market.lastOracleSlotOff  -- u64
  abbrev windDownSlot    : UInt64 := Market.windDownSlotOff    -- u64
  abbrev exitWindow      : UInt64 := Market.exitWindowOff      -- u64
  abbrev maxStaleness    : UInt64 := Market.maxStalenessOff    -- u64
  -- bytes 120..128: reserved zero (`lastRampSlot` / `RAMP_FRONT_COOLDOWN` removed)
  abbrev imBps           : UInt64 := Market.imBpsOff           -- u64
  abbrev mmBps           : UInt64 := Market.mmBpsOff           -- u64
  abbrev liqFeeBps       : UInt64 := Market.liqFeeBpsOff       -- u64
  abbrev tradeFeeBps     : UInt64 := Market.tradeFeeBpsOff     -- u64
  abbrev maxMoveBps      : UInt64 := Market.maxMoveBpsOff      -- u64
  abbrev maxOi           : UInt64 := Market.maxOiOff           -- u64
  abbrev realizedPool    : UInt64 := Market.realizedPoolOff    -- u64 (R_m: isolated market-m loser backing!)
  abbrev insurance       : UInt64 := Market.insuranceOff       -- u64 (I_m: isolated market-m insurance!)
  abbrev totalPosPnl     : UInt64 := Market.totalPosPnlOff     -- u64 (P^+_m)
  abbrev totalInsShares  : UInt64 := Market.totalInsSharesOff  -- reserved zero; LP shares live in external InsuranceModule
  abbrev oiLong          : UInt64 := Market.oiLongOff          -- u64
  abbrev oiShort         : UInt64 := Market.oiShortOff         -- u64
  abbrev rawBasisLong    : UInt64 := Market.rawBasisLongOff    -- u64
  abbrev rawBasisShort   : UInt64 := Market.rawBasisShortOff   -- u64
  abbrev adlLong         : UInt64 := Market.adlLongOff         -- u64
  abbrev adlShort        : UInt64 := Market.adlShortOff        -- u64
  abbrev kLong           : UInt64 := Market.kLongOff           -- u64 (biased by K_ZERO)
  abbrev kShort          : UInt64 := Market.kShortOff          -- u64 (biased by K_ZERO)
  abbrev resolvedNum     : UInt64 := Market.resolvedNumOff     -- u64
  abbrev resolvedDen     : UInt64 := Market.resolvedDenOff     -- u64
  abbrev activeLegs      : UInt64 := Market.activeLegsOff      -- u64
  abbrev minMm           : UInt64 := Market.minMmOff           -- u64 (mandatory nonzero MM floor > 0; prevents dust griefing!)
  abbrev rewardAccrued   : UInt64 := Market.rewardAccruedOff   -- u64 (F_m: accrued quote collateral claimable ONLY by rewardRecipient; receives 100% of trade fees!)
  abbrev rewardRecipient : UInt64 := Market.rewardRecipientOff -- Pubkey (32B immutable reward-module authority PDA; non-zero required whenever tradeFeeBps > 0)
  abbrev fundingCfg      : UInt64 := Market.fundingCfgOff      -- u64 (immutable packed: baseIntE6:u16 | deadbandE6:u16<<16 | maxFund8hBps:u16<<32 | decaySlots:u16<<48; 0=off)
  abbrev premiumEwma     : UInt64 := Market.premiumEwmaOff     -- u64 (biased by PREM_ZERO: signed E6 perp-vs-spot premium EWMA, 100 = 1 bps)
  abbrev insFronted      : UInt64 := Market.insFrontedOff      -- u64 (current USDC fronted from I_m into winner pfl.capital, repaid senior before R_m)
  abbrev insuranceAuth   : UInt64 := Market.insuranceAuthOff   -- Pubkey (32B birth-frozen authority PDA/wallet allowed to withdraw unencumbered I_m; 0 = donate-only)
  abbrev buffer          : UInt64 := Market.bufferOff          -- u64 (B_m: isolated per-market bad-debt backstop cash)
  abbrev bufferAuth      : UInt64 := Market.bufferAuthOff      -- Pubkey (32B birth-frozen withdraw authority; 0 = donate-only, swept to rewardAccrued or insurance at ResolveMarket)
  abbrev cumFronted      : UInt64 := Market.cumFrontedOff      -- u64 (monotonic wrapping counter of USDC fronted from I_m)
  abbrev cumRepaid       : UInt64 := Market.cumRepaidOff       -- u64 (monotonic wrapping counter of USDC repaid to insFronted in creditMarketFromLoser)
  abbrev cumBadDebtPaid  : UInt64 := Market.cumBadDebtPaidOff  -- u64 (monotonic wrapping counter of USDC charged from buffer)
end MktOff

/-! ### Exact Byte Offsets: `Portfolio` (976 bytes = 144B header + 8 × 104B `Leg` slots) -/

namespace PflOff
  abbrev headerSize    : UInt64 := PortfolioHeader.size
  abbrev legStride     : UInt64 := Leg.size
  abbrev size          : UInt64 := 976  -- 144 + 8 * 104 (per-leg lockedMm firewall!)
  abbrev magic         : UInt64 := PortfolioHeader.magicOff         -- u32 ("PFLO")
  abbrev legCount      : UInt64 := PortfolioHeader.legCountOff      -- u8 (0..8)
  -- bytes 5..7: reserved zero padding (any portfolio can cross up to 8 permissionless markets sharing the DEX quoteMint!)
  abbrev portfolioId   : UInt64 := PortfolioHeader.portfolioIdOff   -- u64 (monotonic)
  abbrev totalLockedMm : UInt64 := PortfolioHeader.totalLockedMmOff -- u64 (sum of active legs' isolated `lockedMm`!)
  abbrev dex           : UInt64 := PortfolioHeader.dexOff           -- Pubkey (32)
  abbrev owner         : UInt64 := PortfolioHeader.ownerOff         -- Pubkey (32)
  abbrev capital       : UInt64 := PortfolioHeader.capitalOff       -- u64 (free shared cross-margin collateral: deposits + excess + realized PnL!)
  abbrev totalMm       : UInt64 := PortfolioHeader.totalMmOff       -- u64 (sum of active legs' cachedMm)
  abbrev totalIm       : UInt64 := PortfolioHeader.totalImOff       -- u64 (sum of active legs' cachedIm)
  abbrev matcherCtx    : UInt64 := PortfolioHeader.matcherCtxOff    -- Pubkey (32B optional CPI-Out PropAMM matcher context; 0 = disabled!)
end PflOff

namespace LegOff
  abbrev size            : UInt64 := Leg.size
  abbrev active          : UInt64 := Leg.activeOff          -- u8 (0=empty, 1=active)
  abbrev side            : UInt64 := Leg.sideOff            -- u8 (0=flat, 1=long, 2=short)
  abbrev bankruptMark    : UInt64 := Leg.bankruptMarkOff    -- u8 (1 iff `lastRefreshSlot` was stamped via permissionless bankrupt probe; blocks Withdraw/Trade, unblocks 2-bankrupt-leg Liquidate!)
  abbrev postOracle      : UInt64 := Leg.postOracleOff      -- u8 (1 iff `syncLegMargins` ran when `mkt.lastOracleSlot == curSlot`; blocks same-slot pre-oracle RefreshLeg staleness!)
  abbrev marketId        : UInt64 := Leg.marketIdOff        -- u64
  abbrev market          : UInt64 := Leg.marketOff          -- Pubkey (32)
  abbrev rawBasis        : UInt64 := Leg.rawBasisOff        -- u64
  abbrev entryK          : UInt64 := Leg.entryKOff          -- u64
  abbrev posPnl          : UInt64 := Leg.posPnlOff          -- u64 (unclaimed positive PnL on marketId's R_m)
  abbrev cachedMm        : UInt64 := Leg.cachedMmOff        -- u64 (latest MM requirement for this leg)
  abbrev cachedIm        : UInt64 := Leg.cachedImOff        -- u64 (latest IM requirement for this leg)
  abbrev lastRefreshSlot : UInt64 := Leg.lastRefreshSlotOff -- u64 (same-slot refresh witness!)
  abbrev lockedMm        : UInt64 := Leg.lockedMmOff        -- u64 (isolated per-leg MM backing; NEVER raidable by any other market!)
end LegOff

/-! ### Compile-Time Layout Bounds & Typed-Offset Equivalence Proofs -/

theorem dex_offsets_rfl :
    Dex.size = DexOff.size ∧ Dex.size = 136 ∧
    Dex.magicOff = DexOff.magic ∧ Dex.versionOff = DexOff.version ∧
    Dex.vaultBumpOff = DexOff.vaultBump ∧ Dex.decimalsOff = DexOff.decimals ∧
    Dex.allowFreezeOff = DexOff.allowFreeze ∧ Dex.quoteMintOff = DexOff.quoteMint ∧
    Dex.vaultPdaOff = DexOff.vaultPda ∧ Dex.nextMarketIdOff = DexOff.nextMarketId ∧
    Dex.nextPortfolioIdOff = DexOff.nextPortfolioId ∧ Dex.vaultBalanceOff = DexOff.vaultBalance ∧
    Dex.totalCapitalOff = DexOff.totalCapital ∧ Dex.totalInsuranceOff = DexOff.totalInsurance ∧
    Dex.totalResidualOff = DexOff.totalResidual ∧ Dex.totalRewardsOff = DexOff.totalRewards ∧
    Dex.totalBufferOff = DexOff.totalBuffer := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem market_offsets_rfl :
    Market.size = MktOff.size ∧ Market.size = 464 ∧
    Market.magicOff = MktOff.magic ∧ Market.statusOff = MktOff.status ∧
    Market.maxFrontBpsOff = MktOff.maxFrontBps ∧ Market.marketIdOff = MktOff.marketId ∧
    Market.dexOff = MktOff.dex ∧ Market.oracleAuthOff = MktOff.oracleAuth ∧
    Market.markPriceOff = MktOff.markPrice ∧ Market.lastOracleSlotOff = MktOff.lastOracleSlot ∧
    Market.windDownSlotOff = MktOff.windDownSlot ∧ Market.exitWindowOff = MktOff.exitWindow ∧
    Market.maxStalenessOff = MktOff.maxStaleness ∧ Market.imBpsOff = MktOff.imBps ∧
    Market.mmBpsOff = MktOff.mmBps ∧ Market.liqFeeBpsOff = MktOff.liqFeeBps ∧
    Market.tradeFeeBpsOff = MktOff.tradeFeeBps ∧ Market.maxMoveBpsOff = MktOff.maxMoveBps ∧
    Market.maxOiOff = MktOff.maxOi ∧ Market.realizedPoolOff = MktOff.realizedPool ∧
    Market.insuranceOff = MktOff.insurance ∧ Market.totalPosPnlOff = MktOff.totalPosPnl ∧
    Market.totalInsSharesOff = MktOff.totalInsShares ∧ Market.oiLongOff = MktOff.oiLong ∧
    Market.oiShortOff = MktOff.oiShort ∧ Market.rawBasisLongOff = MktOff.rawBasisLong ∧
    Market.rawBasisShortOff = MktOff.rawBasisShort ∧ Market.adlLongOff = MktOff.adlLong ∧
    Market.adlShortOff = MktOff.adlShort ∧ Market.kLongOff = MktOff.kLong ∧
    Market.kShortOff = MktOff.kShort ∧ Market.resolvedNumOff = MktOff.resolvedNum ∧
    Market.resolvedDenOff = MktOff.resolvedDen ∧ Market.activeLegsOff = MktOff.activeLegs ∧
    Market.minMmOff = MktOff.minMm ∧ Market.rewardAccruedOff = MktOff.rewardAccrued ∧
    Market.rewardRecipientOff = MktOff.rewardRecipient ∧ Market.fundingCfgOff = MktOff.fundingCfg ∧
    Market.premiumEwmaOff = MktOff.premiumEwma ∧ Market.insFrontedOff = MktOff.insFronted ∧
    Market.insuranceAuthOff = MktOff.insuranceAuth ∧ Market.bufferOff = MktOff.buffer ∧
    Market.bufferAuthOff = MktOff.bufferAuth ∧ Market.cumFrontedOff = MktOff.cumFronted ∧
    Market.cumRepaidOff = MktOff.cumRepaid ∧ Market.cumBadDebtPaidOff = MktOff.cumBadDebtPaid := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem portfolio_offsets_rfl :
    PortfolioHeader.size = PflOff.headerSize ∧ PortfolioHeader.size = 144 ∧
    PortfolioHeader.magicOff = PflOff.magic ∧ PortfolioHeader.legCountOff = PflOff.legCount ∧
    PortfolioHeader.portfolioIdOff = PflOff.portfolioId ∧
    PortfolioHeader.totalLockedMmOff = PflOff.totalLockedMm ∧
    PortfolioHeader.dexOff = PflOff.dex ∧ PortfolioHeader.ownerOff = PflOff.owner ∧
    PortfolioHeader.capitalOff = PflOff.capital ∧ PortfolioHeader.totalMmOff = PflOff.totalMm ∧
    PortfolioHeader.totalImOff = PflOff.totalIm ∧ PortfolioHeader.matcherCtxOff = PflOff.matcherCtx ∧
    Leg.size = LegOff.size ∧ Leg.size = PflOff.legStride ∧ Leg.size = 104 ∧
    Leg.activeOff = LegOff.active ∧ Leg.sideOff = LegOff.side ∧
    Leg.bankruptMarkOff = LegOff.bankruptMark ∧ Leg.postOracleOff = LegOff.postOracle ∧
    Leg.marketIdOff = LegOff.marketId ∧ Leg.marketOff = LegOff.market ∧
    Leg.rawBasisOff = LegOff.rawBasis ∧ Leg.entryKOff = LegOff.entryK ∧
    Leg.posPnlOff = LegOff.posPnl ∧ Leg.cachedMmOff = LegOff.cachedMm ∧
    Leg.cachedImOff = LegOff.cachedIm ∧ Leg.lastRefreshSlotOff = LegOff.lastRefreshSlot ∧
    Leg.lockedMmOff = LegOff.lockedMm := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem portfolioLayout_totalSize : portfolioLayout.totalSize = PflOff.size := by
  unfold portfolioLayout LeanSVM.Verify.TypedStructArray.totalSize MAX_LEGS
  decide

theorem layout_sizes_valid :
    DexOff.totalRewards + 8 ≤ DexOff.totalBuffer ∧
    DexOff.totalBuffer + 8 ≤ DexOff.size ∧ DexOff.size % 8 == 0 ∧
    MktOff.maxFrontBps + 2 ≤ MktOff.marketId ∧
    MktOff.insFronted + 8 ≤ MktOff.insuranceAuth ∧
    MktOff.insuranceAuth + 32 ≤ MktOff.buffer ∧
    MktOff.buffer + 8 ≤ MktOff.bufferAuth ∧
    MktOff.bufferAuth + 32 ≤ MktOff.cumFronted ∧
    MktOff.cumFronted + 8 ≤ MktOff.cumRepaid ∧
    MktOff.cumRepaid + 8 ≤ MktOff.cumBadDebtPaid ∧
    MktOff.cumBadDebtPaid + 8 ≤ MktOff.size ∧ MktOff.size % 8 == 0 ∧
    PflOff.matcherCtx + 32 ≤ PflOff.headerSize ∧
    LegOff.lockedMm + 8 ≤ PflOff.legStride ∧
    PflOff.headerSize + MAX_LEGS * PflOff.legStride == PflOff.size ∧ PflOff.size % 8 == 0 := by
  decide

/-! ### Instruction Opcodes (21 minimal unified instructions) -/

namespace IxOp
  def initDex             : UInt8 := 0
  def createMarket        : UInt8 := 2
  def updateOracle        : UInt8 := 4
  def initPortfolio       : UInt8 := 5
  def depositCollateral   : UInt8 := 6
  def withdrawCollateral  : UInt8 := 7
  def depositInsurance    : UInt8 := 8
  def withdrawInsurance   : UInt8 := 9
  def refreshLeg          : UInt8 := 10
  def trade               : UInt8 := 11
  def liquidate           : UInt8 := 12
  def clearDeadLeg        : UInt8 := 13
  def startWindDown       : UInt8 := 14
  -- op 15 removed (was forceClosePair)
  def resolveMarket       : UInt8 := 16
  def claimResolved       : UInt8 := 17
  -- op 18 removed (was tombstoneMarket)
  def closeAccount        : UInt8 := 19
  def claimReward         : UInt8 := 21
  def setPortfolioMatcher : UInt8 := 22
  def tradeWithMatcher    : UInt8 := 23
  def depositBuffer       : UInt8 := 24
  def withdrawBuffer      : UInt8 := 25
end IxOp

/-! ### Historical `sol_log_64_` Event Tags (NOT emitted by Core)
    Core (`percolator.so`) no longer emits these logs (removed in `06b4f17`);
    constants are retained for backward reference only. Companion modules
    (e.g. `InsuranceModule`) emit their own tags.
    Legacy format: `sol_log_64_(tag, arg1, arg2, arg3, arg4)`
    - `1` (`oracle`)       : `(1, marketId, newPrice, fundSign, fundK)`
    - `2` (`trade`)        : `(2, (marketId << 8) | mode, qty, execPrice, markPrice)`
    - `3` (`liquidate`)    : `(3, (marketId << 8) | mode, rawClose, liqFee, shortfall)`
    - `4` (`deposit`)      : `(4, portfolioId, amount, newCapital, 0)`
    - `5` (`withdraw`)     : `(5, portfolioId, amount, newCapital, 0)`
    - `6` (`forceClose`)   : `(6, marketId, closedQty, remainingOi, slot)`
    - `7` (`resolve`)      : `(7, marketId, resolvedNum, resolvedDen, 0)`
    - `9` (`claimReward`)  : `(9, marketId, claimAmt, remainingReward, 0)` -/

namespace EvtTag
  def oracle       : UInt64 := 1
  def trade        : UInt64 := 2
  def liquidate    : UInt64 := 3
  def withdraw     : UInt64 := 5
  def resolve      : UInt64 := 7
end EvtTag

end Percolator
