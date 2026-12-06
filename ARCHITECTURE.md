# `percolator-lean` Technical Architecture Reference

Technical reference for `percolator-lean` (`Percolator.Layout`, `Percolator.Program`, and the 8 companion programs), compiled with `lean-svm` to zero-heap **sBPF v3** (`e_flags = 3`) binaries.

---

## 1. System Overview

`percolator-lean` is a **margin, risk-isolation, and settlement engine** for cross-margin perpetual futures — **not** an `xy=k` AMM. Each market is isolated for open interest, mark price, funding, realized loss backing, insurance, and ADL, while a `Portfolio` shares free collateral (`capital`) across up to `8` active legs protected by a per-leg `lockedMm` firewall.

```
┌───────────────────────────┐  ┌───────────────────────────┐  ┌───────────────────────────┐
│ Matcher (matcher.so)      │  │ LimitMatcher              │  │ OracleAmmMatcher          │
│ • CPI-Out PropAMM (k=1..8)│  │ • 8-Slot Personal Book    │  │ • Zero-Owner Multi-Market │
│ • Zero Signer Delegation  │  │ • Limit/SL/TP/Trail/TWAP  │  │ • GLFT + CrossBeta + VPIN │
│ • Allowlist + Ramp Pause  │  │ • DEX-Pinned + SysvarAuth │  │ • Multi-Feed Oracle Reads │
└─────────────┬─────────────┘  └─────────────┬─────────────┘  └─────────────┬─────────────┘
              └───────────────────────────┐  │  ┌───────────────────────────┘
                                          ▼  ▼  ▼  CPI-Out (`MRET`) · Op 23 TradeWithMatcher
┌─────────────────────────────────────────────────────────────────────────────────────────┐
│     Core DEX: Percolator.Program (percolator.so · 20 live ops · sBPF v3 · 0 heap)       │
│ • Realizable 8-Leg Cross-Margin        • Per-Leg `lockedMm` Firewall                    │
│ • 4-Bucket Exact C+I+R+F = V ≤ T       • Bounded Insurance Fronting (`maxFrontBps`)     │
│ • Pure ADL iff `shortfall > 0`         • Senior Loser Repayment of `insFronted`         │
│ • Birth-Frozen `insuranceAuth` Op 8/9  • 100% Trade Fees → `rewardAccrued` (0% DEX/Ins) │
│ • Same-Slot Coherent Freshness         • Order-Independent Deficit Escrow               │
│ • Mode-4 Atomic Netting / Flip         • K+1=5 Exact-Ceil Compounded Oracle Envelope    │
└─────────────────────────▲─────────────────────────────────────▲─────────────────────────┘
                          │ CPI (Op 4 UpdateOracle)             │ CPI (Op 8/9/21/22/23)
┌─────────────────────────┴──────────┐  ┌───────────────────────┴─────────────────────────┐
│ OracleAdapter & EwmaOracle         │  │ InsuranceModule · PercolatorVault · RewardModule│
│ • Custom / PythV2 / Chainlink / SB │  │ • Zero-Key Insurance LP Pool (1,000 dead shares)│
│ • EWMA Smoothing & After-Hours     │  │ • Zero-Key Liquidity & Liquidation Vault (`PVLT`)│
│ • Terminal Settlement (`EwmaOracle`)│ │ • Gavel `xy=k` Batch Buy-and-Burn (`RewardModule`)│
└────────────────────────────────────┘  └─────────────────────────────────────────────────┘
```

### Key Protocol Constants & Enums (`Percolator/Layout.lean`)

| Category | Constants |
|---|---|
| **Fixed-Point & Caps** | `POS_SCALE = 1_000_000` (10⁶), `ADL_ONE = 1_000_000_000` (10⁹), `BPS_DEN = 10_000`, `K_ZERO = 0x4000000000000000` (2⁶²), `PREM_ZERO = 0x4000000000000000` (2⁶²), `MAX_PRICE = 1_000_000_000_000`, `MAX_OI = 10_000_000_000_000`, `MAX_MKT_NOTIONAL = 100_000_000_000_000_000`, `MAX_RAW = 10_000_000_000_000_000` |
| **Windows & Limits** | `MAX_LEGS = 8`, `MIN_EXIT_WINDOW = 10`, `MAX_EXIT_WINDOW = 216_000` (~24h), `MAX_STALENESS = 9_000` (~1h), `RAMP_FRONT_COOLDOWN = 150`, `SLOTS_PER_8H = 72_000`, `MAX_FUND_8H_BPS = 1_000`, `MAX_FUND_DEADBAND_E6 = 50_000`, `MAX_PREM_WEIGHT_E6 = 250_000` |
| **Account Magics (u32 LE)** | `MAGIC_DEX = 0x58454450` (`"PDEX"`), `MAGIC_MARKET = 0x50544B4D` (`"MKTP"`), `MAGIC_PORTFOLIO = 0x4F4C4650` (`"PFLO"`), `MAGIC_CLOSED = 0x44454144` (`"DEAD"`), `MAGIC_MRET = 0x5445524D` (`"MRET"`) |
| **PDA Seed & Token Program** | `TAG_DEX_VAULT = 0x746C7664` (`"dvlt"`), pinned classic SPL Token ID (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` via `SPL_TOK_W0..W3`) |
| **Market Status (`u8`)** | `STATUS_ACTIVE = 0`, `STATUS_WINDDOWN = 1`, `STATUS_RESOLVED = 2`, `STATUS_TOMBSTONED = 3` |
| **Position Side (`u8`)** | `SIDE_FLAT = 0`, `SIDE_LONG = 1`, `SIDE_SHORT = 2` |

---

## 2. Core Account Layouts & Byte Offsets (`Percolator/Layout.lean`)

All core structs are 8-byte aligned and checked at compile time by `Percolator.layout_sizes_valid`.

### `Dex` — `128` bytes (`DexOff`, magic `"PDEX"`)

Global exchange header with 4-bucket custody conservation `C + I + R + F = V ≤ T_actual` and zero DEX admin key.

| Offset | Size | Type | Field | Notes |
|---:|---:|---|---|---|
| `0` | 4 | `u32` | `magic` | `"PDEX"` (`0x58454450`) |
| `4` | 1 | `u8` | `version` | `2` |
| `5` | 1 | `u8` | `vaultBump` | PDA bump for `["dvlt", dex]` |
| `6` | 1 | `u8` | `decimals` | Quote mint decimals |
| `7` | 1 | `u8` | `allowFreeze` | `0` forbids freeze authority; `1` allows |
| `8` | 32 | `Pubkey` | `quoteMint` | Quote SPL mint |
| `40` | 32 | `Pubkey` | `vaultPda` | Off-curve vault authority & token account |
| `72` | 8 | `u64` | `nextMarketId` | Monotonic market counter |
| `80` | 8 | `u64` | `nextPortfolioId` | Monotonic portfolio counter |
| `88` | 8 | `u64` | `vaultBalance` | `V` (accounted vault balance) |
| `96` | 8 | `u64` | `totalCapital` | `C_tot` (sum of portfolio collateral + locked MM) |
| `104` | 8 | `u64` | `totalInsurance` | `I_tot` (sum of market insurance pools) |
| `112` | 8 | `u64` | `totalResidual` | `R_tot` (sum of market realized pools) |
| `120` | 8 | `u64` | `totalRewards` | `F_tot` (sum of `Market.rewardAccrued`; disjoint from `C, I, R`) |

### `Market` — `400` bytes (`MktOff`, magic `"MKTP"`)

Isolated per-market risk, oracle, funding, insurance-fronting, and reward domain. All risk/fee/authority fields set at `CreateMarket` are immutable.

| Offset | Size | Type | Field | Notes |
|---:|---:|---|---|---|
| `0` | 4 | `u32` | `magic` | `"MKTP"` (`0x50544B4D`) |
| `4` | 1 | `u8` | `status` | `0` Active, `1` WindDown, `2` Resolved, `3` Tombstoned |
| `5` | 1 | `u8` | `deficitMode` | `1` iff bad debt occurred (escrows `realizedPool` until `rawBasis == 0`) |
| `6` | 2 | `u16` | `maxFrontBps` | Immutable cap (`0..10000`) on bounded `insurance` fronting |
| `8` | 8 | `u64` | `marketId` | Unique DEX-scoped market ID |
| `16` | 32 | `Pubkey` | `dex` | Parent `Dex` pubkey |
| `48` | 32 | `Pubkey` | `oracleAuth` | Immutable oracle signer / adapter PDA |
| `80` | 8 | `u64` | `markPrice` | Current mark price (`E6`) |
| `88` | 8 | `u64` | `lastOracleSlot` | Slot of last accepted `UpdateOracle` |
| `96` | 8 | `u64` | `windDownSlot` | Slot when `StartWindDown` ran |
| `104` | 8 | `u64` | `exitWindow` | Immutable slots before wind-down single-leg `ClearDeadLeg` unlocks |
| `112` | 8 | `u64` | `maxStaleness` | Immutable slots before stale-oracle wind-down unlocks |
| `120` | 8 | `u64` | `lastRampSlot` | Last slot with saturated oracle move / shortfall ramp |
| `128` | 8 | `u64` | `imBps` | Immutable initial margin bps |
| `136` | 8 | `u64` | `mmBps` | Immutable maintenance margin bps |
| `144` | 8 | `u64` | `liqFeeBps` | Immutable liquidation fee cap bps |
| `152` | 8 | `u64` | `tradeFeeBps` | Immutable trade fee bps (`100%` routed to `rewardAccrued`) |
| `160` | 8 | `u64` | `maxMoveBps` | Immutable per-slot oracle clamp bps |
| `168` | 8 | `u64` | `maxOi` | Immutable per-side open interest cap |
| `176` | 8 | `u64` | `realizedPool` | `R_m` (isolated loser-settled pool) |
| `184` | 8 | `u64` | `insurance` | `I_m` (isolated unencumbered insurance cash) |
| `192` | 8 | `u64` | `totalPosPnl` | `P^+_m` (sum of unclaimed positive `posPnl`) |
| `200` | 8 | `u64` | `totalInsShares` | Reserved zero (LP shares live in external `InsuranceModule`) |
| `208` | 8 | `u64` | `oiLong` | Effective open interest (long) |
| `216` | 8 | `u64` | `oiShort` | Effective open interest (short) |
| `224` | 8 | `u64` | `rawBasisLong` | Unscaled raw basis total (long) |
| `232` | 8 | `u64` | `rawBasisShort` | Unscaled raw basis total (short) |
| `240` | 8 | `u64` | `adlLong` | Derived ADL index (long, scaled by `ADL_ONE`) |
| `248` | 8 | `u64` | `adlShort` | Derived ADL index (short, scaled by `ADL_ONE`) |
| `256` | 8 | `u64` | `kLong` | Cumulative long index (biased by `K_ZERO`) |
| `264` | 8 | `u64` | `kShort` | Cumulative short index (biased by `K_ZERO`) |
| `272` | 8 | `u64` | `resolvedNum` | Pro-rata payout numerator snapshot (`min(R_m, P^+_m)`) |
| `280` | 8 | `u64` | `resolvedDen` | Pro-rata payout denominator snapshot (`P^+_m`) |
| `288` | 8 | `u64` | `activeLegs` | Count of open legs on this market |
| `296` | 8 | `u64` | `minMm` | Mandatory nonzero per-leg MM floor (`> 0`) |
| `304` | 8 | `u64` | `rewardAccrued` | `F_m` (trade fees claimable only by `rewardRecipient`) |
| `312` | 32 | `Pubkey` | `rewardRecipient` | Immutable reward authority (nonzero required if `tradeFeeBps > 0`) |
| `344` | 8 | `u64` | `fundingCfg` | Packed `baseIntE6:u16 \| deadbandE6:u16<<16 \| maxFund8hBps:u16<<32 \| decaySlots:u16<<48` (`0` = off) |
| `352` | 8 | `u64` | `premiumEwma` | Signed E6 perp-vs-spot premium EWMA (biased by `PREM_ZERO`) |
| `360` | 8 | `u64` | `insFronted` | USDC currently fronted from `insurance` into winner `capital` |
| `368` | 32 | `Pubkey` | `insuranceAuth` | Immutable authority allowed to withdraw unencumbered `I_m` (`0` = donate-only) |

### `Portfolio` — `976` bytes (`PflOff`, magic `"PFLO"`)

`144 B` header + `8 × 104 B` `Leg` slots (`144 + 8 * 104 = 976`).

| Offset | Size | Type | Field | Notes |
|---:|---:|---|---|---|
| `0` | 4 | `u32` | `magic` | `"PFLO"` (`0x4F4C4650`) |
| `4` | 1 | `u8` | `legCount` | Active legs (`0..8`) |
| `5` | 3 | `[u8; 3]` | *(padding)* | Reserved zero |
| `8` | 8 | `u64` | `portfolioId` | Monotonic portfolio ID |
| `16` | 8 | `u64` | `totalLockedMm` | Sum of active legs' isolated `lockedMm` |
| `24` | 32 | `Pubkey` | `dex` | Parent `Dex` pubkey |
| `56` | 32 | `Pubkey` | `owner` | Controlling wallet or program PDA |
| `88` | 8 | `u64` | `capital` | Free shared cross-margin collateral |
| `96` | 8 | `u64` | `totalMm` | Sum of active legs' `cachedMm` |
| `104` | 8 | `u64` | `totalIm` | Sum of active legs' `cachedIm` |
| `112` | 32 | `Pubkey` | `matcherCtx` | Optional bound CPI-Out matcher context (`0` = disabled) |
| `144` | `8 × 104` | `[Leg; 8]` | `legs` | Inline leg slots at `144 + slotIdx * 104` |

### `Leg` — `104` bytes (`LegOff`)

| Offset | Size | Type | Field | Notes |
|---:|---:|---|---|---|
| `0` | 1 | `u8` | `active` | `0` empty, `1` active |
| `1` | 1 | `u8` | `side` | `0` flat, `1` long, `2` short |
| `2` | 1 | `u8` | `bankruptMark` | `1` if stamped via permissionless bankrupt probe (`Op 10 optFlag=2`) |
| `3` | 1 | `u8` | `postOracle` | `1` if `syncLegMargins` ran when `mkt.lastOracleSlot == curSlot` |
| `4` | 4 | `[u8; 4]` | *(padding)* | Aligned to 8 bytes |
| `8` | 8 | `u64` | `marketId` | Market ID for this leg |
| `16` | 32 | `Pubkey` | `market` | Market account pubkey |
| `48` | 8 | `u64` | `rawBasis` | Unscaled leg basis |
| `56` | 8 | `u64` | `entryK` | Snapshot of `kLong` or `kShort` at last settle/fill |
| `64` | 8 | `u64` | `posPnl` | Unclaimed positive PnL on `marketId`'s `realizedPool` |
| `72` | 8 | `u64` | `cachedMm` | Latest MM requirement |
| `80` | 8 | `u64` | `cachedIm` | Latest IM requirement |
| `88` | 8 | `u64` | `lastRefreshSlot` | Same-slot freshness witness |
| `96` | 8 | `u64` | `lockedMm` | Isolated per-leg MM backing (never raidable by other markets) |

### Error Codes (`PErr`) & Structured Log Tags (`EvtTag`)

- **`PErr` (`100..131`):** `100 invalidMagic`, `101 invalidStatus`, `102 unauthorized`, `103 invalidParams`, `104 oracleClamp`, `105 oracleNotStale`, `106 oracleStale`, `107 insufficientMargin`, `108 insufficientFunds`, `109 aliasedAccounts`, `110 marketMismatch`, `111 ownerMismatch`, `112 mintMismatch`, `113 vaultMismatch`, `114 oiLimitExceeded`, `115 adlHaircutActive`, `116 positionHealthy`, `117 exitWindowActive`, `118 nonzeroOi`, `119 nonzeroState`, `120 invalidTokenProg`, `121 invalidSide`, `122 stalePortfolioLeg`, `123 invalidInstruction`, `124 portfolioFull`, `125 legNotFound`, `126 oracleSameSlot`, `127 dexMismatch`, `128 invalidVaultState`, `129 invalidSysProg`, `130 execPriceClamp`, `131 invalidMatcher`.
- **`sol_log_64_` Event Tags (`EvtTag`):** `1` (`oracle`), `2` (`trade`), `3` (`liquidate`), `4` (`deposit`), `5` (`withdraw`), `6` (`forceClose`), `7` (`resolve`), `9` (`claimReward`).

---

## 3. Core Instruction Opcodes (`IxOp` & `Program.dispatch`)

`Percolator.Program.dispatch` supports **20 live opcodes** (`0, 2, 4..14, 16..19, 21..23`). All dead/unassigned opcodes unconditionally fail with `PErr.invalidInstruction (123)`.

| Op | `IxOp` Name | Signer / Access | Summary & Key Guards |
|---:|---|---|---|
| `0` | `initDex` | `admin` signer; `vaultPda` writable non-signer | Initializes `Dex` (`128 B`) and `DexVault` PDA (`["dvlt", dex]`), rejects disallowed Token-2022 extensions, verifies quote mint & SPL Token / System programs. |
| `2` | `createMarket` | `creator` signer (may alias `oracleAuth`) | Creates `Market` (`400 B`) with immutable risk/fee params (`maxFrontBps ≤ 10,000`, `minMm > 0`, `K+1=5` solvency envelope, `MAX_MKT_NOTIONAL`, `rewardRecipient ≠ 0` if `tradeFeeBps > 0`, optional `insuranceAuth`, funding config bounds). |
| `4` | `updateOracle` | `oracleAuth` signer | Enforces `curSlot > lastOracleSlot`, clamps `|ΔmarkPrice|` to `effMaxMoveBps`, runs built-in or external funding within clamp budget, updates `kLong`/`kShort`. |
| `5` | `initPortfolio` | `owner` signer | Allocates & zeroes `Portfolio` (`976 B`), assigns monotonic `portfolioId`. |
| `6` | `depositCollateral` | `owner` (or depositor) token authority | Transfers quote SPL tokens into `vaultPda`, increments `pfl.capital`, `Dex.totalCapital`, `Dex.vaultBalance`. |
| `7` | `withdrawCollateral` | `pfl.owner` signer | Enforces same-slot coherent leg freshness across all active legs and `freeCap' + totalLockedMm ≥ totalIm`; transfers SPL tokens from `vaultPda`. |
| `8` | `depositInsurance` | `depositor` token authority | Permissionless transfer into `Mkt.insurance` at any time (including while `insFronted > 0`). |
| `9` | `withdrawInsurance` | `Mkt.insuranceAuth` signer | Withdraws up to unencumbered `Mkt.insurance` at any time (fails if `insuranceAuth == 0` or market is `STATUS_TOMBSTONED`). |
| `10` | `refreshLeg` | Permissionless (`optFlag=1` requires `owner`) | Settles PnL (`allowBankrupt = false`), repays `insFronted` senior on losses, realizes `posPnl` (escrowed in `deficitMode`, or fronted up to `maxFrontBps`), syncs `lockedMm` firewall. `optFlag = 2` stamps `bankruptMark` on genuinely bankrupt legs. |
| `11` | `trade` | Both `ownerL` & `ownerS` signers | Bilateral trade (`mode 0` open, `1` reduce, `2/3` hand-off, `4` atomic netting/flip); routes `100%` of trade fees to `Market.rewardAccrued`. |
| `12` | `liquidate` | Permissionless (`mode=1` also `liqOwner`) | Enforces `shortfall > 0 ∨ eq < legMm` and `mode == 1 ∨ shortfall > 0`. `mode = 1` performs zero-ADL solvent takeover; `mode = 0` performs bankruptcy (`shortfall > 0`) proportional OI reduction + derived ADL. |
| `13` | `clearDeadLeg` | Permissionless | In `STATUS_ACTIVE`: clears post-ADL leg once `oiSide == 0`. In `STATUS_WINDDOWN` after `windDownSlot + exitWindow`: closes any open leg one at a time at mark (`oiSide -= ⌊rawB × oiSide / rSide⌋`, snapping `oiSide = 0` on final leg, `rawBasisSide -= rawB`, decrements `activeLegs`, resets `adlSide → ADL_ONE` when empty). |
| `14` | `startWindDown` | `caller` signer (permissionless) | Transitions `STATUS_ACTIVE → STATUS_WINDDOWN` iff `curSlot - lastOracleSlot > maxStaleness` or `deficitMode != 0`. |
| `16` | `resolveMarket` | Permissionless | Once `oi = rawBasis = activeLegs = 0` in `STATUS_WINDDOWN`, snapshots `resolvedNum`/`resolvedDen`, sets `STATUS_RESOLVED`, writes off unpaid `insFronted`. |
| `17` | `claimResolved` | Permissionless | Pays out `⌊posPnl × resolvedNum / resolvedDen⌋` from `realizedPool` into `pfl.capital`. |
| `18` | `tombstoneMarket` | Permissionless | Seals `STATUS_RESOLVED → STATUS_TOMBSTONED` once all balances, OI, `insFronted`, `rewardAccrued`, and `activeLegs` are `0`. |
| `19` | `closeAccount` | `authority` signer | Reclaims rent and stamps permanent `MAGIC_CLOSED` (`"DEAD"`) on empty `Portfolio` or `STATUS_TOMBSTONED` `Market`. |
| `21` | `claimReward` | `Mkt.rewardRecipient` signer | Claims `Market.rewardAccrued` (`F_m`) from `vaultPda` to `destTok`. |
| `22` | `setPortfolioMatcher` | `pfl.owner` signer | Binds or unbinds `pfl.matcherCtx` (`0` disables; zero signer delegation). |
| `23` | `tradeWithMatcher` | `takerOwner` signer | Single- or multi-market batch (`k ∈ [1..8]`) fill via CPI-Out (`MRET`) to maker's bound `matcherCtx` program. |

### Dead / Removed Opcodes

- `1` (`updateCreateFee`), `3` (`updateMarketAuth`), `15` (`forceClosePair`, removed in Change 1 in favor of single-leg wind-down `Op 13 ClearDeadLeg`), `20` (`sweepSurplus`), and any opcode `≥ 24` are deleted and unconditionally return `PErr.invalidInstruction (123)`.

---

## 4. Companion Programs

All 8 production companion programs live in `Percolator/*.lean`, compile to standalone sBPF v3 binaries, and require **zero** privileged keys in core `Percolator.Program`:

| Program (`build/*.so`) | Module | Account Layouts (`magic`, size) | Role & Entrypoints |
|---|---|---|---|
| **Oracle Adapter** (`oracle_adapter.so`) | [`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean) | `AdpOff` (`"OADP"`, `312 B`), `FeedOff` (`"FEED"`, `32 B`) | Permissionless oracle bridge supporting Custom (`FEED`), Pyth `PriceUpdateV2`, Chainlink OCR2 `Transmissions`, and Switchboard `PullFeedAccountData`, optional `base/quote` ratio & EWMA smoothing/hybrid after-hours, CPI-calling `Op 4 UpdateOracle` via PDA `["orac", adp, bump]`. Ops: `0 InitAdapter`, `1 Crank`. |
| **EWMA Oracle** (`ewma_oracle.so`) | [`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean) | `EwoOff` (`"EWAO"`, `368 B`) | Zero-key feed-agnostic EWMA (`MODE_AFTER_HOURS = 0`) and expiring terminal settlement oracle (`MODE_TERMINAL = 1`: `LIVE → SETTLING → TERMINATED`) using `Market.premiumEwma` when live feeds are offline. Ops: `0 InitEwmaOracle`, `1 Crank`, `2 TriggerSettle`. |
| **PropAMM Matcher** (`matcher.so`) | [`Percolator.Matcher`](Percolator/Matcher.lean) | `PropOff` (`"MRET"`, `272 B`) | Minimal zero-custody CPI-Out PropAMM supporting `k ∈ [1..8]` multi-market batches with a 50% hedged-basket half-spread discount and immutable `allowedMarkets`. Ops: `0 InitPropAmm`, `1 UpdatePropAmm`, `2 PropAmmQuote`. |
| **Limit Matcher** (`limit_matcher.so`) | [`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean) | `BookOff` (`"MRET"`, `896 B`, `8 × 80 B` slots) | Zero-custody 8-slot personal orderbook supporting GTC/GTD, Post-Only, FOK, Reduce-Only, Price-Improve, Stop-Loss, Take-Profit, Trailing Stop, TWAP, and OCO links; authenticates top-level `TradeWithMatcher` via `Sysvar1nstructions`. Ops: `0 InitBook`, `1 PlaceOrder`, `2 FillOrders`, `3 CancelOrder`, `4 CancelAll`, `5 CrankTrailing`. |
| **Oracle AMM Matcher** (`oracle_amm_matcher.so`) | [`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean) | `AmmOff` (`"MRET"`, `1,712 B`, `8 × 176 B` slots) | Zero-owner multi-market (`1..8`) adaptive GLFT + cross-asset correlated-beta + VPIN/volatility EWMA oracle-pinned AMM matcher for `TradeWithMatcher` and `PercolatorVault`. Always-on inventory-reducing quotes. Ops: `0 InitOracleAmm`, `2 OracleAmmQuote`. |
| **Insurance Module** (`insurance_module.so`) | [`Percolator.InsuranceModule`](Percolator/InsuranceModule.lean) | `InsPoolOff` (`"INSP"`, `152 B`), `InsRecOff` (`"INSR"`, `88 B`) | Zero-key insurance LP share pool bound to `Mkt.insuranceAuth = PDA(["ins_pool", mkt])`. Locks `DEAD_INS_SHARES = 1_000`, prices deposits at combined `I + F`, pays unblocked cash-only pro-rata `⌊b · I / S⌋` withdrawals via `Op 8/9` CPIs. Ops: `0 InitPool`, `1 Deposit`, `2 Withdraw`, `3 CloseReceipt`. |
| **Percolator Vault** (`percolator_vault.so`) | [`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean) | `PvOff` (`"PVLT"`, `264 B`), `VaultReceipt` (`"PVLR"`, `88 B`) | Zero-strategist liquidity and takeover-liquidation vault owning a core `Portfolio` via `["pvlt", vault]` PDA, locking `DEAD_PV_SHARES = 1_000`, and auto-compounding liquidation fees. Ops: `0 InitVault`, `1 SetVaultMatcher`, `2 DepositVault`, `3 WithdrawVault`, `4 VaultTakeoverLiquidate`. |
| **Reward Module** (`reward_module.so`) | [`Percolator.RewardModule`](Percolator/RewardModule.lean) | `RewOff` (`"REWM"`, `400 B`), `EpochOff` (`"EPCH"`, `104 B`), `BidOff` (`"BIDR"`, `120 B`) | Permissionless **`xy = k` virtual-reserve uniform-price batch buy-and-burn** auction module (the only `xy=k` mechanism in the suite): pulls `Market.rewardAccrued` via `Op 21 ClaimReward` (`["rewm", cfg]` PDA) and burns or dead-sinks committed SPL/Token-2022/wSOL bids. Ops: `0 InitReward`, `1 StartEpoch`, `2 SubmitBid`, `3 SettleEpoch`, `4 ClaimQuote`. |

*(Note: `Percolator.EvilMatcher` → `build/evil_matcher.so` is a test-only adversarial CPI program used exclusively by the LiteSVM test harness.)*

---

## 5. Build & Test Commands

Requires sibling checkout `../lean-svm` built with `LeanSVM.CPI.checkTokenOr2022Prog` and `lean-svm` binary available.

```bash
# 1. Build Lean 4 specs & HygieneCheck, compile + --certify all 9 production ELFs
#    (plus test-only evil_matcher.so), run all 17 LiteSVM verification/fuzz suites,
#    and run all 46 standalone Rust/LiteSVM release tests (`cargo test --release`):
./scripts/build-and-test.sh

# 2. Or run the 46 standalone Rust/LiteSVM release tests directly:
cargo test --manifest-path svm-runner/Cargo.toml --release
```
