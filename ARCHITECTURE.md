# `percolator-lean` Technical Architecture Reference

Technical reference for `percolator-lean` (the shared [`Percolator/Layout.lean`](Percolator/Layout.lean), the typed core in [`Percolator/Core/`](Percolator/Core/) — `Kernels.lean`, `SimpleOps.lean`, `VaultOps.lean`, `TradeAndLiqOps.lean`, `Dispatch.lean` — and the ten production companion programs), compiled with `lean-svm` (pinned at `b235c69b3359414ac408eecc217d630ed10cfce1`) to zero-heap **sBPF v3** (`e_flags = 3`) binaries.

---

## 1. System Overview

`percolator-lean` is a **margin, risk-isolation, and settlement engine** for cross-margin perpetual futures — **not** an `xy=k` AMM. Each market is isolated for open interest, mark price, funding, realized loss backing, insurance, and ADL, while a `Portfolio` shares free collateral (`capital`) across up to `8` active legs protected by a per-leg `lockedMm` firewall.

```
┌───────────────────────────┐  ┌───────────────────────────┐  ┌───────────────────────────┐
│ Matcher (matcher.so)      │  │ LimitMatcher              │  │ OracleAmmMatcher          │
│ • CPI-Out PropAMM (k=1..8)│  │ • 8-Slot Personal Book    │  │ • Zero-Owner Multi-Market │
│ • Zero Signer Delegation  │  │ • Limit/SL/TP/Trail/TWAP  │  │ • GLFT + CrossBeta + VPIN │
│ • Allowlist + Multi-Mkt   │  │ • DEX-Pinned + SysvarAuth │  │ • Multi-Feed Oracle Reads │
└─────────────┬─────────────┘  └─────────────┬─────────────┘  └─────────────┬─────────────┘
              └───────────────────────────┐  │  ┌───────────────────────────┘
                                          ▼  ▼  ▼  CPI-Out (`MRET`) · Op 23 TradeWithMatcher
┌─────────────────────────────────────────────────────────────────────────────────────────┐
│     Core DEX: Percolator.Core.dispatch (percolator.so · 21 live ops · sBPF v3 · 0 heap)  │
│ • Realizable 8-Leg Cross-Margin        • Per-Leg `lockedMm` Firewall                    │
│ • 5-Bucket Exact C+I+R+F+B = V ≤ T     • Per-Market Bad-Debt `buffer` + `bufferAuth`    │
│ • Bounded Insurance Fronting (`maxFrontBps`) + Senior Loser/Buffer Repayment            │
│ • Birth-Frozen `insuranceAuth` Op 8/9  • Birth-Frozen `bufferAuth` Op 24/25             │
│ • 100% Trade Fees → `rewardAccrued`    • 3 Monotonic Wrapping Flow Counters             │
│ • Same-Slot Coherent Freshness         • Mode-4 Atomic Netting / Flip                   │
│ • Pure ADL iff `shortfall > 0` & Live  • K+1=5 Exact-Ceil Compounded Oracle Envelope    │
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
| **Windows & Limits** | `MAX_LEGS = 8`, `MIN_EXIT_WINDOW = 10`, `MAX_EXIT_WINDOW = 216_000` (~24h), `MAX_STALENESS = 9_000` (~1h), `SLOTS_PER_8H = 72_000`, `FUND_DEN_K = 7_200_000`, `MAX_FUND_8H_BPS = 1_000`, `MAX_FUND_DEADBAND_E6 = 50_000`, `MAX_PREM_WEIGHT_E6 = 250_000` |
| **Account Magics (u32 LE)** | `MAGIC_DEX = 0x58454450` (`"PDEX"`), `MAGIC_MARKET = 0x50544B4D` (`"MKTP"`), `MAGIC_PORTFOLIO = 0x4F4C4650` (`"PFLO"`), `MAGIC_CLOSED = 0x44454144` (`"DEAD"`), `MAGIC_MRET = 0x5445524D` (`"MRET"`) |
| **PDA Seed & Token Program** | `TAG_DEX_VAULT = 0x746C7664` (`"dvlt"`), pinned classic SPL Token ID (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` via `SPL_TOK_W0..W3`) |
| **Market Status (`u8`)** | `STATUS_ACTIVE = 0`, `STATUS_WINDDOWN = 1`, `STATUS_RESOLVED = 2`, `STATUS_TOMBSTONED = 3` |
| **Position Side (`u8`)** | `SIDE_FLAT = 0`, `SIDE_LONG = 1`, `SIDE_SHORT = 2` |

---

## 2. Core Account Layouts & Byte Offsets (`Percolator/Layout.lean`)

All core structs are declared with `svm_struct` in [`Percolator/Layout.lean`](Percolator/Layout.lean) (`Dex` [`#L114` (`Dex`)](Percolator/Layout.lean#L114), `Market` [`#L133` (`Market`)](Percolator/Layout.lean#L133), `PortfolioHeader` [`#L180` (`PortfolioHeader`)](Percolator/Layout.lean#L180), `Leg` [`#L193` (`Leg`)](Percolator/Layout.lean#L193)), are 8-byte aligned, and are checked at compile time by [`Percolator.layout_sizes_valid`](Percolator/Layout.lean#L403). Fields marked *(reserved)* below keep their offsets in the layout but are never written by the typed core.

### `Dex` — `136` bytes (`DexOff`, magic `"PDEX"`)

Global exchange header with 5-bucket custody conservation `C + I + R + F + B = V ≤ T_actual` and zero DEX admin key.

| Offset | Size | Type | Field | Notes |
|---:|---:|---|---|---|
| `0` | 4 | `u32` | `magic` | `"PDEX"` (`0x58454450`) |
| `4` | 1 | `u8` | *(reserved)* | Zero (formerly `version`) |
| `5` | 1 | `u8` | `vaultBump` | PDA bump for `["dvlt", dex]` |
| `6` | 1 | `u8` | `decimals` | Quote mint decimals |
| `7` | 1 | `u8` | `allowFreeze` | `0` forbids freeze authority; `1` allows |
| `8` | 32 | `Pubkey` | `quoteMint` | Quote SPL mint |
| `40` | 32 | `Pubkey` | `vaultPda` | Off-curve vault authority & token account |
| `72` | 8 | `u64` | `nextMarketId` | Monotonic market counter |
| `80` | 8 | `u64` | *(reserved)* | Zero (formerly `nextPortfolioId`) |
| `88` | 8 | `u64` | `vaultBalance` | `V` (accounted vault balance) |
| `96` | 8 | `u64` | `totalCapital` | `C_tot` (sum of portfolio collateral + locked MM) |
| `104` | 8 | `u64` | `totalInsurance` | `I_tot` (sum of market insurance pools) |
| `112` | 8 | `u64` | `totalResidual` | `R_tot` (sum of market realized pools) |
| `120` | 8 | `u64` | `totalRewards` | `F_tot` (sum of `Market.rewardAccrued`; disjoint from `C, I, R, B`) |
| `128` | 8 | `u64` | `totalBuffer` | `B_tot` (sum of per-market bad-debt `buffer` balances) |

### `Market` — `464` bytes (`MktOff`, magic `"MKTP"`)

Isolated per-market risk, oracle, funding, insurance-fronting, bad-debt buffer, and reward domain. All risk/fee/authority fields set at `CreateMarket` are immutable.

| Offset | Size | Type | Field | Notes |
|---:|---:|---|---|---|
| `0` | 4 | `u32` | `magic` | `"MKTP"` (`0x50544B4D`) |
| `4` | 1 | `u8` | `status` | `0` Active, `1` WindDown, `2` Resolved, `3` Tombstoned |
| `5` | 1 | `u8` | *(reserved)* | Zero (formerly `deficitMode`, removed in Change 2) |
| `6` | 2 | `u16` | `maxFrontBps` | Immutable cap (`0..10000`) on bounded `insurance` fronting |
| `8` | 8 | `u64` | `marketId` | Unique DEX-scoped market ID |
| `16` | 32 | `Pubkey` | `dex` | Parent `Dex` pubkey |
| `48` | 32 | `Pubkey` | `oracleAuth` | Immutable oracle signer / adapter PDA |
| `80` | 8 | `u64` | `markPrice` | Current mark price (`E6`) |
| `88` | 8 | `u64` | `lastOracleSlot` | Slot of last accepted `UpdateOracle` |
| `96` | 8 | `u64` | `windDownSlot` | Legacy reserved zero (`Percolator/Layout.lean` field retained in ABI; unused by `Core`) |
| `104` | 8 | `u64` | `exitWindow` | Legacy reserved zero (`Percolator/Layout.lean` field retained in ABI; unused by `Core`, single-leg wind-down `ClearDeadLeg` unlocks immediately) |
| `112` | 8 | `u64` | `maxStaleness` | Immutable slots before stale-oracle wind-down unlocks |
| `120` | 8 | `u64` | *(reserved)* | Zero (formerly `lastRampSlot`, removed in Change 2) |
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
| `344` | 8 | `u64` | `fundingCfg` | Immutable packed `baseIntE6:u16 \| deadbandE6:u16<<16 \| maxFund8hBps:u16<<32 \| decaySlots:u16<<48` (`decaySlots` in bits 48–63; `maxFund8hBps` caps the external `(fundSign, fundK)` hook; `fundK` is in `K` units, 1/10,000 price atom; `0` = funding off) |
| `352` | 8 | `u64` | `premiumEwma` | Active; biased by `PREM_ZERO`: signed E6 perp-vs-spot premium EWMA (`100` = 1 bps) |
| `360` | 8 | `u64` | `insFronted` | USDC currently fronted from `insurance` into winner `capital` |
| `368` | 32 | `Pubkey` | `insuranceAuth` | Immutable authority allowed to withdraw unencumbered `I_m` (`0` = donate-only) |
| `400` | 8 | `u64` | `buffer` | `B_m` (isolated per-market bad-debt buffer; charged before wind-down) |
| `408` | 32 | `Pubkey` | `bufferAuth` | Immutable authority allowed to withdraw `B_m` (`0` = donate-only, orphan-swept at `ResolveMarket`) |
| `440` | 8 | `u64` | `cumFronted` | Plain-wrapping monotonic total USDC fronted from `insurance` |
| `448` | 8 | `u64` | `cumRepaid` | Plain-wrapping monotonic total USDC repaid to `insurance` (`insFronted + cumRepaid = cumFronted` while live/winding down) |
| `456` | 8 | `u64` | `cumBadDebtPaid` | Plain-wrapping monotonic total USDC paid from `buffer` on bad-debt charges |

### `Portfolio` — `976` bytes (`PflOff`, magic `"PFLO"`)

`144 B` header + `8 × 104 B` `Leg` slots (`144 + 8 * 104 = 976`).

| Offset | Size | Type | Field | Notes |
|---:|---:|---|---|---|
| `0` | 4 | `u32` | `magic` | `"PFLO"` (`0x4F4C4650`) |
| `4` | 1 | `u8` | `legCount` | Declared at offset 4 (`bytes 5..7` zero padding), not maintained by Core (flatness/allocation scanned across the 8 leg slots directly) |
| `8` | 8 | `u64` | *(reserved)* | Zero |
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

### Error Codes (`PErr`) & Events

- **`PErr` (`100..131`):** `100 invalidMagic`, `101 invalidStatus`, `102 unauthorized`, `103 invalidParams`, `104 oracleClamp`, `105 oracleNotStale`, `106 oracleStale`, `107 insufficientMargin`, `108 insufficientFunds`, `109 aliasedAccounts`, `110 marketMismatch`, `111 ownerMismatch`, `112 mintMismatch`, `113 vaultMismatch`, `114 oiLimitExceeded`, `115 adlHaircutActive`, `116 positionHealthy`, `117 exitWindowActive`, `118 nonzeroOi`, `119 nonzeroState`, `120 invalidTokenProg`, `121 invalidSide`, `122 stalePortfolioLeg`, `123 invalidInstruction`, `124 portfolioFull`, `125 legNotFound`, `126 oracleSameSlot`, `127 dexMismatch`, `128 invalidVaultState`, `129 invalidSysProg`, `130 execPriceClamp`, `131 invalidMatcher`.
- **Core events:** Core (`percolator.so`) does **not** emit structured `sol_log_64_` events. They were removed in `06b4f17` to keep Core CU/bytecode minimal. Indexers should follow Core activity through confirmed instruction data (`IxOp`) and post-transaction account state changes (`Dex`, `Market`, `Portfolio`).
- **Legacy `EvtTag` constants:** `1` (`oracle`), `2` (`trade`), `3` (`liquidate`), `4` (`deposit`), `5` (`withdraw`), `6` (`forceClose`), `7` (`resolve`), `9` (`claimReward`) are historical and unused by Core. The `EvtTag` namespace in `Percolator/Layout.lean` defines only a subset and is kept for backward reference.
- **Companion modules:** modules such as `InsuranceModule` (tags `0x33..0x38`) and `RewardModule` still emit their own structured `sol_log_64_` logs; these are separate from the legacy Core tags.

---

## 3. Core Instruction Opcodes (`IxOp` & `Core.dispatch`)

[`Percolator.Core.dispatch`](Percolator/Core/Dispatch.lean#L14) supports **21 live opcodes** (`0, 2, 4..14, 16, 17, 19, 21..25`). All dead/unassigned opcodes (including removed `Op 18`) unconditionally fail with `PErr.invalidInstruction (123)`.

| Op | `IxOp` Name | Signer / Access | Summary & Key Guards |
|---:|---|---|---|
| `0` | `initDex` | `admin` signer; `vaultPda` writable non-signer | Initializes `Dex` (`136 B`) and `DexVault` PDA (`["dvlt", dex]`), rejects disallowed Token-2022 extensions, verifies quote mint & SPL Token / System programs. |
| `2` | `createMarket` | Permissionless | Creates `Market` (`464 B`) with immutable risk/fee params (`maxFrontBps ≤ 10,000`, `minMm > 0`, `K+1=5` solvency envelope, `MAX_MKT_NOTIONAL`, `rewardRecipient ≠ 0` if `tradeFeeBps > 0`, optional `insuranceAuth`, optional `bufferAuth`, external funding cap `maxFund8hBps`). |
| `4` | `updateOracle` | `oracleAuth` signer | Enforces `curSlot > lastOracleSlot`; empty markets snap directly with zero funding; non-empty markets clamp `diff·K_SCALE + fundK ≤ maxAllowed·K_SCALE` and external `(fundSign, fundK)` (`fundK` at ix+10, in `K` units = 1/10,000 price atom, so short intervals do not round to 0) to birth-frozen `maxFund8hBps` & `dtCap`, updating `kLong`/`kShort`. |
| `5` | `initPortfolio` | `owner` signer | Allocates & zeroes `Portfolio` (`976 B`). |
| `6` | `depositCollateral` | `owner` (or depositor) token authority | Transfers quote SPL tokens into `vaultPda`, increments `pfl.capital`, `Dex.totalCapital`, `Dex.vaultBalance`. |
| `7` | `withdrawCollateral` | `pfl.owner` signer | Enforces same-slot coherent leg freshness across all active legs and `freeCap' + totalLockedMm ≥ totalIm`; transfers SPL tokens from `vaultPda`. |
| `8` | `depositInsurance` | `depositor` token authority | Permissionless transfer into `Mkt.insurance` at any time (including while `insFronted > 0`). |
| `9` | `withdrawInsurance` | `Mkt.insuranceAuth` signer | Withdraws up to unencumbered `Mkt.insurance` at any time (fails if `insuranceAuth == 0`). |
| `10` | `refreshLeg` | Permissionless (`optFlag ∈ {0, 2}`) | `optFlag = 0`: settles PnL (`allowBankrupt = false`, fails `107 insufficientMargin` on shortfall), repays `insFronted` senior on losses, realizes `posPnl` (fronted up to `maxFrontBps` while `STATUS_ACTIVE`), syncs `lockedMm` firewall. `optFlag = 2` (`probeBankrupt`): verifies `loss > posPnl + freeCap + lockedMm` without mutating balances/`entryK` and stamps `(bankruptMark = 1, lastRefreshSlot = curSlot)` so multi-bankrupt-leg portfolios never deadlock `Op 12 Liquidate` or `Op 13 ClearDeadLeg`. |
| `11` | `trade` | Both `ownerL` & `ownerS` signers | Bilateral trade (`mode 0` open, `1` reduce, `2/3` hand-off, `4` atomic netting/flip) with `openCapBps = imBps - mmBps`; routes `100%` of trade fees to `Market.rewardAccrued`. |
| `12` | `liquidate` | Permissionless (`mode=1` also `liqOwner`) | Enforces `shortfall > 0 ∨ eq < legMm` and `mode == 1 ∨ shortfall > 0`, passing `allowBankrupt := (mode == 0)`, with flat capped fee `min(maxFee, freeCap + legLock)`. `mode = 1` performs zero-ADL solvent takeover without touching `buffer`; `mode = 0` charges `c = min(sf, buffer)` through `creditMarketFromLoser`, flips `STATUS_WINDDOWN` and single-leg closes if `buffer' == 0`, or performs proportional OI reduction + derived ADL while `buffer' > 0`. |
| `13` | `clearDeadLeg` | Permissionless | Replaces removed `Op 15 ForceClosePair` with permissionless per-leg clearing. In `STATUS_ACTIVE`: clears post-ADL leg once `oiSide == 0`. In `STATUS_WINDDOWN`: immediately closes any open leg (settled, unsettled winning, or unsettled bankrupt) one at a time at mark (`oiSide -= ⌊rawB × oiSide / rSide⌋`, snapping `oiSide = 0` on final leg, `rawBasisSide -= rawB`, decrements `activeLegs`, resets `adlSide → ADL_ONE` when empty). When the cleared leg has a shortfall (`sf > 0`), enforces `checkAllLegsFreshLoop` (`requireLocked = false`): every sibling open leg must be refreshed in `curSlot` (with `Op 10 optFlag = 0` if solvent, or `Op 10 optFlag = 2` `probeBankrupt` if bankrupt) and its `Market` account passed as a trailing account `(dex, mkt, pfl, siblingMkts...)` in the same slot; remaining legs then clear one by one via `Op 13`. |
| `14` | `startWindDown` | Permissionless | Transitions `STATUS_ACTIVE → STATUS_WINDDOWN` iff `curSlot - lastOracleSlot > maxStaleness` (stale-oracle only; empty-buffer bad debt transitions inline in `settleAndRefreshLeg`). |
| `16` | `resolveMarket` | Permissionless | Once `oi = rawBasis = activeLegs = 0` in `STATUS_WINDDOWN`, snapshots `resolvedNum`/`resolvedDen`, sets `STATUS_RESOLVED`, unconditionally zeroes `MktOff.insFronted` (even when `totalPosPnl > 0`), and sweeps resolved dust / orphan buffer once `totalPosPnl == 0`. |
| `17` | `claimResolved` | Permissionless | Single wind-down payout path: pays out `⌊posPnl × resolvedNum / resolvedDen⌋` from `realizedPool` into `pfl.capital` and sweeps final dust once `totalPosPnl == 0`. |
| `19` | `closeAccount` | `authority` signer (or permissionless for drained `STATUS_RESOLVED` `Market`) | Reclaims rent and leaves nothing at the address: no lamports, no data, System program as owner. The address can be reused. Applies to an empty `Portfolio` (all 8 legs flat) or drained `STATUS_RESOLVED` `Market` (zero OI/legs/balances/rewards/buffer/insFronted). |
| `21` | `claimReward` | `Mkt.rewardRecipient` signer | Claims `Market.rewardAccrued` (`F_m`) from `vaultPda` to `destTok`. |
| `22` | `setPortfolioMatcher` | `pfl.owner` signer | Binds or unbinds `pfl.matcherCtx` (`0` disables; zero signer delegation). |
| `23` | `tradeWithMatcher` | `takerOwner` signer | Single- or multi-market batch (`k ∈ [1..8]`) fill via CPI-Out (`MRET`) to maker's bound `matcherCtx` program, passing `openCapBps = imBps - mmBps`. |
| `24` | `depositBuffer` | `depositor` token authority | Permissionless transfer into `Mkt.buffer` (`B_m`, increments `Dex.totalBuffer` & `Dex.vaultBalance`). |
| `25` | `withdrawBuffer` | `Mkt.bufferAuth` signer | Withdraws up to `Mkt.buffer` (`B_m`) to `destTok` (fails if `bufferAuth == 0`; does not trigger wind-down). |

### Dead / Removed Opcodes

- `1` (`updateCreateFee`), `3` (`updateMarketAuth`), `15` (`forceClosePair`, replaced by single-leg wind-down `Op 13 ClearDeadLeg`), `18` (`tombstoneMarket`, folded into direct `STATUS_RESOLVED` `Op 19 CloseAccount`), `20` (`sweepSurplus`), and any opcode `≥ 26` are deleted and unconditionally return `PErr.invalidInstruction (123)`.

---

## 4. Companion Programs

All ten production companion programs live in `Percolator/*.lean`, compile to standalone sBPF v3 binaries, and require **zero** privileged keys in the core `Percolator.Core` program:

| Program (`build/*.so`) | Module | Account Layouts (`magic`, size) | Role & Entrypoints |
|---|---|---|---|
| **Oracle Adapter** (`oracle_adapter.so`) | [`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean) | `AdpOff` (`"OADP"`, 312 B standard or 328 B hybrid), `FeedOff` (`"FEED"`, `32 B`) | Permissionless oracle bridge supporting Custom (`FEED`), Pyth `PriceUpdateV2`, Chainlink OCR2 `Transmissions`, and Switchboard `PullFeedAccountData`, optional `base/quote` ratio and EWMA smoothing. Hybrid carries expire after the market’s `maxStaleness` slots from acceptance of the last new valid base publication. This adapter calls `Op 4 UpdateOracle` via PDA `["orac", adp, bump]`. Ops: `0 InitAdapter`, `1 Crank`. |
| **EWMA Oracle** (`ewma_oracle.so`) | [`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean) | `EwoOff` (`"EWAO"`, `376 B`) | Zero-key feed-agnostic EWMA (`MODE_AFTER_HOURS = 0`) and expiring terminal settlement oracle (`MODE_TERMINAL = 1`: `LIVE → SETTLING → TERMINATED`) using `Market.premiumEwma` when live feeds are offline, with optional birth-only `ahBandBps` (`u16 @ 10`, `0` = off) directional clamp around `lastLivePrice` (`u64 @ 368`; fresh deployment model). Ops: `0 InitEwmaOracle`, `1 Crank`, `2 TriggerSettle`. |
| **PropAMM Matcher** (`matcher.so`) | [`Percolator.Matcher`](Percolator/Matcher.lean) | `PropOff` (`"MRET"`, `272 B`) | Minimal zero-custody CPI-Out PropAMM supporting `k ∈ [1..8]` multi-market batches with a half-spread discount weighted by matched, capped mark notional and immutable `allowedMarkets`. Ops: `0 InitPropAmm`, `1 UpdatePropAmm`, `2 PropAmmQuote`. |
| **Limit Matcher** (`limit_matcher.so`) | [`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean) | `BookOff` (`"MRET"`, `896 B`, `8 × 80 B` slots) | Zero-custody 8-slot personal orderbook supporting GTC/GTD, Post-Only, FOK, Reduce-Only, Price-Improve, Stop-Loss, Take-Profit, Trailing Stop, TWAP, and OCO links; authenticates top-level `TradeWithMatcher` via `Sysvar1nstructions`. Ops: `0 InitBook`, `1 PlaceOrder`, `2 FillOrders`, `3 CancelOrder`, `4 CancelAll`, `5 CrankTrailing`. |
| **Oracle AMM Matcher** (`oracle_amm_matcher.so`) | [`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean) | `AmmOff` (`"MRET"`, `1,856 B`, `8 × 184 B` slots, pre-set `cooldownSlots` + exit queue + reward counters + `minEquity`) | Zero-owner multi-market (`1..8`) adaptive GLFT + cross-asset correlated-beta + VPIN/volatility EWMA oracle-pinned AMM matcher for `TradeWithMatcher` and `PercolatorVault`. Inventory-reducing quotes are exempt from the IM entry cap but are not unconditional: every quote, reducing or not, first requires feed acceptance ([pinned-feed parse, age and confidence check](Percolator/Matchers/Impl/OracleAmmDsl.lean#L123)), so nothing is quoted without an accepted feed. Risk-increasing fills must keep `lpPfl.totalIm + max(ceil(fillNotional·imBps/10⁴), minMm) ≤ equity/10` (`AErr.imCapExceeded = 609`; per-slot `imBps` u16 @6 and `minMm` u64 @176 pinned from `Market.imBps` / `Market.minMm` at Init, #59). `lastAmmInv`/`lastAmmSide` are persisted on every authenticated fill for ANY `ewmaDecaySlots` (including legacy `0`), so reward counters (`totalFillCount`, `totalVolumeQty/Notional`, `cumActiveSlots`, `minEquity`) accrue once per real inventory change and cannot be spoofed by repeated unchanged quotes. `InitOracleAmm` rejects adapters with `FLAG_HAS_QUOTE`, `FLAG_HYBRID_AH` (#375) or `ewmaAlphaBps != 0` (#372). Ops: `0 InitOracleAmm`, `2 OracleAmmQuote`, `3 RequestAmmExit`, `4 CancelAmmExit`. |
| **Insurance Module** (`insurance_module.so`) | [`Percolator.InsuranceModule`](Percolator/InsuranceModule.lean) | `InsPoolOff` (`"INSP"`, `168 B`), `InsRecOff` (`"INSR"`, `136 B`) | Zero-key insurance (`poolKind = 0`, Core Op 8/9) and buffer (`poolKind = 1`, Core Op 24/25) LP share pool bound to `PDA([tag, mkt, cooldownSlots_le])` (with `tag = "ins_pool"` or `"buf_pool"`, always including `cooldownSlots_le` even when `0`, and appending `withdrawDelaySlots_le` as a 4th seed when `withdrawDelaySlots > 0`; both little-endian `u64`). Locks `DEAD_INS_SHARES = 1_000`, prices insurance deposits at combined `I + F`, and pays unblocked cash-only pro-rata `⌊b · I / S⌋` withdrawals (with optional deposit cooldown and queued withdrawal delay). Ops: `0 InitPool`, `1 Deposit`, `2 Withdraw`, `3 CloseReceipt`, `4 RequestWithdraw`, `5 CancelWithdraw`, `6 Forfeit`. |
| **Percolator Vault** (`percolator_vault.so`) | [`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean) | `PvOff` (`"PVLT"`, `320 B`, pre-set `withdrawDelaySlots` + `totalDeposited`/takeover counters; `296 totalPendingShares (u64)`, `304 ammExitEpoch (u64)`, `312 armedPendingShares (u64)`; 304-byte vaults from earlier builds are rejected), `VaultReceipt` (`"PVLR"`, `152 B`; bytes `4..8` hold the arm epoch at request time, `80 lastDepositSlot`, `88 pendingWithdrawShares`, `96 withdrawUnlockSlot`, `104 startSlot`, `112 withdrawRequestSlot`, `120 exitCapPayout`, `128 minShares`, `136 cumShareSlots`, `144 lastAccrualSlot`) | Zero-strategist liquidity and takeover-liquidation vault owning a core `Portfolio` via `["pvlt", vault]` PDA, locking `DEAD_PV_SHARES = 1_000`, and auto-compounding liquidation fees. Hysteresis band (#59): takeovers must leave `totalIm ≤ equity/10`, a paying `WithdrawVault` must leave `totalIm ≤ equity/5`, and zero-payout dust burns skip that gate (`VErr.imCapExceeded = 510`). Fresh deposits require the receipt signature. Existing receipts require the bound depositor’s signature. Bounty hardening: `InitVault` rejects a `vaultFeeTok` with an SPL `delegate` (@72) or `close_authority` (@128) (`VErr.feeTokBad = 505`); `SetVaultMatcher` requires `ammCtx.lpPfl == vault.vaultPortfolio` (`VErr.pflMismatch = 504`); `VaultTakeoverLiquidate` measures the REALIZED core fee (`min(maxFee, victim.availCap)`) and the victim's raw close, and requires `realizedFee >= ceil(takenQty * gap / POS_SCALE)` (`VErr.takeoverFeeShort = 516`). Ops: `0 InitVault`, `1 SetVaultMatcher`, `2 DepositVault`, `3 WithdrawVault`, `4 VaultTakeoverLiquidate`, `5 RequestWithdrawVault`, `6 CancelWithdrawVault`, `7 RequestVaultAmmExit`, `8 CancelVaultAmmExit`, `9 SettleMaturedWithdrawVault` (#194: permissionless settle of a MATURED queued request, burning the whole request and paying only an SPL account whose `owner` is `receipt.owner` and whose `mint` is `dex.quoteMint`, so an abandoned dust request cannot pin `armedPendingShares > 0` and block Op 8 forever; #367: Op 8 gates on the shares queued when Op 7 armed, and Op 2 rejects a top-up of a queued receipt). |
| **Reward Module** (`reward_module.so`) | [`Percolator.RewardModule`](Percolator/RewardModule.lean) | `RewOff` (`"REWM"`, `400 B`), `EpochOff` (`"EPCH"`, `112 B`; `claimedBids` @ 104, fresh-deployment layout), `BidOff` (`"BIDR"`, `120 B`) | Permissionless **`xy = k` virtual-reserve uniform-price batch buy-and-burn** auction module (the only `xy=k` mechanism in the suite): pulls `Market.rewardAccrued` via `Op 21 ClaimReward` (`["rewm", cfg]` PDA) and burns or dead-sinks committed SPL/Token-2022/wSOL bids. Ops: `0 InitReward`, `1 StartEpoch`, `2 SubmitBid`, `3 SettleEpoch`, `4 ClaimQuote`. |
| **Governance Module** (`governance_module.so`) | [`Percolator.GovernanceModule`](Percolator/GovernanceModule.lean) | `GovRealm` (`"GVRL"`, `88 B`), `VoteEscrow` (`"GVES"`, `88 B`), `GovProposal` (`"GVRP"`, `144 B`), `VoteRecord` (`"GVVT"`, `80 B`, canonical address of `["govr", proposal, voter]`) | Coin-weighted `50% + 1` voting with a non-custodial vote escrow. Holds no mint authority and no treasury. Its only token CPI is SPL `TransferChecked` between a voter and the realm's single escrow vault (`LockVoteCoins` / `UnlockVoteCoins`, the latter signed by PDA `["govv", realm, bump]`); `AllocVoteRecord` additionally invokes the System program; `CreateProposal`, `CastVote` and `FinalizeProposal` are CPI-free. A vote is accepted only while `nowSlot < votingEndSlot` and extends the coin lock to the end of voting. Ops: `0 InitGovRealm`, `1 LockVoteCoins`, `2 UnlockVoteCoins`, `3 CreateProposal`, `4 CastVote`, `5 FinalizeProposal`, `6 AllocVoteRecord`, `7 CloseVoteEscrow`, `8 CloseVoteRecord`, `9 CloseProposal`, `10 VetoProposal`. |
| **Incentives Module** (`incentives_module.so`) | [`Percolator.IncentivesModule`](Percolator/IncentivesModule.lean) | `IncentiveConfig` (`"INCG"`, `208 B`), `IncentiveTarget` (`"INCT"`, `144 B`), `EpochPool` (`"INCP"`, `104 B`), `ReceiptCheckpoint` (`"INCK"`, `160 B`), `AppliedProposal` (`"INCA"`, `80 B`) | Non-custodial tail-emission distributor with a birth-frozen per-epoch emission schedule and timelocked, vetoable governance activation. Its only token CPI is SPL `MintTo` in `ClaimEpoch`, signed by PDA `["incm", cfg, bump]` and bounded by the epoch pool cap; `AllocRecord` additionally invokes the System program. It reads a finalized `GovProposal` and live vault or insurance receipts read-only and never calls into those programs. Ops: `0 InitWithGenesisTargets` (called `InitIncentives` in the module header), `1 InitEpochPool`, `2 SubmitReceipt`, `3 ClaimEpoch`, `4 ApplyGovProposal`, `5 AllocRecord`, `6 CloseReceiptCheckpoint`, `7 CloseAppliedProposal`, `8 VetoPendingActivation`. |

**Test target, not one of the ten production companions:** `Percolator.EvilMatcher` → `build/evil_matcher.so` is a test-only adversarial CPI program used exclusively by the LiteSVM test harness. Do not deploy it. (`noop.so`, from `Examples.Noop` in the pinned dependency, is the second test fixture.)

---

## 5. Build & Test Commands

`lean-svm` is pinned in [`lakefile.toml`](lakefile.toml) / [`lake-manifest.json`](lake-manifest.json) (commit `b235c69b3359414ac408eecc217d630ed10cfce1`) and fetched/built automatically by Lake — no manual sibling checkout is required.

```bash
# 1. Build the typed core, Lean 4 specs & TypedHygieneCheck, compile + --certify the
#    11 production ELFs (plus the test-only evil_matcher.so and noop fixtures), run all 17
#    LiteSVM verification/fuzz suites, and run the standalone Rust/LiteSVM release tests
#    (`cargo test --release`; 106 `#[test]` functions in `boring_tests.rs`):
./scripts/build-and-test.sh

# 2. Or run the standalone Rust/LiteSVM release tests directly:
cargo test --manifest-path svm-runner/Cargo.toml --release
```

### Incentives account layouts

`IncentiveConfig` is 208 bytes. Its `weightReserve : u64` at offset 200 tracks the sum of
`targetWeightBound(activeWeight, pendingWeight, pendingActivateEpoch)` over registered targets.
Adding and rescheduling targets checks this sum against 10,000 bps. Vetoing a pending target change
releases the pending reservation while retaining its active weight.

`EpochPool` is 104 bytes: `magic@0`, `cfg@8`, `epoch@40`, `epochMintCap@48`, `totalScore@56`,
`totalMinted@64`, and `target@72`. Its canonical PDA is `["incp", target.key, epoch:u64]`.
`InitEpochPool` takes `(cfg, target, pool)` and freezes that target's weighted budget slice.
`AllocRecord` kind 0 uses `(target.key, epoch)` as its two key arguments. Receipt scores are raw
share-time within each target. Both submit and claim bind the pool to the checkpoint's target.
Thus share-price losses in one pool cannot dilute rewards of another target, and the sum of target
caps remains at most the epoch budget. These sizes and seeds require fresh accounts for this layout.
