# On-Chain Pool Oracle (`Companions.PoolOracle`, ROADM-001)

Permissionless on-chain price and depth oracle reading Solana DEX pools directly without off-chain price signing keys.

## 1. Supported Pool Readers (6 DEX Kinds, Exact Parity with `oracle-keeper/src/lean/price/pools.ts`)

| `dex` | Kind | Program ID | Size / Discriminator | Key Checks |
|---|---|---|---|---|
| `0` | Raydium AMM v4 | `675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8` | `752 B`, status `== 6` | Decimals @32/40, owed PnL @192/200, vaults @336/368, mints @400/432, fee @176/184 |
| `1` | Raydium CPMM | `CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C` | `637 B`, `DISC_STATE` | Pause bit 2 @329, protocol+fund+creator fees @341/357/397 & @349/365/405, fee config @8 |
| `2` | Raydium CLMM | `CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK` | `1544 B`, `DISC_STATE` | Swap-off bit 4 @389, `L` @237, `sqrtPriceX64` @253, `tick` @269, fee config @9 |
| `3` | Orca Whirlpool | `whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc` | `653 B`, `DISC_WHIRL` | `L` @49, `sqrtPriceX64` @65, `tick` @81, fee @45 |
| `4` | PumpSwap | `pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA` | `211/243/300/301 B`, `DISC_POOL` | `global_config` PDA halt bits @56 (`0x18`), signed `i128` `virtualB` @245 (price only, not depth) |
| `5` | Meteora DAMM v2 | `cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG` | `1112 B`, `DISC_POOL` | `poolType <= 1` @484, `status == 0` @481, `L = u128@360 >> 64`, `sqrtMin/Max/Price` @424/440/456 |

- Every pool read verifies **exact pinned pool address, DEX program owner, size, discriminator, mint pair (both orientations), decimals, vault addresses, SPL Token / Token-2022 ownership, vault mints, and vault frozen state (`d[108] == 2`)** on every `Crank`.
- Arithmetic uses exact 384-bit (`6 × UInt64`) stack integers with exact mathematical round-half-up (`2 * rem >= den`). Zero floating point, zero heap.
- Verified on **637 real mainnet pool accounts** (slot 486808293) against `oracle-keeper/src/lean/price/pools.ts`: **637 / 637 exact last-digit equality (0 diffs)**.

## 2. On-Chain Price Rule & Defenses

1. **Anti-flash-loan / anti-same-tx push (`SysvarInstructions`)**: `Crank` enforces `requireStandaloneTx`: only `PoolOracle` (at `curIdx`, proving zero CPI wrapper) and optional `ComputeBudget` instructions may appear in the transaction (`POErr 1403`).
2. **Minimum slot gap (`minSampleGap`, canon `6..60`, default `10` slots ≈ 4 s)**: rejects same-slot or rapid-fire cranks (`POErr 1404`).
3. **Multi-pool aggregation & dead-pool rule (`oracle-keeper#618` + `N1` revival cooldown)**:
   - 1 pool: its price; 2 pools: mean iff `(hi - lo) * 20_000 <= maxSpreadBps * (lo + hi)`; 3 pools: `median3`.
   - A dead pool (closed/halted/empty/frozen/0-liq) loses its vote; 2-pool and 3-pool feeds **never fall back to 1 pool**.
   - On 3-pool feeds, a pool that died must remain alive for `REVIVE_SLOTS = 300` slots (~2 min) before regaining its vote, blocking the `$5` dead-pool revival hijack (`price-dead-1227` N1).
4. **Multi-slot ring-buffer median (`RING_SIZE = 7`, `minSamples = 5..7`, `minSpanSlots = 30..40`, `maxWindowSlots = 150`)**:
   - Output `rawPrice` is the **lower median** of fresh spaced samples. A 1-slot, 2-slot, or 3-slot push (out of 7) moves `rawPrice` by **0 bps**.
5. **Rate limiter (`limPrice` at PushFeed offset `512`)**: exact `PushFeedLimit` clamp (**max 10% per 150 slots**).
6. **On-chain depth & OI cap (`countedDepthUsd`, `minHourDepthUsd`, `capUsd` at offset `528`)**:
   - Counted depth = sum of smallest `⌊n/2⌋ + 1` pools (dead pool = `$0`).
   - Meteora DAMM v2 applies exact `[sqrtMin, sqrtMax]` range adjustment in `Crank`; Raydium CLMM and Orca Whirlpool walk verified tick arrays (`pool_id` + discriminator + owner checked) in Op 3 `UpdateDepth` (up to 16 tick arrays per tx; fine-tick pools like `nopal` with 52 tick arrays exceed single-tx account limits and require chunked depth or off-chain depth brake).
   - 12 × 5-min rolling 1-hour minimum bucket: drops immediately on drain, ramps at most 10%/hr.
   - `capUsd = min($20,000, floor(11 * min(feeBp, 25) * minHourDepthUsd / 250_000))` — **purely on-chain depth × fee** (no off-chain 24h volume term, which would make 1 bp CLMM pools profitable to Jito-bundle!).

## 3. Formal Proofs (`Companions.PoolOracleModel`, `Companions.PoolOracleVerify`)

Zero `sorry`, standard axioms only:
- `layout_valid`: exact PushFeed-compatible offsets (`limPrice=512`, `limSlot=520`, `capUsd=528`, `aggTime=536`), zero overlap.
- `spreadOkU_eq`, `median3U_eq`, `limitU_eq`, `countedDepthU_eq`, `capOfUsdU_eq`: overflow-free equivalence of compiled `UInt64` code to `Nat` spec.
- `median3N_one_corrupt`, `aggPoolsN_no_fallback`, `countedDepthN_dead_mono_{0,1,2}`, `limitN_step_tenth`.
- `compiled_cap_below_attack_cost`: `2 * 10_000 * capOfUsdU(D, f) ≤ f * D` — even a single-slot zero-arb Jito push costs more in swap fees than max PnL at `capUsd`, and a 4-slot median push costs `> 4.5×` max PnL.

## 4. Measured Compute Units (LiteSVM, Certified ELF)

Certified sBPF v3 ELF (`build/percolator_pool_oracle.so`): **54,504 B**, 6,771 instructions, 0 B heap alloc, 448 B stack frame (`translation`, `lower`, `opt` [420 passes], and `refinement` all certified; SHA-256 `17a7f77b78d5e22a01689c6495b6269c888a6fef1b8510e8fb1e4ce92b353be6`).

| Operation | Median CU (USDC) | Median CU (SOL-quoted) | p95 CU (SOL-quoted) |
|---|---:|---:|---:|
| `ReadOne` Raydium AMM v4 | 11,570 | 20,226 | 21,296 |
| `ReadOne` Raydium CPMM | 12,326 | 19,804 | 20,770 |
| `ReadOne` Raydium CLMM | 27,951 | 38,054 | 39,136 |
| `ReadOne` Orca Whirlpool | 26,022 | 35,204 | 38,507 |
| `ReadOne` PumpSwap | 14,546 | 17,612 | 20,856 |
| `ReadOne` Meteora DAMM v2 | 23,444 | 25,740 | 34,433 |
| `InitFeed` (3 pools) | 1,081 | — | — |
| `Crank` 1-pool (AMM v4 USDC / PumpSwap SOL) | 14,717 | 22,399 | — |
| `Crank` 2-pool (AMM + Orca, median) | 36,066 | — | — |
| `Crank` 3-pool (full 7-sample median + limiter + cap) | 59,490 | — | — |
| `UpdateDepth` (1..2 Raydium CLMM tick arrays: `cashcat`/`pyth`) | 44,770–62,010 | — | — |
| `UpdateDepth` (1..14 Orca Whirlpool fixed/dynamic tick arrays: `jto_thin`/`jlp`) | 42,905–73,597 | — | — |

## 5. Attack Cost vs Profit & Honest Latency Cost

- **All 31 on-chain attack checks passed** on the certified ELF (`e2e/pool-oracle-500-e2e.ts`): same-tx flash loan / swap (`POErr 1403`), `<minSampleGap` same-slot (`POErr 1404`), +200% push across 1–3 spaced samples (0 bps move), sustained 60-slot push (`limPrice` clamped `+2.01%`), emptied/zero-liq/frozen/closed/halted across all 6 DEXes, no 2→1 fallback, N1 `$5` dead-pool revival cooldown (300 slots), fake pool owner (`1405`), spoofed vault mint (`1407`), and foreign tick array (`1410`).
- **Critical volume-cap finding (`e2e/pool-oracle-attack-sim.ts`)**: keeping an off-chain 24h volume term in `capUsd` on a 1 bp CLMM (`$500k` depth, `$3M` vol → `capOff=$1,522`) makes a 4-slot Jito push **profitable (`cost=$17.8` vs `bring=$152.2`)**. Removing the volume term and deriving `capUsd` purely from on-chain depth × fee (`capOn=$22`, formally proven in `compiled_cap_below_attack_cost`) makes every tier strictly unprofitable (`cost=$17.8` vs `bring=$2.2` on 1 bp CLMM; `4.5×–9×` loss across `$100k`–`$20M` 25 bp markets).
- **Honest latency cost vs today's off-chain 3.2 s fast lane** (120-min Monte Carlo):
  - **Calm (0.5%/min)**: 5-med gap 6 sl adds **+2.8 s** (6.0 s total, p95 27.2 bp vs 22.2 bp); 7-med gap 10 sl adds **+10.8 s** (14.0 s total, p95 41.3 bp vs 36.2 bp for today's 12.4 s 20 s robot mean).
  - **Wild (5%/min + 8% jumps)**: 5-med gap 6 sl p95 raw error 381 bp (vs 253 bp fast lane / 607 bp 20 s robot); 7-med gap 10 sl p95 745 bp (`limPrice` p95 992 bp vs 904 bp for today's robot).
  - **Cherry-picking cranker** (alone, 0 honest keepers, +10 sl window): +6.2 bp calm / +61.6 bp wild median bias (eliminated whenever any honest keeper cranks every `minSampleGap`).
