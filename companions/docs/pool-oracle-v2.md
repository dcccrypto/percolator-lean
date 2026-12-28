# `Companions.PoolOracle` v2 Design, Audit Strikes & 90%-LP Economics

Base commit: `3d40f044` (`percolator-lean#113`, branch `rw/pools-chain`).

## 1. Independent Verification of `gem-attack-pooloracle-1228` on `3d40f044` (What Stood, What Was Struck)

Every test from `gem-attack-pooloracle-1228` was re-executed locally on the certified `3d40f044` ELF (`17a7f77b78d5...`, `54,504 B`) in LiteSVM (`PROVEN`), alongside a direct code and 637-pool fixture audit (`READ`).

- **Confirmed (`PROVEN`)**:
  - `ATK-01`: Raydium CLMM/CPMM `auxAcc` bypass defaults `feeBp = 25` (`GUWFT7bb..` 1 bp CLMM cap `$38 -> $962`, 25.3× instantly); PumpSwap + 1 bp CLMM shared-aux collision forces 25 bp (`$17 -> $440`).
  - `ATK-02`: 1-slot `+5%` push pins `conf = (max - min) / 2 = 250 bp > 200 bp` for 70 slots (`28 s`).
  - `ATK-03a/b/d/e`: `UpdateDepth` omits `requireStandaloneTx`; JLP 1-of-14 subsetting inflates depth 11× (`$1,486 -> $16,336`); ascending scan below `curTick` falsely zeroes a healthy `$200k` Whirlpool with 1 out-of-range LP; Zeno ramp freeze stalls `minHourDepthUsd` at `$3,000` under 1 s calls when `low1h = $30k`.
  - `ATK-04`: 2-pool `d0 + d1` (`$10k + $10M -> cap $11,011`) lets pushing only `$10k` `+2%` move mean `+1%` (`$1` swap fee vs `$110` 1-side / `$220` 2-swing gain) and `+2.1%` (`$0.26`) freeze the feed.
  - `ATK-05`: 1 pool `> MAX_PRICE` hard-reverts 3-pool `Crank` (`POErr 1411`); 1 closed/reclaimed pool permanently bricks the feed (`POErr 1405`).
  - `ATK-06`: N1 `$5` revival at `$3` regains 1/3 vote after 2 cranks 300 slots apart (`liveMask = 7`).
  - `ATK-07`: Honest keeper locked out at `slot + 1` (`POErr 1404`); `minSamp = 5` starvation drops `K_need` to 3.
  - `#114` wire mismatch (`FeedRelay.readPush` / `PoolOrders.feedLimit` hardcode `PushFeed` `576 B`), `T+1` unchanged on 90% of slots, `nearMark` 1% rejects 22.3% (Active) / 76.7% (Wild).
- **Struck / Corrected (`PROVEN`/`READ`)**:
  1. **Token-2022 extension IDs & pool count**: The attack script misnumbered Token-2022 `ExtensionType` 22–27, reporting 43 unknown `"Ext(27)"` entries. Verified against `LeanSVM/Token2022.lean`, `ty = 27` is **`PausableAccount`** (the account extension for `Pausable = 26`). Also `38` is Token-2022 **vaults** with `TransferFeeAmount`, not pools (`37` unique pools; `83` unique pools total across `TransferFeeAmount` / `TransferHookAccount` / `PausableAccount`).
  2. **`ATK-03c` overwrite speed overstated**: In `ATK-03c`, after `UpdateDepth` drops a 1-tick pool to `$0`, 13 `Crank`s over 66 min restore `countedDepth` to `$2M` but `minHourDepthUsd` ramps only to `$33,888` (`cap = $37`), not `$2M` immediately (full `$2M` takes ~10 h of unwalked `Crank`s, though a *fresh* unwalked pool starts immediately at `$2M` / `$2,200` cap).
  3. **`ATK-07` starvation `K_need` overstated for canonical 7-sample feeds**: On `minSamples = 7`, a 150-slot starvation gap still requires `7` fresh samples before publishing, so `K_need` remains `4`, not `3`. It drops to `3` (or `2`) only on feeds configured with `minSamples = 5` (or `3`).
  4. **`ATK-02` 3-pool nuance**: Moving `median3` on a 3-pool feed for 1 slot requires pushing **2 pools**, not 1 (on a 1-pool feed it requires 1 pool; on a 2-pool feed pushing 1 pool is capped at `+2%` -> `50 bp` conf).
  5. **Section 2 90%-LP math omissions**: The attack report (a) ignored `limPrice`'s 10% / 150-slot rate limit (4 cranks = 40 slots gives `+2.67%`, not `+10%`, unless `limSlot` was starved 150 slots), (b) used `20%` gross double-swing instead of exact `δ + δ/(1+δ) = 19.09%`, (c) only modeled Raydium AMM v4 (`5.2 bp`) instead of all 6 DEXes, and (d) missed the **tighter binding 90%-LP strategy** (withdrawing 90% LP first to avoid protocol fees and pushing only the remaining 10% honest pool to close an existing long).

## 2. Summary of v2 Repairs

1. **Per-pool mandatory config (`POErr 1412` / `1408`)**: `Crank` takes `4` accounts per pool `(pool, va, vb, aux)` (`5 + 4 * numPools` total). `decodeDexLayout` initializes `outFeeBp = 0` (never defaults to `25`), hard-reverts on caller-supplied `aux` pubkey mismatch (`amm_config` for Raydium CPMM/CLMM, `global_config` for PumpSwap), and reads PumpSwap fee directly from `global_config` (`lp_fee_bp + protocol_fee_bp`).
2. **2-pool counted depth & 90%-LP cap**: `countedDepthU(2, d0, d1, _) = 2 * min(d0, d1)`. `capOfUsdU(D, feeBp, kNeed) = min($20,000, floor(kNeed * min(feeBp, 25) * D / 250_000))` where `kNeed = (minSamples + 1) / 2`.
3. **Whole, standalone, non-overwritten `UpdateDepth` + exact downward walk + Zeno fix**:
   - Enforces `requireStandaloneTx` (`SysvarInstructions`).
   - Enforces exact contiguous ascending `±25%` tick-array coverage (`expLo .. expHi`, `numTa == numExp <= 16`; Raydium empty slots allowed only when `tick_array_bitmap@904` bit == `0`; Raydium tick slot indices verified).
   - Replaces the buggy ascending lower-tick subtraction with an exact single-pass signed `i128` prefix-sum downward walk (`dnMin = clamp0(curL - (pref - minPref))`).
   - Persists `walkedDepth[3]` and `walkedSlot[3]` (`DEPTH_WALK_TTL = 9,000` slots). `Crank` uses `min(spotDepth, walkedDepth)` for CLMM/Whirlpool (`0` if unwalked or expired), never overwriting walked depth, and `UpdateDepth` only counts pools with `liveMask` bit set.
   - Fixes Zeno ramp freeze: `depthRampTs` advances only when `step > 0` or `low1h <= prevMin`.
4. **Fault-tolerant pool liveness**: Caller pubkey forgery (`pool`, `va`, `vb`, `aux`) hard-reverts (preventing fake-kill griefing), while genuine on-chain failures of pinned accounts (closed/reclaimed owner, truncated data, bad discriminator, `px == 0`, `px > MAX_PRICE`, `u384` overflow, frozen/emptied vault, disallowed Token-2022 extension) map to `Dead.*` (`Dead.closed`, `Dead.badToken = 6`, `Dead.badPrice = 7`) so 1 bad pool never halts a 3-pool feed. Dead pools are excluded from `minFee`.
5. **Trimmed confidence**: After Knuth's 16-comparator sort in `lowerMedianU`, `trimmedConfU` drops the single min and single max when `freshCnt >= 5` (`(sorted[n-2] - sorted[1]) / 2`), making `conf` completely immune to any 1-slot outlier.
6. **Sustained real-depth revival**: On 3-pool feeds, a dead pool regains its vote only after `>= 300` slots **and** `>= 10` consecutive spaced cranks each observing `effDepth >= max($10,000, minHourDepth / 4)`. Any dip resets probation.
7. **Token-2022 mint & vault filtering**: `InitFeed` verifies all unique mint accounts (`decimals` match + rejects `TransferFeeConfig`, `TransferHook`, `Pausable`, `ScaledUiAmount`, `PermanentDelegate`, `InterestBearingConfig`, `NonTransferable`, `Confidential*`, `PermissionedBurn`, unknown `>= 28`; allows `MetadataPointer`/`TokenMetadata`/group extensions). `readVaultSoft` scans Token-2022 vault TLV on every read and marks `TransferFeeAmount`, `TransferHookAccount`, `PausableAccount`, `NonTransferableAccount`, `Confidential*`, or malformed TLV as `Dead.badToken = 6` (allows `ImmutableOwner`, `MemoTransfer`, `CpiGuard`).

## 3. Attacker Owns 90% of Pool Liquidity: Safe Cap Table, Unsafe Depths & Honest Markets Refused

### Assumptions (`ASSUMED` / `READ`)
- Constant-product / constant-`L` round-trip swap fee per pushed slot (`δ = +10%`, Jito bundle, **zero arbitrageurs**, **zero Jito tips**, **0% perp fees** for worst-case bound; plus realistic **1.1% Percolator round-trip fee** column):
  - `F_rt(D, f, δ) = f · (D / 2) · δ / √(1 + δ)` (`0.047673 · f · D` at `δ = 10%`).
- Exact on-chain protocol fee share `p` (`READ` from recorded mainnet configs): Raydium AMM v4 `12%` (`3/25 bp`, 90% LP pays `5.20 bp`), Orca Whirlpool `13%` (90% LP pays `0.217 · f`), Raydium CPMM/CLMM `16%` (`0.244 · f`), PumpSwap/Meteora `20%` (`0.280 · f`).
- **Two 90%-LP strategies** over `K = 4` pushed slots (`minSamples = 7`, worst-case starved `limPrice` allowing full `+10%` move):
  - **Strategy 1 (Keep 90% LP in, double-swing `close C long + open C short`)**:
    - Cost: `4 · (0.10 + 0.90·p) · f · (D/2) · δ/√(1+δ)` (`≥ 0.03966 · f · D` on AMM v4).
    - Max gross gain (`0%` perp fee): `C · (δ + δ/(1+δ)) = 0.19091 · C`.
    - Break-even cap: `C_S1 = 0.2078 · f · D` (AMM v4), `0.2437 · f · D` (CPMM/CLMM), `0.2797 · f · D` (PumpSwap/Meteora).
  - **Strategy 2 (Withdraw 90% LP at $0 fee, push remaining 10% honest pool at full `f`, close existing `C` long + open `0.10·C` short — TIGHTER BINDING CONSTRAINT across all 6 DEXes!)**:
    - Cost: `4 · f · (0.10·D/2) · δ/√(1+δ) = 0.01907 · f · D` (independent of protocol share `p`!).
    - Max gross gain (`0%` perp fee): `C · (δ + 0.10·δ/(1+δ)) = 0.10909 · C`.
    - Break-even cap: `C_S2 = 0.1748 · f · D` (universal across all 6 DEXes!).
- **v2 cap**: `cap_v2(D, f, K) = min($20,000, floor(K · min(f_bp, 25) · D / 250_000))` = **`0.16 · f · D`** at `K = 4` (`0.04% · D` at `25 bp`), strictly below BOTH `C_S1` and `C_S2` at every depth!

### Table 1: Safe Cap vs 90%-LP Attack Cost & Gain (`25 bp` pool, `K = 4`, `δ = +10%`, `$0` Jito tips)

| Depth `D` | v1 cap | **v2 cap** | S1 cost (AMM 5.2bp) | S1 gain (0% fee) | S2 cost (10% pool) | S2 gain (0% fee) | S2 net (1.1% fee) | Max safe cap (S2, 0% fee) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `$10k` | `$11` | **`$4`** | `$0.99` | `$0.76` | `$0.48` | `$0.44` | `$0.39` | `$4.3` |
| `$25k` | `$27` | **`$10`** | `$2.48` | `$1.91` | `$1.19` | `$1.09` | `$0.97` | `$10.9` |
| `$50k` | `$55` | **`$20`** | `$4.96` | `$3.82` | `$2.38` | `$2.18` | `$1.94` | `$21.8` |
| `$100k` | `$110` | **`$40`** | `$9.92` | `$7.64` | `$4.77` | `$4.36` | `$3.88` | `$43.7` |
| `$125k` | `$137` | **`$50`** | `$12.40` | `$9.55` | `$5.96` | `$5.45` | `$4.85` | `$54.6` |
| `$250k` | `$275` | **`$100`** | `$24.79` | `$19.09` | `$11.92` | `$10.91` | `$9.70` | `$109.2` |
| `$500k` | `$550` | **`$200`** | `$49.58` | `$38.18` | `$23.84` | `$21.82` | `$19.40` | `$218.5` |
| `$1M` | `$1,100` | **`$400`** | `$99.16` | `$76.36` | `$47.67` | `$43.64` | `$38.80` | `$437.0` |
| `$2M` | `$2,200` | **`$800`** | `$198.32` | `$152.73` | `$95.35` | `$87.27` | `$77.59` | `$874.0` |
| `$5M` | `$5,500` | **`$2,000`** | `$495.80` | `$381.82` | `$238.37` | `$218.18` | `$193.98` | `$2,185` |
| `$10M` | `$11,000` | **`$4,000`** | `$991.60` | `$763.64` | `$476.73` | `$436.36` | `$387.96` | `$4,370` |
| `$20M` | `$20,000` | **`$8,000`** | `$1,983.20` | `$1,527.27` | `$953.46` | `$872.73` | `$775.93` | `$8,740` |
| `$50M` | `$20,000` | **`$20,000`** | `$4,958.01` | `$3,818.18` | `$2,383.66` | `$2,181.82` | `$1,939.82` | `$20,000` |

*(For lower-fee tiers, scale cap proportionally by `feeBp / 25`: e.g. at `10 bp` Meteora `cap_v2 = 0.016% · D`; at `1 bp` CLMM/Orca `cap_v2 = 0.0016% · D` = `$16` per `$1M` depth.)*

### For Which Depths Is There No Safe Cap At All?

1. **Zero-fee pools (`f = 0 bp`, 6/637 mainnet pools: 2 Raydium CPMM + 4 Meteora scheduler)**: `C_safe = $0` at **every** depth (no safe cap without relying on external Jito tips).
2. **Below minimum-viable market OI (`C_min`)**:
   - `C_min = $1` (non-zero integer USD cap): **no safe cap** for `D < $2,500` (`25 bp`), `< $6,250` (`10 bp`), `< $62,500` (`1 bp`).
   - `C_min = $50` (smallest usable market): **no safe cap** for `D < $125,000` (`25 bp`), `< $312,500` (`10 bp`), `< $3,125,000` (`1 bp`).
   - `C_min = $100`: **no safe cap** for `D < $250,000` (`25 bp`), `< $625,000` (`10 bp`), `< $6,250,000` (`1 bp`).
   - `C_min = $500`: **no safe cap** for `D < $1,250,000` (`25 bp`), `< $3,125,000` (`10 bp`), `< $31,250,000` (`1 bp`).
3. **100% single-owner LP (or 100% active-tick owner on CLMM/Whirlpool)**: As `α → 100%`, Strategy 2's remaining honest depth `(1 - α)·D → $0`, so **no positive cap is safe at any depth** on a single-pool feed (closing `α → 100%` requires multi-pool feeds with independent LPs or locked LP).

### Table 2: Honest Mainnet Markets Refused (637 Recorded Mainnet Pools, `READ` / `PROVEN`)

| DEX | Total | Bad Token-2022 | `0 bp` fee | Clean | `cap_v2 >= $50` | `>= $100` | `>= $250` | `>= $500` | `>= $1,000` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Raydium AMM v4 | 109 | 0 | 0 | 109 | 108 | 74 | 44 | 23 | 12 |
| Raydium CPMM | 103 | 21 | 2 | 80 | 41 | 23 | 14 | 12 | 8 |
| Raydium CLMM | 99 | 27 | 0 | 72 | 18 | 13 | 5 | 5 | 2 |
| Orca Whirlpool | 109 | 29 | 0 | 80 | 27 | 20 | 8 | 4 | 2 |
| PumpSwap | 99 | 2 | 0 | 97 | 16 | 13 | 7 | 3 | 2 |
| Meteora DAMM v2 | 118 | 4 | 4 | 110 | 4 | 3 | 2 | 2 | 1 |
| **All 637 pools** | **637** | **83** | **6** | **548** | **214** | **146** | **80** | **49** | **27** |

- Among the **311 clean pools with spot depth `>= $50,000`**: requiring `cap_v2 >= $50` refuses **97 honest pools (31.2%)**; requiring `cap_v2 >= $100` refuses **165 honest pools (53.1%)**; requiring `cap_v2 >= $500` refuses **262 honest pools (84.2%)** — almost all `1 bp` CLMM/Whirlpool pools (52/99 Raydium CLMM, 29/109 Orca Whirlpool) and all `$50k–$124k` `25 bp` pools are excluded. For concentrated pools, walked `±25%` depth is even smaller than spot depth (e.g. `jlp` drops `$16.3k -> $4,954`), refusing further pools.

## 4. Build Certification, Red-Before / Green-After & 14 Self-Attacks Against v2 (`PROVEN`)

- **Certified v2 ELF** (`companions/build/percolator_pool_oracle.so`):
  - SHA-256: `317931b7c13817d641a3713b0439190b40ca79f75983c2e49dcd953a3336faa8` (`59,536 B`, 7,400 BPF instructions, 66 helpers, 464 B stack frame, 0 B heap alloc).
  - Certificates: `translation = CERTIFIED`, `lower = CERTIFIED`, `opt = CERTIFIED (458 verified pass steps)`, `refinement = CERTIFIED (0 unverified peephole rewrites)`; `PoolOracleModel.lean` and `PoolOracleVerify.lean` compile with zero `sorry`.
- **Red-Before / Green-After (`e2e/pool-oracle-v2-e2e.ts`)**:
  - Against baseline `3d40f044` ELF (`17a7f77b...`): **0 GREEN, 13 RED**.
  - Against v2 ELF (`317931b7...`): **13 GREEN, 0 RED**.
  - **637 real mainnet pools**: **554 clean pools exact last-digit price match** (median `ReadOne` CU: 18,005–29,220; max 41,640) + **83 Token-2022 fee/hook/pausable pools refused (`Dead.badToken = 6`)**, 0 unexpected failures (`637/637`).
  - **Real mainnet `UpdateDepth` (v2)**: `cashcat` (1 array, 44,825 CU, `$2,028`), `jto_thin` (1 array, 46,063 CU, `$9,932`), `pyth` (2 arrays, 64,767 CU, `$234,534`, cap `$46`), `jlp` (14 arrays, 75,941 CU, `$4,954`).
- **14 New Adversarial Self-Attacks on v2 (`e2e/pool-oracle-v2-selfattack.ts`) — 14/14 BLOCKED/EXACT**:
  1. `NEW-01`: Token-2022 exotic mint extensions (`ScaledUiAmount(25)`, `Pausable(26)`, `PermanentDelegate(12)`, `Unknown(29)`, truncated TLV, non-zero 1B tail) -> all `ERR 1406`.
  2. `NEW-02`: `InitFeed` decimals lie (`1406`), `base == quote` (`1402`), duplicate mint account -> all rejected.
  3. `NEW-03`: Caller pubkey forgery fake-kill griefing on 3-pool `Crank` (`fakeAux=1412`, `fakeVault=1407`, `fakePool=1405`) -> hard-reverts instead of faking `Dead.*`.
  4. `NEW-04`: Raydium CLMM `tick_array_bitmap` spoof on `pyth` (`1410`) + Orca empty tick-array slot (`1410`) -> rejected.
  5. `NEW-05`: Corrupted Raydium tick index inside valid tick array (`1410`) -> rejected.
  6. `NEW-06`: Instant spot-drain clamp (`$200k -> $20`) + `9,000`-slot `walkedDepth` TTL expiry (`-> $0`) -> exact.
  7. `NEW-07`: Dead/reviving pool depth smuggling via `UpdateDepth` -> stores `walkedDepth[1]` without inflating live `countedDepth`.
  8. `NEW-08`: Relative revival depth floor (`$200k < $500k` stays dead `mask=5`) + hit-9 dip resets probation (`reviveHits=1`).
  9. `NEW-09`: Dual-tail `+500%/-90%` trimmed to `0 bp`; exact 2-same-side-outlier boundary measured (`250 bp`, doubling attacker DoS cost vs v1; residual bound documented).
  10. `NEW-10`: Same-second double-ramp & clock rollback (`nowTs < rampTs`) -> `minHourDepth` stays `$100,000`.
  11. `NEW-11`: Live `0 bp` pool zeroes cap (`$0`), while dead `0 bp` pool does not poison healthy `25 bp` pools (`$200`).
  12. `NEW-12`: Compiled v2 cap beats BOTH 90%-LP strategies across `minSamples = 3, 5, 7` even at 0% perp fee & `$0` Jito tips.
  13. `NEW-13`: Frozen or Token-2022-fee `SolPool` fails closed (`ERR 1409`).
  14. `NEW-14`: Signed `i128` negative-prefix downward walk across `curTick = 0` (`pref` dipping to `-150B`) -> exact `$80,000`.
- **Residual Risks (Explicit)**:
  - **2 same-side outliers** within 150 slots still widen trimmed `conf` (doubles DoS cost vs v1; moving to 2-sided trim on 7 samples would leave only 3 inner points).
  - **100% single-owner LP** on a 1-pool feed still cannot be priced safely at any positive cap (requires multi-pool feeds with independent LPs or locked LP).
  - **Keeper slot-starvation** (`minSampleGap` DoS): a griefing keeper paying tx fees every `minSampleGap` slots can still race honest keepers; mitigated only by multi-keeper submission or slot-leader competition, not on-chain state.
  - **Read-bounds certificate**: `lean-svm --certify` reports `read-bounds: NOT CERTIFIED` (same as v1 `3d40f044`), and handler-level Lean proofs are stated in `docs/pool-oracle-v2-proof-statements.md` for future proof work.
