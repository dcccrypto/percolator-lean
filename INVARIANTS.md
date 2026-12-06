# `percolator-lean` v2.2 Formal Invariants, Threat Model & Proof Catalog

Every plain-English user product-action promise (**Deposit, Withdraw, Trade, Fees & Funding, Hold/Price Speed Limit, Cross-Margin Rug Isolation, Liquidation, ADL, Collecting Winnings, Outage Exit, Provide Insurance/LP, No Admin/Frozen Rules, Exact Balance History** — covering **P1–P12**), both flagship cross-margin + bounded-fronting guarantees (**Good Market Immunity** & **Instant Fronted Profit Reuse**), constructive `Op 0 InitDex` genesis, 4-bucket vault conservation (`C + I + R + F = V ≤ T_actual`), S1(a) bankruptcy-only ADL (`mode == 1 ∨ shortfall > 0`), 100%-to-rewards trade fee routing, W1 `SanitizedTx`, W2 `CpiPolicyAgave`, W3 `AgaveExternalIxStep`, W4 frozen `LoaderLinkedTrace`, and Mainnet-parameter composition is formalized and machine-checked in Lean 4 with **0 `sorry`**, **0 custom axioms**, **0 warnings**, **0 heartbeat bumps**, and **0 unconstrained existentials**.

The verification suite lives in **[`Percolator/Verify/`](Percolator/Verify/Composition.lean)** (**18 modules**, **60,928 LoC**, **401 public theorems**, **3,166 audited kernel theorems**; audited automatically on every `lake build` by [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) via `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."` + `auditRecordLinkage` with **0 unconstrained existentials** and strictly **`[propext, Classical.choice, Quot.sound]`** ONLY). Shared SVM world-model & SDK machinery (`lean-svm` `03d9f4f`: W1–W9, `HandlerFootprint`, `ProgramTrace`, `DoStep`, `MathSpecs`, `SharePool`, `SplTokenSpecs`, `ChainLiveness`, and `Hygiene.auditRecordLinkage` — **2,751** hygiene-audited SDK theorems) lives natively in [`lean-svm`](https://github.com/aeyakovenko/lean-svm).

---

## 1. Honest Threat Model, Scope Boundary & Trusted Computing Base (TCB)

### 1.1 Honest Scope Boundaries & v2.2 Guarantees
- **Constructive Genesis & Explicit Hypotheses:** Trace theorems assume `ChainGlobalInv df c0` plus scenario-specific initial account premises (e.g., active insurance receipts, idle portfolio, healthy starting market), together with `hUnique` (`≤ 512 B` SHA-256 second-preimage resistance for `DexVault` PDA) and Ed25519 signature unforgeability. `Promises.initDex_establishes_chainGlobalInv` / `Composition.mainnet_initDex_establishes_chainGlobalInv` constructively prove `ChainGlobalInv` is non-vacuous and reachable from any clean pre-genesis chain by executing compiled `Op 0 InitDex`.
- **Global 4-Bucket Custody Conservation:** **`C + I + R + F = V ∧ V ≤ T_actual`** (not `V = T_actual`, because unsolicited SPL Token transfers into `vaultTok` strictly increase `T_actual − V`). `Dex.totalSurplus`, `Dex.feeVault`, `Dex.createFee`, and `SweepSurplus` (`Op 20`) are deleted in v2.
- **Bounded Insurance Fronting (`Market = 368 B`, `maxFrontBps@6`, `insFronted@360`):**
  - `MktOff.maxFrontBps` (birth-frozen `u16 ∈ [0..10,000]`) caps active fronting via `ChainMktFrontingInv`: `insFronted × 10,000 ≤ (insurance + insFronted) × maxFrontBps`.
  - On active, healthy (`deficitMode = 0`), non-ramping (`RAMP_FRONT_COOLDOWN = 150` slots), non-ADL'd markets, `realizeWinnerPnl` / `realizeFrontedPnl` front missing winner cash into `pfl.capital` while preserving `I + insFronted` and `C + I + R + F = V` (`Promises.fronted_profit_reusable_across_markets`).
  - `creditMarketFromLoser` repays `insFronted` **100% senior** (`repay = min(capDeb, insFronted)`) back into `Mkt.insurance` before crediting `Mkt.realizedPool`.
  - Non-donate `DepositInsurance`, `WithdrawInsurance`, and `TombstoneMarket` all enforce `insFronted == 0` (`PErr.nonzeroState = 119`), preventing LP share dilution or race exits while fronting is active.
  - When `maxFrontBps = 0`, cash `I` per-share NAV is unconditionally non-decreasing; when `maxFrontBps > 0`, combined `I + F` per-share NAV is non-decreasing whenever `MktNeverResolvedOnTrace` holds (if a market goes bankrupt and resolves with uncollected fronting, `ResolveMarket` writes off remaining `insFronted` on that market only).
- **S1(a) Bankruptcy-Only ADL (`mode == 1 ∨ shortfall > 0`) & Mandatory `minMm > 0`:** Enforced directly in `Program.handleLiquidate` and `Program.handleCreateMarket`, eliminating the Round 4 solvent-liquidation ADL pin bug that could lock `WithdrawInsurance`.
- **100% Trade Fees to Reward Pool (`0%` DEX fee, `0%` insurance trade-fee recapture):** `MktOff.rewardBps` is deleted. `creditTradeFee` routes **100%** of every trade fee directly into `Market.rewardAccrued` / `Dex.totalRewards` (`$0` to `Market.insurance`, `$0` to any DEX admin), `CreateMarket` enforces `rewardRecipient ≠ 0` whenever `tradeFeeBps > 0`, and `checkFundingCfg` enforces the wash-trading budget directly against `tradeFeeBps × SLOTS_PER_8H` at `CreateMarket`, runtime `UpdateOracle`, and `EwmaOracle`. *(Honest caveat: because `rewardRecipient` is permissionlessly specified at `CreateMarket`, traders should verify that a market's immutable `rewardRecipient` is a fair/competitive reward program rather than a creator-controlled rebate wallet.)*
- **True P1 Cross-Market Rug Isolation + Byte Linkage (Item 1, NO `hNoMktB`):** `Promises.cross_market_rug_isolation` and `Promises.good_market_users_and_insurance_immune_to_bad_market_blowup` link every `SettleRecord` directly to pre-state `Chain` bytes (`SettleRecord.linkedToChain`) and bound healthy market `G`'s cumulative shortfall purely by `Σ_{r ∈ settleRecordsG} (r.loss − r.posPnl − r.lockedMm)` — shared `freeCap` and adversarial market `R` disappear completely. `Promises.trace_oracleMarkClamped` binds every step's `|ΔmarkPrice|`, `|ΔkLong|`, and `|ΔkShort|` to `OracleMarkClamped`. *(Honest caveat: losing in rug market `R` can drain shared `freeCap` and trigger a solvent liquidation in `G`, while `G`'s `lockedMm` firewall still prevents bad debt/ADL in `G`.)*
- **True Whole-Trace P4 ADL, Fronting Write-Off Conservation & Per-User 1-ULP Bounds (Item 5):** `Promises.adl_only_on_own_market_bankruptcy_and_value_bounded` enforces `e.adlTriggered = true → 0 < e.shortfall` across every trace step, proves exact pure-`Nat` joint conservation (`sumHaircut + sumFrontWriteOff + P⁺_N + R_0 + F_N + sumLoss = P⁺_0 + R_N + F_0 + sumDust + sumGain + sumShortfall`), bounds `sumHaircut + sumFrontWriteOff + F_N ≤ R_N + sumDust + sumFirewall` from clean start when `sumGain ≤ sumLoss`, and proves **Item 5** per-user 1-ULP scaling bounds (`eff ≤ ideal ≤ eff + rawB / ADL_ONE + 1`) via `AdlScaleBound` on both sides.
- **Bounded Trade Capital Deltas Across All 5 Modes (Item 2):** `KernelSpecs.kernel_tradeCore_cap_spec`, `Promises.only_you_or_your_opted_in_matcher_can_trade`, and `Promises.account_balance_ledger_exact_and_bounded` prove `totalCap₁ ≤ totalCap₂ + settleLoss + fee + spreadPaid` on every `.signedTrade` and multi-leg `.matcherTrade` entry (linked to `markPrice`, `tradeFeeBps`, and `acctPflMktLossSum`), with zero arbitrary `capDelta` field in `BoundedStepEvent`.
- **Chain-Level Constructive `SanitizedTx` P7 & Bounded P8 Outage Exit:** `Liveness.p7_sanitized_withdraw_tx_exists` constructs an actual signed `SanitizedTx` withdrawing in 1 transaction from any `ChainWithdrawReady` state; `Liveness.can_always_exit_stale_market_bounded` bounds stale-oracle exit to `≤ OI₀ + 4` permissionless transactions. *(Honest caveat: assumes block inclusion; does not prevent leader tx-ordering/MEV; live fresh-oracle closes require a counterparty or waiting for staleness.)*
- **Prizes 1–3 vs. Prizes 4–5:** `Composition.mainnet_bounty_not_claimable` protects Prizes 1–3 (BTC/ETH insurance receipts + idle loose portfolio) given `hUnique`, `ChainGlobalInv`, and the initial receipt/portfolio state premises. Prizes 4 & 5 (cross-margin portfolio & AMM vault) are explicitly outside bounty unclaimability (claimable by design via directional moves, funding, or LVR).
- **Standalone Peripheral Proofs:** Insurance LP monotonicity is proved across the full DEX trace; `PercolatorVault` (`T6`), `OracleAmmMatcher` (`T7T8`), and `RewardModule` (`T9`, Gavel `xy=k` batch auction) are proved as standalone program specs.
- **Mode-1 Wide Close (`Op 23`):** Mode-1 reduce/close with `limitPrice ≠ 0` is intentionally unclamped to `mark ± maxMove` for outage exits (still gated by signed `limitPrice`).
- **Upgrade Authority (`A3Mu2n…`):** Outside every theorem until burned to `None` (`mainnetAllProgramsFrozen`), at which point W4 `Composition.mainnet_frozen_loaderLinked_promises` binds frozen `ProgramData` ELF bytes permanently to `Program.dispatch`.

### 1.2 Single Auditable TCB Table (`Assumptions.lean` & `MainnetFacts.lean`)

| TCB Item | Formal Status | Audit Check |
|---|---|---|
| **Lean 4 Kernel & Build-Enforced Hygiene** | `[propext, Classical.choice, Quot.sound]` | `0 sorry`, `0 warnings`, `0 bv_decide`, `0 native_decide`, `0` heartbeat bumps, `0` unconstrained existentials across all `3,166` `Percolator.Verify.*` kernel theorems (plus **2,751** shared `LeanSVM.Verify.*` theorems including `Hygiene.auditRecordLinkage`). |
| **Kernel SHA-256 & Ed25519 PDA Verification (`LeanSVM.Verify.CryptoPda`)** | **0-hyp** `mainnetDeploymentFacts`; named `hUnique` + Ed25519 | FIPS 180-4 SHA-256 + 255-bit Ed25519 curve decompression decided in-kernel (`by decide`, 0 axioms) for all 5 deployed PDAs, off-curve vault, on-curve owner, and distinct PDA list. Bounded `≤ 512 B` SHA-256 second-preimage resistance (`hUnique`) and Ed25519 signature unforgeability remain explicit cryptographic hypotheses. |
| **Shared `lean-svm` World Model (`03d9f4f`, W1–W4)** | Native `SanitizedTx`, `CpiPolicyAgave`, `AgaveExternalIxStep`, `LoaderLinkedTrace`, `HandlerFootprint`, `ProgramTrace` | Agave runtime/syscall faithfulness and SPL Token v1 handler semantics remain in the runtime TCB. |
| **Upgrade Authority** | Burn to `None` for W4 on-chain permanence | Once burned to `None` (`mainnetAllProgramsFrozen`), W4 `mainnet_frozen_loaderLinked_promises` binds frozen `ProgramData` ELF bytes permanently to `Program.dispatch`. |
| **SPL Quote Mint** | `DeploymentFacts.quoteMintKey` | Classic SPL Token v1 USDC (`Tokenkeg…`, zero Token-2022 transfer hooks/fees). |
| **Compiler Certification (`--certify`)** | 8 / 8 v2.2 production ELFs certified | `certifyLoweredProg = true`, `validateOptProgram = true`, `validateProgramRefinement = true` (0 unverified peephole rewrites). `Lower`/`Optimize` and ELF encoding remain in the compiler TCB. |

### 1.3 Certified v2.2 ELF SHA-256 Digests (`build/*.so` & `MainnetFacts.lean`)

| Program | Certified Size | sBPF Slots (`.text/8`) | v2.2 ELF SHA-256 (`build/*.so` & `MainnetFacts.lean`) |
|---|---:|---:|---|
| `percolator.so` | 102,904 B | 12,821 | `38e545d5a4735aae410e2f481d866fff2824483d0fb35f1c77df17d69cc35096` |
| `matcher.so` | 6,416 B | 760 | `ca9ca4fe52ceddffc538b23f62b3eb21a534c7437d520d8a6672795f93db069e` |
| `limit_matcher.so` | 14,832 B | 1,812 | `c53875352ae7e39c9c43787af122b59bb695b7290fdb25ef6ddee29325a7a0e5` |
| `oracle_amm_matcher.so` | 23,672 B | 2,917 | `98f73507a0fae358eb8676c8d4784cbcacdf2b34ebcec516df69b50e32a3cf77` |
| `oracle_adapter.so` | 18,656 B | 2,290 | `b5128cc9823e791c73f6991f05fa91d515f9b7b295544f7c9d0355ae4d1100de` |
| `ewma_oracle.so` | 21,984 B | 2,706 | `b50a1feac92b3f7c849222945526d4c37ad95f8788646972ca2fd5eb1d34dc3e` |
| `percolator_vault.so` | 29,640 B | 3,663 | `65da374f1ccdc33a5937b13d9697b6c211289d9d746135a310e1d8a9956fd956` |
| `reward_module.so` | 21,856 B | 2,690 | `31be16fdd2a0af4e4781b5518403440556ac83f45c47cc97762cab80b34b7e3d` |

---

## 2. Headline User Product-Action & Flagship Scenario Theorem Index

| # | User Product Action / Scenario | Generic Theorem (`Percolator.Verify.Promises`) | Mainnet-Parameter Instantiation (`Percolator.Verify.Composition`) |
|---:|---|---|---|
| **A** | **Flagship: Good Market Users & Insurance Immune to Bad Market Blow-Up** (Cross-Margin + Bounded Fronting) | `good_market_users_and_insurance_immune_to_bad_market_blowup` | `mainnet_good_market_users_and_insurance_immune_to_bad_market_blowup` |
| **B** | **Flagship: Instant Cross-Margin Profit Reuse via Bounded Fronting & Senior Repayment** | `fronted_profit_reusable_across_markets` | `mainnet_fronted_profit_reusable_across_markets` |
| **G** | **Constructive `Op 0 InitDex` Genesis** (Audit Item 4) | `initDex_establishes_chainGlobalInv` | `mainnet_initDex_establishes_chainGlobalInv` |
| 1 | **Deposit & Vault Custody** (P7 custody / Prize 3) | `deposit_credited_and_vault_solvent` | `mainnet_deposit_credited_and_vault_solvent` |
| 2 | **Withdraw in 1 Tx** (P7 `SanitizedTx` liveness + T2 auth) | `withdraw_above_im_in_one_tx` | `mainnet_withdraw_above_im_in_one_tx` |
| 3 | **Trade & Opted-In Matcher Bounds** (P10 + Item 2 Δcap bound) | `only_you_or_your_opted_in_matcher_can_trade` | `mainnet_only_you_or_your_opted_in_matcher_can_trade` |
| 4 | **Trade Fees & Funding** (P5 + 100%-rewards + `T10` + `T5`) | `trade_fee_and_funding_bounded` | `mainnet_trade_fee_and_funding_bounded` |
| 5 | **Hold a Position / Price Speed Limit** (P3 + K=4 blackout + Item 1 `OracleMarkClamped`) | `price_speed_limit_and_survival` | `mainnet_price_speed_limit_and_survival` |
| 6 | **Cross-Margin Rug Isolation** (TRUE P1, no `hNoMktB`, Item 1 byte-linked `SettleRecord`) | `cross_market_rug_isolation` | `mainnet_cross_market_rug_isolation` |
| 7 | **Liquidation** (P2 + S1(a) Mode 0/1 separation) | `liquidation_only_below_mm_with_capped_fee` | `mainnet_liquidation_only_below_mm_with_capped_fee` |
| 8 | **ADL, Fronting Write-Off & Per-User 1-ULP Bounds** (TRUE whole-trace P4 + S1(a) + Item 5) | `adl_only_on_own_market_bankruptcy_and_value_bounded` | `mainnet_adl_only_on_own_market_bankruptcy_and_value_bounded` |
| 9 | **Collecting Winnings** (P9 deficit escrow + pro-rata) | `winnings_paid_prorata_no_queue_jumping` | `mainnet_winnings_paid_prorata_no_queue_jumping` |
| 10 | **Oracle / Exchange Outage Exit** (P8 `≤ OI₀ + 4` txs) | `outage_exit_bounded_slots_and_txs` | `mainnet_outage_exit_bounded_slots_and_txs` |
| 11 | **Provide Insurance / LP / Vault / AMM / Rewards** (P11 cash & `I + F` NAV + `T6/T7T8/T9`) | `lp_no_dilution_or_self_trade_drain` | `mainnet_lp_no_dilution_or_self_trade_drain` |
| 12 | **No Admin / Frozen Rules** (P6 + `maxFrontBps` frozen + dead ops) | `market_rules_frozen_no_admin` | `mainnet_market_rules_frozen_no_admin` |
| 13 | **Exact Balance History** (P12 non-tautological ledger + Items 1 & 2) | `account_balance_ledger_exact_and_bounded` | `mainnet_account_balance_ledger_exact_and_bounded` |
| W1 | **Atomic Multi-Instruction `SanitizedTx` Lift** (`ProgramTrace`) | `sanitized_multiIx_preserves_promises` | `mainnet_sanitized_multiIx_preserves_promises` |
| W4 | **Frozen BPF Loader `LoaderLinkedTrace` Lift** | `frozen_loaderLinked_preserves_promises` | `mainnet_frozen_loaderLinked_promises` |
| B1–3 | **Prizes 1–3 Bounty Corollary** | — | `mainnet_bounty_not_claimable` |
| NV | **0-Hypothesis Non-Vacuity Witnesses** | — | `mainnet_nonvacuous_deployment`, `mainnet_nonvacuous_agave_matcher_cpi`, `HandlerFramesC.concrete_succeeding_agave_matcher_witness` |
