# `percolator-lean` v2 Formal Invariants, Threat Model & Proof Catalog

Every plain-English user product-action promise (**Deposit, Withdraw, Trade, Fees & Funding, Hold/Price Speed Limit, Cross-Margin Rug Isolation, Liquidation, ADL, Collecting Winnings, Outage Exit, Provide Insurance/LP, No Admin/Frozen Rules, Exact Balance History** — covering **P1–P12**), 4-bucket vault conservation (`C + I + R + F = V ≤ T_actual`), S1(a) bankruptcy-only ADL (`mode == 1 ∨ shortfall > 0`), S2 per-market fee split (`0%` DEX admin fee), W1 `SanitizedTx`, W2 `CpiPolicyAgave`, W3 `AgaveExternalIxStep`, W4 frozen `LoaderLinkedTrace`, and 1-hypothesis Mainnet-Beta composition is formalized and machine-checked in Lean 4 with **0 `sorry`**, **0 custom axioms**, **0 warnings**, **0 heartbeat bumps**, and **0 unconstrained existentials**.

The verification suite lives in **[`Percolator/Verify/`](Percolator/Verify/Composition.lean)** (**18 modules**, **49,818 LoC**, **347 public theorems** / 993 declarations; **3,116** kernel theorems audited automatically on every `lake build` by [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) via `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."` with **0 unconstrained existentials** and strictly **`[propext, Classical.choice, Quot.sound]`** ONLY). All 32 legacy duplicate proof files (`UserSecurity.*`, `DispatchCore`, 16 `Chain*` files, `T4Fronting`, `UserPromises*`, `BoundedLedger`, etc.) have been removed and shared SVM world-model & SDK machinery (W1–W9 + `DoStep`, `MathSpecs`, `SharePool`, `SplTokenSpecs`, `ChainLiveness`, **2,567** hygiene-audited theorems) lives natively in [`lean-svm`](https://github.com/aeyakovenko/lean-svm).

---

## 1. Honest Threat Model, Scope Boundary & Trusted Computing Base (TCB)

### 1.1 Honest Scope Boundaries
- **Global 4-bucket custody conservation:** **`C + I + R + F = V ∧ V ≤ T_actual`** (not `V = T_actual`, because unsolicited SPL Token transfers into `vaultTok` strictly increase `T_actual − V`). `Dex.totalSurplus`, `Dex.feeVault`, `Dex.createFee`, and `SweepSurplus` (`Op 20`) are deleted in v2.
- **S1(a) Bankruptcy-Only ADL (`mode == 1 ∨ shortfall > 0`) & Mandatory `minMm > 0`:** Enforced directly in `Program.handleLiquidate` and `Program.handleCreateMarket`, fixing the Round 4 solvent-liquidation ADL pin bug that could lock `WithdrawInsurance`.
- **100% Trade Fees to Reward Pool (`0%` DEX fee, `0%` insurance trade-fee recapture):** `MktOff.rewardBps` is deleted (`Market = 360 B`). `creditTradeFee` routes **100%** of every trade fee directly into `Market.rewardAccrued` / `Dex.totalRewards` (`$0` to `Market.insurance`, `$0` to any DEX admin), `CreateMarket` enforces `rewardRecipient ≠ 0` whenever `tradeFeeBps > 0`, and `checkFundingCfg` enforces the wash-trading budget directly against `tradeFeeBps × SLOTS_PER_8H` at `CreateMarket`, runtime `UpdateOracle`, and `EwmaOracle`. Custom reward programs can distribute yield/points to insurance depositors independently without touching core DEX code.
- **True P1 Cross-Market Rug Isolation (NO `hNoMktB`):** `Promises.cross_market_rug_isolation` bounds market `B`'s cumulative shortfall purely by `Σ_{r ∈ settleRecordsB} (r.loss − r.posPnl − r.lockedMm)` — shared `freeCap` and other markets disappear completely. *(Honest caveat: losing in rug market `R` can drain shared `freeCap` and trigger a solvent liquidation in `B`, while `B`'s `lockedMm` prevents bad debt/ADL in `B`.)*
- **True Whole-Trace P4 ADL & Value-Haircut Conservation:** `Promises.adl_only_on_own_market_bankruptcy_and_value_bounded` enforces `e.adlTriggered = true → 0 < e.shortfall` across every trace step, proves exact pure-`Nat` whole-trace value conservation, and bounds cumulative haircuts by `R_N + sumDustB + sumShortfallB ≤ R_N + sumDustB + sumFirewallB`.
- **Chain-Level Constructive `SanitizedTx` P7 & Bounded P8 Outage Exit:** `Liveness.p7_sanitized_withdraw_tx_exists` constructs an actual signed `SanitizedTx` withdrawing in 1 transaction from any `ChainWithdrawReady` state; `Liveness.can_always_exit_stale_market_bounded` bounds stale-oracle exit to `≤ OI₀ + 4` permissionless transactions. *(Honest caveat: assumes block inclusion; does not prevent leader tx-ordering/MEV; live fresh-oracle closes require a counterparty or waiting for staleness.)*
- **Non-Tautological Bounded Balance Ledger (P10 & P12):** `Spec.BoundedStepEvent` has **zero arbitrary `capDelta` field** — every entry in `Promises.BoundedLedgerChain` carries its proved on-chain bound (`±amt`, firewall loss, `CompiledLiqTriggerAndFee`, `MatcherFillBounds`, exact pro-rata payout) and telescopes to exact `totalCap_N − totalCap_0`.
- **Prizes 1–3 vs. Prizes 4–5:** `Composition.mainnet_bounty_not_claimable` protects Prizes 1–3 (BTC/ETH insurance receipts + idle loose portfolio) using only 1 hypothesis (`hUnique`). Prizes 4 & 5 (cross-margin portfolio & AMM vault) are explicitly outside bounty unclaimability (claimable by design via directional moves, funding, or LVR).
- **Standalone Peripheral Proofs:** Insurance LP monotonicity is proved across the full DEX trace; `PercolatorVault` (`T6`), `OracleAmmMatcher` (`T7T8`), and `RewardModule` (`T9`) are proved as standalone program specs.
- **Mode-1 Wide Close (`Op 23`):** Mode-1 reduce/close with `limitPrice ≠ 0` is intentionally unclamped to `mark ± maxMove` for outage exits (still gated by signed `limitPrice`).
- **Upgrade Authority (`A3Mu2n…`):** Outside every theorem until burned to `None` (`mainnetAllProgramsFrozen`), at which point W4 `Composition.mainnet_frozen_loaderLinked_promises` binds frozen `ProgramData` ELF bytes permanently to `Program.dispatch`.

### 1.2 Single Auditable TCB Table (`Assumptions.lean` & `MainnetFacts.lean`)

| TCB Item | Formal Status | Audit Check |
|---|---|---|
| **Lean 4 Kernel & Build-Enforced Hygiene** | `[propext, Classical.choice, Quot.sound]` | `0 sorry`, `0 warnings`, `0 bv_decide`, `0 native_decide`, `0` heartbeat bumps, `0` unconstrained existentials across all **3,116** `Percolator.Verify.*` kernel theorems (plus **2,567** shared `LeanSVM.Verify.*` theorems). |
| **Kernel SHA-256 & Ed25519 PDA Verification (`LeanSVM.Verify.CryptoPda`)** | **0-hyp** `mainnetDeploymentFacts`; **1-hyp** `hUnique` | FIPS 180-4 SHA-256 + 255-bit Ed25519 curve decompression decided in-kernel (`by decide`, 0 axioms) for all 5 deployed PDAs, off-curve vault, on-curve owner, and distinct PDA list. Only bounded ≤ 512 B SHA-256 second-preimage resistance (`hUnique`) and Ed25519 signature unforgeability remain as named crypto hypotheses. |
| **Shared `lean-svm` World Model (W1–W4)** | Native `SanitizedTx`, `CpiPolicyAgave`, `AgaveExternalIxStep`, `LoaderLinkedTrace` | Agave runtime/syscall faithfulness and SPL Token v1 handler semantics remain in the runtime TCB. |
| **Mainnet Upgrade Authority** | Outside theorems until burned (`A3Mu2n…`) | W4 `mainnet_frozen_loaderLinked_promises` activates permanently once `mainnetAllProgramsFrozen` holds on all 4 `ProgramData` accounts. |
| **SPL Quote Mint** | `DeploymentFacts.quoteMintKey` | Classic SPL Token v1 USDC (`Tokenkeg…`, zero Token-2022 transfer hooks/fees). |
| **Compiler Certification (`--certify`)** | 8 / 8 production ELFs certified | `certifyLoweredProg = true`, `validateOptProgram = true`, `validateProgramRefinement = true` (0 unverified peephole rewrites). `Lower`/`Optimize` and ELF encoding remain in the compiler TCB. |

### 1.3 Certified v2 ELF SHA-256 Digests (`MainnetFacts.lean`)

| Program | Certified Size | Insns | Stack | v2 ELF SHA-256 (`build/*.so` & `MainnetFacts.lean`) |
|---|---:|---:|---:|---|
| `percolator.so` | 100,536 B | 12,525 | 864 B | `b259fb8ca9cc351aa3d643dc1a463f5bc5db8e7ee2597f0eacf70694ba587d2a` |
| `matcher.so` | 6,416 B | 760 | 72 B | `ca9ca4fe52ceddffc538b23f62b3eb21a534c7437d520d8a6672795f93db069e` |
| `limit_matcher.so` | 14,832 B | 1,812 | 312 B | `96a8c70f133030a4ee7c1d9fd7447bbe2e1355088d541fe63ce65e17e0bde058` |
| `oracle_amm_matcher.so` | 23,672 B | 2,917 | 392 B | `c5fd347caa6b355b0064530b42ec6816b23b654ce9c5eb0274d7e8c2aaaf607a` |
| `oracle_adapter.so` | 18,656 B | 2,290 | 544 B | `c92e7b41b1a5d19576d001c5d51add6903114b381ec40c014624ddec0b69bd53` |
| `ewma_oracle.so` | 21,984 B | 2,706 | 312 B | `8cfbb9e79f015f03df742b68863f1533d179851a46b4c4a6417fea8387ed3be2` |
| `percolator_vault.so` | 29,640 B | 3,663 | 2,032 B | `d20eb9eebea95bd53658def520e5ecee37e67e05dc8868e629494b32e7d88192` |
| `reward_module.so` | 21,856 B | 2,690 | 704 B | `a3e99306d9138c2bb5a1a316f7eea51234195470d91bbd106431016e19cf046c` |

---

## 2. Headline User Product-Action Theorem Index

| # | User Product Action | Generic Theorem (`Percolator.Verify.Promises`) | Mainnet Instantiation (`Percolator.Verify.Composition`) |
|---:|---|---|---|
| 1 | **Deposit & Vault Custody** (P7 custody / Prize 3) | `deposit_credited_and_vault_solvent` | `mainnet_deposit_credited_and_vault_solvent` |
| 2 | **Withdraw in 1 Tx** (P7 `SanitizedTx` liveness + T2 auth) | `withdraw_above_im_in_one_tx` | `mainnet_withdraw_above_im_in_one_tx` |
| 3 | **Trade & Portfolio Authority** (P10) | `only_you_or_your_opted_in_matcher_can_trade` | `mainnet_only_you_or_your_opted_in_matcher_can_trade` |
| 4 | **Trade Fees & Funding** (P5 + S2 + `T10` + `T5`) | `trade_fee_and_funding_bounded` | `mainnet_trade_fee_and_funding_bounded` |
| 5 | **Hold a Position / Price Speed Limit** (P3 + K=4 blackout) | `price_speed_limit_and_survival` | `mainnet_price_speed_limit_and_survival` |
| 6 | **Cross-Margin Rug Isolation** (TRUE P1, no `hNoMktB`) | `cross_market_rug_isolation` | `mainnet_cross_market_rug_isolation` |
| 7 | **Liquidation** (P2 + S1(a) Mode 0/1 separation) | `liquidation_only_below_mm_with_capped_fee` | `mainnet_liquidation_only_below_mm_with_capped_fee` |
| 8 | **ADL & Haircut Bound** (TRUE whole-trace P4 + S1(a)) | `adl_only_on_own_market_bankruptcy_and_value_bounded` | `mainnet_adl_only_on_own_market_bankruptcy_and_value_bounded` |
| 9 | **Collecting Winnings** (P9 deficit escrow + pro-rata) | `winnings_paid_prorata_no_queue_jumping` | `mainnet_winnings_paid_prorata_no_queue_jumping` |
| 10 | **Oracle / Exchange Outage Exit** (P8 `≤ OI₀ + 4` txs) | `outage_exit_bounded_slots_and_txs` | `mainnet_outage_exit_bounded_slots_and_txs` |
| 11 | **Provide Insurance / LP / AMM / Rewards** (P11 + `T6/T7T8/T9`) | `lp_no_dilution_or_self_trade_drain` | `mainnet_lp_no_dilution_or_self_trade_drain` |
| 12 | **No Admin / Frozen Rules** (P6 + dead ops) | `market_rules_frozen_no_admin` | `mainnet_market_rules_frozen_no_admin` |
| 13 | **Exact Balance History** (P12 non-tautological ledger) | `account_balance_ledger_exact_and_bounded` | `mainnet_account_balance_ledger_exact_and_bounded` |
| W1 | **Atomic Multi-Instruction `SanitizedTx` Lift** | `sanitized_multiIx_preserves_promises` | `mainnet_sanitized_multiIx_preserves_promises` |
| W4 | **Frozen BPF Loader `LoaderLinkedTrace` Lift** | `frozen_loaderLinked_preserves_promises` | `mainnet_frozen_loaderLinked_promises` |
| B1–3 | **Prizes 1–3 Mainnet Bounty Corollary** | — | `mainnet_bounty_not_claimable` |
| NV | **0-Hypothesis Non-Vacuity Witnesses** | — | `mainnet_nonvacuous_deployment`, `mainnet_nonvacuous_agave_matcher_cpi`, `HandlerFramesC.concrete_succeeding_agave_matcher_witness` |
