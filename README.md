# `percolator-lean` — Formally Verified Realizable Cross-Margin Perpetuals DEX on Solana

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This repository, on-chain programs, and formal proofs are provided **strictly for educational and research purposes**. This code has **not** undergone an independent third-party security audit and is **not** intended for production deployment or handling real user funds. Provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`percolator-lean` is a minimal, composable, **zero-operator-key**, formally verified Solana perpetuals DEX written in **Lean 4** and compiled directly to zero-heap **sBPF v3** (`e_flags = 3`) bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm) (which provides the shared reusable SVM world-model & verification SDK `LeanSVM.Verify` W1–W9 + `DoStep`, `MathSpecs`, `SharePool`, `SplTokenSpecs`, and `ChainLiveness` — **2,567** hygiene-audited theorems).

---

## 1. What a User Gets (Plain-English Promises)

When you deposit collateral and trade perpetuals on an exchange, you really only expect two things:

1. **You only lose money when you bet the wrong direction against the price** *(plus the explicit, birth-frozen costs of playing: trade fee, funding, and liquidation fee if you fall below maintenance margin).*
2. **Your profit is only haircut when your market doesn't have enough losers to cover all the winners** *(and when that happens, it is isolated to your market and shared pro-rata so nobody jumps the queue).*

Every safety promise below is proved directly on the compiled Lean 4 program (`Percolator.Program.dispatch`) and **universally quantified over all actions of all other users** — any finite sequence of transactions (`PercolatorAgaveTrace`) mixing all 21 live opcodes + dead opcodes called by anyone with any inputs, arbitrary external matcher CPIs under `CpiPolicyAgave` (even adversarial matcher code), arbitrary external Solana programs (`AgaveExternalIxStep`: SPL Token, System Program, third-party DeFi), lifted to atomic signed multi-instruction Agave transactions (**W1** `MessageLayer.SanitizedTx`) and frozen BPF Loader v3 bytecode (**W4** `ProgramDataExec.LoaderLinkedTrace`).

### Honest Exceptions to Those Two Expectations (Read First)

- **Explicit frozen costs:** Trade fees, funding (if you are on the crowded side), and capped liquidation fees (if your margin falls below MM — including if a loss in another cross-margined market drains your shared free collateral and pushes a healthy leg below MM).
- **Opted-in matcher fills:** If you explicitly bind a `matcherCtx ≠ 0` on your portfolio to act as a passive LP, that matcher can fill your portfolio within the core DEX's spread & margin checks.
- **Oracle truth & transaction ordering:** The proofs enforce the per-slot oracle *speed limit*, not that an oracle authority reports the true external spot price; liveness theorems hold from any state meeting their preconditions assuming block inclusion and do not prevent leader tx-ordering/MEV.
- **Upgrade key burn:** "Rules can never change" holds permanently on-chain once the BPF Loader v3 upgrade authority is burned to `None` (`mainnetAllProgramsFrozen`); until burned, the upgrade key (`A3Mu2n…`) remains in the TCB.

### Product-Action Promise Breakdown (All 13 Headline Theorems)

All 13 promises are proved generically in [`Percolator/Verify/Promises.lean`](Percolator/Verify/Promises.lean) and instantiated for Solana Mainnet-Beta in [`Percolator/Verify/Composition.lean`](Percolator/Verify/Composition.lean) using **0-hypothesis kernel-decided PDA / Ed25519 derivations** (`LeanSVM.Verify.CryptoPda`) and **only 1 cryptographic hypothesis** (`hUnique`: ≤ 512 B SHA-256 second-preimage resistance for the `DexVault` PDA).

| User Action | Plain-English Promise | Real-World Failure Ruled Out | Lean Theorem (`Promises.lean` / `Composition.lean`) | Scope & Honest Caveat |
|---|---|---|---|---|
| **1. Deposit** | Every dollar in the exchange is backed 1-to-1 in the off-curve vault PDA (`C + I + R + F = V ≤ vaultSplAmount`, no SPL delegate). If you deposit and stay idle (no open positions, no matcher enabled, no signature), nobody can touch or shrink your balance against all actions of all other users. | FTX commingling; fractional reserves; idle balance theft. | [`deposit_credited_and_vault_solvent`](Percolator/Verify/Promises.lean) / [`mainnet_deposit_credited_and_vault_solvent`](Percolator/Verify/Composition.lean) | Unsolicited SPL token transfers into the vault can raise `T_actual` above `V` (`V ≤ T_actual`). |
| **2. Withdraw** | Whenever your total collateral minus your withdrawal stays at or above your initial margin (with fresh oracles), you have a concrete signed `SanitizedTx` that withdraws in **1 transaction** with zero revert; every withdrawal strictly requires your wallet signature. | Exchange withdrawal halts; unauthorized outflows. | [`withdraw_above_im_in_one_tx`](Percolator/Verify/Promises.lean) / [`mainnet_withdraw_above_im_in_one_tx`](Percolator/Verify/Composition.lean) | Assumes block inclusion and fresh oracle slots for active legs (`ChainWithdrawReady`); does not prevent MEV ordering another tx ahead of yours. |
| **3. Trade** | Without your signature, nobody can withdraw your funds, close your account, open signed trades, or change your `owner`/`matcherCtx`. Any non-signing change to your positions or collateral can *only* come from: (a) a matcher you explicitly opted into (within core fill/spread bounds), (b) a below-MM liquidation, (c) own-market PnL/dead-leg settlement, or (d) post-outage wind-down/claim. | Account takeover; unauthorized fills; stealth delegate hijacks. | [`only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Promises.lean) / [`mainnet_only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Composition.lean) | Op 23 mode-1 reduce with `limitPrice ≠ 0` intentionally allows wide outage closes (still gated by signed `limitPrice`). |
| **4. Fees & Funding** | Every market's trade fee, reward recipient, and funding cap are permanently frozen at market creation. **100% of every trade fee** routes directly into `Market.rewardAccrued` / `Dex.totalRewards` — **$0** to `Market.insurance` and **$0** to any DEX admin — so insurance deposits can never self-recapture wash-trade fees to game funding, and custom reward programs can distribute yield/points however they want. Per-slot funding is bounded by the birth-checked 8-hour rate cap against `tradeFeeBps × SLOTS_PER_8H`. | Mid-position fee hikes; hidden admin skimming; insurance-recapture funding hacks; runaway funding spikes. | [`trade_fee_and_funding_bounded`](Percolator/Verify/Promises.lean) / [`mainnet_trade_fee_and_funding_bounded`](Percolator/Verify/Composition.lean) | If `fundingCfg = 0`, the market's `oracleAuth` controls external `fundE6` within `maxAllowed − |Δmark|`. Traders should verify that a market's immutable `rewardRecipient` is a fair/competitive reward program. |
| **5. Hold a Position** | A market's `oracleAuth`, `maxMoveBps`, `imBps`, and `mmBps` are permanently frozen. Every oracle update strictly advances the slot and clamps mark moves to `≤ oldPrice × maxMoveBps / 10,000` (halved on consecutive slots). Positions opened at IM survive clamped steps above MM, and under a 4-slot minority-leader blackout (`< 3.81%` 5-slot move at `75 bps/slot`), incur zero bad debt. | Flash-crash cascades; same-slot oracle sandwiches. | [`price_speed_limit_and_survival`](Percolator/Verify/Promises.lean) / [`mainnet_price_speed_limit_and_survival`](Percolator/Verify/Composition.lean) | Trusts `oracleAuth` within the speed limit; empty markets (`OI = 0`) snap immediately by design. |
| **6. Cross-Margin Across Markets** | **True rug isolation (no `hNoMktB`):** Even if another market `R` blows up and wipes 100% of every cross-margined trader's shared free collateral to zero, `R` can **never** inject bad debt or trigger ADL in your healthy market `B`. Any shortfall in `B` is strictly bounded by `B`'s own `Σ (loss − posPnl − lockedMm)` (shared `freeCap` and other markets disappear completely). | Mango Markets cross-collateral contagion; Binance unified-account depeg. | [`cross_market_rug_isolation`](Percolator/Verify/Promises.lean) / [`mainnet_cross_market_rug_isolation`](Percolator/Verify/Composition.lean) | Losing in `R` *can* drain your shared `freeCap` and trigger a *solvent* liquidation in `B`; `B`'s `lockedMm` firewall still prevents `R` from causing bad debt/ADL in `B`. |
| **7. Liquidation** | You can only be liquidated on a leg when below MM (or already bankrupt). Solvent liquidations (`mode = 1`) require `shortfall = 0` and never trigger ADL; bankruptcy liquidations (`mode = 0`) require `shortfall > 0`. Fees are capped & deficit-scaled, your other 7 legs are untouched byte-for-byte, and collateral loss never exceeds `freeCap + that leg's lockedMm`. | Wick liquidations; solvent-liquidation ADL bugs; cross-leg fee raids. | [`liquidation_only_below_mm_with_capped_fee`](Percolator/Verify/Promises.lean) / [`mainnet_liquidation_only_below_mm_with_capped_fee`](Percolator/Verify/Composition.lean) | S1(a) enforces `mode == 1 ∨ shortfall > 0` on-chain, eliminating the live `WithdrawInsurance` pin bug. |
| **8. ADL (Auto-Deleveraging)** | **Whole-trace ADL bound:** Across every step of a market's life, ADL can **only** trigger on a step with actual bankruptcy (`shortfall > 0`) in that exact market — never on solvent liquidations or unrelated markets. Cumulative ADL/haircut value satisfies an exact pure-`Nat` conservation identity and is bounded by that market's own realized pool, dust, and own-market bankruptcy shortfall. | Arbitrary winner clawbacks; unbacked ADL cascades. | [`adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Promises.lean) / [`mainnet_adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Composition.lean) | Proved across the entire multi-transaction trace linked directly to the Promise 6 firewall bound. |
| **9. Collecting Winnings** | When a market enters deficit mode while positions remain open, winner payouts are escrowed so early winners cannot drain the pool ahead of others. When resolved or haircut, payouts round down pro-rata (`⌊p × R / T⌋`): early claimers can never dilute later claimers, and total payouts never exceed the pool. | Bank-run queue jumping; delayed/unbacked profit payouts. | [`winnings_paid_prorata_no_queue_jumping`](Percolator/Verify/Promises.lean) / [`mainnet_winnings_paid_prorata_no_queue_jumping`](Percolator/Verify/Composition.lean) | Floor-division rounding dust weakly favors remaining claimants. |
| **10. Oracle / Exchange Outage** | If a market's oracle dies, anyone can permissionlessly wind it down, force-close pairs, resolve, claim pro-rata, and withdraw in **`≤ OI₀ + 4`** compiled transactions. An unrelated dead market can never block you from exiting or withdrawing from healthy markets. | Exchange/API outages; stuck positions on dead feeds. | [`outage_exit_bounded_slots_and_txs`](Percolator/Verify/Promises.lean) / [`mainnet_outage_exit_bounded_slots_and_txs`](Percolator/Verify/Composition.lean) | Covers stale/outage exit and flat 1-tx collateral exit; closing a position on a live fresh market requires a counterparty or waiting for staleness. |
| **11. Provide Insurance / LP** | Non-signing insurance LPs keep exact share counts, monotone per-share NAV, and non-decreasing floored redemption across the full DEX trace (insurance never absorbs bad debt). Standalone vault, AMM, and reward proofs enforce `DEAD_PV_SHARES = 1_000` anti-inflation, full `edgeBps` on non-reducing AMM fills, and batch-auction solvency. | ERC-4626 share inflation; silent insurance drain; AMM edge truncation. | [`lp_no_dilution_or_self_trade_drain`](Percolator/Verify/Promises.lean) / [`mainnet_lp_no_dilution_or_self_trade_drain`](Percolator/Verify/Composition.lean) | Insurance LP monotonicity is full-trace; `PercolatorVault`, `OracleAmmMatcher`, and `RewardModule` are proved as standalone program specs. AMM LPs still face directional/stale-quote LVR by design. |
| **12. No Admin / Frozen Rules** | DEX and market birth parameters are permanently immutable once created, `MAGIC_CLOSED` accounts can never be revived, and all deleted admin opcodes (Core `1, 3, 20, ≥ 24`, `OracleAdapter` `2–4`, `OracleAmmMatcher` `1, 3`) unconditionally fail. | Admin delisting/settle-price picks; silent parameter changes; account revival. | [`market_rules_frozen_no_admin`](Percolator/Verify/Promises.lean) / [`mainnet_market_rules_frozen_no_admin`](Percolator/Verify/Composition.lean) | Bytecode-upgrade immutability activates via **W4** [`mainnet_frozen_loaderLinked_promises`](Percolator/Verify/Composition.lean) once the BPF Loader upgrade key (`A3Mu2n…`) is burned to `None`. |
| **13. Your Balance History** | Between any two blocks where your account is active, every single change to your total collateral decomposes into a concrete list of typed, bounded events (`BoundedLedgerChain` — zero arbitrary `capDelta`) whose net sum equals `totalCap_end − totalCap_start` to the exact atom. | Unexplained balance drift; accounting leaks. | [`account_balance_ledger_exact_and_bounded`](Percolator/Verify/Promises.lean) / [`mainnet_account_balance_ledger_exact_and_bounded`](Percolator/Verify/Composition.lean) | Ties all 12 promises above into a single telescoping per-account accounting equation. |

### W1 / W4 Lifts, Bounty Corollary & TCB

- **W1 Multi-Instruction `SanitizedTx` Lift:** [`mainnet_sanitized_multiIx_preserves_promises`](Percolator/Verify/Composition.lean) lifts `ChainGlobalInv` and all trace-level promises across arbitrary atomic signed multi-instruction Agave transactions (`execMultiIxTx`).
- **W4 Frozen BPF Loader Lift:** [`mainnet_frozen_loaderLinked_promises`](Percolator/Verify/Composition.lean) links frozen `ProgramData` ELF bytes (`mainnetAllProgramsFrozen`) directly to `Program.dispatch` execution.
- **Prizes 1–3 Bounty Corollary:** [`mainnet_bounty_not_claimable`](Percolator/Verify/Composition.lean) proves Prizes 1–2 (BTC/ETH insurance receipts) and Prize 3 (idle loose portfolio) are protected against all non-owner-signed traces using only 1 hypothesis (`hUnique`). **Prizes 4 & 5** (cross-margin portfolio & AMM vault) are explicitly excluded as claimable by design through honest directional price moves, funding, or LVR.
- **0-Hypothesis Non-Vacuity Witnesses:** [`mainnet_nonvacuous_deployment`](Percolator/Verify/Composition.lean) (kernel-decided PDA derivations & curve checks) and [`concrete_succeeding_agave_matcher_witness`](Percolator/Verify/HandlerFramesC.lean) (concrete `CpiPolicyAgave` matcher CPI returning `0`, mutating lamports & reallocating `+10,240 B`).
- **Trusted Computing Base (TCB):**
  1. Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` only — `0 sorry`, `0 warnings`, `0` custom axioms, `0 bv_decide`, `0 native_decide`, `0` heartbeat bumps, `0` unconstrained existentials enforced on every `lake build` by `HygieneCheck`).
  2. `lean-svm` compiler backend (`Lower`/`Optimize` + ELF encoding; all 8 production ELFs pass `lean-svm build --certify` with `validateProgramRefinement = true` and 0 unverified peephole rewrites).
  3. Agave runtime/syscall faithfulness (`LeanSVM.Verify` W1–W4), classic SPL Token v1 USDC (`Tokenkeg…`), Ed25519 signature unforgeability, ≤ 512 B SHA-256 second-preimage resistance for `DexVault` (`hUnique`), and burning the mainnet BPF Loader upgrade authority (`A3Mu2n…`).

---

## 2. Proof Suite Map (`Percolator/Verify/` — 18 Modules, 3,116 Audited Kernel Theorems)

Built directly on native `LeanSVM.Verify` W1–W9 + `DoStep`, `MathSpecs`, `SharePool`, `SplTokenSpecs`, and `ChainLiveness` (**2,567** shared theorems in `../lean-svm`), with **0** legacy `UserSecurity.*` duplication and automatic build-enforced auditing via [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean):

| Module | LoC | Public Thms | Role |
|---|---:|---:|---|
| [`Assumptions.lean`](Percolator/Verify/Assumptions.lean) | 503 | 35 | `PercolatorTCB`, `DeploymentFacts`, W1 `Ed25519CryptoAssumptions`, compact 128 B/360 B `FieldSpan` layouts, dead-op rejection |
| [`MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean) | 344 | 13 | Concrete 0-hyp `mainnetDeploymentFacts`, 1-hyp `mainnetPercolatorTCB`, v2.1 ELF SHA-256 constants, W4 `LoaderLinkedTrace` freeze helpers |
| [`Spec.lean`](Percolator/Verify/Spec.lean) | 1,118 | 30 | 4-bucket `ChainDexConserved` (`C+I+R+F = V ≤ T`), `SharePool.ReceiptPoolBounded` receipts, S1(a) `ChainMktNoBankruptcyNoAdl`, `BoundedStepEvent`, unified `ChainStepSummary` |
| [`KernelSpecs.lean`](Percolator/Verify/KernelSpecs.lean) | 5,230 | 87 | Compiled specs for all 12 shared internal kernels (3-line 100%-to-rewards `creditTradeFee`, `computeBuiltInFunding`, `settleFirewallLoss`, `realizeWinnerPnl`, `applyAdlToSide`, `settleAndRefreshLeg`, `tradeCore`, etc.) |
| [`HandlerFramesA.lean`](Percolator/Verify/HandlerFramesA.lean) | 7,085 | 8 | Compiled `ChainStepSummary` + market lifecycle for Ops `0, 2, 4, 5, 6, 7, 8, 9` (via `SplTokenSpecs` + `SharePool` + `DoStep`) |
| [`HandlerFramesB.lean`](Percolator/Verify/HandlerFramesB.lean) | 15,278 | 8 | Compiled `ChainStepSummary` + market lifecycle for Ops `10–17` (incl. S1(a) Mode 0/1 `Liquidate` via `SharePool` + `InputCpiSpecs`) |
| [`HandlerFramesC.lean`](Percolator/Verify/HandlerFramesC.lean) | 9,264 | 8 | Compiled `ChainStepSummary` + market lifecycle for Ops `18, 19, 21, 22, 23` (W2 `CpiPolicyAgave` Op 23 + 0-hyp realloc matcher witness) + dead ops |
| [`HandlerFrames.lean`](Percolator/Verify/HandlerFrames.lean) | 299 | 1 | Master 21-op + dead-op `dispatch_chainStepSummary` discharging `PercolatorDispatchStepSummary` |
| [`T2OutflowAuth.lean`](Percolator/Verify/T2OutflowAuth.lean) | 562 | 7 | Compiled 4-site SPL outflow authorization (`Op 7, 9, 12, 21`) & S1(a) `Op 12` mode separation |
| [`T5OracleAuth.lean`](Percolator/Verify/T5OracleAuth.lean) | 840 | 12 | Compiled `handleUpdateOracle` speed-limit, 3-arg `checkFundingCfg`, survival slots, dead ops in `OracleAdapter` / `OracleAmmMatcher` |
| [`T6ShareMath.lean`](Percolator/Verify/T6ShareMath.lean) | 198 | 8 | `PercolatorVault` anti-inflation (`DEAD_PV_SHARES = 1_000`), no round-trip profit (via `LeanSVM.Verify.SharePool`), owner-gated withdraw |
| [`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean) | 1,106 | 27 | K=4 blackout (`< 381 bps`), compiled `oracleAmmQuoteBody` full-edge & Pyth-staleness bounds (`T8G/H/I`) |
| [`T9RewardModule.lean`](Percolator/Verify/T9RewardModule.lean) | 673 | 6 | `RewardModule` Gavel $xy=k$ batch auction conservation, solvency, quiet-epoch cap & `SplTokenSpecs` SPL transfer proof |
| [`T10Rounding.lean`](Percolator/Verify/T10Rounding.lean) | 588 | 17 | Compiled rounding monotonicity via `LeanSVM.Verify.MathSpecs` + 100%-to-rewards `creditTradeFee` conservation |
| [`Liveness.lean`](Percolator/Verify/Liveness.lean) | 3,506 | 11 | Constructive 1-tx `SanitizedTx` withdrawal (via `LeanSVM.Verify.ChainLiveness`), bounded outage exit (`≤ OI₀ + 4` txs), dead-market non-interference |
| [`Promises.lean`](Percolator/Verify/Promises.lean) | 2,485 | 47 | Single-pass trace folds, all 13 plain-English user product-action headline theorems, W1 `SanitizedTx` & W4 `LoaderLinkedTrace` lifts |
| [`Composition.lean`](Percolator/Verify/Composition.lean) | 720 | 22 | Mainnet-Beta instantiation of all 13 promises, W1/W4 lifts, Prizes 1–3 bounty corollary & 0-hyp non-vacuity witnesses |
| [`HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) | 19 | — | Build-enforced `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."` (`3,116` theorems audited) |
| **Total (`Percolator/Verify/`)** | **49,818** | **347** | **993 declarations (`3,116` kernel theorems audited), 0 `sorry`, 0 warnings, 0 unconstrained existentials** |

---

## 3. Certified Program Suite (8 sBPF v3 Binaries, 0 B Heap, 0 B `.rodata`)

| Program | Certified `.so` Size | sBPF Insns | Stack | Heap | `--certify` (`validateProgramRefinement`) | Certified ELF SHA-256 |
|---|---:|---:|---:|---:|---|---|
| **[`Percolator.Program`](Percolator/Program.lean)** (Core DEX) | **100,536 B** | 12,525 | 864 B | 0 B | **CERTIFIED** (1,002 opt steps, 0 unverified rewrites) | `b259fb8ca9cc351a…` |
| **[`Percolator.Matcher`](Percolator/Matcher.lean)** (CPI-Out PropAMM) | **6,416 B** | 760 | 72 B | 0 B | **CERTIFIED** (246 opt steps, 0 unverified rewrites) | `ca9ca4fe52ceddff…` |
| **[`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean)** (Orderbook) | **14,832 B** | 1,812 | 312 B | 0 B | **CERTIFIED** (366 opt steps, 0 unverified rewrites) | `96a8c70f133030a4…` |
| **[`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean)** (Oracle AMM) | **23,672 B** | 2,917 | 392 B | 0 B | **CERTIFIED** (266 opt steps, 0 unverified rewrites) | `c5fd347caa6b355b…` |
| **[`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean)** (Oracle Bridge) | **18,656 B** | 2,290 | 544 B | 0 B | **CERTIFIED** (178 opt steps, 0 unverified rewrites) | `c92e7b41b1a5d195…` |
| **[`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean)** (After-Hours / Terminal) | **21,984 B** | 2,706 | 312 B | 0 B | **CERTIFIED** (254 opt steps, 0 unverified rewrites) | `8cfbb9e79f015f03…` |
| **[`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean)** (LP Vault) | **29,640 B** | 3,663 | 2,032 B | 0 B | **CERTIFIED** (510 opt steps, 0 unverified rewrites) | `d20eb9eebea95bd5…` |
| **[`Percolator.RewardModule`](Percolator/RewardModule.lean)** (Buy & Burn) | **21,856 B** | 2,690 | 704 B | 0 B | **CERTIFIED** (445 opt steps, 0 unverified rewrites) | `a3e99306d9138c2b…` |
| **Total (9 program files, 8,541 LoC, 61 inline pub thms)** | **8 certified ELFs** | — | — | **0 B** | **8 / 8 CERTIFIED** | Verified bit-for-bit in `MainnetFacts.lean` |

---

## 4. Architecture, Compact v2 Layouts & Instruction Set

```
┌───────────────────────────┐  ┌───────────────────────────┐  ┌───────────────────────────┐
│ Percolator.Matcher (6.4KB)│  │ LimitMatcher (14.8KB)     │  │ OracleAmmMatcher (23.7KB) │
│ • CPI-Out PropAMM (k=1..8)│  │ • 8-Slot Personal Book    │  │ • Zero-Owner Immutable    │
│ • Zero Signer Delegation  │  │ • 13 Modes + OCO + TWAP   │  │ • EV+ GLFT+CrossBeta+VPIN │
│ • Allowlist + Ramp Pause  │  │ • DEX-Pinned + SysvarAuth │  │ • SHA-256 Adapter Pinning │
└─────────────┬─────────────┘  └─────────────┬─────────────┘  └─────────────┬─────────────┘
              └───────────────────────────┐  │  ┌───────────────────────────┘
                                          ▼  ▼  ▼  CPI-Out (`MRET`) · TradeWithMatcher
┌─────────────────────────────────────────────────────────────────────────────────────────┐
│       percolator-lean Core (100,536 B · 21 live ops · sBPF v3 · 0 heap · 0 KEYS)        │
│ • Realizable 8-Leg Cross-Margin        • Per-Leg `lockedMm` Firewall                    │
│ • 4-Bucket Exact C+I+R+F = V ≤ T       • S1(a) Pure ADL iff `shortfall > 0` (`minMm>0`) │
│ • 100% Trade Fees → Reward Pool (0% DEX/Ins) • Built-In Deadband + `tradeFeeBps` Funding │
│ • Same-Slot Coherent Freshness (`k`/ADL)• Order-Independent Deficit Escrow              │
│ • Mode-4 Atomic Netting / Flip         • K+1=5 Exact-Ceil Compounded Oracle Envelope    │
└─────────────────────────▲─────────────────────────────────────▲─────────────────────────┘
                          │ CPI                                 │ CPI
┌─────────────────────────┴──────────┐  ┌───────────────────────┴─────────────────────────┐
│ Percolator.OracleAdapter (18.7KB)  │  │ Percolator.PercolatorVault (29.6KB) &           │
│ • Pyth V2 / Chainlink / SB 128b    │  │ Percolator.RewardModule (21.9KB)                │
│ • Birth-Only EWMA + Outlier Clamp  │  │ • Zero-Key PDA Vault (1k Dead Shares, SHA256)   │
│ • 0 Admin Keys (Op 2/3/4 Removed)  │  │ • Gavel xy=k Batch Buy & Burn (`BidReceipt`)    │
└────────────────────────────────────┘  └─────────────────────────────────────────────────┘
```

### Compact v2 Account Layouts (Legacy Padding & Admin Fields Stripped)

| Account | Magic | Size | Key Fields |
|---|---|---:|---|
| **`Dex`** | `PDEX` | **128 B** | `quoteMint`, `vaultPda`, `vaultBump`, `decimals`, `allowFreeze`, `nextMarketId`, `nextPortfolioId`, `vaultBalance (V)`, `totalCapital (C)`, `totalInsurance (I)`, `totalResidual (R)`, `totalRewards (F)` |
| **`Market`** | `MKTP` | **360 B** | `status`, `deficitMode`, `marketId`, `dex`, `oracleAuth`, `markPrice`, `lastOracleSlot`, `windDownSlot`, `lastRampSlot`, immutable risk params (`imBps`, `mmBps`, `liqFeeBps`, `tradeFeeBps`, `maxMoveBps`, `maxOi`, `exitWindow`, `maxStaleness`, `minMm > 0`, `rewardRecipient`, `fundingCfg`), `premiumEwma`, `realizedPool`, `insurance`, `totalPosPnl`, `totalInsShares`, `oiLong/Short`, `rawBasisLong/Short`, `adlLong/Short`, `kLong/Short`, `resolvedNum/Den`, `activeLegs`, `rewardAccrued` |
| **`Portfolio`** | `PFLO` | **976 B** | 144 B header (`legCount`, `portfolioId`, `totalLockedMm`, `dex`, `owner`, `capital`, `totalMm`, `totalIm`, `matcherCtx`) + **8 × 104 B `Leg` slots** |
| **`InsReceipt`** | `INSR` | **88 B** | `marketId`, `owner`, `market`, `shares`, `lastDepositBucket` |
| **`OracleAdapter`** | `ORAC` | **312 B** | Zero-admin oracle feed/EWMA config (`AdpOff.unused32B` & `lastEwmaSlot` removed) |
| **`LimitBookCtx`** | `MRET` | **896 B** | 144 B `MatcherReturn` + `owner`, `percolatorProg`, `dex`, `paused` + **8 × 80 B `OrderSlot`** |
| **`OracleAmmCtx`** | `MRET` | **1,712 B** | 144 B `MatcherReturn` + global spreads/skew/impact/EV+ params, `allowedMarkets[8]`, `percolatorProg` + **8 × 176 B `AmmSlotOff`** |
| **`PercolatorVault`** | `PVLT` | **264 B** | Zero-key LP vault (`dex`, `vaultPda`, `portfolio`, `matcherCtx`, `totalShares ≥ 1_000`, `allowedMarkets[8]`; + `PVLR` 88 B receipt) |

### Core Instruction Set (21 Live Opcodes; Ops `1, 3, 20, ≥ 24` Removed → `PErr.invalidInstruction`)

| Op | Instruction | Purpose |
|---:|---|---|
| 0 | `InitDex` | Initialize `Dex` (128 B), reject hostile Token-2022 extensions (`6`/`12`/`14`), create/initialize `DexVault` PDA |
| 2 | `CreateMarket` | Permissionlessly create isolated `Market` (360 B) enforcing `minMm > 0`, exact-ceil `K+1=5` solvency envelope, `MAX_MKT_NOTIONAL`, anti-stranding `rewardRecipient ≠ 0` when `tradeFeeBps > 0`, and `tradeFeeBps` funding guard |
| 4 | `UpdateOracle` | Rate-limited (`curSlot > lastOracleSlot`), clamped mark price + built-in funding step + runtime `checkFundingCfg` guard |
| 5 | `InitPortfolio` | Initialize 8-leg shared cross-margin `Portfolio` (976 B, EOA or PDA owner) |
| 6 | `DepositCollateral` | Permissionlessly deposit quote SPL tokens into any portfolio's shared `capital` |
| 7 | `WithdrawCollateral` | Owner-signed 1-tx withdrawal enforcing same-slot coherent leg freshness + `freeCap' + totalLockedMm >= totalIm` |
| 8 | `DepositInsurance` | Mint isolated LP shares for `I_m` (`MIN_FIRST_INS_DEPOSIT`), or permanently donate (`donate=1`) |
| 9 | `WithdrawInsurance` | Burn LP shares for pro-rata `I_m` (immediate when flat; live while `OI > 0` when `adl == ADL_ONE` after 160-slot cooldown; allows worthless share burn post-tombstone) |
| 10 | `RefreshLeg` | Permissionless $O(1)$ settle (`allowBankrupt = false`), backed `posPnl` realization (escrowed in deficit mode), firewall sync |
| 11 | `Trade` | Bilateral open (`mode=0`), proportional reduce (`mode=1`), same-side hand-off (`mode=2/3`), or atomic netting/flip (`mode=4`) routing 100% of trade fees to `Market.rewardAccrued` |
| 12 | `Liquidate` | Permissionless liquidation enforcing S1(a) `mode == 1 ∨ shortfall > 0`: `mode=0` Pure-ADL bankruptcy fallback (`shortfall > 0`) or `mode=1` zero-ADL solvent takeover (`shortfall == 0`) |
| 13 | `ClearDeadLeg` | Permissionlessly clear zero-OI post-ADL leg & reset `adlSide → ADL_ONE` |
| 14 | `StartWindDown` | Strictly permissionless stale-oracle transition to `WindDown` |
| 15 | `ForceClosePair` | Permissionless post-`exitWindow` forced bilateral close |
| 16 | `ResolveMarket` | Snapshot immutable pro-rata payout ratio once `oi = rawBasis = activeLegs = 0` |
| 17 | `ClaimResolved` | Order-independent pro-rata claim from `R_m` into shared `pfl.capital` |
| 18 | `TombstoneMarket` | Permanently seal drained market (`I_m = 0 ∧ P^+_m = 0 ∧ rewardAccrued = 0`) |
| 19 | `CloseAccount` | Unified rent reclaim with permanent `MAGIC_CLOSED` (`DEAD`) stamp for empty `Portfolio`, `InsReceipt`, or `Tombstoned` `Market` |
| 21 | `ClaimReward` | `rewardRecipient`-signed claim of accrued `Market.rewardAccrued` (`F_m`) |
| 22 | `SetPortfolioMatcher` | Portfolio owner binds/unbinds an external matcher context (`PflOff.matcherCtx`) with 0 signer delegation |
| 23 | `TradeWithMatcher` | Single- or multi-market batch (`k ∈ [1..8]`) taker fill via CPI-Out to maker's bound matcher |

---

## 5. Build & Reproduce

```bash
# 1. Verify all 18 pure-kernel Percolator/Verify/ modules (3,116 kernel theorems audited by
#    HygieneCheck: 0 sorry, 0 warnings, 0 unconstrained existentials, pure Lean 4 axioms),
#    compile & --certify all 8 production sBPF v3 .so binaries, and run all 17 LiteSVM suites:
./scripts/build-and-test.sh

# 2. Run all 42 standalone Cargo release tests (exchange, S1(a)/S2/security, orderbook, outage,
#    funding, EV+ multi-market Oracle AMM, Bounty 5, Issue #13/#14, zero-key EwmaOracle):
cargo test --manifest-path svm-runner/Cargo.toml --release
```

---

## 6. License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE). This repository is experimental and provided **for educational and research purposes only**. Do not deploy these programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
