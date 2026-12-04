# `percolator-lean` — Formally Verified Realizable Cross-Margin Perpetuals DEX on Solana

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This repository, on-chain programs, and formal proofs are provided **strictly for educational and research purposes**. This code has **not** undergone an independent third-party security audit and is **not** intended for production deployment or handling real user funds. Provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`percolator-lean` is a minimal, composable, **zero-operator-key**, formally verified Solana perpetuals DEX written in **Lean 4** and compiled directly to zero-heap **sBPF v3** (`e_flags = 3`) bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm) (which provides the shared reusable SVM world-model & verification SDK `LeanSVM.Verify` W1–W9, **1,835** hygiene-audited theorems).

Every headline user & LP promise (**P1–P12**) is proved directly over compiled `Program.dispatch` and lifted across persistent Account-Database multi-transaction traces (**`ChainBridge.PercolatorBoundedTrace`** — top-level txs, slot ticks, external programs, inbound CPI from oracle/reward PDAs, and arbitrary adversarial `Op 23` external matchers whose isolation is derived directly from `LeanSVM.Verify.CpiPolicy`, with **ZERO `hPosShares`**, **ZERO `hMatcherLaw`**, **ZERO `hNoDup`**, **ZERO `hHandlerFrozen`**, and **0-hypothesis kernel-decided SHA-256 / Ed25519 PDA derivations** via `LeanSVM.Verify.CryptoPda`). All 12 promises and Prizes 1–3 bounty unclaimability are assembled into ONE concrete Solana Mainnet-Beta Round 4 headline theorem:

- **`Percolator.Verify.Composition.mainnet_user_lp_and_bounty_invariants`** (and corollary **`mainnet_bounty_not_claimable`**) — taking **ONLY 1 cryptographic hypothesis** (`hUnique`: bounded ≤ 512 B SHA-256 second-preimage resistance for `DexVault` PDA).
- **Build-enforced pure-kernel hygiene:** `Percolator/Verify/` (**39 modules**, **68,816 LoC**, **636 public theorems** / 1,640 incl. private; **4,406** kernel theorem declarations) is automatically audited on every `lake build` by [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) with **0 `sorry`**, **0 warnings**, **0 unconstrained existentials**, **0 `maxHeartbeats`/`maxRecDepth` bumps**, and strictly **`[propext, Classical.choice, Quot.sound]`** ONLY.

---

## 1. User & LP Promises (P1–P12)

Each promise holds for any user `u` against an arbitrary adversary without `u`'s signing key across every `PercolatorBoundedTrace` (with oracle moves bounded by `maxMove` per slot). All 5 shared programs have **zero persistent admin, owner, strategist, or pause keys from birth**.

| # | One-Sentence Promise to `u` | Real-World Failure Ruled Out | On-Chain Mechanism | How It Is Proven (`compiled handler → lean-svm lift → trace theorem`) | Trusted / Honest Scope | Status |
|---|---|---|---|---|---|---|
| **P1** | **Rug isolation:** bad debt socialized in market `B` never raids another leg's `lockedMm`, and arbitrary activity/moves in unrelated markets `R ≠ B` leave every byte of `u`'s `B` leg (`lockedMm`, `posPnl`, `rawBasis`, `entryK`) bit-identical. | Mango Markets (inflated collateral borrowed across markets); Binance Oct-2025 unified-account collateral depeg. | `settleFirewallLoss`: losses hit leg PnL, then free capital, then **only this leg's** `lockedMm`; remainder socializes via Pure ADL inside that market only. | `UserPromises.p1_settleFirewallLoss_leg_firewall` & `p1_settleAndRefreshLeg_leg_firewall` → `LeanSVM.Verify.CommitLift` / `OtherMarketBoundedStep` → **`UserPromises.p1_other_market_never_raids_leg_lockedMm`**, **`p1_other_market_never_raids_leg_lockedMm_nonsigning`** (wired in `Composition.mainnet_user_lp_and_bounty_invariants`). | Shared free `capital` is cross-margined by design; isolated `lockedMm` and unrelated-market `B` leg bytes are protected. | **Proved** (trace) |
| **P2** | **Fair liquidation:** `u` is liquidated only when equity at the clamped mark is below MM (`shortfall > 0 ∨ eq < cachedMm`); the penalty equals `liqFeeFormula ≤ min(maxFee, availCap)` and leaves every other leg's `lockedMm` bit-identical. | Wick & mark-manipulation liquidations; cross-leg fee raids. | `eq < legMm` gate on fresh active market; gradual deficit-scaled fee capped at `liqFeeBps × notional` and `availCap`; per-leg fee split. | `UserLpInvariants.u3_u4_v1_compiled_handleLiquidate` & `U4U6Compiled.compiled_handleLiquidate_liqFee_exact_and_bounded` → `BoundedLedger.compiled_op12_victim_and_takeover_bounded` → **`BoundedLedger.p12_bounded_active_user_ledger`** (every `.liquidation` event carries `CompiledLiqTriggerAndFee`). | Trusts market's `oracleAuth` within `maxMove` per slot. | **Proved** (compiled + trace) |
| **P3** | **Price speed limit:** mark moves at most `maxMove` per slot (half on consecutive `dt = 1` slots), bounding unrealised PnL change per slot by `⌈qty · ⌊mark · effMaxMove / 10_000⌋ / 10^6⌉` so a position opened at IM (`mmBps + effMaxMove ≤ imBps`) survives ≥ 1 slot (and `k` slots under compounded `kMoveBps`). | Oct-10-2025 flash-crash cascades; same-slot oracle sandwiches. | `handleUpdateOracle` (`curSlot > lastOracleSlot`, `dt = 1` half-step, `maxMoveBps` clamp); `CreateMarket` exact-ceil `K+1=5` solvency envelope. | `UserPromises.p3_compiled_handleUpdateOracle_speed_limit` + `T7T8.kslot_blackout_no_bad_debt` / `oracle_clamp_step_compound` → **`UserPromises.p3_compiled_oracle_clamp_and_survival_slots`** (wired in `Composition`). | Trusts `oracleAuth` signing; `OI == 0` allows instant snap by design. | **Proved** (compiled + k-slot) |
| **P4** | **ADL bound:** an active market stays at zero ADL (`adl = ADL_ONE`, `oi = rawBasis`) across every trace step until compiled `handleLiquidate` Mode 0 executes **specifically on that market**, after which `oi' ≤ r'`, `adl' · r' ≤ ADL_ONE · oi'`, and summed pro-rata haircuts never exceed `eff`. | Hyperliquid & Binance ADL of winners (Oct 2025); unbacked clawbacks. | Mode-0 `deriveAdlU64` (rounds down) on bankrupt liquidations only; Mode-1 solvent takeovers never trigger ADL. | `U4U6Compiled.compiled_handleLiquidate_mode0_adl_proRata_bounded` + `T10.compiled_deriveAdlU64_rounds_down` + `LeanSVM.Verify.proRata_adl_sum_le_shortfall` → `UserPromises.p4_step_adl_only_on_own_market_mode0_liquidation` → **`UserPromises.p4_adl_only_on_own_market_bankruptcy_and_prorata`** (wired in `Composition`). | Per-step & multi-tx trace bound over `PercolatorBoundedTrace`. | **Proved** (trace) |
| **P5** | **Funding and fees:** per-slot built-in funding is strictly bounded by `remBudget` and `⌊oldPrice · maxFundE6 · dt / (10^6 · 72_000)⌋`; trade fees always execute at the permanently immutable birth `tradeFeeBps`. | Funding spikes; mid-position fee & tier hikes. | `computeBuiltInFunding` inside `maxAllowed − diff`; `creditTradeFee` reads immutable `MktOff.tradeFeeBps`. | `UserLpInvariants.u10_funding_per_slot_bound` & `UserPromises.p5_compiled_tradeFee_compute_and_credit` → `Z1BirthParams` → **`UserPromises.p5_compiled_creditTradeFee_uses_immutable_rate`** (wired in `Composition`). | Oracle key controls external `fundE6` inside `maxAllowed − diff` when `fundingCfg = 0`. | **Proved** (compiled + trace) |
| **P6** | **No rule changes:** IM/MM, fees, `maxMove`, `oracleAuth`, caps, and `maxFrontBps` never change after market creation; disabled admin opcodes (`Op 1/3/20`, `OracleAdapter Op 2/3/4`, `OracleAmm Op 1/3`) unconditionally fail; no one can pause, delist, or pick a settle price. | Hyperliquid JELLY (validators delisted and picked settle price); Binance mid-position leverage-tier changes. | Zero admin keys (`unused32B = 0`); admin opcodes dead; `ResolveMarket` pays pro rata from `realizedPool`. | `Assumptions.op{1,3}_*_always_fails` + `T5OracleAuth` + `UserLpInvariants.z2_permissionless_rule_gated_transitions` → `Z1BirthParams` → **`Z1BirthParams.percolator_boundedTrace_z1_birth_params_lifetime_unconditional`** + **`UserLpInvariants.z3_program_upgrade_immutability`**. | **Honest status:** Z1 & Z2 are unconditional today; **mainnet upgrade authority `A3Mu2n…` is still live** until burned to `None` (Z3 activates permanently once `MainnetFacts.mainnetAllProgramsFrozen` holds under `LeanSVM.Verify.BpfLoaderTrace`). | **Proved** (Z1/Z2 unconditional; **Z3 pending key burn**) |
| **P7** | **Withdrawals:** `u` can withdraw any free capital above IM (`totCap − amount ≥ totalIm`) in 1 tx at any time (`0..8` open legs, exact SPL debit), and the shared vault always covers all five classes (`C + I + R + S + F = V ≤ T_actual`). | FTX; exchange withdrawal halts; fractional-reserve commingling. | `handleWithdrawCollateral` requires only owner sig, fresh legs, and `totCap' ≥ totalIm`; 5-bucket conservation. | `WithdrawAndExit.compiled_op7_active_withdraw_succeeds` + `T2.op7_withdraw_outflow_authorized` → `ChainBridge` / `InsReceiptSum` → **`WithdrawAndExit.p7_active_user_can_withdraw_above_im`** & **`InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4`**. | Unsolicited SPL donations increase `T_actual − V` (`V ≤ T_actual`, not `V = T_actual`); active legs require fresh oracle slots in the same tx. | **Proved** (compiled + trace) |
| **P8** | **Outage exit:** if the oracle stops, anyone can wind down after `maxStaleness`, force-close pairs after `exitWindow`, resolve, and claim pro rata — exiting within `maxStaleness + 1 + exitWindow` slots and `≤ oi₀ + 4` permissionless txs, never blocked by unrelated dead markets. | Hyperliquid API/validator outages; Solana halts; stuck positions. | Permissionless `StartWindDown → ForceClosePair → ResolveMarket → ClaimResolved`. | `Liveness.op14_startWindDown_succeeds` + `Liveness.can_always_exit_stale_market_bounded` + `Liveness.unrelated_dead_market_never_blocks_exit` → **`WithdrawAndExit.p8_outage_exit_bounded_slots_and_txs`** (wired in `Composition`). | **Honest scope:** covers stale/outage exit & flat 1-tx collateral exit (`u9`); general position close on a live fresh-oracle market requires a counterparty or waiting for staleness. | **Proved** (stale/outage + flat; live-market close out of scope) |
| **P9** | **Your winnings are payable:** `u`'s realized profit is paid pro rata, order-independently from the market's realized pool (`floor(posPnl · resolvedNum / resolvedDen) ≤ posPnl`); in deficit mode, winner claims escrow until resolution so no one jumps the queue. | Delayed or haircut profit withdrawals; bank-run queue jumping. | `realizeWinnerPnl` deficit-mode escrow + `haircutPayoutU64` floor division + `handleClaimResolved`. | `UserLpInvariants.u7_winner_payout_fair_order_independent` + `T10.compiled_haircutPayoutU64_rounds_down` + `BoundedLedger.compiled_op17_bounded_claimResolved` → **`BoundedLedger.p12_bounded_active_user_ledger`**. | Floor-division rounding dust favors remaining claimants (`haircutPayout_monotone_ratio`). | **Proved** (compiled + trace) |
| **P10** | **No one trades for you:** without `u`'s signature, `u`'s leg bytes or collateral NEVER change by `Withdraw`, Op-11 `Trade`, taker `Op 23`, or `CloseAccount` — ONLY by **(a)** a fill by `u`'s opted-in `matcherCtx ≠ 0` within `validateMatcherLeg` limits & spread clamp, **(b)** P2 below-MM liquidation, **(c)** own-market `RefreshLeg`/`ClearDeadLeg` (bounded by `-(freeCap + leg.lockedMm)`), or **(d)** post-`exitWindow` `WindDown` force-close / `Resolved` claim (`≥ 0`). | Account takeover; unauthorized fills; stuck orders. | Signer checks; `PflOff.matcherCtx` owner-gating (U2); `CpiPolicy`-derived matcher isolation (M1–M3). | `Z1BirthParams.u2_pfl_matcherCtx_and_owner_preserved` + `Op23MatcherDerive.cpiPolicy_implies_agaveMatcherCpiLawRelaxed` + `BoundedLedger.compiled_op23_matcher_leg_and_spread_bounds` → `BoundedLedger.targetTx_bounded_ledger_step` / `matcherTx_bounded_ledger_step` → **`BoundedLedger.p10_nonsigning_position_change_only_abcd`** (wired in `Composition`). | **Honest scope:** Op-23 mode-1 reduce with `limitPrice ≠ 0` is intentionally unclamped to `mark ± maxMove` (still gated by signed `limitPrice`); maker trusting an opted-in matcher trusts its quotes within core's clamp. | **Proved** (trace) |
| **P11** | **LP and insurance depositors:** no share-price dilution or ERC-4626 inflation (`DEAD_PV_SHARES = 1_000` locked permanently); insurance loss happens only from named events (`maxFrontBps = 0` on mainnet + Pure-ADL `writeOffShortfall` never debits `I_m`), so self-trading extracts `$0` insurance and per-share NAV & receipt redemption value are strictly monotone. | HLP losses (JELLY, POPCAT); ERC-4626 vault inflation attacks. | `T6ShareMath`, `DEAD_PV_SHARES = 1_000`, `maxFrontBps = 0`, Pure-ADL `writeOffShortfall` (`I3`), `ChainReceiptsBounded` (`I1`/`I4`). | `T6ShareMath` + `UserLpInvariants.{i1,i3,i4,a4}_*` + `T4Fronting` → `InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4` → **`WithdrawAndExit.p11_lp_insurance_no_self_trade_extraction`** (wired in `Composition`). | If a custom market is deployed with `maxFrontBps > 0`, fronting is bounded by `⌊(I+F)·maxFrontBps/10_000⌋` and repaid senior (`I2`). AMM LPs (Prize 5) still face legitimate directional / stale-quote LVR (`T7BlackoutAndT8AmmEdge` `T8G`/`T8H`/`T8I`). | **Proved** (trace) |
| **P12** | **Bounded Active-User Ledger:** across any `PercolatorBoundedTrace`, `ΔtotalCap(u) = Σ entryCapDelta(e)` over a concrete `BoundedLedgerChain` of events where **every event carries its proved, hypothesis-free on-chain bound** (exact `±amt`, P1 firewall `-(freeCap + leg.lockedMm)` + other-7-legs bit-identical, P2 `CompiledLiqTriggerAndFee`, P8 `WindDown + exitWindow`, P9 exact pro-rata `+payout`, P10 `matcherCtx ≠ 0` — zero arbitrary `capDelta := obsDelta`). | Summary accounting invariant tying P1–P11 together for active multi-leg portfolios. | Exhaustive 24-op + `Op 23` `CpiPolicy` step classification on `Chain`. | `BoundedLedger.compiled_op{10,11,12,13,15,17,23}_*` + `UserLedger.compiled_op{4,6,7,19}_*` → `BoundedLedger.targetTx_bounded_ledger_step` / `matcherTx_bounded_ledger_step` → **`BoundedLedger.p12_bounded_active_user_ledger`** & **`p12_nonsigning_bounded_active_user_ledger`** (wired in `Composition`). | Zero arbitrary `capDelta` field in `BoundedStepEvent`; 594 theorems audited with 0 unconstrained existentials. | **Proved** (trace) |

### Bounty Corollary (Solana Mainnet-Beta Round 4) & Honest TCB

- **Prizes 1–3 (BTC Insurance, ETH Insurance, Loose Portfolio):** Protected as a direct corollary of **P6 + P7 + P11 + P12** in **`Composition.mainnet_bounty_not_claimable`** (1 hypothesis: `hUnique`) over `PercolatorBoundedTrace` with **ZERO `hPosShares`**, **ZERO `hMatcherLaw`**, **ZERO `hNoDup`**, **ZERO `hHandlerFrozen`**, **0-hypothesis `MainnetFacts.mainnetDeploymentFacts`** (all 5 Round 4 PDAs & Ed25519 off-curve checks decided in the Lean 4 kernel via `LeanSVM.Verify.CryptoPda`), moving oracle prices (`inboundCpi`), and arbitrary `CpiPolicy` external matchers (`Op23MatcherDerive.concrete_succeeding_matcher_cpi_witness`).
- **Prizes 4 & 5 (Cross Portfolio & AMM Vault — Claimable by Design):** Explicitly outside bounty unclaimability — claimable through honest price moves, funding, legitimate liquidation of an unhealthy Prize 4, skilled flow against stale Pyth quotes (`T7BlackoutAndT8AmmEdge` `T8G`/`T8H`/`T8I`), or quiet-epoch reward auctions (`T9RewardModule` + `UserLpInvariants.r1_reward_claim_exact_once_derived_cpi`).
- **Trusted Computing Base (TCB) — Stated Once:**
  1. **Live Mainnet Upgrade Authority (`A3Mu2n…`):** Outside every theorem until burned to `None` (`Z3` activates permanently once `MainnetFacts.mainnetAllProgramsFrozen` holds; W4 `LeanSVM.Verify.frozen_loaderLinkedTrace_certified_elf_refines` links frozen `ProgramData` bytes to execution).
  2. **Lean 4 Kernel & Compiler Backend:** Pure `[propext, Classical.choice, Quot.sound]`; all 8 production ELFs pass `lean-svm build --certify` (`validateProgramRefinement = true`, 0 unverified peephole rewrites), and **4/4** deployed Round 4 mainnet ELFs match bit-for-bit (`percolator.so` `0cd5124b…`, `oracle_adapter.so` `81994867…`, `reward_module.so` `2f184aec…`, `oracle_amm_matcher.so` `a1e48a5b…`, Issue #14 fix `217e27a`). `Lower`/`Optimize` and ELF encoding remain in the compiler TCB.
  3. **Solana / Agave Runtime & Cryptography:** Agave runtime/syscall faithfulness (`LeanSVM.Verify` W1–W4 `MessageLayer`, `CpiPolicyAgave`, `BpfLoaderTrace`), classic SPL Token v1 USDC (`Tokenkeg…`, zero Token-2022 hooks), Ed25519 signature unforgeability, and SHA-256 second-preimage resistance (`hUnique`, ≤ 512 B) for `DexVault` PDA.

---

## 2. Certified Program Suite (8 sBPF v3 Binaries, 0 B Heap)

| Program | Certified ELF `.so` Size (sBPF v3) | sBPF Insns | Stack | Heap | `--certify` (`validateProgramRefinement`) | Formal Lean 4 Proofs (`0 sorry`, `0` custom axioms) |
|---|---:|---:|---:|---:|---|---|
| **[`Percolator.Program`](Percolator/Program.lean)** (Core DEX) | **106,544 B** | 13,276 | 864 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **`Percolator/Verify/`** (**39 pure-kernel modules**, **68,816 LoC**, **636 public theorems** / 1,640 incl. private; **4,406** kernel theorems automatically audited on every `lake build` via `HygieneCheck` with 0 unconstrained existentials, strictly `[propext, Classical.choice, Quot.sound]` ONLY; legacy `UserSecurityWorld` & `AbiProofs` deleted and W1–W9 pushed down into `lean-svm`) |
| **[`Percolator.Matcher`](Percolator/Matcher.lean)** (CPI-Out PropAMM) | **6,416 B** | 760 | 72 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **7 theorems** (layout, ask/bid bounds, `maxMove` clamp, LP-favorable spread, allowlist) |
| **[`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean)** (Orderbook) | **14,832 B** | 1,812 | 312 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **9 theorems** (layout, fill conservation, OCO partner sync + reciprocal check, TWAP cap & wrap-free interval, ALO passive, SL/TP triggers, monotone trailing watermark) |
| **[`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean)** (EV+ Multi-Mkt Oracle AMM) | **23,608 B** | 2,909 | 392 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **15 theorems** + **`T7BlackoutAndT8AmmEdge`** + **`UserLpInvariants.a1_a2_a3_oracle_amm_edge_and_unwind`** (Issue `#14` Finding 1 fail-closed fix + BEFORE-fix counterexamples + un-vacuated compiled `oracleAmmQuoteBody` refinement `T8G`/`T8H`/`T8I`) |
| **[`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean)** (Oracle Bridge) | **18,616 B** | 2,285 | 544 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **8 theorems** + **`T5OracleAuth`** (clamp + funding bounds, OCR2 ring-buffer, E6 scaling, 2-leg ratio, EWMA bounds/fixed-point/refinement, dead Op 2/3/4) |
| **[`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean)** (After-Hours & Terminal Oracle) | **22,160 B** | 2,728 | 312 B | 0 B | **CERTIFIED** (0 unverified rewrites) | Inline layout & economic invariants (EV≤0 after-hours budget, clamp-safe `SETTLING` convergence, `MODE_TERMINAL` resolution) |
| **[`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean)** (Percolator Vault) | **29,640 B** | 3,663 | 2,032 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **9 public theorems** + **`T6ShareMath`** + **`UserLpInvariants.a4_vault_share_anti_inflation`** + **`WithdrawAndExit.p11_*`** (layout, anti-inflation lock, permanent `DEAD_PV_SHARES = 1_000` floor, NAV non-dilution, symmetric deposit/redemption NAV `#121`, owner-gated withdraw) |
| **[`Percolator.RewardModule`](Percolator/RewardModule.lean)** (Buy & Burn) | **21,856 B** | 2,690 | 704 B | 0 B | **CERTIFIED** (0 unverified rewrites) | **11 public theorems** + **`T9RewardModule` / `T10Rounding` / `UserLpInvariants.r1_reward_claim_exact_once_derived_cpi`** (layout, $xy=k$ invariant, batch solvency, quiet-epoch cap, un-vacuated compiled handlers under Agave's derived SPL law) |
| *Total* | *8 certified production ELFs* | — | — | **0 B** | **8 / 8 CERTIFIED** | **941 public theorems** (2,030 incl. private across 96,031 LoC; **4,406** `Percolator.Verify.*` + **1,835** shared `LeanSVM.Verify.*` kernel theorems build-audited via `HygieneCheck`), `0 sorry`, `0` custom axioms, `0` warnings |

---

## 3. Architecture & Composability

```
┌───────────────────────────┐  ┌───────────────────────────┐  ┌───────────────────────────┐
│ Percolator.Matcher (6.4KB)│  │ LimitMatcher (14.8KB)     │  │ OracleAmmMatcher (23.6KB) │
│ • CPI-Out PropAMM (k=1..8)│  │ • 8-Slot Personal Book    │  │ • Zero-Owner Immutable    │
│ • Zero Signer Delegation  │  │ • 13 Modes + OCO + TWAP   │  │ • EV+ GLFT+CrossBeta+VPIN │
│ • Allowlist + Ramp Pause  │  │ • DEX-Pinned + SysvarAuth │  │ • SHA-256 Adapter Pinning │
└─────────────┬─────────────┘  └─────────────┬─────────────┘  └─────────────┬─────────────┘
              └───────────────────────────┐  │  ┌───────────────────────────┘
                                          ▼  ▼  ▼  CPI-Out (`MRET`) · TradeWithMatcher
┌─────────────────────────────────────────────────────────────────────────────────────────┐
│       percolator-lean Core (106,544 B · 24 ops · sBPF v3 · 0 heap · ZERO KEYS!)         │
│ • Realizable 8-Leg Cross-Margin        • Per-Leg `lockedMm` Firewall                    │
│ • 5-Bucket Exact C+I+R+S+F = V ≤ T     • Built-In Deadband + Coalition-Safe Funding     │
│ • Same-Slot Coherent Freshness (`k`/ADL)• Order-Independent Deficit Escrow (`adl < 1`)  │
│ • Mode-4 Atomic Netting / Flip         • K+1=5 Exact-Ceil Compounded Oracle Envelope    │
│ • Post-ADL Monotone Recovery           • Zero-Heap sol_log_64_ Events · Certified sBPF  │
└─────────────────────────▲─────────────────────────────────────▲─────────────────────────┘
                          │ CPI                                 │ CPI
┌─────────────────────────┴──────────┐  ┌───────────────────────┴─────────────────────────┐
│ Percolator.OracleAdapter (18.6KB)  │  │ Percolator.PercolatorVault (29.6KB) &           │
│ • Pyth V2 / Chainlink / SB 128b    │  │ Percolator.RewardModule (21.9KB)                │
│ • Birth-Only EWMA + Outlier Clamp  │  │ • Zero-Key PDA Vault (1k Dead Shares, SHA256)   │
│ • 0 Admin Keys (Op 2/3/4 Dead)     │  │ • xy=k Buy & Burn (Signed Fresh BidReceipt)     │
└────────────────────────────────────┘  └─────────────────────────────────────────────────┘
```

Keeping matching, personal orderbooks, always-on oracle AMM quoting, external oracle parsing, LP vaults, and fee buy-and-burn in external composable programs keeps the core clearinghouse minimal, auditable, and ABI-stable:
- **[`Percolator.Matcher`](Percolator/Matcher.lean)** (`6,416 B`): zero-signer-delegation CPI-Out PropAMM supporting single- and multi-market batch fills (`k ∈ [1..8]`) with market allowlist pinning, automatic ramp-cooldown pause (`MErr.paused = 200`), spread + inventory-impact quoting, and 0 custody.
- **[`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean)** (`14,832 B`): 8-slot personal orderbook (`896 B` `LimitBookCtx`) with `Sysvar1nstructions` caller auth (`LErr.wrongCaller = 302`), 13 modes (GTC, GTD, ALO, FOK, Reduce-Only, Stop/TP, Trailing Stop, TWAP, reciprocal OCO, batch `k=1..8`, wide outage closes, 1-tx crossing flash-arb at `16,893 CU`).
- **[`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean)** (`23,608 B`): zero-owner immutable (`AmmOff.unused32B = 0`, `Op 1/3` dead) multi-market (`1..8` markets, `1,744 B`) EV+ GLFT + Cross-Asset Beta + Ceiling-Decay Hawkes Vol + Authenticated-Delta VPIN Oracle AMM with SHA-256 `OracleAdapter` PDA pinning and fail-closed non-reducing divergence clamp (Issue `#14` Finding 1 fix `217e27a`).
- **[`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean)** (`18,616 B`): zero-admin (`AdpOff.unused32B = 0`, `Op 2/3/4` dead) permissionless bridge for Pyth Pull (`PriceUpdateV2`), Chainlink OCR2, Switchboard On-Demand 128-bit, 2-leg composite ratios, and birth-only EWMA/Hybrid After-Hours with outlier-spike clamping.
- **[`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean)** (`22,160 B`): zero-key feed-agnostic EWMA & terminal-resolution oracle (`MODE_AFTER_HOURS` / `MODE_TERMINAL`) with EV≤0 wash-trading fee budget and clamp-safe `SETTLING → TERMINATED` handoff into `StartWindDown`.
- **[`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean)** (`29,640 B`): zero-strategist, zero-pause (`PvOff.unused32B = 0`, `PvOff.unusedU8 = 0`) LP vault owning a SHA-256-verified off-curve PDA `Portfolio` with permanent `DEAD_PV_SHARES = 1_000` (closing Issue `#13` Bugs 1–2) and one-shot immutable `OracleAmmMatcher` binding.
- **[`Percolator.RewardModule`](Percolator/RewardModule.lean)** (`21,856 B`): permissionless per-market Gavel $xy=k$ uniform-price batch buy-and-burn module (SPL Token, Token-2022, wSOL) with strict 5th-bucket (`F_tot`) isolation and signed fresh `BidReceipt` init.

---

## 4. Account Layouts (0 ABI Size Changes)

| Account | Magic | Size | Key Fields |
|---|---|---:|---|
| **`Dex`** | `PDEX` | 208 B | `unused32B` (`@ 8`, permanently `0`), `quoteMint`, `vaultPda`, `vaultBump`, `decimals`, `allowFreeze`, `feeVault`, `nextMarketId`, `nextPortfolioId`, `createFee`, `vaultBalance (V)`, `totalCapital (C)`, `totalInsurance (I)`, `totalResidual (R)`, `totalSurplus (S)`, `totalRewards (F)` |
| **`Market`** | `MKTP` | 416 B | `status`, `maxFrontBps`, `marketId`, `dex`, `oracleAuth`, `unused32B` (`@ 80`, permanently `0`), `markPrice`, `lastOracleSlot`, `windDownSlot`, `lastRampSlot`, immutable risk params (`imBps`, `mmBps`, `liqFeeBps`, `tradeFeeBps`, `maxMoveBps`, `maxInsDrawBps`, `maxOi`, `exitWindow`, `maxStaleness`, `minMm`, `rewardBps`, `rewardRecipient`, `fundingCfg`), `premiumEwma`, `realizedPool`, `insurance`, `insFronted`, `totalPosPnl`, `totalInsShares`, `oiLong/Short`, `rawBasisLong/Short`, `adlLong/Short`, `kLong/Short`, `resolvedNum/Den`, `activeLegs`, `rewardAccrued` |
| **`Portfolio`** | `PFLO` | 976 B | 144 B header (`legCount`, `portfolioId`, `totalLockedMm`, `dex`, `owner`, `capital`, `totalMm`, `totalIm`, `matcherCtx`) + **8 × 104 B `Leg` slots** (`lockedMm`, `entryK`, `adlFactor`, `lastMarkPrice`, `lastRefreshSlot`, `bankruptMark`, `posPnl`, `rawBasis`) |
| **`InsReceipt`** | `INSR` | 88 B | `marketId`, `owner`, `market`, `shares`, `lastDepositBucket` |
| **`LimitBookCtx`** | `MRET` | 896 B | 144 B standard `MatcherReturn` + `owner`, `percolatorProg`, `dex`, `paused` + **8 × 80 B `OrderSlot`** |
| **`OracleAmmCtx`** | `MRET` | 1,744 B | 144 B `MatcherReturn` + `unused32B` (`@ 144`, `0`), global spreads/skew/impact/EV+ params, `allowedMarkets[8]`, `percolatorProg` + **8 × 176 B `AmmSlotOff`** |
| **`PercolatorVault`** | `PVLT` | 296 B | `unusedU8` (`@ 5`, `0`), `unused32B` (`@ 8`, `0`), `dex`, `vaultPda`, `portfolio`, `matcherCtx`, `totalShares` (`≥ 1_000` dead shares once funded), `allowedMarkets[8]` (+ `PVLR` 88 B LP receipt) |

---

## 5. Core Instruction Set (24 Minimal Instructions)

| Op | Instruction | Purpose |
|---:|---|---|
| 0 | `InitDex` | Initialize `Dex` (208 B, `unused32B = 0`), reject hostile Token-2022 mint extensions (`6`/`12`/`14`), and create/initialize `DexVault` PDA on-chain |
| 1 | `UpdateCreateFee` | Permanently disabled (`PErr.unauthorized` — zero DEX admin key!) |
| 2 | `CreateMarket` | Permissionlessly create isolated `Market` (416 B, `unused32B = 0`) enforcing exact-ceil `K+1=5` solvency envelope, `MAX_MKT_NOTIONAL`, coalition-safe `irrecFeeBps` funding guard, `minMm` & `rewardBps` |
| 3 | `UpdateMarketAuth` | Permanently disabled (`PErr.unauthorized` — zero market admin key!) |
| 4 | `UpdateOracle` | Rate-limited (`curSlot > lastOracleSlot`), clamped mark price + funding step + `MAX_MKT_NOTIONAL` guard |
| 5 | `InitPortfolio` | Initialize 8-leg shared cross-margin `Portfolio` (976 B, EOA or PDA owner) |
| 6 | `DepositCollateral` | Permissionlessly deposit quote SPL tokens into any portfolio's shared `capital` |
| 7 | `WithdrawCollateral` | Owner-signed withdrawal enforcing same-slot coherent leg freshness + `freeCap' + totalLockedMm >= totalIm` |
| 8 | `DepositInsurance` | Mint isolated LP shares for `I_m` (`MIN_FIRST_INS_DEPOSIT`, `insFronted == 0`), or permanently donate (`donate=1`) |
| 9 | `WithdrawInsurance` | Burn LP shares for pro-rata `I_m` (immediate when `OI == 0 ∧ rawBasis == 0`; live while `OI > 0` when `insFronted == 0 ∧ adl == ADL_ONE` after 160-slot cooldown `#117`; allows worthless share burn post-tombstone) |
| 10 | `RefreshLeg` | Permissionless $O(1)$ settle (`allowBankrupt = false`), backed/fronted `posPnl` realization (escrowed in deficit mode), firewall sync & coherent state stamp |
| 11 | `Trade` | Bilateral open (`mode=0`), proportional reduce (`mode=1`), same-side hand-off (`mode=2/3`), or atomic netting/flip (`mode=4`) with optional clamped `execPrice` spread & anti-IM-stripping (`#126`) |
| 12 | `Liquidate` | Permissionless partial/full liquidation (`mode=0` Pure-ADL fallback or `mode=1` zero-ADL takeover) with post-`liqFee` solvency, unconditional coherent all-leg freshness, and `probeBankrupt` deadlock escape |
| 13 | `ClearDeadLeg` | Permissionlessly clear zero-OI post-ADL leg & reset `adlSide → ADL_ONE` |
| 14 | `StartWindDown` | Strictly permissionless stale-oracle transition to `WindDown` (zero admin override!) |
| 15 | `ForceClosePair` | Permissionless post-`exitWindow` forced bilateral close |
| 16 | `ResolveMarket` | Snapshot immutable pro-rata payout ratio once `oi = rawBasis = activeLegs = 0` |
| 17 | `ClaimResolved` | Order-independent pro-rata claim from `R_m` into shared `pfl.capital` |
| 18 | `TombstoneMarket` | Permanently seal drained market (`I_m = 0 ∧ P^+_m = 0 ∧ rewardAccrued = 0`) |
| 19 | `CloseAccount` | Unified rent reclaim with permanent `MAGIC_CLOSED` (`DEAD`) stamp for empty `Portfolio`, `InsReceipt`, or `Tombstoned` `Market` |
| 20 | `SweepSurplus` | Permanently disabled (`PErr.unauthorized` — zero DEX admin key!) |
| 21 | `ClaimReward` | Permissionless-market `rewardRecipient`-signed claim of accrued `Market.rewardAccrued` (`F_m`) |
| 22 | `SetPortfolioMatcher` | Portfolio owner binds/unbinds an external `Matcher`, `LimitMatcher`, or `OracleAmmMatcher` context (`PflOff.matcherCtx`) with 0 signer delegation |
| 23 | `TradeWithMatcher` | Single- or multi-market batch (`k ∈ [1..8]`) taker fill via CPI-Out to maker's bound matcher |

---

## 6. Structured Zero-Heap Event Logs (`sol_log_64_`)

| Tag | Event | Payload `(arg0, arg1, arg2, arg3, arg4)` |
|---:|---|---|
| `1` | `Oracle` | `(1, marketId, newPrice, fundSign, fundE6)` |
| `2` | `Trade` | `(2, (marketId << 8) \| mode, qty, execPrice, markPrice)` |
| `3` | `Liquidate` | `(3, (marketId << 8) \| mode, rawClose, liqFee, shortfall)` |
| `4` | `Deposit` | `(4, portfolioId, amount, newCapital, 0)` |
| `5` | `Withdraw` | `(5, portfolioId, amount, newCapital, 0)` |
| `6` | `ForceClose` | `(6, marketId, closedQty, remainingOi, slot)` |
| `7` | `Resolve` | `(7, marketId, resolvedNum, resolvedDen, 0)` |
| `8` | `SweepSurplus` | `(8, sweepAmt, remainingSurplus, 0, 0)` |
| `9` | `ClaimReward` | `(9, marketId, claimAmt, remainingReward, 0)` |

---

## 7. LiteSVM Verification & CU/MTU Benchmarks (LiteSVM `0.18.2` / Agave `4.3.2`)

See [`INVARIANTS.md`](INVARIANTS.md) for the complete 39-module formal proof catalog, 4/4 mainnet ELF SHA-256 parity table, and TCB audit. All **17 end-to-end LiteSVM suites** in [`svm-runner/src/main.rs`](svm-runner/src/main.rs) + **42 standalone Cargo release tests** in [`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs) pass 100% on certified sBPF v3 ELFs (`e_flags = 3`, 0 relocations, 0 heap, `validateProgramRefinement = true`):

| Role & Worst-Case Transaction | Compute Units | % of 200k Default CU | Legacy Wire Size | % of 1,232 B MTU |
|---|---:|---:|---:|---:|
| **User — 8-Leg Atomic Withdraw** `[8× RefreshLeg + WithdrawCollateral]` | **16,303 CU** | 8.2% | **801 B** | 65.0% |
| **User — Double-8-Leg Trade** `[16× RefreshLeg + Trade]` (16 legs) | **28,426 CU** | 14.2% | **872 B** | 70.8% |
| **User — Position Hand-Off** `[7× RefreshLeg + Trade(mode=2 / mode=3)]` | **15,181 / 15,686 CU** | 7.6% / 7.8% | **800 B** | 64.9% |
| **User — Post-ADL Open** `[15× RefreshLeg + Trade(mode=0)]` | **29,049 CU** | 14.5% | **864 B** | 70.1% |
| **Liquidation Keeper — 8-Leg Fallback** `[7× RefreshLeg + Liquidate(mode=0)]` | **16,189 CU** | 8.1% | **697 B** | 56.6% |
| **Liquidation Keeper — Double-8-Leg Post-ADL Takeover** `[14× RefreshLeg + Liquidate(mode=1)]` | **26,935 CU** | 13.5% | **883 B** | 71.7% |
| **Crank — 8-Market Oracle Batch** `[8× UpdateOracle]` (1 tx) | **5,696 CU** | 2.8% | **702 B** | 57.0% |
| **Crank — `OracleAdapter` CPI** (single / 8-market batch) | **2,338 / 18,704 CU** | 1.2% / 9.4% | — | — |
| **Percolator `LimitMatcher` — 1-Tx Crossing Flash-Arb** `[2× TradeWithMatcher]` | **16,893 CU** | 8.4% | — | — |
| **PropAMM Batch CPI-Out** (`k=1` open/close, `k=2`, `k=5` open/close) | **6,002 / 4,849 / 10,232 / 27,663 / 19,405 CU** | 2.4%–13.8% | — | — |
| **Atomic Position Flip (`mode=4`)** (direct / `k=3` PropAMM batch flip) | **6,069 / 31,104 CU** | 3.0% / 15.6% | — | — |

---

## 8. Build & Reproduce

```bash
# Run full Lean 4 kernel proof verification (39 pure-kernel Percolator/Verify/ modules,
# 4,406 kernel theorems build-audited by HygieneCheck, 0 sorry, 0 custom axioms, 0 warnings),
# compile & --certify all 8 production sBPF v3 .so binaries, and run all 17 LiteSVM suites:
./scripts/build-and-test.sh

# Run all 42 standalone exchange, security, orderbook, outage, funding, EV+ multi-market Oracle AMM,
# Bounty 5, Issue #13, Issue #14 Finding 1, full-audit & zero-key EwmaOracle LiteSVM tests:
cargo test --manifest-path svm-runner/Cargo.toml --release
```

---

## 9. License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE). This repository is experimental and provided **for educational and research purposes only**. Do not deploy these programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
