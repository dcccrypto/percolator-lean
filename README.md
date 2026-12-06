# `percolator-lean` v2.2 — Formally Verified Realizable Cross-Margin Perpetuals DEX on Solana

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This repository, on-chain programs, and formal proofs are provided **strictly for educational and research purposes**. This code has **not** undergone an independent third-party security audit and is **not** intended for production deployment or handling real user funds. Provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`percolator-lean` is a minimal, composable, **zero-operator-key**, formally verified Solana perpetuals DEX written in **Lean 4** and compiled directly to zero-heap **sBPF v3** (`e_flags = 3`) bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm) (`2d4ad2f` — providing Agave-exact Ed25519 off-curve PDA runtime enforcement and the shared SVM world-model & verification SDK `LeanSVM.Verify` W1–W9, `HandlerFootprint`, `ProgramTrace`, `DoStep`, `MathSpecs`, `SharePool`, `SplTokenSpecs`, `ChainLiveness`, and `Hygiene.auditRecordLinkage`).

---

## 1. What a User Gets (Core Expectations & Flagship Cross-Margin Guarantees)

When you deposit collateral and trade perpetuals on an exchange, you really only expect two things:

1. **You only lose money when you bet the wrong direction against the price** *(plus the explicit, birth-frozen costs of playing: trade fee, funding, and a capped liquidation fee if you fall below maintenance margin).*
2. **Your profit is only haircut when your market doesn't have enough losers to cover all the winners** *(isolated strictly to your market and shared pro-rata, with zero queue jumping).*

Every trace-level safety promise below is proved directly on the compiled Lean 4 program (`Percolator.Program.dispatch`) and **universally quantified over all actions of all other users** — any finite sequence of transactions (`PercolatorAgaveTrace`) mixing all 21 live opcodes + dead opcodes called by anyone with any inputs, arbitrary external matcher CPIs under `CpiPolicyAgave` (even adversarial matcher code), and arbitrary external Solana programs (`AgaveExternalIxStep`: SPL Token, System Program, third-party DeFi), lifted to atomic signed multi-instruction Agave transactions (**W1** `MessageLayer.SanitizedTx`) and frozen BPF Loader v3 bytecode (**W4** `ProgramDataExec.LoaderLinkedTrace`).

### Honest Hypotheses, Constructive Genesis & Scope Boundaries (Read First)

- **Cryptographic assumptions:** Every Mainnet-instantiated theorem explicitly carries `hUnique` (`≤ 512 B` SHA-256 second-preimage resistance for the `DexVault` PDA) and relies on Ed25519 signature unforgeability (`Ed25519CryptoAssumptions` for W1 `SanitizedTx`). All concrete PDA derivations and Ed25519 curve checks in `MainnetFacts.lean` are decided in-kernel (`by decide`, 0 extra axioms).
- **Initial-state assumptions & Constructive Genesis:** Trace promises assume `ChainGlobalInv df c0` plus scenario-specific account premises (e.g., active insurance receipts, idle portfolio, or healthy starting market). To prove `ChainGlobalInv` is **non-vacuous and constructively reachable**, [`Promises.initDex_establishes_chainGlobalInv`](Percolator/Verify/Promises.lean#L979) / [`Composition.mainnet_initDex_establishes_chainGlobalInv`](Percolator/Verify/Composition.lean#L927) prove that running compiled `Op 0 InitDex` on any clean pre-genesis chain directly establishes `ChainGlobalInv`, and [`HandlerFramesA.op0_initDex_vaultPda_derived_and_offCurve`](Percolator/Verify/HandlerFramesA.lean#L2162) proves `InitDex` enforces `!isSigner vaultPda` and Agave-exact off-curve Ed25519 PDA derivation (`lean-svm` `2d4ad2f`).
- **Explicit frozen costs & opted-in matchers:** You can lose money to birth-frozen trade fees, funding (on the crowded side), capped liquidation fees below MM (including if a loss in another cross-margined market drains shared `freeCap` and triggers a *solvent* liquidation on a healthy leg), or fills by an external `matcherCtx ≠ 0` that you explicitly opted into.
- **Oracle truth, tx ordering & upgrade authority:** The proofs enforce the per-slot oracle *speed limit*, not that an oracle authority reports the true external spot price; liveness theorems assume block inclusion and do not prevent leader tx-ordering/MEV; and W4 bytecode immutability (`mainnetAllProgramsFrozen`) holds once the BPF Loader v3 upgrade authority is burned to `None`.

---

### Flagship Scenario A — Good Market Users & Insurance Immune to Bad Market Blow-Up (Cross-Margin + Bounded Fronting)

- **Plain-English Promise:** A blow-up, bankruptcy, or ADL cascade in an adversarial or failing market `R` can **never** leak bad debt, trigger ADL, cause bankruptcy haircuts, or drain insurance in a healthy market `G` — even when traders cross-margin across `G` and `R` from the same portfolio and even when `G` has bounded insurance fronting (`maxFrontBps_G > 0`) enabled.
- **Concrete Scenario:** A cross-margined trader goes long a healthy Good Market `G` (even with `maxFrontBps_G > 0` active) and short an adversarial/failing Bad Market `R` from the same shared `Portfolio`. Market `R` blows up, goes bankrupt, triggers ADL on `R`, and wipes 100% of the trader's shared `freeCap` to `$0`. Meanwhile, the trader's negative PnL in `G` is covered by `G`'s per-leg `lockedMm` / `posPnl` firewall (their collateral committed to `G`). Result: `G` suffers **`$0` shortfall**, `G`'s traders suffer **`$0` ADL** (`adlLong = adlShort = ADL_ONE`, `oi = rawBasis`) and **`$0` bankruptcy haircut**, and `G`'s insurance suffers **`$0` loss** (`I_G + F_G` is non-decreasing, `I_G` is protected by `insuranceAuth` + the `1 − maxFrontBps_G / 10,000` cash floor, any fronted PnL is repaid 100% senior before `R_G`, and standalone `InsuranceModule` LPs obey the unconditional `1 − maxFrontBps / 10,000` cash floor even through panic withdrawals + resolution!).
- **Proofs That Cover It:**
  - [`Promises.good_market_users_and_insurance_immune_to_bad_market_blowup`](Percolator/Verify/Promises.lean#L3047) / [`Composition.mainnet_good_market_users_and_insurance_immune_to_bad_market_blowup`](Percolator/Verify/Composition.lean#L789)
  - [`Promises.cross_market_rug_isolation`](Percolator/Verify/Promises.lean#L2443), [`Promises.adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Promises.lean#L2585), [`Promises.no_non_bankruptcy_adl_dilution_trace`](Percolator/Verify/Promises.lean#L2658), [`Promises.lp_no_dilution_or_self_trade_drain`](Percolator/Verify/Promises.lean#L2806), [`T11.combined_core_and_module_unconditional_cash_floor`](Percolator/Verify/T11InsuranceModule.lean#L3372)
  - *Honest caveats:* (1) Losing in `R` *can* drain a shared trader's `freeCap` and push their `G` leg below MM, triggering a *solvent* liquidation in `G`; `G`'s `lockedMm` firewall still prevents `R` from creating bad debt or ADL in `G`. (2) If `G` itself were to suffer catastrophic own-market bankruptcy and resolve with unpaid `insFronted`, `InsuranceModule` LPs' worst-case cash loss is unconditionally capped at `≤ maxFrontBps_G / 10,000` (and `$0` when `maxFrontBps_G = 0` or `sumShortfall_G = 0`).

### Flagship Scenario B — Instant Cross-Margin Profit Reuse via Bounded Insurance Fronting (With Unblocked LP Withdrawals)

- **Plain-English Promise:** On a healthy market with bounded insurance fronting enabled (`maxFrontBps > 0`), winning traders can immediately pull realized profit into their shared cross-margin `freeCap` in 1 step and redeploy it on another market without waiting for losers to crank — while fronting exposure is capped by `maxFrontBps`, repayments are 100% senior before `R_m`, and **insurance LPs are NEVER locked in while fronting is outstanding** (Core `Op 9` allows `insuranceAuth` to withdraw up to unencumbered `Mkt.insurance` at any time, and external `InsuranceModule` pays cash-only pro-rata `⌊b · I / S⌋` while pricing deposits at `I + F`!).
- **Concrete Scenario:** A trader wins on Market `G` (`posPnl > 0`) before losers on `G` have settled into `realizedPool`, and immediately reuses that profit as shared cross-margin `freeCap` on Market `H` in 1 transaction (`realizeWinnerPnl` fronts up to `⌊(I + F) · maxFrontBps / 10,000⌋`). While `insFronted > 0`, another insurance LP panics and withdraws 100% of their receipt shares on `InsuranceModule`, and a new LP deposits fresh USDC! Result: (a) the exiting LP immediately receives their unencumbered cash-only pro-rata share `⌊b · I / S⌋` in 1 tx (never locked, because `DEAD_INS_SHARES = 1_000` keeps `S ≥ 1_000 > 0`), (b) the new LP mints shares at combined `I + F` (zero dilution to staying LPs), (c) staying LPs' cash per share `I / S` AND combined NAV `(I + F) / S` BOTH stay non-decreasing (and cash floor stays unconditionally `≥ (1 − maxFrontBps / 10,000)` even if the market later goes bankrupt and resolves!), and (d) any permissionless `RefreshLeg` on losers repays `insFronted` **100% senior** back into `Mkt.insurance` before `Mkt.realizedPool`.
- **Proofs That Cover It:**
  - [`Promises.fronted_profit_reusable_across_markets`](Percolator/Verify/Promises.lean#L3190) / [`Composition.mainnet_fronted_profit_reusable_across_markets`](Percolator/Verify/Composition.lean#L858)
  - [`T11.combined_core_and_module_unconditional_cash_floor`](Percolator/Verify/T11InsuranceModule.lean#L3372), [`T11.insurance_lp_unconditional_cash_floor`](Percolator/Verify/T11InsuranceModule.lean#L1075), [`T11.deposit_at_combined_nav_preserves_both`](Percolator/Verify/T11InsuranceModule.lean#L970), [`T11.withdraw_cash_only_preserves_both`](Percolator/Verify/T11InsuranceModule.lean#L984)
  - [`T10.compiled_creditMarketFromLoser_senior_repayment`](Percolator/Verify/T10Rounding.lean#L862), [`T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards`](Percolator/Verify/T10Rounding.lean#L1372)
  - End-to-end LiteSVM adversarial test: [`boring_17_ins_fronting_lp_nav_sweep_and_freeze_flag`](svm-runner/src/boring_tests.rs)
  - *Honest caveats:* Fronting automatically pauses during ramp cooldown (`150` slots), deficit mode, ADL, or wind-down; exiting LPs who withdraw while `insFronted > 0` take cash-only pro-rata `⌊b · I / S⌋` (forfeiting their slice of uncollected `F` to staying LPs, or they can crank `RefreshLeg` on losers first to pull `F` back into `I`).

---

## 2. All 13 Product-Action Promises (P1–P12 + Exact Balance History)

Every single promise below is presented in **Plain-English Promise → Concrete Scenario → Proofs That Cover It** format.

### 1. Deposit & Vault Custody
- **Plain-English Promise:** Every dollar accounted for in the exchange is backed 1-to-1 in the off-curve `DexVault` PDA (`C + I + R + F = V ≤ vaultSplAmount`, zero SPL delegate, `!isSigner vaultPda` + Agave-exact off-curve PDA derivation enforced at `Op 0 InitDex`). If you deposit into a portfolio and stay idle (no open positions, `matcherCtx = 0`, no signature), nobody can touch, close, or shrink your balance across any sequence of other users' actions.
- **Concrete Scenario:** An attacker runs arbitrary sequences of trades, liquidations, insurance deposits/withdrawals, reward claims, external SPL calls, and adversarial matcher CPIs across other accounts trying to commingle vault funds, run fractional reserves, or siphon an idle depositor's USDC (Prize 3 loose-portfolio attack). Result: `C + I + R + F = V ≤ T_actual` holds at every step, and the idle portfolio stays live with `cap₀ ≤ capₙ` and all 8 leg slots empty.
- **Proofs That Cover It:**
  - [`Promises.deposit_credited_and_vault_solvent`](Percolator/Verify/Promises.lean#L2096) / [`Composition.mainnet_deposit_credited_and_vault_solvent`](Percolator/Verify/Composition.lean#L82)
  - [`HandlerFramesA.op0_initDex_vaultPda_derived_and_offCurve`](Percolator/Verify/HandlerFramesA.lean#L2162)
  - *Honest caveat:* Unsolicited direct SPL Token transfers into `vaultTok` can raise `T_actual` above `V` (`V ≤ T_actual`), which stays conservatively over-collateralized; requires `ChainGlobalInv` at `c0` (established constructively by `Op 0 InitDex`) and `hUnique`.

### 2. Withdraw Above IM in 1 Tx
- **Plain-English Promise:** Whenever your total collateral minus your withdrawal stays at or above your initial margin (with fresh oracles), you have a concrete signed single transaction that withdraws your USDC in **1 transaction** with zero revert; every withdrawal strictly requires your wallet signature and pinned quote mint / vault PDA.
- **Concrete Scenario:** During volatile trading, a user with excess collateral above IM signs a single `WithdrawCollateral` transaction while attackers attempt either to block their withdrawal or to forge a withdrawal to a spoofed token account / vault PDA. Result: the user's constructed `SanitizedTx` executes cleanly in 1 tx crediting `destTok` and debiting `vaultTok` by exact `amount`, while any unsigned or mis-pinned `Op 7` unconditionally fails.
- **Proofs That Cover It:**
  - [`Promises.withdraw_above_im_in_one_tx`](Percolator/Verify/Promises.lean#L2149) / [`Composition.mainnet_withdraw_above_im_in_one_tx`](Percolator/Verify/Composition.lean#L108)
  - [`Liveness.p7_sanitized_withdraw_tx_exists`](Percolator/Verify/Liveness.lean#L2462), [`T2.op7_withdraw_outflow_authorized`](Percolator/Verify/T2OutflowAuth.lean)
  - *Honest caveat:* Assumes Solana block inclusion and fresh oracle slots for active legs (`ChainWithdrawReady`); does not prevent a block leader from ordering another transaction ahead of yours (MEV).

### 3. Trade & Opted-In Matcher Bounds
- **Plain-English Promise:** Without your signature, nobody can withdraw your funds, close your account, execute signed bilateral trades, or change your `owner` or `matcherCtx`. Any non-signing change to your portfolio can *only* come from: (a) a matcher you explicitly opted into (`matcherCtx ≠ 0`), with exact per-leg capital loss bounded by `settleLoss + tradeFee + spreadPaid` across all 5 trade modes and strictly positive post-trade active leg margins (`≥ minMm`), (b) a below-MM liquidation, (c) own-market PnL / dead-leg settlement, or (d) post-outage force-close / resolved claim. Peripheral `LimitMatcher` authenticates both `lpPfl` and the Core caller (blocking cross-owner orderbook griefing and enforcing symmetric OCO partial-fill cleanup).
- **Concrete Scenario:** A malicious counterparty or rogue external matcher program (executed via CPI-Out under `CpiPolicyAgave`, even reallocating memory or mutating lamports) tries to hijack an account without the owner's signature, sneak an un-opted-in fill onto a portfolio with `matcherCtx = 0`, spoof `LimitMatcher` / `OracleAmmMatcher` CPIs or cross-owner cancel orders, or exploit a fee/spread accounting bug in `tradeCore` across modes 0–4 to drain extra capital from an opted-in maker. Result: unsigned withdrawals, closures, and signed trades are impossible; every opted-in matcher leg is byte-linked (`MatcherTradeLeg.valid`), satisfies `totalCap₁ ≤ totalCap₂ + ΣsettleLoss + Σfee + ΣspreadPaid`, maintains active leg margin `≥ minMm`, and `LimitMatcher` rejects unauthenticated callers and cross-owner griefing.
- **Proofs That Cover It:**
  - [`Promises.only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Promises.lean#L2226) / [`Composition.mainnet_only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Composition.lean#L156)
  - [`KernelSpecs.kernel_tradeCore_cap_spec`](Percolator/Verify/KernelSpecs.lean#L14560), [`KernelSpecs.kernel_tradeCore_effQtyPos_spec`](Percolator/Verify/KernelSpecs.lean#L14580), [`KernelSpecs.kernel_tradeCore_spec`](Percolator/Verify/KernelSpecs.lean#L15195), [`KernelSpecs.kernel_syncLegMargins_active_margin_spec`](Percolator/Verify/KernelSpecs.lean#L3310), [`Liveness.verifyLegFreshAgainstMkt_active_margin_ge_minMm`](Percolator/Verify/Liveness.lean#L1267)
  - [`T12.limitMatcher_fillOrders_authenticates_lpPfl_and_caller`](Percolator/Verify/T12LimitMatcher.lean#L123), [`T12.limitMatcher_cross_owner_grief_impossible`](Percolator/Verify/T12LimitMatcher.lean#L194)
  - *Honest caveat:* `Op 23` mode-1 reduce/close with `limitPrice ≠ 0` intentionally permits wide outage closes outside `mark ± maxMove` (still strictly gated by the taker's signed `limitPrice`). If you opt into a buggy/hostile matcher, it can still fill you up to the core's margin, fee, and spread bounds.

### 4. Fees & Funding
- **Plain-English Promise:** Every market's `tradeFeeBps`, `fundingCfg`, and `rewardRecipient` are permanently frozen at creation. **100% of every trade fee** routes directly into `Market.rewardAccrued` / `Dex.totalRewards` — **`$0` to `Market.insurance` and `$0` to any DEX admin** — and per-slot built-in funding is strictly bounded by the birth-checked 8-hour rate cap against `tradeFeeBps × SLOTS_PER_8H`, with compiled `UpdateOracle` linked directly to `computeBuiltInFunding` (and zero funding on the `fundingCfg = 0` path).
- **Concrete Scenario:** A whale deposits into `Market.insurance` and wash-trades against themselves to recapture their own trade fees while spiking `premiumEwma` to farm funding from opposing traders — or an operator tries to hike fees mid-position. Result: `tradeFeeBps`, `fundingCfg`, and `rewardRecipient` never change; `$0` of trade fees ever enter `Market.insurance` (killing the insurance-recapture wash-trade loop); and `checkFundingCfg` + `computeBuiltInFunding` + compiled `UpdateOracle` enforce `maxFundBps × decaySlots ≤ tradeFeeBps × SLOTS_PER_8H`, `fundE6 ≤ remBudget`, and exact directional `kLong`/`kShort` updates.
- **Proofs That Cover It:**
  - [`Promises.trade_fee_and_funding_bounded`](Percolator/Verify/Promises.lean#L2286) / [`Composition.mainnet_trade_fee_and_funding_bounded`](Percolator/Verify/Composition.lean#L177)
  - [`KernelSpecs.kernel_creditTradeFee_spec`](Percolator/Verify/KernelSpecs.lean#L2541), [`KernelSpecs.kernel_computeBuiltInFunding_spec`](Percolator/Verify/KernelSpecs.lean#L5240), [`T5.checkFundingCfg_ok_spec`](Percolator/Verify/T5OracleAuth.lean), [`T5.op4_updateOracle_exact_k_direction_and_funding`](Percolator/Verify/T5OracleAuth.lean#L1199), [`T5.op4_updateOracle_fundingCfg0_zero_funding`](Percolator/Verify/T5OracleAuth.lean#L2168), [`T10.compiled_creditTradeFee_all_to_rewards_and_conservation`](Percolator/Verify/T10Rounding.lean)
  - *Honest caveats:* (1) Because `rewardRecipient` is permissionlessly chosen at `CreateMarket`, **traders should verify that a market's immutable `rewardRecipient` is a fair/competitive reward program** (e.g., an audited `RewardModule` PDA rather than a market creator's personal wallet, which could otherwise rebate wash-trade fees off-chain). (2) If `fundingCfg = 0`, the market's `oracleAuth` supplies external `fundE6` within `maxAllowed − |Δmark|` (or `0` when omitted).

### 5. Hold a Position / Price Speed Limit
- **Plain-English Promise:** A market's `oracleAuth`, `maxMoveBps`, `imBps`, and `mmBps` are frozen at birth. Across **every atomic step of the entire trace**, oracle updates strictly advance the slot (`curSlot > lastOracleSlot`), clamp `|ΔmarkPrice|`, `|ΔkLong|`, and `|ΔkShort|` to `≤ oldPrice × effOracleMaxMoveBps / 10,000` (halved on consecutive slots), and move `kLong`/`kShort` in the exact direction of `ΔmarkPrice` plus bounded funding. Positions opened at IM survive clamped steps above MM, and under a 4-slot adversarial leader blackout (`< 3.81%` 5-slot compound move at `75 bps/slot`), incur zero bad debt.
- **Concrete Scenario:** A compromised or erratic oracle feed attempts a same-slot sandwich update, a sign-inverted `k` update, or a 50% flash-crash wick, or a minority validator censors liquidations for `K = 4` consecutive slots while pushing the mark price at maximum speed. Result: same-slot updates revert (`PErr.oracleSameSlot = 126`), every single trace transition obeys `OracleMarkClamped` (whole-trace byte-linked clamp) and exact `kLong`/`kShort` direction vs `ΔmarkPrice`, consecutive slots halve the cap, and a properly margined IM position survives the 5-slot blackout window with `$0` bad debt.
- **Proofs That Cover It:**
  - [`Promises.price_speed_limit_and_survival`](Percolator/Verify/Promises.lean#L2362) / [`Composition.mainnet_price_speed_limit_and_survival`](Percolator/Verify/Composition.lean#L232)
  - [`Promises.trace_oracleMarkClamped`](Percolator/Verify/Promises.lean#L1477), [`T5.p3_compiled_handleUpdateOracle_speed_limit`](Percolator/Verify/T5OracleAuth.lean), [`T5.op4_updateOracle_exact_k_direction_and_funding`](Percolator/Verify/T5OracleAuth.lean#L1199), [`T7T8.concrete_k4_five_slot_compound_under_381bps`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean)
  - *Honest caveat:* Trusts `oracleAuth` within the per-slot speed limit; markets with zero open interest (`OI = 0` and `rawBasis = 0`) intentionally snap directly to the new oracle price.

### 6. Cross-Margin Rug Isolation
- **Plain-English Promise:** Over **any** trace (no `hNoMktB` restriction!), every settlement record on healthy market `B` is byte-linked to pre-state chain bytes (`SettleRecord.linkedToChain`), and `B`'s cumulative shortfall is bounded strictly by `B`'s own `Σ (r.loss − r.posPnl − r.lockedMm)` — shared `freeCap` and all other markets disappear completely from the bound.
- **Concrete Scenario:** An attacker spins up a permissionless rug market `R`, gets cross-margined traders on market `B` to take exposure in `R`, and crashes `R` to drain every cross-margined portfolio's shared `freeCap` to `$0` (Mango Markets / unified-account contagion attack). Result: `R` cannot inject a single atom of bad debt or trigger ADL in `B`; as long as `B`'s own settlements stay within each leg's `posPnl + lockedMm`, `B` ends with `sumShortfallB = 0`, `deficitMode = 0`, and `adlLong = adlShort = ADL_ONE`.
- **Proofs That Cover It:**
  - [`Promises.cross_market_rug_isolation`](Percolator/Verify/Promises.lean#L2443) / [`Composition.mainnet_cross_market_rug_isolation`](Percolator/Verify/Composition.lean#L288)
  - Flagship joint corollary with insurance LP immunity: [`Promises.good_market_users_and_insurance_immune_to_bad_market_blowup`](Percolator/Verify/Promises.lean#L3047) / [`Composition.mainnet_good_market_users_and_insurance_immune_to_bad_market_blowup`](Percolator/Verify/Composition.lean#L789)
  - *Honest caveat:* Losing in `R` *can* drain your shared `freeCap` and trigger a *solvent* liquidation on your `B` leg; `B`'s per-leg `lockedMm` firewall still blocks bad debt and ADL in `B`.

### 7. Liquidation
- **Plain-English Promise:** You can only be liquidated on a leg when your portfolio is below MM (or already bankrupt). S1(a) enforces strict mode separation on-chain: solvent liquidations (`mode = 1`) require `shortfall = 0` and never trigger ADL; bankruptcy liquidations (`mode = 0`) require `shortfall > 0`. Liquidation fees are capped and deficit-scaled, your other 7 leg slots are untouched byte-for-byte, and your collateral loss never exceeds `freeCap + that leg's lockedMm`.
- **Concrete Scenario:** A malicious liquidator tries to liquidate a healthy above-MM trader, or calls `Op 12 mode = 0` on a *solvent* underwater trader to artificially drop `adlSide < ADL_ONE` and pin insurance LPs from withdrawing (the Round 4 `WithdrawInsurance` pin bug), or tries to raid collateral locked on another leg. Result: healthy legs revert (`PErr.positionHealthy = 116`), `mode = 0` reverts unless `shortfall > 0` (`mode == 1 ∨ shortfall > 0`), the other 7 legs are byte-identical (`otherLegsBytesEq`), and `totalCap` drops by at most `freeCap + leg.lockedMm`.
- **Proofs That Cover It:**
  - [`Promises.liquidation_only_below_mm_with_capped_fee`](Percolator/Verify/Promises.lean#L2512) / [`Composition.mainnet_liquidation_only_below_mm_with_capped_fee`](Percolator/Verify/Composition.lean#L322)
  - [`T2.op12_liquidate_outflow_authorized`](Percolator/Verify/T2OutflowAuth.lean)
  - *Honest caveat:* Liquidations are permissionless once below MM; a liquidation in one leg consumes shared `freeCap` first (plus that leg's `lockedMm`), which can lower margin available to your other legs if you are cross-margined.

### 8. ADL & Haircut Value Bound (Including Per-User 1-ULP Bounds)
- **Plain-English Promise:** Across every step of a market's life, ADL can **only** fire on an actual own-market bankruptcy (`shortfall > 0`), and across any zero-shortfall trace — including `Op 11`, `Op 13`, `Op 15`, and `Op 23` — `adlLong` and `adlShort` **never drop** (`NoNonBankruptcyAdlDilution`). Cumulative winner haircuts plus fronting write-offs obey an exact pure-`Nat` whole-trace conservation law bounded by `R_N + sumDust + sumShortfall ≤ R_N + sumDust + sumFirewall`. Moreover, every individual user leg's post-ADL effective size `eff` is bracketed within **1 ULP** (`eff ≤ ideal ≤ eff + rawB / ADL_ONE + 1`) of exact ideal pro-rata scaling.
- **Concrete Scenario:** During a severe single-market crash, an adversarial crank tries to trigger ADL on solvent liquidations, silently dilute `adlLong`/`adlShort` via `Op 11/13/15/23` without bankruptcy, over-haircut winners beyond own-market shortfall, hide fronting write-offs outside conservation, or asymmetrically shave one individual winner's position far below pro-rata. Result: every ADL event proves `0 < shortfall`; zero-shortfall traces keep `adlLong`/`adlShort` non-decreasing (`no_non_bankruptcy_adl_dilution_trace`); `sumHaircut + sumFrontWriteOff + F_N ≤ R_N + sumDust + sumFirewall` holds identically; and `AdlScaleBound` enforces both lower and upper 1-ULP per-user ADL scaling bounds on both long and short sides.
- **Proofs That Cover It:**
  - [`Promises.adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Promises.lean#L2585) / [`Composition.mainnet_adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Composition.lean#L369)
  - [`Promises.no_non_bankruptcy_adl_dilution_trace`](Percolator/Verify/Promises.lean#L2658) / [`Composition.mainnet_no_non_bankruptcy_adl_dilution_trace`](Percolator/Verify/Composition.lean#L419)
  - [`Spec.adlScaleBound_of_invs`](Percolator/Verify/Spec.lean#L1019), [`Spec.perUser_derivedAdl_effQty_bounds`](Percolator/Verify/Spec.lean#L340)
  - *Honest caveat:* The aggregate `sumHaircut + sumFrontWriteOff + F_N ≤ R_N + sumDust + sumFirewall` inequality applies from a clean market start (`P⁺₀ = R₀ = F₀ = 0`) when aggregate credited gains do not exceed settled losses (`sumGain ≤ sumLoss`).

### 9. Collecting Winnings
- **Plain-English Promise:** When a market enters deficit mode while positions remain open, winner payouts are escrowed so fast bots cannot drain `realizedPool` ahead of other winners. On healthy markets, winner payouts follow exact ADL-first / insurance-second settlement order (`creditSatGain`, senior `insFronted` repayment before `realizedPool` in `creditMarketFromLoser`, and exact backed + bounded-fronted payout guards in `realizeWinnerPnl`). When resolved or haircut, payouts round down pro-rata (`⌊p × R / T⌋`): early claimers can never dilute later claimers, and total payouts never exceed the realized pool.
- **Concrete Scenario:** Market `M` suffers bad debt (`deficitMode = 1`) leaving `$80` in `realizedPool` against `$100` of winning `posPnl`. A high-frequency bot tries to refresh first and grab 100% of its `$50` profit, leaving later winners with only `$30` against `$50` (bank-run queue jumping), or tries to drain insurance ahead of ADL/repayment ordering. Result: `realizeWinnerPnl` escrows payouts (`Δcapital = 0`) while `rawBasis > 0`, enforces exact payout/fronting guards and senior repayment ordering on healthy markets, and once resolved, `haircutPayoutU64` and `ClaimResolved` pay exact floored pro-rata `⌊p × resNum / resDen⌋`, where later claimers' ratio is monotonically non-decreasing.
- **Proofs That Cover It:**
  - [`Promises.winnings_paid_prorata_no_queue_jumping`](Percolator/Verify/Promises.lean#L2703) / [`Composition.mainnet_winnings_paid_prorata_no_queue_jumping`](Percolator/Verify/Composition.lean#L444)
  - [`KernelSpecs.kernel_realizeWinnerPnl_spec`](Percolator/Verify/KernelSpecs.lean#L2120), [`T10.compiled_creditSatGain_exact`](Percolator/Verify/T10Rounding.lean#L748), [`T10.compiled_creditMarketFromLoser_senior_repayment`](Percolator/Verify/T10Rounding.lean#L862), [`T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards`](Percolator/Verify/T10Rounding.lean#L1372), [`T10.compiled_haircutPayoutU64_rounds_down`](Percolator/Verify/T10Rounding.lean)
  - *Honest caveat:* Integer floor-division rounding dust (`< 1` atom per claim) weakly favors remaining claimants.

### 10. Oracle / Exchange Outage Exit
- **Plain-English Promise:** If a market's oracle stops updating past `maxStaleness` **or** the market enters `deficitMode ≠ 0` even with a live oracle, anyone can permissionlessly start wind-down (`Op 14`), force-close opposing pairs after `exitWindow` (`Op 15`), resolve the market (`Op 16`), claim pro-rata winnings (`Op 17`), and withdraw collateral in **`≤ OI₀ + 4`** compiled transactions — with constructive single-tx success proved for **all 4 outage-exit opcodes (`Op 14/15/16/17`)**. An unrelated dead market can never block you from trading or withdrawing on healthy markets.
- **Concrete Scenario:** A third-party oracle operator disappears permanently — or a live-oracle market suffers bad debt (`deficitMode ≠ 0`) — while traders hold open positions on that market AND simultaneously hold healthy positions on BTC/ETH in the same cross-margin portfolio. Result: anyone can permissionlessly crank `Op 14 StartWindDown` (both stale-oracle and live-oracle `deficitMode ≠ 0`) → `≤ OI₀` calls to `Op 15 ForceClosePair` → `Op 16 ResolveMarket` → `Op 17 ClaimResolved` → `Op 7 WithdrawCollateral`, while healthy markets remain completely unblocked (`ReadsWithin`/`WritesWithin` frame independence).
- **Proofs That Cover It:**
  - [`Promises.outage_exit_bounded_slots_and_txs`](Percolator/Verify/Promises.lean#L2763) / [`Composition.mainnet_outage_exit_bounded_slots_and_txs`](Percolator/Verify/Composition.lean#L467)
  - [`Liveness.op14_startWindDown_deficitMode_succeeds`](Percolator/Verify/Liveness.lean#L2651), [`Liveness.p8_all_outage_exit_ops_constructive`](Percolator/Verify/Liveness.lean#L6585), [`Liveness.can_always_exit_stale_market_bounded`](Percolator/Verify/Liveness.lean#L6924), [`Liveness.unrelated_dead_market_never_blocks_exit`](Percolator/Verify/Liveness.lean#L6949)
  - *Honest caveat:* Covers stale-oracle / deficit-mode wind-down and flat 1-tx withdrawal; closing an open position on a *live, healthy, fresh* market still requires a counterparty or waiting until the oracle becomes stale.

### 11. Provide Insurance (`InsuranceModule`) / LP / Vault / AMM / Rewards
- **Plain-English Promise:** Insurance LP share accounting lives in the standalone zero-key [`Percolator.InsuranceModule`](Percolator/InsuranceModule.lean) (`insurance_module.so`, using 7-account real-cluster `InitPool` PDA allocation via `invoke_signed` with `cooldownSlots ≤ 1_512_000`), while Core DEX simply enforces birth-frozen `Mkt.insuranceAuth` custody: permissionless deposit at any time (`Op 8`) and `insuranceAuth`-signed withdrawal up to unencumbered `Mkt.insurance` at any time (`Op 9`). Coupled Core + compiled `InsuranceModule` steps refine directly to `InsPoolStep`: insurance LPs are **never locked in while `insFronted > 0`** (even for 100% of their receipt shares), deposits at `I + F` and cash-only withdrawals at `I` both keep staying LPs' cash floor `I / S` and combined NAV `(I + F) / S` non-decreasing, and every non-signing LP's worst-case cash value is **unconditionally bounded by `(I₀ + F₀) · (10,000 − maxFrontBps) · Sₙ ≤ Iₙ · 10,000 · S₀`** (worst-case loss `≤ maxFrontBps / 10,000` even through panic withdrawals, new deposits, AND bankruptcy + resolution; `0%` loss when `maxFrontBps = 0` or `sumShortfall = 0`). Peripheral `PercolatorVault`, `OracleAmmMatcher`, `RewardModule`, and `LimitMatcher` enforce `DEAD_PV_SHARES = 1_000` + DEX-pinned vault ops (`SetVaultMatcher`/`TakeoverLiquidate` + `margin ≥ minMm`), DEX-pinned AMM quotes + unauthenticated Op 2 no-vol-mutation + post-ADL mode-4 guard, bounded 2× reserve ratchet + dust-bid decay + `verifyRewAuthPda` in the external `RewardModule` Gavel `xy=k` batch auction, and authenticated `LimitMatcher` orderbook fills.
- **Concrete Scenario:** An attacker runs an ERC-4626 donation attack on `InsuranceModule` or `PercolatorVault`, tries to dilute LPs by depositing while `insFronted > 0`, triggers a panic bank-run where 99% of other LPs withdraw cash while `insFronted > 0` right before the market goes bankrupt and resolves, spoofs a foreign DEX on `PercolatorVault`/`OracleAmmMatcher`, tries to pump `RewardModule`'s reserve rate with 1-atom dust bids, or tries to withdraw Core `Mkt.insurance` without `insuranceAuth` signing. Result: `DEAD_INS_SHARES = 1_000` defeats donation inflation and guarantees `totalShares ≥ 1_000` forever; `InitPool` pins PDA + `cooldownSlots ≤ 1_512_000`; unsigned Core `Op 9` reverts; coupled Core + `InsuranceModule` transitions preserve the unconditional `(1 − maxFrontBps / 10,000)` LP cash floor; and peripheral vaults/AMMs/rewards reject cross-DEX spoofing, unauthenticated vol mutation, and dust-bid reserve ratchets.
- **Proofs That Cover It:**
  - [`Promises.lp_no_dilution_or_self_trade_drain`](Percolator/Verify/Promises.lean#L2806) / [`Composition.mainnet_lp_no_dilution_or_self_trade_drain`](Percolator/Verify/Composition.lean#L492)
  - [`T11InsuranceModule.lean`](Percolator/Verify/T11InsuranceModule.lean) (`compiled_initPool_checks`, `compiled_deposit_pricing_and_cpi`, `compiled_withdraw_cash_only_and_auth`, `insurance_lp_unconditional_cash_floor`, `combined_core_and_module_unconditional_cash_floor`)
  - [`T6ShareMath.lean`](Percolator/Verify/T6ShareMath.lean) (`pv_setVaultMatcher_dex_pinned`, `pv_takeoverLiquidate_dex_pinned`, `pv_verifyLegMarketEntry_margin_ge_minMm`)
  - [`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean) (`amm_quote_dex_pinned`, `amm_unauthenticated_op2_no_vol_mutation`, `amm_post_adl_mode4_not_reducing`)
  - [`T9RewardModule.lean`](Percolator/Verify/T9RewardModule.lean) (`nextReserveRateU64_ratchet_bounded_2x`, `nextReserveRateU64_dust_bid_decays`, [`RewardModule.verifyRewAuthPda`](Percolator/RewardModule.lean#L435)) & [`T12LimitMatcher.lean`](Percolator/Verify/T12LimitMatcher.lean)
  - *Honest caveats:* (1) Core `insuranceAuth` custody & cash floor are proved across the full DEX trace and coupled to compiled `InsuranceModule` (`combined_core_and_module_unconditional_cash_floor`); `PercolatorVault` (`T6`), `OracleAmmMatcher` (`T7T8`), `RewardModule` (`T9`), and `LimitMatcher` (`T12`) are proved as standalone compiled program specs. (2) Insurance LP yield comes from external fee/reward donations into permissionless Core `Op 8 DepositInsurance`. (3) AMM LPs still face directional and stale-quote LVR by design.

### 12. No Admin / Frozen Rules
- **Plain-English Promise:** All DEX and market birth parameters (including `maxFrontBps`, `tradeFeeBps`, `imBps`, `mmBps`, `maxMoveBps`, `oracleAuth`, `rewardRecipient`, `fundingCfg`) are permanently immutable once created. Closed `MAGIC_CLOSED` (`DEAD`) accounts can never be revived, and every deleted admin opcode across Core DEX (`1, 3, 20, ≥ 24`), `OracleAdapter` (`≥ 2`), and `OracleAmmMatcher` (`1, 3`) unconditionally reverts with `PErr.invalidInstruction`.
- **Concrete Scenario:** A rogue admin or governance attacker tries to call legacy admin/sweep/delist opcodes, alter a live market's margin/fee/fronting parameters, or revive a closed account in the same transaction via lamport refund (same-tx account revival attack). Result: every dead opcode fails cleanly without mutating state, `DexBirthFrozenOff` and `MktBirthFrozenOff` stay byte-identical across the entire trace, and `MAGIC_CLOSED` is permanently absorbing.
- **Proofs That Cover It:**
  - [`Promises.market_rules_frozen_no_admin`](Percolator/Verify/Promises.lean#L2921) / [`Composition.mainnet_market_rules_frozen_no_admin`](Percolator/Verify/Composition.lean#L575)
  - **W4 Frozen BPF Loader Lift:** [`Promises.frozen_loaderLinked_preserves_promises`](Percolator/Verify/Promises.lean#L3508) / [`Composition.mainnet_frozen_loaderLinked_promises`](Percolator/Verify/Composition.lean#L684)
  - *Honest caveat:* W4 bytecode immutability (`mainnetAllProgramsFrozen`) holds once the BPF Loader v3 upgrade authority is burned to `None`.

### 13. Exact Balance History
- **Plain-English Promise:** Between any two blocks where your portfolio is active, every single change to your total collateral (`capital + totalLockedMm`) decomposes into a concrete list of typed, byte-linked, mathematically bounded events (`BoundedLedgerChain` — zero arbitrary `capDelta` escape hatch) whose exact signed sum equals `totalCap_end − totalCap_start` to the last atom.
- **Concrete Scenario:** After thousands of interleaved transactions — deposits, withdrawals, signed trades across modes 0–4, multi-leg matcher fills, refreshes, liquidations, dead-leg clears, force closes, and resolved claims — an auditor inspects a user's collateral history looking for any unexplained balance drift or unmodeled accounting leak. Result: every step maps to a validated `BoundedStepEvent` (with byte-linked `SettleRecord.linkedToChain` and explicit `settleLoss + fee + spreadPaid` trade bounds) telescoping to exact `totalCap_N − totalCap_0`.
- **Proofs That Cover It:**
  - [`Promises.account_balance_ledger_exact_and_bounded`](Percolator/Verify/Promises.lean#L2975) / [`Composition.mainnet_account_balance_ledger_exact_and_bounded`](Percolator/Verify/Composition.lean#L603)
  - *Honest caveat:* Ties all 12 promises above into one telescoping per-account accounting equation while the portfolio remains active across `c0 → cN` (`ChainActivePflOk`).

---

## 3. Audit Closure, W1/W4 Lifts, Bounty Corollary & TCB

### Proof Hardening Summary

| Area | Machine-Checked in `percolator-lean` v2.2 + `lean-svm` `2d4ad2f` |
|---|---|
| **Settlement & Oracle Byte Linkage** | `SettleRecord.linkedToChain` ties every settlement record directly to pre-state `Chain` leg/market bytes across `HandlerFrames*`, `Promises.trace_oracleMarkClamped` enforces `OracleMarkClamped` on every trace step, and `T5.op4_updateOracle_exact_k_direction_and_funding` / `op4_updateOracle_fundingCfg0_zero_funding` link exact directional `kLong`/`kShort` updates and compiled `computeBuiltInFunding`. `Hygiene.auditRecordLinkage` enforces field coverage on every `lake build`. |
| **Trade Capital Bounds & Active Margins** | `KernelSpecs.kernel_tradeCore_cap_spec`, `kernel_tradeCore_effQtyPos_spec`, `kernel_syncLegMargins_active_margin_spec`, and `Liveness.verifyLegFreshAgainstMkt_active_margin_ge_minMm` enforce `totalCap₁ ≤ totalCap₂ + settleLoss + fee + spreadPaid` across all 5 trade modes and active-leg margin `≥ minMm`. |
| **Constructive Genesis & Off-Curve Vault** | [`Promises.initDex_establishes_chainGlobalInv`](Percolator/Verify/Promises.lean#L979) / [`Composition.mainnet_initDex_establishes_chainGlobalInv`](Percolator/Verify/Composition.lean#L927) constructively reach `ChainGlobalInv` via `Op 0 InitDex`, and [`HandlerFramesA.op0_initDex_vaultPda_derived_and_offCurve`](Percolator/Verify/HandlerFramesA.lean#L2162) proves `!isSigner vaultPda` + Agave off-curve PDA derivation. |
| **ADL Non-Dilution, 1-ULP & Payout Order** | [`Promises.no_non_bankruptcy_adl_dilution_trace`](Percolator/Verify/Promises.lean#L2658) proves zero-shortfall traces never drop `adlLong`/`adlShort`, `Spec.AdlScaleBound` proves per-user 1-ULP bounds, and `T10` (`compiled_creditSatGain_exact`, `compiled_creditMarketFromLoser_senior_repayment`, `compiled_realizeWinnerPnl_exact_payout_and_fronting_guards`) proves exact winner payout and ADL-first / senior-repayment ordering. |
| **Constructive Outage Exit & Coupled `InsuranceModule`** | [`Liveness.op14_startWindDown_deficitMode_succeeds`](Percolator/Verify/Liveness.lean#L2651) and [`Liveness.p8_all_outage_exit_ops_constructive`](Percolator/Verify/Liveness.lean#L6585) prove single-tx constructive success for all 4 outage-exit ops (`Op 14/15/16/17`, incl. live-oracle `deficitMode ≠ 0`); [`T11.combined_core_and_module_unconditional_cash_floor`](Percolator/Verify/T11InsuranceModule.lean#L3372) couples Core + compiled `InsuranceModule` → `InsPoolStep`. |

### W1 / W4 Lifts, Bounty Corollary & TCB

- **W1 Multi-Instruction `SanitizedTx` Lift:** [`Composition.mainnet_sanitized_multiIx_preserves_promises`](Percolator/Verify/Composition.lean#L646) (via `LeanSVM.Verify.ProgramTrace`) lifts `ChainGlobalInv` and all trace-level promises across arbitrary atomic signed multi-instruction Agave transactions (`execMultiIxTx`).
- **W4 Frozen BPF Loader Lift:** [`Composition.mainnet_frozen_loaderLinked_promises`](Percolator/Verify/Composition.lean#L684) links frozen `ProgramData` ELF bytes (`mainnetAllProgramsFrozen`) directly to `Program.dispatch` execution.
- **Prizes 1–3 Bounty Corollary:** [`Composition.mainnet_bounty_not_claimable`](Percolator/Verify/Composition.lean#L725) proves Prizes 1–2 (BTC/ETH insurance receipts) and Prize 3 (idle loose portfolio) are protected against all non-owner-signed traces given `hUnique`, `ChainGlobalInv`, and the initial receipt/portfolio state premises. **Prizes 4 & 5** (cross-margin portfolio & AMM vault) are explicitly excluded as claimable by design through honest directional price moves, funding, or LVR.
- **0-Hypothesis Non-Vacuity Witnesses:** [`Composition.mainnet_nonvacuous_deployment`](Percolator/Verify/Composition.lean#L958) (kernel-decided PDA derivations & curve checks) and [`HandlerFramesC.concrete_succeeding_agave_matcher_witness`](Percolator/Verify/HandlerFramesC.lean) (concrete `CpiPolicyAgave` matcher CPI returning `0`, mutating lamports & reallocating `+10,240 B`).
- **Trusted Computing Base (TCB):**
  1. Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` only — `0 sorry`, `0 warnings`, `0` custom axioms, `0 bv_decide`, `0 native_decide`, `0` heartbeat bumps, `0` unconstrained existentials enforced on every `lake build` by `HygieneCheck` across all **`4,080`** `Percolator.Verify.*` kernel theorems).
  2. `lean-svm` (`2d4ad2f`) compiler backend (`Lower`/`Optimize` + ELF encoding; all **9** production ELFs pass `lean-svm build --certify` with `validateProgramRefinement = true` and 0 unverified peephole rewrites).
  3. Agave runtime/syscall faithfulness (`LeanSVM.Verify` W1–W4), classic SPL Token v1 USDC (`Tokenkeg…`), Ed25519 signature unforgeability, ≤ 512 B SHA-256 second-preimage resistance for `DexVault` (`hUnique`), and burning the BPF Loader upgrade authority to `None`.

---

## 4. Proof Suite Map (`Percolator/Verify/` — 20 Modules, 64,616 LoC)

Built directly on native `LeanSVM.Verify` (`lean-svm` `2d4ad2f`: Agave-exact Ed25519 off-curve PDA runtime, W1–W9, `HandlerFootprint`, `ProgramTrace`, `DoStep`, `MathSpecs`, `SharePool`, `SplTokenSpecs`, `ChainLiveness`, and `Hygiene.auditRecordLinkage`), with automatic build-enforced auditing via [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean):

| Module | LoC | Public Thms | Role |
|---|---:|---:|---|
| [`Assumptions.lean`](Percolator/Verify/Assumptions.lean) | 498 | 34 | `PercolatorTCB`, `DeploymentFacts`, W1 `Ed25519CryptoAssumptions`, 128 B / 400 B `FieldSpan` layouts, dead-op rejection |
| [`MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean) | 346 | 13 | Concrete 0-hyp `mainnetDeploymentFacts`, 1-hyp `mainnetPercolatorTCB`, all 9 certified ELF SHA-256 constants, W4 `LoaderLinkedTrace` freeze helpers |
| [`Spec.lean`](Percolator/Verify/Spec.lean) | 2,090 | 76 | 4-bucket `ChainDexConserved` (`C+I+R+F = V ≤ T`), `ChainMktMaxFrontValid` & `MktInsStepLaw`, `AdlScaleBound`, byte-linked `SettleRecord.linkedToChain` & `OracleMarkClamped`, `BoundedStepEvent` with trade bounds, `NoNonBankruptcyAdlDilution`, `ActiveLegMarginPositive`, `ChainStepSummary` |
| [`KernelSpecs.lean`](Percolator/Verify/KernelSpecs.lean) | 15,248 | 146 | Unified unconditional compiled specs for all shared internal kernels (`creditMarketFromLoser`, `realizeFrontedPnl`, `realizeWinnerPnl`, 100%-to-rewards `creditTradeFee`, `computeBuiltInFunding`, `settleFirewallLoss`, `applyAdlToSide`, `settleAndRefreshLeg`, `kernel_syncLegMargins_active_margin_spec`, `kernel_tradeCore_effQtyPos_spec`, unified `tradeCore`/`tradeNettedCore` + `OtherMktLegsPres`) |
| [`HandlerFramesA.lean`](Percolator/Verify/HandlerFramesA.lean) | 4,034 | 9 | Compiled `ChainStepSummary` + market lifecycle for Ops `0, 2, 4, 5, 6, 7, 8, 9` (incl. `op0_initDex_vaultPda_derived_and_offCurve` + 7-account Core Op 8/9 + `MktInsStepLaw`) |
| [`HandlerFramesB.lean`](Percolator/Verify/HandlerFramesB.lean) | 12,913 | 8 | Compiled `ChainStepSummary` + market lifecycle for Ops `10–17` (calls unified `KernelSpecs`, merged Mode 0/1 `Liquidate` commit proof, byte-linked `SettleRecord`, `ResolveMarket` fronting write-off) |
| [`HandlerFramesC.lean`](Percolator/Verify/HandlerFramesC.lean) | 6,406 | 8 | Compiled `ChainStepSummary` + market lifecycle for Ops `18, 19, 21, 22, 23` (calls unified `KernelSpecs` for multi-leg Op 23 under W2 `CpiPolicyAgave` + 0-hyp realloc witness) + dead ops |
| [`HandlerFrames.lean`](Percolator/Verify/HandlerFrames.lean) | 299 | 1 | Master 21-op + dead-op `dispatch_chainStepSummary` discharging `PercolatorDispatchStepSummary` |
| [`T2OutflowAuth.lean`](Percolator/Verify/T2OutflowAuth.lean) | 584 | 7 | Compiled 4-site SPL outflow authorization (`Op 7, 9, 12, 21`, incl. `insuranceAuth`-signed Op 9) & S1(a) `Op 12` mode separation |
| [`T5OracleAuth.lean`](Percolator/Verify/T5OracleAuth.lean) | 2,251 | 20 | Compiled `handleUpdateOracle` speed-limit, exact directional `kLong`/`kShort` + `computeBuiltInFunding` linkage (`op4_updateOracle_exact_k_direction_and_funding`, `op4_updateOracle_fundingCfg0_zero_funding`), 3-arg `checkFundingCfg`, survival slots, dead ops in `OracleAdapter` / `OracleAmmMatcher` |
| [`T6ShareMath.lean`](Percolator/Verify/T6ShareMath.lean) | 463 | 11 | `PercolatorVault` anti-inflation (`DEAD_PV_SHARES = 1_000`), no round-trip profit (`SharePool`), owner-gated withdraw, DEX pinning (`pv_setVaultMatcher_dex_pinned`, `pv_takeoverLiquidate_dex_pinned`), `pv_verifyLegMarketEntry_margin_ge_minMm` |
| [`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean) | 1,665 | 30 | K=4 blackout (`< 381 bps`), compiled `oracleAmmQuoteBody` full-edge & Pyth-staleness bounds (`T8G/H/I`), `amm_quote_dex_pinned`, `amm_unauthenticated_op2_no_vol_mutation`, `amm_post_adl_mode4_not_reducing` |
| [`T9RewardModule.lean`](Percolator/Verify/T9RewardModule.lean) | 795 | 8 | `RewardModule` Gavel `xy=k` batch auction conservation, solvency, quiet-epoch cap, `nextReserveRateU64_ratchet_bounded_2x`, `nextReserveRateU64_dust_bid_decays`, `SplTokenSpecs` SPL transfer proof |
| [`T10Rounding.lean`](Percolator/Verify/T10Rounding.lean) | 1,791 | 23 | Compiled rounding monotonicity (`MathSpecs`), 100%-to-rewards `creditTradeFee`, exact winner payout & ADL-first / senior-repayment specs (`compiled_creditSatGain_exact`, `compiled_creditMarketFromLoser_senior_repayment`, `compiled_realizeWinnerPnl_exact_payout_and_fronting_guards`) |
| [`T11InsuranceModule.lean`](Percolator/Verify/T11InsuranceModule.lean) | 3,416 | 19 | Standalone `InsuranceModule` compiled handler specs (7-account real-cluster `InitPool` PDA allocation via `invoke_signed` + `cooldownSlots ≤ 1_512_000`, `DEAD_INS_SHARES = 1_000`, `I + F` deposit / cash-only unblocked withdraw) + coupled Core + compiled `InsuranceModule` → `InsPoolStep` refinement (`combined_core_and_module_unconditional_cash_floor`) |
| [`T12LimitMatcher.lean`](Percolator/Verify/T12LimitMatcher.lean) | 212 | 3 | `LimitMatcher` Sysvar caller + `lpPfl` authentication (`limitMatcher_fillOrders_authenticates_lpPfl_and_caller`), cross-owner grief impossibility (`limitMatcher_cross_owner_grief_impossible`), symmetric OCO partial-fill cleanup |
| [`Liveness.lean`](Percolator/Verify/Liveness.lean) | 6,962 | 17 | Constructive 1-tx `SanitizedTx` withdrawal (`ChainLiveness`), `verifyLegFreshAgainstMkt_active_margin_ge_minMm`, live-oracle `deficitMode ≠ 0` wind-down (`op14_startWindDown_deficitMode_succeeds`), constructive single-tx success for all 4 outage-exit ops (`p8_all_outage_exit_ops_constructive`), bounded outage exit (`≤ OI₀ + 4` txs), dead-market non-interference |
| [`Promises.lean`](Percolator/Verify/Promises.lean) | 3,606 | 51 | Constructive `InitDex` genesis (`initDex_establishes_chainGlobalInv`), single-pass trace folds, all 13 product-action promises + `no_non_bankruptcy_adl_dilution_trace` + Flagship Scenarios A & B + `T11` LP cash floor, W1 `SanitizedTx` & W4 `LoaderLinkedTrace` lifts (`ProgramTrace`) |
| [`Composition.lean`](Percolator/Verify/Composition.lean) | 1,012 | 27 | Mainnet-parameter instantiation of all 13 promises, `mainnet_no_non_bankruptcy_adl_dilution_trace`, Flagship Scenarios A & B, constructive genesis, W1/W4 lifts, Prizes 1–3 bounty corollary & 0-hyp non-vacuity witnesses |
| [`HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) | 25 | — | Build-enforced `Hygiene.auditNamespace "Percolator.Verify."` (`4,080` kernel theorems) + `auditRecordLinkage` on `SettleRecord`, `MktValueEvent`, and `MatcherTradeLeg` |
| **Total (`Percolator/Verify/`)** | **64,616** | **511** | **20 modules · 1,675 decls (`4,080` audited kernel theorems) · 0 `sorry`, 0 warnings, 0 unconstrained existentials, pure `[propext, Classical.choice, Quot.sound]`** |

---

## 5. Certified Program Suite (9 sBPF v3 Binaries, 0 B Heap, 0 B `.rodata`)

All 9 binaries below are compiled with `lean-svm` `2d4ad2f` and `--certify`-verified (`validateProgramRefinement = true`, 0 unverified peephole rewrites) in `build/*.so` and pinned in [`Percolator/Verify/MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean):

| Program | Certified `.so` Size | sBPF Slots (`.text/8`) | Heap | `--certify` (`validateProgramRefinement`) | Certified ELF SHA-256 |
|---|---:|---:|---:|---|---|
| **[`Percolator.Program`](Percolator/Program.lean)** (Core DEX) | **130,904 B** | 16,321 | 0 B | **CERTIFIED** (0 unverified rewrites) | `ce6f23288ee31859…` |
| **[`Percolator.InsuranceModule`](Percolator/InsuranceModule.lean)** (Insurance LP Pool) | **17,120 B** | 2,098 | 0 B | **CERTIFIED** (0 unverified rewrites) | `30bde70eede407fe…` |
| **[`Percolator.Matcher`](Percolator/Matcher.lean)** (CPI-Out PropAMM) | **6,672 B** | 792 | 0 B | **CERTIFIED** (0 unverified rewrites) | `641f24246afcccb7…` |
| **[`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean)** (Orderbook) | **16,024 B** | 1,961 | 0 B | **CERTIFIED** (0 unverified rewrites) | `5782a0f7c675718c…` |
| **[`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean)** (Oracle AMM) | **25,968 B** | 3,204 | 0 B | **CERTIFIED** (0 unverified rewrites) | `68624c5d04f53fcd…` |
| **[`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean)** (Oracle Bridge) | **19,408 B** | 2,384 | 0 B | **CERTIFIED** (0 unverified rewrites) | `801830f6b451b4a1…` |
| **[`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean)** (After-Hours / Terminal) | **22,864 B** | 2,816 | 0 B | **CERTIFIED** (0 unverified rewrites) | `7565a2479decc2e8…` |
| **[`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean)** (LP Vault) | **34,456 B** | 4,265 | 0 B | **CERTIFIED** (0 unverified rewrites) | `b7642c098be9ad83…` |
| **[`Percolator.RewardModule`](Percolator/RewardModule.lean)** (Gavel Buy & Burn) | **27,520 B** | 3,398 | 0 B | **CERTIFIED** (0 unverified rewrites) | `be86c43e88dbfae2…` |
| **Total (9 production binaries)** | **9 certified ELFs** | — | **0 B** | **9 / 9 CERTIFIED** | Verified bit-for-bit in `MainnetFacts.lean` |

---

## 6. Architecture, v2.2 Layouts & Instruction Set

```
┌───────────────────────────┐  ┌───────────────────────────┐  ┌───────────────────────────┐
│ Percolator.Matcher (6.7KB)│  │ LimitMatcher (16.0KB)     │  │ OracleAmmMatcher (26.0KB) │
│ • CPI-Out PropAMM (k=1..8)│  │ • 8-Slot Personal Book    │  │ • Zero-Owner Immutable    │
│ • Zero Signer Delegation  │  │ • 13 Modes + OCO + TWAP   │  │ • EV+ GLFT+CrossBeta+VPIN │
│ • Allowlist + Ramp Pause  │  │ • DEX-Pinned + SysvarAuth │  │ • SHA-256 Adapter Pinning │
└─────────────┬─────────────┘  └─────────────┬─────────────┘  └─────────────┬─────────────┘
              └───────────────────────────┐  │  ┌───────────────────────────┘
                                          ▼  ▼  ▼  CPI-Out (`MRET`) · TradeWithMatcher
┌─────────────────────────────────────────────────────────────────────────────────────────┐
│     percolator-lean Core (130,904 B · 21 live ops · sBPF v3 · 0 heap · 0 KEYS)          │
│ • Realizable 8-Leg Cross-Margin        • Per-Leg `lockedMm` Firewall                    │
│ • 4-Bucket Exact C+I+R+F = V ≤ T       • Bounded Insurance Fronting (`maxFrontBps`)     │
│ • S1(a) Pure ADL iff `shortfall > 0`   • 100% Senior Loser Repayment of `insFronted`    │
│ • Simple `insuranceAuth` Op 8/9 Custody• 100% Trade Fees → Reward Pool (0% DEX/Ins)     │
│ • Same-Slot Coherent Freshness (`k`/ADL)• Order-Independent Deficit Escrow              │
│ • Mode-4 Atomic Netting / Flip         • K+1=5 Exact-Ceil Compounded Oracle Envelope    │
└─────────────────────────▲─────────────────────────────────────▲─────────────────────────┘
                          │ CPI                                 │ CPI
┌─────────────────────────┴──────────┐  ┌───────────────────────┴─────────────────────────┐
│ Percolator.OracleAdapter (19.4KB)  │  │ InsuranceModule (17.1KB) · PercolatorVault (34.5KB)│
│ • Pyth V2 / Chainlink / SB 128b    │  │ & RewardModule (27.5KB)                         │
│ • Birth-Only EWMA + Outlier Clamp  │  │ • Zero-Key Insurance LP Pool (1k Dead, Unblocked)│
│ • 0 Admin Keys (Op 2/3/4 Removed)  │  │ • Gavel xy=k Batch Buy & Burn (`BidReceipt`)    │
└────────────────────────────────────┘  └─────────────────────────────────────────────────┘
```

### Account Layouts (`Percolator/Layout.lean` & `Percolator/InsuranceModule.lean`)

| Account | Magic | Size | Key Fields |
|---|---|---:|---|
| **`Dex`** | `PDEX` | **128 B** | `quoteMint`, `vaultPda`, `vaultBump`, `decimals`, `allowFreeze`, `nextMarketId`, `nextPortfolioId`, `vaultBalance (V)`, `totalCapital (C)`, `totalInsurance (I)`, `totalResidual (R)`, `totalRewards (F)` |
| **`Market`** | `MKTP` | **400 B** | `status`, `deficitMode`, **`maxFrontBps@6` (u16 birth-frozen `0..10,000`)**, `marketId`, `dex`, `oracleAuth`, `markPrice`, `lastOracleSlot`, `windDownSlot`, `lastRampSlot`, immutable risk params (`imBps`, `mmBps`, `liqFeeBps`, `tradeFeeBps`, `maxMoveBps`, `maxOi`, `exitWindow`, `maxStaleness`, `minMm > 0`, `rewardRecipient`, `fundingCfg`), `premiumEwma`, `realizedPool`, `insurance`, `totalPosPnl`, `oiLong/Short`, `rawBasisLong/Short`, `adlLong/Short`, `kLong/Short`, `resolvedNum/Den`, `activeLegs`, `rewardAccrued`, **`insFronted@360`**, **`insuranceAuth@368` (32 B birth-frozen PDA/wallet)** |
| **`Portfolio`** | `PFLO` | **976 B** | 144 B header (`legCount`, `portfolioId`, `totalLockedMm`, `dex`, `owner`, `capital`, `totalMm`, `totalIm`, `matcherCtx`) + **8 × 104 B `Leg` slots** |
| **`InsPool` / `InsReceipt`** | `INSP` / `INSR` | **152 B / 88 B** | External `InsuranceModule` zero-key LP pool (`totalShares ≥ 1_000`, `cooldownSlots`, `percolatorProg`, `dex`, `market`, `quoteMint`) + per-LP receipt (`shares`, `pool`, `owner`, `lastDepositBucket`) |
| **`OracleAdapter`** | `ORAC` | **312 B** | Zero-admin oracle feed/EWMA config (`Op 2/3/4` removed) |
| **`LimitBookCtx`** | `MRET` | **896 B** | 144 B `MatcherReturn` + `owner`, `percolatorProg`, `dex`, `paused` + **8 × 80 B `OrderSlot`** |
| **`OracleAmmCtx`** | `MRET` | **1,712 B** | 144 B `MatcherReturn` + global spreads/skew/impact/EV+ params, `allowedMarkets[8]`, `percolatorProg` + **8 × 176 B `AmmSlotOff`** |
| **`PercolatorVault`** | `PVLT` | **264 B** | Zero-key LP vault (`dex`, `vaultPda`, `portfolio`, `matcherCtx`, `totalShares ≥ 1_000`, `allowedMarkets[8]`; + `PVLR` 88 B receipt) |

### Core Instruction Set (21 Live Opcodes; Ops `1, 3, 20, ≥ 24` Removed → `PErr.invalidInstruction`)

| Op | Instruction | Purpose |
|---:|---|---|
| 0 | `InitDex` | Initialize `Dex` (128 B), reject hostile Token-2022 extensions (`6`/`12`/`14`), create/initialize `DexVault` PDA; constructively establishes `ChainGlobalInv` |
| 2 | `CreateMarket` | Permissionlessly create isolated `Market` (400 B) enforcing `maxFrontBps ≤ 10,000`, optional birth-frozen `insuranceAuth@368`, `minMm > 0`, exact-ceil `K+1=5` solvency envelope, `MAX_MKT_NOTIONAL`, anti-stranding `rewardRecipient ≠ 0` when `tradeFeeBps > 0`, and `tradeFeeBps` funding guard |
| 4 | `UpdateOracle` | Rate-limited (`curSlot > lastOracleSlot`), clamped mark price + built-in funding step + runtime `checkFundingCfg` guard |
| 5 | `InitPortfolio` | Initialize 8-leg shared cross-margin `Portfolio` (976 B, EOA or PDA owner) |
| 6 | `DepositCollateral` | Permissionlessly deposit quote SPL tokens into any portfolio's shared `capital` |
| 7 | `WithdrawCollateral` | Owner-signed 1-tx withdrawal enforcing same-slot coherent leg freshness + `freeCap' + totalLockedMm >= totalIm` |
| 8 | `DepositInsurance` | Permissionless cash deposit into `Mkt.insurance` at any time (even when `insFronted > 0`; called directly for donations or via `InsuranceModule` CPI) |
| 9 | `WithdrawInsurance` | `Mkt.insuranceAuth`-signed withdrawal up to unencumbered `Mkt.insurance` at any time (even when `insFronted > 0`; called via `InsuranceModule` PDA signer) |
| 10 | `RefreshLeg` | Permissionless `O(1)` settle (`allowBankrupt = false`), senior `insFronted` repayment on losses, backed or bounded-fronted `posPnl` realization (escrowed in deficit mode), firewall sync |
| 11 | `Trade` | Bilateral open (`mode=0`), proportional reduce (`mode=1`), same-side hand-off (`mode=2/3`), or atomic netting/flip (`mode=4`) routing 100% of trade fees to `Market.rewardAccrued` |
| 12 | `Liquidate` | Permissionless liquidation enforcing S1(a) `mode == 1 ∨ shortfall > 0`: `mode=0` Pure-ADL bankruptcy fallback (`shortfall > 0`) or `mode=1` zero-ADL solvent takeover (`shortfall == 0`) |
| 13 | `ClearDeadLeg` | Permissionlessly clear zero-OI post-ADL leg & reset `adlSide → ADL_ONE` |
| 14 | `StartWindDown` | Strictly permissionless stale-oracle or live-oracle `deficitMode ≠ 0` transition to `WindDown` |
| 15 | `ForceClosePair` | Permissionless post-`exitWindow` forced bilateral close |
| 16 | `ResolveMarket` | Snapshot immutable pro-rata payout ratio once `oi = rawBasis = activeLegs = 0` (writes off any remaining uncollected `insFronted` on that market only) |
| 17 | `ClaimResolved` | Order-independent pro-rata claim from `R_m` into shared `pfl.capital` |
| 18 | `TombstoneMarket` | Permanently seal drained market (`I_m = 0 ∧ P^+_m = 0 ∧ rewardAccrued = 0 ∧ insFronted = 0`) |
| 19 | `CloseAccount` | Unified rent reclaim with permanent `MAGIC_CLOSED` (`DEAD`) stamp for empty `Portfolio`, `InsReceipt`, or `Tombstoned` `Market` |
| 21 | `ClaimReward` | `rewardRecipient`-signed claim of accrued `Market.rewardAccrued` (`F_m`) |
| 22 | `SetPortfolioMatcher` | Portfolio owner binds/unbinds an external matcher context (`PflOff.matcherCtx`) with 0 signer delegation |
| 23 | `TradeWithMatcher` | Single- or multi-market batch (`k ∈ [1..8]`) taker fill via CPI-Out to maker's bound matcher |

---

## 7. Build & Reproduce

```bash
# 1. Verify all 20 pure-kernel Percolator/Verify/ modules (HygieneCheck enforces:
#    4,080 theorems, 0 sorry, 0 warnings, 0 unconstrained existentials, pure Lean 4 axioms),
#    compile & --certify all 9 production sBPF v3 .so binaries, and run all 17 LiteSVM suites
#    (incl. 5,000-step multi-program adversarial fuzzer):
./scripts/build-and-test.sh

# 2. Run all 44 standalone Cargo release boring/adversarial tests (exchange, S1(a)/S2/security,
#    bounded insurance fronting `boring_17_ins_fronting_lp_nav_sweep_and_freeze_flag`, orderbook,
#    outage/deficit exit, funding, EV+ multi-market Oracle AMM, Bounty 5, Issue #13/#14, zero-key EwmaOracle):
cargo test --manifest-path svm-runner/Cargo.toml --release
```

---

## 8. License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE). This repository is experimental and provided **for educational and research purposes only**. Do not deploy these programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
