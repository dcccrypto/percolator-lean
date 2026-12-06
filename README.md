# `percolator-lean` v2.2 — Formally Verified Realizable Cross-Margin Perpetuals DEX on Solana

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This repository, on-chain programs, and formal proofs are provided **strictly for educational and research purposes**. This code has **not** undergone an independent third-party security audit and is **not** intended for production deployment or handling real user funds. Provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`percolator-lean` is a minimal, composable, **zero-operator-key**, formally verified Solana perpetuals DEX written in **Lean 4** and compiled directly to zero-heap **sBPF v3** (`e_flags = 3`) bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm) (`03d9f4f` — providing the shared SVM world-model & verification SDK `LeanSVM.Verify` W1–W9, `HandlerFootprint`, `ProgramTrace`, `DoStep`, `MathSpecs`, `SharePool`, `SplTokenSpecs`, `ChainLiveness`, and `Hygiene.auditRecordLinkage`: **2,751** audited SDK theorems).

---

## 1. What a User Gets (Core Expectations & Flagship Cross-Margin Guarantees)

When you deposit collateral and trade perpetuals on an exchange, you really only expect two things:

1. **You only lose money when you bet the wrong direction against the price** *(plus the explicit, birth-frozen costs of playing: trade fee, funding, and a capped liquidation fee if you fall below maintenance margin).*
2. **Your profit is only haircut when your market doesn't have enough losers to cover all the winners** *(isolated strictly to your market and shared pro-rata, with zero queue jumping).*

Every trace-level safety promise below is proved directly on the compiled Lean 4 program (`Percolator.Program.dispatch`) and **universally quantified over all actions of all other users** — any finite sequence of transactions (`PercolatorAgaveTrace`) mixing all 21 live opcodes + dead opcodes called by anyone with any inputs, arbitrary external matcher CPIs under `CpiPolicyAgave` (even adversarial matcher code), and arbitrary external Solana programs (`AgaveExternalIxStep`: SPL Token, System Program, third-party DeFi), lifted to atomic signed multi-instruction Agave transactions (**W1** `MessageLayer.SanitizedTx`) and frozen BPF Loader v3 bytecode (**W4** `ProgramDataExec.LoaderLinkedTrace`).

### Honest Hypotheses, Constructive Genesis & Scope Boundaries (Read First)

- **Cryptographic assumptions:** Every Mainnet-instantiated theorem explicitly carries `hUnique` (`≤ 512 B` SHA-256 second-preimage resistance for the `DexVault` PDA) and relies on Ed25519 signature unforgeability (`Ed25519CryptoAssumptions` for W1 `SanitizedTx`). All concrete PDA derivations and Ed25519 curve checks in `MainnetFacts.lean` are decided in-kernel (`by decide`, 0 extra axioms).
- **Initial-state assumptions & Constructive Genesis:** Trace promises assume `ChainGlobalInv df c0` plus scenario-specific account premises (e.g., active insurance receipts, idle portfolio, or healthy starting market). To prove `ChainGlobalInv` is **non-vacuous and constructively reachable**, [`Promises.initDex_establishes_chainGlobalInv`](Percolator/Verify/Promises.lean#L1014) / [`Composition.mainnet_initDex_establishes_chainGlobalInv`](Percolator/Verify/Composition.lean) prove that running the compiled `Op 0 InitDex` on any clean pre-genesis chain directly establishes `ChainGlobalInv`.
- **Explicit frozen costs & opted-in matchers:** You can lose money to birth-frozen trade fees, funding (on the crowded side), capped liquidation fees below MM (including if a loss in another cross-margined market drains shared `freeCap` and triggers a *solvent* liquidation on a healthy leg), or fills by an external `matcherCtx ≠ 0` that you explicitly opted into.
- **Oracle truth, tx ordering & upgrade authority:** The proofs enforce the per-slot oracle *speed limit*, not that an oracle authority reports the true external spot price; liveness theorems assume block inclusion and do not prevent leader tx-ordering/MEV; and bytecode immutability activates on-chain only after the BPF Loader v3 upgrade key (`A3Mu2n…`) is burned to `None` (`mainnetAllProgramsFrozen`).

---

### Flagship Scenario A — Good Market Users & Insurance Immune to Bad Market Blow-Up (Cross-Margin + Bounded Fronting)

- **Plain-English Promise:** A blow-up, bankruptcy, or ADL cascade in an adversarial or failing market `R` can **never** leak bad debt, trigger ADL, cause bankruptcy haircuts, or drain insurance LP NAV in a healthy market `G` — even when traders cross-margin across `G` and `R` from the same portfolio and even when `G` has bounded insurance fronting (`maxFrontBps_G > 0`) enabled.
- **Concrete Scenario:** A cross-margined trader goes long a healthy Good Market `G` (even with `maxFrontBps_G > 0` active) and short an adversarial/failing Bad Market `R` from the same shared `Portfolio`. Market `R` blows up, goes bankrupt, triggers ADL on `R`, and wipes 100% of the trader's shared `freeCap` to `$0`. Meanwhile, the trader's negative PnL in `G` is covered by `G`'s per-leg `lockedMm` / `posPnl` firewall (their collateral committed to `G`). Result: `G` suffers **`$0` shortfall**, `G`'s traders suffer **`$0` ADL** (`adlLong = adlShort = ADL_ONE`, `oi = rawBasis`) and **`$0` bankruptcy haircut**, and `G`'s insurance LPs suffer **`$0` NAV loss** (`I_G + F_G` per-share NAV is strictly non-decreasing, cash `I_G` NAV is strictly non-decreasing whenever `maxFrontBps_G = 0`, and any fronted PnL is repaid 100% senior before `R_G`).
- **Proofs That Cover It:**
  - [`Promises.good_market_users_and_insurance_immune_to_bad_market_blowup`](Percolator/Verify/Promises.lean#L2906) / [`Composition.mainnet_good_market_users_and_insurance_immune_to_bad_market_blowup`](Percolator/Verify/Composition.lean)
  - [`Promises.cross_market_rug_isolation`](Percolator/Verify/Promises.lean#L2385), [`Promises.adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Promises.lean#L2527), [`Promises.lp_no_dilution_or_self_trade_drain`](Percolator/Verify/Promises.lean#L2689)
  - *Honest caveats:* (1) Losing in `R` *can* drain a shared trader's `freeCap` and push their `G` leg below MM, triggering a *solvent* liquidation in `G`; `G`'s `lockedMm` firewall still prevents `R` from creating bad debt or ADL in `G`. (2) Combined `I_G + F_G` LP NAV monotonicity when `maxFrontBps_G > 0` assumes `MktNeverResolvedOnTrace` for `G` (if `G` itself were to go bankrupt and resolve with unpaid `insFronted`, `ResolveMarket` writes off uncollected fronting on `G` only).

### Flagship Scenario B — Instant Cross-Margin Profit Reuse via Bounded Insurance Fronting

- **Plain-English Promise:** On a healthy market with bounded insurance fronting enabled (`maxFrontBps > 0`), winning traders can immediately pull realized profit into their shared cross-margin `freeCap` in 1 step and redeploy it on another market without waiting for losers to crank — while insurance exposure stays strictly capped by `maxFrontBps`, repayments are 100% senior before `R_m`, and LP shares can never be diluted or race-exited while fronting is outstanding.
- **Concrete Scenario:** A trader wins on Market `G` (`posPnl > 0`) before losers on `G` have settled into `realizedPool`, and wants to immediately reuse that profit as shared cross-margin `freeCap` on Market `H` in 1 transaction. Because `G` is active, non-deficit (`deficitMode = 0`), non-ADL'd (`adlLong = adlShort = ADL_ONE`), outside ramp cooldown (`RAMP_FRONT_COOLDOWN = 150` slots), and has `maxFrontBps > 0`, `realizeWinnerPnl` fronts the missing cash from `Mkt.insurance` up to `⌊(I + insFronted) * maxFrontBps / 10,000⌋`, crediting 100% of `posPnl` into `pfl.capital` while preserving `I + insFronted` and `C + I + R + F = V`. On every subsequent loser settlement, `creditMarketFromLoser` repays `insFronted` **100% senior** (`repay = min(capDeb, insFronted)`) back into `Mkt.insurance` before crediting `Mkt.realizedPool`. Meanwhile, non-donate `DepositInsurance`, `WithdrawInsurance`, and `TombstoneMarket` all require `insFronted == 0` (`PErr.nonzeroState = 119`), ruling out LP dilution and front-run exits while cash is fronted.
- **Proofs That Cover It:**
  - [`Promises.fronted_profit_reusable_across_markets`](Percolator/Verify/Promises.lean#L3033) / [`Composition.mainnet_fronted_profit_reusable_across_markets`](Percolator/Verify/Composition.lean)
  - [`KernelSpecs.kernel_realizeFrontedPnl_spec`](Percolator/Verify/KernelSpecs.lean#L1859), [`KernelSpecs.kernel_realizeWinnerPnl_spec`](Percolator/Verify/KernelSpecs.lean#L2076), [`KernelSpecs.kernel_creditMarketFromLoser_spec`](Percolator/Verify/KernelSpecs.lean#L1363)
  - End-to-end LiteSVM adversarial test: [`boring_17_ins_fronting_lp_nav_sweep_and_freeze_flag`](svm-runner/src/boring_tests.rs#L7881)
  - *Honest caveats:* Fronting automatically pauses during ramp cooldown (`150` slots), deficit mode, ADL, or wind-down; non-donate LP deposits/withdrawals wait until losers crank and repay `insFronted` to `0`; if a market with `maxFrontBps > 0` suffers catastrophic own-market bankruptcy and resolves before losers cover `insFronted`, uncollected fronted cash is written off from `I_m` (bounded by `maxFrontBps` and isolated strictly to that market).

---

## 2. All 13 Product-Action Promises (P1–P12 + Exact Balance History)

Every single promise below is presented in **Plain-English Promise → Concrete Scenario → Proofs That Cover It** format.

### 1. Deposit & Vault Custody
- **Plain-English Promise:** Every dollar accounted for in the exchange is backed 1-to-1 in the off-curve `DexVault` PDA (`C + I + R + F = V ≤ vaultSplAmount`, zero SPL delegate). If you deposit into a portfolio and stay idle (no open positions, `matcherCtx = 0`, no signature), nobody can touch, close, or shrink your balance across any sequence of other users' actions.
- **Concrete Scenario:** An attacker runs arbitrary sequences of trades, liquidations, insurance deposits/withdrawals, reward claims, external SPL calls, and adversarial matcher CPIs across other accounts trying to commingle vault funds, run fractional reserves, or siphon an idle depositor's USDC (Prize 3 loose-portfolio attack). Result: `C + I + R + F = V ≤ T_actual` holds at every step, and the idle portfolio stays live with `cap₀ ≤ capₙ` and all 8 leg slots empty.
- **Proofs That Cover It:**
  - [`Promises.deposit_credited_and_vault_solvent`](Percolator/Verify/Promises.lean#L2038) / [`Composition.mainnet_deposit_credited_and_vault_solvent`](Percolator/Verify/Composition.lean#L82)
  - *Honest caveat:* Unsolicited direct SPL Token transfers into `vaultTok` can raise `T_actual` above `V` (`V ≤ T_actual`), which stays conservatively over-collateralized; requires `ChainGlobalInv` at `c0` (established constructively by `Op 0 InitDex`) and `hUnique`.

### 2. Withdraw Above IM in 1 Tx
- **Plain-English Promise:** Whenever your total collateral minus your withdrawal stays at or above your initial margin (with fresh oracles), you have a concrete signed single transaction that withdraws your USDC in **1 transaction** with zero revert; every withdrawal strictly requires your wallet signature and pinned quote mint / vault PDA.
- **Concrete Scenario:** During volatile trading, a user with excess collateral above IM signs a single `WithdrawCollateral` transaction while attackers attempt either to block their withdrawal or to forge a withdrawal to a spoofed token account / vault PDA. Result: the user's constructed `SanitizedTx` executes cleanly in 1 tx crediting `destTok` and debiting `vaultTok` by exact `amount`, while any unsigned or mis-pinned `Op 7` unconditionally fails.
- **Proofs That Cover It:**
  - [`Promises.withdraw_above_im_in_one_tx`](Percolator/Verify/Promises.lean#L2091) / [`Composition.mainnet_withdraw_above_im_in_one_tx`](Percolator/Verify/Composition.lean#L108)
  - [`Liveness.p7_sanitized_withdraw_tx_exists`](Percolator/Verify/Liveness.lean#L2348), [`T2.op7_withdraw_outflow_authorized`](Percolator/Verify/T2OutflowAuth.lean)
  - *Honest caveat:* Assumes Solana block inclusion and fresh oracle slots for active legs (`ChainWithdrawReady`); does not prevent a block leader from ordering another transaction ahead of yours (MEV).

### 3. Trade & Opted-In Matcher Bounds
- **Plain-English Promise:** Without your signature, nobody can withdraw your funds, close your account, execute signed bilateral trades, or change your `owner` or `matcherCtx`. Any non-signing change to your portfolio can *only* come from: (a) a matcher you explicitly opted into (`matcherCtx ≠ 0`), with exact per-leg capital loss bounded by `settleLoss + tradeFee + spreadPaid` across all 5 trade modes, (b) a below-MM liquidation, (c) own-market PnL / dead-leg settlement, or (d) post-outage force-close / resolved claim.
- **Concrete Scenario:** A malicious counterparty or rogue external matcher program (executed via CPI-Out under `CpiPolicyAgave`, even reallocating memory or mutating lamports) tries to hijack an account without the owner's signature, sneak an un-opted-in fill onto a portfolio with `matcherCtx = 0`, or exploit a fee/spread accounting bug in `tradeCore` across modes 0–4 to drain extra capital from an opted-in maker. Result: unsigned withdrawals, closures, and signed trades are impossible; every opted-in matcher leg is byte-linked (`MatcherTradeLeg.valid`) and satisfies `totalCap₁ ≤ totalCap₂ + ΣsettleLoss + Σfee + ΣspreadPaid`.
- **Proofs That Cover It:**
  - [`Promises.only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Promises.lean#L2168) / [`Composition.mainnet_only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Composition.lean#L156)
  - [`KernelSpecs.kernel_tradeCore_cap_spec`](Percolator/Verify/KernelSpecs.lean#L11994), [`KernelSpecs.kernel_tradeCore_spec`](Percolator/Verify/KernelSpecs.lean#L12709)
  - *Honest caveat:* `Op 23` mode-1 reduce/close with `limitPrice ≠ 0` intentionally permits wide outage closes outside `mark ± maxMove` (still strictly gated by the taker's signed `limitPrice`). If you opt into a buggy/hostile matcher, it can still fill you up to the core's margin, fee, and spread bounds.

### 4. Fees & Funding
- **Plain-English Promise:** Every market's `tradeFeeBps`, `fundingCfg`, and `rewardRecipient` are permanently frozen at creation. **100% of every trade fee** routes directly into `Market.rewardAccrued` / `Dex.totalRewards` — **`$0` to `Market.insurance` and `$0` to any DEX admin** — and per-slot built-in funding is strictly bounded by the birth-checked 8-hour rate cap against `tradeFeeBps × SLOTS_PER_8H`.
- **Concrete Scenario:** A whale deposits into `Market.insurance` and wash-trades against themselves to recapture their own trade fees while spiking `premiumEwma` to farm funding from opposing traders — or an operator tries to hike fees mid-position. Result: `tradeFeeBps`, `fundingCfg`, and `rewardRecipient` never change; `$0` of trade fees ever enter `Market.insurance` (killing the insurance-recapture wash-trade loop); and `checkFundingCfg` + `computeBuiltInFunding` enforce `maxFundBps × decaySlots ≤ tradeFeeBps × SLOTS_PER_8H` and `fundE6 ≤ remBudget`.
- **Proofs That Cover It:**
  - [`Promises.trade_fee_and_funding_bounded`](Percolator/Verify/Promises.lean#L2228) / [`Composition.mainnet_trade_fee_and_funding_bounded`](Percolator/Verify/Composition.lean#L177)
  - [`KernelSpecs.kernel_creditTradeFee_spec`](Percolator/Verify/KernelSpecs.lean#L2491), [`KernelSpecs.kernel_computeBuiltInFunding_spec`](Percolator/Verify/KernelSpecs.lean#L4697), [`T5.checkFundingCfg_ok_spec`](Percolator/Verify/T5OracleAuth.lean), [`T10.compiled_creditTradeFee_all_to_rewards_and_conservation`](Percolator/Verify/T10Rounding.lean)
  - *Honest caveats:* (1) Because `rewardRecipient` is permissionlessly chosen at `CreateMarket`, **traders should verify that a market's immutable `rewardRecipient` is a fair/competitive reward program** (e.g., an audited `RewardModule` PDA rather than a market creator's personal wallet, which could otherwise rebate wash-trade fees off-chain). (2) If `fundingCfg = 0`, the market's `oracleAuth` supplies external `fundE6` within `maxAllowed − |Δmark|`.

### 5. Hold a Position / Price Speed Limit
- **Plain-English Promise:** A market's `oracleAuth`, `maxMoveBps`, `imBps`, and `mmBps` are frozen at birth. Across **every atomic step of the entire trace**, oracle updates strictly advance the slot (`curSlot > lastOracleSlot`) and clamp `|ΔmarkPrice|`, `|ΔkLong|`, and `|ΔkShort|` to `≤ oldPrice × effOracleMaxMoveBps / 10,000` (halved on consecutive slots). Positions opened at IM survive clamped steps above MM, and under a 4-slot adversarial leader blackout (`< 3.81%` 5-slot compound move at `75 bps/slot`), incur zero bad debt.
- **Concrete Scenario:** A compromised or erratic oracle feed attempts a same-slot sandwich update or a 50% flash-crash wick, or a minority validator censors liquidations for `K = 4` consecutive slots while pushing the mark price at maximum speed. Result: same-slot updates revert (`PErr.oracleSameSlot = 126`), every single trace transition obeys `OracleMarkClamped` (whole-trace byte-linked clamp), consecutive slots halve the cap, and a properly margined IM position survives the 5-slot blackout window with `$0` bad debt.
- **Proofs That Cover It:**
  - [`Promises.price_speed_limit_and_survival`](Percolator/Verify/Promises.lean#L2304) / [`Composition.mainnet_price_speed_limit_and_survival`](Percolator/Verify/Composition.lean#L232)
  - [`Promises.trace_oracleMarkClamped`](Percolator/Verify/Promises.lean#L1559), [`T5.p3_compiled_handleUpdateOracle_speed_limit`](Percolator/Verify/T5OracleAuth.lean), [`T7T8.concrete_k4_five_slot_compound_under_381bps`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean)
  - *Honest caveat:* Trusts `oracleAuth` within the per-slot speed limit; markets with zero open interest (`OI = 0` and `rawBasis = 0`) intentionally snap directly to the new oracle price.

### 6. Cross-Margin Rug Isolation
- **Plain-English Promise:** Over **any** trace (no `hNoMktB` restriction!), every settlement record on healthy market `B` is byte-linked to pre-state chain bytes (`SettleRecord.linkedToChain`), and `B`'s cumulative shortfall is bounded strictly by `B`'s own `Σ (r.loss − r.posPnl − r.lockedMm)` — shared `freeCap` and all other markets disappear completely from the bound.
- **Concrete Scenario:** An attacker spins up a permissionless rug market `R`, gets cross-margined traders on market `B` to take exposure in `R`, and crashes `R` to drain every cross-margined portfolio's shared `freeCap` to `$0` (Mango Markets / unified-account contagion attack). Result: `R` cannot inject a single atom of bad debt or trigger ADL in `B`; as long as `B`'s own settlements stay within each leg's `posPnl + lockedMm`, `B` ends with `sumShortfallB = 0`, `deficitMode = 0`, and `adlLong = adlShort = ADL_ONE`.
- **Proofs That Cover It:**
  - [`Promises.cross_market_rug_isolation`](Percolator/Verify/Promises.lean#L2385) / [`Composition.mainnet_cross_market_rug_isolation`](Percolator/Verify/Composition.lean#L285)
  - Flagship joint corollary with insurance LP immunity: [`Promises.good_market_users_and_insurance_immune_to_bad_market_blowup`](Percolator/Verify/Promises.lean#L2906) / [`Composition.mainnet_good_market_users_and_insurance_immune_to_bad_market_blowup`](Percolator/Verify/Composition.lean)
  - *Honest caveat:* Losing in `R` *can* drain your shared `freeCap` and trigger a *solvent* liquidation on your `B` leg; `B`'s per-leg `lockedMm` firewall still blocks bad debt and ADL in `B`.

### 7. Liquidation
- **Plain-English Promise:** You can only be liquidated on a leg when your portfolio is below MM (or already bankrupt). S1(a) enforces strict mode separation on-chain: solvent liquidations (`mode = 1`) require `shortfall = 0` and never trigger ADL; bankruptcy liquidations (`mode = 0`) require `shortfall > 0`. Liquidation fees are capped and deficit-scaled, your other 7 leg slots are untouched byte-for-byte, and your collateral loss never exceeds `freeCap + that leg's lockedMm`.
- **Concrete Scenario:** A malicious liquidator tries to liquidate a healthy above-MM trader, or calls `Op 12 mode = 0` on a *solvent* underwater trader to artificially drop `adlSide < ADL_ONE` and pin insurance LPs from withdrawing (the Round 4 `WithdrawInsurance` pin bug), or tries to raid collateral locked on another leg. Result: healthy legs revert (`PErr.positionHealthy = 116`), `mode = 0` reverts unless `shortfall > 0` (`mode == 1 ∨ shortfall > 0`), the other 7 legs are byte-identical (`otherLegsBytesEq`), and `totalCap` drops by at most `freeCap + leg.lockedMm`.
- **Proofs That Cover It:**
  - [`Promises.liquidation_only_below_mm_with_capped_fee`](Percolator/Verify/Promises.lean#L2454) / [`Composition.mainnet_liquidation_only_below_mm_with_capped_fee`](Percolator/Verify/Composition.lean#L319)
  - [`T2.op12_liquidate_outflow_authorized`](Percolator/Verify/T2OutflowAuth.lean)
  - *Honest caveat:* Liquidations are permissionless once below MM; a liquidation in one leg consumes shared `freeCap` first (plus that leg's `lockedMm`), which can lower margin available to your other legs if you are cross-margined.

### 8. ADL & Haircut Value Bound (Including Per-User 1-ULP Bounds)
- **Plain-English Promise:** Across every step of a market's life, ADL can **only** fire on an actual own-market bankruptcy (`shortfall > 0`). Cumulative winner haircuts plus fronting write-offs obey an exact pure-`Nat` whole-trace conservation law bounded by `R_N + sumDust + sumShortfall ≤ R_N + sumDust + sumFirewall`. Moreover, every individual user leg's post-ADL effective size `eff` is bracketed within **1 ULP** (`eff ≤ ideal ≤ eff + rawB / ADL_ONE + 1`) of exact ideal pro-rata scaling.
- **Concrete Scenario:** During a severe single-market crash, an adversarial crank tries to trigger ADL on solvent liquidations, over-haircut winners beyond own-market shortfall, hide fronting write-offs outside conservation, or asymmetrically shave one individual winner's position far below pro-rata. Result: every ADL event proves `0 < shortfall`; `sumHaircut + sumFrontWriteOff + F_N ≤ R_N + sumDust + sumFirewall` holds identically; and `AdlScaleBound` enforces both lower and upper 1-ULP per-user ADL scaling bounds on both long and short sides.
- **Proofs That Cover It:**
  - [`Promises.adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Promises.lean#L2527) / [`Composition.mainnet_adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Composition.lean#L365)
  - [`Spec.adlScaleBound_of_invs`](Percolator/Verify/Spec.lean#L928), [`Spec.perUser_derivedAdl_effQty_bounds`](Percolator/Verify/Spec.lean#L221)
  - *Honest caveat:* The aggregate `sumHaircut + sumFrontWriteOff + F_N ≤ R_N + sumDust + sumFirewall` inequality applies from a clean market start (`P⁺₀ = R₀ = F₀ = 0`) when aggregate credited gains do not exceed settled losses (`sumGain ≤ sumLoss`).

### 9. Collecting Winnings
- **Plain-English Promise:** When a market enters deficit mode while positions remain open, winner payouts are escrowed so fast bots cannot drain `realizedPool` ahead of other winners. When resolved or haircut, payouts round down pro-rata (`⌊p × R / T⌋`): early claimers can never dilute later claimers, and total payouts never exceed the realized pool.
- **Concrete Scenario:** Market `M` suffers bad debt (`deficitMode = 1`) leaving `$80` in `realizedPool` against `$100` of winning `posPnl`. A high-frequency bot tries to refresh first and grab 100% of its `$50` profit, leaving later winners with only `$30` against `$50` (bank-run queue jumping). Result: `realizeWinnerPnl` escrows payouts (`Δcapital = 0`) while `rawBasis > 0`; once resolved, `haircutPayoutU64` and `ClaimResolved` pay exact floored pro-rata `⌊p × resNum / resDen⌋`, where later claimers' ratio is monotonically non-decreasing.
- **Proofs That Cover It:**
  - [`Promises.winnings_paid_prorata_no_queue_jumping`](Percolator/Verify/Promises.lean#L2593) / [`Composition.mainnet_winnings_paid_prorata_no_queue_jumping`](Percolator/Verify/Composition.lean#L398)
  - [`KernelSpecs.kernel_realizeWinnerPnl_spec`](Percolator/Verify/KernelSpecs.lean#L2076), [`T10.compiled_haircutPayoutU64_rounds_down`](Percolator/Verify/T10Rounding.lean)
  - *Honest caveat:* Integer floor-division rounding dust (`< 1` atom per claim) weakly favors remaining claimants.

### 10. Oracle / Exchange Outage Exit
- **Plain-English Promise:** If a market's oracle stops updating past `maxStaleness`, anyone can permissionlessly start wind-down, force-close opposing pairs after `exitWindow`, resolve the market, claim pro-rata winnings, and withdraw collateral in **`≤ OI₀ + 4`** compiled transactions. An unrelated dead market can never block you from trading or withdrawing on healthy markets.
- **Concrete Scenario:** A third-party oracle operator disappears permanently while traders hold open positions on that market AND simultaneously hold healthy positions on BTC/ETH in the same cross-margin portfolio. Result: anyone can permissionlessly crank `Op 14 StartWindDown` → `≤ OI₀` calls to `Op 15 ForceClosePair` → `Op 16 ResolveMarket` → `Op 17 ClaimResolved` → `Op 7 WithdrawCollateral`, while healthy markets remain completely unblocked (`ReadsWithin`/`WritesWithin` frame independence).
- **Proofs That Cover It:**
  - [`Promises.outage_exit_bounded_slots_and_txs`](Percolator/Verify/Promises.lean#L2653) / [`Composition.mainnet_outage_exit_bounded_slots_and_txs`](Percolator/Verify/Composition.lean#L421)
  - [`Liveness.can_always_exit_stale_market_bounded`](Percolator/Verify/Liveness.lean#L3566), [`Liveness.unrelated_dead_market_never_blocks_exit`](Percolator/Verify/Liveness.lean#L3591)
  - *Honest caveat:* Covers stale-oracle wind-down and flat 1-tx withdrawal; closing an open position on a *live, fresh* market still requires a counterparty or waiting until the oracle becomes stale.

### 11. Provide Insurance / LP / Vault / AMM / Rewards
- **Plain-English Promise:** Non-signing insurance LPs keep exact share counts (`shₙ = sh₀`), strict fronting cap (`Fₙ × 10,000 ≤ (Iₙ + Fₙ) × maxFrontBps`), unconditionally non-decreasing **cash** NAV when `maxFrontBps = 0`, and non-decreasing **combined `I + F`** NAV for any non-resolved market even when `maxFrontBps > 0`. Peripheral `PercolatorVault`, `OracleAmmMatcher`, and `RewardModule` enforce `DEAD_PV_SHARES = 1_000` anti-inflation, full `edgeBps` quoting, and Gavel `xy=k` batch-auction solvency.
- **Concrete Scenario:** An attacker attempts an ERC-4626 first-depositor donation attack against `DepositInsurance` or `PercolatorVault`, tries to dilute or front-run-exit an insurance pool while fronting is active, tries to round-trip profit on LP mint/burn, tries to shave `edgeBps` off `OracleAmmMatcher` non-reducing quotes, or tries to over-drain `RewardModule`'s batch auction. Result: `MIN_FIRST_INS_DEPOSIT` and `DEAD_PV_SHARES = 1_000` defeat share inflation; non-donate LP ops reject `insFronted ≠ 0`; round-trip LP profit is `≤ 0`; AMM non-reducing quotes include full `edgeBps`; and `RewardModule`'s Gavel `xy=k` batch auction conserves `paid + rollover = Q`.
- **Proofs That Cover It:**
  - [`Promises.lp_no_dilution_or_self_trade_drain`](Percolator/Verify/Promises.lean#L2689) / [`Composition.mainnet_lp_no_dilution_or_self_trade_drain`](Percolator/Verify/Composition.lean#L444)
  - [`T6ShareMath.lean`](Percolator/Verify/T6ShareMath.lean), [`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean), [`T9RewardModule.lean`](Percolator/Verify/T9RewardModule.lean)
  - *Honest caveats:* (1) Insurance LP monotonicity is proved across the full DEX trace; `PercolatorVault`, `OracleAmmMatcher`, and `RewardModule` are proved as standalone program specs. (2) When `maxFrontBps > 0`, combined `I + F` NAV monotonicity assumes `MktNeverResolvedOnTrace` (a market that goes bankrupt and resolves writes off uncollected fronting). (3) AMM LPs still face directional and stale-quote LVR by design.

### 12. No Admin / Frozen Rules
- **Plain-English Promise:** All DEX and market birth parameters (including `maxFrontBps`, `tradeFeeBps`, `imBps`, `mmBps`, `maxMoveBps`, `oracleAuth`, `rewardRecipient`, `fundingCfg`) are permanently immutable once created. Closed `MAGIC_CLOSED` (`DEAD`) accounts can never be revived, and every deleted admin opcode across Core DEX (`1, 3, 20, ≥ 24`), `OracleAdapter` (`≥ 2`), and `OracleAmmMatcher` (`1, 3`) unconditionally reverts with `PErr.invalidInstruction`.
- **Concrete Scenario:** A rogue admin or governance attacker tries to call legacy admin/sweep/delist opcodes, alter a live market's margin/fee/fronting parameters, or revive a closed account in the same transaction via lamport refund (same-tx account revival attack). Result: every dead opcode fails cleanly without mutating state, `DexBirthFrozenOff` and `MktBirthFrozenOff` stay byte-identical across the entire trace, and `MAGIC_CLOSED` is permanently absorbing.
- **Proofs That Cover It:**
  - [`Promises.market_rules_frozen_no_admin`](Percolator/Verify/Promises.lean#L2782) / [`Composition.mainnet_market_rules_frozen_no_admin`](Percolator/Verify/Composition.lean#L490)
  - **W4 Frozen BPF Loader Lift:** [`Promises.frozen_loaderLinked_preserves_promises`](Percolator/Verify/Promises.lean#L3345) / [`Composition.mainnet_frozen_loaderLinked_promises`](Percolator/Verify/Composition.lean#L578)
  - *Honest caveat:* On-chain bytecode immutability activates via **W4** only after v2.2 is deployed and the BPF Loader v3 upgrade authority (`A3Mu2n…`) is burned to `None` (`mainnetAllProgramsFrozen`).

### 13. Exact Balance History
- **Plain-English Promise:** Between any two blocks where your portfolio is active, every single change to your total collateral (`capital + totalLockedMm`) decomposes into a concrete list of typed, byte-linked, mathematically bounded events (`BoundedLedgerChain` — zero arbitrary `capDelta` escape hatch) whose exact signed sum equals `totalCap_end − totalCap_start` to the last atom.
- **Concrete Scenario:** After thousands of interleaved transactions — deposits, withdrawals, signed trades across modes 0–4, multi-leg matcher fills, refreshes, liquidations, dead-leg clears, force closes, and resolved claims — an auditor inspects a user's collateral history looking for any unexplained balance drift or unmodeled accounting leak. Result: every step maps to a validated `BoundedStepEvent` (with byte-linked `SettleRecord.linkedToChain` and explicit `settleLoss + fee + spreadPaid` trade bounds) telescoping to exact `totalCap_N − totalCap_0`.
- **Proofs That Cover It:**
  - [`Promises.account_balance_ledger_exact_and_bounded`](Percolator/Verify/Promises.lean#L2836) / [`Composition.mainnet_account_balance_ledger_exact_and_bounded`](Percolator/Verify/Composition.lean#L518)
  - *Honest caveat:* Ties all 12 promises above into one telescoping per-account accounting equation while the portfolio remains active across `c0 → cN` (`ChainActivePflOk`).

---

## 3. Audit Closure, W1/W4 Lifts, Bounty Corollary & TCB

### Proof Hardening Summary

| Area | Machine-Checked in `percolator-lean` v2.2 + `lean-svm` `03d9f4f` |
|---|---|
| **Settlement & Oracle Byte Linkage** | `SettleRecord.linkedToChain` ties every settlement record directly to pre-state `Chain` leg/market bytes across `HandlerFrames*`, and `Promises.trace_oracleMarkClamped` enforces `OracleMarkClamped` (`|Δmark|`, `|ΔkLong|`, `|ΔkShort|`) on every atomic step of the trace. `Hygiene.auditRecordLinkage` enforces field coverage on every `lake build`. |
| **Trade Capital Bounds (P10/P12)** | `KernelSpecs.kernel_tradeCore_cap_spec` and `Promises.account_balance_ledger_exact_and_bounded` / `only_you_or_your_opted_in_matcher_can_trade` enforce `totalCap₁ ≤ totalCap₂ + settleLoss + fee + spreadPaid` across all 5 trade modes (both `.signedTrade` and multi-leg `.matcherTrade`). |
| **Constructive Genesis & Explicit Hypotheses** | [`Promises.initDex_establishes_chainGlobalInv`](Percolator/Verify/Promises.lean#L1014) / [`Composition.mainnet_initDex_establishes_chainGlobalInv`](Percolator/Verify/Composition.lean) constructively prove `ChainGlobalInv` is reachable from any clean pre-genesis chain via compiled `Op 0 InitDex`. |
| **Per-User 1-ULP ADL Bounds (P4)** | `Spec.AdlScaleBound` and `Spec.perUser_adl_effQty_bounds` are embedded directly inside [`Promises.adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Promises.lean#L2527), proving both lower and upper 1-ULP bounds (`eff ≤ ideal ≤ eff + rawB / ADL_ONE + 1`) for every individual user leg on both sides. |

### W1 / W4 Lifts, Bounty Corollary & TCB

- **W1 Multi-Instruction `SanitizedTx` Lift:** [`Composition.mainnet_sanitized_multiIx_preserves_promises`](Percolator/Verify/Composition.lean#L540) (via `LeanSVM.Verify.ProgramTrace`) lifts `ChainGlobalInv` and all trace-level promises across arbitrary atomic signed multi-instruction Agave transactions (`execMultiIxTx`).
- **W4 Frozen BPF Loader Lift:** [`Composition.mainnet_frozen_loaderLinked_promises`](Percolator/Verify/Composition.lean#L578) links frozen `ProgramData` ELF bytes (`mainnetAllProgramsFrozen`) directly to `Program.dispatch` execution.
- **Prizes 1–3 Bounty Corollary:** [`Composition.mainnet_bounty_not_claimable`](Percolator/Verify/Composition.lean#L617) proves Prizes 1–2 (BTC/ETH insurance receipts) and Prize 3 (idle loose portfolio) are protected against all non-owner-signed traces given `hUnique`, `ChainGlobalInv`, and the initial receipt/portfolio state premises. **Prizes 4 & 5** (cross-margin portfolio & AMM vault) are explicitly excluded as claimable by design through honest directional price moves, funding, or LVR.
- **0-Hypothesis Non-Vacuity Witnesses:** [`Composition.mainnet_nonvacuous_deployment`](Percolator/Verify/Composition.lean#L696) (kernel-decided PDA derivations & curve checks) and [`HandlerFramesC.concrete_succeeding_agave_matcher_witness`](Percolator/Verify/HandlerFramesC.lean) (concrete `CpiPolicyAgave` matcher CPI returning `0`, mutating lamports & reallocating `+10,240 B`).
- **Trusted Computing Base (TCB):**
  1. Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` only — `0 sorry`, `0 warnings`, `0` custom axioms, `0 bv_decide`, `0 native_decide`, `0` heartbeat bumps, `0` unconstrained existentials enforced on every `lake build` by `HygieneCheck`).
  2. `lean-svm` compiler backend (`Lower`/`Optimize` + ELF encoding; all 8 production ELFs pass `lean-svm build --certify` with `validateProgramRefinement = true` and 0 unverified peephole rewrites).
  3. Agave runtime/syscall faithfulness (`LeanSVM.Verify` W1–W4), classic SPL Token v1 USDC (`Tokenkeg…`), Ed25519 signature unforgeability, ≤ 512 B SHA-256 second-preimage resistance for `DexVault` (`hUnique`), and burning the BPF Loader upgrade authority to `None`.

---

## 4. Proof Suite Map (`Percolator/Verify/` — 18 Modules)

Built directly on native `LeanSVM.Verify` (`lean-svm` `03d9f4f`: W1–W9, `HandlerFootprint`, `ProgramTrace`, `DoStep`, `MathSpecs`, `SharePool`, `SplTokenSpecs`, `ChainLiveness`, and `Hygiene.auditRecordLinkage` — **2,751** audited SDK theorems), with automatic build-enforced auditing via [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean):

| Module | LoC | Public Thms | Role |
|---|---:|---:|---|
| [`Assumptions.lean`](Percolator/Verify/Assumptions.lean) | 504 | 35 | `PercolatorTCB`, `DeploymentFacts`, W1 `Ed25519CryptoAssumptions`, 128 B / 368 B `FieldSpan` layouts, dead-op rejection |
| [`MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean) | 344 | 13 | Concrete 0-hyp `mainnetDeploymentFacts`, 1-hyp `mainnetPercolatorTCB`, v2.2 ELF SHA-256 constants, W4 `LoaderLinkedTrace` freeze helpers |
| [`Spec.lean`](Percolator/Verify/Spec.lean) | 1,683 | 49 | 4-bucket `ChainDexConserved` (`C+I+R+F = V ≤ T`), `ChainMktFrontingInv`, `AdlScaleBound` (Item 5), byte-linked `SettleRecord.linkedToChain` & `OracleMarkClamped` (Item 1), `BoundedStepEvent` with trade bounds (Item 2), `ChainStepSummary` |
| [`KernelSpecs.lean`](Percolator/Verify/KernelSpecs.lean) | 12,757 | 119 | Compiled specs for all shared internal kernels (`creditMarketFromLoser`, `realizeFrontedPnl`, `realizeWinnerPnl`, 100%-to-rewards `creditTradeFee`, `computeBuiltInFunding`, `settleFirewallLoss`, `applyAdlToSide`, `settleAndRefreshLeg`, `tradeCore` + `tradeCore_cap_spec`) |
| [`HandlerFramesA.lean`](Percolator/Verify/HandlerFramesA.lean) | 6,538 | 8 | Compiled `ChainStepSummary` + market lifecycle for Ops `0, 2, 4, 5, 6, 7, 8, 9` (with `insFronted == 0` LP gates & fronting invariant) |
| [`HandlerFramesB.lean`](Percolator/Verify/HandlerFramesB.lean) | 16,468 | 8 | Compiled `ChainStepSummary` + market lifecycle for Ops `10–17` (byte-linked `SettleRecord`, bounded trades, S1(a) Mode 0/1 `Liquidate`, `ResolveMarket` fronting write-off) |
| [`HandlerFramesC.lean`](Percolator/Verify/HandlerFramesC.lean) | 10,401 | 8 | Compiled `ChainStepSummary` + market lifecycle for Ops `18, 19, 21, 22, 23` (`insFronted == 0` tombstone gate, W2 `CpiPolicyAgave` Op 23 + bounded multi-leg matcher trades + 0-hyp realloc witness) + dead ops |
| [`HandlerFrames.lean`](Percolator/Verify/HandlerFrames.lean) | 299 | 1 | Master 21-op + dead-op `dispatch_chainStepSummary` discharging `PercolatorDispatchStepSummary` |
| [`T2OutflowAuth.lean`](Percolator/Verify/T2OutflowAuth.lean) | 562 | 7 | Compiled 4-site SPL outflow authorization (`Op 7, 9, 12, 21`) & S1(a) `Op 12` mode separation |
| [`T5OracleAuth.lean`](Percolator/Verify/T5OracleAuth.lean) | 840 | 12 | Compiled `handleUpdateOracle` speed-limit, 3-arg `checkFundingCfg`, survival slots, dead ops in `OracleAdapter` / `OracleAmmMatcher` |
| [`T6ShareMath.lean`](Percolator/Verify/T6ShareMath.lean) | 198 | 8 | `PercolatorVault` anti-inflation (`DEAD_PV_SHARES = 1_000`), no round-trip profit (via `LeanSVM.Verify.SharePool`), owner-gated withdraw |
| [`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean) | 1,106 | 27 | K=4 blackout (`< 381 bps`), compiled `oracleAmmQuoteBody` full-edge & Pyth-staleness bounds (`T8G/H/I`) |
| [`T9RewardModule.lean`](Percolator/Verify/T9RewardModule.lean) | 673 | 6 | `RewardModule` Gavel `xy=k` batch auction conservation, solvency, quiet-epoch cap & `SplTokenSpecs` SPL transfer proof |
| [`T10Rounding.lean`](Percolator/Verify/T10Rounding.lean) | 588 | 17 | Compiled rounding monotonicity via `LeanSVM.Verify.MathSpecs` + 100%-to-rewards `creditTradeFee` conservation |
| [`Liveness.lean`](Percolator/Verify/Liveness.lean) | 3,604 | 11 | Constructive 1-tx `SanitizedTx` withdrawal (via `LeanSVM.Verify.ChainLiveness`), bounded outage exit (`≤ OI₀ + 4` txs), dead-market non-interference |
| [`Promises.lean`](Percolator/Verify/Promises.lean) | 3,404 | 46 | Constructive `InitDex` genesis (`initDex_establishes_chainGlobalInv`), single-pass trace folds, all 13 product-action promises + Flagship Scenarios A & B, W1 `SanitizedTx` & W4 `LoaderLinkedTrace` lifts (via `ProgramTrace`) |
| [`Composition.lean`](Percolator/Verify/Composition.lean) | 934 | 26 | Mainnet-parameter instantiation of all 13 promises, Flagship Scenarios A & B, constructive genesis, W1/W4 lifts, Prizes 1–3 bounty corollary & 0-hyp non-vacuity witnesses |
| [`HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) | 25 | — | Build-enforced `Hygiene.auditNamespace "Percolator.Verify."` (`3,166` kernel theorems) + `auditRecordLinkage` on `SettleRecord`, `MktValueEvent`, and `MatcherTradeLeg` |
| **Total (`Percolator/Verify/`)** | **60,928** | **401** | **18 modules · 1,229 decls (`3,166` audited kernel theorems) · 0 `sorry`, 0 warnings, 0 unconstrained existentials, pure `[propext, Classical.choice, Quot.sound]`** |

---

## 5. Certified v2.2 Program Suite (8 sBPF v3 Binaries, 0 B Heap, 0 B `.rodata`)

All 8 binaries below are compiled and `--certify`-verified (`validateProgramRefinement = true`, 0 unverified peephole rewrites) in `build/*.so` and pinned in [`Percolator/Verify/MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean#L103-L110):

| Program | Certified `.so` Size | sBPF Slots (`.text/8`) | Heap | `--certify` (`validateProgramRefinement`) | Certified v2.2 ELF SHA-256 |
|---|---:|---:|---:|---|---|
| **[`Percolator.Program`](Percolator/Program.lean)** (Core DEX) | **102,904 B** | 12,821 | 0 B | **CERTIFIED** (0 unverified rewrites) | `38e545d5a4735aae…` |
| **[`Percolator.Matcher`](Percolator/Matcher.lean)** (CPI-Out PropAMM) | **6,416 B** | 760 | 0 B | **CERTIFIED** (0 unverified rewrites) | `ca9ca4fe52ceddff…` |
| **[`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean)** (Orderbook) | **14,832 B** | 1,812 | 0 B | **CERTIFIED** (0 unverified rewrites) | `c53875352ae7e39c…` |
| **[`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean)** (Oracle AMM) | **23,672 B** | 2,917 | 0 B | **CERTIFIED** (0 unverified rewrites) | `98f73507a0fae358…` |
| **[`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean)** (Oracle Bridge) | **18,656 B** | 2,290 | 0 B | **CERTIFIED** (0 unverified rewrites) | `b5128cc9823e791c…` |
| **[`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean)** (After-Hours / Terminal) | **21,984 B** | 2,706 | 0 B | **CERTIFIED** (0 unverified rewrites) | `b50a1feac92b3f7c…` |
| **[`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean)** (LP Vault) | **29,640 B** | 3,663 | 0 B | **CERTIFIED** (0 unverified rewrites) | `65da374f1ccdc33a…` |
| **[`Percolator.RewardModule`](Percolator/RewardModule.lean)** (Gavel Buy & Burn) | **21,856 B** | 2,690 | 0 B | **CERTIFIED** (0 unverified rewrites) | `31be16fdd2a0af4e…` |
| **Total (9 program files, 8,603 LoC, 61 inline pub thms)** | **8 certified ELFs** | — | **0 B** | **8 / 8 CERTIFIED** | Verified bit-for-bit in `MainnetFacts.lean` |

---

## 6. Architecture, v2.2 Layouts & Instruction Set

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
│      percolator-lean Core v2.2 (102,904 B · 21 live ops · sBPF v3 · 0 heap · 0 KEYS)    │
│ • Realizable 8-Leg Cross-Margin        • Per-Leg `lockedMm` Firewall                    │
│ • 4-Bucket Exact C+I+R+F = V ≤ T       • Bounded Insurance Fronting (`maxFrontBps`)     │
│ • S1(a) Pure ADL iff `shortfall > 0`   • 100% Senior Loser Repayment of `insFronted`    │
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

### Compact v2.2 Account Layouts (`Percolator/Layout.lean`)

| Account | Magic | Size | Key Fields |
|---|---|---:|---|
| **`Dex`** | `PDEX` | **128 B** | `quoteMint`, `vaultPda`, `vaultBump`, `decimals`, `allowFreeze`, `nextMarketId`, `nextPortfolioId`, `vaultBalance (V)`, `totalCapital (C)`, `totalInsurance (I)`, `totalResidual (R)`, `totalRewards (F)` |
| **`Market`** | `MKTP` | **368 B** | `status`, `deficitMode`, **`maxFrontBps@6` (u16 birth-frozen `0..10,000`)**, `marketId`, `dex`, `oracleAuth`, `markPrice`, `lastOracleSlot`, `windDownSlot`, `lastRampSlot`, immutable risk params (`imBps`, `mmBps`, `liqFeeBps`, `tradeFeeBps`, `maxMoveBps`, `maxOi`, `exitWindow`, `maxStaleness`, `minMm > 0`, `rewardRecipient`, `fundingCfg`), `premiumEwma`, `realizedPool`, `insurance`, `totalPosPnl`, `totalInsShares`, `oiLong/Short`, `rawBasisLong/Short`, `adlLong/Short`, `kLong/Short`, `resolvedNum/Den`, `activeLegs`, `rewardAccrued`, **`insFronted@360` (u64 senior fronted USDC)** |
| **`Portfolio`** | `PFLO` | **976 B** | 144 B header (`legCount`, `portfolioId`, `totalLockedMm`, `dex`, `owner`, `capital`, `totalMm`, `totalIm`, `matcherCtx`) + **8 × 104 B `Leg` slots** |
| **`InsReceipt`** | `INSR` | **88 B** | `marketId`, `owner`, `market`, `shares`, `lastDepositBucket` |
| **`OracleAdapter`** | `ORAC` | **312 B** | Zero-admin oracle feed/EWMA config (`Op 2/3/4` removed) |
| **`LimitBookCtx`** | `MRET` | **896 B** | 144 B `MatcherReturn` + `owner`, `percolatorProg`, `dex`, `paused` + **8 × 80 B `OrderSlot`** |
| **`OracleAmmCtx`** | `MRET` | **1,712 B** | 144 B `MatcherReturn` + global spreads/skew/impact/EV+ params, `allowedMarkets[8]`, `percolatorProg` + **8 × 176 B `AmmSlotOff`** |
| **`PercolatorVault`** | `PVLT` | **264 B** | Zero-key LP vault (`dex`, `vaultPda`, `portfolio`, `matcherCtx`, `totalShares ≥ 1_000`, `allowedMarkets[8]`; + `PVLR` 88 B receipt) |

### Core Instruction Set (21 Live Opcodes; Ops `1, 3, 20, ≥ 24` Removed → `PErr.invalidInstruction`)

| Op | Instruction | Purpose |
|---:|---|---|
| 0 | `InitDex` | Initialize `Dex` (128 B), reject hostile Token-2022 extensions (`6`/`12`/`14`), create/initialize `DexVault` PDA; constructively establishes `ChainGlobalInv` |
| 2 | `CreateMarket` | Permissionlessly create isolated `Market` (368 B) enforcing `maxFrontBps ≤ 10,000`, `minMm > 0`, exact-ceil `K+1=5` solvency envelope, `MAX_MKT_NOTIONAL`, anti-stranding `rewardRecipient ≠ 0` when `tradeFeeBps > 0`, and `tradeFeeBps` funding guard |
| 4 | `UpdateOracle` | Rate-limited (`curSlot > lastOracleSlot`), clamped mark price + built-in funding step + runtime `checkFundingCfg` guard |
| 5 | `InitPortfolio` | Initialize 8-leg shared cross-margin `Portfolio` (976 B, EOA or PDA owner) |
| 6 | `DepositCollateral` | Permissionlessly deposit quote SPL tokens into any portfolio's shared `capital` |
| 7 | `WithdrawCollateral` | Owner-signed 1-tx withdrawal enforcing same-slot coherent leg freshness + `freeCap' + totalLockedMm >= totalIm` |
| 8 | `DepositInsurance` | Mint isolated LP shares for `I_m` (`MIN_FIRST_INS_DEPOSIT`; non-donate requires `insFronted == 0`), or permanently donate (`donate=1`) |
| 9 | `WithdrawInsurance` | Burn LP shares for pro-rata `I_m` (requires `insFronted == 0`; immediate when flat; live while `OI > 0` when `adl == ADL_ONE` after 160-slot cooldown; allows worthless share burn post-tombstone) |
| 10 | `RefreshLeg` | Permissionless `O(1)` settle (`allowBankrupt = false`), senior `insFronted` repayment on losses, backed or bounded-fronted `posPnl` realization (escrowed in deficit mode), firewall sync |
| 11 | `Trade` | Bilateral open (`mode=0`), proportional reduce (`mode=1`), same-side hand-off (`mode=2/3`), or atomic netting/flip (`mode=4`) routing 100% of trade fees to `Market.rewardAccrued` |
| 12 | `Liquidate` | Permissionless liquidation enforcing S1(a) `mode == 1 ∨ shortfall > 0`: `mode=0` Pure-ADL bankruptcy fallback (`shortfall > 0`) or `mode=1` zero-ADL solvent takeover (`shortfall == 0`) |
| 13 | `ClearDeadLeg` | Permissionlessly clear zero-OI post-ADL leg & reset `adlSide → ADL_ONE` |
| 14 | `StartWindDown` | Strictly permissionless stale-oracle transition to `WindDown` |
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
# 1. Verify all 18 pure-kernel Percolator/Verify/ modules (HygieneCheck enforces:
#    0 sorry, 0 warnings, 0 unconstrained existentials, pure Lean 4 axioms),
#    compile & --certify all 8 production sBPF v3 .so binaries, and run all 17 LiteSVM suites:
./scripts/build-and-test.sh

# 2. Run all 42 standalone Cargo release tests (exchange, S1(a)/S2/security, bounded insurance
#    fronting `boring_17_ins_fronting_lp_nav_sweep_and_freeze_flag`, orderbook, outage, funding,
#    EV+ multi-market Oracle AMM, Bounty 5, Issue #13/#14, zero-key EwmaOracle):
cargo test --manifest-path svm-runner/Cargo.toml --release
```

---

## 8. License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE). This repository is experimental and provided **for educational and research purposes only**. Do not deploy these programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
