# `percolator-lean` Verification & TCB Reference

What is machine-checked about the compiled program, what each theorem actually assumes, and what is **not** proven. Metrics, names, line anchors and theorem statements were re-read from the tree at current `main`; every backticked identifier was grepped against `Percolator/` and the pinned `lean-svm`. Nothing was built or executed for this revision. Theorem links point at the declaration line in the source.

- Product-facing summary: [`README.md`](README.md)
- Invariant & threat-model catalog: [`INVARIANTS.md`](INVARIANTS.md)
- Account layouts, opcodes, build/test commands: [`ARCHITECTURE.md`](ARCHITECTURE.md)

---

## 1. Proof tiers (read this before any theorem name)

Every claim in this repository belongs to exactly one tier. A theorem is never described with a stronger tier than the one below.

| Tier | Meaning | Modules | Hypotheses you must accept |
|---|---|---|---|
| **A. Chain invariant** | Compiled Core traces with vault seed coverage. | See §5.1. | `w.Inv`, `VaultScopedTrace`. |
| **B. Constructive liveness witness** | An explicit transaction sequence is built on the compiled `Core.dispatch` and shown to succeed, from stated preconditions. These prove an exit **exists**, not that every state admits one. | [`TypedWindDownAndLiveness`](Percolator/Verify/TypedWindDownAndLiveness.lean), [`TypedWindDownTrace`](Percolator/Verify/TypedWindDownTrace.lean), [`TypedOutageExit`](Percolator/Verify/TypedOutageExit.lean), [`TypedGeneralLiveness`](Percolator/Verify/TypedGeneralLiveness.lean), [`TypedMultiMarketOutageExit`](Percolator/Verify/TypedMultiMarketOutageExit.lean) | Per-theorem account/leg preconditions (listed in §6.4). |
| **C. Conditional chain theorems and explicit bounds** | Either a chain theorem that still takes a named hypothesis, or an arithmetic/pure-`Nat` bound whose link to the chain is only by hypothesis. | [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean) (`HandlerInsDeposit`, `HandlerKRate`), [`AbstractInsSlippageAndNoSat`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean), [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean), [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean), [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean), [`TypedProofBAndD`](Percolator/Verify/TypedProofBAndD.lean) | See §6; `HandlerKRate` and `HandlerInsDeposit` are **not discharged anywhere** in the tree. |
| **D. Compiled single-handler / companion specs** | Exact input→output specs of one compiled handler (`SolanaM` / `SvmState`), or one compiled companion program. No claim about sequences. | `Typed*Specs`, `TypedTradeAndLiqSpecs`, `TypedKernelSpecs`, `TypedKernelInv*`, `TypedLiq*`, `Typed*Wire*`, [`TypedCompanionSuite`](Percolator/Verify/TypedCompanionSuite.lean), [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean), [`AbstractCompanionOco`](Percolator/Verify/AbstractCompanionOco.lean), [`AbstractCompanionLimitRetrace`](Percolator/Verify/AbstractCompanionLimitRetrace.lean), [`AbstractCompanionEwmaCrank`](Percolator/Verify/AbstractCompanionEwmaCrank.lean), [`AbstractCompanionEwmaState`](Percolator/Verify/AbstractCompanionEwmaState.lean), [`AbstractCompanionMatchers`](Percolator/Verify/AbstractCompanionMatchers.lean) | The handler's own parse/alias/stack-room premises. |
| **E. Pure model** | Minimal pure-`Nat` margin-stage model used by reduce-only admission, not the bytecode. | `PureTradeCore` | The model is faithful; it is **not** linked to the compiled code except where a Tier-D spec says so. |

**Not proven anywhere in the Typed stack** (older documentation claimed these; they are listed in §8 so nobody relies on them):
whole-trace `MarketPnlSolvent` preservation for all 21 opcodes; "full payout at any refreshed snapshot"; "zero loss per LP share under an honest keeper" as a chain theorem; the honest-keeper `NoSatLoss` at post-ADL `rawBasis` up to `MAX_RAW`; a general (non-witness) `≤ activeLegs₀ + 4` outage-exit theorem; frozen-bytecode (loader / upgrade-authority) lifts.

---

## 2. Measured scale (current `main`)

| Component | Files | Lines (`wc -l`) |
|---|---:|---:|
| Typed Core, [`Percolator/Core/`](Percolator/Core) (`Dispatch` 64, `Kernels` 1,156, `SimpleOps` 354, `TradeAndLiqOps` 730, `VaultOps` 274) | 5 | **2,578** |
| [`Percolator/Layout.lean`](Percolator/Layout.lean) (ABI layouts, constants) | 1 | **464** |
| [`Percolator/TypedAccounts.lean`](Percolator/TypedAccounts.lean) (typed codecs) | 1 | 292 |
| 8 production companions (`InsuranceModule` 614, `Matcher` 387, `LimitMatcher` 808, `OracleAmmMatcher` 1,152, `OracleAdapter` 843, `EwmaOracle` 541, `PercolatorVault` 1,217, `RewardModule` 1,073) | 8 | **6,635** |
| Test fixture `EvilMatcher.lean` | 1 | 94 |
| `Percolator/Verify/Typed*.lean` | 44 | 70,502 |
| `Percolator/Verify/Pure*.lean` | 4 | 4,925 |
| **Typed + Pure proof stack** | **48** | **75,427** |

- **Audited namespaces:** [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) runs `LeanSVM.Verify.Hygiene.auditNamespace` over **47 non-empty prefixes**: 41 `Percolator.Verify.Typed*.` modules + 4 `Percolator.Verify.Pure*.` modules + `Percolator.Core.Kernels.Specs.` + `Percolator.Verify.KernelSpecs.` (the 7 helper lemmas in [`TypedKernelSpecs`](Percolator/Verify/TypedKernelSpecs.lean)). There are 44 `Typed*` files (43 audited + `TypedHygieneCheck` itself); the two empty prefixes `TypedKernelSpecs.` / `TypedKernelInvMkt.` were removed.
- **Theorem count (source grep, not an audit figure):** the hygiene check [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) reports pass/fail per prefix and does not print a count; this repository does not claim an "audited theorem count".
- [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) is a one-line re-import of `TypedHygieneCheck`; the root [`Percolator.lean`](Percolator.lean) imports `TypedHygieneCheck` and `TypedCompanionFixes`.

---

## 3. Build-time hygiene

The Lean 4 kernel (`leanprover/lean4:v4.36.0`) checks every proof on top of `LeanSVM.Verify` from the pinned
`lean-svm` revision `24dcb4613872e17d7a796bc093d31999d5f03157`.
[Lake configuration](lakefile.toml), [resolved manifest](lake-manifest.json)

- `auditNamespace` over the 47 non-empty namespaces fails `lake build` on any transitive axiom outside `[propext, Classical.choice, Quot.sound]` (private theorems included) and runs a syntactic unused-existential check. That check is a **heuristic, not a semantic proof of non-vacuity**: it has demonstrated false negatives (e.g. `∃ x : Nat, x != 0`).
- No `sorry`, `native_decide` or `bv_decide` tactic occurs in `Percolator/` (the strings appear only in comments stating their absence).
- `decide +kernel` is used in these verification modules:
  [`TypedMultiMarketOutageExit`](Percolator/Verify/TypedMultiMarketOutageExit.lean),
  [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean),
  [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) and
  [`TypedGenesisReachable`](Percolator/Verify/TypedGenesisReachable.lean).
  Genesis uses it for concrete fixture facts and finite size checks.
  [`TypedComposition`](Percolator/Verify/TypedComposition.lean) and
  [`TypedFrozenAndGenesis`](Percolator/Verify/TypedFrozenAndGenesis.lean) use none.

---

## 4. Module map (`Percolator/Verify/`)

| Group | Modules | Tier | Role |
|---|---|---|---|
| **Chain composition** | [`TypedComposition`](Percolator/Verify/TypedComposition.lean) | C → A | `VaultScopedTrace`. |
| **Frozen rules & genesis** | [`TypedFrozenAndGenesis`](Percolator/Verify/TypedFrozenAndGenesis.lean), [`TypedGenesisReachable`](Percolator/Verify/TypedGenesisReachable.lean) | A | F-03: 21-opcode completeness, 10-field `RulesFrozen`; F-02: symbolic genesis → trace. |
| **Kernel specs** | [`TypedKernelSpecs`](Percolator/Verify/TypedKernelSpecs.lean), [`TypedKernelInvMkt`](Percolator/Verify/TypedKernelInvMkt.lean), [`TypedKernelInvPfl`](Percolator/Verify/TypedKernelInvPfl.lean) | D | Compiled kernels (`mulDiv*`, margin, ADL derive/reduce, `creditMarketFromLoser`, `realize*Pnl`, `writeOffShortfall`, `settleFirewallLoss`, `syncLegMargins`, `settleAndRefreshLeg`, leg loops) and their market/portfolio invariant frames. |
| **Handler specs** | [`TypedSimpleSpecs`](Percolator/Verify/TypedSimpleSpecs.lean), [`TypedVaultSpecs`](Percolator/Verify/TypedVaultSpecs.lean), [`TypedTradeAndLiqSpecs`](Percolator/Verify/TypedTradeAndLiqSpecs.lean), [`TypedLiqPhases`](Percolator/Verify/TypedLiqPhases.lean), [`TypedLiqMode1`](Percolator/Verify/TypedLiqMode1.lean), [`TypedLiqId`](Percolator/Verify/TypedLiqId.lean), [`TypedLiqEnv4`](Percolator/Verify/TypedLiqEnv4.lean), [`TypedLiqMeta`](Percolator/Verify/TypedLiqMeta.lean) | D | Per-opcode specs for the 21 handlers; liquidation split into phases (mode 0 ADL / `STATUS_WINDDOWN` branch, fee, mode 1 takeover). |
| **Wire bridges** | [`TypedSimpleWire`](Percolator/Verify/TypedSimpleWire.lean), [`TypedVaultWire`](Percolator/Verify/TypedVaultWire.lean), [`TypedTradeWire1`](Percolator/Verify/TypedTradeWire1.lean), [`TypedTradeWire2`](Percolator/Verify/TypedTradeWire2.lean), [`TypedTradeWire3`](Percolator/Verify/TypedTradeWire3.lean), [`TypedCommitAndSplBridge`](Percolator/Verify/TypedCommitAndSplBridge.lean) | D | Discharge each opcode's `HandlerPres` against the serialized account database and SPL transfer effects. |
| **ADL, funding, censorship** | [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean), [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean) | C (+D refinements) | Post-ADL margin & round-trip bound, 5-move firewall, `ADL_MIN` preservation, funding overcharge bound, exact oracle-censorship `K`. |
| **Exact Core rules** | [`TypedCoreExactRules`](Percolator/Verify/TypedCoreExactRules.lean) | D | Compiled birth rules (Op 2), oracle funding cap / snap / `k` update (Op 4), liquidation trigger, exact fee, healthy-victim rejection and sibling freshness (Op 12), #46 `ADL_MIN` / wind-down dichotomy, `applySidePay` roundtrip and reduced bounds, mode-0 open-arm spread band, exact trade fee, Op 23 `limit`/`buy` binding. |
| **Solvency kernels** | [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean) | C | Kernel-level `MarketPnlSolvent` preservation under stated premises, **plus three counterexample theorems** (§8). |
| **Isolation & insurance linkage** | [`TypedProofBAndD`](Percolator/Verify/TypedProofBAndD.lean), [`TypedModuleMathAndIns`](Percolator/Verify/TypedModuleMathAndIns.lean), [`TypedInsuranceSpecs`](Percolator/Verify/TypedInsuranceSpecs.lean), [`AbstractInsSlippageAndNoSat`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean) | C / D | Read-only cross-market isolation model; `InsuranceModule` share math, cash floor, truncation bound; `NoSatLoss` arithmetic. |
| **Wind-down & liveness** | [`TypedWindDownAndLiveness`](Percolator/Verify/TypedWindDownAndLiveness.lean), [`TypedWindDownTrace`](Percolator/Verify/TypedWindDownTrace.lean), [`TypedOutageExit`](Percolator/Verify/TypedOutageExit.lean), [`TypedGeneralLiveness`](Percolator/Verify/TypedGeneralLiveness.lean), [`TypedMultiMarketOutageExit`](Percolator/Verify/TypedMultiMarketOutageExit.lean) | B | Constructive `Op 14/13/16/17/10/7` steps and exit traces. |
| **Companions** | [TypedOracleAdapterSpecs (`oracleAdapter_init_pythV2_rejects_zero_feedId`)](Percolator/Verify/TypedOracleAdapterSpecs.lean#L208), [`TypedOracleAmmSpecs`](Percolator/Verify/TypedOracleAmmSpecs.lean), [`TypedMatcherSpecs`](Percolator/Verify/TypedMatcherSpecs.lean), [`TypedRewardModuleSpecs`](Percolator/Verify/TypedRewardModuleSpecs.lean), [`TypedEwmaAndOcoSpecs`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean), [`TypedCompanionSuite`](Percolator/Verify/TypedCompanionSuite.lean), [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean), [`AbstractCompanionOco`](Percolator/Verify/AbstractCompanionOco.lean), [`AbstractCompanionLimitRetrace`](Percolator/Verify/AbstractCompanionLimitRetrace.lean), [`AbstractCompanionEwmaCrank`](Percolator/Verify/AbstractCompanionEwmaCrank.lean), [`AbstractCompanionEwmaState`](Percolator/Verify/AbstractCompanionEwmaState.lean), [`AbstractCompanionMatchers`](Percolator/Verify/AbstractCompanionMatchers.lean) | D | Compiled specs for `OracleAdapter`, `OracleAmmMatcher`, `Matcher`, `LimitMatcher`, `RewardModule`, `EwmaOracle`, `PercolatorVault`, `InsuranceModule`. |
| **Pure models** | [`PureTradeCore`](Percolator/Verify/PureTradeCore.lean) | E | Minimal pure-`Nat` margin-stage model for reduce-only admission (legacy pure-model kernel, chain, and wind-down files superseded by [`AbstractCore21TierA`](Percolator/Verify/AbstractCore21TierA.lean) and [`TypedKernelInvPfl`](Percolator/Verify/TypedKernelInvPfl.lean)). |
| **Tier-A unified & hygiene** | [`AbstractCore21TierA`](Percolator/Verify/AbstractCore21TierA.lean), [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) | A / — | Unified 21-opcode Tier-A custody, frozen-rules & outflow characterization; build-time audit. |

---

## 5. Headline theorems by tier

### 5.1 Tier A — Agave traces with vault seed coverage

[`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L614) requires `VaultScopedStep` / `TxVaultScope` at every step along the `ProgramAgaveTrace`: whenever `Core.dispatch` succeeds on an outflow opcode (`LiveOp.isOutflow = true`, characterized by [`LiveOp.isOutflow_iff`](Percolator/Verify/TypedChainComposition.lean#L207) as opcodes `7, 9, 12, 21, 25`: `WithdrawCollateral`, `WithdrawInsurance`, `Liquidate`, `ClaimReward`, `WithdrawBuffer`), the slot-0 DEX key belongs to `w.vaultSeedDomain` for all PDA bumps (`VaultSeedScope`).
`TypedWorld` uses the concrete Ed25519 predicate and `DomainScopedPdaUnique` for those seeds.
`concreteTypedWorld` checks the hash of every bump for its DEX in the Lean kernel.
[`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean)

- [`TypedComposition.programAgaveTrace_preserves_globalInv`](Percolator/Verify/TypedComposition.lean#L51) — `w.Inv` is preserved and `w.Frozen c0 cN` holds: `Dex.quoteMint`/`vaultPda` and each market's `oracleAuth`/`insuranceAuth`/`bufferAuth`/`rewardRecipient` never change, and `w.Inv` includes 5-bucket conservation, SPL vault backing, `MktGlobalInv` (ADL indices ≤ `ADL_ONE`, `maxFrontBps ≤ 10_000`, **`realizedPool = 0 ∨ insFronted = 0`**, resolved ratio ≤ 1) and `PflMmExact`.
- [`TypedComposition.vault_never_insolvent`](Percolator/Verify/TypedComposition.lean#L64) / [`TypedComposition.programAgaveTrace_vault_never_insolvent`](Percolator/Verify/TypedComposition.lean#L97) — `C + I + R + F + B = V ≤ SPL vault balance`, and surplus (`SPL − V`) never decreases.
- [`TypedComposition.no_unauthorized_outflow`](Percolator/Verify/TypedComposition.lean#L72) — the SPL vault balance drops only on opcodes `7, 9, 12, 21, 25`.
- [`TypedComposition.bounty_not_claimable`](Percolator/Verify/TypedComposition.lean#L86) — exact SPL telescoping, `unauthorisedOut = 0`, `authorisedOut + V_N ≤ inflow + V_0`.
- `TypedComposition.waveHandlers` supplies all 21 handler preservation proofs under `VaultSeedScope`.
  [`TypedComposition`](Percolator/Verify/TypedComposition.lean)
- **F-03** Each live market keeps its ten birth-frozen rules or is retired by `Op 19 CloseAccount`.
  Retired accounts stay retired. The 21 live opcodes are `0,2,4–14,16,17,19,21–25`.
  [`TypedFrozenAndGenesis`](Percolator/Verify/TypedFrozenAndGenesis.lean)
- **F-02** One successful `InitDex` from `CleanGenesis` establishes `w.Inv` and the empty portfolio and market
  sums. Subsequent scoped Agave traces preserve `w.Inv` and `w.Frozen`.
  [`TypedGenesisReachable`](Percolator/Verify/TypedGenesisReachable.lean)

### 5.2 Tier B — constructive `ProgramAgaveTrace` liveness witnesses

- `TypedOutageExit` provides constructive withdrawal and three composed exit traces. Their `Op 16` steps
  assume `totalPosPnl ≠ 0`. The two traces with `Op 17` require `posPnl.toNat < totalPosPnl.toNat`.
  [Withdrawal (`op7_withdraw_constructive`)](Percolator/Verify/TypedOutageExit.lean#L156),
  [clear → resolve → withdraw (`constructive_outage_exit_clear_to_withdraw`)](Percolator/Verify/TypedOutageExit.lean#L495),
  [resolve → claim → withdraw (`constructive_outage_exit_claim_to_withdraw`)](Percolator/Verify/TypedOutageExit.lean#L529),
  [two-portfolio exit (`constructive_outage_exit_two_portfolio_full`)](Percolator/Verify/TypedOutageExit.lean#L594)
- `TypedGeneralLiveness` gives a chain-level live-OI `Op 13` witness for a non-losing leg in
  `STATUS_WINDDOWN` with a stale oracle, and a final `Op 17` dust sweep when `posPnl = totalPosPnl` and
  `insuranceAuth` and `bufferAuth` are both nonzero. Its stale-oracle `Op 7` spec is Tier D and takes
  the open sibling leg's market as a trailing account.
  [`op13_clearDeadLeg_winddown_nonzero_oi`](Percolator/Verify/TypedGeneralLiveness.lean#L691),
  [`op17_claimResolved_final_sweep`](Percolator/Verify/TypedGeneralLiveness.lean#L490),
  [`op7_withdraw_open_leg_stale_oracle`](Percolator/Verify/TypedGeneralLiveness.lean#L808)
- The two-market exit witness is described in §6.4.
  [Two-market exit (`multiMarket_withdraw_stale_sibling_ok`)](Percolator/Verify/TypedMultiMarketOutageExit.lean#L850)
- The composed genesis-to-exit wind-down theorem [`winddown_composed_exit_from_genesis_book`](Percolator/Verify/AbstractWindDownGenesisFull.lean#L47) drains all open legs (non-losing, solvent-losing, bankrupt) and resolves/claims flat claimants from `CleanGenesis + InitDexStep + VaultScopedTrace`, conditioned on `ChainDataBounded`, `STATUS_WINDDOWN`, and an initial single-state [`BookMarginFits`](Percolator/Verify/AbstractWindDownDynProbe.lean#L49) premise (ensuring `u64` margin sums fit on open portfolios holding legs on that market, rather than claiming unconditional exit across arbitrary margin overflows).
- The building blocks include `Op 16` resolution with `totalPosPnl ≠ 0`, which leaves the Dex bytes
  unchanged, and `Op 17` claiming with `posPnl.toNat < totalPosPnl.toNat`.
  [`Op 14` start wind-down (`op14_startWindDown_constructive`)](Percolator/Verify/TypedWindDownAndLiveness.lean#L104),
  [`Op 16` resolve (`op16_resolveMarket_constructive`)](Percolator/Verify/TypedWindDownAndLiveness.lean#L146),
  [`Op 10` probe bankrupt (`op10_probeBankrupt_constructive`)](Percolator/Verify/TypedWindDownAndLiveness.lean#L474),
  [`Op 17` claim (`op17_claimResolved_constructive`)](Percolator/Verify/TypedWindDownAndLiveness.lean#L691),
  [`Op 13` clear dead leg (`op13_clearDeadLeg_constructive`)](Percolator/Verify/TypedWindDownTrace.lean#L1037),
  [wind-down reachability (`dex_to_windDown_reachable`)](Percolator/Verify/TypedWindDownTrace.lean#L1345)

### 5.3 Tier C — conditional theorems and explicit bounds

- [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean): [`TypedChainComposition.typedChainTrace_late_depositor_ins_floor`](Percolator/Verify/TypedChainComposition.lean#L789) (needs `HandlerInsDeposit w`, `S > 0` and the pre-deposit fronting cap) and [`TypedChainComposition.typedChainTrace_noSatLoss_discharge`](Percolator/Verify/TypedChainComposition.lean#L888) (needs `HandlerKRate`, `lag·δ ≤ MAX_PRICE·K_SCALE`, a rate-bounded genesis, and `rawBasis ≤ MAX_OI` inside `TypedKRate`). Core `Op 8` mints no shares, so the LP share supply is an external quantity of the floor theorem.
- [`AbstractInsSlippageAndNoSat`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean): [`AbstractInsSlippageAndNoSat.ins_deposit_exact_truncation_floor`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L46), [`AbstractInsSlippageAndNoSat.noSatLoss_of_maxRaw_and_priceDrift`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L169), [`AbstractInsSlippageAndNoSat.noSatLoss_maxRaw_priceDrift_iff`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L172), [`AbstractInsSlippageAndNoSat.noSatLoss_adl_oiDrift_iff`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L178), [`AbstractInsSlippageAndNoSat.noSatLoss_concrete_bounds`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L186) — see §6.3 and §6.6. These are `Nat` arithmetic plus one compiled `mulDiv64CeilSat` spec; they are **not** chain theorems.
- [`TypedProofBAndD`](Percolator/Verify/TypedProofBAndD.lean): [`TypedProofBAndD.typed_proofB_cross_market_isolation`](Percolator/Verify/TypedProofBAndD.lean#L112) — over a `TypedChainTrace` parameterised by a market `m1` and a victim portfolio `user`, those accounts' bodies stay consistent with an `AccDb`/`M2Op` model that folds a list of market-2 operations: `m1`'s insurance, realized pool, buffer and phase and the user's free and locked margin are unchanged, and `Core.dispatch` success implies `entrypoint` success. Hypotheses: the byte-to-model link `hLink`, the model's `solvent`, and `foldApply` success. [`TypedProofBAndD.typed_proofD_calleeLinked_cash_floor`](Percolator/Verify/TypedProofBAndD.lean#L274) and [`TypedProofBAndD.typed_proofD_late_depositor_ins5000_floor`](Percolator/Verify/TypedProofBAndD.lean#L297) — pure `LpPool`/`LpTrace` model results (cash floor, late-depositor floor) conjoined with the proven `CalleeHardening` conclusion (`calleeLinkFacts`); not a composition of compiled Core with the compiled module.
- [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) (pure-`Nat` mirrors of the compiled kernels, plus Tier-D refinements): [`TypedAdlSafety.reduced_adl_five_move_keeper_firewall_zero_hHead`](Percolator/Verify/TypedAdlSafety.lean#L185), [`TypedAdlSafety.applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L83), [`TypedAdlSafety.gain_le_loss_le_gain_add_one`](Percolator/Verify/TypedAdlSafety.lean#L79), and the compiled refinements [`TypedAdlSafety.effQtyCeil_core_refines`](Percolator/Verify/TypedAdlSafety.lean#L204), [`TypedAdlSafety.winnerGainK_core_refines`](Percolator/Verify/TypedAdlSafety.lean#L213), [`TypedAdlSafety.effQtyCeil_core_covers_true_notional`](Percolator/Verify/TypedAdlSafety.lean#L220).
- [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean): §6.2 and [`AbstractCensorshipBounds.active_funding_overcharge_bounded`](Percolator/Verify/AbstractCensorshipBounds.lean#L275) (§6.1).
- [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean): [`TypedPnlSolvent.kernel_settle_preserves_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L283), [`TypedPnlSolvent.kernel_trade_preserves_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L318), [`TypedPnlSolvent.kernel_liq_and_clear_preserves_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L342), [`TypedPnlSolvent.settleAndRefreshLeg_preserves_of_covered_posting`](Percolator/Verify/TypedPnlSolvent.lean#L463), [`TypedPnlSolvent.oracle_price_and_funding_preserve_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L203), [`TypedPnlSolvent.typed_chain_bounty_not_claimable_maxFront5000`](Percolator/Verify/TypedPnlSolvent.lean#L588) — each takes the named solvency/coverage premises; none is a whole-trace invariant.

### 5.4 Tier D — compiled handler and companion specs

- Handlers: [`TypedSimpleSpecs.handleInitDex_spec`][t22-1], [`TypedSimpleSpecs.handleCreateMarket_spec`][t22-2],
  [`TypedSimpleSpecs.handleUpdateOracle_spec`][t22-3], [`TypedVaultSpecs.handleDepositCollateral_spec`][t22-4],
  [`TypedVaultSpecs.handleWithdrawCollateral_spec`][t22-5], [`TypedTradeAndLiqSpecs.handleTrade_spec`][t22-6],
  [`TypedTradeAndLiqSpecs.tradeCore_openImChecks`][t22-7], [`TypedTradeAndLiqSpecs.handleTradeWithMatcher_spec`][t22-8],
  [`TypedTradeAndLiqSpecs.matcherLeg_valid`][t22-9], [`TypedTradeAndLiqSpecs.handleLiquidate_spec`][t22-10],
  [`TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot`][t22-11],
  [`TypedTradeAndLiqSpecs.handleRefreshLeg_spec`][t22-12], [`TypedTradeAndLiqSpecs.handleClearDeadLeg_spec`][t22-13],
  [`TypedTradeAndLiqSpecs.handleClaimResolved_spec`][t22-14], [`TypedSimpleSpecs.handleResolveMarket_spec`][t22-15],
  [`TypedSimpleSpecs.handleStartWindDown_spec`][t22-16], [`TypedCompanionSuite.core_outflow_ops_exhaustive`][t22-17].
- Oracle: [`TypedOracleAdapterSpecs.core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L36) proves authority and the combined price clamp. [`TypedCoreExactRules.handleUpdateOracle_funding_and_snap`](Percolator/Verify/TypedCoreExactRules.lean#L490) additionally proves the birth-frozen funding-rate / 720,000-slot cap and the exact `k` update (details in §8).
- Successful `EwmaOracle.TriggerSettle` requires `STATUS_ACTIVE`. For Pyth V2 it checks `publishTime`
  against the clock's Unix timestamp, with past age capped by `min(settleMaxAge, maxFeedAge)` and
  up to 30 seconds of future skew. [Settle guards (`ewmaOracle_triggerSettle_requires_active_and_fresh_pyth`)](Percolator/Verify/TypedCompanionFixes.lean#L240)
- Kernels (namespace `Percolator.Core.Kernels.Specs`): `creditMarketFromLoser_spec`, `realizeFrontedPnl_spec`, `realizeWinnerPnl_spec`, `writeOffShortfall_spec`, `settleFirewallLoss_spec`, `settleAndRefreshLeg_spec`, `syncLegMargins_spec`, `verifyLegFreshAgainstMkt_spec` (all in [`TypedKernelSpecs`](Percolator/Verify/TypedKernelSpecs.lean)), and the invariant frames [`TypedKernelInvMkt.settleAndRefreshLeg_preserves_inv`](Percolator/Verify/TypedKernelInvMkt.lean#L180), [`TypedKernelInvPfl.syncLegMargins_preserves_lockedMm`](Percolator/Verify/TypedKernelInvPfl.lean#L29), [`TypedKernelInvPfl.pflMmExact_iff_read`](Percolator/Verify/TypedKernelInvPfl.lean#L418), [`TypedLiqPhases.liq_mode0_phase_preserves`](Percolator/Verify/TypedLiqPhases.lean#L147).
- `InsuranceModule`: [`TypedModuleMathAndIns.insModule_init_pins_authorities`](Percolator/Verify/TypedModuleMathAndIns.lean#L351), [`TypedModuleMathAndIns.insModule_deposit_fresh_receipt_requires_signer`](Percolator/Verify/TypedModuleMathAndIns.lean#L435), [`TypedModuleMathAndIns.insModule_deposit_share_mint`](Percolator/Verify/TypedModuleMathAndIns.lean#L448), [`TypedModuleMathAndIns.insModule_withdraw_share_burn`](Percolator/Verify/TypedModuleMathAndIns.lean#L472), [`TypedModuleMathAndIns.first_ins_deposit_locks_donation`](Percolator/Verify/TypedModuleMathAndIns.lean#L50), [`TypedModuleMathAndIns.insModule_compiled_late_deposit_cash_floor`](Percolator/Verify/TypedModuleMathAndIns.lean#L507) (compiled `handleDeposit` → `InsPoolTrace`, assuming `CoreInsDepositCpiContract`), [`TypedModuleMathAndIns.insModule_late_depositor_unconditional_cash_floor`](Percolator/Verify/TypedModuleMathAndIns.lean#L127), [`TypedInsuranceSpecs.withdraw_cash_only_preserves_both`](Percolator/Verify/TypedInsuranceSpecs.lean#L189), [`TypedInsuranceSpecs.compiled_requestWithdraw_locks_timer`](Percolator/Verify/TypedInsuranceSpecs.lean#L1582), [`TypedInsuranceSpecs.compiled_cancelWithdraw_resets_start_slot`](Percolator/Verify/TypedInsuranceSpecs.lean#L1634), [`TypedInsuranceSpecs.compiled_withdraw_timer_gate`](Percolator/Verify/TypedInsuranceSpecs.lean#L1525), [`TypedInsuranceSpecs.compiled_withdraw_exact_payout`](Percolator/Verify/TypedInsuranceSpecs.lean#L1530), [`TypedInsuranceSpecs.withdraw_exact_payout_nonzero`](Percolator/Verify/TypedInsuranceSpecs.lean#L1544), [`TypedInsuranceSpecs.combinedInsTrace_refines_insPoolTrace`](Percolator/Verify/TypedInsuranceSpecs.lean#L1820).
- Vault Op 9 `SettleMaturedWithdrawVault` (#194, permissionless settle of a matured queued withdrawal):
  [`AbstractVaultDustSettleGuard.compiled_settle_pays_request_owner`](Percolator/Verify/AbstractVaultDustSettleGuard.lean#L41) (payout account owner is
  `receipt.owner`, mint is `dex.quoteMint`, no signature consulted),
  [`AbstractVaultDustSettleGuard.compiled_settle_payout`](Percolator/Verify/AbstractVaultDustSettleGuard.lean#L134) (whole-request burn, payout at most the
  live pro-rata NAV and at most `exitCapPayout`, final `/ 5` exit gate),
  [`AbstractVaultDustSettleAccounting.compiled_settle_matured_accounting`](Percolator/Verify/AbstractVaultDustSettleAccounting.lean#L71) (request present, past
  `withdrawUnlockSlot`, underflow-free `totalPendingShares` decrement),
  [`AbstractVaultDustSettleWitness.concrete_dust_blocks_op8_then_settle_reopens`](Percolator/Verify/AbstractVaultDustSettleWitness.lean#L156) (kernel-evaluated
  Op 8 `515`, then Op 9, then Op 8 success),
  [`AbstractVaultDustSettleWitness.concrete_settle_rejects_early_and_foreign_payee`](Percolator/Verify/AbstractVaultDustSettleWitness.lean#L192) and
  [`AbstractVaultDustSettleWitness.op8_still_rejects_while_any_request_queued`](Percolator/Verify/AbstractVaultDustSettleWitness.lean#L202) (#189 guard).
- Other companion specs cover matcher blackout and quote checks, LimitMatcher ownership, trigger price
  and OCO sync, and vault NAV bounds.
  [AMM blackout (`oracleAmm_blackout_fail_closed`)](Percolator/Verify/TypedCompanionSuite.lean#L697),
  [LimitMatcher owner signer (`limitMatcher_place_requires_owner_signer`)](Percolator/Verify/TypedCompanionSuite.lean#L56),
  [trigger price (`limitMatcher_trigger_price_sound`)](Percolator/Verify/TypedCompanionSuite.lean#L148),
  [vault NAV (`percolatorVault_deposit_withdraw_nav_bounds`)](Percolator/Verify/TypedCompanionSuite.lean#L948),
  [vault 10% entry / 20% exit headroom (#59, pure) (`pv_hysteresis_half_equity_withdrawal_headroom`)](Percolator/PercolatorVault.lean#L379),
  [AMM IM entry cap incl. minMm floor (#59, compiled, entry-state values) (`ammImEntryCap`)](Percolator/Verify/TypedOracleAmmSpecs.lean#L86),
  [vault withdraw exit gate + dust-burn skip (#59, compiled) (`percolatorVault_deposit_withdraw_nav_bounds`)](Percolator/Verify/TypedCompanionSuite.lean#L948),
  [matcher spread (`matcher_match_binds_allowed_and_notional_spread`)](Percolator/Verify/AbstractCompanionMatchers.lean#L60),
  [AMM quote checks (`oracleAmm_match_enforces_paused_allowed_and_caps`)](Percolator/Verify/AbstractCompanionMatchers.lean#L116),
  [EWMA crank horizon and CPI price (`ewmaOracle_crank_binds_horizon_and_cpi_price`)](Percolator/Verify/AbstractCompanionEwmaCrank.lean#L129),
  [OCO sibling sync (`limitMatcher_oco_sync_reduces_sibling`)](Percolator/Verify/AbstractCompanionOco.lean#L183)

### 5.5 Tier E — pure models

The former pure-model kernel, trade-batch, chain, and liquidation/wind-down proofs have been superseded by compiled-bytecode theorems in [`AbstractCore21TierA.compiled_core21_trace_tierA`](Percolator/Verify/AbstractCore21TierA.lean#L77), [`AbstractCore21TierA.compiled_core21_step_frozen_and_outflow`](Percolator/Verify/AbstractCore21TierA.lean#L86), [`AbstractCore21TierA.core21_tierA_witness_inv`](Percolator/Verify/AbstractCore21TierA.lean#L140), [`AbstractBufferShortfall.compiled_core21_buffer_shortfall_trace_conservation`](Percolator/Verify/AbstractBufferShortfall.lean#L227), [`AbstractBufferShortfall.compiled_core21_nonbankrupt_ops_never_charge_buffer`](Percolator/Verify/AbstractBufferShortfall.lean#L132), [`AbstractBufferShortfall.compiled_takeover_counter_frame`](Percolator/Verify/AbstractBufferShortfall.lean#L147), [`AbstractBufferShortfallKernels.compiled_bankruptcy_settle_buffer_charge_exact`](Percolator/Verify/AbstractBufferShortfallKernels.lean#L255), [`TypedKernelInvPfl.syncLegMargins_preserves_lockedMm`](Percolator/Verify/TypedKernelInvPfl.lean#L29), [`TypedTradeAndLiqSpecs.tradeCore_openImChecks`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L152), [`TypedCoreExactRules.op12_anti_selective_sibling_fresh`](Percolator/Verify/TypedCoreExactRules.lean#L974), and [`TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee`](Percolator/Verify/TypedCoreExactRules.lean#L668). [`PureTradeCore`](Percolator/Verify/PureTradeCore.lean) remains only as the minimal pure-`Nat` margin-stage model imported by [`TypedReduceOnlyAdmission`](Percolator/Verify/TypedReduceOnlyAdmission.lean).

---

## 6. Honest scope disclosures

### 6.1 Post-ADL margin, the `ADL_MIN` floor and the 5-move firewall (#42 / #45 / #46)

- **Floor.** `ADL_MIN = 1_000_000` against `ADL_ONE = 10⁹` (a 1000:1 raw-to-effective ratio). In `handleLiquidate` mode 0, if closing the bankrupt leg would leave a same-side residual that is wiped to zero effective OI (`eff == minOi && sameSideRem > 0`) or would push a remaining side's derived ADL index into `(0, ADL_MIN)`, the market is switched to `STATUS_WINDDOWN` in the same transaction and **only the bankrupt leg is closed** (`closeSingleLegSide`); healthy same-side legs are not wiped. ([`TradeAndLiqOps.lean`](Percolator/Core/TradeAndLiqOps.lean) L340–360.) **Proof status:** [`TypedLiqPhases.liq_mode0_phase_preserves`](Percolator/Verify/TypedLiqPhases.lean#L147) proves this branch preserves `MktGlobalInv`, market authorities, bucket conservation and the victim's `PflMmExact`; [`AbstractCensorshipBounds.postAdl_open_preserves_adl_min`](Percolator/Verify/AbstractCensorshipBounds.lean#L214), [`AbstractCensorshipBounds.postAdl_close_preserves_adl_min`](Percolator/Verify/AbstractCensorshipBounds.lean#L260) and [`AbstractCensorshipBounds.sideCapAndRedU64_spec`](Percolator/Verify/AbstractCensorshipBounds.lean#L234) prove `ADL_MIN` preservation of the compiled `postAdlRawAddU64` / `sideCapAndRedU64`. **Compiled #46 theorem:** [`TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown`](Percolator/Verify/TypedCoreExactRules.lean#L939) — for a successful mode-0 `handleLiquidate`, either `WdArm` (`STATUS_WINDDOWN`, only the liquidated leg closed, `rawBasis` of that side dropped by exactly `rawClose`, opposite side untouched) or `ActArm` (status unchanged and the liquidated side satisfies the `ADL_MIN` healthy-leg invariant; if any liquidated-side `rawBasis` remains, both sides do). Scope: the opposite side is not guarded when the liquidation drains the liquidated side completely (`eff = minOi ∧ sameSideRem = 0`; the designed full-ADL path to a dead leg cleared by Op 13), and the tail-entry `STATUS_ACTIVE` plus `StackRoom sFee 128` are premises because the fee CPI is opaque. `boring_62` (F-04 scenario) exercises a >1000:1 breach flipping the market to wind-down while preserving the healthy same-side leg.
- **Creation-time rules.** `handleCreateMarket` rejects markets unless `liqFeeBps ≤ mmBps`, `maxMoveBps ≤ 1500`, `k5MoveBps + liqAtP5 ≤ mmBps` and `mmBps + maxMoveBps ≤ imBps` ([`SimpleOps.lean`](Percolator/Core/SimpleOps.lean) L102–106). In `TypedAdlSafety.lean`, `reduced_adl_five_move_keeper_firewall_zero_hHead` takes `maxMoveBps ≤ 1500` and `k5MoveBps ≤ mmBps` (it has no `liqFeeBps` parameter), while the neighboring `reduced_adl_five_move_keeper_firewall_unconditional` takes `liqFeeBps` and `k5MoveBps + liqAtP5 ≤ mmBps`. The compiled birth rules are now a theorem: [`TypedCoreExactRules.handleCreateMarket_birth_rules`](Percolator/Verify/TypedCoreExactRules.lean#L281) — a successful `handleCreateMarket` writes every risk parameter equal to its instruction byte, satisfies all of the checks above plus `tradeFeeBps ≤ 1000`, `0 < maxOi ≤ MAX_OI`, `minMm > 0`, `maxFrontBps ≤ 10⁴`, and starts at `ADL_ONE` / `STATUS_ACTIVE` with zero OI, raw basis, PnL, insurance, fronted and buffer (premise: `SpanValid` of the market data).
- **Margin.** `computeMarginWithAdlFloor` adds `adlDustMargin = ⌈eff / 2_000_000⌉` on ADL-reduced sides (`oi < raw`), and the effective quantity uses `effQtyCeil`. [`TypedAdlSafety.effQtyCeil_core_covers_true_notional`](Percolator/Verify/TypedAdlSafety.lean#L220) shows the ceiling covers the true notional.
- **Round-trip bleed.** One combined net `applySidePay` per oracle update. [`TypedAdlSafety.applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L83) / [`TypedAdlSafety.gain_le_loss_le_gain_add_one`](Percolator/Verify/TypedAdlSafety.lean#L79): loser loss and winner gain differ by at most one k-unit per raw; zero on an unreduced side (`oi = raw`).
- **5-move firewall.** [`TypedAdlSafety.reduced_adl_five_move_keeper_firewall_zero_hHead`](Percolator/Verify/TypedAdlSafety.lean#L185): for `0 < oi ≤ raw ≤ 1000·oi`, `maxMoveBps ≤ 1500`, a market whose rules satisfy `k5MoveBps(maxMoveBps) ≤ mmBps`, and any five consecutive clamped moves (price **plus** funding charge bounded per step, K dropping by at most the loser formula), the leg's locked maintenance margin covers the ceil-rounded loss — with **no** head-room hypothesis, **no** price floor beyond `p0` being the step-0 price, and **no** lower bound on `liqFeeBps`. This is a pure-`Nat` theorem about the formulas; the compiled kernels are tied to it only through the Tier-D refinements listed in §5.3.
- **Funding overcharge.** [`AbstractCensorshipBounds.active_funding_overcharge_bounded`](Percolator/Verify/AbstractCensorshipBounds.lean#L275): with `ADL_MIN ≤ ADL_ONE·oi/raw` (i.e. `raw ≤ 1000·oi`) and `fundE6 ≥ 1`, the compiled `mulDiv64Ceil` loser charge `r` never undercharges, overcharges the exact rational by strictly less than one k-unit, **exceeds** the honest charge `q = ⌊oi·dK/raw⌋` at the same funding amount (`fundE6 ≥ 1`) by at most **10 %** (total `r` is at most **110 %** of `q`: `10·r ≤ 11·q`), and costs a leg `rawB` at most `eff / 10⁷` extra settlement units per update.

### 6.2 Oracle-censorship survival: exact `dt ≥ 1` bounds (#44 Finding 3)

The compiled speed limit is `effMaxMove = if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove`. **`dt = 1` halves `maxMoveBps`; any `dt ≥ 2` allows the full `maxMoveBps`.** The bounds below model *every* legal schedule (arbitrary slots, arbitrary prices respecting the clamp), not just `dt = 1`; the dynamic programs `Nb`/`Lo` find the worst compounded ratio over all gap patterns. [`AbstractCensorshipBounds.compiled_handleUpdateOracle_effMaxMove_matches`](Percolator/Verify/AbstractCensorshipBounds.lean#L181) ties the model to the compiled handler (statement now binds `mkt` via `UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s`). The model covers **price loss plus liquidation fee only; funding is excluded** (it shares the same per-update budget). `dt = 1` halves `maxMoveBps` only when `maxMoveBps > 1`.

For `mmBps = 1000` and `liqFeeBps = 50`, a position that was healthy at the window start (maintenance margin at entry price `p`, liquidation fee at exit price `q`) ends a window of `K` slots (starting at `last + 2 ≤ t`) with **loss plus liquidation fee ≤ its starting equity** — i.e. no bad debt (`qty·|p − q|/PS + liqFee ≤ eq₀`); it does not say the position cannot be liquidated. The exact maxima:

| `maxMoveBps` `m` | proven-safe `K` (slots) | Safe theorem | Tightness (explicit legal schedule that breaks at `K + 1`) |
|---:|---:|---|---|
| 25 | **71** | [`AbstractCensorshipBounds.censorship_schedule_m25_exact`](Percolator/Verify/AbstractCensorshipBounds.lean#L138) | [`AbstractCensorshipBounds.censorship_schedule_m25_tight`](Percolator/Verify/AbstractCensorshipBounds.lean#L170) (`K + 1 = 72`) |
| 20 | **89** | [`AbstractCensorshipBounds.censorship_schedule_m20_exact`](Percolator/Verify/AbstractCensorshipBounds.lean#L139) | [`AbstractCensorshipBounds.censorship_schedule_m20_tight`](Percolator/Verify/AbstractCensorshipBounds.lean#L171) (`90`) |
| 12 | **149** | [`AbstractCensorshipBounds.censorship_schedule_m12_exact`](Percolator/Verify/AbstractCensorshipBounds.lean#L140) | [`AbstractCensorshipBounds.censorship_schedule_m12_tight`](Percolator/Verify/AbstractCensorshipBounds.lean#L172) (`150`) |
| 8 | **224** | [`AbstractCensorshipBounds.censorship_schedule_m8_exact`](Percolator/Verify/AbstractCensorshipBounds.lean#L141) | [`AbstractCensorshipBounds.censorship_schedule_m8_tight`](Percolator/Verify/AbstractCensorshipBounds.lean#L173) (`225`) |

The generic statement is [`AbstractCensorshipBounds.window_survival`](Percolator/Verify/AbstractCensorshipBounds.lean#L123). "Tight" means tight **at these parameters** (`mm = 1000`, `liq = 50`, the DP in `Nb`/`Lo`); the side conditions are discharged with `decide +kernel` (§3). Earlier documentation quoted `K = 72/90/145/200`; those numbers are superseded.

### 6.3 `InsuranceModule`: what a liquidity provider does and does not get (#44 Finding 2)

- **Two exit modes.** With `withdrawDelaySlots = 0`, `Withdraw` burns `b` shares and the exact compiled payout is `⌊b·I / S⌋`. With `withdrawDelaySlots > 0`, `RequestWithdraw` (Op 4) records `pendingWithdrawShares = reqShares` without burning shares and snapshots `exitCapPayout = ⌊reqShares·(I + F)/S⌋` for a live bound market ([`TypedInsuranceSpecs.compiled_requestWithdraw_locks_timer`](Percolator/Verify/TypedInsuranceSpecs.lean#L1582)). `CancelWithdraw` (Op 5) clears pending/request/unlock/cap and resets `startSlot` without changing shares ([`compiled_cancelWithdraw_resets_start_slot`](Percolator/Verify/TypedInsuranceSpecs.lean#L1634)); an owner may then re-request at the current `(I + F)/S`, subject to another full delay. After `withdrawUnlockSlot`, `Withdraw` requires `0 < b ≤ pending` and the exact compiled payout is `min(⌊b·I/S⌋, ⌊b·exitCapPayout/pending⌋)` while burning all `b` shares; for that payout, `withdraw_exact_payout_nonzero` gives `0 < payout` once `0 < S`, `b·I ≥ S`, and, in delayed mode, `0 < pending ≤ b·exitCapPayout` ([`compiled_withdraw_timer_gate`](Percolator/Verify/TypedInsuranceSpecs.lean#L1525), [`compiled_withdraw_exact_payout`](Percolator/Verify/TypedInsuranceSpecs.lean#L1530), [`TypedModuleMathAndIns.insModule_withdraw_share_burn`](Percolator/Verify/TypedModuleMathAndIns.lean#L472), [`compiled_withdraw_consumes_pending`](Percolator/Verify/TypedInsuranceSpecs.lean#L1527), [`withdraw_exact_payout_nonzero`](Percolator/Verify/TypedInsuranceSpecs.lean#L1544)).
- **Cash-only and capped-exit economics.** [`TypedInsuranceSpecs.withdraw_cash_only_preserves_both`](Percolator/Verify/TypedInsuranceSpecs.lean#L189) shows that the uncapped payout never exceeds `I`; when `F > 0` and `b > 0`, remaining holders strictly gain: `(I + F)·(S − b) < (I − payout + F)·S`. In delayed mode, downside remains fully exposed. The request already values `F`, so an ordinary `F → I` repayment does not create new upside; the cap binds when post-request value raises combined NAV per share above the snapshot—fees or donations, or another LP’s cash-only exit forfeiting `F` and raising the remaining shares’ `F` claim. That excess is capped at the request snapshot and remains pro rata with all remaining shares, including the **1,000 permanent dead shares**; if the exiting LP is the last live LP, it remains in the pool for remaining shares/dead shares and future authorized settlement or deposits rather than becoming an extra redemption claim. This is the explicit anti-sandwich / risk-reward cap, not an arithmetic or rounding leak. The old advice “exit when `F = 0` to get the full value” applies only to the legacy immediate mode and cannot bypass a delayed pool’s timer or cap.
- **Dead shares.** The first deposit requires `amount > DEAD_INS_SHARES = 1_000`, mints `amount − 1_000`, and locks the dead shares and any pre-existing donation ([`TypedModuleMathAndIns.first_ins_deposit_locks_donation`](Percolator/Verify/TypedModuleMathAndIns.lean#L50)).
- **Minting truncation (`+1` share).** [`AbstractInsSlippageAndNoSat.ins_deposit_exact_truncation_floor`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L46): on subsequent deposits (`S > 0`), for any `k ≤ minted shares`, `payout·(k+1)·10⁴ ≥ k·(10⁴ − maxFrontBps)·amount − (k+1)·10⁴`, i.e. the same-state cash-only redemption arithmetic is at least `k/(k+1) · amount · (1 − maxFrontBps/10⁴)` minus one cash atom. The truncation overhead relative to the exact floor is `1/(m+1)` for `m` minted shares: **under 0.1 % only for `m ≥ 1,000`, under 0.01 % only for `m ≥ 10,000`**. The legacy 9-byte `handleDeposit` format defaults `minShares = 0` (requiring only `m > 0`, where on subsequent deposits `S > 0`, `m = 1` can lose up to ~50 %); the extended ≥17-byte format carries an explicit `minShares` floor enforced on both pricing branches ([`TypedInsuranceSpecs.compiled_deposit_pricing_and_cpi`](Percolator/Verify/TypedInsuranceSpecs.lean#L1069), with the `S > 0` subsequent-deposit arithmetic floor in [`AbstractInsSlippageAndNoSat.compiled_deposit_min_shares_floor`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L78), exercised by `boring_68`). Pure-`Nat`; Core `Op 8` mints no shares, so `S` is external to the chain model.
- **Cash floor without a keeper.** [`TypedModuleMathAndIns.insModule_compiled_late_deposit_cash_floor`](Percolator/Verify/TypedModuleMathAndIns.lean#L507) (compiled `handleDeposit`, assuming the Core CPI contract; serialized corollary [`insModule_compiled_late_deposit_cash_floor_serialized`](Percolator/Verify/TypedModuleMathAndIns.lean#L546)) and [`TypedProofBAndD.typed_proofD_calleeLinked_cash_floor`](Percolator/Verify/TypedProofBAndD.lean#L274) (callee-linked): for subsequent deposits (`S > 0`), bounds same-state cash-only redemption value after an accepted deposit at `(10⁴ − maxFrontBps)/10⁴` of the deposit up to the truncation term (`50 %` at `maxFrontBps = 5000`). Note that `withdrawDelaySlots = 0` disables only the exit queue; the independent deposit cooldown (`curSlot ≥ lastDepositSlot + cooldownSlots`) is still checked on withdrawal.
- **Guards** (compiled, exercised by `boring_59`–`boring_61`, `boring_63`, and `boring_68`): deposits require `STATUS_ACTIVE`, `F·10⁴ ≤ (I + F)·maxFrontBps`, and `isSigner receipt` when `receiptMagic = 0`; `cooldownSlots` and `withdrawDelaySlots` are each bounded by `1_512_000`, and the nonzero delay is bound into the `["ins_pool", mkt, cooldownSlots_le, withdrawDelaySlots_le, bump]` PDA seeds; cooldown and queued-exit slot comparisons are full-width `UInt64`; request/cancel are owner-signed; delayed withdrawal requires a nonempty, matured, sufficiently large request; partial consumption subtracts the proportional cap from `exitCapPayout`; full consumption clears it.
- **Not proven:** "zero loss per LP share under an honest keeper" as a chain theorem. The chain-level floor needs `HandlerInsDeposit`, which no theorem discharges.

### 6.4 Outage exit: who may sign, and what is proven (#44 Finding 1)

- **Authorization split.** `Op 14 StartWindDown`, `Op 10 RefreshLeg`, `Op 13 ClearDeadLeg`, `Op 16 ResolveMarket` and `Op 17 ClaimResolved` are **permissionless** — `op14_startWindDown_constructive`, `op16_resolveMarket_constructive`, `op10_probeBankrupt_constructive`, `op17_claimResolved_constructive` and the `Op 13` theorems are all stated with an empty signer list. **`Op 7 WithdrawCollateral` always requires the portfolio owner's signature** (`handleWithdrawCollateral_spec` records `p.owner = key 2` plus an `Authorization` predicate; `op7_withdraw_constructive` takes `ownerKey ∈ signers`). A third party can wind a market down and clear/resolve/claim for a user; only the owner can move the money out.
- In the single-market and flat-sibling traces, other active legs are `SIDE_FLAT`, post-withdrawal
  `totalIm ≤ (capital − amount) + totalLockedMm`, and the vault, mint, and destination accounts are valid.
  The `Op 16` witness requires `totalPosPnl ≠ 0`. With zero total positive PnL, the handler can resolve and
  sweep dust, changing the Dex. The strict remainder in the composed `Op 17` claims leaves the final
  claimant outside those traces.
  [Constructive witnesses](#52-tier-b--constructive-programagavetrace-liveness-witnesses)
- **Cross-margin siblings.** In `handleClearDeadLeg`, when a bankrupt leg incurs `shortfall > 0`, `checkAllLegsFreshLoop` requires every other open leg to have been refreshed in the current slot and the sibling `Market` accounts to be supplied as trailing accounts. A stale sibling therefore blocks `Op 13` until a permissionless `Op 10` refreshes it.
- The separate final-claim sweep proof requires a claim equal to the entire remaining `totalPosPnl` and
  both authority keys nonzero. The compiled handler can also pay the final claimant when both are zero.
  [Final-claim sweep theorem (`op17_claimResolved_final_sweep`)](Percolator/Verify/TypedGeneralLiveness.lean#L490)
- On a `STATUS_ACTIVE` market, `Op 13` clears a leg only when that side's OI is zero or the leg's close cap is zero (`legCloseCap rawB oi raw = 0`), preserving `sideOi` and releasing `lockedMm`.
  [Active-market close rule (`clearDeadLeg_active_side_requires_zero_oi`)](Percolator/Verify/TypedWindDownAndLiveness.lean#L569),
  [Cap-0 dust clearing (`handleClearDeadLeg_active_dust_ok`)](Percolator/Verify/AbstractCoreDustClear.lean#L137)
- The two-market trace runs `Op 14 → Op 13 → Op 16 → Op 10 → Op 7`. It refreshes the possibly stale sibling
  with `Op 10` and leaves that leg open at withdrawal. `TwoMktHyps` requires two zero-effective-exposure
  dead legs. The sibling is settled (`entryK = kSide`, `posPnl = 0`) on a zero-OI side. The winding-down
  market has zero OI on both sides, one active leg, the user's raw basis equal to the whole side,
  zero opposite-side raw basis, and `totalPosPnl ≠ 0`. The freed lock covers `minMm` (`lockOk`), all other
  legs are flat (`otherFlat`), the withdrawal fits capital and initial margin, and the owner signs.
  [Two-market exit (`multiMarket_withdraw_stale_sibling_ok`)](Percolator/Verify/TypedMultiMarketOutageExit.lean#L850)
- The handler-level stale-oracle withdrawal spec takes the sibling market as a trailing account. The
  separate wind-down reachability theorem starts with a Dex and reaches `Op 14` on an empty market.
  [Stale-oracle withdrawal (`op7_withdraw_open_leg_stale_oracle`)](Percolator/Verify/TypedGeneralLiveness.lean#L808),
  [wind-down reachability (`dex_to_windDown_reachable`)](Percolator/Verify/TypedWindDownTrace.lean#L1345)
- **Not proven:** a general theorem that every wind-down state admits an exit in `≤ activeLegs₀ + 4` transactions without margin-fit bounds. What exists is the witness family above and the composed genesis-to-exit theorem [`winddown_composed_exit_from_genesis_book`](Percolator/Verify/AbstractWindDownGenesisFull.lean#L47) (which takes an initial single-state [`BookMarginFits`](Percolator/Verify/AbstractWindDownDynProbe.lean#L49) premise). Exit assumes block inclusion.

### 6.5 Genesis and frozen rules

The clean `InitDex` theorem starts from a successful compiled step. The concrete `TypedWorld` certifies the PDA
fields for its DEX. The trace preservation theorem also requires coverage of the outflow seeds used along the trace.
[`TypedGenesisReachable`](Percolator/Verify/TypedGenesisReachable.lean)

### 6.6 `NoSatLoss`, `MAX_RAW`, and what is wired to the chain

- Post-ADL legs may carry `rawBasis` up to `MAX_RAW = 10¹⁶` (`1000 × MAX_OI`). [`AbstractInsSlippageAndNoSat.noSatLoss_of_maxRaw_and_priceDrift`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L169) proves `rawB·dK ≤ (2⁶⁴ − 1)·(POS_SCALE·K_SCALE)` for all `rawB ≤ MAX_RAW` when the K-drift satisfies `dK ≤ 18_446_744_073_709`; [`AbstractInsSlippageAndNoSat.noSatLoss_maxRaw_priceDrift_iff`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L172) shows that bound is sharp, [`AbstractInsSlippageAndNoSat.noSatLoss_adl_oiDrift_iff`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L178) gives the exact threshold under `rawB ≤ 1000·oi` (`oi·dK ≤ 184_467_440_737_095_516_150_000_000`), and [`AbstractInsSlippageAndNoSat.noSatLoss_concrete_bounds`](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L186) shows the compiled `mulDiv64CeilSat` returns the exact unsaturated ceiling quotient under either bound.
- The chain-level [`TypedChainComposition.typedChainTrace_noSatLoss_discharge`](Percolator/Verify/TypedChainComposition.lean#L888) still assumes `rawBasis ≤ MAX_OI` (`10¹³`) via `TypedKRate`, and takes the keeper obligation `HandlerKRate` as a hypothesis. **The `MAX_RAW` arithmetic is proven but not yet wired into the trace theorem.**

---

## 7. Trusted computing base

| Component | Status | Boundary |
|---|---|---|
| Lean 4 kernel + build hygiene | `[propext, Classical.choice, Quot.sound]` | Enforced by `TypedHygieneCheck` over 47 non-empty namespaces (§2–3); the unused-existential check is a syntactic heuristic. |
| `lean-svm` `24dcb46` | Pinned in Lake | Agave runtime/syscalls, SPL Token v1, and PDA derivation. |
| `lean-svm build … --certify` | **12** `TypedCertified*` targets (11 production programs + `EvilMatcher`), plus `noop.so` (`13` ELFs total in [`scripts/build-and-test.sh`](scripts/build-and-test.sh)) | As implemented by the pinned `lean-svm`, checks lowering, optimization and refinement of each compiled program, and verifies the emitted ELF layout/bytes against the assembler's own output. `#169` upgraded [`TypedCertifiedElfBridge`](Percolator/Verify/TypedCertifiedElfBridge.lean) and all 12 `TypedCertified*` `ProgramMachine` refinement leaves to environment-independent `CheckedArtifact` + `CheckedCursorRuntimeObligations` / `DirectRuntimeObligations` and `FullCursorReplayCertificate` / `FullReplayCertificate` (0 `Lean.Environment`, 0 `StrictElfArtifact`), plus zero-premise `.direct` and `.cursorScratch` (`stackAllocBytes = 16`) end-to-end ELF witnesses in [`TypedCertifiedElfNonVacuity`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean). |
| `TypedWorld` assumptions | Fields of the structure | Vault PDA is off-curve, derived from `[TAG_DEX_VAULT, dex, bump]`, seed-unique, and not an allowed inbound-CPI signer. Signature authenticity is modeled by the `allowedSigners` predicate (a field of `TypedWorld`), not derived. |
| Companion CPI contracts | Hypotheses of Tier-C/D theorems | e.g. `CoreInsDepositCpiContract`, `LpTrace` are hypotheses. `CalleeHardening` is a **proven conclusion** (`calleeLinkFacts`), not a hypothesis. [`TypedProofBAndD.typed_proofD_calleeLinked_cash_floor`](Percolator/Verify/TypedProofBAndD.lean#L274) is a pure `LpPool`/`LpTrace` model result conjoined with `CalleeHardening`. `CalleeLink` notes: **b1–b3** — the legacy `calleeLinkedCpiHandler` passes `id` for the clock/rent/`isExecutable` sysvars; only the `Full` handler (`mkCalleeState`) copies them, and the policy/contract theorems are stated for the legacy handler; **b5** — `commitOneCpiAccount` copies owner, lamports, both length fields, and `info.dataLen.toNat` data bytes, not newly grown realloc bytes beyond the original `dataLen`. |
| SPL quote mint | Deployment fact | Classic SPL Token v1. See the freeze-authority boundary below. |
| Program upgrade authority | **Outside every theorem** | `Typed*`/`Pure*` contain no loader or upgrade-authority statement (grep for `loader`/`upgrade` finds none outside comments). Burn the upgrade authority to `None` and verify the on-chain ELF hash yourself. |

`handleInitDex` with the default policy (`allowFreeze = 0`) rejects a mint with a freeze authority. The explicit
`allowFreeze = 1` opt-in permits a USDC-style mint whose freeze authority can freeze the vault.
Freezing changes the vault's state from initialized to frozen and blocks SPL transfers. The step falls outside
`SplTokenV1AcctRule`, the reduced SPL rule used by `AgaveExternalIxStep` in Tier A.
[InitDex mint checks (`handleInitDex`)](Percolator/Core/SimpleOps.lean#L21)

### 7.1 Certification & TCB Boundary

- **Proved:**
  - Executable Lean handler properties (`SolanaM` / `SvmState` specs, pure models, companion specs).
  - Core chain conservation (`C + I + R + F + B = V <= SPL`) and authorization (`unauthorisedOut = 0`) under modeled `TypedWorld` and [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L614) (outflow opcodes `7, 9, 12, 21, 25`).
  - `WaveHandlers` construction ([`TypedComposition.waveHandlers`](Percolator/Verify/TypedComposition.lean#L44)) across all 21 live Core opcodes.
  - Static strict compilation (`--certify` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh)) and reproducible ELF sizes / FIPS 180-4 SHA-256 digests (`expectedElfSize` / `expectedSha256Hex`) for all 12 `TypedCertified*` targets (plus `noop.so` from `Examples.Noop`, 13 ELFs total).
  - Helper-call runtime non-vacuity on a small IR program ([`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128), `depth = 1`, `initSp = STACK_MEM_LO + 4096`).
  - Conditional symbolic `ProgramMachine` refinement ([`TypedCertifiedElfBridge`](Percolator/Verify/TypedCertifiedElfBridge.lean) and the 12 `TypedCertified*` leaves, conditional on `art` and `obs`).
- **Currently parameterized / assumed (tracked by `#169` & `lean-svm#73`, and `#171`):**
  - Concrete `StrictElfArtifact` instantiation (`art : StrictElfArtifact env entry opts expectedElfSize expectedSha256Hex`) for each of the 12 targets.
  - `SourceCorrespondence` (Lean `dispatch` / `handleEvil` → `Mono` IR).
  - Per-input `CursorScratchRuntimeObligations` for the 11 cursor-scratch targets (and direct-ABI `AbiRuntimeObligations` for `EvilMatcher`).
  - Canonical stack relocation (`StackSpAccAgreement` bridging `STACK_MEM_HI` `serializeTxWithCpi` to relocated `initSp` `serializeTxWithCpiSp`).
  - `VaultScopedTrace` seed-domain coverage (`VaultSeedScope`) on every successful outflow opcode (`7, 9, 12, 21, 25`).
  - Initial wind-down [`BookMarginFits`](Percolator/Verify/AbstractWindDownDynProbe.lean#L49) premise on [`winddown_composed_exit_from_genesis_book`](Percolator/Verify/AbstractWindDownGenesisFull.lean#L47).
  - Agave loader / interpreter / JIT external execution TCB outside `ProgramMachine` and `TypedWorld`.
  - Operational deployment facts (on-chain ELF byte matching, loader upgrade-authority freeze/burn, quote-mint freeze / Token-2022 policy).
  - Arbitrary compositional 6-program security across Core, Vault, Insurance, Reward, Oracle, and Matcher (tracked by `#171`).

| Target | Binary (`expectedElfSize`) | Conditional Leaf | Proved (`ProgramMachine` / Lean) | Parameterized / Assumed (`#169`, `lean-svm#73`) |
|---|---|---|---|---|
| `Core` | `percolator.so` (`113,664` B) | [`TypedCertifiedCore.lean`](Percolator/Verify/TypedCertifiedCore.lean) | `WaveHandlers`, `VaultScopedTrace` (`7, 9, 12, 21, 25`), conditional `ProgramMachine` dispatch & `Chain` step | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations`, `StackSpAccAgreement` |
| `PercolatorVault` | `percolator_vault.so` (`63,656` B) | [`TypedCertifiedPercolatorVault.lean`](Percolator/Verify/TypedCertifiedPercolatorVault.lean) | Handler specs, conditional `ProgramMachine` Op 5/3 existence, unknown-op reject, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `InsuranceModule` | `insurance_module.so` (`28,056` B) | [`TypedCertifiedInsuranceModule.lean`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) | Handler/share specs, conditional `ProgramMachine` withdraw existence, unknown-op reject, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `RewardModule` | `reward_module.so` (`38,280` B) | [`TypedCertifiedRewardModule.lean`](Percolator/Verify/TypedCertifiedRewardModule.lean) | Auction/claim specs, conditional `ProgramMachine` Op 4 claim liveness/solvency, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `GovernanceModule` | `governance_module.so` (`24,912` B) | [`TypedCertifiedGovernanceModule.lean`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) | Escrow/vote specs, conditional `ProgramMachine` unlock liveness, unknown-op reject, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `IncentivesModule` | `incentives_module.so` (`38,760` B) | [`TypedCertifiedIncentivesModule.lean`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) | Cap/epoch specs, conditional `ProgramMachine` claim liveness, unknown-op reject, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `OracleAdapter` | `oracle_adapter.so` (`25,152` B) | [`TypedCertifiedOracleAdapter.lean`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) | Init/crank specs, conditional `ProgramMachine` init/crank soundness, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `OracleAmmMatcher` | `oracle_amm_matcher.so` (`35,472` B) | [`TypedCertifiedOracleAmmMatcher.lean`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean) | Quote/risk specs, conditional `ProgramMachine` quote/config soundness, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `EwmaOracle` | `ewma_oracle.so` (`27,008` B) | [`TypedCertifiedEwmaOracle.lean`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) | Init/crank/settle specs, conditional `ProgramMachine` init/crank soundness, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `Matcher` | `matcher.so` (`12,256` B) | [`TypedCertifiedMatcher.lean`](Percolator/Verify/TypedCertifiedMatcher.lean) | Config/quote specs, conditional `ProgramMachine` config/quote bounds, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `LimitMatcher` | `limit_matcher.so` (`20,168` B) | [`TypedCertifiedLimitMatcher.lean`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) | Order/trigger specs, conditional `ProgramMachine` cancel/unknown-op/commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `EvilMatcher` | `evil_matcher.so` (`1,776` B, fixture) | [`TypedCertifiedEvilMatcher.lean`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | Direct-ABI conditional `ProgramMachine` refinement, attackMode reject, `Chain` commit | `StrictElfArtifact`, `AbiRuntimeObligations` (`Mono` correspondence, `RefinementConditions`, `RuntimeAdmissibility`, `InputRep`) |

---

## 8. Known gaps and counterexamples (so they are not relied on)

- **`MarketPnlSolvent` is not a whole-trace invariant.** [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean) proves kernel preservation under premises and *refutes* the unconditional versions: [`TypedPnlSolvent.settled_positive_pnl_counterexample`](Percolator/Verify/TypedPnlSolvent.lean#L105) (a fully settled market can hold a claim backed only by the realized pool), [`TypedPnlSolvent.uncovered_settlement_counterexample`](Percolator/Verify/TypedPnlSolvent.lean#L383) (a successful bankrupt `settleAndRefreshLeg` can consume unrealized-loss backing and enter wind-down while leaving `MarketPnlSolvent` false) and [`TypedPnlSolvent.winddown_close_counterexample`](Percolator/Verify/TypedPnlSolvent.lean#L413) (a wind-down single-side close can unbalance `oiLong ≠ oiShort`). Consequently "full pot at any refreshed snapshot" is not claimed.
- **Partial-ADL dust legs (fixed by `#192`).** A mode-0 liquidation that stays `STATUS_ACTIVE` subtracts `eff` from both OIs but `rawClose` from the liquidated side only; the opposite side's `oi/raw` falls, and any opposite leg with `rawLeg · oi < raw` gets `legCloseCap = 0` while `effQtyCeil ≥ 1`. While `mode = 1` (and modes 2–3) cannot close a sub-1-lot leg, permissionless `Op 13` (`ClearDeadLeg`) clears cap-0 dust legs on `STATUS_ACTIVE` markets even when `sideOi > 0` (including back at `maxOi`), preserving `sideOi`, subtracting `rawLeg` from `sideRaw`, releasing `lockedMm` (`minMm`) to `capital`, and raising any remaining bystander's ceiling effective qty by at most `1` atom ([`AbstractCoreDustClear.handleClearDeadLeg_active_dust_ok`](Percolator/Verify/AbstractCoreDustClear.lean#L137)).
- **Vault Op 9 is outside the compiled vault trace theorems.** The share-ledger step relation
  (`VaultCompiledStepNoSelf.execute`) and the same-slot pool step (`PoolFlowStep.vaultExecute`) carry
  `noSettle : byteArrayRead ix 0 ≠ 9`, and the non-liquidity lemmas take `byteArrayRead ix 0 ≠ 9`. Op 9 is a
  withdrawal, and its chain-level ledger and same-slot refinement is not proved. Its handler-level accounting
  is in `AbstractVaultDustSettle*` (§5.4). Receipt non-interference statements that assume the owner's
  signature for Op 3 do not cover Op 9, which by design changes a matured receipt without that signature.
- **`HandlerKRate` / `HandlerInsDeposit`** are never discharged (no theorem outside `TypedChainComposition` mentions them).
- **Honest-keeper end-to-end** ("an honest keeper means zero bad debt and zero LP loss") is supported by the Tier-C pieces (§6.1 firewall, kernel specs) and by tests `boring_50`, `boring_51`, but there is no single chain theorem.
- **Per-account idle-balance monotonicity** and the exact "six events without your signature" list are not whole-trace theorems; Tier A gives conservation and outflow authorization, Tier D gives per-handler signer checks.
- **Now proved in `TypedCoreExactRules` (Tier D, compiled code):** creation-time birth rules ([`TypedCoreExactRules.handleCreateMarket_birth_rules`](Percolator/Verify/TypedCoreExactRules.lean#L281)); the compiled oracle result ([`TypedCoreExactRules.handleUpdateOracle_funding_and_snap`](Percolator/Verify/TypedCoreExactRules.lean#L490)) proves both the combined `|Δprice| + fundE6` clamp and the exact birth-frozen `maxFund8hBps` / 720,000-slot (80h) cap. For `¬empty ∧ fundingCfg ≠ 0` it states `funding.toNat ≤ pre.markPrice.toNat * (((pre.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * min (s.slot - pre.lastOracleSlot).toNat 720000) / (10^6 * 72000)`. The compiled order is one `mulDiv64` floor over `oldPrice · (maxFund8hBps · 100) · dtCap / (10^6 · 72000)`, followed by the minimum with the remaining move budget, so the single-fraction bound follows. It also proves empty-market snap and the exact `kLong`/`kShort` update; funding is forced to zero only when `fundingCfg = 0` or all four of `oiLong, oiShort, rawBasisLong, rawBasisShort` are 0 (one-sided zero OI does **not** zero funding). The below-maintenance liquidation trigger and exact fee ([`TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee`](Percolator/Verify/TypedCoreExactRules.lean#L668)), rejection of healthy victims ([`TypedCoreExactRules.handleLiquidate_rejects_healthy_victim`](Percolator/Verify/TypedCoreExactRules.lean#L739)), Op 12 sibling freshness ([`TypedCoreExactRules.op12_anti_selective_sibling_fresh`](Percolator/Verify/TypedCoreExactRules.lean#L974)); the #46 `ADL_MIN` / wind-down dichotomy ([`TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown`](Percolator/Verify/TypedCoreExactRules.lean#L939)); the compiled `applySidePay` unreduced roundtrip ([`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip`](Percolator/Verify/TypedCoreExactRules.lean#L140), [`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip_short`](Percolator/Verify/TypedCoreExactRules.lean#L169)) and reduced-side bounds ([`TypedCoreExactRules.compiled_applySidePay_reduced_bound`](Percolator/Verify/TypedCoreExactRules.lean#L155), [`TypedCoreExactRules.compiled_applySidePay_reduced_bound_short`](Percolator/Verify/TypedCoreExactRules.lean#L184)); the mode-0 open-arm spread band ([`TypedCoreExactRules.applyExecSpread_clamp_band`](Percolator/Verify/TypedCoreExactRules.lean#L1124), [`TypedCoreExactRules.tradeCore_mode0_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L1203), [`TypedCoreExactRules.handleTrade_open_arm_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L1228)), exact trade fee ([`TypedCoreExactRules.computeMarginReq_exact`](Percolator/Verify/TypedCoreExactRules.lean#L1113)) and Op 23 `limit`/`buy` binding ([`TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy`](Percolator/Verify/TypedCoreExactRules.lean#L1079)).
- **Still kernel/test coverage only:** the mode-1 and Op 23 spread band, the end-to-end trade-fee charge, and a whole-trace "ADL only on bankruptcy" statement (a Core guard, exercised by tests). The signed `limitPrice` bound per handler is `matcherLeg_valid` / [`TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy`](Percolator/Verify/TypedCoreExactRules.lean#L1079), not a whole-trace statement.

---

## 9. Tests, certification and reproduction

Counts below are **definitions in the source tree**; this documentation pass did not execute the test suites.

- `scripts/build-and-test.sh` builds `lean-svm`, runs `lake build` (kernel-checks all proofs and the hygiene audit), compiles **13** `--certify` ELFs (covering all **12** `TypedCertified*` targets — 11 production programs + `EvilMatcher` — plus `noop.so` from `Examples.Noop`), then runs **17** LiteSVM verification/exchange/stress/fuzz suites (`cargo run --release` in [`svm-runner`](svm-runner)) and `cargo test --release`.
- The release suite defines 69 tests (66 `boring_*` and 3 `companion_*`). `boring_67` exercises the
  `EwmaOracle` settle guards and `RewardModule` mint-extension checks using the `LeanSVM.Token2022` SDK.
  [Release tests](svm-runner/src/boring_tests.rs)
- Digests of the certified ELFs depend on the pinned compiler; regenerate with `./scripts/build-and-test.sh` and `sha256sum build/*.so`. Expected byte sizes and SHA-256 digests (`expectedElfSize`, `expectedSha256Hex`) for the 12 targets are recorded in their `Percolator/Verify/TypedCertified*.lean` leaves, while `build/` is not checked in.

```bash
./scripts/build-and-test.sh                 # proofs + hygiene + 13 certified ELFs (12 TypedCertified* + noop.so) + 17 suites + boring tests
lake build Percolator.Verify.TypedHygieneCheck   # proofs and namespace audit only
```

[t22-1]: Percolator/Verify/TypedSimpleSpecs.lean#L776
  "TypedSimpleSpecs.handleInitDex_spec"

[t22-2]: Percolator/Verify/TypedSimpleSpecs.lean#L886
  "TypedSimpleSpecs.handleCreateMarket_spec"

[t22-3]: Percolator/Verify/TypedSimpleSpecs.lean#L438
  "TypedSimpleSpecs.handleUpdateOracle_spec"

[t22-4]: Percolator/Verify/TypedVaultSpecs.lean#L1214
  "TypedVaultSpecs.handleDepositCollateral_spec"

[t22-5]: Percolator/Verify/TypedVaultSpecs.lean#L1319
  "TypedVaultSpecs.handleWithdrawCollateral_spec"

[t22-6]: Percolator/Verify/TypedTradeAndLiqSpecs.lean#L183
  "TypedTradeAndLiqSpecs.handleTrade_spec"

[t22-7]: Percolator/Verify/TypedTradeAndLiqSpecs.lean#L152
  "TypedTradeAndLiqSpecs.tradeCore_openImChecks"

[t22-8]: Percolator/Verify/TypedTradeAndLiqSpecs.lean#L509
  "TypedTradeAndLiqSpecs.handleTradeWithMatcher_spec"

[t22-9]: Percolator/Verify/TypedTradeAndLiqSpecs.lean#L29
  "TypedTradeAndLiqSpecs.matcherLeg_valid"

[t22-10]: Percolator/Verify/TypedTradeAndLiqSpecs.lean#L233
  "TypedTradeAndLiqSpecs.handleLiquidate_spec"

[t22-11]: Percolator/Verify/TypedTradeAndLiqSpecs.lean#L123
  "TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot"

[t22-12]: Percolator/Verify/TypedTradeAndLiqSpecs.lean#L327
  "TypedTradeAndLiqSpecs.handleRefreshLeg_spec"

[t22-13]: Percolator/Verify/TypedTradeAndLiqSpecs.lean#L433
  "TypedTradeAndLiqSpecs.handleClearDeadLeg_spec"

[t22-14]: Percolator/Verify/TypedTradeAndLiqSpecs.lean#L286
  "TypedTradeAndLiqSpecs.handleClaimResolved_spec"

[t22-15]: Percolator/Verify/TypedSimpleSpecs.lean#L360
  "TypedSimpleSpecs.handleResolveMarket_spec"

[t22-16]: Percolator/Verify/TypedSimpleSpecs.lean#L138
  "TypedSimpleSpecs.handleStartWindDown_spec"

[t22-17]: Percolator/Verify/TypedCompanionSuite.lean#L1057
  "TypedCompanionSuite.core_outflow_ops_exhaustive"
