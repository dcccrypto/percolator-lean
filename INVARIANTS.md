# `percolator-lean` Invariants, Threat Model & Proof Catalog

This file lists what the exchange is supposed to guarantee, who can attack it and, for each invariant, **which
theorem backs it, what kind of theorem that is, and what is not covered**. The layer map, file list and full
gap list are in [`PROOFS.md`](PROOFS.md). The user-facing summary is [`README.md`](README.md).

**Kinds** (defined in [`PROOFS.md` §1](PROOFS.md#1-how-to-read-a-theorem-name-here)):

- **Compiled**: about a Lean handler or kernel run. Almost always backward: *a successful run passed these
  guards*. It does not say the run succeeds.
- **Model**: about a small abstract state machine written for auditing. It transfers to compiled code only
  through a refinement that this stack does not yet prove.
- **Conditional**: carries a named hypothesis that nobody discharges yet.
- **Arithmetic**: a closed fact about `Nat`/`UInt64` formulas.
- **Witness**: one concrete inhabited case.

The implementation is `13,114` lines in `18` files. The proof stack is `101` files and `42,762` lines in
`Percolator/Verify/`: four layers of `17,319`, `1,410`, `13,371` and `10,461` lines plus a `201`-line hygiene
driver. The build-time `TypedHygieneCheck` audit reported `10,444`
theorems (`9,912` under `Percolator.Verify.`, `532` under `Percolator.Core.Kernels.Specs.`) using only
`[propext, Classical.choice, Quot.sound]` (verified on this tree, 769/769 jobs). Lean `v4.36.0` checks the proofs
against the program on the pinned `lean-svm` revision `b235c69b3359414ac408eecc217d630ed10cfce1`.

**This stack replaced a much larger one and proves less on compiled code.** Whole-trace invariants of the compiled Core
rest on the per-handler interface `WaveHandlers`, which is proved for all 21 opcodes
([`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420)) and covers the SPL v1 Core trace
invariants. They are backward statements about successful transactions. The Token-2022 trace theorems rest on the
separate undischarged interface `Token2022HandlerPres` (G11). Exit liveness is proved on models, apart from thirteen
narrowly scoped single transactions and three conditional dispatch proofs (G3). Section 4 says exactly what is missing.

---

## 1. Threat model and trust boundary

### 1.1 Adversary capabilities assumed

| Adversary | Can | Cannot, and how strongly that is proved |
|---|---|---|
| **Any signer or program** | Submit any of 21 live Core opcodes and arbitrary other transactions. | Lower the vault outside the five outflow actions, change frozen rules or keys, or break five-bucket backing. **Model**: [`core_vault_debits_restricted`](Percolator/Verify/PromiseCoreConservation.lean#L142), [`core_rules_and_authorities_frozen`](Percolator/Verify/PromiseCoreConservation.lean#L208), [`core_five_bucket_conservation`](Percolator/Verify/PromiseCoreConservation.lean#L128). **Compiled** traces (through `WaveHandlers`, proved by `core_wave_handlers`): [`typedChainTrace_preserves_globalInv`](Percolator/Verify/TypedChainComposition.lean#L609), [`typedChainTrace_no_unauthorized_outflow`](Percolator/Verify/TypedChainComposition.lean#L624). |
| **Market creator / oracle authority** | Walk the price at up to `maxMoveBps` per update (half on back-to-back slots when above one basis point). | Update without the stored authority's signature, on a non-active market, or beyond the clamp on a nonempty market. **Compiled**: [`core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L223), [`handleUpdateOracle_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2460). An empty market may snap price. |
| **Censoring block leader** | Delay oracle updates and choose their slot gaps. | Push a position that starts the window healthy at `mm = 1000` bps, `liqFee = 50` bps into bad debt within the proven windows. **Arithmetic** over the compiled clamp rule: row 8. Transaction ordering is **not** prevented. |
| **Hostile counterparty / matcher** | Fill an account that opted in, within the checked quote bounds. | Trade against a portfolio that neither signed nor delegated. A direct trade (opcode `11`) needs signatures on its two supplied authority slots and two distinct portfolio keys; the spec does not export that those signers equal the stored portfolio owners. **Compiled**: [`handleTrade_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L371) (on the old text `handleTrade`, carried to the deployed `handleTradeDsl` by [`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) for serialized transactions within `AgaveTxBounds`), [`dispatch_tradeWithMatcher_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1448). **Model**: [`trade_requires_signature_or_opt_in`](Percolator/Verify/PromiseCoreCustodyNi.lean#L103). Liquidate a portfolio whose settled target leg has zero shortfall and whose portfolio-wide maintenance coverage holds (`capital + Σ_k (lockedMm_k + creditedLegPnl_k) >= totalMm`). **Compiled**: [`healthy_position_immune_to_liquidation`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L109). |
| **Hostile sibling market** | Drain shared free collateral before a keeper settles. | Touch another market's `lockedMm`. **Model**: [`hostile_sibling_cannot_touch_locked_mm`](Percolator/Verify/PromiseCoreCustodyNi.lean#L178). **Compiled** kernel frame: [`syncLegMargins_frame`](Percolator/Verify/AbstractKernelSpecs.lean#L593) (a margin sync writes only the header and its own leg slot). Loss of shared free collateral is **not** prevented. **Compiled** Op 12: a successful liquidation leaves every other leg of the liquidated portfolio unchanged ([`LiquidateKeepsOtherLegs`](Percolator/Core/Audit/LiquidateDsl.lean), `#366`). |
| **Insurance LP (early, late, donor)** | Deposit, request or cancel a queued exit, withdraw, donate. | Buy into an over-fronted or winding-down pool. **Compiled**: [`RightMarket`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L83). Take more than the request-time cap on a delayed exit. **Compiled, assuming how Core's withdraw call changes the market's cash (row 19)**: [`ins_delayed_withdraw_pays_at_most_cap_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L141). |
| **Third party during an outage** | Start wind-down, clear legs, resolve and claim for anyone. | Withdraw for the owner. **Compiled**: [`compiled_withdraw_needs_owner_signature`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L263). On compiled code only `StartWindDown` and `ResolveMarket` with `totalPosPnl ≠ 0` are shown to *succeed* ([`op14_startWindDown_constructive`](Percolator/Verify/RefineWindDown.lean#L111), [`op16_resolveMarket_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L416)). That clearing legs and claiming succeed is a **Model** statement only. |
| **Other program's step** | Run any transaction that does not list a DEX's accounts as writable. | Modify those accounts. **Derived** from the runtime commit rule: [`multi_dex_disjoint_isolation`](Percolator/Verify/PromiseCoreMultiDex.lean#L87). |

### 1.2 Trusted computing base

| Item | Status | Boundary |
|---|---|---|
| Lean 4 kernel, build hygiene | `[propext, Classical.choice, Quot.sound]` only | [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) audits the two prefixes `Percolator.Verify.` and `Percolator.Core.Kernels.Specs.`, private declarations included. Its vacuity check is a syntactic heuristic. |
| `lean-svm` pin | `b235c69b3359414ac408eecc217d630ed10cfce1` | Runtime model: `SvmState`, serialization, `commitTx`, CPI, SPL Token v1 and Token-2022 rules, PDA derivation, `ProgramMachine`. |
| `--certify` | 13 ELFs in `scripts/build-and-test.sh` (12 indexed targets + `noop.so`) | Compiler validators run at build time. In Lean the 12 bridges stay conditional (§1.4). |
| `TypedWorld` assumptions | Structure fields of [`TypedWorld`](Percolator/Verify/TypedChainComposition.lean#L259) | Off-curve vault PDA, scoped seed uniqueness, signer policy. |
| Named hypotheses | `RefinesStep`, `RefinesStutterStep`, `Token2022HandlerPres`, `CoreRely` (on steps of the five CPI-bearing companions in the compiled eight-program traces), CPI contracts, the exit-game relies `ProgressEnv` and `Env` (`ValueEnv`) | Undischarged. See §4. `WaveHandlers` (G1) and Core `MktInsStepLaw` / `MktBufStepLaw` (G5, `#220`) are proved (under per-step premises). |
| Abstract models | `CoreWorld`, `Percolator6World`, `Lp`, `Trader`, `Escrow` | Adequacy is by human review. They are short on purpose. |
| SPL quote mint | Deployment fact | See the freeze-authority boundary below. |
| Upgrade authority | Outside every compiled theorem | [`frozen_upgrade_authority_preserved`](Percolator/Verify/PromiseCoreMultiDex.lean#L231) is a **model** of the loader rule and assumes the deployment is frozen to begin with. |

The default `handleInitDex` policy (`allowFreeze = 0`) rejects any quote mint with a freeze authority
([`collateral_mint_freeze_guard`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L311)). `allowFreeze = 1` opts into
mints such as USDC, whose issuer can freeze the vault and block transfers.
[InitDex mint checks (`handleInitDex`)](Percolator/Core/SimpleOps.lean#L20)

### 1.3 Global assumptions

**Model theorems** start from [`GenesisCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean#L241) or from an explicitly safe state and quantify
over every finite sequence of model steps. They assume nothing about the oracle.

**Compiled chain theorems** in [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean) assume:

- the initial state satisfies `w.Inv` (the five DEX counters, SPL vault backing by a token account with no
  delegate and no close authority, the per-market invariant and exact per-portfolio margin sums);
- **`WaveHandlers w`**: every one of the 21 live handlers preserves `w.Inv`. The trace theorems take it as an argument,
  and [`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420) proves it for every `TypedWorld`;
- for Agave traces, [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L563): whenever `Core.dispatch`
  succeeds on an outflow opcode ([`LiveOp.isOutflow_iff`](Percolator/Verify/TypedChainComposition.lean#L149):
  `7, 9, 12, 21, 25`), the slot-0 DEX key lies in the world's vault seed domain. A matcher step must also come with
  `Token2022NoOwnerEscalation` for the matcher's CPI handler (the `matcherTx` case of
  [`VaultScopedStep`](Percolator/Verify/TypedChainComposition.lean#L538)).

**Per-handler compiled specs** assume only what their statements list: transaction bounds, the CPI policy and,
where stated, stack room and account layout. On the pinned CPI model the InsuranceModule `Withdraw` specs over a bare
`SvmState` ask for caller write privilege on the market when the payout is positive, and two insurance CPI lemmas take
caller-slot consistency as a hypothesis. On a serialized transaction the privilege follows from the
successful run: for every deposit, and for `Withdraw` under its market-link and layout premises
([`PROOFS.md` §4.7](PROOFS.md#47-statement-changes-under-the-agave-cpi-model)).

Everything assumes that transactions reach a block. Code does not control ordering or inclusion.

### 1.4 Certification & TCB Boundary

Full explanation and theorem links: [`PROOFS.md` §5.1](PROOFS.md#51-certification--tcb-boundary).

- **Proved in Lean:**
  - For each of the 12 targets, a leaf that lifts successful Lean `dispatch` runs, unknown-opcode rejection and
    `Chain` commits to a non-trapping, deterministic halting `ProgramMachine` run of a `CheckedArtifact` with
    the pinned size and SHA-256 digest, ending in a state that agrees with the Lean post-state on account
    memory and host metadata ([`CheckedDispatch`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CheckedDispatch.lean) and the 12 `TypedCertified*` leaves).
  - Index parity: [`certifiedTarget_leaf_size_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L148),
    [`certifiedTarget_leaf_digest_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L164), [`certifiedTarget_count`](Percolator/Verify/TypedCertifiedIndex.lean#L116).
  - Non-vacuity of the bridge on toy programs only:
    [`cursor_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L198),
    [`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128).
- **Parameterized, not discharged (tracked by `#169`):**
  - the artifact `art : CheckedArtifact …` for every target. No leaf takes the older `StrictElfArtifact`
    (indexed by a Lean environment and entrypoint, carrying the compile equation) as a parameter.
    `CheckedArtifact` is environment-independent: validator acceptance plus size and digest. It does not by
    itself say which Lean program the ELF came from. It was already the leaf parameter before the proof-stack
    reduction (`#169`); the reduction did not introduce it;
  - the replay certificates `FullCursorReplayCertificate` (11 cursor-scratch targets) and
    `FullReplayCertificate` (`EvilMatcher`, direct ABI). A certificate yields a `CheckedArtifact`, but each
    replay theorem still takes separate source, input and runtime obligations as hypotheses;
  - per-input runtime obligations and `SourceCorrespondenceOn` (Lean entrypoint to compiler IR). (The Core leaf
    theorems `certified_core_chain_step_preserves_globalInv` and `certified_core_full_cursor_replay_chain_step`, as
    well as the trace theorems `certified_core_trace_*` in `PromiseCertifiedForward`, no longer take `WaveHandlers`:
    `core_wave_handlers` is supplied internally.)
- **Changed in the reduction:** the five companion leaves `PercolatorVault`, `InsuranceModule`, `RewardModule`,
  `GovernanceModule` and `IncentivesModule` now lift backward soundness specs `certified_<mod>_<op>_sound`
  (success implies the lifted Layer 0 statement). They used to lift byte-level forward-existence witnesses.
  They no longer show that an operation can run to completion. ELF agreement lifts the underlying spec and
  does not strengthen it: the `GovernanceModule` and `IncentivesModule` leaves give accounting on an
  intermediate handler state under layout conditions, the `InsuranceModule` payout needs layout premises and
  the Core withdraw CPI contract, the `PercolatorVault` NAV witnesses remain disconnected from the entry
  state, and the `RewardModule` checks follow the parsed accounts. Its payout bound is arithmetic.
- **Outside the model:** the Agave loader, interpreter and JIT; that the deployed bytes are these ELFs; that
  upgrade authorities are removed; the quote mint's freeze and Token-2022 policy.

| Target | ELF | Bytes | Leaf | ABI |
|---|---|---:|---|---|
| `Core` | `percolator.so` | `136,128` | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) | cursor scratch |
| `PercolatorVault` | `percolator_vault.so` | `74,480` | [`TypedCertifiedPercolatorVault`](Percolator/Verify/TypedCertifiedPercolatorVault.lean) | cursor scratch |
| `InsuranceModule` | `insurance_module.so` | `32,464` | [`TypedCertifiedInsuranceModule`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) | cursor scratch |
| `RewardModule` | `reward_module.so` | `38,136` | [`TypedCertifiedRewardModule`](Percolator/Verify/TypedCertifiedRewardModule.lean) | cursor scratch |
| `GovernanceModule` | `governance_module.so` | `29,312` | [`TypedCertifiedGovernanceModule`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) | cursor scratch |
| `IncentivesModule` | `incentives_module.so` | `39,936` | [`TypedCertifiedIncentivesModule`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) | cursor scratch |
| `OracleAdapter` | `oracle_adapter.so` | `25,216` | [`TypedCertifiedOracleAdapter`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) | cursor scratch |
| `OracleAmmMatcher` | `oracle_amm_matcher.so` | `35,928` | [`TypedCertifiedOracleAmmMatcher`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean) | cursor scratch |
| `EwmaOracle` | `ewma_oracle.so` | `27,536` | [`TypedCertifiedEwmaOracle`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) | cursor scratch |
| `Matcher` | `matcher.so` | `12,152` | [`TypedCertifiedMatcher`](Percolator/Verify/TypedCertifiedMatcher.lean) | cursor scratch |
| `LimitMatcher` | `limit_matcher.so` | `22,296` | [`TypedCertifiedLimitMatcher`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) | cursor scratch |
| `EvilMatcher` | `evil_matcher.so` (test fixture) | `1,776` | [`TypedCertifiedEvilMatcher`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | direct |

### 1.5 Will a new record still exist after the transaction?

The runtime removes an account without lamports when the transaction ends, and its data with it. So wherever a program
first writes a record, or stores the address of an account that it checked once, it must ask that the account holds
lamports (`Err.accountNotRentExempt`). An account declared with `AccountSpec` gets this check from `lean-svm`, unless
its owner requirement is `.any`. **Whoever adds a program or a record adds a row here.**

| Program | First write or binding | Check |
|---|---|---|
| Core | `InitDex` dex, `CreateMarket` market, `InitPortfolio` portfolio | `AccountSpec` |
| `PercolatorVault` | `InitVault` vault, first `Deposit` receipt | `initVaultQuery`, `depositQuery` |
| `PercolatorVault` | `SetVaultMatcher` stores the matcher context, whose parameters it reads only then | in the handler ([`context_live`](Percolator/Vault/Proofs/SetVaultMatcher.lean)) |
| `InsuranceModule` | `InitPool` pool | none needed: it pays the missing rent before it stores anything, and fails if the payer cannot |
| `InsuranceModule` | first `Deposit` receipt | **missing**, comes with the port of this instruction (issue #392) |
| `RewardModule` | `InitReward` config, `StartEpoch` epoch, `SubmitBid` receipt | `RewardDsl` |
| `GovernanceModule` | realm, vote escrow, proposal, vote record | `recQ`, `sizedQ` |
| `IncentivesModule` | config, target, epoch pool, checkpoint, applied proposal | `checkRec`, `checkSized` |
| `OracleAdapter` | adapter; the feed and the quote feed that it stores | `initGuards`, `handleInitAdapter` |
| `EwmaOracle` | config; the live and the settlement feed that it stores | `initCfgGuards`, `handleInitEwmaOracle` |
| `Matcher` | context | `initQ` |
| `LimitMatcher` | book | `AccountSpec` |
| `OracleAmmMatcher` | context; the feed of each market that it stores | `handleInitOracleAmm`, `initAmmMarketsLoop` |

A later use of a record needs no new check. It asks for the owner program and the magic, so the record was written before
and had lamports then, and only its owner program can lower them. That is why `checkOwnedMagic` in Core's matcher trade
(market accounts) has none.

Core's `SetPortfolioMatcher` also stores an address, but it checks nothing about that account: the portfolio's owner signs
for the choice.

One read is still open (issue #392): `IncentivesModule` Ops 4 and 7 read a governance proposal without this check.

---

## 2. Invariant catalog

| # | Invariant | Backing theorem(s) | Kind | Not covered / caveat |
|---:|---|---|---|---|
| 1 | **Five-bucket custody.** The vault covers user cash plus insurance, buffer, payout pot and fee pool. | [`core_five_bucket_conservation`](Percolator/Verify/PromiseCoreConservation.lean#L128), [`core_solvency_from_genesis`](Percolator/Verify/PromiseCoreConservation.lean#L132) | Model | Pools are global in the model, per market in the program. Inequality: donations create surplus. |
| 1c | The same on compiled traces: `liabilities = vaultBal ≤ splBal`. | [`typedChainTrace_vault_never_insolvent`](Percolator/Verify/TypedChainComposition.lean#L619), [`compiled_trace_backs_five_buckets`](Percolator/Verify/PromiseCoreFlatExit.lean#L132), [`core_step_preserves_ledger_withCpi`](Percolator/Core/Proofs/LedgerC13.lean#L177), [`coreGenesisTrace_safety`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L311) | Compiled | Takes `WaveHandlers`, proved by `core_wave_handlers`. Per-step premises: transaction bounds, CPI policy, Token-2022 guard, signer policy, vault seed scope, plus operation-specific eligibility on Core steps (direct / classic-SPL or Token-2022 `TokenOp` with zero `NonNativeSplLedger` / Op 0 under `h = defaultCpiHandler` with non-native mint or `0 < rentExemptMinBalance c.rent 165 < 2 ^ 64` / unconditional Op 12 across both token programs / Op 23 under the disjunction matching `invokeMatcher_owner_kept`: either pre-state `matcherCtx` has a nonzero byte under the `CpiPolicyAgave` model (not an unconditional real-Agave rule), or extra non-Agave hypothesis `MatcherCtxZeroAtExit` holds). `coreGenesisTrace_safety` starts from Genesis `InitDex` ([`CoreGenesisInit`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L50): one-time `noPreMktPfl`, `noFreshWrt`, `adminNotCore`) + initial `LedgerFunds c0` (classic SPL / non-native scope; wSOL native-SPL mints out of scope) with zero per-step reserve, `NativeAccounting`, `NonNativeSplLedger`, or post-commit owner re-assumption across all 21 Core ops, unrestricted failing rollbacks ([`CorePostGenesisTrace.coreDispatchRollback`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L185)), dispatched Core steps ([`CorePostGenesisTrace.coreDispatch`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L205)), clock ticks, foreign `AgaveExternalIxStep` programs, and non-native owner-signed SPL `TransferChecked` only (raw SPL `Transfer` and arbitrary non-`TransferChecked` or native-SOL external SPL txs remain on raw `LedgerTrace.external` with `token`). Concrete witnesses: [`coreGenesisTrace_5step_witness`](Percolator/Verify/CoreGenesisTraceWitness.lean#L381), [`corePostGenesisTrace_active_leg_witness`](Percolator/Verify/CoreGenesisTraceWitness.lean#L673), [`coreGenesisTrace_externalNonSpl_witness`](Percolator/Verify/CoreGenesisTraceExtraWitness.lean#L179), [`corePostGenesisTrace_op12_liquidate_witness`](Percolator/Verify/CoreGenesisTraceExtraWitness.lean#L355), [`corePostGenesisTrace_op23_matcher_witness`](Percolator/Verify/CoreGenesisTraceOp23Witness.lean#L353), and [`corePostGenesisTrace_token2022_witness`](Percolator/Verify/CoreGenesisTraceExtraWitness.lean#L514). |
| 2 | **No unauthorized outflow.** The vault falls only on withdraw, insurance withdraw, liquidation fee, reward claim, buffer withdraw. | [`core_vault_debits_restricted`](Percolator/Verify/PromiseCoreConservation.lean#L142), [`core_vault_monotone_without_outflow`](Percolator/Verify/PromiseCoreConservation.lean#L154) | Model | — |
| 2c | The same on compiled traces, opcodes `7, 9, 12, 21, 25`, with a closed inflow/outflow ledger. | [`typedChainTrace_no_unauthorized_outflow`](Percolator/Verify/TypedChainComposition.lean#L624), [`typedChainTrace_bounty_not_claimable`](Percolator/Verify/TypedChainComposition.lean#L659) | Compiled | Takes `WaveHandlers`, proved by `core_wave_handlers`. The outflow statement is restated without it: [`core_compiled_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1536). |
| 2s | Four of the five outflow handlers demand their authority's signature (collateral, insurance, reward, buffer). Liquidation is permissionless. | [`core_outflow_ops_exhaustive`](Percolator/Verify/AbstractCompanionSuite.lean#L1221) (second conjunct), [`handleWithdrawCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1823) | Compiled | The first conjunct of `core_outflow_ops_exhaustive` is row 2c. |
| 3 | **Frozen rules and authorities.** Per `marketId`, a live market keeps its ID, fees, margins, speed limit, funding cap, staleness bound and four authority keys. | [`core_rules_and_authorities_frozen`](Percolator/Verify/PromiseCoreConservation.lean#L208), [`reaped_trace_safety`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L109), [`CorePostGenesisTrace.safety_nonNative`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L283) | Model + compiled steps with deletion | Existing writable accounts start funded. On non-native / classic-SPL traces (`splIsNative = 0`; wSOL native-SPL mints out of scope), `CorePostGenesisTrace.safety_nonNative`, [`ledgerTrace_handler_extended`](Percolator/Verify/LedgerTraceOpAccounting.lean#L793), and [`coreGenesisTrace_safety`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L311) discharge per-step `NativeAccounting`, post-commit owner exclusion, and non-native owner-signed SPL `TransferChecked` survival from the initial ledger state (raw `LedgerTrace.external` retains `token` for arbitrary non-`TransferChecked` or native-SOL external SPL txs; concrete witnesses: [`corePostGenesisTrace_splTransfer_concrete_witness`](Percolator/Verify/LedgerTraceSplTransferWitness.lean#L299), [`coreGenesisTrace_5step_witness`](Percolator/Verify/CoreGenesisTraceWitness.lean#L381), and [`corePostGenesisTrace_active_leg_witness`](Percolator/Verify/CoreGenesisTraceWitness.lean#L673)). The proof derives DEX and token vault survival. The trace records retirement or deletion, after which an address can be reused. |
| 4 | **Owner-scoped custody.** No history that `u` did not sign lowers a flat `u`'s cash, opens a position or binds a matcher. | [`other_users_cannot_reduce_flat_cash`](Percolator/Verify/PromiseCoreCustodyNi.lean#L133), [`hostile_counterparty_cannot_unilaterally_modify_flat`](Percolator/Verify/PromiseCoreCustodyNi.lean#L50) | Model | Flat portfolios only. Not lifted to compiled code. |
| 5 | **Withdrawal needs the owner.** | [`withdrawal_requires_owner_signature`](Percolator/Verify/PromiseCoreCustodyNi.lean#L148) (Model), [`compiled_withdraw_needs_owner_signature`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L263), [`withdrawCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L249) (Compiled) | Model + Compiled | — |
| 6 | **Flat-cash exit, including during an oracle outage.** A reachable flat user with cash has one signed withdraw paying all of it. | [`flat_cash_unconditional_exit`](Percolator/Verify/PromiseCoreFlatExit.lean#L66), [`flat_cash_after_other_user_history`](Percolator/Verify/PromiseCoreFlatExit.lean#L73), witness [`outage_exit_witness`](Percolator/Verify/PromiseCoreFlatExit.lean#L90) | Model | **A successful compiled withdrawal is proved to exist only for a portfolio with no active leg on classic SPL Token** ([`op7_flat_withdraw_exists`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L607), one transaction from account-database premises, not from the model's reachability). The bridge [`flat_exit_lifts_to_compiled`](Percolator/Verify/PromiseCoreFlatExit.lean#L119) is conditional on an unbuilt refinement `R`. |
| 7 | **Oracle authority and clamp.** Stored authority signs, market active, strictly newer slot, mark within `mark·eff/10⁴` on a nonempty market, halved above one basis point on back-to-back slots. | [`core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L223), [`updateOracle_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L213), [`compiled_handleUpdateOracle_effMaxMove_matches`](Percolator/Verify/AbstractCensorshipBounds.lean#L192) | Compiled | [`core_dispatch_funding_cap`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean#L1041) bounds the serialized funding magnitude and the joint budget. An empty market may reset its price with zero funding. |
| 8 | **Censorship survival** at `mm = 1000`, `liqFee = 50`, window starting after a gap of at least 2 slots. `K = 4` for every `m ≤ 200` bps; exact long windows `K = 71 / 89 / 149 / 224` at `m = 25 / 20 / 12 / 8`, each tight at `K + 1`. | [`censorship_window_health_preservation`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L230), [`window_survival`](Percolator/Verify/AbstractCensorshipBounds.lean#L127), [`censorship_schedule_m25_exact`](Percolator/Verify/AbstractCensorshipBounds.lean#L142), [`censorship_schedule_m25_tight`](Percolator/Verify/AbstractCensorshipBounds.lean#L174) | Arithmetic | Other margin or fee parameters are not covered. |
| 9 | **Five-move margin firewall.** Under `maxMoveBps ≤ 1500` and the creation-time rule, `lockedMm` covers the ceil-rounded loss over five clamped moves, also on a reduced side within 1000:1. | [`five_step_cumulative_move_bound`](Percolator/Verify/TypedAdlSafety.lean#L104), [`reduced_adl_five_move_keeper_firewall_unconditional`](Percolator/Verify/TypedAdlSafety.lean#L160) | Arithmetic | Arithmetic tied to the kernels. Not a whole-chain "honest keeper implies zero bad debt" theorem. |
| 10 | **ADL rounding and `ADL_MIN`.** Scale monotone and at most `ADL_ONE`; while above `ADL_MIN` a leg's raw basis is at most 1000 effective units; post-ADL kernels keep the floor. Core rounds funding per raw unit; oracle_adapter lowers the amount on a reduced side, so nobody there pays more than the funding due and nothing is charged while the receiver gets nothing. | [`adl_scale_monotone_and_bounded`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L229), [`postAdl_close_preserves_adl_min`](Percolator/Verify/AbstractCensorshipBounds.lean#L271), [`postAdl_open_preserves_adl_min`](Percolator/Verify/AbstractCensorshipBounds.lean#L225), [`wholeNat_payer`](Percolator/Verify/AbstractCensorshipBounds.lean#L437), [`wholeNat_reaches`](Percolator/Verify/AbstractCensorshipBounds.lean#L415), [`wholeFunding_ok`](Percolator/Verify/AbstractCensorshipBounds.lean#L500), [`applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L83) | Arithmetic + Compiled kernel | Dust legs: [`dust_leg_keeps_exposure_and_deletion_inflates`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L255). |
| 11 | **Waterfall.** Loss order: own profit, free capital, the leg's own lock, then buffer `min(shortfall, buffer)`. A shortfall escapes only in bankruptcy mode. | [`compiled_firewall_exhausts_equity_first`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L180), [`compiled_buffer_absorbs_shortfall`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L194), [`settleFirewallLoss_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L831), [`writeOffShortfall_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L417) | Compiled kernel | Generic tier accounting [`liquidation_waterfall_conserves_value`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L166) is Arithmetic. |
| 12 | **Liquidation.** A successful liquidation settled the leg its own `findLegLoop` selected, at its own clock sample and with the instruction's `mode == 0` flag, and passed the guard on that settled state; if that settlement leaves zero shortfall and portfolio-wide maintenance coverage (`capital + Σ_k (lockedMm_k + creditedLegPnl_k) >= totalMm`), the handler fails, except that Mode 1 may take a leg whose own equity (free capital + its lock + its `posPnl`) is below half its own maintenance margin (`#366`); it also fails when the selected leg covers its own margin while another open leg is under margin ([`LiquidateRejectsHealthyOrStale`](Percolator/Core/Audit/LiquidateDsl.lean), `#338`); given the portfolio frame and stack room, every active non-flat leg was refreshed in the current slot. | [`compiled_liquidate_passes_guard`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L52), [`Selected`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L45), [`healthy_position_immune_to_liquidation`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L109), [`liquidate_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L272), [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L732) | Compiled | `liquidate_summary` chains `unpack → getClockSlot → findLegLoop → settleAndRefreshLeg → liqFreshState` and the liquidatable guard from `run`. The fee cap, the fee transfer and `post` are **not** in it; the fee cap (capital plus that leg's lock) is only in `handleLiquidate_spec`, which pins neither `maxFee` nor the transfer states. "Healthy" is the handler's portfolio-wide maintenance-coverage test (`capital + Σ_k (lockedMm_k + creditedLegPnl_k) >= totalMm`, zero target shortfall) after its own settlement, together with not being near bankrupt (`#366`) in Mode 1. |
| 13 | **Trade.** A direct trade (opcode `11`) carries signatures from the accounts in its two supplied authority slots and uses two distinct portfolio keys; matcher trades check the taker signature and the delegation; quotes are validated. Opening margin (`#342`): a shortfall may be covered by the funded pro-rata share of fresh sibling gains, for trades only, never withdrawals (kernel bounds in PROOFS.md §6). | [`handleTrade_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L371), [`trade_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L224), [`tradeWithMatcherEntry_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1242), [`matcherLeg_valid`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L37) | Compiled | `handleTrade_spec` and `trade_summary` start from a run of the old text `handleTrade`, which is not deployed; [`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) carries them to the deployed `handleTradeDsl` for serialized transactions within `AgaveTxBounds`. `trade_summary` does not establish that the two signers equal the owners stored in the portfolios. Exact opening-spread and fee theorems were removed. |
| 14 | **Reduce-only never increases risk.** | [`reduce_only_never_increases_risk`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L278), [`compiled_close_strictly_reduces_position`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L298) | Arithmetic + Compiled kernel | One whole-dispatch compiled reducing execution is proved forward: mode-1 `Trade` on unreduced sides ([`core_dispatch_bilateral_reduce_close_exists`](Percolator/Verify/PromiseCoreTradeFwd.lean#L403), with off-mark spread payer closing in full). At the kernel level, [`bilateralReduceCore_full_close_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L1037), [`bilateralReduceCore_full_close_sweeps_zero_cap`](Percolator/Verify/PromiseCoreKernelFwd.lean#L1127), and `#236`/`#237` `(4,4,1)` vs `(4,6,3)` witness [`witness_236_adl_full_close`](Percolator/Verify/PromiseCoreKernelFwd.lean#L1174) prove forward liveness of full-close bilateral reduces on ADL-reduced sides AND in-instruction auto-clearing of any 0-cap counterparty residual (`rawBasis = 0`, `side = SIDE_FLAT`, `lockedMm = 0`). No compiled matcher reducing fill or whole-dispatch ADL-reduced trade has an execution theorem. |
| 15 | **Sibling `lockedMm` isolation.** | [`hostile_sibling_cannot_touch_locked_mm`](Percolator/Verify/PromiseCoreCustodyNi.lean#L178) (Model), [`syncLegMargins_frame`](Percolator/Verify/AbstractKernelSpecs.lean#L593), [`legSlotFrame`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L793) (Compiled kernel frames) | Model + Compiled kernel | The kernel frames are per kernel call, not per transaction. Shared free cash is not isolated. Compiled Op 12 leaves every other leg unchanged ([`LiquidateKeepsOtherLegs`](Percolator/Core/Audit/LiquidateDsl.lean)). |
| 16 | **Wind-down exit game.** After the staleness timeout any third party can start wind-down; every unfinished state offers a third-party crank; the trader ends resolved, claimed and flat (`legs = 0`) within `legs + 2` cranks with the payout floor. `Goal` requires `legs = 0`. `Inv` requires zero legs **only when resolved**: a state still winding down may hold open legs. | [`outage_winddown_permissionless_progress`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L159), [`winddown_bounded_exit_game`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L173), [`resolved_with_open_legs_excluded`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L184), [`exit_value_cases`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L191) | Model | Grounded only by [`compiled_startWindDown_needs_stale_oracle`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L247) and [`payout_matches_compiled_claim`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L239). `StartWindDown` and `ResolveMarket` (with `totalPosPnl ≠ 0`) each succeed on compiled code as single transactions ([`op14_startWindDown_constructive`](Percolator/Verify/RefineWindDown.lean#L111), [`op16_resolveMarket_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L416)), and so do `ClearDeadLeg` on a side with zero open interest and `ClaimResolved` with `posPnl < totalPosPnl` ([`op13_clearDeadLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L471), [`op17_claimResolved_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L608)). No constructive compiled wind-down sequence. |
| 17 | **Multi-DEX isolation and composition.** | [`multi_dex_disjoint_isolation`](Percolator/Verify/PromiseCoreMultiDex.lean#L87), [`multi_dex_parallel_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L142), [`two_dex_solvency_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L169) | Derived frame | Assumes each step's writable accounts stay inside its DEX domain. `two_dex_solvency_compose` supplies `core_wave_handlers` internally and takes no `WaveHandlers` premise. |
| 18 | **Insurance and buffer shares.** Live `(I + F) / S` and non-bad-debt `B / S` never fall on compiled traces of deposits, withdrawals and Core steps (Insurance Op 6 `Forfeit` is not in them yet), assuming how Core's deposit and withdraw calls change the market's cash; holders' claims fit in `I + F`. | [`ins_lp_share_conservation`](Percolator/Verify/PromiseInsuranceLp.lean#L79) (Model), [`ins_lp_share_conservation_unconditional_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L292), [`buf_lp_share_conservation_noBadDebt_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L421), [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218), [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L221), [`ins_lp_share_conservation_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L101) | Model + Compiled, assuming Core's cash effect in Insurance deposits and withdrawals | **Still assumed:** in every `InsuranceModule` deposit or withdraw step, the call into Core changes the market's cash by exactly the requested amount (`CoreInsDepositCpiContract`, `CoreInsWithdrawCpiContract` and the two buffer versions). This is not proved for the real Core for every memory layout. [`linked_core_cash`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L291) proves it for the real Core under extra layout, funding and nested-call conditions, and [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) proves settlement for withdrawals from a stated starting state. So `ins_lp_share_conservation_unconditional_core` is not unconditional, despite its name: it drops only the premise about Core's own market steps. `core_dispatch_mktInsStepLaw` and `core_dispatch_mktBufStepLaw` prove `MktInsStepLaw` and full `MktBufStepLaw` (`BufStatusMono`, `BufResolvedSweep`, insurance/fronted frame on buffer withdrawal, and bad-debt delta) for all 21 Core opcodes, and `ins_lp_share_conservation_unconditional_core` / `buf_lp_share_conservation_noBadDebt_core` drop both law hypotheses; `CompiledCoreBufStep` (`core_buf_trace_preserves`) derives `w.Inv` along Core segments from entry `w.Inv c0` (while `CompiledInsStep` retains per-step `w.Inv c`), live market, pinned `poolKey` and no-signer premises remain, and `buf_lp_share_conservation_noBadDebt_core` requires `noBadDebt` (`cumBadDebtPaid` invariance on live buffer steps, gap G5 / `#220`). A resolve-sweep writes `F` off. |
| 19 | **Insurance guards.** No deposit into a non-active market, and none into an insurance pool whose cash is fronted; a request locks the cap and burns nothing; a delayed withdraw pays at most the cap. | [`RightMarket`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L83), [`ins_request_locks_cap_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L116), [`ins_delayed_withdraw_pays_at_most_cap_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L141) | Compiled; the delayed-withdraw bound also assumes Core's cash effect | The first two results do not assume how Core changes cash. The deposit guard assumes `AgaveTxBounds` and the runtime rules for called programs (`CpiPolicyNested`). The delayed-withdraw bound runs on a serialized transaction (no `accCallerWritable` premise) under layout premises and assumes that Core's withdraw call lowers the market's cash by exactly the requested amount (`CoreInsWithdrawCpiContract`). That is not proved for the real Core for every memory layout; the restricted proofs are [`linked_core_cash`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L291) and [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483). |
| 20 | **Vault shares.** `NAV / S` never falls across deposits, withdrawals, queue operations and fee sweeps; equity is conserved. At genesis the first mint is one share per unit of NAV and redeeming it at once pays at most the deposit. | [`vault_deposit_withdraw_no_dilution`](Percolator/Verify/PromiseVaultLp.lean#L85), [`vault_genesis_bootstrap`](Percolator/Verify/PromiseVaultLp.lean#L100) | Model | No loss step in the ledger. `vault_genesis_bootstrap` is an immediate redemption bound, not permanent dead-share ownership accounting. Compiled vault not shown to refine the ledger (gap G4). |
| 21 | **Vault 10% / 20% hysteresis.** From the 10% entry cap a withdrawal of up to half of equity passes the 20% exit gate; a zero payout passes for every IM when `equityOf f s < 2 ^ 64`. | [`vault_hysteresis_headroom`](Percolator/Verify/PromiseVaultLp.lean#L122), [`vault_dust_burn_always_exits`](Percolator/Verify/PromiseVaultLp.lean#L142), [`pv_hysteresis_half_equity_withdrawal_headroom`](Percolator/PercolatorVault.lean#L313) | Compiled (gate kernel) | About `pvRequireExitGate` on a state supplied by hypothesis, not a whole successful `WithdrawVault`. The dust-burn statement requires the non-overflow premise. Headroom is aggregate and first-come. |
| 22 | **Vault takeover authorization.** Only a reduce-only liquidation vault takes over, on its pinned portfolio, and the post-takeover state is at or below the 10% IM entry cap, hence inside the 20% exit-gate inequality for payouts up to half of equity. | [`vault_takeover_authorization`](Percolator/Verify/PromiseVaultLp.lean#L194) | Compiled | Headroom on the post-takeover state only: no executable withdrawal transaction is proved. Victim liquidatability is checked by Core behind the CPI and not restated. |
| 23 | **Queued LP exit game.** Progress: starting from `.idle`, at most `delay + 3` attempts (an already-queued state with timer `wait` needs `wait + 1` when `im = 0`, or `wait + 2` when `im > 0`) and at most the request-time cap, even under realized losses. Value: additionally at least the starting pro-rata cash claim, under no dilution. | Progress rely [`ProgressEnv`](Percolator/Verify/PromiseLpExitGame.lean#L99): [`queued_exit_bounded_under_losses`](Percolator/Verify/PromiseLpExitGame.lean#L284), [`vault_sovereign_exit_bounded_under_losses`](Percolator/Verify/PromiseVaultLp.lean#L254). Value rely [`ValueEnv`](Percolator/Verify/PromiseLpExitGame.lean#L108) = [`Env`](Percolator/Verify/PromiseLpExitGame.lean#L105): [`queued_exit_bounded_and_fair`](Percolator/Verify/PromiseLpExitGame.lean#L272), [`vault_sovereign_exit_game`](Percolator/Verify/PromiseVaultLp.lean#L244), [`ins_delayed_exit_request_cap_fair`](Percolator/Verify/PromiseInsuranceLp.lean#L191) | Model | The `..._under_losses` theorems claim **no payout floor**: a loss can shrink the payout to zero. The floor needs `ValueEnv` (cash per share must not fall). A reducing fill is assumed available in both. |
| 24 | **Six-program global safety.** In the model, any interleaving of the six modules keeps bucket conservation, frozen rules, LP solvency, reward conservation, escrow reserves and oracle bounds; on compiled `MultiProgTxStep` traces, interleavings of all 21 Core opcodes, both matchers, covered non-Core-CPI companion ops, and linked `InsuranceModule` Op 2 preserve `GlobalSafe`, 5-bucket conservation, and Core C13. | [`percolator6_global_safety`](Percolator/Verify/PromiseCrossProgram6.lean#L249), [`percolator6_pairwise_compatible`](Percolator/Verify/PromiseCrossProgram6.lean#L216), [`percolator6_compiled_trace_safe`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L542), [`core_compiled_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L509), [`noncore_compiled_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L525), [`percolator6_multiProg_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L695), [`percolator6_multiProg_preserves_inv`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L702), [`percolator6_multiProg_preserves_c13`](Percolator/Verify/PromiseCrossProgramAudit.lean#L573), [`insuranceWithdrawLinkedCoreCpiPreservesC13AndClaim_proved`](Percolator/Verify/PromiseCrossProgramAudit.lean#L404), witnesses [`percolator6_trace_witness`](Percolator/Verify/PromiseCrossProgram6.lean#L304), [`compiled_6prog_refinement_witness`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L745), [`insurance_linked_multiProg_witness`](Percolator/Verify/Promise6ProgLinkedWitness.lean#L262), [`insuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV_proved`](Percolator/Verify/PromiseCrossProgramAudit.lean#L542) | Model + Compiled | [`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean) instantiates `OpContractAuto` ([`coreOpContract`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L121), per-opcode [`CoreOpSpec`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L71)) from `core_wave_handlers`, `core_dispatch_mktInsStepLaw` and `core_dispatch_mktBufStepLaw` with opcode-indexed `CoreOpStep` ([`core_committed_opStep`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L390), [`core_compiled_refines_opStep`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L476), arbitrary `0 ≤ s.vNav ≤ s.userCash` via `CoreStep.vaultTradePnl`, zero `coreRebalance`, zero `lowerVNav`; `DexStep.realizePnl`/`DexStep.liqFee` use existential bucket-conserving amounts at the Dex-only level while exact fronted-PnL split lives in `AbstractKernelSpecs.realizeFrontedPnl_spec` and liquidation fee-cap coverage relative to existential `maxFee` lives in `AbstractTradeAndLiqSpecs`), discharging [`percolator6_compiled_safety_star`](Percolator/Verify/PromiseCrossProgram6.lean#L266) across `MultiProgTxStep` with **100% pure pre-state [`progAdm`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L569) (ZERO `CoreRely`, ZERO post-state existential decomposition)**: covered non-Core-CPI ops of the 5 `Prog` CPI modules via [`companion_nonCpi_coreRely`](Percolator/Verify/Promise6ProgCompanionCpi.lean#L261) (Insurance 3/4/5/6, Vault 5/6, Reward 0, Governance 0/3/4/5/10, Incentives 1/8, plus empty/invalid) and 2-level linked `InsuranceModule` Op 2 → `Core.dispatch` → SPL v1 via [`LinkedInsWithdrawPre`](Percolator/Verify/Promise6ProgLinkedCpi.lean#L43) ([`linkedInsWithdraw_preserves_inv_and_buckets`](Percolator/Verify/Promise6ProgLinkedCpi.lean#L463)), plus cross-program Core C13 + depositor-claim preservation ([`CrossProgramCustody`](Percolator/Audit/CrossProgramCustody.lean)). Agave's runtime owner check is modeled once via [`AgaveNoCoreCpi`](Percolator/Verify/Promise6ProgRg.lean#L182) / [`agaveOwnerCheck_implies_coreRely`](Percolator/Verify/Promise6ProgRg.lean#L187), dropping `CoreRely` from non-CPI companion arms (`CompiledPercolator6Step.companionNonCpi`). Remaining boundaries: other CPI-invoking and unported companion ops (including Vault Ops 2/3/9 and Insurance Op 1) remain outside `progAdm`, `Percolator6ChainRel` pins `iReserved = 0` because on-chain `InsuranceModule` is a cap-only queue (`c = 0`) and compiled `Core` has no `iReserved` field, and `CompiledPercolator6Step.companion` retains `CoreRely` as a general `CoreRely`-based compatibility path. Also [`percolator6_compiled_safety`](Percolator/Verify/PromiseCrossProgram6.lean#L257) and [`compiled_6prog_trace_preserves_core_inv`](Percolator/Verify/Promise6ProgRg.lean#L293). |
| 25 | **Token-2022 collateral.** Accounting-breaking extensions and `PermanentDelegate` (`ty = 12`) are unconditionally rejected under both `allowFreeze = 0` and `allowFreeze = 1`; the safe KYC configuration (`DefaultAccountState`, `MetadataPointer`, `TokenMetadata`) is accepted; `TransferChecked` commits exact deltas on both 165B base accounts and real 170B `ImmutableOwner` ATAs while preserving TLV bytes `165..size-1`. | [`handleInitDex_rejects_accounting_extensions`](Percolator/Verify/AbstractSimpleSpecs.lean#L3093), [`handleInitDex_rejects_permanentDelegate`](Percolator/Verify/AbstractSimpleSpecs.lean#L3118), [`handleInitDex_accepts_kyc_extension`](Percolator/Verify/AbstractSimpleSpecs.lean#L3138), [`tokenTransferChecked_token2022_commit`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L1205), [`defaultCpiHandler_token2022NoOwnerEscalation`](Percolator/Verify/TypedToken2022Guard.lean#L29) | Compiled | The chain-trace theorem [`token2022_trace_custody`](Percolator/Verify/PromiseToken2022Trace.lean#L314) is conditional on the undischarged `Token2022HandlerPres` (G11) and external `IssuerRule` model. `CpiGuard` (`ty = 11`) and `MemoTransfer` (`ty = 8`) accounts are unsupported and revert safely ([`ata170_cpiguard_and_memotransfer_reverts`](Percolator/Verify/PromiseToken2022Trace.lean#L550)). No liveness while frozen. |

---

## 3. Companion programs

Each companion is a standalone sBPF program. Rows are **Compiled (backward)** handler specs unless noted. The
promise bundles in [`PromiseGovernanceAndIncentives`](Percolator/Verify/PromiseGovernanceAndIncentives.lean) and [`PromiseRewardAndOracles`](Percolator/Verify/PromiseRewardAndOracles.lean) restate these as
literal conjunctions.

| Program | Invariant | Theorem |
|---|---|---|
| `OracleAdapter` | Init pins feed type, program, market and feed id; the crank serves only its pin; staleness capped. | [`oracleAdapter_init_pins_feed_and_market`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L440), [`oracleAdapter_crank_respects_pin_and_auth`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L357), [`oracleAdapter_hybrid_ah_horizon_bounded`](Percolator/Verify/TypedCompanionFixes.lean#L111) |
| `EwmaOracle` | A successful init passed its checks on the pre-state (the statement does not describe the final fields); one bounded step per crank; a crank runs only in the live or settling state, and under the span premise `d.toNat + 376 ≤ 2 ^ 64` its final state byte and settled price are compared with the CPI **output** state `sC` (the state `cpiUpdateOracle` returns), not with the pre-state; settle needs an active market and a fresh feed. Whole-lifecycle terminal monotonicity is **not** proved. | [`ewmaOracle_init_pins_authorities`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L278), [`ewmaOracle_crank_price_clamp_and_horizon`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L218), [`ewmaOracle_terminal_monotonic`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L302), [`ewmaOracle_triggerSettle_requires_active_and_fresh_pyth`](Percolator/Verify/TypedCompanionFixes.lean#L246) |
| `Matcher` | Config needs the authority; fills bounded by request and maximum; price within the configured move of the mark. `Matcher` has **no caller check**. | [`matcher_config_requires_authority`](Percolator/Verify/TypedMatcherSpecs.lean#L28), [`matcher_match_return_header_and_bounds`](Percolator/Verify/TypedMatcherSpecs.lean#L262) |
| `LimitMatcher` | Owner places; fills check the pinned LP portfolio and caller; trigger direction and price sound; owner cancel clears the slot. `CancelAll` needs the owner's signature ([`limitMatcher_cancelAll_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L422)). A top-level transaction leaves accounts of other programs unchanged ([`limitMatcher_exec_foreign_kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L452)). `InitBook` has no other theorem. | [`limitMatcher_place_requires_owner_signer`](Percolator/Verify/AbstractCompanionSuite.lean#L45), [`limitMatcher_trigger_price_sound`](Percolator/Verify/AbstractCompanionSuite.lean#L109), [`limitMatcher_stop_trigger_direction`](Percolator/Verify/AbstractCompanionSuite.lean#L833), [`limitMatcher_oco_cancel_clears_slot`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L34) |
| `OracleAmmMatcher` | A successful init had a signing context, a non-zero LP portfolio key and in-range risk parameters from the parsed accounts and instruction, and its copy fields (magic, LP key, program key) are stated on intermediate states not tied to the final context; quotes bounded (header and fill conclusions only under `SpanValid`, feed parse on existential states); 10% IM entry cap; a successful quote yields an accepted-feed chain, where `AmmFeedAccepted` starts from an existentially quantified state. The program has no config opcode, so there is no reconfiguration promise; the exit request/cancel handlers have no theorem beyond the write footprint. A top-level transaction of any of the four opcodes leaves accounts of other programs unchanged ([`oracleAmm_exec_foreign_kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L694)). | [`oracleAmm_init_pins_lpPfl_and_authorities`](Percolator/Verify/TypedOracleAmmSpecs.lean#L178), [`quoteBody_risk_and_header`](Percolator/Verify/TypedOracleAmmSpecs.lean#L100), [`ammImEntryCap`](Percolator/Verify/TypedOracleAmmSpecs.lean#L88), [`oracleAmm_nonReducing_clamp_exact`](Percolator/Verify/AbstractCompanionSuite.lean#L406) |
| `PercolatorVault` | Authority pins; fresh receipt needs a signer; NAV-bounded deposit and withdraw (stated over untied intermediate states); rows 20 to 23. `CancelWithdraw` needs the receipt owner's signature ([`pvCancel_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L401)). `RequestWithdrawVault` (on a portfolio satisfying `PortfolioReady`) and `CancelWithdrawVault` run on `Query.Update2` with SIMD-0460 read/write bounds ([`requestWithdrawVault_bounded`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L736), [`cancelWithdrawVault_bounded`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L756)) and succeed ([`vault_request_withdraw_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L949), [`vault_cancel_withdraw_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1092), forward). `RequestVaultAmmExit` (Op 7) and `CancelVaultAmmExit` (Op 8) run on `Query` with SIMD-0460 read bounds ([`requestVaultAmmExit_bounded`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1253), [`cancelVaultAmmExit_bounded`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1258)), exact dispatch/error equivalence and CPI handoff ([`vault_request_amm_exit_dispatch`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1377), [`vault_cancel_amm_exit_dispatch`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1403)), and backward 5-account isolation (the AMM context must be `vaultPfl.matcherCtx`) + liquidity-shortfall / zero-armed-shares soundness ([`vault_request_amm_exit_ok_sound`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1391), [`vault_cancel_amm_exit_ok_sound`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1419)). `WithdrawVault` runs on `Query.CpiUpdate2` with SIMD-0460 fixed-account read/write bounds ([`withdrawVault_bounded`](Percolator/Verify/PromiseVaultPayFwd.lean#L101), [`withdrawVault_safe`](Percolator/Verify/PromiseVaultPayFwd.lean#L107), while dynamic trailing-market scans in `withdrawClock` are separately runtime-guarded), certified partial zero-payout local refinement ([`withdrawVault_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7159), via `CpiUpdate2.verify_local` strictly from pre-state `VaultClockReady`), full 7-effect positive-payout partial settlement directly from pre-state [`VaultCoreLedger`](Percolator/Verify/PromiseVaultPayFwd.lean#L1306) + [`VaultClockReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1392) (all-inactive via [`VaultClockReady.of_idle`](Percolator/Verify/PromiseVaultPayFwd.lean#L1440), active-flat `totalIm = 0` with `posPnl ≥ 0` via [`VaultClockReady.of_idle_flat`](Percolator/Verify/PromiseVaultPayFwd.lean#L1426), and open `1 ≤ m ≤ 8` via [`VaultClockReady.of_open`](Percolator/Verify/PromiseVaultPayFwd.lean#L1471) + [`MarketSpotReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1373) + [`pythScaleOk`](Percolator/Oracles/Audit/OracleAdapter.lean#L125) covering general Pyth V2 `-18 ≤ expo ≤ 6` including live r16 `expo = -8` and both unpinned and feed-id-pinned `flags &&& 1 = 1` feeds, `#244`, `#246`) + [`CollatFreshFor`](Percolator/Verify/PromiseVaultPayFwd.lean#L492) (both idle `m = 0` via [`collatFresh_of_idle`](Percolator/Verify/PromiseVaultPayFwd.lean#L1162) and open `0 < m ≤ 8` portfolios via [`collatFresh_of_open`](Percolator/Verify/PromiseVaultPayFwd.lean#L1077) with concrete witness [`collatFresh_open_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L9725)) via [`withdrawVault_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L5772) (instantiated on concrete active-open pinned `expo = -8` non-zero-vault state by [`withdrawVault_cpi_settled_open_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L9926) and active-flat `totalIm = 0`, `posPnl > 0` state by [`withdrawVault_cpi_settled_flat_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L10180)), [`withdrawVault_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L5919), and [`delayed_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L6174), plus full-burn (`burn = receipt.shares`, `#242`, `#246`) receipt closure & reaping (`c'.accts receipt = none`) and exact full rent lamport refund to `owner` for both zero payout ([`withdrawVault_full_zero_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L7418), [`withdrawVault_full_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7529), strictly from pre-state `VaultClockReady`) and positive payout ([`withdrawVault_full_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L8526), [`withdrawVault_full_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L8731), [`delayed_full_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L8771)). `SetVaultMatcher`, `VaultTakeoverLiquidate`, and `SettleMaturedWithdrawVault` have no dedicated handler theorem. | [`percolatorVault_init_pins_authorities`](Percolator/Verify/AbstractCompanionSuite.lean#L450), [`percolatorVault_fresh_receipt_requires_signer`](Percolator/Verify/TypedCompanionFixes.lean#L141), [`percolatorVault_deposit_withdraw_nav_bounds`](Percolator/Verify/AbstractCompanionSuite.lean#L795) |
| `InsuranceModule` | Rows 18 and 19; exact payout; timer gate; market-id binding. The plain promises about `RequestWithdraw`, `CancelWithdraw` and `Forfeit` are in [`InsuranceRequest`](Percolator/Insurance/Audit/InsuranceRequest.lean), [`InsuranceCancel`](Percolator/Insurance/Audit/InsuranceCancel.lean) and [`InsuranceForfeit`](Percolator/Insurance/Audit/InsuranceForfeit.lean). `RequestWithdraw` and `CancelWithdraw` succeed for insurance and buffer pools ([`ins_buf_request_withdraw_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L338), [`ins_buf_cancel_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L214), forward); [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) proves unified 4-effect delayed and instant withdrawal settlement directly from pre-state [`CoreLedger`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L88) accounts, [`cancel_request_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2642) composes the full 4-op `cancel → request → tick → withdraw → close` lifecycle on [`InsExitTrace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2072), and [`reaped_market_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2786) lifts reaped-market `withdraw(0) → close` into both `InsExitTrace` and `LedgerTrace`. | [`compiled_withdraw_exact_payout`](Percolator/Verify/AbstractInsuranceSpecs.lean#L888), [`compiled_withdraw_timer_gate`](Percolator/Verify/AbstractInsuranceSpecs.lean#L883), [`RightMarket`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L83) |
| `RewardModule` | Init pins (`marketId` bound at `InitReward`); `StartEpoch` anti-spoof checks (`quoteVault` length `≥ 165`, `quoteVault.owner == rewAuthPda`, 5 `RewardCfg` pubkeys) and handler-level `handleStartEpoch`/`dispatch`/`entrypoint` zero-CPI drain on re-created/wrong-DEX markets for both `< minBatchQuote` or `= 1` dust (full clear) and `≥ minBatchQuote` (`≠ 1`, capped live epoch with remaining rollover `< totalPot`, strictly below pre-rollover when `pulled = 0`); virtual-bid cap; bid and claim signer/epoch/receipt checks bound to the parsed accounts; payouts fit the pool as pure arithmetic; unsafe Token-2022 mint extensions rejected. | [`rewardModule_init_pins_authorities`](Percolator/Verify/TypedRewardModuleSpecs.lean#L156), [`rewardModule_startEpoch_requires_vault_owner`](Percolator/Verify/TypedRewardModuleSpecs.lean#L770), [`certified_rewardModule_startEpoch_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L37), [`rewardModule_startEpoch_recreated_clears`](Percolator/Verify/TypedRewardModuleSpecs.lean#L833), [`rewardModule_startEpoch_recreated_submin_clears`](Percolator/Verify/TypedRewardModuleSpecs.lean#L886), [`rewardModule_virtBids_rejects_overcap`](Percolator/Verify/TypedCompanionFixes.lean#L154), [`rewardModule_deposit_claim_conserved`](Percolator/Verify/TypedRewardModuleSpecs.lean#L50), [`rewardModule_token2022_rejects_unsafe_extensions`](Percolator/Verify/TypedCompanionFixes.lean#L296) |
| `GovernanceModule` | Lock credits the exact amount; a vote keeps principal and sets lock to `max(oldUnlock, votingEnd)`; unlock is owner-only; the only token CPIs are the escrow transfers (`AllocVoteRecord` also invokes the System program). | [`LockCountsEveryCoin`](Percolator/Governance/Audit/Lock.lean), [`gov_castVote_no_double_vote_and_locks_past_end`](Percolator/Verify/AbstractGovernanceSpecs.lean#L740), [`UnlockPaysTheOwner`](Percolator/Governance/Audit/Lock.lean), [`UnlockWorks`](Percolator/Governance/Audit/Lock.lean), [`gov_no_mint_authority_or_treasury`](Percolator/Verify/AbstractGovernanceSpecs.lean#L954) |
| `IncentivesModule` | Per-pool claim cap; global issuance within the schedule; the only token CPI is the capped mint; governance changes are timelocked and vetoable. | [`incentives_claimEpoch_strictly_bounded`](Percolator/Verify/AbstractIncentivesSpecs.lean#L158), [`incentives_target_indexed_global_issuance`](Percolator/Verify/AbstractIncentivesSpecs.lean#L1385), [`incentives_only_cpi_is_capped_mint`](Percolator/Verify/AbstractIncentivesSpecs.lean#L791), [`incentives_applyGov_rejects_vetoed`](Percolator/Verify/AbstractIncentivesSpecs.lean#L1093) |

Scope notes:

- **Governance exit liveness is Model.** [`gov_vote_then_full_exit`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L89) chains three
  steps on an escrow ledger: a vote [`Voted`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L23), accepted only while `s.slot < votingEnd`
  and leaving the escrow locked; an explicit wait [`AdvanceSlot`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L29) `t u` with
  `u.slot ≥ t.unlockSlot`; then the zero-fee exit game from `u`. What the compiled unlock
  does, and that it always works when the lock is over, is [`UnlockPaysTheOwner`](Percolator/Governance/Audit/Lock.lean) and
  [`UnlockWorks`](Percolator/Governance/Audit/Lock.lean).
  [`gov_staked_voter_exits_after_lock`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L73) says it for the whole stake, with the wait before it. They are
  not linked to this model.
- **Incentives issuance**
  ([`incentives_target_indexed_global_issuance`](Percolator/Verify/AbstractIncentivesSpecs.lean#L1385),
  [`incentives_cumulative_issuance_bounded`](Percolator/Verify/AbstractIncentivesSpecs.lean#L119)) is stated over
  registration and claim histories. [`claim_epoch`](Percolator/Verify/PromiseIncentiveClaim.lean#L185) proves one dispatch and the increase in mint supply under staged SPL checks. A committed supply trace remains open.
- **LimitMatcher OCO.** [`limitMatcher_oco_fill_decrement`](Percolator/Verify/PromiseRewardAndOracles.lean#L166)
  relates the returned fill to the partner’s remaining quantity and proves deactivation on a covering fill.
  [`limitMatcher_oco_fill_cancels_sibling`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L321) only shows that an inactive slot does not fill.
- **OracleAdapter hybrid horizon** ([`oracleAdapter_hybrid_ah_horizon_bounded`](Percolator/Verify/TypedCompanionFixes.lean#L111)) is
  helper-level. It is not linked to Core's `lastOracleSlot` or to wind-down.
- **Vault NAV bounds**
  ([`percolatorVault_deposit_withdraw_nav_bounds`](Percolator/Verify/AbstractCompanionSuite.lean#L795)): the
  NAV-load input state is an untied witness, and it is not mechanized that earlier writes of the handler leave
  the vault portfolio untouched.
- **Reward conservation** ([`rewardModule_deposit_claim_conserved`](Percolator/Verify/TypedRewardModuleSpecs.lean#L50)) combines signature
  checks with pool arithmetic. Bid and claim checks follow the parser and account cursors.
  Conservation concerns the payout formulas. [`paying_claim`](Percolator/Verify/PromiseRewardClaimFwd.lean#L442) proves positive claim dispatch under classic SPL and signer checks. Ledger settlement remains open.
- **Re-created market operational rule.** A re-created market at a closed pubkey must name a fresh `RewardCfg`
  (an existing cfg treats it as non-live due to `marketId` mismatch, so any fees accrued to the old PDA on
  the re-created market cannot be claimed).

---

## 4. Known non-guarantees and proof gaps

Out of scope by nature: oracle honesty, transaction ordering and MEV, market-maker price quality,
fee-recipient fairness, counterparty availability, token value.

Proof gaps, with the same identifiers as [`PROOFS.md` §8](PROOFS.md#8-known-proof-gaps):

- **G1. Discharged.** [`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420) proves
  `WaveHandlers` for every `TypedWorld`, so the compiled whole-trace SPL v1 Core invariants have no open handler
  hypothesis. They remain backward statements with per-step premises (transaction bounds, CPI policy, Token-2022 guard,
  signer policy, vault seed scope) and the `TypedWorld` assumptions of §1. The Token-2022 trace theorems use the
  separate interface `Token2022HandlerPres` instead (G11).
- **G2. `CoreWorld` `RefinesStep` is undischarged; 6-program `Percolator6World` refinement + companion non-CPI footprint & linked `InsuranceModule` Op 2 `CoreRely` discharge + cross-program C13 audit promise are proved (`#220` Stage 1 & Stage 2 / `#176` M10).** Compiled `Core.dispatch` is not shown to refine `CoreWorld`, so model promises in
  rows 1 to 6, 16, 20 and 23 still do not transfer to compiled code. For row 24 (`#176` / `#206` row A / `#220` Stage 1 & Stage 2),
  [`percolator6_compiled_trace_safe`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L542),
  [`percolator6_multiProg_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L695),
  [`percolator6_multiProg_preserves_inv`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L702) and
  [`percolator6_multiProg_preserves_c13`](Percolator/Verify/PromiseCrossProgramAudit.lean#L573) discharge
  6-program trace refinement via `OpContractAuto` with **100% pure pre-state [`progAdm`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L569)
  (ZERO `CoreRely`, ZERO post-state existential decomposition; the only call from another program into Core that it
  admits is `InsuranceModule` Op 2)**: covered non-Core-CPI ops of the 5 `Prog` CPI modules
  via [`companion_nonCpi_coreRely`](Percolator/Verify/Promise6ProgCompanionCpi.lean#L261) (Insurance 3/4/5/6, Vault 5/6,
  Reward 0, Governance 0/3/4/5/10, Incentives 1/8, plus empty/invalid); 2-level linked `InsuranceModule`
  Op 2 → `Core.dispatch` → SPL v1 via purely pre-state
  [`LinkedInsWithdrawPre`](Percolator/Verify/Promise6ProgLinkedCpi.lean#L43)
  ([`linkedInsWithdraw_preserves_inv_and_buckets`](Percolator/Verify/Promise6ProgLinkedCpi.lean#L463), concrete
  `MultiProgTxStep` witness [`insurance_linked_multiProg_witness`](Percolator/Verify/Promise6ProgLinkedWitness.lean#L262));
  Agave's owner check modeled once via [`AgaveNoCoreCpi`](Percolator/Verify/Promise6ProgRg.lean#L182) /
  [`agaveOwnerCheck_implies_coreRely`](Percolator/Verify/Promise6ProgRg.lean#L187) (dropping `CoreRely` from non-CPI
  `CompiledPercolator6Step.companionNonCpi` arms); all 21 Core opcodes via per-opcode
  [`CoreOpSpec`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L71) and opcode-indexed
  [`CoreOpStep`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L203), arbitrary `0 ≤ s.vNav ≤ s.userCash`
  via `CoreStep.vaultTradePnl` (zero `coreRebalance`, zero `lowerVNav`), and cross-program Core C13 + depositor-claim
  preservation over compiled `InsuranceModule.dispatch → Core.dispatch → SPL v1`
  ([`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim`](Percolator/Audit/CrossProgramCustody.lean#L137),
  [`insuranceWithdrawLinkedCoreCpiPreservesC13AndClaim_proved`](Percolator/Verify/PromiseCrossProgramAudit.lean#L404),
  concrete numerical witness [`insuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV_proved`](Percolator/Verify/PromiseCrossProgramAudit.lean#L542)).
  (Other CPI-invoking companion ops remain outside `progAdm`, `OracleAdapter`/`EwmaOracle` remain outside `Prog`,
  `Percolator6ChainRel` keeps `iReserved = 0` matching on-chain `InsuranceModule`'s cap-only queue `c = 0`, and
  `CompiledPercolator6Step.companion` retains `CoreRely` for backwards compatibility). Otherwise `#176` gives a linked Core CPI run/frame
  ([`linked_core_cpi_run`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L76),
  [`linked_core_cpi_frame`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L197); [`linked_core_cash`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L291)
  proves the proposed cash changes given valid layout and nested token policy.
  For a writable Core-owned market, [`linked_core_cash_writeback`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L448)
  and [`CashEffect.commit`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L485) carry them to a live
  committed account under the caller market frame, owner and length conditions).
  For a positive insurance or buffer withdrawal [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) discharges all marshalled Core and classic SPL checks directly from pre-state [`CoreLedger`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L88) accounts (no `CoreRely` or `DebitInputs`) and commits share burns, market/DEX debits, vault/dest SPL updates, `LedgerFunds`, and third-party `Contract.Protects`, subject to the registry and caller checks in [§7.5](PROOFS.md#75-delayed-exit-forward-files-four-files-200-g3). Other results include
  write footprints for `LimitMatcher` and `OracleAmmMatcher`
  ([`limitMatcher_dispatch_foot`](Percolator/Verify/PromiseCompanionFootprints.lean#L435),
  [`oracleAmm_dispatch_foot`](Percolator/Verify/PromiseCompanionFootprints.lean#L677)), the raw CPI wall
  (`LeanSVM.Verify.TxCpiWallAuto.cpi_wall`; covered non-Core-CPI ops of the five CPI-bearing `Prog` modules
  discharge `CoreRely` via `Promise6ProgCompanionCpi`, while remaining companion ops stay outside `progAdm`), and the underlying Core-invariant traces
  ([`compiled_6prog_trace_preserves_core_inv`](Percolator/Verify/Promise6ProgRg.lean#L293),
  [`compiled_6prog_trace_vault_custody`](Percolator/Verify/Promise6ProgRg.lean#L300)), which exclude any CPI running
  `Core.dispatch` that mutates Core data.
- **G3. No general forward-existence theorems on compiled code** for withdrawal with an open leg, opening trades,
  liquidation, the wind-down sequence or paying LP exits. Liveness is proved on models. Thirteen narrowly scoped single
  transactions have a compiled forward theorem: Core `StartWindDown`
  ([`op14_startWindDown_constructive`](Percolator/Verify/RefineWindDown.lean#L111)), `ResolveMarket` with
  `totalPosPnl ≠ 0` ([`op16_resolveMarket_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L416)),
  `CloseAccount` ([`op19_closeAccount_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L54)), `RefreshLeg`
  in its one-byte form ([`op10_refreshLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L541)),
  `ClearDeadLeg` on a side with zero open interest
  ([`op13_clearDeadLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L471)), `ClaimResolved` with
  `posPnl < totalPosPnl` ([`op17_claimResolved_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L608)), a
  `WithdrawCollateral` from a portfolio with no active leg on classic SPL Token
  ([`op7_flat_withdraw_exists`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L607)), the Core mode-1 `Trade` that
  reduces both settled legs on unreduced sides, partially or in full, with the off-mark payer closing in full
  ([`core_dispatch_bilateral_reduce_close_exists`](Percolator/Verify/PromiseCoreTradeFwd.lean#L403)), Governance
  `UnlockVoteCoins` ([`UnlockWorks`](Percolator/Governance/Audit/Lock.lean),
  [`gov_unlock_step`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L40)), InsuranceModule
  `RequestWithdraw` and `CancelWithdraw` for insurance and buffer pools
  ([`ins_buf_request_withdraw_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L338),
  [`ins_buf_cancel_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L214); see the conditional dispatch result below), and PercolatorVault `RequestWithdrawVault` and `CancelWithdrawVault`
  ([`vault_request_withdraw_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L949),
  [`vault_cancel_withdraw_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1092); cancel needs a request
  that is not held in the armed snapshot, #378).
  [`withdrawVault_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L5772), [`withdrawVault_full_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L8526), [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483),
  [`claim_epoch`](Percolator/Verify/PromiseIncentiveClaim.lean#L185) and [`paying_claim`](Percolator/Verify/PromiseRewardClaimFwd.lean#L442) cover the additional paths.
  Four further proofs cover conditional handler execution. Insurance and buffer withdrawals prove unified 4-effect settlement (share burns, market/DEX debits, vault/dest classic SPL updates, `LedgerFunds`, and third-party `Protects`) under the linked Core, account, PDA and token checks in §6.9 of PROOFS.md. For vault withdrawals, [`withdrawVault_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L5772), [`withdrawVault_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L5919), and [`delayed_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L6174) prove full 7-effect positive-payout partial settlement (vault/receipt debits, Core DEX `totalCapital`/`vaultBalance` and `vaultPfl.capital` debits, DEX-vault SPL debit, owner-tied recipient SPL credit in `UInt64` and `Nat`, `LedgerFunds`, and third-party `Protects`, plus pinned-ELF lift) directly from pre-state [`VaultCoreLedger`](Percolator/Verify/PromiseVaultPayFwd.lean#L1306) + [`VaultClockReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1392) (covering all-inactive portfolios via [`VaultClockReady.of_idle`](Percolator/Verify/PromiseVaultPayFwd.lean#L1440), active-flat `totalIm = 0` legs with `posPnl ≥ 0` via [`VaultClockReady.of_idle_flat`](Percolator/Verify/PromiseVaultPayFwd.lean#L1426), and open `1 ≤ m ≤ 8` portfolios via [`VaultClockReady.of_open`](Percolator/Verify/PromiseVaultPayFwd.lean#L1471) + [`MarketSpotReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1373) + [`pythScaleOk`](Percolator/Oracles/Audit/OracleAdapter.lean#L125) for general Pyth V2 `-18 ≤ expo ≤ 6` including `expo = -8` and both unpinned and pinned `flags &&& 1 = 1` feeds, with concrete non-vacuity witnesses [`withdrawVault_cpi_settled_open_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L9926) and [`withdrawVault_cpi_settled_flat_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L10180), `#244`, `#246`) + [`CollatFreshFor`](Percolator/Verify/PromiseVaultPayFwd.lean#L492) facts (both idle `m = 0` via [`collatFresh_of_idle`](Percolator/Verify/PromiseVaultPayFwd.lean#L1162) and open `0 < m ≤ 8` portfolios via [`collatFresh_of_open`](Percolator/Verify/PromiseVaultPayFwd.lean#L1077) with concrete witness [`collatFresh_open_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L9725), with zero `Admitted`/`CalleeFunds`/`ExitGate`/`VaultClockWitness`/`CoreRely` premises), and for full-burn exits (`burn = receipt.shares`, `#242`, `#246`), [`withdrawVault_full_zero_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L7418) / [`withdrawVault_full_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7529) (zero payout, also strictly from pre-state `VaultClockReady`) and [`withdrawVault_full_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L8526) / [`withdrawVault_full_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L8731) / [`delayed_full_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L8771) (positive payout) prove receipt closure & reaping (`c'.accts receipt = none`) and exact full rent lamport refund to `owner`. `ClaimEpoch` and `ClaimQuote` require signed mint and transfer checks respectively. The claim proofs stop before ledger commit.
  For insurance and buffer exits, [`delayed_settlement_of_ledger`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1909) derives the pending shares,
  price cap and unlock check from the committed request after the delay without assuming `I + F < 2^64` (`#238`, [`nav_ok_overflow_saturates`](Percolator/Verify/InsuranceContract.lean#L342)), taking only pre-state ledger accounts and no `DebitInputs` or `CoreRely` premise. For Op 2 (`Withdraw`) on `Query.CpiUpdate2`, [`withdraw_bounded`](Percolator/Verify/InsuranceContract.lean#L637) / [`unguardedWithdraw_not_bounded`](Percolator/Verify/InsuranceContract.lean#L801) enforce SIMD-0460 read bounds (`#235`), [`WithdrawBase`](Percolator/Verify/InsuranceContract.lean#L1014) / [`WithdrawEnabled`](Percolator/Verify/InsuranceContract.lean#L1041) / [`withdraw_enabled`](Percolator/Verify/InsuranceContract.lean#L1305) / [`withdraw_eval_ok_iff`](Percolator/Verify/InsuranceContract.lean#L1262) / [`withdraw_payout_instant`](Percolator/Verify/InsuranceContract.lean#L987) characterize enabledness for both instant (`delay = 0`) and delayed (`delay > 0`) pools, [`coreDebitContract`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1001) / [`coreDebitContract_enabled_iff_splTransfer`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1034) / [`linked_core_debit_realizes_contract`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1249) realize Core Op 9 (`WithdrawInsurance`) and Op 25 (`WithdrawBuffer`) as a `#232` `Contract` via `Core.dispatch` and `Contract.splTokenTransferV1_ok_iff_splTransfer`, [`withdraw_reaped_zero`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L622) / [`withdraw_zero_refines`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L670) / [`withdraw_zero_enabled_iff`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L681) / [`withdraw_zero_ledger`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L688) / [`withdraw_zero_checked`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L731) / [`reaped_market_burn_and_close`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L780) prove forward zero-payout refinement, tx-level enabledness iff, `LedgerFunds` preservation, pinned-ELF transfer (given `CheckedArtifact` and `CheckedCursorRuntimeObligations`), and composed burn-to-zero + `CloseReceipt` rent reclaim on reaped markets and zero-payout instant pools (`#234`), and for positive-payout, unified, and multi-tx lifecycle withdrawals (classic SPL) [`Distinct10`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L155) / [`withdraw_cpi_validates`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1351) / [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) / [`instant_withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1679) / [`withdraw_cpi_checked`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1726) / [`withdraw_checked_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1761) / [`InsExitStep`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2010) / [`InsExitStep.toLedgerTrace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2303) / [`cancel_request_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2642) / [`reaped_market_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2786) instantiate `Query.CpiUpdate2.verify_cpi` from pre-state ledger facts alone (no `CoreRely`, deriving `core ≠ splTokenProgId` from `Registered.token`) with unified 4-effect delayed and instant-pool settlement (including exact `Nat` destination credit), `LedgerFunds` preservation, third-party `Contract.Protects`, `HandlerCertified` ELF transfer (given `CheckedArtifact` and `CheckedCursorRuntimeObligations`), and composed `cancel → request → tick → withdraw → close` and `withdraw(0) → close` traces. The other forward results are helper kernels, CPI stages and concrete fixtures ([`PROOFS.md`
  §4.6](PROOFS.md#46-the-forward-existence-results-that-remain)).
- **G4.** [`vault_request_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L891)
  and [`vault_cancel_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L917)
  refine the queue projection (cancel assumes a request not held in the armed snapshot, #378). Share issuance and paid withdrawal remain open. The LP exit game assumes a reducing fill. Its payout
  floor additionally needs the no-dilution rely `ValueEnv`.
- **G5. Discharged on compiled Core dispatches.**
  [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218) and
  [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L221) prove `MktInsStepLaw` and full
  `MktBufStepLaw` for all 21 Core opcodes (`#206` / `#220`), while
  [`ins_lp_share_conservation_unconditional_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L292) and
  [`buf_lp_share_conservation_noBadDebt_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L421) prove compiled
  insurance and non-bad-debt buffer LP share conservation with no `MktInsStepLaw` / `MktBufStepLaw` hypothesis.
  `CompiledCoreBufStep` (`core_buf_trace_preserves`) derives `w.Inv` along multi-tx Core segments from entry `w.Inv c0`
  (retaining per-step `w.Inv c` on `CompiledInsStep`), alongside `isLiveMktAcct`, `insuranceAuth = poolKey` /
  `bufferAuth = poolKey`, `poolKey ≠ 0`, `poolKey ∉ signers`, `HandlerPres` bounds, and `noBadDebt` (`cumBadDebtPaid`
  invariance) on Core buffer steps. The `InsuranceModule` deposit and withdraw steps in both traces still assume how
  Core's calls change the market's cash. This is not proved for the real Core for every memory layout (row 18).
- **G6.** No concrete `CheckedArtifact` or replay certificate for any Percolator ELF (nor source, input or runtime
  obligations); [`certified_core_trace_preserves_globalInv`](Percolator/Verify/PromiseCertifiedForward.lean#L348) and
  [`certified_core_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCertifiedForward.lean#L356) remove
  `WaveHandlers` on certified Core traces under these assumed artifact obligations.
- **G7.** Proved for successful `tryFillOrderSlot` under the book, stack, quote and active partner premises.
- **G8.** Proved for successful Core dispatch under serialized transaction bounds.
- **G9.** Deployed-byte identity and upgrade-authority freeze are operational checks.
- **G10.** `CoreWorld` abstracts prices, funding and PnL and models pools globally.
- **G11.** `Token2022HandlerPres` is undischarged (`#180`), so the Token-2022 trace theorems are conditional.

**Compiled backward facts added for `#200`** (premises in
[`PROOFS.md` §6.3](PROOFS.md#63-compiled-backward-safety-and-forward-cranks-two-files-200) and
[§7.4](PROOFS.md#74-compiled-200--176-files-ten-files)): netted-trade opening margin (which since `#342` may count pending sibling gains) at the post-state
([`handleTrade_bothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L148), layout assumed; about the old text
`handleTrade`, carried to the deployed `handleTradeDsl` by
[`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) for serialized transactions within
`AgaveTxBounds`), refusal of a second
liquidation on a leg that is assumed `SettledHealthy`
([`handleLiquidate_partial_second_errors_of_post`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L696)), exact
resolved payout with the claimed leg's `posPnl = 0` and `resolvedPayout = 0` at `post` (`#202`,
[`handleClaimResolved_exact_payout`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L858)), insurance
and buffer `minPayout` ([`handleWithdrawK_minPayout_enforced`](Percolator/Verify/PromiseCompBackwardSafety.lean#L30)),
the vault payout bound
([`handleWithdrawVault_payout_le_spot_equity`](Percolator/Verify/PromiseCompBackwardSafety.lean#L160)) and owner
signatures on vault deposit, withdraw and cancel
([`pvDeposit_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L378),
[`pvWithdraw_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L360),
[`pvCancel_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L401)). The forward certified-ELF
lifts ([`certified_handler_forward`](Percolator/Verify/PromiseCertifiedForward.lean#L114)) start from a handler success
and are conditional on G6, as are the `WaveHandlers`-free certified Core traces
([`certified_core_trace_preserves_globalInv`](Percolator/Verify/PromiseCertifiedForward.lean#L348),
[`certified_core_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCertifiedForward.lean#L356)).

**Core write frames (21 of 21 opcodes; `#139`, `#178` / `#182`;
[`PROOFS.md` §6.4](PROOFS.md#64-core-write-footprints-oracle-field-frame-and-buffer-provenance-two-files-plus-wavehandlers-139-178--182)).**
Derived directly from `WaveHandlers` (`core_handler_kept`), a successful `Core.dispatch` on a serialized transaction
leaves every existing `Market` still a `Market` (`IsMktAcct`) — retirement is ruled out on all 20 opcodes other than
`CloseAccount` (`ix[0] = 19`) — keeping the four oracle fields
unless the opcode is `UpdateOracle`, `Liquidate` in both modes included
([`core_dispatch_oracle_field_frame_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1482)), keeping
`cumBadDebtPaid` unless it is `ClearDeadLeg` or a mode-0 `Liquidate` (`ix[1] ≠ 1`)
([`core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1495))
and keeping `buffer` unless it is `ClearDeadLeg`, `ResolveMarket`, `ClaimResolved`, `DepositBuffer`,
`WithdrawBuffer` or a mode-0 `Liquidate`
([`core_dispatch_nonbankrupt_preserves_buffer_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1507));
mode-1 `Liquidate` (takeover) is covered in all three. They assume the `HandlerPres` premises with `TxVaultScope`
(`AgaveTxBounds`, `w.Inv c`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`, `ExtendedSignerOk`, `w.TxVaultScope`).

**Insurance specs on a serialized transaction (`#201`).** On `serializeTxWithCpi`, the insurance and buffer pool
`Deposit` and `Withdraw` specs take no `accCallerWritable` premise
([`tx_insDeposit_refines_gen`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L103),
[`tx_withdraw_mktCallerWritable`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L248), the latter whenever the
payout is positive). The handler's own `isWritable mkt` checks
([deposit](Percolator/Insurance/Impl/DepositDsl.lean#L120), [withdraw](Percolator/Insurance/Impl/InsuranceDsl.lean#L113)) give it. Layouts and
Core CPI contracts stay hypotheses. The bare-`SvmState` specs of `Withdraw` keep the premise because of caller-slot
aliasing; `Deposit` has no bare-state spec any more
([what that removed](PROOFS.md#deposit-statements-that-were-removed)).

**Companion handlers with no backward spec theorem:** `PercolatorVault.SetVaultMatcher`, `RequestWithdrawVault`
(forward theorem only), `SettleMaturedWithdrawVault`, `RequestVaultAmmExit`, `CancelVaultAmmExit`;
`RewardModule.SettleEpoch` (`StartEpoch` has backward `RewardCfg`-binding and `quoteVault` length/owner checks plus a forward mismatched-market handler theorem, without a full-handler live-CPI pull spec); `LimitMatcher.InitBook` (beyond the
write footprint); `OracleAmmMatcher.RequestAmmExit`, `CancelAmmExit` (beyond the write footprint);
`IncentivesModule.InitWithGenesisTargets`. `PercolatorVault.CancelWithdrawVault` has an owner-signature theorem and
a forward theorem, `LimitMatcher.CancelAll` an owner-signature theorem only.

**Undischarged per-handler hypotheses:** `HandlerInsDeposit` and `HandlerKRate` in
[`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean). The chain theorems that name them are conditional.

Also not proved, as before the reduction: whole-trace market PnL solvency, full payout at any refreshed snapshot,
chain-wide no-saturation without raw-basis and keeper-rate hypotheses
([`typedChainTrace_noSatLoss_discharge`](Percolator/Verify/TypedChainComposition.lean#L829) is conditional), and general
unwind progress without supplied liquidity.

**Partial-ADL dust legs.** A liquidation that leaves the market active can leave a sub-lot opposite leg whose
close cap is zero while it still carries one effective unit. It is closed at wind-down or by a size change
([`dust_leg_witness`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L269)).

**SIMD-0460 strict `data_len` read safety (`#235`).** [`Simd0460DslSafety`](Percolator/Verify/Simd0460DslSafety.lean)
and [`Simd0460Safety`](Percolator/Verify/Simd0460Safety.lean) wire `LeanSVM.Verify.Simd0460` and `Simd0460Bridge` across
three layers: (1) direct `VerifiedHandlerEv` SDK `simd0460_read_safe` + `strictDataReadSafe_of_strictQuery` for 7 Core
`VerifiedHandlerEv` handlers (Ops 0/4/5/14/22) and Governance Op 5, plus specialized `StrictQuery` proofs for Core Op 2
(`createMarketValidateHandler` under `ix.size < 2 ^ 64` and `createMarketInitHandler` under `81 ≤ ix.size` and exact
post-validation `Dex.size`, completing all 9/9 Core `VerifiedHandlerEv` handlers); (2) direct
`Query.Bounded` growth-reserve poisoning invariance over `serializeTx`
([`growthReserve_poison_invariant`](Percolator/Verify/Simd0460Safety.lean#L63)) for Core Ops 6/7/8/9/16/17/19/21/24/25,
Governance Op 10, Insurance Ops 2/3/4 (`Withdraw`, `CloseReceipt`, `RequestWithdraw`), and PercolatorVault Ops 3/5/6
(`WithdrawVault`, `RequestWithdrawVault`, `CancelWithdrawVault`); and (3) standalone `Simd0460.StrictM` guard-pattern
models mirroring each `#235` site's exact `dataLen` check and read offset/width
([`core_op19_closeAccount_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L423),
[`vault_op3_withdraw_vaultPfl_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L479),
[`vault_op4_takeover_feeTok_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L492),
[`vault_op9_settleMatured_dex_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L507),
[`vault_op9_settleMatured_vaultPfl_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L521),
[`reward_op2_submitBid_targetEscrow_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L535),
[`insurance_pool_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L549)) plus concrete 7B distinguishing
witness [`simd0460_unguarded_faults_guarded_safe`](Percolator/Verify/Simd0460Safety.lean#L589).

Tests are execution evidence, not theorems. `svm-runner/src/boring_tests.rs` holds 106 `#[test]` functions
(counted from source, not re-run for this document), and `scripts/build-and-test.sh` runs the LiteSVM suites.
