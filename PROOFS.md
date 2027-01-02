# `percolator-lean` Verification & TCB Reference

This is the canonical map of the proof stack in this checkout: what each file proves, about which object
(compiled Lean handler, abstract model, or certified ELF), under which hypotheses, and what is **not** proved.
The user-facing summary is [`README.md`](README.md), the threat model is [`INVARIANTS.md`](INVARIANTS.md), the
Core audit guide is [`AUDIT_CORE.md`](AUDIT_CORE.md) and the wire reference is
[`ARCHITECTURE.md`](ARCHITECTURE.md).

**Research software. No independent production audit is claimed.**

## 1. How to read a theorem name here

Every statement in this repository is one of five kinds. The kind decides how much a reader may conclude.

| Kind | Object it talks about | What it lets you conclude |
|---|---|---|
| **Compiled (backward)** | A Lean handler or kernel run on `SvmState`: `handler input s = .ok () t → …` | A transaction that **succeeded** passed the listed guards and made the listed writes. It does not say a transaction succeeds. |
| **Compiled (forward)** | Same object, `premises → handler … = .ok …` | The run succeeds from the stated premises. Only a few of these remain (§4.6). |
| **Model** | A small `Nat`/`Int` state machine written for auditing (`CoreWorld`, `Percolator6World`, `Lp`, `Trader`, …) | A property of the model. It transfers to compiled code only through a refinement that is proved or assumed separately. |
| **Conditional bridge** | A theorem with a named hypothesis (`RefinesStep`, `CoreRely`, `CheckedArtifact`, …) | The conclusion, **if** somebody supplies the hypothesis. Section 8 lists which hypotheses nobody supplies yet. |
| **Witness** | A closed concrete instance | The statement family is inhabited. It is one case, not a general result. |

"Compiled" means the Lean program executed in the pinned `lean-svm` runtime model. It is not a claim about
deployed bytes. Section 5 covers the ELF boundary.

## 2. Measured scale

Measured with `wc -l` over the listed files around commit `accb07b0`. Later changes are not counted in this table.

| Quantity | Value | How measured |
|---|---:|---|
| Implementation (`Percolator/` outside `Verify/`) | `13,114` LOC, `18` files | `wc -l` |
| Verification stack (`Percolator/Verify/`) | `42,762` LOC, `101` files | `wc -l Percolator/Verify/*.lean` |
| Legacy byte-tower stack it replaces | `417,123` LOC, `1,970` files | `git grep -c ''` on the historical baseline commit `3cd058ee` |
| Reduction | `9.8x` fewer proof lines | `417,123 / 42,762` |
| File accounting | `1,970 − 1,926 = 44` baseline file names kept, `+ 51` new `Promise*` files, `+ 3` new `Abstract*` files (`AbstractGovernanceSpecs`, `AbstractGovernanceSpecsCore`, `AbstractInsuranceSpecsTrace`) plus `TypedVaultCpiForward`, `RefineWindDown` and `InsuranceContract` for `101` files | `git ls-tree 3cd058ee Percolator/Verify/` against `ls Percolator/Verify/` |
| Proof lines per implementation line | `3.26` | `42,762 / 13,114` |
| Theorems audited by `TypedHygieneCheck` | `10,444` | verified on this tree (`lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck`, 769/769 jobs) |
| ... under `Percolator.Verify.` | `9,912` | same |
| ... under `Percolator.Core.Kernels.Specs.` | `532` | same |
| Allowed axioms | `propext`, `Classical.choice`, `Quot.sound` | same audit |
| Lean toolchain | `leanprover/lean4:v4.36.0` | [`lean-toolchain`](lean-toolchain) |

The line counts are measured on this working tree. The three theorem counts and the axiom result come from
`lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck` (769/769 jobs) on this tree.
The pinned compiler and runtime model is **`lean-svm` revision `b235c69b3359414ac408eecc217d630ed10cfce1`**
([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)).

**The reduction removed proofs, not only lines.** The legacy stack contained constructive byte-level traces
and forward-existence witnesses on compiled code. Most of them are gone and are not re-proved in the new stack.
Section 8 lists the remaining gaps. The current stack shares one custody invariant across token
programs and derives the Core market field proofs from the 21 handler proofs. Core dispatch uses one
list of live operations. Lean checks that folding over it gives the actual dispatcher after parsing.
The vault queue uses the same account footprint for request and cancellation. Both results include
the committed receipt, a compiled program step and the corresponding change in pending shares.

For the proof boundary, follow the statement of each theorem. The table counts include documentation,
imports and the audit driver. They measure review size, not the strength of the guarantees.

## 3. The four-layer architecture

`101` files in `Percolator/Verify/`: four layers (`99` files, `42,561` LOC) plus the hygiene driver
[`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) (`200` LOC, importing the proof index and the SDK audit) and
its one-line alias [`HygieneCheck`](Percolator/Verify/HygieneCheck.lean) (`201` LOC together).

| Layer | Files | LOC | Contents | Kind |
|---|---:|---:|---|---|
| **0. Compiled handler & kernel specs** | `34` | `18,979` | Specs of the Lean handlers and kernels of Core and the ten companions, plus the generic frameworks | Compiled (backward), a few forward, generic lemmas |
| **1. Certified ELF bridges** | `14` | `1,410` | One leaf per `--certify` ELF target, the index and non-vacuity witnesses | Conditional bridge |
| **2. Core user promises** | `28` | `13,371` | `CoreWorld` model promises, compiled Core summaries, compiled backward safety (`#200`), two write-frame files (`#139`, `#178` / `#182`), forward existence of Core Ops 7, 10, 13, 14, 16, 17, 19 and of the mode-1 reduce-only `Trade` (`#199`), the eight files that prove `WaveHandlers` (`#200` G1) and the 21-opcode field frames (`#139`, `#178` / `#182`), and `MktInsStepLaw` / `MktBufStepLaw` across all 21 opcodes (`#206` row E / G5, `#220`) | Model, conditional bridge, compiled (backward and forward), witness |
| **3. Companion & 6-program promises** | `25` | `10,461` | LP exit games, companion promise bundles, `Percolator6World`, the compiled `#200` / `#176` / `#206` / `#220` Stage 1 files (backward safety, footprints, the eight-program rely-guarantee assembly, the compiled 6-program `OpContractAuto` per-opcode refinement with zero `coreRebalance`, exit queues, certified Core traces), and the `#201` serialized-transaction insurance file | Model, compiled (backward and forward), conditional bridge, witness |

The ten cursor-based companions declare their opcode tables locally. The SDK's
[`checked_dispatch`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CheckedDispatch.lean#L403) checks the dispatch equation and specializes the
replay theorem to each pinned size and digest. Eight tables use an upper bound for rejection.
The two oracle adapters retain their explicit checks for unsupported opcodes.

The [build](scripts/build-and-test.sh) runs the [dispatch audit](scripts/DispatchStatements.lean).
To run it separately after building Percolator, use `lake env lean scripts/DispatchStatements.lean`.
It prints both the declared and expanded types for the 28 generated statements below, nine
Core certificate theorems and five Core routing theorems. The expansion shows each opcode
table, ELF size and SHA-256 digest. The audit also prints Core's dispatcher with numeric
opcodes and checks the declaration counts.

| Theorem type | Count | What the theorem proves |
| --- | ---: | --- |
| `Dispatches` | 10 | Given the opcode in the input, the dispatcher runs exactly the handler selected by the local table or its fallback. |
| `CursorReplayChainCommit` | 10 | Given a full cursor replay certificate, matching size and digest, source correspondence and runtime obligations, the checked execution agrees with the source commit. The theorem does not construct the certificate. |
| `RejectsFrom` | 8 | Given a checked artifact and runtime obligations, an opcode at or above the threshold returns the specified nonzero error and leaves the state unchanged. |

The pinned SDK no longer ships the comparison between the legacy whole-private host guarantee
and the dirty-set guarantee. Do not treat either one as implying the other here. The artifact
pins alone do not establish whole-private output separation for any program.

The module graph is acyclic. The following cross-layer dependencies merit attention.
(1) the `#201` bridge [`AbstractInsuranceSpecsTrace`](Percolator/Verify/AbstractInsuranceSpecsTrace.lean) imports
[`PromiseInsuranceTxSpecs`](Percolator/Verify/PromiseInsuranceTxSpecs.lean) so `CombinedInsStep` discharges
`accCallerWritable` from serialized transactions;
(2) Layer 1 [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) imports Layer 2
[`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) so its certified Core step theorems
supply `core_wave_handlers` directly with no `WaveHandlers` premise (`#219` Cut 2). The single entry point
for an auditor is [`PromiseMasterIndex`](Percolator/Verify/PromiseMasterIndex.lean), which imports every promise file and proves
[`master_promise_layers_inhabited`](Percolator/Verify/PromiseMasterIndex.lean#L84) (three of the model layers are
inhabited at once).

### 3.1 Layer 0 file list (`34` files)

| Group | Files | LOC | Subject |
|---|---:|---:|---|
| `AbstractKernelSpecs*` | `4` | `3,686` | Core kernels: settle, firewall, realize, sync, margin math, leg loops |
| [`AbstractSimpleSpecs`](Percolator/Verify/AbstractSimpleSpecs.lean) | `1` | `1,101` | Core Ops 0, 2, 4, 5, 14, 16, 19, 22 |
| `AbstractVaultSpecs*` | `2` | `1,101` | Core Ops 6, 7, 8, 9, 21, 24, 25 |
| [`AbstractTradeAndLiqSpecs`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean) | `1` | `856` | Core Ops 10, 11, 12, 13, 17, 23, and the netted-trade (mode 4) kit |
| `AbstractToken2022VaultCpi*` | `2` | `1,184` | Token-2022 `TransferChecked` commit and frames |
| [`AbstractCompanionSuite`](Percolator/Verify/AbstractCompanionSuite.lean) | `1` | `853` | Vault, LimitMatcher, OracleAmm handler checks |
| `AbstractGovernanceSpecs*` | `2` | `1,003` | GovernanceModule |
| `AbstractInsuranceSpecs*` | `3` | `1,848` | InsuranceModule |
| [`AbstractIncentivesSpecs`](Percolator/Verify/AbstractIncentivesSpecs.lean) | `1` | `1,465` | IncentivesModule |
| [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean) | `1` | `843` | `TypedWorld`, `WaveHandlers`, chain theorems over `WaveHandlers` |
| [`TypedRewardModuleSpecs`](Percolator/Verify/TypedRewardModuleSpecs.lean) | `1` | `899` | RewardModule |
| [`TypedToken2022Guard`](Percolator/Verify/TypedToken2022Guard.lean) | `1` | `444` | Token-2022 CPI guards |
| [`TypedEwmaAndOcoSpecs`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean) | `1` | `431` | EwmaOracle, LimitMatcher OCO |
| [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean) | `1` | `344` | Companion regression fixes |
| [`TypedMatcherSpecs`](Percolator/Verify/TypedMatcherSpecs.lean) | `1` | `335` | Matcher |
| [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean) | `1` | `299` | Oracle-censorship window arithmetic |
| [`AbstractWorld`](Percolator/Verify/AbstractWorld.lean) | `1` | `314` | `AbstractWorld`, `AbsRel`, `RefinesStep`, `Stutter`, `sim_lifts_inv_stutter` |
| [`TypedOracleAmmSpecs`](Percolator/Verify/TypedOracleAmmSpecs.lean) | `1` | `297` | OracleAmmMatcher |
| [`AbstractExitGame`](Percolator/Verify/AbstractExitGame.lean) | `1` | `244` | Generic `Game` / `Contract` / `ValueContract` |
| [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) | `1` | `227` | ADL arithmetic model |
| [`TypedOracleAdapterSpecs`](Percolator/Verify/TypedOracleAdapterSpecs.lean) | `1` | `218` | OracleAdapter and Core Op 4 clamp |
| [`AbstractRelyGuarantee`](Percolator/Verify/AbstractRelyGuarantee.lean) | `1` | `195` | Generic `RGModule` composition |
| [`PureTradeCore`](Percolator/Verify/PureTradeCore.lean) | `1` | `123` | Pure trade-core definitions |
| [`TypedVaultCpiForward`](Percolator/Verify/TypedVaultCpiForward.lean) | `1` | `242` | Signed vault withdrawal and read-only market list |
| [`TypedInsCpiForward`](Percolator/Verify/TypedInsCpiForward.lean) | `1` | `264` | Support: forward CPI marshalling for insurance withdraw |
| [`TypedToken2022InitFixture`](Percolator/Verify/TypedToken2022InitFixture.lean) | `1` | `113` | Support: concrete KYC-mint `InitDex` fixture |

The first 23 rows are the `31` named spec files (`18,360` LOC). The last three support CPI execution and initialization.
The multi-file groups are `AbstractKernelSpecsCtx` + `AbstractKernelSpecs` + `AbstractKernelSpecsMode0` +
`AbstractKernelSpecsMode0Settle`, `AbstractVaultSpecsFinalize` +
`AbstractVaultSpecsCollateral`, `AbstractToken2022VaultCpiTypes` + `AbstractToken2022VaultCpi`,
`AbstractGovernanceSpecsCore` + `AbstractGovernanceSpecs`,
and `AbstractInsuranceSpecsModel` + `AbstractInsuranceSpecs` + `AbstractInsuranceSpecsTrace`.

### 3.2 Layers 1 to 3 file list

| Layer | File | LOC |
|---|---|---:|
| 1 | [`TypedCertifiedElfNonVacuity`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean) | `234` |
| 1 | [`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean) | `180` |
| 1 | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) | `191` |
| 1 | [`TypedCertifiedPercolatorVault`](Percolator/Verify/TypedCertifiedPercolatorVault.lean) | `42` |
| 1 | [`TypedCertifiedInsuranceModule`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) | `50` |
| 1 | [`TypedCertifiedRewardModule`](Percolator/Verify/TypedCertifiedRewardModule.lean) | `69` |
| 1 | [`TypedCertifiedGovernanceModule`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) | `55` |
| 1 | [`TypedCertifiedIncentivesModule`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) | `37` |
| 1 | [`TypedCertifiedOracleAdapter`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) | `52` |
| 1 | [`TypedCertifiedOracleAmmMatcher`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean) | `105` |
| 1 | [`TypedCertifiedEwmaOracle`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) | `74` |
| 1 | [`TypedCertifiedMatcher`](Percolator/Verify/TypedCertifiedMatcher.lean) | `150` |
| 1 | [`TypedCertifiedLimitMatcher`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) | `39` |
| 1 | [`TypedCertifiedEvilMatcher`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | `132` |
| 2 | [`PromiseCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean) | `279` |
| 2 | [`PromiseCoreConservation`](Percolator/Verify/PromiseCoreConservation.lean) | `219` |
| 2 | [`PromiseCoreCustodyNi`](Percolator/Verify/PromiseCoreCustodyNi.lean) | `204` |
| 2 | [`PromiseCoreFlatExit`](Percolator/Verify/PromiseCoreFlatExit.lean) | `162` |
| 2 | [`PromiseCoreOutageWindDown`](Percolator/Verify/PromiseCoreOutageWindDown.lean) | `288` |
| 2 | [`PromiseCoreLiqAndAdl`](Percolator/Verify/PromiseCoreLiqAndAdl.lean) | `257` |
| 2 | [`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean) | `261` |
| 2 | [`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean) | `346` |
| 2 | [`PromiseCoreBackwardSafety`](Percolator/Verify/PromiseCoreBackwardSafety.lean) | `268` |
| 2 | [`PromiseWindDown`](Percolator/Verify/PromiseWindDown.lean) | `72` |
| 2 | [`RefineWindDown`](Percolator/Verify/RefineWindDown.lean) | `92` |
| 2 | [`PromiseCoreWindDownFwd`](Percolator/Verify/PromiseCoreWindDownFwd.lean) | `373` |
| 2 | [`PromiseCoreCranksFwd`](Percolator/Verify/PromiseCoreCranksFwd.lean) | `706` |
| 2 | [`PromiseCoreDebitFwd`](Percolator/Verify/PromiseCoreDebitFwd.lean) | `2,278` |
| 2 | [`PromiseCoreFlatWithdrawFwd`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean) | `457` |
| 2 | [`PromiseCoreKernelFootprints`](Percolator/Verify/PromiseCoreKernelFootprints.lean) | `549` |
| 2 | [`PromiseCoreMatcherFootprints`](Percolator/Verify/PromiseCoreMatcherFootprints.lean) | `52` |
| 2 | [`PromiseCoreMktInsLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean) | `435` |
| 2 | [`PromiseCoreKernelFwd`](Percolator/Verify/PromiseCoreKernelFwd.lean) | `981` |
| 2 | [`PromiseCoreTradeFwd`](Percolator/Verify/PromiseCoreTradeFwd.lean) | `531` |
| 2 | [`PromiseCoreWaveHandlers`](Percolator/Verify/PromiseCoreWaveHandlers.lean) | `432` |
| 2 | [`PromiseCoreWaveHandlersVault`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean) | `417` |
| 2 | [`PromiseCoreWaveHandlersSimple`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean) | `832` |
| 2 | [`PromiseCoreWaveHandlersTrade`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean) | `1,264` |
| 2 | [`PromiseCoreWaveHandlersTradeCore`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean) | `881` |
| 2 | [`PromiseCoreWaveHandlersTradeMatcher`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean) | `744` |
| 2 | [`PromiseCoreWaveHandlersLiqFee`](Percolator/Verify/PromiseCoreWaveHandlersLiqFee.lean) | `687` |
| 2 | [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) | `1,183` |
| 3 | [`PromiseLpExitGame`](Percolator/Verify/PromiseLpExitGame.lean) | `294` |
| 3 | [`PromiseVaultLp`](Percolator/Verify/PromiseVaultLp.lean) | `280` |
| 3 | [`PromiseInsuranceLp`](Percolator/Verify/PromiseInsuranceLp.lean) | `277` |
| 3 | [`PromiseInsuranceTxSpecs`](Percolator/Verify/PromiseInsuranceTxSpecs.lean) | `248` |
| 3 | [`PromiseGovIncRewardFwd`](Percolator/Verify/PromiseGovIncRewardFwd.lean) | `97` |
| 3 | [`PromiseGovernanceAndIncentives`](Percolator/Verify/PromiseGovernanceAndIncentives.lean) | `173` |
| 3 | [`PromiseRewardAndOracles`](Percolator/Verify/PromiseRewardAndOracles.lean) | `341` |
| 3 | [`PromiseCrossProgram6`](Percolator/Verify/PromiseCrossProgram6.lean) | `323` |
| 3 | [`PromiseCompBackwardSafety`](Percolator/Verify/PromiseCompBackwardSafety.lean) | `297` |
| 3 | [`PromiseVaultWithdrawStack`](Percolator/Verify/PromiseVaultWithdrawStack.lean) | `205` |
| 3 | [`PromiseCertifiedForward`](Percolator/Verify/PromiseCertifiedForward.lean) | `364` |
| 3 | [`PromiseToken2022Trace`](Percolator/Verify/PromiseToken2022Trace.lean) | `267` |
| 3 | [`PromiseLinkedCoreCpi`](Percolator/Verify/PromiseLinkedCoreCpi.lean) | `504` |
| 3 | [`PromiseCompanionFootprints`](Percolator/Verify/PromiseCompanionFootprints.lean) | `690` |
| 3 | [`Promise6ProgRg`](Percolator/Verify/Promise6ProgRg.lean) | `370` |
| 3 | [`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean) | `1,197` |
| 3 | [`PromiseDelayedExitFwdKit`](Percolator/Verify/PromiseDelayedExitFwdKit.lean) | `12` |
| 3 | [`InsuranceContract`](Percolator/Verify/InsuranceContract.lean) | `270` |
| 3 | [`PromiseInsBufDelayedExitFwd`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean) | `1,088` |
| 3 | [`PromiseInsBufWithdrawCpi`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean) | `3,790` |
| 3 | [`PromiseInsBufWithdrawFwd`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean) | `124` |
| 3 | [`PromiseIncentiveClaim`](Percolator/Verify/PromiseIncentiveClaim.lean) | `218` |
| 3 | [`PromiseRewardClaimFwd`](Percolator/Verify/PromiseRewardClaimFwd.lean) | `447` |
| 3 | [`PromiseVaultPayFwd`](Percolator/Verify/PromiseVaultPayFwd.lean) | `7,265` |
| 3 | [`PromiseVaultDelayedExitFwd`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean) | `1,253` |
| 3 | [`PromiseMasterIndex`](Percolator/Verify/PromiseMasterIndex.lean) | `79` |

## 4. Layer 0: compiled handler and kernel specs

Unless a row says otherwise, every theorem in this section is **compiled (backward)**: it starts from a
successful run of the named Lean handler and derives guards and effects. The exceptions are Op 10 and Op 11: their
specs start from a run of the old text `handleRefreshLeg` / `handleTrade` in
[`LegacyTrade`](Percolator/Core/Proofs/LegacyTrade.lean), which is not deployed.
[`handleRefreshLegDsl_iff_old`](Percolator/Verify/TypedRefreshDslBridge.lean#L1646) and
[`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) carry them to the deployed handlers, for
input at `ACC_MEM_LO` with the memory of a serialized transaction within `AgaveTxBounds` (Op 10 also needs at least
one instruction byte and the initial stack pointer).

### 4.1 Core: all 21 live opcodes

| Op | Handler | Backward spec |
|---:|---|---|
| 0 | `handleInitDex` | [`handleInitDex_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2980) |
| 2 | `handleCreateMarket` | [`handleCreateMarket_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L3079) |
| 4 | `handleUpdateOracle` | [`handleUpdateOracle_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2460), [`core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L223) |
| 5 | `handleInitPortfolio` | [`handleInitPortfolio_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L809) |
| 6 | `handleDepositCollateral` | [`handleDepositCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1524) |
| 7 | `handleWithdrawCollateral` | [`handleWithdrawCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1823) |
| 8 | `handleDepositInsurance` | [`handleDepositInsurance_gen_noWrap`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1394) |
| 9 | `handleWithdrawInsurance` | [`handleWithdrawInsurance_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1398) |
| 10 | `handleRefreshLegDsl` | [`handleRefreshLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L906), [`handleRefreshLegDsl_iff_old`](Percolator/Verify/TypedRefreshDslBridge.lean#L1646) |
| 11 | `handleTradeDsl` | [`handleTrade_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L371), [`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) |
| 12 | `handleLiquidate` | [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L732) |
| 13 | `handleClearDeadLeg` | [`handleClearDeadLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L960) |
| 14 | `handleStartWindDown` | [`handleStartWindDown_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L429) |
| 16 | `handleResolveMarket` | [`handleResolveMarket_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2002) |
| 17 | `handleClaimResolved` | [`handleClaimResolved_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L843) |
| 19 | `handleCloseAccount` | [`handleCloseAccount_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2751) |
| 21 | `handleClaimReward` | [`handleClaimReward_complete`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1417) |
| 22 | `handleSetPortfolioMatcher` | [`handleSetPortfolioMatcher_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L1080) |
| 23 | `tradeWithMatcherEntry` | [`tradeWithMatcherEntry_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1242) (guards), [`settleOffersLoopDsl_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1198) (settlement loop), [`tradeWithMatcherAuthSolvencyAndFrame_proved`](Percolator/Core/Proofs/TradeMatcher.lean#L1201) (whole handler) |
| 24 | `handleDepositBuffer` | [`handleDepositBuffer_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1405) |
| 25 | `handleWithdrawBuffer` | [`handleWithdrawBuffer_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1414) |

Dispatcher structure: [`dispatch_cases`](Percolator/Verify/TypedChainComposition.lean#L137) splits a successful
`Core.dispatch` into the 21 opcode/handler pairs,
[`dispatch_invalid_opcodes_err`](Percolator/Verify/TypedChainComposition.lean#L91) rejects the dead opcodes and
[`dispatch_empty_ix_err`](Percolator/Verify/TypedChainComposition.lean#L109) rejects empty instruction data.

**What these specs do not give.** They are per-handler statements about the bytes each handler reads and
writes. The per-opcode invariant-preservation interface `WaveHandlers` (§4.3) is assembled from them in Layer 2
(§6.7), not here, and they do not prove that a transaction succeeds.

### 4.2 Core kernels (`Percolator.Core.Kernels.Specs`, `532` audited theorems)

| Kernel | Spec |
|---|---|
| `settleAndRefreshLeg` | [`settleAndRefreshLeg_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L1099), [`settleAndRefreshLeg_core`](Percolator/Verify/AbstractKernelSpecs.lean#L1035) |
| `settleFirewallLoss` | [`settleFirewallLoss_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L831), [`firewall_outcome`](Percolator/Verify/AbstractKernelSpecs.lean#L794) |
| `realizeWinnerPnl`, `realizeFrontedPnl` | [`realizeWinnerPnl_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L389), [`realizeFrontedPnl_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L254) |
| `writeOffShortfall` | [`writeOffShortfall_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L417) |
| `creditMarketFromLoser` | [`creditMarketFromLoser_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L318) |
| `syncLegMargins` | [`syncLegMargins_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L528), [`syncLegMargins_sums`](Percolator/Verify/AbstractKernelSpecs.lean#L630) |
| Margin math | [`computeMarginReq_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L620), [`computeMarginWithAdlFloor_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L631), [`mulDiv64CeilSat_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L589) |
| ADL scale | [`deriveAdlU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L635), [`proportionalRawRedU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L666), [`postAdlRawAddU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L677) |
| Leg loops | [`findLegLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L766), [`checkAllLegsFreshLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L865), [`freeLegIfEmpty_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L829) |
| Effective quantity, close cap | [`effQtyCeil_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L722), [`legCloseCap_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L727), [`sideCapAndRedU64_spec`](Percolator/Verify/AbstractCensorshipBounds.lean#L245) |
| Freshness | [`verifyLegFreshAgainstMkt_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L20) |

### 4.3 Core chain composition over `WaveHandlers`

[`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean) defines the trusted world record
[`TypedWorld`](Percolator/Verify/TypedChainComposition.lean#L259), the compiled trace relation and the interface
[`WaveHandlers`](Percolator/Verify/TypedChainComposition.lean#L385): one `HandlerPres w op` obligation for each of the
21 live opcodes, saying that a successful handler run preserves the global invariant `w.Inv`.

Given `H : WaveHandlers w`, these hold for every compiled trace from an invariant state:

- [`typedChainTrace_preserves_globalInv`](Percolator/Verify/TypedChainComposition.lean#L609): `w.Inv` and frozen
  authorities.
- [`typedChainTrace_vault_never_insolvent`](Percolator/Verify/TypedChainComposition.lean#L619):
  `liabilities = vaultBal ≤ splBal`.
- [`typedChainTrace_no_unauthorized_outflow`](Percolator/Verify/TypedChainComposition.lean#L624): the SPL vault balance
  falls only on opcodes `7, 9, 12, 21, 25`.
- [`typedChainTrace_bounty_not_claimable`](Percolator/Verify/TypedChainComposition.lean#L659): the closed inflow/outflow
  ledger.
- [`programAgaveTrace_preserves_globalInv`](Percolator/Verify/TypedChainComposition.lean#L613): the same for Agave
  traces, additionally under [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L563). That predicate
  asks for seed-domain coverage only on successful outflow dispatches, not on every step: tick and external steps
  carry no scope premise, and a program step's `TxVaultScope` binds only when the dispatch returns `.ok` on an outflow
  opcode (`TypedChainComposition.lean:340-348,536-547`). On a matcher step it also asks that the matcher's CPI
  handler satisfies `Token2022NoOwnerEscalation` (the `matcherTx` case of
  [`VaultScopedStep`](Percolator/Verify/TypedChainComposition.lean#L538)).

**`WaveHandlers w` is proved for every `TypedWorld`** by
[`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420) (§6.7), with no hypothesis: all 21
`HandlerPres` obligations hold. This closes gap **G1** of earlier revisions. The theorems of this subsection still take
`H : WaveHandlers w` as an argument, because this file only defines the interface and is imported by the files that
prove it. Downstream trace theorems supply `core_wave_handlers w` directly and take no `WaveHandlers` premise:
[`core_compiled_trace_preserves_globalInv`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1517),
[`core_compiled_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1536),
[`two_dex_solvency_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L169),
[`compiled_trace_abstract_solvency`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L86),
[`compiled_trace_vault_no_delegate`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L329),
[`compiled_trace_backs_five_buckets`](Percolator/Verify/PromiseCoreFlatExit.lean#L132),
[`certified_core_chain_step_preserves_globalInv`](Percolator/Verify/TypedCertifiedCore.lean#L71),
[`certified_core_full_cursor_replay_chain_step`](Percolator/Verify/TypedCertifiedCore.lean#L105), and on the
checked Core ELF [`certified_core_trace_preserves_globalInv`](Percolator/Verify/PromiseCertifiedForward.lean#L348)
and [`certified_core_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCertifiedForward.lean#L356) (§7.4).

Discharging `WaveHandlers` removes no other premise. A `HandlerPres` obligation is itself conditional on
`AgaveTxBounds`, `w.Inv c`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`, the signer policy `ExtendedSignerOk`
and `VaultSeedScope`, the trace relations carry those per step, and the fields of `TypedWorld` (off-curve vault
PDA, scoped seed uniqueness, signer policy) stay assumptions (§9).

`TypedChainComposition` also keeps conditional no-saturation arithmetic
([`typedChainTrace_noSatLoss_discharge`](Percolator/Verify/TypedChainComposition.lean#L829)) and a late-depositor
insurance floor ([`typedChainTrace_late_depositor_ins_floor`](Percolator/Verify/TypedChainComposition.lean#L734)), both
under their own explicit premises. Those premises include the per-handler hypotheses `HandlerInsDeposit` and
`HandlerKRate`, which are not discharged either.

### 4.4 Generic frameworks

| File | What it provides |
|---|---|
| [`AbstractWorld`](Percolator/Verify/AbstractWorld.lean) | Typed view `abstractOf` of an `AccountDb`, the relation [`AbsRel`](Percolator/Verify/AbstractWorld.lean#L50) (total: [`AbsRel.total`](Percolator/Verify/AbstractWorld.lean#L141), functional: [`AbsRel.unique`](Percolator/Verify/AbstractWorld.lean#L73)), [`RefinesStep`](Percolator/Verify/AbstractWorld.lean#L242), [`Stutter`](Percolator/Verify/AbstractWorld.lean#L284) / [`RefinesStutterStep`](Percolator/Verify/AbstractWorld.lean#L287) and the transport lemmas [`sim_lifts_inv`](Percolator/Verify/AbstractWorld.lean#L273), [`sim_lifts_inv_stutter`](Percolator/Verify/AbstractWorld.lean#L291) |
| [`AbstractRelyGuarantee`](Percolator/Verify/AbstractRelyGuarantee.lean) | [`RGModule`](Percolator/Verify/AbstractRelyGuarantee.lean#L34), two-module and n-module composition ([`rg_parallel_compose`](Percolator/Verify/AbstractRelyGuarantee.lean#L65), [`rg_n_compose`](Percolator/Verify/AbstractRelyGuarantee.lean#L115)) and the conditional compiled lifts [`rg_lifts_multi_compiled`](Percolator/Verify/AbstractRelyGuarantee.lean#L171), [`rg_lifts_multi_compiled_stutter`](Percolator/Verify/AbstractRelyGuarantee.lean#L182) |
| [`AbstractExitGame`](Percolator/Verify/AbstractExitGame.lean) | Alternating owner/environment [`Game`](Percolator/Verify/AbstractExitGame.lean#L53) with [`Contract`](Percolator/Verify/AbstractExitGame.lean#L69) (bounded exit: [`bound`](Percolator/Verify/AbstractExitGame.lean#L99)) and [`ValueContract`](Percolator/Verify/AbstractExitGame.lean#L186) (value floor: [`valued_play_floor`](Percolator/Verify/AbstractExitGame.lean#L192)) |
| [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean) | Window survival arithmetic [`window_survival`](Percolator/Verify/AbstractCensorshipBounds.lean#L127), tied to the compiled oracle clamp by [`compiled_handleUpdateOracle_is_reach_step`](Percolator/Verify/AbstractCensorshipBounds.lean#L211) |
| [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) | ADL arithmetic: [`rawB_le_thousand_eff`](Percolator/Verify/TypedAdlSafety.lean#L68), [`reduced_adl_five_move_keeper_firewall_unconditional`](Percolator/Verify/TypedAdlSafety.lean#L160) (arithmetic over a model, not a chain theorem) |

### 4.5 Companion programs

| Program | Representative backward specs |
|---|---|
| PercolatorVault | [`percolatorVault_init_pins_authorities`](Percolator/Verify/AbstractCompanionSuite.lean#L450), [`percolatorVault_deposit_withdraw_nav_bounds`](Percolator/Verify/AbstractCompanionSuite.lean#L795), [`pv_dust_burn_exit_gate_passes`](Percolator/Verify/AbstractCompanionSuite.lean#L558) |
| InsuranceModule | [`FairPrice`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L56), [`AsksCoreForPayment`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L94), [`compiled_withdraw_exact_payout`](Percolator/Verify/AbstractInsuranceSpecs.lean#L888), [`compiled_withdraw_timer_gate`](Percolator/Verify/AbstractInsuranceSpecs.lean#L883), [`RequestIsQueued`](Percolator/Insurance/Audit/InsuranceRequest.lean#L55) |
| InsuranceModule ledger | [`tx_insDeposit_refines_gen`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L103), [`compiled_insWithdraw_refines_insPoolStep`](Percolator/Verify/AbstractInsuranceSpecs.lean#L904), [`combinedInsTrace_refines_insPoolTrace`](Percolator/Verify/AbstractInsuranceSpecsTrace.lean#L94) |
| RewardModule | [`rewardModule_init_pins_authorities`](Percolator/Verify/TypedRewardModuleSpecs.lean#L156), [`rewardModule_startEpoch_requires_vault_owner`](Percolator/Verify/TypedRewardModuleSpecs.lean#L770), [`rewardModule_deposit_claim_conserved`](Percolator/Verify/TypedRewardModuleSpecs.lean#L50), [`rewardModule_token2022_rejects_unsafe_extensions`](Percolator/Verify/TypedCompanionFixes.lean#L296) |
| GovernanceModule | [`LockCountsEveryCoin`](Percolator/Governance/Audit/Lock.lean), [`gov_castVote_no_double_vote_and_locks_past_end`](Percolator/Verify/AbstractGovernanceSpecs.lean#L740), [`UnlockPaysTheOwner`](Percolator/Governance/Audit/Lock.lean), [`UnlockWorks`](Percolator/Governance/Audit/Lock.lean), [`gov_no_mint_authority_or_treasury`](Percolator/Verify/AbstractGovernanceSpecs.lean#L954) |
| IncentivesModule | [`incentives_claimEpoch_strictly_bounded`](Percolator/Verify/AbstractIncentivesSpecs.lean#L158), [`incentives_only_cpi_is_capped_mint`](Percolator/Verify/AbstractIncentivesSpecs.lean#L791), [`incentives_target_indexed_global_issuance`](Percolator/Verify/AbstractIncentivesSpecs.lean#L1385), [`incentives_applyGov_rejects_vetoed`](Percolator/Verify/AbstractIncentivesSpecs.lean#L1093) |
| OracleAdapter | [`oracleAdapter_crank_respects_pin_and_auth`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L357), [`oracleAdapter_init_pins_feed_and_market`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L440) |
| EwmaOracle | [`ewmaOracle_crank_price_clamp_and_horizon`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L218), [`ewmaOracle_terminal_monotonic`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L302) |
| Matcher | [`matcher_init_pins_authorities`](Percolator/Verify/TypedMatcherSpecs.lean#L63), [`matcher_match_return_header_and_bounds`](Percolator/Verify/TypedMatcherSpecs.lean#L262) |
| LimitMatcher | [`limitMatcher_place_requires_owner_signer`](Percolator/Verify/AbstractCompanionSuite.lean#L45), [`limitMatcher_trigger_price_sound`](Percolator/Verify/AbstractCompanionSuite.lean#L109), [`limitMatcher_oco_cancel_clears_slot`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L34) |
| OracleAmmMatcher | [`quoteBody_risk_and_header`](Percolator/Verify/TypedOracleAmmSpecs.lean#L100), [`ammImEntryCap`](Percolator/Verify/TypedOracleAmmSpecs.lean#L88), [`oracleAmm_nonReducing_clamp_exact`](Percolator/Verify/AbstractCompanionSuite.lean#L406) |
| Core matcher interface | [`matcherHeader_valid`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L31), [`matcherLeg_valid`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L37), [`invokeMatcher_bundle_frame`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L690), [`dispatch_tradeWithMatcher_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1448) |
| Token-2022 | [`handleInitDex_rejects_accounting_extensions`](Percolator/Verify/AbstractSimpleSpecs.lean#L3093), [`handleInitDex_rejects_permanentDelegate`](Percolator/Verify/AbstractSimpleSpecs.lean#L3118), [`handleInitDex_accepts_kyc_extension`](Percolator/Verify/AbstractSimpleSpecs.lean#L3138), [`tokenTransferChecked_token2022_commit`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L1205), [`tokenTransferCheckedSigned_token2022_commit`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L1219) |

**Scope notes on these specs** (carried over from before the reduction; the theorems are unchanged):

- **Handlers with no backward spec theorem in this stack.** `PercolatorVault`: `SetVaultMatcher`,
  `RequestWithdrawVault` (forward theorem only, §7.5), `SettleMaturedWithdrawVault`, `RequestVaultAmmExit`,
  `CancelVaultAmmExit`.
  `RewardModule`: `SettleEpoch` (and `StartEpoch` only through its tail computation). `LimitMatcher`:
  `InitBook`. `OracleAmmMatcher`: `RequestAmmExit`, `CancelAmmExit` (write footprint only, §7.4). `IncentivesModule`:
  `InitWithGenesisTargets`. Their certified leaves cover opcode routing only. `CancelWithdrawVault` has an
  owner-signature theorem and a forward theorem (§7.5), `LimitMatcher.CancelAll` an owner-signature theorem only
  ([`pvCancel_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L401),
  [`limitMatcher_cancelAll_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L422), §7.4). The
  `LimitMatcher` write footprint of §7.4 covers all six of its opcodes, `InitBook` included, and says nothing else about
  them.
- **IncentivesModule DSL port.** The handlers ported to the lean-svm DSL, except `CloseReceiptCheckpoint`, equal their
  pre-port text for every input and state ([`IncentivesDslEq`](Percolator/Incentives/Proofs/IncentivesDslEq.lean)); the specs above rewrite with those
  equalities and then step through the earlier text. `CloseReceiptCheckpoint` is one declared handler,
  proved directly against its promise
  ([`IncentivesCloseCheckpoint`](Percolator/Incentives/Proofs/IncentivesCloseCheckpoint.lean)).
- **Vault NAV bounds.**
  [`percolatorVault_deposit_withdraw_nav_bounds`](Percolator/Verify/AbstractCompanionSuite.lean#L795) states the
  checks over existentially quantified intermediate states. The NAV-load input state is not tied to the entry
  state, and it is not mechanized that the handler's earlier writes leave the vault portfolio untouched.
- **EwmaOracle init and terminal state.** [`ewmaOracle_init_pins_authorities`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L278) lists checks a successful
  init made on the **pre-state** (signed, writable, program-owned, exactly sized, unused config; executable
  Percolator program; oracle PDA; active market whose oracle authority is the PDA). It says nothing about the
  fields the final state holds. [`ewmaOracle_terminal_monotonic`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L302) shows a crank runs only
  in the live or settling state and relates the final state byte and settled price to the CPI **output**
  state `sC` (the state `cpiUpdateOracle` returns inside
  [`CrankOut`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L158)), not to the pre-state. That readback holds only under the span
  premise `d.toNat + 376 ≤ 2 ^ 64` of its [last conjunct](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L306). Whole-lifecycle monotonicity is not proved.
- **OracleAmmMatcher has no config opcode.** Its dispatch has opcodes `0, 2, 3, 4` (init, quote, exit request,
  exit cancel), so there is no "only the authority can reconfigure" promise for it. The promise bundle uses
  the allowed-market lookup lemma [`ammMarketSlot`](Percolator/Verify/TypedOracleAmmSpecs.lean#L59) instead: the lookup is read-only and a
  returned in-range index holds the requested market id. No theorem ties a quote's market slot to that lookup.
- **OracleAmmMatcher init and feed.**
  [`oracleAmm_init_pins_lpPfl_and_authorities`](Percolator/Verify/TypedOracleAmmSpecs.lean#L178) states its copy fields
  (magic, LP key, program key, adapter PDA check) on intermediate states that are not tied to the final context, and its
  accounts and parameter values come from the parsed transaction. The quote theorem
  `oracleAmm_match_bounds_and_return_header` concludes its return header, fill bound and feed parse only under
  `SpanValid d AmmOff.size`, with the feed parse on existential states `s0 s1`.
  [`oracleAmm_nonReducing_clamp_exact`](Percolator/Verify/AbstractCompanionSuite.lean#L406) concludes `AmmFeedAccepted`,
  whose clock-and-feed chain starts from an **existentially quantified** state (the former projection
  `oracleAmm_blackout_fail_closed` was removed as redundant); the entry-anchored form is the feed part of
  `oracleAmm_reducing_clamp_exact_from`.
- **RewardModule claim.** [`rewardModule_deposit_claim_conserved`](Percolator/Verify/TypedRewardModuleSpecs.lean#L50) states the bid and claim
  checks on the parsed accounts. A claim requires the settled epoch and a receipt bound to the signing
  bidder, configuration, epoch key and epoch ID. The quote vault key must match the configuration.
  Conservation applies to the payout formulas. Committed balances require a separate proof.
- **Matcher.** `Matcher` has no caller check. The discount theorems in [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean) are arithmetic
  mirrors of the on-chain scan.
- **OracleAdapter hybrid horizon** ([`oracleAdapter_hybrid_ah_horizon_bounded`](Percolator/Verify/TypedCompanionFixes.lean#L111)) is
  helper-level: it is not linked to Core's `lastOracleSlot` or to wind-down.
- **LimitMatcher OCO.** [`limitMatcher_oco_fill_cancels_sibling`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L321) only shows that an
  inactive slot does not fill. For the linked write, see [`limitMatcher_oco_fill_decrement`](Percolator/Verify/PromiseRewardAndOracles.lean#L166).

The insurance ledger refinement
[`combinedInsTrace_refines_insPoolTrace`](Percolator/Verify/AbstractInsuranceSpecsTrace.lean#L94) interleaves the compiled
`Deposit` / `Withdraw` handlers (each over a serialized transaction) with Core market steps. In Layer 0 each Core
step enters as the hypothesis `MktInsStepLaw`; Layer 2 now derives both `MktInsStepLaw` and `MktBufStepLaw` across all
21 live Core opcodes
([`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218),
[`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L221),
[`ins_lp_share_conservation_unconditional_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L292),
[`buf_lp_share_conservation_noBadDebt_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L421), §6.8 / **G5**).
The `Deposit` / `Withdraw` steps still assume how Core's calls change the market's cash; this is not proved for the
real Core for every memory layout (§6.8).

### 4.6 The forward (existence) results that remain

Forward results conclude that a run **succeeds**. Most of the ones in this stack are local: helper kernels,
CPI marshalling stages and concrete fixtures. Thirteen whole-transaction results on compiled `dispatch` (Core Ops 7,
10, 11, 13, 14, 16, 17 and 19, Governance Op 2, InsuranceModule Ops 4 and 5, PercolatorVault Ops 5 and 6), each
restricted as stated, are listed at the end of this section. The local ones include:

- [`cpiWithdrawInsurance_exists`](Percolator/Verify/TypedInsCpiForward.lean#L160): the PDA-signed 7-account
  insurance/buffer withdraw CPI returns `.ok` when the callee contract succeeds on the marshalled call. The delayed withdrawal proof in §7.5 uses it. The SDK proves packet construction and preservation across signer writes in [CpiStaging](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CpiStaging.lean).
- [`test92_handleInitDex_committed_exists`](Percolator/Verify/TypedToken2022InitFixture.lean#L103): the whole `handleInitDex` handler
  succeeds and commits on **one concrete** safe KYC Token-2022 mint fixture, while [`permanentDelegate_handleInitDex_rejected`](Percolator/Verify/TypedToken2022InitFixture.lean#L133) proves rejection of a `PermanentDelegate` mint even under `allowFreeze = 1`.
- [`transferChecked_token2022_syscall_exists`](Percolator/Verify/TypedToken2022Guard.lean#L126) and
  [`initializeAccount3_token2022_syscall_exists`](Percolator/Verify/TypedToken2022Guard.lean#L116): the guarded
  Token-2022 syscalls exist.
- [`pv_dust_burn_exit_gate_passes`](Percolator/Verify/AbstractCompanionSuite.lean#L558) and
  [`vault_hysteresis_headroom`](Percolator/Verify/PromiseVaultLp.lean#L122): the vault exit-gate kernel `pvRequireExitGate` succeeds under
  the stated arithmetic premises. These are about the gate kernel, not the whole `WithdrawVault` handler.
- [`rewardModule_maxEpochPot_at_maxRate`](Percolator/Verify/TypedCompanionFixes.lean#L163),
  [`startEpochTail_terminal_succeeds`](Percolator/Verify/TypedRewardModuleSpecs.lean#L447),
  [`startEpochTail_terminal_dust_succeeds`](Percolator/Verify/TypedRewardModuleSpecs.lean#L550),
  [`rewardModule_startEpoch_recreated_clears`](Percolator/Verify/TypedRewardModuleSpecs.lean#L833), and
  [`rewardModule_startEpoch_recreated_submin_clears`](Percolator/Verify/TypedRewardModuleSpecs.lean#L886): RewardModule pot-cap,
  start-epoch tail, and handler-level zero-CPI mismatched-market drain for both `< minBatchQuote` and
  `≥ minBatchQuote`.

Fourteen whole-transaction forward results on compiled `dispatch` sit above Layer 0: Core `StartWindDown`,
`ResolveMarket` (only with `totalPosPnl ≠ 0`) and `CloseAccount` (§6.3), the Core mode-1 reduce-only `Trade`,
partial or full on each side (§6.5), Core `RefreshLeg` (one-byte form), `ClearDeadLeg` (zero open interest),
`ClaimResolved` (`posPnl < totalPosPnl`) and a flat `WithdrawCollateral` on classic SPL Token (§6.6), the Governance
`LockVoteCoins` and `UnlockVoteCoins` (§7.4), InsuranceModule `RequestWithdraw` and `CancelWithdraw` for insurance and buffer
pools, and PercolatorVault `RequestWithdrawVault` and `CancelWithdrawVault` (§7.5). Four further proofs cover conditional handler execution. Insurance and buffer withdrawals prove a committed market debit and a matching classic SPL credit under the linked Core, account, PDA and token checks in §6.9 of PROOFS.md. A vault withdrawal credits a surviving classic SPL destination under the linked call, margin and account checks. `ClaimEpoch` and `ClaimQuote` require signed mint and transfer checks respectively. The claim proofs stop before ledger commit.
Section 6.5 also has forward
lemmas for the leg, reduce, spread and IM-gate kernels. There is still **no forward theorem** for a Core withdrawal
from a portfolio with an active leg or on Token-2022, an opening or ADL-reduced trade, an off-mark reduce whose
payer keeps an open leg, a liquidation, a composed wind-down sequence, an unconditional Core payout or a committed vault `WithdrawVault`. See **G3** in §8.

### 4.7 Statement changes under the Agave CPI model

The pinned `lean-svm` revision `b235c69b3359414ac408eecc217d630ed10cfce1` carries the Agave CPI model of upstream
`#80`, which this stack was migrated to at an earlier pin. No statement that was in this stack changed in the move
from that pin to the current one. The runtime matches every instruction meta against the caller's serialized account
slot, checks write privilege against the table pinned at transaction entry, gives the callee one write window
per distinct account, and lets an external transaction use an SPL close authority.

Both privilege checks have a fallback, which matters for the specs stated over a bare `SvmState`. When an invocation
carries no caller-slot table (`inv.callerSlots` is empty), each meta is resolved against the staged account infos
instead (`cpiPrivilegesValid`, `LeanSVM/Runtime.lean:517-527`). When the pinned table has no entry for an account
(`callerSlotPrivileges` returns `none` for its lamports pointer and for its key pointer), the caller's privileges are
read from the serialized header bytes (`cpiCallerPrivileges`, `LeanSVM/Runtime.lean:458-465`). The escalation check
still runs in both cases.

The statements in the table below gained a premise or clause that a reader of the headline theorems has to know
about. Each one is a named clause or hypothesis. The internal lemmas that thread these facts changed with them
and are listed after the table.

| Statement | Change | Reason |
|---|---|---|
| [`TypedChainGlobalInvAt`](Percolator/Verify/TypedChainComposition.lean#L220), [`TypedChainGlobalInvAtFor`](Percolator/Verify/TypedChainComposition.lean#L846) | New clause `vA.splCloseAuthOpt = 0`: the vault token account has no close authority. | Upstream `AgaveExternalEffects` keeps an SPL account's mint, owner, delegate and close-authority fields across an external transaction, and keeps its balance **non-decreasing** (`a.splAmount ≤ a'.splAmount`; the balance is not preserved, so an unsolicited SPL transfer into the account is allowed), only if that transaction can sign for neither its owner, its delegate nor its close authority. [`stepFacts_of_external`](Percolator/Verify/TypedChainComposition.lean#L486) uses the clause and re-establishes it. The clause is part of `w.Inv`: the initial state must satisfy it and every `HandlerPres` obligation of `WaveHandlers` (gap **G1**) must preserve it. |
| [`compiled_insWithdraw_refines_gen`](Percolator/Verify/AbstractInsuranceSpecs.lean#L881), [`compiled_withdraw_exact_payout`](Percolator/Verify/AbstractInsuranceSpecs.lean#L888), [`compiled_insWithdraw_refines_insPoolStep`](Percolator/Verify/AbstractInsuranceSpecs.lean#L904), [`compiled_buffer_pool_withdraw_cpi_op25`](Percolator/Verify/AbstractInsuranceSpecs.lean#L910) | New hypothesis `0 < Kit.withdrawPayoutNat s pool receipt mkt ix cashOff → accCallerWritable s mkt = true`. | `handleWithdraw` skips the Core CPI when the payout is zero, so write privilege on the market is needed only when the payout is positive. [`Kit.withdrawPayoutNat`](Percolator/Verify/AbstractInsuranceSpecs.lean#L123) is the payout as a function of the entry state, and `compiled_withdraw_exact_payout` concludes that the paid amount equals it. A zero-payout withdrawal on a read-only market is covered with no privilege premise. [`compiled_withdraw_consumes_pending`](Percolator/Verify/AbstractInsuranceSpecs.lean#L885) takes no privilege premise for any payout. `InsWithdrawLayoutOk` and [`LiquidityLayout`](Percolator/Verify/AbstractInsuranceSpecsModel.lean#L192) carry no privilege field. On serialized transactions [`tx_withdraw_mktCallerWritable`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L248) (`#201`, §7.1) derives it from the run, discharging it for `CombinedInsStep.modWithdraw`, [`ins_lp_share_conservation_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L101), and [`ins_delayed_withdraw_pays_at_most_cap_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L141). |
| [`systemAllocateInsPoolSigned_pda`](Percolator/Verify/AbstractInsuranceSpecsModel.lean#L444) | New hypothesis `CallerSlotConsistent s pool`. | Same reason: the statement has no serialized transaction to derive the slot match from. |
| [`cpiWithdrawInsurance_exists`](Percolator/Verify/TypedInsCpiForward.lean#L160) | New hypothesis `slotsOk` (`CallerSlotConsistent` for the seven staged accounts). The callee contract ranges over `cpiActiveInfos`. | Same reason, for the forward CPI stage. |
| [`Token2022SyscallGuards`](Percolator/Verify/TypedToken2022Guard.lean#L84) | `pinned` reads memory (`cpiAccountInfosValid s.mem inv`); `lengths`, `noWrap` and `budget` range over `cpiActiveInfos s.mem inv`. | These fields are the hypotheses of the forward syscall lemmas of §4.6 and restate the runtime's own checks, which now run on the deduplicated infos. |

The Token-2022 vault theorems listed in §4.5 did not change. They are stated on a serialized `TxSlotBundle`, so
[`mirrorExecTransferChecked_ext_frame`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L294) derives the slot
match from the transaction itself: `CallerSlotCert` from `callerSlotCert_of_serialized`, moved to the CPI state by
`CallerSlotCert.of_mem_eq` (`LeanSVM.Verify.CpiCallerTransport`).
[`MirrorTransferPrep.activeOf`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/Token2022Transfer.lean#L362) shows that a writable
staged slot stays in the callee's write windows when infos are deduplicated. The one fact threaded for this is that
`callerSlotOrigDataLens` still equals its entry value.
[`VaultSigner`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L122) carries it next to the privilege table, and
it holds by `rfl` at transaction entry.

Internal signatures that changed for the threading, none of them a headline:

- `mirrorExecTransferChecked_ext_frame`: its last conjunct, the PDA-signature conclusion for a non-signer
  authority, sits under the new antecedent `sA.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens`. Resolving
  the authority meta needs the caller-slot match, and the bundle yields that match only while the length table
  is the entry table. `tokenTransferCheckedSigned_tok22_frame` discharges the antecedent from its new `hLens`
  hypothesis and `signed_prep_sA`.
- `VaultSigner` (new `lens` argument), `MirrorTransferPrep` (`hPrepLens`), `signed_prep_sA`, `withdraw_fresh`,
  `marketWithdraw_tok22_res` and `withdrawCollateral_tok22_res` carry the length-table equality.
  `transfer_effect_signed` accepts a `VaultSigner` for any `lens`: the SPL Token v1 path does not read it.
- `Token2022TransferRun` and `Token2022TransferRunDirty` take the full `decode` argument list.
- `Kit.marketCpiEffects` takes the full `decode` argument list. It concludes the market cash effects under
  `accCallerWritable s mkt = true` and the receipt frame without it. `Kit.signedWithdrawal` has the same shape.
- `Kit.poolSeedGroup` and the SDK [`CfgEq`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/TxCpiFrameAuto.lean#L42)
  track `callerSlotPrivileges`. `Kit.withdrawLayoutAfterWrites` and
  [`LiquidityLayout.transport`](Percolator/Verify/AbstractInsuranceSpecsModel.lean#L547) also return
  `accCallerWritable t mkt = accCallerWritable s mkt`.
- Premises that were never used are gone, with no premise added: the slot-distinctness hypotheses of
  `mirrorExecTransferChecked_ext_frame`, `tokenTransferChecked_tok22_frame`,
  `tokenTransferCheckedSigned_tok22_frame` and `marketWithdraw_tok22_res`, the `fwCpi` frame of
  `marketWithdraw_tok22_res`, the policy hypotheses of `tokenInitializeAccount3_tok22_frame` and the positivity
  hypotheses of `deposit_at_combined_nav_preserves_both`.

**One word changed outside 64 bits.** [`legAdlDustNat`](Percolator/Core/Audit/Vocabulary.lean#L136) now states the
rounding rule itself instead of calling the kernel. For a quantity of `2^64` or more the old definition used the
remainder modulo `2^64`, so there the two differ. No promise changes: they use the word only through
[`legMarginNat`](Percolator/Core/Audit/Vocabulary.lean#L140), whose quantity is never more than the leg's own 64-bit
`rawBasis`, so `legMarginNat` is the same function for every input.

## 5. Layer 1: certified ELF bridges

### 5.1 Certification & TCB Boundary

`scripts/build-and-test.sh` compiles 13 ELFs with `lean-svm build … --certify`: the 12 targets below plus
`noop.so` from `Examples.Noop`, which has no leaf here. `--certify` makes the pinned compiler run its lowering,
optimization, refinement and emitted-ELF validators during the build. Layer 1 states, in Lean, what a certified
artifact would imply for each program.

**The vocabulary.** All of these are defined in the pinned `lean-svm`, not in this repository.

- `ProgramMachine` is the sBPF machine semantics an ELF runs on in the model.
- `StrictElfArtifact env entry opts sz hex` is the older artifact record. It carries a proof that strict
  certified compilation of the Lean entrypoint `entry` in environment `env` produced the ELF. **No current
  leaf takes a `StrictElfArtifact` parameter**; the name survives only in leaf docstrings.
- `CheckedArtifact sz hex` is its environment-independent replacement: a compile result whose lowering,
  optimization, machine and image validators all returned `true`, whose ELF has byte size `sz` and whose
  SHA-256 digest is fixed. **It does not itself say which Lean program the ELF was compiled from.** That link
  is the separate premise `SourceCorrespondenceOn`.
- `FullCursorReplayCertificate` (cursor-scratch ABI, 11 targets) and `FullReplayCertificate` (direct ABI,
  `EvilMatcher`) are replayable certificates that yield a `CheckedArtifact` (`toCheckedArtifact`). **They do
  not by themselves give the machine run.** The bridge theorems
  [`checkedCursor_halts_of_spec`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CheckedDispatch.lean#L252) and
  [`checkedArtifact_halts_of_spec`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CheckedDispatch.lean#L230) still take separate source, input and runtime
  obligations as hypotheses. Cursor-scratch ABI: `SourceCorrespondenceOn`, the per-input runtime preconditions
  `CursorRuntimeInput` (input contract, stack pointer, private region, rodata mirror, CPI privacy) and the
  per-input source-level obligations `CursorSourceObligations`. Direct ABI: `SourceCorrespondenceOn`,
  `RuntimeInputContract` with the stack-pointer and private-region equations, `RodataMirror`,
  `HostRespectsPrivate` and the lowering `RefinementConditions`.

**History.** The 12 leaves already took `CheckedArtifact` in the parent of the reduction commit (`3cd058ee`,
from `#169`). The reduction did not introduce `CheckedArtifact`; in Layer 1 it changed only the five companion
leaves described below.

**What the bridges prove.** Each leaf proves its handler properties and unknown-opcode
rejection. The shared [`certified_chain_txn_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L104)
takes a target and its pinned size and digest. Each cursor companion keeps its own
`…_full_cursor_replay_chain_commit` specialization for the replay certificate. For EvilMatcher use the direct replay theorem
`certified_evilMatcher_full_replay_chain_commit`. Core also provides
`certified_core_full_cursor_replay_chain_step` under the transaction bounds, signer policy,
CPI and Token-2022 guards, and vault scope.

**What stays a parameter.** `art`, `obs`, the replay certificate and its source, input and runtime obligations
are universally quantified in every leaf. The 11 cursor-scratch leaves take `SourceCorrespondenceOn`,
`CursorRuntimeInput` and `CursorSourceObligations`. The direct-ABI `EvilMatcher` leaf has no cursor obligations:
it takes `DirectRuntimeObligations`, and its replay lemma takes a `FullReplayCertificate` with
`SourceCorrespondenceOn` and `RuntimeInputContract`. **No concrete `CheckedArtifact` or replay
certificate for any of the 12 Percolator programs is constructed in Lean.** The only closed instances are the
toy programs in [`TypedCertifiedElfNonVacuity`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean)
([`cursor_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L198),
[`direct_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L172),
[`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128)). All 12 bridges are therefore
conditional (gap **G6**).

**The five companion leaves changed meaning.** In the legacy stack `PercolatorVault`, `InsuranceModule`,
`RewardModule`, `GovernanceModule` and `IncentivesModule` lifted byte-level forward-existence witnesses
(a named operation runs to completion on the ELF). They now lift **backward soundness specs**
`certified_<mod>_<op>_sound`: if the Lean handler succeeded, the artifact halts with code `0` in an agreeing
state and the lifted Layer 0 statement holds. They no longer show that any operation can succeed.

**ELF agreement lifts the underlying spec; it does not strengthen it.** Each `_sound` theorem conjoins the
machine outcome with the literal type of one Layer 0 theorem, so it is exactly as strong as that theorem:

| Leaf | What the lifted Layer 0 statement actually establishes |
|---|---|
| `GovernanceModule` | Lock and unlock accounting on an **intermediate** state `mid` (after the handler's CPI-free prefix), under stack bounds; the owner and realm bindings of the escrow hold only under stated layout conditions (span disjointness, `AboveStack`). Voting is different: `CastVote` is CPI-free, so its record, lock and tally writes are stated on the **final** handler state `s'`, under span-validity conditions. |
| `IncentivesModule` | Claim checks and the payout bound on the entry state, under stack bounds; the claimed flag and minted-total writes are stated on an **intermediate** state `mid` (after `claimPrefix`) and only under span-validity and disjointness conditions. |
| `InsuranceModule` | All four lifted statements carry stack bounds; the exact payout **requires** layout premises (`InsWithdrawLayoutOk`, market ownership and size, no linked callees, and caller write privilege on the market when the payout is positive (§4.7)) and the Core withdraw CPI contract (`CoreWithdrawCpiContract`). |
| `PercolatorVault` | Deposit and withdraw NAV checks over existential witnesses; the NAV-load state remains disconnected from the entry state (§4.5). |
| `RewardModule` | Init checks, and bid/claim checks on parsed accounts (§4.5). |

| Target | ELF | `expectedElfSize` | Leaf | Operation-level theorems (all conditional on `art`, `obs`) |
|---|---|---:|---|---|
| `Core` | `percolator.so` | `136,128` | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) | [`certified_core_refines_dispatch_ok`](Percolator/Verify/TypedCertifiedCore.lean#L154), [`certified_core_chain_step_preserves_globalInv`](Percolator/Verify/TypedCertifiedCore.lean#L71) (no `WaveHandlers` premise: `core_wave_handlers` is supplied internally, as in `certified_core_trace_*` in `PromiseCertifiedForward`) |
| `PercolatorVault` | `percolator_vault.so` | `74,480` | [`TypedCertifiedPercolatorVault`](Percolator/Verify/TypedCertifiedPercolatorVault.lean) | [`certified_percolatorVault_deposit_sound`](Percolator/Verify/TypedCertifiedPercolatorVault.lean#L27), [`certified_percolatorVault_withdraw_sound`](Percolator/Verify/TypedCertifiedPercolatorVault.lean#L35) |
| `InsuranceModule` | `insurance_module.so` | `32,464` | [`TypedCertifiedInsuranceModule`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) | [`certified_insuranceModule_withdraw_sound`](Percolator/Verify/TypedCertifiedInsuranceModule.lean#L29), [`request_checked`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L298) |
| `RewardModule` | `reward_module.so` | `38,136` | [`TypedCertifiedRewardModule`](Percolator/Verify/TypedCertifiedRewardModule.lean) | [`certified_rewardModule_init_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L29), [`certified_rewardModule_startEpoch_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L37), [`rewardModule_entrypoint_startEpoch_requires_vault_owner`](Percolator/Verify/TypedCertifiedRewardModule.lean#L45), [`certified_rewardModule_submitBid_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L54), [`certified_rewardModule_claimQuote_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L62) |
| `GovernanceModule` | `governance_module.so` | `29,312` | [`TypedCertifiedGovernanceModule`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) | [`certified_governanceModule_castVote_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L69), [`certified_governanceModule_lock_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L42), [`certified_governanceModule_unlock_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L55) |
| `IncentivesModule` | `incentives_module.so` | `39,936` | [`TypedCertifiedIncentivesModule`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) | [`certified_incentivesModule_claimEpoch_sound`](Percolator/Verify/TypedCertifiedIncentivesModule.lean#L28) |
| `OracleAdapter` | `oracle_adapter.so` | `25,216` | [`TypedCertifiedOracleAdapter`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) | [`certified_oracleAdapter_init_sound`](Percolator/Verify/TypedCertifiedOracleAdapter.lean#L34), [`certified_oracleAdapter_crank_sound`](Percolator/Verify/TypedCertifiedOracleAdapter.lean#L24) |
| `OracleAmmMatcher` | `oracle_amm_matcher.so` | `35,928` | [`TypedCertifiedOracleAmmMatcher`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean) | [`certified_oracleAmm_quote_sound`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean#L29) (the program has no config opcode, so there is no reconfiguration theorem) |
| `EwmaOracle` | `ewma_oracle.so` | `27,536` | [`TypedCertifiedEwmaOracle`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) | [`certified_ewmaOracle_init_pins_authorities`](Percolator/Verify/TypedCertifiedEwmaOracle.lean#L26), [`certified_ewmaOracle_crank_sound`](Percolator/Verify/TypedCertifiedEwmaOracle.lean#L46) |
| `Matcher` | `matcher.so` | `12,152` | [`TypedCertifiedMatcher`](Percolator/Verify/TypedCertifiedMatcher.lean) | [`certified_matcher_config_requires_authority`](Percolator/Verify/TypedCertifiedMatcher.lean#L36), [`certified_matcher_quote_bounds`](Percolator/Verify/TypedCertifiedMatcher.lean#L77) |
| `LimitMatcher` | `limit_matcher.so` | `22,296` | [`TypedCertifiedLimitMatcher`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) | [`certified_limitMatcher_cancel_clears_slot`](Percolator/Verify/TypedCertifiedLimitMatcher.lean#L28) |
| `EvilMatcher` | `evil_matcher.so` (test fixture) | `1,776` | [`TypedCertifiedEvilMatcher`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | [`certified_evilMatcher_refines_runEntry`](Percolator/Verify/TypedCertifiedEvilMatcher.lean#L27), [`certified_evilMatcher_unknown_attackMode_rejects`](Percolator/Verify/TypedCertifiedEvilMatcher.lean#L36) (direct ABI) |

Every leaf also has `…_unknown_opcode_rejects` and the two commit lemmas. Sizes and digests are pinned in
[`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean) and proved equal to the leaf constants by
[`certifiedTarget_leaf_size_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L148) and
[`certifiedTarget_leaf_digest_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L164). `python3 -B scripts/check_certified_artifacts.py`
re-checks that parity from source, and with `--check-build-dir build` compares real `.so` files against the
pinned size and digest.

**Outside the model entirely:** the Agave loader, interpreter and JIT, and every deployment fact: that the
bytes on chain are these ELFs, that each program's upgrade authority has been removed, and the quote mint's
freeze and Token-2022 policy.

## 6. Layer 2: Core user promises

### 6.1 The `CoreWorld` model (four files)

[`PromiseCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean) defines a readable ledger model of Core: the state [`CoreWorld`](Percolator/Verify/PromiseCoreWorld.lean#L65), 21
broad actions [`CoreAction`](Percolator/Verify/PromiseCoreWorld.lean#L132) (one per opcode family plus `externalNoise`) and the step relation
[`CoreStep`](Percolator/Verify/PromiseCoreWorld.lean#L160).

**Read these four modelling choices before any theorem below.**

1. **It is an abstract protocol model, not the compiled program.** Nothing in this stack proves that compiled
   `Core.dispatch` refines `CoreStep`.
2. **Prices, funding indices and PnL formulas are not modelled.** Every re-mark of a leg is the
   nondeterministic [`SettleOk`](Percolator/Verify/PromiseCoreWorld.lean#L111): any outcome that conserves value between that one portfolio
   and the pools is allowed. The model says where value may move, not how much.
3. **Pools are global, not per market.** `insurancePool`, `bankruptcyBuffer`, `payoutPot` and `feePool` are
   single numbers for the whole DEX. The compiled program keeps them per market. Per-market isolation of pools
   is not expressible in this model.
4. **Conservation is an inequality.** [`FiveBucketConserved`](Percolator/Verify/PromiseCoreWorld.lean#L86) is
   `vaultBalance ≥ totalUserCash + insurancePool + bankruptcyBuffer + payoutPot + feePool`. Donations make it
   strict.

| Promise (model) | Theorem | Statement in one line |
|---|---|---|
| Five-bucket conservation | [`core_five_bucket_conservation`](Percolator/Verify/PromiseCoreConservation.lean#L128) | Holds at every state reachable from [`GenesisCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean#L241) |
| Solvency | [`core_solvency_from_genesis`](Percolator/Verify/PromiseCoreConservation.lean#L132) | The vault covers total user cash and each user's cash |
| Vault debit restriction | [`core_vault_debits_restricted`](Percolator/Verify/PromiseCoreConservation.lean#L142) | A step that lowers the vault is one of the five outflow actions |
| Frozen rules and authorities | [`core_rules_and_authorities_frozen`](Percolator/Verify/PromiseCoreConservation.lean#L208) | Existing markets keep their rules and four authority keys |
| Owner-scoped non-interference | [`other_users_cannot_reduce_flat_cash`](Percolator/Verify/PromiseCoreCustodyNi.lean#L133) | Any history `u` did not sign leaves a flat `u` flat with at least the same cash |
| One unsigned action | [`hostile_counterparty_cannot_unilaterally_modify_flat`](Percolator/Verify/PromiseCoreCustodyNi.lean#L50) | Cannot open, close, reprice or debit a flat portfolio |
| Trade consent | [`trade_requires_signature_or_opt_in`](Percolator/Verify/PromiseCoreCustodyNi.lean#L103) | A trade changes `u` only if `u` signed or delegated a matcher |
| Withdrawal signature | [`withdrawal_requires_owner_signature`](Percolator/Verify/PromiseCoreCustodyNi.lean#L148) | A successful withdraw from `u` was signed by `u` |
| Sibling-market isolation | [`hostile_sibling_cannot_touch_locked_mm`](Percolator/Verify/PromiseCoreCustodyNi.lean#L178) | An action on market `m₂` leaves every leg's `lockedMm` on `m₁ ≠ m₂` |
| Flat-cash exit | [`flat_cash_unconditional_exit`](Percolator/Verify/PromiseCoreFlatExit.lean#L66) | A reachable flat user with cash has one signed withdraw paying all of it, with no oracle premise |
| Exit after others act | [`flat_cash_after_other_user_history`](Percolator/Verify/PromiseCoreFlatExit.lean#L73) | The exit still exists and pays at least the starting cash |

Witnesses: [`genesis_deposit_trade_withdraw`](Percolator/Verify/PromiseCoreWorld.lean#L259) (a concrete init, deposit,
trade, withdraw history) and [`outage_exit_witness`](Percolator/Verify/PromiseCoreFlatExit.lean#L90) (a reachable state
where the only market's oracle is stale and the flat user still exits with `100`).

Sibling isolation covers `lockedMm` only, and only in the model above. Shared free cash can still be consumed by a loss
on another market. On compiled code, a successful Core Op 12 leaves every other leg of the liquidated
portfolio unchanged, `lockedMm` included ([`LiquidateKeepsOtherLegs`](Percolator/Core/Audit/LiquidateDsl.lean), `#366`).

**The bridge to compiled code is conditional.**
[`flat_exit_lifts_to_compiled`](Percolator/Verify/PromiseCoreFlatExit.lean#L119) takes a relation
`R : AccountDb → CoreWorld → Prop` and the hypothesis `RefinesStep R (compiled Core step) CoreTrace`. From them it
concludes that the model state related to the end of a compiled trace satisfies the invariant and has the model exit.
**No `R` is constructed and the hypothesis is not discharged** (gap **G2**). Even with it, the conclusion is the
existence of a model step, not of a successful compiled `handleWithdrawCollateral` run.

Two grounding lemmas tie the model's shape to compiled facts:

- [`compiled_withdraw_guards_match_model`](Percolator/Verify/PromiseCoreFlatExit.lean#L144) (compiled, backward, under
  transaction bounds, the CPI policy and `pid ≠ splToken2022ProgId`): a successful `handleWithdrawCollateral` had the
  owner's signature, a positive amount within capital and `totalIm ≤ capital − amount + totalLockedMm`.
- [`compiled_trace_backs_five_buckets`](Percolator/Verify/PromiseCoreFlatExit.lean#L132): along a vault-scoped Agave
  trace the SPL balance covers the five `Dex` buckets, with no `WaveHandlers` premise (`core_wave_handlers tw` is
  supplied internally, §6.7).

### 6.2 Outage, liquidation, multi-DEX and compiled summaries (four files)

**[`PromiseCoreOutageWindDown`](Percolator/Verify/PromiseCoreOutageWindDown.lean).** Sections 1 to 4 are a one-trader lifecycle model
([`Trader`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L36), [`Step`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L46)) in `Nat` arithmetic.

| Promise | Theorem | Kind |
|---|---|---|
| Permissionless progress | [`outage_winddown_permissionless_progress`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L159) | Model |
| Bounded exit game (ends resolved, claimed and **flat**, `legs = 0`, within `legs + 2` cranks, payout floor) | [`winddown_bounded_exit_game`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L173), [`exit_value_cases`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L191) | Model, instance of [`AbstractExitGame`](Percolator/Verify/AbstractExitGame.lean) |
| Resolved with open legs is neither invariant nor goal | [`resolved_with_open_legs_excluded`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L184) | Model (regression theorem) |
| `K = 4` censorship window, `m ≤ 200` bps | [`censorship_window_health_preservation`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L230) | Arithmetic over the compiled clamp rule |
| Wind-down needs a stale oracle | [`compiled_startWindDown_needs_stale_oracle`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L247) | Compiled (backward) |
| Withdraw needs the owner | [`compiled_withdraw_needs_owner_signature`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L263) | Compiled (backward) |
| Model payout equals compiled claim formula | [`payout_matches_compiled_claim`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L239) | Definitional link |

Flatness is part of the definitions: [`Inv`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L69) requires `legs = 0` (and `num ≤ den`) of every
resolved state, and [`Goal`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L71) is `phase = resolved ∧ pnl = 0 ∧ legs = 0`. "Resolved with settled
PnL" therefore cannot stand in for a flat exit; `resolved_with_open_legs_excluded` records that.

The censorship bound is for a position with `1000` bps maintenance margin and a `50` bps liquidation fee, over
one four-slot window after a gap of at least two slots. It is not a bound for other parameters or longer
windows. **That a third party can actually run the whole crank sequence on compiled code is a model statement.**
A successful compiled `StartWindDown` and a successful compiled `ResolveMarket` (with unclaimed winner PnL) now
exist as separate forward theorems (§6.3). `ClearDeadLeg` and `ClaimResolved` have none, and the cranks are not
composed into a sequence (gap **G3**).

**[`PromiseCoreLiqAndAdl`](Percolator/Verify/PromiseCoreLiqAndAdl.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| A successful liquidation settled the leg its own `findLegLoop` selected ([`Selected`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L45)), with the flag `mode == 0` read from its own instruction data, and passed the guard | [`compiled_liquidate_passes_guard`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L52) | Compiled (backward), symbolic execution of `handleLiquidate` |
| Healthy portfolio immunity | [`healthy_position_immune_to_liquidation`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L109) | Compiled: if settling the selected leg with the instruction's `mode == 0` flag at the sampled clock leaves zero shortfall and portfolio-wide maintenance coverage (`capital + Σ_k (lockedMm_k + creditedLegPnl_k) >= totalMm`), and the leg is not a Mode 1 near-bankrupt leg (own equity below half its own MM, `#366`), `handleLiquidate` cannot return `.ok` |
| Waterfall conservation | [`liquidation_waterfall_conserves_value`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L166) | Generic arithmetic over [`waterfall`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L155) |
| Firewall exhausts equity first | [`compiled_firewall_exhausts_equity_first`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L180) | Compiled kernel |
| Buffer absorbs shortfall | [`compiled_buffer_absorbs_shortfall`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L194) | Compiled kernel |
| ADL scale monotone and bounded | [`adl_scale_monotone_and_bounded`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L229) | Arithmetic over the `TypedAdlSafety` model |
| Dust-leg boundary | [`dust_leg_keeps_exposure_and_deletion_inflates`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L255) | Generic arithmetic |
| Reduce-only never increases risk | [`reduce_only_never_increases_risk`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L278), [`compiled_close_strictly_reduces_position`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L298) | Arithmetic, plus compiled close kernel |

Both theorems bind the **exact** leg index `i` that `findLegLoop` returns for the market's id (found, below
`MAX_LEGS`) and the **exact** bankruptcy flag `(if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) == 0`;
neither is a free variable any more. Health in the immunity theorem is portfolio-wide: "no target shortfall and
`totalMm ≤ capital + Σ_k (lockedMm_k + creditedLegPnl_k)`" across all active legs **after** the handler's own
settlement at its own clock sample (not health at an earlier price). Core also refuses a Mode 1 takeover of a leg
that covers its own margin while another open leg is under margin (`#338`). Mode 1 also takes over, even from a
healthy portfolio, a leg whose own equity is below half its own maintenance margin (`#366`). Both are stated in
[`Core/Audit/LiquidateDsl.lean`](Percolator/Core/Audit/LiquidateDsl.lean). The
generic `waterfall` has an insurance tier; the compiled bankruptcy path draws nothing directly from insurance,
so that tier is zero there (stated in the source next to `compiled_buffer_absorbs_shortfall`).

**[`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| Read-only accounts are untouched by a commit | [`dexStep_frame`](Percolator/Verify/PromiseCoreMultiDex.lean#L55) | Derived from `commitTx_readOnly_eq` in the runtime model |
| Disjoint-DEX isolation | [`multi_dex_disjoint_isolation`](Percolator/Verify/PromiseCoreMultiDex.lean#L87) | Frame theorem, assumes each step's writable metas stay inside the DEX's key domain |
| Parallel composition | [`multi_dex_parallel_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L142) | `RGModule` composition |
| Two-DEX solvency | [`two_dex_solvency_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L169) | Takes no `WaveHandlers` premise (`core_wave_handlers` is supplied internally, §6.7) |
| Frozen loader authority stays frozen | [`frozen_upgrade_authority_preserved`](Percolator/Verify/PromiseCoreMultiDex.lean#L231) | Model of the loader rule [`loaderAuthorized`](Percolator/Verify/PromiseCoreMultiDex.lean#L196) |

`loaderAuthorized` restates the BPF Upgradeable Loader authority rule. It is not verified loader code. Whether
a deployed ProgramData account is frozen to begin with is an operational check (**G9**).

**[`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean).**

- [`absRel_total_unique`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L25) and
  [`absRel_refines_image`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L36): every compiled step relation refines
  its own abstract image. This is generic and proves nothing about a hand-written model such as `CoreWorld`.
- Compiled (backward) summaries, each conditional on a successful run (init, oracle and trade also on `AgaveTxBounds`;
  deposit and withdraw also on `CpiPolicyAgave` and `pid ≠ splToken2022ProgId`):
  [`initDex_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L205),
  [`updateOracle_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L213),
  [`trade_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L224),
  [`depositCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L239),
  [`withdrawCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L249),
  [`liquidate_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L272),
  [`collateral_mint_freeze_guard`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L311).
- **`trade_summary` is the direct trade, opcode `11`** (`handleTradeDsl`; opcode `10` is `handleRefreshLegDsl`). It
  establishes that the accounts supplied in the two authority slots (`ownerL`, `ownerS`) both signed and that
  the two portfolio keys are distinct. It does **not** establish that those signers equal the owners stored in
  the portfolios: `handleTrade_spec` does not export that equality. Its run is one of the old text `handleTrade`, which
  is not deployed. [`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) carries it to the
  deployed `handleTradeDsl` under the premises it already has: a serialized transaction within `AgaveTxBounds`.
- **`liquidate_summary` is read off the successful run**, through the one shared symbolic execution
  [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L732) (also the source of
  `compiled_liquidate_passes_guard`). It chains `unpack → getClockSlot → findLegLoop → settleAndRefreshLeg →`
  [`liqFreshState`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L411) and the liquidatable guard directly from
  `run`: the parsed accounts, the clock sample `slot`, the leg index `i` found for the market, the state `settled` after
  that leg is settled (mode from instruction byte 1), the freshness loop succeeding on `fresh = liqFreshState settled …`
  (so, given the portfolio frame and `StackRoom fresh 192`, every active non-flat leg was refreshed at `slot`), and "a
  shortfall, or portfolio equity below total cached MM, or (Mode 1, `#366`) the target leg's capital + lock + PnL below
  half its own cached MM". The trailing-account cursor and count in the
  loop context are pinned: they are the outputs of [`liqTrail`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L395),
  the handler's own trailing-account block, on the instruction's account count and mode. **Not in `liquidate_summary`
  yet:** the fee cap, the fee transfer and any description of `post`. The fee cap remains only in
  [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L732), which pins neither `maxFee` nor the
  transfer states.
- With no `WaveHandlers` premise (`core_wave_handlers tw` supplied internally, §6.7):
  [`compiled_trace_abstract_solvency`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L86) and
  [`compiled_trace_vault_no_delegate`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L329).
- Witness: [`absRel_witness`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L347).

**Funded sibling credit (`#342`, Ops 11 / 23 only).** The kernel gate
[`requireTradeIm`](Percolator/Core/Kernels.lean#L615) keeps the freshness and `lockedMm >= cachedMm` checks, and may
cover a shortfall of `capital + totalLockedMm` below `totalIm` with the funded pro-rata share of sibling gains.
[`fundedLegPnl_le`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L176) bounds that share by the leg's `posPnl`,
[`fundedLegPnl_le_pool`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L205) by the market's `realizedPool`, and
[`creditedLegPnl_stale`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L234) gives zero for a stale, wind-down or
resolved market. The transaction-level statements conclude only the looser
[`pflTradeImOk`](Percolator/Core/Audit/TradeAndLiq.lean#L89) (all pending `posPnl`): the funded, sibling-only limits
are kernel facts. Withdrawals (Op 7) are unchanged.

### 6.3 Compiled backward safety and forward cranks (two files, `#200`)

These two files are about the compiled Core handlers, not about `CoreWorld`. They add three backward facts and
narrow gap **G3** for three opcodes. They do not discharge **G2**.

**[`PromiseCoreBackwardSafety`](Percolator/Verify/PromiseCoreBackwardSafety.lean)** reads one fact out of one run each,
on the netted-trade kit of [`AbstractTradeAndLiqSpecs`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean)
([`tradeCore_handOffImCheck`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L992),
[`TradeImOk`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L160),
[`Pair`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1043),
[`tradeStage`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1139)):

| Fact | Theorem | Assumed, and what is not concluded |
|---|---|---|
| **Netted trade, opcode 11 with mode byte 4.** A residual that is opened passes opening-trade margin on both portfolios. A hand-off that uses up the rest passes it on its receiver. Since `#342` this is [`TradeImOk`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L160): `totalIm <= capital + totalLockedMm + pending posPnl`, not the strict `capital + totalLockedMm` bound | [`handleTrade_bothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L148), through [`tradeNettedCore_flip_bothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L93) and the rule [`NettedFlipIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L80) | The run is one of the old text `handleTrade`, which is not deployed. [`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) carries the result to the deployed `handleTradeDsl` only for input at `ACC_MEM_LO` with the memory of a serialized transaction within `AgaveTxBounds`; the theorem itself allows any input. The layout [`Pair`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1043) of the two portfolios is a hypothesis. An IM check writes stack scratch, so the inequality checked first is concluded at `post` only under `StackRoom` of 320 bytes at the later check ([`BothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L36), [`HandOffIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L56)). Opcode 23 is not covered |
| **Liquidation does not loop.** A second `Liquidate` on a leg that carries [`SettledHealthy`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L187) fails | [`handleLiquidate_partial_second_errors_of_post`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L696) | `SettledHealthy` is a **hypothesis** about the state the second attempt runs on. It is not derived from the post-state of a first liquidation |
| **Winner payout, no double claim (`#202`).** `ClaimResolved` credits exactly `resolvedPayout` (`posPnl * resolvedNum / resolvedDen`) to the capital read at `post`, through the final dust sweep. At `post` the claimed leg `i` has `posPnl = 0` and `resolvedPayout = 0` | [`handleClaimResolved_exact_payout`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L858) | Layout `PFrame` and 8 bytes of stack at the parsed state are hypotheses. Both `#202` conjuncts come from [`handleClaimResolved_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L843), where [`sweepResolvedDust_preserves_pfl`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L423) keeps the header and all 8 legs. They are facts about `post` of this one run: no second `ClaimResolved` run is modelled |

**Op 14 contract.** Start with [`permissionless`](Percolator/Verify/PromiseWindDown.lean#L247).
An active, live market with a stale oracle can enter wind-down without any signature.
The [wind-down action](Percolator/Core/SimpleOps.lean) supplies the code and the functional contract.
[`allowed`](Percolator/Verify/PromiseWindDown.lean#L20) reduces its two queries to permission, layout and staleness.
The [SDK verifier](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/QueryByte.lean) proves the checks on both sides of the clock
read and the single status-byte update.
[`windDown_refines`](Percolator/Verify/RefineWindDown.lean#L101) proves that serialized `Core.dispatch` succeeds exactly when the contract
is enabled, for any writable flags and signer list. It requires `LocalTxSetup` with at least
one account and distinct keys, a nonempty
instruction and the wind-down tag. It proves equality of the entire committed account database,
including padding, rollback on failure and removal of a writable zero-lamport account.
The [SDK store proof](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/HandlerStore.lean) supplies the serialized bytes.
The [SDK transaction proof](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/HandlerContract.lean) handles commit and rejection.
This result concerns the Lean entrypoint. The certified binary has separate replay requirements.

**[`PromiseCoreWindDownFwd`](Percolator/Verify/PromiseCoreWindDownFwd.lean)** is forward. Over any chain and any
`LocalTxSetup`, with premises only about the account database, the instruction bytes, the meta list and the signer list,
compiled `Core.dispatch` returns `.ok` and the committed accounts are described.

| Opcode | Theorem | Premises | Conclusion | Not proved |
|---|---|---|---|---|
| 14 `StartWindDown` | [`op14_startWindDown_constructive`](Percolator/Verify/RefineWindDown.lean#L111) | Program-owned active market with `lastOracleSlot + maxStaleness < slot`. Funded writable slots. Empty signer list | `.ok`, a `ProgramAgaveStep`, and the committed market differs only in `status = STATUS_WINDDOWN` ([`permissionless`](Percolator/Verify/PromiseWindDown.lean#L247)) | — |
| 16 `ResolveMarket` | [`op16_resolveMarket_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L416) | Program-owned DEX and a wind-down market linked to it with zero open interest, raw basis and active legs, and **`totalPosPnl ≠ 0`**. Funded writable slots. Empty signer list | An `ExitStep` that writes only the market, whose record becomes [`resolved`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L339) | The `totalPosPnl = 0` branch, which also runs the dust and orphan sweep of `sweepResolvedDust` |
| 19 `CloseAccount` | [`op19_closeAccount_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L54) | Flat portfolio with zero capital and zero margin totals, its stored owner signs, a distinct writable recipient, no lamport overflow | `.ok`, a `ProgramAgaveStep`, commit deletes the portfolio and adds its balance to the recipient | The owner-as-recipient form is out of scope (`LocalTxSetup` requires distinct keys) |

Each theorem is instantiated on a concrete chain:
[`startWindDown_witness`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L289),
[`closeAccount_witness`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L309) and
[`resolveMarket_witness`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L746). The three theorems share one routing
lemma, [`dispatch_route`](Percolator/Verify/RefineWindDown.lean#L31).

**Still open for Core in G3 after §6.5 and §6.6:** liquidation, a withdrawal from a portfolio with an active leg, an
opening trade, and Ops 14 and 16 are not composed into a wind-down sequence.

### 6.4 Core write footprints: oracle-field frame and buffer provenance (two files plus `WaveHandlers`, `#139`, `#178` / `#182`)

These files bound what a successful compiled `Core.dispatch` can write to a `Market` account (`#203` ask 3 folded
earlier leaves into `PromiseCoreKernelFootprints` and `PromiseCoreMatcherFootprints`, and `#219` Cut 1 derived all
21/21 handler-level and dispatch-level field frames directly from `WaveHandlers` in `PromiseCoreWaveHandlersLiq`,
deleting `PromiseCoreFullFrame`). Every statement is a frame fact read out of one successful run. None says anything
about the values written, and none discharges **G2**.

**Kernel walls and prep loop.**
[`PromiseCoreKernelFootprints`](Percolator/Verify/PromiseCoreKernelFootprints.lean) bounds each settlement kernel,
`tradeCore` (modes 0 to 3) and `tradeNettedCore` by a write wall above the caller's stack pointer and a stack budget.
The market part of a wall is [`SolventW`](Percolator/Verify/PromiseCoreKernelFootprints.lean#L51) (outside `buffer`,
`cumBadDebtPaid`, and the four oracle fields) or [`BankruptW`](Percolator/Verify/PromiseCoreKernelFootprints.lean#L54)
(adding `buffer` and `cumBadDebtPaid`, still outside the four oracle fields). The `TradeWithMatcher` prep loop stays
inside its wall and yields `EntM` ([`prep_mkt`](Percolator/Verify/PromiseCoreKernelFootprints.lean#L433)). A wall is an
upper bound on the written bytes, not the exact field list; placement inside serialized slots happens in
`PromiseCoreWaveHandlers*`.

**Op 23.** The matcher CPI leaves the caller's stack and the data of every account except the matcher context
unchanged for an **arbitrary** CPI handler
([`invokeMatcher_bundle_frame`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L690)).
[`PromiseCoreMatcherFootprints`](Percolator/Verify/PromiseCoreMatcherFootprints.lean) provides the shared
post-prep slot bundle frame and header preservation lemma
[`prep_slots`](Percolator/Verify/PromiseCoreMatcherFootprints.lean#L28) consumed by
[`twm_mid`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L934).

**Headlines (21 of 21 opcodes).** In [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean),
[`core_handler_kept`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1416) combines all 21 `HandlerKept w o`
obligations (derived alongside `StepFacts` in the `WaveHandlers` step proofs), and
[`core_dispatch_market_fields_kept`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1457) lifts them through
`Core.dispatch`: for a serialized transaction on which `Core.dispatch` succeeds and a `w.progId`-owned `Market`
account at key `k` that exists before it ([`IsMktAcct`](Percolator/Verify/TypedChainComposition.lean#L163)), the
account remains `IsMktAcct` with the fields `opKept ix o` unchanged, or (only when `ix[0] = 19`, `CloseAccount`)
may be retired (`byteArrayRead ix 0 = 19 ∧ IsRetiredAcct w.progId a'`).

| Fields kept | Theorem (21 of 21 opcodes) | Opcodes where the field may change |
|---|---|---|
| `markPrice`, `lastOracleSlot`, `kLong`, `kShort` (`#139`) | [`core_dispatch_oracle_field_frame_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1482) | 4 (`UpdateOracle`); **`Liquidate` covered in both modes** |
| `cumBadDebtPaid` (`#178` / `#182`) | [`core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1495) | 13 (`ClearDeadLeg`) and mode-0 `Liquidate` (`ix[1] ≠ 1`); **mode-1 `Liquidate` takeover covered** |
| `buffer` (`#178` / `#182`) | [`core_dispatch_nonbankrupt_preserves_buffer_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1507) | 13, 16, 17, 24, 25 and mode-0 `Liquidate` (`ix[1] ≠ 1`); **mode-1 `Liquidate` takeover covered** |

- All 21 opcodes are covered: `Liquidate` (opcode 12) is covered in both modes for the oracle fields, and in mode 1
  (takeover, `ix[1] = 1`) for `cumBadDebtPaid` and `buffer`. Nothing is proved about a mode-0 `Liquidate` or opcode 13
  keeping `cumBadDebtPaid` or `buffer` when no shortfall arises, nor about the values written on excluded opcodes.
- Assumed: the `HandlerPres` premises with `TxVaultScope` (`AgaveTxBounds`, `w.Inv c`, `CpiPolicyAgave w.progId hCpi`,
  `Token2022NoOwnerEscalation w.progId hCpi`, `ExtendedSignerOk` and `w.TxVaultScope`), so these 21-opcode headlines
  assume a `TypedWorld` satisfying `w.Inv c` (unlike the removed 20-opcode wall headlines).
- Each kept field is a typed `Market` projection (`markPrice`, `lastOracleSlot`, `kLong`, `kShort`, `cumBadDebtPaid`,
  `buffer`). Accounts created by the transaction are not covered; for every opcode `ix[0] ≠ 19` retirement is ruled out
  and `IsMktAcct w.progId a'` holds unconditionally.

### 6.5 Core kernel forward layer and the reduce-only `Trade` (two files, `#199`)

These two files are forward: they conclude that compiled code **succeeds** (`#203` ask 2 folded the earlier five
leaves into them and extended the close from full to partial reduces).

[`PromiseCoreKernelFwd`](Percolator/Verify/PromiseCoreKernelFwd.lean) proves success of the leg kernels from typed
premises, each with its typed post-state, write footprint and stack bound:
[`freeLegIfEmpty_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L59),
[`syncLegMargins_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L215) (side conditions
[`SyncFits`](Percolator/Verify/PromiseCoreKernelFwd.lean#L82)),
[`settleAndRefreshLeg_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L251) (a settled leg),
[`debitLegRaw_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L355),
[`findLegLoop_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L698) (first hit),
[`bilateralReduceCore_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L623) (a reduce by `0 < qty ≤ rawBasis` on each
side, partial or full, on unreduced sides),
[`deriveAdl_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L894) (any `(oi, raw)`, including ADL-reduced sides),
[`bilateralReduceCore_full_close_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L1037) and
[`bilateralReduceCore_full_close_sweeps_zero_cap`](Percolator/Verify/PromiseCoreKernelFwd.lean#L1127) (`#236`/`#237`:
full close on either side with no `oi = raw` or counterparty-remainder `legCloseCap > 0` premise, auto-sweeping a
0-cap counterparty residual to `rawBasis = 0`, `side = SIDE_FLAT`, `lockedMm = 0` and `rawBasisShort - LS.rawBasis` in
the same instruction; instantiated on `(4,4,1)` vs `(4,6,3)` at `qty = 1` in
[`witness_236_adl_full_close`](Percolator/Verify/PromiseCoreKernelFwd.lean#L1174)),
[`applyExecSpread_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L740)
(the unclamped spread, both directions) and [`payer_gate`](Percolator/Verify/PromiseCoreKernelFwd.lean#L861) (the IM
gate of a payer with no open slot). [`handleTrade_wire`](Percolator/Verify/PromiseCoreTradeFwd.lean#L115) shows that a
six-account mode-1 `Trade` meeting [`TradeWire`](Percolator/Verify/PromiseCoreTradeFwd.lean#L85) passes every account,
signer, owner, magic and link check and reaches `tradeCore` in a
[`Staged`](Percolator/Verify/PromiseCoreTradeFwd.lean#L38) state.

**Headline.** [`core_dispatch_bilateral_reduce_close_exists`](Percolator/Verify/PromiseCoreTradeFwd.lean#L403): over any
chain and `LocalTxSetup` of the six `Trade` accounts meeting `TradeWire` and
[`ReduceHyps`](Percolator/Verify/PromiseCoreTradeFwd.lean#L234), compiled `Core.dispatch` returns `.ok`, the transaction
is an `ExitStep` confined to the DEX, the market and the two portfolios, and the committed market is
[`bilatMkt`](Percolator/Verify/PromiseCoreKernelFwd.lean#L619) (each side loses `qty`, `activeLegs` drops by one per leg
closed in full). The run's post-state is [`Reduced`](Percolator/Verify/PromiseCoreTradeFwd.lean#L260): each leg slot is
zeroed iff it was closed in full and is its exact reduced record otherwise, and both headers are exact, spread included.
No premise is an execution fact. The execution price may differ from the mark, which is the off-mark close of `#199`:
[`partial_witness`](Percolator/Verify/PromiseCoreTradeFwd.lean#L484) instantiates every premise on a concrete chain (a
partial off-mark reduce). The kernel step is
[`tradeCore_close_fwd`](Percolator/Verify/PromiseCoreTradeFwd.lean#L277).

- Scope, all premises of `TradeWire` and `ReduceHyps`: mode byte `1`, exactly six accounts, an 18-byte instruction,
  both legs the first match of the market and settled (`entryK = k`, `posPnl = 0`), unreduced sides
  (`oi = rawBasis`, no ADL), `0 < qty ≤ rawBasis` on each side, and the `SyncFits` no-wrap bounds.
- **Off the mark the spread payer's own leg must be closed in full**
  ([`PayerOk`](Percolator/Verify/PromiseCoreTradeFwd.lean#L225)), while the receiver may close partially. An off-mark
  reduce whose payer keeps an open leg is **not proved**.
- **Not proved:** whole-dispatch ADL-reduced trades (the kernel step `bilateralReduceCore` with either side closing in
  full IS proved above), unsettled legs, the clamped spread, an opening trade, modes 0, 2, 3 and 4, and
  `TradeWithMatcher` (23).
- The portfolios are not read back from the committed chain. `Reduced` is a statement about the run's post-state.

### 6.6 Core leg cranks and the flat withdrawal, forward (two files, `#200` G3)

Both files are forward, over any chain and `LocalTxSetup`, with premises only about chain account bytes, the
instruction bytes, the meta list and the signer policy. Each conclusion is an `ExitStep` of `Core.dispatch` plus
records of the **committed** chain.

**[`PromiseCoreCranksFwd`](Percolator/Verify/PromiseCoreCranksFwd.lean)**, on the shared account prefix
[`CrankWire`](Percolator/Verify/PromiseCoreCranksFwd.lean#L88) (DEX, market and portfolio writable, owners, sizes,
magics, DEX links, and leg slot `i` the first active slot of the market):

| Opcode | Theorem | Scope | Not proved |
|---|---|---|---|
| 10 `RefreshLeg` | [`op10_refreshLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L541) | A settled leg (`posPnl = 0`, `entryK` at the side index when open) of an active or wind-down market. The header margins are re-derived and a releasable flat leg is zeroed | The two-byte instruction (explicit flag `0`, bankrupt probe `2`). Only the one-byte form is proved |
| 13 `ClearDeadLeg` | [`op13_clearDeadLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L471) | A settled open leg whose side has **zero open interest**, in an active or wind-down market. The leg's whole lock returns to capital and the slot is zeroed | The zero-`legCloseCap` branch with open interest left, a wind-down side with open interest left, an unsettled leg |
| 17 `ClaimResolved` | [`op17_claimResolved_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L608) | A flat winner (`posPnl > 0`) of a resolved market under [`ClaimFits`](Percolator/Verify/PromiseCoreCranksFwd.lean#L593): the payout is funded and fits, and **strictly `posPnl < totalPosPnl`**. `capital` gains exactly `resolvedPayout` | The claim with `posPnl = totalPosPnl`, which runs the dust sweep |

[`refresh_witness`](Percolator/Verify/PromiseCoreCranksFwd.lean#L784),
[`clear_witness`](Percolator/Verify/PromiseCoreCranksFwd.lean#L792) and
[`claim_witness`](Percolator/Verify/PromiseCoreCranksFwd.lean#L801) instantiate all premises on concrete chains.

**[`PromiseCoreFlatWithdrawFwd`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean).**
[`op7_flat_withdraw_exists`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L607): under
[`FlatReady`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L44), `Core.dispatch` on `WithdrawCollateral` (opcode 7)
commits an `ExitStep`. The portfolio `capital` and the `Dex` `totalCapital` and `vaultBalance` drop by `amt`, the vault
token account pays exactly `amt` to the destination token account, and every key outside `[dex, pfl, destTok, vault]`
keeps its account. [`op7_flat_withdraw_witness`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L672) is one concrete
chain.

- **Flat only**: seven accounts with no trailing market accounts, so `active = 0` in all eight leg slots. A
  withdrawal from a portfolio with an active leg has no forward theorem.
- **Classic SPL Token only.** The Token-2022 arm is not covered.
- Premises besides `0 < amt ≤ capital`: the handler's margin guard `totalIm ≤ capital - amt + totalLockedMm`
  (wrapping `UInt64` arithmetic, as compiled), `amt ≤ vaultBalance`, `amt ≤ totalCapital` and
  `capital - amt + totalLockedMm < 2^64`.
- Nothing proves that `destTok` is owned by `owner`: the handler does not check it. Only the five listed words are
  pinned. The other bytes of the four dirty accounts are not described.

### 6.7 `WaveHandlers`: all 21 handler obligations (eight files, `#200` G1)

[`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420) proves `WaveHandlers w` for **every**
`TypedWorld`, with no hypothesis: each of the 21 compiled Core handlers satisfies `HandlerPres`, that is, from `w.Inv c`
a successful run on a serialized transaction commits to a chain with `w.Inv`, `w.Frozen` and the vault ledger
inequalities of `StepFacts`. Along the same symbolic executions, the eight handler modules also establish `HandlerKept`
for the 21-opcode field frames (§6.4) and `HandlerRel` for `MktInsStepLaw` and `MktBufStepLaw` (§6.8).

| Family | Opcodes | Theorem | File |
|---|---|---|---|
| `simple` | 0, 2, 4, 5, 14, 16, 19, 22 | [`nonVault_handlerBoth`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1403) | [`PromiseCoreWaveHandlersSimple`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean) |
| `vault` | 6, 7, 8, 9, 21, 24, 25 | [`vaultOpsKept`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean#L403) | [`PromiseCoreWaveHandlersVault`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean) |
| `trade` | 10, 17 | [`refreshLeg_both`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L752), [`claimResolved_both`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L1259) | [`PromiseCoreWaveHandlersTrade`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean) |
| `trade` | 13 | [`clearDeadLeg_both`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L1507) | same |
| `trade` | 11 (`Trade`, modes 0 to 4) | [`trade_both`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L932) | [`PromiseCoreWaveHandlersTradeCore`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean) |
| `trade` | 23 (`TradeWithMatcher`) | [`tradeWithMatcher_both`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L1278) | [`PromiseCoreWaveHandlersTradeMatcher`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean) |
| `trade` | 12 (`Liquidate`, mode 0 with zero fee and mode 1 with zero or positive fee, SPL Token v1 or Token-2022) | [`liquidate_both`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1373) | [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) on [`PromiseCoreWaveHandlersLiqFee`](Percolator/Verify/PromiseCoreWaveHandlersLiqFee.lean) |
| all | 21 of 21 | [`core_handler_kept`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1416), [`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420) | [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) |

How the pieces fit:

- [`PromiseCoreWaveHandlers`](Percolator/Verify/PromiseCoreWaveHandlers.lean) holds the commit kit
  ([`stepFacts_core`](Percolator/Verify/PromiseCoreWaveHandlers.lean#L212): a committed run satisfies `StepKept` when
  every account outside a dirty key set keeps owner and bytes and each dirty key has a `DirtyOK` certificate, paired
  with `MktsRel` inside `StepBoth` / `HandlerBoth`) and the foreign-account frame
  [`core_dispatch_foreign_kept`](Percolator/Verify/PromiseCoreWaveHandlers.lean#L426).
- [`PromiseCoreWaveHandlersTrade`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean) has the three-account commit
  lift [`dmpStep`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L444), the dex and market clause
  [`DM`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L158) (carrying `keptOf`, `InsRel`, `BufRel` and DEX
  bucket changes) and the shared ledger tail
  [`commit_quad_tail`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L204).
- [`PromiseCoreWaveHandlersTradeCore`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean) defines the trade
  relation [`TR`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L70) (dex and market clauses, each portfolio
  keeps its header identity and carries `totalLockedMm = Σ legLock`), proves that `tradeCore` in modes 0 to 3 and
  `tradeNettedCore` keep it ([`tradeCore_pres`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L589),
  [`tradeNettedCore_pres`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L614)), and lifts it through
  `commitTx` for a dex, a market and two portfolio slots of any bundle
  ([`quadStep_of_slots`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L702), used by opcodes 11 and 12).
- [`PromiseCoreWaveHandlersTradeMatcher`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean) runs the handler
  through the matcher CPI ([`twm_mid`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L934), sharing
  `prep_slots` of §6.4), keeps `TR` across the settle loop for every offered market
  ([`settle_rel`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L110),
  [`tail_rel`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L293)) and commits with
  [`matcherStep`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L228). The matcher-context slot is fully
  dirty: it is shown not program-owned, not the vault token account, and too short for or without the magic of a program
  record.
- [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) executes `handleLiquidate` once for
  both modes ([`liq_body`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L604),
  [`liq_takeover`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1143)). The fee paths commit through
  [`liq_fee_commit`](Percolator/Verify/PromiseCoreWaveHandlersLiqFee.lean#L429): for SPL Token v1 the balances move by
  the fee and a debit of the tracked vault forces slot 0 to be the tracked dex, for Token-2022 the vault slot is
  Token-2022-owned and therefore not the tracked SPL v1 vault.

Corollaries with the `WaveHandlers` premise discharged internally: in
[`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean),
[`core_compiled_trace_preserves_globalInv`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1517) and
[`core_compiled_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1536); in
[`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean),
[`two_dex_solvency_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L169) (§6.2); in
[`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean) and
[`PromiseCoreFlatExit`](Percolator/Verify/PromiseCoreFlatExit.lean), the `WaveHandlers`-free trace theorems of §4.3;
and the compiled eight-program and certified Core traces of §7.4.

What this does **not** give:

- `HandlerPres` is a **backward** statement about successful runs. It says nothing about which transactions
  succeed (**G3**), and it is not a refinement of `CoreStep` (**G2**).
- Its own premises remain: `AgaveTxBounds`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`, `ExtendedSignerOk` and
  `VaultSeedScope`, and the `TypedWorld` assumptions of §9.
- `w.Inv` is the invariant of `TypedChainComposition`: `DexBucketsConserved`, an initialized SPL Token v1 vault
  account with the dex's mint, the vault PDA as owner, no delegate and no close authority whose amount covers the
  ledger `vaultBalance`, `MktGlobalInv` for every market and `PflMmExact` for every portfolio of the dex. It contains
  no price-dependent solvency claim.
- For `Liquidate`, no fact about slot 8 (the liquidator's owner) is derived: its signer and owner checks are stepped
  over, `StepFacts` does not depend on them.
- Opcode 12 is covered in the field frames of §6.4 in both modes for the four oracle fields, and in mode 1 (takeover)
  for `cumBadDebtPaid` and `buffer`.
- The Token-2022 trace interface `Token2022HandlerPres` (**G11**) is a different obligation and stays open.

### 6.8 `MktInsStepLaw` and `MktBufStepLaw` across all 21 opcodes ([`PromiseCoreMktInsLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean), `#206` row E / G5, `#220`)

[`core_op_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L212),
[`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218),
[`core_op_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L215) and
[`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L221) derive both
`MktInsStepLaw w.progId signers` and `MktBufStepLaw w.progId signers` for every pre/post account pair across **all 21
live Core opcodes**. [`market_post`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L145) supplies both laws to the
compiled contract from the same handler result (shared proof [`core_op_mktStepLaws`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L201), no opcode
excluded):

- Ops `0, 2, 4, 5, 10–14, 17, 19, 22, 23` satisfy `HandlerRel InsRel` and `HandlerRel BufRel` (via `StepBoth` /
  `HandlerBoth` in `PromiseCoreWaveHandlersSimple`, `...Trade`, `...TradeCore`, `...TradeMatcher` and `...Liq`), turned
  into `MktInsStepLaw` and full `MktBufStepLaw` (`BufStatusMono`, `BufResolvedSweep` with `bufPreSweep` /
  `BufResolvedRouting`, insurance/fronted frame on buffer withdrawal, and exact `cumBadDebtPaid` delta on non-resolution
  buffer drops) by [`law_of_insRel`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L26) and
  [`stepLaws_of_opRel`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L58).
- Op `16` (`ResolveMarket`) satisfies `HandlerRel ResolveRel` (the market ends `RESOLVED` with `insFronted = 0`) and
  `HandlerRel BufRel`, turned into `MktInsStepLaw` / `MktBufStepLaw` by
  [`law_of_resolveRel`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L31) and
  [`stepLaws_of_opRel`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L58).
- The seven vault opcodes (`6, 7, 8, 9, 21, 24, 25`) use their `PostGen` post-state summaries directly (deposit
  insurance raises `insurance` without wrapping; withdraw insurance requires `insuranceAuth ≠ 0` to sign; deposit
  buffer raises `buffer` without wrapping; withdraw buffer requires `bufferAuth ≠ 0` to sign while keeping `insurance`,
  `insFronted`, and `cumBadDebtPaid`; the remaining vault ops keep the five insurance fields and five buffer fields of
  every market).
- Over any interleaving [`CompiledInsStep`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L267) of serialized
  InsuranceModule `Deposit` / `Withdraw` transactions (`ModuleInsStep`) and committed `Core.dispatch` transactions
  started with positive shares (`0 < a.2.2.1`, i.e., `0 < S₀`) and zero fronted receivable if initially resolved
  (`a.2.2.2 = true → a.2.1 = 0`, i.e., `resolved₀ = true → F₀ = 0`), for any live final ledger (`b.2.2.2 = false`,
  i.e., `b.resolved = false`)
  [`ins_lp_share_conservation_unconditional_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L292) concludes `0 < S`
  and `(I₀ + F₀) * S ≤ (I + F) * S₀`, with **no `MktInsStepLaw` hypothesis**, but assuming Core's cash effect
  in the module steps (below).
- Over any interleaving [`CompiledBufStep`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L373) of serialized
  InsuranceModule buffer-pool (`poolKind = 1`) `Deposit` / `Withdraw` transactions (`ModuleBufStep`) and multi-tx
  segments of [`CompiledCoreBufStep`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L336) (`Core.dispatch` steps whose
  `cumBadDebtPaid` stays equal, `noBadDebt`),
  [`core_dispatch_buf_drop_only_authed_or_badDebt`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L241) and
  [`core_buf_trace_preserves`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L350) derive `w.Inv` along Core segments from
  entry `w.Inv c0` and `buffer₀ ≤ buffer₁` from `MktBufStepLaw`, and
  [`buf_lp_share_conservation_noBadDebt_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L421) concludes `0 < S`
  and `B₀ * S ≤ B * S₀` with **no `MktBufStepLaw` hypothesis** (`#220`), but assuming Core's cash effect in the module
  steps (below).

**What remains assumed per `InsuranceModule` step (`ModuleInsStep`, `ModuleBufStep`):** besides the account and layout
premises, each deposit or withdraw step assumes that a call into Core that succeeds changes the market's cash by
exactly the requested amount without overflow or underflow, and leaves the market's fronted cash (`insFronted`) and
status unchanged (`CoreInsDepositCpiContract`, `CoreInsWithdrawCpiContract`, `CoreBufDepositCpiContract`,
`CoreBufWithdrawCpiContract`). This is not proved for the real Core for every memory layout. The restricted proofs are
[`linked_core_cash`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L291), which needs layout, funding and
nested-call conditions, and
[`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) for withdrawals. Despite its
name, `ins_lp_share_conservation_unconditional_core` still has this premise.

**What remains assumed per Core step:** the `HandlerPres` premises with `TxVaultScope` (`AgaveTxBounds`, `w.Inv c`,
`CpiPolicyAgave`, `Token2022NoOwnerEscalation`, `ExtendedSignerOk`, `w.TxVaultScope`), plus that the tracked market
account is live before and after (`isLiveMktAcct`), its `insuranceAuth` / `bufferAuth` equals `poolKey`, `poolKey ≠ 0`,
`poolKey ∉ signers` (and `maxFrontBps = bps` for insurance; `cumBadDebtPaid` invariance `noBadDebt` for live buffer
steps). For `CompiledInsStep`, `w.Inv c` is still assumed per step because its trace states are ledger tuples; for
`CompiledCoreBufStep`, `core_buf_trace_preserves` derives `w.Inv` along multi-tx Core segments from entry `w.Inv c0`.

### 6.9 Linked insurance and buffer debits

[`insurance_draw`](Percolator/Verify/PromiseCoreDebitFwd.lean#L49) and [`buffer_draw`](Percolator/Verify/PromiseCoreDebitFwd.lean#L50) check by definitional equality that
Core opcodes 9 and 25 share the same computation. [`reaches_transfer`](Percolator/Verify/PromiseCoreDebitFwd.lean#L271) checks the
signer, accounts, authorities and positive amount. All three debit guards are on the Core entry state.
The proof shows that each earlier write preserves the later reads, the mint decimals and the vault bump.
[`dispatch_paid`](Percolator/Verify/PromiseCoreDebitFwd.lean#L420) runs the [signed classic SPL transfer](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/ConstructiveAuto.lean)
with the vault PDA as both source and authority. [`invoke`](Percolator/Verify/PromiseCoreDebitFwd.lean#L958) proves that the caller
gets success, valid writeback and zero additional data allocation. The [SDK frame proof](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CpiSlotEffect.lean)
uses the refreshed memory after the transfer for the final direct-write check.
The [callee layout](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CalleeEntry.lean) comes from the actual nested invocation. The SDK
[recovers the caller certificates](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CalleeSlots.lean) for source, mint and destination
from resolution and the existing slot checks. These supply the uniqueness and original
data lengths needed to carry the checks across the three debit writes.

[`CoreLedger`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L88) and
[`Registered`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L70) supply the pre-transaction `Chain`
accounts, PDA derivations, and registry invariants directly to
[`withdraw_cpi_validates`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1351),
[`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483),
[`instant_withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1679), and
[`delayed_settlement_of_ledger`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1909), eliminating
`DebitInputs`, `CoreRely`, and any marshalled-callee premise for both immediate and delayed exits.
The [SDK packet bounds](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CpiSlotEffect.lean#L495) and
[transfer proof](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CpiSlotEffect.lean#L353) establish the transfer lengths and show that the three debit writes touch only Core-owned records and preserve the token accounts.
A concrete linked withdrawal witness remains open.

### 6.10 Checked contracts

For fixed-size accounts, the [SDK bridge](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/HandlerCertified.lean) derives the commit
bounds from the initial layout and the validated contract. Both checked ABIs cover successful
commit and nonzero rejection at the actual entry stack. [`cancel_checked`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L191)
specializes this to the pinned insurance program. Every halting execution has the success
bit and persistent accounts used in the transaction trace. This requires a checked artifact,
runtime obligations for the serialized input, and an aligned stack pointer with 41 bytes
of room. The proof uses no cross-stack agreement assumption. Construction of the runtime
evidence remains separate.

## 7. Layer 3: companion and six-program promises

### 7.1 LP exit games, vault and insurance

**[`PromiseLpExitGame`](Percolator/Verify/PromiseLpExitGame.lean)** is a small model of one LP leaving a share pool through the queued-exit path
([`Lp`](Percolator/Verify/PromiseLpExitGame.lean#L69), [`attempt`](Percolator/Verify/PromiseLpExitGame.lean#L87)). It now separates **two relies on everybody else, with
two guarantees**:

| Rely | Clauses | Theorem | Guarantee |
|---|---|---|---|
| Progress rely [`ProgressEnv`](Percolator/Verify/PromiseLpExitGame.lean#L99) | (1) nobody else changes this LP's receipt; (2) the timer never moves backwards; (3) nobody adds open initial margin (the matcher is armed reduce-only); (4) nobody burns below this LP's shares. `cash` and `front` are unconstrained | [`queued_exit_bounded_under_losses`](Percolator/Verify/PromiseLpExitGame.lean#L284) | Starting from `.idle`, every play of at least `delay + 3` owner attempts ends withdrawn, within that many charged attempts, paying **at most** the request-time cap (an already-queued state with timer `wait` needs `wait + 1` when `im = 0`, or `wait + 2` when `im > 0`, its `rank`). **No payout floor is claimed** |
| Value rely [`ValueEnv`](Percolator/Verify/PromiseLpExitGame.lean#L108), an alias of [`Env`](Percolator/Verify/PromiseLpExitGame.lean#L105) | `ProgressEnv` plus (5) no dilution: `cash` per share never falls | [`queued_exit_bounded_and_fair`](Percolator/Verify/PromiseLpExitGame.lean#L272) | The same bounded exit, **and** the payout is at least the starting pro-rata cash claim |

Realized trading losses and insurance fronting draws are admissible moves of the progress rely
([`progressEnv_of_loss`](Percolator/Verify/PromiseLpExitGame.lean#L188)): the exit stays bounded under them, but a loss can shrink the payout,
down to zero. They are excluded by clause 5, so the value floor holds only when no such loss occurs. The
bounded-exit contract is proved once for any rely at least as strong as `ProgressEnv`
([`contractOf`](Percolator/Verify/PromiseLpExitGame.lean#L194)) and never uses no-dilution. In both games the model's `derisk` attempt sets open
margin to zero: **that a reducing fill is available is assumed, not proved** (it needs a willing counterparty).

**[`PromiseVaultLp`](Percolator/Verify/PromiseVaultLp.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| No dilution, equity conserved | [`vault_deposit_withdraw_no_dilution`](Percolator/Verify/PromiseVaultLp.lean#L85) | Model ledger [`VaultStep`](Percolator/Verify/PromiseVaultLp.lean#L51) priced by the program's own `pvMintSharesNat` / `pvWithdrawPayoutNat` |
| Genesis bootstrap: an **immediate redemption bound** | [`vault_genesis_bootstrap`](Percolator/Verify/PromiseVaultLp.lean#L100) | Arithmetic over the program's share functions at the mint instant: one share per unit of NAV, and redeeming the minted shares at once pays at most the deposit. Not permanent dead-share ownership accounting |
| 10% / 20% hysteresis headroom | [`vault_hysteresis_headroom`](Percolator/Verify/PromiseVaultLp.lean#L122) | Compiled (forward) for the gate kernel `pvRequireExitGate`, on a `post` state supplied by hypothesis |
| Dust burns pass the gate, **given `equityOf f s < 2 ^ 64`** | [`vault_dust_burn_always_exits`](Percolator/Verify/PromiseVaultLp.lean#L142) | Compiled: gate kernel forward under the non-overflow premise, `handleWithdrawVault` backward |
| Takeover authorization and post-takeover headroom | [`vault_takeover_authorization`](Percolator/Verify/PromiseVaultLp.lean#L194) | Compiled (backward) for `handleVaultTakeoverLiquidate`: the post-takeover state is inside the 10% entry cap, hence has 20% exit-gate headroom. No executable withdrawal transaction |
| Sovereign exit game with payout floor | [`vault_sovereign_exit_game`](Percolator/Verify/PromiseVaultLp.lean#L244) | Model, under the value rely `ValueEnv` (`Env`) |
| Sovereign exit bounded under realized losses | [`vault_sovereign_exit_bounded_under_losses`](Percolator/Verify/PromiseVaultLp.lean#L254) | Model, under `ProgressEnv` only: any loss between attempts is admissible, the exit is bounded and capped, no floor |

The vault ledger `VaultStep` has no loss step: it covers deposits, withdrawals, queue operations and fee
sweeps. Trading losses lower NAV per share and are outside the no-dilution statement. `vault_genesis_bootstrap`
is share arithmetic at the first mint only: nothing proves that the remaining `DEAD_PV_SHARES` stay unowned or
locked afterwards. `vault_dust_burn_always_exits` carries the premise `hFit : equityOf f s < 2 ^ 64`, because
the gate's checked add of capital and locked margin fails on overflow. The takeover theorem proves the vault
side only (a reduce-only vault, its pinned portfolio, post-takeover state at or below the 10% IM entry cap,
which is the 20% exit-gate inequality for payouts up to half of equity). It is headroom on that state; it
does not construct or execute a withdrawal. Whether the victim was liquidatable is checked by Core behind the
CPI and is not restated. The compiled
vault share ledger is **not** shown to refine `VaultStep` (**G4**).

**[`PromiseInsuranceLp`](Percolator/Verify/PromiseInsuranceLp.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| Share conservation, no dilution | [`ins_lp_share_conservation`](Percolator/Verify/PromiseInsuranceLp.lean#L79) | Model over `InsPoolStep`, live traces only |
| The same on compiled traces | [`ins_lp_share_conservation_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L101) | Compiled via `CombinedInsTrace` (serialized transactions, no `accCallerWritable` premise; the steps are deposits, withdrawals and Core's, Op 6 `Forfeit` is not among them yet), assuming how Core's deposit and withdraw calls change the market's cash (not proved for the real Core for every memory layout, §6.8); Core steps enter as `MktInsStepLaw` hypotheses (**G5** — discharged on compiled `Core.dispatch` steps by [`ins_lp_share_conservation_unconditional_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L292) and [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218), alongside [`buf_lp_share_conservation_noBadDebt_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L421) and [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L221), §6.8) |
| Over-fronted / wind-down deposit block | [`RightMarket`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L83) | One serialized call and its commit, within `AgaveTxBounds` and for a called program that obeys the runtime rules (`CpiPolicyNested`): a deposit that succeeds had an active market and, for an insurance pool, no fronted cash |
| Request locks the cap | [`ins_request_locks_cap_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L116) | Compiled (backward) |
| Delayed withdraw pays at most the cap | [`ins_delayed_withdraw_pays_at_most_cap_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L141) | Compiled (backward) on a serialized transaction (no `accCallerWritable` premise), under layout premises and assuming how Core's withdraw call changes the market's cash (not proved for the real Core for every memory layout, §6.8) |
| Delayed exit game | [`ins_delayed_exit_request_cap_fair`](Percolator/Verify/PromiseInsuranceLp.lean#L191) | Model, under the `Env` rely |
| Fronting only moves value between `I` and `F` | [`ins_fronting_and_buffer_conserved`](Percolator/Verify/PromiseInsuranceLp.lean#L204) | Model |

A resolve-sweep writes the fronted receivable `F` off, which is why conservation is stated for live traces. A fronting
draw is not an admissible environment move of the exit game
([`ins_step_admissible`](Percolator/Verify/PromiseInsuranceLp.lean#L172) requires `F` not to grow).

**[`PromiseInsuranceTxSpecs`](Percolator/Verify/PromiseInsuranceTxSpecs.lean) (`#201`).** Compiled (backward). The insurance
and buffer pool `Deposit` and `Withdraw` specs hold on the entry state of a serialized transaction
(`serializeTxWithCpi`, under `AgaveTxBounds`) with no `accCallerWritable` premise. The `Withdraw` specs restate those of
Layer 0; the `Deposit` spec is proved there directly. `Deposit` declares the market writable
([source line](Percolator/Insurance/Impl/DepositDsl.lean#L120)), and `Withdraw` requires it before its Core CPI, which
runs exactly when the payout is positive ([source line](Percolator/Insurance/Impl/InsuranceDsl.lean#L113)). On a serialized
transaction that byte is the market meta's writable flag, which is the pinned caller privilege, so
`accCallerWritable txS mkt = true` follows from the successful run.

| Statement | Theorem | What is still a hypothesis |
|---|---|---|
| `Deposit` of either pool kind: the market is caller-writable, and the deposit refinement holds | [`tx_insDeposit_refines_gen`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L103) | `LiquidityLayout` and the Core deposit CPI contract |
| `Withdraw`: the market is caller-writable whenever the payout is positive | [`tx_withdraw_mktCallerWritable`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L248) | The market link facts (owner, data length, magic, market id) and `InsWithdrawLayoutOk` |
| `Withdraw` refinement, exact payout, the insurance pool step and the buffer pool's Core opcode 25 | [`tx_insWithdraw_refines_gen`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L255), [`tx_withdraw_exact_payout`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L261), [`tx_insWithdraw_refines_insPoolStep`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L264), [`tx_buffer_pool_withdraw_cpi_op25`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L269) | The same market link facts, `InsWithdrawLayoutOk` and the Core withdraw CPI contract |
| `Withdraw` timer gate and pending-request consumption | [`tx_withdraw_timer_gate`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L251), [`tx_withdraw_consumes_pending`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L258) | As in the Layer 0 originals. Serialization fixes the stack bounds, the empty linked-callee list and the CPI handler |

The bare-`SvmState` specs of Layer 0 still carry the premise because of caller-slot aliasing: without the serialized
transaction, the slot's writable byte is not tied to the pinned caller privilege. Both the serialized-transaction
trace layer ([`CombinedInsStep`](Percolator/Verify/AbstractInsuranceSpecsTrace.lean#L47),
[`combinedInsTrace_refines_insPoolTrace`](Percolator/Verify/AbstractInsuranceSpecsTrace.lean#L94)) and the compiled
LP promises ([`ins_lp_share_conservation_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L101),
[`ins_delayed_withdraw_pays_at_most_cap_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L141)) discharge the
caller-writable premise per step from `serializeTxWithCpi` under `AgaveTxBounds`, while retaining their
account-binding, layout, market-link, and Core CPI-contract premises.

#### `Deposit` statements that were removed

When `Deposit` became one declared handler (`#272`), its specs over a bare `SvmState` were deleted. They held for any
memory that the handler accepts. The statements that replace them hold for one instruction of a serialized transaction
within `AgaveTxBounds`, and those in `Audit/InsuranceDeposit.lean` also assume that the called program obeys the
runtime rules (`CpiPolicyNested`, `PinnedUnlinked`). A state that no transaction produces is not covered any more.

| Removed | What covers it now |
|---|---|
| `Kit.depositK_run`, `Kit.deposit_cpi_trace`, `compiled_deposit_pricing_and_cpi` | [`FairPrice`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L56), [`RightMarket`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L83) and [`AsksCoreForPayment`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L94), except for the two facts below |
| `compiled_insDeposit_refines_insPoolStep` | [`moduleInsStep_refines_insPoolTrace`](Percolator/Verify/AbstractInsuranceSpecsTrace.lean#L60), for a pool that has shares, under the same Core contract |
| `depositSpec_of_run`, `compiled_bufferDeposit_growth`, `cpiDepositBuffer_ok` | [`tx_insDeposit_refines_gen`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L103), under the same Core contract |
| `compiled_deposit_minShares_and_latest_startSlot` | [`WaitingTimeRestarts`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L103), without a Core contract |
| `compiled_deposit_binds_marketId`, `ins_blocks_overfronted_or_winddown_deposit`, `ins_deposit_requires_active_and_front_cap` | [`RightMarket`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L83) |
| `insuranceModule_deposit_enforces_ix_len`, `insuranceModule_depositK_rejects_truncated_minShares` | [`NothingLeftOut`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L51): fewer than 17 bytes never succeed, so nine bytes are now refused too. No theorem states the exact error code any more |
| The audit promises `DepositRejectsFrontedOrBadAuth` and `DepositZeroDilutionAndBooks` | The promises of `Audit/InsuranceDeposit.lean`. A deposit that breaks one of their conclusions does not succeed |

Two facts about the call into Core are no longer stated. That the call passes no signer seeds (`inv.seedsLen = 0`):
`AsksCoreForPayment` says instead that only the owner is marked as a signer. This one is to be stated again: a deposit
must never sign with the pool's own address. The code passes no seeds. That the call passes exactly seven account
infos (`inv.infos.length = 7`): `AsksCoreForPayment` fixes the seven account metas, not the number of infos.

### 7.2 Governance, incentives, reward, oracles and matchers

[`PromiseGovernanceAndIncentives`](Percolator/Verify/PromiseGovernanceAndIncentives.lean) and [`PromiseRewardAndOracles`](Percolator/Verify/PromiseRewardAndOracles.lean) are **bundles**. Each promise is one
theorem whose statement is the literal conjunction of Layer 0 theorems, so auditing a bundle means reading the
conjunct list in its docstring. Every conjunct that names a handler is a backward spec.

| Bundle | Where | Contents |
|---|---|---|
| [`gov_lock_vote_unlock_promise`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L143) | Governance | Lock, vote, unlock, close specs plus the escrow exit game [`gov_vote_then_full_exit`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L89); the only **token** CPIs are the lock and unlock transfers |
| [`gov_vote_weight_and_veto_sound`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L150) | Governance | Vote weight, strict majority, veto threshold |
| [`gov_record_lifecycle_sound`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L156) | Governance | `AllocVoteRecord` invokes the System program (a non-token CPI) at the canonical record address; record close cannot reopen a vote |
| [`inc_registry_claim_conserved`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L163) | Incentives | Issuance caps, receipts, timelocked governance application |
| [reward_module_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L26) | RewardModule | Init pins, bid cap, bid/claim checks on parsed accounts, payout arithmetic, Token-2022 extension rejection |
| [oracle_adapter_clamp_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L37) | OracleAdapter | Core Op 4 authority and clamp, adapter pins and staleness |
| [ewma_oracle_clamp_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L46) | EwmaOracle | Step clamp, init pre-state checks, crank terminal step relative to the intermediate CPI state `sC`, after-hours band |
| [matcher_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L58) | Matcher | Authority, quote bounds, discount arithmetic |
| [limit_matcher_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L298) | LimitMatcher | Owner control, trigger direction, OCO cancel and linked fill decrement |
| [oracle_amm_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L309) | OracleAmmMatcher | Init checks with copy fields on intermediate states, read-only allowed-market lookup `ammMarketSlot`, quote bounds, 10% IM entry cap, accepted-feed chain from an existential start state (inside the non-reducing clamp conjunct). No reconfiguration conjunct: the program has no config opcode |

Scope notes that the bundles themselves state:

- **Governance unlock liveness is a model statement.** [`govExit`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L38) is an exit
  game on the escrow ledger. `gov_vote_then_full_exit` connects three steps: a vote
  [`Voted`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L23) `votingEnd s t`, which now requires `s.slot < votingEnd` (the compiled vote
  guard) and so leaves the escrow locked (`t.slot < t.unlockSlot`); an explicit wait
  [`AdvanceSlot`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L29) `t u` with `u.slot ≥ t.unlockSlot` and nothing else changed; then the
  zero-fee exit of the full principal from `u`. The wait is strictly necessary (`t.slot < u.slot` is a
  conclusion). What the compiled unlock does, and that it
  always works when the lock is over, is [`UnlockPaysTheOwner`](Percolator/Governance/Audit/Lock.lean) and
  [`UnlockWorks`](Percolator/Governance/Audit/Lock.lean), and for the whole stake after a wait
  [`gov_staked_voter_exits_after_lock`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L73) (§7.4). They are not linked to this model.
- **"Only token CPIs."** `gov_no_mint_authority_or_treasury` says that init, proposal creation, voting and
  finalization are CPI-free. A lock and an unlock make exactly one call, a transfer by SPL Token
  ([`LockCallsOnlyToken`](Percolator/Governance/Audit/Lock.lean)). `AllocVoteRecord` invokes the System program.
- **Reward claims.** The authorization checks follow the parsed accounts. The pool bound is arithmetic.
- **EwmaOracle.** The init conjunct checks the pre-state only; the terminal conjunct compares against the
  intermediate CPI state `sC`, not the pre-state `s`.
- **OracleAmmMatcher.** The init conjunct states its copy fields on intermediate states. `AmmFeedAccepted`
  starts from an existentially quantified state in the non-reducing clamp conjunct; only
  the reducing clamp anchors the feed chain at the quote's entry state. The quote-body theorem
  `quoteBody_risk_and_header` is not a conjunct of the bundle.
- **Incentives "conservation" is an issuance cap.** Rewards are minted against a schedule, not paid from a
  pre-funded pool.
- **OCO partner decrement.** [`limitMatcher_oco_fill_decrement`](Percolator/Verify/PromiseRewardAndOracles.lean#L166)
  derives the exact saturating subtraction from the final quote. The theorem starts at a successful
  `tryFillOrderSlot` with a valid book, 24 bytes of stack, quote ending before the orders and a
  distinct active linked slot on the offer’s market. A covering fill clears both links.
- **Core funding.** [`core_dispatch_funding_cap`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean#L1041)
  reads price, sign and magnitude at instruction offsets 1, 9 and 10. The nonempty-market bound is
  `distance + magnitude ≤ floor(oldPrice × effectiveBps / 10000)`. The independent
  [`fundingLimit`](Percolator/Verify/AbstractSimpleSpecs.lean#L2204)
  uses the packed rate and elapsed slots capped at ten eight-hour windows. The proof permits
  a flat market to reset only with zero funding. Neither bound establishes feed accuracy.
- Witness: [`gov_exit_witness`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L113) contains the exact hypotheses of `gov_vote_then_full_exit`
  (so it is not vacuous) and shows that a late vote is refused and that a just-voted escrow is still locked.
- Witness: [`companion_kernels_witness`](Percolator/Verify/PromiseRewardAndOracles.lean#L329) evaluates the pure kernels on concrete values.

### 7.3 Six-program composition

[`PromiseCrossProgram6`](Percolator/Verify/PromiseCrossProgram6.lean) defines one ledger [`Percolator6World`](Percolator/Verify/PromiseCrossProgram6.lean#L24) and six step relations.
The six modules are **Core, PercolatorVault, InsuranceModule, RewardModule, GovernanceModule, and
OracleAdapter together with the matchers** (one module). IncentivesModule is not one of the six.

| Result | Theorem | Kind |
|---|---|---|
| All 30 ordered pairs are rely-guarantee compatible | [`percolator6_pairwise_compatible`](Percolator/Verify/PromiseCrossProgram6.lean#L216) | Model |
| Global safety over any interleaving | [`percolator6_global_safety`](Percolator/Verify/PromiseCrossProgram6.lean#L249) | Model, [`GlobalSafe`](Percolator/Verify/PromiseCrossProgram6.lean#L223) |
| No identity steps | [`percolator6_no_identity_step`](Percolator/Verify/PromiseCrossProgram6.lean#L282) | Model: every step of every module changes state |
| Ten-step trace through all six programs | [`percolator6_trace_witness`](Percolator/Verify/PromiseCrossProgram6.lean#L304) | Witness |
| Generic compiled lifts | [`percolator6_compiled_safety`](Percolator/Verify/PromiseCrossProgram6.lean#L257), [`percolator6_compiled_safety_star`](Percolator/Verify/PromiseCrossProgram6.lean#L266) | **Conditional** on six [`RefinesStutterStep`](Percolator/Verify/AbstractWorld.lean#L287) or [`RefinesStep`](Percolator/Verify/AbstractWorld.lean#L242) (`Star`) hypotheses (`#218` / `#220`), discharged for `CompiledPercolator6Step` by [`percolator6_compiled_trace_safe`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L542) |

`Percolator6World` is a ledger of 28 natural numbers. Each step is a concrete, amount-/signer-bounded ledger delta with
its guard (ZERO `coreRebalance`, `#220` Stage 1: `userDeposit`, `userWithdraw`, `insDeposit`, `insWithdraw`,
`depositBuffer`, `withdrawBuffer`, `liqFee`, `claimReward`, `chargeFee`, `front`, `repay`, `settlePayout`,
`settleLoser`, `badDebtCover`, `sweepDustToIns`, `sweepDustToFee`, `sweepOrphanIns`, `sweepOrphanBufToFee`,
`sweepOrphanBufToIns`, `tick`, `vaultTradePnl`, plus `VaultStep.cancel`, `InsStep.cancel`), while preserving
`percolator6_no_identity_step`.
**`percolator6_compiled_safety_star` needs one multi-step forward simulation `RefinesStep … (Star …)` per program,
from the compiled program to its model step** (each concrete step maps to zero, one, or finitely many exact model
steps; `percolator6_compiled_safety` keeps the 1-or-0 `RefinesStutterStep` /
[`rg_lifts_multi_compiled_stutter`](Percolator/Verify/AbstractRelyGuarantee.lean#L182) combinator from `#218`).
**[`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean) (§7.4) discharges this
6-program simulation for `CompiledPercolator6Step` and `MultiProgTxStep` (`#176` / `#206` row A / `#220` Stage 1 &
Stage 2) using `LeanSVM.Verify.OpContractAuto`**: unconditionally on Core (all 21 opcodes via per-opcode `CoreOpSpec`)
and the two matchers, and on `MultiProgTxStep` with **100% pure pre-state `progAdm` (only `InsuranceModule` Op 2 may call Core; ZERO `CoreRely`, ZERO post-state
existential decomposition)** covering non-Core-CPI ops across the five CPI modules in `Prog` (via compiled footprints in
`Promise6ProgCompanionCpi`) and real 2-level linked `InsuranceModule` Op 2 → `Core.dispatch` → SPL v1 (via
`LinkedInsWithdrawPre` in `Promise6ProgLinkedCpi`, with concrete linked `MultiProgTxStep` witness in
`Promise6ProgLinkedWitness`), while remaining companion ops (CPI-invoking and unported CPI-free ops) remain outside `progAdm`, `CompiledPercolator6Step.companion`
retains `CoreRely` for backwards compatibility, and `CoreWorld` refinement `flat_exit_lifts_to_compiled` stays open (gap **G2**).

### 7.4 Compiled `#200` / `#176` files

The first nine files state run, frame, footprint and invariant-preservation facts;
[`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean) together with
[`Promise6ProgCompanionCpi`](Percolator/Verify/Promise6ProgCompanionCpi.lean),
[`Promise6ProgLinkedCpi`](Percolator/Verify/Promise6ProgLinkedCpi.lean),
[`PromiseCrossProgramAudit`](Percolator/Verify/PromiseCrossProgramAudit.lean), and
[`Promise6ProgLinkedWitness`](Percolator/Verify/Promise6ProgLinkedWitness.lean) instantiates `OpContractAuto`
to prove per-opcode forward simulation from `CompiledPercolator6Step` and `MultiProgTxStep` into `Percolator6World`
(`#220` Stage 1 & Stage 2, zero `coreRebalance`, zero `CoreRely` in `progAdm`),
leaving `CoreWorld` refinement open (**G2**). Each file header states what it leaves open.

**Companion backward safety (`#200` items 1, 2, 14):
[`PromiseCompBackwardSafety`](Percolator/Verify/PromiseCompBackwardSafety.lean), with the stack kit
[`PromiseVaultWithdrawStack`](Percolator/Verify/PromiseVaultWithdrawStack.lean).** Each theorem reads a fact out of one
successful run. Accounts are the handler's own parse and cursor chain. No layout or CPI-contract premise is taken.

| Fact | Theorem | Premise besides the run |
|---|---|---|
| Insurance and buffer `Withdraw` enforce `minPayout`: the Core withdraw CPI (run only when `payout > 0`) and the event carry `payout = min live capLimit ≥ minPayout` | [`handleWithdrawK_minPayout_enforced`](Percolator/Verify/PromiseCompBackwardSafety.lean#L30) | None |
| Insurance and buffer `Withdraw` reject below `minPayout` with `IErr.minPayoutNotMet` and roll back `executeChainTxn` unchanged | [`handleWithdrawK_rejects_below_minPayout`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L698) | `Prefix 10`, tag `2`, `9 ≤ ix.size`, query succeeds and `(withdrawCompute v c.slot).eval = .error IErr.minPayoutNotMet` |
| Vault `Withdraw` pays at most the pro-rata share of spot equity: `live = burn * equity / shares` (floor), [`QueuePrice`](Percolator/Verify/PromiseCompBackwardSafety.lean#L132) gives `payout = live` with zero delay and `min live (burn * cap / pending)` otherwise, using the unlocked receipt at the queue check, and `payout ≤ equity`, with `equity` read at the state `loadFreshPvNav` ends in | [`handleWithdrawVault_payout_le_spot_equity`](Percolator/Verify/PromiseCompBackwardSafety.lean#L160) | `304 + 8 * n ≤ stackSp` at entry, `n` the account count. [`withdraw_room`](Percolator/Verify/PromiseVaultWithdrawStack.lean#L158) turns it into the 8 bytes the payout division needs (the model's `stackAlloc` never fails) |
| Vault `Withdraw`, `Deposit` and `CancelWithdraw` need the receipt owner's signature on this program's receipt | [`pvWithdraw_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L360), [`pvDeposit_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L378), [`pvCancel_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L401) | None |
| LimitMatcher `CancelAll` needs the book owner's signature | [`limitMatcher_cancelAll_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L422) | None |

**Governance forward exit (`#200` G3):** [`UnlockWorks`](Percolator/Governance/Audit/Lock.lean) says that the owner of an escrow can
always take out any part of its coins when the lock is over, with the accounts and the balances that SPL Token asks
for (`SplTransferFacts`), and [`UnlockPaysTheOwner`](Percolator/Governance/Audit/Lock.lean) says what that instruction did.
[`LockWorks`](Percolator/Governance/Audit/Lock.lean) is the same for a lock.
[`gov_unlock_step`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L40) and [`gov_staked_voter_exits_after_lock`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L73)
derive the exit of a staked voter from them: wait until the lock is over, then one transaction that only the owner
signs pays the whole stake. The accounts and balances are the premise [`UnlockReady`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L18).

- Nothing proves that the token account that receives the coins is owned by the escrow owner, who chose it and signed.
- Governance Ops 4 and 7, Incentives Ops 6 and 7 and RewardModule Ops 2 and 3 remain open here.

**Claim dispatch under classic SPL checks (G3).** Both results start from serialized input with authorization,
account layout, stack and arithmetic premises. The runtime checks apply at the constructed invocation state.
Deriving all those checks from the original accounts and proving ledger commit remain open.

- Incentives Op 3. [`claim_prefix`](Percolator/Verify/PromiseIncentiveClaim.lean#L93) checks the deadline, writes the claimed flag and
  updates the total minted at an intermediate state. [`claim_epoch`](Percolator/Verify/PromiseIncentiveClaim.lean#L185) uses the SDK's [`stage`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/SignedMint.lean#L118)
  to stage the exact nine bytes for `MintTo` with `floor(score × cap / total)` units. Under direct execution,
  no CPI baseline, checked privileges, account resolution, disjoint spans, initialized accounts, authority,
  mint linkage, budget and overflow checks, [`MintReady.paid`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/SignedMint.lean#L217) proves the call succeeds.
  Supply and destination balance increase by that many units relative to the staged state.
- RewardModule Op 4. [`claim_reaches_transfer`](Percolator/Verify/PromiseRewardClaimFwd.lean#L315) reaches the transfer for a positive quote,
  updates the counters including final-claim dust, closes the receipt and refunds its rent.
  [`paying_claim`](Percolator/Verify/PromiseRewardClaimFwd.lean#L442) uses the SDK's transfer inputs and PDA derivation at that state to prove dispatch,
  preservation of those writes, the log and both token balance changes relative to the original input.

**Forward certified-ELF headlines (`#200` item 15, `#206` G6 lift):
[`PromiseCertifiedForward`](Percolator/Verify/PromiseCertifiedForward.lean).**
[`routes_dispatch_ok`](Percolator/Verify/PromiseCertifiedForward.lean#L93) shows that a success of any handler the
target routes to ([`Routes`](Percolator/Verify/PromiseCertifiedForward.lean#L53)) is a success of the target's
`dispatch`. The routes are Core's 21 `LiveOp`s, the 60 companion opcode rows of
[`table`](Percolator/Verify/PromiseCertifiedForward.lean#L39) and `EvilMatcher.handleEvil`: 80 opcode routes over 11
dispatching programs. [`companion_table`](Percolator/Verify/PromiseCertifiedForward.lean#L61)
checks unique opcodes and definitional equality to each companion dispatcher.
[`dispatch_iff_routes`](Percolator/Verify/PromiseCertifiedForward.lean#L71) proves the converse for all 12 targets.
Every successful dispatch has a listed handler with the same post-state. Seven lifts take a
**handler success** to the
checked ELF, which halts with return code `0`, never traps, is deterministic and agrees with the handler post-state on
account memory and host observation ([`certified_handler_forward`](Percolator/Verify/PromiseCertifiedForward.lean#L114),
[`certified_handler_forward_direct`](Percolator/Verify/PromiseCertifiedForward.lean#L123)) or commits exactly its
`commitTx` image ([`certified_handler_forward_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L141),
[`certified_handler_forward_canonical_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L165),
[`certified_handler_forward_replay_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L189),
[`certified_handler_forward_direct_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L217),
[`certified_handler_forward_direct_replay_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L235)).
Section 3 lifts these to protocol traces of the checked Core ELF with **no `WaveHandlers` premise**:
[`CertifiedCoreExec`](Percolator/Verify/PromiseCertifiedForward.lean#L276) bundles a halting, fault-free run of the
checked Core ELF with the assumed cursor-scratch runtime obligations, `StackSpAccAgreement`, `CommitSlotsInAccMem`,
and the transaction-level `typed_of_exec` premises (`AgaveTxBounds`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`,
`ExtendedSignerOk`, `w.TxVaultScope`). By determinism,
[`certified_core_exec_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L293) identifies the committed chain with
`executeChainTxnWithCpi`, lifting to [`certified_core_exec_typed_step`](Percolator/Verify/PromiseCertifiedForward.lean#L308)
and [`certified_core_exec_6prog_step`](Percolator/Verify/PromiseCertifiedForward.lean#L316). Over any
[`CertifiedCoreTrace`](Percolator/Verify/PromiseCertifiedForward.lean#L324) of checked Core ELF runs and idle steps,
[`certified_core_trace_preserves_globalInv`](Percolator/Verify/PromiseCertifiedForward.lean#L348) and
[`certified_core_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCertifiedForward.lean#L356) derive `w.Inv`,
frozen authorities and rules, and the five-opcode outflow restriction unconditionally (`core_wave_handlers` of §6.7 is
instantiated internally).

- Every lift starts from a handler success. This file restores no forward-existence theorem.
- The `CheckedArtifact` (or replay certificate with `SourceCorrespondenceOn`), the per-input runtime obligations,
  `CommitSlotsInAccMem` and, for the canonical-stack lift, `StackSpAccAgreement` are hypotheses. None is
  constructed (gap **G6**).

**Token-2022 custody along traces (`#180`, `#200`, `#250`):
[`PromiseToken2022Trace`](Percolator/Verify/PromiseToken2022Trace.lean).** Idle steps keep the Token-2022 invariant
([`tick_preserves`](Percolator/Verify/PromiseToken2022Trace.lean#L71),
[`foreign_preserves`](Percolator/Verify/PromiseToken2022Trace.lean#L87),
[`issuer_preserves`](Percolator/Verify/PromiseToken2022Trace.lean#L94)). In strict mode (`allowKyc = false`) an accepted
collateral mint has no freeze authority and is either a base 82-byte mint or carries none of the 13 denied
extensions ([`collateral_mint_custody_safe`](Percolator/Verify/PromiseToken2022Trace.lean#L109)); in KYC mode
(`allowKyc = true`) `PermanentDelegate` (`ty = 12`) is still unconditionally rejected
([`collateral_mint_kyc_rejects_permanentDelegate`](Percolator/Verify/PromiseToken2022Trace.lean#L126)). The two
`TransferChecked` helpers commit the exact debit, credit, sum, and verbatim TLV bytes `165..size-1` on both 165-byte
base accounts and real 170-byte `ImmutableOwner` ATAs for distinct non-duplicate source/destination slots
(`hSrcDst : src ≠ dst`, from which `hDistinct : b.key src ≠ b.key dst` is derived via `nd`)
([`tokenTransferChecked_token2022_exact_delta`](Percolator/Verify/PromiseToken2022Trace.lean#L207),
[`tokenTransferChecked_token2022_exact_delta_and_tlv`](Percolator/Verify/PromiseToken2022Trace.lean#L200),
[`tokenTransferCheckedSigned_token2022_exact_delta`](Percolator/Verify/PromiseToken2022Trace.lean#L222),
[`tokenTransferCheckedSigned_token2022_exact_delta_and_tlv`](Percolator/Verify/PromiseToken2022Trace.lean#L214)), with
concrete 170-byte `ImmutableOwner` ATA deposit/withdraw witnesses
([`ata170_deposit_cpi_witness`](Percolator/Verify/PromiseToken2022Trace.lean#L434),
[`ata170_withdraw_cpi_witness`](Percolator/Verify/PromiseToken2022Trace.lean#L491)) and honest rejection witnesses for
unsupported `CpiGuard` (`ty = 11`) and `MemoTransfer` (`ty = 8`) accounts
([`ata170_cpiguard_and_memotransfer_reverts`](Percolator/Verify/PromiseToken2022Trace.lean#L550)).
[`Token2022Trace`](Percolator/Verify/PromiseToken2022Trace.lean#L262) embeds in the compiled `ProgramAgaveTrace`
([`Token2022Trace.toAgave`](Percolator/Verify/PromiseToken2022Trace.lean#L267)), and the invariant and custody hold at
the end of every such trace ([`token2022_trace_preserves_globalInv`](Percolator/Verify/PromiseToken2022Trace.lean#L294),
[`token2022_trace_custody`](Percolator/Verify/PromiseToken2022Trace.lean#L314)).

- **The invariant and custody trace theorems (`token2022_trace_preserves_globalInv`, `token2022_trace_custody`) are relative to [`Token2022HandlerPres`](Percolator/Verify/PromiseToken2022Trace.lean#L236)**,
  per-opcode preservation by successful handler runs inside a caller-chosen scope (`Token2022Trace.toAgave` needs no preservation hypothesis). `Token2022HandlerPres` is not discharged (gap **G11**).
  The witness [`witness_trace`](Percolator/Verify/PromiseToken2022Trace.lean#L348) uses the empty scope, where the
  interface is trivial.
- [`IssuerRule`](Percolator/Verify/PromiseToken2022Trace.lean#L67) is a model of the external Token-2022 program on the
  vault token account. It has no permanent-delegate debit (matching the unconditional `PermanentDelegate` rejection at
  `InitDex`), while the link between `IssuerRule` and the mint guard remains a modeling boundary.

**Linked CPI into compiled Core (`#176`): [`PromiseLinkedCoreCpi`](Percolator/Verify/PromiseLinkedCoreCpi.lean).** Every
theorem assumes the registry runs `Core.dispatch` for the invoked program id (`reg pid = some Core.dispatch`).

| Item | Theorem | Extra premise |
|---|---|---|
| A successful CPI ran `Core.dispatch` on the marshalled callee state, the handler named by the caller's opcode byte ran, and the proposed caller memory is the committed writeback of that run | [`linked_core_cpi_run`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L76), [`linked_core_cpi_handler`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L117) | None |
| For `WithdrawInsurance` (9) and `WithdrawBuffer` (25) the amount is at most the cash word of the caller's market account | [`linked_core_withdraw_allowed`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L158) | The premises of `CoreWithdrawCpiContract` |
| Caller words of a writable account before and after the CPI are the callee's words before and after `Core.dispatch` | [`linked_core_slot_words`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L179) | `CpiSlotsGeom` and distinct resolved keys |
| Caller bytes outside the writable account infos are unchanged | [`linked_core_cpi_frame`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L197) | None |

- No theorem constructs a successful CPI. At depth `d = 0` the nested handler rejects every CPI, so the statements
  hold vacuously for the six transfer opcodes there.
- [`linked_core_cash`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L291) proves the four cash changes for opcodes
  8, 9, 24 and 25. The amount is positive, arithmetic is checked, and fronted insurance and status survive.
  It assumes a nonwrapping nine-byte instruction, distinct resolved keys, slot geometry, a writable market
  of sufficient size, Core distinct from Token-2022 and `CpiPolicyAgave` for the nested handler.
  [`linked_core_cash_writeback`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L448) proves the result on the caller side
  of the signed invocation when that info was passed and is Core-owned. [`CashEffect.commit`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L485)
  lifts this to the live account selected by the transaction, via [`commitEffect`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CpiSlotEffect.lean#L654).
  The slot must be canonical and writable with enough data. The caller must preserve market data
  outside that CPI, retain the owner and length, and finish with nonzero lamports.
  [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) derives the caller frame and commits all four effects for withdrawals (§7.5).
  The universal CPI contracts quantify over arbitrary caller memory
  without those layout guarantees. Collateral operations 6 and 7 have the dispatch and frame guarantees.

**Companion write footprints (`#176`):
[`PromiseCompanionFootprints`](Percolator/Verify/PromiseCompanionFootprints.lean).** The first part builds the
`OwnData` / `HandlerFoot` kit on top of `LeanSVM.Verify.TxCpiFrameAuto.ActFrame` (`rec_close` and `foot_go`):
[`OwnData`](Percolator/Verify/PromiseCompanionFootprints.lean#L44),
[`HandlerFoot`](Percolator/Verify/PromiseCompanionFootprints.lean#L202), and the lift through `commitTx`
([`HandlerFoot.kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L257),
[`HandlerFoot.txPreserves`](Percolator/Verify/PromiseCompanionFootprints.lean#L273),
[`HandlerFoot.exec`](Percolator/Verify/PromiseCompanionFootprints.lean#L277)). It is applied to all six opcodes of
compiled `LimitMatcher.dispatch`: [`limitMatcher_dispatch_foot`](Percolator/Verify/PromiseCompanionFootprints.lean#L435)
(a successful dispatch with `2048 ≤ stackSp` writes only data bytes of real non-duplicate slots owned by the matcher,
and its own stack), and [`limitMatcher_foreign_kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L448),
[`limitMatcher_exec_foreign_kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L452) (every pre-existing account
owned by another program is equal before and after a top-level transaction), and to all four opcodes of compiled
`OracleAmmMatcher.dispatch` (0, 2, 3 and 4):
[`oracleAmm_dispatch_foot`](Percolator/Verify/PromiseCompanionFootprints.lean#L677),
[`oracleAmm_dispatch_foreign_kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L689) and
[`oracleAmm_exec_foreign_kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L694). Both account-database
statements assume `AgaveTxBounds` and `CpiPolicyAgave`. The generic CPI write wall at the
`sysInvokeSignedC` level, for an **arbitrary** CPI handler, lives in `LeanSVM.Verify.TxCpiWallAuto`:
`LeanSVM.Verify.TxCpiWallAuto.cpi_wall` (every byte a successful CPI changes lies in the
window of an active, pointer-pinned, callee-writable account info),
`LeanSVM.Verify.TxCpiWallAuto.cpi_wall_direct` (with no linked callee, a changed byte lies
in a writable info's lamports cell or in the window of a writable info owned by the callee) and
`LeanSVM.Verify.TxCpiWallAuto.cpi_keeps_meta`.

- `HandlerFootLam` lets a close write the owner and length of the program's own slots, if each such slot keeps its owner or
  ends without data.
- `OwnData` has no CPI write window, so a `HandlerFoot` / `HandlerFootLam` holds for non-Core-CPI companion ops only.
  **Covered non-Core-CPI opcodes of the five CPI-bearing `Prog` modules now have compiled footprint theorems
  discharging `CoreRely`** (`Promise6ProgCompanionSteps`, `Promise6ProgGovIncSteps`, `Promise6ProgGovIncExtra`,
  `Promise6ProgCompanionCpi`: `InsuranceModule` Ops 3/4/5, `PercolatorVault` Ops 5/6, `RewardModule` Op 0,
  `GovernanceModule` Ops 0/3/4/5/10, `IncentivesModule` Ops 1/8).
  CPI-invoking companion opcodes do not have `HandlerFoot` (`cpi_wall` is the CPI ingredient only; for `InsuranceModule`
  Op 2, the 2-level linked Core CPI is handled directly via `LinkedInsWithdrawPre` /
  `linkedInsWithdraw_preserves_inv_and_buckets`).
- `cpi_wall_direct` is a statement per changed byte. That an info owned by anyone else gets at most its lamports
  cell changed also needs its cells to be disjoint from every other active info's window, which is not proved.
- Accounts absent before the transaction are not covered
  ([`ForeignKept`](Percolator/Verify/PromiseCompanionFootprints.lean#L220)).
- A footprint is a frame fact. It is not a refinement of the `Percolator6World` matcher step.

**Compiled rely-guarantee assembly (`#176`): [`Promise6ProgRg`](Percolator/Verify/Promise6ProgRg.lean).**
[`CompiledPercolator6Trace`](Percolator/Verify/Promise6ProgRg.lean#L268) is an arbitrary interleaving of transactions,
each `executeChainTxnWithCpi` of a real compiled entrypoint: `Core.dispatch`, `LimitMatcher.dispatch`,
`OracleAmmMatcher.dispatch` and the five CPI-bearing modules `InsuranceModule`, `PercolatorVault`, `IncentivesModule`,
`GovernanceModule` and `RewardModule` ([`Prog`](Percolator/Verify/Promise6ProgRg.lean#L138), eight programs.
`OracleAdapter` and `EwmaOracle` are not included). No constructor is a stub or a modelled step.

| Result | Theorem | What is assumed |
|---|---|---|
| Along any such trace from an invariant state, `w.Inv` holds at the end and Core's authorities and rules stay frozen | [`compiled_6prog_trace_preserves_core_inv`](Percolator/Verify/Promise6ProgRg.lean#L293) | The per-step premises of the trace (below). No `WaveHandlers` hypothesis: Core steps use `core_wave_handlers` (§6.7) |
| At the end the five buckets equal the ledger vault balance, the vault token account backs it, and every logged step that debited the vault token account is a `Core.dispatch` transaction | [`compiled_6prog_trace_vault_custody`](Percolator/Verify/Promise6ProgRg.lean#L300) | Same |
| Each matcher transaction is an `AgaveExternalIxStep`, successful or reverted, for any CPI handler | [`limitMatcher_external`](Percolator/Verify/Promise6ProgRg.lean#L118), [`oracleAmm_external`](Percolator/Verify/Promise6ProgRg.lean#L125) (from [`foot_external`](Percolator/Verify/Promise6ProgRg.lean#L97)) | `AgaveTxBounds`, and a program id that is not the System program and not SPL Token v1 |
| The trace relation is inhabited for every schedule of the eight programs | [`witness_trace`](Percolator/Verify/Promise6ProgRg.lean#L385), [`witness_end`](Percolator/Verify/Promise6ProgRg.lean#L392) on [`witness_inv`](Percolator/Verify/Promise6ProgRg.lean#L320) | Closed |

- **Unconditional on Core and on the two matchers; Agave owner check (`AgaveNoCoreCpi`) on `companionNonCpi` and
  `CoreRely` on the legacy `.companion` path.** A Core step carries the
  premises of `typed_of_exec` (`AgaveTxBounds`, the CPI policy, the Token-2022 guard, the signer policy and the vault
  seed scope). A matcher step carries `AgaveTxBounds` and a program id that is not Core's, the System program or SPL
  Token v1. For the five CPI-bearing companion programs, `CompiledPercolator6Step.companionNonCpi` takes the Agave
  owner-check premise [`AgaveNoCoreCpi`](Percolator/Verify/Promise6ProgRg.lean#L182) and derives
  [`CoreRely`](Percolator/Verify/Promise6ProgRg.lean#L163) once via
  [`agaveOwnerCheck_implies_coreRely`](Percolator/Verify/Promise6ProgRg.lean#L187) (used by `witness_step`,
  `queue_refines`, and `local_step`). The legacy `CompiledPercolator6Step.companion` constructor retains `CoreRely` as
  a general compatibility path (used by `contract_step`). On `MultiProgTxStep` (`Promise6ProgCompiledRefinement`
  below), non-Core-CPI ops of the five `Prog` companions discharge `AgaveNoCoreCpi` from compiled handler footprints,
  while linked `InsuranceModule` Op 2 uses purely pre-state `LinkedInsWithdrawPre`. `CoreRely` is implied by every
  `AgaveExternalIxStep` of another program
  ([`coreRely_of_external`](Percolator/Verify/Promise6ProgRg.lean#L173)) and by every step that keeps the account map
  ([`coreRely_of_accts_eq`](Percolator/Verify/Promise6ProgRg.lean#L166)).
- **Not covered in `Promise6ProgRg` alone:** a linked companion transaction whose CPI mutates Core account data fails
  `CoreRely`. On `MultiProgTxStep` below, real 2-level linked `InsuranceModule` Op 2 (`Withdraw`) → `Core.dispatch` →
  SPL v1 IS covered via purely pre-state `LinkedInsWithdrawPre` (`Promise6ProgLinkedCpi`, concrete witness in
  `Promise6ProgLinkedWitness`), while other CPI-invoking companion ops (e.g., paying `WithdrawVault` through Core CPI)
  remain outside `progAdm`.
- The `Promise6ProgRg` witness uses transactions with no accounts, which commit nothing (showing joint satisfiability);
  concrete money-moving witnesses live in [`compiled_6prog_refinement_witness`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L745)
  (Core Op 7 `WithdrawCollateral 40` + `LimitMatcher`) and [`insurance_linked_multiProg_witness`](Percolator/Verify/Promise6ProgLinkedWitness.lean#L262)
  (2-level linked `InsuranceModule` Op 2 → `Core` Op 9 → SPL v1 debiting `10_000 → 7_500`).
- On its own this is an invariant-preservation result; [`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean)
  below lifts `CompiledPercolator6Step` and `MultiProgTxStep` traces through `percolator6_compiled_safety_star` (§7.3)
  using `OpContractAuto` (with ZERO `CoreRely` in `progAdm`, while `CoreWorld` refinement remains **G2**).

**Compiled 6-program per-opcode refinement (`#176` / `#206` row A / `#220` Stage 1 & Stage 2):
[`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean).** Uses
`LeanSVM.Verify.OpContractAuto` (`OpContract`, `TxStep`, `MultiProgTxStep`, `OpContract.dispatch_inv`,
`OpContract.refines_star`, `OpContractAuto.multiProg_refines_star`, `OpContractAuto.multiProg_preserves_inv`) to
discharge [`percolator6_compiled_safety_star`](Percolator/Verify/PromiseCrossProgram6.lean#L266) across
[`CompiledPercolator6Step`](Percolator/Verify/Promise6ProgRg.lean#L212) and `MultiProgTxStep` traces via the
relational abstraction [`Percolator6ChainRel`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L302).

| Theorem | Statement |
|---|---|
| [`CoreBodySpec`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L65), [`CoreOpSpec`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L71) | Exact per-opcode post-state relation (no catch-all) covering explicit 21-opcode `opAuth`, `isTrackedDex`-guarded non-stuttering vault `VaultOpSpec` (ops 6–9, 21, 24–25), `DexBucketsEq` for simple ops, `SweepTrace` for Op 16, residual-only `ClaimResolvedDexRel` (`fromIns = 0`) for Op 17, `DexBucketsRel (opDexOk ix o)` for Ops 10/11/13/23 and `DexBucketsRel (liqDexOk ix)` for Op 12 (with existential bucket-conserving amounts for `DexStep.realizePnl`/`DexStep.liqFee`; exact fronted-PnL split lives in `AbstractKernelSpecs.realizeFrontedPnl_spec` while liquidation fee-cap coverage relative to existential `maxFee` lives in `AbstractTradeAndLiqSpecs`), `StepFacts`, unchanged `slot`, and both `MktInsStepLaw` & `MktBufStepLaw` |
| [`coreOpContract`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L121), [`core_invalid_op_fails`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L135) | `OpContract w.progId Percolator.Core.dispatch op` across all 21 live Core opcodes directly from `core_wave_handlers` (zero `WaveHandlers` premise), `core_dispatch_mktInsStepLaw` and `core_dispatch_mktBufStepLaw`; invalid opcodes fail vacuously |
| [`core_txTrace_inv`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L141), [`core_txTrace_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L501) | Whole-trace `w.Inv` preservation and `Star (stepOf cap 0)` refinement over `OpContractAuto.TxStep` traces of `Core.dispatch` via opcode-indexed [`CoreOpStep`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L203) (`core_committed_opStep`, `core_committed_sim`, ZERO `coreRebalance`, ZERO `lowerVNav`, arbitrary `0 ≤ s.vNav ≤ s.userCash` via `CoreStep.vaultTradePnl`) |
| [`core_compiled_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L509), [`noncore_compiled_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L525) | [`core_compiled_refines_opStep`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L476) + `RefinesStep … (AbstractTrace …)`: all 21 Core opcodes + reverted txs (exact `CoreOpStep` transitions), `LimitMatcher`/`OracleAmmMatcher` unconditional, non-CPI companion arms via [`AgaveNoCoreCpi`](Percolator/Verify/Promise6ProgRg.lean#L182) / [`agaveOwnerCheck_implies_coreRely`](Percolator/Verify/Promise6ProgRg.lean#L187) (`companionNonCpi`, zero `CoreRely`), and `companion` under `CoreRely` as a general `CoreRely`-based compatibility path |
| [`percolator6_compiled_trace_safe`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L542) | Every finite compiled trace of `CompiledPercolator6Step` ends in a state whose abstraction satisfies `GlobalSafe`, `bucketSum sₙ = sₙ.coreVault`, and `sₙ.coreVault ≤ w.splBal cₙ` (0 `WaveHandlers` or `RefinesStep` premise) |
| [`progAdm`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L569), [`percolator6_multiProg_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L695), [`percolator6_multiProg_preserves_inv`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L702), [`percolator6_multiProg_preserves_c13`](Percolator/Verify/PromiseCrossProgramAudit.lean#L573) | Multi-program `MultiProgTxStep` trace refinement, `GlobalSafe`, and Core C13 (`dexBucketVaultSolvent`) preservation with **100% pure pre-state `progAdm` (ZERO `CoreRely`, ZERO post-state existential decomposition)**: covered non-Core-CPI companion ops across the 5 `Prog` CPI modules discharged directly from compiled footprints ([`companion_nonCpi_coreRely`](Percolator/Verify/Promise6ProgCompanionCpi.lean#L261): Insurance 3/4/5, Vault 5/6, Reward 0, Governance 0/3/4/5/10, Incentives 1/8, plus empty/invalid), and real 2-level linked `InsuranceModule` Op 2 → `Core.dispatch` → SPL v1 via purely pre-state [`LinkedInsWithdrawPre`](Percolator/Verify/Promise6ProgLinkedCpi.lean#L43) ([`linkedInsWithdraw_preserves_inv_and_buckets`](Percolator/Verify/Promise6ProgLinkedCpi.lean#L463), emitting `CoreStep.insWithdraw`/`CoreStep.withdrawBuffer`) |
| [`compiled_6prog_refinement_witness`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L745), [`insurance_linked_multiProg_witness`](Percolator/Verify/Promise6ProgLinkedWitness.lean#L262), [`insuranceWithdrawLinkedCoreCpiPreservesC13AndClaim_proved`](Percolator/Verify/PromiseCrossProgramAudit.lean#L404), [`insuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV_proved`](Percolator/Verify/PromiseCrossProgramAudit.lean#L542) | Closed witnesses + universal cross-program audit promise ([`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim`](Percolator/Audit/CrossProgramCustody.lean#L137), pinned numerical witness [`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV`](Percolator/Audit/CrossProgramCustody.lean#L160)): compiled Core Op 7 `WithdrawCollateral 40` + `LimitMatcher`, and real 2-level compiled `InsuranceModule.dispatch` Op 2 → `Core.dispatch` Op 9 → SPL Token v1 inside `MultiProgTxStep` (`10_000 → 7_500`, `c₁ ≠ c₀`) preserving Core C13 + depositor claim |

- **Honest scope:** `Percolator6ChainRel` pins the 6 Core DEX buckets + `slot` + `s.iReserved = 0` (matching on-chain
  `InsuranceModule`'s cap-only queue `c = 0`, as compiled `Core` has no `iReserved` field) with unconstrained `0 ≤ s.vNav ≤ s.userCash` (adjusted via
  `CoreStep.vaultTradePnl`, ZERO `coreRebalance`, ZERO `lowerVNav`); `progAdm` is **100% pure pre-state (ZERO `CoreRely`,
  ZERO post-state existential decomposition)** covering all 21 Core opcodes, both matchers unconditionally, covered
  non-Core-CPI ops of all five `Prog` CPI modules via compiled footprints, and 2-level linked `InsuranceModule` Op 2 via
  `LinkedInsWithdrawPre`. Remaining companion ops (both CPI-invoking ops and unported CPI-free ops such as Governance Ops 7–9 and
  Incentives Ops 0/2/4/6/7: Vault Ops 0–4/7–9, Insurance Ops 0–1, Reward Ops 1–4, Governance Ops 1/2/6–9, Incentives Ops 0/2–7, OracleAdapter Op 1, EwmaOracle Op 1) remain outside `progAdm`;
  `CompiledPercolator6Step.companionNonCpi` discharges non-CPI arms via the single Agave owner-check lemma `agaveOwnerCheck_implies_coreRely` (zero `CoreRely`), while `CompiledPercolator6Step.companion` retains `CoreRely` as a general `CoreRely`-based compatibility path; and non-Core `W` fields carry from
  `GlobalSafe s₀`.

### 7.5 Delayed-exit forward files (four files, `#200` G3)

These files are forward (`#203` ask 1 folded the earlier eight leaves into them, on one shared kit and the
handlers' own typed accessors). Each queue headline is a committed `ConstructiveExitAuto.ExitStep` (or an `ExitTrace` of
them) of compiled `dispatch`, over any chain and `LocalTxSetup`. `ExitStep` runs under `serializeTx`, so every CPI
goes to `defaultCpiHandler` (System and SPL Token only) and a transaction that needs the Core CPI is out of reach.

**Shared SDK rules in [`ExitViewAuto`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/ExitViewAuto.lean).** One clock rule
([`fwd_clock`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/ExitViewAuto.lean#L21)), one `mulDiv64` rule and its exit-cap payout form
([`fwd_md`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/ExitViewAuto.lean#L40),
[`fwd_payout`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/ExitViewAuto.lean#L71)), and the readbacks through typed account views.

**InsuranceModule, insurance and buffer pools:
[`PromiseInsBufDelayedExitFwd`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean)**.

**Request contract.** The [declared request](Percolator/Insurance/Impl/RequestDsl.lean) computes the quote,
checks the unlock slot and declares four writes. The [SDK validator](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/QueryUpdate.lean)
uses the same action for the executable and the model.
[`request_refines`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L288) proves exact commit or rollback for every
opcode 4 instruction with at least the four required accounts. More than four accounts are refused.
[`QueueShape`](Percolator/Verify/InsuranceContract.lean#L29) leaves every writable flag and the suffix free for both
opcodes, and a success implies that the suffix is empty. The signer list is independent. In particular the owner may sign as a writable fee payer.
The two transactions in [`ins_buf_cancel_and_rerequest_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L370)
can have different flags. Both use distinct keys and need a writable receipt and
funding for writable accounts. The outcome, trace step and binary theorems only require the
[SDK prefix condition](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/StrictInput.lean) on account shape. Transaction bounds hold and
the required keys are distinct.
[`request_dispatch`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L251) identifies the declared handler with
the dispatched run. [`request_forward`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L313) proves its exact receipt update.
This includes short instructions, arithmetic errors, and the refusal of closed or replaced markets.
[`request_step`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L1019) carries both outcomes into the ledger.
[`request_checked`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L298) relates the pinned ELF to the same database
and success bit, assuming a checked artifact, runtime obligations and an aligned entry stack
with 41 bytes of room. The binary evidence must still be supplied.

[`RequestReady`](Percolator/Verify/InsuranceContract.lean#L263) collects the layout,
balance and arithmetic assumptions with no `I + F < 2^64` overflow premise (`#238`):
the quote saturates `mkt.insurance + mkt.insFronted` at `u64::MAX`
([`satAdd64_ge_left`](Percolator/Verify/InsuranceContract.lean#L239),
[`nav_ok_overflow_saturates`](Percolator/Verify/InsuranceContract.lean#L342)). This applies to withdrawal requests only.
`Deposit` refuses an insurance pool while `F > 0`, so it never adds the two and prices shares on the liquid cash alone.
[`request_enabled`](Percolator/Verify/InsuranceContract.lean#L463) reduces success
to a writable receipt, owner authorization, no pending request and no extra accounts, and [`price`](Percolator/Verify/InsuranceContract.lean#L418) gives
the exact pending shares, slots and cap. A request is refused when the market is closed, too short or no longer
matches the pool, and when the shares are worth nothing ([`OnlyTheOwner`](Percolator/Insurance/Audit/InsuranceRequest.lean#L44), [`RequestIsQueued`](Percolator/Insurance/Audit/InsuranceRequest.lean#L55)).
Such shares can be given up with Op 6 ([`OwnerCanForfeit`](Percolator/Insurance/Audit/InsuranceForfeit.lean#L74)).

**Direct account mapping.** [Withdraw](Percolator/Insurance/Impl/InsuranceDsl.lean#L224) checks the owner and data
length before reading the market magic or identifier. If the market is missing or short, it uses zero
without reading a market field. [RequestWithdraw](Percolator/Insurance/Impl/RequestDsl.lean#L69) refuses such a market. [`withdraw_bounded`](Percolator/Verify/InsuranceContract.lean#L637) proves the read bounds across all
paths and [`withdraw_reaped_zero`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L622) proves zero
payout for absent markets. The [runner](svm-runner/src/main.rs#L2142) installs all
258 active mainnet gates known to Agave 4.3.2 at finalized slot 483181481 before loading builtins.
[Test 75](svm-runner/src/boring_tests.rs#L15141) checks that a new request is refused after closure,
that Op 6 gives the shares up and Op 3 recovers the rent, and that a request from before the closure still burns
its shares for a payout of zero. It also checks short Core-owned markets. These executions do not
discharge the binary runtime obligations.

[`request_bounded`](Percolator/Insurance/Proofs/RequestRun.lean#L28), [`close_bounded`](Percolator/Verify/InsuranceContract.lean#L531), and [`bounded`](Percolator/Verify/PromiseWindDown.lean#L65) prove
that the queries read within the mapped account data on every executed path, including errors.
The [SDK validator](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/QueryUpdate.lean) requires these bounds. The [account region model](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/AccountRegion.lean)
separates mapped bytes from reserved capacity and limits store growth by ownership, write permission
and the transaction budget. These updates require no growth. The general `SvmState` memory model
still gives total reads. The ELF transfer still assumes `CheckedCursorRuntimeObligations`.

**CloseReceipt contract.** [CloseReceipt](Percolator/Insurance/Impl/InsuranceDsl.lean#L268) (`Op 3`) runs clock-free on
[`Query.Close`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/QueryClose.lean) (`runNoClock`).
[`close_bounded`](Percolator/Verify/InsuranceContract.lean#L531) proves every read stays in bounds on all paths,
[`close_refines`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L451) proves exact commit or rollback for any
two required accounts plus trailing accounts, [`close_step_reaped`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L459)
proves an enabled closure reaps the receipt to `none`, [`close_rent_reclaimed`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L475)
proves `owner` receives the exact receipt lamports when funded, [`closed_empty`](Percolator/Verify/ClosedAccount.lean#L33)
proves the address holds nothing right after the instruction, [`close_alias`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L494)
proves aliased `receipt = owner` rejects with `PErr.aliasedAccounts` and leaves the chain unchanged,
[`close_step_ledger`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L509) preserves `LedgerFunds`, and
[`close_checked`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L519) transfers the contract to the pinned ELF
given a checked artifact and runtime obligations.

**Withdraw contract (Op 2, `Query.CpiUpdate2`).** [Withdraw](Percolator/Insurance/Impl/InsuranceDsl.lean#L224) (`Op 2`) runs on
[`Query.CpiUpdate2`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/QueryCpiUpdate.lean)
with all market reads guarded inside `withdrawQuery` (`u.read`); on the positive-payout CPI branch inside
`withdrawAfter`, `writeInsPoolPdaSeedsD` loads `pool+152` and seed bytes from pool data (in-bounds via
`withdrawQuery`'s pool size check, outside `CpiUpdate2.Bounded`).
[`withdraw_bounded`](Percolator/Verify/InsuranceContract.lean#L637) proves SIMD-0460 read bounds on every query path
(including 0-byte reaped markets and rejection paths), [`withdraw_layout`](Percolator/Verify/InsuranceContract.lean#L642)
proves pool/receipt distinctness, ownership, writability, and write bounds,
[`WithdrawBase`](Percolator/Verify/InsuranceContract.lean#L1014) /
[`WithdrawEnabled`](Percolator/Verify/InsuranceContract.lean#L1041) /
[`withdraw_eval_ok_iff`](Percolator/Verify/InsuranceContract.lean#L1262) /
[`withdraw_enabled`](Percolator/Verify/InsuranceContract.lean#L1305) give the exact named enabledness iff for both
instant (`delay = 0`, with [`withdraw_payout_instant`](Percolator/Verify/InsuranceContract.lean#L987) showing no exit-cap
haircut or queued request) and delayed (`delay > 0`) pools, and
[`unguardedWithdraw_not_bounded`](Percolator/Verify/InsuranceContract.lean#L801) exhibits an unconditional `#235`
negative witness showing that removing the `size .mkt >= MktOff.size` branch violates `CpiUpdate2.Bounded`.

**SIMD-0460 strict `data_len` read safety and growth-reserve poisoning invariance (`#235`).** Built directly on
`LeanSVM.Verify.Simd0460` and `LeanSVM.Verify.Simd0460Bridge` in
[`Simd0460DslSafety`](Percolator/Verify/Simd0460DslSafety.lean) and
[`Simd0460Safety`](Percolator/Verify/Simd0460Safety.lean) (imported by
[`PromiseMasterIndex`](Percolator/Verify/PromiseMasterIndex.lean)) across three distinct layers:
1. **Direct `VerifiedHandlerEv` SDK bridges** (`VerifiedHandlerEv.simd0460_read_safe` proving `Bounded`,
   `AccountRegion.load = true`, and `GrowthReserveIndependent`, plus `VerifiedHandlerEv.strictDataReadSafe_of_strictQuery`
   proving unconditional `StrictDataReadSafe` under `Simd0460.StrictM` on every `serializeTx`, including short accounts)
   for 7 Core `VerifiedHandlerEv` handlers (Ops 0/4/5/14/22) and Governance Op 5, plus two specialized Op 2 `StrictQuery`
   proofs (`createMarketValidateHandler` under `ix.size < 2 ^ 64` and `createMarketInitHandler` under `81 ≤ ix.size` and
   post-validation exact `Dex.size`, completing all 9/9 Core `VerifiedHandlerEv` handlers):
   [`startWindDown_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L128) /
   [`startWindDown_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L131) (Core Op 14),
   [`clearMatcher_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L165) /
   [`clearMatcher_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L168) (Core Op 22 clear),
   [`bindMatcher_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L203) /
   [`bindMatcher_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L206) (Core Op 22 bind),
   [`updateOracle_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L263) /
   [`updateOracle_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L266) (Core Op 4),
   [`initPortfolio_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L300) /
   [`initPortfolio_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L303) (Core Op 5),
   [`initDexCheck_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L341) /
   [`initDexCheck_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L344) (Core Op 0 check),
   [`initDexWrite_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L362) /
   [`initDexWrite_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L369) (Core Op 0 write),
   [`createMarketValidateStrictRead_toQuery`](Percolator/Verify/Simd0460DslSafety.lean#L401) /
   [`createMarketValidate_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L437) /
   [`createMarketValidate_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L451) (Core Op 2 validate, under
   `ix.size < 2 ^ 64` discharged by `TxSlotBundle`),
   [`createMarketInitStrictRead_toQuery`](Percolator/Verify/Simd0460DslSafety.lean#L500) /
   [`createMarketInit_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L515) (Core Op 2 stage-2 init, under
   the post-validation `Dex.size` length precondition discharged by `createMarketValidateHandler`), and
   [`finalizeProposal_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L601) /
   [`finalizeProposal_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L605) (Governance Op 5).
2. **Direct `Query.Bounded` growth-reserve poisoning invariance over `serializeTx`** (`poisonSlotGrowthReserve` over
   `[dataPtr + dataLen, dataPtr + dataLen + 10240)`) via
   [`growthReserve_poison_invariant`](Percolator/Verify/Simd0460Safety.lean#L63) for Core Ops 6/7/8/9/16/17/19/21/24/25
   ([`resolveMarket_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L231),
   [`claimPayout_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L240),
   [`closeAccount_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L249),
   [`withdrawCollateral_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L258),
   [`depositCollateral_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L267),
   [`depositInsurance_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L279),
   [`depositBuffer_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L291),
   [`withdrawInsurance_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L303),
   [`withdrawBuffer_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L315),
   [`claimReward_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L327)), Governance Op 10
   ([`vetoProposal_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L339)), Insurance Ops 2, 3, 4
   (`Withdraw`, `CloseReceipt`, `RequestWithdraw`:
   [`insuranceWithdraw_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L348),
   [`insuranceRequest_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L358),
   [`insuranceClose_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L368)), and PercolatorVault Ops
   3, 5, 6 (`WithdrawVault`, `RequestWithdrawVault`, `CancelWithdrawVault`:
   [`vaultWithdraw_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L378),
   [`vaultRequest_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L388),
   [`vaultCancel_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L398)).
3. **Standalone `Simd0460.StrictM` guard-pattern models** (mirroring each `#235` site's exact `dataLen` check and read
   offset/width rather than proving direct `SolanaM → StrictM` compiler correspondence):
   [`core_op19_closeAccount_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L423),
   [`vault_op3_withdraw_vaultPfl_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L479),
   [`vault_op4_takeover_feeTok_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L492),
   [`vault_op9_settleMatured_dex_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L507) (32-byte
   `Dex.quoteMintOff` at offset 8),
   [`vault_op9_settleMatured_vaultPfl_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L521),
   [`reward_op2_submitBid_targetEscrow_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L535), and
   [`insurance_pool_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L549) (`dataLen ≥ InsPoolOff.size`),
   paired with concrete distinguishing witness
   [`simd0460_unguarded_faults_guarded_safe`](Percolator/Verify/Simd0460Safety.lean#L589) (unguarded loads past
   `dataLen = 7` produce `.err .accessViolation`, while guarded Percolator checks return clean `.err (.programError ...)`
   on 7B accounts and `.ok` on 165B accounts).
In Core debit forward execution, [`linked_paid_exact`](Percolator/Verify/PromiseCoreDebitFwd.lean#L840) exposes the
exact pre-SPL debit state [`debitStaged`](Percolator/Verify/PromiseCoreDebitFwd.lean#L482) and `(vault, dest)` SPL
balance write footprint, while [`coreDebitContract`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1001),
[`coreDebitContract_enabled_iff_splTransfer`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1034),
[`coreDebitContract_apply_effects`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1181), and
[`linked_core_debit_realizes_contract`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1249) express Core Op 9
(`WithdrawInsurance`) and Op 25 (`WithdrawBuffer`) directly as a `#232` `Contract` (over the canonical
[`coreDebitScope`](Percolator/Verify/PromiseCoreDebitFwd.lean#L995) and actual callee mint slot 4, reused directly
in `withdrawFullContract`) realized byte-for-byte by `Core.dispatch` (with full frame preservation for untouched callee
slots and accounts) and linked to `CPI.splTokenTransferV1` via `Contract.splTokenTransferV1_ok_iff_splTransfer` with
zero `CoreRely`.
[`withdraw_reaped_zero`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L622) proves a reaped market forces
`payout = 0` for both queued and instant pools (`#234`), while
[`withdraw_zero_verified`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L653),
[`withdraw_zero_refines`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L670),
[`withdraw_zero_enabled_iff`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L681),
[`withdraw_zero_ledger`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L688), and
[`withdraw_zero_checked`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L731) prove validated local refinement,
the tx-level zero-payout enabledness iff (`WithdrawEnabled`), `LedgerFunds` preservation, and pinned-ELF transfer for
zero-payout withdrawals (including reaped markets and zero-payout instant pools).
[`reaped_market_burn_and_close`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L780) composes zero-payout Op 2
(`Withdraw`) share burn to `0` on a reaped market (`c.accts mkt = none`) with Op 3 (`CloseReceipt`) to reap the
receipt to `none` and reclaim its full rent lamports to `owner`, preserving `LedgerFunds` across both transactions.
[`handleWithdrawK_rejects_below_minPayout`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L698) proves exact
`IErr.minPayoutNotMet` rejection and unchanged transaction rollback via `CpiUpdate2.run_error`.
For positive-payout and unified withdrawals in
[`PromiseInsBufWithdrawCpi`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean) (using the 10-account key distinctness
bundle [`Distinct10`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L155) /
[`distinct10_of_prefix`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L180)),
[`withdraw_cpi_writeback`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1145) instantiates `CpiUpdate2.CpiWriteback`
by delegating committed-slot and forwarded-route memory transport to
[`HandlerCpiForwarded.CpiWriteback.of_forwarded_words2_spl`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/HandlerCpiForwarded.lean#L696)
over `linked_paid_exact`,
[`withdraw_cpi_validates`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1351) instantiates
`Query.CpiUpdate2.verify_cpi` consuming `withdraw_bounded` and discharging `after_req`/`after_ok` strictly from
pre-state ledger facts (`CoreLedger`, `Registered`, `pubkeyToBytes core ∈ linked`) with zero `CoreRely` or
post-state premises,
[`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) proves unified 4-effect settlement
for both delayed (`delay > 0`) and instant (`delay = 0`) pools (deriving `core ≠ splTokenProgId` from
`Registered.token`, proving pool/receipt share burns, market cash & DEX bucket/vault-balance debits, classic SPL
vault debit and destination credit in both `UInt64` and exact `Nat`, `LedgerFunds` preservation, and third-party
`Contract.Protects`),
[`instant_withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1679) specializes positive-payout
settlement to instant pools (`delay = 0`, unconstrained `pending`, via `WithdrawEnabled`),
[`delayed_settlement_of_ledger`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1909) composes Op 4 (`RequestWithdraw`)
and waiting out the delay directly into `withdraw_cpi_settled` (reusing `WithdrawBase` without weakening `poolNeRec`,
`reqLeShares`, or `delayOk`),
[`withdraw_cpi_checked`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1726) lifts the validated positive-payout
contract to `HandlerCertified` ELFs via `Contract.Validates.checked_result` given a `CheckedArtifact` and
`CheckedCursorRuntimeObligations`, and
[`withdraw_checked_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1761) unifies both zero-payout (`pay = 0`)
and positive-payout (`0 < pay`) withdrawals with pinned-ELF `CheckedResult` agreement and all 4 ledger effects (given
`CheckedArtifact` and `CheckedCursorRuntimeObligations`).
For multi-tx lifecycle composition (`#232`), [`InsExitStep`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2010) and
[`InsExitTrace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2072) wire Op 5 (`CancelWithdraw`), Op 4
(`RequestWithdraw`), monotonic slot advances (`tick`), Op 2 (`Withdraw` zero-payout and positive-payout via
`withdraw_cpi_settled`), and Op 3 (`CloseReceipt` via `close_step_ledger` / `close_rent_reclaimed`) into one
`LedgerFunds`-preserving trace ([`InsExitStep.preserves_ledgerFunds`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2152),
[`InsExitTrace.preserves_ledgerFunds`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2199)) with zero `CoreRely`,
while [`InsExitStep.toLedgerTrace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2303) and
[`InsExitTrace.toLedgerTrace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2346) lift all local and reaping steps
(including Op 3 `CloseReceipt`) natively into `PromiseCoreCompiledBridge.LedgerTrace`.
[`cancel_request_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2642) composes the full
4-op lifecycle (`cancel → request → tick → withdraw → close`) end-to-end on `InsExitTrace`, and
[`reaped_market_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2786) composes the reaped-market
`withdraw(0) → close` escape hatch on both `InsExitTrace` and `LedgerTrace`. Token-2022 settlement remains open.

**Repeated keys.** With enough accounts and Agave transaction bounds, repeating a required
key among the first two cancel accounts or first four request accounts gives error 109.
[`alias_error`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L55) proves the exact code and unchanged state
for any entry stack pointer. [`extra_error`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L73) does the same for more accounts than the entry names.
[`alias_rollback`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L87) gives transaction rollback.
[`alias_checked`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L92) transfers the result to the ELF given
a checked artifact and runtime obligations.

**Cancellation contract.** [`cancel_enabled`](Percolator/Verify/InsuranceContract.lean#L173) characterizes
authorization for insurance and buffer receipts. [`cancel_refines`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L178)
checks opcode 5 with a receipt and an owner. More accounts, and a receipt without a request, are refused.
The [declaration](Percolator/Insurance/Impl/CancelDsl.lean) defines the layout, errors, event and five writes once.
[`cancel_record`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L130) applies the [SDK validation theorem](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/HandlerGuard.lean)
to any list with distinct keys in the first two positions, including read-only receipts.
[`cancel_verified`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L154) reads the resulting typed receipt.
The exact database comparison covers all five writes, untouched bytes and rejection. A receipt without
lamports is refused. The liveness theorem below assumes a funded receipt with an open request and no extra accounts.
[`cancel_step`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L1008) embeds both outcomes in the six-program trace.
For a program distinct from Core and SPL Token, initial ledger funding suffices for custody and
continued backing of the ledger. The request and cancellation queue theorems below
use these contract steps. They identify the exact committed database alongside the typed receipt
and prove that an initially funded ledger stays funded.
[`local_step`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L984) extends any funded ledger history with
the transaction, including a rejection. For a funded pool, [`history`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L1285)
derives the ledger, compiled Insurance log and six-program safety for any sequence of successful
requests and cancellations, each with exactly the accounts that it names. The initial state needs a Core-linked six-program invariant and a
complete receipt index. The [SDK index](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/ReceiptIndex.lean) accounts for locked shares and
bounds pending balances. A request needs no separate queue coverage premise.
[`replace`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L1305) appends a cancellation of an open request and a new request
from entry conditions, with the exact cap. Each event records both account keys and the instruction.
Only the Core projection uses idle. This history covers one pool. Each action can have its own
signer list and writable flags. The two transactions in a replacement share
a signer list. Successful history steps use distinct keys, a writable receipt and funding for
other writable accounts. Receipt funding follows from the ledger. The history excludes payment and the
initial six-program relation still requires `iReserved = 0` (with `vNav ≤ userCash`).

| Theorem | Statement |
|---|---|
| [`ins_buf_cancel_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L214) | `CancelWithdraw` commits for the receipt owner and clears the open request (pending shares, request slot, unlock slot, exit cap) |
| [`ins_buf_request_withdraw_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L338) | Under [`RequestReady`](Percolator/Verify/InsuranceContract.lean#L263) and no pending request, `RequestWithdraw` commits and the receipt is [`requested`](Percolator/Verify/InsuranceContract.lean#L287): the shares, the request slot, the unlock slot `slot + delay` and the exit cap |
| [`ins_buf_request_matures_after_delay`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L352) | That step followed by a slot advance of the delay leaves pending shares whose unlock slot the clock has reached |
| [`ins_buf_cancel_and_rerequest_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L370) | The cancel step, then a fresh request from the cancelled chain in the same slot |

- [`withdraw_cpi_validates`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1351) and
  [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) instantiate
  `Query.CpiUpdate2.verify_cpi` for positive-payout Op 2 (`Withdraw`) on both delayed (`delay > 0`) and instant
  (`delay = 0`) pools directly from pre-state [`CoreLedger`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L88)
  and [`Registered`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L70) accounts, discharging all Core and
  classic SPL callee checks with zero `DebitInputs` or `CoreRely` premises. They prove pool and receipt share
  burns, market cash and DEX bucket/vault-balance debits, classic SPL vault debit and destination credit,
  `LedgerFunds` preservation, and third-party `Contract.Protects`.
  [`instant_withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1679) specializes this to
  instant pools (`delay = 0`, unconstrained `pending`). Token-2022 recipient settlement remains open.
- [`delayed_settlement_of_ledger`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1909) commits a request via
  `ins_buf_request_matures_after_delay` and advances the slot to its unlock time, discharging the timer gate
  and pending-share bounds directly from the committed receipt without assuming `I + F < 2^64`, and then
  invokes `withdraw_cpi_settled` for any positive burn up to the request.
  [`cancel_request_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2642) composes the full
  4-op exit lifecycle (`cancel → request → tick → withdraw → close`) on
  [`InsExitTrace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2072) with zero `CoreRely`, preserving
  `LedgerFunds` end-to-end and reclaiming receipt rent via Op 3 (`CloseReceipt`). This trace allows a wait without
  intervening transactions; it does not establish unconditional liveness.
- On a reaped market (`c.accts mkt = none`), [`reaped_market_burn_and_close`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L780)
  and [`reaped_market_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2786) compose
  zero-payout Op 2 (`Withdraw`) burning all receipt shares to `0` with Op 3 (`CloseReceipt`) reaping the receipt to
  `none` and reclaiming its full rent lamports to `owner`, lifting directly into both `InsExitTrace` and
  `PromiseCoreCompiledBridge.LedgerTrace`.
- `RequestReady` is a premise: a delayed pool (`0 < delay`) with shares outstanding, a Core `Market` account carrying
  the pool's `marketId`, a receipt of that pool owned by the signer, and three no-wrap bounds.

**PercolatorVault: [`PromiseVaultDelayedExitFwd`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean).**

| Theorem | Statement |
|---|---|
| [`vault_request_withdraw_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L949) | `RequestWithdrawVault` commits for the receipt owner on an **open** vault portfolio (any legs, any `totalIm`, any trailing markets): the receipt queues the request and snapshots the exit cap `floor(req * (capital + totalLockedMm) / totalShares)` (verified via `Query.Update2`, with SIMD-0460 read/write bounds [`requestWithdrawVault_bounded`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L736) / [`requestWithdrawVault_safe`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L741)) |
| [`vault_request_matures_after_delay`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1070) | That step, then a wait of the delay, opens `WithdrawVault`'s timer gate |
| [`vault_cancel_withdraw_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1092) | `CancelWithdrawVault` commits, clears the request and takes it off the pending total, for a request that is not held in the armed snapshot (#378: a pre-arm request with `0 < pending < armed` is refused) (verified via `Query.Update2`, with SIMD-0460 read/write bounds [`cancelWithdrawVault_bounded`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L756) / [`cancelWithdrawVault_safe`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L761)) |
| [`vault_cancel_and_rerequest_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1167) | Cancel, then a fresh request, as one `ExitTrace`, under the same not-held premise (#378). The receipt ends queuing exactly the new request |
| [`vault_request_amm_exit_dispatch`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1377) / [`vault_request_amm_exit_ok_sound`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1391) | Op 7 (`RequestVaultAmmExit`) runs on `Query` with SIMD-0460 read bounds ([`requestVaultAmmExit_bounded`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1253)), exact dispatch/error equivalence and CPI handoff (op 3), and backward 5-account isolation (including `ammCtx.key == vaultPfl.matcherCtx`) + liquidity-shortfall soundness ([`requestVaultAmmExit_sound`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1305)) |
| [`vault_cancel_amm_exit_dispatch`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1403) / [`vault_cancel_amm_exit_ok_sound`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1419) | Op 8 (`CancelVaultAmmExit`, Issues #189 and #367) runs on `Query` with SIMD-0460 read bounds ([`cancelVaultAmmExit_bounded`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1258)), exact dispatch/error equivalence and CPI handoff (op 4), and backward 5-account isolation + `armedPendingShares == 0` soundness, not a claim that nothing is queued ([`cancelVaultAmmExit_sound`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1324)) |
| [`vault_request_amm_exit_arms`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1444) / [`armed_covers_after_releases`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1508) | Issue #367: Op 7 hands the matcher CPI a bumped epoch and `armedPendingShares = totalPendingShares`, and, separately, for any list of releases applied by `pvArmedAfter`, a snapshot covering `own` plus the pre-arm releases leaves `armed >= own` (that coverage is a hypothesis, not tied to receipts; [`cancelVaultAmmExit_armed_error`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1530): a nonzero `armed` makes Op 8 reject) |

- [`PortfolioReady`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L386) uses chain account data. The sum of positive PnL
  over active legs must fit a word. Each active nonflat leg needs a trailing Core market, matching slot,
  funding index and margin cache, clear bankruptcy mark and the oracle checks for that market's status.
  [`reqFresh_of_ready`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L659) proves the scan succeeds, including the checked
  arithmetic and market lookup in any order. [`PortfolioReady.after_cancel`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L667)
  transports these facts through cancellation in the same slot.
- **Paying `WithdrawVault` (`Query.CpiUpdate2`, `#230`, `#242`, `#243`, `#244`).** `handleWithdrawVault` runs on `Query.CpiUpdate2` with SIMD-0460
  fixed-account read/write bounds [`withdrawVault_bounded`](Percolator/Verify/PromiseVaultPayFwd.lean#L101) (covering
  all fixed-account reads in `withdrawQuery`, while dynamic trailing-market scans in `withdrawClock` are separately
  guarded by runtime `dataLen` checks) and [`withdrawVault_safe`](Percolator/Verify/PromiseVaultPayFwd.lean#L107),
  plus certified partial zero-payout local refinement
  [`withdrawVault_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7159) via `CpiUpdate2.verify_local`.
  For positive-payout partial withdrawals, [`withdrawVault_cpi_writeback`](Percolator/Verify/PromiseVaultPayFwd.lean#L4440)
  and [`withdrawVault_cpi_validates`](Percolator/Verify/PromiseVaultPayFwd.lean#L5391) instantiate `CpiUpdate2.verify_cpi`
  via `CpiWriteback.of_forwarded_words2_spl`, `PromiseCoreDebitFwd.collat_invoke` / `collat_linked_paid_exact`, and
  [`collat_post_pfl_exit_gate`](Percolator/Verify/PromiseVaultPayFwd.lean#L244), discharging every `after_req`,
  `after_ok`, and `withdrawClock` obligation strictly from pre-state [`VaultCoreLedger`](Percolator/Verify/PromiseVaultPayFwd.lean#L1306),
  [`VaultClockReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1392) (pure pre-state inductive covering all-inactive
  portfolios via [`VaultClockReady.of_idle`](Percolator/Verify/PromiseVaultPayFwd.lean#L1440), active-flat `totalIm = 0`
  portfolios with pending `posPnl ≥ 0` via [`VaultClockReady.of_idle_flat`](Percolator/Verify/PromiseVaultPayFwd.lean#L1426),
  AND open portfolios `1 ≤ m ≤ 8` via [`VaultClockReady.of_open`](Percolator/Verify/PromiseVaultPayFwd.lean#L1471) +
  [`MarketSpotReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1373) + [`pythScaleOk`](Percolator/Oracles/Audit/OracleAdapter.lean#L125)
  for winddown/resolved markets and live `STATUS_ACTIVE` Pyth V2 aligned spot feeds across all accepted `-18 ≤ expo ≤ 6`
  including live r16 `expo = -8` and both unpinned and feed-id-pinned `flags &&& 1 = 1` feeds, with zero `SvmState`/`TxExecState`
  premises, `#244`, `#246`), and
  [`CollatFreshFor`](Percolator/Verify/PromiseVaultPayFwd.lean#L492) (stated over the actual marshalled
  `cs.slot = c.slot` and `vs.length = 7 + m` trailing market `AccountImage`s, proved for idle `m = 0` via
  [`collatFresh_of_idle`](Percolator/Verify/PromiseVaultPayFwd.lean#L1162) and open `0 < m ≤ 8` portfolios via
  [`collatFresh_of_open`](Percolator/Verify/PromiseVaultPayFwd.lean#L1077) with concrete witness
  [`collatFresh_open_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L9725)) — with zero `Admitted`,
  `CalleeFunds`, post-call `ExitGate`, `VaultClockWitness`, or `CoreRely` premises.
- [`withdrawVault_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L5772) proves all 7 vault exit user guarantees
  directly from pre-state ledger facts: vault `totalShares`/`totalPending` debits, receipt `shares`/`pending`/`cum`/
  `lastAccrual` updates, Core DEX `totalCapital`/`vaultBalance` and `vaultPfl.capital` debits, DEX-vault SPL debit,
  owner-tied recipient SPL credit (`dest.splAmount + pay` in both `UInt64` and exact `Nat`, with `dest.splOwner = owner = receipt.owner`),
  `LedgerFunds` preservation, and third-party `Contract.Protects`.
  [`withdrawVault_cpi_settled_open_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L9926) directly instantiates
  `withdrawVault_cpi_settled` on a concrete serialized open-portfolio state (`m = 1`, `wm.length = 14`, non-zero vault
  pubkey, active non-flat fresh long leg with `rawBasis = 1_000_000`, `lastRefreshSlot = c.slot = 42`, live `STATUS_ACTIVE`
  Core market + feed-id-pinned `flags &&& 1 = 1` live r16 `expo = -8` Pyth V2 aligned spot feed with non-zero confidence,
  real kernel-checked SHA-256 + Ed25519 off-curve PDAs, positive payout `pay = 105_000`), and
  [`withdrawVault_cpi_settled_flat_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L10180) directly instantiates
  `withdrawVault_cpi_settled` (`m = 0`) on a concrete flat portfolio (`totalIm = 0`, active-flat leg `active = 1`,
  `side = SIDE_FLAT`, `posPnl = 25_000 > 0`, positive payout `pay = 100_000`), confirming non-vacuity of the complete
  premise set (`#244`, `#246`).
  [`withdrawVault_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L5919) lifts the two-level contract to the
  pinned `percolator_vault.so` ELF via `Contract.Validates.checked_result`.
- [`delayed_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L6174) composes Op 5 (`RequestWithdrawVault`,
  via `vault_request_matures_after_delay`), monotonic cooldown wait (`advanceSlot`), and matured Op 3 (`WithdrawVault`, via
  [`vaultWithdrawLocal_enabled_of_base`](Percolator/Verify/PromiseVaultPayFwd.lean#L6000) and `withdrawVault_cpi_settled`),
  deriving the pending shares, unlock slot, and share cover directly from the committed request ticket.
- **Full-burn `WithdrawVault` receipt closure & rent refund (`#242`).** When `burn = receipt.shares`, `handleWithdrawVault`
  runs `pvCloseReceipt` (zeroing 152 receipt bytes, writing `MAGIC_CLOSED`, transferring all `receipt` lamports to `owner`,
  and setting `receipt` lamports to `0` so the Agave runtime reaps the account). Using [`pvCloseReceiptContract`](Percolator/Verify/PromiseVaultPayFwd.lean#L6262),
  [`vaultWithdrawFullZero`](Percolator/Verify/PromiseVaultPayFwd.lean#L6267) and [`vaultWithdrawFullBurn`](Percolator/Verify/PromiseVaultPayFwd.lean#L6276)
  capture the full-burn zero-payout and positive-payout contracts:
  [`withdrawVault_full_zero_validates`](Percolator/Verify/PromiseVaultPayFwd.lean#L7392) / [`withdrawVault_full_zero_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L7418) /
  [`withdrawVault_full_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7529) (and partial zero-payout [`withdrawVault_zero_verified`](Percolator/Verify/PromiseVaultPayFwd.lean#L7117) / [`withdrawVault_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7159)) prove full-burn zero-payout settlement strictly from pre-state `VaultClockReady` (zero `time`/`timeHi` execution witnesses, `#242`, `#246`),
  receipt reaping (`c'.accts receipt = none`), exact `Nat` & `UInt64` rent refund to `owner`, `LedgerFunds`, third-party `Protects`,
  and pinned-ELF transfer; and [`withdrawVault_full_cpi_validates`](Percolator/Verify/PromiseVaultPayFwd.lean#L8392) /
  [`withdrawVault_full_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L8526) / [`withdrawVault_full_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L8731) /
  [`delayed_full_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L8771) prove the positive-payout full-burn
  counterparts alongside all 7 `#200` settlement effects (strictly from pre-state `VaultCoreLedger` + idle or open `VaultClockReady` + `CollatFreshFor`). Token-2022
  settlement remains open.
  [`handleWithdrawVault_payout_le_spot_equity`](Percolator/Verify/PromiseCompBackwardSafety.lean#L160) (§7.4) bounds
  what any successful run pays.

### Account lifetimes and queue refinement

[`queue_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L869) packages a committed local step and the
record update for all four request and cancel operations. The vault uses total pending shares.
Insurance and buffer pools sum pending shares across the selected receipts.

The [SDK CPI proof](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CpiFunding.lean) reads the account header and native token fields
through the serialized slots and resolved account table (requiring distinct keys), and
[`withdraw_cpi_writeback`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1145) /
[`withdraw_cpi_validates`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1351) discharge nested
Core + classic SPL success and writeback directly from [`CoreLedger`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L88) under the conditions in §6.9.
The [SDK header proof](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CpiHeader.lean) carries account survival, owner and size
from the callee commit through the proposal and the signed writeback.

The [SDK account checks](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/ExitInput.lean) split receipt validation into two parts.
`OwnedRecord` checks program ownership, exact size and discriminator. `ExitInput` adds the
signer and the receipt’s parent and owner keys. Vault request, cancellation and payment
use both parts, as do insurance and buffer request and payment. Insurance cancellation
takes only the receipt and signer, so its proof checks the receipt without requiring a pool.

[`reaped_trace_safety`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L109)
keeps the market ID and frozen fields during the first lifetime, or identifies a deletion or
retirement in the trace. Each step uses SDK `commitTx`, which deletes a writable account
when its final balance is zero. The trace uses that result for the next transaction.
[The funding rules](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/ExitViewAuto.lean) require nonzero starting lamports for existing
writable accounts and a positive reserve above the token amount for writable native SPL accounts.
[The SPL transfer proof](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/SplTransferAuto.lean) derives the final balances for distinct keys.
The Core proof derives continued DEX and token vault custody from these inputs.

[`LedgerTrace.safety`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L189) starts with one funded ledger.
[`LedgerTrace.typed`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L146) supplies the funding premise at each
handler. The [SDK funding proof](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/AccountFunding.lean) deletes zero balances at external
commit and derives native backing for non-SPL external programs from ownership and zero assignment.
[`LedgerTrace.handler`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L168) covers eleven [`DirectOp`](Percolator/Verify/PromiseCoreWaveHandlers.lean#L116)
handlers plus all seven classic SPL vault operations. For direct writes the
[SDK account frame](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/AccountFunding.lean) proves that an untouched account or refund
recipient cannot lose lamports. [`HandlerBoth.accounting`](Percolator/Verify/PromiseCoreWaveHandlers.lean#L139) derives native
backing from this frame and the types of the accounts rewritten by Core.
[`vaultOps_accounting`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean#L407) derives native backing
from the actual debit and credit, read back after commit. The excess of lamports over tokens
is identical before and after each transfer. The remaining Core op classes and external SPL steps
are discharged on non-native / classic-SPL paths (`#229`, `#247`) with zero post-state `NativeAccounting`,
post-commit owner, or external SPL `token` premise (wrapped-SOL native SPL mints with `splIsNative ≠ 0`
remain explicitly out of scope for the non-native trace, matching `SplTokenSpecs`):
* **Op 0 (`InitDex`):** [`initDex_accounting_default`](Percolator/Verify/LedgerTraceInitDexAccounting.lean#L371)
  and [`initDex_accounting_nonNative`](Percolator/Verify/LedgerTraceInitDexAccounting.lean#L531) discharge
  `NativeAccounting` under `defaultCpiHandler` unconditionally for non-native mints (`slotKey ms 2 ≠ nativeMintPubkey`),
  and for native mints when `0 < rentExemptMinBalance c.rent 165 < 2 ^ 64`.
* **Op 12 (`Liquidate`), Op 23 (`TradeWithMatcher`), and Token-2022 vault ops:**
  [`liquidate_accounting`](Percolator/Verify/LedgerTraceOpAccounting.lean#L51) discharges Op 12 unconditionally
  across all modes (Mode 0, Mode 1 zero-fee, and Mode 1 positive-fee on BOTH classic SPL and Token-2022, using
  `tokenTransferCheckedSigned_tok22_frame` + `ForeignLamLe` lamport preservation with zero `NonNativeSplLedger`
  premise);
  [`tradeWithMatcher_accounting`](Percolator/Verify/LedgerTraceOpAccounting.lean#L390) discharges Op 23 under
  `CpiPolicyAgave` whenever **either** pre-state `matcherCtx` (slot 5) has at least one nonzero byte (`CpiPolicyAgave`
  model rule, zero extra CPI hypothesis; the first disjunct holds under the pinned `CpiPolicyAgave` model (`ChainExt.lean:684` checks `memAllZero` against CPI-entry memory), whereas real Agave checks zeroed data at `assign` time after deserialization (a callee could zero the data, then `assign`), so it is a model-level guarantee, not an unconditional real-Agave runtime rule.) **or** extra non-Agave hypothesis
  [`MatcherCtxZeroAtExit`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L438) holds (deriving a
  nonzero post-CPI byte from `MAGIC_MRET`, hence `a'.owner = mc.owner ≠ splTokenProgId` and `¬ NativeAccount a'`;
  Agave alone does not guarantee zero data at CPI exit if a callee reassigns a zeroed account and then CPIs the new
  owner to write nonzero bytes);
  [`token2022_vaultOps_accounting`](Percolator/Verify/LedgerTraceOpAccounting.lean#L641) discharges all 7 Token-2022
  `TokenOp`s under `Token2022NoOwnerEscalation` with **zero** `NonNativeSplLedger` and zero post-commit owner
  assumption by splitting on the mutually exclusive pre-state owner of each transfer slot (`AbstractToken2022VaultCpi`
  `PostGen`): slots originally owned by `splToken2022ProgId` keep `a'.owner = splToken2022ProgId ≠ splTokenProgId`
  (`PostGen.tok22OwnerEq`), while slots originally NOT owned by `splToken2022ProgId` preserve `a'.owner = a.owner`,
  `a'.data = a.data`, and `a.lamports.toNat ≤ a'.lamports.toNat` (`PostGen.tok22KeepLam`), preserving non-interference
  on a classic-SPL tracked DEX; and
  [`ledgerTrace_handler_extended`](Percolator/Verify/LedgerTraceOpAccounting.lean#L793) lifts all 21 Core `LiveOp`s
  onto `LedgerTrace`.
* **External SPL `TransferChecked` vs arbitrary external SPL steps:**
  [`external_nonNative_splTransfer_discharges_token`](Percolator/Verify/LedgerTraceNonNative.lean#L176) and
  [`ledgerTrace_externalNonNativeSplTransfer`](Percolator/Verify/LedgerTraceNonNative.lean#L406) discharge
  `AgaveExternalIxStep splTokenProgId`, `NativeAccounting`, and initialized-SPL lamport survival directly from
  `SplTokenSpecs.tokenTransferChecked_ok` for non-native owner-signed classic SPL **`TransferChecked` only**
  (`splIsNative = 0`). Raw SPL `Transfer`, wrapped-SOL native SPL transfers, and arbitrary non-`TransferChecked`
  external SPL transactions remain explicitly on raw `LedgerTrace.external` with its `token` premise.
* **Unified multi-step C13 Genesis-to-trace & Audit C13/C14/P6 lift:**
  In `Percolator/Core/Audit/`, [`CoreAuditReachable`](Percolator/Core/Audit/Ledger.lean#L184) defines the multi-step
  Audit reachability inductive from Genesis `InitDex` carrying `auditLedgerFunds` with zero per-step `VaultLive`,
  [`CoreBucketVaultLedger`](Percolator/Core/Audit/Ledger.lean#L248) and
  [`PflMarginHeaderLedger`](Percolator/Core/Audit/Ledger.lean#L341) cover both single steps and all
  `CoreAuditReachable` chains (proved by [`core_step_preserves_ledger_withCpi`](Percolator/Core/Proofs/LedgerC13.lean#L177)
  and [`coreAuditReachable_inv`](Percolator/Core/Proofs/LedgerC13.lean#L462)),
  [`WithdrawCollateralIMAtCurrentMarks`](Percolator/Core/Audit/Withdraw.lean#L205) exports `pAcct` owner/size/magic/dex
  facts alongside C14 [`pflTotalsExact`](Percolator/Core/Audit/Withdraw.lean#L178), and
  [`WithdrawCollateralIMReachable`](Percolator/Core/Audit/Ledger.lean#L411) (proved by
  [`withdrawCollateralIMReachable_proved`](Percolator/Core/Proofs/LedgerC14.lean#L151)) composes C14 directly into
  Op 7 unconditionally on `CoreAuditReachable` states.
  Besides Core transactions, `CoreAuditReachable` follows any other program's instruction under the runtime
  rules (`otherProgram`) and any SPL Token instruction under `splTokenLamportRule`, an assumption about the deployed
  token program (`splToken`). Not covered: freeze of the vault (`allowFreeze = 1`), Core entered by CPI, CPIs that
  write accounts the outer program does not own, and a Token-2022 `InitDex` of another DEX.
  In `Percolator/Verify/`, [`CorePostGenesisTrace`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L142) merges
  non-native and post-Genesis traces with zero per-step `VaultLive`, `NativeAccounting`, `NonNativeSplLedger`, or
  post-commit owner premises:
  [`CorePostGenesisTrace.coreDispatchRollback`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L185) lifts failing or
  dead-opcode `runCoreWithCpi` rollbacks unconditionally;
  [`CorePostGenesisTrace.coreDispatch`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L205) lifts succeeding
  `runCoreWithCpi` transactions subject to the dispatched opcode's vault seed scope and eligibility (`hLiveOk`);
  [`CorePostGenesisTrace.safety_nonNative`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L283) proves trace safety
  from `LiveLedger c1`, `NonNativeSplLedger c1`, and `w.Inv c1`; and
  [`coreGenesisTrace_safety`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L311) proves multi-step C13 safety from
  Genesis `InitDex` ([`CoreGenesisInit`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L50): one-time non-native mint
  + `noPreMktPfl`, `noFreshWrt`, and post-Genesis `adminNotCore`) + initial `LedgerFunds c0` (classic SPL scope).
  Concrete end-to-end witnesses over REAL compiled `Percolator.Core.dispatch`:
  [`coreGenesisTrace_5step_witness`](Percolator/Verify/CoreGenesisTraceWitness.lean#L381),
  [`corePostGenesisTrace_active_leg_witness`](Percolator/Verify/CoreGenesisTraceWitness.lean#L673),
  [`corePostGenesisTrace_splTransfer_concrete_witness`](Percolator/Verify/LedgerTraceSplTransferWitness.lean#L299),
  [`coreGenesisTrace_externalNonSpl_witness`](Percolator/Verify/CoreGenesisTraceExtraWitness.lean#L179),
  [`corePostGenesisTrace_op12_liquidate_witness`](Percolator/Verify/CoreGenesisTraceExtraWitness.lean#L355),
  [`corePostGenesisTrace_op23_matcher_witness`](Percolator/Verify/CoreGenesisTraceOp23Witness.lean#L353), and
  [`corePostGenesisTrace_token2022_witness`](Percolator/Verify/CoreGenesisTraceExtraWitness.lean#L514).
Wrapped-SOL native SPL external transfers and arbitrary non-`TransferChecked` external SPL instructions still take
the explicit `NativeAccounting` / `token` premises on raw `LedgerTrace`.
[`close_reaped`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L93) proves a successful serialized Op 19 removes the source
and adds its balance to the destination, even if the destination is the signing authority.
Neither theorem establishes
strictly increasing market IDs on recreation or full Agave transaction equivalence.

[`local_rely`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L855) derives
`CoreRely` from the write footprint when all dirty keys belong to the companion and its program ID
differs from Core and SPL Token. [`vault_request_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L891)
and [`vault_cancel_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L917)
apply it to successful vault queue operations on the committed database. The request assumes sufficient
aggregate shares, and cancellation a request that is not held in the armed snapshot (#378). Cancellation
of a zero request stutters. These lemmas project total shares and pending
shares, leaving the other fields of the input model unchanged. Linked paid withdrawals and a general
representation of NAV and insurance reserves remain open.

[`insurance_request_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L1048) and
[`insurance_cancel_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L1080) use the verified contract outcomes for the
insurance program. The view reads the supply from the pool and sums pending shares over the caller's
receipt list. The modified receipt must occur once. Request requires room for that receipt's full share
balance alongside the other pending amounts. Cancel removes its pending shares or leaves an empty
request unchanged. Neither operation reserves cash. The caller supplies the list and the interpretation
of its entries as receipts for that pool. Completeness of the list and the paid withdrawal remain open.

## 8. Known proof gaps

These are deferred to post-reduction gap work. None of them is hidden behind a passing build: each is either a
named hypothesis of a theorem above or a statement that does not exist.

| Id | Gap | Where it shows up |
|---|---|---|
| **G1** | **Discharged.** `core_wave_handlers` (§6.7) proves `WaveHandlers w` for every `TypedWorld`: all 21 `HandlerPres` obligations. Downstream Core and certified-Core trace theorems supply it internally and carry **no** `H : WaveHandlers …` hypothesis (`core_compiled_trace_preserves_globalInv`, `core_compiled_trace_no_unauthorized_outflow`, `two_dex_solvency_compose`, `compiled_trace_backs_five_buckets`, `compiled_trace_abstract_solvency`, `compiled_trace_vault_no_delegate`, `certified_core_chain_step_preserves_globalInv`, `certified_core_full_cursor_replay_chain_step`, `certified_core_trace_preserves_globalInv`, `certified_core_trace_no_unauthorized_outflow`, `compiled_6prog_trace_preserves_core_inv`, `compiled_6prog_trace_vault_custody`). Only the generic Layer 0 `typedChainTrace_*` / `programAgaveTrace_*` trace combinators retain `H : WaveHandlers …`. The per-step premises of `HandlerPres` and the `TypedWorld` assumptions (§9) remain | `typedChainTrace_*`, `programAgaveTrace_*` |
| **G2** | **`CoreWorld` `RefinesStep` is undischarged; 6-program `Percolator6World` refinement + companion non-CPI footprint & linked `InsuranceModule` Op 2 `CoreRely` discharge + cross-program C13 audit promise are proved (`#220` Stage 1 & Stage 2 / `#176` M10).** Compiled `Core.dispatch` is still not shown to refine `CoreWorld` (`flat_exit_lifts_to_compiled`), so `CoreWorld` model promises do not transfer to compiled code. On the six-program model (`#176` / `#206` row A / `#220` Stage 1 & Stage 2), [`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean) (§7.4), [`Promise6ProgCompanionCpi`](Percolator/Verify/Promise6ProgCompanionCpi.lean), [`Promise6ProgLinkedCpi`](Percolator/Verify/Promise6ProgLinkedCpi.lean), [`PromiseCrossProgramAudit`](Percolator/Verify/PromiseCrossProgramAudit.lean) and [`Promise6ProgLinkedWitness`](Percolator/Verify/Promise6ProgLinkedWitness.lean) discharge 6-program refinement via `OpContractAuto` ([`percolator6_compiled_trace_safe`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L542), [`percolator6_multiProg_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L695), [`percolator6_multiProg_preserves_inv`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L702), [`percolator6_multiProg_preserves_c13`](Percolator/Verify/PromiseCrossProgramAudit.lean#L573)): **100% pure pre-state [`progAdm`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L569) (ZERO `CoreRely` and ZERO post-state existential decomposition)** — covered non-Core-CPI ops of the five CPI modules in `Prog` (Insurance Ops 3/4/5, Vault Ops 5/6, Reward Op 0, Governance Ops 0/3/4/5/10, Incentives Ops 1/8, plus empty/invalid ops) discharge `CoreRely` directly from compiled handler footprints via [`companion_nonCpi_coreRely`](Percolator/Verify/Promise6ProgCompanionCpi.lean#L261); 2-level linked `InsuranceModule` Op 2 (`Withdraw`) → `Core.dispatch` → SPL v1 enters via purely pre-state [`LinkedInsWithdrawPre`](Percolator/Verify/Promise6ProgLinkedCpi.lean#L43) ([`linkedInsWithdraw_preserves_inv_and_buckets`](Percolator/Verify/Promise6ProgLinkedCpi.lean#L463), concrete `MultiProgTxStep` witness [`insurance_linked_multiProg_witness`](Percolator/Verify/Promise6ProgLinkedWitness.lean#L262)); Agave's runtime owner check is modeled once via [`AgaveNoCoreCpi`](Percolator/Verify/Promise6ProgRg.lean#L182) / [`agaveOwnerCheck_implies_coreRely`](Percolator/Verify/Promise6ProgRg.lean#L187) (dropping `CoreRely` from non-CPI `CompiledPercolator6Step.companionNonCpi` arms); all 21 Core opcodes refine via `CoreOpSpec`/`CoreOpStep` with arbitrary `0 ≤ s.vNav ≤ s.userCash` via `CoreStep.vaultTradePnl` (ZERO `coreRebalance`, ZERO `lowerVNav`; `DexStep.realizePnl`/`DexStep.liqFee` use existential bucket-conserving amounts at the Dex-only level while exact fronted-PnL split lives in `AbstractKernelSpecs.realizeFrontedPnl_spec` and liquidation fee-cap coverage relative to existential `maxFee` lives in `AbstractTradeAndLiqSpecs`); and concrete 2-level compiled `InsuranceModule.dispatch → Core.dispatch → SPL v1` C13 + depositor-claim preservation is proved ([`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim`](Percolator/Audit/CrossProgramCustody.lean#L137), [`insuranceWithdrawLinkedCoreCpiPreservesC13AndClaim_proved`](Percolator/Verify/PromiseCrossProgramAudit.lean#L404), concrete numerical witness [`insuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV_proved`](Percolator/Verify/PromiseCrossProgramAudit.lean#L542)). Remaining honest boundaries: `flat_exit_lifts_to_compiled` stays open, remaining companion ops (CPI-invoking and unported CPI-free ops) remain outside `progAdm`, `OracleAdapter`/`EwmaOracle` remain outside `Prog`, `s.iReserved = 0` matches on-chain `InsuranceModule`'s cap-only queue (`c = 0`) because compiled `Core` has no `iReserved` field, and `CompiledPercolator6Step.companion` retains `CoreRely` as a general `CoreRely`-based compatibility path. | `flat_exit_lifts_to_compiled`, other CPI companion ops, `s.iReserved = 0`, `CompiledPercolator6Step.companion` |
| **G3** | **No general forward-existence (liveness) theorems on compiled code.** Fourteen single transactions have one, each under the restrictions stated where it is listed: Core `StartWindDown`, `ResolveMarket` with `totalPosPnl ≠ 0` and `CloseAccount` (§6.3), the Core mode-1 reduce-only `Trade`, partial or full, with the off-mark payer closing in full (§6.5), Core `RefreshLeg` (one-byte form), `ClearDeadLeg` (zero open interest), `ClaimResolved` (`posPnl < totalPosPnl`) and a flat classic-SPL `WithdrawCollateral` (§6.6), Governance `LockVoteCoins` and `UnlockVoteCoins` (§7.4), InsuranceModule `RequestWithdraw` and `CancelWithdraw`, and PercolatorVault `RequestWithdrawVault` and `CancelWithdrawVault` (§7.5). Four further proofs cover conditional handler execution. Insurance and buffer withdrawals prove a committed market debit and a matching classic SPL credit under the linked Core, account, PDA and token checks in §6.9 of PROOFS.md. A vault withdrawal credits a surviving classic SPL destination under the linked call, margin and account checks. `ClaimEpoch` and `ClaimQuote` require signed mint and transfer checks respectively. The claim proofs stop before ledger commit. The remaining local results include helper kernels, CPI stages and concrete fixtures (§4.6). Flat-cash exit with an open leg, every other trade, liquidation, the composed wind-down sequence, and paying LP exits still lack a general committed forward proof. | Layers 2 and 3 exit games; the five companion `certified_<mod>_<op>_sound` leaves |
| **G4** | The compiled PercolatorVault share ledger is not shown to refine `VaultStep`, the reducing-fill step of the LP exit game is assumed, and the payout floor additionally needs the no-dilution rely `ValueEnv`. | `vault_deposit_withdraw_no_dilution`, `vault_sovereign_exit_game`, `vault_sovereign_exit_bounded_under_losses` |
| **G5** | **Discharged on compiled Core dispatches.** `core_dispatch_mktInsStepLaw` and `core_dispatch_mktBufStepLaw` derive `MktInsStepLaw` and full `MktBufStepLaw` for all 21 live Core opcodes, and `ins_lp_share_conservation_unconditional_core` / `buf_lp_share_conservation_noBadDebt_core` (§6.8) prove live insurance and non-bad-debt buffer LP share conservation over `CompiledInsStep` / `CompiledBufStep` traces with **no `MktInsStepLaw` or `MktBufStepLaw` hypothesis**. The Layer 0 `CombinedInsTrace` theorem `ins_lp_share_conservation_compiled` still takes `MktInsStepLaw` per abstract Core market step; `CompiledCoreBufStep` derives `w.Inv` along multi-tx Core segments from entry `w.Inv c0` (while `CompiledInsStep` retains per-step `w.Inv c`), and both retain live-market, `poolKey`, no-signer, and (for buffer) `noBadDebt` (`cumBadDebtPaid` invariance) premises. The `InsuranceModule` steps still assume how Core's deposit and withdraw calls change the market's cash; this is not proved for the real Core for every memory layout (§6.8) | `CombinedInsStep` (`ins_lp_share_conservation_compiled`); discharged on `Core.dispatch` by `ins_lp_share_conservation_unconditional_core`, `buf_lp_share_conservation_noBadDebt_core` |
| **G6** | No concrete `CheckedArtifact`, `FullCursorReplayCertificate` or `FullReplayCertificate`, and no discharged source (`SourceCorrespondenceOn`), input or runtime obligations (`CertifiedCoreExec` / `CheckedCursorRuntimeObligations`), for any of the 12 Percolator ELFs. Tracked by `#169`. `CertifiedCoreTrace` lifts checked-Core runs unconditionally (`certified_core_trace_*`) once those artifact and per-tx obligations are supplied | All 12 `TypedCertified*` leaves; `CertifiedCoreTrace` (`PromiseCertifiedForward`) |
| **G7** | Proved for successful slot fills with the stated geometry and active partner checks. | `limit_matcher_user_promises` |
| **G8** | Proved for the encoded funding amount on successful Core updates. | `oracle_adapter_clamp_promises` |
| **G9** | Deployed-byte identity and upgrade-authority freeze are operational checks. The loader rule is a model. | `frozen_upgrade_authority_preserved`, §5.1 |
| **G10** | `CoreWorld` abstracts prices, funding and PnL to value-conserving settlements and models pools globally. Price-dependent claims (margin adequacy, per-market pool isolation, PnL solvency) are not expressible in it. | All of §6.1 |
| **G11** | **`Token2022HandlerPres` is undischarged.** No file proves that each Core handler keeps the Token-2022 invariant inside a non-empty scope (`#180`), so the Token-2022 trace theorems are conditional. `IssuerRule` is a model of the external Token-2022 program. | `token2022_trace_preserves_globalInv`, `token2022_trace_custody` |

**Removed with the legacy stack and not re-proved.** The following results existed as byte-level proofs on
compiled code before the reduction. They are absent from this working tree and remain available in git history:

- genesis-based flat-cash exit, owner-scoped non-interference and multi-DEX exit on compiled traces;
- portfolio and market account sums from genesis;
- constructive wind-down sequences (single-leg, losing-leg, mixed, multi-market) and outage exit on compiled
  dispatch;
- constructive multi-leg liquidation, reduce-only matcher/Core execution and open-leg withdrawal witnesses;
- exact per-rule Core theorems (opening spread, fee and margin calculation, combined price/funding budget);
- linked Core CPI end-to-end witnesses for vault and insurance payments, the vault dispatch share-ledger traces,
  withdrawal-queue non-interference, dust settle and sovereign-exit compiled routes;
- RewardModule account-database traces and committed claim liveness;
- Token-2022 chain preservation, scoped history and thaw witnesses;
- governance escrow redemption and incentives notice composition files.

**Restored since** (each with the limits stated where it is listed): `WaveHandlers` for all 21 opcodes and with it
the compiled-trace invariant, authorization and frozen-rule theorems of §4.3 (§6.7). **Partly restored:**
single-transaction forward theorems for Core Ops 7 (flat, classic SPL), 10, 13, 14, 16, 17 and 19 and for Governance
Op 2 instead of the constructive sequences (§6.3, §6.6); the mode-1 reduce-only bilateral close, partial or full,
instead of general reduce-only execution (§6.5); request, cancel and re-request of the insurance, buffer and vault
exit queues. Insurance and buffer exits now connect the committed request and wait to a conditional
classic SPL payment. A positive vault withdrawal also has a conditional classic SPL credit (§7.5). Token-2022
trace preservation still requires `Token2022HandlerPres`. Linked Core calls have execution and frame facts (§7.4). The market-field write frames of §6.4 cover all 21 opcodes for the
four oracle fields (`Liquidate` in both modes) and all opcodes except `ClearDeadLeg`, buffer-moving opcodes, and mode-0
`Liquidate` for the bad-debt and buffer fields, and §6.8 discharges both `MktInsStepLaw` and `MktBufStepLaw` across all 21 Core opcodes.
The compiled six-program per-opcode refinement into `Percolator6World` (§7.4 `Promise6ProgCompiledRefinement`,
`Promise6ProgCompanionCpi`, `Promise6ProgLinkedCpi`, `PromiseCrossProgramAudit`, `Promise6ProgLinkedWitness`, via
`OpContractAuto`, `#220` Stage 1 & Stage 2) closes `percolator6_compiled_safety_star` over `CompiledPercolator6Step`
and `MultiProgTxStep` with concrete `CoreStep` constructors, zero `coreRebalance`, and 100% pure pre-state `progAdm`
(zero `CoreRely` on covered non-Core-CPI companion ops and real 2-level linked `InsuranceModule` Op 2; remaining companion ops
(CPI-invoking and unported CPI-free ops) remain outside `progAdm`, and `CompiledPercolator6Step.companion` retains `CoreRely` for backwards
compatibility). The other items of the list are unchanged.

Earlier known boundaries still apply: there is no whole-trace PnL-solvency theorem, no chain-wide no-saturation
guarantee without raw-basis and keeper-rate hypotheses, and no general unwind progress without supplied
liquidity.

## 9. Trusted computing base

| Item | Status |
|---|---|
| Lean 4 kernel | Trusted. `v4.36.0`. |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` only, checked transitively by the hygiene audit over the two prefixes `Percolator.Verify.` and `Percolator.Core.Kernels.Specs.` |
| `lean-svm` runtime model | Trusted at the pinned revision: `SvmState`, `SolanaM`, account serialization, `commitTx`, CPI model, SPL Token and Token-2022 rules, PDA derivation, `ProgramMachine`. |
| `lean-svm` compiler and `--certify` validators | Trusted to the extent described in §5.1. No Percolator artifact is instantiated in Lean. |
| `TypedWorld` fields | Assumptions: off-curve vault PDA, scoped seed uniqueness, signer policy. |
| Named hypotheses | `RefinesStep`, `RefinesStutterStep`, `MktInsStepLaw` / `MktBufStepLaw` (discharged on Core opcodes in §6.8, abstract in `CombinedInsStep`), `Token2022HandlerPres`, `IssuerRule`, `CoreRely` (on CPI-bearing companion steps), CPI contracts, the `ProgressEnv` and `Env` (`ValueEnv`) relies. See §8. `WaveHandlers` is proved (§6.7) |
| Hygiene audit | [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) also runs a **syntactic** heuristic for vacuous existentials. It is not a semantic non-vacuity proof. |
| Model adequacy | That `CoreWorld`, `Percolator6World`, `Lp`, `Trader` and `Escrow` describe the real protocol is a matter of human review. That is the point of keeping them short. |

## 10. Reproduce

```bash
# Proofs and the hygiene audit (axioms, sorry, theorem counts).
lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck

# Every module is imported, and the certified index matches the 12 leaves.
python3 -B scripts/check_orphans.py
python3 -B scripts/check_certified_artifacts.py

# Documentation anchors, declaration labels and compiler pins.
python3 -B scripts/check_docs.py

# Compile and --certify the 13 ELFs, then run the LiteSVM suites and Rust tests.
./scripts/build-and-test.sh
```

The three Python checks read source text only. They do not run Lean, the compiler or any test.
