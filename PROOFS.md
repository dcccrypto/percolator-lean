# `percolator-lean` Formal Verification Architecture & TCB Reference

Verification architecture, module dependency map, trusted computing base (TCB), and certified binary pipeline for `Percolator.Verify.*`.

---

## 1. Pure Lean 4 Kernel Standards & Build-Enforced Hygiene

Every theorem in `Percolator.Verify.*` is verified directly in the Lean 4 kernel (`leanprover/lean4:v4.36.0`) atop `LeanSVM.Verify` (`lean-svm`), with build-time enforcement by [`Percolator.Verify.HygieneCheck`](Percolator/Verify/HygieneCheck.lean) (imported by the root [`Percolator.lean`](Percolator.lean) target):

- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` only (`0` custom axioms).
- **Proof discipline:** `0 sorry`, `0` compiler warnings, `0` `maxHeartbeats` bumps, `0 bv_decide`, `0 native_decide`.
- **Statement hygiene (`LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify."`):** Fails `lake build` if any theorem in `Percolator.Verify.*` introduces an unused or unconstrained existential binder (`∃ x, ...`) or non-standard axiom.
- **Record-field linkage (`Hygiene.auditRecordLinkage` / `auditRecordLinkageMulti`):** Audits `Spec.SettleRecord` (`valid` + `linkedToChain`), `Spec.MktValueEvent` (`valid`), and `Spec.MatcherTradeLeg` (`valid`) to ensure every record field is constrained against serialized chain bytes.
- **Scale:** 20 verification modules under `Percolator/Verify/` totaling **61,926 LoC** (**528** top-level `theorem` declarations; **3,928** audited kernel declarations reported by `Hygiene.auditNamespace`).
- **End-to-end runtime verification:** **17/17** LiteSVM suites plus **46/46** Rust/LiteSVM `boring_tests` (`cargo test --manifest-path svm-runner/Cargo.toml --release`, both run automatically by `./scripts/build-and-test.sh`).

---

## 2. Verification Module Dependency Map (`Percolator/Verify/`)

```
LeanSVM.Verify ──► Assumptions ──┬──► MainnetFacts ──────────────────────┐
                        │        ├──► Spec ──► KernelSpecs ──► HandlerFramesA/B/C ──► HandlerFrames ──┐
                        │        │      │                                                               │
                        │        │      └──► T11InsuranceModule ──────────┐                             ▼
                        │        ├──► T2OutflowAuth ──► Liveness ─────────┼──► Promises ──► Composition ──► HygieneCheck
                        │        ├──► T5OracleAuth ───────────────────────┤
                        │        ├──► T6ShareMath ────────────────────────┤
                        │        ├──► T9RewardModule ──► T10Rounding ─────┤
                        │        └──► T12LimitMatcher ────────────────────┘
                        │
   LeanSVM.Verify ──────┴──────────► T7BlackoutAndT8AmmEdge ──────────────┘
```

| Module | LoC | Top-Level Thms | Role in Verification Stack |
|---|---:|---:|---|
| [`Assumptions.lean`](Percolator/Verify/Assumptions.lean) | 498 | 34 | `PercolatorTCB`, `DeploymentFacts`, W1 `Ed25519CryptoAssumptions`, `FieldSpan` layout disjointness, dead-opcode rejection (`dispatch_dead_ops_always_fail`), and `Percolator.Program` → `LeanSVM.Verify` bridges. |
| [`MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean) | 346 | 13 | Concrete 0-hypothesis `mainnetDeploymentFacts`, 1-hypothesis `mainnetPercolatorTCB`, kernel-decided SHA-256 PDA & Ed25519 curve checks (`by decide`), certified ELF SHA-256 constants, and W4 `LoaderLinkedTrace` freeze helpers. |
| [`Spec.lean`](Percolator/Verify/Spec.lean) | 2,093 | 77 | 4-bucket `ChainDexConserved` (`C + I + R + F = V ≤ T`), `ChainMktMaxFrontValid`, `ChainMktPotMutex` (`realizedPool = 0 ∨ insFronted = 0`), `MktInsStepLaw`, `AdlScaleBound`, byte-linked `SettleRecord.linkedToChain` & `OracleMarkClamped`, `BoundedStepEvent` (with explicit trade fee/spread/loss bounds), `NoNonBankruptcyAdlDilution`, `ActiveLegMarginPositive`, `ChainStepSummary`. |
| [`KernelSpecs.lean`](Percolator/Verify/KernelSpecs.lean) | 14,349 | 153 | Compiled specs for internal core kernels (`creditMarketFromLoser`, `realizeFrontedPnl`, `realizeWinnerPnl`, `creditTradeFee`, `computeBuiltInFunding`, `settleFirewallLoss`, `applyAdlToSide`, `settleAndRefreshLeg`, `syncLegMargins`, `tradeCore`/`tradeNettedCore`, `OtherMktLegsPres`). |
| [`T2OutflowAuth.lean`](Percolator/Verify/T2OutflowAuth.lean) | 583 | 7 | Compiled 4-site SPL outflow authorization (`Op 7, 9, 12, 21`) and `Op 12` mode 0/1 separation. |
| [`T5OracleAuth.lean`](Percolator/Verify/T5OracleAuth.lean) | 2,118 | 21 | Compiled `handleUpdateOracle` speed limit, directional `kLong`/`kShort` & `computeBuiltInFunding` linkage, `checkFundingCfg`, survival slots, and dead-op rejection in `OracleAdapter` / `OracleAmmMatcher`. |
| [`T6ShareMath.lean`](Percolator/Verify/T6ShareMath.lean) | 463 | 11 | `PercolatorVault` anti-inflation (`DEAD_PV_SHARES = 1_000`), `SharePool` round-trip bounds, owner-gated withdraw, DEX pinning, and entry margin `≥ minMm`. |
| [`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean) | 1,665 | 30 | `K = 4` blackout survival bound (`< 381 bps`), compiled `OracleAmmMatcher` quote edge/staleness bounds, DEX pinning, unauthenticated vol invariance, and post-ADL mode-4 guard. |
| [`T9RewardModule.lean`](Percolator/Verify/T9RewardModule.lean) | 795 | 8 | `RewardModule` `xy=k` batch auction conservation, solvency, quiet-epoch cap, `2×` reserve ratchet bound, dust-bid decay, and SPL transfer proof. |
| [`T10Rounding.lean`](Percolator/Verify/T10Rounding.lean) | 2,008 | 26 | Compiled rounding monotonicity (`MathSpecs`), 100%-to-rewards `creditTradeFee`, exact winner payout, senior `insFronted` repayment, and floored pro-rata `haircutPayoutU64`. |
| [`T11InsuranceModule.lean`](Percolator/Verify/T11InsuranceModule.lean) | 3,416 | 19 | Compiled `InsuranceModule` handler specs (`InitPool` PDA + cooldown, `DEAD_INS_SHARES = 1_000`, `I + F` deposit, unblocked cash-only withdraw) and coupled Core + `InsuranceModule` → `InsPoolStep` cash-floor theorem. |
| [`T12LimitMatcher.lean`](Percolator/Verify/T12LimitMatcher.lean) | 212 | 3 | `LimitMatcher` `Sysvar1nstructions` caller & `lpPfl` authentication, cross-owner grief impossibility, and symmetric OCO partial-fill cleanup. |
| [`Liveness.lean`](Percolator/Verify/Liveness.lean) | 6,009 | 18 | Constructive 1-tx `SanitizedTx` withdrawal (`ChainWithdrawReady`), active-leg margin `≥ minMm`, constructive single-tx success for `Op 14/13/16/17` (`p8_all_outage_exit_ops_constructive`), bounded outage exit (`≤ OI₀ + 4` txs), Change 1 single-leg wind-down step progress & `activeLegs` bounded termination (`change1_winddown_step_progress`, `p8_winddown_activeLegs_bounded_termination`, `p8_winddown_progress_liveness_bounded_steps`), and dead-market non-interference. |
| [`HandlerFramesA.lean`](Percolator/Verify/HandlerFramesA.lean) | 4,011 | 9 | Compiled `ChainStepSummary` + footprint frames (`HandlerFootprint`) for Ops `0, 2, 4, 5, 6, 7, 8, 9` (including off-curve `DexVault` PDA check in `Op 0`). |
| [`HandlerFramesB.lean`](Percolator/Verify/HandlerFramesB.lean) | 11,685 | 7 | Compiled `ChainStepSummary` + footprint frames for Ops `10–14, 16–17` (settlement, bilateral trade, mode 0/1 liquidate, clear dead leg / Change 1 wind-down, start wind-down, resolve, claim). |
| [`HandlerFramesC.lean`](Percolator/Verify/HandlerFramesC.lean) | 6,458 | 8 | Compiled `ChainStepSummary` + footprint frames for Ops `18, 19, 21, 22, 23` (under `CpiPolicyAgave` + concrete realloc witness) + dead ops (`1, 3, 15, 20, ≥ 24`). |
| [`HandlerFrames.lean`](Percolator/Verify/HandlerFrames.lean) | 293 | 1 | Master 20-opcode + dead-op `dispatch_chainStepSummary` discharging `PercolatorDispatchStepSummary` on `Percolator.Program.dispatch`. |
| [`Promises.lean`](Percolator/Verify/Promises.lean) | 3,744 | 53 | Constructive `InitDex` genesis (`initDex_establishes_chainGlobalInv`), trace folds, trace-level safety & accounting theorems, whole-trace `PotMutex` (`pot_mutex_insurance_waits_for_losers_trace`), Change 1 single-leg wind-down termination (`change1_winddown_bounded_termination_promise`), W1 `SanitizedTx` & W4 `LoaderLinkedTrace` lifts. |
| [`Composition.lean`](Percolator/Verify/Composition.lean) | 1,155 | 30 | Concrete instantiation of `Promises` with `HandlerFrames.dispatch_chainStepSummary`, `MainnetFacts.mainnetDeploymentFacts`, `mainnetPercolatorTCB hUnique`, `mainnet_pot_mutex_insurance_waits_for_losers_trace`, `mainnet_frozen_loaderLinked_pot_mutex_trace`, `mainnet_change1_winddown_bounded_termination_promise`, W1/W4 lifts, and 0-hypothesis non-vacuity witnesses. |
| [`HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) | 25 | — | Build-enforced `Hygiene.auditNamespace` (`3,928` audited kernel declarations) + `auditRecordLinkage` check on every `lake build`. |
| **Total (`Percolator/Verify/`)** | **61,926** | **528** | **20 modules · `3,928` audited kernel declarations · 0 `sorry`, 0 warnings, 0 heartbeat bumps, pure `[propext, Classical.choice, Quot.sound]`** |

---

## 3. Trusted Computing Base (TCB)

| TCB Component | Formal Status | Verification / Assumption Boundary |
|---|---|---|
| **Lean 4 Kernel & Build Hygiene** | `[propext, Classical.choice, Quot.sound]` | Enforced automatically on every `lake build` by `HygieneCheck` across all `3,928` audited kernel declarations (`0 sorry`, `0` warnings, `0` heartbeat bumps, `0 bv_decide`, `0 native_decide`, `0` unconstrained existentials). |
| **Cryptographic PDA & Signature Assumptions** | `PercolatorTCB` (`Assumptions.lean`, `MainnetFacts.lean`) | Concrete SHA-256 PDA derivations and 255-bit Ed25519 off-curve checks are decided in-kernel (`by decide`, `0` axioms). Bounded `≤ 512 B` SHA-256 second-preimage resistance for `DexVault` (`hUnique`) and Ed25519 signature unforgeability (`Ed25519CryptoAssumptions`) remain explicit assumptions. |
| **`lean-svm` World Model (W1–W4)** | `LeanSVM.Verify` | Agave runtime/syscall faithfulness (`SanitizedTx`, `CpiPolicyAgave`, `AgaveExternalIxStep`, `LoaderLinkedTrace`, `HandlerFootprint`, `ProgramTrace`) and classic SPL Token v1 (`Tokenkeg…`) semantics remain in the runtime TCB. |
| **sBPF Compiler Pipeline (`--certify`)** | `lean-svm build ... --certify` | All 9 production binaries pass `--certify` (`certifyLoweredProg`, `validateOptProgram`, `validateProgramRefinement` with `0` unverified peephole rewrites). The lowering/optimization validators and ELF encoder remain in the compiler TCB. |
| **On-Chain Immutability (W4)** | `LoaderLinkedTrace` | W4 bytecode immutability (`mainnetAllProgramsFrozen`) requires BPF Loader v3 upgrade authorities to be burned to `None` (`data[12] = 0`). |

---

## 4. Certified Binary Build & SHA-256 Overview

All 9 production sBPF v3 binaries are built with `lean-svm build ... --certify` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh) with `0 B` heap and `0 B` `.rodata`, and their SHA-256 digests are pinned in [`MainnetFacts.lean`](Percolator/Verify/MainnetFacts.lean):

| Binary (`build/*.so`) | Lean Module | Size (Bytes) | Certification | ELF SHA-256 (`sha256sum build/*.so` & `MainnetFacts.lean`) |
|---|---|---:|---|---|
| `percolator.so` | [`Percolator.Program`](Percolator/Program.lean) | **121,824** | `--certify` | `52bb58c09e5c749f2a868fe38e1053104a75fe43c8b17869fa24ccb15faafdaa` |
| `insurance_module.so` | [`Percolator.InsuranceModule`](Percolator/InsuranceModule.lean) | **17,120** | `--certify` | `30bde70eede407feb85f42182e187493317e034d0fbcc49a6bb1e26cdffe5314` |
| `matcher.so` | [`Percolator.Matcher`](Percolator/Matcher.lean) | **6,672** | `--certify` | `641f24246afcccb768130d6d87c2679a72fb56fc054aae1ce7065c1c13b704d8` |
| `limit_matcher.so` | [`Percolator.LimitMatcher`](Percolator/LimitMatcher.lean) | **16,024** | `--certify` | `5782a0f7c675718c4a804abc84e4516896cc4f2c6330e4ade6294cd35fdb49a6` |
| `oracle_amm_matcher.so` | [`Percolator.OracleAmmMatcher`](Percolator/OracleAmmMatcher.lean) | **25,968** | `--certify` | `68624c5d04f53fcd7c7ed2004f17a9c7320e02f5c9af5bf6e4d1814bb48efb7f` |
| `oracle_adapter.so` | [`Percolator.OracleAdapter`](Percolator/OracleAdapter.lean) | **19,408** | `--certify` | `801830f6b451b4a1d2cadc76dc17f72a0b84b89dbe6477b83b04402bf78fa45d` |
| `ewma_oracle.so` | [`Percolator.EwmaOracle`](Percolator/EwmaOracle.lean) | **22,864** | `--certify` | `7565a2479decc2e84cbd1cade31484ac3e012dac07747a0cd480d9822a7d104a` |
| `percolator_vault.so` | [`Percolator.PercolatorVault`](Percolator/PercolatorVault.lean) | **34,456** | `--certify` | `b7642c098be9ad83000e32bb34202012d8f51316f16150777014033323989ef9` |
| `reward_module.so` | [`Percolator.RewardModule`](Percolator/RewardModule.lean) | **27,520** | `--certify` | `be86c43e88dbfae29a99f1fd2f23cb8e4a0e5663c46ba83525c2bd0c16578521` |
