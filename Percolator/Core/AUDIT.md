# Percolator Core Formal Audit Guide (`Percolator.Core`)

This audit guide documents the formally verified promises for **`Percolator.Core`** — the core cross-margin perpetuals exchange program (`21` live opcodes + dead-opcode rejection) — stated directly over the **real compiled `Percolator.Core.dispatch`** and **`Percolator.Core.entrypoint`**.

- **Declarative DSL Handlers (`handler = model`, READ THIS — 21/21 ALL Live Core Ops!):**
  - [`Percolator/Core/Impl/Core.lean`](Impl/Core.lean) — Op 14 (`startWindDownHandler`) and Op 22 (`clearMatcherHandler`, `bindMatcherHandler`) on `VerifiedHandlerEv` (`DeclEvent.silent`, zero `sol_log_64` overhead)
  - [`Percolator/Core/Impl/SimpleOpsDsl.lean`](Impl/SimpleOpsDsl.lean) — Ops 5, 16, 19 (`initPortfolioHandler`, `resolveMarketHandler`, `closeAccountHandler`) on `VerifiedHandlerEv` / `VerifiedHandlerNEv 2` / `VerifiedCloseHandlerSilent` (zero `sol_log_64` overhead)
  - [`Percolator/Core/Impl/AdminOpsDsl.lean`](Impl/AdminOpsDsl.lean) — Ops 4, 13, 17 (`updateOracleHandler`, `clearDeadLegCloseHandler`, `claimPayoutHandler`) on `VerifiedHandlerEv` / `VerifiedHandlerNEv 2` / `VerifiedHandlerNEv 3` (`DeclEvent.silent`, `DslArith`, `DslBranch`, `DslMultiWrite`)
  - [`Percolator/Core/Impl/InitOpsDsl.lean`](Impl/InitOpsDsl.lean) — Ops 0, 2 (`initDexCheckHandler`, `initDexWriteHandler`, `createMarketValidateHandler`, `createMarketInitHandler`) on `VerifiedHandlerEv` (`DeclEvent.silent`)
  - [`Percolator/Core/Impl/Cash.lean`](Impl/Cash.lean) — Ops 6, 8, 24 (`depositCollateralHandler`, `depositInsuranceHandler`, `depositBufferHandler`) on shared `Query.CpiUpdate2` + `SplTransferCall` + `DslArith.pubkeyEq4`
  - [`Percolator/Core/Impl/VaultPayoutsDsl.lean`](Impl/VaultPayoutsDsl.lean) — Ops 9, 25, 21 (`withdrawInsuranceHandler`, `withdrawBufferHandler`, `claimRewardHandler`) on shared `Query.CpiUpdate2` `payoutHandler` + PDA `SplTransferCall` + `DslArith.pubkeyEq4`
  - [`Percolator/Core/Impl/Withdraw.lean`](Impl/Withdraw.lean) — Op 7 (`withdrawCollateralHandler`) on `VerifiedCpiHandler2` + `SplTransferCall` + pure margin/solvency specs
  - [`Percolator/Core/Impl/TradeDsl.lean`](Impl/TradeDsl.lean) — Op 10 (`handleRefreshLegDsl`) and Op 11 (`handleTradeDsl`) on `DslGenericEntry` + `DslLoop.SlotTable` + `DslArith` + `DslBranch` + `DslTrailAndMatcher` (`dup_of` role 5→3)
  - [`Percolator/Core/Impl/TradeMatcherDsl.lean`](Impl/TradeMatcherDsl.lean) — Op 23 (`handleTradeWithMatcherDsl`) on `DslTrailAndMatcher` + matcher CPI
  - [`Percolator/Core/Impl/LiquidateDsl.lean`](Impl/LiquidateDsl.lean) — Op 12 (`handleLiquidateDsl`) wiring live DSL prefix/check/CPI helpers (`unpackLiq7Flat`, `checkLiqStateDsl`, `checkLiqCustodyDsl`, `runLiqFeeCpi`); 18 pure spec/plan helpers (`computeLiqPlan`, `computeMode0Market`, `liqPflLegsTable`, `liqFeeSplCall`, `liquidateDslEntry`, etc.) remain informational `DEAD IMPL` specs not yet lowered through `LowerTrace`
- **Compiled Program Wiring & Shared Kernels (0 imperative top-level ops remaining):**
  - [`Percolator/Core/Dispatch.lean`](Dispatch.lean), [`Percolator/Core/SimpleOps.lean`](SimpleOps.lean), [`Percolator/Core/VaultOps.lean`](VaultOps.lean), [`Percolator/Core/TradeAndLiqOps.lean`](TradeAndLiqOps.lean), [`Percolator/Core/Kernels.lean`](Kernels.lean)
- **Audit Promises & Paired Non-Vacuity Witnesses (READ THIS — 47/47 promises, 21/21 live Core ops + C13/C14 ledgers):**
  - [`Percolator/Core/Audit/Core.lean`](Audit/Core.lean) — Ops 14, 22 (`RefinesEv` direct refinement to `Impl` + permissionlessness/owner-auth) + master `AllPromises` bundle
  - [`Percolator/Core/Audit/Withdraw.lean`](Audit/Withdraw.lean) — Shared vault audit combinators (`VaultTransferPromise`, `VaultRejectPromise`, `VaultBookNV`, `VaultRejectNV`, `RefinesEv`) + Op 7 (`WithdrawCollateral`)
  - [`Percolator/Core/Audit/Cash.lean`](Audit/Cash.lean) — Ops 6, 8 (`DepositCollateral`, `DepositInsurance`)
  - [`Percolator/Core/Audit/BufferAndIns.lean`](Audit/BufferAndIns.lean) — Ops 9, 21, 24, 25 (`WithdrawInsurance`, `ClaimReward`, `DepositBuffer`, `WithdrawBuffer`)
  - [`Percolator/Core/Audit/AdminAndOracle.lean`](Audit/AdminAndOracle.lean) — Ops 0, 2, 4, 5, 19 (`InitDex`, `CreateMarket`, `UpdateOracle`, `InitPortfolio`, `CloseAccount`)
  - [`Percolator/Core/Audit/WindDown.lean`](Audit/WindDown.lean) — Ops 13, 16, 17 (`ClearDeadLeg`, `ResolveMarket`, `ClaimResolved`)
  - [`Percolator/Core/Audit/TradeAndLiq.lean`](Audit/TradeAndLiq.lean) — Ops 10, 11, 23 (`RefreshLeg`, `Trade`, `TradeWithMatcher` — 6 promises + 6 `*NV` in `TradeAndLiqPromises`)
  - [`Percolator/Core/Audit/LiquidateDsl.lean`](Audit/LiquidateDsl.lean) — Op 12 (`Liquidate`: `LiquidateMode0BankruptcySafety`, `LiquidateMode1TakeoverAndPartial`, `LiquidateRejectsInvalid`, `LiquidateRejectsHealthyOrStale` + 4 paired `*NV` witnesses)
  - [`Percolator/Core/Audit/Ledger.lean`](Audit/Ledger.lean) — Audit reachable-state inductive (`CoreAuditReachable`, carried `auditLedgerFunds` with zero per-step `VaultLive`), cross-op ledger promises C13 (`CoreBucketVaultLedger`, classic-SPL scope, `runCoreWithCpi` + `CpiPolicyAgave` + `token2022CpiIsolated` covering all 21 ops including Op 23 matcher CPIs), C14 (`PflMarginHeaderLedger`), and unconditional P6 on reachable states (`WithdrawCollateralIMReachable`, composing C14 directly into Op 7 with zero `pflTotalsExact` or `VaultLive` premise); multi-step Genesis-to-trace safety and concrete witnesses (5-step Genesis, active-leg, `.externalNonSpl`, Op 12 `Liquidate`, non-vacuous Op 23 `TradeWithMatcher`, and Token-2022 170B ATA) in [`CoreGenesisLedgerTrace.lean`](../Verify/CoreGenesisLedgerTrace.lean), [`CoreGenesisTraceWitness.lean`](../Verify/CoreGenesisTraceWitness.lean), and [`CoreGenesisTraceExtraWitness.lean`](../Verify/CoreGenesisTraceExtraWitness.lean), [`CoreGenesisTraceOp23Witness.lean`](../Verify/CoreGenesisTraceOp23Witness.lean)
- **Executable ABI Tests (real `Percolator.Core.entrypoint` `#guard`s):**
  - [`Percolator/Core/Abi/`](Abi/) (`Core.lean`, `BufferAndIns.lean`, `AdminAndOracle.lean`, `WindDown.lean`, `TradeAndLiq.lean`, `Fixtures.lean`)
- **Audit Surface Gate & Hygiene Check:** [`Percolator/Core/Check.lean`](Check.lean)
- **Kernel-Checked Proofs (machine-verified, no human read needed):** [`Percolator/Core/Proofs/`](Proofs/) and [`Percolator/Verify/`](../Verify/)

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

You do **not** need to read `Proofs/*.lean` to audit what `Percolator.Core` guarantees. Human audit covers only `Impl/*.lean`, `Audit/*.lean`, the remaining imperative handlers (`SimpleOps.lean`, `VaultOps.lean`, `TradeAndLiqOps.lean`), and the named trust assumptions below:

| Lean syntax | Rust mental model |
|---|---|
| `def MyPromise : Prop := ...` | A formal specification / security property (a type whose inhabitants are proofs). |
| `theorem my_proof : MyPromise := ...` | A kernel-checked compile-time proof that `MyPromise` holds for **all** inputs. |
| `∀ x, P x` / `∃ x, P x` | Exhaustive over all 2⁶⁴ inputs (`∀`) / concrete satisfying fixture (`∃`). |
| `coreOk c pid ms sg ix = true` | Transaction succeeded under the real `Percolator.Core.dispatch` with `defaultCpiHandler`. |
| `runCore c pid ms sg ix` | Committed post-transaction `Chain` (equals `c` on error, committed writebacks on `.ok`). |
| `RefinesEv h idx ms sg ix` | Exact `Contract.Outcome` equivalence between real `Percolator.Core.dispatch` and the declarative `VerifiedHandlerEv` model `h` (success commit and error rollback; exact numeric error codes are outside `Outcome`). |
| `*NV` (Non-Vacuity Witness) | A proved integration test (`∃ c ..., ...`) showing every promise's preconditions are satisfiable on a real concrete transaction (prevents `False → anything` vacuous proofs). |
| `#core_audit_check Percolator.Core` | Compile-time checker enforcing import isolation, SDK reach whitelist, 1-to-1 promise/NV pairing, and exact LOC accounting (plus informational `DEAD IMPL`/`DEAD PROOFS` reporting). |
| Reproduce locally | `lake build --wfail Percolator.Core.Check` |

---

## Audit Surface Metrics (`#core_audit_check Percolator.Core`)

Measured by [`Percolator/Core/Check.lean`](Check.lean) on `lean-svm@2db81bbf`:

| Metric | Before (`461d829e`) | After (`iss-229-reach`, 21/21 DSL) | Delta | Notes |
|---|---:|---:|---:|---|
| `Impl` (DSL specs) | `377` | `1,731` | `+1,354L` | All 21/21 Core ops now in `Impl/` (`Core`, `SimpleOpsDsl`, `AdminOpsDsl` `240L`, `InitOpsDsl` `245L`, `Cash`, `VaultPayoutsDsl`, `Withdraw`, `TradeDsl`, `TradeMatcherDsl`, `LiquidateDsl`) |
| `ProgImpl` (compiled ops + kernels) | `2,149` | **`1,423`** | **`-726L`** | Deleted all hand-written top-level handlers across `SimpleOps.lean`, `VaultOps.lean`, and `TradeAndLiqOps.lean`; includes `#265` portfolio-health Op 12 guard in `Kernels.lean` |
| `Audit` (statements + `*NV`) | `1,254` | `2,045` | `+791L` | Full 21/21 live Core ops + Op 12 `#259`/`#265` + `#34` self-authority SPL v1 / Token-2022 170B ATA `iff` + C13/C14 Audit-reachable ledgers (`47/47` promises + paired `*NV`) |
| `Audit / (Impl + ProgImpl)` | `0.50x` | **`0.65x`** | `+0.15x` | `(Impl + Audit) / Impl = 1.65x` |
| `SvmAud` (reached SDK) | `2,471` | `3,365` | `+894L` | Reached `DslEvent`, `DslCloseSilent`, `DslCpiEffect`, `DslSplForward`, `Token2022Cpi`, `DslGenericEntry`, `DslLoop`, `DslBranch`, `DslMultiWrite`, `DslLifecycle`, `DslTrailAndMatcher` |
| `Proofs` | `14,924` | `45,275` | `+30,351L` | Full DSL proofs & `*NV` witnesses (`5,476` Proofs + `55` Audit theorems) |
| `Abi` (`#guard` suite) | `627` | `627` | `0L` | All real `Core.entrypoint` ABI tests passing |
| `promises` | `41/41` | **`47/47`** | **`+6`** | **21/21 live Core ops + Op 12 `#259`/`#265` + C13/C14 ledgers** with 1-to-1 outer-`∃` `*NV` witnesses |

---

## Certified sBPF Artifact & Per-Op CU Benchmark

Compiled and certified with `lake build --wfail Percolator.Core.Dispatch && lake exe lean-svm build Percolator.Core.Dispatch Percolator.Core.entrypoint -o build/percolator.so --certify`:

- **Binary:** `build/percolator.so` — **`130,528` bytes** (`16,274` sBPF v3 instructions, `87` helpers, `.rodata = 0 B`, `stack frame = 808 B`, `639` spills, **`heap alloc = 0 B` zero-allocation**).
- **FIPS 180-4 SHA-256:** `a162bb5c38723c24538f550ecce09cf834479f6240da403945945229c587a8a9` (pinned in [`TypedCertifiedCore.lean`](../Verify/TypedCertifiedCore.lean) and [`TypedCertifiedIndex.lean`](../Verify/TypedCertifiedIndex.lean)).
- **4/4 `--certify` Stages:** ELF verify PASSED, `validateLowerProgramABICursorScratch = true`, `certifyLoweredProg = true`, `validateOptProgram = true` (`373` verified pass steps), `validateProgramRefinement = true` (`0` unverified peephole rewrites).
- **LiteSVM Execution Evidence:** `102/102` `cargo test --release` + all `17/17` `svm-runner` suites (including 1,000-step + 5,000-step stateful fuzzers) PASS.

### Per-Op LiteSVM CU Benchmark (21/21 Live DSL Ops, `130,528 B`)

| Op | Instruction | DSL Implementation | LiteSVM CU (`21/21` ELF) |
|---:|---|---|---:|
| **0** | `InitDex` (Suite 1 real PDA vault CPI) | `Impl/InitOpsDsl.lean`: `initDexCheckHandler` + 4 CPIs + `initDexWriteHandler` | `5,346 CU` |
| **2** | `CreateMarket` (Suite 2) | `Impl/InitOpsDsl.lean`: `createMarketValidateHandler` + `createMarketInitHandler` | `945 CU` |
| **4** | `UpdateOracle` (Suite 3 / 8x batch) | `Impl/AdminOpsDsl.lean`: `updateOracleHandler` (`VerifiedHandlerEv`, `DeclEvent.silent`) | `660 CU` (`5,560 CU` 8x) |
| **5** | `InitPortfolio` | `Impl/SimpleOpsDsl.lean`: `initPortfolioHandler` (`VerifiedHandlerEv`, `DeclEvent.silent`) | Suite 2 / 12 PASS |
| **6, 8, 24** | `Deposit{Collateral,Insurance,Buffer}` | `Impl/Cash.lean`: shared `Query.CpiUpdate2` `depositHandler` + SPL CPI | `1,755 / 1,765 / 1,778 CU` |
| **7** | `WithdrawCollateral` (0-leg) | `Impl/Withdraw.lean`: `withdrawCollateralHandler` + PDA SPL CPI | `2,212 CU` |
| **9, 25, 21** | `Withdraw{Insurance,Buffer}` / `ClaimReward` | `Impl/VaultPayoutsDsl.lean`: shared `Query.CpiUpdate2` `payoutHandler` + PDA SPL CPI | `1,860 / 1,873 / 1,872 CU` |
| **10** | `RefreshLeg` (Suite 3) | `Impl/TradeDsl.lean`: `handleRefreshLegDsl` (`DslGenericEntry` + `SlotTable`) | `1,320 CU` |
| **11** | `Trade` (Suite 3 mode=0 / Suite 15 mode=4) | `Impl/TradeDsl.lean`: `handleTradeDsl` (`DslGenericEntry` + `dup_of` 5→3) | `4,088 / 6,699 CU` |
| **12** | `Liquidate` (Suite 4 / 16-leg m1) | `Impl/LiquidateDsl.lean`: `handleLiquidateDsl` (`unpackLiq7Flat` + `checkLiqStateDsl`/`CustodyDsl`) | `4,224 / 31,894 CU` |
| **13** | `ClearDeadLeg` (Suite 6 post-ADL) | `Impl/AdminOpsDsl.lean`: `clearDeadLegCloseHandler` (`VerifiedHandlerNEv 2`, `DeclEvent.silent`) | `1,355 CU` |
| **14** | `StartWindDown` | `Impl/Core.lean`: `startWindDownHandler` (`VerifiedHandlerEv`, `dsl_entry`) | `319 CU` |
| **16** | `ResolveMarket` (Suite 11) | `Impl/SimpleOpsDsl.lean`: `resolveMarketHandler` (`VerifiedHandlerNEv 2`, `DeclEvent.silent`) | `474 CU` |
| **17** | `ClaimResolved` | `Impl/AdminOpsDsl.lean`: `claimPayoutHandler` (`VerifiedHandlerNEv 3`, `DeclEvent.silent`) | Suite 4 / 12 PASS |
| **19** | `CloseAccount` (Suite 6 rent reclaim) | `Impl/SimpleOpsDsl.lean`: `closeAccountHandler` (`VerifiedCloseHandlerSilent`) | `1,153 CU` |
| **22** | `SetPortfolioMatcher` (clear / bind) | `Impl/Core.lean`: `clearMatcherHandler` / `bindMatcherHandler` | `186 / 218 CU` |
| **23** | `TradeWithMatcher` (Suite 9 open / close) | `Impl/TradeMatcherDsl.lean`: `handleTradeWithMatcherDsl` | `6,162 / 4,950 CU` |

---

## Implementation Checklist (All 21/21 Live Core Opcodes + Dead Opcodes)

### All 21 Live DSL `handler = model` Opcodes

| Op | Handler | DSL Spec (`Impl/`) | Audit File & Promises (`*NV` 1-to-1) | Security Summary |
|---:|---|---|---|---|
| **0** | `SimpleOps.handleInitDex` | `Impl/InitOpsDsl.lean` (`initDexCheckHandler`, `initDexWriteHandler`) | `Audit/AdminAndOracle.lean`: `InitDexGenesisAndVault`, `InitDexRejectsAlreadyInitOrUnsigned` | On-chain PDA vault creation & Token-2022 mint guard (`allowFreeze`), canonical SPL/Token-2022 + System program checks, and 17-word genesis `Dex` initialization. |
| **2** | `SimpleOps.handleCreateMarket` | `Impl/InitOpsDsl.lean` (`createMarketValidateHandler`, `createMarketInitHandler`) | `Audit/AdminAndOracle.lean`: `CreateMarketInitAndDexId`, `CreateMarketRejectsBadParams` | Monotonic `nextMarketId` increment, `K+1=5` compounded solvency envelope + `maxFrontBps ≤ BPS_DEN` + funding config guard, and 58-word `Market` initialization. |
| **4** | `SimpleOps.handleUpdateOracle` | `Impl/AdminOpsDsl.lean` (`updateOracleHandler`) | `Audit/AdminAndOracle.lean`: `UpdateOracleAuthAndBudget`, `UpdateOracleRejectsUnauthorizedOrSameSlot` | Oracle-signed price/funding step with per-slot rate limit, `K=4` clamp + funding cap, max-notional check, net side-pay, and `premiumEwma` decay. |
| **5** | `SimpleOps.handleInitPortfolio` | `Impl/SimpleOpsDsl.lean` (`initPortfolioHandler`) | `Audit/AdminAndOracle.lean`: `InitPortfolioFreshAndZeroLegs`, `InitPortfolioRejectsUnsigned` | Owner-signed fresh portfolio initialization with zeroed header and all 8 leg slots empty. |
| **6** | `VaultOps.handleDepositCollateral` | `Impl/Cash.lean` (`depositCollateralHandler`) | `Audit/Cash.lean`: `DepositCollateralBooksAndOwner`, `DepositCollateralRejectsUnsigned` | Owner-free depositor-signed credit to `PortfolioHeader.capital` + `Dex.{totalCapital,vaultBalance}` with custody guard, 4-account frame, exact SPL flow, and unsigned/zero rejection. |
| **7** | `VaultOps.handleWithdrawCollateral` | `Impl/Withdraw.lean` (`withdrawCollateralHandler`) | `Audit/Withdraw.lean`: `WithdrawCollateralBooksAndOwner`, `WithdrawCollateralIMAtCurrentMarks`, `WithdrawCollateralRejectsUnsigned` | Owner-signed PDA SPL payout enforcing `amt ≤ capital`, IM at current marks across all active open legs (`checkAllLegsFreshLoop`, wired directly to C14 `pflTotalsExact`), custody guard, 4-account frame, and unsigned/zero rejection. |
| **8** | `VaultOps.handleDepositInsurance` | `Impl/Cash.lean` (`depositInsuranceHandler`) | `Audit/Cash.lean`: `DepositInsuranceBooksAndSolvency`, `DepositInsuranceRejectsUnsigned` | Permissionless depositor-signed credit to `Market.insurance` + `Dex.{totalInsurance,vaultBalance}` in `ACTIVE`/`WINDDOWN`, preserving 5-bucket solvency and SPL custody. |
| **9** | `VaultOps.handleWithdrawInsurance` | `Impl/VaultPayoutsDsl.lean` (`withdrawInsuranceHandler`) | `Audit/BufferAndIns.lean`: `WithdrawInsuranceBooksAndAuth`, `WithdrawInsuranceRejectsUnauthorized` | `Market.insuranceAuth`-signed PDA SPL payout debiting `Market.insurance` + `Dex.{totalInsurance,vaultBalance}` with nonzero-auth check, 4-account frame, solvency preservation, and unsigned/unauthorized/overdraft rejection. |
| **10** | `TradeAndLiqOps.handleRefreshLeg` | `Impl/TradeDsl.lean` (`handleRefreshLegDsl`) | `Audit/TradeAndLiq.lean`: `RefreshLegSafetyAndFrame`, `RefreshLegRejectsResolved` | Permissionless leg refresh (`optFlag == 2` bankruptcy probe vs `optFlag == 0` settle/refresh) with frame and resolved-market rejection. |
| **11** | `TradeAndLiqOps.handleTrade` | `Impl/TradeDsl.lean` (`handleTradeDsl`) | `Audit/TradeAndLiq.lean`: `TradeAuthSolvencyAndFrame`, `TradeRejectsUnsignedOrAliased` | Bilateral signed trade with IM/MM firewalls, solvency preservation, and unsigned/aliased rejection. |
| **12** | `TradeAndLiqOps.handleLiquidate` | `Impl/LiquidateDsl.lean` (`handleLiquidateDsl`) | `Audit/LiquidateDsl.lean`: `LiquidateRejectsInvalid`, `LiquidateMode0BankruptcySafety`, `LiquidateMode1TakeoverAndPartial` | Mode 0 bankruptcy safety, Mode 1 full & `#107` partial takeover + fee cap + positive-fee `*NV`, and `AgaveTxBounds` invalid-liquidation rejection. |
| **13** | `TradeAndLiqOps.handleClearDeadLeg` | `Impl/AdminOpsDsl.lean` (`clearDeadLegCloseHandler`) | `Audit/WindDown.lean`: `ClearDeadLegSettlesAndClears`, `ClearDeadLegRejectsResolved` | Permissionless dead-leg clearing (`cap == 0` dust sweep + wind-down/zero-OI side clearing), preserving 5-bucket solvency and portfolio margin invariants. |
| **14** | `SimpleOps.handleStartWindDown` | `Impl/Core.lean` (`startWindDownHandler`, `dsl_entry`) | `Audit/Core.lean`: `StartWindDownPermissionless`, `StartWindDownRejectsFresh` | Exact `RefinesEv` refinement to `startWindDownHandler`: permissionless stale-oracle transition `ACTIVE → WINDDOWN` and strict rejection while oracle is fresh. |
| **16** | `SimpleOps.handleResolveMarket` | `Impl/SimpleOpsDsl.lean` (`resolveMarketHandler`) | `Audit/WindDown.lean`: `ResolveMarketTransitions`, `ResolveMarketRejectsInvalid` | Permissionless transition from flat wind-down market to `STATUS_RESOLVED` with orphan dust sweep. |
| **17** | `TradeAndLiqOps.handleClaimResolved` | `Impl/AdminOpsDsl.lean` (`claimPayoutHandler`) | `Audit/WindDown.lean`: `ClaimResolvedPayoutAndSolvency`, `ClaimResolvedRejectsNonResolved` | Permissionless resolved-market pro-rata claim payout from `realizedPool` to `PortfolioHeader.capital` + `Dex.totalCapital` with zeroing of claimed leg `posPnl`. |
| **19** | `SimpleOps.handleCloseAccount` | `Impl/SimpleOpsDsl.lean` (`closeAccountHandler`) | `Audit/AdminAndOracle.lean`: `CloseAccountAuthAndRentReturn`, `CloseAccountRejectsUnauthorizedOrNonEmpty` | Authority-signed zero-state portfolio/market tombstoning with full rent reclaim. |
| **21** | `VaultOps.handleClaimReward` | `Impl/VaultPayoutsDsl.lean` (`claimRewardHandler`) | `Audit/BufferAndIns.lean`: `ClaimRewardBooksAndAuth`, `ClaimRewardRejectsUnauthorized` | `Market.rewardRecipient`-signed PDA SPL payout (`reqAmt = 0` claims full `rewardAccrued`) debiting `Market.rewardAccrued` + `Dex.{totalRewards,vaultBalance}` with nonzero-auth check, 4-account frame, solvency preservation, and unauthorized rejection. |
| **22** | `SimpleOps.handleSetPortfolioMatcher` | `Impl/Core.lean` (`clearMatcherHandler`, `bindMatcherHandler`) | `Audit/Core.lean`: `SetMatcherOwnerOnly`, `SetMatcherRejectsUnsigned` | Exact `RefinesEv` refinement to `bindMatcherHandler` (3 accounts) and `clearMatcherHandler` (2 accounts): owner-only matcher binding/clearing with strict rejection of non-owner or unsigned callers. |
| **23** | `TradeAndLiqOps.handleTradeWithMatcher` | `Impl/TradeMatcherDsl.lean` (`handleTradeWithMatcherDsl`) | `Audit/TradeAndLiq.lean`: `TradeWithMatcherAuthSolvencyAndFrame`, `TradeWithMatcherRejectsUnsignedOrBadMatcher` | External matcher CPI auth/bounds/header checks, bilateral trade & IM/MM firewalls, and solvency preservation. |
| **24** | `VaultOps.handleDepositBuffer` | `Impl/Cash.lean` (`depositBufferHandler`) | `Audit/BufferAndIns.lean`: `DepositBufferBooksAndSolvency`, `DepositBufferRejectsUnsigned` | Permissionless depositor-signed credit to `Market.buffer` + `Dex.{totalBuffer,vaultBalance}` in `ACTIVE`/`WINDDOWN`, preserving solvency and SPL custody. |
| **25** | `VaultOps.handleWithdrawBuffer` | `Impl/VaultPayoutsDsl.lean` (`withdrawBufferHandler`) | `Audit/BufferAndIns.lean`: `WithdrawBufferBooksAndAuth`, `WithdrawBufferRejectsUnauthorized` | `Market.bufferAuth`-signed PDA SPL payout debiting `Market.buffer` + `Dex.{totalBuffer,vaultBalance}` with nonzero-auth check, 4-account frame, solvency preservation, and unsigned/unauthorized/overdraft rejection. |

### Group B — 12 Remaining Live Opcodes + Dead Opcodes (Audited over Real `Core.dispatch`)

| Ops | Audit File | Promises (`*NV` 1-to-1) | Coverage |
|---|---|---|---|
| **0, 2, 4, 5, 19** (`InitDex`, `CreateMarket`, `UpdateOracle`, `InitPortfolio`, `CloseAccount`) | [`Audit/AdminAndOracle.lean`](Audit/AdminAndOracle.lean) | 10 promises + 10 `*NV` | On-chain PDA vault init & Token-2022 guard, market creation & insolvency envelope, oracle auth + per-slot price/funding clamp, portfolio init, zero-state account close + rent reclaim. |
| **13, 16, 17** (`ClearDeadLeg`, `ResolveMarket`, `ClaimResolved`) | [`Audit/WindDown.lean`](Audit/WindDown.lean) | 6 promises + 6 `*NV` | Dead-leg clearing (including cap=0 dust sweep), wind-down resolution (`STATUS_RESOLVED`), and resolved pro-rata claim payout. |
| **10, 11, 23** (`RefreshLeg`, `Trade`, `TradeWithMatcher`) | [`Audit/TradeAndLiq.lean`](Audit/TradeAndLiq.lean) | 6 promises + 6 `*NV` | Permissionless leg refresh, bilateral trade & IM/MM firewalls, external matcher CPI auth/bounds/header checks. |
| **12** (`Liquidate`) | [`Audit/LiquidateDsl.lean`](Audit/LiquidateDsl.lean) | 4 promises + 4 `*NV` (`LiquidateMode0BankruptcySafety`, `LiquidateMode1TakeoverAndPartial`, `LiquidateRejectsInvalid`, `LiquidateRejectsHealthyOrStale`) | **21/21 live Core ops covered (`#259` closed):** Only below MM at a fresh mark (`c.slot - lastOracleSlot ≤ maxStaleness`, `liqLegsFreshAt c.slot`; universal `LiquidateRejectsHealthyOrStale` proves `coreOk = false ∧ accts' = c.accts` on stale oracle, stale other leg, or healthy victim, while `LiquidateRejectsHealthyOrStaleNV` witnesses exact runtime error codes `106` `PErr.oracleStale`, `122` `PErr.stalePortfolioLeg`, `116` `PErr.positionHealthy`); Mode 0 (`0 < sfNat`, victim leg closed `rawBasis = 0 ∧ active = 0 ∧ side = SIDE_FLAT ∧ capital = 0`, `fee = 0 ≤ liqMaxFeeNat`, buffer-first `m1.buffer = m0.buffer - min(sfNat, m0.buffer)`, unconditional `m0.insurance ≤ m1.insurance` and `m0.insFronted = 0 → m1.insurance = m0.insurance`, `m1.status = STATUS_ACTIVE → 0 < m1.oiLong ∧ 0 < m1.oiShort → ADL_MIN ≤ m1.adlLong ∧ ADL_MIN ≤ m1.adlShort`, `oi ≤ rawBasis`, frozen rules, `DslLedger` solvency, exact SPL `vault → liqTok` custody flow, victim other-leg & 5-account frames, proportional-ADL + F-04 wind-down + multi-leg `*NV`); Mode 1 (unconditional portfolio-wide settled-equity health gate `liqSettledEquityMinNat m0 p0 l0 + liqOtherLockSumNat + liqOtherCredPnlSumNat < liqLegMmNat m0 l0.side l0.rawBasis + liqOtherMmSumNat` + post-state portfolio-equity bound, full & `#107` partial remainder closeability/backing, victim debit & taker credit, capped fee `min(liqMaxFeeNat, postAvail + fee)`, exact SPL `vault → liqTok` custody flow, taker IM, `DslLedger` solvency, victim/taker other-leg & 6-account frames, multi-leg + partial + fee-cap + taker-IM-equality `*NV`); `AgaveTxBounds` invalid-liquidation rejection. |
| **Cross-op C13 / C14 / P6** | [`Audit/Ledger.lean`](Audit/Ledger.lean) + [`Audit/Withdraw.lean`](Audit/Withdraw.lean) | `CoreAuditReachable` + C13/C14 + `WithdrawCollateralIMReachable` (Verify: [`CoreGenesisLedgerTrace.lean`](../Verify/CoreGenesisLedgerTrace.lean), [`CoreGenesisTraceWitness.lean`](../Verify/CoreGenesisTraceWitness.lean), [`CoreGenesisTraceExtraWitness.lean`](../Verify/CoreGenesisTraceExtraWitness.lean), [`CoreGenesisTraceOp23Witness.lean`](../Verify/CoreGenesisTraceOp23Witness.lean)) | `CoreBucketVaultLedger` (C13) & `PflMarginHeaderLedger` (C14) over single steps AND multi-step `CoreAuditReachable` chains from Genesis (carried `auditLedgerFunds`, zero per-step `VaultLive`); `WithdrawCollateralIMReachable` composes C14 into Op 7 unconditionally on reachable states. Witnesses cover 5-step Genesis, active-leg, `.externalNonSpl`, Op 12, non-vacuous Op 23, and Token-2022 170B ATA. |
| **Dead (`1, 3, 15, 18, 20, ≥26`)** | `Dispatch.lean` + `TypedCertifiedCore.lean` | `dispatch_invalid_opcodes_err`, `certified_core_unknown_opcode_rejects` | Immediate abort with `PErr.invalidInstruction` (`123`). |

---

## Trusted Base, Axioms & Hygiene

- **Pure-Kernel Axioms Only:** Every theorem in `Percolator.Core.Audit.` (`55` theorems) and `Percolator.Core.Proofs.` (`5,476` theorems) is verified by `LeanSVM.Verify.Hygiene.auditNamespace` in [`Percolator/Core/Check.lean`](Check.lean) to depend **strictly** on `[propext, Classical.choice, Quot.sound]`, with **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** `bv_decide`, **0** `maxHeartbeats`, and **0** unconstrained existentials.
- **Named Runtime / Chain Assumptions:**
  - `AgaveTxBounds` — Agave transaction wire layout & non-wrap bounds (`LocalTxSetup`).
  - `VaultLive` / `auditLedgerFunds` / `CpiPolicyAgave` / `defaultCpiHandler` — Classic SPL Token v1 transfer semantics (`auditLedgerFunds` is assumed once at Genesis and carried inductively by `CoreAuditReachable` with zero per-step `VaultLive` re-assumption; Token-2022 accounting is proven separately in `AbstractToken2022VaultCpi` + `PromiseToken2022Trace` under `CpiPolicyAgaveToken2022` and `Token2022NoOwnerEscalation`).
  - **Op 23 (`TradeWithMatcher`) CPI disjunction (`MatcherCtxZeroAtExit` Agave caveat):** Both `CoreAuditReachable.coreStep` and `CorePostGenesisTrace.core` accept Op 23 whenever **either** (1) pre-state `matcherCtx` (slot 5) has at least one nonzero data byte — under the `CpiPolicyAgave` model alone, with zero extra CPI hypothesis — **or** (2) `MatcherCtxZeroAtExit` (`matcherCtxZeroAtExit`) holds for an all-zero pre-state `matcherCtx`. **Model note:** the first disjunct holds under the pinned `CpiPolicyAgave` model (`ChainExt.lean:684` checks `memAllZero` against CPI-entry memory), whereas real Agave checks zeroed data at `assign` time after deserialization (a callee could zero the data, then `assign`), so it is a model-level guarantee, not an unconditional real-Agave runtime rule. **Agave note:** Real Agave also does **not** guarantee zero data at CPI exit if a callee reassigns a zeroed account and then CPIs the new owner to write nonzero bytes before returning. Hence `MatcherCtxZeroAtExit` is explicitly an extra non-Agave matcher-CPI assumption beyond `CpiPolicyAgave`, needed only when pre-state `matcherCtx` is all-zero.
  - **External SPL steps (`TransferChecked` only):** `CorePostGenesisTrace.externalSplTransfer` covers non-native owner-signed classic SPL **`TransferChecked` only** (`splIsNative = 0`, discharged via `SplTokenSpecs`). Raw SPL `Transfer`, wrapped-SOL native SPL transfers, and arbitrary non-`TransferChecked` external SPL instructions are not discharged by `externalSplTransfer` and remain explicitly on raw `LedgerTrace.external` with its `token` survival premise.
  - `ExtendedSignerOk` — Agave CPI signer privilege propagation.
  - `CheckedArtifact` & `CheckedCursorRuntimeObligations` — Per-input compiler-to-ELF admissibility obligations for lifting source theorems to the certified sBPF ELF (see [`AUDIT_CORE.md`](../../AUDIT_CORE.md#certification--tcb-boundary) and [`PROOFS.md`](../../PROOFS.md)).
  - Standard TCB: Lean 4 kernel (`v4.36.0`), Solana Agave sBPF v3 VM, and SPL Token / Token-2022 on-chain programs.

---

## Honest Known Gaps

1. **All 21/21 live Core ops are live in `#128` DSL (`ProgImpl = 1,423L` shared kernels + dispatcher wiring; `47/47` promises & paired `*NV`):** `Impl/LiquidateDsl.lean` has **0 `DEAD IMPL`** (`-161L` dead spec cleanup); for Op 23 (`Impl/TradeMatcherDsl.lean`), the live handler wires the DSL entry/check/CPI helpers while 4 informational pure spec helpers (`tradeMatcherRoles`, `tradeWithMatcherEntry_eq`, `tradeWithMatcherSingleIx`, `tradeWithMatcherSpec`) remain unlowered. All 29 declarations in `AdminOpsDsl.lean` + `InitOpsDsl.lean` have `0` dead impls.
2. **Op 22 `dsl_entry` elaboration budget:** Op 14 (`handleStartWindDown`) compiles directly via `dsl_entry`; Op 22 (`handleSetPortfolioMatcher`) stays on `unroll_handler` over `VerifiedHandlerEv` (`DeclEvent.silent`) because `dsl_entry` over 3-account `bindMatcherHandler` exceeds Lean's default 200k `whnf` heartbeat budget. Both get the full `-106 CU` win and exact `RefinesEv` refinement.
3. **`Percolator/AuditChecker.lean` retirement:** `Core/Check.lean` uses repo-local `#core_audit_check` while `ProgImpl > 0`; retiring it onto upstream `LeanSVM.Svm.Checker` (`#audit_check`) awaits porting the remaining imperative ops.
4. **Protocol-level gaps (`G1–G11`):** Full cross-opcode chain-level gaps (such as `Token2022HandlerPres` **G11**, `CheckedArtifact` external discharge **G6**, and abstract `CoreStep` refinement **G2**) remain tracked verbatim in [`PROOFS.md`](../../PROOFS.md) and [`AUDIT_CORE.md`](../../AUDIT_CORE.md).
