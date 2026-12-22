# Percolator Insurance Module (`Percolator.InsuranceModule`) — Audit Guide

This directory contains the standalone, human-auditable formal specification, real-entrypoint ABI checks, cross-program real-Core bridge audit, and kernel-checked Lean 4 proofs for **`Percolator.InsuranceModule`** (the companion insurance / buffer LP pool program for Percolator).

**Scope:** All 6 live handlers (`Op 0 InitPool`, `Op 1 Deposit`, `Op 2 Withdraw`, `Op 3 CloseReceipt`, `Op 4 RequestWithdraw`, `Op 5 CancelWithdraw`), unknown-opcode rejection (`op ≥ 6` / empty ix), conditional paying LP exit liveness with destination SPL token settlement (`WithdrawLive` + 2-tx `DelayedExitLive`), Genesis-to-inductive pool/receipt typing (`InsOwnedTypedGenesis`, deriving `CoreDistinctFromPid` across Ops `0..6` via incompatible market magic), global share-sum ledger (`ShareLedgerGenesis`), and cross-op owner-only receipt framing (`OwnerOnlyReceiptFrame`) are specified directly over real compiled entrypoints in standalone `Audit/` and paired 1-to-1 with concrete outer-`∃` non-vacuity witnesses (`*NV`). Separately, [`CrossAudit.lean`](./CrossAudit.lean) specifies 5 cross-program universal promises over **real compiled `Percolator.Core.dispatch`** (`RealCoreSatisfiesWithdrawContract`, `RealCoreNoForgePid`, `RealCoreInsOwnedTypedPreserved`, `RealCoreWithdrawLive`, `RealCoreDelayedExitLive`) plus 1 concrete real-Core delayed-exit NV (`DelayedExitLiveRealCoreNV`).

- **Certified ELF:** `build/insurance_module.so` (`28,744` B, `3,551` sBPF instructions, zero-allocation, SHA-256 `f452cbdca1896fd0ac89e1b3f8accc5215e8b3a9a720dd22b29ff1a28fedde7c`)
- **LiteSVM Integration Suite:** `101/101` tests passing (`cargo test --manifest-path svm-runner/Cargo.toml --release`)
- **Zero Cross-Program Core Leak in Standalone `Audit/`:** `Percolator/Insurance/Audit/` imports **zero** `Percolator.Core.*` modules (and zero `Verify/` / `Proofs/` / `CPI` / `QueryByte` modules). The slim cross-program real-Core Audit bridge lives separately in [`CrossAudit.lean`](./CrossAudit.lean) (`104` code LOC) and is proved by `Proofs/RealCoreNoForge.lean`, `Proofs/RealCorePidSlot.lean`, `Proofs/RealCoreLinkedBridge.lean`, `Proofs/RealCoreOp0.lean`, `Proofs/RealCoreStage.lean`, `Proofs/RealCoreOp1.lean`, `Proofs/RealCoreTyped.lean`, and `Proofs/RealCoreExit.lean` (alongside the concrete Op 8 / Op 9 settlement witnesses in `Proofs/InsuranceCpiNVCore.lean` and `Proofs/InsuranceCpiNVWdr.lean`).

---

## Audit Surface vs. Implementation LOC

Standalone `Audit < Impl` holds strictly on both code LOC (excluding blank lines and comments) and raw LOC:

| Layer | File(s) | Code LOC | Raw LOC | Imports `Percolator.Core`? | Human-Audited? |
| --- | --- | ---: | ---: | :---: | :---: |
| **Implementation** | [`../InsuranceModule.lean`](../InsuranceModule.lean) | **826** | 1,056 | No | Reference impl |
| **Audit Spec (Half 1)** | [`Audit/Insurance.lean`](./Audit/Insurance.lean) | **351** | 477 | **No** | **YES** |
| **Audit Spec (Half 2)** | [`Audit/InsuranceCpi.lean`](./Audit/InsuranceCpi.lean) | **473** | 569 | **No** | **YES** |
| **Total Standalone Audit** | `Percolator/Insurance/Audit/*.lean` | **824** | 1,046 | **No (`0` imports)** | **YES (`824 < 826`)** |
| **Cross-Program Real-Core Bridge** | [`CrossAudit.lean`](./CrossAudit.lean) | **104** | 144 | `Core.Dispatch` directly | **YES** (`#263` bridge) |
| **ABI `#guard`s** | [`Abi/Insurance.lean`](./Abi/Insurance.lean), [`Abi/InsuranceCpi.lean`](./Abi/InsuranceCpi.lean) | — | 608 | No | **YES** (32 `#guard`s) |
| **Proofs** | `Percolator/Insurance/Proofs/*.lean` | — | — | Direct: `InsuranceCpiNVCore` only; transitive (31 modules, e.g., via `Verify/AbstractInsuranceSpecs` → `AbstractKernelSpecsCtx` → `Core.Kernels` or `CrossAudit`): `Insurance`, `InsuranceDeposit`, `InsuranceDepositCommit`, `InsuranceCpiNVWdr`, `RealCore*`, etc. | **No** (Lean kernel) |

---

## By-Hand Handler Checklist

Every handler in `Percolator.InsuranceModule.dispatch` (all 6 live opcodes + unknown-opcode fallback + cross-op global invariants + real-Core cross-program bridge) is accounted for below:

| Handler / Property | Safety / Liveness Promise (`∀`) | Negative / Rejection Promise (`∀`) | Paired `*NV` Witness (`∃`) | Exact Premise Alignment |
| --- | --- | --- | --- | --- |
| **Op 0 (`InitPool`)** | `InitPoolCreatesBoundPool` (PDA binding, `totalShares = 0`, frame outside `pool`/`payer`) | `InitPoolRejectsBadSetup` (missing payer sig, pool sig, non-zero owner/size, low rent, cooldown overflow) | `InitPoolCreatesBoundPoolNV`, `InitPoolRejectsBadSetupNV` | `insOk` / `runIns` |
| **Op 1 (`Deposit`)** | `DepositZeroDilutionAndBooks` (`#252` `kind = 0 → insFronted = 0`, exact `pool'.totalShares` & `rec'.shares`, dead-share / no-dilution bounds) | `DepositRejectsFrontedOrBadAuth` (`kind = 0 ∧ insFronted ≠ 0`, missing owner sig, `amount = 0`) | `DepositZeroDilutionAndBooksNV`, `DepositRejectsFrontedOrBadAuthNV` (`F = 2,000` REJECT vs `F = 0` PASS) | `insCpiOk` + `depositCoreCheckCpi` |
| **Op 2 (`Withdraw`) — Safety & Books** | `WithdrawCashOnlyAndBounds` (`ix.size = 9 ∨ 17 ≤ ix.size`, slippage guard `17 ≤ ix.size → minPayout ≤ payout` including padded ix per `#266`, cash-only `payout ≤ cash` where `cash := insWithdrawCash` is `mkt.insurance` for `kind = 0` or `mkt.buffer` for `kind = 1` when `insMktMatchesPool`, and `0` otherwise; staying-LP ratio monotonicity, **unconditional** `withdrawnPool`/`withdrawnReceipt` on BOTH `payout = 0` and `payout > 0` for any `cpi`, works while `insFronted > 0`) | `WithdrawRejectsInvalidCall` (unsigned, wrong owner, truncated length `ix.size ≠ 9 ∧ ix.size < 17`, unmet slippage `17 ≤ ix.size ∧ payout < minPayout`, `burn = 0`, `burn > shares`, `shares > totalShares`, active cooldown, missing/immature queue) | `WithdrawCashOnlyAndBoundsNV`, `WithdrawRejectsInvalidCallNV` (incl. 18B padded `#266` reject witness) | `insCpiOk` + `withdrawCoreCheckCpi` (matches `∀` premise directly) |
| **Op 2 (`Withdraw`) — Paying Exit Liveness (`WdLive`)** | `WithdrawLive` (instant `delay = 0` & matured delayed `delay > 0`, `kind = 0/1`, paying `payout > 0` & `payout = 0`, even while `insFronted > 0`, under conditional `CoreAccepts`, concluding `WithdrawSettled`: unconditional pool/receipt bookkeeping, plus when `0 < payout` exact external settlement `dest.splAmount = old + payout`, `vault - payout`, `mkt - payout`, `dex.tot - payout`, `dex.vaultBalance - payout`) | *(covered by `WithdrawRejectsInvalidCall`)* | `WithdrawLiveNV` (`delay = 0`, `insFronted > 0`, `burn > 0`, `payout > 0`, `WithdrawSettled`) | `insCpiOkL` + conditional `CoreAccepts` |
| **Op 4 → Tick → Op 2 (`Exit`)** | `DelayedExitLive` (2-tx queued exit: `Op 4 RequestWithdraw` → slot tick `slot2 ≥ slot + delay` → paying `Op 2 Withdraw` under conditional `CoreAccepts`, concluding `WithdrawSettled` crediting `dest.splAmount` by `+payout`) | *(covered by `RequestWithdrawRejectsInvalidQueue` + `WithdrawRejectsInvalidCall`)* | `DelayedExitLiveNV` (`delay > 0`, `pending = 0`, `slot2 ≥ slot + delay`, `payout > 0`, `WithdrawSettled`) | `insOk` → `insCpiOkL` + conditional `CoreAccepts` |
| **Op 3 (`CloseReceipt`)** | `CloseReceiptReapsEmptyAndRefundsRent` (`shares = 0`, reaps receipt, refunds 100% rent to owner, preserves all other accounts) | `CloseReceiptRejectsNonEmptyOrUnsigned` (`shares ≠ 0` or missing owner sig) | `CloseReceiptReapsEmptyAndRefundsRentNV`, `CloseReceiptRejectsNonEmptyOrUnsignedNV` | `insOk` / `runIns` |
| **Op 4 (`RequestWithdraw`)** | `RequestWithdrawLocksQueueAndExitCap` (`delay > 0`, locks `pending`, snapshots `exitCap`, `0` on closed/reincarnated markets) | `RequestWithdrawRejectsInvalidQueue` (unsigned, `delay = 0`, `pending ≠ 0`, `req = 0`, `req > shares`) | `RequestWithdrawLocksQueueAndExitCapNV`, `RequestWithdrawRejectsInvalidQueueNV` | `insOk` / `runIns` |
| **Op 5 (`CancelWithdraw`)** | `CancelWithdrawClearsQueueAndResetsClock` (clears queue fields, resets `startSlot := c.slot` against cooldown gaming) | `CancelWithdrawRejectsUnauthorized` (unsigned or wrong owner) | `CancelWithdrawClearsQueueAndResetsClockNV`, `CancelWithdrawRejectsUnauthorizedNV` | `insOk` / `runIns` |
| **Op ≥ 6 / Empty** | — | `DispatchRejectsUnknownOpcode` (`ix.size = 0 ∨ 6 ≤ op` rejects and rolls back for any `cpi`) | `DispatchRejectsUnknownOpcodeNV` | `insCpiOk` (any `cpi`) |
| **Genesis `CoreDistinctFromPid` (`InsOwnedTypedGenesis`)** | `InsOwnedTypedGenesis` (establishes `InsOwnedTyped` — every `pid`-owned `InsPool` has `pool.core ≠ pid` and valid size, every `pid`-owned `InsReceipt` has `magic = 0 ∨ magic = MAGIC_INS_RECPT` and valid size — at empty Genesis and preserves it across ALL Ops `0..6` under standalone `runInsCpi` using `defaultCpiHandler` on Op 0 and real-Core-compatible `CpiNoForgePid` on non-Op-0 ops; derives `CoreDistinctFromPid` from `InsOwnedTyped` + incompatible market magic `MAGIC_INS_POOL/RECPT/0 ≠ MAGIC_MARKET`) | — | `InsOwnedTypedGenesisNV` (Op 0 Genesis witness establishing `insOk ∧ InsOwnedTyped ∧ CoreDistinctFromPid`) | `insOk` (Op 0) / `insCpiOk` (Op 0 `defaultCpiHandler` & Op `≥ 1` `CpiNoForgePid`) |
| **Cross-Op Share Ledger (`Genesis` + All Ops)** | `ShareLedgerGenesis` (Op 0 Genesis establishes `Σ live receipts ≤ totalShares = 0` given no pre-existing receipts for the new pool; ALL ops `0..5` + `≥ 6` preserve `∃ keys', ShareLedgerInv` for any `TargetPoolLive`, using `defaultCpiHandler` on Op 0 and real-Core-compatible `CpiNoForgePid` on non-Op-0 ops under `CoreDistinctFromPid`) | — | `ShareLedgerGenesisNV` (3-part: Op 0 Genesis with no pre-existing receipts + Op 0 preservation with `defaultCpiHandler` & `TargetPoolLive` + Op 2 Withdraw preservation under `CpiNoForgePid` & `TargetPoolLive`) | `insOk` (Op 0) / `insCpiOk` (Op 0 `defaultCpiHandler` & Op `≥ 1` `CpiNoForgePid`) |
| **Cross-Op Owner-Only Receipt Frame** | `OwnerOnlyReceiptFrame` (across ALL ops `0..5` + `≥ 6`, using `defaultCpiHandler` on Op 0 and arbitrary `cpi` on Op `≥ 1`, any live `pid`-owned `InsReceipt` whose owner did not sign keeps `owner = pid` and exact `data` bytes) | — | `OwnerOnlyReceiptFrameNV` (matches `OwnerOnlyReceiptFrame` including Op 0 `defaultCpiHandler` restriction) | `insOk` (Op 0) / `insCpiOk` (`Op ≥ 1`, any `cpi`) |
| **Cross-Program Real Core (`CrossAudit.lean`)** | `RealCoreSatisfiesWithdrawContract` (REAL compiled `Percolator.Core.dispatch` satisfies conditional `CoreAccepts` on Ops 9 / 25!), `RealCoreNoForgePid` (REAL Core satisfies `CpiNoForgePid` on Ops 8/9/24/25!), `RealCoreInsOwnedTypedPreserved` (linked `runInsCpiL` preserves `InsOwnedTyped` across ALL Ops `0..6` with REAL Core!), `RealCoreWithdrawLive`, `RealCoreDelayedExitLive` | — | `DelayedExitLiveRealCoreNV` (1 concrete real-Core witness: 2-tx `Op 4 -> tick -> Op 2` executing REAL `Percolator.Core.dispatch` with `insFronted = 2,000 > 0` and crediting `dest.splAmount` by exact `+2,500`) | `insOk` → `insCpiOkL` over `realCoreCpi` (`Percolator.Core.dispatch`) |

---

## Reading Lean as a Rust Engineer

If you read Rust (`solana-program` / Anchor / Pinocchio) and have never read Lean 4, you only need six correspondences to audit `Percolator/Insurance/Audit/` and `Percolator/Insurance/CrossAudit.lean`:

| Lean 4 syntax | Rust mental model |
| --- | --- |
| `Prop` / `def MyPromise : Prop := ...` | A specification / contract invariant (a statement to be proved, not runtime code). |
| `theorem foo : MyPromise := ...` | A compiler-checked proof that `MyPromise` holds for **all** inputs, not just sampled test cases. |
| `∀ x y, P x y → Q x y` | "For every `x`, `y`, if `P(x, y)` holds then `Q(x, y)` holds" (universal `assert!` over every possible account layout and chain state). |
| `∃ x, P x ∧ Q x` | "There exists at least one concrete `x` such that `P(x) && Q(x)`" (used in `*NV` witnesses and post-state existence). |
| `∧` / `∨` / `¬` / `→` | Logical `&&` / `\|\|` / `!` / `if ... then ...`. |
| `dispatch input s0 = .ok () post` | Rust `Result::Ok(post)` from executing the real program entrypoint on serialized SVM memory `s0`. `.err code _` is `Result::Err(code)`. |

### Two Key Audit Principles

1. **You do NOT need to read `Proofs/*.lean`.**
   Audit only [`Audit/Insurance.lean`](./Audit/Insurance.lean), [`Audit/InsuranceCpi.lean`](./Audit/InsuranceCpi.lean), [`CrossAudit.lean`](./CrossAudit.lean), [`Abi/Insurance.lean`](./Abi/Insurance.lean), and [`Abi/InsuranceCpi.lean`](./Abi/InsuranceCpi.lean). Lean's kernel mechanically verifies `Proofs/Insurance.lean` (`insurance_complete : InsurancePromises`, 16 conjuncts), `Proofs/InsuranceCpiNVDep.lean` (`insurance_cpi_complete : InsuranceCpiPromises`, 20 conjuncts), and `Proofs/RealCoreExit.lean` (`real_core_exit_complete : RealCoreExitPromises`, 6 conjuncts) using strictly `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `admit`, zero `native_decide`, and zero `bv_decide`.
2. **Every standalone universal promise (`∀`) has a paired `*NV` witness (`∃`) on the exact same runner and premise.**
   All 18 standalone universal promises (8 in `Audit/Insurance.lean` + 10 in `Audit/InsuranceCpi.lean`) are paired 1-to-1 with outer-existential `*NV` witnesses. Separately, `CrossAudit.lean` exports 5 cross-program universal promises (`RealCoreSatisfiesWithdrawContract`, `RealCoreNoForgePid`, `RealCoreInsOwnedTypedPreserved`, `RealCoreWithdrawLive`, `RealCoreDelayedExitLive`) and 1 concrete real-Core delayed-exit NV (`DelayedExitLiveRealCoreNV`), executing REAL `Percolator.Core.dispatch` through `DelayedExitLive` and paying exact `+2,500` to an LP while `insFronted = 2,000 > 0`.

### Local Verification Command

To verify the entire Insurance Audit + Cross-Program Real-Core Bridge + ABI + Proofs bundle without building unrelated Core/Verify targets:

```bash
lake build --wfail \
  Percolator.Insurance.Abi.Insurance \
  Percolator.Insurance.Abi.InsuranceCpi \
  Percolator.Insurance.Proofs.Insurance \
  Percolator.Insurance.Proofs.InsuranceCpiNVCore \
  Percolator.Insurance.Proofs.InsuranceCpiNVDep \
  Percolator.Insurance.Proofs.RealCoreExit
```

A zero exit code confirms that all 42 conjuncts (`16` in `InsurancePromises` + `20` in `InsuranceCpiPromises` + `6` in `RealCoreExitPromises`), both standalone Core settlement witnesses (`depCore_settled`, `withdraw_core_settled`), all 32 real-entrypoint `#guard`s, and `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."` pass with zero warnings (`--wfail`).

---

## Issue `#252` Resolution (`insFronted` LP Deposit Dilution)

- **Root Cause:** Previously, `handleDeposit` priced `kind = 0` insurance LP shares at `I + F` (`mkt.insurance + mkt.insFronted`) while `handleWithdraw` / `cashOut` redeemed strictly against liquid cash `I`. An LP depositing while `F > 0` received fewer shares and risked immediate dilution on `F` write-offs; pricing deposits at `I` while `F > 0` would let incoming LPs front-run pending `insFronted` repayments at existing LPs' expense.
- **Fix (Option b in `Percolator/InsuranceModule.lean`):**
  `depositNav` rejects `kind == 0` deposits whenever `mkt.insFronted > 0` (`PErr.nonzeroState = 119`).
  - Protects incoming LPs from instant dilution on fronted-insurance write-offs and existing LPs from front-running of fronted-insurance repayments.
  - Leaves `Op 2 Withdraw` enabled while `mkt.insFronted > 0` (existing LPs can withdraw against liquid `I` whenever cooldown, delay, and Core payout CPI preconditions hold).
- **Proved Properties:**
  - `DepositZeroDilutionAndBooks`: Every passing `kind = 0` deposit implies `mkt.insFronted = 0`, commits `pool'.totalShares = newTotSh` and `rec'.shares = oldRecSh + minted`, and on subsequent deposits (`totalShares > 0`) satisfies `cashOut ≤ amount`, plus `amount ≤ cashOut + 1` whenever `I ≤ newTotSh` (integer floor rounding; first deposit on an empty pool locks `DEAD_INS_SHARES = 1_000` dead shares against donation inflation).
  - `DepositRejectsFrontedOrBadAuth` & `DepositRejectsFrontedOrBadAuthNV`: Rejects `kind = 0` deposits with `mkt.insFronted ≠ 0` (and concrete `F = 2,000 > 0` REJECT vs `F = 0` PASS witness).
  - `WithdrawCashOnlyAndBounds`, `WithdrawLive`, `DelayedExitLive`, `RealCoreWithdrawLive`, `RealCoreDelayedExitLive`, standalone paying-stub NV witnesses (`WithdrawLiveNV`, `DelayedExitLiveNV` in `Proofs/InsuranceExitNV.lean` via `withdrawCorePayCpi`), and the genuine real-Core cross-program NV witness (`DelayedExitLiveRealCoreNV` in `Proofs/RealCoreExit.lean` executing `Percolator.Core.dispatch`): Withdrawals redeem strictly against liquid `I` and succeed — crediting `dest.splAmount` by exact `+payout` through REAL `Percolator.Core.dispatch` — even while `mkt.insFronted = 2,000 > 0`.

---

## Known Gaps & Trust Boundaries

Auditors and integrators must explicitly note the following scope boundaries and external dependencies:

1. **Standalone vs. Cross-Program Core Boundary (`CoreAccepts`, `CpiNoForgePid`, `InsOwnedTypedGenesis` vs. `RealCoreInsOwnedTypedPreserved`):**
   To keep standalone `Percolator/Insurance/Audit/` decoupled from `Percolator.Core` (`824 < 826` code LOC, `0` Core imports), `Audit/InsuranceCpi.lean` states conditional `CoreAccepts` (requiring `CoreWithdrawPre` + Agave-valid 7-account Core Op 9 / Op 25 CPI preconditions and concluding exact 4-account settlement: `dest.splAmount + payout`, `vault - payout`, `mkt - payout`, `dex.tot - payout`, `dex.vaultBalance - payout`) and real-Core-compatible `CpiNoForgePid` (scoped to 9-byte Core liquidity CPIs `Ops 8/9/24/25` under `CpiInfosClean` + `cpiPrivilegesValid`). In [`CrossAudit.lean`](./CrossAudit.lean), both callee contracts are **discharged against REAL compiled `Percolator.Core.dispatch`** (`real_core_satisfies_withdraw_contract` in `Proofs/RealCoreExit.lean` and `real_core_no_forge_pid` in `Proofs/RealCoreNoForge.lean`), instantiating universal `RealCoreWithdrawLive`, `RealCoreDelayedExitLive`, and concrete `DelayedExitLiveRealCoreNV`. `CoreDistinctFromPid` (`pool.core ≠ pid`) is derived inductively from `InsOwnedTyped` account typing (every `pid`-owned account is either a `MAGIC_INS_POOL` pool or a `MAGIC_INS_RECPT` / fresh `magic = 0` receipt, never `MAGIC_MARKET`) combined with `Op 0 InitPool` validating `mkt.owner = core` and `mkt.magic = MAGIC_MARKET` (`MAGIC_INS_POOL / MAGIC_INS_RECPT / 0 ≠ MAGIC_MARKET`) — not an `Op 0` premise or explicit runtime check. Standalone `InsOwnedTypedGenesis` (`Proofs/InsuranceCoreDistinct.lean`) proves preservation under `runInsCpi` (`linkedCalleeProgs = []`), while `RealCoreInsOwnedTypedPreserved` (`Proofs/RealCoreTyped.lean`) proves preservation under linked `runInsCpiL` (`linkedCalleeProgs = [pubkeyToBytes core]`) with `realCoreCpi`.
2. **Classic SPL Token v1 Only (`#250` Token-2022 Extensions):**
   The formal SPL Token CPI settlement proofs cover **classic SPL Token v1** (zero transfer fee, no transfer hook, no permanent delegate). Token-2022 mints with non-zero transfer fees, hooks, or permanent delegates are outside the verified token transfer model.
3. **Price / Market Solvency Risk:**
   Severe oracle or mark-price moves can cause trader liquidation shortfalls that draw down liquid `mkt.insurance` (`I`) or increase `mkt.insFronted` (`F`), potentially reducing `I` to `0` (`payout = 0`). Formal proofs guarantee exact pro-rata share accounting and non-dilution of staying LPs, not principal preservation against market bad debt.
4. **Keeper & Clock Liveness:**
   Reopening `Op 1 Deposit` on `kind = 0` pools after `mkt.insFronted > 0` requires permissionless keeper/crank settlement (`RefreshLeg` / Core repayment) to return `insFronted` to `0`. Delayed exits (`DelayedExitLive`) rely on Solana slot progression (`c.slot` via `Sysvar::Clock`) reaching `slot + delay`.
5. **First-Deposit Dead Shares & Floor Rounding:**
   The initial deposit on an empty pool (`totalShares = 0`) permanently locks `DEAD_INS_SHARES = 1_000` dead shares (`minted = amount - 1_000`), so the first depositor cannot immediately withdraw those 1,000 dust units. On subsequent deposits (`totalShares > 0`), floor rounding yields `amount ≤ cashOut + 1` in the proved `I ≤ newTotSh` regime; when `I > newTotSh` (share price `> 1` quote unit per share), floor rounding dust is bounded by up to `ceil(I / newTotSh)` quote atoms.
6. **Runtime & Compiler Trust Boundary:**
   Proofs hold over `LeanSVM`'s formal sBPF/Agave model (`serializeTx`, `commitTx`, `defaultCpiHandler` for SystemProgram & classic SPL Token v1, `Sysvar::Clock`, and kernel SHA-256 / Ed25519 off-curve PDA checks). sBPF ELF code generation (certified by `lean-svm --certify` on `build/insurance_module.so`), Solana validator consensus, RPC transport, and off-chain transaction construction lie outside the Lean kernel proof boundary.
