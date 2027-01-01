# PercolatorVault Formal Audit Guide (Ops 2, 3, 5, 6, 7, 8, 9 + `#200` S03 + `#248` & `#253` Closure)

This audit guide documents the formally verified promises for **`Percolator.PercolatorVault`** — the zero-key, permissionless Percolator liquidity vault program — stated directly over the **real compiled `Percolator.PercolatorVault.dispatch`** and **`Percolator.PercolatorVault.entrypoint`**.

## Standalone Audit Surface vs. Cross-Program Composition (`#247` Core-Leak Separation)

To keep the standalone vault audit surface small and completely decoupled from `Percolator.Core` (`0` direct or transitive `Percolator.Core` imports, eliminating `+2,199` Core-only lines from `Vault/Audit/`), audit statements are cleanly split into two layers:

- **Standalone Vault Audit Statements (`Percolator/Vault/Audit/` — `1,382 LOC`, `0.81×` of `PercolatorVault.lean`'s `1,703 LOC`, ZERO `Percolator.Core` / `Percolator.Verify` / `Proofs/` imports):**
  - [`Percolator/Vault/Audit/Vault.lean`](Audit/Vault.lean) (`657 LOC`) — Half 1 (`Ops 5, 6, 7, 8`)
  - [`Percolator/Vault/Audit/VaultCpi.lean`](Audit/VaultCpi.lean) (`495 LOC`) — Half 2a (`Ops 2, 3, 9` universal pre-CPI safety, rejection, queue/cap postconditions, and zero-pay witnesses W4–W5)
  - [`Percolator/Vault/Audit/VaultSpotEquity.lean`](Audit/VaultSpotEquity.lean) (`201 LOC`) — `#200` Story S03 (`WithdrawVaultSpotEquityCap` (`S03.b`), `VaultSpotNoDilution` (`S03.a`), concrete positive-payout / positive-deposit witnesses `WithdrawVaultSpotEquityCapNV` & `VaultSpotNoDilutionNV`, and `VaultSpotEquityPromises`)
  - [`Percolator/Vault/Audit/VaultAll.lean`](Audit/VaultAll.lean) (`29 LOC`) — Standalone master bundle (`VaultAllPromises := VaultPromises ∧ VaultCpi2aPromises ∧ VaultSpotEquityPromises`)
- **Cross-Program Vault + Core + SPL Audit Statements (outside `Percolator/Vault/Audit/`):**
  - [`Percolator/Vault/CrossAudit.lean`](CrossAudit.lean) (`582 LOC`) — Universal forward exit liveness (`WithdrawVaultSettles` Op 3, `SettleMaturedWithdrawSettles` Op 9) over real `PercolatorVault.dispatch` linked to real `Percolator.Core.dispatch` + classic SPL Token (`coreSplCpiHandler`), plus concrete real-CPI witnesses W1–W3, W6, W7 and `VaultCrossAuditPromises`.
- **Executable ABI Tests (42 real entrypoint `#guard`s):** [`Percolator/Vault/Abi/Vault.lean`](Abi/Vault.lean) (`807 LOC`)
- **Kernel-Checked Proofs (machine-verified, no human read needed):**
  - [`Percolator/Vault/Proofs/Vault.lean`](Proofs/Vault.lean) — Half 1 proofs (`vault_complete`)
  - [`Percolator/Vault/Proofs/VaultCpiWithdraw.lean`](Proofs/VaultCpiWithdraw.lean) — Half 2a universal Op 3 pre-CPI safety & rejection proofs
  - [`Percolator/Vault/Proofs/VaultCpiDepSettle.lean`](Proofs/VaultCpiDepSettle.lean) — Half 2a universal Op 9 & Op 2 pre-CPI safety & rejection proofs
  - [`Percolator/Vault/Proofs/VaultCpi.lean`](Proofs/VaultCpi.lean) — Half 2a universal proof re-export barrel
  - [`Percolator/Vault/Proofs/VaultSpotCpiBase.lean`](Proofs/VaultSpotCpiBase.lean) — `#200` S03 pure arithmetic non-dilution & CPI slot-readback base lemmas
  - [`Percolator/Vault/Proofs/VaultSpotCpi7.lean`](Proofs/VaultSpotCpi7.lean) — `#200` S03 shared `cpiVaultTransfer7` backward CPI-trace & slot-0 frame specification (reused across Ops 2, 3, and 9)
  - [`Percolator/Vault/Proofs/VaultSpotFrames.lean`](Proofs/VaultSpotFrames.lean) — `#200` S03 `PureM` / stack-frame lemmas (`loadFreshPvNav`, `pvCheckDepositSpotAligned`, `getClockSlot`, `pvCloseReceipt`, `pvRequireExitGate`)
  - [`Percolator/Vault/Proofs/VaultSpotEquity.lean`](Proofs/VaultSpotEquity.lean) — `#200` S03.b Op 3 (`WithdrawVault`) spot equity payout cap (`withdrawVault_spotEquityCap`)
  - [`Percolator/Vault/Proofs/VaultSpotSettle.lean`](Proofs/VaultSpotSettle.lean) — `#200` S03.b Op 9 (`SettleMaturedWithdrawVault`) spot equity payout cap & combined `withdrawVaultSpotEquityCap_proved`
  - [`Percolator/Vault/Proofs/VaultSpotNoDilution.lean`](Proofs/VaultSpotNoDilution.lean) — `#200` S03.a Op 2 (`DepositVault`) spot NAV non-dilution (`vaultSpotNoDilution_proved`)
  - [`Percolator/Vault/Proofs/VaultSpotEquityNV.lean`](Proofs/VaultSpotEquityNV.lean) — `#200` S03 paired concrete positive-payout / positive-deposit `*NV` witnesses (`withdrawVaultSpotEquityCapNV_proved`, `vaultSpotNoDilutionNV_proved`, `vaultSpotEquity_complete`)
  - [`Percolator/Vault/Proofs/VaultExitFwd.lean`](Proofs/VaultExitFwd.lean) — `#253` universal Op 3 forward exit liveness proof (`withdrawVaultSettles_proved`)
  - [`Percolator/Vault/Proofs/VaultSettleClock.lean`](Proofs/VaultSettleClock.lean) — `#253` Op 9 clock/oracle readiness & Core withdraw contract helpers
  - [`Percolator/Vault/Proofs/VaultSettlePre.lean`](Proofs/VaultSettlePre.lean) — `#253` Op 9 pre-CPI & partial/full-burn word-preservation helpers
  - [`Percolator/Vault/Proofs/VaultSettleFwd.lean`](Proofs/VaultSettleFwd.lean) — `#253` universal Op 9 permissionless forward exit liveness proof (`settleMaturedWithdrawSettles_proved`)
  - [`Percolator/Vault/Proofs/VaultWitness248.lean`](Proofs/VaultWitness248.lean) — Shared witness kit + W3/W4/W5 & Op 3 reject witnesses
  - [`Percolator/Vault/Proofs/VaultWitnessMatured.lean`](Proofs/VaultWitnessMatured.lean) — Op 5/Core Op 10 bridges + W2 matured queued flat exit witness
  - [`Percolator/Vault/Proofs/VaultWitnessOpen.lean`](Proofs/VaultWitnessOpen.lean) — W1 4-step open-leg delayed exit witness (`Op 5 -> advance -> Core Op 10 -> Op 3`)
  - [`Percolator/Vault/Proofs/VaultWitnessOp29.lean`](Proofs/VaultWitnessOp29.lean) — Op 3/Op 9/Op 2 NV witnesses + `vaultCpi2a_complete` + `vault_all_complete`
  - [`Percolator/Vault/Proofs/VaultExitFwdNV.lean`](Proofs/VaultExitFwdNV.lean) — `#253` W6 full-burn open-leg exit witness, W7 Op 9 permissionless real-CPI witness, `_checked` witness (`withdrawVaultFullOpenChecked_proved`), and `vaultCrossAudit_complete`

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

You do **not** need to know Lean to audit what this program guarantees. Only `Audit/*.lean`, `CrossAudit.lean`, and [`PercolatorVault.lean`](../PercolatorVault.lean) need human review:

| Lean syntax | Rust mental model |
|---|---|
| `Prop` / `def MyPromise : Prop := ...` | A formal specification / invariant claim (a type whose inhabitants are proofs). |
| `theorem my_proof : MyPromise := ...` | A compile-time guarantee checked by Lean's kernel that `MyPromise` holds for **all** inputs. |
| `∀ x, P x` | "For every possible input `x` (all `Chain`s, `Pubkey`s, `UInt64`s, accounts)..." — exhaustive over the entire 2⁶⁴ space. |
| `∃ x, P x` | "There exists a concrete input `x` such that `P x` holds." |
| `A → B` | "If precondition `A` holds, then postcondition `B` holds." |
| `A ∧ B` / `A ∨ B` / `¬A` | Logical `&&` / `\|\|` / `!`. |
| `dispatch input s = .ok () post` | `Result::Ok(post)` — the on-chain instruction succeeded and produced SVM state `post`. |
| `dispatch input s = .err e s` | `Result::Err(e)` — the instruction aborted with error code `e` and left state unchanged. |
| `vaultOk c pid ms sg ix = true` | Transaction succeeded under the real `PercolatorVault.dispatch` with default CPI handler. |
| `vaultCoreSplOk c pid corePid ms sg ix = true` | Transaction succeeded under the real `PercolatorVault.dispatch` linked directly to real `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`) via `coreSplCpiHandler`. |
| `runVault` / `runVaultCoreSpl` / `runCore` | Committed post-transaction `Chain` (identical to `c` on error, committed account writebacks on `.ok`). |
| `*NV` (Non-Vacuity Witness) | A **proved integration test** (`∃ c ..., ...`) showing the promise's preconditions are satisfiable on a real concrete transaction (prevents `False → anything` vacuous proofs!). |
| Why you don't need to read `Proofs/` | Just as you trust `rustc`'s borrow checker without auditing every MIR pass, Lean's small trusted kernel verifies every step of `Proofs/*.lean` under strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`). |
| `elan` / `lake` | `rustup` / `cargo`. Reproduce locally with `lake build --wfail Percolator.Vault.Audit.VaultAll Percolator.Vault.CrossAudit Percolator.Vault.Proofs.VaultWitnessOp29 Percolator.Vault.Proofs.VaultExitFwdNV Percolator.Vault.Abi.Vault`. |

---

## Audited Promises & Paired Non-Vacuity Witnesses

Master theorems:
- `Percolator.Vault.Proofs.vault_complete : Percolator.Vault.Audit.VaultPromises` (Standalone Half 1)
- `Percolator.Vault.Proofs.vaultCpi2a_complete : Percolator.Vault.Audit.VaultCpi2aPromises` (Standalone Half 2a)
- `Percolator.Vault.Proofs.SpotEquityNV.vaultSpotEquity_complete : Percolator.Vault.Audit.VaultSpotEquityPromises` (Standalone `#200` Story S03: spot equity payout cap + NAV non-dilution + positive `*NV` witnesses)
- `Percolator.Vault.Proofs.vault_all_complete : Percolator.Vault.Audit.VaultAllPromises` (Standalone combined Half 1 + Half 2a + Story S03, zero `Percolator.Core` / `Percolator.Verify` dependency in `Vault/Audit/`)
- `Percolator.Vault.Proofs.ExitFwdNV.vaultCrossAudit_complete : Percolator.Vault.CrossAudit.VaultCrossAuditPromises` (Cross-program universal Op 3 & Op 9 forward exit liveness + W1–W3, W6, W7)

### Half 1: Delayed-Exit Queue & AMM Exit Control (`Audit/Vault.lean`, `Ops 5, 6, 7, 8`)

| # | Opcode | Promise (`Audit/Vault.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 1 | Op 5 `RequestWithdrawVault` | `RequestWithdrawBooksAndAuth` | `RequestWithdrawBooksAndAuthNV` | **Forward (idle portfolio) + Backward (any flat or open portfolio):** Owner-signed request increments `vault.totalPendingShares` by `reqShares`, accrues active `cumShareSlots`, locks `withdrawRequestSlot := c.slot`, sets `withdrawUnlockSlot := c.slot + withdrawDelaySlots`, snapshots `exitCapPayout := floor(reqShares * (capital + totalLockedMm) / totalShares)`, enforces `0 < reqShares ≤ shares ≤ totalShares`, `totalShares - reqShares ≥ DEAD_PV_SHARES`, `pendingWithdrawShares == 0`, pinned vault/receipt/portfolio links, stamps receipt word 0 with the current `ammExitEpoch` (#367), and leaves all other accounts untouched. |
| 2 | Op 5 `RequestWithdrawVault` | `RequestWithdrawRejectsUnauthorizedOrInvalid` | `RequestWithdrawRejectsUnauthorizedOrInvalidNV` | Rejects (`vaultOk = false`, `accts' = c.accts`) whenever `owner ∉ signers`, a request is already pending (`pendingWithdrawShares ≠ 0`), `reqShares == 0`, `reqShares > shares`, `shares > totalShares`, or `totalShares - reqShares < DEAD_PV_SHARES`. Witness proves pass/fail flip on the exact same fixture. |
| 3 | Op 6 `CancelWithdrawVault` | `CancelWithdrawBooksAndAuth` | `CancelWithdrawBooksAndAuthNV` | **Forward + Backward (independent of portfolio state):** Owner-signed cancel succeeds when `receipt.pendingWithdrawShares ≤ vault.totalPendingShares` and the request is not `CancelHeld` (row 4b, #378), subtracts `pendingWithdrawShares` from `vault.totalPendingShares` (and from `armedPendingShares` only if the request predates the current arm, #367), zeroes all 4 queued fields, restarts `startSlot := c.slot`, accrues active `cumShareSlots`, and leaves all other accounts untouched. |
| 4 | Op 6 `CancelWithdrawVault` | `CancelWithdrawRejectsUnauthorized` | `CancelWithdrawRejectsUnauthorizedNV` | Rejects (`vaultOk = false`, `accts' = c.accts`) whenever `owner ∉ signers` or `receipt.owner ≠ owner`. Witness proves pass/fail flip on the exact same fixture. |
| 4b | Op 6 `CancelWithdrawVault` | `CancelWithdrawRejectsHeld` | `CancelWithdrawRejectsHeldNV` | **Op 6 cannot shrink the armed snapshot to a remnant (#378).** Op 3 and Op 9 still can, by paying requests out (gap 7). Rejects (`vaultOk = false`, `accts' = c.accts`) when the request is `CancelHeld`: stamped before the current arm and `0 < pendingWithdrawShares < armedPendingShares`. The rule does not read the clock, so a matured request is held too. So a passing Op 6 leaves `armedPendingShares` unchanged or `0` (`cancelledVault_armed_kept_or_zero`). The witness rejects and then accepts the same receipt as the armed total changes. |
| 5 | Op 7 `RequestVaultAmmExit` | `RequestVaultAmmExitGuardAndIsolation` | `RequestVaultAmmExitGuardAndIsolationNV` | For **any** CPI handler `cpiH`, any passing Op 7 passed full 5-account isolation (`vault`, `matcherProg`, `vaultPfl`, `vaultAuthPda`, `ammCtx`, with `ammCtx.key == vaultPfl.matcherCtx`) AND verified a genuine liquidity shortfall (`0 < totalShares`, `0 < totalPendingShares ≤ totalShares`, `freeCap + lockedMm < 2^64`, and `pendVal > freeCap ∨ (totalIm > 0 ∧ totalIm > remEq / 5)`), on a writable vault with `armedPendingShares == 0` (no re-arm while armed, #367). |
| 6 | Op 7 `RequestVaultAmmExit` | `RequestVaultAmmExitRejectsNoShortfall` | `RequestVaultAmmExitRejectsNoShortfallNV` | For **any** CPI handler `cpiH`, Op 7 aborts **before CPI** whenever `AmmExitLiquidityShortfall` fails, leaving SVM state and chain accounts unchanged. |
| 7 | Op 8 `CancelVaultAmmExit` | `CancelVaultAmmExitRequiresZeroArmed` | `CancelVaultAmmExitRequiresZeroArmedNV` | For **any** CPI handler `cpiH`, any passing Op 8 (#189, #367) passed full 5-account isolation AND verified `vault.armedPendingShares == 0`. The witness passes with `totalPendingShares > 0`: requests queued after the arm do not hold the gate. |
| 8 | Op 8 `CancelVaultAmmExit` | `CancelVaultAmmExitRejectsArmedPending` | `CancelVaultAmmExitRejectsArmedPendingNV` | For **any** CPI handler `cpiH`, Op 8 aborts **before CPI** whenever `vault.armedPendingShares ≠ 0`, leaving SVM state and chain accounts unchanged. |
| 8b | Op 8 `CancelVaultAmmExit` | `CancelVaultAmmExitWaitsForPreArm` | `CancelVaultAmmExitWaitsForPreArmNV` | **Pre-arm requests hold the gate (#189, #367).** Let `releases` be any list of `(epoch stamp, shares)` applied to the Op 7 snapshot by `pvArmedAfter`. If the snapshot covers one pre-arm receipt's queued shares `own > 0` plus everything the other pre-arm releases take, Op 8 on well-formed accounts aborts **before CPI** with `VErr.withdrawAlreadyPending` under **any** `cpiH`. Releases stamped at or after the arm are unrestricted. Two things are hypotheses, not conclusions: that the snapshot covers those shares, and that the vault's `armedPendingShares` equals the fold of `releases`. See the per-op links below. |

**What feeds row 8b** (all in `Percolator/Verify/PromiseVaultDelayedExitFwd.lean` unless noted; the composition across transactions is this list, not a single chain-trace theorem):

- Op 7 sets the snapshot: `vault_request_amm_exit_arms` shows the matcher CPI receives `ammExitEpoch + 1` and `armedPendingShares = totalPendingShares`. It does not constrain what an arbitrary CPI handler leaves behind. It does not show that `totalPendingShares` is the sum of the receipts' queued shares.
- Op 5 stamps the receipt with the current epoch and leaves `armedPendingShares` unchanged (row 1).
- Releases go through `pvArmedAfter`: Op 6 (`cancelledVault`, row 3; only as the whole snapshot, row 4b), Op 3's computed `newArmed` (`withdrawCompute_newArmed`) and Op 9's release kernel (`pvReleaseArmed_arms`). `pvArmedAfter_postArm` shows a stamp at or after the epoch releases nothing.
- `armed_covers_after_releases` keeps `own` covered through any list of releases.

### Half 2a: Core + SPL Pre-CPI Safety & Rejection (`Audit/VaultCpi.lean`, `Ops 2, 3, 9`)

| # | Opcode | Promise (`Audit/VaultCpi.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 9 | Op 3 `WithdrawVault` | `WithdrawVaultSafetyAndExitGate` | `WithdrawVaultSafetyAndExitGateNV` | For **any** CPI handler `cpiH`, any passing Op 3 enforced owner signature, writable distinct `vault`/`receipt`/`owner`, pinned `vault`/`receipt`/`dex`/`percProg`/`vaultPortfolio`, valid SPL/Token-2022 program, `0 < burn ≤ shares ≤ totalShares`, `totalShares - burn ≥ DEAD_PV_SHARES`, lockup elapsed, `delay == 0 ∨ (0 < pending ∧ burn ≤ pending ∧ unlock ≤ c.slot)`, and `capital + totalLockedMm < 2^64`. |
| 10 | Op 3 `WithdrawVault` | `WithdrawVaultRejectsUnauthorizedOrUnmatured` | `WithdrawVaultRejectsUnauthorizedOrUnmaturedNV` | For **any** CPI handler `cpiH`, Op 3 rejects **before CPI** (`cpiTrace = []`) whenever `owner ∉ signers`, `burn == 0`, `burn > shares`, `totalShares - burn < DEAD_PV_SHARES`, or `delay > 0` with unrequested/insufficient/unmatured queue. |
| 11 | Op 9 `SettleMaturedWithdrawVault` | `SettleMaturedWithdrawGuard` | `SettleMaturedWithdrawGuardNV` | Permissionless (`sg = []`) crank under **any** CPI handler `cpiH` enforces writable `vault`/`receipt`/`owner` (`receipt ≠ owner`), valid SPL/Token-2022 program, pinned `vault`/`receipt`/`dex`/`percProg`, Issue #194 recipient pinning (`destTok` initialized SPL/Token-2022 account owned by `receipt.owner` and matching `dex.quoteMint`), lockup elapsed, `0 < pendingWithdrawShares`, `withdrawUnlockSlot ≤ c.slot`, `pending ≤ totalPending`, and exact `vaultPfl` size (`PflOff.size`). |
| 12 | Op 9 `SettleMaturedWithdrawVault` | `SettleMaturedWithdrawRejectsPrematureOrSpoofed` | `SettleMaturedWithdrawRejectsPrematureOrSpoofedNV` | For **any** CPI handler `cpiH`, Op 9 rejects **before CPI** (`cpiTrace = []`) whenever `pendingWithdrawShares == 0`, `c.slot < withdrawUnlockSlot` (premature), or `destTok.owner ≠ receipt.owner` (spoofed recipient). |
| 13 | Op 2 `DepositVault` | `DepositVaultSafetyAndAuth` | `DepositVaultSafetyAndAuthNV` | For **any** CPI handler `cpiH`, any passing Op 2 enforced `(ix.size = 9 ∨ 17 ≤ ix.size)`, `depositor ∈ sg`, writable `vault`/`receipt`, pinned `vault`/`dex`/`percProg`, valid SPL/Token-2022 program, `receipt` owned by `pid` with exact `PvRecOff.size`, `0 < amount`, fresh receipt signed (`magic == 0 → receipt ∈ sg`), and existing receipt pinned to `(vault, depositor)` with `pendingWithdrawShares == 0` (#367). |
| 14 | Op 2 `DepositVault` | `DepositVaultRejectsUnsignedOrZero` | `DepositVaultRejectsUnsignedOrZeroNV` | For **any** CPI handler `cpiH`, Op 2 rejects **before CPI** (leaving state unchanged) whenever `depositor ∉ sg`, `amount == 0`, a fresh receipt (`magic == 0`) is unsigned, or an existing receipt has a queued withdrawal (#367). |

### Story S03 (`#200`): Spot Equity Payout Cap & NAV Non-Dilution (`Audit/VaultSpotEquity.lean`, `Ops 2, 3, 9`)

| # | Opcode | Promise (`Audit/VaultSpotEquity.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 15 | Ops 3 & 9 `WithdrawVault` / `SettleMaturedWithdrawVault` | `WithdrawVaultSpotEquityCap` (`S03.b`) | `WithdrawVaultSpotEquityCapNV` | Under `LocalTxSetup c ms sg ix pid` and **any** `cpiH : VerifyCpiHandler`, every passing Op 3 or Op 9 on REAL `PercolatorVault.dispatch` enforces `0 < burn ≤ r0.shares ≤ v0.totalShares` and `spotEquity < 2^64` (with `spotEquity := capital + totalLockedMm` read from pre-state `vaultPfl` `PortfolioHeader` bytes via pure `Percolator.Layout`), emits a Core `WithdrawCollateral` CPI request (`WithdrawCpiPayout`, or zero CPI when `pay = 0`) whose **requested CPI payout** `pay` satisfies `pay ≤ ⌊burn · spotEquity / v0.totalShares⌋` and `pay ≤ spotEquity`, and commits `v1.totalShares = v0.totalShares - burn` whenever `(c.acctOrEmpty vault.key).lamports ≠ 0`. Scope boundary: bounds requested CPI amount against pre-state spot equity under arbitrary `cpiH` (the real payment is proved by `WithdrawVaultSettles` for Op 3 and `SettleMaturedWithdrawSettles` for Op 9 in `CrossAudit.lean`, with the real Core and the classic token program, under the preconditions that they list). Witness exercises strictly positive-payout (`0 < pay`) Op 3 AND Op 9 transactions. |
| 16 | Op 2 `DepositVault` | `VaultSpotNoDilution` (`S03.a` `dispatch_spot_no_dilution`) | `VaultSpotNoDilutionNV` | Under `LocalTxSetup c ms sg ix pid` and **any** `cpiH : VerifyCpiHandler`, every passing Op 2 (`DepositVault`) on REAL `PercolatorVault.dispatch` with `0 < deposit` emits `DepositCollateral(deposit)` CPI (`DepositCpiTransfer`) and, whenever `0 < v0.totalShares` and `(c.acctOrEmpty vault.key).lamports ≠ 0`, commits `0 < minted ≤ ⌊deposit · v0.totalShares / spotEquity⌋` (`v1.totalShares = v0.totalShares + minted`, implying `spotEquity · (v0.totalShares + minted) ≤ (spotEquity + deposit) · v0.totalShares` in pure `Nat`; Ops 3 & 9 withdrawal non-dilution likewise follows from `WithdrawVaultSpotEquityCap`). Scope boundary: bounds the requested `DepositCpiTransfer` amount against pre-state spot equity under arbitrary `cpiH`. No general theorem proves that the deposited tokens arrive. Witness exercises a positive Op 2 (`0 < v0.totalShares`, `0 < minted`) with a live vault (`lamports ≠ 0`). |

### Cross-Program Universal Forward Exit Liveness (`CrossAudit.lean`, `#253`)

Both universal (`∀`) forward exit promises quantify over **all** chain states meeting pure pre-state facts (supporting BOTH flat portfolios AND open-leg portfolios via `AuditPortfolioFresh` / `VaultClockReady.of_open` with fresh Pyth V2 oracles and refreshed legs) under the REAL linked `coreSplCpiHandler` (`Percolator.Core.dispatch` + classic SPL Token `defaultCpiHandler`):

| # | Opcode | Universal Promise (`CrossAudit.lean`) | Paired Witnesses | Plain-English Guarantee |
|---|---|---|---|---|
| 17 | Op 3 `WithdrawVault` | `WithdrawVaultSettles` (`withdrawVaultSettles_proved`) | W1, W2, W3, W4, W5, W6 | **Universal (`∀`) Op 3 Forward Exit Liveness:** From pure pre-state facts (owner signature, `AuditVaultExitPre`, matured queue or `delay == 0`, `AuditPortfolioFresh` covering flat OR open legs with fresh oracle + refreshed legs, and `AuditCoreSplFacts` when `pay > 0`), real `PercolatorVault.dispatch` linked to real `Core.dispatch` + classic SPL **SUCCEEDS** (`vaultCoreSplOk = true`), pays **EXACTLY** `auditWithdrawPayout` (pro-rata / `exitCap` / `#59` gate), updates `vault.totalPendingShares` and receipt queue/cap fields (or reaps `receipt` with full rent refund on full burn), and preserves every untouched account bit-for-bit (`WithdrawPayEffects` / `WithdrawZeroEffects`). |
| 18 | Op 9 `SettleMaturedWithdrawVault` | `SettleMaturedWithdrawSettles` (`settleMaturedWithdrawSettles_proved`) | W7 | **Universal (`∀`) Op 9 Permissionless Forward Exit Liveness:** With **ZERO signers** (`sg = []`), from pure pre-state facts (matured `pendingWithdrawShares > 0`, Issue `#194` recipient pinning `destTok.splOwner == receipt.owner ∧ destTok.splMint == dex.quoteMint`, `AuditPortfolioFresh` for flat OR open legs, and `AuditCoreSplFacts` when `pay > 0`), real `PercolatorVault.dispatch` linked to real `Core.dispatch` + classic SPL **SUCCEEDS** (`vaultCoreSplOk = true`), burns `pendingWithdrawShares`, decrements `vault.totalPendingShares`, clears the receipt queue on partial burn (or reaps `receipt` on full burn), pays **EXACTLY** `auditSettleMaturedPayout` (`min(live, exitCap)`), and preserves every untouched account bit-for-bit (`WithdrawPayEffects` / `WithdrawZeroEffects`). |

In addition, `Percolator/Verify/PromiseVaultPayFwd.lean`'s `delayed_settlement_of_ledger` and `delayed_full_settlement_of_ledger` connect `next → cRef` via an explicit `CoreRefreshTrace P receipt next cRef` of zero (flat) or more (open-leg) real `Percolator.Core.dispatch` Op 10 (`RefreshLeg`) transactions (`ExitStep P corePid Core.dispatch ...`), deriving `cRef.slot = next.slot` and `recOf cRef receipt = ticket` directly from the trace and eliminating the `#253` open-leg vacuity where `L.lastRefreshSlot` was frozen at `slot0 < slot1`.

### Paired Concrete Real-CPI & Zero-Pay Witnesses (W1–W7 + `_checked`)

| # | Witness | Location | Paired Promise | What It Proves on Real Compiled Dispatch |
|---|---|---|---|---|
| W1 | `DelayedExitOpenLegWithRefreshNV` | `CrossAudit.lean` | `WithdrawVaultSettles` | **4-step open-leg delayed exit (`delay = 10`):** (1) Op 5 `RequestWithdrawVault(100_000)` at slot 32 on open long leg (`totalIm = 100_000`, `capital = 1_000_000`, `totalLockedMm = 50_000`) queues `pending = 100_000`, `unlock = 42`, `exitCap = 105_000`; (2) slot advances to `42` updating only the market oracle; (3) REAL Core Op 10 `RefreshLeg` stamps `L0.lastRefreshSlot := 42`; (4) REAL Op 3 `WithdrawVault(100_000)` settles via `coreSplCpiHandler` with live expo `-8` Pyth V2 feed (`price = 100_000_000`, `conf = 501`), paying `pay = 105_000` (`WithdrawPayEffects`). |
| W2 | `MaturedQueuedExitFlatNV` | `CrossAudit.lean` | `WithdrawVaultSettles` | **Matured queued exit (`delay = 10`, flat vault):** Op 5 `RequestWithdrawVault(100_000)` at slot 32 -> slot 42 -> REAL Op 3 settles `pay = 100_000` via `coreSplCpiHandler` (`WithdrawPayEffects`). |
| W3 | `WithdrawVaultFullBurnPayPosNV` | `CrossAudit.lean` | `WithdrawVaultSettles` | **Full-burn positive-payout (flat vault, `burn = shares = 500_000`, `pay = 500_000`):** REAL Op 3 via `coreSplCpiHandler` closes & reaps `receipt` (`accts' receipt = none`), refunds `1_000_000` rent lamports to `owner`, credits `destTok` by `500_000` (`WithdrawPayEffects`). |
| W4 | `WithdrawVaultFullBurnPayZeroNV` | `Audit/VaultCpi.lean` | `WithdrawVaultSettles` | **Full-burn zero-payout (`burn = shares = 500_000`, `pay = 0`, `post.cpiTrace = []`):** REAL Op 3 performs zero CPI calls, reaps `receipt`, refunds `1_000_000` rent lamports to `owner`, preserves all other accounts (`WithdrawZeroEffects`). |
| W5 | `WithdrawVaultPartialPayZeroNV` | `Audit/VaultCpi.lean` | `WithdrawVaultSettles` | **Partial-burn zero-payout (`burn = 100_000 < 500_000`, `pay = 0`, `post.cpiTrace = []`):** REAL Op 3 performs zero CPI calls, debits `totalShares` and `receipt.shares`, preserves all other accounts (`WithdrawZeroEffects`). |
| W6 | `WithdrawVaultFullBurnOpenLegNV` (`#253`) | `CrossAudit.lean` | `WithdrawVaultSettles` | **Full-burn open-leg exit (`burn = shares = 100_000`, `totalIm = 100_000`, `pay = 105_000`):** Directly instantiates `withdrawVaultSettles_proved` on a live expo `-8` Pyth V2 open-leg vault with `delay = 10`, reaping `receipt` (`accts' receipt = none`) and refunding `1_000_000` rent lamports to `owner` (`WithdrawPayEffects`). |
| W7 | `SettleMaturedWithdrawSettlesNV` (`#253`) | `CrossAudit.lean` | `SettleMaturedWithdrawSettles` | **Op 9 permissionless real-CPI exit (`sg = []`, `burn = 200_000`, `pay = 200_000`):** Directly instantiates `settleMaturedWithdrawSettles_proved` with Issue `#194` recipient pinning, crediting `destTok` by `200_000` and preserving all untouched accounts (`WithdrawPayEffects`). |
| `_checked` | `withdrawVaultFullOpenChecked_proved` (`#253`) | `Proofs/VaultExitFwdNV.lean` | `withdrawVault_full_cpi_checked` | Concrete checked-cursor witness on the open-leg full-burn chain (`foChain`) instantiating `withdrawVault_full_cpi_checked` with `VaultClockReady.of_open` (`fo_prefix_nonempty` verifies non-empty account prefix). |

---

## Implementation Security Checklist (`Percolator/PercolatorVault.lean`)

Every audited opcode in `Percolator/PercolatorVault.lean` (`1,703 LOC`) enforces the following on-chain checks (verified per the theorem and scope table above):

- [x] **Magic, version & account size:** Vault (`MAGIC_PVAULT`, `PvOff.size = 320`), Receipt (`MAGIC_PVREC`, `PvRecOff.size = 152`), DEX (`DexOff.size`), Portfolio (`PflOff.size`), and SPL Token accounts (`>= 165`, `state = 1`).
- [x] **Owner & writable checks:** Vault and receipt owned by `pid`; writable flags checked on mutated accounts before state mutation or CPI; distinct-key checks on `vault`, `receipt`, `owner`.
- [x] **Signer authorization:** Owner signature required on Ops 2, 3, 5, 6; fresh receipt (`magic == 0`) requires receipt signature on Op 2; Op 9 is permissionless and permits zero signers (`sg = []`).
- [x] **PDA derivation & off-curve check:** `vaultAuthPda` derived via `createProgramAddress` with `["pvlt", vault.key, bump]` and verified off-curve (`offCurve`).
- [x] **Cross-account pinning:** `receipt.vault == vault.key`, `receipt.owner == owner.key`, `vault.dex == dex.key`, `vault.percProg == percProg.key`, `vault.vaultPortfolio == vaultPfl.key`, `vault.allowedMatcherProg == matcherProg.key`.
- [x] **Dead-shares floor (`DEAD_PV_SHARES`):** Ops 3, 5, 9 preserve `totalShares - burn >= DEAD_PV_SHARES`, preventing zero-supply share inflation.
- [x] **Delayed-exit queue & `#59` exit gate:** Op 5 snapshots `exitCapPayout` and enforces `pendingWithdrawShares == 0`; delayed Op 3 (`withdrawDelaySlots > 0`) and Op 9 enforce lockup elapsed, matured `withdrawUnlockSlot <= c.slot`, and `pay <= exitCap` / `#59` cap gate (while instant Op 3 with `withdrawDelaySlots == 0` pays `livePayout` directly, bypassing the delayed cap). Both Ops 3 & 9 decrement `vault.totalPendingShares` and clear or proportionally reduce residual receipt queue/cap fields on partial burn.
- [x] **AMM exit control & `#189` cancel guard:** Ops 7 & 8 require `ammCtx.key == vaultPfl.matcherCtx` (`507`), so neither can act on a different context of the same matcher program. Op 7 requires `AmmExitLiquidityShortfall` before CPI; Op 8 rejects whenever `vault.armedPendingShares != 0`.
- [x] **Issue `#367` queue pinning:** Op 2 rejects a deposit onto a queued receipt (`515`); Op 7 requires `armedPendingShares == 0`, bumps `ammExitEpoch` and snapshots `totalPendingShares`; Ops 3, 6 and 9 release armed shares only for receipts stamped before the current epoch (per the per-op proof scope in row 8b above). A *later* Op 7 snapshots whatever is queued then, so under a persisting shortfall a request queued after one arm is counted by the next one (each re-arm restarts the matcher's exit cooldown).
- [x] **Issue `#378` snapshot shrinking:** Op 6 rejects (`515`) a pre-arm request while other armed shares remain (`pendingWithdrawShares < armedPendingShares`). A pre-arm request then leaves the snapshot by being paid (Op 3 or Op 9), by Op 6 when it is the whole snapshot, or by Op 10 when it is not due yet and, with everything else queued outside the snapshot, at most a quarter of the shares left. After Op 10 it counts as made after the arm, so Op 6 can cancel it.
- [x] **Issue `#194` permissionless recipient pinning (Op 9):** `destTok` must be an initialized SPL/Token-2022 account with `destTok.splOwner == receipt.owner` and `destTok.splMint == dex.quoteMint`.
- [x] **Full-burn receipt reaping:** On `burn == receipt.shares`, Ops 3 & 9 zero receipt bytes, transfer full rent lamports to `owner`, and reap the receipt (`accts' receipt = none`).
- [x] **Token program allowlist:** Accepts only `splTokenProgId` or `token2022ProgId`.

---

## Executable Real-Entrypoint ABI Suite (`Percolator/Vault/Abi/Vault.lean`)

42 `#guard` tests execute the real compiled `Percolator.PercolatorVault.entrypoint` (and real `Percolator.Core.entrypoint` for Step 3 of W1) on serialized Solana transactions. **Scope note:** for fast `#guard` execution, `Abi/Vault.lean` uses an ABI CPI stub (`acceptMatcherCpi`, returning `0` without mutating caller memory) for CPI-invoking opcodes (`Ops 2, 3, 7, 8, 9`), whereas the formal cross-program promises (`WithdrawVaultSettles`, `SettleMaturedWithdrawSettles`, W1–W3, W6, W7) execute the full real linked `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`) CPI handler (`coreSplCpiHandler`):
- **Half 1 (23 guards):** Op 5 (6), Op 6 (6), Op 7 (5), Op 8 (5), Ops 7 & 8 AMM-context binding (1).
- **Half 2a & `#248` (19 guards):** Op 7 committed snapshot (1), 4-step open-leg delayed exit (4), matured flat queued exit (1 combined `#guard` covering both Op 5 + Op 3 txs), full-burn `pay > 0` (1), full-burn `pay = 0` (1), partial `pay = 0` (1), Op 3 rejections (2), Op 9 (3), Op 2 (5).

---

## Trusted Computing Base (TCB)

1. **Lean 4 Kernel & Standard Axioms:** Every theorem in `Percolator/Vault/Proofs/*.lean` is kernel-checked under strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `bv_decide`, `0` custom axioms).
2. **`LeanSVM` Execution & Agave Serialization Model:** `PercolatorVault.dispatch` and `Percolator.Core.dispatch` run inside `LeanSVM`'s monadic SVM semantics (`SolanaM`, Agave input serialization/deserialization, account writeback/reaping, SHA-256/Ed25519 PDA derivation).
3. **`ClockSysvar`:** The Solana runtime Clock sysvar faithfully supplies `c.slot` and `unixTimestamp`.
4. **Classic SPL Token (`defaultCpiHandler`) & System Program Model:** `coreSplCpiHandler` links REAL `Percolator.Core.dispatch` with `LeanSVM`'s `defaultCpiHandler` model of classic SPL Token v1 transfers.
5. **External Matcher Program (`Ops 7 & 8`):** Vault-side isolation, shortfall, and zero-armed-shares guards (including `ammCtx.key == vaultPfl.matcherCtx` and the armed-shares gate) hold universally over all `cpiH : VerifyCpiHandler`; behavior inside `vault.allowedMatcherProg` is audited separately under `OracleAmmMatcher`.
6. **Lean-to-sBPF Lowering & Runtime:** Lowering from Lean `SolanaM` to sBPF ELF, certified lowering checker obligations (`CheckedCursorRuntimeObligations`), Agave syscall runtime, and Solana validator consensus.

---

## `#print axioms` & Namespace Hygiene Verification Summary

Every Vault proof module runs `#eval LeanSVM.Verify.Hygiene.auditNamespace` at build time, certifying **0 unconstrained existentials** and **strictly `[propext, Classical.choice, Quot.sound]`** on every theorem in the namespace:

| Proof Module | Audited Namespace | Theorems Audited | Result |
|---|---|---|---|
| `Percolator/Vault/Proofs/Vault.lean` | `Percolator.Vault.Proofs.` | 507 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSpotCpiBase.lean` | `Percolator.Vault.Proofs.SpotCpiBase.` | 96 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSpotCpi7.lean` | `Percolator.Vault.Proofs.SpotCpi7.` | 370 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSpotFrames.lean` | `Percolator.Vault.Proofs.SpotFrames.` | 60 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSpotEquity.lean` | `Percolator.Vault.Proofs.SpotEquity.` | 271 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSpotSettle.lean` | `Percolator.Vault.Proofs.SpotSettle.` | 186 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSpotNoDilution.lean` | `Percolator.Vault.Proofs.SpotNoDilution.` | 144 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSpotEquityNV.lean` | `Percolator.Vault.Proofs.SpotEquityNV.` | 27 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultExitFwd.lean` | `Percolator.Vault.Proofs.ExitFwd.` | 240 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSettleClock.lean` | `Percolator.Vault.Proofs.SettleClock.` | 175 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSettlePre.lean` | `Percolator.Vault.Proofs.SettlePre.` | 173 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultSettleFwd.lean` | `Percolator.Vault.Proofs.SettleFwd.` | 165 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultWitnessOp29.lean` | `Percolator.Vault.Proofs.` (incl. `Vault`, `VaultCpi*`, `VaultSpot*`, `VaultExitFwd`, `VaultWitness*`) | 2475 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |
| `Percolator/Vault/Proofs/VaultExitFwdNV.lean` | `Percolator.Vault.Proofs.ExitFwdNV.` | 86 | `PASSED` (`0` unconstrained `∃`, standard axioms only) |

---

## Honest Known Gaps & Scope Boundaries

1. **`Vault/Impl` Declarative DSL Port Pending:** `Percolator/PercolatorVault.lean` is currently written directly in `SolanaM` (not yet ported to the `LeanSVM.Svm` `handler = model` declarative DSL). All proofs target the real compiled `PercolatorVault.dispatch` directly without modifying program source or ELF artifacts.
2. **`LocalTxSetup` Distinct-Key Aliasing Scope:** Universal promises quantified over `LocalTxSetup c ms sg ix pid` assume distinct account keys across `ms` (non-aliased transaction account metas). Duplicate-account rejection is not covered by universal `LocalTxSetup` statements.
3. **Certified Artifact (`_checked`) Checker Scope:** `withdrawVaultFullOpenChecked_proved` instantiates `withdrawVault_full_cpi_checked` with `VaultClockReady.of_open` conditional on `CheckedCursorRuntimeObligations` (matching the compiler certification boundary).
4. **W1 Step 2 Oracle Advance:** In W1 (`DelayedExitOpenLegWithRefreshNV`), Step 2 advances `c.slot` and updates only the market oracle directly before running REAL Core Op 10 `RefreshLeg` (Step 3) and REAL Op 3 `WithdrawVault` (Step 4). Replacing Step 2 with a real Core Op 4 `UpdateOracle` transaction is left as follow-up work.
5. **Remaining Half 2b Opcodes:** Op 0 `InitVault`, Op 1 `SetVaultMatcher`, and Op 4 `VaultTakeoverLiquidate` are scoped for Half 2b.
6. **Held requests (#378 trade-off):** While two or more receipts hold armed shares, none of them can be cancelled, including by an owner who did not arm the exit. This also holds for a third party's dust request queued before the arm. Each must be paid (Op 3, or Op 9 by any keeper), which needs enough free liquidity; if the AMM has not unwound, a new deposit is the other source.
7. **Armed remnants remain reachable by paying out (#378 is closed only for Op 6):** A holder who queues about half the vault one full `withdrawDelaySlots` in advance can, in one transaction, queue dust on a second receipt, arm, pay the large request in full with Op 3, and redeposit the proceeds into a fresh receipt. Only the dust stays armed, so Op 8 returns `515` until the dust matures, and the holder keeps almost the whole stake. Measured in LiteSVM (delay 40, lockup 0): a request of 50% of the vault, `armedPendingShares = 1000` raw units afterwards, Op 8 shut with 40 slots left, 49% redeposited. Queueing the fresh receipt at once sets up the next round. A lockup longer than the delay extends the wait. No theorem rules this out and no liveness theorem bounds it. Op 10 (`ReleaseEarlyRequest`) lets anyone release such dust at once, so it no longer holds Op 8. A remnant above a quarter of the shares left still does. `vault_op10_coreRely` proves that Op 10 leaves Core's accounts alone; what it checks and writes in the vault is covered by rows only (`svm-runner/src/matcher_vault_tests.rs`).
8. **Token-2022 Extensions:** Universal forward liveness theorems (`WithdrawVaultSettles`, `SettleMaturedWithdrawSettles`) pin classic SPL Token (`splTokenProgId` via `defaultCpiHandler`). Token-2022 `TransferFee` and transfer hooks are tracked separately under `#250`.
