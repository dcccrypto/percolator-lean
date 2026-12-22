# Percolator — Cross-margin perpetuals on Solana

**Research software. No independent production audit is claimed.** Provided under the
[Apache License 2.0](LICENSE), “AS IS”, without warranty.

[Architecture](ARCHITECTURE.md) · [Core Audit](Percolator/Core/AUDIT.md) ·
[Invariants](INVARIANTS.md) · [Proof Catalog](PROOFS.md) ·
[Quickstart](#quickstart)

`percolator-lean` is a cross-margin perpetuals engine written in Lean 4 and compiled to sBPF v3 via
[`lean-svm`](https://github.com/aeyakovenko/lean-svm) (pinned at `2db81bbf025d35e0640716f55885bee1deaff9a3`).
Each user portfolio supports up to eight positions sharing free collateral across isolated markets with independent
mark/funding clamps, insurance pools, bankruptcy buffers, and fee auctions.

---

## Programs & Audit Surface

Every production program ships a standalone `Audit/` specification paired 1-to-1 with concrete non-vacuity witnesses
(`*NV`), real-entrypoint executable `#guard` tests (`Abi/`), and a human-readable `AUDIT.md`. Companion `Audit/`
modules have **zero `Percolator.Core` imports**, and every proof checks strictly under Lean's standard kernel axioms
`[propext, Classical.choice, Quot.sound]`.

| Program / Group | Binary (`--certify`) | Bytes | Audit Guide | `#128` DSL Status | Custody / Blast Radius |
|---|---|---:|---|---|---|
| **Core** | `percolator.so` | `130,528` | [`Core/AUDIT.md`](Percolator/Core/AUDIT.md) | **21 / 21 live ops** (`47/47` promises, `Audit/Impl = 0.65x`) | Core DEX, markets, portfolios, collateral vault |
| **PercolatorVault** | `percolator_vault.so` | `72,992` | [`Vault/AUDIT.md`](Percolator/Vault/AUDIT.md) | Ops 3/5/6/7/8 on `Query` (`#253` delayed-exit closed) | Vault shares, fee account, PDA Core portfolio |
| **InsuranceModule** | `insurance_module.so` | `28,744` | [`Insurance/AUDIT.md`](Percolator/Insurance/AUDIT.md) | Ops 2/3/4 on `Query` / DSL | Pool/receipt state & bound market insurance/buffer |
| **RewardModule** | `reward_module.so` | `38,768` | [`Reward/AUDIT.md`](Percolator/Reward/AUDIT.md) | Real `dispatch` + `Abi/` | Auction epochs, bid receipts, quote pot, target escrow |
| **GovernanceModule** | `governance_module.so` | `26,704` | [`Governance/AUDIT.md`](Percolator/Governance/AUDIT.md) | Ops 5, 10 on `#128` DSL (`#255` closed, `Audit/Impl = 0.99x`) | Realms, proposals, vote records, voting-token escrow |
| **IncentivesModule** | `incentives_module.so` | `38,680` | [`Incentives/AUDIT.md`](Percolator/Incentives/AUDIT.md) | Real `dispatch` + `Abi/` (`#260` closed) | Emission targets, epoch pools, incentive mint PDA |
| **OracleAdapter** | `oracle_adapter.so` | `25,072` | [`Oracles/AUDIT.md`](Percolator/Oracles/AUDIT.md) | Real `dispatch` + `Abi/` (`#262` closed, `Audit/Impl = 0.82x`) | Adapter config & bound market oracle updates (no cash) |
| **EwmaOracle** | `ewma_oracle.so` | `26,928` | [`Oracles/AUDIT.md`](Percolator/Oracles/AUDIT.md) | Real `dispatch` + `Abi/` (`#262` closed, `3,066` thms) | Smoothing/terminal state & bound market updates (no cash) |
| **Matcher** | `matcher.so` | `12,176` | [`Matchers/AUDIT.md`](Percolator/Matchers/AUDIT.md) | Real `dispatch` + `Abi/` | Zero custody; quotes only for delegated LP portfolio |
| **LimitMatcher** | `limit_matcher.so` | `20,088` | [`Matchers/AUDIT.md`](Percolator/Matchers/AUDIT.md) | Real `dispatch` + `Abi/` | Zero custody; personal 8-slot orderbook for delegated LP |
| **OracleAmmMatcher** | `oracle_amm_matcher.so` | `35,392` | [`Matchers/AUDIT.md`](Percolator/Matchers/AUDIT.md) | Real `dispatch` + `Abi/` | Zero custody; EV+ oracle AMM for delegated LP |
| **EvilMatcher** *(test)* | `evil_matcher.so` | `1,776` | [`TypedCertifiedEvilMatcher`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | Direct-ABI test fixture | Test fixture only — **do not deploy** |
| **Noop** *(test)* | `noop.so` | — | `Examples.Noop` (`lean-svm`) | Test fixture | No custody or protocol state |

---

## What Is Proved & Known Boundaries

For the complete invariant matrix, theorem-by-theorem catalog, and gap index, read **[`INVARIANTS.md`](INVARIANTS.md)**
and **[`PROOFS.md`](PROOFS.md)**. High-level summary:

- **Compiled Core (`Percolator/Core/` & `Percolator/Verify/`):** All 21 live Core opcodes satisfy `WaveHandlers`
  ([`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1360)), `MktInsStepLaw`, and
  `MktBufStepLaw`, discharging whole-trace classic-SPL vault backing, unauthorized-outflow prevention, oracle-field
  frames, and insurance/buffer LP share conservation. Single-step and Genesis C13/C14 ledger proofs live in
  [`Percolator/Core/Audit/Ledger.lean`](Percolator/Core/Audit/Ledger.lean) and
  [`CoreGenesisLedgerTrace.lean`](Percolator/Verify/CoreGenesisLedgerTrace.lean).
- **Token-2022 Collateral (`#250` closed):** Unconditionally rejects `PermanentDelegate` (`ty = 12`) and
  accounting-breaking mint extensions under both `allowFreeze = 0` and `allowFreeze = 1`; supports 165 B base
  accounts and 170 B `ImmutableOwner` ATAs (preserving TLV bytes). Issuer freeze powers remain real under
  `allowFreeze = 1`, and whole-trace Token-2022 custody remains conditional on `Token2022HandlerPres` (**G11**).
- **SIMD-0460 `data_len` Read Safety (`#235` closed):** [`Simd0460DslSafety`](Percolator/Verify/Simd0460DslSafety.lean)
  and [`Simd0460Safety`](Percolator/Verify/Simd0460Safety.lean) prove `StrictDataReadSafe` across all 9 Core
  `VerifiedHandlerEv` handlers and Governance Op 5, `GrowthReserveIndependent` over `serializeTx` across enumerated
  Core/Governance/Insurance/Vault DSL handlers, and a 7 B distinguishing witness, paired with 258-gate mainnet LiteSVM
  short-account tests (`boring_99`).
- **Model vs. Compiled Scope:** Several user-level liveness stories (multi-step wind-down, open-leg withdrawal, LP
  exit games) are proved on abstract models (`CoreWorld`, `Percolator6World`) and do not yet transfer automatically
  to compiled traces (**G2**, **G3**, **G4**, **G10**). Thirteen single-transaction compiled forward-existence theorems
  and linked classic-SPL Insurance/Vault withdrawal settlements are proved; see [`PROOFS.md` §8](PROOFS.md#8-known-proof-gaps).
- **Economic & Operational Assumptions (outside code):** Market risk/LVR, at least one honest keeper, live honest
  oracles, willing counterparties for reducing fills, and on-chain deployment verification + upgrade-authority freeze.

---

## Certification & TCB Boundary

Full detail: [`PROOFS.md` §5.1](PROOFS.md#51-certification--tcb-boundary).

`scripts/build-and-test.sh` compiles all 13 ELF targets with `lean-svm build --certify`, and
[`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean) pins the byte size and FIPS 180-4 SHA-256 digest
for all 12 certified targets (`Core`, `PercolatorVault`, `InsuranceModule`, `RewardModule`, `GovernanceModule`,
`IncentivesModule`, `OracleAdapter`, `OracleAmmMatcher`, `EwmaOracle`, `Matcher`, `LimitMatcher`, `EvilMatcher`),
checked by [`certifiedTarget_leaf_size_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L148) and
[`certifiedTarget_leaf_digest_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L164).

- **What Layer 1 proves:** Given a `CheckedArtifact expectedElfSize expectedSha256Hex` (the environment-independent
  successor to `StrictElfArtifact`, or a `FullCursorReplayCertificate` / `FullReplayCertificate` plus source, input,
  and runtime obligations), every successful Lean `dispatch` run is matched by a non-trapping `ProgramMachine` run
  halting with code `0` in an agreeing state, unknown opcodes reject, and committed chain state matches Lean semantics.
- **What stays conditional (G6):** No concrete `CheckedArtifact` or replay certificate for a Percolator binary is
  constructed inside the Lean kernel — all 12 ELF bridges remain universally quantified over the artifact and runtime
  obligations.
- **Outside the model:** Agave's loader/JIT/syscalls, verifying deployed bytecode matches the pinned digests, removing
  upgrade authorities, and quote-mint issuer policies.

---

## Quickstart

Uses the Lean toolchain in [`lean-toolchain`](lean-toolchain) and Rust/Cargo in [`svm-runner`](svm-runner). Run from
the repository root:

```bash
# Build all Lean programs & proofs and run the hygiene / axiom audit
lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck

# Fresh independent kernel check of Percolator.Core.Check via leanchecker
./scripts/check-kernel.sh

# Check module reachability, certified ELF pins, and doc anchors
python3 -B scripts/check_orphans.py
python3 -B scripts/check_certified_artifacts.py
python3 -B scripts/check_docs.py

# Compile & --certify all 13 ELFs, run LiteSVM suites + 102 Rust tests
./scripts/build-and-test.sh

# Verify built ELF digests against TypedCertifiedIndex pins
python3 -B scripts/check_certified_artifacts.py --check-build-dir build
```

See [`ARCHITECTURE.md`](ARCHITECTURE.md) for wire layouts, instruction formats, and build details.
