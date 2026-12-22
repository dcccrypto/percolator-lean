# Percolator GovernanceModule Formal Audit Guide (`governance_module.so`)

This audit guide documents the formally verified promises for **`Percolator.GovernanceModule`** — the standalone, non-custodial, coin-weighted `50% + 1` voting & veto program (`governance_module.so`) — stated directly over the **real compiled `Percolator.GovernanceModule.dispatch`** and **`#128` declarative DSL handlers** (`LeanSVM.Svm.Decl`) with **ZERO transitive imports of `Percolator.Core` or `Percolator.Verify`**.

- **Declarative Implementation (`Impl/`, human-audited):**
  - [`Percolator/Governance/Impl/Layout.lean`](Impl/Layout.lean) — Constants, `GErr` error codes, typed `svm_struct` layouts (`GovRealm`, `VoteEscrow`, `GovProposal`, `VoteRecord`), and pure majority arithmetic (`strictMajority`, `strictVetoMajority`, `finalizeEndSlot`).
  - [`Percolator/Governance/Impl/Handlers.lean`](Impl/Handlers.lean) — `#128` DSL handlers (`finalizeProposalHandler : VerifiedHandlerEv`, `vetoProposalHandler : VerifiedHandlerNEv 2`, both `DeclEvent.silent` / 0 CU), `DslLedger.LedgerSpec` escrow liability model (`escrowLedger`), 1-line cross-program read-only consumer contracts (`ProposalPassedContract`, `ProposalVetoedContract`), and canonical meta/ix builders.
  - [`Percolator/GovernanceModule.lean`](../GovernanceModule.lean) — Deployed program dispatcher wiring Op 5 (`FinalizeProposal`) and Op 10 (`VetoProposal`) directly via `dsl_entry` (true `handler = model`, zero dead shadow handlers) alongside the remaining 9 handlers.
- **Audit Statements (`Audit/`, human-audited — `Audit/ < Impl/`):**
  - [`Percolator/Governance/Audit/Governance.lean`](Audit/Governance.lean) — 8 universal protocol promises + 8 paired 1-to-1 concrete outer-existential (`∃`) `*NV` witnesses bundled in `@[irreducible] def AllPromises`, stated over `AgaveTxBounds`, `DslLedger.LedgerSpec`, and real `GovernanceModule.dispatch`.
- **Executable Real-Entrypoint ABI Suite (`Abi/`, 26 `#guard`s):**
  - [`Percolator/Governance/Abi/Governance.lean`](Abi/Governance.lean) — Fast `WitnessKit` fixtures (including real off-curve SHA-256/Ed25519 escrow authority PDA `abiEscAuthKey`, bump `255`) executing real `Percolator.GovernanceModule.entrypoint` across Op 0, Op 1, Op 2, Op 5, Op 10, and unknown/empty opcodes.
- **Kernel-Checked Proofs (`Proofs/`, machine-verified, no human read needed — all 15 leaves `<= 1,100L`):**
  - [`Percolator/Governance/Proofs/Helpers.lean`](Proofs/Helpers.lean) & [`GovernanceHelpers.lean`](Proofs/GovernanceHelpers.lean) — Exact `dsl_entry` identities, byte-level `patchPassedWord0`/`splAmount` bridge, `derivePda_ok`, `commit_slot_frame`, and `commit_spl_slot_facts`.
  - [`Percolator/Governance/Proofs/Governance.lean`](Proofs/Governance.lean) — Exact `↔` proofs for Op 5 (`FinalizeProposalIff`) and Op 10 (`VetoProposalIff`), unknown/empty opcode rejection, and Op 2 rejection (including `escrow.owner ≠ signer`, with exact `GErr.notOwner = 711` verified in `Abi/Governance.lean:239`).
  - [`Percolator/Governance/Proofs/GovernanceUnlockFwd.lean`](Proofs/GovernanceUnlockFwd.lean) — `∀` forward Op 2 (`UnlockVoteCoinsForward`) exit liveness over real `GovernanceModule.dispatch` + SPL `TransferChecked` PDA CPI.
  - [`Percolator/Governance/Proofs/GovernanceLockPrefix.lean`](Proofs/GovernanceLockPrefix.lean) & [`GovernanceLock.lean`](Proofs/GovernanceLock.lean) — Op 1 (`LockVoteCoinsExactCredit`) voter auth, exact escrow credit, and SPL `voterTok → vault` transfer.
  - [`Percolator/Governance/Proofs/GovernanceUnlockRev.lean`](Proofs/GovernanceUnlockRev.lean), [`GovernanceOpsInitCreate.lean`](Proofs/GovernanceOpsInitCreate.lean), [`GovernanceOp4CastVote.lean`](Proofs/GovernanceOp4CastVote.lean), [`GovernanceOp6Alloc.lean`](Proofs/GovernanceOp6Alloc.lean), & [`GovernanceOpsClose.lean`](Proofs/GovernanceOpsClose.lean) — Exact reverse step-fact leaves for all remaining opcodes (Ops 0, 2, 3, 4, 6, 7, 8, 9).
  - [`Percolator/Governance/Proofs/GovernanceEscrowBytes.lean`](Proofs/GovernanceEscrowBytes.lean) & [`GovernanceEscrowLedger.lean`](Proofs/GovernanceEscrowLedger.lean) — Full-op (0–10 + unknown) assembly proving `EscrowBytesOnlyOwnerOrVoteLock` and `EscrowGenesisAndPreservation`.
  - [`Percolator/Governance/Proofs/GovernanceKernelWitnesses.lean`](Proofs/GovernanceKernelWitnesses.lean) & [`GovernanceNV.lean`](Proofs/GovernanceNV.lean) — Paired 1-to-1 concrete `*NV` witnesses + master theorem `audit_complete : Percolator.Governance.Audit.AllPromises` + namespace hygiene & `#print axioms` checks.

---

## Impl Checklist (All 11 Opcodes of `GovernanceModule`)

Physical program-ID isolation: `GovernanceModule` holds **ZERO mint authority** and **ZERO treasury custody**. Its only SPL Token CPI is `TransferChecked` between a voter and the realm's single pinned `escrowVault` (mint has `freeze_authority == None`). Consumers such as `IncentivesModule` read finalized `GovProposal` accounts read-only via `ProposalPassedContract` / `ProposalVetoedContract` and never call into `GovernanceModule` or `Percolator.Core`.

| Op | Instruction | Implementation Style | CPIs | Status |
|---|---|---|---|---|
| 0 | `InitGovRealm` | Direct `SolanaM` (uses `derivePda`) | None | Genesis solvency (`EscrowGenesisAndPreservation.1`) proved: birth-freezes mint (no freeze auth), single `escrowVault`, `votingPeriodSlots > 0`, canonical bump |
| 1 | `LockVoteCoins` | Direct `SolanaM` (uses `derivePda`) | SPL `TransferChecked` (voter-signed) | Exact-credit + exact SPL transfer (`LockVoteCoinsExactCredit`) & solvency preservation proved |
| 2 | `UnlockVoteCoins` | Direct `SolanaM` | SPL `TransferChecked` (PDA-signed `["govv", realm, bump]`) | `∀` forward exit liveness (`UnlockVoteCoinsForward`), unsigned/wrong-owner/locked/zero/overdraw rejection (`UnlockVoteCoinsRejectsUnsignedOrLocked`), & solvency preservation proved |
| 3 | `CreateProposal` | Direct `SolanaM` | None | Snapshots live mint supply (`> 0`), increments `nextProposalId`, opens `[slot, slot + period)`; escrow immutability & solvency preservation proved |
| 4 | `CastVote` | Direct `SolanaM` (uses `checkPdaKey`) | None | Canonical `VoteRecord` PDA `["govr", prop, voter]`; preserves `magic`, `realm`, `owner`, `amount` with monotonic `e0.unlockSlot ≤ e'.unlockSlot`, and preserves escrow solvency |
| 5 | `FinalizeProposal` | **`#128` DSL `VerifiedHandlerEv` + `dsl_entry` (`DeclEvent.silent`)** | None | **100% `handler = model`:** exact `↔` spec (`FinalizeProposalIff`), strict majority `2 * yes > max(snapshot, live)` within `slot < endSlot + period`, sets `passed := 1` |
| 6 | `AllocVoteRecord` | Direct `SolanaM` (uses `derivePda`) | System Program only | Permissionless canonical `VoteRecord` allocation; escrow immutability & solvency preservation proved |
| 7 | `CloseVoteEscrow` | Direct `SolanaM` | None | Owner-signed rent reclaim of empty (`amount == 0`) & unlocked escrow (`DEAD_MAGIC` tombstone); escrow exclusivity & solvency preservation proved |
| 8 | `CloseVoteRecord` | Direct `SolanaM` (uses `checkPdaKey`) | None | Voter-signed rent reclaim after proposal voting closes (`DEAD_MAGIC` tombstone); escrow immutability & solvency preservation proved |
| 9 | `CloseProposal` | Direct `SolanaM` | None | Permissionless rent reclaim of non-passing or veto proposal after finalization window (`DEAD_MAGIC` tombstone); escrow immutability & solvency preservation proved |
| 10 | `VetoProposal` | **`#128` DSL `VerifiedHandlerNEv 2` + `dsl_entry` (`DeclEvent.silent`)** | None | **100% `handler = model`:** exact `↔` spec (`VetoProposalIff`), atomic 2-target flip (`vetoProp.passed := 1`, `origProp.passed := 2`) |
| `≥ 11` / empty | Unknown / empty ix | `GovernanceModule.dispatch` | None | Universally proved to abort with `GErr.badOp` / `Err.invalidInstructionData` and zero account mutation |

---

## Audited Promises & Paired 1-to-1 Non-Vacuity Witnesses (`AllPromises`)

Master theorem: `Percolator.Governance.Proofs.audit_complete : Percolator.Governance.Audit.AllPromises`.

| # | Scope | Universal Promise (`Audit/Governance.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 1 | Op 5 `FinalizeProposal` | `FinalizeProposalIff` | `FinalizeProposalIffNV` | Under `GovTxBounds`, exact `↔` characterization of Op 5 acceptance (`govOk = true ↔` writable, owner/size/magic, `p0.realm = realm`, `r0.mint = mint`, `actionKind ≠ 3`, `passed = 0`, `slot < endSlot + period < 2^64`, `max(snapshot, live) < 2 * yes`), zero mutation on reject, and (when `pA.lamports ≠ 0`) committed `ProposalPassedContract` transition (`passed := 1`) + frame on pass. |
| 2 | Op 10 `VetoProposal` | `VetoProposalIff` | `VetoProposalIffNV` | Under `GovTxBounds`, exact `↔` characterization of Op 10 acceptance (`govOk = true ↔` both writable, owner/size/magic, `vpKind = 3`, `opKind ≠ 3`, `vp.targetKey = origProp`, `vp.passed = 0`, `op.passed = 1`, `slot < vetoEndSlot + period < 2^64`, `strictVetoMajority`), zero mutation on reject, and (when both proposals have `lamports ≠ 0`) committed atomic 2-target flip + frame on pass. |
| 3 | Dispatch | `GovernanceRejectsUnknownOpcode` | `GovernanceRejectsUnknownOpcodeNV` | Empty instruction data (`ix.size = 0`) and every opcode `≥ 11` reject with zero account mutation. |
| 4 | All Ops 0–10 + unknown | `EscrowBytesOnlyOwnerOrVoteLock` | `EscrowBytesOnlyOwnerOrVoteLockNV` | Across ALL GovernanceModule opcodes (0–10 + unknown), a live `VoteEscrow`'s bytes never change unless its owner signed (`e0.owner ∈ sg`) via `Lock` (Op 1), `Unlock` (Op 2), `Close` (Op 7, empty & unlocked), or `CastVote` (Op 4, preserving `magic`, `realm`, `owner`, and `amount` with monotonic `e0.unlockSlot ≤ e'.unlockSlot`). |
| 5 | Genesis + All Ops 0–10 | `EscrowGenesisAndPreservation` | `EscrowGenesisAndPreservationNV` | (1) Genesis: under `GovTxBounds`, passing Op 0 (`InitGovRealm`) with funded realm & vault (`lamports ≠ 0`), non-native vault (`splIsNative = 0`), and zero initial escrow contributions (`∀ k, escrowContrib ... = 0`) establishes `RealmEscrowSolvent`. (2) Preservation: EVERY GovernanceModule op (0–10 + unknown) under `GovTxBounds`, `escAuth ∉ sg`, and `NoEscrowPdaCollision` (no distinct `GovRealm`-shaped account in `ms` with matching owner, size, and `GOV_REALM_MAGIC` colliding on `escAuth`) preserves `RealmEscrowSolvent` (`SPL(realm.escrowVault) ≥ Σ live escrow.amount`). Witness directly instantiates both `.1` (Genesis) and `.2` (Preservation). |
| 6 | Op 2 `UnlockVoteCoins` | `UnlockVoteCoinsRejectsUnsignedOrLocked` | `UnlockVoteCoinsRejectsUnsignedOrLockedNV` | Universally proves Op 2 rejection (`govOk = false`) and zero-mutation rollback (`accts' = c.accts`) whenever `owner ∉ sg`, `e0.owner ≠ owner`, `amount = 0`, `c.slot < escrow.unlockSlot`, or `escrow.amount < amount` (exact error code `GErr.notOwner = 711` is verified by the executable ABI `#guard` in [`Abi/Governance.lean:239`](Abi/Governance.lean#L239)). Witness proves unsigned rejection, wrong-owner rejection, and signed real-PDA acceptance on the same fixture. |
| 7 | Op 2 `UnlockVoteCoins` | `UnlockVoteCoinsForward` | `UnlockVoteCoinsForwardNV` | `∀` forward exit liveness: under canonical `LocalTxSetup` (implies `GovTxBounds`), valid realm/escrow/SPL records, owner signature, `0 < amount ≤ escrow.amount`, `unlockSlot ≤ c.slot`, funded escrow/vault/`ownerTok` (`lamports ≠ 0`), `SplTransferFacts` (sufficient vault balance & destination capacity `dst + amt < 2^64`), and valid off-curve PDA (`ConcreteIsOffCurvePda escAuth` / `isOffCurveEd25519`), Op 2 succeeds (`govOk = true`), decrements `escrow.amount` by exact `amount`, transfers exact `amount` `realm.escrowVault → ownerTok`, and frames all other live accounts. |
| 8 | Op 1 `LockVoteCoins` | `LockVoteCoinsExactCredit` | `LockVoteCoinsExactCreditNV` | Under `GovTxBounds` and `LiveKeys c [escrow, voterTok, vault]`, passing Op 1 enforces voter auth, fresh-escrow signature / existing-escrow owner+realm match, credits `escrow.amount` (when `escrow.lamports ≠ 0`) and `vault` (when `vault.lamports ≠ 0`) by exact `amount`, unconditionally commits debited `voterTok` balance when live & non-native (`lamports ≠ 0 ∧ splIsNative = 0`, and otherwise conditioned on post-tx survival), and frames all other live accounts. |

---

## Certified Binary, LiteSVM & Axiom Verification Summary

- **Certified sBPF v3 Binary (`build/governance_module.so`):**
  - Size: `26,704` bytes (`.text`: `26,368` B, `.rodata`: `0` B, `3,296` instructions, `0` heap bytes)
  - Strict compiler certification: `validateLowerProgramABICursorScratch = true`, `certifyLoweredProg = true`, `validateOptProgram = true` (`143` verified pass steps), `validateProgramRefinement = true` (`0` unverified peephole rewrites)
  - SHA-256: `327b50f73c69a07915da6420dbb399753774677516a86f3610822cae88804cae` (pinned in `Percolator/Verify/TypedCertifiedGovernanceModule.lean`)
- **LiteSVM Integration Tests (`svm-runner`):**
  - `boring_79_governance_veto_pending_activation` — **PASS** against the exact certified `governance_module.so` (`327b50f7...`) + `incentives_module.so` (`4fc407a4...`) pair.
  - `boring_86_incentives_submit_watermark_protection` — **PASS** against the exact certified pair.
- **Executable Real-Entrypoint ABI Suite (`Percolator/Governance/Abi/Governance.lean`):**
  - `26` `#guard` assertions covering Op 0 Genesis (3), Op 5 (4), Op 10 (3), Op 2 with real off-curve SHA-256/Ed25519 PDA SPL `TransferChecked` (6, incl. wrong-owner err 711), Op 1 exact-credit & SPL transfer (4), unknown/empty dispatch (2), and concrete post-state mutations on `GovProposal.passed` and SPL vault/destination balances (4).
- **Axiom & Hygiene Audit (`#print axioms` + `LeanSVM.Verify.Hygiene.auditNamespace`):**
  - `Percolator.Governance.Proofs.audit_complete` depends strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `bv_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).
  - Zero transitive imports of `Percolator.Core` or `Percolator.Verify` anywhere under `Percolator/Governance/`.

---

## Audit Surface LOC Summary

| Layer | Files | Total Lines | Code LOC | Role |
|---|---|---|---|---|
| `Impl/` | `Impl/Layout.lean` (105L / 74c), `Impl/Handlers.lean` (254L / 179c) | 359 | 253 | Human-audited `#128` DSL handlers, layouts, `DslLedger` model, consumer contracts |
| `ProgImpl` | `GovernanceModule.lean` | 510 | 393 | Deployed dispatcher (`dsl_entry` for Ops 5 & 10 + 9 remaining handlers) |
| `Audit/` | `Audit/Governance.lean` | 317 | 251 | Human-audited 8 universal promises + 8 paired `*NV` witnesses (**`Audit / Impl = 0.992x`** code LOC, **`Audit / (Impl + ProgImpl) = 0.389x`**) |
| `Abi/` | `Abi/Governance.lean` | 268 | 208 | 26 executable real-entrypoint `#guard` tests |
| `Proofs/` | 15 leaves (`<= 1,100L` each; `Helpers`, `Governance`, `GovernanceHelpers`, `GovernanceUnlockFwd`, `GovernanceLockPrefix`, `GovernanceLock`, `GovernanceUnlockRev`, `GovernanceOpsInitCreate`, `GovernanceOp4CastVote`, `GovernanceOp6Alloc`, `GovernanceOpsClose`, `GovernanceEscrowBytes`, `GovernanceEscrowLedger`, `GovernanceKernelWitnesses`, `GovernanceNV`) | 11,084 | 10,628 | Machine-verified proofs (1,612 audited theorems, no human read required) |

---

## Trusted Base (Named Assumptions)

1. **`AgaveTxBounds` & Account Distinctness (`GovTxBounds`):** Transactions obey Solana serialized-input bounds (`metas.length ≤ 255`, 64-bit address arithmetic) with distinct account keys across `ms`.
2. **`ClockSysvar`:** The Solana Clock sysvar faithfully reports `c.slot`.
3. **Classic SPL Token v1 (`defaultCpiHandler`):** `runGov` / `govOk` model classic SPL Token v1 `TransferChecked` and System program CPIs under `defaultCpiHandler`.
4. **Off-Curve Escrow PDA Collision Resistance (`NoEscrowPdaCollision`):** No distinct live `GovRealm` account in `ms` SHA-256 collides with `realmKey`'s escrow authority PDA `escAuth` under `TAG_GOV_ESCROW`, and `escAuth ∉ sg`.
5. **Compiler & Runtime TCB:** Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`), `lean-svm` certified sBPF v3 lowering (`validateProgramRefinement = true`), and Agave/Solana runtime execution.

---

## Honest Known Gaps & Future Scope

1. **Remaining Opcodes Pending `#128` DSL Migration:** Ops 0, 1, 2, 3, 4, 6, 7, 8, and 9 still execute as direct `SolanaM` bodies in `GovernanceModule.lean` (many require `derivePda`/`checkPdaKey` or duplicate-destination resolution `resolveDrainDest`). Their escrow safety, byte-mutation exclusivity, forward exit liveness (Op 2), exact-credit (Op 1), and full-op Genesis+Preservation solvency are now universally proved in `Audit/Governance.lean` directly over real `GovernanceModule.dispatch`; migrating those remaining handlers to `#128` DSL combinators would further compress proof LOC.
2. **External-Program / Multi-Tx Trace Composition:** `EscrowGenesisAndPreservation` proves Genesis from Op 0 and single-step preservation across EVERY GovernanceModule opcode (0–10 + unknown) on arbitrary real `Chain` states; lifting this into an interleaved `ChainTrace` with arbitrary external Solana programs (using `externalTx_pda_vault_non_debit` for unsolicited SPL donations and Agave foreign-owner non-interference) is clean follow-on work.
3. **Token-2022 Extensions:** `GovernanceModule` pins classic 82-byte mints (`freeze_authority == None`) and 165-byte SPL accounts via `checkTokenProg`; Token-2022 mints with transfer fees or hooks are rejected by design.
