# IncentivesModule Formal Audit Guide

This audit guide documents the formally verified guarantees for **`Percolator.IncentivesModule`** -- the epoch-based
SPL reward-minting and governance-parameterized emissions companion program -- stated directly over the **real compiled
`Percolator.IncentivesModule.dispatch`** and **`Percolator.IncentivesModule.entrypoint`** (certified sBPF ELF:
`38680` bytes, SHA-256 `4fc407a4b1f345e4b75f1a47e54785d0bbde15d1c88465f23157016cbc02b8e5`).

- **Audit Statements (READ THIS -- 897L < 932L Impl, zero proof/verify/core imports):**
  [`Percolator/Incentives/Audit/Incentives.lean`](Audit/Incentives.lean) (`IncentivesAllPromises`)
- **Executable ABI Suite (24 real-entrypoint `#guard`s, all opcodes `0..8` + rejects):**
  [`Percolator/Incentives/Abi/Incentives.lean`](Abi/Incentives.lean)
- **Kernel-Checked Proofs (machine-verified, strictly `[propext, Classical.choice, Quot.sound]`):**
  - [`IncentivesHelpers.lean`](Proofs/IncentivesHelpers.lean) -- shared dispatch/frame kit
  - [`IncentivesPdaBind.lean`](Proofs/IncentivesPdaBind.lean) -- canonical SHA-256 PDA & identity-field bridges
  - [`IncentivesAdmin.lean`](Proofs/IncentivesAdmin.lean) -- Ops `0, 1, 4` + Unknown
  - [`IncentivesClose.lean`](Proofs/IncentivesClose.lean) -- Ops `6, 7, 8` (drain, alias, veto)
  - [`IncentivesLiveCap.lean`](Proofs/IncentivesLiveCap.lean) -- live-chain `GlobalIssuanceCap` + 2-target `*NV`
  - [`IncentivesAdminArmsNV.lean`](Proofs/IncentivesAdminArmsNV.lean) -- Op 4 Kind-1 + Op 8 Kind-0/1 `*NV`s
  - [`IncentivesAdminNV.lean`](Proofs/IncentivesAdminNV.lean) -- Half 1 `*NV`s + `incentives_admin_complete`
  - [`IncentivesOp5SysCpi.lean`](Proofs/IncentivesOp5SysCpi.lean) -- System Allocate/Assign CPI kit
  - [`IncentivesOp5Custody.lean`](Proofs/IncentivesOp5Custody.lean) -- Op `5` custody, signer, frame
  - [`IncentivesClaim.lean`](Proofs/IncentivesClaim.lean) -- Ops `2, 5` universal proofs
  - [`IncentivesClaimOp3.lean`](Proofs/IncentivesClaimOp3.lean) -- Op `3` SPL MintTo CPI
  - [`IncentivesClaimFwdPrefix.lean`](Proofs/IncentivesClaimFwdPrefix.lean) -- Op `3` pre-CPI forward walk
  - [`IncentivesClaimFwd.lean`](Proofs/IncentivesClaimFwd.lean) -- `Op3ClaimEpochForward` + `*NV`
  - [`IncentivesCpiFwdHelpers.lean`](Proofs/IncentivesCpiFwdHelpers.lean) -- CPI forward kit
  - [`IncentivesOp2NV.lean`](Proofs/IncentivesOp2NV.lean) -- Op `2` `*NV` witness
  - [`IncentivesOp3NV.lean`](Proofs/IncentivesOp3NV.lean) -- Op `3` SPL MintTo `*NV` witness
  - [`IncentivesOp5Alloc.lean`](Proofs/IncentivesOp5Alloc.lean) -- Op `5` PDA prefix unpack
  - [`IncentivesOp5Step0.lean`](Proofs/IncentivesOp5Step0.lean) -- Op `5` System Transfer CPI
  - [`IncentivesOp5Step1.lean`](Proofs/IncentivesOp5Step1.lean) -- Op `5` System Allocate CPI
  - [`IncentivesOp5NV.lean`](Proofs/IncentivesOp5NV.lean) -- Op `5` funded Transfer+Assign `*NV`
  - [`IncentivesClaimNV.lean`](Proofs/IncentivesClaimNV.lean) -- Half 2 `*NV` aggregator
  - [`IncentivesEpochInvOps.lean`](Proofs/IncentivesEpochInvOps.lean) -- `EpochCapSumInv` math + Op 0 (both paths)
  - [`IncentivesEpochInvStepOps.lean`](Proofs/IncentivesEpochInvStepOps.lean) -- `EpochCapSumInv` Ops `1, 2, 3`
  - [`IncentivesEpochInvOp4.lean`](Proofs/IncentivesEpochInvOp4.lean) -- `EpochCapSumInv` Ops `4, 5`
  - [`IncentivesEpochInvOp68.lean`](Proofs/IncentivesEpochInvOp68.lean) -- `EpochCapSumInv` Ops `6, 7, 8`
  - [`IncentivesEpochInvSteps.lean`](Proofs/IncentivesEpochInvSteps.lean) -- `EpochCapSumInv` Op 1 & Op 4 steps
  - [`IncentivesEpochInv.lean`](Proofs/IncentivesEpochInv.lean) -- inductive `EpochCapSumInv` over Ops `0..8`
  - [`IncentivesScoreLedger.lean`](Proofs/IncentivesScoreLedger.lean) -- inductive `PoolScoreLedger` + zero-cap Op 3 fwd
  - [`Incentives.lean`](Proofs/Incentives.lean) -- master `incentives_all_complete` + audit

---

## Reading Lean as a Rust Engineer (90-Second Primer)

Only [`Audit/Incentives.lean`](Audit/Incentives.lean) and [`IncentivesModule.lean`](../IncentivesModule.lean) require
human review. Lean's small kernel verifies every file in `Proofs/` under standard axioms only (`0` `sorry`, `0` `admit`,
`0` `native_decide`):

| Lean syntax | Rust mental model |
|---|---|
| `def MyPromise : Prop := ...` | Formal specification type (compile-time invariant claim). |
| `theorem p : MyPromise := ...` | Kernel-checked proof that `MyPromise` holds for all quantified inputs. |
| `incOk c pid ms sg ix = true → P` | **Backward guarantee:** whenever `dispatch` returns `Ok(())`, `P` holds. |
| `Bad → incRejects c pid ms sg ix` | **Forward reject:** whenever `Bad` holds, `dispatch` errors & leaves `c` intact. |
| `incDispatchWith ... cpiH` | Real `dispatch` parameterized over **any** CPI handler `cpiH`. |
| `*NV` (`Op*NV`) | Concrete proved integration test (`∃ c ..., ...`) ruling out vacuous `False → P`. |

Reproduce locally:
```bash
lake build --wfail \
  Percolator.Incentives.Audit.Incentives \
  Percolator.Incentives.Abi.Incentives \
  Percolator.Incentives.Proofs.Incentives
```

---

## Lifecycle User Stories (From Genesis)

1. **Bootstrap (`Op 0 InitWithGenesisTargets`):** Deployer signs a fresh `IncentiveConfig` account (`cfg.key ∈ sg`),
   pins classic SPL `mint` (whose mint authority is PDA `["incm", cfg.key]` and freeze authority is `None`),
   `govProgram`, `govRealm`, and birth schedule (`initEpochMint`, `rampStep`, `terminalEpochMint`, `epochLenSlots ≥ 2`,
   `activationDelayEpochs ≥ 1`, `maxTargets`), with `weightReserve = 0` at `ix.size = 113` (or genesis targets).
2. **PDA Rent Allocation (`Op 5 AllocRecord`):** Any payer funds and initializes a canonical PDA (`EpochPool`,
   `ReceiptCheckpoint`, `AppliedProposal`, or `IncentiveTarget` for `kind ∈ {0, 1, 2, 3}`) via System-program CPIs
   only: `Transfer` (when `lamports > 0`, requiring `payer.key ∈ sg`), `Allocate`, and `Assign` to `pid`.
3. **Epoch Pool Opening (`Op 1 InitEpochPool`):** During epoch `e = (c.slot - genesisSlot) / epochLenSlots`, anyone
   snapshots `epochMintCap := floor(floor(base * bps / 10_000) * w / 10_000)` with `w ≤ tgtBound` and `totalMinted = 0`.
4. **LP Receipt Scoring (`Op 2 SubmitReceipt`):** Before `claimOpenSlot = epochEnd + epochLenSlots / 2`, a receipt
   owner signs to score `delta = floor(activeShares(shares, pendingShares) * uncountedSlots / epochLenSlots)` into
   `ReceiptCheckpoint.epochScore` and `EpochPool.totalScore`, advancing `lastCountedSlot` strictly past credited slots.
5. **Reward Minting (`Op 3 ClaimEpoch`):** Once `c.slot ≥ claimOpenSlot`, the receipt owner signs to mint
   `payout = floor(epochScore * epochMintCap / totalScore)` SPL tokens to `destTok` via PDA-signed SPL `MintTo` CPI,
   setting `hasClaimed = 1` and preserving `totalMinted + payout ≤ epochMintCap ≤ terminalEpochMint`.
6. **Governance Timelock & Veto (`Op 4 ApplyGovProposal`, `Op 8 VetoPendingActivation`):** A passed governance proposal
   (`applied = 0`, before `applyDeadline`) stamps `applied = 1`, sets `pending = p0.newValue` at exact
   `activateEpoch = cur + activationDelayEpochs`, and conserves `cfg.weightReserve ≤ 10_000`. Before activation, a
   vetoed proposal (`passed = 2`) cancels the pending change back to `0` and releases its `weightReserve`.
7. **Rent Reclamation (`Op 6 CloseReceiptCheckpoint`, `Op 7 CloseAppliedProposal`):** Owner closes a claimed/forfeited
   checkpoint (or anyone closes an `AppliedProposal` at/past `applyDeadline`), crediting all lamports to distinct `dest`
   and reaping the closed account (`accts' k = none`). Self-drain aliasing (`target == dest`) is rejected.

---

## The Three External Risks

1. **Price Risk:** Emissions are denominated in fixed token units (`terminalEpochMint`, `epochMintCap`) rather than USD
   value. Market price swings of the minted reward token or underlying collateral affect real APR outside program math.
2. **Keeper Risk:** Opening pools (`Op 1`), submitting receipts before `claimOpenSlot` (`Op 2`), claiming rewards
   (`Op 3`), applying/vetoing governance proposals (`Ops 4, 8`), and reclaiming rent (`Op 7`) rely on LPs or keepers
   submitting transactions within the relevant slot windows.
3. **Counterparty Risk:** `IncentivesModule` trusts pinned `govProgram`/`govRealm` proposal flags, per-target
   `receiptProgram` account fields (`shares`, `pendingShares`, `startSlot`, `reqSlot`), and the SPL `mint`. Even if
   external governance schedules max weights or cuts weights in later epochs or a receipt program inflates shares,
   **`EpochCapSumInv`** proves inductively over real `Percolator.IncentivesModule.dispatch` from Genesis (`Op 0`, both
   `ix.size = 113` and multi-target `ix.size > 113`, for `pid ≠ systemProgId` with no pre-existing targets or pools of
   `cfg`), across monotonic slot advances (`c.slot ≤ slot'`) and ALL dispatch opcodes `0..8` plus unknown/empty
   opcodes, that `EpochCapState c pid cfgKey epoch targets pools` is preserved (monotonically extending `pools`) and
   unconditionally implies `Σ p.epochMintCap ≤ base ≤ cfg.terminalEpochMint` and
   `Σ p.totalMinted ≤ base ≤ cfg.terminalEpochMint` — even after folded weight cuts in subsequent epochs (`cur > epoch`)
   because pool caps are immutable once opened by `Op 1`. Complementarily, **`GlobalIssuanceCap`** proves the direct
   live-chain snapshot bound for any `(c, pid, cfgKey, epoch, pools)` (`cfg` and distinct pairs `(tp.1, tp.2) ∈ pools`
   with `(pools.map Prod.fst).Nodup`, live on `c`, owned by `pid`, at canonical `["inct", cfgKey, t.targetKey]` /
   `["incp", tp.1, epoch]` PDAs, with `t.cfg = cfgKey`, `p.cfg = cfgKey`, `p.epoch = epoch`, `p.target = tp.1`,
   `p.epochMintCap ≤ base * tgtBound t / 10_000`, `p.totalMinted ≤ p.epochMintCap`, and
   `Σ tgtBound ≤ cfg.weightReserve ≤ BPS_DEN`) giving `Σ p.epochMintCap ≤ base ≤ cfg.terminalEpochMint`,
   `Σ p.totalMinted ≤ base ≤ cfg.terminalEpochMint`, and whenever `bps ≤ BPS_DEN` (`10_000`) and
   `p.epochMintCap ≤ budget * effW / 10_000`, the tighter bound `budget := base * bps / 10_000 ≤ base` (paired with live
   2-target PDA witness `GlobalIssuanceCapNV`). `Op 3` enforces single-claim per checkpoint; standalone
   `Op3ClaimEpochForward` proves forward liveness given SPL/overflow/remaining-cap premises
   (`totalMinted + payout ≤ epochMintCap`, `payout < 2^64`), while **`PoolScoreLedger`** proves inductively from
   `Op 1` (`chks = []`, under the explicit Op 1 init premises `pid ≠ systemProgId`, no pre-existing matching epoch
   pool, and no pre-existing matching unclaimed checkpoint) across monotonic slot advances and ALL ops `0..8` +
   unknown/empty that
   `totalMinted * totalScore + (∑ k.epochScore) * epochMintCap ≤ totalScore * epochMintCap`, discharging the
   remaining-cap (and `payout < 2^64`) premises automatically in **`Op3ClaimEpochForwardFromLedger`**.

---

## Formally Verified Promises (`Audit/Incentives.lean`, `incentives_all_complete`)

Every live opcode `0..8`, Op 3 forward claim liveness (standalone + ledger-discharged), live-chain `GlobalIssuanceCap`,
inductive `EpochCapSumInv` and `PoolScoreLedger`, and unknown/empty opcodes have universal promises (15 total) paired
with 16 concrete `*NV` witnesses (including Op 4 Kind-0/1/2, Op 8 Kind-0/1/2, and Op 3 forward `*NV`s, with
`isCanonicalIncPda` verified by `tryFindPda`):

| # | Op | Promise | NV | Proved Guarantee Over Real `IncentivesModule.dispatch` |
|---|---|---|---|---|
| 1 | Op 0 | `Op0InitIncentives` | `*NV` | Bwd: signer, `["incm",cfg]` PDA mint auth, `reserve=0`, frame. Fwd reject. |
| 2 | Op 1 | `Op1InitEpochPool` | `*NV` | Bwd: `t0.cfg`, `["incp"]` PDA, `p'.cfg/ep/tgt`, `cap≤base*bnd/1e4`. Fwd. |
| 3 | Op 2 | `Op2SubmitReceipt` | `*NV` | Bwd: `t0/p0` cfg/tgt, `["inct"]/["incc"]`, `k'.cfg/rcpt/owner`, `delta`. |
| 4 | Op 3 | `Op3ClaimEpoch` | `*NV` | Bwd: `owner=pid`, `["incm"]` PDA (if `∉sg`), SPL custody, frame. Fwd rej. |
| 5 | Op 3 | `Op3ClaimEpochForward` | `*NV` | Fwd: settled valid claim (SPL/overflow/cap premises) mints `payout`. |
| 6 | Op 3 | `Op3ClaimEpochForwardFromLedger` | -- | Fwd: discharges cap & `payout<2^64` via `PoolScoreState`. |
| 7 | Op 4 | `Op4ApplyGovProposal` | `3*NV` | Bwd: `owner=pid`, `["inca"]`, K0 `["inct"]`/fields, K1 `t0.cfg`, res. |
| 8 | Op 5 | `Op5AllocRecord` | `*NV` | `∀cpiH` System CPI + reject. `defaultCpiHandler`: signer, lamports, frame. |
| 9 | Op 6 | `Op6CloseReceiptCheckpoint` | `*NV` | Bwd: drain+reap+frame. Fwd: unsigned/early + `AgaveTxBounds` alias. |
| 10 | Op 7 | `Op7CloseAppliedProposal` | `*NV` | Bwd: drain+reap+frame. Fwd: early/mismatch + `AgaveTxBounds` alias. |
| 11 | Op 8 | `Op8VetoPendingActivation` | `3*NV` | Bwd: `owner=pid`, K0 `["inct"]`, K1 `t0.cfg`, reserve. Fwd reject. |
| 12 | All | `GlobalIssuanceCap` | `*NV` | Live-chain `(c,pid,cfg,ep,pools)`: `≤base≤term` + snapshot `≤budget`. |
| 13 | All | `EpochCapSumInv` | -- | Inductive Op 0 (both paths) + slot + ALL ops `0..8`: `Σ cap,minted≤base`. |
| 14 | All | `PoolScoreLedger` | -- | Inductive Op 1 + slot + ALL ops `0..8`: `M*S + U*C ≤ S*C` (`M+pay≤C`). |
| 15 | `≥9,∅` | `UnknownOpcodeRejects` | `*NV` | Fwd (`AgaveTxBounds`): empty `ix` or `op ≥ 9` rejects unchanged. |

---

## Executable Real-Entrypoint ABI Suite (`Abi/Incentives.lean`)

24 `#guard` tests run the real compiled `Percolator.IncentivesModule.entrypoint` with `defaultCpiHandler` and real
SHA-256/Ed25519 off-curve PDAs (`incAuthKey` bump 254, target/pool/chk/applied bump 255):
- Op 0 (2), Op 1 (3), Op 2 (2), Op 3 (2, real SPL `MintTo` CPI), Op 4 (2), Op 5 (3, funded Transfer+Allocate+Assign
  `1_000_000` lamports + unsigned + bad-kind), Op 6 (3 incl. alias), Op 7 (3 incl. early & alias), Op 8 (2), Op 9/∅ (2).

---

## Honest Trust Assumptions & Scope Boundaries

1. **Backward vs Forward Scope:** Most positive state transitions are **backward** (`incOk → post`), proving that every
   succeeding execution satisfies all safety, custody, conservation, and frame invariants. **`Op3ClaimEpochForward`**
   additionally proves **forward liveness** for valid settled claims (given SPL/overflow/remaining-cap premises, paired
   with `Op3ClaimEpochForwardNV`), and **`Op3ClaimEpochForwardFromLedger`** discharges the remaining-cap (and
   `payout < 2^64`) premises via inductive **`PoolScoreLedger`**. Explicit negative clauses (unsigned, wrong epoch,
   expired, replay, bad kind, alias, unknown op) are **forward** (`Bad → incRejects`), and 16 paired `*NV` concrete
   witnesses rule out vacuous `False → P` on every opcode.
2. **Op 3 PDA Mint Authority (`incAuth.key ∉ sg`):** `Op3ClaimEpoch` proves `incAuth` equals the off-curve SHA-256 PDA
   `["incm", cfg, pdaBump]` under `incAuth.key ∉ sg` (if `incAuth` were already a top-level tx signer, SPL `MintTo`
   would accept without PDA-seed verification). At Genesis (`Op 0`), `Op0InitIncentives` pins `splMintAuth` to an
   off-curve Ed25519 PDA (`Ed25519.isOffCurveBytes = true`), which Solana's signature verifier guarantees can never
   appear in `sg`.
3. **`ClockSysvar`:** Agave's Clock sysvar faithfully reports `c.slot`.
4. **Classic SPL Token v1 & System Program (`defaultCpiHandler`):** Op 3 SPL custody/liveness and Op 5
   Transfer/Allocate/Assign custody & frame hold under `defaultCpiHandler`. Op 3 pre-CPI rejections and Op 5
   System-only CPI targets hold universally for **every** `cpiH : VerifyCpiHandler`.
5. **Account Distinctness & Liveness (`LocalTxSetup`, `IncLive`, `AgaveTxBounds`):** Positive ops, `EpochCapSumInv`,
   and `PoolScoreLedger` assume distinct account keys (`LocalTxSetup`) and `IncLive c ms` (every existing writable
   account in `ms` has non-zero lamports: `c.accts k = some a → a.lamports ≠ 0`, matching Solana's runtime reaping of
   zero-lamport accounts). Alias-reject (`Op 6`, `Op 7`) and `UnknownOpcodeRejects` use weaker `AgaveTxBounds`
   (allowing duplicate keys).
6. **Op 0 Genesis-Target Loop:** `Op0InitIncentives` covers the `ix.size = 113` (`weightReserve = 0`) base path, while
   `EpochCapSumInv` proves genesis preservation across **both** `ix.size = 113` and multi-target `ix.size > 113`.
7. **Compiler & Runtime TCB:** Lean-to-sBPF lowering, Agave runtime syscalls, and consensus lie outside `LeanSVM`.
