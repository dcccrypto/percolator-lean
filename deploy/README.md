# deploy/: certified-Lean-stack deploy tooling (DRY RUN ONLY)

Everything here prepares, rehearses and verifies a deployment of the certified ELFs. **Nothing in this directory signs or sends to mainnet.** The planner prints commands with placeholders; the verifier is read-only; the only executor (`exec-plan.mjs`) refuses anything but a local validator.

Node >= 20 (ESM `.mjs`), bash, zero npm dependencies. The human procedure is in [RUNBOOK-DEPLOY.md](RUNBOOK-DEPLOY.md).

| file | what it does |
|---|---|
| `release.json` | the single data file: programs, certified sha256 + length, source recipe, planned and recommended authority, `inReleaseSet` |
| `devnet-track.json` | branch `track/devnet-latest` only: same shape for the devnet track (Core `release-src/track-7c96c4eb`, snapshot `core-certified-track.txt`). CI checks it in place of `release.json`, which stays the untouched mainnet manifest. Never merge this branch into the release branch |
| `core-certified-bp1222.txt` | snapshot of `TypedCertifiedIndex.lean` (Core hashes, sizes, entrypoints) at the release pin: `release-src/core-236-1222` = Toly `a653dcf` program code + backport #236/#237 (Core kernel) |
| `check-release.mjs` | refuses a `release.json` that disagrees with the repo hash files (`companions/ci/*-elf-hashes.txt`, `companions/earn-tranche/ci/elf-hashes.txt`, the Core snapshot); rejects non-plain `elf` names and on-curve `squads:` targets. Optional `--stack-manifest`; `--pin-dir` cross-checks the real TypedCertifiedIndex AND requires the pin's git HEAD to be `coreRev` with a clean tree (`--pin-git-only`: only that). CI runs `--pin-dir` in the `launcher` job of `companions.yml` |
| `build-certified.sh [name\|all]` | rebuild with the repo recipe (`--certify`), compare sha256 + length; refuses a PIN_DIR that is not a clean checkout of `coreRev`; an unknown name is exit 2. `--use-built DIR` only compares (WEAKER guarantee, labelled in the output); a Core re-emission is labelled weaker too; `--stage-hints` copies matching ELFs from known local paths |
| `compare-built.mjs` | the hash/length comparison used by the above |
| `plan.mjs` | DRY-RUN planner: sizes, rent, tx counts, fees, deployer balance requirement, ordered commands with placeholders, rollback per step, authority PROPOSAL. Writes `plan.json` + `PLAN.md` |
| `verify-onchain.mjs` | read-only after-deploy verification (bytes, loader, executable, authority), optional second RPC (an independent provider: the same remote host twice is refused; context slots of the two RPCs are compared within one read). Requires `--cluster` unless every RPC is loopback, an authority flag (or `--no-authority-check`, printed as AUTHORITY NOT CHECKED), and at least one program; prints every RPC genesis hash. `--retry-secs` retries only "not visible yet" states: a missing account, or an authority-only difference whose observed authority is exactly `--prior-authority KEY` (the holder being replaced; the plan's step n.6 passes the deployer; without the flag every authority difference is final at once, and so is any third key). Every read is recorded (printed when there is more than one, and written to `--json` under `results[].reads`). After a failing read a PASS needs two consecutive passing reads whose context slots never go backwards per RPC and are newer than every failing read of that RPC: a lagging replica cannot turn a failure into a PASS (it only stretches the wait until the deadline). One RPC can still be wrong on a single read: `--rpc2` is the cover. Any other difference is final |
| `check-cluster.mjs` | read-only pre-flight: genesis hash, loader, SBPFv3 feature active, Rent parameters |
| `make-ids.mjs` | writes `ids.json` (name -> program id) from program keypair files (public keys only) |
| `exec-plan.mjs` | rehearsal executor: runs the plan's exact commands against a LOCAL validator (refuses mainnet/devnet) |
| `rehearsal/` | the local-validator rehearsal script and its logs; devnet read-only evidence |
| `test/` | `node:test` suites and `mutants.sh` |

## release.json schema (`percolator-lean-release/1`)

Top level: `schema`, `coreRev`, `leanSvmRev`, `loader` (BPF upgradeable loader v3), `coreHashSource`, `programs[]`, `retired[]` (devnet-only ids kept for reference, never deployed).

Per program:

| field | meaning |
|---|---|
| `name` | unique `[a-z0-9_]+`; the key used in `ids.json`, `plan.json`, `--only` |
| `role` | `core` (Toly's six programs) or `addon` (our companions) |
| `inReleaseSet` | only programs with `true` are planned, built, verified. Flip it when the RC decision lands |
| `pendingDecision` | optional text; `plan.mjs --final-plan` refuses while it is set |
| `elf` | file name of the certified ELF (what `--use-built DIR` and `<ELF_DIR>` must contain) |
| `sha256`, `len` | certified ELF hash and exact byte length |
| `source` | how it is built: `{kind: "lean-svm", module, entrypoint}` (Core) or `{kind: "companion", build: [script, args...], ciCheck}` (add-ons; `ciCheck` is the full CI script, which also runs claim/axiom checks) |
| `hashFile`, `hashFileEntry` | where the repo records the certified hash; `check-release.mjs` re-reads it |
| `devnetId` | read-only reference: the id on devnet (used by `verify-onchain.mjs --devnet-ids`) |
| `authority` | PLANNED authority: `{policy, timelockHours}`; policy is `burn`, `squads:<vault pubkey>`, `keep:<pubkey>` or `UNSET` (`squads:UNSET` = vault not known yet) |
| `recommendedAuthority` | what a DRAFT plan uses while `authority` is UNSET (a recommendation, not a decision) |
| `maxLenFactor` / `maxLen` | programdata capacity = `max(len, maxLen or ceil(len * factor))`. Default 1.0: no spare room (more room costs rent and leaves a zero tail that the verifier only accepts with `--allow-zero-tail`; a bigger program can still be `solana program extend`ed) |
| `localHints` | known local paths of the ELF, used only by `--stage-hints` (the hash is re-checked) |
| `notes` | free text shown in the proposal table |

The program list, hashes and authority policy are read from this file only; no script hard-codes them. The final release SET is not fixed (RC decision open): edit `inReleaseSet` / `pendingDecision` here.

## Commands

```sh
node --test deploy/test/*.test.mjs                 # all unit + mock-RPC tests; keep the glob: `node --test deploy/test` (a directory) fails on Node 25 with MODULE_NOT_FOUND
node deploy/check-release.mjs [--stack-manifest M] [--pin-dir PIN]
deploy/test/mutants.sh                             # hand mutants of verify / plan / check-release / compare-built / build-certified / common, all must be killed
deploy/build-certified.sh --use-built DIR [--stage-hints]
deploy/build-certified.sh betagate                 # live rebuild (Lean + lean-svm --certify), then compare
node deploy/plan.mjs --cluster mainnet-beta --rent-source offline|rpc [--rpc URL] --sol-usd 150 --priority-fee-microlamports 5000 [--final-plan] [--out DIR]
node deploy/verify-onchain.mjs --rpc URL [--rpc2 URL2] --release deploy/release.json (--program-id-map ids.json | --devnet-ids) \
     (--expect-authority-from plan.json | --expect-authority <pubkey|none> | --no-authority-check) [--only a,b] [--allow-zero-tail] \
     [--cluster mainnet-beta|devnet|localnet (required unless every RPC is loopback)] [--commitment finalized|confirmed] [--max-slot-skew N] [--retry-secs N [--prior-authority KEY]] [--json out.json]
node deploy/check-cluster.mjs --rpc URL --cluster mainnet-beta --elf-dir DIR
deploy/rehearsal/run-rehearsal.sh                  # local validator rehearsal (port 18899), ~5 min
deploy/rehearsal/devnet-readonly.sh                # read-only devnet checks
```

Exit codes: 0 ok, 1 findings / mismatch (the detail is printed), 2 usage or unreadable input / RPC error, 3 (exec-plan only) refused by a safety guard.

## Build and wall time (`build-certified.sh`)

Recipe per program is in `release.json` `source`: Core = `lean-svm build <module> <entrypoint> -o <out> --certify` run inside the pinned tree (`PIN_DIR`, default `~/leanmig/src/percolator-lean-bp1222`, read-only; lean-svm only reads its oleans); add-ons = the repo's `companions/build-*.sh` (`lake build` + `lean-svm --certify`). The build must print `refinement   : CERTIFIED`, then sha256 and length are compared; any mismatch exits 1. `companions/lakefile.toml` resolves the pin as `../src/percolator-lean-a653dcf` relative to `companions/`: in a checkout that is not next to `src/` (a git worktree elsewhere) make `<repo>/src` a symlink to the directory that holds the pin.

Measured 21 Dec 2026 on the shared (loaded) dev machine, `nice -n 10`, warm Lean caches (`rehearsal/live-rebuild.log`): BetaGate 6 s (module `Companions.BetaGate` deleted and recompiled, 3.8 s), oracle_adapter (Core path) 36 s, Launcher 25 s. All three hashes equal the certified ones. A cold full rebuild of all 14 programs (including the 113 KB Core and a cold `lake` cache) was NOT run (hours, disk); the other eleven are checked by `--use-built` against the existing certified build outputs (14 of 14 identical, `--stage-hints`). Do not use `~/leanmig/companions-int/build` as `<ELF_DIR>`: its BufferTranche (`120eca98`) and RiskController (`dddc00ba`) are stale/legacy (`rehearsal/live-rebuild.log`, last block).

## What the planner computes

* sizes: buffer `37 + len`, program account `36`, programdata `45 + maxLen`.
* rent: `floor((128 + size) * lamportsPerByteYear * exemptionThreshold)`. **The parameters are cluster state, not a constant.** Local validator: 6960 x 1.0. Devnet (read 21 Dec 2026): 2575 x 1.0, so about 37% of the historic 6960. Mainnet-beta: `--rent-source offline` assumes the historic 3480 x 2.0 = 6960 (an upper bound if the cluster moved to the devnet value; UNRESOLVED until read on the day). `--rent-source rpc` reads the Rent sysvar and every `getMinimumBalanceForRentExemption` and aborts if the formula disagrees.
* write transactions: `ceil(len / chunk)`; chunk = `1232 - serialized_tx_without_data - 1` as the CLI computes it: 1012 B plain (measured), 960 B with a priority fee (the CLI adds ComputeBudget SetComputeUnitPrice + SetComputeUnitLimit; measured), 864 B with a priority fee and a separate buffer authority (not measured). Rehearsal on agave 4.4.2: 124 of 124 predicted write txs and the summed fees matched to the lamport; without priority fee 16 of 16 writes at 1012 B.
* fees: 5000 lamports per signature (create-buffer 2 sigs, write 1, deploy 2, set-authority 1) + priority fee `ceil(CU limit * price / 1e6)` per tx. The CLI sets the CU limit to the CU the simulation consumed: create 2820, write 2670, deploy 2970 (agave 4.4.2, measured). `set-upgrade-authority` has no priority-fee flag.
* net SOL per program = program rent + programdata rent + fees (buffer rent comes back at deploy). Deployer balance requirement = peak over the sequence (everything spent so far + this program's buffer + program + programdata locked at the deploy tx + fees) + margin (default 20%).

## Loader choice

BPF upgradeable loader **v3**. v4 (`solana program-v4`) saves the programdata account but its CLI path is still unstable, Squads program-upgrade proposals and explorers/verifiers target v3, and `verify-onchain.mjs` reads v3 ProgramData. Keep v3; revisit after the beta.

## Assumptions (state them before relying on this)

* The certified bytes are the ones in `release.json`; Core = `release-src/core-236-1222` `TypedCertifiedIndex.lean` (Toly `a653dcf` program code + #236/#237; percolator `19499573` 114,000 B, percolator_vault unchanged `593c60c7` 63,288 B; the other Core programs are Toly's `a653dcf` bytes). Devnet runs these Core bytes since 22 Dec 21:18Z (`UPGRADE-devnet-bp1222.md`). Toly's `percolator-cli` `abi.ts` `LEAN_CODE` still carries the older `d8dee78` Core hashes (percolator `8187a207`, 113,544 B): they disagree with the pin and with devnet (`companions/ci/check-elf.sh CORE=1` checks the pin, 19499573). Which Core goes to mainnet is not decided by this tooling.
* Program ids on mainnet are generated offline by the deployer; the tooling never assumes the devnet ids.
* solana CLI is agave >= 4.x. CLI 3.1.15 rejects the certified SBPFv3 ELFs client-side (it does not know the v3 feature id): `rehearsal/cli-3.1.15-rejects-sbpfv3.log`.
* The SBPFv3 feature is active on the target cluster. Verified on devnet and the local validator. **Not verified on mainnet (this lane may not query it)**: `check-cluster.mjs` is the pre-flight that decides it.
* The rehearsal used a local test validator (agave 4.4.2); mainnet adds real fee markets, leader skips and RPC lag. The tooling covers lag (`--retry-secs` with `--prior-authority` for the authority hand-over, `finalized`, two independent RPCs), not congestion. A retry never improves the evidence: it can only wait for a node that is newer than the failing read (strictly newer context slot, per RPC).
* Known limits of `verify-onchain.mjs` (inherent to reading a chain through RPC nodes, not closed by code): (L2) a node that lies, or that serves old data under a high context slot, can show "high slot, old data" and so erase an earlier missing-account observation; the cover is a second, independent RPC and a re-check after finalization. A read with no integer `context.slot` is an RPC error (exit 2), never a pass. (L4) behind a round-robin load balancer whose replicas lag each other, reads from the lagging replica count as "not yet" and reset the pass streak, so step n.6 can end in a false FAIL at the deadline although the state is correct; no funds are at risk. Re-run the verify once the change is finalized everywhere (or against a single non-balanced endpoint) before escalating. `--rpc-timeout-ms` (default 15000) bounds each call; on exit 2 `--json` still records the reads so far and an `error` field.
