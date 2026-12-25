# RUNBOOK: deploying the certified Lean stack to mainnet

Read time about 10 minutes. This runbook is the human side of `deploy/`. The tooling in this repo never signs or sends: every on-chain command in `PLAN.md` is run by a named person on the signing machine. Nothing below has been run on mainnet; every step was rehearsed on a local validator (`deploy/rehearsal/rehearsal-localnet.log`) and read-only on devnet.

## 0. What must be decided before anyone starts (owner: Khubair)

1. **Release set.** `inReleaseSet` and `pendingDecision` in `deploy/release.json`. The RC decision (LongTailVault / RiskController LP-anchor A/B/C) decides whether `long_tail_vault` and `risk_controller` ship. `plan.mjs --final-plan` refuses while a `pendingDecision` is set.
2. **Which Core.** `release.json` carries the set `bp1223` = Toly `a653dcf` + backport #236/#237 + our #405, #406, #412, #389/#404, #392 and #408 fixes (percolator `fd9db8c6`, 114,528 B; oracle_adapter `d07239a6`, 27,728 B; feed_relay `cbe15c02`, 56,936 B; percolator_vault `84040ad3`, 63,456 B; Toly #194 / vault Op 9 is not in the set). #406 changes the unit of the funding field of Core Op 4, so percolator, oracle_adapter and feed_relay go out together: on an existing deployment upgrade percolator first, then the other two (`deploy/backports/ours-406/README.md`). Devnet runs percolator `19499573` since 22 Dec 21:18Z (`deploy/UPGRADE-devnet-bp1222.md`). Toly's `abi.ts` still lists the older `d8dee78` Core. Confirm `bp1223` is the mainnet Core.
3. **Authority per program**: burn, Squads, or a named key, and the timelock (24h vs >= 72h), signer set and threshold. See the PROPOSAL table in `PLAN.md` (also summarised in the report). Recommendation: one Squads v4 multisig, 2-of-3 or more on separate hardware, timelock >= 72h, burn nothing on day one, burn Core and funds-holding companions after a fixed soak and the external audit.
4. **Squads vault addresses.** The authority must be the Squads **vault PDA**, not the multisig account (check the vault address in the Squads UI, send nothing to the multisig address). Until known they are `UNSET` and the final plan is refused.
5. **Budget.** The plan prints net SOL and the balance the deployer needs. The mainnet Rent parameters can differ from the offline default; the final numbers come from `--rent-source rpc`.

## 1. People and keys

| role | does | holds |
|---|---|---|
| Deployer (one person, offline-capable machine) | runs the chain commands of PLAN.md | deployer keypair (funded, hot only for the day), program-id keypairs, buffer keypairs |
| Reviewer (second person) | reads PLAN.md and every verify output; confirms hashes against the repo, the vault address against Squads; is the only one who says "burn" | nothing |
| Squads signers | later upgrades only | their hardware wallets |

The deployer key is the upgrade authority from the first deploy tx until the authority steps, which run after the inits (about 20 minutes on devnet). Fund it with the plan's requirement plus a little, nothing more. Move the leftover back afterwards and discard the key.

## 2. T-1 day: freeze

1. CI green on the commit you will use (`deploy-tools` workflow: tests, release checker, mutants; `companions` `launcher` job: release.json vs the real Core pin).
2. `node deploy/check-release.mjs --pin-dir <percolator-lean a653dcf tree> --stack-manifest <devnet manifest>`: exit 0.
3. Get the ELFs (rebuild is the strong check; `--use-built` and the Core re-emission only prove the weaker things the script prints; `build-certified.sh` refuses a PIN_DIR that is not a clean checkout of `coreRev`): either build (`deploy/build-certified.sh all`: BetaGate, Launcher and one Core ELF rebuilt in 6 to 36 s each on warm caches, a cold full rebuild was not run and can take hours) or take the certified build outputs and run `deploy/build-certified.sh --use-built <ELF_DIR>`: every row `OK`, exit 0. The reviewer repeats this on another machine and compares the table.
4. Offline: generate program-id keypairs (PLAN.md key.1, optionally vanity), buffer keypairs (key.2), then `make-ids.mjs` (key.3). Back up the program-id keypairs (a lost one can never redeploy that id). Put the ids in the release record.
5. `node deploy/plan.mjs --cluster mainnet-beta --rent-source rpc --rpc <RPC> --sol-usd <px> --priority-fee-microlamports <p> --final-plan --out plan-final`. Exit 0 only when no decision is open. Reviewer reads `plan-final/PLAN.md` top to bottom.
6. Two RPC providers (different operators), keys never pasted into any file in the repo or the shell history.

## 3. Day of: pre-flight (PLAN.md "Pre-flight")

* `solana --version` is agave >= 4.x. **CLI 3.1.15 refuses the certified ELFs** (client-side SBPFv3 check).
* `check-release`, `build-certified.sh --use-built <ELF_DIR>`: exit 0.
* `check-cluster.mjs --rpc <RPC> --cluster mainnet-beta --elf-dir <ELF_DIR>`: exit 0. This proves the genesis hash is mainnet, the loader exists, and **the SBPFv3 feature is active** (not checked in this lane; if inactive, every deploy would fail at its last step: STOP and escalate).
* Deployer balance >= the plan requirement; the plan was generated today (or re-run it).
* Same RPC check on the second provider.

## 4. Execution

**Initialise before step 5.** `PLAN.md` prints steps 5 and 6 right after each deploy. Do not run them there. Run steps 1 to 4 for every program, then the one-shot inits below, then steps 5 and 6 for every program. These inits need the live upgrade authority as signer, so after a burn they can never run and after a hand-over only the Squads vault can sign them:

| program | init | check |
|---|---|---|
| feed_relay | `InitRoot` (op 4) | upgrade authority signs |
| launcher | `InitLauncher` (op 0) | `requireUpgradeAuthority`, else 919 |
| position_custody | `InitConfig` | upgrade authority signs |
| earn_tranche | `InitPins` | upgrade authority signs |
| buffer_tranche | `InitPins` (op 11) | upgrade authority signs |

* `protocolOwner` (Launcher) and `registrar` (FeedRelay) have no change instruction. On mainnet both must be a Squads vault from the first transaction. The same key is the halt guardian, so use a separate multisig without a timelock.
* `InitDex` needs `allowFreeze = 1` for USDC (it has a freeze authority).

A FeedRelay that already runs on this Core (`0aff61bf`) can be upgraded to `cbe15c02` alone and needs no migration: the stored carry means the same (the first cranks can cut it, by less than one price unit in total, once). The word `cumFundK` (config byte 328, before: `cumFundE6`) and the amounts in the relay's crank and hold logs are 1/10,000 price units from then on; the old total stays in the word, so a reader takes the difference from the first crank after the upgrade.

Order for a first deploy: smallest program as canary, then the rest one at a time (the plan fixes it). Upgrading a live Core to `bp1223` is different: percolator first, then oracle_adapter and feed_relay straight after (`deploy/backports/ours-406/README.md`, Upgrade order). The new oracle_adapter also starts to use the base rate, deadband and `decaySlots` in each market's `fundingCfg`, and the premium already stored; the old one read only the cap (`deploy/backports/ours-412/README.md`). First check `mark * maxMoveBps` of every market with open positions: from 10,000 minus `maxMoveBps` to 9,999 the market will go stale after the upgrade while the feed is elsewhere, and anyone can then wind it down; lower marks stay frozen as before (`deploy/backports/ours-405/README.md`). oracle_adapter markets now charge funding from the trade premium: keep the funding cap low (5 bps per 8 h) because traders can move the premium with their own fills, use `decaySlots` 0 with such a cap, and expect only the base rate in a market without fee-paying fills (`deploy/backports/ours-412/README.md`, `companions/docs/funding-known-limits.md`). For each program the plan has six steps; apart from holding back steps 5 and 6 as above, do not skip, reorder or batch them:

1. `write-buffer`: uploads the ELF to a buffer you hold the key of.
2. `verify-buffer`: dumps the buffer and checks its sha256 equals the certified hash. **Gate: mismatch = stop.**
3. `deploy`: creates the program and programdata from the buffer.
4. `verify-bytes`: on-chain ELF == certified ELF on BOTH RPCs (`--rpc2` is in the command), loader v3, executable, authority still the deployer, `--cluster` set to the plan's cluster. **Gate before any burn or hand-over.** A difference in the bytes, length, loader, owner, executable flag or PDA is final, and so is any authority difference here (this step passes no `--prior-authority`: only a missing account is retried, i.e. a deploy that is not `finalized` yet).
5. `authority`: burn (`--final`) or hand over to the Squads vault. Reviewer confirms out loud: program name, burn or vault address.
6. `verify-authority`: authority is exactly the plan's value (None for burn). The command carries `--prior-authority <DEPLOYER_PUBKEY>`: right after the hand-over the `finalized` view lags by about 13 s and still shows the deployer, so a read that shows the deployer is waited out (up to 90 s). A read that shows any other key, or different bytes, is final at once. The reads are printed; a PASS needs two consecutive passing reads at slots newer than every failing read. Keep the printed reads (or `--json`) with the release record.

The next program starts only after step 4 passed. Steps 5 and 6 start only after all inits are confirmed. After all programs: `post.1` (2-RPC verify of everything with `--expect-authority-from plan.json`), `post.2` (`solana program show` for each id), archive `plan.json`, the verify output, `ids.json`.

The canary is a full dress rehearsal of the procedure on a real program. If anything in its six steps surprises you, stop; the cost so far is small and the program can be closed (the id is then lost) or left under the deployer for a retry.

## 5. Abort conditions (stop, do not "fix forward")

* any `verify-*` exit != 0, any hash or authority difference, any 2-RPC disagreement (wait for finalization and re-run once with `--retry-secs`; for step n.6 a FAIL at the deadline behind a load-balanced RPC may be known limit L4: re-run once after finalization; if it persists, stop);
* a step that "may or may not have landed": read the chain (`solana program show`, `verify-onchain`) before repeating it;
* genesis hash, SBPFv3 feature, or CLI version check failing;
* deployer balance below what the remaining programs need;
* the Squads vault address cannot be matched to the multisig by the reviewer;
* anyone unsure. There is no deadline that justifies a burn you were unsure about.

Recovery per step is printed under each command in PLAN.md ("Abort / rollback"). In short: before `deploy` everything is reclaimable (`solana program close <BUFFER>` returns the rent); after `deploy` and before `authority` the program is live under the deployer and can be re-upgraded from a fresh certified buffer; after a Squads hand-over it can only change through the Squads timelock; after a burn it never changes.

## 6. Known risks of the procedure (and what covers them)

| risk | cover |
|---|---|
| buffer authority theft window (someone with the buffer authority rewrites the buffer between check and deploy) | buffer authority is the deployer key only; `verify-buffer` runs seconds before `deploy`; `verify-bytes` runs after |
| program stays under a hot key | one program at a time; authority step directly after the byte check |
| stale or lying RPC | commitment `finalized`, two independent RPCs (different hosts) must agree, genesis check. `--retry-secs` is NOT a cover for a lying or lagging RPC: it only waits for a not-yet-finalized change, and a lagging replica can never turn an earlier failing read into a PASS (older context slots do not count). One RPC can still be wrong on a single read, and a node that serves old data under a high context slot can hide an earlier "account missing" read (known limit L2: the second independent RPC is the cover). A read without a context slot is an RPC error (exit 2). Behind a round-robin load balancer the n.6 verify can false-FAIL at the deadline (known limit L4): re-run it once when the change is finalized everywhere before escalating |
| burn of the wrong bytes | burn only after `verify-bytes` passed on both RPCs |
| Squads address typo / multisig-vs-vault confusion | reviewer matches the vault address in Squads; `verify-authority` compares to the plan; the first Squads upgrade (a no-op) should be rehearsed on devnet before relying on it |
| programdata too small for a later upgrade | `maxLen` = `len` by default; `solana program extend` exists but must be in the Squads path too. The loader refuses an extension under 10,240 bytes, so extend by 10,240 also when the new program is only a few bytes larger |
| partial failure leaves rent locked | the printed `close` commands; buffer keypairs are kept, so writes resume |
| rent/fee estimate wrong | the plan is regenerated with `--rent-source rpc` on the day; margin 20% |
| mainnet-specific state not seen in rehearsal (congestion, SBPFv3 gating) | UNRESOLVED here; `check-cluster.mjs` and the canary are the guards |

## 7. After

Record on-chain ids and `verify` output in the release record, then (owner decision) update the stack manifest and SDK constants. Any outside announcement is the owner's call, not part of this runbook.
