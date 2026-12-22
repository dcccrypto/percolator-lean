# PushFeed on-chain test suite: report

Job 1222-033215-a66d (test worker for lead pushfeed-build, O-LEAN-MIGRATE), 22 Dec 2026.

**Outcome.** The certified PushFeed ELF passes all 24 `pushfeed` tests on LiteSVM 0.18.2 with the live mainnet feature set: 435 assertion rows, all PASS. The tested ELF is sha256 `25caedb92aa00de2e312ab2ae01438ece9371beee9ef4aeafaf7c273ce15e5ce`, 48,248 B, built from lead commit ee11ed706 (merged here as d9863b1c2). No row found the program disagreeing with SPEC §15 or BUILD-NOTES. Two results to note:
1. With 32-byte entries, a 28-entry Post does not fit in a 1,232-byte packet; 26 is the most that fits with both compute-budget instructions. The lead recorded this as a known limit with no program change.
2. The brief's S1 wording "always between honest prices" is too strong.

Check command (the lead's, run from `companions/tools/scenario-harness`):
```
CARGO_TARGET_DIR=$HOME/leanmig/lanes/pushfeed-build/cargo-target $HOME/orch-lab/bin/heavy run --prio 6 --name pf-tests-check --mem 6 -- cargo test --release pushfeed && test -f ../../tests-pushfeed-REPORT.md
```
The log is `companions/logs/pf-check-final.log`. The per-scenario JSON and trace files are in `tools/scenario-harness/target/scenario-results/pushfeed-*.{json,trace.txt}`. Every row below is one `ok`/`FAIL` line of a trace, and each asserts an exact error code (custom code or builtin error name) and/or exact record words.

## How the suite runs

- **ELF.** The harness loads the ELF from `companions/build/percolator_pushfeed.so` by the sha256 in `certified.tsv`. That row is tier `draft`, added by this job. `require_elf()` makes a missing or mismatched ELF a test failure instead of a BLOCKED skip. The ELF is not committed; copy it into `companions/build/` or set `SCENARIO_ELF_DIRS`.
- **Deploy.** `PfStack::deploy` loads PushFeed under the upgradeable loader with a known upgrade authority, so InitRoot's programdata check is real. It then runs InitRoot with distinct admin, guardian, pauser0 and pauser1 keys.
- **Mirror model.** `src/addons/pushfeed.rs` holds a Rust copy of the SPEC §8 counting rule and the lower-median aggregation: `counts`, `lower_median`, `within`, `aggregate`, and `entry_faults` in program check order. Quorum, S1 and S3 compare the on-chain bytes against it after each step.
- **Toly's adapter.** S4, Q13, Q18, S1 and S2 use Toly's `core_oracle_adapter` (a653dcf), configured for feed type 0 / Custom over the PushFeed feed account, with Core cranks.

Test files (all in `tools/scenario-harness/tests/`):
- `pushfeed_init.rs`
- `pushfeed_quorum.rs`
- `pushfeed_post.rs`
- `pushfeed_admin.rs`
- `pushfeed_pause.rs`
- `pushfeed_adapter.rs`
- `pushfeed_s1_minority.rs`
- `pushfeed_s3_differential.rs`
- `pushfeed_auth.rs`

The driver is `src/addons/pushfeed.rs`.

## RNG seeds (fixed, recorded)

| run | seed | shape |
|---|---|---|
| S1 dishonest minority | `S1_SEED = 0x5331_2026_1222_0001` (splitmix64) | 300 rounds. k=3 of N=5 with 2 attackers. Each round: honest prices within band/2 of a random walk, attacker prices anywhere in [1, MAX] including band-edge shading, then an adapter crank. |
| S3 differential | `S3_SEED = 0x5046_5333_2026_1222`; seed i = `S3_SEED ^ (i * 0x9E37_79B9_7F4A_7C15)` | 300 seeds × 40 steps. Each seed draws a random k (2..4) and N (k+1..8). Actions: Post 94%, RemoveKey 2%, pause toggle 4%. Slot gap: 0 (20%), 1..5 (60%), 6..120 (20%). Prices: 3% zero, 2% MAX+1, 10% ±5% outliers, 10% band..2·band, else within band/2. Random conf, pubTime (incl. future/old), tag and replay. |

S3 compares the whole FeedState (record, posts, aggCount, lastAggSlot, paused), the set keys and the EVT_SKIP codes with the mirror after every action. Result: **0 mismatches**; the harness counts 11,913 landed transactions, set-up included (the same on v1 and v1.1). Of the 300 × 40 = 12,000 random steps, 11,011 landed.

Non-vacuity counters (asserted as S3b): posts 10,309; entries 15,420; stored 9,325; record writes 684; RemoveKey 253; posts by removed keys refused 989; pauses 342; unpauses 107; entries with several faults 1,532. Skips by code:

| code | 1 price | 2 conf | 3 future | 4 old | 5 replay | 6 sameSlot | 7 policy |
|---|---|---|---|---|---|---|---|
| skips | 755 | 1,310 | 345 | 1,502 | 1,591 | 108 | 484 |

## CU (measured, LiteSVM, B6 trace of `pushfeed-q10-batch`)

| batch | CU |
|---|---|
| B=1, no quorum | 1,475 |
| B=1, completes a quorum (1 record write) | 1,999 |
| B=28, first post on 28 feeds (no quorum) | 22,799 (814 per entry incl. tx base) |
| B=28, every entry completes a quorum (28 writes) | 37,471 (1,338 per entry) |
| B=28, third post: 27 writes + 1 policy skip | 43,450 |
| marginal per entry, (B28 − B1)/27 | ~790 no quorum; ~1,314 with quorum |

Every case is far under the SPEC's 2–4k CU per entry estimate and far under 1.4M. A 28-entry quorum batch fits the default 200k-per-instruction limit, so no CU-limit instruction is needed.

## Findings

1. **Known limit: wire size caps a Post at 26 entries. Lead decision (22 Dec): no program change.** This is computed from the wire format, not run on a cluster. The build uses 32-byte entries (price, conf, pubTime, tag u32 + pad), so the instruction data is 8 + 32 + 32·B bytes. A v0 transaction with one ALT holding the set and feeds, and the pusher as fee payer, is 312 + 34·B bytes:
   - B=28: 1,264 B.
   - B=28 plus a CU-limit instruction: 1,272 B.
   - B=28 plus a CU-limit and a CU-price instruction: 1,284 B.

   All three are over the 1,232-byte packet limit. The largest batch that fits is **26 with both compute-budget instructions** (312 + 884 + 8 + 12 = 1,216 B) and **27 without** (1,230 B). The SPEC's 28-byte entries gave about 1,160 B for 28.

   BATCH_MAX 28 stays as the program's upper bound. The pusher splits batches by the measured serialized tx size (≤ 1,232 B, v0 + ALT), so in practice the cap is whatever fits, 26 by this count. Rows B1–B6 show the program accepts B=28 when the accounts fit: LiteSVM does not enforce the packet limit, and the 28-entry tx lands at 22,799 / 37,471 / 43,450 CU. B=28 cannot be tested on the wire.
2. **S1 wording in the brief is too strong; the program matches the SPEC.** "Always between the honest prices" holds only when every honest post counts and 2f < |F|. Otherwise PF3 (within band of some honest price) is the guarantee.

   Exact input (S1b): k=3, N=5, honest posts 100.0e6 and 100.2e6, attackers 99.7e6 ×2 (all inside band 50 bps). Record = 99.7e6, which is below the honest range but within band of 100.0e6. This is consistent with the SPEC §9 table, and S1 checks PF2/PF3/PF13 on all 300 rounds.
3. **Behaviour notes (not bugs; BUILD-NOTES does not forbid them), for the lead to confirm as intended:**
   - SetParams Apply accepts k = nLive (keysOk is 2k > nLive and k ≤ nLive), while InitSet and Tighten need k ≤ nLive − 1. Rows P1/P2, Q17.
   - Propose AddKey does not check keysOk; it is checked at Apply (Q15).
   - SetPausers accepts pauser0 = pauser1, which gives that key two one-shot pauses (Q16).
   - CloseFeed writes the "CLSD" tombstone and moves all lamports to the admin. The runtime then deletes the 0-lamport account, so after the tx the feed reads as system-owned and everything returns 1302 (C3). The tombstone is never observable on chain.
   - Cancel (feed scope, observed in O9; set scope not byte-checked) clears only the pending kind. The proposeSlot, effectiveSlot and payload words of the cancelled change stay in place: feed bytes 448..487 in row O9. They are harmless because every reader gates on kind = 0, but they are not zeroed.

## Rows not reachable by honest inputs (tested by crafting state or moving the clock back)

Each is labelled in its row name (CRAFTED / ARTIFICIAL):
- I3v: key activeFrom > slot (clock moved back after an AddKey Apply).
- Q14f / Q14h: apply-time duplicate-key and index-live re-checks (set bytes crafted between Propose and Apply; control set alongside).
- Q5k: BUILD-NOTES 4 gen-based replay exemption for a replacement key (unix time moved back).
- I6b: the adapter's pinned feed owner (feed account owner changed under the adapter → IllegalOwner).

## Evidence classes

- **TESTED (on the certified ELF, LiteSVM, live mainnet features):**
  - I1 quorum, band and disagreement: Q1, Q2, Q3, Q12.
  - I2 counting rules: Q7, S3.
  - I3 per-entry skips and whole-tx failures: Q7–Q10, Q19, I3a–I3v, B1–B6, auth sweep A/W/O.
  - I4 delayed changes: Q5, Q6, Q14, Q15, P, C.
  - I5 immediate changes: Q4, Q11, Q16, Q17.
  - I6 Toly adapter end to end: S4, Q13, Q18, I6a/b.
  - S1 dishonest minority (300 rounds), S2 stale quorum, S3 differential (300 seeds).
  - CU numbers above.
- **ASSUMED:**
  - Cluster unix time moves with slots the way the tests set it (set_clock pairs slot and ts). Drift between them is not modelled beyond the explicit future/old rows.
  - Rent is LiteSVM's live sysvar (InitRoot cost 2,227,200 lamports at 192 B).
  - LiteSVM's loader and runtime match agave for account deletion at 0 lamports, the duplicate-account index and the builtin error names.
  - The 1,232-byte packet limit (computed, not enforced here).
- **UNRESOLVED:**
  - FeedRelay/Launcher rows R1–R6 and the relay half of Q18. The identity delta is not built yet, and `relayAcceptsType` rejects type 0 today.
  - Q13 uses the adapter's `maxConfBps` as a stand-in for the relay's wideConf check.
  - No generated-mutant run (left to the later mutant run, checklist item 4).
  - B=27/28 on the wire cannot be tested here (packet limit; known limit, pusher splits by size).

## Coverage gaps

- The relay/launcher half (above).
- No mutant run yet, so branch coverage is argued per row, not measured. Every error code 1300–1318, plus 109 (aliased) and 123 (invalid instruction), has at least one row asserting it exactly. The least-covered are 1300, 1312 and 1318, with one row each.
- Recipient not writable in CloseFeed is covered by O11 (InvalidAccountData).
- No multi-instruction transaction mixing Post with admin ops in one tx. Each handler is tested in its own tx, plus the CU-limit prefix.
- Unix time going backwards is only exercised in the two ARTIFICIAL rows.

## Rows

Generated from the trace files by `rows.py` (job dir). Auth sweep rows A (signer), W (writable), O (shape, scope, rollback) are in `pushfeed-auth-sweep`.

| scenario | id | invariant | assertion | result |
|---|---|---|---|---|
| pushfeed-auth-sweep | A1 | auth: signer | InitSet, admin does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | A2 | auth: signer | InitFeed, admin does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | A3 | auth: signer | Propose AddKey, admin does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | A4 | auth: signer | Propose SetPolicy, admin does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | A5 | auth: signer | Cancel, guardian does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | A6 | auth: signer | RemoveKey, guardian does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | A7 | auth: signer | Tighten, admin does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | A8 | auth: signer | RevertTighten, guardian does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | A9 | auth: signer | SetPause, guardian does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | A10 | auth: signer | SetPausers, guardian does not sign -> MissingRequiredSignature | PASS |
| pushfeed-auth-sweep | W1 | auth: writable | InitSet, set read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W2 | auth: writable | InitSet, root read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W3 | auth: writable | InitFeed, feed read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W4 | auth: writable | InitFeed, root read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W5 | auth: writable | Propose AddKey, set read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W6 | auth: writable | Propose SetPolicy, feed read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W7 | auth: writable | RemoveKey, set read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W8 | auth: writable | Tighten, set read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W9 | auth: writable | RevertTighten, set read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W10 | auth: writable | SetPause, feed read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | W11 | auth: writable | SetPausers, root read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | O1 | auth: shape/scope/rollback | InitSet nKeys 3 with 2 keys of data -> InvalidInstructionData | PASS |
| pushfeed-auth-sweep | O2 | auth: shape/scope/rollback | Propose SetPolicy without the hash -> InvalidInstructionData | PASS |
| pushfeed-auth-sweep | O3 | auth: shape/scope/rollback | Propose AddKey with 40 B of data (handler reads 56) -> InvalidInstructionData | PASS |
| pushfeed-auth-sweep | O4 | auth: shape/scope/rollback | Tighten with 55 B -> InvalidInstructionData | PASS |
| pushfeed-auth-sweep | O5 | auth: shape/scope/rollback | SetPausers with 71 B -> InvalidInstructionData | PASS |
| pushfeed-auth-sweep | O6 | auth: shape/scope/rollback | Propose SetPolicy with 3 accounts (admin dropped) -> NotEnoughAccountKeys | PASS |
| pushfeed-auth-sweep | O7 | auth: shape/scope/rollback | Propose SetPolicy on a feed of another set -> setMismatch 1303 | PASS |
| pushfeed-auth-sweep | O9 | auth: shape/scope/rollback | every refused call (A1-O7) left root, both sets and both feeds byte-identical | PASS |
| pushfeed-auth-sweep | O8 | auth: shape/scope/rollback | feed-scope Cancel by a stranger -> 1305 | PASS |
| pushfeed-auth-sweep | O8 | auth: shape/scope/rollback | admin cancels the feed change | PASS |
| pushfeed-auth-sweep | O9b | auth: shape/scope/rollback | after Propose+Cancel only the feed changed (root and sets identical) | PASS |
| pushfeed-auth-sweep | O9c | auth: shape/scope/rollback | Cancel cleared the feed pending kind (other pending words may keep history) | PASS |
| pushfeed-auth-sweep | O10 | auth: shape/scope/rollback | pauser0 pauses [feed, a set account] -> 1302 | PASS |
| pushfeed-auth-sweep | O10 | auth: shape/scope/rollback | pauser0 still armed and the feed not paused (the whole call reverted) | PASS |
| pushfeed-auth-sweep | O11 | auth: shape/scope/rollback | Apply CloseFeed with the admin recipient read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | O12 | auth: shape/scope/rollback | Apply (feed) with the feed read-only -> InvalidAccountData | PASS |
| pushfeed-auth-sweep | O13 | auth: shape/scope/rollback | feed still open after the refused Applies | PASS |
| pushfeed-init-root | R0a | InitRoot refusals | signer is not the upgrade authority -> notUpgradeAuth 1316 | PASS |
| pushfeed-init-root | R0b | InitRoot refusals | upgrade authority does not sign -> 1316 | PASS |
| pushfeed-init-root | R0c | InitRoot refusals | programData of another program -> 1316 | PASS |
| pushfeed-init-root | R0d | InitRoot refusals | program account is another program -> 1316 | PASS |
| pushfeed-init-root | R0e | InitRoot refusals | zero admin -> badParams 1307 | PASS |
| pushfeed-init-root | R0f | InitRoot refusals | zero guardian -> 1307 | PASS |
| pushfeed-init-root | R0g | InitRoot refusals | addDelaySlots 215,999 -> 1307 | PASS |
| pushfeed-init-root | R0h | InitRoot refusals | addDelaySlots 2,160,001 -> 1307 | PASS |
| pushfeed-init-root | R0i | InitRoot refusals | root is not the PDA ["pfrt"] -> badRoot 1300 | PASS |
| pushfeed-init-root | R0j | InitRoot refusals | nothing created by the refused calls | PASS |
| pushfeed-init-root | R1a | InitRoot fresh | InitRoot, fresh address (one CreateAccount CPI), delay at the canon max 2,160,000 | PASS |
| pushfeed-init-root | R1b | InitRoot fresh | EVT_ROOT (bump, path 0) | PASS |
| pushfeed-init-root | R1c | InitRoot fresh | root owner = program, 192 B, 2,227,200 lamports | PASS |
| pushfeed-init-root | R1d | InitRoot fresh | root words exact | PASS |
| pushfeed-init-root | R1e | InitRoot fresh | second InitRoot -> AccountAlreadyInitialized | PASS |
| pushfeed-init-root | R2a | InitRoot pre-funded | pre-funded root | PASS |
| pushfeed-init-root | R2b | InitRoot pre-funded | after call 1 | PASS |
| pushfeed-init-root | R2c | InitRoot pre-funded | second call lands (Assign + write) | PASS |
| pushfeed-init-root | R2d | InitRoot pre-funded | EVT_ROOT (bump, path 1) | PASS |
| pushfeed-init-root | R2e | InitRoot pre-funded | root owned by the program, magic PFRT, both pausers armed, lamports kept | PASS |
| pushfeed-init-root | R2f | InitRoot pre-funded | third call -> AccountAlreadyInitialized | PASS |
| pushfeed-init-root | R3 | dispatch | unknown opcode 12 -> invalidInstruction 123 | PASS |
| pushfeed-init-set-feed | S0a | InitSet refusals | k = 1 (canon k >= 2) -> 1307 | PASS |
| pushfeed-init-set-feed | S0b | InitSet refusals | k = 9 -> 1307 | PASS |
| pushfeed-init-set-feed | S0c | InitSet refusals | maxAgeSlots 49 -> 1307 | PASS |
| pushfeed-init-set-feed | S0d | InitSet refusals | maxAgeSlots 101 -> 1307 | PASS |
| pushfeed-init-set-feed | S0e | InitSet refusals | maxAgeSecs 19 -> 1307 | PASS |
| pushfeed-init-set-feed | S0f | InitSet refusals | maxAgeSecs 61 -> 1307 | PASS |
| pushfeed-init-set-feed | S0g | InitSet refusals | maxFutureSecs 31 -> 1307 | PASS |
| pushfeed-init-set-feed | S0h | InitSet refusals | bandBps 9 -> 1307 | PASS |
| pushfeed-init-set-feed | S0i | InitSet refusals | bandBps 101 -> 1307 | PASS |
| pushfeed-init-set-feed | S0j | InitSet refusals | confCapBps 9 -> 1307 | PASS |
| pushfeed-init-set-feed | S0k | InitSet refusals | confCapBps 101 -> 1307 | PASS |
| pushfeed-init-set-feed | S0l | InitSet refusals | 2 keys (N_MIN 3) -> badKeys 1308 | PASS |
| pushfeed-init-set-feed | S0m | InitSet refusals | 9 keys -> 1308 | PASS |
| pushfeed-init-set-feed | S0n | InitSet refusals | N=3, k=3 (k > nLive - 1) -> 1308 | PASS |
| pushfeed-init-set-feed | S0o | InitSet refusals | N=4, k=2 (2k <= nLive) -> 1308 | PASS |
| pushfeed-init-set-feed | S0p | InitSet refusals | duplicate key -> 1308 | PASS |
| pushfeed-init-set-feed | S0q | InitSet refusals | zero key -> 1308 | PASS |
| pushfeed-init-set-feed | S0r | InitSet refusals | set still all zero after the refused calls | PASS |
| pushfeed-init-set-feed | S0s | InitSet refusals | non-admin signer -> notAdmin 1304 | PASS |
| pushfeed-init-set-feed | S0t | InitSet refusals | set owned by another program -> badSet 1301 | PASS |
| pushfeed-init-set-feed | S0u | InitSet refusals | set of 648 B -> 1301 | PASS |
| pushfeed-init-set-feed | S1a | PF2/PF3/PF13 | InitSet N=5, k=3 | PASS |
| pushfeed-init-set-feed | S1b | PF2/PF3/PF13 | EVT_SET (5, 3) | PASS |
| pushfeed-init-set-feed | S1c | PF2/PF3/PF13 | magic PSET, version 1, nLive 5, params = prev = input, nothing pending | PASS |
| pushfeed-init-set-feed | S1d | PF2/PF3/PF13 | keys 0..4 live, gen 1, activeFrom = InitSet slot 500; 5..7 empty | PASS |
| pushfeed-init-set-feed | S1e | PF2/PF3/PF13 | root setCount 1 | PASS |
| pushfeed-init-set-feed | S1f | PF2/PF3/PF13 | InitSet again -> alreadyInit 1315 | PASS |
| pushfeed-init-set-feed | F0a | InitFeed refusals | non-admin InitFeed -> 1304 | PASS |
| pushfeed-init-set-feed | F0b | InitFeed refusals | set not initialised -> badSet 1301 | PASS |
| pushfeed-init-set-feed | F0c | InitFeed refusals | feed owned by another program -> badFeed 1302 | PASS |
| pushfeed-init-set-feed | F0d | InitFeed refusals | feed of 456 B (SPEC size; build is 512) -> 1302 | PASS |
| pushfeed-init-set-feed | F1a | InitFeed | InitFeed | PASS |
| pushfeed-init-set-feed | F1b | InitFeed | record = (FEED, price 0, conf 0, publishSlot 0) | PASS |
| pushfeed-init-set-feed | F1c | InitFeed | PFDA, version 1, unpaused, unitExp -6, set bound, policy stored, no posts, no pending | PASS |
| pushfeed-init-set-feed | F1d | InitFeed | root feedCount 1 | PASS |
| pushfeed-init-set-feed | F1e | InitFeed | InitFeed again -> 1315 | PASS |
| pushfeed-policy-close | C0a | SetPolicy refusal | stranger SetPolicy -> 1304 | PASS |
| pushfeed-policy-close | C1a | I4 SetPolicy | Propose SetPolicy(p2) | PASS |
| pushfeed-policy-close | C1a | I4 SetPolicy | EVT_PROPOSE (kind 3, 7000, eff, feed scope 1) | PASS |
| pushfeed-policy-close | C1b | I4 SetPolicy | feed pending (kind 3, 7000, eff, p2); policy still p1 | PASS |
| pushfeed-policy-close | C1c | I4 SetPolicy | second feed Propose -> 1309 | PASS |
| pushfeed-policy-close | C1d | I4 SetPolicy | before Apply a post tagged p2 is skipped (policy 7) | PASS |
| pushfeed-policy-close | C1e | I4 SetPolicy | Apply one slot early -> 1311 | PASS |
| pushfeed-policy-close | C1f | I4 SetPolicy | Apply SetPolicy | PASS |
| pushfeed-policy-close | C1g | I4 SetPolicy | policy = p2, nothing pending | PASS |
| pushfeed-policy-close | C1h | I4 SetPolicy | after Apply the p1 tag is skipped | PASS |
| pushfeed-policy-close | C1i | I4 SetPolicy | and the p2 tag is stored | PASS |
| pushfeed-policy-close | C2a | I4 Cancel feed | Propose SetPolicy(p3) | PASS |
| pushfeed-policy-close | C2b | I4 Cancel feed | guardian cancels the feed change | PASS |
| pushfeed-policy-close | C2b | I4 Cancel feed | EVT_CANCEL (feed scope 1) | PASS |
| pushfeed-policy-close | C2c | I4 Cancel feed | feed Cancel with nothing pending -> 1310 | PASS |
| pushfeed-policy-close | C2d | I4 Cancel feed | feed Apply with nothing pending -> 1310 | PASS |
| pushfeed-policy-close | C3a | I4 CloseFeed | Propose CloseFeed | PASS |
| pushfeed-policy-close | C3b | I4 CloseFeed | Apply CloseFeed with recipient != admin -> badRecipient 1318 | PASS |
| pushfeed-policy-close | C3c | I4 CloseFeed | Apply CloseFeed to the admin | PASS |
| pushfeed-policy-close | C3c | I4 CloseFeed | EVT_APPLY (kind 4, slot, feed scope 1, lamports) | PASS |
| pushfeed-policy-close | C3d | I4 CloseFeed | admin received the feed's lamports | PASS |
| pushfeed-policy-close | C3e | I4 CloseFeed | feed account closed (0 lamports, no data after the tx) | PASS |
| pushfeed-policy-close | C3f | I4 CloseFeed | Post to the closed feed -> badFeed 1302 | PASS |
| pushfeed-q1-quorum | Q1a | I1 quorum | post k0 100000000 | PASS |
| pushfeed-q1-quorum | Q1a | I1 quorum | mirror == chain (k0) | PASS |
| pushfeed-q1-quorum | Q1a | I1 quorum | EVT_POST (k0, B 1, written 0, slot 1000) | PASS |
| pushfeed-q1-quorum | Q1a | I1 quorum | no EVT_AGG | PASS |
| pushfeed-q1-quorum | Q1a | I1 quorum | k-1 = 1 post | PASS |
| pushfeed-q1-quorum | Q1a | I1 quorum | post stored at index 0 with gen 1 and the landing slot | PASS |
| pushfeed-q1-quorum | Q1b | I1 quorum | post k1 100200000 | PASS |
| pushfeed-q1-quorum | Q1b | I1 quorum | mirror == chain (k1) | PASS |
| pushfeed-q1-quorum | Q1b | I1 quorum | k = 2 agreeing posts | PASS |
| pushfeed-q1-quorum | Q1b | I1 quorum | aggCount 1, lastAggSlot 1001 | PASS |
| pushfeed-q1-quorum | Q1b | I1 quorum | EVT_AGG (price, conf, publishSlot, aggCount) | PASS |
| pushfeed-q1-quorum | Q1b | I1 quorum | EVT_POST written 1 | PASS |
| pushfeed-q1-quorum | Q1c | I1 quorum | post k3 50000000 | PASS |
| pushfeed-q1-quorum | Q1c | I1 quorum | mirror == chain (k3) | PASS |
| pushfeed-q1-quorum | Q1c | I1 quorum | post k1 50100000 | PASS |
| pushfeed-q1-quorum | Q1c | I1 quorum | mirror == chain (k1) | PASS |
| pushfeed-q1-quorum | Q1c | I1 quorum | N=5 k=3 | PASS |
| pushfeed-q1-quorum | Q1d | I1 quorum | post k4 49900000 | PASS |
| pushfeed-q1-quorum | Q1d | I1 quorum | mirror == chain (k4) | PASS |
| pushfeed-q1-quorum | Q1d | I1 quorum | third post writes | PASS |
| pushfeed-q10-batch | Q10a | I3 batch skip | batch of 5 with entry 2 price 0 lands | PASS |
| pushfeed-q10-batch | Q10b | I3 batch skip | exactly one EVT_SKIP (k1, price code 1, price 0) | PASS |
| pushfeed-q10-batch | Q10c | I3 batch skip | EVT_POST (k1, B 5, written 4, slot 40001) | PASS |
| pushfeed-q10-batch | Q10e | I3 batch skip | feed 0 written (100 e6, slot 40000) | PASS |
| pushfeed-q10-batch | Q10e | I3 batch skip | feed 1 written (101 e6, slot 40000) | PASS |
| pushfeed-q10-batch | Q10d | I3 batch skip | the bad entry's feed | PASS |
| pushfeed-q10-batch | Q10e | I3 batch skip | feed 3 written (103 e6, slot 40000) | PASS |
| pushfeed-q10-batch | Q10e | I3 batch skip | feed 4 written (104 e6, slot 40000) | PASS |
| pushfeed-q10-batch | B1 | batch 28 | 28 entries (first post on each feed, no quorum) land in one tx | PASS |
| pushfeed-q10-batch | B2 | batch 28 | 28 entries, each completing a quorum (28 writes) land in one tx | PASS |
| pushfeed-q10-batch | B2 | batch 28 | EVT_POST written 28 | PASS |
| pushfeed-q10-batch | B3 | batch 28 | every one of the 28 records = (100e6, 1000, 41000) | PASS |
| pushfeed-q10-batch | B4 | batch 28 | 28 entries with entry 13 wrong policy tag land | PASS |
| pushfeed-q10-batch | B4 | batch 28 | one EVT_SKIP (k2, policy 7) | PASS |
| pushfeed-q10-batch | B4 | batch 28 | EVT_POST written 27 | PASS |
| pushfeed-q10-batch | B5 | batch 28 | feed 13 | PASS |
| pushfeed-q10-batch | B6 | batch 28 | a 28-entry quorum batch stays under 1.4 M CU | PASS |
| pushfeed-q11-q16-pause | P0 | SetParams refusals | three feeds written (100e6, 7000, 8000) | PASS |
| pushfeed-q11-q16-pause | Q11a | I5 pause | armed pauser0 pauses 3 feeds in one call | PASS |
| pushfeed-q11-q16-pause | Q11a | I5 pause | EVT_PAUSE (on 1, 3 feeds) | PASS |
| pushfeed-q11-q16-pause | Q11b | I5 pause | feed 0 | PASS |
| pushfeed-q11-q16-pause | Q11b | I5 pause | feed 1 | PASS |
| pushfeed-q11-q16-pause | Q11b | I5 pause | feed 2 | PASS |
| pushfeed-q11-q16-pause | Q16a | I5 pauser one-shot | pauser0 disarmed, pauser1 still armed | PASS |
| pushfeed-q11-q16-pause | Q11c | I5 pause | k0 posts to the paused feed | PASS |
| pushfeed-q11-q16-pause | Q11c | I5 pause | k0 | PASS |
| pushfeed-q11-q16-pause | Q11c | I5 pause | k1 posts to the paused feed | PASS |
| pushfeed-q11-q16-pause | Q11c | I5 pause | k1 | PASS |
| pushfeed-q11-q16-pause | Q11d | I5 pause | paused feed | PASS |
| pushfeed-q11-q16-pause | Q16b | I5 pauser one-shot | pauser0's second pause -> notPauser 1314 | PASS |
| pushfeed-q11-q16-pause | Q16c | I5 pauser one-shot | armed pauser1 tries to unpause -> 1314 | PASS |
| pushfeed-q11-q16-pause | Q16c | I5 pauser one-shot | pauser1 still armed, feed still paused | PASS |
| pushfeed-q11-q16-pause | Q16d | I5 pauser one-shot | stranger pause -> 1314 | PASS |
| pushfeed-q11-q16-pause | Q16e | I5 pauser one-shot | pauser with the root read-only (cannot disarm) -> InvalidAccountData | PASS |
| pushfeed-q11-q16-pause | Q16f | I5 pauser one-shot | on = 2 -> badParams 1307 | PASS |
| pushfeed-q11-q16-pause | Q16g | I5 pauser one-shot | no feed listed -> InvalidInstructionData | PASS |
| pushfeed-q11-q16-pause | Q16h | I5 pauser one-shot | a set account listed as a feed -> badFeed 1302 | PASS |
| pushfeed-q11-q16-pause | Q11e | I5 pause | guardian unpauses feed 0 | PASS |
| pushfeed-q11-q16-pause | Q11e | I5 pause | EVT_PAUSE (on 0, 1 feed) | PASS |
| pushfeed-q11-q16-pause | Q11f | I5 pause | unpaused | PASS |
| pushfeed-q11-q16-pause | Q11g | I5 pause | next quorum writes (101e6, 0, publishSlot = k1's paused-time post 8002 = max(0, 8002)) | PASS |
| pushfeed-q11-q16-pause | Q11h | I5 pause | admin pauses | PASS |
| pushfeed-q11-q16-pause | Q11i | I5 pause | admin unpauses all three | PASS |
| pushfeed-q11-q16-pause | Q11i | I5 pause | all unpaused | PASS |
| pushfeed-q11-q16-pause | Q16i | I5 pauser one-shot | admin SetPausers -> notGuardian 1305 | PASS |
| pushfeed-q11-q16-pause | Q16j | I5 pauser one-shot | guardian replaces both pausers | PASS |
| pushfeed-q11-q16-pause | Q16j | I5 pauser one-shot | EVT_PAUSERS | PASS |
| pushfeed-q11-q16-pause | Q16k | I5 pauser one-shot | root pausers = (q0, q1), both armed | PASS |
| pushfeed-q11-q16-pause | Q16l | I5 pauser one-shot | the replaced pauser1 key -> 1314 | PASS |
| pushfeed-q11-q16-pause | Q16m | I5 pauser one-shot | new pauser q0 pauses | PASS |
| pushfeed-q11-q16-pause | Q16n | I5 pauser one-shot | q0 second pause -> 1314 | PASS |
| pushfeed-q11-q16-pause | Q16o | I5 pauser one-shot | guardian re-arms (same keys) | PASS |
| pushfeed-q11-q16-pause | Q16p | I5 pauser one-shot | re-armed q0 pauses again | PASS |
| pushfeed-q11-q16-pause | Q16q | I5 pauser one-shot | pauser q1 pauses 25 feeds in one call | PASS |
| pushfeed-q11-q16-pause | Q16r | I5 pauser one-shot | all 25 paused, q1 disarmed | PASS |
| pushfeed-q12-m7 | Q12a | I1 publishSlot M7 | post k0 110000000 | PASS |
| pushfeed-q12-m7 | Q12a | I1 publishSlot M7 | mirror == chain (k0) | PASS |
| pushfeed-q12-m7 | Q12a | I1 publishSlot M7 | post k1 100000000 | PASS |
| pushfeed-q12-m7 | Q12a | I1 publishSlot M7 | mirror == chain (k1) | PASS |
| pushfeed-q12-m7 | Q12a | I1 publishSlot M7 | post k2 100000000 | PASS |
| pushfeed-q12-m7 | Q12a | I1 publishSlot M7 | mirror == chain (k2) | PASS |
| pushfeed-q12-m7 | Q12a | I1 publishSlot M7 | post k3 100000000 | PASS |
| pushfeed-q12-m7 | Q12a | I1 publishSlot M7 | mirror == chain (k3) | PASS |
| pushfeed-q12-m7 | Q12a | I1 publishSlot M7 | 110@3000, 100@3010 x2, 100@3012 | PASS |
| pushfeed-q12-m7 | Q12b | I1 publishSlot M7 | post k1 110000000 | PASS |
| pushfeed-q12-m7 | Q12b | I1 publishSlot M7 | mirror == chain (k1) | PASS |
| pushfeed-q12-m7 | Q12b | I1 publishSlot M7 | k1 -> 110 | PASS |
| pushfeed-q12-m7 | Q12c | I1 publishSlot M7 | post k2 110000000 | PASS |
| pushfeed-q12-m7 | Q12c | I1 publishSlot M7 | mirror == chain (k2) | PASS |
| pushfeed-q12-m7 | Q12c | I1 publishSlot M7 | k2 -> 110 | PASS |
| pushfeed-q12-m7 | Q12d | I1 publishSlot M7 | without M7 the slot would have gone back to 3000 | PASS |
| pushfeed-q13-h3 | Q13a | I6 conf bound (H3) | 98/100/101 | PASS |
| pushfeed-q13-h3 | Q13b | I6 conf bound (H3) | write | PASS |
| pushfeed-q13-h3 | Q13c | I6 conf bound (H3) | PF13 conf*1e8 <= confCap*(1e4+band)*price holds with equality | PASS |
| pushfeed-q13-h3 | Q13d | I6 conf bound (H3) | adapter with maxConfBps 101 (= confCap*(1e4+band)/1e4) lands | PASS |
| pushfeed-q13-h3 | Q13d | I6 conf bound (H3) | mark = 100e6 | PASS |
| pushfeed-q13-h3 | Q13e | I6 conf bound (H3) | adapter with maxConfBps 100 refuses the same record -> feedWideConf 301 (101 is the tight bound) | PASS |
| pushfeed-q17-tighten | Q17a | I5 Tighten/Revert | Tighten to k = nLive (5) -> badKeys 1308 | PASS |
| pushfeed-q17-tighten | Q17b | I5 Tighten/Revert | Tighten to k = 4 = nLive - 1 lands | PASS |
| pushfeed-q17-tighten | Q17b | I5 Tighten/Revert | EVT_TIGHTEN (4) | PASS |
| pushfeed-q17-tighten | Q17c | I5 Tighten/Revert | params k 4, prev = the old block | PASS |
| pushfeed-q17-tighten | Q17d | I5 Tighten/Revert | k 4 -> 3 -> notTighter 1313 | PASS |
| pushfeed-q17-tighten | Q17e | I5 Tighten/Revert | maxAgeSlots 75 -> 76 -> 1313 | PASS |
| pushfeed-q17-tighten | Q17f | I5 Tighten/Revert | maxAgeSecs 30 -> 31 -> 1313 | PASS |
| pushfeed-q17-tighten | Q17g | I5 Tighten/Revert | maxFutureSecs 10 -> 11 -> 1313 | PASS |
| pushfeed-q17-tighten | Q17h | I5 Tighten/Revert | bandBps 50 -> 51 -> 1313 | PASS |
| pushfeed-q17-tighten | Q17i | I5 Tighten/Revert | confCapBps 50 -> 51 -> 1313 | PASS |
| pushfeed-q17-tighten | Q17j | I5 Tighten/Revert | tighter but below the canon floor (band 9) -> 1307 | PASS |
| pushfeed-q17-tighten | Q17k | I5 Tighten/Revert | guardian Tighten -> 1304 | PASS |
| pushfeed-q17-tighten | Q17l | I5 Tighten/Revert | admin RevertTighten -> notGuardian 1305 | PASS |
| pushfeed-q17-tighten | Q17m | I5 Tighten/Revert | guardian RevertTighten | PASS |
| pushfeed-q17-tighten | Q17m | I5 Tighten/Revert | EVT_REVERT (3) | PASS |
| pushfeed-q17-tighten | Q17n | I5 Tighten/Revert | params back to the k 3 block | PASS |
| pushfeed-q17-tighten | Q17o | I5 Tighten/Revert | Tighten k 4 with an AddKey pending | PASS |
| pushfeed-q17-tighten | Q17o | I5 Tighten/Revert | pending cleared | PASS |
| pushfeed-q17-tighten | Q17p | I5 Tighten/Revert | the cleared AddKey cannot be applied -> 1310 | PASS |
| pushfeed-q17-tighten | Q17q | I5 Tighten/Revert | AddKey applies under k 4 (nLive 6) | PASS |
| pushfeed-q17-tighten | Q17r | I5 Tighten/Revert | RevertTighten to k 3 with nLive 6 -> 1308 | PASS |
| pushfeed-q17-tighten | Q17s | I5 Tighten/Revert | Tighten with nLive 2 -> 1308 | PASS |
| pushfeed-q17-tighten | Q17t | I5 Tighten/Revert | Tighten band 40, then SetParams band 45 applied | PASS |
| pushfeed-q17-tighten | Q17u | I5 Tighten/Revert | RevertTighten lands | PASS |
| pushfeed-q17-tighten | Q17v | I5 Tighten/Revert | params stay the applied SetParams (band 45), not the pre-Tighten band 50 | PASS |
| pushfeed-q2-outlier | Q2a | I1 band | post k4 101000000 | PASS |
| pushfeed-q2-outlier | Q2a | I1 band | mirror == chain (k4) | PASS |
| pushfeed-q2-outlier | Q2a | I1 band | post k0 100000000 | PASS |
| pushfeed-q2-outlier | Q2a | I1 band | mirror == chain (k0) | PASS |
| pushfeed-q2-outlier | Q2a | I1 band | post k1 100100000 | PASS |
| pushfeed-q2-outlier | Q2a | I1 band | mirror == chain (k1) | PASS |
| pushfeed-q2-outlier | Q2a | I1 band | 3 posts (outlier among them) | PASS |
| pushfeed-q2-outlier | Q2b | I1 band | post k2 99900000 | PASS |
| pushfeed-q2-outlier | Q2b | I1 band | mirror == chain (k2) | PASS |
| pushfeed-q2-outlier | Q2b | I1 band | F=4 | PASS |
| pushfeed-q2-outlier | Q2c | I1 band | post k3 100050000 | PASS |
| pushfeed-q2-outlier | Q2c | I1 band | mirror == chain (k3) | PASS |
| pushfeed-q2-outlier | Q2c | I1 band | F=5 | PASS |
| pushfeed-q2-outlier | Q2c | I1 band | aggCount 2 | PASS |
| pushfeed-q3-disagreement | Q3a | I1 disagreement | post k0 100000000 | PASS |
| pushfeed-q3-disagreement | Q3a | I1 disagreement | mirror == chain (k0) | PASS |
| pushfeed-q3-disagreement | Q3a | I1 disagreement | post k1 101000000 | PASS |
| pushfeed-q3-disagreement | Q3a | I1 disagreement | mirror == chain (k1) | PASS |
| pushfeed-q3-disagreement | Q3a | I1 disagreement | 100 vs 101 (100 bps > band 50) | PASS |
| pushfeed-q3-disagreement | Q3b | I1 disagreement | post k2 102000000 | PASS |
| pushfeed-q3-disagreement | Q3b | I1 disagreement | mirror == chain (k2) | PASS |
| pushfeed-q3-disagreement | Q3b | I1 disagreement | 100/101/102 | PASS |
| pushfeed-q3-disagreement | Q3c | I1 disagreement | post k0 101200000 | PASS |
| pushfeed-q3-disagreement | Q3c | I1 disagreement | mirror == chain (k0) | PASS |
| pushfeed-q3-disagreement | Q3c | I1 disagreement | 101.2/101/102 | PASS |
| pushfeed-q3-disagreement | Q3d | I1 disagreement | post k1 90000000 | PASS |
| pushfeed-q3-disagreement | Q3d | I1 disagreement | mirror == chain (k1) | PASS |
| pushfeed-q3-disagreement | Q3d | I1 disagreement | post k2 110000000 | PASS |
| pushfeed-q3-disagreement | Q3d | I1 disagreement | mirror == chain (k2) | PASS |
| pushfeed-q3-disagreement | Q3d | I1 disagreement | 101.2/90/110 | PASS |
| pushfeed-q4-remove | Q4a | I5 RemoveKey | control | PASS |
| pushfeed-q4-remove | Q4b | I5 RemoveKey | admin removes key 1 | PASS |
| pushfeed-q4-remove | Q4b | I5 RemoveKey | EVT_REMOVE (1, nLive 2) | PASS |
| pushfeed-q4-remove | Q4c | I5 RemoveKey | key 1 | PASS |
| pushfeed-q4-remove | Q4d | I5 RemoveKey | k1's stored post (1 slot old) no longer counts | PASS |
| pushfeed-q4-remove | Q4d | I5 RemoveKey | mirror agrees | PASS |
| pushfeed-q4-remove | Q4e | I5 RemoveKey | removed key posts -> 1306 | PASS |
| pushfeed-q4-remove | Q4f | I5 RemoveKey | stranger RemoveKey -> notGuardian 1305 | PASS |
| pushfeed-q4-remove | Q4g | I5 RemoveKey | remove a key that is not live -> badKeys 1308 | PASS |
| pushfeed-q4-remove | Q4h | I5 RemoveKey | idx 8 -> 1308 | PASS |
| pushfeed-q4-remove | Q4i | I5 RemoveKey | guardian removes key 2 even though k=2 > nLive=1 afterwards (stale beats wrong) | PASS |
| pushfeed-q4-remove | Q4i | I5 RemoveKey | nLive 1 | PASS |
| pushfeed-q5-q6-addkey | Q5a | I4 AddKey delay | guardian removes key 2 | PASS |
| pushfeed-q5-q6-addkey | Q5b | I4 AddKey delay | guardian cannot Propose -> notAdmin 1304 | PASS |
| pushfeed-q5-q6-addkey | Q5c | I4 AddKey delay | admin proposes AddKey(idx 2, x) | PASS |
| pushfeed-q5-q6-addkey | Q5c | I4 AddKey delay | EVT_PROPOSE (kind 1, 2001, 2001 + delay, set scope 0) | PASS |
| pushfeed-q5-q6-addkey | Q5d | I4 AddKey delay | pending (kind 1, idx 2, propose 2001, effective 2001 + 216000, payload = x) | PASS |
| pushfeed-q5-q6-addkey | Q5e | I4 AddKey delay | x posts before Apply -> 1306 (index 2 not live) | PASS |
| pushfeed-q5-q6-addkey | Q5f | I4 AddKey delay | second Propose while one is pending -> pendingBusy 1309 | PASS |
| pushfeed-q5-q6-addkey | Q6a | I4 Apply window | Apply at effectiveSlot - 1 -> tooEarly 1311 | PASS |
| pushfeed-q5-q6-addkey | Q5g | I4 AddKey delay | x still refused one slot before the delay ends -> 1306 | PASS |
| pushfeed-q5-q6-addkey | Q6b | I4 Apply window | Apply at effectiveSlot by anyone | PASS |
| pushfeed-q5-q6-addkey | Q6b | I4 Apply window | EVT_APPLY (kind 1, slot) | PASS |
| pushfeed-q5-q6-addkey | Q5h | I4 AddKey delay | key 2 = x, live, gen 3 (removed +1, added +1), activeFrom = Apply slot; nLive 3; nothing pending | PASS |
| pushfeed-q5-q6-addkey | Q5i | I4 AddKey delay | after Apply x's post counts | PASS |
| pushfeed-q5-q6-addkey | Q5j | I4 AddKey delay | same generation (x's own stored post newer) | PASS |
| pushfeed-q5k-gen | Q5k | I4 AddKey delay | old key 2 posts pubTime T+10 (future, allowed) | PASS |
| pushfeed-q5k-gen | Q5k | I4 AddKey delay | Apply | PASS |
| pushfeed-q5k-gen | Q5k | I4 AddKey delay | x posts pubTime T < old gen's stored T+10 | PASS |
| pushfeed-q5k-gen | Q5k | I4 AddKey delay | stored with gen 3 | PASS |
| pushfeed-q6-q14-q15 | Q6c | I4 Apply window | Apply at effectiveSlot + 7*delay - 1 (last slot of the TTL) lands | PASS |
| pushfeed-q6-q14-q15 | Q6c | I4 Apply window | set A nLive 5 | PASS |
| pushfeed-q6-q14-q15 | Q6d | I4 Apply window | Apply at effectiveSlot + 7*delay -> expired 1312 | PASS |
| pushfeed-q6-q14-q15 | Q6d | I4 Apply window | set B unchanged (nLive 4, still pending) | PASS |
| pushfeed-q6-q14-q15 | Q6e | I4 Apply window | stranger Cancel -> 1305 | PASS |
| pushfeed-q6-q14-q15 | Q6f | I4 Apply window | guardian cancels the expired pending change | PASS |
| pushfeed-q6-q14-q15 | Q6f | I4 Apply window | EVT_CANCEL (set scope 0) | PASS |
| pushfeed-q6-q14-q15 | Q6f | I4 Apply window | pending kind 0 | PASS |
| pushfeed-q6-q14-q15 | Q6g | I4 Apply window | Cancel with nothing pending -> noPending 1310 | PASS |
| pushfeed-q6-q14-q15 | Q6h | I4 Apply window | Apply with nothing pending -> 1310 | PASS |
| pushfeed-q6-q14-q15 | Q6i | I4 Apply window | admin re-proposes | PASS |
| pushfeed-q6-q14-q15 | Q6j | I4 Apply window | admin cancels | PASS |
| pushfeed-q6-q14-q15 | Q14a | I4 duplicate key | AddKey of a live key at a free index -> badKeys 1308 | PASS |
| pushfeed-q6-q14-q15 | Q14b | I4 duplicate key | AddKey at a live index -> 1308 | PASS |
| pushfeed-q6-q14-q15 | Q14c | I4 duplicate key | AddKey of the zero key -> 1308 | PASS |
| pushfeed-q6-q14-q15 | Q14d | I4 duplicate key | AddKey at index 8 -> 1308 | PASS |
| pushfeed-q6-q14-q15 | Q14e | I4 duplicate key | nothing pending after the refusals | PASS |
| pushfeed-q6-q14-q15 | Q14f | I4 duplicate key | CRAFTED | PASS |
| pushfeed-q6-q14-q15 | Q14g | I4 duplicate key | control set (no craft) applies the same AddKey | PASS |
| pushfeed-q6-q14-q15 | Q14h | I4 duplicate key | CRAFTED | PASS |
| pushfeed-q6-q14-q15 | Q15a | I4 2k<=nLive | N=3, k=2 | PASS |
| pushfeed-q6-q14-q15 | Q15b | I4 2k<=nLive | Apply -> badKeys 1308 (2k > nLive + 1 fails) | PASS |
| pushfeed-q6-q14-q15 | Q15c | I4 2k<=nLive | set byte-identical after the refused Apply | PASS |
| pushfeed-q7-age | Q7c | I2/I3 age, future | k0's post is exactly maxAgeSlots (75) old | PASS |
| pushfeed-q7-age | Q7d | I2/I3 age, future | 76 slots old | PASS |
| pushfeed-q7-age | Q7d | I2/I3 age, future | mirror agrees (None) | PASS |
| pushfeed-q7-age | Q7e | I2/I3 age, future | k0's pubTime exactly maxAgeSecs (30 s) old | PASS |
| pushfeed-q7-age | Q7f | I2/I3 age, future | 31 s old | PASS |
| pushfeed-q7-age | Q7g | I2/I3 age, future | future pubTime (+10 s) counts | PASS |
| pushfeed-q7-q8-skips | I3a | I3 whole-tx / skip | price 0 | PASS |
| pushfeed-q7-q8-skips | I3a | I3 whole-tx / skip | price 0 | PASS |
| pushfeed-q7-q8-skips | I3a | I3 whole-tx / skip | price 0 | PASS |
| pushfeed-q7-q8-skips | I3b | I3 whole-tx / skip | price 1e12 + 1 | PASS |
| pushfeed-q7-q8-skips | I3b | I3 whole-tx / skip | price 1e12 + 1 | PASS |
| pushfeed-q7-q8-skips | I3b | I3 whole-tx / skip | price 1e12 + 1 | PASS |
| pushfeed-q7-q8-skips | I3c | I3 whole-tx / skip | conf 500001 > 50 bps of 100e6 | PASS |
| pushfeed-q7-q8-skips | I3c | I3 whole-tx / skip | conf 500001 > 50 bps of 100e6 | PASS |
| pushfeed-q7-q8-skips | I3c | I3 whole-tx / skip | conf 500001 > 50 bps of 100e6 | PASS |
| pushfeed-q7-q8-skips | Q7a | I2/I3 age, future | pubTime = ts + maxFutureSecs + 1 | PASS |
| pushfeed-q7-q8-skips | Q7a | I2/I3 age, future | pubTime = ts + maxFutureSecs + 1 | PASS |
| pushfeed-q7-q8-skips | Q7a | I2/I3 age, future | pubTime = ts + maxFutureSecs + 1 | PASS |
| pushfeed-q7-q8-skips | Q7b | I2/I3 age, future | pubTime = ts - maxAgeSecs - 1 | PASS |
| pushfeed-q7-q8-skips | Q7b | I2/I3 age, future | pubTime = ts - maxAgeSecs - 1 | PASS |
| pushfeed-q7-q8-skips | Q7b | I2/I3 age, future | pubTime = ts - maxAgeSecs - 1 | PASS |
| pushfeed-q7-q8-skips | I3d | I3 whole-tx / skip | policyTag mismatch | PASS |
| pushfeed-q7-q8-skips | I3d | I3 whole-tx / skip | policyTag mismatch | PASS |
| pushfeed-q7-q8-skips | I3d | I3 whole-tx / skip | policyTag mismatch | PASS |
| pushfeed-q7-q8-skips | I3e | I3 whole-tx / skip | several faults | PASS |
| pushfeed-q7-q8-skips | I3e | I3 whole-tx / skip | several faults | PASS |
| pushfeed-q7-q8-skips | I3e | I3 whole-tx / skip | several faults | PASS |
| pushfeed-q7-q8-skips | I3f | I3 whole-tx / skip | conf = cap exactly, pubTime = ts - maxAgeSecs | PASS |
| pushfeed-q7-q8-skips | I3f | I3 whole-tx / skip | conf = cap exactly, pubTime = ts - maxAgeSecs | PASS |
| pushfeed-q7-q8-skips | I3g | I3 whole-tx / skip | price = 1e12, pubTime = ts + maxFutureSecs | PASS |
| pushfeed-q7-q8-skips | I3g | I3 whole-tx / skip | price = 1e12, pubTime = ts + maxFutureSecs | PASS |
| pushfeed-q7-q8-skips | Q8a | I3 replay/same slot | k2 first post (pubTime T0) | PASS |
| pushfeed-q7-q8-skips | Q8a | I3 replay/same slot | k2 first post (pubTime T0) | PASS |
| pushfeed-q7-q8-skips | Q8b | I3 replay/same slot | same key, same slot, newer pubTime | PASS |
| pushfeed-q7-q8-skips | Q8b | I3 replay/same slot | same key, same slot, newer pubTime | PASS |
| pushfeed-q7-q8-skips | Q8b | I3 replay/same slot | same key, same slot, newer pubTime | PASS |
| pushfeed-q7-q8-skips | Q8c | I3 replay/same slot | same key, next slot, older pubTime (replay) | PASS |
| pushfeed-q7-q8-skips | Q8c | I3 replay/same slot | same key, next slot, older pubTime (replay) | PASS |
| pushfeed-q7-q8-skips | Q8c | I3 replay/same slot | same key, next slot, older pubTime (replay) | PASS |
| pushfeed-q7-q8-skips | Q8d | I3 replay/same slot | same key, next slot, equal pubTime | PASS |
| pushfeed-q7-q8-skips | Q8d | I3 replay/same slot | same key, next slot, equal pubTime | PASS |
| pushfeed-q9-q19-tx | Q9a | I3 signer/keyIdx | signer not in the set -> notPusher 1306 | PASS |
| pushfeed-q9-q19-tx | Q9b | I3 signer/keyIdx | key 1 signs as keyIdx 0 -> 1306 | PASS |
| pushfeed-q9-q19-tx | Q9c | I3 signer/keyIdx | keyIdx 8 -> 1306 | PASS |
| pushfeed-q9-q19-tx | Q9d | I3 signer/keyIdx | keyIdx 5 (empty slot, N=3) -> 1306 | PASS |
| pushfeed-q9-q19-tx | Q9e | I3 signer/keyIdx | pusher does not sign -> MissingRequiredSignature | PASS |
| pushfeed-q9-q19-tx | Q19a | I3 other set | key of set B posts a feed of set A (with set B) -> setMismatch 1303 | PASS |
| pushfeed-q9-q19-tx | Q19b | I3 other set | key of set A posts a feed of set B (with set A) -> 1303 | PASS |
| pushfeed-q9-q19-tx | Q19c | I3 other set | key of set A with set B -> 1306 | PASS |
| pushfeed-q9-q19-tx | I3g | I3 whole-tx / skip | feed bytes under another owner -> badFeed 1302 | PASS |
| pushfeed-q9-q19-tx | I3h | I3 whole-tx / skip | feed of 520 B -> 1302 | PASS |
| pushfeed-q9-q19-tx | I3i | I3 whole-tx / skip | uninitialised feed (magics 0) -> 1302 | PASS |
| pushfeed-q9-q19-tx | I3j | I3 whole-tx / skip | tombstoned feed (magic CLSD) -> 1302 | PASS |
| pushfeed-q9-q19-tx | I3k | I3 whole-tx / skip | set bytes under another owner -> badSet 1301 | PASS |
| pushfeed-q9-q19-tx | I3l | I3 whole-tx / skip | the same feed twice in one batch -> aliasedAccounts 109 | PASS |
| pushfeed-q9-q19-tx | I3m | I3 whole-tx / skip | feed passed read-only -> InvalidAccountData | PASS |
| pushfeed-q9-q19-tx | I3n | I3 whole-tx / skip | B = 0 -> badBatch 1317 | PASS |
| pushfeed-q9-q19-tx | I3o | I3 whole-tx / skip | B = 29 -> 1317 | PASS |
| pushfeed-q9-q19-tx | I3p | I3 whole-tx / skip | B = 2 with one feed account -> 1317 | PASS |
| pushfeed-q9-q19-tx | I3q | I3 whole-tx / skip | entry data 1 byte short -> 1317 | PASS |
| pushfeed-q9-q19-tx | I3r | I3 whole-tx / skip | data shorter than the 40 B header -> 1317 | PASS |
| pushfeed-q9-q19-tx | I3s | I3 whole-tx / skip | every refused Post left both feeds byte-identical | PASS |
| pushfeed-q9-q19-tx | I3t | I3 whole-tx / skip | guardian removes key 2 | PASS |
| pushfeed-q9-q19-tx | I3u | I3 whole-tx / skip | removed key posts -> 1306 | PASS |
| pushfeed-q9-q19-tx | I3v | I3 whole-tx / skip | key activeFrom 30000 > clock slot 29999 (ARTIFICIAL | PASS |
| pushfeed-s1-minority | S1a | PF2/PF3/PF13 | every write | PASS |
| pushfeed-s1-minority | S1a | PF2/PF3/PF13 | non-vacuous | PASS |
| pushfeed-s1-minority | S1b | PF2/PF3/PF13 | honest 100.0 / 100.2 (key 2 silent), attackers 99.7 x2 | PASS |
| pushfeed-s1-minority | S1b | PF2/PF3/PF13 | PF3 holds | PASS |
| pushfeed-s2-stale | S2a | stale quorum | phase 1 | PASS |
| pushfeed-s2-stale | S2b | stale quorum | the last write is at slot 30120 = last post of keys 2..4 (30045) + maxAgeSlots (75) | PASS |
| pushfeed-s2-stale | S2c | stale quorum | the record froze with publishSlot 30045 (oldest agreeing post) and lastAggSlot 30120 | PASS |
| pushfeed-s2-stale | S2d | stale quorum | mirror == chain on every phase-2 post | PASS |
| pushfeed-s2-stale | S2e | stale quorum | adapter cranks land through slot 30191 (<= publishSlot + 150) and fail feedStale 300 from 30196 on (each round checked) | PASS |
| pushfeed-s2-stale | S2g | stale quorum | one key back gives 3 fresh agreeing posts | PASS |
| pushfeed-s2-stale | S2h | stale quorum | publishSlot never went backwards over all three phases | PASS |
| pushfeed-s2-stale | S2i | stale quorum | adapter crank accepted again | PASS |
| pushfeed-s3-differential | S3a | differential | on-chain feed state, set keys and EVT_SKIP codes == mirror after every action of every seed | PASS |
| pushfeed-s3-differential | S3b | differential | non-vacuous | PASS |
| pushfeed-s4-adapter | I6a | I6 owner pin | adapter cfg | PASS |
| pushfeed-s4-adapter | Q18a | I6 adapter parse | before any quorum the record (price 0, publishSlot 0) is stale for Toly's parser -> feedStale 300 | PASS |
| pushfeed-s4-adapter | S4a | I6 end to end | quorum record (105e6, 10000, 10000) | PASS |
| pushfeed-s4-adapter | Q18b | I6 adapter parse | adapter crank on the PushFeed record lands | PASS |
| pushfeed-s4-adapter | Q18c | I6 adapter parse | empty market snaps | PASS |
| pushfeed-s4-adapter | S4b | I6 end to end | alice long 5 / bob short 5 at the PushFeed mark | PASS |
| pushfeed-s4-adapter | S4c | I6 end to end | crank toward 110 | PASS |
| pushfeed-s4-adapter | S4d | I6 end to end | mark moved exactly one Core clamp step (5 bps of 105e6 = 52,500) | PASS |
| pushfeed-s4-adapter | S4e | I6 end to end | guardian pauses the feed | PASS |
| pushfeed-s4-adapter | Q11/S4f | I5 pause | crank the slot after the pause -> feedStale 300 (publishSlot 0) | PASS |
| pushfeed-s4-adapter | S4g | I6 end to end | posts while paused do not revive the record -> 300 | PASS |
| pushfeed-s4-adapter | S4h | I6 end to end | guardian unpauses | PASS |
| pushfeed-s4-adapter | S4i | I6 end to end | unpaused but no new quorum yet -> 300 | PASS |
| pushfeed-s4-adapter | S4i | I6 end to end | mark unchanged through the pause | PASS |
| pushfeed-s4-adapter | S4j | I6 end to end | next quorum after unpause | PASS |
| pushfeed-s4-adapter | S4k | I6 end to end | crank accepted again | PASS |
| pushfeed-s4-adapter | S4l | I6 end to end | mark moved one clamp step | PASS |
| pushfeed-s4-adapter | S4m | I6 end to end | crank at publishSlot + 150 (adapter maxAge) lands | PASS |
| pushfeed-s4-adapter | S4n | I6 end to end | crank at publishSlot + 151 -> 300 | PASS |
| pushfeed-s4-adapter | I6b | I6 owner pin | CRAFTED | PASS |
| pushfeed-setparams | P0a | SetParams refusals | stranger Propose -> 1304 | PASS |
| pushfeed-setparams | P0b | SetParams refusals | SetParams outside the canon (band 101) -> 1307 at Propose | PASS |
| pushfeed-setparams | P0c | SetParams refusals | unknown Propose kind 5 -> 1307 | PASS |
| pushfeed-setparams | P1a | I4 SetParams lower k | Propose SetParams(k 4 -> 3) | PASS |
| pushfeed-setparams | P1a | I4 SetParams lower k | pending kind 2 with the param block | PASS |
| pushfeed-setparams | P1b | I4 SetParams lower k | k=4 still in force one slot before the delay | PASS |
| pushfeed-setparams | P1c | I4 SetParams lower k | Apply one slot early -> 1311 | PASS |
| pushfeed-setparams | P1d | I4 SetParams lower k | Apply SetParams | PASS |
| pushfeed-setparams | P1e | I4 SetParams lower k | params = prev = k 3 block, nothing pending | PASS |
| pushfeed-setparams | P1f | I4 SetParams lower k | with k=3 the next post writes (3 fresh agreeing posts) | PASS |
| pushfeed-setparams | P2a | I4 SetParams keysOk | Propose SetParams(k 2) with nLive 5 (2k <= nLive) lands | PASS |
| pushfeed-setparams | P2b | I4 SetParams keysOk | Apply -> 1308 (keysOk re-checked) | PASS |

435 rows, 435 PASS, 0 FAIL

