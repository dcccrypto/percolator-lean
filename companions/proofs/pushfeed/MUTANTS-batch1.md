# PushFeed survivor mutants: report (job 1222-082929-0804)
Branch wk/1222-082929-0804 (off 35cfec724). New file: `companions/tools/scenario-harness/tests/pushfeed_mutsurv.rs` (8 rows, tests only; PushFeed.lean, proofs, ELFs, generator untouched).
Survivors taken: 20 at start + 12 that appeared at kill-v11.tsv row 121 (last row read: 120GD; the loop was still running, 142 mutant ELFs exist; rows after 120GD were NOT seen).

## Verdicts
Kill command (per mutant): `SCENARIO_ELF_OVERRIDE=pushfeed=~/leanmig/lanes/pushfeed-build/wt/companions/build/pf-mut/Gm<id>.so ~/orch-lab/bin/heavy run --prio 5 --name pfsurv-m<id> --mem 8 -- cargo test --release --test pushfeed_mutsurv` (CARGO_TARGET_DIR=...cargo-target-surv) -> exit 101, the named test FAILED on the named row, the other 7 pass.
Test file lines: m1 :31, m2 :56, m3 :82, m4 :115, m5 :138, m6 :159, m7 :190, m8 :228.

| id | site | verdict | detail |
|---|---|---|---|
| 013CMP | paramsCanon k<=8 -> <8 | KILLED-NEW | pushfeed_ms_m1_canon_k8; fails M1a (InitSet k=8,N=8 gives 1307, v1.1 gives 1308), M1c (Propose k=8 refused) |
| 024CMP | keysOk k<=nLive -> < | KILLED-NEW | pushfeed_ms_m2_readd_removed_key; M2c: Apply at nLive 2 = k reverts 1308 (v1.1 lands). Reachable: RemoveKey is allowed below k |
| 045IT | liveKeyDupLoop live==1 forced | KILLED-NEW | same test; M2b: re-adding a removed key (dead entry keeps its bytes) reverts 1308 |
| 025GD | checkRoot owner | KILLED-NEW | pushfeed_ms_m3_forged_root M3a: root owned by another program with attacker as admin/guardian: Propose AddKey and RemoveKey land |
| 026GD | checkRoot size | KILLED-NEW | M3b: program-owned 200 B root copy accepted |
| 027GD | checkRoot magic | KILLED-NEW | M3c (magic 0, attacker admin) accepted; M3d (zeroed 192 B, creatable by anyone) gives 1304 instead of 1300 |
| 029GD | checkSet size | KILLED-NEW | pushfeed_ms_m4_forged_set_size: 641 B set copy: RemoveKey lands, Post gives 1306 instead of 1301 |
| 034GD | checkFeed PFDA magic | KILLED-NEW | pushfeed_ms_m5_forged_feed_magic2: Post to a feed with bytes 32..36 = 0 lands instead of 1302 |
| 005CMP | countsU price>0 -> >=0 | KILLED-NEW | pushfeed_ms_m6_zero_price_stored_post: two injected price-0 posts count, record written (price 0, aggCount 1) |
| 068CMP | aggregateFeed k<=8 -> <8 | KILLED-NEW | pushfeed_ms_m7_injected_k M7a: injected k=8, first post reverts 1307 |
| 069GD | aggregateFeed k==0 return | KILLED-NEW | M7c: injected k=0: a single post is written as median (price 100e6, aggCount 1) |
| 113GD | postChain `b<5` return | KILLED-NEW | pushfeed_ms_m8_batch_sizes_4_to_7: B=4 with 6 accounts reverts 1317 |
| 117GD | postChain `b<7` return | KILLED-NEW | same, B=6 with 8 accounts reverts 1317 |
| 119GD | postChain `b<8` return | KILLED-NEW | same, B=7 with 9 accounts reverts 1317 |
| 003CMP | countsU `nowTs<=pubTime` -> `<` | EQUIVALENT | at nowTs == pubTime the second disjunct `nowTs - pubTime <= maxAgeSecs` is `0 <= x`, true for every UInt64 (PushFeed.lean:234). Result identical for all inputs |
| 089CMP | skipCode same op | EQUIVALENT | same argument at PushFeed.lean:484 |
| 010CMP | withinU `x<=m` -> `<` | EQUIVALENT | at x == m both branches compute 0 (`m-x` vs `x-m`), :240 |
| 055CMP | medLoop `x<best` -> `<=` | EQUIVALENT | tie replaces `best` by an equal value, :376 |
| 066CMP | minLoop `<` -> `<=` | EQUIVALENT | same, :444 |
| 076CMP | `minS<prevS` -> `<=` | EQUIVALENT | on a tie both arms give the same value, :468 |
| 043IT | liveKeyDupLoop `i != skip` forced | EQUIVALENT | all three callers pass skip = KEYS_MAX (:823, :938, :1006) and the loop only runs for i < KEYS_MAX (:343), so `i != skip` is always true |
| 056IT | collectLoop `if ok` forced | EQUIVALENT (CU only) | the extra stores go to slot nF (<= i <= 7, in bounds), which a later ok entry overwrites or which is >= final nF; every later reader (cntLeLoop, medLoop, bandLoop, minLoop, :451-:467) is bounded by n = nF |
| 060IT | bandLoop `if inBand` forced | EQUIVALENT (CU only) | same argument for aConfs/aSlots with nA; readers bounded by nA (:462-:466) |
| 070GD | aggregateFeed `nF<k` return deleted | EQUIVALENT (CU only) | nA <= nF (bandLoop counts a subset of the nF entries), so `nA < k` at :463 returns 0 whenever nF < k, before any account write; with nF = 0 lowerMedianU(n=0) is total (no fault); only scratch-stack stores happen in between |
| 106GD 108GD 110GD 112GD 114GD 116GD 118GD 120GD | postChain `n >= 3+j` guards | EQUIVALENT | postChain's only caller is handlePost (:692), which requires `b >= 1` (:678) and `n >= 2 + b` (:679); step j runs only if b >= j+1, hence n >= 3+j. The guards are deliberate redundancy for lean-svm's per-step account bound (comment above postChain) |

OPEN: none of the 32 survivors read. Rows after 120GD in kill-v11.tsv: not read (loop still running when I finished).

## Evidence classes
- TESTED: every KILLED-NEW row: passes on the head ELF, fails on its mutant ELF (command above). Full run, head ELF `elfs/pushfeed.so` (sha256 0dff700f...): `cargo test --release pushfeed` -> exit 0, 33 passed, 0 failed (25 old + 8 new).
- PROVEN: nothing by kernel. The EQUIVALENT arguments are by reading the Lean source at the cited lines; none was run against the mutant ELFs by me (the kill loop's own SURVIVED result on the old suite is consistent with them).
- ASSUMED: (a) injected-state rows (M3, M4, M5, M6, M7) model accounts that cannot exist on chain: only the owning program writes a program-owned account and v1.1 writes none of these states (price 0 with current gen is refused by skipCode; k in {0, 8, 9} cannot be stored because InitSet/Tighten/Apply need `k+1 <= nKeys <= 8` and canon k>=2; sizes are fixed by InitSet/InitFeed/InitRoot). M3a (foreign-owned root) and M3d (zeroed program-owned 192 B) are attacker-constructible without any program write, so 025/027 are real forged-account defences; 026, 029, 034, 005, 068, 069 are defence in depth. (b) checkRoot has no PDA-address check by design (root is identified by owner+size+magic), so the owner row is load-bearing.
- UNRESOLVED: survivors that appear after kill-v11 row 121; exact CU is not asserted by any row, so the "CU only" equivalences stay unobservable by tests.
