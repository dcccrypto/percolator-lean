# CHECKPOINT — PushFeed on-chain tests (job 1222-033215-a66d, lead pushfeed-build)

Task: LiteSVM (live mainnet features) suite for the PushFeed ELF: SPEC §15 Q1-Q19 + S1-S4 + batch; report tests-pushfeed-REPORT.md.

## Done
- 03:40 read PushFeed.lean, client/pushfeed.ts, SPEC v2, BUILD-NOTES, harness (world/scenario/elfs/feedrelay/buffertranche), Toly OracleAdapter a653dcf.
- 03:55 driver tools/scenario-harness/src/addons/pushfeed.rs (builders, parsers, log64 reader, model mirror `aggregate` + `entry_faults`,
  PfStack deploy incl. upgradeable-loader programdata + InitRoot, AdapterMarket for Toly's adapter, splitmix RNG). Not compiled yet.

- 04:20 f185bb61 ELF build failed (lean-svm#60 dynCtor); lead fixed in ea13352a, cherry-picked here as 31f6a3a0 (codegen-only:
  one tail call per loop). Tests written: tests/pushfeed_{init,quorum,post,admin,pause,adapter,s1_minority,s3_differential}.rs.

- 05:00 lead ee11ed706 certifies (ELF 25caedb9, 48248 B), cherry-picked as d9863b1c2; ELF copied to companions/build; certified.tsv draft row.
- 05:30 run1 (logs/pf-run1.log): 23 tests, only S3b non-vacuity failed (generator too tame) -> tuned S3 (40 steps, more gaps/outliers).
- 06:10 run2 = lead check command minus test -f (logs/pf-run2.log): EXIT 0, 23/23 ok, 397 rows PASS, S3 0 mismatches / 11,913 steps (v1 ELF 25caedb9; on v1.1: 12,000 steps, 11,011 landed).
- 06:40 added tests/pushfeed_auth.rs (signer / writable / short data / scope / rollback sweep); report drafted (tests-pushfeed-HEAD.md + rows.py).

- 07:30 auth sweep passes (logs/pf-auth4.log, 38 rows; O9 split so the propose+cancel is checked separately). Lead decision: BATCH_MAX 28 stays, pusher splits by tx size (~26); recorded as a known limit. REPORT.md assembled (435 rows PASS).

## Running
- final lead check command -> logs/pf-check-final.log.

## Next
1. RESULT.json.

## Open questions
- none (batch cap decided by the lead).
