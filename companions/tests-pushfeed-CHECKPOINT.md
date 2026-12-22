# CHECKPOINT — PushFeed on-chain tests (job 1222-033215-a66d, lead pushfeed-build)

Task: LiteSVM (live mainnet features) suite for the PushFeed ELF: SPEC §15 Q1-Q19 + S1-S4 + batch; report tests-pushfeed-REPORT.md.

## Done
- 03:40 read PushFeed.lean, client/pushfeed.ts, SPEC v2, BUILD-NOTES, harness (world/scenario/elfs/feedrelay/buffertranche), Toly OracleAdapter a653dcf.
- 03:55 driver tools/scenario-harness/src/addons/pushfeed.rs (builders, parsers, log64 reader, model mirror `aggregate` + `entry_faults`,
  PfStack deploy incl. upgradeable-loader programdata + InitRoot, AdapterMarket for Toly's adapter, splitmix RNG). Not compiled yet.

- 04:20 f185bb61 ELF build failed (lean-svm#60 dynCtor); lead fixed in ea13352a, cherry-picked here as 31f6a3a0 (codegen-only:
  one tail call per loop). Tests written: tests/pushfeed_{init,quorum,post,admin,pause,adapter,s1_minority,s3_differential}.rs.

## Running
- wait-file on the lead's ELF (~/leanmig/lanes/pushfeed-build/wt/companions/build/percolator_pushfeed.so).
- heavy pf-tests-compile2: cargo test --no-run -> companions/logs/pf-compile2.log.

## Next
1. tests/pushfeed_*.rs; 2. certified.tsv row once the ELF hash is known; 3. cargo test through heavy; 4. report.

## Open questions
- none yet
