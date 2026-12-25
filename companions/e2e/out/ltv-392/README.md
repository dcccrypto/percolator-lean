# LTV e2e on new vs previous LTV ELF (2026-12-24, local simnet ports 24500/24510)
Runs: bin/chain.sh A|B. Raw logs with sha256 header of every ELF/test/client file: logs/{A,B}-<suite>.log.
Common: RC 7abe31df (elfs-new/risk_controller.so), relay 0aff61bf (wt/companions/tools/scenario-harness/elfs/feed_relay.so = base ci/feedrelay-elf-hashes.txt), Core elf-bp 19499573 (CORE_LEN=114000).
A = LTV bb2fbf4d (final; an earlier run on a build with other Core imports, 2422e01c, was repeated). B = LTV 1ffababe (control).

| Suite | A ok/failed/info | B ok/failed/info | failing rows | A == B |
|---|---|---|---|---|
| ltv-rcv8-e2e (main) | 155 / 0 / 19 | 155 / 0 / 19 | none | yes (row ids and statuses identical) |
| ltv-rcv8-edge-e2e | 136 / 0 / 54 | 136 / 0 / 54 | none | yes |
| ltv-rcv8-close-e2e | 38 / 0 / 3 | 38 / 0 / 3 | none | yes |

All six runs exit 0 (GREEN). Counts equal the v8d/v8h expectations in ci/ltv-evidence.txt (155/136/38).

## Claims
- VERIFIED: A and B pass all three suites with 0 failed; rows identical by id/status (diff of ok/info/FAIL row ids).
- VERIFIED: each log header shows the ELF shas used; the runner's own "LTV_SO" line inside each log confirms the deployed LTV.
- VERIFIED: legacy ltv-e2e not run (per instruction).
- DEVIATION: all three suites used e2e/v8/e2e-ltv-rcv8-close.sh (identical to e2e-ltv-rcv8.sh except PID-safe cleanup, no pkill by pattern, and default TEST). Not e2e-ltv-rcv8.sh itself, to honour "no pkill".
- DEVIATION: Core is elf-bp 19499573 (114000 B), not the runner default bp1223 fd9db8c6; earlier lanes' deploy-runbook runs used a different Core (a79323f1), so counts matching is evidence of Core-independence, not of identical setup.
- NOT TESTED / UNVERIFIED: the #392 requireFunded behaviour itself (an unfunded FeedRelay cfg refused at InitVault) is not exercised by these suites; the suites show only no regression. Relay is the base relay 0aff61bf, not the new elfs-new relay 8a3fb481.
- Runner scratch output also under wt/companions/e2e/out/ltvrc-evr2-* (generated output, not source).
