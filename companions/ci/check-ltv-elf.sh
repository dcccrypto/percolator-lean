#!/bin/bash
# CI (council lean-ltv-r2 #3, Clerk-Skeptic): rebuild + certify the LongTailVault ELF with the pinned recipe (build-ltv.sh,
# lean-svm --certify) and compare its sha256 with ci/ltv-elf-hashes.txt (the ELF the e2e evidence was produced with), so the
# LTV e2e counts are tied to a reproducible binary. v5 (lane lean-ltv-fix3): the LTV e2e runs on the head FeedRelay (1269e52b,
# ci/feedrelay-elf-hashes.txt), the RC v3 exit-lane TEST fixture (make-rc-exitlane-fixture.sh, 8f5ef255) and stock RC v3 (8feb7658);
# the e2e prints the sha256 of every ELF it deploys and of the test file it runs. v6 (lane lean-ltv-fix4, PROD-017): ELF c3709199, evidence
# e2e/ltv-findings4-e2e.ts + e2e/ltv-selfattack4-e2e.ts on the same pins; the dormant exit-lane code = variant LtvLaneOn, which rebuilds to the v5 ELF b1d0b280.
# v7 (lane ltv-rcv8, council lean-ltv-r6 veto A2, PROD-027): ELF 417a8ef0 (creator lock 1128, RC v8 cfg only 1129); evidence = e2e/v8/ltv-rcv8-e2e.ts and ltv-rcv8-edge-e2e.ts on RC v8c 54f02ed6 (ci/ltv-evidence.txt).
# v7 LOW-1 (beta-accept, joint with RC v8d 02e3b533): ELF 202cdb29 (a closed bound market is read as RESOLVED); evidence = e2e/v8/ltv-rcv8-close-e2e.ts + the main and edge suites (ci/ltv-evidence.txt, v8d block).
# #392 (lane addons-392-1223, PR #59): ELF bb2fbf4d = 202cdb29 + `requireFunded` (root, cfg, rcfg, lpPfl, mkt, FeedRelay cfg); evidence in ci/ltv-evidence.txt (#392 block); the blocks above are historical, bound to their own ELFs.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-ltv.sh | tee /tmp/elf-ltv.log
grep -q "refinement   : CERTIFIED" /tmp/elf-ltv.log || { echo "FAIL: LongTailVault ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/ltv-elf-hashes.txt
