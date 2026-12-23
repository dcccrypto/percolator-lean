#!/bin/bash
# CI (lane lean-launcher-fix14, council lean-launcher-r14 G4/G7): the launcher claim check (header of ci/launcher_claims.py), its negative tests,
# and (lane lean-launcher-fix16, council lean-launcher-r16 G7) the single-source grep over its scoped files.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I ci/launcher_claims.py check
./ci/test-launcher-claims.sh   # negative tests: each defect injected by that script must be refused
./ci/check-launcher-single-source.sh > /tmp/launcher-single-source.log || { cat /tmp/launcher-single-source.log; exit 1; }   # one statement per guarantee; hits listed in the log
./ci/test-launcher-single-source.sh > /tmp/launcher-single-source-neg.log || { cat /tmp/launcher-single-source-neg.log; exit 1; }   # negative tests: injected restatements are refused
