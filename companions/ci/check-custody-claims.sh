#!/bin/bash
# CI (lane lean-custody-fix9, council lean-custody-r9 #1): the custody claim rule v2 (prose lock, row catalogue, tag + topic checks).
# The rules are in the header of ci/custody_claims.py; negative tests (the r9 Attacker's probes P1-P7) in ci/test-custody-claims.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I ci/custody_claims.py check
