#!/bin/bash
# CI (lane lean-launcher-fix14, council lean-launcher-r14 G4/G7): the launcher claim check (header of ci/launcher_claims.py) and its negative tests.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I ci/launcher_claims.py check
./ci/test-launcher-claims.sh   # negative tests: 9 injected defects must each be refused
