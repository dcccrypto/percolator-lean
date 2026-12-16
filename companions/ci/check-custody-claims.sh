#!/bin/bash
# CI (lane lean-custody-fix10): the ADVISORY custody claim lint v3 (prose lock, row catalogue, evidence ids, in-text cites). It does not judge meaning.
# What it checks and does not check: header of ci/custody_claims.py; negative tests in ci/test-custody-claims.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I ci/custody_claims.py check
