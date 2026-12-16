#!/bin/bash
# CI (lanes lean-custody-fix9, fix10): negative tests of the advisory custody claim lint (r9 probes P1-P7, r10 forms P8-P11).
set -euo pipefail; cd "$(dirname "$0")/.."; python3 -I ci/test-custody-claims.py
