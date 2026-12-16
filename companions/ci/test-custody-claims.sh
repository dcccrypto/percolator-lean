#!/bin/bash
# CI (lane lean-custody-fix9): negative tests of the custody claim check (council lean-custody-r9 Attacker probes P1-P7).
set -euo pipefail; cd "$(dirname "$0")/.."; python3 -I ci/test-custody-claims.py
