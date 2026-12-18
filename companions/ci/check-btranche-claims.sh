#!/bin/bash
# CI (lane beta/bt-text, council lean-buffertranche-r10 #3/#5): BufferTranche claims check (deny-by-default; header of ci/btranche_claims.py) and its negative tests.
# No Lean build: it reads Companions/BufferTranche*.lean, client/btranche.ts and docs/btranche-design.md as text.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I ci/btranche_claims.py check
python3 -I ci/test-btranche-claims.py
