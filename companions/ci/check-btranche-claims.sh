#!/bin/bash
# CI (lane beta/bt-text, council lean-buffertranche-r10 #3/#5): BufferTranche claims check (deny-by-default; header of ci/btranche_claims.py) and its negative tests.
# No Lean build: it reads Companions/BufferTranche*.lean, client/btranche.ts and docs/btranche-design.md as text.
set -euo pipefail
cd "$(dirname "$0")/.."
# r14 (council r13 MED-1): `check` also compares the Python lexer with the real TypeScript scanner (ci/btranche_tsscan.mjs, typescript pinned in package.json); needs node
[ -f node_modules/typescript/lib/typescript.js ] || npm ci --ignore-scripts --no-audit --no-fund
python3 -I ci/btranche_claims.py check
python3 -I ci/test-btranche-claims.py
python3 -I ci/check-btranche-guard-model.py   # TESTED, not PROVEN: the UInt64 steps of requirePriceGuard against the exact model (r14, pre-review v7 MED-2)
[ -n "${DEVNET_TRACK:-}" ] && echo 'devnet track: the committed e2e runs belong to the release program and are checked on int/lean-1217, not here' || python3 -I ci/test-btranche-evidence.py   # r16b (council r14 #2): the evidence binding refuses 16-hex prefixes and summaries its raw results do not back
