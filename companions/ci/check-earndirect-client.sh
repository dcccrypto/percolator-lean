#!/bin/bash
# CI: the EarnDirect TypeScript client builds the same bytes and quotes as the Rust driver of the scenario tests (client/earn-direct.vectors.txt). Offline.
set -euo pipefail; cd "$(dirname "$0")/.."
[ -d node_modules/@solana/web3.js ] || npm ci --ignore-scripts --no-audit --no-fund
node_modules/.bin/tsc --noEmit --strict --target es2022 --module nodenext --moduleResolution nodenext --skipLibCheck --types node client/earn-direct.ts
out=$(node_modules/.bin/tsx e2e/earn-direct-client-unit.ts 2>&1) || { echo "$out"; exit 1; }
echo "$out" | tail -1; grep -qE "^EARN DIRECT CLIENT UNIT: [0-9]+ ok / 0 failed" <<< "$out"
