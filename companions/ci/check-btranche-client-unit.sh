#!/bin/bash
# CI (lane beta/bt-text r13, council lean-buffertranche-r12 #3): run the offline BufferTranche client unit test (e2e/btranche-client-unit.ts) on every PR.
# It needs node + the packages of companions/package.json (`npm ci`), and NOT the local percolator-cli: client/btranche.ts imports four chain decoders
# (parseInsPool, parseModuleInsReceipt, deriveInsPool, parseMarket) from ../../work/percolator-cli-local, a checkout that only exists on the lead's machine.
# The unit test decodes no account, so when that directory is absent this script creates STUBS of those modules (each export throws if it is called)
# for the run and removes them afterwards. A real checkout is never touched. The rows u13 (issuer powers by allowFreeze), u15 (scope items), u16-u21 (v7
# deposit guard and minShares) cover what the lexical prose lock cannot: that a REQUIRED disclosure is actually shown, and the right way round.
set -euo pipefail
cd "$(dirname "$0")/.."
L=../work/percolator-cli-local/src/lean
made=0
if [ ! -e "$L/insurance-module.ts" ] && [ ! -e ../work ]; then
  made=1; mkdir -p "$L"
  cat > "$L/insurance-module.ts" <<'EOS'
const no = (n: string) => (..._a: unknown[]): never => { throw new Error(`stub ${n}: the client unit test decodes no account`); };
export const parseInsPool = no("parseInsPool"), parseModuleInsReceipt = no("parseModuleInsReceipt"), deriveInsPool = no("deriveInsPool");
EOS
  cat > "$L/parsers.ts" <<'EOS'
export const parseMarket = (..._a: unknown[]): never => { throw new Error("stub parseMarket: the client unit test decodes no account"); };
EOS
  trap 'rm -rf ../work' EXIT
fi
[ -d node_modules/@solana/web3.js ] || npm ci --ignore-scripts --no-audit --no-fund
out=$(node_modules/.bin/tsx e2e/btranche-client-unit.ts 2>&1) || { echo "$out"; echo "FAIL: btranche client unit test"; exit 1; }
echo "$out" | tail -4
echo "$out" | grep -qE "^BTRANCHE CLIENT UNIT: [0-9]+ ok / 0 failed" || { echo "FAIL: no GREEN summary line"; exit 1; }
for r in u13 u15 u16 u19 u21 u22 u23 u24; do echo "$out" | grep -q "^ok   $r\." || { echo "FAIL: row $r did not run green"; exit 1; }; done
echo "OK: BufferTranche client unit test GREEN (stubbed percolator-cli decoders: $made)"
