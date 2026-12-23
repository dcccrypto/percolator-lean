#!/bin/bash
# CI (lane lean-launcher-fix14, council lean-launcher-r14 note 4): the launcher CLIENT identity mutants run in CI. Pure TypeScript, no cluster.
# 1. make-client-mutants-launcher.sh regenerates the 10 mutant files from client/launcher.ts; they must equal the files in the git index
#    (git diff, in a checkout: CI's index is HEAD; a new untracked generated file is not compared);
# 2. the head unit suites (identity rows, and e2e/launcher-client16-unit.ts: the reason strings) pass and each of the 9 unit mutants fails its named rows (cl_noident needs a cluster: e2e only, not here).
# tsx and @solana/web3.js: $TSX, or ./node_modules (installed here at the pinned versions when missing).
set -euo pipefail
cd "$(dirname "$0")/.."
if [ -z "${TSX:-}" ]; then
  if [ ! -x node_modules/.bin/tsx ] || [ ! -d node_modules/@solana/web3.js ]; then
    command -v npm >/dev/null || { echo "ERROR: npm not found (client mutants need node)"; exit 1; }
    npm install --no-save --no-package-lock --no-audit --no-fund tsx@4.21.0 @solana/web3.js@1.98.4 > /tmp/lcm-npm.log 2>&1 || { tail -5 /tmp/lcm-npm.log; exit 1; }
  fi
  export TSX=$PWD/node_modules/.bin/tsx
fi
./make-client-mutants-launcher.sh > /dev/null   # generate only
GEN="client/launcher_mut_*.ts e2e/launcher-client12-cm-*-unit.ts e2e/launcher-findings12-cm-noident-e2e.ts"
if [ -d .git ] || git rev-parse --git-dir > /dev/null 2>&1; then
  git diff --quiet -- $GEN || { echo "FAIL: committed client mutant files differ from the ones generated from client/launcher.ts"; git diff --stat -- $GEN; exit 1; }
fi
./make-client-mutants-launcher.sh run
