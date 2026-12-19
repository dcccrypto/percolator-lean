#!/bin/bash
# Summary of a GREEN BufferTranche v7 run set for ci/btranche-evidence.txt (lane beta/bt-text r13). Reads the <prefix>-<suite>.result files that
# run-btranche-r13.sh wrote, runs the client unit test, and writes e2e/out/<name>.txt in the format ci/check-btranche-elf.sh checks.
# Usage: summarize-btranche-r13.sh <runs-dir> <prefix> <summary-name> <bt.so>        (refuses a suite that is not exit 0 / N ok / 0 failed)
set -euo pipefail
R=$1; PFX=$2; NAME=$3; SO=$4
cd "$(dirname "$0")"; C=$(cd .. && pwd)
TSX=$C/node_modules/.bin/tsx; [ -x "$TSX" ] || TSX=$HOME/leanmig/e2e/stack/node_modules/.bin/tsx
CI=${CI_BUILD:-$HOME/leanmig/companions-int/build}
OUT=out/$NAME.txt
u=$(mktemp); $TSX btranche-client-unit.ts > "$u" 2>&1 || { cat "$u"; echo "client unit test failed"; exit 1; }
{
  echo "== client-unit | $(tail -1 "$u")"
  for s in main f3 f4 f5 f6 f7 f8 f9; do
    case $s in main) t=btranche-e2e; lab=v7main;; *) t=btranche-findings${s#f}-e2e; lab=$s-v7;; esac
    res=$R/$PFX-$s.result; [ -f "$res" ] || { echo "missing $res" >&2; exit 1; }
    grep -qE "exit 0 \\| .*: [0-9]+ ok / 0 failed" "$res" || { echo "suite $s is not GREEN: $(cat "$res")" >&2; exit 1; }
    line=$(grep -aE "E2E[^:]*: [0-9]+ ok / 0 failed" "$R/$PFX-$s.stdout" | tail -1)
    echo "== $lab ($t) | $line | run btranche-$PFX-$s (test $t.ts $(shasum -a 256 $t.ts | cut -c1-16))"
  done
  echo "# lane beta/bt-text r14 (19 Dec 2026, re-run after the r13 pre-review fixes): BufferTranche v7 (deposit price guard 1090, cfg version 7). Every suite ran on surfpool 1.10.0 with the LIVE mainnet feature set (tools/live-svm/features/surfpool-flags.sh mainnet), ABI 7, Core d8dee78 build, runner e2e/run-btranche-r13.sh. f9 = the guard rows: GREEN here; RED on the r12 ELF 220b441f for the r13 f9 file 1a48b865 (e2e/out/btranche-r13-f9-red-r12elf.txt), not re-run on the r14 f9 file."
  echo "client: client/btranche.ts $(shasum -a 256 ../client/btranche.ts | cut -c1-16)"
  echo "ELFs: v7 $(shasum -a 256 "$SO" | cut -c1-16) launcher $(shasum -a 256 $CI/percolator_launcher.so | cut -c1-16) relay $(shasum -a 256 $CI/percolator_feed_relay.so | cut -c1-16)"
} > "$OUT"
cat "$OUT" | cut -c1-220
