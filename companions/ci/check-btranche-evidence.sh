#!/bin/bash
# BufferTranche evidence binding (r16b, council lean-buffertranche-r14 #2; r16c, council r15 #3). Called by ci/check-btranche-elf.sh after the ELF in
# ci/btranche-elf-hashes.txt has been rebuilt, certified and matched; ci/test-btranche-evidence.py runs it on broken copies (each must be refused).
# What it is: a CONSISTENCY check of a builder-written summary against the builder-written raw files it names, all committed. It is not an attestation:
# whoever writes the raw files can write a consistent set. What it rules out: a summary that does not match its raw files, the test files and the
# client now in the repo, or the pinned ELF.
# Rules, for each committed summary in the list (default ci/btranche-evidence.txt):
#  - `ELFs: v7 <sha256>` is the pinned ELF, `client: client/btranche.ts <sha256>` is the client now, `runs: <dir>` names the raw run directory;
#  - the nine `== ` lines are exactly: one client-unit line and one line per suite of the fixed table SUITES below, each suite once, with its own test file;
#  - every suite line is `== <label> (<test>) | <summary> | run <prefix>-<suite> (test <test>.ts <sha256>)`, one <prefix> for all eight, the sha256 equal
#    to the test file now, and <summary> ending in `N ok / 0 failed`;
#  - its raw `<dir>/<run>.result` is exactly the one line `<run>: exit 0 | <summary> | test <test>.ts <sha256> | client <sha256> | elf <sha256> | rows failed: `
#    (same summary, same test sha, the client and ELF above, no failed row), and `<dir>/<run>.stdout` has <summary> as a full line and no `FAIL ` row;
#  - the client-unit line's two counts are full lines of `<dir>/client-unit.log`, whose first line is `client: client/btranche.ts <sha256>` (the client above).
set -euo pipefail
cd "$(dirname "$0")/.."
LIST=${1:-ci/btranche-evidence.txt}
SUITES="v7main:main:btranche-e2e f3-v7:f3:btranche-findings3-e2e f4-v7:f4:btranche-findings4-e2e f5-v7:f5:btranche-findings5-e2e f6-v7:f6:btranche-findings6-e2e f7-v7:f7:btranche-findings7-e2e f8-v7:f8:btranche-findings8-e2e f9-v7:f9:btranche-findings9-e2e"
H=$(cut -d" " -f1 ci/btranche-elf-hashes.txt)
[ ${#H} = 64 ] || { echo "FAIL: ci/btranche-elf-hashes.txt has no full sha256"; exit 1; }
CS=$(shasum -a 256 client/btranche.ts | cut -d" " -f1)
fail() { echo "FAIL: $f: $*"; exit 1; }
while read -r f; do [ -z "$f" ] && continue; [ -f "$f" ] || { echo "FAIL: evidence $f missing"; exit 1; }
  grep -q "^ELFs: v7 $H " "$f" || fail "not produced with the pinned v7 ELF $H (full sha256)"
  grep -qx "client: client/btranche.ts $CS" "$f" || fail "not run with the current client/btranche.ts (full sha256 $CS)"
  RUNS=$(sed -n 's/^runs: //p' "$f"); [ -n "$RUNS" ] && [ -d "$RUNS" ] || fail "names no raw run directory (runs: <dir>)"
  [ "$(grep -c '^== ' "$f")" = 9 ] || fail "$(grep -c '^== ' "$f") '== ' lines (want 8 suites + client-unit)"
  pfx=""
  for e in $SUITES; do L=${e%%:*}; r=${e#*:}; S=${r%%:*}; T=${r#*:}
    [ "$(grep -c "^== $L " "$f")" = 1 ] || fail "suite $L: $(grep -c "^== $L " "$f") lines (want 1)"
    ln=$(grep "^== $L " "$f")
    [[ "$ln" =~ ^==\ $L\ \($T\)\ \|\ (.*:\ [0-9]+\ ok\ /\ 0\ failed)\ \|\ run\ ([A-Za-z0-9]+)-$S\ \(test\ $T\.ts\ ([0-9a-f]{64})\)$ ]] || fail "suite line $L is not '== $L ($T) | <N ok / 0 failed> | run <prefix>-$S (test $T.ts <sha256>)'"
    sm=${BASH_REMATCH[1]}; p=${BASH_REMATCH[2]}; th=${BASH_REMATCH[3]}; run=$p-$S
    [ -z "$pfx" ] && pfx=$p; [ "$p" = "$pfx" ] || fail "suite $L ran as $run, the others as $pfx-*"
    now=$(shasum -a 256 "e2e/$T.ts" | cut -d" " -f1); [ "$now" = "$th" ] || fail "ran e2e/$T.ts $th, the file is now $now: re-run the suite"
    rf="$RUNS/$run.result"; [ -f "$rf" ] || fail "raw result $rf missing"
    want="$run: exit 0 | $sm | test $T.ts $th | client $CS | elf $H | rows failed: "
    [ "$(wc -l < "$rf" | tr -d ' ')" = 1 ] && [ "$(cat "$rf")" = "$want" ] || fail "$rf is not exactly: $want"
    so="$RUNS/$run.stdout"; [ -f "$so" ] || fail "raw stdout $so missing"
    grep -qxF -- "$sm" "$so" || fail "$so has no line '$sm'"
    ! grep -q '^FAIL ' "$so" || fail "$so has a FAIL row"
  done
  [ "$(grep -c '^== client-unit ' "$f")" = 1 ] || fail "no single client-unit line"
  cl=$(grep '^== client-unit ' "$f")
  [[ "$cl" =~ ^==\ client-unit\ \|\ (BTRANCHE\ CLIENT\ UNIT:\ [0-9]+\ ok\ /\ 0\ failed)\ \|\ render:\ (BTRANCHE\ RENDER\ UNIT:\ [0-9]+\ ok\ /\ 0\ failed)$ ]] || fail "client-unit line is not GREEN in the expected form"
  cu="$RUNS/client-unit.log"; [ -f "$cu" ] || fail "raw $cu missing"
  [ "$(head -1 "$cu")" = "client: client/btranche.ts $CS" ] || fail "$cu was not run on the current client"
  grep -qxF -- "${BASH_REMATCH[1]}" "$cu" && grep -qxF -- "${BASH_REMATCH[2]}" "$cu" || fail "$cu does not show '${BASH_REMATCH[1]}' and '${BASH_REMATCH[2]}'"
  echo "OK   evidence $f names v7 ELF $H; 8 suites + client unit match their raw files ($RUNS)"; done < "$LIST"
