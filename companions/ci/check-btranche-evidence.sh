#!/bin/bash
# BufferTranche evidence binding (r16b, council lean-buffertranche-r14 #2). Called by ci/check-btranche-elf.sh after the ELF in
# ci/btranche-elf-hashes.txt has been rebuilt, certified and matched; ci/test-btranche-evidence.sh runs it on broken copies (must refuse).
# Each committed summary in the evidence list (default ci/btranche-evidence.txt) must name the FULL sha256 of the pinned ELF and of
# client/btranche.ts, carry 8 GREEN v7 suite lines and a GREEN client-unit line, and each suite line must name its test file by full sha256
# (equal to the file now) and a raw .result in the summary's `runs:` dir showing exit 0, the same count and the full ELF sha256.
set -euo pipefail
cd "$(dirname "$0")/.."
LIST=${1:-ci/btranche-evidence.txt}
H=$(cut -d" " -f1 ci/btranche-elf-hashes.txt)   # r16b (council r14 #2, r13 #6): FULL sha256 everywhere, no 16-hex prefix
[ ${#H} = 64 ] || { echo "FAIL: ci/btranche-elf-hashes.txt has no full sha256"; exit 1; }
CS=$(shasum -a 256 client/btranche.ts | cut -d" " -f1)
while read -r f; do [ -z "$f" ] && continue; [ -f "$f" ] || { echo "FAIL: evidence $f missing"; exit 1; }
  grep -q "^ELFs: v7 $H " "$f" || { echo "FAIL: $f was not produced with the pinned v7 ELF $H (full sha256)"; exit 1; }
  # r12 (council lean-buffertranche-r6 #3): every BufferTranche suite, f6-f8 included (they cover InitTranche's verifiedNow / identity sites); r13: + f9 (deposit price guard)
  n=$(grep -E "^== (v7main|f3-v7|f4-v7|f5-v7|f6-v7|f7-v7|f8-v7|f9-v7) .*E2E.*: [0-9]+ ok / 0 failed" "$f" | wc -l | tr -d " ")
  [ "$n" = 8 ] || { echo "FAIL: $f: $n of 8 v7 suites GREEN"; exit 1; }
  grep -qE "^== client-unit .*: [0-9]+ ok / 0 failed" "$f" || { echo "FAIL: $f: client unit test not GREEN"; exit 1; }
  grep -q "^client: client/btranche.ts $CS$" "$f" || { echo "FAIL: $f was not run with the current client/btranche.ts (full sha256 $CS)"; exit 1; }
  RUNS=$(sed -n 's/^runs: //p' "$f"); [ -n "$RUNS" ] && [ -d "$RUNS" ] || { echo "FAIL: $f names no raw run directory (runs: <dir>)"; exit 1; }
  [ "$(grep -cE "^== (v7main|f[3-9]-v7) .*: [0-9]+ ok / 0 failed \| run [^ ]+ \(test [^ ]+ [0-9a-f]{64}\)$" "$f")" = 8 ] || { echo "FAIL: $f: a suite line does not name its test file by full sha256"; exit 1; }
  # each suite line binds the test file it ran by its full sha256, and its raw .result file (exit 0, the same count, the full ELF sha256)
  while read -r tf th run cnt; do [ -f "e2e/$tf" ] || { echo "FAIL: $f names unknown test file $tf"; exit 1; }
    [ "$(shasum -a 256 "e2e/$tf" | cut -d" " -f1)" = "$th" ] || { echo "FAIL: $f ran e2e/$tf $th, but the file is now $(shasum -a 256 "e2e/$tf" | cut -d" " -f1): re-run the suite"; exit 1; }
    r="$RUNS/$run.result"; [ -f "$r" ] || { echo "FAIL: $f: raw result $r missing"; exit 1; }
    { grep -qF "$run: exit 0 | " "$r" && grep -qF " $cnt ok / 0 failed | elf $H | rows failed:" "$r"; } || { echo "FAIL: $r does not show exit 0, $cnt ok / 0 failed on ELF $H"; exit 1; }
  done < <(grep -E "^== (v7main|f[3-9]-v7) " "$f" | sed -E 's/.*: ([0-9]+) ok \/ 0 failed \| run ([^ ]+) \(test ([^ ]+) ([0-9a-f]{64})\).*/\3 \4 \2 \1/')
  echo "OK   evidence $f names v7 ELF $H"; done < "$LIST"
