#!/bin/bash
# CI (lane lean-buffertranche-design; r2/r3 Clerk-Skeptic: "ELF == head rests on the builder log"): rebuild + certify the
# BufferTranche v6 ELF (lane lean-buffertranche-fix6) with the pinned recipe (build-btranche.sh, lean-svm --certify) and compare its sha256 with
# ci/btranche-elf-hashes.txt, the ELF the v6 e2e evidence (btranche-e2e, btranche-findings3/4/5-e2e) was produced with;
# then each committed GREEN summary in ci/btranche-evidence.txt must name that same ELF (r4 Clerk-Skeptic: evidence == head pin).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-d8dee78 ]; then export PIN_DIR=$(cd ../src/percolator-lean-d8dee78 && pwd); fi
./build-btranche.sh Companions.BufferTranche percolator_buffer_tranche_v6 | tee /tmp/elf-btranche.log
grep -q "refinement   : CERTIFIED" /tmp/elf-btranche.log || { echo "FAIL: BufferTranche ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/btranche-elf-hashes.txt
H=$(cut -c1-16 ci/btranche-elf-hashes.txt)
while read -r f; do [ -z "$f" ] && continue; [ -f "$f" ] || { echo "FAIL: evidence $f missing"; exit 1; }
  grep -q "^ELFs: v6 $H" "$f" || { echo "FAIL: $f was not produced with the pinned v6 ELF $H"; exit 1; }
  # r12 (council lean-buffertranche-r6 #3): every BufferTranche suite, f6-f8 included (they cover InitTranche's verifiedNow / identity sites)
  n=$(grep -E "^== (v6main|f3-v6|f4-v6|f5-v6|f6-v6|f7-v6|f8-v6) .*E2E.*: [0-9]+ ok / 0 failed" "$f" | wc -l | tr -d " ")
  [ "$n" = 7 ] || { echo "FAIL: $f: $n of 7 v6 suites GREEN"; exit 1; }
  grep -qE "^== client-unit .*: [0-9]+ ok / 0 failed" "$f" || { echo "FAIL: $f: client unit test not GREEN"; exit 1; }
  echo "OK   evidence $f names v6 ELF $H"; done < ci/btranche-evidence.txt
