#!/bin/bash
# CI (lane lean-buffertranche-design; r2/r3 Clerk-Skeptic: "ELF == head rests on the builder log"): rebuild + certify the
# BufferTranche v5 ELF (lane lean-buffertranche-fix5) with the pinned recipe (build-btranche.sh, lean-svm --certify) and compare its sha256 with
# ci/btranche-elf-hashes.txt, the ELF the v5 e2e evidence (btranche-e2e, btranche-findings3-e2e, btranche-findings4-e2e) was produced with;
# then each committed GREEN summary in ci/btranche-evidence.txt must name that same ELF (r4 Clerk-Skeptic: evidence == head pin).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-d8dee78 ]; then export PIN_DIR=$(cd ../src/percolator-lean-d8dee78 && pwd); fi
./build-btranche.sh Companions.BufferTranche percolator_buffer_tranche_v5 | tee /tmp/elf-btranche.log
grep -q "refinement   : CERTIFIED" /tmp/elf-btranche.log || { echo "FAIL: BufferTranche ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/btranche-elf-hashes.txt
H=$(cut -c1-16 ci/btranche-elf-hashes.txt)
while read -r f; do [ -z "$f" ] && continue; [ -f "$f" ] || { echo "FAIL: evidence $f missing"; exit 1; }
  grep -q "^ELFs: v5 $H" "$f" || { echo "FAIL: $f was not produced with the pinned v5 ELF $H"; exit 1; }
  n=$(grep -E "^== (v5main|f3-v5|f4-v5) .*E2E.*: [0-9]+ ok / 0 failed" "$f" | wc -l | tr -d " ")
  [ "$n" = 3 ] || { echo "FAIL: $f: $n of 3 v5 suites GREEN"; exit 1; }
  echo "OK   evidence $f names v5 ELF $H"; done < ci/btranche-evidence.txt
