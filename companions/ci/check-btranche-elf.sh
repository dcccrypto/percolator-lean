#!/bin/bash
# CI (lane lean-buffertranche-design; r2/r3 Clerk-Skeptic: "ELF == head rests on the builder log"): rebuild + certify the
# BufferTranche ELF with the pinned recipe (build-btranche.sh, lean-svm --certify) and compare its sha256 with
# ci/btranche-elf-hashes.txt, the ELF the e2e evidence (btranche-e2e, btranche-findings3..9-e2e) was produced with;
# then each committed GREEN summary in ci/btranche-evidence.txt must name that same ELF (r4 Clerk-Skeptic: evidence == head pin).
# r13 (council lean-buffertranche-r12 veto A5, decision PROD-028): v7 ELF (deposit price guard, 1090); eight suites (f9 = the guard rows, GREEN here and RED on
# the r12 ELF 220b441f), and every suite line names the sha256 of the test file it ran: it must equal the file now (a changed test needs a new run).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-btranche.sh Companions.BufferTranche percolator_buffer_tranche_v6 | tee /tmp/elf-btranche.log
grep -q "refinement   : CERTIFIED" /tmp/elf-btranche.log || { echo "FAIL: BufferTranche ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/btranche-elf-hashes.txt
H=$(cut -c1-16 ci/btranche-elf-hashes.txt)
while read -r f; do [ -z "$f" ] && continue; [ -f "$f" ] || { echo "FAIL: evidence $f missing"; exit 1; }
  grep -q "^ELFs: v7 $H" "$f" || { echo "FAIL: $f was not produced with the pinned v7 ELF $H"; exit 1; }
  # r12 (council lean-buffertranche-r6 #3): every BufferTranche suite, f6-f8 included (they cover InitTranche's verifiedNow / identity sites); r13: + f9 (deposit price guard)
  n=$(grep -E "^== (v7main|f3-v7|f4-v7|f5-v7|f6-v7|f7-v7|f8-v7|f9-v7) .*E2E.*: [0-9]+ ok / 0 failed" "$f" | wc -l | tr -d " ")
  [ "$n" = 8 ] || { echo "FAIL: $f: $n of 8 v7 suites GREEN"; exit 1; }
  grep -qE "^== client-unit .*: [0-9]+ ok / 0 failed" "$f" || { echo "FAIL: $f: client unit test not GREEN"; exit 1; }
  # each suite line binds the test file it ran: "(test <file> <sha256 prefix>)" must equal the file now
  while read -r tf th; do [ -f "e2e/$tf" ] || { echo "FAIL: $f names unknown test file $tf"; exit 1; }
    [ "$(shasum -a 256 "e2e/$tf" | cut -c1-16)" = "$th" ] || { echo "FAIL: $f ran e2e/$tf $th, but the file is now $(shasum -a 256 "e2e/$tf" | cut -c1-16): re-run the suite"; exit 1; }
  done < <(grep -E "^== (v7main|f[3-9]-v7) " "$f" | sed -E 's/.*\(test ([^ ]+) ([0-9a-f]{16})\).*/\1 \2/')
  grep -qE "^client: client/btranche.ts $(shasum -a 256 client/btranche.ts | cut -c1-16)" "$f" || { echo "FAIL: $f was not run with the current client/btranche.ts"; exit 1; }
  echo "OK   evidence $f names v7 ELF $H"; done < ci/btranche-evidence.txt
