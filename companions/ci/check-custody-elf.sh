#!/bin/bash
# CI (council lean-custody-r6, lane lean-custody-fix6): rebuild + certify the PositionCustody ELF from source (build-custody.sh,
# lean-svm --certify) and compare its sha256 with ci/custody-elf-hashes.txt (the ELF the v7 e2e evidence was produced with). Then each
# committed GREEN run in ci/custody-evidence.txt must name that same ELF (custody-elf.sha256, written by e2e-custody.sh) and end with
# 0 failed rows (evidence == head pin). The e2e itself needs a local simnet and is not re-run here.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-d8dee78 ]; then export PIN_DIR=$(cd ../src/percolator-lean-d8dee78 && pwd); fi
./build-custody.sh | tee /tmp/elf-custody.log
grep -q "refinement   : CERTIFIED" /tmp/elf-custody.log || { echo "FAIL: PositionCustody ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/custody-elf-hashes.txt
H=$(cut -c1-64 ci/custody-elf-hashes.txt); CL=$(shasum -a 256 client/custody.ts | cut -c1-64)
n=0
while read -r d; do [ -z "$d" ] && continue
  [ -f "$d/custody-elf.sha256" ] || { echo "FAIL: evidence $d has no custody-elf.sha256"; exit 1; }
  grep -q "^$H " "$d/custody-elf.sha256" || { echo "FAIL: $d was not produced with the pinned custody ELF $H"; exit 1; }
  # council lean-custody-r7 #4: the evidence must also name the client source it imported, and that must be the head client
  grep -q "^$CL  client-used: client/custody.ts$" "$d/custody-elf.sha256" || { echo "FAIL: $d was not produced with the head client/custody.ts $CL"; exit 1; }
  t=$(ls "$d"/03-*.txt | head -1)
  tail -1 "$t" | grep -qE "^CUSTODY [A-Z0-9 ]*E2E[^:]*: [0-9]+ ok / 0 failed$|^CUSTODY E2E: [0-9]+ passed, 0 failed" || { echo "FAIL: $d has failing rows: $(tail -1 $t)"; exit 1; }
  echo "evidence ok: $d ($(basename $t): $(tail -1 $t))"; n=$((n+1))
done < ci/custody-evidence.txt
[ "$n" -gt 0 ] || { echo "FAIL: no custody evidence listed"; exit 1; }
lake env lean --run tests/CustodyArithSim.lean
echo "custody ELF $H certified; client $CL; $n evidence runs on both; arithmetic sim 0 mismatches"
