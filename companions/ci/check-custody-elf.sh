#!/bin/bash
# CI (council lean-custody-r6, lane lean-custody-fix6): rebuild + certify the PositionCustody ELF from source (build-custody.sh,
# lean-svm --certify) and compare its sha256 with ci/custody-elf-hashes.txt (the ELF the v7 e2e evidence was produced with). Then each
# committed GREEN run in ci/custody-evidence.txt must name that same ELF (custody-elf.sha256, written by e2e-custody.sh) and end with
# 0 failed rows (evidence == head pin). The e2e itself needs a local simnet and is not re-run here.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-custody.sh | tee /tmp/elf-custody.log
grep -q "refinement   : CERTIFIED" /tmp/elf-custody.log || { echo "FAIL: PositionCustody ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/custody-elf-hashes.txt
H=$(cut -c1-64 ci/custody-elf-hashes.txt); CL=$(shasum -a 256 client/custody.ts | cut -c1-64)
n=0
# devnet track: the program is built on another Core pin, so the release's committed runs name another ELF; they are checked on int/lean-1217.
# Here the runs in ci/custody-evidence-track.txt (same suites, track ELF, track Core) are checked instead.
EV=ci/custody-evidence.txt; [ -z "${DEVNET_TRACK:-}" ] || EV=ci/custody-evidence-track.txt
while read -r d; do [ -z "$d" ] && continue
  [ -f "$d/custody-elf.sha256" ] || { echo "FAIL: evidence $d has no custody-elf.sha256"; exit 1; }
  grep -q "^$H " "$d/custody-elf.sha256" || { echo "FAIL: $d was not produced with the pinned custody ELF $H"; exit 1; }
  # council lean-custody-r7 #4: the evidence must also name the client source it imported, and that must be the head client
  grep -q "^$CL  client-used: client/custody.ts$" "$d/custody-elf.sha256" || { echo "FAIL: $d was not produced with the head client/custody.ts $CL"; exit 1; }
  # council lean-custody-r8 note: the suite file the run used must be the head one (line 2: sha256 + path of e2e/<suite>.ts)
  sl=$(sed -n 2p "$d/custody-elf.sha256"); sf=$(basename "${sl#*  }"); [ -f "e2e/$sf" ] || { echo "FAIL: $d names suite $sf, not in e2e/"; exit 1; }
  [ "${sl%%  *}" = "$(shasum -a 256 "e2e/$sf" | cut -c1-64)" ] || { echo "FAIL: $d ran a different e2e/$sf than the head one"; exit 1; }
  t=$(ls "$d"/03-*.txt | head -1)
  tail -1 "$t" | grep -qE "^CUSTODY [A-Z0-9 ]*E2E[^:]*: [0-9]+ ok / 0 failed$|^CUSTODY E2E: [0-9]+ passed, 0 failed" || { echo "FAIL: $d has failing rows: $(tail -1 $t)"; exit 1; }
  echo "evidence ok: $d ($(basename $t): $(tail -1 $t))"; n=$((n+1))
done < $EV
[ "$n" -gt 0 ] || { echo "FAIL: no custody evidence listed"; exit 1; }
# council lean-custody-r8 note: the offline client unit runs next to each GREEN main run must name the head client and unit suites
for d in $([ -n "${DEVNET_TRACK:-}" ] || grep -E '/custody-v7-g[0-9]+$' ci/custody-evidence.txt); do u=e2e/out/custody-v7-unit-${d##*-}
  h=$(head -1 $u/unit6.txt)
  case "$h" in *"sha256 $CL;"*) ;; *) echo "FAIL: $u/unit6.txt was not produced with the head client $CL"; exit 1;; esac
  case "$h" in *"unit5 $(shasum -a 256 e2e/custody-client5-unit.ts | cut -c1-64);"*"unit6 $(shasum -a 256 e2e/custody-client6-unit.ts | cut -c1-64)"*) ;; *) echo "FAIL: $u ran other unit suites"; exit 1;; esac
  # council lean-custody-r10 note 6: each unit log names the ELF of its GREEN run (the pinned one)
  for f in unit5 unit6; do case "$(head -1 $u/$f.txt)" in *"; elf $H") ;; *) echo "FAIL: $u/$f.txt does not name the pinned ELF $H"; exit 1;; esac; done
  for f in unit5 unit6; do tail -1 $u/$f.txt | grep -q "all ok" || { echo "FAIL: $u/$f.txt: $(tail -1 $u/$f.txt)"; exit 1; }; done
  echo "unit ok: $u (client $CL)"
done
# council lean-custody-r18 #3: the coverage-mirror log the spec cites must be a passing run of the head client and the head grid
cv=logs/custody-coverage-diff-head.log
grep -q "^client $CL ../client/custody.ts test $(shasum -a 256 e2e/custody-coverage-diff.ts | cut -c1-64) " $cv || { echo "FAIL: $cv was not produced with the head client $CL and e2e/custody-coverage-diff.ts"; exit 1; }
grep -q "^COVERAGE DIFF: 300000 states .*: 0 disagreements$" $cv && tail -1 $cv | grep -qx "exit 0" || { echo "FAIL: $cv is not a passing run"; exit 1; }
./ci/check-custody-claims.sh   # advisory claim lint (lane lean-custody-fix10): it does not judge meaning
./ci/test-custody-claims.sh    # its negative tests (r9 probes P1-P7, r10 forms P8-P11)
./ci/check-custody-single-source.sh   # lane lean-custody-fix12: one statement per claim (the spec); phrase grep outside it, pointer check, its negative tests
lake env lean --run tests/CustodyArithSim.lean
echo "custody ELF $H certified; client $CL; $n evidence runs on ELF + client + suite file; unit logs name the ELF; coverage-mirror log on the head client; claim lint (advisory) ok + its negative tests refused; single-source grep ok + its negative tests refused; arithmetic sim 0 mismatches"
