#!/bin/bash
# Rebuild + certify the FeedRelay ELF from source (build-feedrelay.sh, lean-svm --certify) and compare its sha256 with
# ci/feedrelay-elf-hashes.txt (the ELF the e2e evidence was produced with; council lean-feedrelay-r2 #4). Then each committed
# GREEN run in ci/feedrelay-evidence.txt must name that same ELF and have 0 failed rows (evidence == head pin).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-d8dee78 ]; then export PIN_DIR=$(cd ../src/percolator-lean-d8dee78 && pwd); fi
./build-feedrelay.sh | tee /tmp/elf-feedrelay.log
grep -q "refinement   : CERTIFIED" /tmp/elf-feedrelay.log || { echo "FAIL: FeedRelay ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/feedrelay-elf-hashes.txt
H=$(cut -c1-64 ci/feedrelay-elf-hashes.txt)
while read -r d; do [ -z "$d" ] && continue
  # fix round 6: a main (03-feedrelay-e2e.txt) or long-run (03-feedrelay-longrun-e2e.txt) run
  t=""; for f in "$d"/03-feedrelay-e2e.txt "$d"/03-feedrelay-longrun-e2e.txt; do [ -f "$f" ] && { t=$f; break; }; done
  [ -f "$d/relay-elf.sha256" ] && [ -n "$t" ] || { echo "FAIL: evidence $d missing"; exit 1; }
  grep -q " $H " "$d/relay-elf.sha256" || { echo "FAIL: $d was not produced with the pinned relay ELF $H"; exit 1; }
  tail -1 "$t" | grep -qE "^FEEDRELAY E2E: [0-9]+ ok / 0 failed$" || { echo "FAIL: $d has failing rows"; exit 1; }
  # fix round 9 (pre-council #10): the run is bound to the committed test file (sha256 recorded by e2e-feedrelay.sh in test-files.sha256)
  [ -f "$d/test-files.sha256" ] || { echo "FAIL: $d has no test-files.sha256"; exit 1; }
  read -r _ ts tf < "$d/test-files.sha256"; [ "$(shasum -a 256 "e2e/$tf" | cut -c1-64)" = "$ts" ] || { echo "FAIL: $d ran e2e/$tf $ts, not the committed file"; exit 1; }
  echo "evidence ok: $d ($(basename $t): $(tail -1 $t))"
done < ci/feedrelay-evidence.txt
