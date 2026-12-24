#!/bin/bash
# Rebuild + certify the FeedRelay ELF from source (build-feedrelay.sh, lean-svm --certify) and compare its sha256 with
# ci/feedrelay-elf-hashes.txt (the ELF the e2e evidence was produced with; council lean-feedrelay-r2 #4). Then each committed
# GREEN run in ci/feedrelay-evidence.txt must name that same ELF and have 0 failed rows (evidence == head pin; ci/feedrelay-evidence.py).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-feedrelay.sh | tee /tmp/elf-feedrelay.log
grep -q "refinement   : CERTIFIED" /tmp/elf-feedrelay.log || { echo "FAIL: FeedRelay ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/feedrelay-elf-hashes.txt
# r19 (council r18 #5): each committed GREEN run in ci/feedrelay-evidence.txt is checked by ci/feedrelay-evidence.py (exact repo-relative paths, sha256 of the test file and every
# in-repo module it imports, the relay ELF, the surfpool feature flags recomputed from the committed lists, the run log, 0 failed rows): no shell `read` loop, no substring grep.
python3 -I -B ci/feedrelay-evidence.py check ci/feedrelay-evidence.txt ci/feedrelay-elf-hashes.txt
# fix round 10 (council r10 #3; list regenerated 17 Dec for the a653dcf repin + audit-pin text fixes: source hashes only, the mutant ELFs are not rebuilt at the new pin): the committed mutant list e2e/out/feedrelay-variant-hashes-1217.txt (name, source sha256, ELF sha256)
# must match what the generator writes from this tree: regenerate the sources (no ELF build) and compare every source hash.
GEN_ONLY=1 ./make-variants-feedrelay.sh
n=0; while read -r v _ s _ _; do f=$(ls Companions/Variants/FR*.lean | awk -v v="$v" '{b=$0; sub(".*/FR","",b); sub(".lean$","",b); if (tolower(b)==v) print $0}')
  [ -n "$f" ] || { echo "FAIL: mutant $v: no generated source"; exit 1; }
  [ "$(shasum -a 256 "$f" | cut -c1-64)" = "$s" ] || { echo "FAIL: mutant $v: generated source $f differs from the recorded hash"; exit 1; }; n=$((n+1))
done < e2e/out/feedrelay-variant-hashes-1217.txt
echo "mutant sources ok: $n generated sources == e2e/out/feedrelay-variant-hashes-1217.txt"
