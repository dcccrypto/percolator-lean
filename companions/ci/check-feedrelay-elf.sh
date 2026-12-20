#!/bin/bash
# Rebuild + certify the FeedRelay ELF from source (build-feedrelay.sh, lean-svm --certify) and compare its sha256 with
# ci/feedrelay-elf-hashes.txt (the ELF the e2e evidence was produced with; council lean-feedrelay-r2 #4). Then each committed
# GREEN run in ci/feedrelay-evidence.txt must name that same ELF and have 0 failed rows (evidence == head pin).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-feedrelay.sh | tee /tmp/elf-feedrelay.log
grep -q "refinement   : CERTIFIED" /tmp/elf-feedrelay.log || { echo "FAIL: FeedRelay ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/feedrelay-elf-hashes.txt
H=$(cut -c1-64 ci/feedrelay-elf-hashes.txt)
while read -r d; do [ -z "$d" ] && continue
  # fix round 6: a main (03-feedrelay-e2e.txt) or long-run (03-feedrelay-longrun-e2e.txt) run
  t=""; for f in "$d"/03-feedrelay-e2e.txt "$d"/03-feedrelay-longrun-e2e.txt "$d"/03-feedrelay-atk-r8-e2e.txt; do [ -f "$f" ] && { t=$f; break; }; done   # r17: + the atk-r8 run
  [ -f "$d/relay-elf.sha256" ] && [ -n "$t" ] || { echo "FAIL: evidence $d missing"; exit 1; }
  grep -q " $H " "$d/relay-elf.sha256" || { echo "FAIL: $d was not produced with the pinned relay ELF $H"; exit 1; }
  case "$t" in *atk-r8*) want="ATTACKER E2E" ;; *) want="FEEDRELAY E2E" ;; esac   # r17: the atk-r8 run ends with its own summary line
  tail -1 "$t" | grep -qE "^$want: [0-9]+ ok / 0 failed$" || { echo "FAIL: $d has failing rows"; exit 1; }
  # fix round 9 (pre-council #10): the run is bound to the committed test file (sha256 recorded by e2e-feedrelay.sh in test-files.sha256)
  [ -f "$d/test-files.sha256" ] || { echo "FAIL: $d has no test-files.sha256"; exit 1; }
  read -r _ ts tf < "$d/test-files.sha256"; [ "$(shasum -a 256 "e2e/$tf" | cut -c1-64)" = "$ts" ] || { echo "FAIL: $d ran e2e/$tf $ts, not the committed file"; exit 1; }
  # r18 (council r17 #6): every recorded file inside this repo (the client mirror too) must equal the committed file; files outside the repo
  # (the CLI helpers under ../../work) cannot be checked here and are listed as such. The run log must show the live mainnet feature set.
  while read -r _ hs hf; do
    case "$hf" in ../../*) echo "not checked (outside the repo): $hf $hs";;
      *) [ -f "e2e/$hf" ] && [ "$(shasum -a 256 "e2e/$hf" | cut -c1-64)" = "$hs" ] || { echo "FAIL: $d ran e2e/$hf $hs, not the committed file"; exit 1; };; esac
  done < "$d/test-files.sha256"
  [ -f "$d/run.log" ] && grep -q "live mainnet feature set" "$d/run.log" || { echo "FAIL: $d/run.log missing or not run under the live mainnet feature set"; exit 1; }
  echo "evidence ok: $d ($(basename $t): $(tail -1 $t))"
done < ci/feedrelay-evidence.txt
# fix round 10 (council r10 #3; list regenerated 17 Dec for the a653dcf repin + audit-pin text fixes: source hashes only, the mutant ELFs are not rebuilt at the new pin): the committed mutant list e2e/out/feedrelay-variant-hashes-1217.txt (name, source sha256, ELF sha256)
# must match what the generator writes from this tree: regenerate the sources (no ELF build) and compare every source hash.
GEN_ONLY=1 ./make-variants-feedrelay.sh
n=0; while read -r v _ s _ _; do f=$(ls Companions/Variants/FR*.lean | awk -v v="$v" '{b=$0; sub(".*/FR","",b); sub(".lean$","",b); if (tolower(b)==v) print $0}')
  [ -n "$f" ] || { echo "FAIL: mutant $v: no generated source"; exit 1; }
  [ "$(shasum -a 256 "$f" | cut -c1-64)" = "$s" ] || { echo "FAIL: mutant $v: generated source $f differs from the recorded hash"; exit 1; }; n=$((n+1))
done < e2e/out/feedrelay-variant-hashes-1217.txt
echo "mutant sources ok: $n generated sources == e2e/out/feedrelay-variant-hashes-1217.txt"
