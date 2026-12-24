#!/bin/bash
# CI (lane lean-buffertranche-design; r2/r3 Clerk-Skeptic: "ELF == head rests on the builder log"): rebuild + certify the
# BufferTranche ELF with the pinned recipe (build-btranche.sh, lean-svm --certify) and compare its sha256 with
# ci/btranche-elf-hashes.txt, the ELF the e2e evidence (btranche-e2e, btranche-findings3..9-e2e) was produced with;
# then each committed GREEN summary in ci/btranche-evidence.txt must name that same ELF (r4 Clerk-Skeptic: evidence == head pin).
# r13 (council lean-buffertranche-r12 veto A5, decision PROD-028): v7 ELF (deposit price guard, 1090); eight suites (f9 = the guard rows, GREEN here and RED on
# the r12 ELF 220b441f), and every suite line names the sha256 of the test file it ran: it must equal the file now (a changed test needs a new run).
# r16b (council r14 #2): full sha256 of the ELF, the client and each test file (no prefix), and each suite line is checked against its raw .result file.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-btranche.sh Companions.BufferTranche percolator_buffer_tranche_v6 | tee /tmp/elf-btranche.log
grep -q "refinement   : CERTIFIED" /tmp/elf-btranche.log || { echo "FAIL: BufferTranche ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/btranche-elf-hashes.txt
[ -n "${DEVNET_TRACK:-}" ] && echo 'devnet track: the committed e2e runs belong to the release program and are checked on int/lean-1217, not here' || ./ci/check-btranche-evidence.sh   # r16b: the evidence binding (full sha256 + raw results) is its own script so CI can also run its negative tests
