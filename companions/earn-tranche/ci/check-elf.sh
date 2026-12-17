#!/bin/bash
# CI (finding #8): rebuild + certify the earn-tranche ELF (build.sh, lean-svm --certify at pin UP-011) and compare its
# sha256 with ci/elf-hashes.txt (the ELF the e2e evidence was produced with), then run the axioms check.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../../src/percolator-lean-a653dcf && pwd); fi
./build.sh earn_tranche | tee /tmp/elf-earn-tranche.log
grep -q "refinement   : CERTIFIED" /tmp/elf-earn-tranche.log || { echo "FAIL: earn-tranche ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/elf-hashes.txt
./ci/axioms.sh
