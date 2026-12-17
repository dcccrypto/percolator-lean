#!/bin/bash
# CI: rebuild + certify the BetaGate ELF (build-betagate.sh, lean-svm --certify) and compare its sha256 with ci/betagate-elf-hashes.txt.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-betagate.sh | tee /tmp/elf-betagate.log
grep -q "refinement   : CERTIFIED" /tmp/elf-betagate.log || { echo "FAIL: BetaGate ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/betagate-elf-hashes.txt
