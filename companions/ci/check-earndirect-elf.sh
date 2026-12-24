#!/bin/bash
# CI: rebuild + certify the EarnDirect ELF (build-earndirect.sh, lean-svm --certify) and compare its sha256 with ci/earndirect-elf-hashes.txt.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-earndirect.sh | tee /tmp/elf-earndirect.log
grep -q "refinement   : CERTIFIED" /tmp/elf-earndirect.log || { echo "FAIL: EarnDirect ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/earndirect-elf-hashes.txt
