#!/bin/bash
# CI (council lean-risk-r6 #9): rebuild + certify the RiskController ELF with the pinned recipe (build-risk.sh, lean-svm
# --certify) and compare its sha256 with ci/risk-elf-hashes.txt (the ELF the RC e2e evidence was produced with; the e2e
# pins the same hash in e2e/risk-elf.sha256 and checks the deployed program against it).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
./ci/check-risk-vendor.sh
./ci/check-risk-grids.sh
./ci/check-rc-launcher-layout.sh   # M4b: the RC's reads of the Launcher MarketRecord == the Launcher's layout
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-risk.sh | tee /tmp/elf-risk.log
grep -q "refinement   : CERTIFIED" /tmp/elf-risk.log || { echo "FAIL: RiskController ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/risk-elf-hashes.txt
[ "$(cut -c1-64 ci/risk-elf-hashes.txt)" = "$(cut -c1-64 e2e/risk-elf.sha256)" ] || { echo "FAIL: ci/risk-elf-hashes.txt != e2e/risk-elf.sha256"; exit 1; }
