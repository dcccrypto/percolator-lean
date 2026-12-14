#!/bin/bash
# CI (council lean-ltv-r2 #3, Clerk-Skeptic): rebuild + certify the LongTailVault ELF with the pinned recipe (build-ltv.sh,
# lean-svm --certify) and compare its sha256 with ci/ltv-elf-hashes.txt (the ELF the e2e evidence was produced with), so the
# LTV e2e counts are tied to a reproducible binary. The RC (a70153fc) and FeedRelay (8eb83fd0) ELFs the LTV e2e runs on are
# pinned the same way by their own lanes' hash files (ci/elf-hashes.txt / the e2e prints every hash it deploys).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-d8dee78 ]; then export PIN_DIR=$(cd ../src/percolator-lean-d8dee78 && pwd); fi
./build-ltv.sh | tee /tmp/elf-ltv.log
grep -q "refinement   : CERTIFIED" /tmp/elf-ltv.log || { echo "FAIL: LongTailVault ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/ltv-elf-hashes.txt
