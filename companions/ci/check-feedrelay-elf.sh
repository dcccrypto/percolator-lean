#!/bin/bash
# Rebuild + certify the FeedRelay ELF from source (build-feedrelay.sh, lean-svm --certify) and compare its sha256 with
# ci/feedrelay-elf-hashes.txt (the ELF the e2e evidence was produced with; council lean-feedrelay-r2 #4).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
./build-feedrelay.sh | tee /tmp/elf-feedrelay.log
grep -q "refinement   : CERTIFIED" /tmp/elf-feedrelay.log || { echo "FAIL: FeedRelay ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/feedrelay-elf-hashes.txt
