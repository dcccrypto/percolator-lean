#!/bin/bash
# CI: rebuild + certify the launcher ELF with Toly's recipe (build.sh, lean-svm --certify) and compare its sha256 with
# ci/elf-hashes.txt (the ELF the e2e evidence was produced with). Optional: CORE=1 also rebuilds Toly's Core ELF at the
# pin and checks it against his certified hash (abi.ts LEAN_CODE.percolator, 113,544 B).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-d8dee78 ]; then export PIN_DIR=$(cd ../src/percolator-lean-d8dee78 && pwd); fi
./build.sh percolator_launcher | tee /tmp/elf-launcher.log
grep -q "refinement   : CERTIFIED" /tmp/elf-launcher.log || { echo "FAIL: launcher ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/elf-hashes.txt
./ci/check-launcher-claims.sh   # launcher claim check (lane lean-launcher-fix14): property words, MODEL-LEVEL tags, cites
if [ "${CORE:-0}" = 1 ]; then
  D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-d8dee78}; mkdir -p build; O=$PWD/build/core_percolator.so
  ( cd $D && LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" \
      .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Core.Dispatch Percolator.Core.entrypoint -o $O --certify ) | tail -3
  echo "8187a2072369415613387df204da5ffc5cd05d18c297ff702f09a13a802ccef4  $O" | shasum -a 256 -c
  echo "Core ELF == Toly certified (113,544 B, d8dee78)"
fi
