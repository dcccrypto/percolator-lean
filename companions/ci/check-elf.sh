#!/bin/bash
# CI: rebuild + certify the launcher ELF with Toly's recipe (build.sh, lean-svm --certify) and compare its sha256 with
# ci/elf-hashes.txt (the ELF the e2e evidence was produced with). Optional: CORE=1 also re-emits the Core ELF from the
# pin (a653dcf) and checks it against the hash certified in TypedCertifiedIndex.lean at that pin (a79323f1..., 113,664 B), the same value as
# deploy/release.json. Toly's abi.ts LEAN_CODE.percolator (113,544 B) is a different Core build and is NOT what this checks (which Core ships is open).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build.sh percolator_launcher | tee /tmp/elf-launcher.log
grep -q "refinement   : CERTIFIED" /tmp/elf-launcher.log || { echo "FAIL: launcher ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/elf-hashes.txt
./ci/check-launcher-claims.sh   # launcher claim check (lane lean-launcher-fix14): property words, MODEL-LEVEL tags, cites
if [ "${CORE:-0}" = 1 ]; then
  D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}; mkdir -p build; O=$PWD/build/core_percolator.so
  ( cd $D && LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" \
      .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Core.Dispatch Percolator.Core.entrypoint -o $O --certify ) | tail -3
  echo "a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26  $O" | shasum -a 256 -c
  test "$(wc -c < "$O" | tr -d ' ')" = 113664
  echo "Core ELF == a653dcf TypedCertifiedIndex certified (113,664 B, a79323f1)"
fi
