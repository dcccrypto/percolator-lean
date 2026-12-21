#!/bin/bash
# CI: rebuild + certify the launcher ELF with Toly's recipe (build.sh, lean-svm --certify) and compare its sha256 with
# ci/elf-hashes.txt (the ELF the e2e evidence was produced with). Optional: CORE=1 also rebuilds Toly's Core ELF at the
# pin and checks it against his certified hash and size (Percolator/Verify/TypedCertifiedCore.lean of the pin).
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
  T=$D/Percolator/Verify/TypedCertifiedCore.lean
  W=$(tr '\n' ' ' < $T | sed -nE 's/.*def expectedSha256Hex : String := *"([0-9a-f]{64})".*/\1/p'); N=$(sed -nE 's/.*def expectedElfSize : Nat := ([0-9]+).*/\1/p' $T | head -1)
  echo "$W  $O" | shasum -a 256 -c && [ "$(wc -c < $O | tr -d ' ')" = "$N" ] || { echo "FAIL: Core ELF != TypedCertifiedCore.lean ($N B)"; exit 1; }
  echo "Core ELF == Toly certified ($N B, $(basename $D))"
fi
