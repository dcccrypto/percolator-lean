#!/bin/bash
# CI: rebuild + certify the launcher ELF with Toly's recipe (build.sh, lean-svm --certify) and compare its sha256 with
# ci/elf-hashes.txt (the ELF the e2e evidence was produced with). Optional: CORE=1 also re-emits the Core ELF from the
# pin (release-src/track-7c96c4eb-412 = upstream 7c96c4eb without #342, with our #406, #405, #412) and checks it against the hash certified in TypedCertifiedIndex.lean at that pin (84839615..., 134,240 B), the same value as
# deploy/devnet-track.json. Toly's abi.ts LEAN_CODE.percolator (113,544 B) is a different Core build and is NOT what this checks.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build.sh percolator_launcher | tee /tmp/elf-launcher.log
grep -q "refinement   : CERTIFIED" /tmp/elf-launcher.log || { echo "FAIL: launcher ELF not CERTIFIED"; exit 1; }
shasum -a 256 -c ci/elf-hashes.txt
[ -n "${DEVNET_TRACK:-}" ] && echo 'devnet track: the claim lines (they cite its runs and its Core source lines) belong to the release program and are checked on int/lean-1217, not here' || ./ci/check-launcher-claims.sh   # launcher claim check (lane lean-launcher-fix14): property words, MODEL-LEVEL tags, cites
if [ "${CORE:-0}" = 1 ]; then
  D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}; mkdir -p build; O=$PWD/build/core_percolator.so
  ( cd $D && LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" \
      .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Core.Dispatch Percolator.Core.entrypoint -o $O --certify ) | tail -3
  echo "84839615b68bcf70cf7e57a2fa3b7e80a14518e59a11cc38554b3fc4d6bcb405  $O" | shasum -a 256 -c
  test "$(wc -c < "$O" | tr -d ' ')" = 134240
  echo "Core ELF == devnet track TypedCertifiedIndex certified (134,240 B, 84839615)"
fi
