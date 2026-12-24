#!/bin/bash
# CI: rebuild + certify the launcher ELF with Toly's recipe (build.sh, lean-svm --certify) and compare its sha256 with
# ci/elf-hashes.txt (the ELF the e2e evidence was produced with). Optional: CORE=1 also re-emits the Core ELF from the
# pin (release-src/core-406-1223 = Toly a653dcf + #236/#237 + our #406, #405) and checks it against the hash certified in TypedCertifiedIndex.lean at that pin (bad1b7b1..., 114,136 B), the same value as
# deploy/release.json. Toly's abi.ts LEAN_CODE.percolator (113,544 B) is a different Core build and is NOT what this checks.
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
  echo "bad1b7b1a9904ba5e59d1a1d59c1cfe268e8d61d5afd3aa5209648d66179dffc  $O" | shasum -a 256 -c
  test "$(wc -c < "$O" | tr -d ' ')" = 114136
  echo "Core ELF == bp1223 TypedCertifiedIndex certified (114,136 B, bad1b7b1)"
fi
