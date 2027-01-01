#!/bin/bash
# Rebuild EarnTranche before and after earn.patch, compare hashes, check the axioms, and run its row on both programs.
# Run in a clean checkout of this branch. Exit 0 only if the source gives devnet's program, the patched source gives the recorded one,
# the row fails on the first and passes on the second.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd -P); . "$HERE/meta.env"
ROOT=$(cd "$HERE/../../.." && pwd -P); E=$ROOT/companions/earn-tranche; PIN=$ROOT/src/percolator-lean-a653dcf
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH PIN_DIR=$PIN
git -C "$ROOT" diff --quiet HEAD -- companions/earn-tranche || { echo "FAIL: companions/earn-tranche has local changes"; exit 1; }
if [ ! -d "$PIN" ]; then
  git init -q "$PIN"; git -C "$PIN" fetch -q --depth 1 https://github.com/dcccrypto/percolator-lean "$EARN_PIN"; git -C "$PIN" checkout -q FETCH_HEAD
fi
[ "$(git -C "$PIN" rev-parse HEAD)" = "$EARN_PIN" ] || { echo "FAIL: $PIN is not $EARN_PIN"; exit 1; }
( cd "$PIN" && lake build lean-svm:lean-svm Percolator.PercolatorVault )
trap 'git -C "$ROOT" checkout -q HEAD -- companions/earn-tranche/Companions' EXIT
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -c1-64; }
one() { # name want
  ( cd "$E" && ./build.sh "$1" ) | tee "$E/build-$1.log"
  grep -q "refinement   : CERTIFIED" "$E/build-$1.log" || { echo "FAIL: $1 not CERTIFIED"; exit 1; }
  rm "$E/build-$1.log"; [ "$(sha "$E/build/$1.so")" = "$2" ] || { echo "FAIL: $1, want $2"; exit 1; }
}
one earn_old "$EARN_BASE"
git -C "$ROOT" apply "$HERE/earn.patch"
one earn_new "$EARN_FIXED"
( cd "$E" && ci/axioms.sh ) | tail -1
row() { ( cd "$ROOT/companions/tools/scenario-harness" && SCENARIO_ELF_OVERRIDE="earn_tranche=$E/build/$1.so" cargo +1.98.1 test --test addon_earn_pins -- --ignored --nocapture ) >"$E/build/$1.log" 2>&1; }
if row earn_old; then echo "FAIL: the row passes on the old program"; exit 1; fi
grep -q "test result: FAILED. 0 passed; 1 failed" "$E/build/earn_old.log" || { tail -40 "$E/build/earn_old.log"; echo "FAIL: no row ran"; exit 1; }
grep VERDICT "$E/build/earn_old.log"
row earn_new || { tail -40 "$E/build/earn_new.log"; echo "FAIL: the row fails on the new program"; exit 1; }
grep -q "test result: ok. 1 passed" "$E/build/earn_new.log" || { echo "FAIL: no row ran"; exit 1; }
echo "PASS earn: old program fails the row, new program passes"
