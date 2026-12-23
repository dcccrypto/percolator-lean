#!/bin/bash
# Rebuild Core and the oracle adapter before and after the fix, compare hashes, and run the regression tests on both sets.
#   verify.sh DIR     DIR = existing checkout of dcccrypto/percolator-lean, or an empty path to clone into
# Exit 0 only if: both sources give the recorded ELFs, fix.patch + proofs.patch are the whole difference between the two commits,
# both tests fail on the old ELFs, and both pass on the new ones.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd -P); . "$HERE/meta.env"
DIR=${1:?usage: verify.sh DIR}
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH
[ -d "$DIR/.git" ] || git clone -q https://github.com/dcccrypto/percolator-lean "$DIR"
cd "$DIR"
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "FAIL: $DIR has local changes"; exit 1; }
for r in "$BASE" "$FIXED"; do git cat-file -e "$r^{commit}" 2>/dev/null || git fetch -q origin "$r"; done
git checkout -q "$BASE"; git apply --index "$HERE/fix.patch"; git apply --index "$HERE/proofs.patch"
[ "$(git write-tree)" = "$(git rev-parse "$FIXED^{tree}")" ] || { echo "FAIL: the patches are not the difference BASE..FIXED"; exit 1; }
git reset -q --hard "$BASE"; echo "patches == $BASE..$FIXED"
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -c1-64; }
LSV=.lake/packages/lean-svm; OUT=$PWD/build/$ID; mkdir -p "$OUT/old" "$OUT/new"
lake build lean-svm:lean-svm >"$OUT/lean-svm.log" 2>&1 || { tail -30 "$OUT/lean-svm.log"; exit 1; }
one() { # module entry out want
  LEAN_PATH="$LSV/.lake/build/lib/lean:.lake/build/lib/lean" "$LSV/.lake/build/bin/lean-svm" build "$1" "$2" -o "$3" --certify >"$3.log" 2>&1 </dev/null || { tail -20 "$3.log"; echo "FAIL: certify $1"; return 1; }
  grep -q "refinement   : CERTIFIED" "$3.log" || { echo "FAIL: $1 not CERTIFIED"; return 1; }
  got=$(sha "$3"); echo "$3 $got"; [ "$got" = "$4" ] || { echo "FAIL: want $4"; return 1; }
}
set_of() { # commit dir core adapter
  git checkout -q "$1"
  lake build Percolator.Core.Dispatch Percolator.OracleAdapter >"$OUT/lake.log" 2>&1 </dev/null || { tail -30 "$OUT/lake.log"; exit 1; }
  one Percolator.Core.Dispatch Percolator.Core.entrypoint "$OUT/$2/percolator.so" "$3" & a=$!
  one Percolator.OracleAdapter Percolator.OracleAdapter.entrypoint "$OUT/$2/oracle_adapter.so" "$4" & b=$!
  wait $a; wait $b
}
set_of "$BASE" old "$CORE_BASE" "$ADAPTER_BASE"
set_of "$FIXED" new "$CORE_FIXED" "$ADAPTER_FIXED"
run() { cp "$OUT/$1/percolator.so" "$OUT/$1/oracle_adapter.so" build/; ( cd svm-runner && cargo +1.98.1 test --release "$TEST" -- --nocapture ) >"$OUT/$1.log" 2>&1; }
if run old; then echo "FAIL: $TEST passes on the old ELFs"; exit 1; fi
grep -qE "test result: FAILED. 0 passed; $NTESTS failed" "$OUT/old.log" || { tail -40 "$OUT/old.log"; echo "FAIL: the old ELFs must fail all $NTESTS"; exit 1; }
echo "old ELFs: $NTESTS of $NTESTS fail, as expected"
run new || { tail -40 "$OUT/new.log"; echo "FAIL: $TEST fails on the new ELFs"; exit 1; }
grep -qE "test result: ok. $NTESTS passed; 0 failed" "$OUT/new.log" || { echo "FAIL: no test ran"; exit 1; }
echo "new ELFs: $NTESTS of $NTESTS pass"; echo "PASS $ID"
