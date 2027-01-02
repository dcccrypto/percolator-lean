#!/bin/bash
# Rebuild OracleAmmMatcher (and PercolatorVault, which must not change) before and after the change, compare hashes, and run the rows on both.
#   verify-core.sh DIR     DIR = existing checkout of dcccrypto/percolator-lean, or an empty path to clone into
# Exit 0 only if: both sources give the recorded programs, fix.patch + proofs.patch are the whole difference between the two commits,
# every row fails on the old programs, and every row passes on the new ones.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd -P); . "$HERE/meta.env"
ELFS=$(cd "$HERE/../../../companions/tools/scenario-harness/elfs" && pwd -P)
DIR=${1:?usage: verify-core.sh DIR}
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
one() { # module out want
  LEAN_PATH="$LSV/.lake/build/lib/lean:.lake/build/lib/lean" "$LSV/.lake/build/bin/lean-svm" build "$1" "$1.entrypoint" -o "$2" --certify >"$2.log" 2>&1 </dev/null || { tail -20 "$2.log"; echo "FAIL: certify $1"; return 1; }
  grep -q "refinement   : CERTIFIED" "$2.log" || { echo "FAIL: $1 not CERTIFIED"; return 1; }
  got=$(sha "$2"); echo "$2 $got"; [ "$got" = "$3" ] || { echo "FAIL: want $3"; return 1; }
}
set_of() { # commit dir vault matcher
  git checkout -q "$1"
  lake build Percolator.PercolatorVault Percolator.OracleAmmMatcher >"$OUT/lake.log" 2>&1 </dev/null || { tail -30 "$OUT/lake.log"; exit 1; }
  one Percolator.PercolatorVault "$OUT/$2/percolator_vault.so" "$3" & a=$!
  one Percolator.OracleAmmMatcher "$OUT/$2/oracle_amm_matcher.so" "$4" & b=$!
  wait $a; wait $b
}
set_of "$BASE" old "$VAULT_BASE" "$MATCHER_BASE"
set_of "$FIXED" new "$VAULT_FIXED" "$MATCHER_FIXED"
# Core and the oracle adapter of devnet stay as they are
for p in percolator oracle_adapter; do cp "$ELFS/core_$p.so" "build/$p.so"; done
run() { cp "$OUT/$1/"*.so build/; ( cd svm-runner && cargo +1.98.1 test --release "$TEST" -- --nocapture ) >"$OUT/$1.log" 2>&1; }
if run old; then echo "FAIL: $TEST passes on the old programs"; exit 1; fi
grep -qE "test result: FAILED. 0 passed; $NTESTS failed" "$OUT/old.log" || { tail -40 "$OUT/old.log"; echo "FAIL: the old programs must fail all $NTESTS"; exit 1; }
echo "old programs: $NTESTS of $NTESTS fail, as expected"
run new || { tail -40 "$OUT/new.log"; echo "FAIL: $TEST fails on the new programs"; exit 1; }
grep -qE "test result: ok. $NTESTS passed; 0 failed" "$OUT/new.log" || { echo "FAIL: no test ran"; exit 1; }
echo "new programs: $NTESTS of $NTESTS pass"; echo "PASS $ID"
