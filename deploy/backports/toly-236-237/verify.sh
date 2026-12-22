#!/bin/bash
# Rebuild the release ELF and the backport ELF from source and run the regression test on both.
#   verify.sh DIR     DIR = existing checkout of aeyakovenko/percolator-lean, or an empty path to clone into
# Exit 0 only if: base sources give the exact release ELF, the patched sources give the recorded backport ELF,
# the test fails on the release ELF with FAIL_RE (and SYMPTOM_RE, if set), and passes on the backport ELF.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd -P)
. "$HERE/meta.env"
DIR=${1:?usage: verify.sh DIR}
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH
[ -d "$DIR/.git" ] || git clone -q https://github.com/aeyakovenko/percolator-lean "$DIR"
cd "$DIR"
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "FAIL: $DIR has local changes"; exit 1; }
git checkout -q "$BASE"
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -c1-64; }
LSV=.lake/packages/lean-svm
build() { # module entry out
  lake build "$1" >"$OUT/lake.log" 2>&1 </dev/null || { tail -30 "$OUT/lake.log"; echo "FAIL: lake build $1"; exit 1; }
  LEAN_PATH="$LSV/.lake/build/lib/lean:.lake/build/lib/lean" "$LSV/.lake/build/bin/lean-svm" build "$1" "$2" -o "$3" --certify >"$3.log" 2>&1 </dev/null \
    || { tail -20 "$3.log"; echo "FAIL: certify $1"; exit 1; }
  grep -E 'refinement' "$3.log" || true
}
OUT=$PWD/build/backport-$ID; mkdir -p "$OUT" build
lake build lean-svm:lean-svm >"$OUT/lean-svm.log" 2>&1 || { tail -30 "$OUT/lean-svm.log"; exit 1; }
while read -r mod entry elf want; do
  [ -n "$mod" ] || continue
  build "$mod" "$entry" "$OUT/$elf"
  got=$(sha "$OUT/$elf"); echo "release $elf $got"
  [ "$got" = "$want" ] || { echo "FAIL: base source does not give the release ELF ($want)"; exit 1; }
  cp "$OUT/$elf" "build/$elf"
done <<<"$RELEASE_ELFS"
git apply --index "$HERE/fix.patch"
trap 'git reset -q --hard "$BASE"' EXIT
build "$MODULE" "$ENTRY" "$OUT/fixed-$ELF"
got=$(sha "$OUT/fixed-$ELF"); echo "backport $ELF $got"
[ "$got" = "$BACKPORT_SHA" ] || { echo "FAIL: backport ELF is not $BACKPORT_SHA"; exit 1; }
run() { ( cd svm-runner && cargo +1.98.1 test --release "$TEST" -- --nocapture ) >"$1" 2>&1; }
if run "$OUT/release.log"; then echo "FAIL: $TEST passes on the release ELF"; exit 1; fi
for re in "$FAIL_RE" "${SYMPTOM_RE:-$FAIL_RE}"; do
  grep -qE "$re" "$OUT/release.log" || { tail -40 "$OUT/release.log"; echo "FAIL: release run did not show /$re/"; exit 1; }
done
grep -qE "test result: FAILED. 0 passed; ${NTESTS:-1} failed" "$OUT/release.log" || { tail "$OUT/release.log"; exit 1; }
echo "release ELF:  $TEST FAILS as expected: $(grep -oE "$FAIL_RE" "$OUT/release.log" | head -1)"
cp "$OUT/fixed-$ELF" "build/$ELF"
run "$OUT/backport.log" || { tail -40 "$OUT/backport.log"; echo "FAIL: $TEST fails on the backport ELF"; exit 1; }
grep -qE "test result: ok. ${NTESTS:-1} passed; 0 failed" "$OUT/backport.log" || { echo "FAIL: no test ran"; exit 1; }
echo "backport ELF: $TEST passes"
echo "PASS $ID"
