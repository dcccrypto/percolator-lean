#!/bin/bash
# build-certified.sh: reproducible build of the certified ELFs from release.json, then sha256 + length compare.
#   deploy/build-certified.sh [name|all] [--out DIR] [--pin-dir DIR]     rebuild (heavy: Lean + lean-svm --certify) and compare
#   deploy/build-certified.sh --use-built DIR [name|all]                 NO build: hash-compare ELFs already in DIR (CI / quick check)
#   deploy/build-certified.sh --use-built DIR --stage-hints              first copy matching ELFs from the local hint paths in release.json
# Exit != 0 on any build failure, missing ELF, or sha256/length mismatch. Never touches the network or a key.
# Reuses the pinned tree (PIN_DIR, default ~/leanmig/src/percolator-lean-a653dcf) READ-ONLY; wall time: see deploy/README.md.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/.." && pwd)
REL=${RELEASE_JSON:-$HERE/release.json}
NAME=all; USE_BUILT=""; OUT=""; STAGE=0
PIN_DIR=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}
while [ $# -gt 0 ]; do
  case "$1" in
    --use-built) USE_BUILT=$2; shift 2;;
    --out) OUT=$2; shift 2;;
    --pin-dir) PIN_DIR=$2; shift 2;;
    --stage-hints) STAGE=1; shift;;
    -h|--help) sed -n 2,9p "$0"; exit 0;;
    -*) echo "unknown option $1" >&2; exit 2;;
    *) NAME=$1; shift;;
  esac
done
ONLY=""; [ "$NAME" = all ] || ONLY="--only $NAME"
if [ -n "$USE_BUILT" ]; then
  EXTRA=""; [ "$STAGE" = 1 ] && EXTRA="--stage-hints"
  # shellcheck disable=SC2086
  exec node "$HERE/compare-built.mjs" --release "$REL" --dir "$USE_BUILT" $ONLY $EXTRA
fi
[ -d "$PIN_DIR" ] || { echo "PIN_DIR $PIN_DIR not found" >&2; exit 2; }
OUT=${OUT:-$HERE/build-out}; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
export PATH=$HOME/.elan/bin:$PATH
if [ "$NAME" = all ]; then NAMES=$(node -e 'const r=JSON.parse(require("fs").readFileSync(process.argv[1]));console.log(r.programs.filter(p=>p.inReleaseSet).map(p=>p.name).join(" "))' "$REL"); else NAMES=$NAME; fi
LSB="$PIN_DIR/.lake/packages/lean-svm/.lake/build/bin/lean-svm"
T0=$(date +%s)
for n in $NAMES; do
  spec=$(node "$HERE/compare-built.mjs" --release "$REL" --emit-build-spec "$n")
  IFS=$'\t' read -r -a F <<<"$spec"
  kind=${F[0]}; mod=${F[1]}; entry=${F[2]}; elf=${F[$(( ${#F[@]} - 1 ))]}
  LOG="$OUT/$n.build.log"; S0=$(date +%s)
  echo "== build $n ($kind) -> $OUT/$elf"
  if [ "$kind" = lean-svm ]; then
    ( cd "$PIN_DIR" && nice -n 10 env LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" "$LSB" build "$mod" "$entry" -o "$OUT/$elf" --certify ) >"$LOG" 2>&1 || { tail -20 "$LOG"; echo "FAIL: build of $n"; exit 1; }
  else
    # companion recipe: <script> [args...] runs `lake build` + `lean-svm --certify`, output <script dir>/build/<out-name>.so
    A=("${F[@]:3:$(( ${#F[@]} - 4 ))}")
    sdir=$(dirname "${A[0]}")
    ( cd "$ROOT/$sdir" && PIN_DIR="$PIN_DIR" nice -n 10 "./$(basename "${A[0]}")" "${A[@]:1}" ) >"$LOG" 2>&1 || { tail -20 "$LOG"; echo "FAIL: build of $n"; exit 1; }
    cp "$ROOT/$sdir/build/$elf" "$OUT/$elf"
  fi
  grep -q "refinement   : CERTIFIED" "$LOG" || { echo "FAIL: $n not CERTIFIED (see $LOG)"; exit 1; }
  echo "   built + CERTIFIED in $(( $(date +%s) - S0 ))s"
done
echo "== total build wall time $(( $(date +%s) - T0 ))s"
# shellcheck disable=SC2086
node "$HERE/compare-built.mjs" --release "$REL" --dir "$OUT" $ONLY
