#!/bin/bash
# Build + certify the earn-tranche ELF at pin UP-011 (percolator-lean d8dee78 + lean-svm 4adb202), Toly's recipe
# (percolator-lean scripts/build-and-test.sh step 1-2), same as ../build.sh. Usage: ./build.sh [out-name] [Module]
set -euo pipefail
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}
LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
OUTN=${1:-earn_tranche}
MOD=${2:-Companions.EarnTranche}
mkdir -p build logs
lake build --wfail $MOD
LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$LSB" build $MOD $MOD.entrypoint -o build/$OUTN.so --certify
shasum -a 256 build/$OUTN.so; wc -c < build/$OUTN.so
