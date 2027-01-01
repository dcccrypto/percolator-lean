#!/bin/bash
# Build + certify the RiskController companion ELF at the v8 pin (percolator-lean a653dcf + lean-svm 24dcb46); same recipe as build.sh.
# Usage: ./build-custody.sh [Module] [out-name]   (default Companions.PoolOrders, which holds the entry point, -> build/risk_controller.so)
set -euo pipefail
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}
LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
MOD=${1:-Companions.PoolOrders}
OUTN=${2:-risk_controller}
mkdir -p build logs
lake build $MOD
LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$LSB" build $MOD $MOD.entrypoint -o build/$OUTN.so --certify
shasum -a 256 build/$OUTN.so; wc -c < build/$OUTN.so
