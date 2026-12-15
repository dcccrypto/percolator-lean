#!/bin/bash
# Build + certify the BufferTranche companion ELF at pin UP-011 (percolator-lean d8dee78 + lean-svm 4adb202); same recipe as build.sh.
# Usage: ./build-btranche.sh [Module] [out-name]   (default Companions.BufferTranche -> build/percolator_buffer_tranche.so)
set -euo pipefail
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-d8dee78}
LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
MOD=${1:-Companions.BufferTranche}
OUTN=${2:-percolator_buffer_tranche}
mkdir -p build logs
lake build $MOD
LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$LSB" build $MOD $MOD.entrypoint -o build/$OUTN.so --certify
shasum -a 256 build/$OUTN.so; wc -c < build/$OUTN.so
