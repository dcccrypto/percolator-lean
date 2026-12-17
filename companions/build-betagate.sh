#!/bin/bash
# Build + certify the BetaGate ELF at pin UP-011 (percolator-lean d8dee78 + lean-svm 4adb202), same recipe as build.sh.
# Usage: ./build-betagate.sh [out-name]   (default percolator_betagate)  -> build/<out-name>.so, log logs/elf-betagate.log
set -euo pipefail
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}
LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
OUTN=${1:-percolator_betagate}
mkdir -p build logs
lake build Companions.BetaGate
LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$LSB" build Companions.BetaGate Companions.BetaGate.entrypoint -o build/$OUTN.so --certify
shasum -a 256 build/$OUTN.so; wc -c < build/$OUTN.so
