#!/bin/bash
# Build + certify our companion ELFs at pin UP-011 (percolator-lean d8dee78 + lean-svm 4adb202), Toly's recipe
# (percolator-lean scripts/build-and-test.sh step 1-2). Usage: ./build.sh [out-name]  (default percolator_launcher)
set -euo pipefail
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-d8dee78}
LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
OUTN=${1:-percolator_launcher}
mkdir -p build logs
lake build Companions.Launcher
LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$LSB" build Companions.Launcher Companions.Launcher.entrypoint -o build/$OUTN.so --certify
shasum -a 256 build/$OUTN.so; wc -c < build/$OUTN.so
