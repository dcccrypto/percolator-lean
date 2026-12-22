#!/bin/bash
# Build + certify the PushFeed companion ELF (same recipe as build-feedrelay.sh: percolator-lean a653dcf + its lean-svm).
# Usage: ./build-pushfeed.sh [Module] [out-name]   (default Companions.PushFeed -> build/percolator_pushfeed.so)
set -euo pipefail
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}
LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
MOD=${1:-Companions.PushFeed}
OUTN=${2:-percolator_pushfeed}
mkdir -p build logs
lake build $MOD
LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$LSB" build $MOD $MOD.entrypoint -o build/$OUTN.so --certify
shasum -a 256 build/$OUTN.so; wc -c < build/$OUTN.so
