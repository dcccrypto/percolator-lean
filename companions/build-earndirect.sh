#!/bin/bash
# Build + certify the EarnDirect ELF against the devnet track pin (deploy/devnet-track.json), same recipe as build-betagate.sh.
# Usage: ./build-earndirect.sh [out-name]   (default percolator_earn_direct)  -> build/<out-name>.so, log logs/elf-earndirect.log
set -euo pipefail
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
D=${PIN_DIR:-$(cd ../src/percolator-lean-a653dcf && pwd)}   # the tree lake builds against (lakefile.toml)
LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
OUTN=${1:-percolator_earn_direct}
mkdir -p build logs
lake build Companions.EarnDirect
LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$LSB" build Companions.EarnDirect Companions.EarnDirect.entrypoint -o build/$OUTN.so --certify
shasum -a 256 build/$OUTN.so; wc -c < build/$OUTN.so
