#!/bin/bash
# Build + certify the PoolOracle companion ELF (same recipe as build-pushfeed.sh: percolator-lean pin + lean-svm).
# Usage: ./build-pooloracle.sh [Module] [out-name]
set -euo pipefail
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
D=${PIN_DIR:-$(cd ../src/percolator-lean-a653dcf && pwd)}
LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
MOD=${1:-Companions.PoolOracle}
OUTN=${2:-percolator_pool_oracle}
mkdir -p build logs
lake build Companions.PoolOracleModel "$MOD" Companions.PoolOracleVerify
LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$LSB" build "$MOD" "$MOD.entrypoint" -o "build/$OUTN.so" --certify
shasum -a 256 "build/$OUTN.so"; wc -c < "build/$OUTN.so"
