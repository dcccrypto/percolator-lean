#!/bin/bash
# Build + certify the LongTailVault companion ELF at pin UP-011 (percolator-lean d8dee78 + lean-svm 4adb202); same recipe as build.sh.
# Usage: ./build-ltv.sh [Module] [out-name]   (default Companions.LongTailVault -> build/long_tail_vault.so)
set -euo pipefail
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}
LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
MOD=${1:-Companions.LongTailVault}
OUTN=${2:-long_tail_vault}
mkdir -p build logs
# LongTailVault compiles Core's leg-check loop (Core/Kernels.lean) into its own ELF. The certified ELF and its evidence have that loop as of
# release commit 9dda19960, before the price-age check of #389/#404. Behaviour is the same with both: every redemption is paid through Core's
# Withdraw, and Core makes the check there. So this build uses that Kernels.lean and puts the pinned one back afterwards.
CORE=9dda19960098add3a7999f207378189c8bad921f; KERN=b56cd4fca0c6f597d177f95f3561a2d4ad1be686f5f044dd3638817d772d2357; K=Percolator/Core/Kernels.lean
hash() { shasum -a 256 "$D/$K" | cut -d' ' -f1; }
if [ "$(hash)" != $KERN ]; then
  git -C "$D" diff --quiet HEAD -- $K || { echo "FAIL: $K in the pin was edited"; exit 1; }
  git -C "$D" cat-file -e $CORE 2>/dev/null || git -C "$D" fetch -q origin $CORE
  trap 'git -C "$D" checkout -q HEAD -- $K; (cd "$D" && lake build Percolator.Core.Kernels > /dev/null)' EXIT
  git -C "$D" show $CORE:$K > "$D/$K"; [ "$(hash)" = $KERN ] || { echo "FAIL: $K at $CORE is not the certified one"; exit 1; }
fi
lake build $MOD
LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$LSB" build $MOD $MOD.entrypoint -o build/$OUTN.so --certify
shasum -a 256 build/$OUTN.so; wc -c < build/$OUTN.so
