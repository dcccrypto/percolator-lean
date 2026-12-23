#!/bin/bash
# CI (council lean-risk-r8 finding 7): Companions/RiskControllerExit.lean proves the RC's exits against Toly's pure Core trade
# model. Toly's HEAD (581a021 and later, e.g. 47883f1) trims Percolator/Verify/PureTradeCore.lean (5+/977-), so the RC
# vendors the d8dee78 copy at Companions/Vendor/PureTradeCore.lean (no imports; only the module name is ours). This check
# pins that copy byte-for-byte to d8dee78 (git blob 13ffe8f4..., sha256 below), and, when a percolator-lean checkout is
# available, that it still equals d8dee78's file and that Core (Percolator/Core, Layout.lean) is what the RC is built on.
set -euo pipefail
cd "$(dirname "$0")/.."
WANT=df96fc2a3a1e18bb92b74180c925073a104c294757d07ee6e3e23f73f02d837b
got=$(shasum -a 256 Companions/Vendor/PureTradeCore.lean | cut -c1-64)
[ "$got" = "$WANT" ] || { echo "FAIL: vendored PureTradeCore.lean sha256 $got != d8dee78 $WANT"; exit 1; }
grep -q "^import" Companions/Vendor/PureTradeCore.lean && { echo "FAIL: vendored PureTradeCore.lean gained an import"; exit 1; }
head -1 Companions/RiskControllerExit.lean | grep -qx "import Companions.Vendor.PureTradeCore" || { echo "FAIL: RiskControllerExit.lean must import the vendored copy"; exit 1; }
# v8: the RC is built on Toly's a653dcf Core; ExitV8 (Companions/RiskControllerExitV8.lean) transcribes its Kernels.lean, and
# ExitV8Refine checks that transcription against the compiled kernels. Pin the file the transcription cites (K: line numbers).
# bp1222: re-pinned from a653dcf (03e13507...) to the bp1222 Kernels.lean. The RC's ExitV8 transcription still follows a653dcf's bilateralReduceCore (it keeps the old refusal, so it is stricter than the bp1222 Core: #236/#237); see deploy/backports/toly-236-237/README.md.
# Devnet track (release-src/track-7c96c4eb): Kernels.lean changed; the bodies of the transcribed functions (legCloseCap, sideCapAndRedU64 up to
# line layout, proportionalRawRedU64, bilateralReduceCore, tradeCore, tradeNettedCore, closeSingleLegSide) equal the bp1222 ones. K: line numbers
# in ExitV8 refer to a653dcf.
KWANT=ae1b93bacaeb515cfab89ffac4a9da946fccb6fcc1fc3252b9629bca4f4cbc91
D=${PIN_DIR:-}; [ -z "$D" ] && [ -d ../src/percolator-lean-a653dcf ] && D=../src/percolator-lean-a653dcf
if [ -n "$D" ] && [ -f "$D/Percolator/Core/Kernels.lean" ]; then
  k=$(shasum -a 256 "$D/Percolator/Core/Kernels.lean" | cut -c1-64)
  [ "$k" = "$KWANT" ] || { echo "FAIL: $D/Percolator/Core/Kernels.lean sha256 $k != pinned $KWANT (ExitV8 transcription source: the pin Kernels.lean, release-src/track-7c96c4eb)"; exit 1; }
  echo "OK Core Kernels.lean == pinned release-src/track-7c96c4eb ($KWANT)"
fi
if [ -n "$D" ] && [ -f "$D/Percolator/Verify/PureTradeCore.lean" ]; then
  up=$(shasum -a 256 "$D/Percolator/Verify/PureTradeCore.lean" | cut -c1-64)
  [ "$up" = "$WANT" ] && echo "info: pinned checkout's PureTradeCore.lean == vendored copy" || echo "info: pinned checkout's PureTradeCore.lean differs ($up): the RC proofs keep the d8dee78 model (Core re-pin delta: spec risk-v22.md §2.8)"
fi
echo "OK vendored PureTradeCore.lean == d8dee78 ($WANT)"
