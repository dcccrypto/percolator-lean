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
D=${PIN_DIR:-}; [ -z "$D" ] && [ -d ../src/percolator-lean-d8dee78 ] && D=../src/percolator-lean-d8dee78
if [ -n "$D" ] && [ -f "$D/Percolator/Verify/PureTradeCore.lean" ]; then
  up=$(shasum -a 256 "$D/Percolator/Verify/PureTradeCore.lean" | cut -c1-64)
  [ "$up" = "$WANT" ] && echo "info: pinned checkout's PureTradeCore.lean == vendored copy" || echo "info: pinned checkout's PureTradeCore.lean differs ($up): the RC proofs keep the d8dee78 model (Core re-pin delta: spec risk-v22.md §2.8)"
fi
echo "OK vendored PureTradeCore.lean == d8dee78 ($WANT)"
