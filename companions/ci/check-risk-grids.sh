#!/bin/bash
# CI (council lean-risk-r8 verdict item 6): the council's model grids, committed as a check.
#  upstream-r8-simm1.lean: the RC's route-1 simulation `simM1` vs Core's mode-1 raw path (sideCapAndRedU64 + bilateralReduceCore,
#    K:900-934 / K:1012-1036) on 29,504 cases: 0 mismatches required.
#  upstream-r8-a1.lean: A1 (Toly's PureTradeCore == the U64 runtime) on the kernels the exit path uses. A, B, D, E: 0 mismatches.
#    C: 9 known mismatches, all u64-overflow cases Core refuses anyway (U64 = none). F: 3 known mismatches, Pure's PARTIAL hand-off
#    dust guard is stricter than Core's; A1 therefore holds on the full-cap path only (the RC's exits are full-cap; spec §2.9).
#    Any other count fails.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
lake build Companions.RiskControllerExit >/dev/null
s=$(lake env lean ci/risk-grids/upstream-r8-simm1.lean 2>&1); echo "$s" | head -3
echo "$s" | grep -q "cases=29504 .*mismatches=0$" || { echo "FAIL: simM1 grid"; exit 1; }
a=$(lake env lean ci/risk-grids/upstream-r8-a1.lean 2>&1); echo "$a" | grep -v "^   e.g." || true
for w in "A sideCapAndRedU64 vs Pure: cases=2635 mismatches=0" "B proportionalRawRed: cases=2635 mismatches=0" \
         "C deriveAdl/postAdlRawAdd: cases=2922 mismatches=9" "D legCloseCap K:246 vs Pure: cases=487 mismatches=0" \
         "E RC simCapRed vs Core: cases=2635 mismatches=0" "F hand-off dust guard Pure vs Core: cases=1353 mismatches=3"; do
  echo "$a" | grep -qxF "$w" || { echo "FAIL: A1 grid line missing: $w"; exit 1; }
done
echo "$a" | grep "^   e.g. praw" | grep -qv "U64=none" && { echo "FAIL: a C mismatch that is not an overflow"; exit 1; }
echo "OK risk grids (simM1 0/29504; A1 A,B,D,E 0, C 9 overflow-only, F 3 partial-path)"
