#!/bin/bash
# CI (council lean-custody-r17 #1, lane beta-accept custody-text, r18): the differential fuzz of the custody client's fee code against the
# independent Agave v4.4.2 reference (e2e/custody-agave-ref.ts, source-derived, imports no client code). unit5 and unit6 first, then
# FUZZ_N mixes per level (A: agaveFee, B: checkSaleTransaction guard decision) on a FIXED seed, then on a RANDOM seed that is printed (a
# failing random seed is reproduced with `tsx custody-fee-fuzz.ts N SEED`). Any mismatch fails. Needs node + ci/node-deps.sh.
set -uo pipefail; cd "$(dirname "$0")/../e2e"
TSX=../node_modules/.bin/tsx; N=${FUZZ_N:-100000}; FIXED=${FUZZ_FIXED_SEED:-17}; LOG=${FUZZ_LOG:-/tmp}
[ "$N" -ge 100000 ] || [ -n "${FUZZ_ALLOW_SMALL:-}" ] || { echo "FAIL: FUZZ_N $N < 100000"; exit 1; }
for u in custody-client5-unit custody-client6-unit; do $TSX $u.ts > $LOG/$u.log 2>&1 && tail -1 $LOG/$u.log || { echo "FAIL: $u"; grep "^FAIL" $LOG/$u.log | head; exit 1; }; done
$TSX custody-fee-fuzz.ts $N $FIXED > $LOG/fee-fuzz-fixed.log 2>&1 & p1=$!   # the two seeds side by side: each is one core for some minutes
$TSX custody-fee-fuzz.ts $N random > $LOG/fee-fuzz-random.log 2>&1 & p2=$!
wait $p1; rc1=$?; wait $p2; rc2=$?
for f in fixed random; do echo "== $f: $(head -1 $LOG/fee-fuzz-$f.log)"; tail -1 $LOG/fee-fuzz-$f.log; done
[ $rc1 -eq 0 ] && [ $rc2 -eq 0 ] || { echo "FAIL: fee fuzz mismatch"; grep -h "^EX " $LOG/fee-fuzz-*.log | head -20; exit 1; }
echo "custody fee fuzz: 0 mismatches on seed $FIXED and on the random seed above ($N mixes per level, 2 levels, 2 seeds)"
