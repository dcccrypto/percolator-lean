#!/bin/bash
# CI (council lean-custody-r17 #1, lane beta-accept custody-text, r18): the mutation gate for the custody client. Every mutant that
# make-client-mutants-custody.sh generates (one exact edit of client/custody.ts, the council's mutants included) must be KILLED by unit5, unit6
# or the differential fuzz (e2e/custody-fee-fuzz.ts against the independent Agave reference e2e/custody-agave-ref.ts), run on the mutant through
# CUSTODY_CLIENT. A mutant that all three accept SURVIVED and fails the job, as does a generator that cannot apply an anchor.
# The e2e-only kill (findings5 on a simnet) is not used here: the gate is offline. Writes a table to $OUT (default /tmp/custody-mutants.tsv).
# Usage: ./ci/check-custody-mutants.sh   (needs node + `npm ci` in companions/, see ci/node-deps.sh)
set -uo pipefail; cd "$(dirname "$0")/.."
OUT=${OUT:-/tmp/custody-mutants.tsv}; N=${MUTANT_FUZZ_N:-3000}; J=${MUTANT_JOBS:-4}
TSX=$PWD/node_modules/.bin/tsx; [ -x "$TSX" ] || { echo "FAIL: $TSX missing (npm ci)"; exit 1; }
rm -f client/custody_mut_*.ts e2e/custody-findings5-cm-*-e2e.ts
./make-client-mutants-custody.sh > /tmp/make-client-mutants.log 2>&1 || { echo "FAIL: make-client-mutants-custody.sh"; tail -5 /tmp/make-client-mutants.log; exit 1; }
# the unmutated client must pass everything first (a mutant is only killed by a row that passes on the original)
cd e2e
for t in custody-client5-unit custody-client6-unit; do $TSX $t.ts > /tmp/green-$t.log 2>&1 || { echo "FAIL: $t fails on the head client"; tail -3 /tmp/green-$t.log; exit 1; }; done
FUZZ_FAILFAST=1 $TSX custody-fee-fuzz.ts $N 17 > /tmp/green-fuzz.log 2>&1 || { echo "FAIL: the fuzz fails on the head client"; tail -3 /tmp/green-fuzz.log; exit 1; }
run1() { m=$1; c=../client/custody_mut_$m.js; d=$(mktemp -d)
  CUSTODY_CLIENT=$c $TSX custody-client5-unit.ts > $d/u5 2>&1; r5=$?
  CUSTODY_CLIENT=$c $TSX custody-client6-unit.ts > $d/u6 2>&1; r6=$?
  CUSTODY_CLIENT=$c FUZZ_FAILFAST=1 $TSX custody-fee-fuzz.ts $N 17 > $d/fz 2>&1; rf=$?
  k=""; [ $r5 -ne 0 ] && k="$k unit5"; [ $r6 -ne 0 ] && k="$k unit6"; [ $rf -ne 0 ] && k="$k fuzz"
  rows=$(grep -E "^FAIL" $d/u6 | sed 's/^FAIL \([^:]*\):.*/\1/' | head -4 | tr '\n' ' ')
  fz=$(grep -E "^EX " $d/fz | head -1 | cut -c1-60)
  # a mutant the fuzz cannot load or run is not a kill: it must be a generator bug (r18: a unit6 FATAL from a mutant that throws while the fuzz,
  # which catches each call, reports mismatches, is a kill by the fuzz)
  grep -q "CUSTODY FEE FUZZ: FATAL" $d/fz 2>/dev/null && k="$k FATAL"
  printf "%s\t%s\t%s\t%s\t%s\n" "$m" "$([ -n "$k" ] && ! echo "$k" | grep -q FATAL && echo KILLED || echo SURVIVED)" "$(echo $k)" "$rows" "$fz"; rm -rf $d; }
export -f run1; export TSX N
ls ../client/custody_mut_*.ts | sed 's#.*/custody_mut_##; s#\.ts$##' | sort | xargs -P "$J" -I{} bash -c 'run1 {}' | sort > "$OUT"
cd ..
n=$(wc -l < "$OUT"); s=$(grep -c "SURVIVED" "$OUT" || true)
cat "$OUT" | cut -c1-200
echo "custody client mutants: $n generated, $((n - s)) KILLED, $s SURVIVED (unit5 + unit6 + fuzz N=$N seed 17)"
[ "$n" -gt 40 ] || { echo "FAIL: only $n mutants generated"; exit 1; }
c=$(grep -c "^cbop" "$OUT" || true); [ "$c" -ge 60 ] || { echo "FAIL: only $c ComputeBudget operator mutants (cbop) generated"; exit 1; }
# the fuzz itself (not only a unit row) must kill these: the council mutants of r17-r19 and cbop19 (council r19 #2: a false form flag)
for m in xSIGNLIM xSIGNPRICE xCAPSLACK xFIRSTBYTE xLIM0 xPRE7BIT aDISC6 aLOADMAX aTRAIL2REJ aHEAP0 rMOD512 rMOD2048 aLONGIGN aLONGVAL0 aLONG32 aDISCLONG aDISCLONGIGN aDUPZERO zacc zform cbop19; do grep -q "^$m	KILLED	.*fuzz" "$OUT" || { echo "FAIL: the fuzz does not kill $m"; exit 1; }; done
[ "$s" -eq 0 ] || { echo "FAIL: surviving mutants"; grep SURVIVED "$OUT"; exit 1; }
rm -f client/custody_mut_*.ts e2e/custody-findings5-cm-*-e2e.ts
