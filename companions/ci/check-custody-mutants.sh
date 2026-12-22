#!/bin/bash
# CI (council lean-custody-r17 #1, lane beta-accept custody-text, r18): the mutation gate for the custody client. Every mutant that
# make-client-mutants-custody.sh generates (one exact edit of client/custody.ts, the council's mutants included) must be KILLED by unit5, unit6
# or the differential fuzz (e2e/custody-fee-fuzz.ts against the independent Agave reference e2e/custody-agave-ref.ts), run on the mutant through
# CUSTODY_CLIENT. A mutant that all three accept SURVIVED and fails the job, as does a generator that cannot apply an anchor.
# The e2e-only kill (findings5 on a simnet) is not used here: the gate is offline. Writes a table to $OUT (default /tmp/custody-mutants.tsv).
# Usage: ./ci/check-custody-mutants.sh   (needs node + `npm ci` in companions/, see ci/node-deps.sh)
set -uo pipefail; cd "$(dirname "$0")/.."
OUT=${OUT:-/tmp/custody-mutants.tsv}; N=${MUTANT_FUZZ_N:-3000}; J=${MUTANT_JOBS:-4}
# FAMILY: named (the hand-named council mutants + cbop operator mutants: killer columns are checked), op (the generated money-path family, checklist item 4;
# its own CI job), all (default). Survivors of the op family must be listed in ci/opmut-equiv-*.tsv with a reason (key: function, line, operator, edit).
FAMILY=${FAMILY:-all}; SHARD_I=${SHARD_I:-0}; SHARD_N=${SHARD_N:-1}   # SHARD_I/SHARD_N: the op mutants whose number mod N is I (CI runs 4 shards: one runner took more than 60 min)
 MANIFEST=${OPMUT_MANIFEST:-/tmp/custody-opmutants.tsv}
TSX=$PWD/node_modules/.bin/tsx; [ -x "$TSX" ] || { echo "FAIL: $TSX missing (npm ci)"; exit 1; }
rm -f client/custody_mut_*.ts e2e/custody-findings5-cm-*-e2e.ts
./make-client-mutants-custody.sh > /tmp/make-client-mutants.log 2>&1 || { echo "FAIL: make-client-mutants-custody.sh"; tail -5 /tmp/make-client-mutants.log; exit 1; }
# the unmutated client must pass everything first (a mutant is only killed by a row that passes on the original)
cd e2e
U7=$(ls custody-client7-*-unit.ts 2>/dev/null | sed 's/\.ts$//' | tr '\n' ' ')   # generated-mutant kill tests (checklist item 4), one file per function group
for t in custody-client5-unit custody-client6-unit $U7; do $TSX $t.ts > /tmp/green-$t.log 2>&1 || { echo "FAIL: $t fails on the head client"; tail -3 /tmp/green-$t.log; exit 1; }; done
FUZZ_FAILFAST=1 $TSX custody-fee-fuzz.ts $N 17 > /tmp/green-fuzz.log 2>&1 || { echo "FAIL: the fuzz fails on the head client"; tail -3 /tmp/green-fuzz.log; exit 1; }
run1() { m=$1; c=../client/custody_mut_$m.js; d=$(mktemp -d); k=""
  # staged, cheapest first: a mutant that unit5 / unit6 / the coverage mirror kills is not run through the fuzz (fuzz levels A-C take ~20 s)
  CUSTODY_CLIENT=$c $TSX custody-client5-unit.ts > $d/u5 2>&1 || k="$k unit5"
  CUSTODY_CLIENT=$c $TSX custody-client6-unit.ts > $d/u6 2>&1 || k="$k unit6"
  for t in $U7; do CUSTODY_CLIENT=$c $TSX $t.ts > $d/u7 2>&1 || { k="$k unit7"; break; }; done
  CUSTODY_CLIENT=$c $TSX custody-coverage-diff.ts > $d/cv 2>&1 || k="$k coverage"
  # the named and cbop mutants run every killer (the "required by the fuzz" list below reads the killer column); the generated op* mutants stop at the first kill
  if [ -z "$k" ] || ! case "$m" in op[0-9]*) true;; *) false;; esac; then
    CUSTODY_CLIENT=$c FUZZ_FAILFAST=1 $TSX custody-fee-fuzz.ts $N 17 > $d/fz 2>&1 || k="$k fuzz"
  fi
  rows=$(grep -E "^FAIL" $d/u6 2>/dev/null | sed 's/^FAIL \([^:]*\):.*/\1/' | head -4 | tr '\n' ' ')
  fz=$(grep -E "^EX " $d/fz 2>/dev/null | head -1 | cut -c1-60)
  # a mutant the fuzz cannot load or run is not a kill: it must be a generator bug (r18: a unit6 FATAL from a mutant that throws while the fuzz,
  # which catches each call, reports mismatches, is a kill by the fuzz)
  grep -q "CUSTODY FEE FUZZ: FATAL" $d/fz 2>/dev/null && k="$k FATAL"
  printf "%s\t%s\t%s\t%s\t%s\n" "$m" "$([ -n "$k" ] && ! echo "$k" | grep -q FATAL && echo KILLED || echo SURVIVED)" "$(echo $k)" "$rows" "$fz"; rm -rf $d; }
export -f run1; export TSX N U7
ls ../client/custody_mut_*.ts | sed 's#.*/custody_mut_##; s#\.ts$##' | sort | { case "$FAMILY" in named) grep -v '^op[0-9]';; op) grep '^op[0-9]' | awk -v i=$SHARD_I -v n=$SHARD_N '{ if ((substr($0,3)+0) % n == i) print }';; *) cat;; esac; } | xargs -P "$J" -I{} bash -c 'run1 {}' | sort > "$OUT"
cd ..
n=$(wc -l < "$OUT"); s=$(grep -c "SURVIVED" "$OUT" || true)
cat "$OUT" | cut -c1-200
echo "custody client mutants: $n generated, $((n - s)) KILLED, $s SURVIVED (unit5 + unit6 + fuzz N=$N seed 17)"
if [ "$FAMILY" != op ]; then
  [ "$n" -gt 40 ] || { echo "FAIL: only $n mutants generated"; exit 1; }
  c=$(grep -c "^cbop" "$OUT" || true); [ "$c" -ge 60 ] || { echo "FAIL: only $c ComputeBudget operator mutants (cbop) generated"; exit 1; }
  # the fuzz itself (not only a unit row) must kill these: the council mutants of r17-r19 and cbop19 (council r19 #2: a false form flag)
  for m in xSIGNLIM xSIGNPRICE xCAPSLACK xFIRSTBYTE xLIM0 xPRE7BIT aDISC6 aLOADMAX aTRAIL2REJ aHEAP0 rMOD512 rMOD2048 aLONGIGN aLONGVAL0 aLONG32 aDISCLONG aDISCLONGIGN aDUPZERO zacc zform cbop19 rLMAXIGN rLIMPRICED rDISCIGN497 FACCAFTERREJ FACCONCE FFORMONCE; do grep -q "^$m	KILLED	.*fuzz" "$OUT" || { echo "FAIL: the fuzz does not kill $m"; exit 1; }; done
fi
if [ "$FAMILY" != named ]; then
  # the generated op family: a survivor must be listed in ci/opmut-equiv-*.tsv (key = function, line, operator, edit; the reason is read by the council)
  g=$(grep -c "^op" "$OUT" || true); [ "$g" -ge $((800 / SHARD_N)) ] || { echo "FAIL: only $g generated op mutants"; exit 1; }
  python3 -I - "$OUT" "$MANIFEST" <<'PY' || exit 1
import sys, glob
out, man = sys.argv[1], sys.argv[2]
key = {}
for l in open(man):
    f = l.rstrip("\n").split("\t")
    key[f[0]] = tuple(f[1:5])
eq = {}
for fn in sorted(glob.glob("ci/opmut-equiv-*.tsv")):
    for l in open(fn):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 6 and f[0].startswith("op"): eq[tuple(f[1:5])] = f[5]
surv = [l.split("\t")[0] for l in open(out) if l.split("\t")[1] == "SURVIVED" and l.startswith("op")]
bad = [m for m in surv if key.get(m) not in eq]
used = {key[m] for m in surv}
print(f"op family: {len(surv)} survivors, {sum(1 for m in surv if key.get(m) in eq)} listed equivalent with a reason, {len(bad)} unexplained; {len([k for k in eq if k not in used])} listed edits were killed or are stale")
for m in bad: print("UNEXPLAINED SURVIVOR", m, key.get(m))
sys.exit(1 if bad else 0)
PY
  s=$(grep -c "^[a-zA-Z0-9]*	SURVIVED" <(grep -v "^op[0-9]" "$OUT") || true)
fi
[ "$s" -eq 0 ] || { echo "FAIL: surviving mutants"; grep SURVIVED <(grep -v "^op[0-9]" "$OUT"); exit 1; }
rm -f client/custody_mut_*.ts e2e/custody-findings5-cm-*-e2e.ts
