#!/usr/bin/env bash
# run.sh JOBSDIR SECONDS PROCS: replay every jobs file of this shard, a few at a time, and try again after a crash
set -uo pipefail
mkdir -p /tmp/jobs; tar -C /tmp/jobs -xzf "$1.tgz"; J=/tmp/jobs; S=$2; P=$3; B=$GITHUB_WORKSPACE/bed; O=/tmp/out; mkdir -p $O; cd /w/src
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 BED_IMPORTS=${BED_IMPORTS:-BedStub,Std.Tactic.BVDecide,Lean.LibrarySuggestions.Default,Aesop}
export LEAN_NUM_THREADS=2 S B O
export LEAN_PATH="$(lake env printenv LEAN_PATH):$B:/w/aesop/.lake/build/lib/lean:/w/aesop/.lake/packages/batteries/.lake/build/lib/lean"
for m in $B/*.lean; do n=$(basename $m .lean); [ $n = Replay ] || (cd $B && lean -o $n.olean $n.lean) || exit 1; done
one(){ f=$(basename "$1" .jobs); f=${f//+//}; o=$O/$(basename "$1" .jobs).jsonl
  for k in 1 2 3 4 5 6; do
    ( ulimit -v 48000000; timeout 5400 lean --run $B/Replay.lean "$f" "$1" "$o" "$S" ) 2> "$o.err"; r=$?
    grep -q '"id":"end"' "$o" 2>/dev/null && break
    echo "$f: try $k ended with $r: $(head -c 300 "$o.err")"
    [ -s "$o" ] && python3 -I $GITHUB_WORKSPACE/bin/crashed.py "$o"
  done; }
export -f one
ls -S $J/*.jobs | xargs -P $P -I{} bash -c 'one {}'
cat $O/*.jsonl | grep -v '"start"' > /tmp/all.jsonl; wc -l /tmp/all.jsonl
m=0; for j in $J/*.jobs; do grep -q '"id":"end"' "$O/$(basename "$j" .jobs).jsonl" 2>/dev/null || { echo "NOT REPLAYED: $j"; m=1; }; done; exit $m
