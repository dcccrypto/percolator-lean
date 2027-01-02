#!/usr/bin/env bash
# runmend.sh JOBSDIR PROCS: every jobs file of this shard, a few at a time; after a crash the rest goes on
set -uo pipefail
mkdir -p /tmp/jobs; tar -C /tmp/jobs -xzf "$1.tgz"; J=/tmp/jobs; P=$2; export BED=$GITHUB_WORKSPACE/bed O=/tmp/out; mkdir -p $O; cd /w/src
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 BED_IMPORTS=BedStub LEAN_NUM_THREADS=2
export LEAN_PATH="$(lake env printenv LEAN_PATH):$BED"
(cd $BED && lean -o BedStub.olean BedStub.lean) || exit 1
# memory: what is the biggest Lean doing, and stop it before the machine dies
( while sleep 2; do a=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo); set -- $(ps -eo pid,rss,comm --sort=-rss | awk '$3~/^lean/{print $1,int($2/1024);exit}'); [ -n "${1:-}" ] || continue
    n=$((${n:-0}+1)); [ $((n%15)) = 0 ] && echo "$(date +%T) free $a MB, biggest $2 MB $(tr '\0' ' ' < /proc/$1/cmdline | cut -c1-160)" >> $O/mem.txt
    if [ "$a" -lt 1500 ]; then echo "$(date +%T) KILL free $a MB, biggest $2 MB $(tr '\0' ' ' < /proc/$1/cmdline | cut -c1-200)" >> $O/mem.txt; kill -9 $1; sleep 4; fi; done ) &
W=$!
one(){ f=$(basename "$1" .jobs); o=$O/$f.jsonl; f=${f//+//}
  for k in 1 2 3 4; do ( ulimit -v 48000000; ulimit -d ${DCAP:-9000000}; timeout 9000 python3 $GITHUB_WORKSPACE/bin/${MENDER:-mend}.py "$f" "$1" "$o" ) 2> "$o.err" && return 0; echo "$f: try $k: $(tail -c 300 "$o.err")"; done; }
export -f one
ls -S $J/*.jobs | xargs -P $P -I{} bash -c 'one {}'
kill $W; cat $O/*.jsonl | wc -l
m=0; for j in $J/*.jobs; do a=$(wc -l < "$j"); b=$(cat "$O/$(basename "$j" .jobs).jsonl" 2>/dev/null | wc -l); [ "$b" -ge "$a" ] || { echo "MISSING: $j $b of $a"; m=1; }; done; exit $m
