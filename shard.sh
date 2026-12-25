#!/bin/bash
# shard.sh I N : every N-th line of runs.txt from line I on; one run per processor; out/I.jsonl = one line per run
cd "$(dirname "$0")"; export H=$PWD; mkdir -p j out; export CORE_DIR=$H/core CORE_SO=$H/core/percolator.so RECORDS_LEAN=$H/core/Records.lean OURS_DIR=$H/elfs RISK_SO=$H/elfs/risk_controller.so
one() { n=$1; shift; export NAME=$n OUT=$H/j/$n.jsonl; for a in "$@"; do case $a in PX=*) export PX=$H/${a#PX=};; *) export "${a?}";; esac; done; if bash companions/e2e/rw/run.sh economy > j/$n.log 2>&1; then python3 crowds.py $OUT > out/$n.json; else echo "{\"name\":\"$n\",\"bad\":98,\"first\":[\"the run failed\"]}" > out/$n.json; tail -c 600 j/$n.log; fi; [ "${KEEP:-0}" = 1 ] && gzip -c $OUT > out/$n.jsonl.gz; rm -f $OUT; cut -c1-160 out/$n.json; }; export -f one
awk -v i=$1 -v n=$2 'NF && (NR-1)%n==i' runs.txt | xargs -P ${JOBS:-4} -I{} bash -c 'one {}'; cat out/*.json > out/$1.jsonl; rm -f out/*.json
