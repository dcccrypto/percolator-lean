#!/bin/bash
# atk.sh I N : every N-th line of atk.txt from line I on, one a processor
cd "$(dirname "$0")"; export H=$PWD; mkdir -p out; [ -e companions34/node_modules ] || ln -s ../companions/node_modules companions34/node_modules
export CORE_DIR=$H/core30 CORE_SO=$H/core30/percolator.so RECORDS_LEAN=$H/core30/Records.lean OURS_DIR=$H/elfs34 RISK_SO=$H/elfs34/risk_controller.so LTV_SO=$H/elfs34/long_tail_vault.so NET=mainnet CLOSED=1
one() { n=$1 s=$2; shift 2; for a in "$@"; do export "${a?}"; done; bash companions34/e2e/rw/run.sh $s > out/$n.log 2>&1; echo "exit $?" >> out/$n.log; }; export -f one
awk -v i=$1 -v n=$2 'NF && (NR-1)%n==i' atk.txt | xargs -P ${JOBS:-4} -L 1 bash -c 'one "$@"' _
grep -L "^exit 0" out/*.log || true; tail -n 3 out/*.log | cut -c1-300
