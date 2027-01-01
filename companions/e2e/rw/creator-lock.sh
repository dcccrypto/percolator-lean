#!/bin/bash
# creator-lock.sh: every part of creator-lock.ts, J of them at a time (each has its own simulator). CORE_SO, RISK_SO.. as for run.sh. Fails when one part fails.
D=$(cd "$(dirname "$0")" && pwd); O=${OUT:-/tmp}/creator-lock-parts; mkdir -p "$O"; rm -f "$O"/*.log; export D O
one() { n=$(echo "$*" | tr ' =' '--'); env VERBOSE=1 "$@" "$D/run.sh" creator-lock > "$O/$n.log" 2>&1; r=$?; [ $r = 0 ] || touch "$O/FAILED"; echo "== $*: exit $r"; grep -E "^FAIL|^TIME|^seed|rror|ok / " "$O/$n.log" | cut -c1-400; }
export -f one; rm -f "$O/FAILED"
{ for p in BIRTH,NOTICE DOOR,DEAD OPEN CLOSE FAR,THIN LAST PAUSE,FIRST WIDE PAIR,SLIM ALONE,WICK BOTH TABLE,THIRD,GONE,LATE HELD,TWICE MARGIN SLOW TWO,OLD,PYTH; do echo "PARTS=$p"; done; for f in 1 6 11 16; do echo "PARTS=RANDOM FROM=$f TO=$((f + 4))"; done; } | xargs -P "${J:-4}" -L 1 bash -c 'one "$@"' _
[ ! -e "$O/FAILED" ]
