#!/bin/bash
# scenes.sh control|taken : `control` runs the doors on the program of before (they must be open), `taken` everything on PoolTaken.lean. ELFs: core/, old/, new/ beside companions/.
R=$(cd "$(dirname "$0")/../.." && pwd); cd "$R/companions" || exit 2; mkdir -p /tmp/look; export CORE_DIR=$R/core CORE_SO=$R/core/percolator.so
job() { local n=$1 d=$2; shift 2; ( export OURS_DIR=$R/$d RISK_SO=$R/$d/risk_controller.so LTV_SO=$R/$d/long_tail_vault.so RELAY_SO=$R/$d/feed_relay.so; env "$@" > "/tmp/look/$n.log" 2>&1; echo $? > "/tmp/look/$n.rc" ) & }
rm -f /tmp/look/*
if [ "$1" = control ]; then for i in 0 1 2; do job old-$i old OLD=1 VERBOSE=1 PART=$i/3 e2e/rw/run.sh look-doors; done
else for i in 0 1 2; do job doors-$i new VERBOSE=1 PART=$i/3 e2e/rw/run.sh look-doors; done; wait; for s in 1 2 3; do job fuzz-$s new SEED=$s e2e/rw/run.sh look-fuzz; done; job lie new LIE=1 SEED=4 RUNS=6 e2e/rw/run.sh look-fuzz; wait
  python3 -I look/adapt.py e2e/rw/orders-servers.ts look/scenes-servers.ts e2e/rw/.look-servers.ts; export SERVER=orders-server/server-taken.ts
  # these measure milliseconds: two at a time, each with two or three server processes
  job servers-two new PART=0/1 LOG=1 e2e/rw/run.sh .look-servers; job servers-three new THREE=1 LOG=1 e2e/rw/run.sh .look-servers; fi
wait; r=0; for f in /tmp/look/*.rc; do n=$(basename "$f" .rc); echo "== $n exit $(cat "$f")"; grep -E "^ *FAIL|^ok |^NUM|^WHY|ok / |rror" "/tmp/look/$n.log" | cut -c1-420 | head -70; [ "$(cat "$f")" = 0 ] || r=1; done; exit $r
