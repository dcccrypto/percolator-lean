#!/bin/bash
# Evidence batch for council lean-ltv-r2 (lane lean-ltv-fix2). Own ports 19761+, PAR=2 simnets at a time.
# Usage: ./run-ltv-r2.sh green1|green2|red|oldharness
#   green1/green2: LTV v3 (build/long_tail_vault.so) + RC v2 a70153fc + FeedRelay 8eb83fd0: main 77+, findings (r1), findings2 (r2)
#   red:           findings2 against the REVIEWED LTV e171a6e3 (LTV_ROOT_SIZE=144, v2 root layout): S/P rows go RED, X/E rows stay GREEN
#   oldharness:    the UNMODIFIED round-2 harness (git HEAD 9284554, ~/leanmig/companions-r2head) on the reviewed LTV + RC v2: main 40/4, findings 10/2 (finding #3 RED)
cd "$(dirname "$0")"; E=$(pwd); D=$HOME/leanmig/lanes/lean-ltv-fix2/deps; R=$HOME/leanmig/lanes/lean-ltv-fix2
run() { # label port test [env...]
  l=$1; p=$2; t=$3; shift 3
  ( env RPC_PORT=$p TEST=$t "$@" ./e2e-ltv.sh $l > /tmp/ltv-r2-$l.out 2>&1; cp /tmp/ltv-r2-$l.out $R/run-$l.stdout ) &
}
case $1 in
  green1|green2) n=${1#green}
    run g$n-main 1976$n ltv-e2e.ts; run g$n-fx1 1977$n ltv-findings-e2e.ts; wait
    run g$n-fx2 1978$n ltv-findings2-e2e.ts; wait ;;
  red) run red-fx2 19791 ltv-findings2-e2e.ts LTV_SO=$D/long_tail_vault-e171a6e3-reviewed.so LTV_ROOT_SIZE=144; wait ;;
  oldharness)
    for t in ltv-e2e.ts ltv-findings-e2e.ts; do
      ( cd $HOME/leanmig/companions-r2head/e2e; l=old-${t%.ts}; env RPC_PORT=$([ $t = ltv-e2e.ts ] && echo 19801 || echo 19811) TEST=$t \
          LTV_SO=$D/long_tail_vault-e171a6e3-reviewed.so RISK_SO=$D/risk_controller-a70153fc.so FEED_RELAY_SO=$D/feedrelay-8eb83fd0.so ./e2e-ltv.sh $l > /tmp/ltv-r2-$l.out 2>&1; cp /tmp/ltv-r2-$l.out $R/run-$l.stdout ) &
    done; wait ;;
esac
for f in /tmp/ltv-r2-*.out; do echo "$f: $(grep -E 'LTV (FINDINGS2? )?E2E|LTV E2E' $f | tail -1)"; done
