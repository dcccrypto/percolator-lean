#!/bin/bash
# Fail-first (RED) evidence for FeedRelay: build each mutant (make-variants-feedrelay.sh) and run the same e2e scenario against it.
# Expected: every run exits 1 with the rows named in make-variants-feedrelay.sh failing; summary in e2e/out/feedrelay-red-summary.txt
set -uo pipefail; cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
S=out/feedrelay-red-summary.txt; : > $S
[ "${SKIP_BUILD:-0}" = 1 ] || ../make-variants-feedrelay.sh > ../logs/elf-feedrelay-variants.log 2>&1 || { echo "variant build failed"; tail -20 ../logs/elf-feedrelay-variants.log; exit 1; }
for v in ${@:-stub nohaltpush nohaltcrank flipsign nocap emptyfund nocarry nocapgate holdatmin nofullcarry nonet nonetdir noinitbound noinitmin nomingate nodeadband nodecay}; do
  FEED_RELAY_SO=$PWD/../build/feedrelay_$v.so TEST=feedrelay-e2e.ts ./e2e-feedrelay.sh red-$v > /tmp/fr-red-$v.out 2>&1
  echo "== $v: $(grep -E 'FEEDRELAY E2E: ' /tmp/fr-red-$v.out | tail -1)" | tee -a $S
  grep -E '^FAIL' /tmp/fr-red-$v.out | cut -c1-200 | sed 's/^/   /' | tee -a $S
done
