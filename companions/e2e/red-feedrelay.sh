#!/bin/bash
# Fail-first (RED) evidence for FeedRelay: build each mutant (make-variants-feedrelay.sh) and run the same e2e scenario against it.
# Expected: every run exits 1 with the rows named in make-variants-feedrelay.sh failing; summary in $S (default
# out/feedrelay-red-summary-fix4.txt). JOBS mutants run at once, each on its own surfpool port (19400 + 10·slot).
set -uo pipefail; cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
S=${S:-out/feedrelay-red-summary-fix7.txt}; JOBS=${JOBS:-4}; mkdir -p out/red; : > $S
[ "${SKIP_BUILD:-0}" = 1 ] || ../make-variants-feedrelay.sh > ../logs/elf-feedrelay-variants.log 2>&1 || { echo "variant build failed"; tail -20 ../logs/elf-feedrelay-variants.log; exit 1; }
ALL="stub nohaltpush nohaltcrank flipsign nocap emptyfund nocarry nocapgate holdatmin nofullcarry nonet nonetdir noinitbound noinitmin nomingate nodeadband nodecay noidinit noiduse noretire nopushpda noupgauth noregistrar noownertype nodup norootmagic holdhalf nohalfhold halfzeroonly nopythonlyreg nopythonlyinit acceptall noreserve reserveowed nohalfcap noversion3 nomaxmove notypeguards notracklim nofits nok nonoop refusefails nohalvedtrk noslottag halvedempty noopnocap noopnoowes noopnofe0 noopnopu noh2 noroom dtnext0"
LONG="${LONG_MUTANTS:-notracklim nofits nok nonoop noopnopu noh2 noroom dtnext0}"   # fix rounds 6-7: these run the long-run e2e (feedrelay-longrun-e2e.ts)
run1() { # $1 = slot, $2 = mutant
  local t=feedrelay-e2e.ts; case " $LONG " in *" $2 "*) t=feedrelay-longrun-e2e.ts;; esac
  RPC_PORT=$((19400 + 10 * $1)) FEED_RELAY_SO=$PWD/../build/feedrelay_$2.so TEST=$t ./e2e-feedrelay.sh red-fix7-$2 > out/red/fr-red-$2.out 2>&1; true; }
L=(${@:-$ALL}); for ((j = 0; j < JOBS; j++)); do   # lane j runs mutants j, j+JOBS, ... one after another on its own port
  ( for ((k = j; k < ${#L[@]}; k += JOBS)); do run1 $j ${L[$k]}; done ) &
done; wait
for v in ${@:-$ALL}; do
  echo "== $v: $(grep -E 'FEEDRELAY E2E: |FATAL' out/red/fr-red-$v.out | tail -1 | cut -c1-160)" | tee -a $S
  grep -E '^FAIL' out/red/fr-red-$v.out | cut -c1-200 | sed 's/^/   /' | tee -a $S
done
