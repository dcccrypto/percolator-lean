#!/bin/bash
# Kill every built mutant (add-on checklist item 4) against the on-chain suites, fail-fast, P at a time.
# Usage: ci/btranche-mutants-run.sh <out-dir>    (needs <out-dir>/build.tsv and <out-dir>/elfs from btranche-mutants-build.sh)
# env: P (parallel simnets, default 3), BASE_PORT (default 31000), SUITES (default "main f3 f4 f5 f8 f9 f7 f6")
# Before any mutant: the head ELF must pass the same chain with no failing row (SURVIVED = green head), else the sweep stops.
# Output: <out-dir>/kills.tsv  (id <TAB> KILLED|SURVIVED|ERROR <TAB> suite <TAB> first failing row), per-run stdout in $RUNS (default <out-dir>/runs/).
set -uo pipefail
cd "$(dirname "$0")/.."
OUT=$(cd "$1" && pwd); P=${P:-3}; BASE=${BASE_PORT:-31000}; SUITES=${SUITES:-main f3 f4 f5 f8 f9 f7 f6}
RUNS=${RUNS_DIR:-$OUT/runs}   # RUNS_DIR: a separate result dir per screening stage (the ELFs and build.tsv stay in <out-dir>)
mkdir -p "$RUNS"
R=./e2e/run-btranche-mutant.sh
if [ ! -s "$RUNS/head.result" ]; then
  $R "$RUNS" head "$OUT/elfs/head.so" $BASE $SUITES > /dev/null 2>&1
fi
grep -q "^head: SURVIVED all" "$RUNS/head.result" || { echo "FAIL: the head ELF does not pass the chain: $(cat "$RUNS/head.result")"; exit 1; }
# money-path mutants first, plumbing (account-meta / length / syscall-return guards, and the requireNonDup / isWritable groups) last
todo=$(python3 - "$OUT" "$RUNS" <<'PY'
import re, sys, os
out, runs = sys.argv[1], sys.argv[2]
plumb = re.compile(r'Err\.(invalidAccountData|notEnoughAccountKeys|invalidInstructionData|accountAlreadyInitialized)|PErr\.invalidMagic|\(rc ')
man = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open('ci/btranche-mutants.tsv')}
ids = [l.split('\t')[0] for l in open(f'{out}/build.tsv') if l.split('\t')[1] == 'ELF']
def key(i):
    f = man[i]; pl = f[1] in ('GN', 'GW', 'GL') or bool(f[1] in ('G', 'B') and plumb.search(f[4]))
    return (pl, f[1] != 'B', i)
for i in sorted(ids, key=key):
    if not os.path.exists(f'{runs}/{i}.result'):
        print(i)
PY
)
one() { # $1 = id: take a free port slot (mkdir is atomic), run the chain, free the slot
  id=$1
  mkdir "$RUNS/.claim-$id" 2>/dev/null || return   # one runner per mutant, also when two sweeps run side by side
  while :; do for k in $(seq ${SLOT_BASE:-0} $((${SLOT_BASE:-0}+P-1))); do
      if mkdir "$RUNS/.slot$k" 2>/dev/null; then
        $R "$RUNS" "$id" "$OUT/elfs/$id.so" $((BASE + 10 * k + 10)) $SUITES > /dev/null 2>&1
        rmdir "$RUNS/.slot$k"; return
      fi; done; sleep 3; done
}
[ "${CLEAN:-1}" = 1 ] && { rmdir "$RUNS"/.slot* 2>/dev/null; rmdir "$RUNS"/.claim-* 2>/dev/null; }   # a claim of a dead run is dropped here (a finished run has its .result)
for id in $todo; do
  while [ "$(jobs -rp | wc -l)" -ge "$P" ]; do sleep 3; done
  one $id &
  sleep 2
done
wait
: > "$OUT/kills.tsv"
for id in $(awk -F'\t' '$2=="ELF"{print $1}' "$OUT/build.tsv"); do
  l=$(cat "$RUNS/$id.result" 2>/dev/null || echo "$id: ERROR no result")
  printf '%s\t%s\n' "$id" "$(echo "$l" | sed -E "s/^$id: //; s/ \| elf .*//" | sed -E 's/^(KILLED-FATAL|KILLED|SURVIVED|ERROR) ?/\1\t/')" >> "$OUT/kills.tsv"
done
cut -f2 "$OUT/kills.tsv" | sort | uniq -c
