#!/bin/bash
# RED evidence for BufferTranche: run the e2e against each mutant ELF (make-variants-btranche.sh) and summarise the failing rows.
# Usage: ./e2e/run-btranche-red.sh [variant...]   -> e2e/out/btranche-red-summary.txt
C=$HOME/leanmig/companions; cd $C
V=${@:-"nojuniorfirst noratio nodelay nocreator nopoolpin nominalcredit stub"}
S=${RED_SUMMARY:-$C/e2e/out/btranche-red-summary.txt}; : > $S
for v in $V; do
  while pgrep -f "surfpool start.*-p 19499" >/dev/null; do sleep 2; done
  BTRANCHE_SO=$C/build/btranche_$v.so ./e2e/e2e-btranche.sh red-$v > $C/e2e/out/btranche-red-$v.stdout 2>&1
  while pgrep -f "surfpool start.*-p 19499" >/dev/null; do sleep 2; done
  { echo "== $v: $(grep -o 'BTRANCHE E2E: .*' $C/e2e/out/btranche-red-$v.stdout | tail -1)  ELF $(shasum -a 256 build/btranche_$v.so | cut -c1-16)"; grep "^FAIL" $C/e2e/out/btranche-red-$v.stdout | cut -c1-200; grep -m1 "^FATAL" $C/e2e/out/btranche-red-$v.stdout | cut -c1-160; } >> $S
done
echo DONE >> $S
