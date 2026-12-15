#!/bin/bash
# One line per v4 run (council lean-earn-r3) (label, ok/FAIL counts, verdict, ELF) and the FAIL row ids; writes e2e/out/batch-summary-v4.txt.
cd "$(dirname "$0")/out"
{ for o in batch-v4-*.out batch-r3-red-*.out batch-gate-r3rev*.out batch-r3mut-*.out batch-v4r2mut-*.out batch-v4red-*.out batch-v4fxred-*.out; do
    [ -f "$o" ] || continue; l=${o#batch-}; l=${l%.out}
    elf=$(grep -m1 'tranche ELF:' "$o" | awk '{print substr($5,1,16)}')
    v=$(grep -Eo 'GREEN in [0-9]+s|RED in [0-9]+s|FAILED: [^;]*' "$o" | tail -1)
    printf '%-26s ok %3d FAIL %2d  %-16s elf %s\n' "$l" "$(grep -c '^ok' "$o")" "$(grep -c '^FAIL' "$o")" "$v" "$elf"
    grep '^FAIL' "$o" | awk '{print "    RED " $2}' | sed 's/:$//'
  done; } | tee batch-summary-v4.txt
