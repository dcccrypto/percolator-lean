#!/bin/bash
# One line per v3 run (label, ok/FAIL counts, verdict, ELF) and the FAIL row ids; writes e2e/out/batch-summary-v3.txt.
cd "$(dirname "$0")/out"
{ for o in batch-v3-*.out batch-r2-red-*.out batch-r2mut-*.out batch-v3red-*.out batch-v3fxred-*.out; do
    [ -f "$o" ] || continue; l=${o#batch-}; l=${l%.out}
    elf=$(grep -m1 'tranche ELF:' "$o" | awk '{print substr($5,1,16)}')
    v=$(grep -Eo 'GREEN in [0-9]+s|RED in [0-9]+s|FAILED: [^;]*' "$o" | tail -1)
    printf '%-26s ok %3d FAIL %2d  %-16s elf %s\n' "$l" "$(grep -c '^ok' "$o")" "$(grep -c '^FAIL' "$o")" "$v" "$elf"
    grep '^FAIL' "$o" | awk '{print "    RED " $2}' | sed 's/:$//'
  done; } | tee batch-summary-v3.txt
