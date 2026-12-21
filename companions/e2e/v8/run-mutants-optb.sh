#!/bin/bash
# rc-option-b: kill-check of the Rc8h* ELF mutants (Rc8hAnyStatus / LongOnly / ShortOnly / And change the pure guard and are killed by the kernel: ci/check-risk-mutants.sh) on the head test file (e2e/v8/rc-optb-e2e.ts). Each mutant runs only its target sections
# (SCEN) and is KILLED if a row FAILs there. Needs the ELFs built first: ./make-variants-risk-v8.sh Rc8hNoLock Rc8hNoSigma Rc8hRxLocked Rc8hInitNoFee Rc8NoLpwLock. Usage: e2e/v8/run-mutants-optb.sh [names...]; consoles $OUT/<name>.console; summary $OUT/summary.txt
set -u
C=${C:-$(cd "$(dirname "$0")/../.." && pwd)}; E=${ELFS:-/tmp/rcA/elfs}; L1=${LTV_SO:-$E/ltv-202cdb29.so}; FR=${FEED_RELAY_SO:-$E/feedrelay-a9397645.so}   # ELFS: dir with the LTV 202cdb29 and FeedRelay a9397645 ELFs
O=${OUT:-$C/e2e/out/mut-optb}; mkdir -p $O; : > $O/summary.txt
MUTS="Rc8hNoLock|risk_8hnolock|OBA,OBE|OBA1.lp-fully-locked-while-the-hedged-pair-is-open
Rc8hNoSigma|risk_8hnosigma|OBD|OBD1.lowering-refused-while-open
Rc8hRxLocked|risk_8hrxlocked|OBS|OBS1.receiver-withdrawals-keep-their-old-gate
Rc8hInitNoFee|risk_8hinitnofee|OBF|OBF1.spread-below-two-fees-refused-at-initrisk
Rc8NoLpwLock|risk_8nolpwlock|OBW|OBW3.winddown-edge-is-the-stress-lock"
port=23000
while IFS='|' read -r name elf scen row; do
  [ $# -gt 0 ] && ! printf '%s\n' "$@" | grep -qx "$name" && continue
  so=$C/build/$elf.so; [ -f $so ] || { echo "MISSING $name ($so)" | tee -a $O/summary.txt; continue; }
  port=$((port+10))
  ( SCEN=$scen RISK_SO=$so TEST=v8/rc-optb-e2e.ts RPC_PORT=$port MIX_TAG=-mut$name LTV_SO=$L1 FEED_RELAY_SO=$FR C=$C \
    $HOME/orch-lab/bin/heavy run --name rcB-mut-$name --prio 5 --mem 6 -- $C/e2e/v8/e2e-ltv-rcv8-close.sh mut-$name > $O/$name.console 2>&1
    if grep -q "^FAIL $row" $O/$name.console; then echo "KILLED   $name by $row ($(shasum -a 256 $so | cut -c1-16))" >> $O/summary.txt; else echo "NOT KILLED $name (row $row did not FAIL; $(grep -c '^FAIL' $O/$name.console) FAIL lines)" >> $O/summary.txt; fi ) &
done < <(echo "$MUTS")
wait; cat $O/summary.txt
