#!/bin/bash
# run.sh DIR ID... : control run on the unmodified set, then per mutant: apply, compile the one program, run the boring_ tests, name the killers.
set -uo pipefail
H=$(cd "$(dirname "$0")" && pwd); D=$1; shift; cd "$D"; PWD0=$PWD; LSV=.lake/packages/lean-svm; mkdir -p build /tmp/m; cp $H/so/*.so build/
tests() { ( cd svm-runner && cargo test --release boring_ -- --test-threads 4 ) >/tmp/m/$1.test 2>&1; grep -E '^test result: .* (passed|failed)' /tmp/m/$1.test | grep -v ' 0 passed; 0 failed' ; }
why() { python3 - "$1" <<'P'
import re, sys
s = open(sys.argv[1], errors="replace").read()
for m in re.finditer(r"^---- (\S+) stdout ----\n(.*?)(?=^---- |\nfailures:)", s, re.S | re.M):
    b = m.group(2); p = re.search(r"panicked at ([^\n]*):\n(.*?)(?=\nnote:|\nstack|\Z)", b, re.S)
    msg = " ".join((p.group(2) if p else b).split())
    c = re.search(r"Custom\((\d+)\)", msg)
    print(m.group(1).split("::")[-1], ("Custom(%s) " % c.group(1) if c else "") + msg[:260], sep="\t")
P
}
echo "test file $(sha256sum svm-runner/src/boring_tests.rs)"; sha256sum build/percolator.so build/oracle_adapter.so
echo "CONTROL $(tests control)"; why /tmp/m/control.test
lake build lean-svm:lean-svm >/tmp/m/lsv.log 2>&1 || { tail -30 /tmp/m/lsv.log; exit 1; }
rc=0
for i in "$@"; do
  L=$(python3 $H/mutants.py apply $i .); f=$(echo "$L" | cut -d' ' -f2 | cut -d: -f1); cp $H/so/*.so build/
  case $f in *SimpleOps*) mod=Percolator.Core.Dispatch; e=Percolator.Core.entrypoint; o=percolator;; *) mod=Percolator.OracleAdapter; e=$mod.entrypoint; o=oracle_adapter;; esac
  if ! lake build $mod >/tmp/m/$i.lake 2>&1; then echo "MUTANT $L NOT BUILT: $(grep -m1 error /tmp/m/$i.lake)"; rc=1; git checkout -q .; continue; fi
  rm build/$o.so; LEAN_PATH="$LSV/.lake/build/lib/lean:.lake/build/lib/lean" $LSV/.lake/build/bin/lean-svm build $mod $e -o build/$o.so >/tmp/m/$i.elf 2>&1 || { echo "MUTANT $L NOT COMPILED"; tail -5 /tmp/m/$i.elf; rc=1; git checkout -q .; continue; }
  h=$(sha256sum build/$o.so | cut -c1-64); r=$(tests $i); why /tmp/m/$i.test >/tmp/m/$i.why
  if [ -s /tmp/m/$i.why ]; then while IFS=$'\t' read -r t m; do echo "MUTANT $i $f KILLED by $t: $m"; done </tmp/m/$i.why; echo "MUTANT $L elf $h | $r"; else echo "MUTANT $L SURVIVED the svm-runner suite, elf $h | $r"; fi
  if [ -n "${HARNESS:-}" ] && [ $o = percolator ]; then
    ( cd $HARNESS && SCENARIO_TRACE=1 SCENARIO_ELF_OVERRIDE=core_percolator=$PWD0/build/percolator.so cargo test --release --test core_funding_units -- --nocapture ) >/tmp/m/$i.h 2>&1
    if grep -q "^VERDICT core-funding-k-units FAIL" /tmp/m/$i.h; then echo "MUTANT $i $f KILLED by core_nets_price_and_funding_in_k_units: $(grep -m1 ' FAIL ' /tmp/m/$i.h | cut -c1-240)"
    else echo "MUTANT $i SURVIVED core_nets_price_and_funding_in_k_units: $(grep -m1 VERDICT /tmp/m/$i.h; tail -2 /tmp/m/$i.h)"; fi
  fi
  git checkout -q .
done
exit $rc
