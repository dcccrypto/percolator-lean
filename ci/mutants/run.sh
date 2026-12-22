#!/bin/bash
# run.sh ID: apply mutant ID (M00 = none) to the #194 backport source, rebuild the 4 ELFs the test loads, run the Op 9 test.
# Prints one verdict line: "<ID> KILLED|SURVIVED ..." (KILLED = the test failed; the first panic message follows).
set -uo pipefail
ID=${1:?id}
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH
cd "$(dirname "$0")/../.."
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -c1-64; }
TEST=boring_96_vault_dust_pending
echo "tree $(git rev-parse HEAD) test-file sha256 $(sha svm-runner/src/boring_tests.rs)"
python3 ci/mutants/mutate.py "$ID" || { echo "$ID FATAL setup: mutate"; exit 1; }
echo "PercolatorVault.lean sha256 $(sha Percolator/PercolatorVault.lean)"
LSV=.lake/packages/lean-svm
lake build lean-svm:lean-svm >lean-svm.log 2>&1 || { tail -20 lean-svm.log; echo "$ID FATAL setup: lean-svm"; exit 1; }
mkdir -p build
for spec in "Percolator.Core.Dispatch Percolator.Core.entrypoint percolator.so" "Percolator.OracleAdapter Percolator.OracleAdapter.entrypoint oracle_adapter.so" "Percolator.OracleAmmMatcher Percolator.OracleAmmMatcher.entrypoint oracle_amm_matcher.so" "Percolator.PercolatorVault Percolator.PercolatorVault.entrypoint percolator_vault.so"; do
  set -- $spec
  lake build "$1" >lake-$3.log 2>&1 </dev/null || { tail -20 lake-$3.log; echo "$ID FATAL setup: lake build $1"; exit 1; }
  LEAN_PATH="$LSV/.lake/build/lib/lean:.lake/build/lib/lean" "$LSV/.lake/build/bin/lean-svm" build "$1" "$2" -o "build/$3" --certify >cert-$3.log 2>&1 </dev/null \
    || { tail -20 cert-$3.log; echo "$ID FATAL setup: certify $1"; exit 1; }
  echo "elf $3 sha256 $(sha build/$3)"
done
( cd svm-runner && cargo +1.98.1 test --release "$TEST" -- --nocapture ) >test.log 2>&1
rc=$?
if [ $rc -eq 0 ]; then echo "$ID SURVIVED: $TEST passes on the mutated vault ELF $(sha build/percolator_vault.so)"; exit 0; fi
if ! grep -q "panicked at" test.log; then tail -30 test.log; echo "$ID FATAL setup: test did not run (build error?)"; exit 1; fi
MSG=$(grep -A1 "panicked at" test.log | tr '\n' ' ' | cut -c1-400)
echo "$ID KILLED by $TEST: $MSG"
