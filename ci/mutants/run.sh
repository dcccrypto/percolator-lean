#!/bin/bash
# run.sh ID: apply kernel mutant ID (K00 = none) to the #236/#237 backport source, rebuild the ELFs, run the whole boring suite, print the failing test names.
set -uo pipefail
ID=${1:?id}
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH
cd "$(dirname "$0")/../.."
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -c1-64; }
echo "tree $(git rev-parse HEAD) test-file sha256 $(sha svm-runner/src/boring_tests.rs)"
python3 ci/mutants/mutate.py "$ID" || { echo "$ID FATAL setup: mutate"; exit 1; }
echo "Kernels.lean sha256 $(sha Percolator/Core/Kernels.lean)"
LSV=.lake/packages/lean-svm
lake build lean-svm:lean-svm >lean-svm.log 2>&1 || { tail -20 lean-svm.log; echo "$ID FATAL setup: lean-svm"; exit 1; }
mkdir -p build
for spec in "Percolator.Core.Dispatch Percolator.Core.entrypoint percolator.so" "Percolator.Matcher Percolator.Matcher.entrypoint matcher.so" "Percolator.OracleAdapter Percolator.OracleAdapter.entrypoint oracle_adapter.so" "Percolator.RewardModule Percolator.RewardModule.entrypoint reward_module.so" "Percolator.InsuranceModule Percolator.InsuranceModule.entrypoint insurance_module.so" "Percolator.PercolatorVault Percolator.PercolatorVault.entrypoint percolator_vault.so" "Percolator.EvilMatcher Percolator.EvilMatcher.entrypoint evil_matcher.so" "Percolator.LimitMatcher Percolator.LimitMatcher.entrypoint limit_matcher.so" "Percolator.OracleAmmMatcher Percolator.OracleAmmMatcher.entrypoint oracle_amm_matcher.so" "Percolator.EwmaOracle Percolator.EwmaOracle.entrypoint ewma_oracle.so" "Percolator.GovernanceModule Percolator.GovernanceModule.entrypoint governance_module.so" "Percolator.IncentivesModule Percolator.IncentivesModule.entrypoint incentives_module.so" "Examples.Noop Examples.Noop.entrypoint noop.so"; do
  set -- $spec
  lake build "$1" >lake-$3.log 2>&1 </dev/null || { tail -20 lake-$3.log; echo "$ID FATAL setup: lake build $1"; exit 1; }
  LEAN_PATH="$LSV/.lake/build/lib/lean:.lake/build/lib/lean" "$LSV/.lake/build/bin/lean-svm" build "$1" "$2" -o "build/$3" --certify >cert-$3.log 2>&1 </dev/null \
    || { tail -20 cert-$3.log; echo "$ID FATAL setup: certify $1"; exit 1; }
  echo "elf $3 sha256 $(sha build/$3)"
done
( cd svm-runner && cargo +1.98.1 test --release -- --test-threads=4 ) >test.log 2>&1
grep -E "^test .* (ok|FAILED)$" test.log | sort > results.txt
n_ok=$(grep -c " ok$" results.txt); n_fail=$(grep -c " FAILED$" results.txt)
echo "$ID RESULT ok=$n_ok failed=$n_fail"
grep " FAILED$" results.txt | sed 's/^test //; s/ \.\.\. FAILED//' | sort | tr '\n' ' ' | sed "s/^/$ID FAILSET: /"; echo
