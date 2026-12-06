#!/usr/bin/env bash
set -euo pipefail

if [ ! -f ../lean-svm/LeanSVM/CPI.lean ] || ! grep -q "def checkTokenOr2022Prog" ../lean-svm/LeanSVM/CPI.lean; then
  echo "ERROR: sibling ../lean-svm checkout is missing or outdated (requires LeanSVM.CPI.checkTokenOr2022Prog)." >&2
  echo "       Please update ../lean-svm to latest main and rebuild it first." >&2
  exit 1
fi

echo "=== 1. Build Lean 4 formal model, verify all kernel proofs (0 sorry, 0 axioms) ==="
lake build
lake build Percolator.EvilMatcher

echo "=== 2. Compile core Percolator + 8 external certified modules & test-only EvilMatcher to Solana sBPF (.so) ==="
mkdir -p build
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.Program Percolator.Program.entrypoint -o build/percolator.so --certify
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.Matcher Percolator.Matcher.entrypoint -o build/matcher.so --certify
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.OracleAdapter Percolator.OracleAdapter.entrypoint -o build/oracle_adapter.so --certify
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.RewardModule Percolator.RewardModule.entrypoint -o build/reward_module.so --certify
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.InsuranceModule Percolator.InsuranceModule.entrypoint -o build/insurance_module.so --certify
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.PercolatorVault Percolator.PercolatorVault.entrypoint -o build/percolator_vault.so --certify
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.EvilMatcher Percolator.EvilMatcher.entrypoint -o build/evil_matcher.so
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.LimitMatcher Percolator.LimitMatcher.entrypoint -o build/limit_matcher.so --certify
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.OracleAmmMatcher Percolator.OracleAmmMatcher.entrypoint -o build/oracle_amm_matcher.so --certify
LEAN_PATH=../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
  ../lean-svm/.lake/build/bin/lean-svm build Percolator.EwmaOracle Percolator.EwmaOracle.entrypoint -o build/ewma_oracle.so --certify

echo "=== 3. Execute all 17 LiteSVM verification, exchange, 8-leg CU stress, reward buy-and-burn, insurance module, adversarial matcher, flip, PercolatorVault/AMM, EwmaOracle & fuzz suites (sBPF v3 / Agave 4.x) ==="
cargo run --manifest-path svm-runner/Cargo.toml --release -- \
  build/percolator.so build/matcher.so build/oracle_adapter.so build/reward_module.so build/evil_matcher.so build/percolator_vault.so build/limit_matcher.so build/oracle_amm_matcher.so build/ewma_oracle.so build/insurance_module.so

echo "=== 4. Execute standalone Rust/LiteSVM release tests (cargo test --release) ==="
cargo test --manifest-path svm-runner/Cargo.toml --release
