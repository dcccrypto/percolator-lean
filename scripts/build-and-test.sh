#!/usr/bin/env bash
set -euo pipefail

echo "=== 0. Check for orphaned Lean modules & certified artifact index ==="
python3 -B scripts/check_orphans.py
python3 -B scripts/check_certified_artifacts.py

echo "=== 1. Build the typed core, companion programs, and companion proofs ==="
lake build Percolator Percolator.Core.Dispatch Percolator.Matcher Percolator.OracleAdapter \
  Percolator.RewardModule Percolator.InsuranceModule Percolator.PercolatorVault \
  Percolator.EvilMatcher Percolator.LimitMatcher Percolator.OracleAmmMatcher \
  Percolator.EwmaOracle Percolator.GovernanceModule Percolator.IncentivesModule \
  Examples.Noop Percolator.Core.Check Percolator.Verify.TypedCompanionFixes Percolator.Verify.TypedHygieneCheck
lake env lean -DwarningAsError=true Percolator/Core/Check.lean
lake env lean -DwarningAsError=true scripts/DispatchStatements.lean
lake build lean-svm:lean-svm

LEAN_SVM_DIR=".lake/packages/lean-svm"
LEAN_SVM_BIN="${LEAN_SVM_DIR}/.lake/build/bin/lean-svm"
LEAN_SVM_LIB="${LEAN_SVM_DIR}/.lake/build/lib/lean"
if [ ! -x "${LEAN_SVM_BIN}" ]; then
  echo "ERROR: pinned lean-svm compiler binary not found at ${LEAN_SVM_BIN}" >&2
  exit 1
fi

echo "=== 2. Compile and certify the typed core, 10 companion modules, and 2 LiteSVM fixtures ==="
CERTIFY_JOBS="${CERTIFY_JOBS:-4}"
CERTIFY_LOG_DIR="build/certify-logs"
rm -rf "${CERTIFY_LOG_DIR}"
mkdir -p build "${CERTIFY_LOG_DIR}"

LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  LEAN_SVM_BIN="${LEAN_SVM_BIN}" \
  CERTIFY_LOG_DIR="${CERTIFY_LOG_DIR}" \
  xargs -P "${CERTIFY_JOBS}" -L 1 bash -euo pipefail -c '
    out="$5"
    log="${CERTIFY_LOG_DIR}/$(basename "${out}" .so).log"
    if ! "${LEAN_SVM_BIN}" "$@" >"${log}" 2>&1; then
      echo "ERROR: --certify failed for $2 (${out}); log follows:" >&2
      cat "${log}" >&2
      exit 1
    fi
    echo "[certify] OK ${out}"
    cat "${log}"
  ' _ <<'EOF'
build Percolator.Core.Dispatch Percolator.Core.entrypoint -o build/percolator.so --certify
build Percolator.Matcher Percolator.Matcher.entrypoint -o build/matcher.so --certify
build Percolator.OracleAdapter Percolator.OracleAdapter.entrypoint -o build/oracle_adapter.so --certify
build Percolator.RewardModule Percolator.RewardModule.entrypoint -o build/reward_module.so --certify
build Percolator.InsuranceModule Percolator.InsuranceModule.entrypoint -o build/insurance_module.so --certify
build Percolator.PercolatorVault Percolator.PercolatorVault.entrypoint -o build/percolator_vault.so --certify
build Percolator.EvilMatcher Percolator.EvilMatcher.entrypoint -o build/evil_matcher.so --certify
build Percolator.LimitMatcher Percolator.LimitMatcher.entrypoint -o build/limit_matcher.so --certify
build Percolator.OracleAmmMatcher Percolator.OracleAmmMatcher.entrypoint -o build/oracle_amm_matcher.so --certify
build Percolator.EwmaOracle Percolator.EwmaOracle.entrypoint -o build/ewma_oracle.so --certify
build Percolator.GovernanceModule Percolator.GovernanceModule.entrypoint -o build/governance_module.so --certify
build Percolator.IncentivesModule Percolator.IncentivesModule.entrypoint -o build/incentives_module.so --certify
build Examples.Noop Examples.Noop.entrypoint -o build/noop.so --certify
EOF

echo "=== 2b. Verify compiled ELF sizes and SHA-256 digests against TypedCertifiedIndex ==="
python3 -B scripts/check_certified_artifacts.py --check-build-dir build

echo "=== 3. Execute all 17 LiteSVM verification, exchange, 8-leg CU stress, reward buy-and-burn, insurance module, adversarial matcher, flip, PercolatorVault/AMM, EwmaOracle & fuzz suites (sBPF v3 / Agave 4.x) ==="
cargo run --manifest-path svm-runner/Cargo.toml --release -- \
  build/percolator.so build/matcher.so build/oracle_adapter.so build/reward_module.so build/evil_matcher.so build/percolator_vault.so build/limit_matcher.so build/oracle_amm_matcher.so build/ewma_oracle.so build/insurance_module.so

echo "=== 4. Execute standalone Rust/LiteSVM release tests (cargo test --release) ==="
cargo test --manifest-path svm-runner/Cargo.toml --release
