# Custody evidence runs g39 and g40 (lane addon-custody-pass, after council lean-custody-r17)

Runs listed in `ci/custody-evidence.txt`: `custody-v7-*-g39` and `custody-v7-*-g40` (11 e2e suites each) and
`custody-v7-unit-g39` / `custody-v7-unit-g40` (unit5, unit6). Older g-run dirs stay in the tree, unlisted.

Bound to: client/custody.ts sha256 1f4f903905cc080122409fc7dd57eaebf5ea91262296b12fed2419f6c290945d, custody ELF df831cf6 (`ci/custody-elf-hashes.txt`), the head e2e suite files
(each run's `custody-elf.sha256`). All 22 e2e runs and both unit pairs: 0 failed (`custody-v7-green-summary.txt`, lines g39, g40).
`ci/check-custody-elf.sh` checks the binding.

## Exact command

The committed runner, unmodified, from `companions/e2e` of the worktree at the commit that contains these dirs (one heavy slot):

    cd companions/e2e
    C=<worktree>/companions B=$HOME/leanmig/src/percolator-lean-d8dee78/build PORTBASE=27400 MAXJ=4 \
      bash -c './run-custody-v7.sh green g39; ./run-custody-v7.sh green g40; \
               ./run-custody-v7.sh cmutants "nofeecap nopayerdecl cbany anyata nodelegate nomark nobacking nogift"'

`C` holds build/position_custody.so (df831cf6) and build/cpi_relay.so (sBPF v3, ddf0b29b). `B` supplies the test-only
`evil_matcher.so` and the decoy `percolator.so`. The Core the harness deploys is the d8dee78 build (`e2e/env.sh` BUILD_DIR, hash gate
`hash-gate.txt` in each run dir). The simnet is surfpool 1.10.0 with the live mainnet feature set (`tools/live-svm/features`); every
suite runs on that set.

## Client mutants on the simnet (r17 finding 3)

`custody-v7-cm-<name>` dirs: the 8 e2e-checked client mutants of `make-client-mutants-custody.sh`, each run on the head ELF with the
mutated head client (`custody-v7-cm-summary.txt`, last 8 entries): nofeecap RED F1a F1d F1g F1h-F1m; nopayerdecl RED F1e; cbany RED F1f F1n;
anyata RED F2a F2c; nodelegate RED F3a; nomark RED K1c; nobacking RED B1; nogift RED G1 G1b (findings6). The other generator mutants are
killed offline in CI (`ci/check-custody-mutants.sh`: unit5 + unit6 + fee fuzz).

## Rows added in this run set

find5:F1k-F1m compare the client's fee figure with `meta.fee` of the landed sale (ed25519 + secp256k1 precompiles; two signatures in one
ed25519 instruction; a 10-byte SetComputeUnitPrice), F1n sends an invalid heap size without preflight: not landed, buyer SOL unchanged.
