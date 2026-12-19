# Custody evidence runs g25 and g26 (council lean-custody-r14 #4)

Runs listed in `ci/custody-evidence.txt`: `custody-v7-*-g25` and `custody-v7-*-g26` (11 e2e suites each) and
`custody-v7-unit-g25` / `custody-v7-unit-g26` (unit5, unit6). The g23/g24 dirs stay in the tree, unlisted.

Bound to: client/custody.ts sha256 74fcbf37...5993c, custody ELF df831cf6 (`ci/custody-elf-hashes.txt`), the head e2e suite files
(each run's `custody-elf.sha256`). All 22 e2e runs and both unit pairs: 0 failed (`custody-v7-green-summary.txt`, lines g25, g26).

## Exact command

The committed runner, unmodified, from `companions/e2e` of the worktree at the commit that contains these dirs:

    cd companions/e2e
    C=<worktree>/companions B=$HOME/leanmig/src/percolator-lean-d8dee78/build PORTBASE=27300 MAXJ=4 \
      ~/orch-lab/bin/heavy run --name beta-custody-r14-ev2 --mem 12 -- bash -c './run-custody-v7.sh green g25; ./run-custody-v7.sh green g26'

Env overrides read by `run-custody-v7.sh` (defaults unchanged when unset): `C` (tree whose build/ holds position_custody.so and
cpi_relay.so; default `$HOME/leanmig/companions`), `B` (Core build dir for the test-only `evil_matcher.so` and the decoy
`percolator.so`; default `$HOME/leanmig/src/percolator-lean-a653dcf/build`), `PORTBASE` (default 19800), `MAXJ` (suites at once;
default 0 = all 11 in parallel). The simnet is surfpool 1.10.0 with the live mainnet feature set (`tools/live-svm/features`).

## Which Core build

`B` = percolator-lean-d8dee78/build. The a653dcf build dir has no `evil_matcher.so` (it holds only percolator.so, percolator_vault.so,
insurance_module.so, oracle_adapter.so, oracle_amm_matcher.so, reward_module.so), so the default `B` fails the `find` suite
("missing extra program .../a653dcf/build/evil_matcher.so", run-custody-v7-find-g23-20261219-001216.log). The Core the harness
deploys under test is not chosen by `B`: `e2e/env.sh` BUILD_DIR (d8dee78) and its hash gate (`hash-gate.txt` in each run dir). So all
custody evidence is against Core d8dee78 ELFs; the spec's Core pin a653dcf is not what these suites ran against (spec: Claim payout
names the Core pin for the cites; the ELF gate is the harness's).

## Notes on this run

- findings4 deploys the test-only `cpi_relay.so`, built as sBPF v3 by `e2e/relay/build.sh --arch v3` (sha256 ddf0b29b..., e_flags 3 checked
  by the script). Every suite, findings4 included, runs on the full live feature set (`disable_sbpf_v0_v1_v2_deployment` active); the runner
  subtracts nothing. The g25/g26 findings4 dirs (`custody-v7-find4-g25`, `-g26`) were run with the v0 relay and that one gate removed; they
  stay in the tree, unlisted, and are replaced in `ci/custody-evidence.txt` by `custody-v7-find4-g27` and `-g28` (`./run-custody-v7.sh f4 g27`,
  `f4 g28`, 15 ok / 0 failed each, same ELF df831cf6, client 74fcbf37, suite file as head). The other 20 g25/g26 runs are unchanged: they never
  loaded the relay, and their feature set was already the full live set. A complete green g-run on the v3 relay was not repeated.
- find5:F1h-F1j compare the client's fee number with `meta.fee` of the transaction the simnet landed (3 mixes, equal).
