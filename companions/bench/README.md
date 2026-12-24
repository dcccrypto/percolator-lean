# bench/: what every action of the launch stack costs

One command makes the table, in about 15 seconds, on the certified program files, in LiteSVM. Nothing is built, nothing leaves the machine.

    CORE_ELFS=<folder with percolator.so propamm.so insurance_module.so oracle_adapter.so> \
    ELFS=<folder with launcher.so feed_relay.so buffer_tranche.so position_custody.so> \
    bench/run.sh [--check] [--write-baseline]

It writes `bench/out/table.md` (the table), `table.tsv`, `rows.json` (every transaction) and `summary.json`.
`--check` fails (exit 1) when an action grows by more than 5 % in median CU, worst CU, worst transaction bytes, signatures or accounts against `baseline.json`.
`bench/selftest.sh` proves the check refuses +6 % and a new signature and accepts +4 %. After a deliberate change of a program, look at the table and run `--write-baseline`; the baseline file names the program hashes it was made from.
CI: job `bench` of `.github/workflows/companions.yml` runs it on the files that the job `build` certified.

## What is measured
Per transaction: compute units (as the runtime reports), wire bytes of the signed legacy transaction (with the compute-limit instruction; the limit is 1232), signatures, distinct accounts, rent that the transaction locked or returned (balance difference of the accounts it touches), base fee (5,000 lamports per signature, no priority fee). Each action runs in several states (0 to 8 legs held, first or later deposit, small or clamped price move, 1 or 4 markets in the loser's account, ...) and the table gives median and worst.
Bundles are those of the SDK (`lean/src/client.ts`): open and close = refresh taker (if it holds legs) + refresh maker (if it holds legs) + TradeWithMatcher; withdraw = refresh + WithdrawCollateral; takeover = refresh loser + refresh taker + Takeover. Launch steps follow `e2e/rw-launch.ts`. Keys come from a fixed seed (a PDA search costs more CU for some keys), so the numbers are the same on every run. Each scenario has its own seed; adding or removing a transaction inside a scenario moves the keys after it and can move a number by a few percent (PDA search), so a change of the bench itself needs a new baseline, a change of a program does not.
Rows named `experiment:` are proposals that were run to see whether they land (steps 3 and 4 of the launch in one transaction; 2 and 3 cranks in one transaction; an open without a maker refresh after a keeper refreshed the maker in the same slot); they are not what the app sends today.

## Not measured
The Pyth receiver post that writes the price account (the account is written into the chain directly), the PushFeed program, the app's own instructions around ours (heap-frame request, compute limit, priority fee), RPC and wallet time, the Earn programs, the RiskController and LongTailVault (their suites report CU but are not in this table yet).

## Assumptions
Rent is what the LiteSVM in `node_modules` charges (2,575 lamports per byte, 128 bytes overhead); check against the cluster before quoting it. The per-slot capacity table uses BENCH_SLOT_MS (200), BENCH_BLOCK_CU (50M) and BENCH_ACCOUNT_CU (12M) as the network's limits; they are estimates from SIMD-0286 and SIMD-0525, not read from a validator.
