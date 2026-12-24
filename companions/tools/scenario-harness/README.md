# scenario-harness: on-chain scenarios for the Lean stack

Core and the add-ons run **from the certified ELFs** on LiteSVM with the **live mainnet feature set** (`../live-svm`:
SIMD-0460, direct mapping, sBPF v3, 2575 lamports/byte rent). A scenario scripts users, markets, prices, trades, liquidations
and add-on calls in Rust; the conservation invariants are checked **after every landed transaction**.

Tests only. Nothing here changes a program.

## Run

```
cd companions/tools/scenario-harness
SCENARIO_REQUIRE_ELFS=1 cargo test --release --locked          # all scenarios
SCENARIO_TRACE=1 cargo test --release --test a1_adl_close_size -- --nocapture   # print the step trace
python3 -I scripts/results.py                                  # markdown table of target/scenario-results/*.json
```

* `SCENARIO_REQUIRE_ELFS=1` turns a missing certified ELF into an error. Without it the scenario prints `BLOCKED` and passes,
  so never read a green run without the results table: it counts PASS / FAIL / BLOCKED.
* The certified ELFs are committed under `elfs/` and pinned by sha256 in `certified.tsv`. The loader finds ELFs **by hash**,
  not by name, and fails closed. A draft ELF (tier `draft`: RC option B, PR #31, not released) is not committed; point
  `SCENARIO_ELF_DIRS=/path/with/risk_controller.so` at it (colon separated, searched to depth 4). Scenarios that need it
  report BLOCKED when it is absent.
* `earn_tranche_v9`, `_v10` and `_v11` are builds the council refused. They are test data for `tests/earn_direct_attacks.rs` and must never be deployed. `earn_direct_b1`, `_b2` and `_b3` are the same for EarnDirect.
* To pin a new build, add its row to `certified.tsv` (name, full sha256, bytes, tier, source) and drop the file in `elfs/`.
  `cargo test --lib` checks the table is well formed and that the Core rows equal the devnet track `TypedCertifiedIndex` (release-src/track-7c96c4eb).

## Writing a scenario

```rust
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn my_scenario() {
    run("my-scenario", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let m = sc.w.market(MarketParams::default());      // $100, IM 5% MM 2.5%, 5 bps/slot clamp
        let alice = sc.w.user("alice", 1_000);             // wallet with 1000 USDC and an initialised portfolio
        let bob = sc.w.user("bob", 1_000);
        sc.w.deposit(alice, 500).unwrap();
        sc.w.deposit(bob, 500).unwrap();
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, 10 * POS_SCALE);   // buyer, seller, mode, qty (base units)
        sc.expect_ok("open", r);
        sc.w.set_price(m, 110 * POS_SCALE);                // steps the mark through Core's per-slot clamp
        sc.expect_eq("alice is long 10", sc.w.leg(alice, m).map(|l| l.effective), Some(10 * POS_SCALE));
    });
}
```

`run(id, file, expect, needs, body)`:
* `needs` lists the certified ELFs the scenario loads (missing: BLOCKED, or an error with `SCENARIO_REQUIRE_ELFS=1`).
* The verdict is **PASS** when every `sc.expect*` held and no invariant was violated, otherwise **FAIL**.
* `Expect::Fail` marks a scenario that reproduces a **known defect**: the test is green while the defect reproduces and goes
  red when it is fixed (then flip the expectation). The doc comment of such a test says what the defect is.
* Result files: `target/scenario-results/<id>.json` (verdict, expected, file, landed tx count, detail) and `<id>.trace.txt`.

### World API (`src/world.rs`)

| area | calls |
|---|---|
| clock | `slot`, `set_slot`, `warp`, `unix_time` (400 ms/slot timeline) |
| programs | `load("feed_relay")` -> program id, `load_at`, `alloc`, `set_data`, `token_account` |
| users | `user(name, usdc)`, `deposit`, `withdraw` (refreshes other legs and adds trailing markets like a client), `key`, `wallet_usdc` |
| markets | `market(MarketParams)` (keypair oracle), `market_external(params, oracle_authority)` (a program PDA prices it), `fund_insurance`, `fund_buffer`, `pool_withdraw_admin` |
| prices | `set_price` (clamp-stepped), `try_set_price` (one update, returns the Core error) |
| trading | `trade(m, buyer, seller, mode, qty)` (modes: `TRADE_OPEN` 0, `TRADE_CLOSE` 1 = (long holder, short holder), `TRADE_NETTED` 4 = what the SDK sends), `liquidate` (mode 0 bankruptcy), `liquidate_takeover` (mode 1), `refresh_leg`, `start_wind_down`, `resolve_market`, `claim_resolved`, `clear_dead_leg`, `claim_reward` |
| reads | `leg(u, m)` -> side, raw basis, **effective size** (post-ADL), `pos_pnl`, `capital`, `locked_mm`, `mkt_u64`, `dex_u64`, `dump_market`, `trace_state` |
| raw | `send_as(ixs, signers)` (runs the invariants), `send_raw` (does not), `send_users` |
| failures | `Fail { code, ix_index, text, logs }`; `core::perr::*` names the Core codes |

### Invariants checked after every landed tx (`World::invariant_violations`)

* SPL vault balance == `Dex.vaultBalance` (V)
* C + I + R + F + B == V (five buckets)
* sum over markets of insurance / realizedPool / rewardAccrued / buffer == the Dex totals
* sum over portfolios of (free capital + locked margin) == C (exact while `portfolios_complete`; add-on created portfolios must be
  registered in `extra_portfolios`, markets in `extra_markets`)
* per Active market: OI long == OI short; OI <= maxOi; OI <= raw basis; ADL index <= 1
* per portfolio: cached MM / IM / locked margin equal the sum over its legs

A violation is recorded (not a panic) and makes the scenario FAIL with the step number.

### Add-on drivers (`src/addons/`)

* `feedrelay`: `FeedRelayStack::deploy` (relay PDA is the Core oracle authority), `set_feed_price`, `crank`, `halt`.
* `risk`: `RiskStack` for RiskController v8c and option B (see the module docs).
* `launcher`: `LauncherStack` (InitLauncher, LaunchMarket, Distribute, Activate, BindVault builders and parsers).
* `buffertranche`: `BtStack` = a Launcher-launched market (IM kind-1 pool as buffer authority, OracleAdapter priced) + BufferTranche.
* `custody`: `CustodyStack` (Open, Trade, Withdraw, Close, Transfer/sale commitments, liquidation helpers).
* `earn`: `EarnStack` (PercolatorVault + EarnTranche, `deploy_on` an existing market; zero-sum gain/loss fixture).
* `compose`: `attach_rc_to_launched` (RC on a Launcher market through the Launcher-record InitRisk route).

## Scenario index

`scripts/results.py` prints the table; the scenario list and results of the last run are in the lane `RESULT.md`.

## Known limits

* Core ABI offsets and builders are the a653dcf `svm-runner` ones; the add-on builders mirror the TypeScript clients in
  `companions/client`. A wrong offset shows as a reverted tx or a conservation failure, never as a silent pass.
* Token accounts and mints are written directly into the bank (as `svm-runner` does); the Dex vault is created by Core's `InitDex`.
* Prices come from Core Op 4 (keypair oracle) or FeedRelay with a mock Pyth push account. Real Pyth/Hermes accounts are not modelled.
* BetaGate and LongTailVault have no scenario driver (they load, S10). Composition scenarios: C1 FeedRelay + RC, C2 Launcher +
  BufferTranche + RC (v8c and option B), C3 Launcher + BufferTranche + PositionCustody, C4 Launcher + BufferTranche + EarnTranche.
* Earn gain/loss and the PV exit gate (E5d) use account-write fixtures (documented in the test); every other invariant is still checked.
