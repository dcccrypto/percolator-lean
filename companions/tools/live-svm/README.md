# live-svm: test harnesses on the live cluster feature set

Mainnet and devnet run SIMD-0460 (`virtual_address_space_adjustments`, `7Vgieh…`) and account-data direct mapping (`CR3dVN…`).
With both on, a load past an account's `data_len` faults (`AccountDataTooSmall`), where older layouts returned zero padding.
Lean `do` runs every `(← …)` of a condition before testing it, so `size >= N && (← load …)` still loads.

| harness | feature set before | now |
|---|---|---|
| `LiteSVM::new()` (0.18.x: svm-runner, diff runners, fuzzers) | built-in list WITHOUT the two gates; `with_feature_set` after construction does not rebuild the runtime | `live_svm::live_svm(Net::Mainnet)` |
| surfpool 1.10.0 (companions `e2e/*.sh`, `~/leanmig/e2e/stack`) | has both gates; lacks SIMD-0449, rent 2575/byte, sha512, disable sBPF v0-v2 deploy | `$SURF start … $(features/surfpool-flags.sh mainnet)` |

- `features/<net>.txt`: active gates and activation slots, header = fetch time and finalized slot. Refresh (read-only RPC):
  `node features/fetch.mjs mainnet features/agave-4.3.2-feature-ids.txt features/mainnet.txt` (same for devnet).
- `features/surfpool-flags.sh <net>`: `-f` per live gate, `--disable-feature` per surfpool default gate that is not live.
  `features/check-surfpool.sh <net>` starts surfpool with them and checks the active set and rent against the pinned list.
- `src/lib.rs`: `live_svm(net)` = `LiteSVM::new()` steps with the live set installed before `with_builtins` and `with_sysvars`
  (Rent follows the gates: 2575 lamports/byte). `live_feature_set_without(net, &[..])` for A/B runs.
- Tests: `cargo test --release` (`BT_SO` = BufferTranche ELF, default `../../build/percolator_buffer_tranche_v6.so`).
  `live_features.rs` checks the harness itself; `btranche_reaped.rs` is the BufferTranche closed-market regression
  (Sync, CompleteExit + CloseReceipt, JuniorWithdraw on a deleted market).
