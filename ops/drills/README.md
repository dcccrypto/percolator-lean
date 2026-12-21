# Drills

Not part of CI (they need a validator or devnet and take minutes).

| File | What |
|---|---|
| `drill-halt-winddown.sh --net local` | brings up the certified stack on a local surfpool (port 28899 / ws 28900) with `local-stack.sh`, keeps the mock Pyth feeds fresh, runs `drill.ts`, stops its validator by pid, deletes the throwaway keys |
| `drill-halt-winddown.sh --net devnet` | same driver against the deployed devnet stack (needs `DEVNET_RPC_FILE`, `DEVNET_FUNDER`, `DEVNET_PROTOCOL_OWNER`; devnet keys only) |
| `drill.ts` | the scenario: market through the Launcher (FeedRelay class), two traders, monitor baseline, HALT with `ops/tools/halt-relay.mjs`, crank refused 961, monitor flips, an open and a close INSIDE the window after the halt (a halt is not reduce-only), `maxStaleness` lapses (WARN, CRIT, STALE), open refused 106, reduce works, Op 14 by a stranger, Op 13/16/17, withdrawals, un-halt, then (local only) fault injection with `surfnet_setAccount` |
| `local-stack.sh up/down` | wrapper around `~/leanmig/e2e/stack/stack-up.sh` (patched copy: port-lane guard removed, keys and output in a fresh `mktemp -d`) |
| `evidence/local`, `evidence/devnet` | `drill.log`, per-phase `monitor-NN-*.txt/json`, halt tool output, `txs.jsonl` (signature, error code, decoded name), `result.json` |

Evidence contains public keys, signatures and slot numbers only. The script greps the devnet evidence for the RPC url before exiting.

Mainnet is refused in three places: `drill.ts` (rpc url and genesis check), `halt-relay.mjs` (genesis / `--cluster` guard, needs `--i-have-approval` and an env var), and `local-stack.sh` (fixed local port).
