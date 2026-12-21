# RB-8 Compromised key (keeper key, deployer / upgrade authority, halt authority)
**Alerts:** none is specific; usual triggers: `RELAY_HALTED` nobody ordered, `INTEG_AUTH_*`, `INTEG_HASH_MISMATCH`, `FEEPAYER_*` draining, a signature you do not recognise, a lost laptop, a leaked token. **Who:** whoever suspects declares; **Decider** decides; guardian holders / key owners act. Assume compromise until shown otherwise.

**What each key can do (the damage ceiling; protocol guarantee = Core has no admin and no key can move vault funds directly)**
| key | can | cannot |
|---|---|---|
| keeper key / fee payer | spend its own SOL; send cranks, pushes, liquidations (all permissionless, any key can) | move user funds, change any market, halt, upgrade |
| FeedRelay guardian (halt authority) | `SetHalt` on relays pinned to it: halt/un-halt trading, choose when a market ages into wind-down | move funds, change parameters, set prices |
| program upgrade authority (if not burned) | **replace the program code**: full custody trust point (PRODUCT.md section 5: "one key could replace the code behind every Dex vault") | nothing, if burned |
| Launcher `protocolOwner` / registrar | register feeds, grant gate permits, collect protocol fees (see Launcher spec) | move vault collateral |
| RPC / alert tokens | read the chain, spoof alerts / mute the monitor | touch the chain |

1. Declare: write time, key, how you know. Tell the Decider by phone. Do not discuss in public channels.
2. **Upgrade authority suspected (worst case):** decision is the Decider's, now. Run `mon --checks integrity` against two providers: `INTEG_HASH_MISMATCH` or `INTEG_AUTH_CHANGED` = code was replaced: halt all relays (RB-4) at once (guardian must be a different key), then RB-9. If authority is a Squads: rotate members / threshold from the remaining honest signers. If the upgrade authority was burned, this row does not apply: say so, and stop worrying about it.
3. **Guardian key suspected:** the lever is the attacker's. If you still control a quorum: `SetHalt` is the only action the guardian has, so the realistic damage is a halt and a chosen wind-down time. Un-halt immediately if halted (`--unhalt`) and, since guardian is pinned per relay at init and cannot be changed, **plan migration**: new markets with a new `protocolOwner`, wind the old ones down in the order the Decider picks (RB-5). Record that existing relays keep the old guardian forever.
4. **Keeper key suspected:** stop the keeper, move the remaining SOL to a fresh key from the treasury (not from the host), generate a new keypair on a clean machine, fund it, point the keeper at it, restart (RB-1). Nothing else is exposed. Check the fee payer's recent transactions for anything but cranks/pushes.
5. **Alert/RPC tokens:** revoke at the provider, issue new ones into the `*_FILE` secrets, `chmod 600`, rerun `node ops/monitor/alerts.mjs --test-alert --stdout` and send a real test; confirm the dead man's switch URL still receives pings.
6. Evidence: preserve transaction signatures of everything the key signed since the suspected time; do not rotate by overwriting key files you may need as evidence (move them offline).
7. After: new key's public address into the manifest (`protocolOwner`, expected authority), rerun `mon`, post-mortem within 48 hours.

**Rules:** never paste key material anywhere; never test a suspected key on mainnet; rotating a key is itself a mainnet action and needs the Decider's yes.
