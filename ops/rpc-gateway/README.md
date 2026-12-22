# rpc-gateway: one request budget for every service on one machine and one free RPC IP

Why (devnet, 22 Dec 2026): the free devnet RPC gives one limiter per public IP. MEASURED from the soak Mac (one keep-alive socket, getSlot / getBlockHeight / getEpochInfo):

| sustained rate | requests | HTTP 200 | HTTP 429 | new sockets |
|---|---|---|---|---|
| 2 req/s for 15 s | 30 | 30 | 0 | 1 |
| 4 req/s for 15 s | 60 | 22 | 38 | 38 |
| 6 req/s for 15 s | 90 | 14 | 76 | 76 |

Every 429 also closes the socket, so a retry is a NEW connection and the limiter ("Connection rate limits exceeded") keeps refusing: above about 2 req/s the success rate falls instead of plateauing. `api.devnet.solana.com` and `devnet.rpcpool.com` are one backend (same IP): they are one pool, not two. A client-side retry storm (web3.js retries 429 after 500 ms) from several processes pushes the whole Mac into that state.

What it does: clients use `http://127.0.0.1:8821/<label>`; the gateway keeps a few keep-alive upstream sockets, spends a token bucket per upstream (and per method), queues by priority (pusher 0; keeper, rc, relay and indexer 1 (the indexer feeds the app, so it is not starved); monitor, pusher B 2; sampler 3; bot 4; sendTransaction first within a label), coalesces identical in-flight reads, caches reads for a short TTL (any sendTransaction clears account caches), and on an upstream 429 pauses that upstream with jitter and retries: clients never see the 429. `GET /stats` = measured calls/s per label and method, cache hits, upstream calls, 429s, sockets opened.

Config (env): `GW_UPSTREAMS` = `url;rate=R;labels=a,b|url2;...` (first = primary; a restricted secondary serves only its labels, never sends, and has its own cache group), `GW_RATE`, `GW_METHOD_RATE`, `GW_INFLIGHT`, `GW_SOCKETS`, `GW_DEADLINE_MS`, `GW_UPSTREAM_FILE` (keyed upstreams, appended last, never logged), `GW_STATS_FILE`.

Mainnet / keyed plan: the gateway is the same shape; give it the keyed upstream as primary with the plan's own rate, and keep the free pool as a restricted secondary for monitors. Size the plan from `/stats`: the keeper's steady state needs (sends + status polls + blockhash + account reads) per served market per hold horizon; the soak numbers are in `lanes/soak-ops/RESULT.md`.

Tests: `cd ops && npm run test:gateway` (15 tests, ~10 s; run as its own CI step, not in `npm test`, because the mutation gate re-runs `npm test` for every mutant).
