# Stack options: free tier now, best paid stack documented and OFF

Retrieved 2026-12-21 (prices from the providers' public pricing pages that day; every figure marked ASSUMED is an estimate, not a quote). Nothing here has been bought or signed up for.
Standing rule: infrastructure stays on FREE tiers until mainnet go-live. The paid column is wired as an option and is OFF by default: each switch below is environment only, no code change.
Decisions that are Khubair's are listed at the end.

## Summary table

| component | free tier (now, devnet) | best paid production stack (documented, OFF) | switch (env only) |
|---|---|---|---|
| RPC primary | public devnet RPC (+ the keyed devnet endpoint already in use, key file only) | one keyed, staked provider (Helius / Triton / QuickNode / Alchemy) | keeper + indexer `LEAN_RPC_URL`; app `APP_MAINNET_RPC_URLS` (first entry) |
| RPC secondary / failover | `devnet.rpcpool.com`, OnFinality public devnet | a second provider of a different company, then a third | keeper + indexer `LEAN_RPC_FALLBACKS` (comma list) or `LEAN_RPC_FALLBACK_FILE`; app `APP_MAINNET_RPC_URLS` (rest of the list) and `MAINNET_RPC_FALLBACK_URLS` |
| Hermes / Pyth source | NONE on the free tier: public Hermes answers HTTP 401 without a key (checked 2026-12-21); the hosted devnet runs on Pyth's own sponsored push only | a keyed Hermes (Pyth direct, a node provider's Hermes, or self-hosted) | keeper `HERMES_KEY_FILE` (0600 file) or `PYTH_KEY`, and/or `HERMES_URL` |
| Postgres | Lean indexer: SQLite file, no Postgres. App: Supabase / Neon free | Supabase Pro or Neon Launch for the app's tables (and the v2.2 indexer, if kept) | app/v2.2 indexer `SUPABASE_URL` + `SUPABASE_SERVICE_ROLE_KEY` (or the Neon connection string where used) |
| hosting | launchd on one host (devnet services), Vercel Hobby preview | Railway (keeper, indexer; repos carry `railway.toml`), Vercel Pro (app) | per-service env on the host; `NEXT_PUBLIC_*` at build |
| alerting | log lines + health JSON (`LEAN_HEALTH_FILE`, code 0-3), `scripts/lean-health.sh` | Telegram bot (free) and PagerDuty for paging | v2.2 keeper `KEEPER_ALERT_TELEGRAM_BOT_TOKEN` / `_CHAT_ID`, `KEEPER_ALERT_WEBHOOK_URL`; the Lean keeper has no push alerts of its own on this branch (health JSON is polled: monitor lane) |

## RPC
Selection criteria, in order: (1) staked connections / transaction landing (the keeper's cranks and the app's trades must land in congestion); (2) `getProgramAccounts` support and limits: the keeper's discovery and the indexer's backfill scan Launcher (MarketRecord), FeedRelay (352 B) and RiskController (552 B) accounts with `dataSize` filters, and the app's Earn / BufferTranche discovery does the same; (3) rate limit per second and per method, burst behaviour (429 handling is in `RpcFailover`); (4) websocket support; (5) two providers that do not share infrastructure; (6) price per month at the expected volume; (7) key transport: a key in the URL path or query is redacted by the keeper / indexer / app, but a header key is safer.

| provider | plan used here | price (retrieved 2026-12-21; ASSUMED until quoted) | notes |
|---|---|---|---|
| Helius | Developer | $49 / month, 10M credits, 50 req/s, staked connections included | Free plan $0: 1M credits, 10 req/s, no staked connections. Business $499: 100M credits, 200 req/s. Professional $999: 200M credits, 500 req/s. From helius.dev/pricing |
| Triton One | pay as you go | $50 minimum prepaid deposit, then $10 per million calls + $0.08/GB bandwidth for RPC | From triton.one/pricing. Dedicated nodes: no price listed |
| QuickNode | not retrieved | UNKNOWN (the pricing page did not load) | evaluate before choosing |
| Alchemy | not retrieved | UNKNOWN | evaluate before choosing |

Recommended shape (ASSUMED sizing, not measured): primary Helius Developer, secondary Triton pay-as-you-go, last-resort the public endpoint for reads only. Rate limits are the first thing to measure on beta.
Variables: keeper / indexer `LEAN_RPC_URL`, `LEAN_RPC_FALLBACKS`, `LEAN_RPC_FALLBACK_FILE`, `LEAN_RPC_PACE=0` (pacing is sized for public free limits), `LEAN_RPC_SHARE`; app `APP_MAINNET_RPC_URLS` (server only; never `NEXT_PUBLIC_*`: the build strips any key it finds).

## Hermes / Pyth source
The keeper's price loop needs Hermes (`PythAdapterPusher`, `pythCheckedSource`). The public endpoint answers 401 without a key (GET with a SOL feed id, 2026-12-21; the hosted-devnet lane saw the same). So Hermes is a real dependency of any run that posts prices, mainnet included.
Options: (a) a Hermes API key from Pyth; (b) a node provider that resells Hermes (check each provider's current offer: UNKNOWN here); (c) self-host Hermes (open source; needs its own Wormhole guardian-network connection and ops: ASSUMED effort, not evaluated). Prices: UNKNOWN. The keeper refuses to start on mainnet without a credential or a non-default `HERMES_URL`.
Pyth's sponsored push feeds (SOL / BTC / ETH, shard 0) already exist on mainnet and are updated by Pyth; the keeper's adapter crank still needs Hermes for its own liveness pushes and cross-check.

## Postgres
The Lean indexer (src/lean/service.ts) uses a SQLite file: no Postgres. Postgres serves the app (waitlist, faucet claims, analytics) and the v2.2 Supabase indexer path.

| option | free | paid (retrieved 2026-12-21) |
|---|---|---|
| Supabase | Free: 500 MB database, shared CPU, pauses after one week of inactivity (not for production) | Pro from $25 / month (Team from $599) |
| Neon | Free: 100 CU-hours, scale to zero | Launch: usage based, $0.106 per CU-hour + $0.35 per GB-month, no minimum |

## Hosting
| option | free | paid |
|---|---|---|
| Railway | not retrieved (ASSUMED: trial credit only, not for production) | Hobby $5, Pro $20 per month, plus usage at about $20 per vCPU-month and $10 per GB-month. The keeper and indexer repos carry `railway.toml` |
| Vercel | Hobby $0 (usage capped; commercial use not addressed on the pricing page: ASSUMED not allowed for a commercial product, check the terms) | Pro $20 / month |
| Fly.io | not retrieved | UNKNOWN |

## Alerting
PagerDuty Professional: $21 per user / month on annual billing ($25 monthly) (the free plan was not found on the page). Telegram bot: free (ASSUMED: the Bot API has no fee). Health sources today: keeper `LEAN_HEALTH_FILE` (code 0 ok, 1 degraded, 2 failing, 3 blind; `payerBalance` since the mainnet guards PR), `scripts/lean-health.sh`, indexer `GET /health`.

## Monthly cost estimate of the paid stack (ASSUMED, 2026-12-21, USD)
| line | low | high | basis |
|---|---|---|---|
| RPC primary (Helius Developer) | 49 | 499 | Developer is enough only if 50 req/s holds; Business if not |
| RPC secondary (Triton PAYG) | 50 | 150 | $50 minimum deposit; high = about 10M calls + bandwidth |
| Hermes | UNKNOWN | UNKNOWN | no price found |
| Postgres (Supabase Pro / Neon Launch) | 25 | 60 | Pro base; high adds compute |
| Hosting: Railway Pro + 3 small services | 45 | 90 | $20 + about 0.5 vCPU / 0.5 GB each |
| Hosting: Vercel Pro, 1 seat | 20 | 40 | |
| Alerting: PagerDuty, 1-2 users | 21 | 50 | Telegram $0 |
| Total without Hermes | about 210 | about 890 | |

## Exact switch from free to paid, per component
1. RPC: set `LEAN_RPC_URL` (keeper, indexer) and `APP_MAINNET_RPC_URLS` to the provider urls (https, from a 0600 env file or secret store), set `LEAN_RPC_FALLBACKS` to the second provider, set `LEAN_RPC_PACE=0`. Check `GET /health` / keeper health `rpc` block shows the primary active.
2. Hermes (after Khubair's yes, spend): write the key to a file with mode 0600 and set `HERMES_KEY_FILE` (or `PYTH_KEY`, or `HERMES_URL` of the provider's Hermes).
3. Postgres (after Khubair's yes, spend): create the project, set `SUPABASE_URL` and `SUPABASE_SERVICE_ROLE_KEY` in the app host's server env, apply `supabase/` migrations (not run by this change).
4. Hosting (after Khubair's yes, spend): create the services from the existing `railway.toml` files; copy the env files from `.env.mainnet.example` of each repo (no values are committed).
5. Alerting: set `KEEPER_ALERT_TELEGRAM_BOT_TOKEN` and `KEEPER_ALERT_TELEGRAM_CHAT_ID` for the v2.2 keeper; for Lean, poll the health JSON from the monitor lane's tooling.

## Decisions for Khubair
- Which RPC providers to pay for (recommendation: one staked primary plus a second company as failover) and from which date (not before go-live).
- Who supplies Hermes (Pyth direct, a provider, or self-hosted) and the budget for it: this is the one dependency with no free option.
- Public indexer URL and who runs it (a mainnet app build takes https only).
- Postgres choice (Supabase Pro vs Neon Launch) for the app's tables.
