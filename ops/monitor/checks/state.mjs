// Check (e): wind-down / halt / reduce-only state visibility. These are states the protocol or an operator put a market in;
// the monitor must make them impossible to miss and impossible to leave behind.
//   FeedRelay halt = 1        CRIT (WARN once acknowledged via --ack-halted / manifest monitor.expectedHalted). An unacknowledged halt is either an
//                             operator action nobody recorded or a compromised guardian (RB-8).
//   market WINDDOWN (status 1) WARN: users can only close; the keeper must keep cranking/clearing (RB-5).
//   market RESOLVED / TOMBSTONED  OK, counted.
//   ACTIVE market with oracle age > maxStaleness   WARN STATE_REDUCE_ONLY: Core refuses opens; closes still work (price CRIT is raised by `freshness`).
import { STATUS } from "../../lib/layout.mjs";
import { ok, warn, crit } from "../result.mjs";
import { loadPause } from "../paused.mjs";

const C = "state";

export async function checkState(ctx) {
  const out = [];
  const clock = await ctx.clock(), relays = await ctx.relayCfgs();
  const pause = loadPause(ctx.opts ?? {});
  const acked = new Set([...(ctx.opts.ackHalted ?? []), ...(ctx.cfg.expectedHalted ?? [])]);
  for (const a of relays.ambiguous ?? []) out.push(crit(C, "RELAY_AMBIGUOUS", `market-${a.market.slice(0, 8)}`, `${a.n} FeedRelay cfgs name market ${a.market} (${a.cfgs.join(", ")}): only one can be the market's oracleAuth PDA; the halt state of the others is not what drives the market (the halt tool refuses to choose between them)`, { market: a.market, cfgs: a.cfgs }));
  for (const { label, dex } of ctx.cfg.dexes) {
    const { markets } = await ctx.markets(dex);
    let resolved = 0, tomb = 0, active = 0;
    for (const m of markets) {
      const subject = `${label}/market-${m.marketId}`, data = { market: m.pubkey, marketId: m.marketId, status: m.statusName };
      const relay = relays.byMarket.get(m.pubkey);
      if (relay && relay.halt !== 0) {
        const isAck = acked.has(relay.pubkey) || acked.has(m.pubkey);
        out.push((isAck ? warn : crit)(C, isAck ? "RELAY_HALTED_ACKED" : "RELAY_HALTED", subject,
          `FeedRelay ${relay.pubkey} is HALTED (halt=${relay.halt}, guardian ${relay.guardian}): no pushes or cranks land, the Core mark ages to maxStaleness${isAck ? " [acknowledged]" : " [not acknowledged]"}`, { ...data, relay: relay.pubkey, guardian: relay.guardian }));
      }
      if (m.status === STATUS.WINDDOWN) out.push(warn(C, "STATE_WINDDOWN", subject, `market ${m.marketId} is in WIND-DOWN: positions can only be closed; opens are refused (RB-5)`, data));
      else if (m.status === STATUS.RESOLVED) resolved++;
      else if (m.status === STATUS.TOMBSTONED) tomb++;
      else if (m.status === STATUS.ACTIVE) {
        active++;
        const age = clock.slot > m.lastOracleSlot ? clock.slot - m.lastOracleSlot : 0n;
        // a market that is paused on purpose is stale by design: `freshness` raises ONE WARN PRICE_PAUSED_UNSERVED naming them, not a reduce-only WARN each
        if (m.maxStaleness > 0n && age > m.maxStaleness && !pause.isPaused(m.pubkey, relay)) out.push(warn(C, "STATE_REDUCE_ONLY", subject, `ACTIVE market with oracle age ${age} > maxStaleness ${m.maxStaleness}: reduce-only until the oracle lands again; Op 14 StartWindDown is permissionless`, { ...data, ageSlots: age }));
      }
    }
    // per-market open interest: what RB-4 4b / RB-8 tell on call to watch while a mark is frozen (new risk is OI growing at the frozen price)
    out.push(ok(C, "STATE_OI", label, `open interest per market (slot ${clock.slot}): ${markets.map((m) => `${m.marketId}: long ${m.oiLong} / short ${m.oiShort}`).join("; ") || "no markets"}`, { slot: clock.slot, markets: markets.map((m) => ({ market: m.pubkey, marketId: m.marketId, status: m.statusName, oiLong: m.oiLong, oiShort: m.oiShort, maxOi: m.maxOi })) }));
    out.push(ok(C, "STATE_SUMMARY", label, `${markets.length} markets: ${active} active, ${resolved} resolved, ${tomb} tombstoned, ${markets.length - active - resolved - tomb} other (slot ${clock.slot})`, { active, resolved, tombstoned: tomb }));
  }
  return out;
}
