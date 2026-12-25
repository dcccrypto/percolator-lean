// Price freshness on the rewritten Core. Thresholds, the relay heartbeat horizon and the source / Pyth checks are those of ../checks/freshness.mjs (FeedRelay's
// accounts did not change). What is new:
//   - anybody can launch a market, so only a market the keeper serves (chain.mjs `served`) is judged; the others are named in ONE WARN PRICE_UNSERVED_MARKET
//   - a market has no price until its first crank (markPrice 0)
//   - all sources are read in one request
import { STATUS } from "./vendor/constants.mjs";
import { core, serving, side, served, marketsFor } from "./chain.mjs";
import { holdSlots, relaySource, pythFeeds, mergeBySource, sourceSubject } from "../checks/freshness.mjs";
import { loadPause } from "../paused.mjs";
import { ok, warn, crit } from "../result.mjs";

const C = "freshness";
const atLeast = (n, d, f) => n * 1000n >= d * BigInt(Math.round(f * 1000));

export async function checkFreshness(ctx) {
  const out = [], th = ctx.th, clock = await ctx.clock();
  await core(ctx);
  const sv = await serving(ctx), read = await side(ctx);
  const pause = loadPause(ctx.opts ?? {}), relayRes = [], relayChecked = new Set();
  out.notEvaluated = [];
  const st = (ctx.state.freshness ??= {}), seenState = (st.seen ??= {}), born = (st.born ??= {}), srcState = (st.src ??= {});
  for (const { label, dex } of ctx.cfg.dexes) {
    const markets = await marketsFor(ctx, dex), prevSeen = seenState[dex] ?? {}, nowSeen = {}, paused = [], unserved = [];
    let fresh = 0, considered = 0;
    for (const m of markets) {
      if (m.status !== STATUS.ACTIVE) continue;
      const subject = `${label}/market-${m.marketId}`, s = served(ctx.cfg, sv, m), relay = s.relay;
      nowSeen[m.pubkey] = subject;
      // a market first seen on a warm state file is new: it has newMarketGraceSlots for its first crank (a cold state file gives none)
      if (!(m.pubkey in born)) born[m.pubkey] = Object.keys(prevSeen).length ? String(clock.slot) : "0";
      const young = born[m.pubkey] !== "0" && clock.slot - BigInt(born[m.pubkey]) < BigInt(th.newMarketGraceSlots);
      const ms = m.maxStaleness, noPrice = m.markPrice === 0n, age = clock.slot > m.lastOracleSlot ? clock.slot - m.lastOracleSlot : 0n;
      if (!s.served) {
        delete srcState[m.pubkey];
        if (noPrice || age > ms) unserved.push({ subject, market: m.pubkey, why: s.why, openInterest: m.oiLong });
        continue;
      }
      considered++;
      if (relay) srcState[m.pubkey] = sourceSubject(relay.sourceAccount); else delete srcState[m.pubkey];
      const data = { market: m.pubkey, marketId: m.marketId, ageSlots: age, maxStaleness: ms, slot: clock.slot, relay: relay?.pubkey ?? null };
      const pct = ms === 0n ? 0 : Number((age * 1000n) / ms) / 10;
      let warnSlots = BigInt(Math.floor(Number(ms) * th.priceWarnFrac));
      if (relay) { const hb = holdSlots(ms) + ms / 20n; if (hb > warnSlots) warnSlots = hb; }
      if (pause.isPaused(m.pubkey, relay)) { paused.push({ subject, ageSlots: age }); continue; }
      const old = noPrice || age > ms, critAge = atLeast(age, ms, th.priceCritFrac);
      if (young && (old || critAge)) out.push(warn(C, "PRICE_NEW_MARKET_UNSERVED", subject, `new market (first seen ${clock.slot - BigInt(born[m.pubkey])} slots ago): ${noPrice ? "no price yet" : `oracle age ${age} is ${pct}% of maxStaleness ${ms}`}; becomes CRIT after ${th.newMarketGraceSlots} slots`, data));
      else if (noPrice) out.push(crit(C, "PRICE_NEVER_SET", subject, `the market has no price: no crank has ever landed, nobody can trade it`, data));
      else if (age > ms) out.push(crit(C, "PRICE_STALE_PAST_MAX", subject, `oracle age ${age} slots > maxStaleness ${ms} (${pct}%): opens refused, Op 14 StartWindDown is permissionless now`, data));
      else if (critAge) out.push(crit(C, "PRICE_AGE_CRIT", subject, `oracle age ${age} slots is ${pct}% of maxStaleness ${ms}`, data));
      else if (age >= warnSlots) out.push(warn(C, "PRICE_AGE_WARN", subject, `oracle age ${age} slots is ${pct}% of maxStaleness ${ms} (warn from ${warnSlots}${relay ? ", relay heartbeat horizon included" : ""})`, data));
      else fresh++;
      if (relay && !relayChecked.has(relay.pubkey)) { relayChecked.add(relay.pubkey); relayRes.push(...(await relaySource(ctx, relay, subject, clock, read))); }
    }
    if (paused.length) out.push(warn(C, "PRICE_PAUSED_UNSERVED", `${label}/paused`, `${paused.length} market(s) are paused by the paused / served file, their oracle is stale by design (${paused.slice(0, 6).map((p) => p.subject.split("/")[1]).join(", ")})`, { count: paused.length }));
    // nobody holds anything there: nothing to act on, and a WARN that is always on hides the others
    if (unserved.length) out.push((unserved.some((u) => u.openInterest) ? warn : ok)(C, "PRICE_UNSERVED_MARKET", `${label}/unserved`, `${unserved.length} active market(s) without a young price that the keeper does not serve (made by others): ${unserved.slice(0, 5).map((u) => `${u.subject.split("/")[1]} (${u.why}${u.openInterest ? `, open interest ${u.openInterest}` : ""})`).join("; ")}${unserved.length > 5 ? "; ..." : ""}`, { count: unserved.length, markets: unserved.slice(0, 20) }));
    for (const [pk, subject] of Object.entries(prevSeen)) {
      if (pk in nowSeen || markets.some((m) => m.pubkey === pk)) continue;
      out.push(warn(C, "PRICE_MARKET_VANISHED", subject, `market ${pk} was active on the previous pass and is not on chain now: closed, or the RPC left it out. Its price alerts are left as they are`, { market: pk, dex }));
      out.notEvaluated.push({ code: "*", subject }, { code: "*", subject: `${subject}/relay` });
      if (srcState[pk]) out.notEvaluated.push({ code: "*", subject: srcState[pk] });
      nowSeen[pk] = subject;
    }
    seenState[dex] = nowSeen;
    if (considered) out.push(ok(C, "PRICE_OK", label, `${fresh}/${considered} served active markets inside the price age thresholds (slot ${clock.slot})`, { fresh, considered, slot: clock.slot }));
  }
  out.push(...mergeBySource(relayRes), ...(await pythFeeds(ctx, clock, read)));
  return out;
}
