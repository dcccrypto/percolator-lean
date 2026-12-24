import fs from "node:fs";
import { loadPause } from "../paused.mjs";
// Check (b): price freshness per market, FeedRelay source freshness, Pyth feed publish time vs the cluster clock.
//   market oracle age  = clock.slot - Market.lastOracleSlot, compared with Market.maxStaleness (slots)
//   relay source age   = clock.unixTimestamp - Pyth publishTime, compared with RelayCfg.maxSourceAge (seconds)
//   manifest Pyth feed = clock.unixTimestamp - publishTime, absolute thresholds (pythWarnSec / pythCritSec)
// Core refuses opens once age > maxStaleness (oracleStale 106; at age == maxStaleness an open still lands) and Op 14 StartWindDown becomes permissionless
// only then too (105 oracleNotStale until age > maxStaleness: Kernels.lean checkOracleFresh `age <= maxStale`, SimpleOps.lean Op 14 `age > maxStale`); the relay
// stops landing cranks when its source is older than maxSourceAge.
//
// FeedRelay markets heartbeat: a crank that finds the price unchanged HOLDS (no Core update) until the hold horizon
// holdSlots(maxStaleness) = maxStaleness - max(maxStaleness/8, min(maxStaleness/2, 300)) (feedrelay.ts holdSlots, spec
// "G2h relay_heartbeat_window_hzn"), so a healthy keeper keeps the oracle age UNDER holdSlots. For relay markets the WARN
// threshold is therefore max(warnFrac * maxStaleness, holdSlots + maxStaleness/20), not a flat 50% (at maxStaleness 600 the
// horizon is exactly 50%, so a flat 50% WARN would fire on a healthy market).
import { STATUS, parsePythPrice, parseCustomFeed } from "../../lib/layout.mjs";
import { ok, warn, crit } from "../result.mjs";

const C = "freshness";
export const holdSlots = (ms) => {
  const w8 = ms / 8n < 1n ? 1n : ms / 8n, h = ms / 2n, t = h < 300n ? h : 300n, w = w8 < t ? t : w8;
  return ms > w ? ms - w : 0n;
};
const frac = (n, d, f) => (n * 1000n >= d * BigInt(Math.round(f * 1000)));

export async function checkFreshness(ctx) {
  const out = [], th = ctx.th;
  const clock = await ctx.clock();
  const relays = await ctx.relayCfgs();
  const relayChecked = new Set(), relayRes = [];
  // A market that was ACTIVE on the previous pass and is now missing from getProgramAccounts (filtered out, dropped by the node, closed) was not
  // evaluated: its price alerts must stay as they are, not RESOLVE. Needs the state file; a WARN PRICE_MARKET_VANISHED says what happened.
  out.notEvaluated = [];
  // The keeper serves only a capped set of relay markets (LEAN_DISCOVER_MAX; devnet 22 Dec: one free RPC budget). A relay market that is NOT in its served file is PAUSED on purpose: one WARN, not a CRIT per market.
  const pause = loadPause(ctx.opts ?? {}), paused = [];
  const seenState = ((ctx.state.freshness ??= {}).seen ??= {}), bornState = (ctx.state.freshness.born ??= {}), srcState = (ctx.state.freshness.src ??= {}); // srcState: market -> the source subject its relay reads
  for (const { label, dex } of ctx.cfg.dexes) {
    const { markets } = await ctx.markets(dex);
    let fresh = 0, considered = 0;
    const nowSeen = {}, prevSeen = seenState[dex] ?? {};
    for (const m of markets) {
      if (m.status !== STATUS.ACTIVE) continue;
      considered++;
      const subject = `${label}/market-${m.marketId}`;
      nowSeen[m.pubkey] = subject;
      // a market first seen ACTIVE on a warm state file is NEW (just activated, its oracle slot is the creation slot): until the keeper's first crank lands it is expected to be stale,
      // for newMarketGraceSlots only. (A cold state file gives no grace: nothing is known about the market's age.)
      if (!(m.pubkey in bornState)) bornState[m.pubkey] = Object.keys(prevSeen).length ? String(clock.slot) : "0";
      const young = bornState[m.pubkey] !== "0" && clock.slot - BigInt(bornState[m.pubkey]) < BigInt(th.newMarketGraceSlots);
      const ms = m.maxStaleness, age = clock.slot > m.lastOracleSlot ? clock.slot - m.lastOracleSlot : 0n;
      const relay = relays.byMarket.get(m.pubkey) ?? null;
      if (relay) srcState[m.pubkey] = sourceSubject(relay.sourceAccount); else delete srcState[m.pubkey];
      const data = { market: m.pubkey, marketId: m.marketId, ageSlots: age, maxStaleness: ms, slot: clock.slot, relay: relay?.pubkey ?? null };
      if (ms === 0n) { out.push(warn(C, "PRICE_NO_MAXSTALENESS", subject, "market has maxStaleness 0: freshness cannot be judged", data)); continue; }
      const pct = Number((age * 1000n) / ms) / 10;
      let warnSlots = BigInt(Math.floor(Number(ms) * th.priceWarnFrac));
      if (relay) { const hb = holdSlots(ms) + ms / 20n; if (hb > warnSlots) warnSlots = hb; }
      if (pause.isPaused(m.pubkey, relay)) { paused.push({ subject, ageSlots: age, maxStaleness: ms }); continue; }
      const critAge = frac(age, ms, th.priceCritFrac);
      if (young && (age > ms || critAge)) out.push(warn(C, "PRICE_NEW_MARKET_UNSERVED", subject, `new market (first seen ${clock.slot - BigInt(bornState[m.pubkey])} slots ago): oracle age ${age} slots is ${pct}% of maxStaleness ${ms} and no crank has landed yet; becomes CRIT if still uncranked after ${th.newMarketGraceSlots} slots`, data));
      else if (age > ms) out.push(crit(C, "PRICE_STALE_PAST_MAX", subject, `oracle age ${age} slots > maxStaleness ${ms} (${pct}%): opens refused, Op 14 StartWindDown is permissionless now`, data));
      else if (critAge) out.push(crit(C, "PRICE_AGE_CRIT", subject, `oracle age ${age} slots is ${pct}% of maxStaleness ${ms}`, data));
      else if (age >= warnSlots) out.push(warn(C, "PRICE_AGE_WARN", subject, `oracle age ${age} slots is ${pct}% of maxStaleness ${ms} (warn from ${warnSlots}${relay ? ", relay heartbeat horizon included" : ""})`, data));
      else fresh++;
      if (relay && !relayChecked.has(relay.pubkey)) { relayChecked.add(relay.pubkey); relayRes.push(...(await relaySource(ctx, relay, subject, clock))); }
    }
    if (paused.length) out.push(warn(C, "PRICE_PAUSED_UNSERVED", `${label}/unserved`, `${paused.length} relay market(s) are PAUSED: not served on purpose (served file ${pause.servedFile ?? "-"}, paused file ${pause.pausedFile ?? "-"}), not cranked on purpose, their oracle is stale by design (${paused.slice(0, 6).map((p) => p.subject.split("/")[1]).join(", ")}${paused.length > 6 ? ", ..." : ""}); they are served again when the cap is raised or they get open interest`, { count: paused.length, markets: paused.slice(0, 20).map((p) => ({ subject: p.subject, ageSlots: p.ageSlots })) })); 
    for (const [pk, subject] of Object.entries(prevSeen)) {
      if (pk in nowSeen || markets.some((m) => m.pubkey === pk)) continue; // still there (maybe no longer ACTIVE: that is a state change the state check reports)
      out.push(warn(C, "PRICE_MARKET_VANISHED", subject, `market ${pk} was ACTIVE on the previous pass but is not in the getProgramAccounts answer for Dex ${dex.slice(0, 8)}: its freshness was not evaluated and its price alerts are left as they are (RPC filtering a result out, or the account is gone)`, { market: pk, dex }));
      out.notEvaluated.push({ code: "*", subject }, { code: "*", subject: `${subject}/relay` });
      if (srcState[pk]) out.notEvaluated.push({ code: "*", subject: srcState[pk] }); // its relay's source alert is keyed by the source: left as it is too
      nowSeen[pk] = subject; // stays "unknown" until it is back (or an operator clears the state file)
    }
    seenState[dex] = nowSeen;
    if (considered) out.push(ok(C, "PRICE_OK", label, `${fresh}/${considered} active markets inside the price age thresholds (slot ${clock.slot})`, { fresh, considered, slot: clock.slot }));
  }
  out.push(...mergeBySource(relayRes));
  out.push(...(await pythFeeds(ctx, clock)));
  return out;
}

/** One push feed usually serves dozens of relays: report a bad source ONCE, keyed by the SOURCE account (subject = source-XXXXXXXX) whatever the number of
 *  relays that read it. Keying it by market when there is one relay and by source when there are two made the alert change its identity whenever a market
 *  entered or left the answer (the old alert RESOLVED while the source was still stale). */
export function mergeBySource(rs) {
  const g = new Map();
  for (const r of rs) { const k = `${r.code}|${r.data.source}`; if (!g.has(k)) g.set(k, []); g.get(k).push(r); }
  return [...g.values()].map((list) => {
    const f = list[0], worstAge = list.reduce((m, r) => (r.data.age > m ? r.data.age : m), 0n);
    const subject = sourceSubject(f.data.source), many = list.length > 1;
    return { ...f, subject, reason: many ? `${f.reason} [${list.length} relays share this source; e.g. ${list.slice(0, 3).map((r) => r.subject.replace("/relay", "")).join(", ")}]` : f.reason, data: { ...f.data, age: worstAge, relays: list.map((r) => r.data.relay), subjects: list.map((r) => r.subject) } };
  });
}
export const sourceSubject = (source) => `source-${source.slice(0, 8)}`;

export async function relaySource(ctx, relay, subject, clock, read = (k) => ctx.account(k)) {
  const th = ctx.th, id = `${subject}/relay`;
  const { account } = await read(relay.sourceAccount);
  const data = { relay: relay.pubkey, source: relay.sourceAccount, maxSourceAge: relay.maxSourceAge };
  if (!account) return [crit(C, "RELAY_SOURCE_MISSING", id, `relay source account ${relay.sourceAccount} does not exist`, data)];
  let ageSec;
  const py = parsePythPrice(account.data);
  if (py) ageSec = clock.unixTimestamp - py.publishTime;
  else {
    const cf = parseCustomFeed(account.data);
    if (!cf) return [crit(C, "RELAY_SOURCE_INVALID", id, `relay source ${relay.sourceAccount} is neither a Pyth PriceUpdateV2 nor a FEED account (${account.data.length} B)`, data)];
    ageSec = null; // slot-based custom feed: age in slots vs maxSourceAge slots
    const slots = clock.slot > cf.publishSlot ? clock.slot - cf.publishSlot : 0n;
    return classifySource(slots, relay.maxSourceAge, "slots", id, th, data);
  }
  if (py.verLevel !== 1) return [crit(C, "RELAY_SOURCE_INVALID", id, `Pyth source verification level ${py.verLevel} (need 1 = fully verified)`, data)];
  if (ageSec < 0n) ageSec = 0n;
  return classifySource(ageSec, relay.maxSourceAge, "s", id, th, data);
}
function classifySource(age, max, unit, id, th, data) {
  const d = { ...data, age };
  if (max === 0n) return [warn(C, "RELAY_NO_MAXSOURCEAGE", id, "relay maxSourceAge is 0", d)];
  const pct = Number((age * 1000n) / max) / 10;
  if (age > max) return [crit(C, "RELAY_SOURCE_STALE", id, `source age ${age}${unit} > maxSourceAge ${max}${unit} (${pct}%): the relay cannot land cranks`, d)];
  if (frac(age, max, th.sourceCritFrac)) return [crit(C, "RELAY_SOURCE_AGE_CRIT", id, `source age ${age}${unit} is ${pct}% of maxSourceAge ${max}${unit}`, d)];
  if (frac(age, max, th.sourceWarnFrac)) return [warn(C, "RELAY_SOURCE_AGE_WARN", id, `source age ${age}${unit} is ${pct}% of maxSourceAge ${max}${unit}`, d)];
  return [];
}

export async function pythFeeds(ctx, clock, read = (k) => ctx.account(k)) {
  const out = [], th = ctx.th;
  for (const f of ctx.cfg.pythFeeds) {
    const subject = `pyth-${f.name}`, { account, slot: readSlot } = await read(f.pda);
    if (!account) { out.push(crit(C, "PYTH_MISSING", subject, `Pyth push feed ${f.pda} does not exist`, { feed: f.pda })); continue; }
    if (f.owner && account.owner !== f.owner) { out.push(crit(C, "PYTH_OWNER", subject, `feed ${f.pda} owned by ${account.owner}, manifest says ${f.owner}`, { feed: f.pda })); continue; }
    const py = parsePythPrice(account.data);
    if (!py || py.verLevel !== 1) { out.push(crit(C, "PYTH_INVALID", subject, `feed ${f.pda} is not a fully verified PriceUpdateV2`, { feed: f.pda })); continue; }
    const age = clock.unixTimestamp - py.publishTime, data = { feed: f.pda, ageSec: age, publishTime: py.publishTime, clockTs: clock.unixTimestamp };
    // the Clock is read once at the start of a pass; a pass can run for minutes when the shared RPC budget is tight (22 Dec: 6-12 min), so a posting made since then is not "future": judge it against the slot the feed account itself was read at when that is later
    const ref = readSlot != null && BigInt(readSlot) > clock.slot ? BigInt(readSlot) : clock.slot;
    if (py.postedSlot > ref + BigInt(th.pythFutureSlots)) out.push(warn(C, "PYTH_POSTED_FUTURE", subject, `posted slot ${py.postedSlot} is ${py.postedSlot - ref} slots ahead of the clock slot ${ref} (tolerance ${th.pythFutureSlots}): a forged or mis-clocked posting`, data));
    if (age >= BigInt(th.pythCritSec)) out.push(crit(C, "PYTH_STALE_CRIT", subject, `${f.name} publishTime is ${age}s old (crit at ${th.pythCritSec}s)`, data));
    else if (age >= BigInt(th.pythWarnSec)) out.push(warn(C, "PYTH_STALE_WARN", subject, `${f.name} publishTime is ${age}s old (warn at ${th.pythWarnSec}s)`, data));
    else out.push(ok(C, "PYTH_OK", subject, `${f.name} publishTime ${age}s old`, data));
  }
  return out;
}
