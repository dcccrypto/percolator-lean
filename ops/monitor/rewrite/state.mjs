// States that must not go unseen on the rewritten Core: a halted relay, a market in wind-down, a market of the manifest that is gone or that the keeper would refuse,
// and the stack's maker (the PropAmm account on the other side of a trade: without it a new user cannot trade).
import { STATUS } from "./vendor/constants.mjs";
import { parsePropAmmCtx } from "./vendor/accounts.mjs";
import { core, serving, side, served, marketsFor, portfoliosOfDex } from "./chain.mjs";
import { loadPause } from "../paused.mjs";
import { ok, warn, crit } from "../result.mjs";

const C = "state";
const HOUR = 9_000n, DOLLAR = 1_000_000n;

/** The loss buffer of a market pays what broke positions owe, and an empty one ends the market with the next of them. `seen`: the highest amount of about the last hour */
function buffer(m, subject, seen, slot, data) {
  const x = seen[m.pubkey], old = !x || slot - BigInt(x.slot) > HOUR || m.buffer >= BigInt(x.top), top = old ? m.buffer : BigInt(x.top);
  seen[m.pubkey] = { top: String(top), slot: old ? String(slot) : x.slot, had: x?.had || m.buffer > 0n };
  const usd = (v) => `$${(Number(v) / 1e6).toFixed(2)}`, d = { ...data, buffer: m.buffer, top };
  if (m.buffer === 0n && seen[m.pubkey].had && (m.oiLong > 0n || m.oiShort > 0n)) return [crit(C, "STATE_BUFFER_EMPTY", subject, "the loss buffer is empty and positions are open: the next broke position ends the market (RB-5)", d)];
  if (m.buffer * 5n <= top * 4n && top - m.buffer >= DOLLAR) return [warn(C, "STATE_BUFFER_FELL", subject, `the loss buffer fell from ${usd(top)} to ${usd(m.buffer)} within an hour: broke positions, or its owners took money out. Look who was closed (op 12) in this market`, d)];
  return [];
}

export async function checkState(ctx) {
  const out = [], clock = await ctx.clock(), snap = await core(ctx), sv = await serving(ctx);
  const pause = loadPause(ctx.opts ?? {}), acked = new Set([...(ctx.opts.ackHalted ?? []), ...(ctx.cfg.expectedHalted ?? [])]);
  const all = [], seen = (ctx.state.buffers ??= {});
  for (const { label, dex } of ctx.cfg.dexes) {
    const markets = await marketsFor(ctx, dex), winding = [];
    all.push(...markets);
    let active = 0, resolved = 0, tomb = 0;
    for (const m of markets) {
      const subject = `${label}/market-${m.marketId}`, s = served(ctx.cfg, sv, m), relay = s.relay;
      const data = { market: m.pubkey, marketId: m.marketId, status: m.statusName };
      if (relay && relay.halt !== 0 && s.served) {
        const isAck = acked.has(relay.pubkey) || acked.has(m.pubkey);
        out.push((isAck ? warn : crit)(C, isAck ? "RELAY_HALTED_ACKED" : "RELAY_HALTED", subject, `FeedRelay ${relay.pubkey} is HALTED (halt=${relay.halt}, guardian ${relay.guardian}): no crank lands, the price ages to maxStaleness${isAck ? " [acknowledged]" : " [not acknowledged]"}`, { ...data, relay: relay.pubkey }));
      }
      if (s.required && s.why) out.push(crit(C, "STATE_MARKET_NOT_SERVED", subject, `a market of the manifest that the keeper will not serve: ${s.why}`, { ...data, why: s.why }));
      if (s.served && m.status === STATUS.ACTIVE) out.push(...buffer(m, subject, seen, clock.slot, data));
      if (m.status === STATUS.WINDDOWN) {
        if (s.required) out.push(warn(C, "STATE_WINDDOWN", subject, `market ${m.marketId} is in WIND-DOWN: positions can only be closed; opens are refused (RB-5)`, data));
        else winding.push(m.marketId);
      } else if (m.status === STATUS.RESOLVED) resolved++;
      else if (m.status === STATUS.TOMBSTONED) tomb++;
      else {
        active++;
        const age = clock.slot > m.lastOracleSlot ? clock.slot - m.lastOracleSlot : 0n;
        if (s.served && m.markPrice !== 0n && age > m.maxStaleness && !pause.isPaused(m.pubkey, relay)) out.push(warn(C, "STATE_REDUCE_ONLY", subject, `active market with oracle age ${age} > maxStaleness ${m.maxStaleness}: reduce-only until the price lands again; StartWindDown is permissionless`, { ...data, ageSlots: age }));
      }
    }
    if (winding.length) out.push(warn(C, "STATE_WINDDOWN", `${label}/launched`, `${winding.length} launched market(s) in WIND-DOWN (${winding.slice(0, 10).join(", ")}): positions can only be closed (RB-5)`, { markets: winding }));
    out.push(ok(C, "STATE_OI", label, `open interest (slot ${clock.slot}): ${markets.map((m) => `${m.marketId}: long ${m.oiLong} / short ${m.oiShort}`).join("; ") || "no markets"}`, { slot: clock.slot, markets: markets.map((m) => ({ market: m.pubkey, marketId: m.marketId, status: m.statusName, oiLong: m.oiLong, oiShort: m.oiShort })) }));
    out.push(ok(C, "STATE_SUMMARY", label, `${markets.length} markets: ${active} active, ${resolved} resolved, ${tomb} tombstoned, ${markets.length - active - resolved - tomb} other; ${portfoliosOfDex(snap, dex).length} portfolios (slot ${clock.slot})`, { active, resolved, tombstoned: tomb }));
  }
  for (const x of ctx.cfg.manifestMarkets) if (!all.some((m) => m.pubkey === x.market)) out.push(crit(C, "STATE_MARKET_MISSING", `manifest/${x.name}`, `the manifest's ${x.name} market ${x.market} is not a market of the stack's Dex`, { market: x.market }));
  if (ctx.cfg.maker) out.push(...(await maker(ctx, snap, all)));
  return out;
}

async function maker(ctx, snap, markets) {
  const { portfolio, ctx: key } = ctx.cfg.maker, subject = "maker", read = await side(ctx), bad = (reason) => [crit(C, "STATE_MAKER_BROKEN", subject, `the stack's maker cannot quote: ${reason}`, { portfolio, ctx: key })];
  const p = snap.portfolios.find((x) => x.pubkey === portfolio), { account } = await read(key);
  if (!p) return bad(`its portfolio ${portfolio} is not on chain`);
  if (p.matcherCtx.toBase58() !== key) return bad("its portfolio does not have the manifest's matcher settings set");
  if (!account) return bad(`its settings account ${key} is not on chain`);
  if (ctx.cfg.propAmmPid && account.owner !== ctx.cfg.propAmmPid) return bad(`its settings account is owned by ${account.owner}, not the PropAmm program`);
  let c;
  try { c = parsePropAmmCtx(account.data); } catch (e) { return bad(e.message); }
  if (c.paused) return bad("it is PAUSED");
  const out = [];
  if (p.capital === 0n) out.push(crit(C, "STATE_MAKER_BROKEN", subject, "the stack's maker has no free money: it cannot take the other side of a new position", { portfolio }));
  const missing = ctx.cfg.manifestMarkets.map((x) => markets.find((m) => m.pubkey === x.market)).filter((m) => m && !c.markets.includes(m.marketId));
  if (missing.length) out.push(warn(C, "STATE_MAKER_MARKET", subject, `the maker does not quote manifest market(s) number ${missing.map((m) => m.marketId).join(", ")}`, { quoted: c.markets }));
  if (!out.length) out.push(ok(C, "STATE_MAKER_OK", subject, `quotes markets ${c.markets.join(", ")}, free money ${p.capital}`));
  return out;
}
