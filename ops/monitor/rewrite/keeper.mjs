// Is the keeper doing its work? Its health files, fee payer and the indexer as before (../checks/keeper.mjs), and one thing read from the chain, which the keeper
// cannot claim: a portfolio that Core would let it liquidate (Op 12) or take over (Op 15) NOW, and that is still so long after the monitor first saw it.
// (A dead keeper also shows as old prices: freshness.) The rules of "may be liquidated / taken over" are the SDK's (./vendor/health.mjs, simulate.mjs).
// Takeovers in launched markets are capped by the keeper's own setting, so there an open takeover is a WARN; a broke portfolio is always closed by it.
import { SIDE } from "./vendor/constants.mjs";
import { simulateLiquidate } from "./vendor/simulate.mjs";
import { portfolioHealth } from "./vendor/health.mjs";
import { core, serving, served, marketsFor, portfoliosOfDex } from "./chain.mjs";
import { keeperFile, feePayer, indexer } from "../checks/keeper.mjs";
import { ok, warn, crit } from "../result.mjs";

const C = "keeper";

/** "broke" (Op 12 would close something now), "takeover" (somebody may take a position over now) or null */
export function openWork(p, markets, slot) {
  if (!p.legs.some((l) => l.side !== SIDE.FLAT)) return null;
  if (simulateLiquidate(p, markets, slot).ok) return { kind: "broke", legs: p.legs.filter((l) => l.side !== SIDE.FLAT) };
  let h;
  try { h = portfolioHealth(p, markets, slot); } catch { return null; } // a refresh that Core refuses is no work for anybody
  const legs = h.legs.filter((l) => l.takeoverAllowed && l.closeSize > 0n);
  return legs.length ? { kind: "takeover", legs } : null;
}

export async function checkKeeper(ctx) {
  const out = [], o = ctx.opts;
  for (const f of o.keeperHealthFiles ?? []) out.push(...keeperFile(ctx, f, ["crank", "relay", "rc"]));
  if (o.feePayer) out.push(...(await feePayer(ctx)));
  if (o.indexer) out.push(...(await indexer(ctx)));
  if (!(o.keeperHealthFiles ?? []).length) out.push(warn(C, "KEEPER_NOT_CONFIGURED", "keeper", "no keeper health file given: the keeper is judged only by prices and by open liquidations"));
  const th = ctx.th, clock = await ctx.clock(), snap = await core(ctx), sv = await serving(ctx);
  const st = ((ctx.state.keeper ??= {}).open ??= {}), still = new Set();
  for (const { label, dex } of ctx.cfg.dexes) {
    const list = await marketsFor(ctx, dex), markets = new Map(list.map((m) => [m.pubkey, m]));
    const ours = new Map(list.map((m) => [m.pubkey, served(ctx.cfg, sv, m)]));
    const found = { broke: [], takeover: [] };
    let sided = 0;
    for (const p of portfoliosOfDex(snap, dex)) {
      if (p.legs.some((l) => l.side !== SIDE.FLAT)) sided++;
      if (p.legs.some((l) => !markets.has(l.market.toBase58()))) continue; // conservation: CONS_LEG_MARKET
      const w = openWork(p, markets, clock.slot);
      if (!w) continue;
      const keys = w.legs.map((l) => l.market.toBase58());
      if (!keys.some((k) => ours.get(k).served)) continue;
      const key = `${p.pubkey}|${w.kind}`;
      still.add(key);
      const since = BigInt((st[key] ??= String(clock.slot)));
      found[w.kind].push({ portfolio: p.pubkey, slots: clock.slot - since, required: keys.some((k) => ours.get(k).required) });
    }
    for (const [kind, code, what] of [["broke", "KEEPER_BROKE_OPEN", "owe more than they have and could be liquidated"], ["takeover", "KEEPER_TAKEOVER_OPEN", "are below maintenance and could be taken over"]]) {
      const late = found[kind].filter((x) => x.slots >= BigInt(th.keeperOpenWarnSlots));
      if (!late.length) continue;
      const worst = late.reduce((m, x) => (x.slots > m ? x.slots : m), 0n);
      const critical = late.some((x) => x.slots >= BigInt(th.keeperOpenCritSlots) && (kind === "broke" || x.required));
      out.push((critical ? crit : warn)(C, code, `${label}/${kind}`, `${late.length} portfolio(s) ${what} for up to ${worst} slots: the keeper is not doing it (RB-1). ${late.slice(0, 4).map((x) => x.portfolio).join(", ")}`, { count: late.length, slots: worst, portfolios: late.slice(0, 20).map((x) => x.portfolio) }));
    }
    const fresh = [...found.broke, ...found.takeover].filter((x) => x.slots < BigInt(th.keeperOpenWarnSlots)).length;
    out.push(ok(C, "KEEPER_POSITIONS_OK", label, `${sided} portfolio(s) hold positions; ${fresh} newly open for the keeper (slot ${clock.slot})`, { sided, newlyOpen: fresh }));
  }
  if (!ctx.unreliable) for (const k of Object.keys(st)) if (!still.has(k)) delete st[k];
  return out;
}
