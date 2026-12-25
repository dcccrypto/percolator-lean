/**
 * RiskController on the rewritten Core: a holder can always leave. Replaces the exit-case, ADL, wind-down, stale-price and risk-window
 * books of e2e/risk-exits-e2e.ts, e2e/v8/{risk-v8,risk-adl,risk-fund,sa,sa2,sa3}-e2e.ts. `closeAll` = one reduce-only order of u64::MAX.
 */
import { clearWorthless, wipedOut } from "../../client/risk-keeper.js";
import { World, U, check, equal, lands, refused, report, type Mkt, type Pool, type User } from "./world.js";
import { E, fx, go, closeAll, clientExit, sync, crank, lpWithdraw, state, sumsMatch, books, section, order, rc, core } from "./risk-kit.js";
import { exitWithSplitFallback } from "../../client/risk-exit-fallback.js";
import { buildExit } from "../../client/risk-exit.js";

const D: Partial<rc.Dials> = { utilMaxBps: 200n, lLaunch: 2000n, lev: [2000n, 2000n, 2000n], epochSlots: 12n };
const w = new World(); const user = (m: bigint, x = 0n) => w.user(m, x);
const flat = (name: string, p: Pool, m: Mkt, u: User) => check(`${name}.flat`, w.units(u.pfl, m) === 0n && (w.rec(p, u)?.mag ?? 0n) === 0n, `units ${w.units(u.pfl, m)}, record ${w.rec(p, u)?.mag ?? 0n}`);

await section("GRID", () => { // holder on either side, the pool in every relation to it: one order leaves, at the mark, for free
  const q = 10n * U;
  for (const long of [true, false]) for (const [name, other] of [["lp-opposite-equal", 0n], ["lp-opposite-one-more", -1n], ["lp-opposite-one-less", 1n], ["lp-opposite-two-less", 2n], ["lp-opposite-half", q / 2n], ["lp-opposite-one-unit", q - 1n], ["lp-flat", q], ["lp-same-one-unit", q + 1n], ["lp-same-side", 2n * q]] as [string, bigint][]) {
    const m = w.market(), p = w.pool(m, 100_000n * U, D), h = user(1000n * U), o = user(10_000n * U), id = `GRID.${long ? "long" : "short"}.${name}`;
    w.wait(1n); let r = go(w, p, m, h, long, q); if (!r.ok) { check(`${id}.open`, false, `${r.code} ${r.err}`); continue; }
    if (other !== 0n) { r = go(w, p, m, o, other > 0n ? !long : long, other > 0n ? other : -other); if (!r.ok) { check(`${id}.other`, false, `${r.code} ${r.err}`); continue; } }
    const want = (long ? -1n : 1n) * (q - other); if (w.units(p.lpPortfolio, m) !== want) { check(`${id}.setup`, false, `LP ${w.units(p.lpPortfolio, m)}, wanted ${want}`); continue; }
    const before = w.eq(h.pfl); r = closeAll(w, p, m, h); lands(id, r); flat(id, p, m, h); equal(`${id}.free`, w.eq(h.pfl), before);
    if (other > 0n) lands(`${id}.other-leaves`, closeAll(w, p, m, o));
  }
  books("GRID", w);
});

await section("PART", () => { // partial covered exits, below initial margin too, and at a moved price
  const m = w.market(), p = w.pool(m, 100_000n * U, D), a = user(1000n * U), b = user(5000n * U);
  lands("AP1.open-at-ceiling", go(w, p, m, a, false, 180n * U)); lands("AP1b.other", go(w, p, m, b, true, 40n * U)); lands("AP2.partial-at-open-mark", go(w, p, m, a, true, U, { reduceOnly: true }));
  w.price(m, 1015n * U / 10n); w.refresh(a.pfl); { const f = w.P(a.pfl); check("AP3.below-initial-margin", f.capital + f.totalLockedMm < f.totalIm, `equity ${f.capital + f.totalLockedMm}, IM ${f.totalIm}`); }
  const e0 = w.eq(a.pfl); lands("AP4.partial-under-im", go(w, p, m, a, true, U)); lands("AP5.half", go(w, p, m, a, true, 89n * U)); equal("AP5b.free-at-the-mark", w.eq(a.pfl), e0);
  refused("AP5c.open-under-im", go(w, p, m, a, false, 60n * U), 107); lands("AP6.all", closeAll(w, p, m, a)); flat("AP6", p, m, a);
  refused("RO1.reduce-only-with-nothing", closeAll(w, p, m, a), E.badParams); refused("RO2.reduce-only-wrong-side", go(w, p, m, b, true, U, { reduceOnly: true }), E.badParams); refused("RO3.flag-bits", go(w, p, m, b, true, U, { edit: (ix) => { ix.data[3] = 2; } }), E.badParams);
  lands("RO4.reduce-only-more-than-held-never-flips", go(w, p, m, b, false, 1000n * U, { reduceOnly: true })); flat("RO4", p, m, b);
  lands("FL1.open", go(w, p, m, b, true, 5n * U)); lands("FL2.flip-in-one-order", go(w, p, m, b, false, 8n * U)); check("FL2b.record-follows", w.units(b.pfl, m) === -3n * U && w.rec(p, b)!.mag === 3n * U && !w.rec(p, b)!.isLong); lands("FL3", closeAll(w, p, m, b));
  const s = sumsMatch(w, p, [a, b]); check("PART.sums", s === null, s ?? ""); books("PART", w);
});

await section("MOVE", () => { // the losing side leaves after the pool is over N; no new opens past N
  for (const long of [true, false]) {
    const m = w.market(), p = w.pool(m, 10_000n * U, { ...D, lLaunch: 200n }), h = user(1000n * U), wh = user(200_000n * U), id = long ? "MOVE.up" : "MOVE.down";
    lands(`${id}.small`, go(w, p, m, h, !long, 5n * U)); const N = state(w, p, m).N; lands(`${id}.whale-to-N`, go(w, p, m, wh, long, (N * 90n) / 100n));
    w.price(m, long ? 125n * U : 78n * U); const s = state(w, p, m); if (long) check(`${id}.lp-over-N`, s.lp.eff > s.N, `LP ${fx(s.lp.eff)}, N ${fx(s.N)}`);
    lands(`${id}.partial`, go(w, p, m, h, long, U)); lands(`${id}.close`, closeAll(w, p, m, h)); flat(id, p, m, h); lands(`${id}.winner-partial`, go(w, p, m, wh, !long, U));
    if (long) { const r = go(w, p, m, wh, true, U); check(`${id}.no-open-past-N`, !r.ok && r.code === E.capacityFull, `${r.code}`); }
    lands(`${id}.winner-close`, closeAll(w, p, m, wh)); flat(`${id}.winner`, p, m, wh);
  }
  books("MOVE", w);
});

/** the long side gets cut: a broke short is closed by Core against the others */
function cut(m: Mkt, p: Pool | null) {
  void p; const v = user(530n * U), s = user(50_000n * U); w.fundPot(m, "buffer", 5000n * U); const r = w.p2p(m, s, v, 100n * U); if (!r.ok) throw new Error(`cut setup ${r.code} ${r.err}`);
  w.price(m, 108n * U); const l = w.liquidate(v.pfl); if (!l.ok) throw new Error(`cut: ${l.code} ${l.err}`); return s;
}
await section("CUT", async () => {
  const m = w.market(), p = w.pool(m, 200_000n * U, D), a = user(5000n * U), b = user(5000n * U), d = user(1000n * U), e = user(5000n * U);
  lands("CUT0.alice-long", go(w, p, m, a, true, 60n * U)); lands("CUT0.bob-short", go(w, p, m, b, false, 80n * U)); lands("CUT0.dust-long-1", go(w, p, m, d, true, 1n)); lands("CUT0.eve-long", go(w, p, m, e, true, 5n * U));
  cut(m, p); const x = w.M(m); check("CUT1.long-side-cut", x.status === 0 && x.oiLong < x.rawBasisLong, `${fx(x.oiLong)} contracts for ${fx(x.rawBasisLong)} units; status ${x.status}`);
  lands("CUT2.sync-keeps-units", sync(w, p, a)); equal("CUT2b", w.rec(p, a)!.mag, 60n * U);
  lands("CUT3.partial-on-cut-side", go(w, p, m, a, false, 7n * U)); check("CUT3b.record-equals-units", w.rec(p, a)!.mag === w.units(a.pfl, m), `${w.rec(p, a)!.mag} / ${w.units(a.pfl, m)}`);
  lands("CUT4.close-on-cut-side", closeAll(w, p, m, a)); flat("CUT4", p, m, a);
  lands("CUT5.bob-close-other-side", closeAll(w, p, m, b)); flat("CUT5", p, m, b); lands("CUT6.eve-close", closeAll(w, p, m, e)); flat("CUT6", p, m, e);
  refused("CUT7.worthless-unit-has-no-trade", closeAll(w, p, m, d), E.badParams); const r = await clientExit(w, p, d); check("CUT7b.steps", r.steps === "refresh+clear+syncRec", r.steps); lands("CUT8.client-clears-it", r); flat("CUT8", p, m, d);
  const s = sumsMatch(w, p, [a, b, d, e]); check("CUT.sums", s === null, s ?? ""); books("CUT", w);
});

await section("WIPE", async () => { // a side is wiped out: nobody can open until the worthless units are cleared, and anybody can clear them
  const m = w.market(), p = w.pool(m, 50_000n * U, D), a = user(107n * U), l = user(1000n * U), z = user(1000n * U), k = { ...p }; w.fundPot(m, "buffer", 1000n * U);
  lands("WO0.short-that-will-break", go(w, p, m, a, false, 20n * U)); lands("WO0b.long-against-the-pool", go(w, p, m, l, true, 20n * U)); equal("WO0c.pool-is-flat", w.units(p.lpPortfolio, m), 0n);
  w.price(m, 112n * U); lands("WO1.the-short-is-liquidated", w.liquidate(a.pfl)); const x = w.M(m); check("WO1b.longs-are-worth-nothing", x.oiLong === 0n && x.rawBasisLong > 0n && wipedOut(x).long && !wipedOut(x).short, `contracts ${x.oiLong}, units ${x.rawBasisLong}`);
  { const r = go(w, p, m, z, true, U); check("WO2.no-open-long", !r.ok && r.err.includes("ArithmeticOverflow"), r.ok ? "LANDED" : r.err.slice(0, 120)); const t = go(w, p, m, z, false, U); check("WO2b.no-open-short-either", !t.ok, t.ok ? "LANDED" : `${t.code ?? t.err.slice(0, 120)}`); }
  refused("WO3.no-withdrawal-with-the-record", lpWithdraw(w, p, U), E.recordsOpen); const cap = w.eq(l.pfl);
  lands("WO4.a-stranger-clears", w.send(await clearWorthless(w.conn, k, l.pfl))); flat("WO4", p, m, l); check("WO4b.no-money-lost", w.eq(l.pfl) >= cap, `${cap} -> ${w.eq(l.pfl)}`);
  lands("WO5.open-again", go(w, p, m, z, true, U)); lands("WO5b.close", closeAll(w, p, m, z)); refused("WO6.the-broke-holder's-record-still-locks", lpWithdraw(w, p, U), E.recordsOpen); lands("WO6b.anybody-syncs-it", sync(w, p, a)); lands("WO6c.withdraw-again", lpWithdraw(w, p, U)); books("WIPE", w);
});

await section("WD", async () => { // wind-down and stale prices
  const m = w.market({ maxStaleness: 40n }), p = w.pool(m, 10_000n * U, D), a = user(1000n * U), b = user(1000n * U), c = user(1000n * U), x = user(1000n * U), y = user(1000n * U);
  lands("WD0.alice-long", go(w, p, m, a, true, 10n * U)); lands("WD0.bob-short", go(w, p, m, b, false, 6n * U)); lands("WD0.p2p", w.p2p(m, x, y, 5n * U)); w.wait(60n);
  { const r = await clientExit(w, p, b); check("ST1.steps", r.steps === "windDown+refresh+clear+syncRec" || r.steps === "trade", r.steps); }
  void c; equal("ST2.status", w.M(m).status, 1);
  { const r = await clientExit(w, p, a); check("WD1.steps", r.steps === "refresh+clear+syncRec", r.steps); lands("WD1.alice-leaves", r); flat("WD1", p, m, a); flat("WD0.bob", p, m, b); }
  // Core lets positions close and change hands in a wind-down; the pool takes an uncovered close only while that shrinks its own exposure
  { const before = w.units(p.lpPortfolio, m); lands("WD2.uncovered-close-that-shrinks-the-pool", go(w, p, m, x, false, 5n * U)); const after = w.units(p.lpPortfolio, m), abs = (v: bigint) => (v < 0n ? -v : v); check("WD2b.shrank", abs(after) < abs(before), `${before} -> ${after}`); refused("WD2c.uncovered-close-that-grows-it", go(w, p, m, y, true, 5n * U), E.lpCapacity); }
  lands("WD3.lp-clears", w.send([w.refreshIx(p.lpPortfolio), ...(w.leg(p.lpPortfolio, m) ? [core.clearDeadLeg(w.core, { market: m.key, portfolio: p.lpPortfolio })] : [])])); lands("WD4.lp-withdraws-in-winddown", lpWithdraw(w, p, 5000n * U));
  { const m2 = w.market({ maxStaleness: 40n }), p2 = w.pool(m2, 10_000n * U, D), h = user(1000n * U); lands("ST3.open", go(w, p2, m2, h, true, 10n * U)); w.wait(60n); refused("ST4.no-open-on-a-stale-price", go(w, p2, m2, h, true, U), 106 as number);
    const r = await clientExit(w, p2, h); equal("ST5.steps", r.steps, "trade"); lands("ST5.stale-close-against-the-pool", r); flat("ST5", p2, m2, h); equal("ST5b.still-active", w.M(m2).status, 0); }
  { const m3 = w.market({ maxStaleness: 40n }), p3 = w.pool(m3, 10_000n * U, D), h = user(1000n * U), o = user(1000n * U); lands("ST6.open", go(w, p3, m3, h, true, 10n * U)); lands("ST6b.other", go(w, p3, m3, o, false, 10n * U)); w.wait(60n);
    const t = closeAll(w, p3, m3, h); check("ST7.flat-pool-cannot-take-over-on-a-stale-price", !t.ok, `${t.code}`); const part = await buildExit(w.conn, { ...p3, holderPortfolio: h.pfl, holderOwner: h.key }, U).then((x) => x.steps.map((y) => y.op).join("+"), (e) => String(e.message)); check("ST7b.a-part-never-ends-the-market", /too old/.test(part), part); const r = await clientExit(w, p3, h); equal("ST8.steps", r.steps, "windDown+refresh+clear+syncRec"); lands("ST8.stale-leave", r); flat("ST8", p3, m3, h); }
  books("WD", w);
});

await section("OLD", async () => { // an old price: a trade only where the program and Core take one, else the wind-down; every holder leaves
  const w = new World(), user = (m: bigint) => w.user(m); // its own world: one pool's money is written down by hand
  const steps = (p: Pool, u: User, q?: bigint) => buildExit(w.conn, { ...p, holderPortfolio: u.pfl, holderOwner: u.key }, q).then((x) => ({ ...w.send(x.ixs, [u.kp], u.kp), steps: x.steps.map((y) => y.op).join("+") }), (e) => ({ ok: false, code: null, err: "", logs: [], steps: String(e.message) }) as any);
  const P2 = "windDown+refresh+clear", ALL = `${P2}+syncRec`;
  for (const long of [true, false]) { const id = `OLD.${long ? "long" : "short"}`, p2p = (m: Mkt, u: User, o: User, q: bigint) => (long ? w.p2p(m, u, o, q) : w.p2p(m, o, u, q));
    /** the pool holds `lp` contracts against `long` holders (below 0: on their side), then `f`, then 60 slots without a price */
    const at = (lp: bigint, f: (m: Mkt, p: Pool, h: User) => void, o: { terms?: Partial<core.MarketTerms>; dials?: Partial<rc.Dials> } = {}) => { const m = w.market({ maxStaleness: 40n, ...o.terms }), p = w.pool(m, 10_000n * U, { ...D, ...o.dials }), h = user(2000n * U);
      if (lp) lands(`${id}.pool`, go(w, p, m, user(5000n * U), lp > 0n ? long : !long, lp > 0n ? lp : -lp)); f(m, p, h); w.wait(60n); return { m, p, h }; };
    const out = async (name: string, x: { m: Mkt; p: Pool; h: User }, want: string) => { const r = await steps(x.p, x.h); equal(`${id}.${name}.steps`, r.steps, want); lands(`${id}.${name}`, r); equal(`${id}.${name}.flat`, w.units(x.h.pfl, x.m), 0n); };
    await out("no-record-pool-could-close", at(20n * U, (m, _, h) => lands(`${id}.p2p`, p2p(m, h, user(2000n * U), 5n * U))), P2); // CORE-03
    const mixed = () => at(20n * U, (m, p, h) => { lands(`${id}.recorded`, go(w, p, m, h, long, 4n * U)); lands(`${id}.and-p2p`, p2p(m, h, user(2000n * U), 3n * U)); });
    { const x = mixed(), r = await steps(x.p, x.h); equal(`${id}.record-covers-a-part.steps`, r.steps, "trade"); lands(`${id}.record-covers-a-part`, r); equal(`${id}.record-covers-a-part.left`, w.units(x.h.pfl, x.m), long ? 3n * U : -3n * U); equal(`${id}.record-covers-a-part.the-market-stays`, w.M(x.m).status, 0); await out("record-covers-a-part.then-the-rest", x, ALL); }
    { const x = mixed(), r = await steps(x.p, x.h, 5n * U); equal(`${id}.a-part-above-the-record.steps`, r.steps, "trade"); lands(`${id}.a-part-above-the-record`, r); equal(`${id}.a-part-above-the-record.left`, w.units(x.h.pfl, x.m), long ? 3n * U : -3n * U); const t = await steps(x.p, x.h, 1n * U); check(`${id}.a-part-that-no-record-covers`, /too old/.test(t.steps), t.steps); equal(`${id}.the-market-stays`, w.M(x.m).status, 0); await out("then-the-rest", x, ALL); }
    const own = (q: bigint) => (m: Mkt, p: Pool, h: User) => void lands(`${id}.own`, go(w, p, m, h, long, q));
    await out("covered-pool-can-close", at(0n, own(5n * U)), "trade"); { const x = at(-3n * U, own(5n * U)), r = await steps(x.p, x.h); equal(`${id}.covered-pool-too-small.steps`, r.steps, "trade"); lands(`${id}.covered-pool-too-small`, r); equal(`${id}.covered-pool-too-small.left`, w.units(x.h.pfl, x.m), long ? 3n * U : -3n * U); equal(`${id}.covered-pool-too-small.the-market-stays`, w.M(x.m).status, 0); await out("covered-pool-too-small.then-the-rest", x, ALL); } await out("covered-pool-on-the-same-side", at(-9n * U, own(5n * U)), ALL);
    { // the pool owes more than it has free: Core refuses it any order (107)
      const x = at(0n, (m, p, h) => { own(5n * U)(m, p, h); const d = w.data(p.lpPortfolio); d.writeBigUInt64LE(U, core.PflOff.capital); w.put(p.lpPortfolio, w.core, d); w.price(m, long ? 112n * U : 88n * U); });
      check(`${id}.pool-is-broke`, rc.freshState(w.M(x.m), w.P(x.p.lpPortfolio), x.m.key).debt > 0n); await out("covered-pool-broke", x, ALL); }
    { // no fee and no spread does not help: without a record the pool wants the price check, which an old mark does not pass
      const x = at(20n * U, (m, _, h) => lands(`${id}.p2p`, p2p(m, h, user(2000n * U), 5n * U)), { terms: { tradeFeeBps: 0n }, dials: { spreadBps: 0n } }), r = await steps(x.p, x.h, 2n * U); check(`${id}.free-pool-part`, /too old/.test(r.steps), r.steps); await out("free-pool-whole", x, P2); }
  }
});

await section("LQ", () => { // takeover of a covered holder: the rest stays covered, a stale record is conservative
  const m = w.market(), p = w.pool(m, 100_000n * U, D), c = user(107n * U), d = user(300n * U), t = user(50_000n * U);
  lands("LQ0.carol", go(w, p, m, c, true, 20n * U)); lands("LQ0.dave", go(w, p, m, d, true, 10n * U)); w.price(m, 97n * U);
  const over = (u: User, q: bigint) => { const ms = core.passedMarkets([w.P(u.pfl), w.P(t.pfl)], [{ market: m.key, marketId: m.id }]).map((k) => k.market); return w.send([w.refreshIx(u.pfl), core.takeover(w.core, { dex: w.dex, loserPortfolio: u.pfl, takerPortfolio: t.pfl, taker: t.key, markets: ms, market: m.key, contracts: q })], [t.kp]); };
  lands("LQ1.takeover-of-a-part", over(c, 3n * U)); const left = w.units(c.pfl, m); check("LQ1b.record-above-units", left > 0n && left < 20n * U && w.rec(p, c)!.mag === 20n * U, `units ${fx(left)}`);
  lands("LQ2.carol-closes-the-rest", closeAll(w, p, m, c)); flat("LQ2", p, m, c); refused("LQ3.healthy-is-left-alone", over(d, U), 116); const s = sumsMatch(w, p, [c, d]); check("LQ.sums", s === null, s ?? ""); books("LQ", w);
});

/** the pool filled to its own lock by an outsider, then the price moves against it */
function window(id: string, long: boolean, movePct: bigint, o: { fund?: boolean; pad?: bigint } = {}) {
  const m = w.market(o.fund ? { fundingCfg: core.fundingCfg(1000n) } : {}), p = w.pool(m, 3000n * U, { ...D, lambdaBps: 100_000n, utilMaxBps: 0n, padBps: o.pad ?? 2000n }), al = user(1000n * U), bo = user(1000n * U), out = user(1_000_000n * U);
  // holders `long`; the outsider pushes the pool to the same side as the holders (their exits must be taken over)
  lands(`${id}.alice`, go(w, p, m, al, long, 2n * U)); lands(`${id}.bob`, go(w, p, m, bo, long, 2n * U));
  let step = 64n * U, got = 0n; while (step >= U / 16n) { if (go(w, p, m, out, !long, step).ok) got += step; else step /= 2n; }
  const s = state(w, p, m); check(`${id}.at-the-lock`, got > 0n && s.lp.ok && go(w, p, m, out, !long, U).code === E.lpLock, `outsider ${fx(got)}, LP ${fx(s.lp.eff)}, needs ${s.lp.req} of ${s.lp.eq}`);
  const dir = long ? -1n : 1n, x0 = w.M(m), k0 = long ? x0.kLong : x0.kShort, goalK = (100n * U * movePct * 10_000n) / 1000n;
  for (let i = 0; i < 4000; i++) { const x = w.M(m), k = long ? x.kLong : x.kShort; if (k0 - k >= goalK) break; w.wait(o.fund ? 1500n : 2n); const st = (x.markPrice * x.maxMoveBps) / (o.fund ? 50_000n : 10_000n);
    const r = w.tickR(m, x.markPrice + dir * st, o.fund && !long ? 1 : 0, o.fund ? st * 10_000n : 0n); if (!r.ok) throw new Error(`${id}: price ${r.code} ${r.err}`); }
  return { m, p, al, bo, out, moved: k0 - (long ? w.M(m).kLong : w.M(m).kShort) };
}
await section("WIN", async () => {
  for (const long of [true, false]) { const id = `WIN${long ? "L" : "S"}`;
    { const { m, p, al, bo } = window(`${id}19`, long, 190n); lands(`${id}19.alice-leaves`, closeAll(w, p, m, al)); flat(`${id}19.alice`, p, m, al); lands(`${id}19.bob-leaves`, closeAll(w, p, m, bo)); flat(`${id}19.bob`, p, m, bo); }
    { const { m, p, al, bo } = window(`${id}F`, long, 190n, { fund: true }); lands(`${id}F.alice-leaves-after-funding`, closeAll(w, p, m, al)); lands(`${id}F.bob-leaves-after-funding`, closeAll(w, p, m, bo)); }
    { const { m, p, al } = window(`${id}30`, long, 300n); const r = closeAll(w, p, m, al); check(`${id}30.outside-the-window`, r.ok || r.code === 107 || r.code === 108, r.ok ? "landed" : `refused ${r.code} (documented)`);
      if (!r.ok) { const f = await exitWithSplitFallback({ build: (q) => buildExit(w.conn, { ...p, holderPortfolio: al.pfl, holderOwner: al.key }, q), send: async (ixs) => { const s = w.send(ixs, [al.kp], al.kp); return { landed: s.ok, code: s.code }; }, legQty: async () => { const u = w.units(al.pfl, m); return u < 0n ? -u : u; } });
        check(`${id}30.fallback-ends-cleanly`, f.stop !== "other", `${f.stop}, left ${fx(f.remaining)}, ${f.steps.length} tries`); w.deposit(p.lpPortfolio, 3000n * U); if (!f.flat) lands(`${id}30.lands-after-a-deposit`, closeAll(w, p, m, al)); } } }
  books("WIN", w);
});
report();
