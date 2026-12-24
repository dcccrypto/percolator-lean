/**
 * Random life of one pool. After every step: the vault holds what the records say; the cfg's sums are the sums of the records; a record
 * is never on the wrong side of what `SyncRec` would make of it. After every landed fill: W did not grow past N. And the promise: while
 * the LP lock holds, every holder whose position came from the pool can close all of it (tried without effect, in one order).
 * Env: SEED (default 1), RUNS (default 6), STEPS (default 160).
 */
import { World, U, check, report, type User } from "./world.js";
import { E, fx, go, closeAll, order, sync, crank, lpWithdraw, state, sumsMatch, section, rc, core } from "./risk-kit.js";

let seed = BigInt(process.env.SEED ?? 1); const rnd = (n: number) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number((seed >> 33n) % BigInt(n)); };
const RUNS = Number(process.env.RUNS ?? 6), STEPS = Number(process.env.STEPS ?? 160);
await section("FUZZ", () => {
  let fills = 0, covered = 0, outside = 0, refusedN = 0, cuts = 0, liqs = 0; const codes: Record<string, number> = {}, bad: string[] = [];
  for (let run = 0; run < RUNS; run++) {
    const w = new World(), m = w.market({ tradeFeeBps: BigInt([0, 10][rnd(2)]), minMm: BigInt([1, 1_000_000][rnd(2)]), fundingCfg: rnd(2) ? core.fundingCfg(1000n) : 0n }), side = w.market();
    const p = w.pool(m, BigInt(2_000 + rnd(30_000)) * U, { utilMaxBps: 100n, lLaunch: 2000n, lev: [2000n, 2000n, 2000n], lambdaBps: BigInt([5_000, 10_000, 50_000][rnd(3)]) }); if (rnd(2)) w.fundPot(m, "buffer", BigInt(rnd(3000) + 1) * U);
    const us: User[] = Array.from({ length: 5 }, () => w.user(BigInt(50 + rnd(3000)) * U)); if (rnd(2)) w.p2p(side, us[0], us[1], U);
    const q = () => { const k = rnd(10); return k === 0 ? 1n : k === 1 ? BigInt(rnd(50) + 1) : k < 6 ? BigInt(rnd(5_000_000) + 1) : BigInt(rnd(60) + 1) * U; };
    for (let i = 0; i < STEPS && bad.length < 5; i++) {
      const u = us[rnd(5)], k = rnd(100), before = state(w, p, m), log = `run ${run} step ${i} op ${k}`; let r = null as ReturnType<typeof go> | null;
      if (k < 40) { r = go(w, p, m, u, rnd(2) === 0, q()); if (r.ok) { fills++; const a = state(w, p, m); if (a.W > before.W && a.W > a.N) bad.push(`${log}: W ${before.W} -> ${a.W} past N ${a.N}`); } }
      else if (k < 50) { if (w.units(u.pfl, m) !== 0n) r = closeAll(w, p, m, u); }
      else if (k < 60) { const v = us[rnd(5)]; if (v !== u) r = w.p2p(m, u, v, q()); }
      else if (k < 80) { const x = w.M(m); if (x.status === 0) { const st = (x.markPrice * BigInt(rnd(100))) / 10_000n; w.wait(BigInt(rnd(200) + 1)); for (let j = 0; j < 1 + rnd(8); j++) { w.wait(1n); w.tickR(m, w.M(m).markPrice + (rnd(2) ? st : -st), rnd(2) as 0 | 1, 0n); } w.tickR(side); } }
      else if (k < 84) r = w.refresh(u.pfl); else if (k < 87) r = w.refresh(p.lpPortfolio); else if (k < 91) { r = w.liquidate(us[rnd(5)].pfl); if (r.ok) liqs++; }
      else if (k < 94) r = sync(w, p, u); else if (k < 96) r = crank(w, p); else if (k < 98) r = lpWithdraw(w, p, BigInt(rnd(5000) + 1) * U); else w.deposit(rnd(2) ? p.lpPortfolio : u.pfl, BigInt(rnd(500) + 1) * U);
      if (r && !r.ok) { refusedN++; const c = String(r.code ?? r.err.slice(0, 60)); codes[c] = (codes[c] ?? 0) + 1; if (r.code === null) bad.push(`${log}: machine error ${r.err.slice(0, 200)}`); }
      const e = w.conserved() ?? sumsMatch(w, p, us); if (e) bad.push(`${log}: ${e}`);
      const s = state(w, p, m); if (s.x.oiLong < s.x.rawBasisLong || s.x.oiShort < s.x.rawBasisShort) cuts++; if (s.x.status !== 0) break;
      for (const h of us) { const n = w.units(h.pfl, m), rec = w.rec(p, h); if (n === 0n || !rec || rec.isLong !== n > 0n || rec.mag < (n < 0n ? -n : n)) continue;
        const worth = rc.closeCap(n < 0n ? -n : n, n > 0n ? s.x.oiLong : s.x.oiShort, n > 0n ? s.x.rawBasisLong : s.x.rawBasisShort); if (worth === 0n) continue;
        const own = w.dry([w.refreshIx(h.pfl)]); if (!own.ok) continue; // broke: Core closes that one
        const t = w.dry(order(w, p, m, h, n < 0n, rc.U64_MAX, { reduceOnly: true }), [h.kp], h.kp); if (t.ok) covered++; else if (s.lp.ok) bad.push(`${log}: holder of ${fx(n)} cannot close (${t.code ?? t.err.slice(0, 80)}); LP ${fx(s.lp.eff)} ${s.lp.long ? "long" : "short"}, needs ${s.lp.req} of ${s.lp.eq}`); else { outside++; if (t.code !== 107 && t.code !== 108) bad.push(`${log}: outside the window, but ${t.code ?? t.err.slice(0, 80)}`); } }
    }
    if (bad.length) break;
  }
  check("FUZZ.invariants", bad.length === 0, bad.length ? bad.join("\n     ") : `${RUNS} runs, ${fills} fills, ${refusedN} refusals ${JSON.stringify(codes)}, ${liqs} liquidations, ${cuts} steps on a cut side`); check("FUZZ.covered-closes", covered > 50, `${covered} full closes tried and possible, ${outside} refused outside the risk window`); void E;
});
report();
