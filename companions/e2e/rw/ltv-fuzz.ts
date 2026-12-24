/**
 * Random life of one vault with its pool. After every step: the vault holds what the records say; C = S (one claim atom per share), as in the
 * proved model; the creator's and the traders' money leaves only as the rules allow. Every landed payout is compared with the model to the atom,
 * every refused one with a reason the model gives.
 * Env: SEED (default 1), RUNS (default 4), STEPS (default 150).
 */
import { World, U, check, report, type User } from "./world.js";
import { fx, go, closeAll, sync, sumsMatch, section, core } from "./risk-kit.js";
import { Ltv, LE, ltv } from "./ltv-kit.js";

let seed = BigInt(process.env.SEED ?? 1); const rnd = (n: number) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number((seed >> 33n) % BigInt(n)); };
const RUNS = Number(process.env.RUNS ?? 4), STEPS = Number(process.env.STEPS ?? 150), bad: string[] = [], n = { senior: 0, junior: 0, take: 0, exec: 0, fills: 0, locked: 0, impaired: 0, liqs: 0, open: 0 }, codes: Record<string, number> = {};
await section("LTVFUZZ", () => {
  for (let run = 0; run < RUNS && !bad.length; run++) {
    const w = new World(), L = new Ltv(w), v = L.vault({ dials: { utilMaxBps: 100n, lLaunch: 2000n, lev: [2000n, 2000n, 2000n], lambdaBps: BigInt([10_000, 50_000][rnd(2)]) }, floorBps: BigInt([1000, 2000, 5000][rnd(3)]), minJunior: BigInt([1, 500_000_000][rnd(2)]) }, BigInt(600 + rnd(5000)) * U), { m, p } = v;
    const us: User[] = Array.from({ length: 3 }, () => w.user(BigInt(200 + rnd(3000)) * U)); if (rnd(2)) w.fundPot(m, "buffer", BigInt(rnd(3000) + 1) * U);
    const amt = (max: bigint) => { const k = rnd(6); return k === 0 ? 1n : k === 1 ? max : k === 2 ? max + 1n : max > 0n ? 1n + (max * BigInt(rnd(1000))) / 1000n : BigInt(rnd(1000) + 1); };
    for (let i = 0; i < STEPS && !bad.length; i++) {
      const k = rnd(100), log = `run ${run} step ${i} op ${k}`, say = (x: string) => bad.push(`${log}: ${x}`); let r = null as ReturnType<typeof go> | null;
      w.refresh(p.lpPortfolio); const c0 = L.C(v), V0 = L.V(v), t0 = w.tokens(v.tok), cf = w.cfg(p), open = w.P(p.lpPortfolio).totalIm > 0n, st = w.M(m).status, rec = cf.rcLong + cf.rcShort > 0n && st !== 2; /* the vault's lock ends only with a final market */ if (open) n.open++;
      const count = (x: NonNullable<typeof r>, allowed: number[]) => { if (x.ok) return; const c = x.code ?? 0; codes[c] = (codes[c] ?? 0) + 1; if (!allowed.includes(c)) say(`refused with ${x.code ?? x.err.slice(0, 160)}, model allows ${allowed}`); };
      if (k < 12) { const a = amt(3000n * U); r = L.senior(v, a); count(r, [LE.juniorCover, LE.impaired, LE.genesis, LE.zeroShares, 106]); if (r.ok) { n.senior++; if (L.V(v) !== V0 + a || L.C(v).seniorClaim !== c0.seniorClaim + a) say("senior deposit booked wrongly"); if (V0 < c0.seniorClaim) say("deposit while impaired"); if (L.V(v) - L.C(v).seniorClaim < ltv.floorReq(ltv.liveClaim(L.C(v).seniorClaim, L.C(v).shares), c0.floorBps)) say("floor broken by a deposit"); } }
      else if (k < 18) { const a = amt(2000n * U); r = L.junior(v, a); count(r, [LE.minJunior]); if (r.ok) { n.junior++; if (L.V(v) !== V0 + a) say("junior deposit"); } else if (c0.juniorNet + a >= c0.minJunior) /* the rule counts deposits less withdrawals, not today's value */ say(`junior deposit of ${a} refused with ${r.code ?? r.err.slice(0,200)}: V ${V0}, C ${c0.seniorClaim}, least ${c0.minJunior}, wallet ${t0}`); }
      else if (k < 34) { const f = L.free(v), a = amt(f || U); r = L.take(v, a); count(r, [LE.juniorCover, LE.minJunior, LE.rcRecordsOpen, LE.staleHold, 106, 1029]);
        if (r.ok) { n.take++; if (rec) say("taken while records are open"); if (w.tokens(v.tok) - t0 !== a || L.V(v) !== V0 - a) say("junior payout"); const all = a === ltv.juniorVal(V0, c0.seniorClaim); if (a > f && !all) say(`took ${a} of ${f}`); }
        else { if (rec) { n.locked++; if (r.code !== LE.rcRecordsOpen) say(`locked, but ${r.code}`); } else if (a <= f && !open && a > 0n) say(`flat pool, ${a} of ${f} free, but ${r.code}`); } }
      else if (k < 42) { const h = w.has(v.holder.publicKey) ? L.H(v) : null; if (h && h.shares > 0n && h.reqShares === 0n) { r = L.request(v, amt(h.shares)); count(r, [LE.noShares, LE.zeroShares]); } }
      else if (k < 54) { const h = w.has(v.holder.publicKey) ? L.H(v) : null; if (h && h.reqShares > 0n) { if (rnd(3)) { w.wait(150n); w.tickR(m); w.refresh(p.lpPortfolio); } const V1 = L.V(v), now = ltv.payoutOf(h.reqShares, V1, c0.seniorClaim, c0.shares), want = now < h.reqValue ? now : h.reqValue; r = L.exec(v); count(r, [LE.cooldown, LE.rcRecordsOpen, LE.staleHold, LE.zeroShares, 107, 1029, 122]);
        if (r.ok) { n.exec++; if (rec) say("paid while records are open"); if (w.tokens(v.tok) - t0 !== want) say(`paid ${w.tokens(v.tok) - t0}, model ${want}`); if (V1 < c0.seniorClaim) n.impaired++; } } }
      else if (k < 72) { r = go(w, p, m, us[rnd(3)], rnd(2) === 0, BigInt(rnd(40) + 1) * U); if (r.ok) n.fills++; }
      else if (k < 84) for (const u of rnd(3) ? us : [us[rnd(3)]]) { if (w.units(u.pfl, m)) closeAll(w, p, m, u); sync(w, p, u); }
      else if (st === 0) { const up = rnd(2) === 0, x = 1 + rnd(50); for (let j = 0; j < x; j++) { w.wait(2n); const y = w.M(m), d = (y.markPrice * BigInt(rnd(41))) / 10_000n; w.tickR(m, up ? y.markPrice + d : y.markPrice - d); } for (const u of us) if (w.P(u.pfl).legs.length && w.liquidate(u.pfl).ok) n.liqs++; }
      if (rnd(8) === 0) for (const q of [...us.map((y) => y.pfl), p.lpPortfolio]) if (w.leg(q, m)) w.send([w.refreshIx(q), core.clearDeadLeg(w.core, { market: m.key, portfolio: q })]);
      const c1 = L.C(v); if (c1.seniorClaim !== c1.shares) say(`C ${c1.seniorClaim}, S ${c1.shares}`); const e = w.conserved() ?? sumsMatch(w, p, us); if (e) say(e);
    }
    for (const u of us) { const x = w.units(u.pfl, m); if (x) closeAll(w, p, m, u); }
  }
  check("LTVFUZZ.model", bad.length === 0, bad.length ? bad.join("\n     ") : `${RUNS} runs: ${JSON.stringify(n)}, refusals ${JSON.stringify(codes)}`); check("LTVFUZZ.reaches-what-it-is-for", n.take > 5 && n.exec > 2 && n.locked > 5 && n.fills > 20, `takes ${n.take}, redeems ${n.exec}, locked ${n.locked}, fills ${n.fills}`); void fx;
});
report();
