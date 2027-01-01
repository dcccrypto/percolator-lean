/**
 * Random life of one pool on a Pyth market, against a second model of the open gate, written from the rule and not from the program:
 *   - FeedCheck lands exactly when the source has a sure and young price and the mark is no further from it than the band;
 *   - an order that gives the pool new contracts lands only with a check of the same slot, unused, and no price in between;
 *   - a close of what was opened here is never refused by the gate (1033, 1034), whatever the source does;
 *   - every other fill is at the public price or worse for the trader (the fill price is read from the program's log).
 * Env: SEED (1), RUNS (8), STEPS (220).
 */
// @ts-ignore a directory chosen by run.sh
import { GateWorld, MAX, type GPool } from "@litesvm/gateworld.js";
// @ts-ignore
import { check, finish, U, type Owner } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

let seed = BigInt(process.env.SEED ?? 1); const rnd = (n: number) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number((seed >> 33n) % BigInt(n)); };
const RUNS = Number(process.env.RUNS ?? 8), STEPS = Number(process.env.STEPS ?? 220), pick = <T>(x: T[]): T => x[rnd(x.length)];
const fillOf = (logs: string[]) => { for (const l of [...logs].reverse()) { const x = /^Program log: (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+)/.exec(l); if (x && BigInt(x[1]) === 152n) return { qty: BigInt(x[2]), px: BigInt(x[3]), buys: BigInt(x[5]) === 1n }; } return null; };

let checks = 0, checksNo = 0, opens = 0, shut = 0, closes = 0, closesShut = 0, uncovered = 0, spoilt = 0; const bad: string[] = [], codes: Record<string, number> = {};
for (let run = 0; run < RUNS && bad.length < 5; run++) {
  const spread = BigInt(pick([20, 20, 25, 30, 60])), W = new GateWorld(), p: GPool = W.pool_(BigInt(5000 + rnd(40_000)) * U, {}, { spreadBps: spread }), m = W.mkt(p), relay = p.l.oracleCfg.publicKey, us: Owner[] = Array.from({ length: 5 }, () => W.owner(BigInt(500 + rnd(20_000)) * U));
  // what the model knows: the last post, the switch, and the check that nobody has used yet (its slot, and how often the mark was priced before it)
  let src = { px: 100n * U, conf: 0n, time: W.ts as bigint, sure: true }, halted = false, priced = 0, open: { slot: bigint; priced: number } | null = null, truth = 100n * U;
  const near = (mark: bigint) => { const band = Number(spread < 30n ? spread : 30n), away = src.px > mark ? src.px - mark : mark - src.px; return away * 10_000n <= mark * BigInt(band); }; // no rounding: the same for whole numbers of atoms
  const good = () => !halted && src.sure && src.px > 0n && src.conf * 10_000n <= src.px * 200n && W.ts - src.time <= 40n && src.time - W.ts <= 30n && near(W.mark(p));
  const crank = () => { const before = W.of(m, "lastOracleSlot"), s = W.crank(p); if (W.of(m, "lastOracleSlot") !== before) priced++; return s; };
  const doCheck = (log: string) => { const want = good(), s = W.send(W.checkIx(p)); if (s.ok !== want) bad.push(`${log}: check ${s.ok ? "landed" : `refused ${s.code}`}, the model says ${want}; mark ${W.mark(p)}, source ${src.px}, age ${W.ts - src.time}, conf ${src.conf}, halted ${halted}, spread ${spread}`); if (s.ok) { checks++; open = { slot: W.slot, priced }; } else checksNo++; };
  W.post(p.src, 100n * U);
  for (let i = 0; i < STEPS && bad.length < 5; i++) {
    const k = rnd(100), log = `seed ${process.env.SEED ?? 1} run ${run} step ${i} op ${k}`;
    if (k < 30) { // time, and mostly a new price: small moves, sometimes a jump; sometimes unsure, late, early, or not fully verified
      W.wait(1 + rnd(k < 4 ? 160 : 6)); const j = rnd(30), bps = j === 0 ? rnd(1000) : j < 6 ? rnd(60) : rnd(12); truth = rnd(2) ? truth + (truth * BigInt(bps)) / 10_000n : truth - (truth * BigInt(bps)) / 10_000n; if (truth < 20n * U || truth > 500n * U) truth = 100n * U;
      if (rnd(6)) { const late = BigInt(pick([0, 0, 0, 0, 0, 0, 0, 2, 5, 38, 39, 40, 41, 61, -10, -30])), conf = (truth * BigInt(pick([0, 4, 4, 4, 4, 4, 4, 4, 4, 199, 200, 201]))) / 10_000n, sure = rnd(40) !== 0; src = { px: truth, conf, time: W.ts - late, sure }; W.post(p.src, truth, { conf, ts: W.ts - late, full: sure }); }
    } else if (k < 50) { for (let j = 1 + rnd(20); j > 0; j--) { crank(); if (j > 1) W.wait(1 + rnd(2)); } }
    else if (k < 52 || (halted && k < 60)) { halted = !halted; W.must(W.haltIx(relay, halted, W.owner_.publicKey), [W.owner_]); }
    else if (k < 55) { const a = pick(us), b = pick(us); if (a !== b) W.send(W.tradeIx(m, a, b, BigInt(1 + rnd(5)) * U), [a.kp, b.kp]); }
    else if (k < 57) { if (W.send(rc.crank(W.rc, { cfg: p.rcfg, market: m, lpPortfolio: p.lp })).ok) open = null; }
    else if (k < 58) { for (const x of [p.lp, ...us.map((u) => u.pfl)]) { const h = W.held(x); if (h.length) W.send(core.refreshPortfolio(W.core, { dex: W.dex, portfolio: x, markets: h.map((y: any) => y.market) })); } }
    else {
      const u = pick(us), at = W.size(p, u), ro = rnd(5) < 2 && at !== 0n, buys = ro ? at < 0n : rnd(2) === 0, qty = ro && rnd(2) ? MAX : BigInt(1 + rnd(8)) * U / BigInt(pick([1, 1, 4])), n = at < 0n ? -at : at, away = buys === at < 0n && at !== 0n;
      const rk = rc.deriveTakerRec(W.rc, p.rcfg, u.pfl)[0], r = W.get(rk) ? rc.parseTakerRec(W.data(rk)) : null, goes = ro && qty > n ? n : qty;
      // closing: against the position, no more than it, and all of what goes was opened here
      const covered = away && goes <= n && !!r && r.mag > 0n && r.isLong === at > 0n && (r.mag >= n || goes <= r.mag);
      const how = rnd(10); if (how < 6) doCheck(log); else if (how === 6) { doCheck(log); crank(); } else if (how === 7) { doCheck(log); W.wait(1); }
      const has = open !== null && open.slot === W.slot && open.priced === priced, was = good(), mark = W.mark(p), s = W.send(W.orderIx(p, u, buys, qty, ro), [u.kp]);
      if (open && !has) spoilt++; if (!s.ok) codes[String(s.code)] = (codes[String(s.code)] ?? 0) + 1;
      if (s.ok) {
        open = null; const x = fillOf(s.logs); if (!x || x.buys !== buys || x.qty !== goes) { bad.push(`${log}: no fill in the log`); continue; }
        if (covered) { closes++; if (!was) closesShut++; if (x.px !== mark) bad.push(`${log}: a covered close at ${x.px}, mark ${mark}`); }
        else { if (away && goes <= n) uncovered++; else opens++; if (!has) bad.push(`${log}: LANDED without a check of this slot and mark`); if (buys ? x.px < src.px : x.px > src.px) bad.push(`${log}: the pool ${buys ? "sold" : "bought"} at ${x.px}, the source says ${src.px}`); }
      } else if (s.code === rc.RERR.feedGate || s.code === rc.RERR.feedProof) { shut++; if (covered) bad.push(`${log}: a covered close refused by the gate, ${s.code}`); if (has) bad.push(`${log}: refused by the gate with a good check`); }
    }
    if (i % 20 === 0 && !W.conserved()) bad.push(`${log}: money`);
  }
}
check("GATEFUZZ.the-program-does-what-the-rule-says", bad.length === 0, bad.length ? bad.join("\n     ") : `${RUNS} runs of ${STEPS}: checks ${checks} landed, ${checksNo} refused; ${opens} openings, ${uncovered} uncovered reductions, ${closes} covered closes (${closesShut} of them with the gate shut), ${shut} orders refused by the gate, ${spoilt} checks spoilt; other refusals ${JSON.stringify(codes)}`);
check("GATEFUZZ.reaches-what-it-is-for", RUNS < 8 || (checks > 100 && checksNo > 100 && opens > 50 && closes > 30 && closesShut > 10 && shut > 50 && spoilt > 10 && uncovered > 0), `${checks} ${checksNo} ${opens} ${closes} ${closesShut} ${shut} ${spoilt} ${uncovered}`);
if (!bad.length) console.log(`NUM seed ${process.env.SEED ?? 1}, ${RUNS} runs of ${STEPS} steps: checks ${checks} landed, ${checksNo} refused; ${opens} openings, ${uncovered} uncovered reductions, ${closes} covered closes, ${closesShut} of them with the gate shut; ${shut} orders refused by the gate, ${spoilt} checks spoilt`);
finish("opengate-fuzz");
