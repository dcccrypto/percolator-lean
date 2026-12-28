/**
 * Between the take and the fill everybody does what they like, at random: the trader (money, keys, wishes, orders, the seat), five accomplices (trades both ways, money), anybody (Cranks at moving prices, the pool's own closes).
 * One sentence: what becomes of the order is a function of what the chain wrote down at the take and of the price alone (`takenPrice`), as long as it lands in its time. And the room that is kept is always the sum of the orders that wait.
 * Env: SEED, RUNS. LIE=1: the price of the fill is asked from the mark of now, as before; the search must notice.
 */
import { LookWorld, MAX, U, fillPx, ord, tk, Keypair, type Seat, type Sent } from "./look-kit.js";
// @ts-ignore a directory chosen by run.sh
import { check, finish } from "@litesvm/world.js";
import * as core from "../../core2/index.js";

const SEED = Number(process.env.SEED ?? 1), RUNS = Number(process.env.RUNS ?? 12), LIE = Number(process.env.LIE ?? 0), P0 = 100n * U; let z = (SEED * 2654435761) >>> 0;
const rnd = () => { z = (z + 0x6d2b79f5) >>> 0; let t = z; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const pick = <T>(x: T[]) => x[Math.floor(rnd() * x.length)], some = (n: bigint) => 1n + (n * BigInt(Math.floor(rnd() * 10_000))) / 10_000n, n: Record<string, number> = {}, did = (k: string, r?: Sent | { ok: boolean } | null) => { const w = r === undefined || r === null ? k : `${k}${r.ok ? "" : "-refused"}`; n[w] = (n[w] ?? 0) + 1; };
const quiet = (f: () => any): any => { try { return f(); } catch (e: any) { return { ok: false, code: String(e?.message ?? e).slice(0, 80), logs: [] }; } };
let orders = 0, bad = 0, sums = 0, max = 0; const why: string[] = [];

for (let run = 0; run < RUNS; run++) {
  const W = new LookWorld(), p = W.user(pick([10_000n, 100_000n]) * U, {}, {}, P0, 100_000_000n * U), rich = Array.from({ length: 6 }, () => W.sit(p, 20_000n * U)); let px = P0; /** the token runs one way in two runs of three, so that the pool closes winners (op 21) and thin seats (op 22) */ const drift = pick([0, 160, -160]); const all: Seat[] = [...rich];
  const room = () => { const v: [bigint, bigint] = [0n, 0n]; for (const s of all) { const t = W.get(s.seat) && W.waits(s); if (t) v[t.buys ? 0 : 1] += t.held; } const h = W.held_(p); sums++; if (h[0] !== v[0] || h[1] !== v[1]) { bad++; why.push(`run ${run}: kept ${h}, wait ${v}`); } };
  const order = (s: Seat): any => { const has = W.size(p, s), k = rnd(), buys = has !== 0n && k < 0.4 ? has < 0n : rnd() < 0.5, m = W.markOf(p), slack = BigInt(Math.floor(rnd() * 400)); return { buys, qty: k < 0.25 && has !== 0n ? MAX : some((400n * U * U) / m), ro: k < 0.25 && has !== 0n, worst: rnd() < 0.5 ? (buys ? 1_000_000n * U : 1n) : buys ? (m * (10_000n + slack)) / 10_000n : (m * (10_000n - slack)) / 10_000n }; };
  const act = (mine: Seat[]) => { const s = pick(all.filter((x) => W.get(x.seat))), k = rnd();
    if (k < 0.2) { px = (px * BigInt(9_800 + Math.floor(rnd() * 420) + drift)) / 10_000n; did("crank", quiet(() => W.crankTo(p, px, 1, pick([0, 1, 1, 4])))); }
    else if (k < 0.32) { const c = core.parsePortfolio(W.data(s.pfl)).capital; did("money-out", c ? quiet(() => W.takeOut(s, rnd() < 0.5 ? c : some(c - 1n))) : null); }
    else if (k < 0.42) did("key", quiet(() => W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place: 0, key: rnd() < 0.5 ? s.key.publicKey : (s.key = Keypair.generate()).publicKey, keyEnd: MAX }), [s.kp])));
    else if (k < 0.5) did("wish", quiet(() => W.ask(s))); else if (k < 0.54) did("drop", quiet(() => W.drop(s))); else if (k < 0.58) did("settle", quiet(() => W.settleAsk(s)));
    else if (k < 0.63) did("pool-closes", quiet(() => W.closeWinner(s))); else if (k < 0.68) did("under", quiet(() => W.under(p, [s])));
    else if (k < 0.72) did("end", quiet(() => W.endTaken(s))); else if (k < 0.75) { const r = quiet(() => W.leave(s)); did("leave", r); if (r.ok) all.splice(all.indexOf(s), 1); }
    else if (k < 0.8) { const x = W.sit(p, some(3_000n * U)); all.push(x); did("sit"); } else { const free = all.filter((x) => W.get(x.seat) && !mine.includes(x)); if (free.length) { const x = pick(free); did(rnd() < 0.5 ? "take-beside" : "take-beside", quiet(() => W.take(x, order(x)))); } } room(); };
  for (let i = 0; i < 10; i++) {
    const s = pick(all.filter((x) => W.get(x.seat) && !W.waits(x))); if (!s) { W.wait(tk.TAKE_LIFE + 1n); W.crankTo(p, px); for (const x of all) quiet(() => W.endTaken(x)); room(); continue; }
    if (rnd() < 0.5) px = W.markOf(p); const r = quiet(() => W.take(s, order(s))); did(r.ok ? "take" : `take-refused-${r.code}`); room(); if (!r.ok) { W.wait(1); if (rnd() < 0.4) W.crankTo(p, px, 1, 2); continue; }
    const t = W.waits(s)!, pub = [px, (px * BigInt(10_000 + Math.floor(rnd() * 30))) / 10_000n], before = W.size(p, s); W.wait(1); for (let j = Math.floor(rnd() * 8); j; j--) act([s]);
    if (!W.get(s.seat)) { bad++; why.push(`run ${run}: the seat went away`); continue; } if (W.slot > t.slot + 60n) continue; if (rnd() < 0.3) W.wait(Math.floor(rnd() * Number(t.slot + 60n - W.slot)));
    const now = W.size(p, s), gone = now !== before; if (LIE === 1) t.mark = W.markOf(p); const want = tk.takenPrice(t, pub), l = quiet(() => W.fillTaken(s, pub)), at = fillPx(l); orders++; max = Math.max(max, Number(l.cu ?? 0)); did(want === null ? "price-ends-it" : "price-fills-it");
    // the pool may close a position in between (ops 21 to 23, 16): an order that only closes then has less to do. That is the pool's doing at the pool's price
    if (gone) { did("position-closed-in-between"); if (!l.ok) { did(`position-closed-in-between-refused-${l.code}`); W.wait(tk.TAKE_LIFE + 1n); quiet(() => W.endTaken(s)); W.crankTo(p, px); } room(); continue; }
    if (!l.ok || at !== want) { bad++; if (why.length < 12) why.push(`run ${run} order ${i}: ${l.ok ? "ok" : l.code} at ${at}, wanted ${want}; mark then ${t.mark}, now ${W.markOf(p)}, price ${pub}, ${W.slot - t.slot} slots, ${JSON.stringify(t, (_, v) => (typeof v === "bigint" ? `${v}` : v))}`); if (!l.ok) { W.wait(tk.TAKE_LIFE + 1n); quiet(() => W.endTaken(s)); W.crankTo(p, px); } } room(); }
}
console.log("NUM", JSON.stringify(n)); why.forEach((x) => console.log("WHY", x)); console.log(`NUM ${orders} orders filled or ended by their price, room compared ${sums} times, dearest fill ${max} CU`);
check(LIE ? "FUZZ.the-lie-is-noticed" : "FUZZ.the-take-and-the-price-alone", LIE ? bad > 0 : bad === 0, `${bad} of ${orders}`); check("FUZZ.not-blind", orders >= RUNS * 3 && (n["price-fills-it"] ?? 0) > orders / 5, `${orders}`); finish("look-fuzz");
