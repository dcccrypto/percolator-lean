/**
 * orders-server/pays.ts against the real programs: may a seat open so much? Random pools (tokens and Pyth), positions, marks and orders, most of them within an atom or a hundredth of the edge that pays.ts finds. Whatever the program
 * refuses for money (107, 108, 1025) pays.ts has to refuse with the same number, and nothing else. What the program refuses for another reason says nothing about it and is counted apart.
 * SEED (1), RUNS (12), STEPS (140).
 */
// @ts-ignore a directory chosen by run.sh
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
import { short, type PoolNow } from "../../orders-server/pays.js";

const SEED = Number(process.env.SEED ?? 1), RUNS = Number(process.env.RUNS ?? 12), STEPS = Number(process.env.STEPS ?? 140); let seed = BigInt(SEED); const rnd = (n: number) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number((seed >> 33n) % BigInt(n)); }, pick = <T>(x: T[]): T => x[rnd(x.length)];
const MONEY = [107, 108, 1025], seen = new Map<string, number>(), wrong: string[] = [], add = (k: string) => seen.set(k, (seen.get(k) ?? 0) + 1); let edge = 0;
for (let r = 0; r < RUNS; r++) {
  const W: any = new OrderWorld(), user = rnd(3) > 0, money = BigInt(pick([3_000, 20_000, 400_000])) * U, dials = pick([{}, {}, { utilMaxBps: 300n, kinkBps: 3_000n }, { lLaunch: 200n }]), cap = BigInt(pick([1_000_000, 5_000_000, 50_000_000])) * U, p = user ? W.user(money, {}, dials, 100n * U, cap) : W.pyth(money, {}, dials), at = p.l.market.publicKey, seats: any[] = [];
  const now = (limit: bigint): PoolNow => ({ cfg: Buffer.from(W.data(p.rcfg)), at, market: core.parseMarket(W.data(at)), lp: core.parsePortfolio(W.data(p.lp)), slot: W.slot, cap: user && cap < limit ? cap : limit });
  for (let i = 0; i < STEPS; i++) {
    if (seats.length < 6 || rnd(12) === 0) seats.push(W.sit(p, BigInt(pick([1, 7, 60, 900, 9_000])) * U + BigInt(rnd(1_000_000)))); const s = pick(seats.slice(-8)), what = rnd(10);
    if (what === 0) { const m = W.markOf(p), to = (m * BigInt(9_930 + rnd(140))) / 10_000n; W.wait(1); if (user) W.all(p.src.key, to); else W.post(p.src, to); W.send(W.priceIxs(p.l)); continue; }
    if (what === 1) { const f = core.parsePortfolio(W.data(s.pfl)); if (f.capital > 10n) W.takeOut(s, f.capital / BigInt(2 + rnd(5))); continue; }
    if (what === 2) { W.exit(s, W.markOf(p)); continue; }
    const mark = W.markOf(p), buys = rnd(2) === 0, limit = pick([100_000_000n * U, 40_000n * U, 1_000_000n * U]), w = now(limit), f = core.parsePortfolio(W.data(s.pfl)), px = [mark + (mark * BigInt(rnd(150) - 75)) / 10_000n]; px.push(px[0] + (px[0] * BigInt(rnd(20))) / 10_000n);
    const poor = (q: bigint) => short({ buys, qty: q }, px, f, w)?.who === "seat"; let hi = 1n; while (hi < 1n << 40n && !poor(hi)) hi *= 2n; let lo = hi / 2n; while (hi - lo > 1n) { const q = (lo + hi) / 2n; if (poor(q)) hi = q; else lo = q; } // the largest that pays, if the market has room for more
    const held = f.legs.find((l) => l.side !== 0), near = hi < 1n << 40n && rnd(5) > 0, qty = near ? pick([lo, hi, lo > 1n ? lo - 1n : lo, (lo * 99n) / 100n + 1n, (lo * 101n) / 100n + 1n]) : (BigInt(1 + rnd(1_000_000)) * (held?.rawBasis ?? U)) / 400_000n + 1n; if (near) edge++;
    const said = short({ buys, qty }, px, f, w), did = W.fast(s, { buys, qty }, { px, cap: limit }), code = did.ok ? 0 : did.code, name = `${user ? "token" : "pyth"} run ${r} step ${i}: ${buys ? "buy" : "sell"} ${qty} of ${f.capital} + ${f.totalLockedMm}, holds ${held ? `${held.sideName} ${held.rawBasis}` : "nothing"}`;
    if (code !== 0 && !MONEY.includes(code as number)) { add(`other ${code}`); continue; } add(`${code === 0 ? "fills" : code}${said ? ` (${said.who})` : ""}`);
    if ((code === 0) !== (said === undefined) || (said && said.code !== code)) wrong.push(`${name}: the program ${code}, pays.ts ${said ? `${said.code} ${said.who}` : "pays"}`);
  }
}
console.log([...seen].sort().map(([k, n]) => `${k}: ${n}`).join(", "), `| ${edge} at the edge`); wrong.slice(0, 12).forEach((x) => console.log(`  ${x}`));
const n = (k: string) => seen.get(k) ?? 0; check("PAYS.as-the-program", wrong.length === 0, `${wrong.length} differ`); check("PAYS.enough-of-each", n("fills") > 100 && n("107 (seat)") + n("108 (seat)") > 20 && n("1025 (seat)") > 50, JSON.stringify([...seen])); finish("orders-pays");
