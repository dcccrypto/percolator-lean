/**
 * orders-server/pays.ts against the real programs: may a seat open so much? Random pools (tokens and Pyth), positions, marks and orders, most of them within an atom or a hundredth of the edge that pays.ts finds. Whatever the program
 * refuses for money (107, 108, 1025) pays.ts has to refuse with the same number, and nothing else. What the program refuses for another reason says nothing about it and is counted apart.
 * SEED (1), RUNS (12), STEPS (140).
 */
// @ts-ignore a directory chosen by run.sh
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";
import * as ord from "../../client/orders.js";
import { dear, holding, short, type PoolNow } from "../../orders-server/pays.js";

const SEED = Number(process.env.SEED ?? 1), RUNS = Number(process.env.RUNS ?? 12), STEPS = Number(process.env.STEPS ?? 140); let seed = BigInt(SEED); const rnd = (n: number) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number((seed >> 33n) % BigInt(n)); }, pick = <T>(x: T[]): T => x[rnd(x.length)];
/** contracts of the pool, long above 0, rounded down */ const holds = (w: PoolNow) => { const l = w.lp.legs.find((x) => x.side !== 0); if (!l) return 0n; const n = l.side === 1 ? ord.contractsOf(l.rawBasis, w.market.oiLong, w.market.rawBasisLong) : ord.contractsOf(l.rawBasis, w.market.oiShort, w.market.rawBasisShort); return l.side === 1 ? n : -n; };
const MONEY = [107, 108, 1025], WORST = 1049, seen = new Map<string, number>(), wrong: string[] = [], add = (k: string) => seen.set(k, (seen.get(k) ?? 0) + 1); let edge = 0;
for (let r = 0; r < RUNS; r++) {
  const W: any = new OrderWorld(), user = rnd(3) > 0, money = BigInt(pick([3_000, 20_000, 400_000])) * U, dials = pick([{}, {}, { utilMaxBps: 300n, kinkBps: 3_000n }, { lLaunch: 200n }]), cap = BigInt(pick([1_000_000, 5_000_000, 50_000_000])) * U, p = user ? W.user(money, {}, dials, 100n * U, cap) : W.pyth(money, {}, dials), at = p.l.market.publicKey, seats: any[] = [];
  const now = (limit: bigint): PoolNow => ({ cfg: Buffer.from(W.data(p.rcfg)), at, market: core.parseMarket(W.data(at)), lp: core.parsePortfolio(W.data(p.lp)), slot: W.slot, cap: user && cap < limit ? cap : limit });
  for (let i = 0; i < STEPS; i++) {
    if (seats.length < 6 || rnd(12) === 0) seats.push(W.sit(p, BigInt(pick([1, 7, 60, 900, 9_000])) * U + BigInt(rnd(1_000_000)))); const s = pick(seats.slice(-8)), what = rnd(10);
    if (what === 0) { const m = W.markOf(p), to = (m * BigInt(9_930 + rnd(140))) / 10_000n; W.wait(1); if (user) W.all(p.src.key, to); else W.post(p.src, to); W.send(W.priceIxs(p.l)); continue; }
    if (what === 1) { const f = core.parsePortfolio(W.data(s.pfl)); if (f.capital > 10n) W.takeOut(s, f.capital / BigInt(2 + rnd(5))); continue; }
    if (what === 2) { W.exit(s, W.markOf(p)); continue; }
    /* a seat without spare money goes under its margin and is closed straight in Core (Op 12), past the controller */
    if (what === 3 && user && rnd(4) === 0) { const legOf = (x: any) => core.parsePortfolio(W.data(x.pfl)).legs.find((y) => y.side !== 0), t = seats.filter(legOf)[0]; if (!t) continue; const long = legOf(t)!.side === 1;
      for (let a = core.parsePortfolio(W.data(t.pfl)).capital; a > 0n; a /= 2n) while (W.takeOut(t, a).ok); for (let k = 0; k < 60; k++) { const m = W.markOf(p); W.step(p, long ? (m * 97n) / 100n : (m * 103n) / 100n, 9); if (W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: t.pfl, markets: [at] })).ok) { add("closed in Core"); break; } } continue; }
    const mark = W.markOf(p), buys = rnd(2) === 0, limit = pick([100_000_000n * U, 40_000n * U, 1_000_000n * U]), w = now(limit), f = core.parsePortfolio(W.data(s.pfl)), px = [mark + (mark * BigInt(rnd(150) - 75)) / 10_000n]; px.push(px[0] + (px[0] * BigInt(rnd(20))) / 10_000n);
    const poor = (q: bigint) => short({ buys, qty: q }, px, f, w)?.who === "seat"; let hi = 1n; while (hi < 1n << 40n && !poor(hi)) hi *= 2n; let lo = hi / 2n; while (hi - lo > 1n) { const q = (lo + hi) / 2n; if (poor(q)) hi = q; else lo = q; } // the largest that pays, if the market has room for more
    const held = f.legs.find((l) => l.side !== 0), near = hi < 1n << 40n && rnd(5) > 0, qty = near ? pick([lo, hi, lo > 1n ? lo - 1n : lo, (lo * 99n) / 100n + 1n, (lo * 101n) / 100n + 1n]) : (BigInt(1 + rnd(1_000_000)) * (held?.rawBasis ?? U)) / 400_000n + 1n; if (near) edge++;
    /* the price with the pool's fee, found by asking `dear`; every third order has it as its worst price, or one unit less room than that */ const past = (x: bigint) => dear({ buys, qty, worst: x }, px, f, w); let a = mark / 4n, b = mark * 4n; while (b - a > 1n) { const x = (a + b) / 2n; if (past(x) === buys) a = x; else b = x; } const full = buys ? b : a, how = past(buys ? 1n : mark * 100n) ? rnd(6) : 5, worst = how === 0 ? full : how === 1 ? (buys ? full - 1n : full + 1n) : undefined;
    const said = short({ buys, qty }, px, f, w), tooDear = worst !== undefined && past(worst), did = W.fast(s, { buys, qty, ...(worst !== undefined && { worst }) }, { px, cap: limit }), code = did.ok ? 0 : did.code, name = `${user ? "token" : "pyth"} run ${r} step ${i}: ${buys ? "buy" : "sell"} ${qty} of ${f.capital} + ${f.totalLockedMm}, holds ${held ? `${held.sideName} ${held.rawBasis}` : "nothing"}`;
    /* the room of a seat (`slack`) is asked of its money after the refresh, when a gain or loss is booked */ if (held) { const y = core.simulateRefresh(f, new Map([[at.toBase58(), w.market]]), w.slot); let of: bigint | undefined; short({ buys, qty }, px, f, w, (z) => { of ??= z.capital; return 0n; }); if (y.ok && of !== undefined) { if (y.portfolio.capital !== f.capital) add("room after a refresh"); if (of !== y.portfolio.capital) wrong.push(`${name}: the room is asked of ${of}, after the refresh it is ${y.portfolio.capital}`); } }
    const smaller = held && (held.side === 1) !== buys && qty <= holding(f, w) * (held.side === 1 ? 1n : -1n); if (code !== 0 && MONEY.includes(code as number) && (smaller || qty === 0n)) { add("a part of a position of a broke seat"); continue; } if (tooDear && MONEY.includes(code as number)) { add("no money and past the worst price"); continue; }
    if (tooDear !== (code === WORST) && (code === 0 || code === WORST || MONEY.includes(code as number))) wrong.push(`${name}, worst ${worst}: the program ${code}, pays.ts ${tooDear ? "past it" : "not past it"}`); if (code === WORST && tooDear) { add("1049 (worst)"); continue; } if (how === 0) add(`at the worst price ${code === 0 ? "fills" : "other"}`);
    if (code !== 0 && !MONEY.includes(code as number)) { add(`other ${code}`); continue; } add(`${code === 0 ? "fills" : code}${said ? ` (${said.who})` : ""}`);
    if ((code === 0) !== (said === undefined) || (said && said.code !== code)) wrong.push(`${name}: the program ${code}, pays.ts ${said ? `${said.code} ${said.who}` : "pays"}`);
  }
}
/* Two fixed scenes, each both ways. Every order is tried without effect (a simulation), at the exact worst price that pays.ts gives and one unit past it, in sizes from the seat's edge up to where the pool's money sets the fee. */
const big = 100_000_000n * U, start = () => { const W: any = new OrderWorld(), money = 50_000n * U, p = W.user(money, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U, big); W.donate(24, p.l.market.publicKey, money / 10n); W.all(p.src.key, 100n * U); W.must(W.priceIxs(p.l)); return { W, p, at: p.l.market.publicKey }; };
const take = (W: any, p: any, buys: boolean, qty: bigint) => { const s = W.sit(p, 100_000n * U), r = W.fast(s, { buys, qty }, { px: W.markOf(p) }); if (!r.ok) throw new Error(`open ${r.code}`); return s; };
const goTo = (W: any, p: any, to: bigint) => { for (let i = 0; i < 900 && W.markOf(p) !== to; i++) { W.wait(9); W.all(p.src.key, to); W.send(W.priceIxs(p.l)); } };
const nowOf = (W: any, p: any, at: any): PoolNow => ({ cfg: Buffer.from(W.data(p.rcfg)), at, market: core.parseMarket(W.data(at)), lp: core.parsePortfolio(W.data(p.lp)), slot: W.slot, cap: big });
const dry = (W: any, f: () => any) => { const v = W.svm; W.svm = new Proxy(v, { get: (t: any, k) => { const x = t[k === "sendTransaction" ? "simulateTransaction" : k]; return typeof x === "function" ? x.bind(t) : x; } }); try { return f(); } finally { W.svm = v; } };
const tries = (scene: string, W: any, p: any, at: any, s: any) => { const w = nowOf(W, p, at), mark = w.market.markPrice, px = [mark, mark], f = core.parsePortfolio(W.data(s.pfl)); for (const buys of [true, false]) {
  const poor = (q: bigint) => !!short({ buys, qty: q }, px, f, w); let hi = 1n; while (hi < 1n << 40n && !poor(hi)) hi *= 2n; let lo = hi / 2n; while (hi - lo > 1n) { const q = (lo + hi) / 2n; if (poor(q)) hi = q; else lo = q; }
  for (const qty of [lo, hi, ...[1n, 20n, 45n, 60n, 75n, 90n, 105n, 120n, 150n, 200n].map((x) => x * U)]) { const past = (x: bigint) => dear({ buys, qty, worst: x }, px, f, w); let a = mark / 4n, z = mark * 4n; while (z - a > 1n) { const x = (a + z) / 2n; if (past(x) === buys) a = x; else z = x; } const full = buys ? z : a;
    for (const worst of [full, buys ? full - 1n : full + 1n]) { const said = short({ buys, qty }, px, f, w), d = dry(W, () => W.fast(s, { buys, qty, worst }, { px: mark, cap: big })), code = d.ok ? 0 : d.code; add(`${scene}: ${code}`); if (code === 0 && (buys ? full > (mark * 1_002n) / 1_000n : full < (mark * 998n) / 1_000n)) add(`${scene}: fills with a crowd fee`);
      if (code !== 0 && code !== WORST && !MONEY.includes(code)) continue; const none = !past(buys ? 1n : mark * 100n); /* it only makes the position smaller: no fee, no exact price */ if (none) { add(`${scene}: only smaller`); continue; }
      if (worst === full ? (code === 0) !== !said || (said && said.code !== code) : code !== WORST && !(said && said.code === code)) wrong.push(`${scene}, ${buys ? "buy" : "sell"} ${qty} at worst ${worst} (exact ${full}): the program ${code}, pays.ts ${said ? `${said.code} ${said.who}` : "pays"}`); } } } };
let cuts = 0; for (const buys of [true, false]) {
  /* a gain that waits: the only trader has lost, nobody has booked it, and turns round or takes more. The pool's gain is paid out of that loss in the same transaction, so it counts for how much fits */
  { const { W, p, at } = start(), s = take(W, p, buys, 40n * U); goTo(W, p, buys ? 60n * U : 140n * U); tries("a gain waits", W, p, at, s); }
  /* a cut, as closed-cuts.ts makes it: the price goes a trader's way, the gain is taken out, the price comes back until the seat owes more than it has, and Core closes it past the controller. The next order reckons with the loss on what the pool held before */
  const { W, p, at } = start(), one = take(W, p, buys, 40n * U); goTo(W, p, buys ? 140n * U : 60n * U); take(W, p, buys, 4n * U); W.settle();
  for (let m = W.money(one.pfl) as bigint, k = 0; k < 200; k++) { if (W.takeOut(one, m).ok) break; m = (m * 97n) / 100n; }
  for (let i = 0, gone = false; i < 400 && !gone; i++) { W.wait(6); W.all(p.src.key, buys ? (W.markOf(p) * 98n) / 100n : (W.markOf(p) * 102n) / 100n); W.send(W.priceIxs(p.l)); gone = W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: one.pfl, markets: [at] })).ok; }
  const w = nowOf(W, p, at); if (holds(w) !== 0n && ord.needsLook(w.cfg, { maxMoveBps: w.market.maxMoveBps, mark: w.market.markPrice, slot: w.slot, equity: rc.freshEq(w.market, w.lp, at), position: holds(w) })) cuts++; for (const money of [3_000n, 1_000_000n]) tries("after a cut", W, p, at, W.sit(p, money * U));
}
{ const c = (k: string) => seen.get(k) ?? 0; for (const x of ["a gain waits", "after a cut"]) check(`PAYS.${x.replaceAll(" ", "-")}`, (x !== "after a cut" || cuts === 2) && c(`${x}: 0`) >= 8 && c(`${x}: ${WORST}`) >= 8 && c(`${x}: fills with a crowd fee`) >= 4, `${cuts} cuts, ${JSON.stringify([...seen].filter(([k]) => k.startsWith(x)))}`); }
console.log([...seen].sort().map(([k, n]) => `${k}: ${n}`).join(", "), `| ${edge} at the edge`); wrong.slice(0, 12).forEach((x) => console.log(`  ${x}`));
const n = (k: string) => seen.get(k) ?? 0; check("PAYS.as-the-program", wrong.length === 0, `${wrong.length} differ`); check("PAYS.enough-of-each", n("fills") > 100 && n("107 (seat)") + n("108 (seat)") > 20 && n("1025 (seat)") > 50 && n("1049 (worst)") > 50 && n("room after a refresh") > 50 && n("at the worst price fills") > 20, JSON.stringify([...seen])); finish("orders-pays");
