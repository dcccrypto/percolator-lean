/**
 * docs/pool-orders.md, "What goes on while the mark waits". One person holds the winning side and thin seats on the pool's own side. The pool is at its stop and the mark waits. Then they have
 * op 22 close the thin seats: the pool takes those contracts over, so it holds more on the side that loses. Does the person gain by it, or the pool lose more? The same run with and without.
 */
// @ts-ignore
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
const f = (x: number) => x.toFixed(2); let bad = 0, runs = 0, most = 0, gain = -1e9, worse = 0;
const ONLY = process.env.ONLY; const stops = new Map<string, number>(); // where the pool comes to its stop, found with a thin side that has plenty of money
const run = (up: boolean, thin: number, margin: number, ahead: number, during: boolean, late: number): any => {
  const key = `${up} ${thin}`; if (margin < 9 && !stops.has(key)) { const m = run(up, thin, 9, 0.12, false, 0); stops.set(key, m ? m.m : 0); }
  if (stops.get(key) === 0) return null; // a short wins at most what it is worth: with too much on the other side the pool never comes to its stop
  const W: any = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, { lLaunch: 300n }, 100n * U, 100_000_000n * U), feed = p.src.key; W.donate(24, p.l.market.publicKey, 5_000n * U); W.all(feed, 100n * U); W.must(W.priceIxs(p.l));
  const big = 95, stopAt = stops.get(key) ?? 100, money = Math.max(thin * 100 * 0.36, up ? thin * ((stopAt - 100) + margin * stopAt) : thin * ((100 - stopAt) + margin * stopAt)), sit = (q: number, m: number, buys: boolean) => { const s: Seat = W.sit(p, BigInt(Math.round(m * 1e6))), r = W.fast(s, { buys, qty: BigInt(q) * U }, { px: 100n * U }); if (!r.ok) throw new Error(`open ${r.code}`); return s; };
  const win = sit(big, 100_000, up), los = sit(thin, money + thin, !up);
  const all = [win, los]; W.settle(); const pool0 = Number(W.money(p.lp)), own0 = 100_000 + money + thin, crank = () => W.send(W.priceIxs(p.l)), mark = () => Number(W.markOf(p)) / 1e6;
  let px = 100, still = 0; for (let i = 0; i < 3000 && still < 3; i++) { W.wait(9); px = up ? Math.min(px * 1.006, mark() * 1.05) : Math.max(px * 0.994, mark() * 0.95); W.all(feed, BigInt(Math.round(px * 1e6))); const m = mark(); crank(); still = mark() === m && W.book(p).closeWinners ? still + 1 : 0; }
  if (still < 3) return null; const m = mark(); if (!W.send(W.refreshOf(los.pfl)).ok) return null; /* broke already */ const equity = Number(W.money(los.pfl)) / 1e6, go = () => { px = up ? m * (1 + ahead) : m * (1 - ahead); W.wait(9); W.all(feed, BigInt(Math.round(px * 1e6))); crank(); }; go();
  let took = false; if (during) { const s = W.size(p, los); W.under(p, [los]); took = W.size(p, los) !== s; } for (let i = 0; i * 9 < late; i++) go();
  for (let r = 0; r < 60; r++) { for (const s of all) if (W.size(p, s) !== 0n) W.closeWinner(s); for (const s of all) if (W.seatOf(s).forced) W.settleAsk(s); { const rest = all.filter((s) => W.size(p, s) !== 0n); if (rest.length) W.under(p, rest); } go(); }
  for (const s of all) { const q = W.size(p, s); if (q !== 0n) W.fast(s, { buys: q < 0n, qty: 2n ** 64n - 1n, ro: true }, { px: BigInt(Math.round(px * 1e6)) }); } W.settle(); if (!W.conserved()) throw new Error("money");
  return { m, took, share: equity / (thin * m), lost: (1 - Number(W.money(p.lp)) / pool0) * 100, own: all.reduce((a, s) => a + (W.send(W.refreshOf(s.pfl)).ok || !W.held(s.pfl).length ? Number(W.money(s.pfl)) / 1e6 : 0), 0) - own0 };
};
for (const up of [true, false]) for (const thin of up ? [5, 20, 40] : [2, 5, 10]) for (const margin of [0.05, 0.09, 0.115]) for (const ahead of [0.12, 1.0]) for (const late of [0, 300]) {
  if ((!up && ahead >= 1) || (ONLY && ONLY !== (up ? "up" : "down"))) continue; const a = run(up, thin, margin, ahead, true, late), b = run(up, thin, margin, ahead, false, late); if (!a || !b || !a.took) continue; runs++; most = Math.max(most, a.lost); gain = Math.max(gain, a.own - b.own); worse = Math.max(worse, a.lost - b.lost); if (a.lost > 17.5) bad++;
  if (process.env.VERBOSE || a.lost > b.lost + 0.05 || a.lost > 17.5) console.log(`${up ? "long" : "short"} 95 and ${thin} thin at ${f(a.share * 100)} %, mark ${f(a.m)}, price ${ahead * 100} % on, winners closed ${late} later: op 22 in the wait: the pool lost ${f(a.lost)} %, the person made ${f(a.own)}; without: ${f(b.lost)} %, ${f(b.own)}`); }
console.log(`closed-takeover: ${runs} pairs, with op 22 in the wait the pool lost at most ${f(most)} %, at most ${f(worse)} points more than without; the person gained at most ${f(gain)} by it`); if (bad || !runs) process.exit(1);
