/**
 * docs/closed-dex.md, 2j. One long and one short, the token runs away and the mark stays behind it all the way (AHEAD %), so op 23 closes only what is above the whole of the pool's money. The short has the margin to live until the
 * price is about DIE times what it was. The keeper sends ops 23, 21, 16 and 22 at every (LATE+1)th step of 9 slots. Who pays when the short gets thin? DIES, LATES, SEATS (shorts), AHEAD (100: the mark follows): lists.
 */
// @ts-ignore
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
const list = (k: string, d: string) => (process.env[k] ?? d).split(",").map(Number), f = (x: bigint) => (Number(x) / 1e6).toFixed(2), abs = (x: bigint) => (x < 0n ? -x : x), E0 = 50_000n * U, P0 = 100n * U;
let worst = 0;
for (const AHEAD of list("AHEAD", "108")) for (const SEATS of list("SEATS", "1")) for (const LATE of list("LATES", "0,3")) for (const DIE of list("DIES", "3,6,12,25,50")) {
  const W: any = new OrderWorld(), p: GPool = W.user(E0, {}, {}, P0, 100_000_000n * U), m = p.l.market.publicKey; W.donate(24, m, E0 / 10n);
  const q0 = ((E0 * 195n) / 1000n) * U / P0, sit = (buys: boolean, money: bigint, n: number) => { const s = W.sit(p, money); let q = q0 / BigInt(n), r: any; for (let i = 0; i < 20; i++) { r = W.fast(s, { buys, qty: q }, { px: P0 }); if (r.ok) break; q = (q * 98n) / 100n; } if (!r.ok) throw new Error(`open ${r.code}`); return s; };
  const long: Seat = sit(true, E0, 1), shorts: Seat[] = Array.from({ length: SEATS }, () => sit(false, (q0 * P0 * BigInt(Math.round((DIE - 1) * 100))) / U / 100n / BigInt(SEATS), SEATS)), all = [long, ...shorts], size = (s: any): bigint => W.size(p, s), mark = (): bigint => W.markOf(p), pool = (): bigint => W.money(p.lp), buf = (): bigint => core.parseMarket(W.data(m)).buffer;
  W.settle(); const start = pool(), buf0 = buf(), put = all.reduce((a, s) => a + W.money(s.pfl), 0n); let turn = 0, n23 = 0, n21 = 0, low = start, gone = "", held = 0, side = 0;
  for (let k = 0; k < 9000 && mark() < P0 * BigInt(DIE * 3) && (shorts.some((s) => size(s) !== 0n) || W.size(p, { pfl: p.lp }) !== 0n); k++) {
    W.wait(9); const px = (mark() * BigInt(AHEAD)) / 100n; W.posts(p.src.key, [0, 1, 2].map((i) => (i === turn % 3 ? px : null))); turn++; W.send(W.priceIxs(p.l)); if (k % (LATE + 1)) continue;
    for (const s of shorts) if (W.over(p) > 0n && size(s) !== 0n && size(long) !== 0n) { const was = size(s); if (W.two(p, long, s).ok && size(s) !== was) n23++; }
    if (size(long) !== 0n && W.size(p, { pfl: p.lp }) < 0n && W.closeWinner(long).ok) n21++; if (W.seatOf(long).asked) W.settleAsk(long); W.under(p, all);
    const lp = Number((abs(W.size(p, { pfl: p.lp })) * mark()) / U) / Number(pool()); if (lp > held) held = lp; const sv = Number((shorts.reduce((a, s) => a + abs(size(s)), 0n) * mark()) / U) / Number(pool()); if (sv > side) side = sv;
    if (!gone && shorts.every((s) => size(s) === 0n)) gone = `x${(Number(mark()) / 1e8).toFixed(1)}`; if (pool() < low) low = pool();
  }
  W.settle(); const mk = core.parseMarket(W.data(m)), paid = Number(buf0 - buf()) / 1e6, lost = (1 - Number(pool()) / Number(start)) * 100; worst = Math.max(worst, paid);
  console.log(`FAR ahead ${AHEAD} shorts ${SEATS} late ${LATE * 9} die x${DIE}: shorts gone at ${gone || "never"}, a side at most ${side.toFixed(2)} times the pool's money, the pool held ${held.toFixed(2)}; pool lost ${lost.toFixed(1)} % (lowest ${((1 - Number(low) / Number(start)) * 100).toFixed(1)}); buffer paid ${paid.toFixed(2)}; the two got ${f(all.reduce((a, s) => a + W.money(s.pfl), 0n) - put)}; op 23 ${n23} op 21 ${n21}; market ${mk.status}; conserved ${W.conserved()}`);
}
console.log(`closed-far: the buffer paid at most ${worst.toFixed(2)}`);
