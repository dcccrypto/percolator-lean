/**
 * docs/closed-dex.md, 2b. One person fills both sides, the price goes up to 2.5 times, the whole winning side leaves (the pool now holds the
 * other side of the losing seats), then the price falls to a twentieth. LATES: how many slots late the keeper is. SEATS: seats on each side.
 */
// @ts-ignore
import { OrderWorld, MAX, type GPool } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
const f = (x: bigint) => (Number(x) / 1e6).toFixed(2), list = (k: string, d: string) => (process.env[k] ?? d).split(",").map(Number);
let worst = 0;
for (const late of list("LATES", "0,27")) for (const n of list("SEATS", "1,5")) {
  const W: any = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, {}, 100n * U); W.donate(24, p.l.market.publicKey, 5_000n * U);
  const side = (buys: boolean) => Array.from({ length: n }, () => {
    const s = W.sit(p, 200_000n * U), r = W.fast(s, { buys, qty: (98n * U) / BigInt(n) }, { px: 100n * U });
    if (!r.ok) throw new Error(`open ${r.code}`);
    return s;
  });
  const longs = side(true), shorts = side(false), all = [...longs, ...shorts]; W.settle();
  const start = W.money(p.lp), put = all.reduce((a, s) => a + W.money(s.pfl), 0n);
  const keeper = () => {
    if (W.over(p) > 0n) for (const l of longs) for (const s of shorts) if (W.size(p, l) > 0n && W.size(p, s) < 0n) W.two(p, l, s);
    for (let i = 0; i < all.length; i += 8) W.under(p, all.slice(i, i + 8));
    for (const s of all) if (W.size(p, s) !== 0n) { if (!W.seatOf(s).asked) W.closeWinner(s); if (W.seatOf(s).asked) W.settleAsk(s); }
  };
  while (W.markOf(p) < 252n * U) { W.step(p, 260n * U, 12); keeper(); }
  W.settle(); const top = W.markOf(p); W.all(p.src.key, top);
  for (const s of longs) { const r = W.fast(s, { buys: false, qty: MAX, ro: true }, { px: top }); if (!r.ok) throw new Error(`exit ${r.code}`); }
  const every = Math.max(1, Math.floor(late / 9));
  for (let i = 0; i < 300 && W.size(p, { pfl: p.lp }) !== 0n && W.markOf(p) > 5n * U; i++) {
    W.wait(9); W.posts(p.src.key, [0, 1, 2].map((k) => (k === i % 3 ? 5n * U : null))); W.must(W.priceIxs(p.l));
    if (i % every === 0) keeper();
  }
  W.settle();
  const end = W.money(p.lp), out = all.reduce((a, s) => a + W.money(s.pfl), 0n), lost = 100 - (Number(end) * 100) / Number(start); worst = Math.max(worst, lost);
  console.log(`late ${late}, ${n} seats a side: top ${f(top)}, pool out at ${f(W.markOf(p))}, pool ${f(start)} -> ${f(end)} (${lost.toFixed(2)} % lost), the person ${f(out - put)}, conserved ${W.conserved()}`);
}
console.log(`closed-turn: worst ${worst.toFixed(1)} %`);
