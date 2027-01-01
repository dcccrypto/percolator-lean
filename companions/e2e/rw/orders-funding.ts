/** Funding against a pool (docs/pool-orders.md, "Funding does not enter the book"): one seat holds a fifth of the pool's money in a position, the price stands still for DAYS (3).
 *  CHURN=1: a second seat of the same person first opens and closes the other side eight times, which turns the premium that funding follows. MAX: the market's limit in 10,000ths for 8 hours. */
// @ts-ignore a directory chosen by run.sh
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { U, packFunding } from "@litesvm/world.js";
const P0 = 100n * U, d = (x: bigint) => (Number(x) / 1e6).toFixed(2), DAYS = Number(process.env.DAYS ?? 3), CHURN = Number(process.env.CHURN ?? 0), MAX = BigInt(process.env.MAX ?? 5); let bad = 0;
for (const buys of [true, false]) {
  const W: any = new OrderWorld(), p: any = W.user(50_000n * U, { fundingCfg: packFunding({ max: MAX }) }, {}, P0), sit0 = 20_000n * U; W.donate(24, p.l.market.publicKey, 1_000n * U);
  const s = W.sit(p, sit0), t = W.sit(p, sit0), go = (x: any, o: any) => { const r = W.fast(x, o, { px: P0 }); if (!r.ok) throw new Error(`refused ${r.code}`); };
  go(s, { buys, qty: 80n * U }); for (let i = 0; i < 8 * CHURN; i++) { go(t, { buys: !buys, qty: 40n * U }); go(t, { buys, qty: 40n * U, ro: true }); }
  const fees = sit0 - W.money(t.pfl), at = [] as string[], pool0 = W.money(p.lp), seat0 = W.money(s.pfl);
  for (let day = 1; day <= DAYS; day++) { for (let i = 0; i < 720; i++) { W.wait(300); W.all(p.src.key, P0); W.must(W.priceIxs(p.l)); } at.push(d(W.money(p.lp) - pool0)); }
  const got = W.money(p.lp) - pool0, lost = seat0 - W.money(s.pfl); if (!W.conserved()) bad++; if (CHURN ? got > 0n : got < 0n) bad++;
  const most = (Number(MAX) / 10_000) * 3 * DAYS * 8_000; if (-Number(got) / 1e6 > most) bad++;
  console.log(`limit ${MAX}, ${buys ? "long" : "short"} 8,000 of a pool of 50,000, churn ${CHURN}: fees of the churn ${d(fees)}; the pool after each day ${at.join(", ")}; the seat ${d(-lost)}; the limit allows ${most.toFixed(2)}`);
}
console.log(`orders-funding: ${bad ? 0 : 1} ok / ${bad} failed`); process.exit(bad ? 1 : 0);
