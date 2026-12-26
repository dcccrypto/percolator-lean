/**
 * docs/closed-dex.md, 3. How late may Op 22 come before the loss buffer pays? A long seat of 20 contracts at 100 with a margin of 20.5 %, a short
 * seat against it, the source falls to 60 at once. The first Op 22 comes LATE slots after the seat's margin at the mark is under 12.5 %.
 * SIDE=short: the same with a short seat, and the source rises to 170.
 */
// @ts-ignore
import { OrderWorld, type GPool } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
const f = (x: bigint) => (Number(x) / 1e6).toFixed(2);
const SHORT = process.env.SIDE === "short";
for (const late of (process.env.LATES ?? "0,70,140,154,168,182,196,210").split(",").map(Number)) {
  const W: any = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), mkt = p.l.market.publicKey; W.donate(24, mkt, 1_000n * U);
  const q = 20n * U, put = 5_000n * U, l = W.sit(p, put), s = W.sit(p, put), buf = () => core.parseMarket(W.data(mkt)).buffer;
  const cash = () => { try { return W.money(l.pfl) as bigint; } catch { return 0n; } };
  for (const [x, buys] of [[s, SHORT], [l, !SHORT]] as const) { const r = W.fast(x, { buys, qty: q }, { px: 100n * U }); if (!r.ok) throw new Error(`open ${r.code}`); }
  const took = W.takeOut(l, W.money(l.pfl) - (q * 100n * 205n) / 1000n); if (!took.ok) throw new Error(`take out ${took.code}`);
  const b0 = buf(); let since = -1, how = "";
  for (let i = 0; i < 400; i++) {
    W.step(p, (SHORT ? 170n : 60n) * U, 12); W.wait(2);
    if (since >= 0) since += 14; else if (cash() * 1000n < ((q * W.markOf(p)) / U) * 125n) since = 0;
    if (since < 0 || since < late) continue;
    const x = cash(), m = W.markOf(p), r = W.under(p, [l]);
    if (W.size(p, l) !== 0n) { if (r.ok) continue; how = `refused ${r.code}`; break; }
    how = `closed at ${f(m)} with ${f(x)} left`; break;
  }
  if (!how) how = `still open at mark ${f(W.markOf(p))} with ${f(cash())}`;
  console.log(`${SHORT ? "short " : ""}late ${late}: ${how}; buffer paid ${f(b0 - buf())}; market ${core.parseMarket(W.data(mkt)).status === 0 ? "active" : "over"}, conserved ${W.conserved()}`);
}
