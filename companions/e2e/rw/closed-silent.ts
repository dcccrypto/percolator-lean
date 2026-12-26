/** docs/closed-dex.md, 4b. Two seats, the price falls and NOBODY calls anything, not even Core Op 12, until it is far down; then one Op 12. */
// @ts-ignore
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
const f = (x: bigint) => `$${(Number(x) / 1e6).toFixed(2)}`, P0 = 100n * U;
for (const [q, pct, to] of [[5n, 54n, 48n], [5n, 54n, 25n], [5n, 54n, 5n], [19n, 54n, 5n], [19n, 21n, 48n], [19n, 21n, 5n]] as const) {
  const W: any = new OrderWorld(), p: any = W.user(q > 5n ? 50_000n * U : 10_000n * U,{}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, P0), m = p.l.market.publicKey; W.donate(24, m, 5_000n * U);
  const Q = q * U, need = q * 100n * U, open = (money: bigint, buys: boolean) => { const s = W.sit(p, money), r = W.fast(s, { buys, qty: Q }, { px: P0 }); if (!r.ok) throw new Error(`open ${r.code}`); return s; };
  const L = open((need * 54n) / 100n + U, true), S = open((need * 108n) / 100n, false);
  if (pct < 54n) { const r = W.takeOut(L, W.money(L.pfl) - (need * 205n) / 1000n); if (!r.ok) throw new Error(`take ${r.code}`); }
  const paid = W.money(L.pfl) + W.money(S.pfl);
  for (let i = 0; i < 600 && W.markOf(p) > to * U; i++) { W.wait(12); W.all(p.src.key, (to - 1n) * U); W.send(W.priceIxs(p.l)); }
  const at = W.markOf(p), r = W.send([core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: L.pfl, markets: [m] })]);
  if (W.size(p, S) !== 0n) W.fast(S, { buys: true, qty: 1n << 62n, ro: true }, { px: W.markOf(p) });
  let note = ""; try { W.settle(); } catch { note = "settle failed"; }
  const b = core.parseMarket(W.data(m));
  console.log(`${q} contracts, long margin ${pct} %, nobody calls until mark ${f(at)}: op 12 ${r.ok ? "lands" : r.code}; buffer $5000.00 -> ${f(b.buffer)}; status ${b.status}; ring put in ${f(paid)}; long holds ${f(W.money(L.pfl))}, short holds ${f(W.money(S.pfl))} (size left ${W.size(p, S)}); pool ${f(W.money(p.lp))} ${note}; conserved ${W.conserved()}`);
}
