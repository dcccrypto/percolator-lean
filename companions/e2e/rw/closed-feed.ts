// docs/closed-dex.md, 7. CLOSED=1.
/** A public feed in a closed dex: a seat against a seat, the pool holds nothing. Who closes the thin one? */
// @ts-ignore
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";

const f = (x: bigint) => `$${(Number(x) / 1e6).toFixed(2)}`, P0 = 100n * U;
for (const net of [true, false]) {
  const W = new OrderWorld(), p = W.pyth(20_000n * U), m = p.l.market.publicKey;
  W.donate(24, m, 1_000n * U);
  const mk = core.parseMarket(W.data(m)), a = W.sit(p, 1_200n * U), b = W.sit(p, 5_000n * U);
  W.must([W.signed(a, { buys: true, qty: 30n * U }), ...W.fresh_(p, a), W.fillIx(a, { px: P0 })], [W.pushers[0], W.pushers[1]]);
  if (!net) W.must([W.signed(b, { buys: false, qty: 30n * U }), ...W.fresh_(p, b), W.fillIx(b, { px: P0 })], [W.pushers[0], W.pushers[1]]);
  let how = "nothing", at = 0n;
  for (let i = 0; i < 1500 && how === "nothing"; i++) {
    { const r = W.step(p, 50n * U, 2); if (i % 300 === 0) console.log(`  step ${i} mark ${f(W.markOf(p))} ${r.ok ? "" : r.code}`); }
    W.under(p, [a, b]);
    if (W.size(p, a) === 0n) { how = "op 22 (margin)"; at = W.markOf(p); break; }
    if (W.send([core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: a.pfl, markets: [m] })]).ok) { how = "op 12 (broke)"; at = W.markOf(p); }
  }
  const e = core.parseMarket(W.data(m));
  console.log(`margins im ${mk.imBps} mm ${mk.mmBps}; ${net ? "pool holds the other side" : "seat against seat"}: closed by ${how} at ${f(at)}; buffer $1000.00 -> ${f(e.buffer)}; the seat keeps ${f(W.money(a.pfl))}; status ${e.status}`);
}
