/** docs/closed-dex.md, 6. RiskController stops, but the price servers go on posting: can strangers still wind the market down? */
// @ts-ignore
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { CORE_DIR, U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
const f = (x: bigint) => `$${(Number(x) / 1e6).toFixed(2)}`, P0 = 100n * U;
const W: any = new OrderWorld(), p: any = W.user(10_000n * U, {}, {}, P0), m = p.l.market.publicKey; W.donate(24, m, 1_000n * U);
const seat = (money: bigint, buys: boolean, q: bigint) => { const s = W.sit(p, money), r = W.fast(s, { buys, qty: q }, { px: P0 }); if (!r.ok) throw new Error(`open ${r.code}`); return s; };
const a = seat(600n * U, true, 5n * U), b = seat(900n * U, false, 5n * U);
W.program(W.rc, CORE_DIR, "noop.so");
const max = core.parseMarket(W.data(m)).maxStaleness;
let posted = 0; const t0 = W.slot;
while (W.slot - t0 < max * 4n) { W.wait(100); W.all(p.src.key, P0); if (W.send(W.priceIxs(p.l)).ok) posted++; }
const wd = W.send(core.startWindDown(W.core, { market: m }));
console.log(`maxStaleness ${max}; ${W.slot - t0} slots later, ${posted} price posts landed; op 14 ${wd.ok ? "works" : `refused ${wd.code}`}`);
for (const k of [a.pfl, b.pfl, p.lp]) { const r = W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: k, markets: [m] })); console.log(`  op 12 ${r.ok ? "lands" : `refused ${r.code}`}`); }
W.fast(a, { buys: false, qty: U, ro: true }, { px: P0 });
const out = W.takeOut(a, U), mk = core.parseMarket(W.data(m));
console.log(`  after: status ${mk.status}, oiLong ${mk.oiLong} oiShort ${mk.oiShort}, seat a ${W.size(p, a)}, seat b ${W.size(p, b)}; owner take out ${out.ok ? "works" : out.code}, token balance ${W.balance(a.tok)}; pool portfolio holds ${f(W.money(p.lp))}`);
