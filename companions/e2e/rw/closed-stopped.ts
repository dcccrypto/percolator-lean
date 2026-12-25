// docs/closed-dex.md, 6. CLOSED=1.
/** The controller stops while seats hold positions (its program is replaced by one that does nothing). Who gets out, and how far? */
// @ts-ignore
import { OrderWorld, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { CORE_DIR, OURS_DIR, U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";

const f = (x: bigint) => `$${(Number(x) / 1e6).toFixed(2)}`, P0 = 100n * U;
let bad = 0;
const ok = (name: string, yes: boolean, why = "") => { if (!yes) bad++; console.log(`${yes ? "ok  " : "FAIL"} ${name} ${why}`); };

for (const crash of [false, true]) {
  const t = crash ? "after a fall of 65 %" : "calm market";
  const W = new OrderWorld(), p = W.user(10_000n * U, {}, {}, P0), m = p.l.market.publicKey; W.donate(24, m, 1_000n * U);
  const seat = (money: bigint, buys: boolean, q: bigint) => { const s = W.sit(p, money), r = W.fast(s, { buys, qty: q }, { px: P0 }); if (!r.ok) throw new Error(`open: ${r.code}`); return s; };
  const a = seat(600n * U, true, 5n * U), b = seat(900n * U, false, 5n * U), c = seat(1_000n * U, true, 3n * U), seats: Seat[] = [a, b, c];
  const every = [...seats.map((s) => s.pfl), p.lp], sum = () => every.reduce((x, k) => x + W.money(k), 0n) + core.parseMarket(W.data(m)).buffer;
  const s0 = sum();
  W.program(W.rc, CORE_DIR, "noop.so");
  const was = W.size(p, a); W.fast(a, { buys: false, qty: U, ro: true }, { px: P0 }); ok(`${t}: the controller does nothing any more`, W.size(p, a) === was);
  if (crash) for (let i = 0; i < 140 && W.markOf(p) > 35n * U; i++) { W.wait(12); W.all(p.src.key, 34n * U); W.send(W.priceIxs(p.l)); }
  const who = W.owner(1_000n * U), tr = W.send(W.tradeIx(m, who, { kp: a.kp, pfl: a.pfl, tok: a.tok }, U), [who.kp, a.kp]);
  ok(`${t}: a stranger cannot trade`, !tr.ok, `${tr.code}`);
  const early = W.send(core.startWindDown(W.core, { market: m })); ok(`${t}: no wind-down while the price is young`, !early.ok, `${early.code}`);
  W.wait(core.parseMarket(W.data(m)).maxStaleness + 20n);
  ok(`${t}: anybody starts the wind-down (op 14)`, W.send(core.startWindDown(W.core, { market: m })).ok);
  for (let round = 0; round < 3; round++) for (const k of every) { W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: k, markets: [m] })); W.send(W.refreshOf(k)); W.send(core.clearDeadLeg(W.core, { market: m, portfolio: k })); }
  const mk = core.parseMarket(W.data(m)); ok(`${t}: every position is closed by strangers (ops 10, 12, 13)`, mk.oiLong === 0n && mk.oiShort === 0n, `long ${mk.oiLong} short ${mk.oiShort}`);
  ok(`${t}: anybody resolves the market (op 16)`, W.send(core.resolveMarket(W.core, { market: m })).ok);
  for (const k of every) core.parsePortfolio(W.data(k)).legs.forEach((l: any, i: number) => { if (l.market.equals(m)) W.send(core.claimResolved(W.core, { market: m, portfolio: k, place: i })); });
  const free = every.map((k) => core.parsePortfolio(W.data(k))); ok(`${t}: every gain is paid out into the portfolios (op 17), nothing is locked`, free.every((x: any) => x.totalLockedMm === 0n && !x.legs.some((l: any) => l.market.equals(m))), free.map((x: any) => f(x.capital)).join(" "));
  const end = free.reduce((x: bigint, y: any) => x + y.capital, 0n), k1 = core.parseMarket(W.data(m)); console.log(`     money before ${f(s0)}, in the portfolios now ${f(end)}, buffer ${f(k1.buffer)}, rewards ${f(k1.rewardAccrued ?? 0n)}; conserved ${W.conserved()}`);
  const no = W.takeOut(a, U); ok(`${t}: while it is stopped, a seat's money stays in its portfolio`, W.balance(a.tok) === 0n, `${no.code}`);
  W.program(W.rc, OURS_DIR, "risk_controller.so"); W.wait(2);
  for (const s of seats) { const have = core.parsePortfolio(W.data(s.pfl)).capital; if (have === 0n) continue; const r = W.takeOut(s, have); ok(`${t}: when it runs again, the seat takes out ${f(have)}`, r.ok && W.balance(s.tok) === have, `${r.code}`); }
}
console.log(`stopped: ${bad} failed`); process.exit(bad ? 1 : 0);
