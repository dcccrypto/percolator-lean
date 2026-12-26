/** What does the missing wait give away? The pool is at its stop, the true price jumps and nobody has posted it yet. Whoever knows it has the winner closed at once at the price that stands (now), or the keeper does after 27 slots, when the pushers have posted (later).
 *  FALL: the jump in per cent against the winner (the owner would like the old price) or, below 0, for them (the pool's creator would like it).
 *  SIDES=4: nothing is lost, but the pool holds more than half of its money: a short of the same size left it at 4 times the price (scenes of aw5-c38-b-0126); STILL: slots that the price has stood still before; LAG=1: the mark is still behind the price.
 *  DIP=11: the servers agree on a price 11 % lower for a moment; now: the winner is closed at it, later: the price is back 16 slots after. */
// @ts-ignore
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
const f = (x: any) => (Number(x) / 1e6).toFixed(2), E0 = 50_000n * U, did = (r: any) => { if (!r.ok) throw new Error(`refused ${r.code}`); }, SIDES = BigInt(Math.round(Number(process.env.SIDES ?? 0) * 100)) * U;
for (const fall of (process.env.FALL ?? "0,3,10,30,-3,-10,-30").split(",").map(Number)) for (const how of ["now", "later"]) {
  const W: any = new OrderWorld(), p: GPool = W.user(E0, {}, {}, 100n * U, 100_000_000n * U), feed = p.src.key; W.donate(24, p.l.market.publicKey, E0 / 10n);
  const A: Seat = W.sit(p, E0 * 2n), size = (): bigint => W.size(p, A), lim = (): bigint => W.feedOf(feed).limPrice;
  W.all(feed, 100n * U); W.must(W.priceIxs(p.l)); const pool0 = W.money(p.lp), had = W.money(A.pfl);
  let q = (W.book(p).room * 98n) / 100n / 100n; { let r: any; for (let i = 0; i < 30; i++) { r = W.fast(A, { buys: true, qty: q }, { px: 100n * U }); if (r.ok) break; q = (q * 97n) / 100n; } }
  const lost = () => (1 - Number(W.money(p.lp)) / Number(pool0)) * 100;
  if (SIDES) { const B: Seat = W.sit(p, E0 * 6n); did(W.fast(B, { buys: false, qty: q }, { px: 100n * U })); const same = () => { for (let i = 0; i < 40 && W.markOf(p) !== lim(); i++) { if (!process.env.LAG) W.wait(1); W.send(W.priceIxs(p.l)); } };
    while (W.markOf(p) < SIDES) { W.wait(15); W.all(feed, (lim() * 105n) / 100n); if (process.env.LAG) same(); else W.send(W.priceIxs(p.l)); } same(); W.wait(Number(process.env.STILL ?? 2)); W.all(feed, W.markOf(p)); same(); did(W.fast(B, { buys: true, qty: q, ro: true }, { px: W.markOf(p) })); }
  else for (let t = 0; t < 400 && !W.book(p).closeWinners; t++) { W.wait(9); W.all(feed, (lim() * 104n) / 100n); W.send(W.priceIxs(p.l)); }
  const m0 = W.markOf(p), l0 = lost(), truth = (m0 * BigInt(Math.round((100 - fall) * 100))) / 10_000n; let out = "";
  if (process.env.DIP) { W.wait(2); W.all(feed, (m0 * BigInt(100 - Number(process.env.DIP))) / 100n); W.send(W.priceIxs(p.l)); }
  if (how === "now") { const a = W.closeWinner(A), b = W.settleAsk(A); out = `op 21 ${a.ok ? "ok" : a.code} op 16 ${b.ok ? "ok" : b.code}`; }
  else { W.closeWinner(A); for (let i = 0; i < 27; i++) { W.wait(1); if (i === 16) W.all(feed, truth); if (i >= 16) W.send(W.priceIxs(p.l)); } const b = W.settleAsk(A); out = `op 16 ${b.ok ? "ok" : b.code}`; }
  W.settle();
  console.log(`FREE jump ${-fall} % ${how}: mark ${f(m0)}, ${size() === 0n ? "closed" : "open"} (${out}); pool lost ${l0.toFixed(1)} -> ${lost().toFixed(1)} %; the owner won ${f(W.money(A.pfl) - had)}; conserved ${W.conserved()}`);
}
