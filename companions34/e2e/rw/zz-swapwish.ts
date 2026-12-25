// zz-swapwish.ts: seats with an open wish at the moment the controller is replaced (OURS_DIR -> NEW_DIR). Each case runs twice: the old file all the way, and with the swap. What does the owner get, and is anybody stuck?
import { OrderWorld, MAX, type Seat } from "@litesvm/orderworld.js";
import { U } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
const f = (x: bigint) => (Number(x) / 1e6).toFixed(3);
type Case = { name: string; ask?: { qty?: bigint; worstBps?: bigint }; forced?: boolean; askFirst?: boolean; wait: number; fill?: boolean };
const cases: Case[] = [
  { name: "free seat", wait: 0 },
  { name: "wish: all, any price, not yet ripe", ask: {}, wait: 0 },
  { name: "wish: all, any price, ripe", ask: {}, wait: 27 },
  { name: "wish: 10, worst 5 % under", ask: { qty: 10n * U, worstBps: 500n }, wait: 27 },
  { name: "wish: 10, worst ABOVE the mark", ask: { qty: 10n * U, worstBps: -300n }, wait: 27 },
  { name: "wish: all, over 150 slots old", ask: {}, wait: 180 },
  { name: "closed by the pool, live", forced: true, wait: 0 },
  { name: "closed by the pool, over 150 slots old", forced: true, wait: 180 },
  { name: "own wish for 10 first, then closed by the pool", ask: { qty: 10n * U }, forced: true, askFirst: true, wait: 0 },
];
let bad = 0;
function run(c: Case, swap: boolean) {
  const W: any = new OrderWorld(), p: any = W.user(50_000n * U, {}, {}, 100n * U), mark = () => W.markOf(p) as bigint, size = (s: any) => W.size(p, s) as bigint;
  W.donate(24, p.l.market.publicKey, 5_000n * U);
  const open = (buys: boolean, q: bigint): Seat => { const s = W.sit(p, 300_000n * U), r = W.fast(s, { buys, qty: q }, { px: 100n * U }); if (!r.ok) throw new Error(`open ${r.code}`); return s; };
  const long = open(true, 90n * U), short = open(false, 90n * U);
  let turn = 0;
  const life = (px: bigint) => { W.wait(9); W.posts(p.src.key, [0, 1, 2].map((k: number) => (k === turn % 3 ? px : null))); turn++; W.must(W.priceIxs(p.l)); };
  while (mark() < 240n * U) W.step(p, 245n * U, 13);
  const r = W.fast(short, { buys: true, qty: 40n * U, ro: true }, { px: mark() });
  if (!r.ok) throw new Error(`leave ${r.code}`);
  for (let i = 0; i < 200 && !W.book(p).closeWinners; i++) life((mark() * 108n) / 100n);
  const before = size(long), pool = size({ pfl: p.lp });
  const ask = () => { if (!c.ask) return "-"; const x = W.ask(long, { qty: c.ask.qty ?? MAX, worst: c.ask.worstBps === undefined ? undefined : (mark() * (10000n - c.ask.worstBps)) / 10000n }); return x.ok ? "ok" : String(x.code); };
  const said = c.askFirst || !c.forced ? ask() : "-", cw = c.forced ? W.closeWinner(long) : null;
  for (let t = 0; t < c.wait; t += 9) life(mark());
  if (swap) W.program(W.rc, process.env.NEW_DIR, "risk_controller.so");
  const at = W.seatOf(long), kind = at.forced ? "FORCED" : at.asked ? "ASKED" : "FREE";
  // the owner first tries the way out that does not need the pool: take the wish back, then take $10 out; then somebody settles for 12 rounds; then the owner tries again
  const drop = () => { const x = W.send(ord.dropClose(W.at(p), { seat: long.seat, signer: long.key.publicKey }), [long.key]); return x.ok ? "ok" : String(x.code); };
  const early = c.wait > 150 ? drop() : "-";
  for (let i = 0; i < 12 && W.seatOf(long).asked; i++) { life(mark()); W.settleAsk(long); }
  const mid = size(long);
  let late = "-"; if (W.seatOf(long).asked) { for (let i = 0; i < 20; i++) life(mark()); late = drop(); }
  W.settle();
  const out = W.takeOut(long, 10n * U), left = size(long);
  const exit = left !== 0n ? W.exit(long, mark()) : { ok: true };
  const stuck = !out.ok || !exit.ok || size(long) !== 0n || !W.conserved();
  if (stuck) bad++;
  return { text: `${kind} ask ${said} op21 ${cw ? (cw.ok ? "ok" : cw.code) : "-"}: ${f(before)} -> ${f(mid)}, pool ${f(pool)} -> ${f(size({ pfl: p.lp }))}, drop ${early}/${late}, $10 out ${out.ok ? "ok" : out.code}, fast exit ${exit.ok ? "ok" : (exit as any).code}, conserved ${W.conserved()}${stuck ? "  <-- STUCK" : ""}`, mid };
}
for (const c of cases) {
  const a = run(c, false), b = run(c, true);
  console.log(`${c.name}\n   old all the way: ${a.text}\n   with the swap:   ${b.text}${a.mid !== b.mid ? "\n   DIFFERENT amount closed" : ""}`);
}
console.log(`swapwish: ${bad} stuck`);
process.exit(bad ? 1 : 0);
