/**
 * What a pool of a user's market loses at most to one person who holds BOTH sides (review rw-public-1225-r1, F1). Both sides are filled, the price runs, then the
 * loser's side leaves in parts, as large as the program takes them, and the price goes on 8 % ahead of the mark; the seats of the other side win. The keeper sends
 * ops 21, 16, 22 and 23 LATE turns of 9 slots after it could. Each line is one market. Env: RUNS_ (how far the price runs, times 1,000), LATES, SEATS, BOUND (%).
 * SRV=21: no keeper at all; the price servers do the work alone (orders-server/undone.ts), a look every 21 slots, after AFTER (40) slots.
 * Without op 23 (KEEPER=no23) one seat a side at 300 times loses 6.8, 56 and 86 % with the other closes 0, 18 and 27 slots late.
 * KEEPER=pairs: ops 21 and 16 for one seat, then for the next, in place of op 21 for all of them first: 2 and 5 seats a side cost 12.0 and 16.9 %, not 0.7 and 2.5 %.
 */
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
// @ts-ignore
import { Server } from "@litesvm/silentworld.js";
const list = (k: string, d: string) => (process.env[k] ?? d).split(",").map(Number), BOUND = Number(process.env.BOUND ?? 21), NO23 = process.env.KEEPER === "no23", PAIRS = process.env.KEEPER === "pairs", f = (x: bigint) => (Number(x) / 1e6).toFixed(2), abs = (x: bigint) => (x < 0n ? -x : x);
let bad = 0, worst = 0, lines = 0;
for (const run of list("RUNS_", "50,10000,50000,100000,300000")) for (const late of list("LATES", "0,2,3")) for (const seats of list("SEATS", "1,2,5")) {
  const E0 = 50_000n * U, W = new OrderWorld(), p: GPool = W.user(E0, {}, {}, 100n * U), up = run > 1000, mine = E0 * BigInt(Math.ceil((up ? run / 1000 : 1) * 0.4) + 2);
  const mk = (buys: boolean) => Array.from({ length: seats }, () => { const s = W.sit(p, mine), r = W.fast(s, { buys, qty: (97n * U) / BigInt(seats) }, { px: 100n * U }); if (!r.ok) throw new Error(`open ${r.code}`); return s; });
  const longs = mk(true), shorts = mk(false), wins = up ? longs : shorts, leaves = up ? shorts : longs, all = [...longs, ...shorts], size = (s: Seat) => W.size(p, s), large = (l: Seat[]) => [...l].sort((a, b) => (abs(size(b)) > abs(size(a)) ? 1 : -1))[0];
  const poolPos = () => W.size(p, { pfl: p.lp }), mark = () => W.markOf(p), to = (100n * U * BigInt(run)) / 1000n; let part = 0n, turn = 0, n23 = 0, rounds = 0, held = 0; W.settle(); const start = W.money(p.lp); let low = start;
  const SRV = BigInt(process.env.SRV ?? 0), srv = new Server(W, [p], all, BigInt(process.env.AFTER ?? 40)); let seen = W.slot as bigint; const servers = async () => { if (SRV && W.slot - seen >= SRV) { seen = W.slot; await srv.round(); } };
  const two = () => { if (NO23 || SRV) return; for (let i = 0; i < 2 * seats && W.over(p) > 0n; i++) { const a = large(longs), b = large(shorts); if (size(a) === 0n || size(b) === 0n) return; const r = W.two(p, a, b); if (!r.ok) throw new Error(`op 23 ${r.code}`); n23++; } };
  const life = async (px: bigint) => { await servers(); W.wait(9); W.posts(p.src.key, [0, 1, 2].map((k) => (k === turn % 3 ? px : null))); turn++; W.must(W.priceIxs(p.l)); };
  const keeper = () => { if (SRV) return; two(); if (PAIRS) for (const s of wins) if (size(s) !== 0n && poolPos() !== 0n && W.book(p).closeWinners) { W.closeWinner(s); W.settleAsk(s); W.settle(); } if (W.book(p).closeWinners) for (const s of wins) if (size(s) !== 0n && poolPos() !== 0n && !W.seatOf(s).asked) W.closeWinner(s); for (const s of wins) if (W.seatOf(s).asked) W.settleAsk(s); W.under(p, all.slice(0, 7)); if (all.length > 7) W.under(p, all.slice(7)); };
  for (let k = 0; up ? mark() < to : mark() > to; k++) { W.step(p, to, 13); await servers(); if (k % (late + 1) === 0) two(); }
  for (; rounds < 60 && leaves.some((s) => size(s) !== 0n); rounds++) {
    for (let i = 0; i < 3; i++) await life(mark()); W.settle(); const s = large(leaves); let q = abs(size(s)); part ||= q / BigInt(process.env.PART ?? 1); if (q > part) q = part; /* PART=40: it leaves in fortieths of a seat */ for (let i = 0; i < 40; i++) { if (W.fast(s, { buys: up, qty: q, ro: true }, { px: mark() }).ok) break; q = (q * 9n) / 10n; }
    W.settle(); const h = Number((abs(poolPos()) * mark()) / U) / Number(W.money(p.lp)); if (h > held) held = h; const px = up ? (mark() * 108n) / 100n : (mark() * 92n) / 100n;
    for (let i = 0; i < late; i++) await life(px); for (let i = 0; i < 12 && (i < 4 || wins.some((x) => W.seatOf(x).asked)); i++) { keeper(); await life(px); } W.settle(); const now = W.money(p.lp); if (now < low) low = now;
  }
  // the winners who are left keep winning for a while
  for (let i = 0; i < 60 && poolPos() !== 0n; i++) { await life(up ? (mark() * 108n) / 100n : (mark() * 92n) / 100n); if (i % (late + 1) === 0) keeper(); W.settle(); const now = W.money(p.lp); if (now < low) low = now; }
  const lost = (1 - Number(low) / Number(start)) * 100; if (lost > worst) worst = lost; lines++; if (lost > BOUND || !W.conserved()) { bad++; console.log("FAIL"); }
  console.log(`price x${run / 1000}, keeper ${late * 9} slots late, ${seats} seat${seats > 1 ? "s" : ""} a side: the pool lost ${lost.toFixed(1)} % (${f(start)} -> ${f(low)}), held at most ${held.toFixed(2)} times its money, ${rounds} parts, op 23 ${n23} times${SRV ? `; servers alone: ${JSON.stringify(srv.did)}` : ""}`);
}
console.log(`orders-sides: ${lines} lines, worst ${worst.toFixed(1)} %, ${bad} over ${BOUND} %`); process.exit(bad ? 1 : 0);
