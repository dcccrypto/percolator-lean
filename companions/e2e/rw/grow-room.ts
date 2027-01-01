/**
 * EXPERIMENT (match-exp-0101), not for a release. Room that grows with the other side: what it lets in, and what a move of the price costs the pool.
 * FILE: today | net (room by net, nothing called back) | back (what a leaver lent is called back) | four (as back, a side up to four times today's room, not two). Prints one table a file, and for `back` the rows that must hold.
 */
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
const FILE = process.env.FILE ?? "today", PART = process.env.PART ?? "", E0 = 50_000n * U, P0 = 100n * U, list = (k: string, d: string) => (process.env[k] ?? d).split(",").map(Number), abs = (x: bigint) => (x < 0n ? -x : x), pc = (x: number) => x.toFixed(2);
let good = 0, bad = 0; const ok = (n: string, yes: boolean, why: unknown = "") => { if (yes) { good++; console.log(`ok   ${n}`); } else { bad++; console.log(`FAIL ${n}: ${why}`); } };
const SEEN = 1n << 62n;
class Room { W: any = new OrderWorld(); p: GPool = this.W.user(E0, {}, {}, P0, 100_000_000n * U); all: Seat[] = []; most = 0;
  sit(x = 400n) { const s = this.W.sit(this.p, E0 * x); this.all.push(s); return s; }
  mark(): bigint { return this.W.markOf(this.p); } size(s: any): bigint { return this.W.size(this.p, s); } pool(): bigint { return this.W.money(this.p.lp); } pos(): bigint { return this.size({ pfl: this.p.lp }); }
  lent(): bigint { const w = this.W.data(this.p.rcfg).readBigUInt64LE(432) as bigint; if (w < SEEN) return 0n; const m = w - SEEN, h = abs(this.pos()); return m < h ? m : h; }
  share(s: any) { return Number(abs(this.size(s)) * this.mark() / U) / Number(this.pool()); }
  /** opens on a side until the seat is worth `want` of the pool or the program says no; returns whether anything was opened */
  open(s: Seat, buys: boolean, want: number) { let any = false; for (let i = 0, f = 1; i < 90; i++) { const need = want - this.share(s); if (need * f < 0.002) break; const qty = BigInt(Math.floor(need * f * Number(this.pool()) / Number(this.mark()) * 1e6)), r = this.W.fast(s, { buys, qty }, { px: this.mark() }); if (r.ok) { any = true; f = Math.min(1, f * 1.5); } else f *= 0.8; } return any; }
  /** x ends with up to `want` on its side; way 1: y makes room on the other side and leaves */
  fill(x: Seat, y: Seat, buys: boolean, want: number, way: number) { if (!way) { this.open(x, buys, want); return; } for (let i = 0; i < 30; i++) { const a = this.open(x, buys, want), b = this.open(y, !buys, want); if (!a && !b) break; } this.most = this.share(x); if (this.size(y) !== 0n) { const r = this.W.exit(y, this.mark()); if (!r.ok) throw new Error(`leave ${r.code}`); } }
  keeper() { const W = this.W, p = this.p; for (const s of [...this.all].reverse()) if (this.lent() > 0n && this.size(s) !== 0n && (this.size(s) > 0n) !== (this.pos() > 0n)) { W.closeWinner(s); W.settleAsk(s); }
    if (W.book(p).closeWinners) { for (const s of this.all) if (this.size(s) !== 0n && this.pos() !== 0n && (this.size(s) > 0n) !== (this.pos() > 0n)) W.closeWinner(s); for (const s of this.all) if (W.seatOf(s).asked) W.settleAsk(s); } W.under(p, this.all.slice(0, 7)); }
  run(to: bigint) { for (let i = 0; i < 3000 && this.mark() !== to; i++) { this.W.step(this.p, to, 13); this.keeper(); } }
}
if (!PART || PART === "push") { // what a push pays
  for (const x of list("PUSH", "3,10,25,50")) { let best: any = null; for (const way of FILE === "today" ? [0] : [0, 1]) for (const want of way ? list("SIZES", FILE === "four" ? "0.39,0.79" : "0.3,0.39") : [0.195]) {
      const R = new Room(), a = R.sit(), b = R.sit(); R.W.settle(); const s0 = R.pool(), put = R.W.money(a.pfl) + R.W.money(b.pfl); R.fill(a, b, true, want, way); R.keeper(); const naked = R.share(a); R.run((P0 * BigInt(100 + x)) / 100n); if (R.size(a) !== 0n) R.W.exit(a, R.mark()); R.W.settle();
      const lost = (1 - Number(R.pool()) / Number(s0)) * 100, won = Number(R.W.money(a.pfl) + R.W.money(b.pfl) - put) / Number(s0) * 100; if (!R.W.conserved()) bad++; if (!best || won > best.won) best = { won, lost, naked, way, want }; if (way) console.log(`  helper, ${want} wanted: a side was worth ${pc(R.most)} at most, +${x} %: won ${pc(won)} %`); }
    console.log(`PUSH ${FILE} +${x} %: the person won ${pc(best.won)} %, the pool lost ${pc(best.lost)} % of its money; position ${pc(best.naked)} of the pool${best.way ? ", with a helper who left" : ""}`); }
}
if (!PART || PART === "week") { // the same twice in a row, up and back, as orders-week.ts
  for (const x of list("WEEK", "10,50")) { let best: any = null; for (const way of FILE === "today" ? [0] : [0, 1]) { const R = new Room(), a = R.sit(), b = R.sit(); R.W.settle(); const s0 = R.pool(), put = R.W.money(a.pfl) + R.W.money(b.pfl), hi = (P0 * BigInt(100 + x)) / 100n;
      for (let i = 0; i < 6; i++) { R.fill(a, b, true, way ? (FILE === "four" ? 0.6 : 0.3) : 0.195, way); R.keeper(); R.run(hi); if (R.size(a) !== 0n) R.W.exit(a, R.mark()); R.fill(b, a, false, way ? (FILE === "four" ? 0.6 : 0.3) : 0.195, way); R.keeper(); R.run(P0); if (R.size(b) !== 0n) R.W.exit(b, R.mark()); }
      R.W.settle(); const won = Number(R.W.money(a.pfl) + R.W.money(b.pfl) - put) / Number(s0) * 100; if (!best || won > best.won) best = { won, lost: (1 - Number(R.pool()) / Number(s0)) * 100, way }; }
    console.log(`WEEK ${FILE} +${x} % and back, 6 times: the person won ${pc(best.won)} %, the pool lost ${pc(best.lost)} %${best.way ? ", with a helper" : ""}`); }
}
if (!PART || PART === "rows") { // how much room there is
  const R = new Room(), a = R.sit(), b = R.sit(), c = R.sit(); R.open(a, true, 9); const alone = R.share(a); R.open(b, false, 0.19); const other = R.share(b); R.open(c, true, 9); const more = R.share(c); for (let i = 0; i < 6; i++) { R.open(b, false, 9); R.open(c, true, 9); } const top = R.share(a) + R.share(c);
  console.log(`ROOM ${FILE}: a side alone ${pc(alone)} of the pool; with ${pc(other)} on the other side ${pc(alone + more)}; at most ${pc(top)}`);
  ok("ROOM.alone-as-today", alone > 0.18 && alone < 0.201, alone); ok("ROOM.top", FILE === "today" ? top < 0.201 : FILE === "four" ? top > 0.7 && top < 0.805 : top > 0.36 && top < 0.402, top); ok("ROOM.money", R.W.conserved());
}
if ((FILE === "back" || FILE === "four") && (!PART || PART === "rows")) {
  const R = new Room(), lender = R.sit(), early = R.sit(), late = R.sit(), W = R.W; R.open(early, true, 0.19); R.open(lender, false, 0.15); W.settle(); const had = W.money(late.pfl); R.open(late, true, 0.14); W.settle(); const cost = had - W.money(late.pfl), e0 = R.size(early), l0 = R.size(late);
  ok("BACK.nothing-due-while-he-is-there", R.lent() === 0n, R.lent()); W.closeWinner(late); ok("BACK.op21-does-nothing-then", !W.seatOf(late).asked && R.size(late) === l0);
  const r = W.exit(lender, R.mark()); ok("BACK.the-lender-leaves-at-once-and-whole", r.ok && R.size(lender) === 0n, r.code); const due = R.lent(); ok("BACK.what-he-lent-is-due", due > 0n && Math.abs(Number(due * R.mark() / U) / Number(R.pool()) - 0.13) < 0.03, due);
  const m0 = R.mark(); W.step(R.p, (P0 * 101n) / 100n, 13); ok("BACK.the-mark-waits-against-the-pool", R.mark() === m0, R.mark()); W.step(R.p, (P0 * 995n) / 1000n, 13); ok("BACK.and-is-free-the-other-way", R.mark() < m0, R.mark()); R.run(P0 > R.mark() ? R.mark() : P0);
  const before = R.size(late), dueNow = R.lent(); W.closeWinner(late); W.settleAsk(late); ok("BACK.the-last-one-gives-what-was-lent", before - R.size(late) === (dueNow < before ? dueNow : before), `${before} ${R.size(late)} ${dueNow}`); ok("BACK.nobody-else", R.size(early) === e0);
  R.keeper(); ok("BACK.nothing-is-due-any-more", R.lent() === 0n, R.lent()); const m1 = R.mark(); W.step(R.p, (P0 * 103n) / 100n, 13); ok("BACK.the-mark-goes-on", R.mark() > m1, R.mark());
  W.settle(); console.log(`BACK: the late one paid ${pc(Number(cost) / 1e6)} to open`); ok("BACK.money", W.conserved());
  { // a stranger marks everybody while something is due, then settles one after the other: how much of each goes?
    const M = new Room(), ml = M.sit(), m1 = M.sit(), m2 = M.sit(); M.open(m1, true, 0.19); M.open(ml, false, 0.15); M.open(m2, true, 0.14); M.W.exit(ml, M.mark()); const d = M.lent(), b1 = M.size(m1), b2 = M.size(m2); M.W.closeWinner(m1); M.W.closeWinner(m2); M.W.settleAsk(m2); M.W.settleAsk(m1); const g1 = b1 - M.size(m1), g2 = b2 - M.size(m2);
    console.log(`MARKED ${FILE}: due ${d}, taken from the last ${g2} of ${b2}, from the first ${g1} of ${b1}: ${pc(Number(g1 + g2) / Number(d))} times what was due; money conserved ${M.W.conserved()}`); }
  // the same leaver in four parts: as much is due as if he had left at once
  const Z = new Room(), zl = Z.sit(), z1 = Z.sit(), z2 = Z.sit(); Z.open(z1, true, 0.19); Z.open(zl, false, 0.15); Z.open(z2, true, 0.14); const part = -Z.size(zl) / 4n + 1n; for (let i = 0; i < 4; i++) { const t = Z.W.fast(zl, { buys: true, qty: part, ro: true }, { px: Z.mark() }); if (!t.ok) throw new Error(`part ${i} ${t.code}`); }
  const inParts = Z.lent(); ok("BACK.in-parts-as-much-as-at-once", Z.size(zl) === 0n && Math.abs(Number(inParts) / Number(due) - 1) < 0.02, `${inParts} ${due}`);
  // the creator lends and takes back: what it costs the honest trader when the price stands still
  const Q = new Room(), L = Q.sit(), H1 = Q.sit(), H2 = Q.sit(); Q.open(H1, true, 0.195); Q.open(L, false, 0.15); Q.W.settle(); const h = Q.W.money(H2.pfl); Q.open(H2, true, 0.15); const val = Number(Q.size(H2) * Q.mark() / U); Q.W.exit(L, Q.mark()); Q.keeper(); Q.W.settle(); const gone = val - Number(Q.size(H2) * Q.mark() / U), lost = Number(h - Q.W.money(H2.pfl));
  console.log(`BACK: ${pc(gone / 1e6)} of ${pc(val / 1e6)} called back; the round trip cost the honest trader ${pc(lost / 1e6)} = ${pc(lost / val * 100)} % of it`); ok("BACK.costs-less-than-the-spread", lost / val < 0.0125, lost / val);
}
console.log(`grow-room ${FILE}: ${good} ok / ${bad} failed`); process.exit(bad ? 1 : 0);
