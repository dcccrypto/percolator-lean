/** One person holds both sides of a user's market and chooses every post, and the keeper looks only every KEEP slots. The pool is brought to its stop (PA of its money leaves early). Then, again and again: a part PB of the shorts
 *  leaves right after a look, at the mark, and the pushers agree on the price that they had held back (a tenth further), so the pool holds that part over the jump until the next look; at the end of the run all the rest leaves so.
 *  From aw5-c38-b-0126 (its aw5-both-max.ts). KEEPS, RUN (times the price), PA, PB, REGROW (side's worth against the pool before a part leaves), SEATS, LOG,
 *  GAP (slots between two agreements: 25, since one agreement pays for 25 slots of the mark's way at most). */
// @ts-ignore
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";

const N = (k: string, d: number) => Number(process.env[k] ?? d);
const list = (k: string, d: string) => (process.env[k] ?? d).split(",").filter(Boolean).map(Number);
const f = (x: bigint) => (Number(x) / 1e6).toFixed(2);
const abs = (x: bigint) => (x < 0n ? -x : x);

const E0 = BigInt(N("E0", 50_000)) * U, P0 = 100n * U;
const RUN = N("RUN", 100);
const PA = N("PA", 0.16), PB = N("PB", 0.12), REGROW = N("REGROW", 0.48), SEATS = N("SEATS", 1), LOG = N("LOG", 0), GAP = N("GAP", 25);

for (const KEEP of list("KEEPS", "1,25,50,75")) {
  const W: any = new OrderWorld();
  const p: GPool = W.user(E0, {}, {}, P0, 100_000_000n * U);
  const m = p.l.market.publicKey, feed = p.src.key;
  W.donate(24, m, E0 / 10n);
  const q0 = ((E0 * 195n) / 1000n) * U / P0;
  const mk = (buys: boolean) => Array.from({ length: SEATS }, () => {
    const s = W.sit(p, (E0 * BigInt(Math.ceil(12 + RUN / 8))) / BigInt(SEATS));
    let q = q0 / BigInt(SEATS), r: any;
    for (let i = 0; i < 20; i++) { r = W.fast(s, { buys, qty: q }, { px: P0 }); if (r.ok) break; q = (q * 98n) / 100n; }
    if (!r.ok) throw new Error(`open ${r.code}`);
    return s;
  });
  const longs: Seat[] = mk(true), shorts: Seat[] = mk(false), all = [...longs, ...shorts];
  const size = (s: any): bigint => W.size(p, s), pos = () => size({ pfl: p.lp }), mark = (): bigint => W.markOf(p), pool = (): bigint => W.money(p.lp), lim = (): bigint => W.feedOf(feed).limPrice, now = () => Number(W.slot);
  W.settle();
  const start = pool(), put = all.reduce((a, s) => a + W.money(s.pfl), 0n);
  let n21 = 0, n16 = 0, n23 = 0, n22 = 0, parts = 0, who = 0, lastAgg = now(), stopAt = "";
  const no: Record<string, number> = {}, bad = (k: string) => { no[k] = (no[k] ?? 0) + 1; };
  const sum = (l: Seat[]) => l.reduce((a, s) => a + abs(size(s)), 0n);
  const big = (l: Seat[]) => [...l].sort((a, b) => (abs(size(b)) > abs(size(a)) ? 1 : -1))[0];
  const val = (q: bigint) => Number((abs(q) * mark()) / U) / Number(pool());
  const lossOf = () => (1 - Number(pool()) / Number(start)) * 100;
  const crank = () => { if (W.markOf(p) !== W.feedOf(feed).price) W.send(W.priceIxs(p.l)); }; // one in a slot: a second one moves nothing
  const two = () => {
    for (let i = 0; i < 2 * SEATS + 2 && W.over(p) > 0n; i++) {
      const a = big(longs), b = big(shorts);
      if (size(a) <= 0n || size(b) >= 0n) return;
      const r = W.two(p, a, b);
      if (!r.ok) { bad(`23:${r.code}`); return; }
      n23++;
    }
  };
  const keeper = () => {
    crank();
    two();
    if (pos() !== 0n && W.book(p).closeWinners) {
      for (const s of longs) if (size(s) !== 0n && pos() < 0n) { const r = W.closeWinner(s); if (r.ok) n21++; else if (r.code !== 1042) bad(`21:${r.code}`); }
    }
    if (pos() !== 0n) {
      for (const s of longs) if (W.seatOf(s).asked) { const r = W.settleAsk(s); if (r.ok) n16++; else bad(`16:${r.code}`); }
    }
    const was = sum(all);
    W.under(p, all.slice(0, 7));
    if (sum(all) !== was) n22++;
  };
  let nextLook = now() + KEEP;
  const tick1 = () => {
    W.wait(1);
    crank();
    if (now() >= nextLook) {
      keeper();
      nextLook = now() + KEEP;
    }
  };
  const toSlot = (target: number) => { while (now() < target) tick1(); };
  const postOne = (v: bigint) => { W.posts(feed, [0, 1, 2].map((k) => (k === who ? v : null))); who = (who + 1) % 3; };
  // Use W.all(feed, v) when we want guaranteed agreement regardless of 3rd pusher's stale post!
  const agreeAll = (multBps = 11500n) => {
    const up = (lim() * multBps) / 10000n, far = mark() * 5n, v = up < far ? up : far; // not up to PushFeed's highest price, where the mark would stop
    W.all(feed, v);
    lastAgg = now();
    crank();
  };
  const leave = (want: bigint) => {
    let left = want;
    for (const s of shorts) {
      if (left <= 0n) break;
      let q = abs(size(s));
      if (q === 0n) continue;
      if (q > left) q = left;
      const r = W.fast(s, { buys: true, qty: q, ro: true }, { px: mark() });
      if (r.ok) left -= q; else bad(`leave:${r.code}`);
    }
    parts++;
  };

  const top = P0 * BigInt(RUN);
  // Phase 1: push pool past 20% stop
  leave((BigInt(Math.floor(PA * Number(pool()))) * U) / mark());
  while (!W.book(p).closeWinners && mark() < top) {
    toSlot(lastAgg + GAP);
    agreeAll(11500n);
  }
  stopAt = `stop@x${(Number(mark())/1e8).toFixed(1)}(${lossOf().toFixed(1)}%)`;
  toSlot(nextLook);

  // Phase 2: slice-and-jump right after each keeper look
  let iters = 0;
  const finalMark = (top * 85n) / 100n;
  while (mark() < top && sum(shorts) > 0n && iters++ < 20_000) {
    if (pos() !== 0n) {
      if (!W.book(p).closeWinners) { toSlot(lastAgg + GAP); agreeAll(11500n); }
      toSlot(nextLook);
      continue;
    }
    if (val(sum(shorts)) < REGROW) {
      toSlot(lastAgg + GAP);
      agreeAll(11500n);
      continue;
    }
    // Wait until the next agreement pays in full AND land right on a keeper look
    const ready = Math.max(now(), lastAgg + GAP);
    while (nextLook < ready) toSlot(nextLook);
    toSlot(nextLook); // keeper JUST ran; nextLook is now now() + KEEP
    if (val(sum(shorts)) < REGROW || pos() !== 0n) continue;
    // Near the end of the run, exit 100% of shorts for the final blow!
    const isFinal = mark() >= finalMark;
    const chunk = isFinal ? sum(shorts) : BigInt(Math.floor(PB * Number(sum(shorts))));
    if (chunk <= 0n) break;
    const m0 = mark(), p0 = pool();
    leave(chunk);
    if (KEEP >= 3) {
      tick1();
      agreeAll(11500n); // what it pays
      const m1 = mark();
      if (KEEP >= 10 && now() < nextLook - 1) {
        toSlot(nextLook - 1);
        agreeAll(11500n); // Extra (KEEP-2)/1500 jump BEFORE keeper returns!
      }
      if (LOG) console.log(`  part ${parts}${isFinal?"(FINAL)":""} KEEP=${KEEP}: m ${f(m0)}->${f(m1)}->${f(mark())} (+${((Number(mark())/Number(m0)-1)*100).toFixed(2)}%) pool $${f(p0)}->$${f(pool())} lost=${lossOf().toFixed(2)}%`);
    } else {
      agreeAll(11500n);
    }
    toSlot(nextLook);
    if (isFinal) break;
  }
  for (let i = 0; i < 4 && pos() !== 0n; i++) toSlot(nextLook);
  W.settle();
  const out = all.reduce((a, s) => a + W.money(s.pfl), 0n);
  console.log(`CHASE keeper every ${KEEP} x${RUN} PB=${PB} REGROW=${REGROW}: ${stopAt} pool=$${f(start)}->$${f(pool())} LOST=${lossOf().toFixed(2)}% attackerPnL=$${f(out - put)} parts=${parts} op21=${n21} op16=${n16} op23=${n23} op22=${n22} mark=x${(Number(mark())/1e8).toFixed(1)} slots=${W.slot} conserved=${W.conserved()} ${JSON.stringify(no)}`);
}
