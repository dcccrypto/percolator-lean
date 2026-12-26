/**
 * How money can be lost on a market with a pusher feed: the figures that docs/risk-known-limits.md (points 1 and 2) and docs/launcher-known-limits.md (8) give to whoever puts money in.
 * These are limits that we state, not faults that a program should refuse. A row fails when a figure on a page is no longer true, or when money is made or lost beside the books.
 * From the runs of the attacker and risk seats of the review of 24 Dec 2026.
 */
import { check, finish, U, type Owner } from "./world.js";
import { UserWorld, type User } from "./userworld.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

const usd = (x: bigint) => Number(x) / 1e6, near = (id: string, got: bigint, want: number, tol = 1) => check(id, Math.abs(usd(got) - want) <= tol, `${usd(got).toFixed(2)}, the page says ${want}`);
const start = (pool: bigint, cap: bigint, maxOi?: bigint) => { const W = new UserWorld(), f = W.newFeed(cap); W.all(f, U); const u = W.userMarket(f, pool, maxOi ? { maxOi } : {}); W.wait(1); return { W, u }; };
const equity = (W: UserWorld, o: { pfl: any }) => { if (W.marketsOf(o.pfl).length) W.send(W.refreshIx(o as Owner)); return W.equity(o as Owner); };
const go = (W: UserWorld, u: User, p: bigint) => { for (let n = 0; W.mark(u) !== p && n < 4000; n++) { W.wait(5); W.all(u.feed, p); W.crankUser(u); } };
const closeBroke = (W: UserWorld, u: User, pfl: any) => W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: pfl, markets: [W.mkt(u)] }));

// ================================================================ somebody moves the token's own price up by a quarter and back, and trades with the pool at every turn
{
  const cap = 20_000n * U, { W, u } = start(50_000n * U, cap, cap), a = W.owner(100_000n * U), lp = { pfl: u.lp }, a0 = W.equity(a), s0 = W.slot, hi = (U * 125n) / 100n, left: bigint[] = [];
  const size = (p: bigint) => { const e = (equity(W, lp) * 95n) / 100n, c = (cap * 97n) / 100n; return ((e < c ? e : c) * U) / p; };
  const most = (long: boolean, p: bigint) => { let q = size(p), s = W.open(u, a, long, q); for (let i = 0; !s.ok && i < 40; i++) s = W.open(u, a, long, (q = (q * 9n) / 10n)); return s.ok; };
  let refused = 0; for (let c = 0; c < 12 && (left.at(-1) ?? 50_000n * U) > 2_500n * U; c++) { if (!most(true, U)) refused++; go(W, u, hi); W.close(u, a); if (!most(false, hi)) refused++; go(W, u, U); W.close(u, a); left.push(equity(W, lp)); }
  check("PUMP.the-gate-refuses-none-of-it", refused === 0); near("PUMP.after-one-round", left[0], 41_619); near("PUMP.at-the-end", left.at(-1)!, 1_882); check("PUMP.in-less-than-an-hour", W.slot - s0 < 9_000n, `${left.length} rounds, ${W.slot - s0} slots`);
  check("PUMP.money", W.conserved(), `he made ${usd(equity(W, a) - a0)}`);
}

// ================================================================ two stolen pusher keys of three: the gate compares the mark with the price that they post
{
  const { W, u } = start(50_000n * U, 20_000n * U), a = W.owner(20_000n * U), e0 = W.equity(a), two = (p: bigint) => [p, p, null], hold = (p: bigint, n: number) => W.run(u, n, () => two(p));
  hold(3n * U, 700); const top = W.mark(u); check("TWO.the-mark-follows-them", top > (15n * U) / 10n, `mark ${usd(top)}`); const far = W.open(u, a, false, 1_000n * U); check("TWO.shut-while-they-post-far-away", !far.ok, `${far.code}`);
  W.wait(1); W.posts(u.feed, two(top)); W.wait(1); W.crankUser(u); const m = W.mark(u); W.wait(1); W.posts(u.feed, two(m)); const s = W.open(u, a, false, 1_000n * U); check("TWO.open-when-they-post-the-mark", s.ok, s.ok ? "landed" : `refused with ${s.code}`);
  hold(U, 900); const c = W.close(u, a); check("TWO.they-win-from-the-pool", c.ok && equity(W, a) - e0 > 500n * U, `he made ${usd(equity(W, a) - e0)} on 1,000 contracts`); check("TWO.money", W.conserved());
}

// ================================================================ how fast and how old the price can be
{
  const { W, u } = start(50_000n * U, 20_000n * U), a = W.owner(20_000n * U), lim = () => W.feedOf(u.feed).limPrice; W.crankUser(u);
  W.wait(90); const old = W.open(u, a, true, U); check("AGE.the-pool-opens-on-a-price-of-90-slots", old.ok, old.ok ? "landed" : `refused with ${old.code}`); W.wait(11); const gone = W.open(u, a, true, U); check("AGE.not-on-one-of-101", !gone.ok, `${gone.code}`);
  W.all(u.feed, U); W.wait(1); W.all(u.feed, U); const l0 = lim(); for (let i = 0; i < 150; i++) { W.wait(1); W.all(u.feed, 3n * U); } check("LIMIT.a-post-every-slot", lim() > (l0 * 1_100n) / 1_000n && lim() <= (l0 * 1_052n * 1_052n) / 1_000_000n, `${l0} to ${lim()} in 150 slots`);
  for (let i = 0; i < 30; i++) { W.wait(30); W.all(u.feed, 3n * U); } const m0 = W.mark(u); for (let i = 0; i < 75; i++) { W.wait(2); W.all(u.feed, 3n * U); W.crankUser(u); } check("LIMIT.a-mark-that-nobody-cranked-goes-a-tenth-at-once-and-then-no-faster-than-the-feed", W.mark(u) > (m0 * 115n) / 100n && W.mark(u) <= (m0 * 1_100n * 1_106n) / 1_000_000n, `${m0} to ${W.mark(u)} in 150 slots`);
}

// ================================================================ a record at the pool without a position behind it, used after a jump
for (const mode of ["held", "old-record", "synced"]) {
  const N = 5_000n * U, { W, u } = start(50_000n * U, 20_000n * U), a = W.owner(10_000n * U), b = W.owner(10_000n * U), lp = { pfl: u.lp }, t0 = W.equity(a) + W.equity(b), l0 = equity(W, lp), fall = (U * 80n) / 100n;
  W.must([W.checkIx(u), W.orderIx(u, a, true, N)], [a.kp]);
  if (mode === "held") W.must([W.checkIx(u), W.orderIx(u, b, false, N)], [b.kp]); else { W.trade(W.mkt(u), b, a, N); W.must([W.checkIx(u), W.orderIx(u, b, false, rc.U64_MAX, true)], [b.kp]); check(`REC.${mode}.nobody-holds-anything`, !W.marketsOf(a.pfl).length && !W.marketsOf(b.pfl).length && W.oi(u) === 0n); }
  W.run(u, 100, () => [U, U, U]); if (mode === "synced") W.must(rc.syncRec(W.rc, { cfg: u.rcfg, takerPortfolio: a.pfl, market: W.mkt(u) }));
  W.wait(5); W.all(u.feed, fall); W.crankUser(u); const x = W.open(u, W.owner(10_000n * U), false, U); check(`REC.${mode}.the-gate-is-shut`, !x.ok && String(x.code) === "1034", `${x.code}`);
  if (mode !== "held") W.trade(W.mkt(u), a, b, N, 0n);
  const s = W.send(W.orderIx(u, a, false, rc.U64_MAX, true), [a.kp]); check(`REC.${mode}.${mode === "synced" ? "refused" : "closes-at-the-old-mark"}`, mode === "synced" ? !s.ok && String(s.code) === "1031" : s.ok, s.ok ? "landed" : `refused with ${s.code}`);
  go(W, u, fall); const made = equity(W, a) + equity(W, b) - t0, lost = l0 - equity(W, lp); near(`REC.${mode}.he-makes`, made, mode === "held" ? 890 : mode === "synced" ? -120 : 880); near(`REC.${mode}.the-pool-loses`, lost, mode === "synced" ? -95 : 910); check(`REC.${mode}.money`, W.conserved());
}

// ================================================================ what the insurance pool pays when broke accounts are closed late
for (const [every, left] of [[12, 4_998.2], [40, 4_217.86], [0, 0]]) {
  const { W, u } = start(10_000n * U, 40_000n * U, 40_000n * U), a = W.owner(50_000n * U); W.stake(u.l, 5_000n * U); W.must([W.checkIx(u), W.orderIx(u, a, true, 9_000n * U)], [a.kp]);
  let closed = false; for (let i = 1; i < 700 && !closed; i++) { W.wait(5); W.all(u.feed, 6n * U); W.crankUser(u); if (every && i % every === 0) closed = closeBroke(W, u, u.lp).ok; } if (!closed) closeBroke(W, u, u.lp);
  near(`LATE.the-pool-goes-broke.closed-${every ? `within-${every}-cranks` : "at-the-end"}`, W.of(W.mkt(u), "buffer"), left); check(`LATE.${every}.money`, W.conserved());
}
for (const [late, left] of [[1, 4_563], [3, 4_119], [10, 2_750]]) {
  const { W, u } = start(50_000n * U, 40_000n * U, 40_000n * U), M = W.mkt(u), low = U / 20n, q = 20_000n * U; W.stake(u.l, 5_000n * U); W.wait(5); W.all(u.feed, low); W.crankUser(u);
  let long: Owner | null = null, short: Owner | null = null, broke = -1;
  for (let i = 0; i < 1_000 && W.mark(u) > (U * 6n) / 100n && W.of(M, "status") === 0n && W.of(M, "buffer") > 0n; i++) {
    if (!long) { const need = (q * W.mark(u)) / U; long = W.owner((need * 207n) / 1_000n); short = W.owner((need * 400n) / 1_000n); W.must(W.tradeIx(M, long, short, q), [long.kp, short.kp]); broke = -1; }
    W.wait(5); W.all(u.feed, low); W.crankUser(u); if (!W.send(W.refreshIx(long)).ok && broke < 0) broke = 0;
    if (broke >= 0 && broke++ >= late && closeBroke(W, u, long.pfl).ok) { W.send(W.refreshIx(short!)); W.send(W.clearIx(M, short!.pfl)); long = short = null; }
  }
  near(`CRASH.closed-${late}-cranks-late`, W.of(M, "buffer"), left); check(`CRASH.${late}.money`, W.conserved());
}
finish("poolloss");
