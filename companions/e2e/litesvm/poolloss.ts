/**
 * How money can be lost on a market with a pusher feed: the figures that docs/risk-known-limits.md (points 1 and 2) and docs/launcher-known-limits.md (8) give to whoever puts money in.
 * These are limits that we state, not faults that a program should refuse. A row fails when a figure on a page is no longer true, or when money is made or lost beside the books.
 * What a price that somebody moves takes from a pool of priced orders is measured in e2e/rw/closed-*.ts and orders-attack.ts. The rows about pools of before (version 7: a pump that
 * empties the pool, a record without a position) went on 26 Dec 2026: the relay moves no mark for such a pool any more (`closed-waits`, accounts.a-pool-of-before).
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
  for (let i = 0; i < 30; i++) { W.wait(30); W.all(u.feed, 3n * U); } const m0 = W.mark(u); for (let i = 0; i < 75; i++) { W.wait(2); W.all(u.feed, 3n * U); W.crankUser(u); } check("LIMIT.a-mark-that-nobody-cranked-goes-fifty-slots-at-once-and-then-at-its-speed", W.mark(u) > (m0 * 112n) / 100n && W.mark(u) <= (m0 * 1_034n * 1_106n) / 1_000_000n, `${m0} to ${W.mark(u)} in 150 slots`);
}

// ================================================================ what the insurance pool pays when broke accounts of an open dex are closed late
for (const [late, left] of [[1, 4_596], [3, 4_151], [10, 2_779]]) {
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
