/**
 * Every way the last fees and the last staker can leave a market (docs/buffer-exits.md), tried in random orders on the real programs. Three stakers, strangers who give and pay out,
 * trades, losses, the end of the market, the claim of the last gain. Two things are asked:
 *   the money, after every step: it moves exactly what the page says (a small model of the page's rules runs beside the programs, to the unit);
 *   the way out, at the end: whoever has shares can leave (pay out; give up what is worth nothing; else ask, wait and take).
 * At the end everybody leaves, and what stays in the buffer is only what the page allows.
 * SEED=n, RUNS=n (default 200 runs from seed 1), STEPS=n.
 */
import { OrderWorld } from "./orderworld.js";
import { U, WINDDOWN, RESOLVED, check, finish } from "./world.js";
import * as C from "../../core2/index.js";

const RUNS = Number(process.env.RUNS ?? 200), SEED = Number(process.env.SEED ?? 1), STEPS = Number(process.env.STEPS ?? 30), P = 100n * U, DEAD = 1_000n, LINE = 2_000n;
const TERMS = { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 50n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n };
type S = { s: ReturnType<OrderWorld["staker"]>; shares: bigint; asked: bigint; most: bigint; unlock: bigint; last: bigint; opened: boolean };
const seen: Record<string, number> = {}, hit = (k: string) => { seen[k] = (seen[k] ?? 0) + 1; };

function run(seed: number): string | null {
  let x = (seed * 2654435761) >>> 0; const rnd = (n: number) => { x ^= x << 13; x >>>= 0; x ^= x >>> 17; x ^= x << 5; x >>>= 0; return x % n; }, pick = <T,>(a: readonly T[]): T => a[rnd(a.length)];
  const W = new OrderWorld({ open: true }); W.fourParts(W.rc); const l = W.live(W.feed(0x40 + (seed % 60), P), 1, TERMS), M = l.market.publicKey, log: string[] = [];
  const long = W.owner(1_000_000n * U), short = W.owner(1_000_000n * U), money = () => [W.of(M, "buffer"), W.of(M, "rewardAccrued")] as const, status = () => Number(W.of(M, "status"));
  const who: S[] = [0, 1, 2].map(() => ({ s: W.staker(l, 1_000_000n * U), shares: 0n, asked: 0n, most: 0n, unlock: 0n, last: 0n, opened: false }));
  let total = 0n, buffer = 0n, locked = 0n; // `locked`: shares that nobody holds: 1,000, and one for each unit that lay there before the first stake
  const fail = (why: string): never => { throw new Error(`${why}\n   ${log.join("; ")}`); };
  const same = (step: string) => { const [b] = money(), t = W.get(l.pool) ? C.parseInsPool(W.data(l.pool)).totalShares : 0n; if (b !== buffer || t !== total) fail(`${step}: buffer ${b} / ${buffer}, shares ${t} / ${total}`); if (!W.conserved()) fail(`${step}: the vault does not add up`); };
  const worth = (v: S, m: bigint) => (total === 0n ? 0n : (v.shares * m) / total);

  const distribute = () => { const [, a] = money(); if (a === 0n) { const r = W.send(W.distributeIx(l, W.payees(l))); if (r.code !== 909) fail(`an empty payout: ${r.code}`); return; } W.must(W.distributeIx(l, W.payees(l))); if (total >= LINE) buffer += process.env.KEEP === "1" && status() === RESOLVED ? 0n : (a * 1600n) / 10_000n; else hit("paid out without a pool"); if (money()[1] !== 0n) fail("fees are left"); };
  const put = (v: S, a: bigint) => {
    const r = W.send(v.opened ? [v.s.put(a, false)] : [v.s.new_, v.s.put(a)], v.opened ? [v.s.k] : [v.s.receipt, v.s.k]);
    const refuse = status() !== 0 ? 101 : total > 0n && (buffer === 0n || (total - 1n) / DEAD >= buffer) ? 508 : null, minted = refuse !== null ? 0n : total === 0n ? a - DEAD : (a * total) / buffer;
    if (refuse !== null) { if (r.code !== refuse) fail(`a stake: ${r.code}, not ${refuse}`); hit(`stake refused ${refuse}`); return; }
    if (minted === 0n) { if (r.ok) fail("a stake for no share"); return; } if (!r.ok) fail(`a stake is refused: ${r.code}`);
    if (total === 0n) { locked = buffer + DEAD; if (buffer > 0n) hit("a gift before the first stake"); } total = total === 0n ? buffer + a : total + minted; buffer += a; v.shares += minted; v.last = W.slot; v.opened = true; hit("stake");
  };
  const ask = (v: S, n: bigint): boolean => {
    const [b, a] = money(), most = total === 0n ? 0n : (n * (b + a)) / total, r = W.send(v.s.ask(n), [v.s.k]), good = v.asked === 0n && n > 0n && n <= v.shares && most > 0n; if (r.ok !== good) fail(`a request: ${r.code}, should ${good ? "work" : "be refused"}`);
    if (good) { v.asked = n; v.most = most; v.unlock = W.slot + 1500n; } return good;
  };
  const cancel = (v: S) => { W.must(C.insCancelWithdraw(W.insurance, { receipt: v.s.receipt.publicKey, owner: v.s.k.publicKey }), [v.s.k]); v.asked = v.most = v.unlock = 0n; };
  const take = (v: S, n: bigint): boolean => {
    const part = total === 0n ? 0n : (n * buffer) / total, lim = v.asked === 0n ? 0n : (n * v.most) / v.asked, over = status() === RESOLVED, pay = over || part <= lim ? part : lim;
    const good = n > 0n && n <= v.asked && W.slot >= v.unlock && W.slot >= v.last + 150n && pay > 0n, had = W.balance(v.s.tok), r = W.send(v.s.take(n), [v.s.k]); if (r.ok !== good) fail(`a withdrawal: ${r.code}, should ${good ? "work" : "be refused"}`);
    if (!good) return false; if (W.balance(v.s.tok) - had !== pay) fail(`paid ${W.balance(v.s.tok) - had}, not ${pay}`);
    if (lim < part) hit(over ? "paid more than the limit after the end" : "the limit holds something back"); if (over && (buffer - pay) * total >= (total - n) * buffer + total) fail("more stays than the part of the others");
    v.most = n === v.asked ? 0n : v.most - lim; v.asked -= n; if (v.asked === 0n) v.unlock = 0n; v.shares -= n; total -= n; buffer -= pay; return true;
  };
  const forfeit = (v: S): boolean => { const [b, a] = money(), good = v.shares > 0n && worth(v, b + a) === 0n, r = W.send(C.insForfeit(W.insurance, { pool: l.pool, receipt: v.s.receipt.publicKey, owner: v.s.k.publicKey, market: M }), [v.s.k]); if (r.ok !== good) fail(`giving up: ${r.code}, should ${good ? "work" : "be refused"}`); if (good) { total -= v.shares; v.shares = v.asked = v.most = v.unlock = 0n; hit("given up"); } return good; };
  /** the page's rule for everybody, from any state: pay out, then give up what is worth nothing, or ask, wait, pay out and take */
  const leave = (v: S) => {
    if (v.shares === 0n) return; if (money()[1] > 0n) distribute(); same("before leaving"); if (worth(v, buffer) === 0n) { if (!forfeit(v)) fail("cannot give up"); return; }
    if (v.asked > 0n && (v.asked < v.shares || rnd(2) || (v.asked * v.most) / v.asked === 0n)) cancel(v); if (v.asked === 0n && !ask(v, v.shares)) fail("cannot ask");
    W.wait(1501); if (money()[1] > 0n) distribute(); if (!take(v, v.shares)) fail("CANNOT LEAVE");
  };

  const trade = () => { if (status() !== 0) return; const q = BigInt(1 + rnd(40)) * U; W.wait(2); W.price(l, (P * BigInt(95 + rnd(11))) / 100n); if (W.send(W.tradeIx(M, long, short, q), [long.kp, short.kp]).ok) hit("trade"); };
  const loss = () => { if (status() === RESOLVED || buffer === 0n) return; const to = pick([0n, 1n, buffer / 1000n, buffer / 2n]); if (to >= buffer) return; W.patch(W.vault, (b) => b.writeBigUInt64LE(b.readBigUInt64LE(64) - (buffer - to), 64)); W.setMarket(M, { buffer: to }); buffer = to; hit(to === 0n ? "all lost" : "a loss"); };
  const end = () => {
    if (status() === 0) { W.wait(1501); W.must(W.windDownIx(M)); hit("winds down"); return; }
    if (status() === WINDDOWN) { for (const o of [long, short]) if (W.leg(o.pfl, M) >= 0) { W.refresh(o); W.must(W.clearIx(M, o.pfl)); } W.must(W.resolveIx(M)); hit("resolved"); return; }
    for (const o of [long, short]) if (W.leg(o.pfl, M) >= 0) { W.must(W.claimIx(M, o.pfl)); hit("claimed"); return; }
  };
  const gift = () => { const a = pick([1n, 2n, 1000n, 50n * U, 1000n * U]); if (status() === RESOLVED) hit("a gift after the end"); W.donate(24, M, a); buffer += a; };
  const given = () => { if (status() === RESOLVED) return; W.donate(8, M, pick([5n, 3n * U, 100n * U])); hit("insurance given"); };
  try {
    for (let i = 0; i < STEPS; i++) {
      const n = i === 0 && rnd(6) === 0 ? 85 : i < 3 ? 0 : rnd(100), asked = who.filter((w) => w.asked > 0n), v = n >= 64 && n < 76 && asked.length ? pick(asked) : pick(who); let what: string; // it begins with stakes
      if (n < 18) { const a = pick([1_001n, 20_000n, 3n * U, 900n * U, 20_000n * U]); what = `stake ${a}`; put(v, a); }
      else if (n < 30) { what = "trade"; trade(); }
      else if (n < 34) { what = "the price moves"; if (status() === 0) { W.wait(20); W.price(l, (P * BigInt(90 + rnd(21))) / 100n); } }
      else if (n < 46) { what = "pay out"; distribute(); }
      else if (n < 60) { const k = pick([v.shares, v.shares, v.shares / 2n + 1n]); what = `ask ${k}`; if (v.opened) ask(v, k); }
      else if (n < 64) { what = "cancel"; if (v.asked > 0n) cancel(v); }
      else if (n < 76) { const k = pick([v.asked, v.asked, v.asked / 2n + 1n]); what = `take ${k}`; if (v.opened && total > 0n) take(v, k); }
      else if (n < 80) { what = "give up"; if (v.opened && v.shares > 0n) forfeit(v); }
      else if (n < 84) { what = "a loss"; loss(); }
      else if (n < 88) { what = "a gift"; gift(); }
      else if (n < 90) { what = "insurance given"; given(); }
      else if (n < 95) { const k = pick([1, 151, 1501, 1501]); what = `wait ${k}`; W.wait(k); }
      else { what = "one step to the end"; if (i > STEPS / 2) end(); }
      log.push(`${who.indexOf(v)}: ${what}`); same(what);
    }
    // everybody leaves, in any order; half of the runs end the market first
    const first = rnd(2) === 1; if (first) while (status() !== RESOLVED || [long, short].some((o) => W.leg(o.pfl, M) >= 0)) end();
    const order = [...who].sort(() => rnd(3) - 1); for (const v of order) { log.push(`${who.indexOf(v)} leaves`); leave(v); same("leaving"); }
    if (who.some((v) => v.shares > 0n)) fail("somebody is still in"); if (total !== locked) fail(`${total} shares are left, ${locked} are locked`);
    while (status() !== RESOLVED || [long, short].some((o) => W.leg(o.pfl, M) >= 0)) end(); if (money()[1] > 0n) distribute(); same("at the end");
    if (["rewardAccrued", "insurance", "realizedPool", "totalPosPnl"].some((f) => W.of(M, f) !== 0n)) fail("something else is left in the market");
    // the market of a config that keeps is never closed
    if (buffer === 0n) { if (process.env.KEEP !== "1") W.must(W.closeMarketIx(M, l.creator.publicKey)); else if (W.send(W.closeMarketIx(M, l.creator.publicKey), []).ok) fail("a market that keeps was closed"); hit("the market closes"); } else hit("the buffer keeps something"); return null;
  } catch (e) { return (e as Error).message; }
}

const MUST = ["stake", "trade", "claimed", "given up", "a gift before the first stake", "a gift after the end", "insurance given", "a loss", "all lost", "stake refused 508", "stake refused 101", "the limit holds something back", "paid more than the limit after the end", "paid out without a pool", "the market closes"];
const bad: string[] = []; for (let i = SEED; i < SEED + RUNS; i++) { const r = run(i); if (r) { bad.push(`seed ${i}: ${r}`); if (bad.length > 4) break; } }
for (const b of bad) console.log("BAD " + b);
check(`EX.every-order-leads-out (${RUNS} from seed ${SEED})`, bad.length === 0, bad[0]?.split("\n")[0] ?? ""); console.log("met:", JSON.stringify(seen)); if (RUNS >= 200) check("EX.every-case-of-the-page-came-up", MUST.every((k) => seen[k]), MUST.filter((k) => !seen[k]).join(", ")); finish("exits");
