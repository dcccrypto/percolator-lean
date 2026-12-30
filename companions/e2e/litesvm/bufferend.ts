/**
 * The loss buffer at the end of a market, on the real programs: who gets the buffer's part of the fees when somebody resolves first (BE1), a buffer that losses have
 * brought down to one unit (BE2), shares that are given up while fees wait (BE3), and a staker who asks to leave before anybody pays the fees out (BE4). With Core baf7946f, InsuranceModule 9c4d01fa and Launcher 3d3419e8 the rows
 * marked (red before) fail. The money of the vault is counted after every step.
 */
import { PublicKey } from "@solana/web3.js";
import { OrderWorld, type GPool, type Seat } from "./orderworld.js";
import { TOKEN, U, ACTIVE, WINDDOWN, RESOLVED, check, finish } from "./world.js";
import type { Launch } from "./launcherworld.js";
import * as rc from "../../client/risk.js";
import * as C from "../../core2/index.js";

const P = 100n * U, SHUT = 508, WORTH = 516, usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`, part = (f: bigint, bps: bigint) => (f * bps) / 10_000n;
type Staker = ReturnType<OrderWorld["stake"]>;
const world = (open = false) => { const W = new OrderWorld(open ? { open: true } : undefined); W.fourParts(W.rc); return W; };
const lpMoney = (W: OrderWorld, k: PublicKey) => { const x = C.parsePortfolio(W.data(k)); return x.capital + x.totalLockedMm; };
const shares = (W: OrderWorld, l: Launch) => C.parseInsPool(W.data(l.pool)).totalShares;
const forfeit = (W: OrderWorld, l: Launch, s: Staker) => C.insForfeit(W.insurance, { pool: l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, market: l.market.publicKey });
/** asks for everything, waits, and takes it: what arrived */
const leave = (W: OrderWorld, s: Staker): bigint => { W.wait(151); W.must(s.ask(s.shares()), [s.k]); W.wait(1501); const had = W.balance(s.tok); W.must(s.take(s.shares()), [s.k]); return W.balance(s.tok) - had; };
const trades = (W: OrderWorld, s: Seat, n: number, qty: bigint, px = P) => { for (let i = 0; i < n; i++) for (const buys of [true, false]) { const r = W.fast(s, { buys, qty, ro: !buys }, { px }); if (!r.ok) throw new Error(`order ${i}: ${r.code}`); } };
/** a stranger with `n` units in a token account of theirs */
let lastTok: PublicKey | undefined, lastKp: Seat["kp"] | undefined;
const seatless = (W: OrderWorld, n = 1n) => { const o = W.owner(1n); lastKp = o.kp; lastTok = W.token(o.kp.publicKey, n); return o; };
if (process.env.SHOW) console.log(JSON.stringify(new OrderWorld().hashes));

// ================================================================ BE1: whoever resolves first does not decide who gets the fees
{
  const start = () => {
    const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), M = p.l.market.publicKey, alice = W.stake(p.l, 1_000n * U), t = W.sit(p, 10_000n * U);
    trades(W, t, 10, 50n * U); W.wait(Number(W.of(M, "maxStaleness")) + 1); const f = W.of(M, "rewardAccrued"); return { W, p, M, alice, f, buf: part(f, 1600n), lp: f - part(f, 2000n) - 2n * part(f, 1600n) };
  };
  { // the usual order: paid out first, resolved then
    const { W, p, M, alice, f, buf } = start(); W.must(W.windDownIx(M)); const b = W.of(M, "buffer"); W.must(W.distributeIx(p.l, W.payees(p.l))); const got = W.of(M, "buffer") - b; W.must(W.resolveIx(M));
    const out = leave(W, alice); check("BE1.paid-out-then-resolved", f > 0n && got === buf && out >= 1_000n * U + buf - 2_000n && W.conserved(), `fees ${usd(f)}, buffer ${usd(got)}, staker ${usd(out)}`);
  }
  { // the creator does it all in one transaction, with the resolve in front
    const { W, p, M, alice, f, buf, lp } = start(); W.beforeLock(p.rcfg); const bob = p.l.creator, tok = W.token(bob.publicKey, 0n), b = W.of(M, "buffer"), had = lpMoney(W, p.lp);
    const s = W.must([W.windDownIx(M), W.resolveIx(M), W.distributeIx(p.l, W.payees(p.l)), rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: bob.publicKey, destTok: tok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: M, amount: lp })], [bob]);
    const got = W.of(M, "buffer") - b, his = lpMoney(W, p.lp) + W.balance(tok) - had, out = leave(W, alice);
    check("BE1.resolved-first-in-one-transaction (red before)", W.of(M, "status") === BigInt(RESOLVED) && got === buf && his === lp && out >= 1_000n * U + buf - 2_000n && W.conserved(), `${s.bytes} bytes; fees ${usd(f)}, buffer ${usd(got)} of ${usd(buf)}, the creator's pool ${usd(his)} of ${usd(lp)}, staker ${usd(out)}`);
  }
  { // nobody has a stake: the part goes where it always went, and the market can be closed
    const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), M = p.l.market.publicKey, t = W.sit(p, 10_000n * U); trades(W, t, 2, 50n * U); W.wait(Number(W.of(M, "maxStaleness")) + 1);
    W.must([W.windDownIx(M), W.resolveIx(M), W.distributeIx(p.l, W.payees(p.l))]); check("BE1.without-a-staker-the-buffer-stays-empty", W.of(M, "buffer") === 0n && W.of(M, "rewardAccrued") === 0n && W.conserved()); W.must(W.closeMarketIx(M, p.l.creator.publicKey)); check("BE1.and-the-market-closes", W.get(M) === null);
  }
}

// ================================================================ BE2: a buffer of one unit takes no deposit at a price that breaks its count of shares
{
  const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), l = p.l, M = l.market.publicKey; W.stake(l, 1n * U);
  { const s = W.staker(l, 10n * U), r = W.send([s.new_, s.put()], [s.receipt, s.k]); check("BE2.a-healthy-pool-takes-a-deposit", r.ok, `${r.code}`); }
  // a seat goes broke, and its debt leaves one unit in the buffer
  const have = W.of(M, "buffer"), qty = 10n * U, to = 30n * U, seat = W.sit(p, (qty * P * 60n) / (100n * U)); if (!W.fast(seat, { buys: true, qty }, { px: P }).ok) throw new Error("open");
  const top = (qty * (P - to)) / U - (have - 1n) - W.money(seat.pfl); if (top > 0n) W.must(W.payIx(6, seat.pfl, seat.kp.publicKey, W.token(seat.kp.publicKey, top), top), [seat.kp]);
  for (let i = 0; i < 600 && W.of(M, "markPrice") > to; i++) { W.wait(10); W.all(p.src.key, to); W.crankUser(p); }
  W.must(C.liquidatePortfolio(W.core, { dex: W.dex, portfolio: seat.pfl, markets: [M] })); W.must(rc.syncRec(W.rc, { cfg: p.rcfg, takerPortfolio: seat.pfl, market: M })); W.must(W.refreshOf(p.lp)); W.must(W.clearIx(M, p.lp)); W.look(p);
  const total = shares(W, l); check("BE2.one-unit-is-left-and-the-market-is-active", W.of(M, "buffer") === 1n && W.of(M, "status") === BigInt(ACTIVE) && total > 1_000n, `${total} shares`);
  const eve = W.staker(l, 1n * U); W.refused("BE2.no-deposit-at-that-price (red before)", [eve.new_, eve.put()], [eve.receipt, eve.k], SHUT);
  // the fees open it again, and nobody has to do more than the usual payout
  const f = W.of(M, "rewardAccrued"); W.must(W.distributeIx(l, W.payees(l))); const now = W.of(M, "buffer"); check("BE2.the-fees-fill-it", now === 1n + part(f, 1600n) && now >= shares(W, l) / 1000n, `${usd(now)} for ${shares(W, l)} shares`);
  for (const a of [10_000n, 100n * U, 1_000n * U]) { const s = W.staker(l, a), r = W.send([s.new_, s.put()], [s.receipt, s.k]); check(`BE2.then-it-takes-${usd(a)}`, r.ok && W.conserved(), `${r.code}`); }
  check("BE2.the-count-of-shares-stays-small", shares(W, l) < 1n << 50n, `${shares(W, l)}`);
}

{ // 1,999 shares for one unit: a deposit here would shut the pool behind itself, with nothing lost (upstream #486)
  const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), l = p.l, M = l.market.publicKey, alice = W.stake(l, 10n * U); W.stake(l, 999n);
  W.patch(W.vault, (b) => b.writeBigUInt64LE(b.readBigUInt64LE(64) - W.of(M, "buffer") + 1n, 64)); W.setMarket(M, { buffer: 1n }); W.must(forfeit(W, l, alice), [alice.k]);
  const at = `${shares(W, l)} shares, ${W.of(M, "buffer")} unit`, eve = W.staker(l, 100n * U), put = [eve.new_, eve.put()]; W.refused(`BE2.just-below-the-thousandth-is-below (red before #486): ${at}`, put, [eve.receipt, eve.k], SHUT);
  W.must(W.payIx(24, M, seatless(W).kp.publicKey, lastTok!, 1n), [lastKp!]); const r = W.send(put, [eve.receipt, eve.k]); check("BE2.one-more-unit-opens-it", r.ok, `${r.code}`);
  for (const x of [10_000n, 100n * U, 1_000n * U]) { const c = W.staker(l, x), q = W.send([c.new_, c.put()], [c.receipt, c.k]); check(`BE2.nobody-is-shut-out-behind-a-deposit-${usd(x)}`, q.ok && shares(W, l) <= 1_000n * W.of(M, "buffer") && W.conserved(), `${q.code}`); }
}

// ================================================================ BE3: nobody gives up shares while fees wait for them
{
  const wiped = (fees: bigint) => { // a market of an open dex: a short goes broke and takes the whole buffer
    const W = world(true), l = W.live(W.feed(0x71, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 100n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey;
    const alice = W.stake(l, 1_000n * U), eve = W.stake(l, 20_000n), long = W.owner(5_000n * U), short = W.owner(1_050n * U); W.trade(M, long, short, 50n * U);
    for (let i = 0; i < 60 && W.of(M, "markPrice") < 150n * U; i++) { W.wait(2); W.price(l, 150n * U); } W.must(C.liquidatePortfolio(W.core, { dex: W.dex, portfolio: short.pfl, markets: [M] }));
    if (W.of(M, "buffer") !== 0n || W.of(M, "status") !== BigInt(WINDDOWN)) throw new Error("the buffer is not used up");
    const real = W.of(M, "rewardAccrued"); W.patch(W.vault, (b) => b.writeBigUInt64LE(b.readBigUInt64LE(64) + fees - real, 64)); W.setMarket(M, { rewardAccrued: fees }); return { W, l, M, alice, eve };
  };
  { const { W, l, M, alice } = wiped(1_100n * U), buf = part(1_100n * U, 1600n);
    W.refused("BE3.no-forfeit-while-fees-wait (red before)", forfeit(W, l, alice), [alice.k], WORTH);
    W.refused("BE3.not-behind-the-payout-either", [W.distributeIx(l, W.payees(l)), forfeit(W, l, alice)], [alice.k], WORTH);
    W.must(W.distributeIx(l, W.payees(l))); const out = leave(W, alice); check("BE3.the-staker-has-the-fees", W.of(M, "status") === BigInt(WINDDOWN) && out >= (buf * 99n) / 100n && W.conserved(), `${usd(out)} of ${usd(buf)}`); }
  { const { W, l, alice, eve } = wiped(0n); W.must(forfeit(W, l, alice), [alice.k]); W.must(forfeit(W, l, eve), [eve.k]); check("BE3.no-fees-then-a-forfeit-works", alice.shares() === 0n && eve.shares() === 0n && shares(W, l) === 1_000n && W.conserved()); }
  { // fees of which the shares' part is less than one unit hold up nobody
    const { W, l, eve } = wiped(40_000n); W.must(forfeit(W, l, eve), [eve.k]); check("BE3.crumbs-hold-up-nobody", eve.shares() === 0n && W.conserved()); }
}

// ================================================================ BE4: a keeper that sleeps: the staker asks to leave while fees wait, and somebody pays them out afterwards
for (const ended of [false, true]) {
  const start = () => { const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), M = p.l.market.publicKey, alice = W.stake(p.l, 1_000n * U), t = W.sit(p, 10_000n * U); trades(W, t, 10, 50n * U);
    if (ended) { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must([W.windDownIx(M), W.resolveIx(M)]); } else W.wait(151); return { W, p, M, alice, buf: part(W.of(M, "rewardAccrued"), 1600n) }; };
  const when = ended ? "after-the-end" : "in-a-running-market", take = (W: OrderWorld, a: Staker, front: Parameters<OrderWorld["must"]>[0][] = []) => { const had = W.balance(a.tok); W.must([...(front as never[]), a.take(a.shares())] as never, [a.k]); return W.balance(a.tok) - had; };
  { const { W, p, M, alice, buf } = start(); W.must(alice.ask(alice.shares()), [alice.k]); W.must(W.distributeIx(p.l, W.payees(p.l))); W.wait(1501); const out = take(W, alice);
    check(`BE4.asked-first-paid-out-later-${when} (red before)`, buf > 0n && out >= 1_000n * U + buf - 2_000n && W.of(M, "buffer") < 2_000n && W.conserved(), `the staker has ${usd(out)}, ${usd(W.of(M, "buffer"))} stays behind for ever`); }
  { const { W, p, alice, buf } = start(); W.must(alice.ask(alice.shares()), [alice.k]); W.wait(1501); const out = take(W, alice, [W.distributeIx(p.l, W.payees(p.l)) as never]);
    check(`BE4.the-staker-pays-out-in-front-of-the-withdrawal-${when} (red before)`, out >= 1_000n * U + buf - 2_000n && W.conserved(), usd(out)); }
  { const { W, p, alice, buf } = start(); W.must([W.distributeIx(p.l, W.payees(p.l)), alice.ask(alice.shares())], [alice.k]); W.wait(1501); const out = take(W, alice);
    check(`BE4.or-in-front-of-the-request-${when}`, out >= 1_000n * U + buf - 2_000n && W.conserved(), usd(out)); }
  { // fees of trades after the request go to those who stay: the limit is what the stake and the waiting fees were worth
    const { W, p, M, alice } = start(); if (!ended) { const cap = W.of(M, "buffer") + W.of(M, "rewardAccrued"); W.must(alice.ask(alice.shares()), [alice.k]); W.must(W.payIx(24, M, seatless(W, 5_000n * U).kp.publicKey, lastTok!, 5_000n * U), [lastKp!]); W.wait(1501); const out = take(W, alice);
      check("BE4.a-gain-after-the-request-is-not-paid-with-it", out <= cap && out >= cap - 2_000n && W.conserved(), `${usd(out)} of ${usd(W.of(M, "buffer") + out)}`); } void p; }
}
finish("bufferend");
