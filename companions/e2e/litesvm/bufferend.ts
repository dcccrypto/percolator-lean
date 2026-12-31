/**
 * The loss buffer at the end of a market, on the real programs: who gets the buffer's part of the fees when somebody resolves first (BE1), a buffer that losses have
 * brought down to one unit (BE2), shares that are given up while fees wait (BE3), a staker who asks to leave before anybody pays the fees out (BE4), the way out of a market that has ended (BE5), a creator's token account that is not theirs any more (BE6), and whoever was first in and leaves (BE7). With Core baf7946f, InsuranceModule 9c4d01fa and Launcher 3d3419e8 the rows
 * marked (red before) fail. The rows that say so count the vault's money (`conserved`).
 */
import { PublicKey } from "@solana/web3.js";
import { AuthorityType, createSetAuthorityInstruction } from "@solana/spl-token";
import { OrderWorld, type GPool, type Seat } from "./orderworld.js";
import { TOKEN, U, ACTIVE, WINDDOWN, RESOLVED, check, finish } from "./world.js";
import type { Launch } from "./launcherworld.js";
import * as rc from "../../client/risk.js";
import * as C from "../../core2/index.js";

/** each case alone: one that stops half way says so, and the next ones still run (on the launch's files the first refusal hid all that came after it) */
const guard = (id: string, f: () => void) => { try { f(); } catch (e) { check(`${id}.runs-to-the-end (red before)`, false, String((e as Error).message).split("\n")[0]); } };
const P = 100n * U, SHUT = 508, WORTH = 516, usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`, part = (f: bigint, bps: bigint) => (f * bps) / 10_000n;
type Staker = ReturnType<OrderWorld["stake"]>;
const world = (open = false) => { const W = new OrderWorld(open ? { open: true } : undefined); W.fourParts(W.rc); return W; };
const lpMoney = (W: OrderWorld, k: PublicKey) => { const x = C.parsePortfolio(W.data(k)); return x.capital + x.totalLockedMm; };
const shares = (W: OrderWorld, l: Launch) => C.parseInsPool(W.data(l.pool)).totalShares;
const forfeit = (W: OrderWorld, l: Launch, s: Staker) => C.insForfeit(W.insurance, { pool: l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, market: l.market.publicKey });
/** asks for everything, waits, and takes it: what arrived */
const leave = (W: OrderWorld, s: Staker): bigint => { W.wait(151); W.must(s.ask(s.shares()), [s.k]); W.wait(1501); const had = W.balance(s.tok); W.must(s.take(s.shares()), [s.k]); return W.balance(s.tok) - had; };
const trades = (W: OrderWorld, s: Seat, n: number, qty: bigint, px = P) => { const k = s.pool.src.key; /* the pushers go on posting: an opening finds their price young */ if (W.slot - W.feedOf(k).publishSlot > 60n) { W.wait(1); W.all(k, px); } for (let i = 0; i < n; i++) for (const buys of [true, false]) { const r = W.fast(s, { buys, qty, ro: !buys }, { px }); if (!r.ok) throw new Error(`order ${i}: ${r.code}`); } };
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
  guard("BE1.case-1", () => { // the usual order: paid out first, resolved then
    const { W, p, M, alice, f, buf } = start(); W.must(W.windDownIx(M)); const b = W.of(M, "buffer"); W.must(W.distributeIx(p.l, W.payees(p.l))); const got = W.of(M, "buffer") - b; W.must(W.resolveIx(M));
    const out = leave(W, alice); check("BE1.paid-out-then-resolved", f > 0n && got === buf && out >= 1_000n * U + buf - 2_000n && W.conserved(), `fees ${usd(f)}, buffer ${usd(got)}, staker ${usd(out)}`);
  });
  guard("BE1.case-2", () => { // the creator does it all in one transaction, with the resolve in front
    const { W, p, M, alice, f, buf, lp } = start(); W.beforeLock(p.rcfg); const bob = p.l.creator, tok = W.token(bob.publicKey, 0n), b = W.of(M, "buffer"), had = lpMoney(W, p.lp);
    const s = W.must([W.windDownIx(M), W.resolveIx(M), W.distributeIx(p.l, W.payees(p.l)), rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: bob.publicKey, destTok: tok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: M, amount: lp })], [bob]);
    const got = W.of(M, "buffer") - b, his = lpMoney(W, p.lp) + W.balance(tok) - had, out = leave(W, alice);
    check("BE1.resolved-first-in-one-transaction (red before)", W.of(M, "status") === BigInt(RESOLVED) && got === buf && his === lp && out >= 1_000n * U + buf - 2_000n && W.conserved(), `${s.bytes} bytes; fees ${usd(f)}, buffer ${usd(got)} of ${usd(buf)}, the creator's pool ${usd(his)} of ${usd(lp)}, staker ${usd(out)}`);
  });
  guard("BE1.case-3", () => { // nobody has a stake: the part goes where it always went, and the market can be closed
    const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), M = p.l.market.publicKey, t = W.sit(p, 10_000n * U); trades(W, t, 2, 50n * U); W.wait(Number(W.of(M, "maxStaleness")) + 1);
    W.must([W.windDownIx(M), W.resolveIx(M), W.distributeIx(p.l, W.payees(p.l))]); check("BE1.without-a-staker-the-buffer-stays-empty", W.of(M, "buffer") === 0n && W.of(M, "rewardAccrued") === 0n && W.conserved()); W.must(W.closeMarketIx(M, p.l.creator.publicKey)); check("BE1.and-the-market-closes", W.get(M) === null);
  });
}

// ================================================================ BE2: a buffer of one unit takes no deposit at a price that breaks its count of shares
guard("BE2.case-1", () => {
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
});

guard("BE2.case-2", () => { // 1,999 shares for one unit: a deposit here would shut the pool behind itself, with nothing lost (upstream #486)
  const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), l = p.l, M = l.market.publicKey, alice = W.stake(l, 10n * U); W.stake(l, 999n);
  W.patch(W.vault, (b) => b.writeBigUInt64LE(b.readBigUInt64LE(64) - W.of(M, "buffer") + 1n, 64)); W.setMarket(M, { buffer: 1n }); W.must(forfeit(W, l, alice), [alice.k]);
  const at = `${shares(W, l)} shares, ${W.of(M, "buffer")} unit`, eve = W.staker(l, 100n * U), put = [eve.new_, eve.put()]; W.refused(`BE2.just-below-the-thousandth-is-below (red before #486): ${at}`, put, [eve.receipt, eve.k], SHUT);
  W.must(W.payIx(24, M, seatless(W).kp.publicKey, lastTok!, 1n), [lastKp!]); const r = W.send(put, [eve.receipt, eve.k]); check("BE2.one-more-unit-opens-it", r.ok, `${r.code}`);
  for (const x of [10_000n, 100n * U, 1_000n * U]) { const c = W.staker(l, x), q = W.send([c.new_, c.put()], [c.receipt, c.k]); check(`BE2.nobody-is-shut-out-behind-a-deposit-${usd(x)}`, q.ok && shares(W, l) <= 1_000n * W.of(M, "buffer") && W.conserved(), `${q.code}`); }
});

// ================================================================ BE3: nobody gives up shares while fees wait for them
{
  const wiped = (fees: bigint) => { // a market of an open dex: a short goes broke and takes the whole buffer
    const W = world(true), l = W.live(W.feed(0x71, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 100n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey;
    const alice = W.stake(l, 1_000n * U), eve = W.stake(l, 20_000n), long = W.owner(5_000n * U), short = W.owner(1_050n * U); W.trade(M, long, short, 50n * U);
    for (let i = 0; i < 60 && W.of(M, "markPrice") < 150n * U; i++) { W.wait(2); W.price(l, 150n * U); } W.must(C.liquidatePortfolio(W.core, { dex: W.dex, portfolio: short.pfl, markets: [M] }));
    if (W.of(M, "buffer") !== 0n || W.of(M, "status") !== BigInt(WINDDOWN)) throw new Error("the buffer is not used up");
    const real = W.of(M, "rewardAccrued"); W.patch(W.vault, (b) => b.writeBigUInt64LE(b.readBigUInt64LE(64) + fees - real, 64)); W.setMarket(M, { rewardAccrued: fees }); return { W, l, M, alice, eve };
  };
  guard("BE3.case-1", () => { const { W, l, M, alice } = wiped(1_100n * U), buf = part(1_100n * U, 1600n);
    W.refused("BE3.no-forfeit-while-fees-wait (red before)", forfeit(W, l, alice), [alice.k], WORTH);
    W.refused("BE3.not-behind-the-payout-either", [W.distributeIx(l, W.payees(l)), forfeit(W, l, alice)], [alice.k], WORTH);
    W.must(W.distributeIx(l, W.payees(l))); const out = leave(W, alice); check("BE3.the-staker-has-the-fees", W.of(M, "status") === BigInt(WINDDOWN) && out >= (buf * 99n) / 100n && W.conserved(), `${usd(out)} of ${usd(buf)}`); });
  guard("BE3.case-2", () => { const { W, l, alice, eve } = wiped(0n); W.must(forfeit(W, l, alice), [alice.k]); W.must(forfeit(W, l, eve), [eve.k]); check("BE3.no-fees-then-a-forfeit-works", alice.shares() === 0n && eve.shares() === 0n && shares(W, l) === 1_000n && W.conserved()); });
  guard("BE3.case-3", () => { // fees of which the shares' part is less than one unit hold up nobody
    const { W, l, eve } = wiped(40_000n); W.must(forfeit(W, l, eve), [eve.k]); check("BE3.crumbs-hold-up-nobody", eve.shares() === 0n && W.conserved()); });
}

// ================================================================ BE4: a keeper that sleeps: the staker asks to leave while fees wait, and somebody pays them out afterwards
for (const ended of [false, true]) {
  const start = () => { const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), M = p.l.market.publicKey, alice = W.stake(p.l, 1_000n * U), t = W.sit(p, 10_000n * U); trades(W, t, 10, 50n * U);
    if (ended) { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must([W.windDownIx(M), W.resolveIx(M)]); } else W.wait(151); return { W, p, M, alice, buf: part(W.of(M, "rewardAccrued"), 1600n) }; };
  const when = ended ? "after-the-end" : "in-a-running-market", take = (W: OrderWorld, a: Staker, front: Parameters<OrderWorld["must"]>[0][] = []) => { const had = W.balance(a.tok); W.must([...(front as never[]), a.take(a.shares())] as never, [a.k]); return W.balance(a.tok) - had; };
  guard("BE4.case-1", () => { const { W, p, M, alice, buf } = start(); W.must(alice.ask(alice.shares()), [alice.k]); W.must(W.distributeIx(p.l, W.payees(p.l))); W.wait(1501); const out = take(W, alice);
    check(`BE4.asked-first-paid-out-later-${when} (red before)`, buf > 0n && out >= 1_000n * U + buf - 2_000n && W.of(M, "buffer") < 2_000n && W.conserved(), `the staker has ${usd(out)}, ${usd(W.of(M, "buffer"))} stays behind for ever`); });
  guard("BE4.case-2", () => { const { W, p, alice, buf } = start(); W.must(alice.ask(alice.shares()), [alice.k]); W.wait(1501); const out = take(W, alice, [W.distributeIx(p.l, W.payees(p.l)) as never]);
    check(`BE4.the-staker-pays-out-in-front-of-the-withdrawal-${when} (red before)`, out >= 1_000n * U + buf - 2_000n && W.conserved(), usd(out)); });
  guard("BE4.case-3", () => { const { W, p, alice, buf } = start(); W.must([W.distributeIx(p.l, W.payees(p.l)), alice.ask(alice.shares())], [alice.k]); W.wait(1501); const out = take(W, alice);
    check(`BE4.or-in-front-of-the-request-${when}`, out >= 1_000n * U + buf - 2_000n && W.conserved(), usd(out)); });
  guard("BE4.case-4", () => { // fees of trades after the request go to those who stay: the limit is what the stake and the waiting fees were worth
    const { W, p, M, alice } = start(); if (!ended) { const cap = W.of(M, "buffer") + W.of(M, "rewardAccrued"); W.must(alice.ask(alice.shares()), [alice.k]); W.must(W.payIx(24, M, seatless(W, 5_000n * U).kp.publicKey, lastTok!, 5_000n * U), [lastKp!]); W.wait(1501); const out = take(W, alice);
      check("BE4.a-gain-after-the-request-is-not-paid-with-it", out <= cap && out >= cap - 2_000n && W.conserved(), `${usd(out)} of ${usd(W.of(M, "buffer") + out)}`); } void p; });
}

// ================================================================ BE5: a market that has ended pays everybody their part, and the last one leaves nothing behind that nobody can ever take
{
  const start = () => { const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), M = p.l.market.publicKey, alice = W.stake(p.l, 1_000n * U); return { W, p, M, alice, t: W.sit(p, 10_000n * U) }; };
  const end = (W: OrderWorld, M: PublicKey, resolve = true) => { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(resolve ? [W.windDownIx(M), W.resolveIx(M)] : [W.windDownIx(M)]); };
  const take = (W: OrderWorld, s: Staker, n = s.shares()) => { const had = W.balance(s.tok); W.must(s.take(n), [s.k]); return W.balance(s.tok) - had; };
  const NOBODY = 2_000n; // what the 1,000 shares that nobody holds own of $1,000, rounded up
  guard("BE5.case-1", () => { for (const how of ["resolved", "winding-down"]) { // nothing waits when they ask; trades bring fees after that; then the market ends
    const { W, p, M, alice, t } = start(); W.wait(151); W.must(alice.ask(alice.shares()), [alice.k]); const cap = W.of(M, "buffer"); trades(W, t, 10, 50n * U); end(W, M, how === "resolved"); W.wait(1501);
    const buf = part(W.of(M, "rewardAccrued"), 1600n); W.must(W.distributeIx(p.l, W.payees(p.l))); const out = take(W, alice), left = W.of(M, "buffer"), note = `the staker has ${usd(out)}, ${usd(left)} stays behind`;
    if (how === "resolved") check("BE5.the-last-one-gets-the-fees-of-after-the-request (red before)", buf > U && out >= cap + buf - NOBODY && left < NOBODY && W.conserved(), note);
    else check("BE5.but-not-while-a-loss-can-still-come", out <= cap && left >= buf && W.conserved(), note); // whoever has asked may leave at any moment, and does not earn as well
  } });
  guard("BE5.case-2", () => { // two have asked: both get the same, whoever goes first
    const { W, p, M, alice, t } = start(), bob = W.stake(p.l, 1_000n * U); W.wait(151); for (const s of [alice, bob]) W.must(s.ask(s.shares()), [s.k]); const cap = W.of(M, "buffer") / 2n; trades(W, t, 10, 50n * U); end(W, M); W.wait(1501);
    const buf = part(W.of(M, "rewardAccrued"), 1600n); W.must(W.distributeIx(p.l, W.payees(p.l))); const a = take(W, alice), b = take(W, bob);
    check("BE5.two-get-the-same-whoever-goes-first (red before)", a >= cap + buf / 2n - NOBODY && b >= a - NOBODY && b <= a + NOBODY && W.of(M, "buffer") < 2n * NOBODY && W.conserved(), `${usd(a)}, ${usd(b)}, ${usd(W.of(M, "buffer"))} stays behind`);
  });
  guard("BE5.case-3", () => { // the same for a request for a part
    const { W, p, M, alice, t } = start(); W.wait(151); const half = alice.shares() / 2n; W.must(alice.ask(half), [alice.k]); const cap = W.of(M, "buffer") / 2n; trades(W, t, 10, 50n * U); end(W, M); W.wait(1501);
    const all = W.of(M, "buffer") + part(W.of(M, "rewardAccrued"), 1600n); W.must(W.distributeIx(p.l, W.payees(p.l))); const a = take(W, alice, half), b = leave(W, alice);
    check("BE5.half-now-and-the-rest-later (red before)", a > cap && a + b >= all - NOBODY && W.conserved(), `${usd(a)} + ${usd(b)} of ${usd(all)}`);
  });
  guard("BE5.case-4", () => { // the last gain is claimed after they have asked: what the market still holds becomes fees only then
    const W = world(true), l = W.live(W.feed(0x72, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 50n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey, alice = W.stake(l, 1_000n * U), long = W.owner(5_000n * U), short = W.owner(5_000n * U);
    W.trade(M, long, short, 20n * U); for (let i = 0; i < 10 && W.of(M, "markPrice") < 105n * U; i++) { W.wait(2); W.price(l, 105n * U); } W.wait(1501); W.must(W.windDownIx(M)); for (const o of [long, short]) { W.refresh(o); W.must(W.clearIx(M, o.pfl)); }
    W.donate(8, M, 100n * U); W.must(W.resolveIx(M)); W.must(W.distributeIx(l, W.payees(l))); const cap = W.of(M, "buffer"); W.must(alice.ask(alice.shares()), [alice.k]); W.wait(1501); W.must(W.claimIx(M, long.pfl)); const f = W.of(M, "rewardAccrued"); W.must(W.distributeIx(l, W.payees(l)));
    const out = take(W, alice); check("BE5.what-the-last-claim-sets-free-too (red before)", f >= 100n * U && out >= cap + part(f, 1600n) - NOBODY && W.of(M, "buffer") < NOBODY && W.conserved(), `fees ${usd(f)}, staker ${usd(out)}, ${usd(W.of(M, "buffer"))} stays behind`);
  });
  guard("BE5.case-5", () => { // nobody can come in at the end and take a part of it
    const { W, p, M, t } = start(); trades(W, t, 1, 50n * U); end(W, M, false); const eve = W.staker(p.l, 1_000n * U), put = [eve.new_, eve.put()], by = [eve.receipt, eve.k]; W.refused("BE5.no-stake-in-a-market-that-winds-down", put, by, 101);
    W.must(W.resolveIx(M)); W.refused("BE5.no-stake-in-a-resolved-market", put, by, 101);
  });
}

// ================================================================ BE6: a creator who gives their token account away does not hold up the payout
guard("BE6.case-1", () => {
  const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), M = p.l.market.publicKey, alice = W.stake(p.l, 1_000n * U), t = W.sit(p, 10_000n * U); trades(W, t, 2, 50n * U); const buf = part(W.of(M, "rewardAccrued"), 1600n), had = W.of(M, "buffer"), to = W.payees(p.l);
  W.must(createSetAuthorityInstruction(to.creator, p.l.creator.publicKey, AuthorityType.AccountOwner, W.admin.publicKey), [p.l.creator]);
  W.refused("BE6.not-to-an-account-that-is-not-the-creators", W.distributeIx(p.l, to), [], 908); W.must(W.distributeIx(p.l, { ...to, creator: W.token(p.l.creator.publicKey, 0n) }));
  check("BE6.any-other-account-of-theirs-does", W.of(M, "buffer") === had + buf && leave(W, alice) >= 1_000n * U + buf - 2_000n && W.conserved());
});
// ================================================================ BE7: whoever was first in cannot shut the fees off for those who stay
guard("BE7.case-1", () => { for (const [gift, stake] of [[1_000n * U, 900n * U], [1_000n * U, 60n * U], [50n * U, 40n * U]] as [bigint, bigint][]) { // the creator is first in with $0.02, gives money, lets others in, and leaves with 95 % of the gift
  const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), M = p.l.market.publicKey, eve = W.stake(p.l, 20_000n); W.donate(24, M, gift); W.stake(p.l, stake); const before = shares(W, p.l), back = leave(W, eve);
  trades(W, W.sit(p, 10_000n * U), 5, 50n * U); const buf = part(W.of(M, "rewardAccrued"), 1600n), had = W.of(M, "buffer"); W.must(W.distributeIx(p.l, W.payees(p.l))); const got = W.of(M, "buffer") - had;
  check(`BE7.a-gift-of-${usd(gift)}-taken-back-leaves-the-fees-to-the-${usd(stake)}-that-stay (red before)`, before >= 20_000n && got === buf && W.conserved(), `${before} shares, then ${shares(W, p.l)}; the creator has ${usd(back)} back; buffer ${usd(got)} of ${usd(buf)}`);
} });
// ================================================================ BE8: a gift of $0.001 before the first stake locks 2,000 shares (a limit that docs/buffer-exits.md states)
guard("BE8.case-1", () => { for (const dollar of [false, true]) {
  const W = world(), p = W.user(50_000n * U, { tradeFeeBps: 50n, maxOi: 5_000n * U }), M = p.l.market.publicKey; W.donate(24, M, 1_000n); leave(W, W.stake(p.l, 1_001n)); const left = shares(W, p.l), s = dollar ? W.stake(p.l, 1n * U) : null;
  trades(W, W.sit(p, 10_000n * U), 5, 50n * U); const buf = part(W.of(M, "rewardAccrued"), 1600n), had = W.of(M, "buffer"); W.must(W.distributeIx(p.l, W.payees(p.l))); const got = W.of(M, "buffer") - had;
  if (!s) check("BE8.the-fees-go-to-a-buffer-that-nobody-owns", left === 2_000n && buf > 0n && got === buf && W.conserved(), `${left} shares left, all locked; buffer ${usd(got)}`);
  else { const out = leave(W, s); check("BE8.a-dollar-staked-first-gets-them-back", got === buf && out >= 1n * U + (buf * 997n) / 1000n && W.conserved(), `${usd(out)} for $1 and ${usd(buf)} of fees`); }
} });
finish("bufferend");
