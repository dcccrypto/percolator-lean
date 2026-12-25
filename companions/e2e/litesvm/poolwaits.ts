/**
 * The buffer pool of a launched market: it always has waiting times, and the Launcher pays it only while somebody holds a share.
 * launcher.so beside the real Core, InsuranceModule and FeedRelay. Before: with waits of 0 a stranger was in the pool for one transaction and
 * took most of the fees, or stepped out of a loss; fees paid before the first deposit belonged to nobody and the market could not be closed.
 */
import { PublicKey } from "@solana/web3.js";
import { check, finish, alias, withKey, U } from "./world.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import * as LC from "../../client/launcher.js";
import * as C from "../../core2/index.js";

const E = LC.LERR, P = 100_000_000n, W = new LauncherWorld(), A = W.feed(1), WAIT = 505, usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`;
const total = (l: Launch) => C.parseInsPool(W.data(l.pool)).totalShares, buffer = (l: Launch) => W.of(l.market.publicKey, "buffer");
const MIN_SHARES = 20_000n; // Launcher.lean, MIN_POOL_SHARES
/** a trade of 10 contracts: fees of 1 % of $1,000 wait in the market */
const fees = (l: Launch, a = W.owner(10_000n * U), b = W.owner(10_000n * U)) => { W.trade(l.market.publicKey, a, b, 10n * U); return W.of(l.market.publicKey, "rewardAccrued"); };
/** pays out; what the protocol, the creator and the buffer got */
const pay = (l: Launch, t = W.payees(l)) => {
  const p = W.balance(t.protocol), c = W.balance(t.creator), b = buffer(l), s = W.must(W.distributeIx(l, t));
  return { protocol: W.balance(t.protocol) - p, creator: W.balance(t.creator) - c, buffer: buffer(l) - b, cu: s.cu };
};
const split = (f: bigint) => ({ p: (f * 3000n) / 10_000n, b: (f * 2000n) / 10_000n });

// ================================================================ the waits are part of every launcher and every launch
{
  const cfg = () => { const V = new LauncherWorld({ init: false }); V.set(V.lcfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), V.launcher); V.set(V.registry.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), V.launcher); return V; };
  for (const [c, d, good] of [[0n, 0n, false], [149n, 1500n, false], [150n, 1499n, false], [0n, 1500n, false], [150n, 0n, false], [150n, 1500n, true], [150n, 4500n, true]] as [bigint, bigint, boolean][]) {
    const V = cfg(), ix = V.initIx({ bufCooldown: c, bufDelay: d }), S = [V.lcfg, V.registry, V.admin];
    if (good) check(`PW1.launcher-with-waits-${c}-${d}`, V.send(ix, S).ok); else V.refused(`PW1.launcher-with-waits-${c}-${d}`, ix, S, E.badParams);
  }
  check("PW1.the-client-knows-them", LC.MIN_BUF_COOLDOWN === 150n && LC.MIN_BUF_DELAY === 1500n);
  // a cfg made before the rule, with waits below it: the pool address of the launch fits it, and the launch is refused all the same
  for (const [c, d] of [[0n, 0n], [149n, 1500n], [150n, 1499n]] as [bigint, bigint][]) {
    const V = new LauncherWorld(), F = V.feed(1); V.patch(V.lcfg.publicKey, (b) => { b.writeBigUInt64LE(c, 224); b.writeBigUInt64LE(d, 232); }); V.pool.cooldown = c; V.pool.delay = d;
    const q = LC.parseLauncherCfg(V.data(V.lcfg.publicKey)); if (q.bufCooldown !== c || q.bufDelay !== d) throw new Error("offset");
    const l = V.prepare(V.plan(F, 1)); V.refused(`PW2.launch-on-an-old-cfg-${c}-${d}`, V.launchIx(l), V.signers(l), E.badParams);
  }
}

// ================================================================ nobody in the pool: the buffer's part goes to the protocol, and the market can be closed
{
  // no pool account yet
  W.post(A, P); const q = W.plan(A, 1); W.must([...W.accountIxs(q), W.launchIx(q)], W.signers(q)); W.markets.push(q.market.publicKey); W.set(q.oracleCfg.publicKey, Buffer.alloc(352), W.relay);
  W.must(W.oracleIx(q), [q.oracleCfg]); W.wait(1); W.price(q, P); const f = fees(q);
  try {
  const r = pay(q), s = split(f);
  check("PW3.no-pool-yet", W.get(q.pool) === null && r.protocol === s.p + s.b && r.creator === f - s.p - s.b && r.buffer === 0n && W.conserved(), `${usd(f)}: protocol ${usd(r.protocol)}, creator ${usd(r.creator)}, ${r.cu} CU`);
  W.lamports(q.pool, 1_000_000); const f1 = fees(q), r1 = pay(q); check("PW3.lamports-on-the-address-are-no-pool", r1.buffer === 0n && r1.protocol === split(f1).p + split(f1).b);
  } catch (e: any) { check("PW3.a-payout-without-a-pool-lands", false, String(e.message).slice(0, 80)); }
}
{
  W.post(A, P); const l = W.live(A, 1), a = W.owner(10_000n * U), b = W.owner(10_000n * U), f = fees(l, a, b), r = pay(l), s = split(f);
  check("PW4.empty-pool", total(l) === 0n && r.protocol === s.p + s.b && r.creator === f - s.p - s.b && r.buffer === 0n && buffer(l) === 0n && W.conserved(), `protocol ${usd(r.protocol)}`);
  // the first depositor finds no pot: his share is what he put in, less the locked 1,000 atoms
  const x = W.stake(l, 5n * U); check("PW4.the-first-share-is-worth-the-deposit", buffer(l) === 5n * U && x.shares() === 5n * U - 1000n && total(l) === 5n * U, `${usd(buffer(l))} in the buffer`);
  // everybody leaves; the locked shares stay, and they earn nothing
  W.wait(151); W.must(x.ask(x.shares()), [x.k]); W.wait(1500); W.post(A, P); W.must(x.take(x.shares()), [x.k]);
  check("PW5.everybody-left", total(l) === 1000n && buffer(l) === 1000n && W.balance(x.tok) === 5n * U - 1000n, `${total(l)} shares, ${buffer(l)} atoms`);
  W.price(l, P); const f2 = fees(l, a, b), r2 = pay(l); check("PW5.the-locked-shares-earn-nothing", r2.buffer === 0n && r2.protocol === split(f2).p + split(f2).b && W.conserved(), `buffer ${usd(r2.buffer)}`);
}
{ // a market whose pool nobody ever used can be closed after fees were paid out of it; before, the buffer kept them for good
  W.post(A, P); const l = W.live(A, 1), M = l.market.publicKey, a = W.owner(10_000n * U), b = W.owner(10_000n * U); fees(l, a, b);
  W.wait(601); W.must(W.windDownIx(M)); const f = W.of(M, "rewardAccrued"), r = pay(l); check("PW6.the-same-in-the-wind-down", f > 0n && r.buffer === 0n && r.protocol === split(f).p + split(f).b, usd(r.buffer));
  W.trade(M, b, a, 10n * U, 0n, true); W.must(W.resolveIx(M)); if (W.of(M, "rewardAccrued") > 0n) pay(l);
  const s = W.send(W.closeMarketIx(M, l.creator.publicKey)); check("PW6.the-market-closes", s.ok && W.get(M) === null, `${s.code}`); if (s.ok) W.markets = W.markets.filter((k) => !k.equals(M));
}

// ================================================================ somebody in the pool: he is paid, and nobody can be there for one transaction
{
  W.post(A, P); const l = W.live(A, 1), x = W.stake(l, 100n * U), t = W.payees(l), a = W.owner(10_000n * U), b = W.owner(10_000n * U), f = fees(l, a, b), s = split(f);
  const r = pay(l, t); check("PW7.a-holder-is-paid", r.buffer === s.b && r.protocol === s.p && r.creator === f - s.p - s.b && W.conserved(), `buffer ${usd(r.buffer)}, ${r.cu} CU`);
  // the fee grab: a big deposit, the payout and the exit in one transaction
  fees(l, a, b); const eve = W.staker(l, 5000n * U), sh = (5000n * U * total(l)) / buffer(l);
  W.refused("PW8.in-and-out-in-one-transaction", [eve.new_, eve.put(), W.distributeIx(l, t), eve.take(sh)], [eve.receipt, eve.k], WAIT);
  W.refused("PW8.not-with-a-request-either", [eve.new_, eve.put(), W.distributeIx(l, t), eve.ask(sh), eve.take(sh)], [eve.receipt, eve.k], null);
  // the loss dodge: whoever is in cannot step out for one transaction
  W.wait(151); W.refused("PW9.no-exit-without-a-request", x.take(x.shares()), [x.k], null); W.must(x.ask(x.shares()), [x.k]); W.refused("PW9.not-in-the-same-moment", x.take(x.shares()), [x.k], null);
  W.wait(1499); W.refused("PW9.not-one-slot-early", x.take(x.shares()), [x.k], null); W.wait(1); const had = W.balance(x.tok); W.must(x.take(x.shares()), [x.k]);
  check("PW9.after-the-wait-he-has-his-money", W.balance(x.tok) - had >= 100n * U - 2000n, usd(W.balance(x.tok) - had));
}
{ // a stranger puts the smallest deposit in first: he does not switch the payouts on, and the next holder is not diluted
  W.post(A, P); const l = W.live(A, 1), a = W.owner(10_000n * U), b = W.owner(10_000n * U), x = W.stake(l, 1001n); check("PW7.one-share", x.shares() === 1n && total(l) === 1001n);
  const f = fees(l, a, b), r = pay(l); check("PW7.a-cent-is-no-pool", r.buffer === 0n && r.protocol === split(f).p + split(f).b, usd(r.buffer));
  W.stake(l, MIN_SHARES - 1002n); const f1 = fees(l, a, b), r1 = pay(l); check("PW7.one-below", total(l) === MIN_SHARES - 1n && r1.buffer === 0n && r1.protocol === split(f1).p + split(f1).b, `${total(l)} shares`);
  W.stake(l, 1n); const f2 = fees(l, a, b), r2 = pay(l); check("PW7.at-the-line", total(l) === MIN_SHARES && r2.buffer === split(f2).b, `${total(l)} shares`);
}
// a stranger is first in with one share and gives the buffer money, so that the shares of everybody after him are dear
for (const [gift, later] of [[1_010_000n, 1000n * U], [50n * U, 1000n * U], [5n * U, 100n * U]] as [bigint, bigint][]) {
  W.post(A, P); const l = W.live(A, 1); W.stake(l, 1001n); W.donate(24, l.market.publicKey, gift); W.stake(l, later); const f = fees(l), r = pay(l);
  check(`PW7.a-gift-of-${usd(gift)}-does-not-stop-the-fees-of-${usd(later)}`, r.buffer === split(f).b && r.protocol === split(f).p, `${total(l)} shares, buffer ${usd(r.buffer)} of ${usd(split(f).b)}`);
}
{ // one holder leaves while fees come in: what he may not take goes to those who stay, here a deposit of $1 that never leaves (docs/launcher-known-limits.md, 8)
  W.post(A, P); const l = W.live(A, 1), a = W.owner(10_000n * U), b = W.owner(10_000n * U), seed = W.stake(l, U), x = W.stake(l, 100n * U), n = x.shares();
  W.wait(151); W.must(x.ask(n), [x.k]); W.post(A, P); W.price(l, P); const f = fees(l, a, b); pay(l); W.wait(1500); const had = W.balance(x.tok); W.must(x.take(n), [x.k]);
  const his = W.balance(x.tok) - had, left = buffer(l), seeds = (left * seed.shares()) / total(l);
  check("PW7.who-asked-earns-nothing-more", his <= 100n * U && his >= 100n * U - 2n, usd(his)); check("PW7.the-rest-has-an-owner", left === U + split(f).b + (100n * U - his) && left - seeds <= left / 900n, `${usd(left)}, of the seed ${usd(seeds)}`);
}
{ // a pool that a loss has emptied still has holders: fees fill it again
  W.post(A, P); const l = W.live(A, 1); W.stake(l, 10n * U); const f = fees(l); W.setMarket(l.market.publicKey, { buffer: 0n }); const r = pay(l); check("PW7.an-emptied-pool-is-paid", r.buffer === split(f).b, usd(r.buffer));
  W.setMarket(l.market.publicKey, { buffer: 10n * U + r.buffer });
}

// ================================================================ the account of the pool is checked
{
  W.post(A, P); const l = W.live(A, 1), other = W.live(A, 1), t = W.payees(l); W.stake(other, 100n * U); fees(l); const ix = () => W.distributeIx(l, t), at = 12;
  W.refused("PW10.pool-of-another-market", withKey(ix(), at, other.pool), [], E.badBufferAuth); W.refused("PW10.any-other-account", withKey(ix(), at, new PublicKey(Buffer.alloc(32, 9))), [], E.badBufferAuth);
  { const i = ix(); i.keys.pop(); W.refused("PW10.the-old-account-list", i, [], "NotEnoughAccountKeys"); } W.refused("PW10.alias", alias(ix(), at, at - 1), [], null);
  { const k = l.pool, o = W.get(k)!; W.set(k, Buffer.concat([o.data, Buffer.alloc(8)]), W.insurance); W.refused("PW10.pool-of-another-size", ix(), [], E.badBufferAuth); W.set(k, Buffer.from(o.data), W.insurance); }
  check("PW10.then-it-pays", pay(l, t).protocol > 0n);
}
check("PW.vault-holds-what-the-records-say", W.conserved());
finish("poolwaits");
