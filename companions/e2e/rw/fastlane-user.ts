/** The fast lane on a market of a token without a Pyth feed: two pushers sign one transaction that posts to PushFeed, moves the mark towards the limited price and
 *  leaves their own price, with the slot they had seen, for an order that is filled in the same transaction. */
import { Keypair } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { UserWorld, type User } from "@litesvm/userworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
import { fastCrank, parseRelayCfg, RERR } from "../../client/feedrelay.js";

const P = 2n * U, W = new UserWorld(), feed = W.newFeed(20_000n * U); W.all(feed, P); const u: User = W.userMarket(feed, 5000n * U); let ms = 0n;
const pair = (a: bigint, b: bigint, o: { ka?: Keypair; set?: any } = {}) => fastCrank(W.relay, { cfg: u.l.oracleCfg.publicKey, market: W.mkt(u), source: feed, relayPda: u.l.auth, percolator: W.core, set: o.set ?? W.set_, slot: W.slot, timeMs: W.ts * 1000n + ++ms,
  signers: [{ key: (o.ka ?? W.pushers[0]).publicKey, idx: 0, price: a }, { key: W.pushers[1].publicKey, idx: 1, price: b }] });
const cfg = () => parseRelayCfg(W.data(u.l.oracleCfg.publicKey)), z = [W.owner(500n * U), W.owner(500n * U)]; for (const [i, x] of z.entries()) check(`U.seed-${i}`, W.open(u, x, i === 0, U).ok);
W.wait(5); const jump = (P * 105n) / 100n, s = W.send([W.postIx(0, feed, jump), W.postIx(1, feed, jump), pair(jump, jump)], [W.pushers[0], W.pushers[1]]);
check("U.one-transaction", s.ok, s.ok ? `${s.cu} CU, ${s.bytes} B` : `REFUSED ${s.code}\n${s.logs.slice(-6).join("\n")}`); const f = W.feedOf(feed), c = cfg();
check("U.the-feed-sees-the-jump-at-once", f.price === jump, `${f.price}`); // the first post of the pair still meets the old median and starts the limit's count anew, so the limited price sets out with the next transaction
check("U.the-mark-does-not-jump", W.mark(u) === P && f.limPrice === P, `mark ${W.mark(u)}, limited ${f.limPrice}`);
check("U.the-pair's-price-is-kept-for-a-fill", c.fastPx === jump && c.fastSlot === W.slot && c.fastSeen === W.slot, `${c.fastPx}`); check("U.no-opening-while-the-mark-is-behind", !W.open(u, z[0], true, U).ok);
{ W.wait(5); const t = W.send([W.postIx(0, feed, jump), W.postIx(1, feed, jump), pair(jump, jump)], [W.pushers[0], W.pushers[1]]), g = W.feedOf(feed); check("U.the-mark-follows-the-limit", t.ok && g.limPrice === P + (P * 5n) / 1500n && W.mark(u) === g.limPrice, `mark ${W.mark(u)}, limited ${g.limPrice}`); }
{ W.wait(1); const st = Keypair.generate(), q = W.send(pair(P, P, { ka: st }), [st, W.pushers[1]]); check("U.a-stranger-cannot", !q.ok && q.code === RERR.fastSigner, `${q.code}`); }
{ const ks = [0, 1, 2].map(() => Keypair.generate()), s2 = W.newSet(ks), q = W.send(fastCrank(W.relay, { cfg: u.l.oracleCfg.publicKey, market: W.mkt(u), source: feed, relayPda: u.l.auth, percolator: W.core, set: s2, slot: W.slot, timeMs: W.ts * 1000n + 500n, signers: [{ key: ks[0].publicKey, idx: 0, price: P }, { key: ks[1].publicKey, idx: 1, price: P }] }), [ks[0], ks[1]]); check("U.nor-another-set", !q.ok && q.code === RERR.fastSigner, `${q.code}`); }
W.wait(5); check("U.the-plain-crank-still-works", W.crankUser(u).ok); console.log(`NUM a token without a Pyth feed: two posts and the crank in one transaction: ${s.cu} CU, ${s.bytes} B (a third key pays)`);
finish("fastlane-user");
