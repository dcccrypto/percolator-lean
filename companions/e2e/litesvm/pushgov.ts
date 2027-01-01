/**
 * Who may change what in PushFeed, and what a change does to a market that is running on the feed: keys, limits, pauses, closing a feed.
 * push_feed.so beside the real Core, FeedRelay, Launcher and RiskController. Every right is also tried by those who do not have it.
 */
import { Keypair, PublicKey } from "@solana/web3.js";
import { check, finish, U, type Owner } from "./world.js";
import { UserWorld, type User } from "./userworld.js";
import * as PF from "../../client/pushfeed.js";

const E = PF.PFERR, DAY = 216_000n, P0 = 1_000_000n, CAP = 100_000n * U, D = PF.DEFAULT_PARAMS;
const world = () => { const W = new UserWorld(), stranger = Keypair.generate(), creator = Keypair.generate(); for (const k of [stranger, creator]) W.lamports(k.publicKey, 10_000_000_000); return { W, stranger, creator, A: W.pfAdmin, G: W.pfGuardian, pf: W.pf, set: W.set_ }; };
const setOf = (W: UserWorld, k = W.set_) => PF.parseSet(W.data(k)), rootOf = (W: UserWorld) => PF.parseRoot(W.data(PF.deriveRoot(W.pf)[0]));
const same = (a: PF.Params, b: PF.Params) => (Object.keys(a) as (keyof PF.Params)[]).every((k) => a[k] === b[k]);

// ================================================================ limits: tighter at once, looser after a day
{
  const { W, stranger, A, G, pf, set } = world(), tight: PF.Params = { ...D, maxAgeSlots: 60n, bandBps: 30n }, T = (by: Keypair, params = tight) => PF.tighten(pf, { set, admin: by.publicKey, params });
  for (const [who, k] of [["stranger", stranger], ["guardian", G], ["pusher", W.pushers[0]], ["pauser", W.pausers[0]]] as [string, Keypair][]) W.refused(`G1.tighten-by-${who}`, T(k), [k], E.notAdmin);
  for (const f of ["maxAgeSlots", "maxAgeSecs", "maxFutureSecs", "bandBps", "confCapBps"] as const) W.refused(`G1.tighten-cannot-loosen-${f}`, T(A, { ...D, [f]: D[f] + 1n }), [A], E.notTighter);
  W.refused("G1.no-quorum-of-all-keys", T(A, { ...D, k: 3n }), [A], E.badKeys, "one key down must not stop the feed");
  W.refused("G1.not-below-the-smallest-band", T(A, { ...D, bandBps: 9n }), [A], E.badParams);
  W.must(PF.proposeSetParams(pf, { set, admin: A.publicKey, params: { ...D, bandBps: 100n } }), [A]); W.must(T(A), [A]);
  check("G1.the-admin-tightens-at-once", same(setOf(W).params, tight) && same(setOf(W).prev, D)); check("G1.and-a-waiting-change-is-gone", setOf(W).pending.kind === 0);
  for (const [who, k] of [["stranger", stranger], ["admin", A], ["pusher", W.pushers[0]]] as [string, Keypair][]) W.refused(`G2.revert-by-${who}`, PF.revertTighten(pf, { set, guardian: k.publicKey }), [k], E.notGuardian);
  W.must(PF.revertTighten(pf, { set, guardian: G.publicKey }), [G]); check("G2.the-guardian-puts-them-back", same(setOf(W).params, D));

  const loose = { ...D, bandBps: 100n }, propose = (k: Keypair) => PF.proposeSetParams(pf, { set, admin: k.publicKey, params: loose }), apply = PF.applySet(pf, { set });
  W.refused("G3.nothing-to-apply", apply, [], E.noPending);
  for (const [who, k] of [["stranger", stranger], ["guardian", G]] as [string, Keypair][]) W.refused(`G3.propose-by-${who}`, propose(k), [k], E.notAdmin);
  W.refused("G3.not-over-the-largest-band", PF.proposeSetParams(pf, { set, admin: A.publicKey, params: { ...D, bandBps: 101n } }), [A], E.badParams);
  W.must(propose(A), [A]); W.refused("G3.one-change-at-a-time", propose(A), [A], E.pendingBusy); W.refused("G3.not-at-once", apply, [], E.tooEarly); W.wait(DAY - 1n); W.refused("G3.not-one-slot-early", apply, [], E.tooEarly);
  W.refused("G3.cancel-by-a-stranger", PF.cancelSet(pf, { set, signer: stranger.publicKey }), [stranger], E.notGuardian);
  W.must(PF.cancelSet(pf, { set, signer: G.publicKey }), [G]); W.wait(1); W.refused("G3.the-guardian-stopped-it", apply, [], E.noPending); W.refused("G3.nothing-to-cancel", PF.cancelSet(pf, { set, signer: G.publicKey }), [G], E.noPending);
  W.must(propose(A), [A]); W.wait(DAY + 7n * DAY); W.refused("G3.too-late", apply, [], E.expired); W.must(PF.cancelSet(pf, { set, signer: A.publicKey }), [A]);
  W.must(propose(A), [A]); W.wait(DAY + 7n * DAY - 1n); W.must(apply); check("G3.anybody-applies-it-after-a-day", same(setOf(W).params, loose) && setOf(W).pending.kind === 0);
}

// ================================================================ keys
{
  const { W, stranger, A, G, pf, set } = world(), feed = W.newFeed(CAP), fresh = Keypair.generate(); W.lamports(fresh.publicKey, 1_000_000_000);
  const add = (idx: number, k = fresh.publicKey, by = A) => PF.proposeAddKey(pf, { set, admin: by.publicKey, idx, newKey: k }), apply = PF.applySet(pf, { set }), remove = (k: Keypair, idx = 2) => PF.removeKey(pf, { set, signer: k.publicKey, idx });
  W.all(feed, P0); W.wait(1);
  for (const [who, k] of [["stranger", stranger], ["pusher", W.pushers[0]], ["pauser", W.pausers[0]]] as [string, Keypair][]) W.refused(`K1.remove-by-${who}`, remove(k), [k], E.notGuardian);
  W.refused("K1.a-slot-in-use", add(0), [A], E.badKeys); W.must(add(3), [A]); W.wait(DAY); W.refused("K1.two-of-three-cannot-get-a-fourth-key", apply, [], E.badKeys, "two of four could disagree with the other two"); W.must(PF.cancelSet(pf, { set, signer: A.publicKey }), [A]);
  W.must(remove(G), [G]); check("K2.the-guardian-removes-a-key-at-once", setOf(W).nLive === 2 && !setOf(W).keys[2].live); W.refused("K2.it-cannot-post", W.postIx(2, feed, P0), [W.pushers[2]], E.notPusher); W.refused("K2.not-twice", remove(G), [G], E.badKeys);
  W.wait(100); const slot0 = W.feedOf(feed).publishSlot; W.posts(feed, [P0, null, null]); check("K3.one-alone-makes-no-price", W.feedOf(feed).publishSlot === slot0); W.posts(feed, [null, P0, null]); check("K3.two-do", W.feedOf(feed).publishSlot > slot0);
  W.refused("K4.the-same-key-twice", add(2, W.pushers[0].publicKey), [A], E.badKeys, "one person would be two of three");
  W.refused("K4.by-a-stranger", add(2, fresh.publicKey, stranger), [stranger], E.notAdmin); W.must(add(2), [A]); W.refused("K4.not-at-once", apply, [], E.tooEarly); W.wait(DAY); W.must(apply); check("K4.a-new-key-after-a-day", setOf(W).nLive === 3 && setOf(W).keys[2].key.equals(fresh.publicKey));
  W.refused("K5.the-old-owner-of-the-place-cannot-post", W.postIx(2, feed, P0), [W.pushers[2]], E.notPusher);
  const s1 = W.feedOf(feed).publishSlot; W.posts(feed, [P0, null, null]); W.pushers[2] = fresh; W.posts(feed, [null, null, P0]); check("K5.the-new-one-can", W.feedOf(feed).publishSlot > s1);
}

// ================================================================ the cap: lower at once, higher after a day, and an old raise does not undo a new cut
{
  const { W, stranger, A, G, pf, set } = world(), feed = W.newFeed(CAP), cap = () => W.feedOf(feed).capUsd, waits = () => W.feedOf(feed).pending.kind, low = (by: Keypair, c: bigint) => PF.lowerCap(pf, { feed, set, signer: by.publicKey, capUsd: c });
  const raise = (c = CAP) => PF.proposeSetPolicy(pf, { feed, set, admin: A.publicKey, policyHash: W.policy, capUsd: c }), apply = PF.applyFeed(pf, { feed, set, recipient: A.publicKey });
  for (const [who, k] of [["stranger", stranger], ["pusher", W.pushers[0]], ["pauser", W.pausers[0]]] as [string, Keypair][]) W.refused(`L1.lower-by-${who}`, low(k, 0n), [k], E.notGuardian);
  W.refused("L1.not-higher", low(A, CAP + 1n), [A], E.notTighter); W.must(low(G, CAP / 2n), [G]); check("L1.at-once", cap() === CAP / 2n);
  W.must(raise(), [A]); W.refused("L2.a-raise-waits", apply, [], E.tooEarly); W.wait(DAY); W.must(apply); check("L2.and-comes-after-a-day", cap() === CAP && waits() === 0);
  W.must(raise(), [A]); W.wait(DAY); W.must(low(G, 0n), [G]); check("L3.the-cut-cancels-the-waiting-change", waits() === 0); W.refused("L3.so-nobody-applies-the-old-cap", apply, [], E.noPending); check("L3.the-cap-stays-down", cap() === 0n, `${cap()}`);
  W.must(PF.proposeCloseFeed(pf, { feed, set, admin: A.publicKey }), [A]); W.must(low(G, 0n), [G]); check("L4.a-waiting-close-of-the-feed-stays", waits() === PF.KIND.closeFeed);
}

// ================================================================ pauses, and a market on the feed
const market = (W: UserWorld, creator: Keypair) => { const feed = W.newFeed(CAP); W.all(feed, P0); void creator; const u = W.userMarket(feed, 50_000n * U), a = W.owner(20_000n * U); return { feed, u, a }; };
const near = (W: UserWorld, u: User) => { W.wait(5); W.all(u.feed, P0); W.crankUser(u); };
const opens = (W: UserWorld, id: string, u: User, a: Owner, want: boolean) => { const s = W.open(u, a, true, 100n * U); check(id, want ? s.ok : !s.ok, s.ok ? "landed" : `refused with ${s.code}`); return s; };
{
  const { W, stranger, creator, A, G, pf } = world(), { feed, u, a } = market(W, creator), pause = (k: Keypair, on = true, f: PublicKey[] = [feed]) => PF.setPause(pf, { signer: k.publicKey, feeds: f, on });
  opens(W, "P0.open", u, a, true);
  for (const [who, k] of [["stranger", stranger], ["pusher", W.pushers[0]], ["creator", u.l.creator]] as [string, Keypair][]) W.refused(`P1.pause-by-${who}`, pause(k), [k], E.notPauser);
  W.must(pause(W.pausers[0]), [W.pausers[0]]); check("P1.a-pauser-can-once", W.feedOf(feed).paused && W.feedOf(feed).price === 0n && !rootOf(W).armed0 && rootOf(W).armed1);
  W.refused("P1.not-twice", pause(W.pausers[0]), [W.pausers[0]], E.notPauser); W.refused("P1.and-cannot-undo-it", pause(W.pausers[1], false), [W.pausers[1]], E.notPauser);
  W.wait(5); W.all(feed, P0); check("P2.posts-make-no-price", W.feedOf(feed).price === 0n); opens(W, "P2.nobody-opens", u, a, false);
  const c = W.close(u, a); check("P2.closing-works", c.ok, c.ok ? "landed" : `refused with ${c.code}`);
  W.refused("P3.new-pausers-by-the-admin", PF.setPausers(pf, { guardian: A.publicKey, pauser0: stranger.publicKey, pauser1: A.publicKey }), [A], E.notGuardian); W.refused("P3.one-key-is-not-two-pausers", PF.setPausers(pf, { guardian: G.publicKey, pauser0: stranger.publicKey, pauser1: stranger.publicKey }), [G], E.badParams);
  W.must(PF.setPausers(pf, { guardian: G.publicKey, pauser0: W.pausers[0].publicKey, pauser1: W.pausers[1].publicKey }), [G]); check("P3.the-guardian-arms-both-again", rootOf(W).armed0 && rootOf(W).armed1);
  W.must(pause(G, false), [G]); near(W, u); near(W, u); check("P4.after-the-pause-there-is-a-price", W.feedOf(feed).price === P0); opens(W, "P4.and-openings", u, a, true); W.close(u, a); check("P5.money", W.conserved());
}

// ================================================================ closing a feed under a running market, and the same address again
{
  const { W, stranger, creator, A, G, pf, set } = world(), k = Keypair.generate(), rent = W.rent(PF.FEED_SIZE);
  // a feed whose key pair is known, so that its address can be used again
  const make = (inSet: PublicKey) => { W.set(k.publicKey, Buffer.alloc(PF.FEED_SIZE), pf, rent); W.must(PF.initFeed(pf, { feed: k.publicKey, set: inSet, admin: A.publicKey, unitExp: 0, policyHash: W.policy, capUsd: CAP }), [k, A]); };
  make(set); const feed = k.publicKey;   const propose = (by: Keypair) => PF.proposeCloseFeed(pf, { feed, set, admin: by.publicKey }), apply = (to = A.publicKey) => PF.applyFeed(pf, { feed, set, recipient: to });
  for (const [who, x] of [["stranger", stranger], ["guardian", G], ["creator", creator]] as [string, Keypair][]) W.refused(`F1.propose-by-${who}`, propose(x), [x], E.notAdmin);
  W.must(propose(A), [A]); W.refused("F1.not-at-once", apply(), [], E.tooEarly); W.must(PF.cancelFeed(pf, { feed, set, signer: G.publicKey }), [G]); W.refused("F1.the-guardian-stopped-it", apply(), [], E.noPending);
  // the market is launched and trades shortly before the feed is closed
  W.must(propose(A), [A]); W.wait(DAY - 2_000n); W.all(feed, P0); const u = W.userMarket(feed, 50_000n * U), a = W.owner(20_000n * U), b = W.owner(20_000n * U); opens(W, "F0.open", u, a, true); W.wait(1_990); for (let i = 0; i < 4; i++) near(W, u); opens(W, "F0.open-until-the-end", u, b, true); W.close(u, b);
  W.refused("F2.the-rent-goes-to-nobody-else", apply(stranger.publicKey), [], E.badRecipient);
  const has = () => W.get(A.publicKey)!.lamports, before = has(); W.must(apply()); check("F2.closed-by-anybody-after-a-day", !W.get(feed) || BigInt(W.get(feed)!.lamports) === 0n); check("F2.rent-to-the-admin", BigInt(has()) - BigInt(before) === BigInt(rent));
  opens(W, "F3.nobody-opens-without-the-feed", u, b, false); const crank = W.crankUser(u); check("F3.no-price-without-it", !crank.ok, `refused with ${crank.code}`);
  // the same address, in a set of somebody who has the admin key and other pushers
  const mine = [0, 1, 2].map(() => Keypair.generate()); for (const m of mine) W.lamports(m.publicKey, 1_000_000_000); const set2 = W.newSet(mine); make(set2);
  const post2 = (price: bigint) => mine.forEach((m, i) => W.must(PF.post(pf, { pusher: m.publicKey, set: set2, keyIdx: i, entries: [{ feed, price, conf: 0n, pubTime: W.ts, policyTag: PF.policyTagOf(W.policy) }] }), [m]));
  W.wait(1); post2(P0); W.refused("F4.other-pushers-open-nothing-at-the-same-price-either", W.checkIx(u), [], 1033, "the pool takes a price from pushers that nobody chose for this market"); W.wait(1); post2(P0 * 3n);
  const again = W.crankUser(u); check("F4.another-set-at-the-same-address-does-not-move-the-mark", !again.ok && W.mark(u) === P0, `refused with ${again.code}, mark ${W.mark(u)}`); opens(W, "F4.and-opens-nothing", u, b, false);
  const c = W.close(u, a); check("F5.the-holder-still-closes", c.ok, c.ok ? "landed" : `refused with ${c.code}`); check("F6.money", W.conserved());
}

// ================================================================ how old a price is: as the k-th newest of the posts that agree
{
  const { W } = world(), feed = W.newFeed(CAP), at = () => W.feedOf(feed).publishSlot; W.all(feed, P0); let held = 0;
  for (let i = 0; i < 7; i++) { W.wait(10); W.posts(feed, [P0, P0, null]); if (at() !== W.slot) held++; } // the third is silent, its last post still counts (75 slots)
  check("N1.a-silent-pusher-does-not-make-the-price-old", held === 0, `${held} of 7 times older than the two fresh posts`);
  const two = W.slot; W.wait(5); W.posts(feed, [null, null, P0]); check("N2.one-new-post-does-not-make-it-new", at() === two, `${at()} for ${two}`);
  W.wait(5); W.posts(feed, [P0, null, null]); check("N3.the-older-of-the-two-newest", at() === two + 5n); W.wait(5); W.posts(feed, [null, P0 * 2n, null]); check("N4.a-post-that-does-not-agree-changes-nothing", at() === two + 5n && W.feedOf(feed).price === P0);
}
// ================================================================ an agreement is as old as those who agree: nobody else's post renews its price, slot, time, count or limit (aw8-c43-a)
{
  const { W, G, pf } = world(), feed = W.newFeed(CAP), all = () => { const f = W.feedOf(feed); return [f.price, f.conf, f.publishSlot, f.lastAggSlot, f.aggTime, f.aggCount, f.limPrice, f.limSlot].join(" "); };
  const third = (v: () => bigint) => { const was = all(); let moved = 0; for (let i = 0; i < 10; i++) { W.wait(6); W.posts(feed, [null, null, v()]); if (all() !== was) moved++; } return moved; };
  let up = false; W.all(feed, P0); W.wait(40); W.posts(feed, [P0 * 10n, P0 * 10n, null]); const first = all(); check("O1.two-agree-on-a-false-price", W.feedOf(feed).price === P0 * 10n && W.feedOf(feed).publishSlot === W.slot);
  check("O1.the-third-goes-on-with-the-truth", third(() => P0) === 0, `${first} became ${all()}`);
  W.wait(200); W.all(feed, P0); W.wait(20); W.posts(feed, [P0 * 10n, P0 * 10n, null]); const second = all(); check("O2.the-third-posts-rubbish", third(() => ((up = !up) ? 1n : P0 * 999n)) === 0, `${second} became ${all()}`);
  W.wait(200); W.all(feed, P0); W.wait(6); W.posts(feed, [P0, null, null]); const third_ = all(); W.wait(6); W.posts(feed, [P0, null, null]); check("O3.one-that-agrees-with-old-posts-renews-nothing-alone", all() === third_, `${third_} became ${all()}`);
  W.wait(200); W.posts(feed, [P0, null, null]); const older = W.slot; W.wait(9); W.posts(feed, [null, P0, null]); const f = W.feedOf(feed);
  check("O4.the-slot-is-the-one-of-the-older-of-the-two", f.publishSlot === older && f.lastAggSlot === older && f.limSlot === older, `${f.publishSlot} ${f.lastAggSlot} ${f.limSlot} for ${older}`); check("O4.the-time-is-the-clock", f.aggTime === W.ts, `${f.aggTime}`);
  W.wait(6); W.posts(feed, [null, null, P0]); check("O5.each-that-goes-on-renews-it", W.feedOf(feed).publishSlot === older + 9n);
  const pause = (on: boolean) => W.must(PF.setPause(pf, { signer: G.publicKey, feeds: [feed], on }), [G]); W.wait(200); pause(true); W.wait(5); W.posts(feed, [P0, P0, null]); pause(false); W.wait(5); W.posts(feed, [null, null, P0 * 2n]); // two agreed during a pause
  check("O6.after-a-pause-no-price-by-one-that-disagrees", W.feedOf(feed).price === 0n, all()); W.wait(5); W.posts(feed, [P0, null, null]); check("O6.but-by-one-that-agrees", W.feedOf(feed).price === P0 && W.feedOf(feed).publishSlot === W.slot - 10n, all());
}
{ // three of five: two who post at chosen moments cannot hold the price back from the other three
  const { W, A, pf } = world(), keys = [0, 1, 2, 3, 4].map(() => Keypair.generate()), s = W.fresh(pf, PF.SET_SIZE); for (const k of keys) W.lamports(k.publicKey, 1_000_000_000);
  W.must(PF.initSet(pf, { set: s.publicKey, admin: A.publicKey, params: { ...D, k: 3n, maxAgeSlots: 100n }, keys: keys.map((k) => k.publicKey) }), [s, A]); W.set_ = s.publicKey; W.pushers = keys;
  const feed = W.newFeed(CAP, s.publicKey), n = null; W.all(feed, P0); W.wait(14); W.posts(feed, [n, n, n, P0, n]); let old = 0;
  for (let i = 0; i < 60; i++) { W.wait(1); if (i === 40) W.posts(feed, [n, n, n, n, P0]); W.posts(feed, [P0, P0, P0]); if (W.feedOf(feed).publishSlot !== W.slot) old++; }
  check("N5.two-of-five-cannot-hold-it-back", old === 0, `${old} of 60 slots`);
}

// ================================================================ the limited price can always move again
{
  const { W } = world(), feed = W.newFeed(CAP), lim = () => W.feedOf(feed).limPrice, step = (p: bigint) => { W.wait(150); W.all(feed, p); }; W.all(feed, 10_000n);
  for (let i = 0; i < 90; i++) step(1n); check("Z1.a-price-of-one-unit-is-followed-down-to-ten", lim() === 10n && W.feedOf(feed).price === 1n, `${lim()}`);
  step(P0); check("Z2.and-up-again", lim() === 11n, `${lim()}`); for (let i = 0; i < 140; i++) step(P0); check("Z3.to-the-price", lim() === P0, `${lim()}`);
}
finish("pushgov");
