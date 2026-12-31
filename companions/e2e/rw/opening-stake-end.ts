/** The opening stake (docs/opening-stake.md) in a market of a user, with the creator's pool, its notice and people who trade against it, on the real programs. How the stake becomes free, and who
 *  cannot hold it or take it early. Rows marked RED fail on the program of #126, for it knew RESOLVED only and no notice frees its stake: OLD=1 with OPENING_STAKE_SO = its file sends that program its own accounts. */
import path from "node:path";
import { Keypair, PublicKey, SYSVAR_CLOCK_PUBKEY, TransactionInstruction } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { check, finish, OURS_DIR, packFunding } from "@litesvm/world.js";
// @ts-ignore
import { OrderWorld } from "@litesvm/orderworld.js";
import { Case, U, core, rc, usd, type Seat } from "./empty-kit.js";
import * as OS from "../../client/opening-stake.js";
import { PflOff } from "../../core2/constants.js";

const OLD = process.env.OLD === "1", SO = process.env.OPENING_STAKE_SO ?? path.join(OURS_DIR, "opening_stake.so"), E = OS.OSERR, P0 = 100n * U, STAKE = 200n * U, DELAY = 1500, WEEK = 604_800n;
const part = (name: string, f: () => void) => { try { f(); } catch (e: any) { check(`${name}.runs-to-the-end`, false, String(e?.message ?? e).slice(0, 400)); } };
const no = (id: string, r: any, code: number | null) => check(id, !!r && !r.ok && (code === null || r.code === code), r?.ok ? "LANDED" : `refused with ${r?.code} (want ${code ?? "any"})`);
const yes = (id: string, r: any) => check(id, !!r?.ok, r?.ok ? "" : `refused with ${r?.code}\n${(r?.logs ?? []).slice(-5).join("\n")}`);

/** makes a world by `f`, in which `open` runs just before the market is launched: that is when the lock's record is made */
const before = <T>(open: (W: any, l: any) => void, f: () => T): T => { const P = OrderWorld.prototype as any, was = P.accountIxs; P.accountIxs = function (l: any) { open(this, l); return was.call(this, l); }; try { return f(); } finally { delete P.accountIxs; } };
/** a running market with a pool of $10,000, other stakers, and the creator's opening stake in the lock */
function market(o: { pool?: bigint; stakes?: bigint[]; three?: boolean } = {}, by?: Keypair) {
  const os = Keypair.generate().publicKey, c = before((w, l) => { const k = by ?? l.creator, ix = OS.openLock(os, { market: l.market.publicKey, creator: k.publicKey, controller: w.rc }); if (OLD) ix.keys.splice(3, 1); w.program(os, path.dirname(SO), path.basename(SO)); w.lamports(k.publicKey, 10_000_000_000); w.must(ix, [k]); },
    () => new Case({ pool: 10_000n * U, stakes: [500n * U], ...o })), W = c.W;
  const who = by ?? c.C, receipt = Keypair.generate(), tok = W.token(who.publicKey, STAKE) as PublicKey; W.lamports(who.publicKey, 10_000_000_000); W.set(receipt.publicKey, Buffer.alloc(core.MODULE_INS_RECEIPT_SIZE), W.insurance);
  const a = { market: c.m, creator: who.publicKey, pool: c.p.l.pool, receipt: receipt.publicKey, dex: W.dex, mint: W.mint, vault: W.vault, percolator: W.core, insuranceModule: W.insurance, controller: W.rc, riskCfg: c.p.rcfg };
  const cut = (ix: TransactionInstruction, n: number, data = ix.data) => new TransactionInstruction({ programId: ix.programId, keys: OLD ? ix.keys.slice(0, n) : ix.keys, data: OLD ? data : ix.data });
  const shares = () => core.parseModuleInsReceipt(W.data(receipt.publicKey)).shares as bigint, word = (op: number, ...n: bigint[]) => { const b = Buffer.alloc(1 + 8 * n.length); b[0] = op; n.forEach((x, i) => b.writeBigUInt64LE(x, 1 + 8 * i)); return b; };
  W.must([OS.approveLock(os, { ...a, sourceToken: tok, amount: STAKE }), OS.lockStake(os, { ...a, sourceToken: tok, amount: STAKE, minShares: 0n })], [who, receipt]);
  const ask = (x: Partial<typeof a> = {}) => W.send(cut(OS.askStake(os, { ...a, ...x }), 6, word(2, shares())), [who]);
  const take = (n = shares(), x: Partial<typeof a> = {}) => W.send(cut(OS.takeStake(os, { ...a, ...x, destToken: tok, shares: n, minPayout: 1n }), 12), [who]);
  const say = () => W.send(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]);
  /** the price is posted (another market of the token needs it) and a stranger passes it on to this market */
  const alive = (slots = DELAY) => { for (let i = 0; i < slots; i += 100) W.step(c.p, W.markOf(c.p), 100); };
  const recs = () => { const b = W.data(c.p.rcfg); return b.readBigUInt64LE(440) + b.readBigUInt64LE(448); };
  const free = () => OS.stakeFree({ marketAccount: W.get(c.m), riskAccount: W.get(c.p.rcfg), now: W.ts });
  return { c, W, os, a, who, receipt, tok, shares, ask, take, say, alive, recs, free, got: () => W.balance(tok) as bigint };
}
type M = ReturnType<typeof market>;
const toEnd = (m: M) => { m.W.days(7); m.W.step(m.c.p, m.W.markOf(m.c.p), 2); };

// ================================================================ the ways to a free stake
part("NOTICE", () => {
  const m = market(), { c, W } = m, a = c.sit("a", 900n * U, 5n * U), b = c.sit("b", 900n * U, -3n * U); check("NOTICE.the-client-says-locked", m.free() === "locked");
  no("NOTICE.not-before-one", m.ask(), E.locked); no("NOTICE.nor-take", m.take(), E.locked); const t = W.ts as bigint; yes("NOTICE.the-creator-s", m.say()); no("NOTICE.not-at-once", m.ask(), E.locked);
  W.days(3); no("NOTICE.not-after-three-days", m.ask(), E.locked); W.clock(W.slot, t + WEEK - 1n); no("NOTICE.not-one-second-early", m.ask(), E.locked); W.clock(W.slot, t + WEEK); W.step(c.p, P0, 2);
  if (!OLD) { check("NOTICE.the-client-sees-the-positions", m.free() === "positions"); no("NOTICE.not-while-somebody-holds-a-position", m.ask(), E.holders); }
  yes("NOTICE.a-long-is-closed", W.under(c.p, [a])); no("NOTICE.not-while-the-other-side-holds", m.ask(), OLD ? E.locked : E.holders); yes("NOTICE.anybody-closes-them", W.under(c.p, [b])); check("NOTICE.nobody-holds", m.recs() === 0n);
  check("NOTICE.the-client-says-free", m.free() === "free"); yes("NOTICE.then-he-asks [RED]", m.ask()); no("NOTICE.the-wait-is-the-buffer-s", m.take(), null); m.alive();
  check("NOTICE.the-market-still-runs", c.M().status === 0); yes("NOTICE.and-is-paid [RED]", m.take()); check("NOTICE.all-of-it [RED]", m.got() >= STAKE - 1_000n && m.shares() === 0n && W.conserved(), usd(m.got()));
});
part("HELD", () => { // the fault of #126: the creator has given notice, closed everything and taken his pool out. The price is still posted, for another market of the token, and a stranger passes it on to this one
  const m = market(), { c, W } = m; yes("HELD.notice", m.say()); toEnd(m); yes("HELD.the-pool-is-paid-out", c.lpOut());
  for (let i = 0; i < 12; i++) { m.alive(1_000); if (c.M().status !== 0) break; } check("HELD.a-stranger-keeps-the-market-running", c.M().status === 0, "12,000 slots after the end"); no("HELD.no-wind-down", W.send(core.startWindDown(W.core, { market: c.m })), null);
  m.ask(); m.alive(); m.take(); check("HELD.the-stake-comes-out-all-the-same [RED]", m.got() >= STAKE - 1_000n, `${usd(m.got())} of ${usd(STAKE)}`);
});
part("RESOLVED", () => { // the price dies, no notice: as in #126. The pool stays locked, the stake is free
  const m = market(), { c, W } = m; c.dead(); check("RESOLVED.winding-down", c.M().status === 1); no("RESOLVED.not-while-it-winds-down", m.ask(), E.locked); yes("RESOLVED.resolve", W.send(core.resolveMarket(W.core, { market: c.m }))); check("RESOLVED.the-client", m.free() === "free");
  no("RESOLVED.the-pool-is-still-locked", c.lpOut(), 1056); yes("RESOLVED.asks", m.ask()); W.wait(DELAY); yes("RESOLVED.takes-a-part", m.take(m.shares() / 3n)); yes("RESOLVED.and-the-rest", m.take()); check("RESOLVED.all-of-it", m.got() >= STAKE - 1_000n && W.conserved(), usd(m.got()));
});
part("DOWN", () => { // notice, the end comes, then the price dies with a position open: the wind-down does not take the way out
  const m = market(), { c, W } = m, a = c.sit("a", 900n * U, 5n * U); m.say(); W.days(7); c.dead(); check("DOWN.winding-down", c.M().status === 1); no("DOWN.somebody-holds", m.ask(), OLD ? E.locked : E.holders);
  W.send([W.refreshOf(a.pfl), core.clearDeadLeg(W.core, { market: c.m, portfolio: a.pfl })]); W.send(rc.syncRec(W.rc, { cfg: c.p.rcfg, takerPortfolio: a.pfl, market: c.m })); check("DOWN.nobody-holds", m.recs() === 0n);
  if (!OLD) { no("DOWN.not-while-the-pool-s-own-side-is-open", m.ask(), E.holders); check("DOWN.the-client-sees-it", m.free() === "positions"); } yes("DOWN.anybody-closes-it", W.send([W.refreshOf(c.p.lp), core.clearDeadLeg(W.core, { market: c.m, portfolio: c.p.lp })])); check("DOWN.no-position-in-core", c.M().activeLegs === 0n); yes("DOWN.asks [RED]", m.ask()); W.wait(DELAY);
  if (!OLD) { W.setMarket(c.m, { activeLegs: 1n }); no("DOWN.take-refused-by-core-s-count-alone", m.take(), E.holders); W.setMarket(c.m, { activeLegs: 0n }); } // by hand: after his request nobody can open one any more. The records are at zero and the wait is over, so nothing else stands in the way
  yes("DOWN.takes [RED]", m.take()); check("DOWN.all-of-it [RED]", m.got() >= STAKE - 1_000n, usd(m.got()));
});
if (!OLD) part("OWES", () => { // in the wind-down the pool owes more than it has, and nobody has booked that yet. The buffer pays it, and the creator's stake with it: it does not leave before (council r1, F1)
  const m = market(), { c, W } = m, a = c.sit("a", 900n * U, 5n * U); m.say(); W.days(7); for (let i = 0; i < 400 && W.markOf(c.p) < 120n * U; i++) W.step(c.p, 120n * U); c.dead(); check("OWES.winding-down", c.M().status === 1 && W.markOf(c.p) === 120n * U, usd(W.markOf(c.p)));
  W.patch(c.p.lp, (d: Buffer) => d.writeBigUInt64LE(0n, PflOff.capital)); // the pool's money is taken away by hand, for no pool of this suite has lost all of it. It has its locked margin left, half of the 100 that it owes
  W.send([W.refreshOf(a.pfl), core.clearDeadLeg(W.core, { market: c.m, portfolio: a.pfl })]); W.send(rc.syncRec(W.rc, { cfg: c.p.rcfg, takerPortfolio: a.pfl, market: c.m })); check("OWES.the-winner-is-closed", m.recs() === 0n && c.M().activeLegs === 1n, `${c.M().activeLegs} open`);
  const was = W.of(c.m, "buffer") as bigint; no("OWES.not-while-the-pool-owes", m.ask(), E.holders); yes("OWES.anybody-books-it", W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: c.p.lp, markets: [c.m] }))); W.send([W.refreshOf(c.p.lp), core.clearDeadLeg(W.core, { market: c.m, portfolio: c.p.lp })]);
  const paid = was - (W.of(c.m, "buffer") as bigint); check("OWES.the-buffer-pays", paid > 45n * U && c.M().activeLegs === 0n, `${usd(paid)}, ${c.M().activeLegs} open`); yes("OWES.then-he-asks", m.ask()); W.wait(DELAY); yes("OWES.takes", m.take()); check("OWES.less-his-part-of-the-loss", m.got() < STAKE - 10n * U && m.got() > STAKE - 20n * U, usd(m.got()));
  const leg = c.leg(a.pfl)!, had = c.F(a.pfl)!.capital, near = (x: bigint, y: bigint) => x - y <= 10n && y - x <= 10n; yes("OWES.resolves", W.send(core.resolveMarket(W.core, { market: c.m }))); yes("OWES.the-winner-claims", W.send(core.claimResolved(W.core, { market: c.m, portfolio: a.pfl, place: leg.index }))); // the stake is gone by now
  const won = c.F(a.pfl)!.capital - had, purse = W.balance(a.tok) as bigint, out = c.seatOut("a"), all = (W.balance(a.tok) as bigint) - purse; check("OWES.the-winner-is-paid-in-full", near(leg.posPnl, 100n * U) && near(won, leg.posPnl) && out && all === had + won, `5 contracts from $100 to $120: he won ${usd(leg.posPnl)}, is paid ${usd(won)}, and takes out ${usd(all)}`);
});
if (!OLD) part("DUST", () => { // in a running market: the last seat goes broke, Core cuts the pool's side to nothing, and the pool keeps units that are worth no contract (creator-lock.md, Keeper). They hold the stake, and anybody clears them
  const m = market(), { c, W } = m, a = c.sit("a", 900n * U, 5n * U); m.say(); toEnd(m); W.patch(a.pfl, (d: Buffer) => d.writeBigUInt64LE(0n, PflOff.capital)); for (let i = 0; i < 400 && W.markOf(c.p) > 80n * U; i++) W.step(c.p, 80n * U); // his money is taken away by hand but for the locked margin of 50, then he loses 100: he owes, and the buffer pays
  const was = c.M().buffer; yes("DUST.the-last-seat-goes-broke", W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: a.pfl, markets: [c.m] }))); { const held = m.recs(); W.under(c.p, [a]); check("DUST.op-22-leaves-the-record-of-a-seat-closed-in-core", held !== 0n && m.recs() === held, `${held}`); no("DUST.the-record-holds-it", m.ask(), E.holders); }
  yes("DUST.anybody-clears-the-record", W.send(rc.syncRec(W.rc, { cfg: c.p.rcfg, takerPortfolio: a.pfl, market: c.m })));
  check("DUST.the-pool-keeps-a-leg", m.recs() === 0n && c.M().status === 0 && c.M().activeLegs === 1n && c.M().oiShort === 0n, `mark ${usd(W.markOf(c.p))}, the buffer paid ${usd(was - c.M().buffer)}; ${c.M().activeLegs} open, ${c.M().oiShort} contracts short, status ${c.M().status}, record ${m.recs()}`); no("DUST.he-waits", m.ask(), E.holders); check("DUST.the-client-sees-it", m.free() === "positions");
  yes("DUST.anybody-clears-it", W.send([W.refreshOf(c.p.lp), core.clearDeadLeg(W.core, { market: c.m, portfolio: c.p.lp })])); yes("DUST.he-asks", m.ask()); m.alive(); yes("DUST.is-paid", m.take()); check("DUST.less-his-part-of-the-loss", c.M().status === 0 && m.got() > STAKE - 20n * U && m.got() < STAKE, usd(m.got()));
});
if (!OLD) part("DELAY", () => { // a stranger with a healthy position can delay the creator while the price is on the move, and not longer
  const m = market(), { c, W } = m, a = c.sit("a", 900n * U, 5n * U), far = (P0 * 103n) / 100n; m.say(); toEnd(m); W.wait(1); W.all(c.p.src.key, far); W.under(c.p, [a]); check("DELAY.op-22-leaves-it-3-percent-away", m.recs() !== 0n); no("DELAY.he-waits", m.ask(), E.holders);
  for (let i = 0; i < 60 && W.markOf(c.p) !== far; i++) W.step(c.p, far); yes("DELAY.then-anybody-closes-it", W.under(c.p, [a])); check("DELAY.nobody-holds", m.recs() === 0n && c.M().activeLegs === 0n); yes("DELAY.he-asks", m.ask());
});
if (!OLD) part("SMALL", () => { // the pool has not the money to take a seat over: a long and a short one stay open and hold the stake, until anybody closes them against each other
  const m = market(), { c, W } = m, a = c.sit("a", 900n * U, 2n * U), b = c.sit("b", 900n * U, -2n * U), held = () => [W.size(c.p, a), W.size(c.p, b)].map(String).join(" and "); m.say(); toEnd(m); W.patch(c.p.lp, (d: Buffer) => d.writeBigUInt64LE(20n * U, PflOff.capital)); // the pool's money is taken away by hand but for $20: a seat of $200 needs $40
  const was = held(), r = W.under(c.p, [a, b]); check("SMALL.op-22-leaves-both", r.ok && was === held() && m.recs() !== 0n, `${r.ok ? "landed" : r.code}: ${was}, then ${held()}`); no("SMALL.he-waits", m.ask(), E.holders); check("SMALL.the-client-sees-it", m.free() === "positions");
  yes("SMALL.anybody-closes-them-against-each-other", W.two(c.p, a, b)); const left = held(); yes("SMALL.and-the-rest-against-the-pool", W.under(c.p, [a, b])); check("SMALL.nobody-holds", m.recs() === 0n && c.M().activeLegs === 0n, `op 23 leaves ${left}; then ${held()}, ${c.M().activeLegs} open`); yes("SMALL.he-asks", m.ask()); m.alive(); yes("SMALL.is-paid", m.take()); check("SMALL.all-of-it", c.M().status === 0 && m.got() >= STAKE - 1_000n, usd(m.got()));
});
part("LOSS", () => { // a loss between the request and the payment: he gets what is left, and nothing of it stays behind a request that is worth nothing
  const m = market(), { c, W } = m; m.say(); toEnd(m); yes("LOSS.asks [RED]", m.ask()); W.setMarket(c.m, { buffer: 1_400n }); W.wait(DELAY); // 1,400 atoms for 700,000,000 shares: one share is worth nothing, all of his 400
  const r = m.take(); yes("LOSS.what-is-left [RED]", r); check("LOSS.to-the-last-share [RED]", m.shares() === 0n && m.got() > 0n && m.got() <= 401n, `${m.got()} atoms`);
});

// ================================================================ nobody takes it early with an account of his own making
if (!OLD) part("FALSE", () => {
  const m = market(), { c, W } = m, d = W.data(c.p.rcfg) as Buffer, end = (b: Buffer) => { const x = Buffer.from(b); x.writeBigUInt64LE(1n, 200); return x; }; // this pool as it will be when its end has come
  const at = (owner: PublicKey, data: Buffer) => { const k = Keypair.generate().publicKey; W.set(k, data, owner); return k; }, w = (f: (b: Buffer) => void) => { const x = end(d); f(x); return at(W.rc, x); };
  const good = at(W.rc, end(d)); { const was = W.get(m.receipt.publicKey)!.data as Buffer; yes("FALSE.the-shape-that-passes", m.ask({ riskCfg: good })); W.set(m.receipt.publicKey, was, W.insurance); } // so each row below is refused for its one difference
  const bad: [string, PublicKey, number][] = [["of-another-program", at(W.core, end(d)), E.locked], ["too-short", at(W.rc, end(d).subarray(0, 464)), E.locked], ["too-long", at(W.rc, Buffer.concat([end(d), Buffer.alloc(8)])), E.locked], ["empty", at(W.rc, Buffer.alloc(472)), E.locked],
    ["without-the-word-in-front", w((b) => b.writeUInt32LE(0, 0)), E.locked], ["for-another-core", w((b) => W.dex.toBuffer().copy(b, 8)), E.locked], ["of-another-dex", w((b) => W.mint.toBuffer().copy(b, 40)), E.locked], ["for-another-market", w((b) => W.dex.toBuffer().copy(b, 72)), E.locked], ["for-an-earlier-market-at-the-address", w((b) => b.writeBigUInt64LE(b.readBigUInt64LE(232) - 1n, 232)), E.locked],
    ["not-born-locked", w((b) => { b[6] &= 0x7f; }), E.locked], ["the-first-half-of-the-mark", w((b) => { b[216] ^= 1; }), E.locked], ["the-second-half", w((b) => { b[224] ^= 1; }), E.locked], ["without-a-notice", c.p.rcfg, E.locked], ["whose-end-is-a-second-away", w((b) => b.writeBigUInt64LE((W.ts as bigint) + 1n, 200)), E.locked],
    ["with-a-long-open", w((b) => b.writeBigUInt64LE(1n, 440)), E.holders], ["with-a-short-open", w((b) => b.writeBigUInt64LE(1n, 448)), E.holders]];
  for (const [t, k, code] of bad) { no(`FALSE.ask.a-pool-${t}`, m.ask({ riskCfg: k }), code); no(`FALSE.take.a-pool-${t}`, m.take(1n, { riskCfg: k }), code); }
  { // the client answers as the program does, for the pool of an earlier market at the address too
    const says = (k: PublicKey) => OS.stakeFree({ marketAccount: W.get(c.m), riskAccount: W.get(k), now: W.ts }), of = (t: string) => bad.find((b) => b[0] === t)![1]; check("FALSE.the-client.free", says(good) === "free"); for (const t of ["of-another-dex", "for-an-earlier-market-at-the-address", "without-a-notice", "whose-end-is-a-second-away"]) check(`FALSE.the-client.a-pool-${t}`, says(of(t)) === "locked"); check("FALSE.the-client.a-pool-with-a-short-open", says(of("with-a-short-open")) === "positions"); }
  { // a clock of his own
    const k = at(SYSVAR_CLOCK_PUBKEY, W.get(SYSVAR_CLOCK_PUBKEY)!.data), x = OS.askStake(m.os, { ...m.a, riskCfg: good }); x.keys[7] = { ...x.keys[7], pubkey: k }; no("FALSE.another-clock", W.send(x, [m.who]), E.wrongClock); }
  { // the end is read from the pool of this market, not from another market that has ended (another creator's here; the program does not ask whose)
    const p2 = W.user(1_000n * U, {}, { lLaunch: 400n, lev: [400n, 400n, 400n] }, P0); W.send(rc.notice(W.rc, { cfg: p2.rcfg, creator: p2.l.creator.publicKey }), [p2.l.creator]); W.days(7); no("FALSE.another-market-has-ended", m.ask({ riskCfg: p2.rcfg }), E.locked); }
  { // a stranger's signature
    const x = OS.askStake(m.os, { ...m.a, riskCfg: good }); x.keys[1].isSigner = false; no("FALSE.without-his-signature", W.send(x), null); }
});
if (!OLD) part("STRANGER", () => { // somebody else locks money in this market: it is freed by the pool of the market's creator, or by RESOLVED, and by nothing else
  const m = market({}, Keypair.generate()), { c } = m; no("STRANGER.locked", m.ask(), E.locked); m.say(); toEnd(m); yes("STRANGER.the-creator-s-notice-frees-it-too", m.ask()); m.alive(); yes("STRANGER.paid", m.take()); check("STRANGER.the-market-runs", c.M().status === 0);
});
if (!OLD) part("LATE", () => { // the launch stopped before the creator's pool: the market runs with his stake and without a pool, and a stranger keeps the price alive. He makes the pool late, with no money in it, and its notice frees the stake
  const W: any = new OrderWorld(); W.fourParts(W.rc); const f = W.newFeed(1_000_000n * U); W.all(f, P0); const os = Keypair.generate().publicKey; W.program(os, path.dirname(SO), path.basename(SO)); const l = before((_, l) => W.must(OS.openLock(os, { market: l.market.publicKey, creator: l.creator.publicKey, controller: W.rc }), [l.creator]), () => W.launched(f)), C = l.creator, m = l.market.publicKey; W.must([W.oracleIx(l, W.relayOpts()), W.poolIx(l)], [l.oracleCfg]); W.wait(1); W.must(W.crankIx(W.relayOf(l)));
  const receipt = Keypair.generate(), tok = W.token(C.publicKey, STAKE) as PublicKey; W.set(receipt.publicKey, Buffer.alloc(core.MODULE_INS_RECEIPT_SIZE), W.insurance); const a = { market: m, creator: C.publicKey, pool: l.pool, receipt: receipt.publicKey, dex: W.dex, mint: W.mint, vault: W.vault, percolator: W.core, insuranceModule: W.insurance, controller: W.rc };
  W.must([OS.approveLock(os, { ...a, sourceToken: tok, amount: STAKE }), OS.lockStake(os, { ...a, sourceToken: tok, amount: STAKE, minShares: 0n })], [C, receipt]); const ask = () => W.send(OS.askStake(os, a), [C]); no("LATE.no-pool-no-way-out", ask(), E.locked);
  const cfg = rc.deriveRiskCfg(W.rc, m, C.publicKey)[0], [rcPda, bump] = rc.deriveRcPda(W.rc, cfg), lp = Keypair.generate(), keep = (slots: number) => { for (let i = 0; i < slots; i += 100) { W.all(f, P0); W.must(W.crankIx(W.relayOf(l))); W.wait(100); } }; keep(1_000);
  const made = W.send([...rc.prepareCfgIxs(W.rc, { market: m, creator: C.publicKey, payer: C.publicKey, lamports: W.rent(rc.RC_CFG_SIZE) }), core.createProgramAccount({ payer: C.publicKey, account: lp.publicKey, programId: W.core, space: core.PORTFOLIO_SIZE, lamports: W.rent(core.PORTFOLIO_SIZE) }), rc.initRisk(W.rc, { cfg, payer: C.publicKey, percolator: W.core, dex: W.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: W.dials(C.publicKey, {}), launcherRecord: l.record.publicKey })], [C, lp]); yes("LATE.the-pool-can-still-be-made", made);
  no("LATE.not-by-the-pool-alone", ask(), E.locked); yes("LATE.notice", W.send(rc.notice(W.rc, { cfg, creator: C.publicKey }), [C])); no("LATE.not-at-once", ask(), E.locked); W.days(7); W.pools.set(m.toBase58(), { cfg, lpPortfolio: lp.publicKey }); keep(100); check("LATE.the-market-runs", core.parseMarket(W.data(m)).status === 0);
  yes("LATE.asks", ask()); keep(DELAY); yes("LATE.is-paid", W.send(OS.takeStake(os, { ...a, destToken: tok, shares: core.parseModuleInsReceipt(W.data(receipt.publicKey)).shares, minPayout: 1n }), [C])); check("LATE.all-of-it", (W.balance(tok) as bigint) >= STAKE - 1_000n, usd(W.balance(tok)));
});
if (!OLD) part("TERMS", () => { // `Lock` and the RiskController draw the line at the same value of every term: no stake goes in on terms on which no pool, and so no notice, can come, and none is refused on terms on which one can
  const F = (max: bigint, decay: bigint, base = 0n) => packFunding({ base, max, decay }); // the last word: the code of the RiskController
  for (const [term, v, fits, name, code] of [["tradeFeeBps", 499n, 1], ["tradeFeeBps", 500n, 0, , 1023], ["imBps", 1_999n, 0], ["mmBps", 999n, 0], ["mmBps", 1_001n, 0], ["maxStaleness", 1_499n, 0], ["maxStaleness", 1_500n, 1], ["maxStaleness", 9_000n, 1], ["maxStaleness", 9_001n, 0], ["liqFeeBps", 100n, 1], ["liqFeeBps", 101n, 0],
    ["minMm", 1_000n, 1], ["minMm", 1_001n, 0], ["fundingCfg", F(5n, 3_600n), 1, "most"], ["fundingCfg", F(5n, 1n), 1, "fastest"], ["fundingCfg", F(6n, 3_600n), 0, "limit"], ["fundingCfg", F(5n, 3_601n), 0, "late"], ["fundingCfg", F(5n, 0n), 0, "stays"], ["fundingCfg", F(5n, 3_600n, 1n), 0, "base"]] as [string, bigint, number, string?, number?][]) {
    const t = `TERMS.${term}-${name ?? v}`, launch = term === "tradeFeeBps" ? { tradeFeeBps: v } : {}, W: any = new OrderWorld(); W.fourParts(W.rc); const f = W.newFeed(1_000_000n * U); W.all(f, P0); const os = Keypair.generate().publicKey; W.program(os, path.dirname(SO), path.basename(SO));
    const l = before((_, l) => W.must(OS.openLock(os, { market: l.market.publicKey, creator: l.creator.publicKey, controller: W.rc }), [l.creator]), () => W.launched(f, launch)), C = l.creator, m = l.market.publicKey; W.must([W.oracleIx(l, W.relayOpts()), W.poolIx(l)], [l.oracleCfg]); W.wait(1); W.must(W.crankIx(W.relayOf(l)));
    W.setMarket(m, { [term]: v }); // our relay refuses most of these; a market on another price program has them from its birth
    const receipt = Keypair.generate(), tok = W.token(C.publicKey, STAKE) as PublicKey; W.set(receipt.publicKey, Buffer.alloc(core.MODULE_INS_RECEIPT_SIZE), W.insurance); const a = { market: m, creator: C.publicKey, pool: l.pool, receipt: receipt.publicKey, dex: W.dex, mint: W.mint, vault: W.vault, percolator: W.core, insuranceModule: W.insurance, controller: W.rc };
    const lock = W.send([OS.approveLock(os, { ...a, sourceToken: tok, amount: STAKE }), OS.lockStake(os, { ...a, sourceToken: tok, amount: STAKE, minShares: 0n })], [C, receipt]); if (fits) yes(`${t}.locks`, lock); else { no(`${t}.no-lock`, lock, E.notUsers); check(`${t}.he-keeps-his-money`, W.balance(tok) === STAKE); }
    const cfg = rc.deriveRiskCfg(W.rc, m, C.publicKey)[0], [rcPda, bump] = rc.deriveRcPda(W.rc, cfg), lp = Keypair.generate(), fee = W.of(m, "tradeFeeBps") as bigint; // the smallest spread that the fee allows, and nothing else in the room
    const made = W.send([...rc.prepareCfgIxs(W.rc, { market: m, creator: C.publicKey, payer: C.publicKey, lamports: W.rent(rc.RC_CFG_SIZE) }), core.createProgramAccount({ payer: C.publicKey, account: lp.publicKey, programId: W.core, space: core.PORTFOLIO_SIZE, lamports: W.rent(core.PORTFOLIO_SIZE) }), rc.initRisk(W.rc, { cfg, payer: C.publicKey, percolator: W.core, dex: W.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: W.dials(C.publicKey, { spreadBps: fee > 50n ? 2n * fee : 100n, utilMaxBps: 0n }), launcherRecord: l.record.publicKey })], [C, lp]);
    if (fits) yes(`${t}.a-pool`, made); else no(`${t}.no-pool`, made, code ?? 982); }
});
// ================================================================ a second request
part("AGAIN", () => { const m = market(); m.say(); toEnd(m); yes("AGAIN.asks [RED]", m.ask()); no("AGAIN.not-twice", m.ask(), null); m.alive(); yes("AGAIN.a-small-part [RED]", m.take(1_000n)); yes("AGAIN.the-rest-needs-no-new-request [RED]", m.take()); check("AGAIN.all-of-it [RED]", m.shares() === 0n && m.got() >= STAKE - 1_000n, usd(m.got())); });
type _ = Seat; finish("opening-stake-end");
