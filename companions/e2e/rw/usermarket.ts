/**
 * Markets of tokens without a Pyth feed, on the real programs: push_feed.so, feed_relay.so, risk_controller.so, launcher.so and Core.
 * Sections: the launch and what it refuses, the ticket, one bad pusher, two bad pushers, a pump, a rug, an outage, the cap, the halt,
 * the client (its builders and its refusal texts against the program).
 */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { UserWorld, USER_TERMS, type User } from "@litesvm/userworld.js";
// @ts-ignore
import { DEX_MODE, check, finish, U, withKey, le, type Owner } from "@litesvm/world.js";
import * as PF from "../../client/pushfeed.js";
import * as FR from "../../client/feedrelay.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";
import { MktOff } from "../../core2/constants.js";
import { buildExit, buildTrade } from "../../client/risk-exit.js";

const E = rc.RERR, F = FR.RERR, P = PF.PFERR, ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean);
const ok = (id: string, s: any, d = "") => check(id, s.ok, s.ok ? `landed, ${s.cu} CU, ${s.bytes} B ${d}` : `REFUSED ${s.code}\n${s.logs.slice(-6).join("\n")}`);
const no = (id: string, s: any, code: unknown, d = "") => check(id, !s.ok && s.code === code, `${s.ok ? "LANDED" : `refused with ${s.code}`}, want ${code} ${d}`);
const eq = (id: string, a: unknown, b: unknown) => check(id, a === b, `${a}, want ${b}`);
const section = (name: string, f: () => void) => { if (ONLY.length && !ONLY.includes(name)) return; try { f(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 900)); } };
const CAP = 20_000n * U, ONE = U;
/** a market at $1 with a pool of `money` and a feed with `cap` */
const start = (money = 50_000n * U, cap = CAP, terms = {}, dials = {}): { W: UserWorld; u: User } => { const W = new UserWorld(), f = W.newFeed(cap); W.all(f, ONE); const u = W.userMarket(f, money, terms, dials); W.wait(1); return { W, u }; };
const settle = (W: UserWorld, u: User, o: any) => { W.must(W.refreshIx(o)); return W.equity(o); };
const lpEquity = (W: UserWorld, u: User) => { const o: any = { pfl: u.lp }; if (W.marketsOf(u.lp).length) W.must(W.refreshIx(o)); return W.equity(o); };

section("launch", () => {
  const W = new UserWorld({ setPush: false }), f = W.newFeed(CAP), l = W.launched(f), init = (o: any = {}, x = l) => W.oracleIx(x, W.relayOpts(o)), S = [l.oracleCfg];
  W.all(f, ONE); W.refused("L1.no-pusher-set-named-yet", init(), S, F.notRegistered);
  W.refused("L2.only-the-registrar-names-the-set", W.setPushIx(l.creator.publicKey), [l.creator], F.notRegistrar); W.must(W.setPushIx(), [W.registrar]);
  // without the controller in the root the relay could not ask whether a pool is past its stop
  W.refused("L2.no-controller-named-yet", init(), S, F.notRegistered); W.refused("L2.only-the-registrar-names-the-controller", W.setControlIx(l.creator.publicKey), [l.creator], F.notRegistrar);
  { const ix = W.setControlIx(); ix.keys[1].isSigner = false; W.refused("L2.the-registrar-signs", ix, [], F.notRegistrar); }
  W.refused("L2.not-nobody", W.setControlIx(W.registrar.publicKey, PublicKey.default), [W.registrar], F.badParams); W.must(W.setControlIx(), [W.registrar]); W.refused("L2.once-and-for-all", W.setControlIx(W.registrar.publicKey, Keypair.generate().publicKey), [W.registrar], F.badRoot);
  { const r = FR.parseRelayRoot(W.data(W.root)); check("L2.root", r.pushProg.equals(W.pf) && r.pushSet.equals(W.set_)); check("L2.root-controller", r.control.equals(W.rc)); }
  W.refused("L3.creator-as-guardian", init({ guardian: l.creator.publicKey }), S, F.userTerms, "a creator that can halt could freeze a falling price");
  for (const [id, o] of Object.entries({ "smoothed": { ewmaAlphaBps: 5000n }, "age": { maxSourceAge: 149n }, "conf": { maxConfBps: 201n }, "funding": { multBps: 20_001n } })) W.refused(`L4.relay-${id}`, init(o), S, F.userTerms);
  { const x = init(); x.data[2] = 0; W.refused("L4.relay-mode-0", x, S, F.userTerms); }
  // another feed: of the same program but another set; of a program that copies ours; without a price
  { const keys = [0, 1, 2].map(() => Keypair.generate()), own = W.newSet(keys), g = W.newFeed(CAP, own); W.patch(g, (b: Buffer) => b.writeBigUInt64LE(ONE, 512));
    W.refused("L5.feed-of-another-set", withKey(init(), 2, g), S, F.sourceDrift); W.refused("L5.feed-of-another-set-named", withKey(init({ feedId: own.toBuffer() }), 2, g), S, F.notRegistered);
    const copy = Keypair.generate().publicKey; W.set(copy, W.data(f), Keypair.generate().publicKey); W.refused("L6.copy-of-a-feed-under-another-program", withKey(init(), 2, copy), S, F.notRegistered);
    W.refused("L7.feed-without-a-price", withKey(init(), 2, W.newFeed(CAP)), S, F.badSource); }
  for (const [id, t] of Object.entries({ "initial-margin": { imBps: 1999n }, "maintenance-margin": { mmBps: 999n }, "marker": { maxMoveBps: 50n }, "short-staleness": { maxStaleness: 1499n }, "funding": { fundingCfg: (3600n << 48n) | (6n << 32n) }, "funding-base": { fundingCfg: (3600n << 48n) | (5n << 32n) | 1n }, "funding-stays": { fundingCfg: 5n << 32n }, "funding-fades-late": { fundingCfg: (3601n << 48n) | (5n << 32n) }, "least-margin": { minMm: 1001n } })) {
    const x = W.launched(f, t); W.refused(`L8.terms-${id}`, init({}, x), [x.oracleCfg], F.userTerms); }
  { const x = W.launched(f, { fundingCfg: (3600n << 48n) | (5n << 32n), minMm: 1000n }); ok("L8.what-our-app-sends", W.send(init({}, x), [x.oracleCfg])); }
  { const x = W.launched(f, { maxOi: CAP + 1n }); W.refused("L9.open-interest-over-the-cap", init({}, x), [x.oracleCfg], F.oiCap); const y = W.launched(f, { maxOi: CAP }); ok("L9.exactly-the-cap", W.send(init({}, y), [y.oracleCfg])); }
  { const s = W.feed(0xa1), z = W.plan(s, 1, USER_TERMS); W.must([...W.accountIxs(z), W.launchIx(z)], W.signers(z)); W.set(z.oracleCfg.publicKey, Buffer.alloc(352), W.relay);
    W.refused("L10.a-pyth-market-cannot-carry-the-marker", W.oracleIx(z), [z.oracleCfg], F.userTerms); }
  ok("L11.init", W.send([init(), W.poolIx(l)], S)); const c = W.cfg(W.relayOf(l)); check("L11.cfg", c.sourceType === 4 && c.sourceAccount.equals(f) && c.sourceOwner.equals(W.pf) && c.sourceFeedId.equals(W.set_.toBuffer()) && c.guardian.equals(W.registrar.publicKey));
  W.wait(1); ok("L12.first-price", W.send(W.crankIx(W.relayOf(l)))); eq("L12.mark", W.of(l.market.publicKey, "markPrice"), ONE);
  W.refused("L13.never-verified", W.activateIx(l, { legs: [{ feed: f, idx: 0 }] }), [], null, "Activate wants a registered Pyth feed");
  { const n = W.newSet([0, 1, 2].map(() => Keypair.generate())); W.must(W.setPushIx(W.registrar.publicKey, n), [W.registrar]); W.wait(5); W.all(f, ONE); ok("L14.a-new-set-does-not-touch-old-markets", W.send(W.crankIx(W.relayOf(l)))); }
});

section("ticket", () => {
  const { W, u } = start(), a = W.owner(5000n * U), b = W.owner(5000n * U), o = (buys = true, q = 100n * U) => W.orderIx(u, a, buys, q);
  W.refused("T1.open-without-a-check", o(), [a.kp], E.feedGate); ok("T2.check-and-open", W.open(u, a, true, 100n * U));
  W.must(W.checkIx(u)); eq("T3.ticket", rc.parseTicket(rc.parseRiskCfg(W.data(u.rcfg)).lastTarget)?.capUsd, CAP);
  W.wait(1); W.refused("T3.a-ticket-of-an-earlier-slot", o(), [a.kp], E.feedGate);
  W.refused("T4.one-ticket-one-trade", [W.checkIx(u), o(), o()], [a.kp], E.feedGate);
  ok("T5.two-checks-two-trades", W.send([W.checkIx(u), o(), W.checkIx(u), o()], [a.kp]));
  no("T6.a-crank-uses-the-ticket-up", W.send([W.checkIx(u), rc.crank(W.rc, { cfg: u.rcfg, market: W.mkt(u), lpPortfolio: u.lp }), o()], [a.kp]), E.feedGate);
  // other accounts in the check
  { const g = W.newFeed(CAP * 5n); W.all(g, ONE); const v = W.userMarket(g, 1000n * U), rl = v.l.oracleCfg.publicKey, fake = Keypair.generate().publicKey; W.all(u.feed, ONE);
    W.refused("T7.feed-of-another-market", W.checkIx(u, { feed: g }), [], E.feedProof); W.refused("T7.relay-of-another-market", W.checkIx(u, { relayCfg: rl, feed: g }), [], E.feedProof);
    W.set(fake, W.data(u.l.oracleCfg.publicKey), Keypair.generate().publicKey); W.refused("T7.copy-of-the-relay-cfg", W.checkIx(u, { relayCfg: fake }), [], E.feedProof); }
  // covered closes need nothing; what was opened in Core directly counts as an opening for the pool
  ok("T8.close-without-a-check", W.close(u, a)); ok("T8.b-opens-here", W.open(u, b, true, 50n * U)); W.trade(W.mkt(u), a, b, 50n * U); W.must(rc.syncRec(W.rc, { cfg: u.rcfg, takerPortfolio: b.pfl, market: W.mkt(u) })); W.refused("T9.uncovered-close-into-the-pool-without-a-check", W.orderIx(u, a, false, rc.U64_MAX, true), [a.kp], E.feedGate);
  ok("T9.with-a-check", W.send([W.checkIx(u), W.orderIx(u, a, false, rc.U64_MAX, true)], [a.kp])); check("T10.money", W.conserved());
  // a Pyth market is no user market; its gate: opengate.ts
  { const l = W.live(W.feed(0xb1), 1, {}); W.wait(1); eq("T11.a-pyth-market-launches", W.of(l.market.publicKey, "maxMoveBps"), 50n); }
});

section("bad-pusher", () => {
  const { W, u } = start(), a = W.owner(5000n * U); ok("B0.open", W.open(u, a, true, 500n * U));
  // one key is stolen: it posts anything, for five minutes
  for (const [id, bad] of [["treble", 3n * ONE], ["a-tenth", ONE / 10n], ["a-little-off", (ONE * 1004n) / 1000n]] as [string, bigint][]) {
    const m = W.run(u, 750, () => [ONE, ONE, bad]), f = W.feedOf(u.feed), off = m.reduce((x, y) => { const d = y > ONE ? y - ONE : ONE - y; return d > x ? d : x; }, 0n);
    check(`B1.${id}`, off * 1000n <= ONE * 5n && W.slot - f.publishSlot <= 10n, `largest move of the mark ${off}, quorum price ${f.price}`); }
  // it and an honest one that is down: two that do not agree give no price
  const before = W.feedOf(u.feed); W.run(u, 200, () => [ONE, null, 3n * ONE]); const f = W.feedOf(u.feed);
  check("B2.no-price-from-two-that-differ", f.price <= ONE && W.mark(u) <= (ONE * 1004n) / 1000n, `price ${before.price} -> ${f.price}, mark ${W.mark(u)}`); no("B2.no-opening-on-the-old-price", W.open(u, a, true, U), E.feedGate); W.run(u, 200, () => [ONE, null, ONE / 3n]); { const g = W.feedOf(u.feed); check("B2.nor-from-a-low-one", g.price === f.price && g.limPrice === f.limPrice, `price ${f.price} -> ${g.price}, limited ${f.limPrice} -> ${g.limPrice}`); } ok("B2.closing-works", W.close(u, a));
  // the guardian takes the key out, and it goes on with two
  W.must(PF.removeKey(W.pf, { set: W.set_, signer: W.pfGuardian.publicKey, idx: 2 }), [W.pfGuardian]); no("B3.a-removed-key-cannot-post", W.send(W.postIx(2, u.feed, 3n * ONE), [W.pushers[2]]), P.notPusher);
  W.run(u, 20, () => [ONE, ONE, null]); ok("B4.open-again", W.open(u, a, true, U)); check("B5.money", W.conserved());
});

section("two-bad", () => {
  // what is left of the design with two of three keys stolen: 10 % a minute, no openings, and a halt stops it
  const { W, u } = start(), a = W.owner(5000n * U), b = W.owner(5000n * U); W.must([W.checkIx(u), W.orderIx(u, a, true, 5000n * U)], [a.kp]);
  const lp0 = lpEquity(W, u); W.run(u, 150, () => [ONE, 3n * ONE, 3n * ONE]); const m = W.mark(u); check("Q1.at-most-ten-percent-in-a-minute", m <= (ONE * 1210n) / 1000n && m > ONE, `mark ${m}`);
  no("Q2.no-opening", W.open(u, b, false, U), E.feedGate); no("Q2.no-opening-long", W.open(u, b, true, U), E.feedGate);
  W.must(PF.setPause(W.pf, { signer: W.pausers[0].publicKey, feeds: [u.feed], on: true }), [W.pausers[0]]); W.wait(5);
  { const f0 = W.feedOf(u.feed); for (const i of [0, 1, 2]) W.send(W.postIx(i, u.feed, 3n * ONE), [W.pushers[i]]); const f1 = W.feedOf(u.feed); check("Q3.the-pause-stops-the-feed", f1.price === 0n && f1.limPrice === f0.limPrice && f1.publishSlot === 0n, `price ${f1.price}, limited ${f0.limPrice} -> ${f1.limPrice}`); }
  const s = W.crankUser(u); check("Q3.the-pause-stops-the-mark", !s.ok && W.mark(u) === m, `${s.code}, mark ${W.mark(u)}`);
  check("Q4.what-it-cost-the-pool", lp0 - lpEquity(W, u) <= (5000n * U * 21n) / 100n, `${lp0} -> ${lpEquity(W, u)}`); ok("Q5.closing-works-in-the-pause", W.close(u, a)); check("Q6.money", W.conserved());
});

section("pump", () => {
  const { W, u } = start(), old = W.owner(5000n * U), n = W.owner(5000n * U), sh = W.owner(20_000n * U); ok("P0.open", W.open(u, old, true, 1000n * U)); ok("P0.short", W.open(u, sh, false, 1000n * U));
  // the price trebles at once on every pool
  W.wait(5); W.all(u.feed, 3n * ONE); W.crankUser(u); no("P1.no-buying-behind-the-price", W.open(u, n, true, U), E.feedGate); no("P1.no-selling-either", W.open(u, n, false, U), E.feedGate); const lim0 = W.feedOf(u.feed).limPrice;
  check("P2.the-first-step", lim0 <= (ONE * 11n) / 10n, `limited price ${lim0}`);
  const m = W.run(u, 150, () => [3n * ONE, 3n * ONE, 3n * ONE]); check("P3.one-minute", m.at(-1)! <= (ONE * 1210n) / 1000n && m.at(-1)! >= (ONE * 1080n) / 1000n, `mark ${m.at(-1)} after 150 slots`); { const l = W.feedOf(u.feed).limPrice as bigint; check("P3.the-feeds-limited-price-too", l > ONE && l <= (ONE * 1160n) / 1000n, `limited ${l}`); }
  // a loan-sized pump that lasts half a minute moves the mark by a few percent only, and nobody can open on it
  ok("P4.the-old-long-leaves", W.close(u, old)); let i = 0; while (W.mark(u) !== 3n * ONE && i++ < 60) W.run(u, 150, () => [3n * ONE, 3n * ONE, 3n * ONE], 15);
  check("P5.it-arrives", W.mark(u) === 3n * ONE, `after about ${i + 1} minutes`); ok("P6.opening-again", W.open(u, n, true, U)); check("P7.money", W.conserved());
  ok("P8.the-short-leaves", W.close(u, sh)); check("P9.money", W.conserved());
});

section("rug", () => {
  // the pool of the token is emptied: 95 % down at once. The most the pool can lose is what is open, and that is inside the cap
  const { W, u } = start(60_000n * U), sh = W.owner(20_000n * U), lg = W.owner(2_500n * U), n = W.owner(5000n * U); ok("R0.short", W.open(u, sh, false, 9000n * U)); ok("R0.long", W.open(u, lg, true, 1000n * U));
  const lp0 = lpEquity(W, u), open = W.oi(u), low = ONE / 20n; W.wait(5); W.all(u.feed, low); W.crankUser(u);
  no("R1.no-short-at-the-old-price", W.open(u, n, false, U), E.feedGate); no("R1.no-long", W.open(u, n, true, U), E.feedGate); ok("R2.the-long-leaves-at-once", W.close(u, lg), `mark ${W.mark(u)}`);
  const m1 = W.run(u, 150, () => [low, low, low]).at(-1)!; check("R3.one-minute", m1 >= (ONE * 800n) / 1000n && m1 < ONE, `mark ${m1}`);
  let i = 1; while (W.mark(u) !== low && i++ < 90) W.run(u, 150, () => [low, low, low], 15);
  check("R4.it-arrives", W.mark(u) === low, `after about ${i} minutes`); const loss = lp0 - lpEquity(W, u); check("R5.the-pool-loses-at-most-the-open-interest", loss <= (open * ONE) / U && loss <= CAP, `lost ${loss} of ${lp0}, open interest ${open}, cap ${CAP}`);
  ok("R6.the-short-is-paid", W.close(u, sh)); { const e = W.equity(sh); check("R6.profit", e > 28_000n * U, `equity ${e}`); } ok("R7.opening-again", W.open(u, n, true, U)); check("R8.money", W.conserved());
});

section("outage", () => {
  const { W, u } = start(), a = W.owner(5000n * U), b = W.owner(5000n * U); ok("O0.open", W.open(u, a, true, 500n * U)); ok("O0.open-b", W.open(u, b, false, 200n * U));
  W.wait(90); ok("O1.a-short-gap-is-fine", W.open(u, a, true, U)); W.wait(20); no("O2.no-opening-after-a-hundred-slots", W.open(u, a, true, U), E.feedGate); W.wait(60); const s = W.crankUser(u); check("O3.no-crank-on-an-old-price", !s.ok, `${s.code}`);
  ok("O4.closing-works", W.close(u, a), `${W.slot} `);
  // ten minutes later all pushers are back, with another price: one step, not a jump
  W.wait(1500); W.all(u.feed, 2n * ONE); W.crankUser(u); const l = W.feedOf(u.feed); check("O5.one-step-after-a-long-gap", l.price === 2n * ONE && l.limPrice === (ONE * 11n) / 10n, `price ${l.price}, limited ${l.limPrice}`); no("O5.no-opening-yet", W.open(u, a, true, U), E.feedGate);
  // no pusher ever comes back: anybody may end the market, and holders leave without a counterparty
  W.wait(W.of(W.mkt(u), "maxStaleness") + 1n); ok("O6.wind-down", W.send(W.windDownIx(W.mkt(u))));
  ok("O7.the-holder-leaves", W.send([W.refreshIx(b), W.clearIx(W.mkt(u), b.pfl), rc.syncRec(W.rc, { cfg: u.rcfg, takerPortfolio: b.pfl, market: W.mkt(u) })])); check("O8.money", W.conserved());
});

section("cap", () => {
  const { W, u } = start(100_000n * U, 5000n * U, { maxOi: 5000n * U }), a = W.owner(50_000n * U), b = W.owner(50_000n * U), C = u.l.creator, fk = { feed: u.feed, set: W.set_ };
  ok("C1.up-to-the-cap", W.open(u, a, true, 4999n * U)); { const s = W.open(u, b, true, 2n * U); check("C2.not-over-it", !s.ok, `refused with ${s.code}: Core's own maxOi comes first`); }
  // the token goes up by a fifth: the same contracts are worth more than the cap, so nothing opens; closing works
  W.run(u, 450, () => [(ONE * 12n) / 10n, (ONE * 12n) / 10n, (ONE * 12n) / 10n]); no("C3.worth-more-than-the-cap-now", W.open(u, b, false, U), E.feedGate); ok("C3.close-part", W.send(W.orderIx(u, a, false, 2000n * U, true), [a.kp])); ok("C3.open-again", W.open(u, b, false, U));
  no("C4.creator-cannot-propose", W.send(PF.proposeSetPolicy(W.pf, { ...fk, admin: C.publicKey, policyHash: W.policy, capUsd: CAP }), [C]), P.notAdmin); no("C4.creator-cannot-lower", W.send(PF.lowerCap(W.pf, { ...fk, signer: C.publicKey, capUsd: 0n }), [C]), P.notGuardian);
  no("C5.the-admin-cannot-raise-at-once", W.send(PF.lowerCap(W.pf, { ...fk, signer: W.pfAdmin.publicKey, capUsd: CAP }), [W.pfAdmin]), P.notTighter);
  ok("C6.the-guardian-lowers-to-zero", W.send(PF.lowerCap(W.pf, { ...fk, signer: W.pfGuardian.publicKey, capUsd: 0n }), [W.pfGuardian])); no("C6.nothing-opens", W.open(u, b, false, U), E.feedGate); ok("C6.closing-works", W.close(u, a));
  W.must(PF.proposeSetPolicy(W.pf, { ...fk, admin: W.pfAdmin.publicKey, policyHash: W.policy, capUsd: CAP }), [W.pfAdmin]); const ap = PF.applyFeed(W.pf, { ...fk, recipient: W.pfAdmin.publicKey }); W.wait(215_999); no("C7.not-before-a-day", W.send(ap), P.tooEarly);
  W.wait(1); ok("C7.after-a-day", W.send(ap)); eq("C7.cap", W.feedOf(u.feed).capUsd, CAP); check("C8.money", W.conserved());
});

section("halt", () => {
  const { W, u } = start(), a = W.owner(5000n * U), cfg = u.l.oracleCfg.publicKey; ok("H0.open", W.open(u, a, true, 500n * U));
  W.refused("H1.the-creator-cannot-halt", W.haltIx(cfg, true, u.l.creator.publicKey), [u.l.creator], F.notGuardian); W.must(W.haltIx(cfg, true, W.registrar.publicKey), [W.registrar]); no("H2.no-opening", W.open(u, a, true, U), E.feedGate);
  { const s = W.crankUser(u); eq("H2.no-crank", s.code, F.halted); } ok("H3.closing-works", W.close(u, a)); W.must(W.haltIx(cfg, false, W.registrar.publicKey), [W.registrar]); ok("H4.open-again", W.open(u, a, true, U)); check("H5.money", W.conserved());
});
section("spread", () => {
  // the smallest spread of a pool in such a market; a pool on a Pyth feed keeps the old rule (opengate.ts and risk-main.ts make theirs with 20)
  for (const x of [20n, 99n]) { let m = ""; DEX_MODE.closed = true; try { start(50_000n * U, CAP, {}, { spreadBps: x }); } catch (e: any) { m = String(e.message); } check(`SP1.no-pool-with-a-spread-of-${x}`, m.startsWith(`refused with ${E.badParams}`), m.slice(0, 80) || "the pool was made"); }
  const { W, u } = start(), C = u.l.creator, dials = (o = {}) => rc.setDials(W.rc, { cfg: u.rcfg, riskAuth: C.publicKey, market: W.mkt(u), ...W.dials(C.publicKey), ...o }), at = 264;
  if (W.data(u.rcfg).readBigUInt64LE(at) !== 100n) throw new Error("offset");
  ok("SP2.a-pool-with-100-sets-its-dials", W.send(dials({ kinkBps: 4000n }), [C]));
  W.patch(u.rcfg, (b: Buffer) => b.writeBigUInt64LE(99n, at)); no("SP2.a-pool-from-before-the-rule-does-not", W.send(dials(), [C]), E.badParams); W.patch(u.rcfg, (b: Buffer) => b.writeBigUInt64LE(100n, at)); ok("SP2.back", W.send(dials(), [C]));
});
section("jumps", () => {
  // The price jumps by `j` thousandths and stays, ten times. Somebody opens as soon as he is let in, always towards the new price, and leaves when the
  // mark is there. J1: he acts on what the pushers have posted. The gate must leave him nothing: the pool would pay him jump after jump.
  const play = (j: bigint, lag: number, spread: bigint) => {
    const { W, u } = start(50_000n * U, CAP, {}, { spreadBps: spread }), a = W.owner(5000n * U), size = 1000n * U; let p = ONE, let_in = 0; const e0 = W.equity(a);
    for (let k = 0; k < 10; k++) {
      const up = k % 2 === 0, from = p; p = up ? (p * (1000n + j)) / 1000n : (p * 1000n) / (1000n + j); let inside = false;
      // `lag` slots in which the pushers' average walks from the old price to the new one; with a lag he knows the new price at slot 0
      const seen = (t: number) => (t >= lag ? p : from + ((p - from) * BigInt(t)) / BigInt(lag)), post = (t: number) => { const x = seen(t); W.all(u.feed, x); W.crankUser(u); };
      if (!lag) { W.wait(5); post(0); }
      for (let t = 0; t < 400 && W.mark(u) !== p; t += 5) { if (!inside && W.open(u, a, up, size).ok) { inside = true; let_in++; } W.wait(5); post(t + 5); }
      if (inside) W.must(W.orderIx(u, a, !up, rc.U64_MAX, true), [a.kp]); W.run(u, 300, () => [p, p, p], 25);
    }
    check(`J.${j}-${lag}-${spread}.money`, W.conserved()); return { made: W.equity(a) - e0, let_in, size };
  };
  const say = (n: string, r: { made: bigint; let_in: number; size: bigint }) => { console.log(`${n}: let in ${r.let_in} of 10, made ${Number(r.made) / 1e6}, ${(Number(r.made * 1000n / r.size) / 100 * (r.let_in ? 10 / r.let_in : 0)).toFixed(2)} % of the order a time`); return r; };
  for (const j of [5n, 10n, 30n, 60n]) { const r = say(`JUMP ${Number(j) / 10} %, posted at once`, play(j, 0, 100n)); check(`J1.nothing-to-win-after-a-jump-of-${j}-thousandths`, r.made <= 0n, `made ${r.made}`); }
  // J2: what no gate on the posted price can stop. The pushers post an average of about 25 s, and he watches the pools himself. Recorded, not refused.
  for (const [j, s] of [[10n, 100n], [30n, 100n], [30n, 300n], [60n, 100n], [60n, 300n]]) { const r = say(`JUMP ${Number(j) / 10} %, known 25 s before the pushers, spread ${Number(s) / 100} %`, play(j, 62, s)); check(`J2.at-most-the-jump-${j}-${s}`, r.made <= (r.size * 10n * j) / 1000n, `made ${r.made}`); }
});

// the client's own exit and trade builders (async: they read accounts)
async function clientBuilders() {
  const { W, u } = start(), a = W.owner(5000n * U), b = W.owner(5000n * U), feedProof = { relayCfg: u.l.oracleCfg.publicKey, feed: u.feed };
  const clock = () => { const d = Buffer.alloc(40); d.writeBigUInt64LE(W.slot, 0); d.writeBigInt64LE(W.ts, 32); return { data: d, owner: PublicKey.default, lamports: 1n }; };
  const conn: any = { getMultipleAccountsInfo: async (ks: PublicKey[]) => ks.map((k) => (k.toBase58().startsWith("SysvarC1ock") ? clock() : W.get(k))) };
  const keys = { program: W.rc, cfg: u.rcfg, percolator: W.core, dex: W.dex, market: W.mkt(u), lpPortfolio: u.lp, rcPda: u.rcPda, feedProof };
  const trade = (o: Owner, buys: boolean, qty: bigint, x: any = {}) => buildTrade(conn, { ...keys, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, buys, qty, limitPx: rc.NO_LIMIT, ...x });
  const exit = (o: Owner) => buildExit(conn, { ...keys, holderPortfolio: o.pfl, holderOwner: o.kp.publicKey });
  let threw = ""; try { await trade(a, true, U, { feedProof: undefined }); } catch (e: any) { threw = e.message; } check("X1.an-order-without-the-price-accounts-is-not-built", /feedProof/.test(threw), threw);
  ok("X2.open-long", W.send(await trade(a, true, 100n * U), [a.kp])); ok("X2.open-short", W.send(await trade(b, false, 60n * U), [b.kp]));
  // the client's refusal text and the program agree at the edges of the age and of the distance
  const says = (oi = 0n) => (() => { const x = W.feedOf(u.feed); return rc.openRefusal({ price: x.price, old: x.price !== 0n && W.slot - x.publishSlot > rc.FEED_AGE, halted: false, capUsd: x.capUsd }, W.mark(u), 100n, oi); })(), chain = () => W.send(W.checkIx(u));
  eq("X3.cap-text", says(CAP + 1n), "cap"); W.wait(100 - Number(W.slot - W.feedOf(u.feed).publishSlot)); eq("X3.a-hundred-slots", says(), null); ok("X3.a-hundred-slots-chain", chain()); W.wait(1); eq("X3.one-more", says(), "old"); no("X3.one-more-chain", chain(), E.feedGate);
  { const x = await exit(a); check("X4.an-exit-without-a-price-asks-for-none", x.steps.map((s) => s.op).join() === "trade", x.desc.join("; ")); ok("X4.it-lands", W.send(x.ixs, [a.kp])); }
  let edge = 0n; while (edge + 1n <= ((ONE + edge + 1n) * 30n) / 10_000n) edge++; // the mark M is the quorum price plus floor(0.3 % of M): the gate never lets more through, whatever the spread
  for (const [id, d, far] of [["on-the-edge", edge, false], ["one-past-it", edge + 1n, true]] as [string, bigint, boolean][]) {
    W.all(u.feed, ONE); W.patch(W.mkt(u), (m: Buffer) => m.writeBigUInt64LE(ONE + d, MktOff.markPrice)); eq(`X5.${id}`, says(), far ? "far" : null); const s = chain(); check(`X5.${id}-chain`, s.ok === !far, `${s.code}`); W.wait(1); }
  W.patch(W.mkt(u), (m: Buffer) => m.writeBigUInt64LE(ONE, MktOff.markPrice)); W.all(u.feed, ONE);
  { const x = await exit(b); check("X6.what-was-opened-here-leaves-without-the-check", x.steps.map((s) => s.op).join() === "trade", x.desc.join("; ")); ok("X6.it-lands", W.send(x.ixs, [b.kp])); check("X6.money", W.conserved()); }
  { const c = W.owner(5000n * U), d = W.owner(5000n * U); ok("X7.somebody-is-short-against-the-pool", W.open(u, d, false, 50n * U)); W.trade(W.mkt(u), d, c, 20n * U); const x = await exit(c); check("X7.a-position-made-in-core-brings-it", x.steps.map((s) => s.op).join() === "feedCheck,trade", x.desc.join("; ")); ok("X7.it-lands", W.send(x.ixs, [c.kp])); }
}
void settle; void USER_TERMS; void le;
(async () => { if (!ONLY.length || ONLY.includes("client")) try { await clientBuilders(); } catch (e: any) { check("client.crash", false, String(e?.stack ?? e).slice(0, 900)); } finish("usermarket"); })();
