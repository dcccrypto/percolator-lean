/** Ways round the creator's lock (docs/creator-lock.md, "What the lock promises, and what not"), on real programs in the local simulator: funding that pays for ever, two keys for one pool, a least margin that keeps the last
 *  seats in, and what a trader can win from a locked pool in the seven days. Rows marked RED fail on the files of before. PARTS=FUNDING,KEYS runs only those parts. */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { check, finish, packFunding } from "@litesvm/world.js";
import { Case, U, core, rc, usd, type Seat } from "./empty-kit.js";
import * as ord from "../../client/orders.js";
import { termsDrain, userTermsOk } from "../../client/feedrelay.js";

const P0 = 100n * U, DAY = 86_400n, abs = (x: bigint) => (x < 0n ? -x : x), ONLY = process.env.PARTS?.split(",");
const part = (name: string, f: () => void) => { if (ONLY && !ONLY.includes(name)) return; const t = Date.now(); try { f(); } catch (e: any) { check(`${name}.runs-to-the-end`, false, String(e?.message ?? e).slice(0, 300)); } console.log(`TIME ${name} ${((Date.now() - t) / 1000).toFixed(1)} s`); };
const say = (c: Case) => c.W.send(rc.notice(c.W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]);
const trade = (c: Case, s: Seat, qty: bigint, ro = false, px = c.W.markOf(c.p) as bigint) => c.W.fast(s, { buys: qty > 0n, qty: abs(qty), ro }, { px });
const recs = (c: Case) => { const b = c.W.data(c.p.rcfg); return b.readBigUInt64LE(440) + b.readBigUInt64LE(448); };
const pct = (a: bigint, b: bigint) => `${(Number(a * 10_000n / b) / 100).toFixed(2)} %`;
/** the price stands at `px` for `slots`, posted and cranked every `every` */
const stand = (c: Case, px: bigint, slots: number, every = 7_200) => { for (let i = 0; i < slots; i += every) { c.W.wait(every); c.W.all(c.p.src.key, px); c.W.must(c.W.crankIx(c.W.relayOf(c.p.l))); } };

// ================================================================ (b) funding with the price standing still
const APP = packFunding({ max: 5n, decay: 3600n });
part("FUNDING", () => {
  const c0 = new Case({ pool: 1_000n * U, stakes: [] }), W0 = c0.W, feed = c0.p.src.key;
  const relay = (id: string, terms: any, want: number | null) => { const x = W0.launched(feed, terms), r = W0.send(W0.oracleIx(x, W0.relayOpts()), [x.oracleCfg]); check(id, want === null ? r.ok : !r.ok && r.code === want, r.ok ? "LANDED" : `refused with ${r.code}`);
    const t = core.parseMarket(W0.data(x.market.publicKey)), name = id.replace(" [RED]", ""); check(`${name}.the-client-says-the-same`, userTermsOk(t) === (want === null)); check(`${name}.and-whether-it-drains`, termsDrain(t) === (want !== null && !/fades/.test(id))); };
  relay("FUNDING.a-base-rate-is-refused [RED]", { fundingCfg: packFunding({ base: 1n, max: 5n, decay: 3600n }) }, 982); relay("FUNDING.the-reading-s-terms-are-refused [RED]", { fundingCfg: packFunding({ base: 10_000n, max: 100n }) }, 982);
  relay("FUNDING.a-limit-over-5-is-refused [RED]", { fundingCfg: packFunding({ max: 6n, decay: 3600n }) }, 982); relay("FUNDING.one-that-never-fades-is-refused [RED]", { fundingCfg: packFunding({ max: 5n }) }, 982);
  relay("FUNDING.one-that-fades-late-is-refused [RED]", { fundingCfg: packFunding({ max: 5n, decay: 3601n }) }, 982); relay("FUNDING.a-large-least-margin-is-refused [RED]", { minMm: 1_001n }, 982);
  relay("FUNDING.a-liquidation-fee-over-1-percent-is-refused [RED]", { liqFeeBps: 101n }, 982); relay("FUNDING.one-of-1-percent", { liqFeeBps: 100n }, null);
  relay("FUNDING.a-least-margin-over-10-percent-is-refused [RED]", { mmBps: 1_001n }, 982); relay("FUNDING.one-of-97-percent-is-refused [RED]", { imBps: 10_000n, mmBps: 9_700n }, 982); relay("FUNDING.an-opening-margin-of-100-percent", { imBps: 10_000n }, null);
  relay("FUNDING.what-our-app-sends", { fundingCfg: APP, minMm: 1_000n }, null); relay("FUNDING.none", { fundingCfg: 0n, minMm: 1_000n }, null);
  // the same wallet, the same seven days, the price never moves: on a market as it could be made before, and on one as it can be made now
  const drain = (terms: any) => { const c = new Case({ pool: 10_000n * U, stakes: [500n * U], terms }), W = c.W, s = c.sit("s", 2_000n * U); const r = trade(c, s, -19n * U); if (!r.ok) throw new Error(`opens: ${r.code}`); const was = W.money(s.pfl) as bigint; say(c); stand(c, P0, 1_440_000); W.money(c.p.lp); return { pool: 10_000n * U - (W.money(c.p.lp) as bigint), got: (W.money(s.pfl) as bigint) - was, book: W.data(c.p.rcfg).readBigUInt64LE(392) as bigint }; };
  const a = drain({ fundingCfg: packFunding({ base: 10_000n, max: 100n }) }), b = drain({ fundingCfg: APP });
  check("FUNDING.the-old-terms-pay-with-the-price-standing-still", a.got > 200n * U && a.book === 0n, `the pool pays ${usd(a.pool)} (${pct(a.pool, 10_000n * U)}), the seat gets ${usd(a.got)}, the loss book says ${usd(a.book)}`);
  check("FUNDING.the-terms-of-now-pay-nothing", b.got <= 0n && b.pool <= 0n, `the pool pays ${usd(b.pool)}, the seat gets ${usd(b.got)}`);
});

// ================================================================ (c) one key gives notice and takes the money out
part("KEYS", () => {
  const c = new Case({ pool: 1_000n * U, stakes: [] }), W = c.W, other = Keypair.generate(); W.lamports(other.publicKey, 1_000_000_000);
  const pool = (lpAuth?: PublicKey) => { try { const u = W.userMarket(c.p.src.key, 1_000n * U, {}, { spreadBps: 100n, ...(lpAuth ? { lpAuth } : {}) }); return { u, code: null }; } catch (e: any) { return { u: null, code: Number(/refused with (\d+)/.exec(String(e.message))?.[1] ?? -1) }; } };
  const two = pool(other.publicKey), none = pool(PublicKey.findProgramAddressSync([Buffer.from("vault")], W.rc)[0]), one = pool();
  check("KEYS.a-second-key-for-the-money-is-refused [RED]", two.code === 1028, two.u ? "LANDED" : `refused with ${two.code}`); check("KEYS.nor-an-address-that-cannot-sign-notice [RED]", none.code === 1028, none.u ? "LANDED" : `refused with ${none.code}`); check("KEYS.the-creator-s-own", one.u !== null, `${one.code}`);
  if (two.u) { const by = (k: Keypair) => W.send(rc.notice(W.rc, { cfg: two.u.rcfg, creator: k.publicKey }), [k]); const a = by(other), b = by(two.u.l.creator); console.log(`  before: notice by the key of the money ${a.ok ? "lands" : a.code}, by the wallet that made the pool ${b.ok ? "lands" : b.code}`); }
  try { const p = W.pyth(20_000n * U, {}, { lpAuth: other.publicKey }); check("KEYS.a-pool-on-a-public-feed-is-free-to-choose", !!p); } catch (e: any) { check("KEYS.a-pool-on-a-public-feed-is-free-to-choose", false, String(e.message).slice(0, 80)); }
});

// ================================================================ the controller is upgraded before the relay: a market that an older relay took gets no pool, so it never shows a lock
part("ORDER", () => {
  const c = new Case({ pool: 1_000n * U, stakes: [] }), W = c.W, make = (relayed: any) => { try { const u = W.userMarket(c.p.src.key, 1_000n * U, {}, { spreadBps: 100n }, relayed); return { code: null, lock: rc.lockOf(W.data(u.rcfg)) !== null }; } catch (e: any) { return { code: Number(/refused with (\d+)/.exec(String(e.message))?.[1] ?? -1), lock: false }; } };
  for (const [id, t] of [["a-base-rate", { fundingCfg: packFunding({ base: 10_000n, max: 100n }) }], ["a-limit-over-5", { fundingCfg: packFunding({ max: 6n, decay: 3600n }) }], ["funding-that-stays", { fundingCfg: packFunding({ max: 5n }) }], ["a-large-least-margin", { minMm: 10n * U }], ["a-high-liquidation-fee", { liqFeeBps: 101n }], ["a-high-least-margin", { mmBps: 1_001n }], ["a-thin-margin", { imBps: 1_999n }]] as [string, any][]) { const r = make(t); check(`ORDER.no-pool-on-${id} [RED]`, r.code === 982, r.code === null ? `LANDED${r.lock ? ", with a lock" : ""}` : `refused with ${r.code}`); }
  const g = make({ fundingCfg: APP }); check("ORDER.a-pool-on-what-our-app-sends", g.code === null && g.lock, `${g.code}`);
});

// ================================================================ after the end: the creator has left, the market is empty and still active. What is left in it and how it ends
part("AFTER", () => {
  const left = (stakes: bigint[]) => { const c = new Case({ pool: 10_000n * U, stakes, terms: { tradeFeeBps: 50n } }), W = c.W, s = c.stakers[0], n = s ? (s.shares() as bigint) : 0n; if (s) { W.must(s.ask(n), [s.k]); s.asked = true; } const a = c.sit("a", 2_000n * U, 10n * U); c.trade("a", -5n * U, true); say(c); W.days(7); W.wait(2_000); W.step(c.p, P0, 2); const r = W.under(c.p, [a]); if (!r.ok || recs(c) !== 0n) throw new Error(`op 22: ${r.code}, records ${recs(c)}`); return { c, W, s, n, a, fees: c.M().rewardAccrued as bigint }; };
  const out = (c: Case) => { const b = c.W.balance(c.lpTok) as bigint, r = c.lpOut(); return { ok: !!r?.ok && c.F(c.p.lp)!.capital === 0n, got: (c.W.balance(c.lpTok) as bigint) - b }; };
  { // the order of the page: pay the fees out, then the pool's money, then let the price stop
    const { c, W, s, n, fees } = left([100n * U]); check("AFTER.fees-wait-at-the-end", fees > 0n, usd(fees)); check("AFTER.first-the-fees", c.distribute() && c.M().rewardAccrued === 0n); const o = out(c); check("AFTER.then-the-pool-in-one-go", o.ok && o.got > 10_000n * U && c.M().status === 0, `${usd(o.got)}, status ${c.M().status}`);
    const late = c.sit("late", 100n * U), r = trade(c, late, U); check("AFTER.the-empty-market-stays-shut", !r.ok, `${r.code}`); check("AFTER.no-new-fees-can-come", c.M().rewardAccrued === 0n && c.M().oiLong === 0n);
    const f = W.stake(c.p.l, 50n * U), k = f.shares() as bigint; W.must(f.ask(k), [f.k]); W.wait(2_000); const b0 = W.balance(f.tok) as bigint; W.must(f.take(k), [f.k]); check("AFTER.a-stake-that-came-too-late-leaves-again", (W.balance(f.tok) as bigint) - b0 >= 50n * U - 10n, usd((W.balance(f.tok) as bigint) - b0));
    check("AFTER.nobody-posts-and-anybody-ends-it", c.dead().ok && W.send(core.resolveMarket(W.core, { market: c.m })).ok && c.M().status === 2); const b1 = W.balance(s.tok) as bigint; W.must(s.take(n), [s.k]); const got = (W.balance(s.tok) as bigint) - b1, part = (fees * 1600n) / 10_000n; check("AFTER.then-the-stake-gets-its-part-of-the-fees", got >= 100n * U + part - 10_000n, `${usd(got)}, its part of the fees ${usd(part)}`);
  }
  { // the pool's money first, and nobody pays the fees out: a large stake comes in just before the payout and takes the stakers' part, with no loss that could still come
    const { c, W, fees } = left([100n * U]), o = out(c), b = W.staker(c.p.l, 100_000n * U), r = W.send([b.new_, b.put()], [b.receipt, b.k]), d = c.distribute(); W.wait(151); const k = b.shares() as bigint; W.must(b.ask(k), [b.k]); W.wait(1_501); const was = W.balance(b.tok) as bigint; W.must(b.take(k), [b.k]);
    const won = (W.balance(b.tok) as bigint) - was - 100_000n * U, part = (fees * 1600n) / 10_000n; check("AFTER.a-large-stake-before-the-payout-takes-the-stakers-part", o.ok && r.ok && d && won > (part * 99n) / 100n && won <= part, `${usd(won)} of ${usd(part)}`);
  }
  { // what the keeper does instead: the last close and the payout in one transaction. A stake that comes after it gets none of these fees; the creator then takes the pool's money
    const c = new Case({ pool: 10_000n * U, stakes: [100n * U], terms: { tradeFeeBps: 50n } }), W = c.W, a = c.sit("a", 2_000n * U, 10n * U); c.trade("a", -5n * U, true); say(c); W.days(7); W.wait(2_000); W.step(c.p, P0, 2); const fees = c.M().rewardAccrued as bigint, had = c.M().buffer as bigint;
    const one = W.send([ord.closeUnder(W.at(c.p), { relayCfg: c.p.l.oracleCfg.publicKey, source: c.p.src.key, seats: [{ seat: a.seat, portfolio: a.pfl }] }), ...[W.distributeIx(c.p.l, W.payees(c.p.l))].flat()]), got = (c.M().buffer as bigint) - had;
    check("AFTER.the-last-close-and-the-payout-in-one-transaction", one.ok && recs(c) === 0n && c.M().rewardAccrued === 0n && got >= (fees * 1600n) / 10_000n && one.bytes <= 1_232, `${one.ok ? `${one.bytes} bytes` : one.code}; the buffer gets ${usd(got)}`);
    const b = W.stake(c.p.l, 100_000n * U); W.wait(151); const k = b.shares() as bigint; W.must(b.ask(k), [b.k]); W.wait(1_501); const o = out(c), d = c.distribute(), was = W.balance(b.tok) as bigint; W.must(b.take(k), [b.k]); check("AFTER.then-a-large-stake-gets-nothing-of-them", o.ok && !d && (W.balance(b.tok) as bigint) - was <= 100_000n * U, `${usd((W.balance(b.tok) as bigint) - was)} of $100000 back; the creator ${usd(o.got)}`);
  }
  { // for the creator the wrong order loses nothing: the fees come into the pool, and op 5 pays once more
    const { c } = left([]), o = out(c), d = c.distribute(), p = out(c); check("AFTER.fees-paid-out-late-come-with-a-second-op-5", o.ok && d && p.ok && p.got > 0n, `${usd(o.got)}, then ${usd(p.got)}`); const W = c.W; check("AFTER.without-a-stake-the-market-goes", c.dead().ok && W.send(core.resolveMarket(W.core, { market: c.m })).ok && W.send(core.closeMarket(W.core, { market: c.m, rentTo: c.M().rentTo })).ok && !c.alive());
  }
});
part("RESOLVED", () => { // a locked market that ends before any notice: everything waits for the notice, nothing is lost
  const c = new Case({ pool: 10_000n * U, stakes: [100n * U], terms: { tradeFeeBps: 50n } }), W = c.W; c.sit("a", 2_000n * U, 10n * U); c.trade("a", -10n * U, true); check("RESOLVED.ends", c.dead().ok && W.send(core.resolveMarket(W.core, { market: c.m })).ok); const was = W.money(c.p.lp) as bigint; check("RESOLVED.fees-are-paid-out", c.distribute()); const all = W.money(c.p.lp) as bigint;
  const r = c.lpOut(); check("RESOLVED.the-pool-stays-locked", all > was && !!r && !r.ok && r.code === 1056, `${r?.code}`); check("RESOLVED.notice", say(c).ok); W.days(7); const b = W.balance(c.lpTok) as bigint, e = c.lpOut(); check("RESOLVED.then-all-of-it-with-the-fees", !!e?.ok && (W.balance(c.lpTok) as bigint) - b === all, usd((W.balance(c.lpTok) as bigint) - b));
});

// ================================================================ (d) small pools give everything back
part("SMALL", () => {
  for (const [cents, terms] of [[100, {}], [200, {}], [500, { fundingCfg: APP }], [1_050, { fundingCfg: APP }], [2_000, {}]] as [number, any][]) {
    const money = BigInt(cents) * 10_000n, c = new Case({ pool: money, stakes: [500n * U], terms }), W = c.W, q = (money * U) / (P0 * 25n), x = c.sit("x", 50n * U), y = c.sit("y", 50n * U), w = c.sit("w", 50n * U); const o = [trade(c, x, q), trade(c, y, -q), trade(c, w, -2n * q)].map((r) => (r.ok ? "ok" : r.code));
    say(c); W.days(7); W.step(c.p, P0, 2); for (let i = 0; i < 6 && recs(c) > 0n; i++) { W.two(c.p, x, y); W.two(c.p, x, w); W.under(c.p, [x, y, w]); W.step(c.p, P0, 2); }
    const left = recs(c), was = W.balance(c.lpTok) as bigint, r = c.lpOut(); check(`SMALL.${usd(money)}.empties`, left === 0n && !!r?.ok && c.F(c.p.lp)!.capital === 0n, `seats of ${usd((q * P0) / U)} open ${o}; records left ${left}; the creator gets ${usd((W.balance(c.lpTok) as bigint) - was)}, ${r?.code ?? "landed"}`);
  }
  // why the least margin has a limit: a market of before with one of $10, and less than that in the pool
  const c = new Case({ pool: 10_500_000n, stakes: [500n * U], terms: { minMm: 10n * U, fundingCfg: packFunding({ base: 10_000n, max: 100n }) } }), W = c.W, x = c.sit("x", 50n * U), y = c.sit("y", 50n * U), w = c.sit("w", 50n * U); trade(c, x, 5_000n); trade(c, y, -5_000n); trade(c, w, -15_000n);
  for (let i = 0; i < 650 && (W.money(c.p.lp) as bigint) >= 9_500_000n; i++) stand(c, P0, 7_200); trade(c, w, 15_000n, true); say(c); W.days(7); W.step(c.p, P0, 2); W.two(c.p, x, y); W.under(c.p, [x, y]); const held = recs(c), r = c.lpOut();
  console.log(`  a least margin of $10 and ${usd(W.money(c.p.lp))} in the pool: records ${held}, op 5 ${r?.code ?? "landed"}`); check("SMALL.why-the-least-margin-has-a-limit", held > 0n && r?.code === 1036);
  // the same with the least margin of today, in a pool of less than $0.001: a tenth of a cent paid in lets it go on
  const d = new Case({ pool: 1_150n, stakes: [], terms: { minMm: 1_000n, fundingCfg: APP }, dials: { spreadBps: 100n, lLaunch: 400n, lev: [400n, 400n, 400n] } }), V = d.W, a = d.sit("x", 100_000n), b = d.sit("y", 100_000n), e = d.sit("z", 100_000n); trade(d, a, 1n); trade(d, b, -1n); trade(d, e, 1n);
  d.walk(290n * U, 200, false); trade(d, e, -1n, true); for (const k of [a.pfl, b.pfl, e.pfl, d.p.lp]) if (V.held(k).length) V.send(V.refreshOf(k)); const had = V.money(d.p.lp) as bigint; say(d); V.days(7); V.step(d.p, V.markOf(d.p) as bigint, 2); V.two(d.p, a, b); V.under(d.p, [a, b]);
  const stuck = recs(d), no = d.lpOut(), top = V.send(core.depositCollateral(V.core, { dex: V.dex, portfolio: d.p.lp, depositor: d.C.publicKey, sourceToken: V.token(d.C.publicKey, 1_200n), mint: V.mint, vault: V.vault, amount: 1_200n }), [d.C]); V.under(d.p, [a, b]); const t0 = V.balance(d.lpTok) as bigint, yes = d.lpOut();
  check("SMALL.under-a-tenth-of-a-cent-a-top-up-lets-it-go", had < 1_000n && stuck > 0n && no?.code === 1036 && top.ok && recs(d) === 0n && !!yes?.ok && (V.balance(d.lpTok) as bigint) - t0 >= had + 1_190n, `${had} atoms in the pool, records ${stuck}, op 5 ${no?.code}; after 1,200 more ${recs(d)}, and ${(V.balance(d.lpTok) as bigint) - t0} come out`);
});

// ================================================================ (d) the pool's gain is larger than its money and not paid yet: op 23 counts it, op 22 does not. No stall all the same: each close by op 23 settles both seats, and that pays it; Core's op 10 (anybody) would too
part("OWED", () => {
  const c = new Case({ pool: 1_000n * U, stakes: [500n * U], terms: { imBps: 9_900n, mmBps: 1_000n }, dials: { lLaunch: 100n, lev: [100n, 100n, 100n] } }), W = c.W, w = c.sit("w", 6_000n * U), x = c.sit("x", 3_000n * U), o = [trade(c, w, -1_900_000n), trade(c, x, 950_000n)].map((r) => (r.ok ? "ok" : r.code));
  c.walk(1_500n * U, 420); const px = W.markOf(c.p) as bigint; say(c); W.days(7); W.step(c.p, px, 2);
  const go = () => { for (let i = 0; i < 4 && recs(c) > 0n; i++) { W.two(c.p, x, w); W.under(c.p, [x, w]); W.under(c.p, [w, x]); W.step(c.p, px, 2); } return recs(c); }, q0 = [W.size(c.p, x), W.size(c.p, w)], stuck = go(), q1 = [W.size(c.p, x), W.size(c.p, w)];
  for (const k of [w.pfl, x.pfl, c.p.lp]) if (W.held(k).length) W.send(W.refreshOf(k)); const left = go(), r = c.lpOut();
  check("OWED.empties", o.every((v) => v === "ok") && left === 0n && !!r?.ok && c.F(c.p.lp)!.capital === 0n, `opened ${o}, the price at ${usd(px)}; seats ${q0} then ${q1}, records without a settlement ${stuck}, with one ${left}, op 5 ${r?.code ?? "landed"}`);
});

// ================================================================ (a) what a trader wins from a locked pool
/** one day: a seat with `share` percent of the pool, the price goes to `to`, the seat closes. What the pool lost */
const day = (c: Case, s: Seat, long: boolean, share: bigint, to: bigint) => { const W = c.W, eq = W.money(c.p.lp) as bigint, px = W.markOf(c.p) as bigint, q = (((eq * share) / 100n) * U) / px; const o = trade(c, s, long ? q : -q); if (!o.ok) return { code: o.code, lost: 0n }; c.walk(to, 260, true); const x = trade(c, s, long ? -q : q, true); return { code: x.ok ? null : x.code, lost: eq - (W.money(c.p.lp) as bigint) }; };
part("LUCK", () => { // one bet, the side right and the side wrong: what one wins the other pays, and both pay the spread and the fees. Who does not know the way wins nothing on average
  for (const m of [10n, 25n, 50n]) {
    const run = (long: boolean, up: boolean) => { const c = new Case({ pool: 10_000n * U, stakes: [500n * U], terms: { tradeFeeBps: 10n } }), s = c.sit("s", 5_000n * U), was = c.W.money(s.pfl) as bigint; const d = day(c, s, long, 15n, (P0 * (100n + (up ? m : -m))) / 100n); return { ...d, seat: (c.W.money(s.pfl) as bigint) - was }; };
    const all = [run(true, true), run(false, false), run(true, false), run(false, true)], right = (all[0].seat + all[1].seat) / 2n, wrong = (all[2].seat + all[3].seat) / 2n, mean = (right + wrong) / 2n;
    check(`LUCK.${m}-percent: a coin wins nothing`, all.every((x) => x.code === null) && right > 0n && mean < 0n, `knows the way: ${usd(right)} (${pct(right, 10_000n * U)} of the pool); is wrong: ${usd(wrong)}; with a coin: ${usd(mean)} a bet`);
  }
});
part("WEEK", () => { // knows every day's move before it comes, and the moves are as large as it wishes: the most that we found
  const run = (first: bigint, share: bigint, last: bigint, up: bigint, down: bigint) => { const c = new Case({ pool: 10_000n * U, stakes: [500n * U], terms: { tradeFeeBps: 10n } }), W = c.W, s = c.sit("s", 5_000n * U), t0 = W.ts as bigint; say(c); let px = P0, n = 0; const codes: any[] = [];
    for (let d = 0; d < 7; d++) { const long = d % 2 === 0, big = d === 0 || d === 6, to = long ? (px * (big ? 200n : up)) / 100n : (px * (big ? 50n : down)) / 100n, r = day(c, s, long, d === 0 ? first : d === 6 ? last : share, to); px = W.markOf(c.p); if (r.code) codes.push(`day ${d}: ${r.code}`); else n++; if (d < 6) while (W.ts - t0 < BigInt(d + 1) * DAY - 3_000n) { stand(c, px, 7_200); W.look(c.p); } }
    const seat = (W.money(s.pfl) as bigint) - 5_000n * U, lost = 10_000n * U - (W.money(c.p.lp) as bigint), before = W.ts < t0 + 7n * DAY, out = W.takeOut(s, W.money(s.pfl)); return { n, seat, lost, before, out: out.ok, codes }; };
  let most = 0n; for (const [f, s, l, up, down] of [[15n, 15n, 19n, 158n, 60n], [19n, 15n, 19n, 160n, 58n], [19n, 17n, 19n, 155n, 60n]]) { const r = run(f, s, l, up, down); if (r.lost > most) most = r.lost; console.log(`  shares ${f}/${s}/${l}, moves ${up}/${down}: ${r.n} bets, the pool loses ${usd(r.lost)} (${pct(r.lost, 10_000n * U)}), the seat wins ${usd(r.seat)}, takes it out before the end: ${r.before && r.out}; ${r.codes.join(", ")}`); }
  check("WEEK.at-most-the-stop-and-a-tenth-a-day", most > 3_000n * U && most < 6_200n * U, `most ${pct(most, 10_000n * U)}; the stop of a fifth once and a tenth a day after it would be 1 - 0.8 * 0.9^7 = 61.7 %`);
});
finish("creator-lock-ways");
