/** The creator's lock (docs/creator-lock.md), on real programs in the local simulator: birth, notice, the one door out, no opening after the end, op 22 on every seat, and what stays as it was.
 *  Rows marked RED fail on the files of the launch, those marked NEW on the first program with the lock (b2caba49). PARTS=BIRTH,DOOR runs only those parts; FROM, TO: the random markets of the last one. creator-lock.sh runs them side by side. */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { check, finish } from "@litesvm/world.js";
import { Case, MAX, TOKEN, U, core, rc, rng, usd, type Seat } from "./empty-kit.js";

const WEEK = 604_800n, P0 = 100n * U, abs = (x: bigint) => (x < 0n ? -x : x);
const ONLY = process.env.PARTS?.split(",");
const part = (name: string, f: () => void) => { if (ONLY && !ONLY.includes(name)) return; const t = Date.now(); try { f(); } catch (e: any) { check(`${name}.runs-to-the-end`, false, String(e?.message ?? e).slice(0, 300)); } console.log(`TIME ${name} ${((Date.now() - t) / 1000).toFixed(1)} s`); };
const lock = (c: Case) => rc.lockOf(c.W.data(c.p.rcfg));
const say = (c: Case, by: Keypair = c.C) => c.W.send(rc.notice(c.W.rc, { cfg: c.p.rcfg, creator: by.publicKey }), [by]);
const no = (id: string, r: any, code: number) => check(id, !!r && !r.ok && r.code === code, r?.ok ? "LANDED" : `refused with ${r?.code} (want ${code})`);
const yes = (id: string, r: any) => check(id, !!r?.ok, r?.ok ? "" : `refused with ${r?.code}\n${(r?.logs ?? []).slice(-5).join("\n")}`);
const got = (c: Case, f: () => any) => { const b = c.W.balance(c.lpTok) as bigint, r = f(); return { r, got: (c.W.balance(c.lpTok) as bigint) - b }; };
/** notice, then the clock goes to the end; the servers go on, so the price is young */
const toEnd = (c: Case, px = c.W.markOf(c.p) as bigint) => { const r = say(c); c.W.days(7); if (c.alive() && c.M().status === 0) c.W.step(c.p, px, 2); return r; };
/** the servers' price now; the mark stays. A price of the same second would not count */
const post = (c: Case, px: bigint) => { c.W.wait(5); c.W.all(c.p.src.key, px); };
const eq = (c: Case, k: PublicKey) => { if (c.W.held(k).length) c.W.send(c.W.refreshOf(k)); const f = c.F(k)!; return f.capital + f.totalLockedMm + f.legs.reduce((x: bigint, l: any) => x + l.posPnl, 0n); };
const recs = (c: Case) => { const b = c.W.data(c.p.rcfg); return b.readBigUInt64LE(440) + b.readBigUInt64LE(448); };
const size = (c: Case, s: { pfl: PublicKey }) => c.W.size(c.p, s) as bigint;
const trade = (c: Case, s: Seat, qty: bigint, ro = false, px = c.W.markOf(c.p) as bigint) => c.W.fast(s, { buys: qty > 0n, qty: abs(qty), ro }, { px });

// ================================================================ birth
part("BIRTH", () => {
  const c = new Case({ pool: 10_000n * U }), W = c.W, l = lock(c);
  check("BIRTH.locked-for-ever [RED]", l !== null && l.end === null); check("BIRTH.no-report-key", rc.parseRiskCfg(W.data(c.p.rcfg)).riskKey.equals(PublicKey.default));
  no("BIRTH.nothing-leaves-an-empty-market [RED]", c.lpOut(1n), 1056); no("BIRTH.not-all-of-it-either [RED]", c.lpOut(), 1056);
  W.must(W.payIx(6, c.p.lp, c.C.publicKey, W.token(c.C.publicKey, 500n * U), 500n * U), [c.C]); no("BIRTH.nor-money-added-later [RED]", c.lpOut(500n * U), 1056);
  no("BIRTH.report-is-refused", W.send(rc.report(W.rc, { cfg: c.p.rcfg, riskKey: c.C.publicKey, lCapX100: 1n, nMultBps: 1n, attestedDepth: 0n }), [c.C]), 1028);
  // whoever could sign for the 32 bytes of the lock would be the report key: the op says no before it looks at the key
  no("BIRTH.the-lock-is-no-key [RED]", W.send(Object.assign(rc.report(W.rc, { cfg: c.p.rcfg, riskKey: new PublicKey(W.data(c.p.rcfg).subarray(200, 232)), lCapX100: 1n, nMultBps: 1n, attestedDepth: 0n }), { keys: [{ pubkey: c.p.rcfg, isSigner: false, isWritable: true }, { pubkey: new PublicKey(W.data(c.p.rcfg).subarray(200, 232)), isSigner: false, isWritable: false }] })), l ? 1028 : -1);
});

// ================================================================ the notice
part("NOTICE", () => {
  const c = new Case({ pool: 10_000n * U }), W = c.W, x = Keypair.generate(); W.lamports(x.publicKey, 1_000_000_000);
  no("NOTICE.a-stranger-cannot [RED]", say(c, x), 1028);
  const un = rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }); un.keys[1].isSigner = false; const r0 = W.send(un); check("NOTICE.not-without-a-signature", !r0.ok && lock(c)?.end !== W.ts + WEEK);
  const a = c.sit("a", 500n * U, 5n * U), t = W.ts as bigint, before = W.data(c.p.rcfg), r = say(c); yes("NOTICE.lands-while-somebody-holds [RED]", r); check("NOTICE.seven-days-of-the-chain [RED]", lock(c)?.end === t + WEEK, `${lock(c)?.end}`);
  const after = W.data(c.p.rcfg); check("NOTICE.changes-nothing-else", before.subarray(0, 200).equals(after.subarray(0, 200)) && before.subarray(208).equals(after.subarray(208)));
  no("NOTICE.once [RED]", say(c), 1058); W.days(3); no("NOTICE.not-later-either [RED]", say(c), 1058);
  yes("NOTICE.trading-goes-on", trade(c, a, 2n * U)); c.walk(110n * U, 60); const q = size(c, a); yes("NOTICE.op-22-before-the-end", W.under(c.p, [a])); check("NOTICE.and-leaves-a-healthy-seat", size(c, a) === q);
  yes("NOTICE.out", trade(c, a, -q, true)); no("NOTICE.flat-but-too-early [RED]", c.lpOut(), 1056); W.clock(W.slot, t + WEEK - 1n); no("NOTICE.one-second-too-early [RED]", c.lpOut(), 1056);
  W.clock(W.slot, t + WEEK); const o = got(c, () => c.lpOut()); check("NOTICE.at-the-end-everything", !!o.r?.ok && o.got > 9_000n * U && c.F(c.p.lp)!.capital === 0n, `${usd(o.got)}, ${o.r?.code ?? "landed"}`);
  no("NOTICE.not-again-after-the-end [RED]", say(c), 1058);
});

// ================================================================ the ways round: a dead, a wound-down and a deleted market
part("DOOR", () => {
  const c = new Case({ pool: 10_000n * U, stakes: [] }), W = c.W; const b = c.sit("b", 300n * U, 10n * U); c.walk(60n * U, 200);
  W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: b.pfl, markets: [c.m] })); check("DOOR.the-debt-ends-the-market", c.M().status === 1 && c.M().buffer === 0n); no("DOOR.wound-down [RED]", c.lpOut(), 1056);
  W.send([W.refreshOf(c.p.lp), core.clearDeadLeg(W.core, { market: c.m, portfolio: c.p.lp })]); yes("DOOR.resolve", W.send(core.resolveMarket(W.core, { market: c.m }))); const g = c.leg(c.p.lp); if (g) W.send(core.claimResolved(W.core, { market: c.m, portfolio: c.p.lp, place: g.index })); no("DOOR.resolved [RED]", c.lpOut(), 1056);
  c.distribute(); yes("DOOR.delete", W.send(core.closeMarket(W.core, { market: c.m, rentTo: c.M().rentTo }))); check("DOOR.deleted", !c.alive());
  no("DOOR.the-first-attack: the market is gone [RED]", c.lpOut(), 1056);
  const other = new Keypair(); const ix = rc.lpWithdraw(W.rc, { cfg: c.p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: c.p.lp, rcPda: c.p.rcPda, lpAuth: c.C.publicKey, destTok: c.lpTok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: other.publicKey, amount: 1n }); no("DOOR.nor-with-another-market [RED]", W.send(ix, [c.C]), 1056);
  yes("DOOR.notice-without-a-market [RED]", say(c)); W.days(6.99); no("DOOR.not-yet [RED]", c.lpOut(), 1056); W.days(0.02); const o = got(c, () => c.lpOut()); check("DOOR.then-everything", o.r?.ok && o.got > 9_000n * U && c.F(c.p.lp)!.capital === 0n, `${usd(o.got)}`);
});

// ================================================================ from the end on: nobody opens
part("OPEN", () => {
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", 900n * U, 6n * U), b = c.sit("b", 900n * U, -4n * U), n = c.sit("n", 900n * U), d = c.sit("d", 900n * U, 3n * U), e = c.sit("e", 900n * U, 2n * U);
  yes("OPEN.notice [RED]", say(c)); W.days(6.9); W.step(c.p, P0, 2); yes("OPEN.just-before-the-end", trade(c, n, U)); W.days(0.1); W.step(c.p, P0, 2);
  no("OPEN.a-new-position [RED]", trade(c, c.sit("late", 900n * U), U), 1057); no("OPEN.a-larger-one [RED]", trade(c, a, U), 1057); no("OPEN.a-larger-short [RED]", trade(c, b, -U), 1057);
  no("OPEN.a-turn [RED]", trade(c, a, -7n * U), 1057); check("OPEN.nothing-moved", size(c, a) === 6n * U && size(c, b) === -4n * U);
  yes("OPEN.a-part-closes", trade(c, a, -2n * U, true)); check("OPEN.a-part-is-closed", size(c, a) === 4n * U); yes("OPEN.closes-without-the-flag-too", trade(c, a, -4n * U)); check("OPEN.flat", size(c, a) === 0n);
  yes("OPEN.the-other-side-too", trade(c, b, 4n * U, true));
  yes("OPEN.the-owner-s-own-wish", W.ask(d)); for (let i = 0; i < 4; i++) W.step(c.p, P0, 6); yes("OPEN.is-settled", W.settleAsk(d)); check("OPEN.settled", size(c, d) === 0n);
  yes("OPEN.money-out-of-a-seat", W.takeOut(a, 100n * U)); W.lamports(e.kp.publicKey, 1_000_000_000); yes("OPEN.a-seat-is-closed-and-paid", trade(c, e, -2n * U, true));
});

// ================================================================ from the end on: anybody closes any seat, at the worse of mark and source
part("CLOSE", () => {
  for (const [name, off] of [["at-the-mark", 0n], ["source-0.9-below", -90n], ["source-0.9-above", 90n]] as [string, bigint][]) {
    const c = new Case({ pool: 20_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", 2_000n * U, 5n * U), b = c.sit("b", 2_000n * U, -5n * U); toEnd(c, P0); const m = W.markOf(c.p) as bigint, src = m + (m * off) / 10_000n; post(c, src);
    const ea = eq(c, a.pfl), eb = eq(c, b.pfl), r = W.under(c.p, [a, b]); yes(`CLOSE.${name}`, r); check(`CLOSE.${name}.both-flat [RED]`, size(c, a) === 0n && size(c, b) === 0n && recs(c) === 0n);
    const la = ea - eq(c, a.pfl), lb = eb - eq(c, b.pfl), fee = (5n * m * c.M().tradeFeeBps) / 10_000n + 2n, wa = off < 0n ? 5n * (m - src) : 0n, wb = off > 0n ? 5n * (src - m) : 0n;
    check(`CLOSE.${name}.the-price-and-no-fee-for-a-liquidation [RED]`, size(c, a) === 0n && la >= wa && la <= wa + fee && lb >= wb && lb <= wb + fee, `long pays ${usd(la)} (the source costs ${usd(wa)}), short ${usd(lb)} (${usd(wb)}); Core's fee at most ${usd(fee)}; the liquidation fee would be ${usd((5n * m * c.M().liqFeeBps) / 10_000n)}`);
    const o = got(c, () => c.lpOut()); check(`CLOSE.${name}.the-creator-takes-the-rest [RED]`, o.r?.ok && c.F(c.p.lp)!.capital === 0n && W.conserved(), `${usd(o.got)}, ${o.r?.code ?? "landed"}`);
  }
});
part("FAR", () => { // more than 1 % apart: op 22 is what it was. The second attack's run 2: a dip of 10 % that the mark has not followed takes nothing from a healthy seat, then the mark follows and it goes at that price
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", 2_000n * U, 5n * U); toEnd(c, P0); const m = W.markOf(c.p) as bigint;
  post(c, (m * 90n) / 100n); let r = W.under(c.p, [a]); yes("FAR.no-error", r); check("FAR.a-dip-takes-nothing", size(c, a) === 5n * U); post(c, (m * 10_102n) / 10_000n); yes("FAR.just-over-one-percent", W.under(c.p, [a])); check("FAR.takes-nothing", size(c, a) === 5n * U);
  c.walk((m * 90n) / 100n, 200); const m2 = W.markOf(c.p) as bigint, e0 = eq(c, a.pfl); check("FAR.the-mark-lives-after-the-end", m2 === (m * 90n) / 100n, `${usd(m2)}`); yes("FAR.now", W.under(c.p, [a])); check("FAR.closed-near-the-mark [RED]", size(c, a) === 0n && e0 - eq(c, a.pfl) <= (5n * m2) / 100n + 2n * U, `${usd(e0 - eq(c, a.pfl))}`);
});
/** `n` looks at a price that is 1.5 % from the mark, on one side and then on the other; stops when no record is open or the market is not active. How many it took */
const apart = (c: Case, l: Seat[], n: number) => { let i = 0; for (; i < n && recs(c) !== 0n && c.M().status === 0; i++) { const m = c.W.markOf(c.p) as bigint; post(c, (m * (i % 2 ? 10_150n : 9_850n)) / 10_000n); c.W.under(c.p, l); c.W.send(c.W.priceIxs(c.p.l)); c.W.under(c.p, l); } return i; };
part("LAST", () => { // from a day after the end on op 22 closes every seat, however far the source is, at most 1 % from the mark
  { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", 2_000n * U, 5n * U), b = c.sit("b", 2_000n * U, -3n * U), d = c.sit("d", U, 5_000n), l = [a, b, d]; toEnd(c, P0); const end = lock(c)!.end!;
    const n = apart(c, l, 40); check("LAST.the-first-day-as-before", n === 40 && l.every((s) => size(c, s) !== 0n)); no("LAST.held", c.lpOut(), 1036);
    W.clock(W.slot, end + 86_300n); W.step(c.p, W.markOf(c.p), 2); const m = W.markOf(c.p) as bigint; W.clock(W.slot + 5n, end + 86_399n); W.all(c.p.src.key, (m * 9_850n) / 10_000n); yes("LAST.a-second-before", W.under(c.p, l)); check("LAST.a-second-before.nobody", l.every((s) => size(c, s) !== 0n));
    W.clock(W.slot + 2n, end + 86_400n); const e = l.map((s) => eq(c, s.pfl)); yes("LAST.a-day-after", W.under(c.p, l)); check("LAST.a-day-after.all-closed [NEW]", l.every((s) => size(c, s) === 0n) && recs(c) === 0n); yes("LAST.a-second-call-says-no-error", W.under(c.p, l));
    const lost = l.map((s, i) => e[i] - eq(c, s.pfl)), f = c.M().tradeFeeBps + 1n; check("LAST.one-percent-and-the-fee [NEW]", lost[0] >= 5n * (m / 100n) && lost[0] <= (5n * m * (100n + f)) / 10_000n && lost[1] <= (3n * m * f) / 10_000n && lost[2] <= (5_000n * m * (100n + f)) / 10_000n / U + 2n, `mark ${usd(m)}, source 1.5 % below: long of 5 pays ${usd(lost[0])}, short of 3 ${usd(lost[1])}, the small one ${usd(lost[2])}`);
    const o = got(c, () => c.lpOut()); check("LAST.the-creator-takes-the-rest [NEW]", o.r?.ok && c.F(c.p.lp)!.capital === 0n && W.conserved(), `${usd(o.got)}, ${o.r?.code ?? "landed"}`); for (const s of l) yes(`LAST.${l.indexOf(s)}-takes-its-money`, W.takeOut(s, c.F(s.pfl)!.capital)); }
  for (const far of [-5_000n, -1_000n, 1_000n, 5_000n]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", 2_000n * U, 5n * U), b = c.sit("b", 2_000n * U, -3n * U); toEnd(c, P0); W.days(1); W.step(c.p, P0, 2); const m = W.markOf(c.p) as bigint; post(c, (m * (10_000n + far)) / 10_000n);
    const ea = eq(c, a.pfl), eb = eq(c, b.pfl), p0 = eq(c, c.p.lp), r = W.under(c.p, [a, b]), la = ea - eq(c, a.pfl), lb = eb - eq(c, b.pfl), p1 = eq(c, c.p.lp), f = c.M().tradeFeeBps + 1n, top = (q: bigint, x: bigint) => (q * m * (x + f)) / 10_000n;
    check(`LAST.source-${far}`, !!r?.ok && recs(c) === 0n && la <= top(5n, far < 0n ? 100n : 0n) && lb <= top(3n, far > 0n ? 100n : 0n) && p1 >= p0, `[NEW] source ${Number(far) / 100} % from the mark: long of 5 pays ${usd(la)}, short of 3 ${usd(lb)}, the pool ${usd(p1 - p0)} more`); }
  { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", 2_000n * U, 5n * U); W.days(30); W.step(c.p, P0, 2); yes("LAST.no-notice", W.under(c.p, [a])); check("LAST.no-notice.nobody", size(c, a) !== 0n); }
});
part("FIRST", () => { // the other way round: the side that wins by the run is closed first, at the old mark, and leaves without what the run was worth to it; the pool gets it from the losing side
  for (const x of [-2_500n, 2_500n]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, up = x > 0n, q = 20n * U, lose = c.sit("lose", 4_000n * U, up ? -q : q), win = c.sit("win", 4_000n * U, up ? q : -q); toEnd(c, P0); W.days(1); W.step(c.p, P0, 2); const p0 = eq(c, c.p.lp), w0 = eq(c, win.pfl), m = W.markOf(c.p) as bigint, real = (m * (10_000n + x)) / 10_000n, v = 20n * m;
    W.wait(4_400n); W.all(c.p.src.key, real); yes(`FIRST.${x}`, W.under(c.p, [win])); check(`FIRST.${x}.the-winner-is-out-at-the-old-mark [NEW]`, size(c, win) === 0n && abs(eq(c, win.pfl) - w0) <= (v * 12n) / 10_000n, usd(eq(c, win.pfl) - w0)); c.walk(real, 200); W.under(c.p, [lose]); for (let i = 0; i < 2; i++) for (const k of [lose.pfl, c.p.lp]) eq(c, k);
    const d = eq(c, c.p.lp) - p0; check(`FIRST.${x}.the-pool-has-the-run [NEW]`, recs(c) === 0n && W.conserved() && d >= (v * 24n) / 100n && d <= (v * 26n) / 100n, `the pool has ${usd(d)} more, on a position of ${usd(v)}`); }
});
part("PAUSE", () => { // no price for 4,400 slots around that day, and the token's price ran meanwhile: who is closed at the first price leaves at the old mark. The other side has to go at the same look, or it wins what he did not lose
  for (const x of [-2_500n, 2_500n]) for (const wait of [0, 20, 400]) {
    const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, up = x > 0n, q = 20n * U, lose = c.sit("lose", 4_000n * U, up ? -q : q), win = c.sit("win", 4_000n * U, up ? q : -q); toEnd(c, P0); W.days(1); W.step(c.p, P0, 2); const p0 = eq(c, c.p.lp), m = W.markOf(c.p) as bigint, real = (m * (10_000n + x)) / 10_000n;
    W.wait(4_400n); W.all(c.p.src.key, real); yes(`PAUSE.${x}.${wait}.one-side`, W.under(c.p, [lose])); for (let t = 0; t < wait; t += 5) { W.wait(5); W.all(c.p.src.key, real); W.send(W.priceIxs(c.p.l)); } W.under(c.p, [win]); for (let i = 0; i < 2; i++) for (const k of [lose.pfl, win.pfl, c.p.lp]) eq(c, k);
    const d = eq(c, c.p.lp) - p0, all = 20n * m, ran = abs((W.markOf(c.p) as bigint) - m) * 20n; check(`PAUSE.${x}.${wait}.the-pool`, recs(c) === 0n && c.M().status === 0 && W.conserved() && d >= all / 100n - ran - (all * 3n) / 1_000n, `[NEW] the price ran ${Number(x) / 100} %, the other side goes ${wait} slots later: the pool of $10,000 has ${usd(d)} more, with two positions of ${usd(all)}; the mark went ${usd(ran)} on them`);
  }
});
/** the opening margin is the whole position, and the price has run until each side is worth `bps` of the pool's money */
const wide = (bps: bigint, money = 4_000n * U) => { const c = new Case({ pool: 1_000n * U, stakes: [100n * U], terms: { imBps: 10_000n }, dials: { lambdaBps: 9_980n, lLaunch: 100n, lev: [100n, 100n, 100n] } }), W = c.W, q = 1_900_000n, l = [c.sit("a", 900n * U, q), c.sit("b", money, -q)], worth = (n = q) => (n * (W.markOf(c.p) as bigint)) / U, all = () => { eq(c, l[0].pfl); eq(c, l[1].pfl); return eq(c, c.p.lp); };
  let e = all(), i = 0; const to = () => (e * bps * U) / (10_000n * q); for (; i < 700 && c.M().status === 0 && W.markOf(c.p) !== to(); i++) { W.step(c.p, to(), 12); if (i % 10 === 0) e = all(); } return { c, W, l, worth, all, e, i }; };
part("WIDE", () => { // each side is worth all of the pool's money but for less than Core's fee, so the pool can take neither over, and the price goes on rising. A day after the end op 23 cuts both to half, however far the source is, and op 22 closes the rest
  const { c, W, l, worth, all, e, i } = wide(9_996n); check("WIDE.each-side-is-worth-nearly-all-of-the-pool", l.every((s) => size(c, s) !== 0n) && worth() * 10_000n > e * 9_993n && worth() <= e, `after ${i} prices: ${usd(worth())} against ${usd(e)}, mark ${usd(W.markOf(c.p))}`);
  yes("WIDE.notice", say(c)); W.days(8.1); W.step(c.p, W.markOf(c.p), 2); let k = 0; for (; k < 20 && recs(c) !== 0n && c.M().status === 0; k++) { const m = W.markOf(c.p) as bigint; post(c, (m * 10_150n) / 10_000n); all(); W.two(c.p, l[0], l[1]); W.under(c.p, l); W.send(W.priceIxs(c.p.l)); }
  check("WIDE.nobody-is-left [NEW]", recs(c) === 0n && l.every((s) => size(c, s) === 0n) && k <= 2, `after ${k} looks; records ${recs(c)}, ${usd(worth())} a side against ${usd(all())}`); const o = got(c, () => c.lpOut()); check("WIDE.the-creator-takes-the-rest [NEW]", o.r?.ok && W.conserved(), `${usd(o.got)}, ${o.r?.code ?? "landed"}`);
});
part("PAIR", () => { // op 23 at a mark that is behind, a day after the end: what is above half leaves at one price, at most 1 % from the mark. Who wins by the run goes without it, who loses saves it, but for that 1 %; the pool has no part
  for (const x of [-2_500n, 2_500n]) { const { c, W, l, worth, all } = wide(8_000n); yes(`PAIR.${x}.notice`, say(c)); W.days(8.1); W.step(c.p, W.markOf(c.p), 2); const pool = all(), m = W.markOf(c.p) as bigint, was = l.map((s) => eq(c, s.pfl)), q0 = abs(size(c, l[0]));
    W.wait(4_400n); W.all(c.p.src.key, (m * (10_000n + x)) / 10_000n); yes(`PAIR.${x}`, W.two(c.p, l[0], l[1])); const q1 = abs(size(c, l[0])), gone = worth(q0 - q1), d = l.map((s, i) => eq(c, s.pfl) - was[i]), f = c.M().tradeFeeBps + 1n, most = (gone * (100n + f)) / 10_000n + 10n;
    check(`PAIR.${x}.half-is-left [NEW]`, q1 === abs(size(c, l[1])) && q1 < q0 && worth(q1) * 100n >= pool * 49n && worth(q1) * 100n <= pool * 51n, `${usd(worth(q0))} a side, ${usd(worth(q1))} after it, the pool has ${usd(pool)}`);
    check(`PAIR.${x}.one-percent-and-no-part-for-the-pool`, d.every((n) => abs(n) <= most) && abs(eq(c, c.p.lp) - pool) <= most / 10n && W.conserved(), `${usd(gone)} a side left at the old mark: the long has ${usd(d[0])} more, the short ${usd(d[1])}, the pool ${usd(eq(c, c.p.lp) - pool)}; the run is worth ${usd((gone * abs(x)) / 10_000n)} of it`); }
});
part("WICK", () => { // the token's price is 30 % off for 300 slots and back again, the mark is on its way back. Who has lost by it is closed at the mark, though the source is better for him again: he loses what the mark went, and the pool has it when the mark is back, for the other side stays open until then
  for (const x of [-3_000n, 3_000n]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, down = x < 0n, q = 20n * U, hurt = c.sit("hurt", 4_000n * U, down ? q : -q), other = c.sit("other", 4_000n * U, down ? -q : q); toEnd(c, P0); const end = lock(c)!.end!; W.clock(W.slot, end + 86_000n); W.step(c.p, P0, 2);
    const p0 = eq(c, c.p.lp), h0 = eq(c, hurt.pfl), o0 = eq(c, other.pfl), m0 = W.markOf(c.p) as bigint; for (let i = 0; i < 25; i++) W.step(c.p, (m0 * (10_000n + x)) / 10_000n, 12); W.clock(W.slot + 5n, end + 86_399n); W.all(c.p.src.key, m0); const m = W.markOf(c.p) as bigint, went = 20n * abs(m - m0), v = 20n * m0;
    yes(`WICK.${x}.the-day-before`, W.under(c.p, [hurt, other])); check(`WICK.${x}.the-day-before.nobody`, size(c, hurt) !== 0n && size(c, other) !== 0n && went * 10n > v, `the mark went ${usd(abs(m - m0))} of ${usd(m0)}, the source is back`);
    W.clock(W.slot + 2n, end + 86_400n); yes(`WICK.${x}`, W.under(c.p, [hurt])); const lost = h0 - eq(c, hurt.pfl), fee = (v * (c.M().tradeFeeBps + 1n) * 14n) / 100_000n; check(`WICK.${x}.closed-at-the-old-mark [NEW]`, size(c, hurt) === 0n && lost >= went && lost <= went + fee, `a position of ${usd(v)} lost ${usd(lost)}, the mark went ${usd(went)} on it`);
    c.walk(m0, 200); W.under(c.p, [other]); for (let i = 0; i < 2; i++) for (const k of [hurt.pfl, other.pfl, c.p.lp]) eq(c, k); const d = eq(c, c.p.lp) - p0, o = eq(c, other.pfl) - o0; check(`WICK.${x}.the-pool-has-it [NEW]`, recs(c) === 0n && W.conserved() && d >= went - fee && d <= went + 2n * fee && abs(o) <= fee, `the pool has ${usd(d)} more, the other side ${usd(o)}`); }
});
part("SLIM", () => { // both sides are worth all of the pool's money, the source is past the mark, and the seat that would pay for the cut has less than Core's margin for what would be left of it. It is cut at the mark then, where nobody pays, and not refused (107)
  const { c, W, l, worth, all } = wide(9_996n, 857n * U), has = eq(c, l[1].pfl); check("SLIM.next-to-nothing-left", l.every((s) => size(c, s) !== 0n) && has > 0n && has * 100n < worth() * 5n, `${usd(has)} on a position of ${usd(worth())}, the pool has ${usd(all())}`);
  yes("SLIM.notice", say(c)); W.days(8.1); W.step(c.p, W.markOf(c.p), 2); post(c, ((W.markOf(c.p) as bigint) * 10_150n) / 10_000n); all(); const b0 = eq(c, l[1].pfl), q0 = abs(size(c, l[1])), r = W.two(c.p, l[0], l[1]), q1 = abs(size(c, l[1])), paid = b0 - eq(c, l[1].pfl);
  yes("SLIM.op-23", r); check("SLIM.half-is-left-and-nobody-paid [NEW]", q1 > 0n && q1 * 100n >= q0 * 49n && q1 * 100n <= q0 * 51n && abs(paid) <= 10n, `${usd(worth(q0))} a side, ${usd(worth(q1))} after it, the seat paid ${usd(paid)}`);
  all(); W.under(c.p, l); check("SLIM.nobody-is-left [NEW]", recs(c) === 0n && l.every((s) => size(c, s) === 0n) && c.M().status === 0 && W.conserved(), `records ${recs(c)}`);
});
part("ALONE", () => { // the pool is the other side itself. He loses by the run and leaves at the old mark: the pool has 1 %, and not the run, which it has when he stays until the mark is there
  for (const x of [-2_500n, 2_500n]) { const r = [true, false].map((early) => { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, q = 15n * U, s = c.sit("s", 4_000n * U, x > 0n ? -q : q); toEnd(c, P0); W.days(1); W.step(c.p, P0, 2); const p0 = eq(c, c.p.lp), m = W.markOf(c.p) as bigint, real = (m * (10_000n + x)) / 10_000n;
      W.wait(4_400n); W.all(c.p.src.key, real); if (early) yes(`ALONE.${x}`, W.under(c.p, [s])); else { c.walk(real, 200); eq(c, s.pfl); W.under(c.p, [s]); } const out = size(c, s) === 0n && recs(c) === 0n && W.conserved(); return { out, d: eq(c, c.p.lp) - p0, v: 15n * m }; });
    check(`ALONE.${x}.at-the-old-mark [NEW]`, r[0].out && r[0].d >= (r[0].v * 8n) / 1_000n && r[0].d <= (r[0].v * 12n) / 1_000n, `the pool has ${usd(r[0].d)} more, on a position of ${usd(r[0].v)}`); check(`ALONE.${x}.when-the-mark-is-there`, r[1].out && r[1].d >= (r[1].v * 24n) / 100n && r[1].d <= (r[1].v * 26n) / 100n, `the pool has ${usd(r[1].d)} more`); }
});
part("BOTH", () => { // one person has a long and a short of one size, so no price can cost them anything. A day after the end the price jumps: op 22 takes the losing one out at the old mark, the other one stays until the mark is there. The run, as far as the pool's stop lets the mark go, less 1 % is theirs, and the pool pays it
  const pair = (c: Case, up: boolean) => { const q = 20n * U, lose = c.sit("lose", 4_000n * U, up ? -q : q), win = c.sit("win", 4_000n * U, up ? q : -q); toEnd(c, P0); W1(c); return { lose, win, p0: eq(c, c.p.lp), h0: eq(c, lose.pfl) + eq(c, win.pfl), m: c.W.markOf(c.p) as bigint }; }, W1 = (c: Case) => { c.W.days(1); c.W.step(c.p, P0, 2); };
  const after = (c: Case, s: ReturnType<typeof pair>) => { for (let i = 0; i < 2; i++) for (const k of [s.lose.pfl, s.win.pfl, c.p.lp]) eq(c, k); return { he: eq(c, s.lose.pfl) + eq(c, s.win.pfl) - s.h0, pool: eq(c, c.p.lp) - s.p0 }; };
  for (const x of [-3_000n, 3_000n]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, s = pair(c, x > 0n), v = 20n * s.m, real = (s.m * (10_000n + x)) / 10_000n; post(c, real); yes(`BOTH.${x}`, W.under(c.p, [s.lose])); check(`BOTH.${x}.the-losing-one-is-out-at-once [NEW]`, size(c, s.lose) === 0n && size(c, s.win) !== 0n);
    c.walk(real, 200); W.under(c.p, [s.win, s.lose]); const d = after(c, s); check(`BOTH.${x}.the-run-less-one-percent [NEW]`, recs(c) === 0n && W.conserved() && d.he >= (v * 285n) / 1_000n && d.he <= (v * 295n) / 1_000n && d.pool <= -d.he && d.pool >= -d.he - (v * 3n) / 1_000n, `the price ran ${Number(x) / 100} %, two positions of ${usd(v)}: the person has ${usd(d.he)} more, the pool ${usd(d.pool)}`); }
  for (const x of [500n, 900n, 1_200n]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, s = pair(c, true), v = 20n * s.m, real = (s.m * (10_000n + x)) / 10_000n; post(c, real); const r = trade(c, s.lose, 20n * U, true, real); // an order of their own instead, signed at the token's price: on any day, while the mark is within 10 % of it, and with no gain
    check(`BOTH.own-order.${x}`, x < 1_000n ? r.ok : !r.ok && r.code === 130, r.ok ? "lands" : `refused with ${r.code}`); c.walk(real, 200); for (const w of [s.win, s.lose]) if (size(c, w) !== 0n) W.under(c.p, [w]); if (recs(c) !== 0n) W.under(c.p, [s.win, s.lose]); const d = after(c, s); check(`BOTH.own-order.${x}.no-gain`, recs(c) === 0n && abs(d.he) <= (v * 3n) / 1_000n, `the person has ${usd(d.he)} more, the pool ${usd(d.pool)}`); }
  /** the losing seats go at the first price, the others when the mark goes no further: the pool's stop for losses holds it */
  const hold = (id: string, c: Case, lose: Seat[], win: Seat[], real: bigint) => { const W = c.W, all = () => [...lose, ...win].reduce((a, s) => a + eq(c, s.pfl), 0n), both = () => { for (let i = 0; i < 2; i++) { all(); eq(c, c.p.lp); } return { he: all(), pool: eq(c, c.p.lp) }; }, was = both(); let last = W.markOf(c.p) as bigint, still = 0; const side = lose.reduce((a, s) => a + abs(size(c, s)), 0n) * last / U;
    post(c, real); yes(id, W.under(c.p, lose)); for (let i = 0; i < 500 && still < 30 && c.M().status === 0; i++) { W.step(c.p, real, 12); if (i % 10 === 9) both(); const m = W.markOf(c.p) as bigint; still = m === last ? still + 1 : 0; last = m; } W.under(c.p, win); const is = both(), lost = was.pool - is.pool;
    check(`${id}.the-stop-holds [NEW]`, recs(c) === 0n && W.conserved() && still >= 30 && lost * 100n > was.pool * 16n && lost * 100n <= was.pool * 175n / 10n, `${usd(side)} a side, the pool has ${usd(was.pool)}; the mark stood at ${usd(last)}; the person has ${usd(is.he - was.he)} more, the pool ${usd(lost)} less`); };
  for (const times of [2n, 4n]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), s = pair(c, true); hold(`BOTH.x${times}`, c, [s.lose], [s.win], s.m * times); }
  { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), lose: Seat[] = [], win: Seat[] = []; for (let i = 0; i < 5; i++) { lose.push(c.sit(`l${i}`, 800n * U, -4n * U)); win.push(c.sit(`w${i}`, 800n * U, 4n * U)); } toEnd(c, P0); W1(c); hold("BOTH.five-pairs", c, lose, win, (c.W.markOf(c.p) as bigint) * 2n); } // the same money in five pairs
  { const c = new Case({ pool: 10_000n * U, stakes: [500n * U], dials: { lambdaBps: 9_980n, lLaunch: 400n, lev: [400n, 400n, 400n] } }), W = c.W, q = 18n * U, a = c.sit("a", 12_000n * U, q), b = c.sit("b", 12_000n * U, -q); // both sides have grown with the price to nearly half of the pool's money before the end, then it falls
    for (let i = 0; i < 300 && W.markOf(c.p) !== 260n * U; i++) { W.step(c.p, 260n * U, 12); if (i % 10 === 0) for (const k of [a.pfl, b.pfl, c.p.lp]) eq(c, k); } yes("BOTH.grown.notice", say(c)); W.days(8.1); W.step(c.p, W.markOf(c.p), 2); hold("BOTH.grown", c, [a], [b], ((W.markOf(c.p) as bigint) * 40n) / 100n); }
  { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), s = pair(c, true), v = 20n * s.m; post(c, s.m * 2n); yes("BOTH.at-one-look", c.W.under(c.p, [s.win, s.lose])); const d = after(c, s); check("BOTH.at-one-look.the-pool-has-one-percent [NEW]", recs(c) === 0n && c.W.conserved() && d.he < 0n && d.pool >= (v * 8n) / 1_000n && d.pool <= (v * 12n) / 1_000n, `the price has doubled; the person has ${usd(d.he)}, the pool ${usd(d.pool)} more`); }
});
/** the mark goes on until it is at `to`, or stands: how the pool's stop holds it */
const until = (c: Case, to: bigint, l: Seat[], look = () => {}) => { let last = c.W.markOf(c.p) as bigint, still = 0; for (let i = 0; i < 420 && still < 25 && c.M().status === 0 && c.W.markOf(c.p) !== to; i++) { c.W.step(c.p, to, 12); look(); if (i % 10 === 9) for (const s of l) eq(c, s.pfl); const m = c.W.markOf(c.p) as bigint; still = m === last ? still + 1 : 0; last = m; } return c.W.markOf(c.p) as bigint; };
/** out by op 22, or as a winner over the pool's stop (ops 21, 16), or by an order of its own: whichever goes first */
const leaves = (c: Case, s: Seat, px: bigint) => { const W = c.W; if (size(c, s) === 0n) return; post(c, px); W.under(c.p, [s]); for (let i = 0; i < 12 && size(c, s) !== 0n; i++) { W.look(c.p); W.closeWinner(s); W.settleAsk(s); W.send([...W.priceIxs(c.p.l)]); W.wait(4); W.all(c.p.src.key, px); } if (size(c, s) !== 0n) trade(c, s, -size(c, s), true, px); };
/** what these seats have together, and the pool, with every gain and loss booked */
const sums = (c: Case, l: Seat[]) => { let he = 0n, pool = 0n; for (let i = 0; i < 2; i++) { he = l.reduce((a, s) => a + eq(c, s.pfl), 0n); pool = eq(c, c.p.lp); } return { he, pool }; };
const near = (x: bigint, usd_: number, off: number) => Math.abs(Number(x) / 1e6 - usd_) <= off, room = { lambdaBps: 9_980n, lLaunch: 400n, lev: [400n, 400n, 400n] as [bigint, bigint, bigint] };
part("TABLE", () => { // figures of rows 1 and 2 of the table in creator-lock.md, with Core's fee of $2
  for (const x of [-5_000n, -1_000n, -500n, 500n, 1_000n, 5_000n]) for (const both of [false, true]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, up = x > 0n, q = 20n * U, lose = c.sit("lose", 4_000n * U, up ? -q : q), win = c.sit("win", 4_000n * U, up ? q : -q); toEnd(c, P0); W.days(1); W.step(c.p, P0, 2); const p0 = eq(c, c.p.lp), real = ((W.markOf(c.p) as bigint) * (10_000n + x)) / 10_000n;
    W.wait(4_400n); W.all(c.p.src.key, real); yes(`TABLE.${x}.${both ? "both" : "one"}.lands`, W.under(c.p, both ? [win, lose] : [lose])); if (!both) { c.walk(real, 200); W.under(c.p, [win]); } sums(c, [lose, win]); const d = eq(c, c.p.lp) - p0, run = Number(abs(x)) / 5;
    check(`TABLE.${x}.${both ? "both" : "one"} [NEW]`, recs(c) === 0n && W.conserved() && near(d, both ? 18 : 18 - run, 1), `the price ran ${Number(x) / 100} %: the pool has ${usd(d)} more`); }
});
part("LATE", () => { // the pair of BOTH, and somebody who closes everybody 12 slots after the losing seat has gone, 5 seconds: what that wait is worth
  for (const x of [1_500n, 3_000n, 10_000n]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, lose = c.sit("lose", 4_000n * U, -20n * U), win = c.sit("win", 4_000n * U, 20n * U), l = [lose, win]; toEnd(c, P0); W.days(1); W.step(c.p, P0, 2); const was = sums(c, l), m = W.markOf(c.p) as bigint, real = (m * (10_000n + x)) / 10_000n; post(c, real); W.under(c.p, [lose]);
    for (let i = 0; i < 2; i++) W.step(c.p, real, 6); const at = W.markOf(c.p) as bigint; W.under(c.p, l); const is = sums(c, l); check(`LATE.${x} [NEW]`, recs(c) === 0n && W.conserved() && is.pool - was.pool >= -10n * U && is.pool - was.pool <= 20n * U, `the price ran ${Number(x) / 100} %, the mark is at ${usd(at)} after 12 slots: the person has ${usd(is.he - was.he)} more, the pool ${usd(is.pool - was.pool)}`); }
});
part("MARGIN", () => { // the pair of BOTH whose losing seat has little margin. Before that day too it is closed on the way, once it is under the line, for no more than it has: the person has the run less that margin. A day after the end they have the run less 1 %. The run is the mark's: the pool's stop can hold it short of the price
  for (const day of ["no-notice", "first-day", "a-day-after"]) for (const thin of [false, true]) for (const times of [130n, 200n]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, lose = c.sit("lose", 4_000n * U, -20n * U), win = c.sit("win", 4_000n * U, 20n * U), l = [lose, win]; for (const d of [2_000n, 1_000n, 500n, 200n, 100n, 50n, 20n, 10n, 5n, 5n]) W.takeOut(lose, d * U);
    if (day !== "no-notice") yes(`MARGIN.${day}.notice`, say(c)); W.days(day === "no-notice" ? 1 : day === "first-day" ? 7.02 : 8.1); W.step(c.p, W.markOf(c.p), 2); if (thin) until(c, 112n * U, l); const m = W.markOf(c.p) as bigint, was = sums(c, l), has = eq(c, lose.pfl), real = (m * times) / 100n;
    post(c, real); W.under(c.p, [lose]); const at = size(c, lose) === 0n; until(c, real, l, () => { if (size(c, lose) !== 0n) W.under(c.p, [lose]); }); leaves(c, win, real); leaves(c, lose, real); const is = sums(c, l), he = is.he - was.he, lost = was.pool - is.pool, late = day === "a-day-after", want = late ? (thin ? [650, 1_663] : [580, 1_686]) : thin ? [344, 1_517] : [32, 1_432];
    check(`MARGIN.${day}.${thin ? "thin" : "opening-margin"}.${times}${late ? " [NEW]" : ""}`, recs(c) === 0n && W.conserved() && at === late && near(he, want[times === 130n ? 0 : 1], 12) && lost >= he && near(lost - he, 2, 2), `the losing seat has ${usd(has)} on ${usd(20n * m)}, the price goes to ${times} %: the person has ${usd(he)} more, the pool ${usd(lost)} less`); }
});
part("SLOW", () => { // nobody closes the winning seat for days. The pool's book forgets a tenth of its money a day of what is written in it, and what is written are losses, of closes against it and of op 21: small closes do it, by an order of the winner or by op 22 on seats of $2
  const grown = (sells: boolean, days: number) => { const c = new Case({ pool: 10_000n * U, stakes: [500n * U], dials: room }), W = c.W, lose = c.sit("lose", 14_000n * U, 18n * U), win = c.sit("win", 14_000n * U, -18n * U), l = [lose, win]; for (let i = 0; i < 400 && W.markOf(c.p) !== 260n * U; i++) { W.step(c.p, 260n * U, 12); if (i % 10 === 0) sums(c, l); }
    yes("SLOW.notice", say(c)); W.days(8.1); W.step(c.p, W.markOf(c.p), 2); const was = sums(c, l), real = 13n * U, lost: number[] = [], add = () => lost.push(Number(((was.pool - sums(c, l).pool) * 1_000n) / was.pool) / 10); post(c, real); W.under(c.p, [lose]); for (let i = 0; i < 150; i++) W.step(c.p, real, 12); add();
    for (let d = 0; d < days; d++) { for (let i = 0; i < 160; i++) { if (sells && i % 8 === 0) trade(c, win, 1_000n, true, real); W.step(c.p, real, 1_350); } add(); } W.under(c.p, [win]); return { lost, ok: recs(c) === 0n && W.conserved(), pool: was.pool - sums(c, l).pool }; };
  const a = grown(true, 5); check("SLOW.with-small-orders [NEW]", a.ok && Math.abs(a.lost[0] - 16.5) <= 0.7 && Math.abs(a.lost[1] - 23.1) <= 1 && Math.abs(a.lost[5] - 43.6) <= 1, `the pool has less, in %, after 12 minutes and after each day: ${a.lost.join(", ")}; ${usd(a.pool)} in all`);
  const b = grown(false, 2); check("SLOW.without-them-the-mark-stands [NEW]", b.ok && Math.abs(b.lost[0] - 16.5) <= 0.7 && b.lost[2] <= b.lost[0] + 0.5, `${b.lost.join(", ")} %`);
  { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, lose = c.sit("lose", 12_000n * U, -19n * U), win = c.sit("win", 12_000n * U, 19n * U), small: Seat[] = []; for (let i = 0; i < 12; i++) small.push(c.sit(`s${i}`, 100n * U, -U / 50n)); const l = [lose, win, ...small]; yes("SLOW.small.notice", say(c)); W.days(8.1); W.step(c.p, W.markOf(c.p), 2); const was = sums(c, l), real = (W.markOf(c.p) as bigint) * 6n; post(c, real); W.under(c.p, [lose]); until(c, real, [win]);
    for (const s of small) { post(c, real); W.under(c.p, [s]); for (let k = 0; k < 18_000; k += 1_500) { W.step(c.p, real, 1_500); for (let j = 0; j < 3; j++) W.step(c.p, real, 12); eq(c, win.pfl); } } W.under(c.p, [win]); const lost = was.pool - sums(c, l).pool; check("SLOW.with-small-seats [NEW]", recs(c) === 0n && W.conserved() && near(lost, 2_108, 60), `twelve seats of $2 closed one by one in a day: the pool has ${usd(lost)} less`); }
});
part("THIRD", () => { // the sides are worth more than half of the pool's money, and one person's long is cut by op 23 against the short of somebody else, who wins by the run: what the cut is worth goes from him to that person
  for (const cut of [true, false]) { const c = new Case({ pool: 1_000n * U, stakes: [200n * U], terms: { imBps: 10_000n }, dials: { lambdaBps: 9_980n, lLaunch: 100n, lev: [100n, 100n, 100n] } }), W = c.W, q = 950_000n, a = c.sit("his long", 2_000n * U, q), b = c.sit("his short", 2_000n * U, -q), o = c.sit("another's short", 2_000n * U, -q), z = c.sit("another long", 2_000n * U, q), l = [a, b, o, z]; for (let i = 0; i < 700 && W.markOf(c.p) !== 420n * U; i++) { W.step(c.p, 420n * U, 12); if (i % 10 === 0) sums(c, l); }
    yes(`THIRD.${cut}.notice`, say(c)); W.days(8.01); W.step(c.p, W.markOf(c.p), 2); sums(c, l); const e = l.map((s) => eq(c, s.pfl)), p0 = eq(c, c.p.lp), m = W.markOf(c.p) as bigint, real = (m * 70n) / 100n, q0 = size(c, a); post(c, real); if (cut) yes("THIRD.op-23", W.two(c.p, a, o)); const gone = ((q0 - size(c, a)) * m) / U; for (let i = 0; i < 300 && W.markOf(c.p) !== real; i++) { W.step(c.p, real, 12); if (i % 10 === 0) sums(c, l); }
    sums(c, l); W.under(c.p, l); sums(c, l); const d = l.map((s, i) => eq(c, s.pfl) - e[i]), he = d[0] + d[1], pool = eq(c, c.p.lp) - p0; check(`THIRD.${cut ? "cut [NEW]" : "no-cut"}`, recs(c) === 0n && W.conserved() && near(he, cut ? 85.65 : 0, 1) && near(d[2], cut ? 34.05 : 119.7, 1) && near(pool, 0, 1), `${usd(gone)} a side cut: the person has ${usd(he)} more, the other short ${usd(d[2])}, the pool ${usd(pool)}`); }
});
part("GONE", () => { // the price is 30 % up for 300 slots and back again. Who has won by it can be closed while the mark is on its way back, by op 22 from a day after the end on, by an order of their own while the source shows the jump on any day, at the mark and within the limits of every order: what the mark went is theirs, and the pool pays it
  for (const own of [true, false]) for (const pair of [true, false]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, q = 20n * U, win = c.sit("win", 4_000n * U, q), l = pair ? [win, c.sit("other", 4_000n * U, -q)] : [win]; yes("GONE.notice", say(c)); W.days(8.1); W.step(c.p, W.markOf(c.p), 2); const m = W.markOf(c.p) as bigint, was = sums(c, l), top = (m * 13n) / 10n; for (let i = 0; i < 25; i++) W.step(c.p, top, 12);
    if (own) trade(c, win, -q, true, top); post(c, m); if (!own) W.under(c.p, [win]); const out = size(c, win) === 0n; until(c, m, l); for (const s of l) leaves(c, s, m); const is = sums(c, l); check(`GONE.${own ? "own-order" : "op-22"}.${pair ? "a-pair" : "one-seat"}${own ? "" : " [NEW]"}`, out && recs(c) === 0n && W.conserved() && near(is.he - was.he, own ? 441 : 416, 4) && near(is.pool - was.pool, own ? -442 : -417, 5), `the person has ${usd(is.he - was.he)} more, the pool ${usd(is.pool - was.pool)}`); }
  { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, q = 20n * U, hurt = c.sit("hurt", 4_000n * U, -q), other = c.sit("other", 4_000n * U, q), l = [hurt, other]; yes("GONE.one-look.notice", say(c)); W.days(8.1); W.step(c.p, W.markOf(c.p), 2); const m = W.markOf(c.p) as bigint, h0 = eq(c, hurt.pfl), o0 = eq(c, other.pfl), p0 = eq(c, c.p.lp); for (let i = 0; i < 25; i++) W.step(c.p, (m * 13n) / 10n, 12); post(c, m); const went = 20n * ((W.markOf(c.p) as bigint) - m); yes("GONE.one-look", W.under(c.p, l)); sums(c, l);
    const h = eq(c, hurt.pfl) - h0, o = eq(c, other.pfl) - o0, d = eq(c, c.p.lp) - p0; check("GONE.one-look.the-other-side-keeps-it [NEW]", recs(c) === 0n && W.conserved() && near(-h, Number(went) / 1e6 + 2, 3) && near(o, Number(went) / 1e6 * 0.99 - 20, 5) && near(d, 24, 5), `the mark went ${usd(went)} on each: the one that it hurt has ${usd(h)}, the other ${usd(o)}, the pool ${usd(d)}`); }
});
part("THIN", () => { // a seat under its margin while mark and source are apart: closed as today, with the fee, also after the end
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", 460n * U, 12n * U); toEnd(c, P0); let i = 0; for (; i < 120 && size(c, a) !== 0n; i++) { W.step(c.p, 60n * U, 6); W.under(c.p, [a]); }
  check("THIN.goes-before-it-is-broke", size(c, a) === 0n && c.M().status === 0 && c.M().buffer >= 499n * U, `after ${i} looks at ${usd(W.markOf(c.p))}, buffer ${usd(c.M().buffer)}`);
});
part("TWO", () => { // the $2 deadlock: $1 long and $1 short held a pool of $10,000 for ever
  const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", U), b = c.sit("b", U); trade(c, a, 5_000n); trade(c, b, -5_000n); toEnd(c, P0); for (let i = 0; i < 5; i++) { W.step(c.p, P0, 5); W.closeWinner(a); W.closeWinner(b); W.two(c.p, a, b); W.under(c.p, [a, b]); }
  check("TWO.dust-is-closed [RED]", recs(c) === 0n && size(c, a) === 0n && size(c, b) === 0n, `records ${recs(c)}`); const o = got(c, () => c.lpOut()); check("TWO.the-creator-gets-the-pool [RED]", o.r?.ok && o.got > 9_990n * U, `${usd(o.got)}, ${o.r?.code ?? "landed"}`);
});
part("DEAD", () => { // the price is dead at the end: anybody starts the wind-down, as today
  const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", 900n * U, 5n * U); say(c); W.days(7); no("DEAD.held", c.lpOut(), 1036); yes("DEAD.wind-down", c.dead()); W.send([W.refreshOf(a.pfl), core.clearDeadLeg(W.core, { market: c.m, portfolio: a.pfl })]); const g = c.leg(c.p.lp); if (g) W.send([W.refreshOf(c.p.lp), core.clearDeadLeg(W.core, { market: c.m, portfolio: c.p.lp })]);
  W.send(rc.syncRec(W.rc, { cfg: c.p.rcfg, takerPortfolio: a.pfl, market: c.m })); const o = got(c, () => c.lpOut()); check("DEAD.then-everything", o.r?.ok && c.F(c.p.lp)!.capital === 0n, `${usd(o.got)}, ${o.r?.code ?? "landed"}`);
});

// ================================================================ no lock, no change: a pool from before, and a pool on a public feed
part("OLD", () => {
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U] }), W = c.W; W.beforeLock(c.p.rcfg); const a = c.sit("a", 900n * U, 5n * U); check("OLD.no-lock", lock(c) === null);
  no("OLD.notice [RED]", say(c), 1058); W.days(30); W.step(c.p, P0, 2); yes("OLD.opens-as-ever", trade(c, a, U)); yes("OLD.op-22", W.under(c.p, [a])); check("OLD.leaves-it", size(c, a) === 6n * U); no("OLD.held", c.lpOut(), 1036); yes("OLD.out", trade(c, a, -6n * U, true)); const o = got(c, () => c.lpOut()); check("OLD.takes-out-as-ever", o.r?.ok && c.F(c.p.lp)!.capital === 0n);
});
part("PYTH", () => {
  const c = new Case({ pool: 10_000n * U }), W = c.W, p = W.pyth(20_000n * U), key = W.data(p.rcfg).subarray(200, 232), C = p.l.creator, tok = W.token(C.publicKey, 0n); check("PYTH.a-key-and-no-lock", rc.lockOf(W.data(p.rcfg)) === null && !key.equals(Buffer.alloc(32)));
  no("PYTH.notice [RED]", W.send(rc.notice(W.rc, { cfg: p.rcfg, creator: C.publicKey }), [C]), 1058);
  yes("PYTH.takes-out-as-ever", W.send(rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: C.publicKey, destTok: tok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: p.l.market.publicKey, amount: 5_000n * U }), [C]));
  const like = Buffer.alloc(32, 7); like.writeBigUInt64LE(rc.LOCK_MARK[0], 16); like.writeBigUInt64LE(rc.LOCK_MARK[1], 24); let code: any = "landed"; try { W.pyth(20_000n * U, {}, { riskKey: new PublicKey(like) }); } catch (e: any) { code = /refused with (\d+)/.exec(String(e.message))?.[1]; } check("PYTH.a-key-that-looks-like-a-lock [RED]", code === "1023", `${code}`);
  const near = Buffer.from(like); near[31] ^= 1; code = "landed"; try { W.pyth(20_000n * U, {}, { riskKey: new PublicKey(near) }); } catch (e: any) { code = String(e.message).slice(0, 60); } check("PYTH.one-bit-less-is-a-key", code === "landed", `${code}`);
});

// ================================================================ random markets: strangers close every seat, then the creator takes everything
part("RANDOM", () => {
  const FROM = Number(process.env.FROM ?? 1), TO = Number(process.env.TO ?? 20); let bad = 0, seats = 0, wound = 0, rounds = 0, opened = 0, paid = 0n; const codes = new Map<string, number>(), count = (k: string) => codes.set(k, (codes.get(k) ?? 0) + 1);
  for (let seed = FROM; seed <= TO; seed++) {
    const rand = rng(seed), money = [1_000, 10_000, 20_000][seed % 3], c = new Case({ pool: BigInt(money) * U, stakes: [500n * U] }), W = c.W, n = 2 + Math.floor(rand() * 5); let mark = 100; const px = (k: number) => { mark *= 1 + (rand() - 0.5) * k; return BigInt(Math.floor(mark * 1e6)); };
    for (let i = 0; i < n; i++) { const dust = seed % 4 === 0 || rand() < 0.25, q = dust ? BigInt(1 + Math.floor(rand() * 20)) : BigInt(Math.floor(((0.02 + rand() * 0.05) * money * 1e6) / 100)), s = c.sit(`s${i}`, dust ? U : (q * 100n) / 2n + U), r = trade(c, s, i % 2 ? -q : q); if (r.ok) seats++; else count(`open:${r.code}`); }
    for (let i = 0; i < 30; i++) { W.look(c.p); W.step(c.p, px(0.1), 12); }
    if (!say(c).ok) count("notice"); W.days(7); let k = 0;
    for (; k < 60 && c.alive() && c.M().status === 0 && recs(c) > 0n; k++) { W.look(c.p); W.step(c.p, px(0.004), 15); const all = [...c.seats.values()].filter((s) => size(c, s) !== 0n);
      if (all.length) { const r = trade(c, all[0], size(c, all[0]) > 0n ? U : -U); if (r.ok) opened++; } // somebody tries to open every time
      const long = all.find((s) => size(c, s) > 0n), short = all.find((s) => size(c, s) < 0n); if (long && short && rand() < 0.5) W.two(c.p, long, short);
      const by = all.sort((x, y) => Number(abs(size(c, y)) - abs(size(c, x)))); for (let i = 0; i < by.length; i += 6) { const r = W.under(c.p, by.slice(i, i + 6)); if (!r.ok) { count(`op22:${r.code}`); for (const s of by.slice(i, i + 6)) { const q = W.under(c.p, [s]); if (!q.ok) count(`op22 alone:${q.code}`); } } }
      for (const s of c.seats.values()) if (size(c, s) !== 0n && W.has(c.p, s.pfl) === 0n) { W.send([W.refreshOf(s.pfl), core.clearDeadLeg(W.core, { market: c.m, portfolio: s.pfl })]); W.send(rc.syncRec(W.rc, { cfg: c.p.rcfg, takerPortfolio: s.pfl, market: c.m })); } }
    rounds = Math.max(rounds, k); if (c.M().status !== 0) { wound++; continue; }
    const o = got(c, () => c.lpOut()); paid += o.got; if (recs(c) !== 0n || !o.r?.ok || c.F(c.p.lp)!.capital !== 0n || !W.conserved()) { bad++; console.log(`seed ${seed}: records ${recs(c)}, op 5 ${o.r?.code ?? "ok"}, left ${usd(c.F(c.p.lp)!.capital)}`); }
  }
  check("RANDOM.strangers-close-all-and-the-creator-gets-everything [RED]", bad === 0 && seats > 0, `markets ${FROM} to ${TO}, ${seats} seats, ${bad} not emptied, ${wound} ended early by a debt, most rounds ${rounds}, paid out ${usd(paid)}; refusals on the way: ${[...codes].map(([a, b]) => `${a} x${b}`).join(", ") || "none"}`); check("RANDOM.nobody-opened-after-the-end [RED]", opened === 0, `${opened} did`);
});
void MAX; finish("creator-lock");
