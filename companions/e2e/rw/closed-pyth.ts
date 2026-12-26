/**
 * A pool on a public feed (Pyth) in the closed dex has the protection of a user market's pool (docs/closed-dex.md 7): a loss book, the forced close of winners
 * (op 21), the earlier line and the take-over of op 22, and op 23. What differs is the time of a price: Pyth's have seconds, not slots. ONLY=section,..
 */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

const E = ord.OERR, ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean), f = (x: bigint) => (Number(x) / 1e6).toFixed(2), P0 = 100n * U, abs = (x: bigint) => (x < 0n ? -x : x);
const section = (name: string, g: () => void) => { if (ONLY.length && !ONLY.includes(name)) return; try { g(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 900)); } };
const ok = (id: string, s: any) => check(id, s.ok, s.ok ? `landed, ${s.cu} CU` : `REFUSED ${s.code}\n${s.logs.slice(-5).join("\n")}`);
const no = (id: string, s: any, code: number | string | null) => check(id, !s.ok && (code === null || s.code === code), `${s.ok ? "LANDED" : `refused ${s.code}`} (want ${code ?? "a refusal"})`);
const start = (o: { money?: bigint; terms?: any; dials?: any; open?: boolean } = {}) => { const W = new OrderWorld({ open: o.open }), p: GPool = W.pyth(o.money ?? 50_000n * U, o.terms, o.dials); return { W, p, cfg: rc.parseRiskCfg(W.data(p.rcfg)) }; };
const book = (W: OrderWorld, p: GPool, loss: bigint) => W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(loss, 392); b.writeBigUInt64LE(W.markOf(p), 400); b.writeBigUInt64LE(W.slot, 408); });
/** `n` seconds later (0.4 s a slot); the feed account then shows a price that is `age` seconds old, and the market is cranked */
const later = (W: OrderWorld, p: GPool, n: number, px = P0, age = 0n) => { W.clock(W.slot + BigInt(Math.ceil(n / 0.4)), W.ts + BigInt(n)); W.post(p.src, px, { ts: W.ts - age }); W.send(W.priceIxs(p.l)); };
/** a winner's seat with 40 contracts against a pool that has lost more than a fifth of its money */
const hot = (buys = true, qty = 40n * U, money = 100_000n * U) => { const x = start(), s: Seat = x.W.sit(x.p, money); ok("open", x.W.fast(s, { buys, qty }, { px: P0 })); x.W.settle(); book(x.W, x.p, x.W.money(x.p.lp)); return { ...x, s }; };
const lp = (W: OrderWorld, p: GPool) => W.size(p, { pfl: p.lp });

section("mode", () => {
  const a = start(); check("MODE.closed-dex-has-a-book", a.cfg.venueMode === 2 && a.cfg.riskKey.equals(PublicKey.default), `mode ${a.cfg.venueMode}`); check("MODE.client-says-so", rc.hasBook(a.cfg, { maxMoveBps: 6n }) && a.W.book(a.p) !== null);
  const b = start({ open: true }); check("MODE.open-dex-has-none", b.cfg.venueMode === 0 && !b.cfg.riskKey.equals(PublicKey.default) && b.W.book(b.p) === null);
  for (const m of [1, 2]) { let r = "landed"; try { start({ dials: { venueMode: m } }); } catch (e: any) { r = String(e?.message ?? e); } check(`MODE.nobody-asks-for-${m}`, /1023/.test(r) || (m === 2 && r !== "landed"), r.slice(0, 90)); }
  const u = new OrderWorld(), q = u.user(50_000n * U), k = rc.parseRiskCfg(u.data(q.rcfg)); check("MODE.a-user-market-as-before", k.venueMode === 0 && rc.hasBook(k, { maxMoveBps: 90n }));
});
section("side", () => { for (const buys of [true, false]) { // a side of the market is worth at most a fifth of the pool, and less after a loss
  const t = buys ? "long" : "short", { W, p } = start({ dials: { lambdaBps: 40_000n } }), s = W.sit(p, 200_000n * U), o = W.sit(p, 200_000n * U), fifth = W.money(p.lp) / 5n / 100n, go = (x: Seat, b: boolean, qty: bigint) => W.fast(x, { buys: b, qty }, { px: P0 });
  no(`SIDE.${t}.above-a-fifth`, go(s, buys, fifth + U), 1024); ok(`SIDE.${t}.nearly-a-fifth`, go(s, buys, fifth - U)); no(`SIDE.${t}.not-from-another-seat`, go(o, buys, 3n * U), 1024); ok(`SIDE.${t}.the-other-side-is-open`, go(o, !buys, fifth - U));
  book(W, p, W.money(p.lp) / 10n); no(`SIDE.${t}.closed-after-a-tenth-is-lost`, go(W.sit(p, 10_000n * U), !buys, 3n * U), 1024);
} });
section("winner", () => { for (const buys of [true, false]) { const t = buys ? "long" : "short", good = buys ? 101n * U : 99n * U;
  { const { W, p, s } = hot(buys); const t0 = W.ts, a0 = W.slot; ok(`WIN.${t}.asked`, W.closeWinner(s)); check(`WIN.${t}.forced`, W.seatOf(s).forced);
    later(W, p, 13, good, 2n); no(`WIN.${t}.a-price-of-11-s-after`, W.settleAsk(s), E.notYet); later(W, p, 1, good, 2n); check(`WIN.${t}.12-s`, W.ts - 2n === t0 + 12n); const m = W.money(s.pfl); ok(`WIN.${t}.a-price-of-12-s-after`, W.settleAsk(s)); W.settle();
    const got = W.money(s.pfl) - m; check(`WIN.${t}.flat`, W.size(p, s) === 0n && lp(W, p) === 0n && !W.seatOf(s).asked && W.conserved() && a0 > 0n); check(`WIN.${t}.at-the-source`, got > 0n && got < 41n * U, f(got)); }
  { const { W, p, s } = hot(buys); ok(`WIN.${t}.last.asked`, W.closeWinner(s)); const a = W.seatOf(s).askSlot; later(W, p, 40); W.clock(a + 150n, W.ts + 20n); W.post(p.src, P0); W.send(W.priceIxs(p.l)); no(`WIN.${t}.last.not-anew`, W.closeWinner(s), E.busy); no(`WIN.${t}.last.no-drop`, W.drop(s), E.notYet); ok(`WIN.${t}.last.filled`, W.settleAsk(s)); check(`WIN.${t}.last.flat`, W.size(p, s) === 0n); }
  { const { W, p, s } = hot(buys); ok(`WIN.${t}.over.asked`, W.closeWinner(s)); const a = W.seatOf(s).askSlot; W.clock(a + 151n, W.ts + 60n); W.post(p.src, P0); W.send(W.priceIxs(p.l)); no(`WIN.${t}.over.no-fill`, W.settleAsk(s), E.notYet); book(W, p, W.money(p.lp)); ok(`WIN.${t}.over.anew`, W.closeWinner(s)); check(`WIN.${t}.over.new-time`, W.seatOf(s).askSlot === W.slot); }
}
  { // an account that is not the market's own, and one that is of another feed
    const { W, p, s } = hot(); ok("WIN.other.asked", W.closeWinner(s)); later(W, p, 20); no("WIN.other.account", W.settleAsk(s, W.pythAt(p, P0, W.ts, W.ts - 1n)), null); no("WIN.other.feed", W.settleAsk(s, W.pyth(1_000n * U).src.key), null); ok("WIN.other.the-markets-own", W.settleAsk(s)); }
  { // an unsure price (here 3 %, the relay takes 2 at most) counts at its worse end, as for an owner's own wish
    const { W, p, s } = hot(); ok("WIN.unsure.asked", W.closeWinner(s)); later(W, p, 20); W.patch(p.src.key, (b: Buffer) => b.writeBigUInt64LE((b.readBigUInt64LE(73) * 3n) / 100n, 81)); const m = W.money(s.pfl); ok("WIN.unsure.filled", W.settleAsk(s)); W.settle(); const got = W.money(s.pfl) - m; check("WIN.unsure.at-the-worse-end", got < -119n * U && got > -121n * U, f(got)); }
  { const { W, p, s } = hot(); book(W, p, W.money(p.lp) / 6n); no("WIN.calm", W.closeWinner(s), E.calm); }
});
section("own", () => { // the owner's wish beside the pool's close: two clocks, two prices
  const wish = (qty = MAX, worst?: bigint) => { const x = hot(true, 40n * U); ok("OWN.marked", x.W.closeWinner(x.s)); const at = x.W.ts; later(x.W, x.p, 30); ok("OWN.asks-beside", x.W.ask(x.s, { qty, worst })); return { ...x, at }; };
  { const { W, p, s, at } = wish(), k = W.seatOf(s); check("OWN.two-times", k.forced && k.askTime === W.ts && BigInt(W.data(s.seat)[7]) === W.ts - at, `${W.data(s.seat)[7]} s`); ok("OWN.pools-part-by-the-feed", W.settleAsk(s)); const l = W.seatOf(s); check("OWN.pools-part-only", W.size(p, s) <= 1n && !l.forced, `${W.size(p, s)}`); }
  { // the pool holds 15 of the 40 and the wish is for all of it: the market's own account closes the 15 and nothing of the wish, which waits for its own update
    const { W, p } = start(), s = W.sit(p, 100_000n * U), o = W.sit(p, 100_000n * U); ok("OWN.part.long", W.fast(s, { buys: true, qty: 40n * U }, { px: P0 })); ok("OWN.part.short", W.fast(o, { buys: false, qty: 25n * U }, { px: P0 })); W.settle(); book(W, p, W.money(p.lp)); ok("OWN.part.marked", W.closeWinner(s)); later(W, p, 14); ok("OWN.part.asks", W.ask(s)); const t = W.ts; ok("OWN.part.lands", W.settleAsk(s)); const k = W.seatOf(s); check("OWN.part.only-the-pools", W.size(p, s) === 25n * U && k.asked && !k.forced && k.askTime === t && k.near, `${f(W.size(p, s))} left`);
    W.clock(W.slot + 32n, t + 13n); W.post(p.src, P0); W.send(W.priceIxs(p.l)); ok("OWN.part.his-update", W.settleAsk(s, W.pythAt(p, P0, t + 12n, t + 11n))); check("OWN.part.flat", W.size(p, s) === 0n && !W.seatOf(s).asked, f(W.size(p, s))); }
  { const { W, p, s } = wish(), t = W.ts; W.clock(W.slot + 20n, W.ts + 13n); const early = W.pythAt(p, P0, t + 11n, t + 10n), late = W.pythAt(p, P0, t + 13n, t + 12n); no("OWN.not-an-earlier-update", W.settleAsk(s, early), E.notYet); no("OWN.not-a-later-one", W.settleAsk(s, late), E.notYet); ok("OWN.the-exact-one-fills-all", W.settleAsk(s, W.pythAt(p, P0, t + 12n, t + 11n))); check("OWN.flat", W.size(p, s) === 0n && !W.seatOf(s).asked); }
  { const { W, p, s, at } = wish(); no("OWN.no-drop-at-once", W.drop(s), E.notYet); W.clock(W.slot + 21n, W.ts + 21n); ok("OWN.drops-his-wish", W.drop(s)); const k = W.seatOf(s); check("OWN.the-pools-close-has-its-own-time-again", k.forced && k.askQty === 0n && k.askTime === at && W.data(s.seat)[7] === 0, `${k.askTime - at}`); W.post(p.src, P0); ok("OWN.and-is-filled", W.settleAsk(s)); check("OWN.and-flat", W.size(p, s) === 0n); }
  { const { W, p, s, at } = wish(); ok("OWN.new-key", W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place: 1, key: Keypair.generate().publicKey, keyEnd: MAX }), [s.kp])); const k = W.seatOf(s); check("OWN.a-new-key-keeps-the-time", k.forced && k.askQty === 0n && k.askTime === at); ok("OWN.a-new-key-does-not-hold-it-up", W.settleAsk(s)); }
  { // a key changed when a price for the wish may exist: that would be a look at the price first, so the wish stays
    const { W, p, s } = wish(), t = W.ts; W.clock(W.slot + 32n, t + 13n); ok("OWN.late-key", W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place: 1, key: Keypair.generate().publicKey, keyEnd: MAX }), [s.kp])); const k = W.seatOf(s); check("OWN.late-key.the-wish-stays", k.forced && k.askQty === MAX && k.askTime === t); ok("OWN.late-key.filled", W.settleAsk(s, W.pythAt(p, P0, t + 12n, t + 11n))); check("OWN.late-key.flat", W.size(p, s) === 0n); }
  for (const buys of [true, false]) { const T = `OWN.first.${buys ? "long" : "short"}`; // a wish of before the mark keeps its own time and has its own update; the pool's close waits for its own, and goes on after the wish
    const { W, p, s } = hot(buys); ok(`${T}.his`, W.ask(s, { qty: 10n * U })); const t = W.ts; later(W, p, 5); ok(`${T}.then-the-pools`, W.closeWinner(s)); const at = W.ts, slot = W.slot, k = W.seatOf(s); check(`${T}.two-times`, k.forced && k.askQty === 10n * U && k.askTime === t && k.askSlot === slot && W.data(s.seat)[7] === 155);
    W.clock(W.slot + 20n, t + 13n); W.post(p.src, P0); W.send(W.priceIxs(p.l)); no(`${T}.not-the-pools-yet`, W.settleAsk(s), E.notYet); no(`${T}.not-a-later-update`, W.settleAsk(s, W.pythAt(p, P0, t + 13n, t + 12n)), E.notYet); ok(`${T}.his-update`, W.settleAsk(s, W.pythAt(p, P0, t + 12n, t + 11n)));
    const l = W.seatOf(s); check(`${T}.his-alone`, abs(W.size(p, s)) === 30n * U && l.forced && l.askQty === 0n && l.askSlot === slot && l.askTime === at && W.data(s.seat)[7] === 0, `${f(W.size(p, s))} time ${l.askTime - at}`);
    no(`${T}.no-price-without-a-wish`, W.settleAsk(s, W.pythAt(p, P0, W.ts, W.ts - 1n)), null); W.clock(W.slot + 10n, at + 11n); W.post(p.src, P0); W.send(W.priceIxs(p.l)); no(`${T}.the-pools-not-after-11-s`, W.settleAsk(s), E.notYet); W.clock(W.slot + 3n, at + 12n); W.post(p.src, P0); W.send(W.priceIxs(p.l)); ok(`${T}.the-pools-after-12-s`, W.settleAsk(s)); check(`${T}.flat`, W.size(p, s) === 0n && lp(W, p) === 0n && !W.seatOf(s).asked && W.conserved()); }
  { // the wish that misses its worst price ends, and the pool's close goes on; one that is filled in part goes on beside it
    const { W, p, s } = hot(); ok("OWN.first.missed.his", W.ask(s, { worst: 1_000_000n * U })); const t = W.ts; later(W, p, 5); ok("OWN.first.missed.pools", W.closeWinner(s)); const at = W.ts, slot = W.slot; W.clock(W.slot + 20n, t + 13n); ok("OWN.first.missed.lands", W.settleAsk(s, W.pythAt(p, P0, t + 12n, t + 11n))); const k = W.seatOf(s); check("OWN.first.missed.the-pools-stays", W.size(p, s) === 40n * U && k.forced && k.askQty === 0n && k.askSlot === slot && k.askTime === at); }
  { // council N1 of the token pools: a stranger has the seat marked again and again. The wish keeps its time and is filled at its one update
    const { W, p, s } = hot(), t0 = W.ts; ok("OWN.again.marked", W.closeWinner(s)); later(W, p, 58); ok("OWN.again.asks", W.ask(s)); const t = W.ts; let marks = 0; for (let i = 0; i < 5; i++) { W.clock(W.slot + 5n, W.ts + 2n); W.post(p.src, P0); W.send(W.priceIxs(p.l)); book(W, p, W.money(p.lp)); if (W.closeWinner(s).ok) marks++; check(`OWN.again.${i}.his-time`, W.seatOf(s).askTime === t); } W.clock(W.slot + 5n, t + 13n); check("OWN.again.marked-anew", marks > 0 && W.seatOf(s).askSlot > 0n && t > t0, `${marks}`); ok("OWN.again.filled", W.settleAsk(s, W.pythAt(p, P0, t + 12n, t + 11n))); check("OWN.again.flat", W.size(p, s) === 0n); }
  { // the pool's time ends while his wish lives, and he is marked anew: a whole time for the pool again. Slots of 0.237 s, as on mainnet (seconds were added to a slot: 28 slots were left)
    const { W, p, s } = hot(), T = W.ts, a = W.slot, at = (sec: number) => { W.clock(a + BigInt(Math.ceil(sec / 0.237)), T + BigInt(sec)); W.post(p.src, P0); W.send(W.priceIxs(p.l)); }; ok("OWN.anew.marked", W.closeWinner(s)); at(30); ok("OWN.anew.asks-beside", W.ask(s)); at(37); book(W, p, W.money(p.lp)); ok("OWN.anew.marked-again", W.closeWinner(s)); check("OWN.anew.a-whole-time", W.seatOf(s).forced && W.seatOf(s).askSlot === W.slot && W.seatOf(s).askTime === T + 30n && W.data(s.seat)[7] === 157); at(60); ok("OWN.anew.filled", W.settleAsk(s)); check("OWN.anew.flat", lp(W, p) >= -1n); }
  { const { W, p, s } = hot(); ok("OWN.old-wish", W.ask(s)); later(W, p, 21); ok("OWN.old-wish.the-pools", W.closeWinner(s)); const k = W.seatOf(s); check("OWN.an-old-wish-does-not-come-back", k.forced && k.askQty === 0n && k.askSlot === W.slot && k.askTime === W.ts); }
});
section("under", () => { for (const buys of [true, false]) { const t = buys ? "long" : "short"; // two seats against each other: before, nobody closed the thin one until it was broke
  const { W, p } = start({ dials: { lLaunch: 900n, lev: [900n, 950n, 1_000n] } }), a = W.sit(p, 600n * U), b = W.sit(p, 50_000n * U); ok(`UNDER.${t}.thin`, W.fast(a, { buys, qty: 45n * U }, { px: P0 })); ok(`UNDER.${t}.rich`, W.fast(b, { buys: !buys, qty: 45n * U }, { px: P0 })); check(`UNDER.${t}.the-pool-is-flat`, lp(W, p) === 0n);
  const buffer = core.parseMarket(W.data(p.l.market.publicKey)).buffer, end = buys ? 85n * U : 115n * U; let i = 0; for (; i < 400 && W.size(p, a) !== 0n; i++) { W.step(p, end, 2); W.under(p, [a, b]); } const mark = W.markOf(p); W.settle();
  check(`UNDER.${t}.closed-in-time`, W.size(p, a) === 0n && abs(mark - P0) < 13n * U, `mark ${f(mark)} after ${i}`); check(`UNDER.${t}.the-pool-has-it`, abs(lp(W, p)) === 45n * U, f(lp(W, p))); check(`UNDER.${t}.the-other-stays`, abs(W.size(p, b)) === 45n * U);
  const e = core.parseMarket(W.data(p.l.market.publicKey)); check(`UNDER.${t}.nobody-is-broke`, e.buffer >= buffer && e.status === 0 && W.conserved(), `keeps ${f(W.money(a.pfl))}`);
} });
section("two", () => { // both sides above half of the pool: op 23 closes seat against seat
  const { W, p } = start(), s = [W.sit(p, 300_000n * U), W.sit(p, 300_000n * U)], put = (x: Seat, buys: boolean) => W.fast(x, { buys, qty: 95n * U }, { px: P0 }); ok("TWO.long", put(s[0], true)); ok("TWO.short", put(s[1], false)); no("TWO.calm", W.two(p, s[0], s[1]), E.calm);
  const drain = W.money(p.lp); W.patch(p.lp, (b: Buffer) => { const x = core.parsePortfolio(b).capital; for (let o = 0; o + 8 <= 400; o += 8) if (b.readBigUInt64LE(o) === x) { b.writeBigUInt64LE(x - (drain * 7n) / 10n, o); return; } }); const over = W.over(p); check("TWO.client-sees-it", over > 0n, f(over)); const r = W.two(p, s[0], s[1]); ok("TWO.closed", r); check("TWO.both-by-the-same", W.size(p, s[0]) === -W.size(p, s[1]) && W.size(p, s[0]) < 95n * U && W.over(p) === 0n, `${f(W.size(p, s[0]))}`);
});
finish("closed-pyth");
