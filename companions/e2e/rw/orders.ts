/**
 * Priced orders (RiskController ops 10 to 23) on the real programs: the fast lane, the close without servers, forged input, and the twelve breaks of the
 * second read of the locked-account design (gem-pool-order-read-1224, R1a to R11), each as the same user story against this design.
 * ONLY=section,.. runs some of them.
 */
import { Ed25519Program, Keypair, PublicKey, SystemProgram } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, NO_CAP, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U, withKey, TOKEN, CORE_DIR } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as rc from "../../client/risk.js";
import * as fr from "../../client/feedrelay.js";
import * as PF from "../../client/pushfeed.js";
import * as core from "../../core2/index.js";
import { LegOff, PflOff } from "../../core2/constants.js";

const E = ord.OERR, ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean), f = (x: bigint) => (Number(x) / 1e6).toFixed(2), D = (x: number) => BigInt(Math.round(x * 1e6));
const section = (name: string, g: () => void) => { if (ONLY.length && !ONLY.includes(name)) return; try { g(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 1200)); } };
const ok = (id: string, s: any, why = "") => check(id, s.ok, s.ok ? `${why} landed, ${s.cu} CU, ${s.bytes} B` : `${why} REFUSED ${s.code}\n${s.logs.slice(-6).join("\n")}`);
const no = (id: string, s: any, code: number | string | null, why = "") => check(id, !s.ok && (code === null || s.code === code), `${why} ${s.ok ? "LANDED" : `refused ${s.code}`} (want ${code ?? "a refusal"})`);
/** a pool with a small position on both sides, so that the mark moves by steps */
const start = (o: { user?: boolean; money?: bigint; terms?: any; dials?: any; open?: boolean } = {}) => {
  const W = new OrderWorld({ open: o.open }); W.openPools = !!o.open; const p: GPool = o.user ? W.user(o.money, o.terms, o.dials) : W.pyth(o.money, o.terms, o.dials), z = [W.sit(p, 1000n * U), W.sit(p, 1000n * U)];
  z.forEach((s: Seat, i: number) => { const r = W.fast(s, { buys: i === 0, qty: U }, { px: 100n * U }); if (!r.ok) throw new Error(`seed ${r.code}\n${r.logs.join("\n")}`); }); W.settle(); return { W, p, z };
};
const walk = (W: OrderWorld, p: GPool, px: bigint) => { let i = 0; for (; i < 2500 && W.markOf(p) !== px; i++) W.step(p, px); W.settle(); return i; };

/** the 172 lines: how, price, contracts and the portfolio's first 8 bytes */
const closed = (r: any) => (r.logs as string[]).filter((l) => /^Program log: 0xac, /i.test(l)).map((l) => l.slice(13).split(", ").map((x) => BigInt(x)));
const id8 = (s: Seat) => s.pfl.toBuffer().readBigUInt64LE(0);
// ---- the life of a seat ----
section("life", () => { for (const user of [false, true]) {
  const { W, p } = start({ user }), t = user ? "user" : "pyth", kp = Keypair.generate(), pfl = Keypair.generate(), key = Keypair.generate(); W.lamports(kp.publicKey, 1_000_000_000);
  const o = W.send(W.seatIxs(p, kp, pfl, key), [kp, pfl]); ok(`LIFE.${t}.open`, o); console.log(`${t}: seat ${o.bytes} B, ${o.cu} CU`);
  const s = W.sit(p, 5_000n * U), m0 = W.money(s.pfl), l0 = W.money(p.lp), sp = user ? 1.01 : 1.002;
  const a = W.fast(s, { buys: true, qty: 10n * U, worst: D(100 * sp) }, { px: 100n * U }); ok(`LIFE.${t}.long`, a, "a long at the exact worst price"); console.log(`${t}: open ${a.bytes} B, ${a.cu} CU`);
  check(`LIFE.${t}.size`, W.size(p, s) === 10n * U); check(`LIFE.${t}.number-used`, W.used(s) === 1n);
  W.settle(); const fee = m0 - W.money(s.pfl); check(`LIFE.${t}.costs-the-spread`, fee >= D(1000 * (sp - 1)) && fee <= D(1000 * (sp - 1) + 1.01), `cost ${f(fee)}`);
  const c = W.exit(s, 100n * U); ok(`LIFE.${t}.close`, c); console.log(`${t}: close ${c.bytes} B, ${c.cu} CU`); check(`LIFE.${t}.flat`, W.size(p, s) === 0n);
  W.settle(); const left = core.parsePortfolio(W.data(s.pfl)).capital; ok(`LIFE.${t}.all-out`, W.takeOut(s, left)); check(`LIFE.${t}.money`, W.balance(s.tok) === left && W.conserved(), `pool ${f(W.money(p.lp) - l0)}`);
} });
// ---- who may do what ----
section("who", () => {
  const { W, p } = start(), s = W.sit(p, 5_000n * U), x = W.sit(p, 5_000n * U), go = { buys: true, qty: U }, q = { px: 100n * U };
  no("WHO.stranger-signs", W.fast(s, { ...go, signer: Keypair.generate() }, q), E.notTrader); no("WHO.other-trader-signs", W.fast(s, { ...go, signer: x.key }, q), E.notTrader);
  no("WHO.order-of-another-seat", W.fast(s, { ...go, seat: x.seat, signer: x.key }, q), E.badSeat); ok("WHO.owner-signs", W.fast(s, { ...go, signer: s.kp }, q));
  no("WHO.key-cannot-withdraw", W.takeOut(s, U, s.key), E.notTrader); no("WHO.stranger-cannot-withdraw", W.takeOut(s, U, x.kp), E.notTrader);
  const a = W.at(p), late = Keypair.generate(); ok("WHO.other-key", W.send(ord.setKey(a, { wallet: s.kp.publicKey, place: 0, key: late.publicKey, keyEnd: W.slot + 5n }), [s.kp]));
  no("WHO.old-key-is-out", W.fast(s, go, q), E.notTrader); ok("WHO.new-key", W.fast(s, { ...go, signer: late }, q)); W.wait(6); no("WHO.key-ends", W.fast(s, { ...go, signer: late }, q), E.notTrader);
  ok("WHO.no-key", W.send(ord.setKey(a, { wallet: s.kp.publicKey, place: 0 }), [s.kp])); no("WHO.none-is-nobody", W.fast(s, { ...go, signer: late }, q), E.notTrader);
  const sk = ord.setKey(a, { wallet: s.kp.publicKey, place: 0, key: x.key.publicKey, keyEnd: MAX }); no("WHO.only-the-owner-sets-the-key", W.send(withKey(sk, 2, x.kp.publicKey), [x.kp]), E.notTrader);
  // the portfolio of a seat does nothing in Core without this program
  const thief = { kp: x.kp, tok: x.tok, pfl: x.pfl }; no("WHO.core-withdraw", W.send(W.payIx(7, s.pfl, s.kp.publicKey, s.tok, U), [s.kp]), 111); no("WHO.core-trade", W.send(W.tradeIx(W.at(p).market, { kp: s.kp, tok: s.tok, pfl: s.pfl }, thief, U), [s.kp, thief.kp]), "IllegalOwner");
  const again = Keypair.generate(); no("WHO.no-second-opening", W.send([core.createProgramAccount({ payer: s.kp.publicKey, account: again.publicKey, programId: W.core, space: W.data(s.pfl).length, lamports: 50_000_000 }), ord.openSeat(a, { wallet: s.kp.publicKey, portfolio: again.publicKey })], [s.kp, again]), "AccountAlreadyInitialized");
  no("WHO.portfolio-of-another", W.by(W.pushers[0], [W.signed(s, { ...go, signer: s.kp }), ...W.fresh_(p, s), W.fillIx({ ...s, pfl: x.pfl }, q)], W.pushers.slice(0, 2)), E.badSeat);
});
// ---- the order ----
section("order", () => {
  const { W, p } = start(), s = W.sit(p, 5_000n * U), go = { buys: true, qty: U }, q = { px: 100n * U };
  const o = W.order(s, go), ix = ord.signOrderIx(s.key, o); ok("ORD.once", W.by(W.pushers[0], [ix, ...W.fresh_(p, s), W.fillIx(s, q)], W.pushers.slice(0, 2))); no("ORD.not-twice", W.by(W.pushers[0], [ix, ...W.fresh_(p, s), W.fillIx(s, q)], W.pushers.slice(0, 2)), E.usedUp);
  no("ORD.no-skipping", W.fast(s, { ...go, seq: W.seatOf(s).seq + 1n }, q), E.usedUp); no("ORD.over", W.fast(s, { ...go, last: W.slot - 1n }, q), E.expired); ok("ORD.in-its-last-slot", W.fast(s, { ...go, last: W.slot }, q));
  no("ORD.price-from-before-the-order", W.fast(s, go, { ...q, seen: W.slot - 1n }), E.expired); no("ORD.price-from-the-future", W.fast(s, go, { ...q, seen: W.slot + 1n }), E.expired);
  const made = W.slot; W.wait(11); no("ORD.old-price", W.fast(s, { ...go, made }, { ...q, seen: made }), E.expired); ok("ORD.price-in-time", W.fast(s, { ...go, made }, { ...q, seen: W.slot - 10n }));
  no("ORD.worst-price", W.fast(s, { ...go, worst: D(100.2) - 1n }, q), E.worstPrice); no("ORD.worst-price-short", W.fast(W.sit(p, 5_000n * U), { buys: false, qty: U, worst: D(99.8) + 1n }, q), E.worstPrice);
  no("ORD.other-program-at-0", W.by(W.pushers[0], [SystemProgram.transfer({ fromPubkey: W.pushers[0].publicKey, toPubkey: s.kp.publicKey, lamports: 1 }), ix, ...W.fresh_(p, s), W.fillIx(s, q)], W.pushers.slice(0, 2)), E.badOrder);
  // the message is somewhere else: a signature over other bytes, with the order beside it
  const real = W.order(s, { buys: true, qty: 5n * U }), msg = ord.orderMessage(real), evil = Keypair.generate(), junk = Buffer.alloc(ord.ORDER_SIZE, 1), mine = Ed25519Program.createInstructionWithPrivateKey({ privateKey: evil.secretKey, message: junk });
  const b = Buffer.concat([mine.data, junk]); msg.copy(b, 112); b.writeUInt16LE(112 + ord.ORDER_SIZE, 10); const far = Ed25519Program.createInstructionWithPrivateKey({ privateKey: evil.secretKey, message: junk }); far.data = b;
  no("ORD.message-elsewhere", W.by(W.pushers[0], [far, ...W.fresh_(p, s), W.fillIx(s, q)], W.pushers.slice(0, 2)), 1043);
  const bent = ord.signOrderIx(s.key, real); bent.data = Buffer.from(bent.data); bent.data[112 + 48] ^= 1; no("ORD.changed-after-signing", W.by(W.pushers[0], [bent, ...W.fresh_(p, s), W.fillIx(s, q)], W.pushers.slice(0, 2)), 2);
  const n = W.used(s); check("ORD.refusals-use-nothing-up", n === 3n, `number ${n}`);
});
// ---- resting orders: limit, stop loss, take profit ----
section("rest", () => { for (const user of [false, true]) {
  const { W, p } = start({ user }), t = `REST.${user ? "user" : "pyth"}`, s = W.sit(p, 5_000n * U), base = W.seatOf(s).restBase, far = W.slot + 1_000_000n, px = 100n * U, at = (x: any, q: any = { px }) => W.fast(s, { qty: U, made: W.slot, last: far, rest: true, ...x }, q), used = () => W.seatOf(s).restUsed;
  check(`${t}.numbers`, base >= ord.REST_BIT && used() === 0n && ord.restFree(W.seatOf(s)).length === 64);
  // a stop loss under a long: signed once, it waits through other trades of the seat
  ok(`${t}.long`, W.fast(s, { buys: true, qty: 4n * U }, { px })); W.settle(); const stop = W.signed(s, { buys: false, ro: true, qty: MAX, seq: base, last: far, rest: true, trigger: 99_500_000n }), run = (o: any, q: any) => W.by(W.pushers[0], [o, ...W.fresh_(p, s), W.fillIx(s, q)], W.pushers.slice(0, 2));
  no(`${t}.stop-waits`, run(stop, { px }), E.notHit); no(`${t}.one-price-is-not-enough`, run(stop, { px: [99_500_000n, 99_500_001n] }), E.notHit);
  ok(`${t}.part-of-it-closes`, W.fast(s, { buys: false, ro: true, qty: U }, { px })); check(`${t}.three-left`, W.size(p, s) === 3n * U); W.wait(200); W.step(p, px);
  const n0 = W.seatOf(s).seq; ok(`${t}.stop-at-the-edge`, run(stop, { px: 99_500_000n })); check(`${t}.flat`, W.size(p, s) === 0n); check(`${t}.its-own-number`, W.seatOf(s).seq === n0 && used() === 1n && !ord.restOpen(W.seatOf(s), base)); no(`${t}.stop-only-once`, run(stop, { px: 99_000_000n }), E.usedUp); W.settle();
  // a trigger from below (buy stop), a plain limit, a take profit
  no(`${t}.above-waits`, at({ buys: true, seq: base + 5n, trigger: 100_300_000n, above: true }, { px: [100_300_000n, 100_299_999n] }), E.notHit); ok(`${t}.above`, at({ buys: true, seq: base + 5n, trigger: 100_300_000n, above: true }, { px: 100_300_000n })); check(`${t}.bit-5`, used() === 33n); W.settle();
  no(`${t}.limit-waits`, at({ buys: true, seq: base + 63n, worst: 100_100_000n }), E.worstPrice); ok(`${t}.last-number`, at({ buys: false, ro: true, seq: base + 63n })); W.settle();
  // numbers
  no(`${t}.number-64`, at({ buys: true, seq: base + 64n }), E.usedUp); no(`${t}.number-before`, at({ buys: true, seq: base - 1n }), E.usedUp); no(`${t}.next-number-is-not-one`, at({ buys: true, seq: W.seatOf(s).seq }), E.usedUp); no(`${t}.resting-number-in-an-ordinary-order`, at({ buys: true, seq: base + 7n, rest: false }), E.usedUp);
  no(`${t}.direction-alone`, at({ buys: true, seq: base + 7n, above: true }), E.badOrder); no(`${t}.over`, at({ buys: true, seq: base + 7n, last: W.slot - 1n }), E.expired);
  { const o = W.order(s, { buys: true, qty: U, seq: base + 7n, rest: true, last: far }), m = ord.orderMessage(o); m[64] |= 16; const ix = Ed25519Program.createInstructionWithPrivateKey({ privateKey: s.key.secretKey, message: m }); no(`${t}.unknown-flag`, run(ix, { px }), E.badOrder); }
  // cancel
  no(`${t}.stranger-cannot-cancel`, W.cancel(s, [base + 7n], W.pushers[2]), E.notTrader); ok(`${t}.cancel`, W.cancel(s, [base + 7n, base + 9n])); no(`${t}.cancelled`, at({ buys: true, seq: base + 7n }), E.usedUp); ok(`${t}.neighbour-lives`, at({ buys: true, seq: base + 8n })); W.settle();
  ok(`${t}.cancel-all`, W.cancel(s, "all", s.kp)); const z = W.seatOf(s); check(`${t}.next-64`, z.restBase === base + 64n && z.restUsed === 0n); no(`${t}.old-ones-are-over`, at({ buys: true, seq: base + 20n }), E.usedUp); ok(`${t}.new-ones-work`, at({ buys: false, ro: true, seq: base + 64n })); W.settle();
  // a wish to close holds them back, and a removed key ends its own
  ok(`${t}.long-2`, W.fast(s, { buys: true, qty: U }, { px })); W.settle(); ok(`${t}.asks`, W.ask(s)); no(`${t}.not-during-a-wish`, at({ buys: false, ro: true, seq: base + 65n }), E.busy); ok(`${t}.cancel-during-a-wish`, W.cancel(s, [base + 70n])); W.wait(53); ok(`${t}.drops`, W.drop(s));
  const kept = W.signed(s, { buys: false, ro: true, qty: MAX, seq: base + 66n, last: far, rest: true }); ok(`${t}.other-key`, W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place: 0, key: W.pushers[2].publicKey, keyEnd: MAX }), [s.kp])); no(`${t}.removed-key`, run(kept, { px }), E.notTrader); no(`${t}.the-numbers-from-before-are-over`, at({ buys: false, ro: true, qty: MAX, seq: base + 66n, signer: s.kp }), E.usedUp); ok(`${t}.wallet-signs-one`, at({ buys: false, ro: true, qty: MAX, seq: base + 130n, signer: s.kp })); check(`${t}.end`, W.size(p, s) === 0n);
} });
// ---- the prices ----
section("quotes", () => { for (const user of [false, true]) {
  const { W, p } = start({ user }), t = user ? "user" : "pyth", s = W.sit(p, 5_000n * U), go = { buys: true, qty: U }, px = 100n * U, k = W.pushers;
  no(`QUO.${t}.one-key-twice`, W.fast(s, go, { px, idx: [0, 0] }), 109); no(`QUO.${t}.wrong-order-of-keys`, W.fast(s, go, { px, idx: [1, 0] }), E.badQuote);
  no(`QUO.${t}.not-the-key`, W.fast(s, go, { px, keys: [k[0], Keypair.generate()].map((x, i) => { if (i) W.lamports(x.publicKey, 1e9); return x; }) }), E.badQuote);
  const ix = W.fillIx(s, { px }); ix.keys[15] = { ...ix.keys[15], isSigner: false }; no(`QUO.${t}.did-not-sign`, W.by(k[0], [W.signed(s, go), ...W.fresh_(p, s), ix], [k[0]]), E.badQuote);
  const one = W.fillIx(s, { px }); one.keys = one.keys.slice(0, 15); no(`QUO.${t}.one-price`, W.by(k[0], [W.signed(s, go), ...W.fresh_(p, s), one], [k[0]]), "InvalidInstructionData");
  no(`QUO.${t}.apart`, W.fast(s, go, { px: [px, D(100.51)] }), E.apart); no(`QUO.${t}.zero`, W.fast(s, go, { px: [0n, 0n] }), E.badQuote);
  const other = W.newSet([Keypair.generate(), Keypair.generate(), Keypair.generate()]); no(`QUO.${t}.other-set`, W.fast(s, go, { px, set: other }), E.badQuote);
  if (!user) { const g = W.fresh(W.relay, W.data(W.root).length).publicKey; no(`QUO.${t}.other-root`, W.fast(s, go, { px, root: g }), E.badQuote); const p2 = W.pyth(); no(`QUO.${t}.relay-of-another-market`, W.fast(s, go, { px, relayCfg: p2.l.oracleCfg.publicKey }), 1033); }
  // the worst of the two prices and the mark
  const m0 = W.money(s.pfl); ok(`QUO.${t}.any-two`, W.fast(s, { ...go, qty: 10n * U }, { px: [px, D(100.15)], idx: [1, 2] })); W.settle(); const paid = m0 - W.money(s.pfl), sp = user ? 0.01 : 0.002; check(`QUO.${t}.buys-at-the-higher`, paid >= D(1001.5 * (1 + sp) - 1000), `paid ${f(paid)}`);
  const m1 = W.money(s.pfl); ok(`QUO.${t}.close`, W.exit(s, [D(99.9), px])); W.settle(); const lost = m1 - W.money(s.pfl); check(`QUO.${t}.sells-at-the-lower`, lost >= D(1) && lost <= D(2.1), `lost ${f(lost)}`);
  ok(`QUO.${t}.remove-key`, W.send(PF.removeKey(W.pf, { set: W.set_, signer: W.pfGuardian.publicKey, idx: 0 }), [W.pfGuardian])); no(`QUO.${t}.removed-key`, W.fast(s, go, { px }), E.badQuote); ok(`QUO.${t}.the-others-go-on`, W.fast(s, go, { px, idx: [1, 2] }));
} });
// ---- knowing the price earlier ----
section("jump", () => { for (const user of [false, true]) for (const j of [2, 5, 10, 30, -2, -5, -10, -30]) {
  const { W, p, z } = start({ user, terms: user ? {} : { maxMoveBps: 40n } }), t = `${user ? "user" : "pyth"}.${j}`, s = W.sit(p, 50_000n * U), a = W.sit(p, 50_000n * U), b = W.sit(p, 50_000n * U), px = BigInt(100 + j) * U, up = j > 0;
  // b and a hold both sides since before the jump
  ok(`JUMP.${t}.straddle`, W.fast(a, { buys: true, qty: 20n * U }, { px: 100n * U })); ok(`JUMP.${t}.straddle-2`, W.fast(b, { buys: false, qty: 20n * U }, { px: 100n * U })); W.settle();
  const w = [s, a, b], m0 = w.reduce((x, y) => x + W.money(y.pfl), 0n), l0 = W.money(p.lp);
  // the exchange has jumped, the chain does not know it: he orders in both directions and closes the losing side, on prices made after his order
  const o1 = W.fast(s, { buys: up, qty: 20n * U }, { px }), o2 = o1.ok ? o1 : W.fast(s, { buys: !up, qty: 20n * U }, { px }), loser = up ? b : a, winner = up ? a : b; let closed = W.exit(loser, px).ok, n = 0;
  check(`JUMP.${t}.no-opening-at-the-late-mark`, !o1.ok && !o2.ok);
  for (; n < 2500 && W.markOf(p) !== px; n++) { W.step(p, px); if (!closed) closed = W.exit(loser, px).ok; if (n % 25 === 0) W.settle(); }
  ok(`JUMP.${t}.winner-out`, W.exit(winner, px)); W.settle(); const won = w.reduce((x, y) => x + W.money(y.pfl), 0n) - m0, pool = W.money(p.lp) - l0; check(`JUMP.${t}.nothing-to-win`, won <= D(0.01), `traders ${f(won)}`); const fees = (3n * 20n * px) / 1000n; check(`JUMP.${t}.pool-loses-at-most-core-fees`, pool >= -fees, `pool ${f(pool)}, Core takes 0.1 % of each close, ${f(fees)}`); check(`JUMP.${t}.closed`, closed); check(`JUMP.${t}.money`, W.conserved()); void z;
} });
// ---- a close without our servers, Pyth ----
section("ask", () => {
  const { W, p } = start(), s = W.sit(p, 5_000n * U); ok("ASK.long", W.fast(s, { buys: true, qty: 10n * U }, { px: 100n * U })); W.settle(); const way = () => W.settleAsk(s);
  no("ASK.no-wish-no-fill", way(), E.busy); const early = W.signed(s, { buys: true, qty: U }); ok("ASK.asks", W.ask(s)); const t0 = W.ts;
  no("ASK.nor-a-close", W.fast(s, { buys: false, qty: U, ro: true }, { px: 100n * U }), E.busy); no("ASK.stops-orders-on-their-way", W.by(W.pushers[0], [early, ...W.fresh_(p, s), W.fillIx(s, { px: 100n * U })], W.pushers.slice(0, 2)), E.busy); no("ASK.no-withdrawal-now", W.takeOut(s, U), E.busy); no("ASK.not-twice", W.ask(s), E.busy); no("ASK.not-dropped-at-once", W.drop(s), E.notYet);
  W.wait(30); no("ASK.price-too-early", W.settleAsk(s, W.pythAt(p, 100n * U, t0 + 11n)), E.notYet); no("ASK.second-price", W.settleAsk(s, W.pythAt(p, 100n * U, t0 + 13n, t0 + 12n)), E.notYet);
  const alien = W.pythAt(p, 100n * U, t0 + 12n); W.patch(alien, (b: Buffer) => b.fill(9, 41, 73)); no("ASK.other-feed", W.settleAsk(s, alien), 305); const fake = W.pythAt(p, 100n * U, t0 + 12n); W.set(fake, W.data(fake), W.pushProg); no("ASK.other-owner", W.settleAsk(s, fake), "IllegalOwner");
  const m0 = W.money(s.pfl), good = W.pythAt(p, 99n * U, t0 + 12n), r = W.settleAsk(s, good); ok("ASK.filled-by-anybody", r); console.log(`fallback: settle ${r.bytes} B, ${r.cu} CU`); check("ASK.flat", W.size(p, s) === 0n && !W.seatOf(s).asked); W.settle(); check("ASK.at-the-price", m0 - W.money(s.pfl) >= D(10) && m0 - W.money(s.pfl) < D(10.1), `lost ${f(m0 - W.money(s.pfl))}`); no("ASK.once", W.settleAsk(s, good), E.busy);
  // nobody comes: twenty seconds, free, and he can ask again and trade again
  ok("ASK.long-again", W.fast(s, { buys: true, qty: 10n * U }, { px: 100n * U })); W.settle(); const m1 = W.money(s.pfl); ok("ASK.asks-again", W.ask(s, { signer: s.kp })); const t1 = W.ts; W.wait(50); no("ASK.still-asked", W.drop(s), E.notYet); W.wait(5); no("ASK.too-late", W.settleAsk(s, W.pythAt(p, 90n * U, t1 + 12n)), 1052); no("ASK.stranger-cannot-drop", W.drop(s, Keypair.generate()), 1044); ok("ASK.dropped", W.drop(s)); W.settle(); check("ASK.free", W.money(s.pfl) === m1);
  ok("ASK.trades-again", W.fast(s, { buys: true, qty: U }, { px: 100n * U })); ok("ASK.withdraws-again", W.takeOut(s, U));
  // a limit, a part, an unsure price
  ok("ASK.with-a-limit", W.ask(s, { worst: D(99.5) })); let t = W.ts; W.wait(30); ok("ASK.limit-missed", W.settleAsk(s, W.pythAt(p, 99n * U, t + 12n))); check("ASK.limit-kept", W.size(p, s) === 11n * U && !W.seatOf(s).asked);
  ok("ASK.a-part", W.ask(s, { qty: U })); t = W.ts; W.wait(30); W.settle(); const m2 = W.money(s.pfl); ok("ASK.unsure", W.settleAsk(s, W.pythAt(p, 100n * U, t + 12n, t + 11n, 3n * U))); W.settle(); check("ASK.unsure-at-its-worse-end", W.size(p, s) === 10n * U && m2 - W.money(s.pfl) >= D(3), `lost ${f(m2 - W.money(s.pfl))}`);
  // nothing to close
  const e = W.sit(p, 100n * U); ok("ASK.empty", W.ask(e)); t = W.ts; W.wait(30); ok("ASK.empty-ends", W.settleAsk(e, W.pythAt(p, 100n * U, t + 12n))); check("ASK.empty-free", !W.seatOf(e).asked && W.money(e.pfl) === 100n * U);
});
// ---- the same on a feed of our pushers ----
section("askpush", () => {
  const { W, p } = start({ user: true }), s = W.sit(p, 5_000n * U); ok("PSH.long", W.fast(s, { buys: true, qty: 5n * U }, { px: 100n * U })); W.settle(); ok("PSH.asks", W.ask(s)); W.wait(10); W.all(p.src.key, 100n * U); no("PSH.post-too-early", W.settleAsk(s), E.notYet); W.wait(5); W.posts(p.src.key, [100n * U, null, null]); W.wait(29); no("PSH.one-new-post-is-not-enough", W.settleAsk(s), E.notYet); // the other two are from before
  W.all(p.src.key, 98n * U); W.wait(61); no("PSH.post-too-old", W.settleAsk(s), E.notYet); W.wait(90); W.all(p.src.key, 98n * U); no("PSH.wish-too-old", W.settleAsk(s), E.notYet); ok("PSH.dropped", W.drop(s)); ok("PSH.asks-again", W.ask(s));
  for (const i of [0, 1, 2]) { W.wait(28); W.posts(p.src.key, [0, 1, 2].map((j) => (j === i ? 98n * U : null))); } // the pushers' real rhythm: one post every 3.5 s, so the second newest is 3.5 s old
  const m0 = W.money(s.pfl); ok("PSH.filled", W.settleAsk(s)); W.settle(); const lost = m0 - W.money(s.pfl); check("PSH.at-the-post", W.size(p, s) === 0n && lost >= D(10) && lost < D(10.6), `lost ${f(lost)}`);
  const after = (slots: number) => { ok(`PSH.asks-${slots}`, W.ask(s)); W.wait(slots - 50); W.all(p.src.key, 98n * U); W.wait(50); return W.settleAsk(s); };
  walk(W, p, 98n * U); const o = W.sit(p, 5_000n * U); ok("PSH.another-long", W.fast(o, { buys: true, qty: U }, { px: 98n * U })); W.all(p.src.key, 98n * U); ok("PSH.another-asks", W.ask(o)); W.wait(14); W.posts(p.src.key, [98n * U, null, null]); W.wait(1); W.posts(p.src.key, [null, 98n * U, null]); no("PSH.one-of-two-a-slot-too-early", W.settleAsk(o), E.notYet); W.wait(1); W.posts(p.src.key, [98n * U, null, null]); ok("PSH.two-new-posts-beside-an-old-one", W.settleAsk(o)); W.settle(); check("PSH.another-is-out", W.size(p, o) === 0n);
  ok("PSH.in-its-last-slot", after(150)); no("PSH.one-slot-past-its-life", after(151), E.notYet);
});
// ---- pools that an older program made, and pools of this one ----
section("kinds", () => {
  const W = new OrderWorld({ open: true }), older = W.pyth(20_000n * U, {}, {}, 100n * U, true), p = W.pyth(), who = W.owner(5_000n * U), kp = Keypair.generate(), pf = Keypair.generate(); W.lamports(kp.publicKey, 1e9);
  const trade = (q: GPool, o: any, buys: boolean, qty: bigint, ro = false, ticket = true) => { const P = W.at(q); return W.send([...(ticket ? [rc.feedCheck(W.rc, { cfg: q.rcfg, market: P.market, relayCfg: q.l.oracleCfg.publicKey, feed: q.src.key })] : []), rc.trade(W.rc, { cfg: q.rcfg, percolator: W.core, dex: W.dex, market: P.market, marketId: q.id, lpPortfolio: q.lp, rcPda: q.rcPda, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, takerBuys: buys, qty, limitPx: ro ? undefined : rc.NO_LIMIT, held: W.held(o.pfl), reduceOnly: ro } as any)], [o.kp]); };
  no("KIND.no-seat-in-an-old-pool", W.send(W.seatIxs(older, kp, pf), [kp, pf]), E.notOrders); ok("KIND.trade-in-an-old-pool", trade(older, who, true, 5n * U)); ok("KIND.and-out-of-it", trade(older, who, false, MAX, true));
  no("KIND.no-trade-at-the-mark", trade(p, who, true, U, false, false), E.ordersOnly); no("KIND.no-ticket-either", trade(p, who, true, U), E.ordersOnly); const s = W.sit(p, 1_000n * U); ok("KIND.orders", W.fast(s, { buys: true, qty: U }, { px: 100n * U })); no("KIND.no-close-at-the-mark", trade(p, { kp: s.kp, pfl: s.pfl }, false, U, true, false), E.ordersOnly);
});
// ---- one wallet on many devices ----
section("keys", () => {
  const { W, p } = start(), s = W.sit(p, 5_000n * U), a = W.at(p), d = [s.key, ...[1, 2, 3].map(() => Keypair.generate())], go = { buys: true, qty: U }, q = { px: 100n * U }, put = (place: number, key?: PublicKey, keyEnd = MAX) => { const ix = ord.setKey(a, { wallet: s.kp.publicKey, place: Math.min(place, 3), key, keyEnd }); ix.data[1] = place; return W.send(ix, [s.kp]); };
  for (const i of [1, 2, 3]) ok(`KEYS.device-${i}`, put(i, d[i].publicKey)); no("KEYS.four-are-the-most", put(4, d[1].publicKey), 1023); check("KEYS.list", W.seatOf(s).keys.length === 4 && W.seatOf(s).keys.every((x, i) => x.key.equals(d[i].publicKey)));
  d.forEach((k, i) => { ok(`KEYS.${i}-trades`, W.fast(s, { ...go, signer: k }, q)); no(`KEYS.${i}-cannot-withdraw`, W.takeOut(s, U, k), E.notTrader); no(`KEYS.${i}-cannot-set-keys`, W.send(withKey(ord.setKey(a, { wallet: s.kp.publicKey, place: 0, key: k.publicKey, keyEnd: MAX }), 2, k.publicKey), [k]), E.notTrader); });
  // two devices sign the same number: one fills, the other is told and signs again
  const n = W.seatOf(s).seq, m0 = W.size(p, s); ok("KEYS.first-of-two", W.fast(s, { ...go, seq: n, signer: d[1] }, q)); no("KEYS.second-of-two", W.fast(s, { ...go, seq: n, signer: d[2] }, q), E.usedUp); check("KEYS.once", W.size(p, s) === m0 + U); ok("KEYS.next-number", W.fast(s, { ...go, seq: n + 1n, signer: d[2] }, q));
  // a lost phone: the order that it signed before is dead too
  const lost = W.signed(s, { ...go, signer: d[2] }); ok("KEYS.removed", put(2)); no("KEYS.its-order-is-dead", W.by(W.pushers[0], [lost, ...W.fresh_(p, s), W.fillIx(s, q)], W.pushers.slice(0, 2)), E.notTrader); no("KEYS.it-cannot-trade", W.fast(s, { ...go, signer: d[2] }, q), E.notTrader); no("KEYS.nor-ask", W.ask(s, { signer: d[2] }), E.notTrader); ok("KEYS.the-others-can", W.fast(s, { ...go, signer: d[3] }, q)); check("KEYS.three-left", W.seatOf(s).keys.length === 3);
});
// ---- op 18 was here: no contract gets into a seat but from its own pool ----
section("gone", () => {
  const { W, p } = start({ open: true, money: 100_000n * U, terms: { maxMoveBps: 40n }, dials: {} }), s = W.sit(p, 1_050n * U), l = W.sit(p, 20_000n * U), qty = 30n * U, liq = W.owner(20_000n * U); ok("GONE.long", W.fast(s, { buys: true, qty }, { px: 100n * U })); walk(W, p, D(65.4));
  no("GONE.op-18", W.op18(l, s.pfl, qty), 123); check("GONE.nothing-moved", W.size(p, l) === 0n && W.size(p, s) === qty); ok("GONE.core-takes-it-over", W.coreTake(p, s.pfl, liq, qty)); check("GONE.into-a-wallet", W.size(p, liq) > 0n);
});
// ---- a position that the record does not cover (Core shared a loss, or the record was cut): it is not sold back to the pool for nothing ----
section("norec", () => { for (const [name, rec] of [["covered", null], ["uncovered", 0n]] as const) {
  const { W, p } = start({ user: true }), s = W.sit(p, 5_000n * U); ok(`NOREC.${name}.long`, W.fast(s, { buys: true, qty: 10n * U }, { px: 100n * U })); W.settle(); if (rec !== null) W.setRec(p, s.pfl, rec); const m = W.money(s.pfl); ok(`NOREC.${name}.out`, W.exit(s, 100n * U)); W.settle(); const paid = m - W.money(s.pfl);
  if (rec === null) check("NOREC.a-covered-close-pays-no-spread", paid <= D(1.1), `paid ${f(paid)} of 1,000`); else check("NOREC.pays-the-spread", paid >= D(10), `paid ${f(paid)} of 1,000`); check(`NOREC.${name}.flat`, W.size(p, s) === 0n && W.conserved());
} });
// ---- the end of a market: the pool takes all its money although records are left; and a market's minimum age does not wrap ----
section("ends", () => {
  const W = new OrderWorld(), p = W.user(20_000n * U, {}, {}, 100n * U), lp = p.l.creator, dest = W.token(lp.publicKey, 0n), out = (amount: bigint) => W.send(rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: lp.publicKey, destTok: dest, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: W.mkt(p), amount }), [lp]), claim = (k: PublicKey) => { if (W.held(k).length) W.must(W.claimIx(W.mkt(p), k)); };
  W.donate(24, W.mkt(p), 1_000n); const s = Array.from({ length: 4 }, () => W.sit(p, 500n * U)); s.forEach((x, i) => ok(`ENDS.open-${i}`, W.fast(x, { buys: i % 2 === 0, qty: U }, { px: 100n * U })));
  check("ENDS.pool-is-flat", W.size(p, { pfl: p.lp }) === 0n); no("ENDS.live-market-keeps-the-money", out(W.money(p.lp)), rc.RERR.recordsOpen); ok("ENDS.one-more", W.fast(s[0], { buys: true, qty: U }, { px: 100n * U }));
  W.wait(5_000); W.must(W.windDownIx(W.mkt(p))); 
  for (const k of [...s.map((x) => x.pfl), p.lp]) W.must([W.refreshOf(k), W.clearIx(W.mkt(p), k)]); W.must(W.resolveIx(W.mkt(p))); claim(p.lp); check("ENDS.records-are-left", s.every((x) => W.recOf(p, x.pfl) !== 0n)); const all = W.money(p.lp); ok("ENDS.pool-takes-all", out(all)); check("ENDS.all-of-it", W.money(p.lp) === 0n && all > 0n);
  for (const x of s) { claim(x.pfl); ok("ENDS.a-seat-takes-its-money", W.takeOut(x, W.money(x.pfl))); ok("ENDS.a-seat-leaves-after-the-pool", W.leave(x)); }
  for (const [n, age] of [["1000", 1000n], ["the-largest", MAX]] as const) { const V = new OrderWorld(), q = V.user(20_000n * U, {}, { minAgeSlots: age }, 100n * U); no(`ENDS.too-young-${n}`, V.fast(V.sit(q, 5_000n * U), { buys: true, qty: U }, { px: 100n * U }), rc.RERR.tooYoung); }
});
// ---- leaving: everything comes back ----
section("leave", () => {
  const { W, p } = start(), s = W.sit(p, 1_000n * U); ok("LEAVE.long", W.fast(s, { buys: true, qty: U }, { px: 100n * U })); no("LEAVE.not-with-a-position", W.leave(s), 1052); const replay = W.signed(s, { buys: true, qty: U, seq: W.seatOf(s).seq + 1n, last: W.slot + 1000n }); ok("LEAVE.close", W.exit(s, 100n * U)); W.settle(); no("LEAVE.not-with-money", W.leave(s), 1052); const was = W.seatOf(s).seq;
  ok("LEAVE.money-out", W.takeOut(s, core.parsePortfolio(W.data(s.pfl)).capital)); no("LEAVE.only-the-owner", W.send(withKey(ord.closeSeat(W.at(p), { wallet: s.kp.publicKey, portfolio: s.pfl }), 2, s.key.publicKey), [s.key]), E.notTrader);
  const rent = W.get(s.seat)!.lamports + W.get(s.pfl)!.lamports, l0 = W.get(s.kp.publicKey)!.lamports; W.wait(1); ok("LEAVE.closed", W.leave(s)); check("LEAVE.rent-back", W.get(s.kp.publicKey)!.lamports - l0 === rent, `${rent} lamports`); check("LEAVE.gone", W.get(s.seat) === null && W.get(s.pfl) === null);
  W.portfolios.splice(W.portfolios.findIndex((x: PublicKey) => x.equals(s.pfl)), 1); W.wait(1); const again = W.sit(p, 1_000n * U, 0n, s.kp); check("LEAVE.same-seat-new-numbers", again.seat.equals(s.seat) && W.seatOf(again).seq > was); no("LEAVE.an-old-order-stays-dead", W.by(W.pushers[0], [replay, ...W.fresh_(p, again), W.fillIx(again, { px: 100n * U })], W.pushers.slice(0, 2)), 1044); ok("LEAVE.trades-again", W.fast(again, { buys: true, qty: U }, { px: 100n * U }));
  { // closed in the slot of its opening, it could be opened again with the same numbers: refused until the next slot
    const x = W.sit(p, 0n), base = W.seatOf(x).restBase; no("LEAVE.not-in-its-first-slot", W.leave(x), E.notYet); W.wait(1); ok("LEAVE.one-slot-later", W.leave(x)); W.portfolios.splice(W.portfolios.findIndex((y: PublicKey) => y.equals(x.pfl)), 1); const y = W.sit(p, 0n, 0n, x.kp); check("LEAVE.never-a-number-twice", y.first >= x.first + 65_536n && W.seatOf(y).restBase >= base + 65_536n);
    W.patch(y.seat, (b: Buffer) => b.writeBigUInt64LE((W.slot + 1n) * 65_536n, 8)); W.wait(1); no("LEAVE.not-with-more-numbers-than-a-slot-has", W.leave(y), E.notYet); W.wait(1); ok("LEAVE.but-a-slot-later", W.leave(y)); W.portfolios.splice(W.portfolios.findIndex((z: PublicKey) => z.equals(y.pfl)), 1);
    const v = W.sit(p, 0n); W.wait(1); W.patch(v.seat, (b: Buffer) => b.writeBigUInt64LE(((W.slot + 1n) * 65_536n) | (1n << 63n), 304)); no("LEAVE.not-with-more-resting-numbers", W.leave(v), E.notYet); W.wait(1); no("LEAVE.the-whole-window-counts", W.leave(v), E.notYet); W.wait(1); ok("LEAVE.resting-a-slot-later", W.leave(v)); W.portfolios.splice(W.portfolios.findIndex((z: PublicKey) => z.equals(v.pfl)), 1); }
});
// ---- the twelve breaks ----
section("breaks", () => {
  { // R1a: money for a third of the position, the price jumps, he pays in and fills at the old price
    const { W, p } = start(), s = W.sit(p, 1_200n * U, 50_000n * U), k = W.pushers.slice(0, 2), m0 = W.money(s.pfl), l0 = W.money(p.lp), ask = W.signed(s, { buys: true, qty: 100n * U }), fill = W.fillIx(s, { px: 100n * U }), r = W.by(k[0], [ask, ...W.fresh_(p, s), fill], k); no("R1a.keeper", r, 1025);
    const mine = W.payIx(6, s.pfl, s.kp.publicKey, s.tok, 2_500n * U); let landed = true; try { landed = W.by(W.payer, [ask, mine, ...W.fresh_(p, s), fill], [s.kp]).ok; } catch { landed = false; } check("R1a.he-cannot-send-it-himself", !landed, "without the price keys' signatures over HIS transaction"); W.wait(11);
    W.must(mine, [s.kp]); no("R1a.nor-later-with-old-prices", W.by(k[0], [ask, ...W.fresh_(p, s), { ...fill } as any], k), 1046, "after 11 slots"); void m0; check("R1a.pool", W.money(p.lp) === l0);
  }
  { // R1b: another market's price for the margin
    const { W, p } = start(), q = W.pyth(20_000n * U, {}, {}, U), s = W.sit(p, 12n * U), ix = W.fillIx(s, { px: 100n * U }); ix.keys[3] = { ...ix.keys[3], pubkey: W.at(q).market }; no("R1b.other-market", W.by(W.pushers[0], [W.signed(s, { buys: true, qty: 100n * U }), ...W.fresh_(p, s), ix], W.pushers.slice(0, 2)), 1021); no("R1b.no-money", W.fast(s, { buys: true, qty: 100n * U }, { px: 100n * U }), 108);
  }
  { // R2: the filler waits while the mark runs past the worst price
    const { W, p } = start({ terms: { maxMoveBps: 40n } }), s = W.sit(p, 20_000n * U), made = W.slot, seen = W.slot, ask = W.signed(s, { buys: true, qty: 50n * U, worst: D(100.5), last: W.slot + 1000n }); for (let i = 0; i < 4; i++) W.step(p, 105n * U); no("R2.never-past-the-worst-price", W.by(W.pushers[0], [ask, ...W.fresh_(p, s), W.fillIx(s, { px: 100n * U, seen })], W.pushers.slice(0, 2)), 1050, `mark ${f(W.markOf(p))}`);
    no("R2.nor-with-new-prices", W.by(W.pushers[0], [ask, ...W.fresh_(p, s), W.fillIx(s, { px: W.markOf(p) })], W.pushers.slice(0, 2)), E.worstPrice); void made;
  }
  { // R3: liquidated while he waits to get out: nothing owed, the rest is his
    const { W, p } = start({ open: true, terms: { maxMoveBps: 40n } }), s = W.sit(p, 1_050n * U); ok("R3.long", W.fast(s, { buys: true, qty: 30n * U }, { px: 100n * U })); walk(W, p, D(65.4)); ok("R3.asks", W.ask(s)); const t = W.ts, liq = W.owner(20_000n * U);
    ok("R3.taken-over", W.coreTake(p, s.pfl, liq, 30n * U)); W.wait(30); ok("R3.wish-ends", W.settleAsk(s, W.pythAt(p, D(65.4), t + 12n))); const left = W.money(s.pfl); check("R3.free-again", !W.seatOf(s).asked); if (left > 0n) ok("R3.takes-the-rest", W.takeOut(s, core.parsePortfolio(W.data(s.pfl)).capital)); console.log(`R3: ${f(left)} left and out`);
  }
  { // R4: below the initial margin, nobody fills in time: he asks again and gets out
    const { W, p } = start(), s = W.sit(p, 1_050n * U); ok("R4.long", W.fast(s, { buys: true, qty: 30n * U }, { px: 100n * U })); walk(W, p, 71n * U); const m = W.money(s.pfl); ok("R4.asks", W.ask(s)); W.wait(53); ok("R4.drops", W.drop(s)); check("R4.free", W.money(s.pfl) === m); ok("R4.asks-again", W.ask(s)); const t = W.ts; W.wait(30); ok("R4.crank", W.send((W as any).priceIxs(p.l))); ok("R4.out", W.settleAsk(s, W.pythAt(p, 71n * U, t + 12n))); check("R4.flat", W.size(p, s) === 0n);
    const s2 = W.sit(p, 1_050n * U); W.fast(s2, { buys: true, qty: 5n * U }, { px: 71n * U }); ok("R4.fast-close-too", W.exit(s2, D(70.9)));
  }
  { // R5: two orders for the last room
    const { W, p } = start(), z = W.sit(p, 50_000n * U); for (let i = 0; i < 8; i++) ok(`R5.fill-${i}`, W.fast(z, { buys: true, qty: 20n * U }, { px: 100n * U })); const a = W.sit(p, 20_000n * U), b = W.sit(p, 20_000n * U), m = W.money(b.pfl); ok("R5.first", W.fast(a, { buys: true, qty: 20n * U }, { px: 100n * U })); no("R5.second", W.fast(b, { buys: true, qty: 20n * U }, { px: 100n * U }), 1024); check("R5.second-pays-nothing", W.money(b.pfl) === m && W.used(b) === 0n); ok("R5.second-goes-on", W.fast(b, { buys: false, qty: U }, { px: 100n * U })); ok("R5.withdraws", W.takeOut(b, U));
  }
  { // R6: a position in two markets, and money out while holding
    const { W, p } = start(), q = W.pyth(), kp = Keypair.generate(), a = W.sit(p, 5_000n * U, 0n, kp), b = W.sit(q, 5_000n * U, 0n, kp); ok("R6.first", W.fast(a, { buys: true, qty: 10n * U }, { px: 100n * U })); ok("R6.second", W.fast(b, { buys: true, qty: 10n * U }, { px: 100n * U })); ok("R6.withdraw-while-holding", W.takeOut(a, 100n * U)); no("R6.not-the-margin", W.takeOut(a, 4_800n * U), 107);
    ok("R6.asks-in-one", W.ask(a)); ok("R6.the-other-is-free", W.exit(b, 100n * U));
  }
  { // R7: the guardian halts
    const { W, p } = start(), s = W.sit(p, 5_000n * U); ok("R7.long", W.fast(s, { buys: true, qty: 10n * U }, { px: 100n * U })); W.must(fr.setHalt(W.relay, { cfg: p.l.oracleCfg.publicKey, guardian: W.owner_.publicKey, halt: true }), [W.owner_]); no("R7.no-opening", W.fast(s, { buys: true, qty: U }, { px: 100n * U }), 1034); ok("R7.closing", W.exit(s, 100n * U));
  }
  { // R8: the crowd fee is the one of Trade
    const cost = (orders: boolean) => { const W = new OrderWorld({ open: !orders }), p = W.pyth(20_000n * U, {}, {}, 100n * U, !orders); const big = orders ? W.sit(p, 50_000n * U) : W.owner(50_000n * U), t = orders ? W.sit(p, 5_000n * U) : W.owner(5_000n * U), P = W.at(p);
      const go = (o: any, q: bigint) => { const r = orders ? W.fast(o, { buys: true, qty: q }, { px: 100n * U }) : W.send([rc.feedCheck(W.rc, { cfg: p.rcfg, market: P.market, relayCfg: p.l.oracleCfg.publicKey, feed: p.src.key }), rc.trade(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, market: P.market, marketId: p.id, lpPortfolio: p.lp, rcPda: p.rcPda, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, takerBuys: true, qty: q, limitPx: rc.NO_LIMIT, held: W.held(o.pfl) } as any)], [o.kp]); if (!r.ok) throw new Error(`${orders} ${r.code}`); };
      for (let i = 0; i < 6; i++) go(big, 20n * U); W.settle(); const m = W.money(t.pfl); go(t, 10n * U); W.settle(); return m - W.money(t.pfl); };
    const x = cost(true), y = cost(false); check("R8.same-fee", x === y && x > D(5), `${f(x)} and ${f(y)}`);
  }
  { // R9: reduce-only on the wrong side, or with no position
    const { W, p } = start(), s = W.sit(p, 5_000n * U); no("R9.flat", W.fast(s, { buys: true, qty: U, ro: true }, { px: 100n * U }), 1023); ok("R9.long", W.fast(s, { buys: true, qty: 10n * U }, { px: 100n * U })); no("R9.wrong-side", W.fast(s, { buys: true, qty: U, ro: true }, { px: 100n * U }), 1023); check("R9.nothing-owed", W.used(s) === 1n);
  }
  { // R10: tiny orders: the sender decides, nothing is on chain that somebody must work off
    const { W, p } = start(), s = W.sit(p, 5_000n * U), r = W.fast(s, { buys: true, qty: 1n }, { px: 100n * U }); console.log(`R10: one atom ${r.ok ? "lands" : `refused ${r.code}`}; the servers have a smallest order`); check("R10.no-order-waits-on-chain", !W.seatOf(s).asked);
  }
  { // R11: at the edge of Core's band the mark moves on: the wish ends free of charge
    const { W, p } = start({ terms: { maxMoveBps: 40n } }), a = W.sit(p, 20_000n * U), b = W.sit(p, 20_000n * U); ok("R11.long", W.fast(a, { buys: true, qty: 50n * U }, { px: 100n * U })); ok("R11.short", W.fast(b, { buys: false, qty: 50n * U }, { px: 100n * U })); ok("R11.asks", W.ask(a)); const t = W.ts; W.wait(28); W.step(p, 105n * U, 5); W.settle(); const m = W.money(a.pfl); ok("R11.ends", W.settleAsk(a, W.pythAt(p, D(95.1), t + 12n))); check("R11.free", !W.seatOf(a).asked && W.money(a.pfl) === m && W.size(p, a) === 50n * U); no("R11.fast-lane-says-so", W.exit(a, D(95.1)), 130); ok("R11.fast-lane-inside-the-band", W.exit(a, D(95.6)));
  }
});
// ---- the signed limit on open interest ----
section("cap", () => {
  const { W, p } = start({ user: true }), s = W.sit(p, 50_000n * U), cap = 2_000n * U; ok("CAP.inside", W.fast(s, { buys: true, qty: 10n * U }, { px: 100n * U, cap })); no("CAP.outside", W.fast(s, { buys: true, qty: 10n * U }, { px: 100n * U, cap }), E.full); W.settle(); const m = W.money(s.pfl); ok("CAP.near", W.fast(s, { buys: true, qty: 8n * U }, { px: 100n * U, cap })); W.settle(); const paid = m - W.money(s.pfl);
  const w = start({ user: true }), t = w.W.sit(w.p, 50_000n * U); ok("CAP.wide-1", w.W.fast(t, { buys: true, qty: 10n * U }, { px: 100n * U })); w.W.settle(); const m2 = w.W.money(t.pfl); ok("CAP.wide-2", w.W.fast(t, { buys: true, qty: 8n * U }, { px: 100n * U })); w.W.settle(); const wide = m2 - w.W.money(t.pfl); check("CAP.dearer-near-the-limit", paid > wide, `${f(paid)} near the limit, ${f(wide)} far from it`);
  { const w = new OrderWorld(), p = w.user(20_000n * U, {}, {}, 10_000n), t = w.sit(p, 5_000n * U), qty = 2_000n * U; ok("CAP.tiny-price", w.fast(t, { buys: true, qty }, { px: 10_000n })); check("CAP.tiny-price-size", w.size(p, t) === qty); ok("CAP.tiny-price-out", w.exit(t, 10_000n)); } // one cent, the lowest first price that the relay takes
  ok("CAP.a-close-needs-no-room", W.fast(s, { buys: false, qty: MAX, ro: true }, { px: 100n * U, cap: 0n }));
});
// ---- somebody moves the token's own price: what the pool of a user's market can lose ----
section("push", () => {
  const pc = (a: bigint, b: bigint) => (Number(a) / Number(b)) * 100;
  /** buy as much as the pool takes, a little less if it is too much */
  const most = (W: OrderWorld, p: GPool, s: Seat, buys: boolean, px: bigint) => { let q = (W.book(p).room * U * 98n) / 100n / px, r = W.fast(s, { buys, qty: q }, { px }); for (let i = 0; i < 25 && !r.ok && q > U / 100n; i++) { q = (q * 9n) / 10n; r = W.fast(s, { buys, qty: q }, { px }); } return r; };
  { const W = new OrderWorld(), p = W.user(50_000n * U), s = W.sit(p, 5_000n * U); ok("PUSH.first-fill-of-a-fresh-pool", W.fast(s, { buys: true, qty: U }, { px: 100n * U })); } // nothing lost yet: forgetting takes nothing below 0
  { // the size of a side: a fifth of the pool
    const { W, p } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U), room = W.book(p).room; check("PUSH.a-fifth-of-the-pool", room >= 9_990n * U && room <= 10_001n * U, f(room));
    const e = W.fast(s, { buys: true, qty: 101n * U }, { px: 100n * U }); no("PUSH.not-more", e, 1024);
    ok("PUSH.up-to-it", W.fast(s, { buys: true, qty: 98n * U }, { px: 100n * U })); no("PUSH.other-user-neither", W.fast(W.sit(p, 50_000n * U), { buys: true, qty: 3n * U }, { px: 100n * U }), 1024); ok("PUSH.other-side-has-its-own", W.fast(W.sit(p, 50_000n * U), { buys: false, qty: 90n * U }, { px: 100n * U }));
    { const w = start({ user: true, money: 50_000n * U, dials: { lambdaBps: 40_000n } }); no("PUSH.whatever-the-creator-sets", w.W.fast(w.W.sit(w.p, 100_000n * U), { buys: true, qty: 101n * U }, { px: 100n * U }), 1024); }
    check("PUSH.no-report-key", rc.parseRiskCfg(W.data(p.rcfg)).riskKey.equals(PublicKey.default));
  }
  for (const move of [10n, 25n, 50n]) for (const gap of [0, 9_000]) { // the council's rk-push.ts: up and down again, twelve times, two wallets; at once or with an hour between
    const { W, p } = start({ user: true, money: 50_000n * U }), a = W.sit(p, 100_000n * U), b = W.sit(p, 100_000n * U), hi = U * (100n + move), l0 = W.money(p.lp), t0 = W.slot, id = `PUSH.${move}.${gap ? "hours" : "at-once"}`; let fills = 0, shut = true, low = l0;
    for (let c = 0; c < 12; c++) {
      if (most(W, p, a, true, 100n * U).ok) fills++; walk(W, p, hi); if (W.size(p, a)) shut = W.exit(a, hi).ok && shut;
      if (most(W, p, b, false, hi).ok) fills++; walk(W, p, 100n * U); if (W.size(p, b)) shut = W.exit(b, 100n * U).ok && shut; const m = W.money(p.lp); if (m < low) low = m; if (gap) { W.wait(gap); walk(W, p, 100n * U); }
    }
    const days = Number(W.slot - t0) / 216_000, lost = 100 - pc(low, l0); check(`${id}.the-pool-keeps-its-money`, lost <= 10 + 10 * days, `lost ${lost.toFixed(2)} % at most in ${(days * 24).toFixed(1)} h, ${fills} fills`); check(`${id}.closes-always`, shut); check(`${id}.money`, W.conserved());
  }
  { // money paid into the pool does not hide a loss
    const { W, p } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U); most(W, p, s, true, 100n * U); walk(W, p, 140n * U); ok("PUSH.gain-taken", W.exit(s, 140n * U)); W.settle(); const b0 = W.book(p); check("PUSH.loss-is-booked", b0.loss > 3_700n * U && b0.loss < 4_100n * U, f(b0.loss)); check("PUSH.room-falls", b0.room < 2_000n * U, f(b0.room));
    W.must(W.payIx(6, p.lp, W.pushers[0].publicKey, W.token(W.pushers[0].publicKey, 4_000n * U), 4_000n * U), [W.pushers[0]]); const b1 = W.book(p); check("PUSH.a-payment-hides-nothing", b1.loss >= b0.loss - U && b1.room - b0.room <= 801n * U, `${f(b0.room)} -> ${f(b1.room)}`);
    no("PUSH.full", W.fast(s, { buys: true, qty: 25n * U }, { px: 140n * U }), 1024); W.wait(216_000); W.step(p, 140n * U); check("PUSH.a-day-later", W.book(p).loss === 0n); ok("PUSH.opens-again", W.fast(s, { buys: true, qty: 25n * U }, { px: 140n * U }));
  }
  { // a pump of many times: the winners are closed at the market's price
    const { W, p } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U), x = W.sit(p, 100_000n * U), l0 = W.money(p.lp); most(W, p, s, true, 100n * U); ok("PUMP.a-small-short", W.fast(x, { buys: false, qty: 10n * U }, { px: 100n * U }));
    walk(W, p, 180n * U); no("PUMP.not-yet", W.closeWinner(s), E.calm); let px = 180n * U, n = 0; while (!W.book(p).closeWinners && n++ < 60) { px += 5n * U; walk(W, p, px); } check("PUMP.a-fifth-is-lost", W.book(p).loss * 5n >= W.money(p.lp) && px > 180n * U && px <= 200n * U, `at ${f(px)}`);
    no("PUMP.not-the-loser", W.closeWinner(x), E.calm); no("PUMP.anothers-portfolio", W.send([...W.fresh_(p, s), ord.closeWinner(W.at(p), { seat: x.seat, portfolio: s.pfl })]), E.badSeat); const early = W.signed(s, { buys: true, qty: U }); ok("PUMP.anybody-asks", W.closeWinner(s)); no("PUMP.not-twice", W.closeWinner(s), E.busy); void early;
    const m0 = W.money(s.pfl); for (let i = 0; i < 9; i++) W.step(p, px); const c = W.settleAsk(s); ok("PUMP.closed", c); check("PUMP.all-that-the-pool-owed", W.size(p, { pfl: p.lp }) === 0n && W.size(p, s) === 10n * U, `his ${f(W.size(p, s))}`); W.settle(); check("PUMP.keeps-the-gain", W.money(s.pfl) >= m0 && W.money(s.pfl) - 100_000n * U > 8_000n * U, `won ${f(W.money(s.pfl) - 100_000n * U)}`);
    const low = 100 - pc(W.money(p.lp), l0); check("PUMP.the-pool-lives", low < 19, `lost ${low.toFixed(1)} %`); no("PUMP.shut-for-openings", W.fast(s, { buys: true, qty: U }, { px }), 1024); walk(W, p, px * 3n); W.settle(); check("PUMP.the-rest-costs-nothing", W.money(p.lp) >= l0 - (l0 * 19n) / 100n, f(W.money(p.lp))); check("PUMP.money", W.conserved());
  }
  { // nobody settles in time: it can be asked for again, and the owner can always trade when no wish is open
    const { W, p } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U); most(W, p, s, true, 100n * U); walk(W, p, 400n * U); ok("LATE.asked", W.closeWinner(s)); W.wait(140); for (let i = 0; i < 5; i++) W.step(p, 400n * U); no("LATE.still-live-in-its-last-slot", W.closeWinner(s), E.busy); W.step(p, 400n * U); no("LATE.too-late", W.settleAsk(s), E.notYet); ok("LATE.again", W.closeWinner(s)); for (let i = 0; i < 9; i++) W.step(p, 400n * U); ok("LATE.closed", W.settleAsk(s));
  }
  { // a rug: the price goes to a hundredth, the pool holds the other side of a full short
    const { W, p } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U), l0 = W.money(p.lp); most(W, p, s, false, 100n * U); walk(W, p, U); no("RUG.a-flat-seat-is-left", W.closeWinner(W.sit(p, 100n * U)), E.calm); ok("RUG.out", W.exit(s, U)); W.settle(); const lost = 100 - pc(W.money(p.lp), l0); check("RUG.a-fifth-at-most", lost < 20, `lost ${lost.toFixed(1)} %`); check("RUG.money", W.conserved());
  }
  { // what the book writes: the forgetting, a gain that pays back, one look a slot
    const { W, p, z } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U), at = (o: number) => W.data(p.rcfg).readBigUInt64LE(o), loss = () => at(392), fade = (eq: bigint) => { const dt = W.slot - at(408); return ((eq / 10n) * dt) / 216_000n; };
    most(W, p, s, true, 100n * U); walk(W, p, 140n * U); W.exit(s, 140n * U); W.wait(108_000); walk(W, p, 140n * U); W.step(p, 140n * U);
    let was = loss(), f0 = fade(W.money(p.lp)); ok("PUSH.later-fill", W.fast(s, { buys: true, qty: 10_000_001n }, { px: 140n * U })); check("PUSH.half-a-day-fades-half-a-tenth", loss() === was - f0 && f0 > 2_000n * U, `${f(was)} -> ${f(loss())}, fade ${f(f0)}`);
    was = loss(); W.fast(s, { buys: true, qty: U }, { px: 140n * U }); check("PUSH.the-same-time-fades-once", loss() === was, `${f(was)} -> ${f(loss())}`);
    walk(W, p, 120_000_001n); was = loss(); f0 = fade(W.money(p.lp)); ok("PUSH.gain-closed", W.exit(s, 120_000_001n)); check("PUSH.a-gain-pays-back", was - loss() >= 200n * U && loss() > 0n, `${f(was)} -> ${f(loss())}`);
    walk(W, p, 140n * U); W.exit(z[0], 140n * U); walk(W, p, 250n * U); ok("PUSH.big-again", W.exit(z[1], 250n * U));
  }
  { // exact amounts: a loss is rounded up, a gain down; a larger gain leaves nothing
    const { W, p } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U), at = (o: number) => W.data(p.rcfg).readBigUInt64LE(o), buy = (px: bigint) => W.fast(s, { buys: true, qty: 10_000_001n }, { px }), fade = (eq: bigint) => ((eq / 10n) * (W.slot - at(408))) / 216_000n;
    ok("PUSH.exact-long", buy(100n * U)); walk(W, p, 110_000_001n); ok("PUSH.exact-out", W.exit(s, 110_000_001n)); check("PUSH.a-loss-is-rounded-up", at(392) === 100_000_021n, `${at(392)}`);
    ok("PUSH.exact-long-2", buy(110_000_001n)); walk(W, p, 105n * U); const was = at(392), f0 = fade(W.money(p.lp)); ok("PUSH.exact-out-2", W.exit(s, 105n * U)); check("PUSH.a-gain-is-rounded-down", at(392) === was - f0 - 50_000_015n, `${was} -> ${at(392)}, fade ${f0}`);
    ok("PUSH.exact-long-3", buy(105n * U)); walk(W, p, 90n * U); ok("PUSH.exact-out-3", W.exit(s, 90n * U)); check("PUSH.no-gain-counts-ahead", at(392) === 0n, `${at(392)}`);
  }
  { // it forgets for all the time since the last look
    const { W, p, z } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U), at = (o: number) => W.data(p.rcfg).readBigUInt64LE(o);
    most(W, p, s, true, 100n * U); walk(W, p, 200n * U); W.exit(s, 200n * U); W.wait(324_000); for (let i = 0; i < 3; i++) W.step(p, 200n * U); W.settle(); const was = at(392), eq = W.money(p.lp), dt = W.slot - at(408), gone = ((eq / 10n) * dt) / 216_000n; ok("PUSH.a-look-after-a-day-and-a-half", W.exit(z[0], 200n * U)); check("PUSH.forgets-for-all-the-time", dt > 324_000n && at(392) === was - gone && at(392) > 0n, `${f(was)} -> ${f(at(392))} of ${f(eq)}`);
  }
  { // AL-58: a pump took more than a fifth and nobody holds anything any more, so nobody can leave a look. The market opens again as soon as less than a tenth is left of the loss
    const { W, p, z } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U), o = W.sit(p, 5_000n * U), px = 400n * U, open = () => W.fast(o, { buys: true, qty: U / 100n }, { px }), on = (n: bigint) => { W.wait(Number(n)); W.step(p, px); };
    most(W, p, s, true, 100n * U); walk(W, p, px); for (const k of [s, ...z]) ok("SHUT-UP.out", W.exit(k, px)); W.settle(); const at0 = W.slot, b = W.book(p), eq = W.money(p.lp), day = (b.loss * 100n) / eq; check("SHUT-UP.lost-more-than-a-fifth", b.loss > eq / 5n && W.size(p, { pfl: p.lp }) === 0n, `${f(b.loss)} of ${f(eq)}`); no("SHUT-UP.at-once", open(), 1024);
    const opens = at0 + (216_000n * (b.loss - eq / 10n)) / (eq / 10n); on(216_000n); no("SHUT-UP.a-day-later", open(), 1024); on(opens - W.slot - 600n); no("SHUT-UP.just-before", open(), 1024); check("SHUT-UP.the-client-says-so", W.book(p).room === 0n); on(2_600n); check("SHUT-UP.room-again", W.book(p).room > 0n, f(W.book(p).room)); ok("SHUT-UP.opens-again", open(), `after ${(Number(W.slot - at0) / 216_000).toFixed(2)} days, a loss of ${day} %`);
  }
  { // a year and more in one look: no overflow, nothing left of the loss
    const { W, p, z } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U); most(W, p, s, true, 100n * U); walk(W, p, 200n * U); W.exit(s, 200n * U); W.wait(200_000_000); W.step(p, 200n * U); W.settle(); ok("PUSH.a-look-after-years", W.exit(z[0], 200n * U)); check("PUSH.years-forget-all", W.book(p).loss === 0n, f(W.book(p).loss));
  }
  { // the creator's lower lambda counts, the fee rises near the book's limit
    const low = start({ user: true, money: 50_000n * U, dials: { lambdaBps: 5_000n } }); no("PUSH.a-lower-lambda-counts", low.W.fast(low.W.sit(low.p, 100_000n * U), { buys: true, qty: 60n * U }, { px: 100n * U }), 1024);
    const paid = (first: bigint) => { const { W, p } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 100_000n * U); W.fast(s, { buys: true, qty: first }, { px: 100n * U }); W.settle(); const m = W.money(s.pfl); ok(`PUSH.eight-after-${first / U}`, W.fast(s, { buys: true, qty: 8n * U }, { px: 100n * U })); W.settle(); return m - W.money(s.pfl); };
    const near = paid(90n * U), far = paid(10n * U); check("PUSH.dearer-near-the-books-limit", near > far + D(4), `${f(near)} near, ${f(far)} far`);
  }
  { // a pool of the older program on a user's market has no book
    const W = new OrderWorld({ open: true }); W.oldPools = true; const p = W.user(50_000n * U); W.oldPools = false; ok("PUSH.old-pool-has-no-book", W.open(p as any, W.owner(100_000n * U), true, 200n * U));
  }
  { // the edges of CloseWinner, on a book written by hand
    const { W, p, z } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 5_000n * U), book = (loss: bigint) => W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(loss, 392); b.writeBigUInt64LE(W.markOf(p), 400); b.writeBigUInt64LE(W.slot, 408); });
    book(W.money(p.lp)); no("PUMP.a-flat-pool-closes-nobody", W.closeWinner(z[0]), E.calm); book(0n);
    ok("PUMP.long", W.fast(s, { buys: true, qty: 10n * U }, { px: 100n * U })); W.settle(); ok("LATE.own-wish", W.ask(s)); W.wait(53); ok("LATE.own-wish-dropped", W.drop(s));
    const fifth = W.money(p.lp) / 5n; book(fifth); no("PUMP.exactly-a-fifth", W.closeWinner(s), E.calm); book(fifth + 1n); ok("LATE.after-a-dropped-wish", W.closeWinner(s));
  }
  { // a pool on a public feed has no book: nobody moves the price of a large coin for its sake
    const { W, p } = start({ money: 50_000n * U }), s = W.sit(p, 100_000n * U); ok("PUSH.pyth-no-book", W.fast(s, { buys: true, qty: 200n * U }, { px: 100n * U })); walk(W, p, 104n * U); W.patch(p.rcfg, (b: Buffer) => b.writeBigUInt64LE(1n << 62n, 392)); // a word of the risk report, not a loss
    no("PUSH.pyth-nobody-is-closed", W.closeWinner(s), E.calm); check("PUSH.pyth-report-key", !rc.parseRiskCfg(W.data(p.rcfg)).riskKey.equals(PublicKey.default));
  }
});
// ---- the pool closes a winner (op 21): nothing that its owner does keeps the position open ----
section("force", () => {
  const PLENTY = 100_000n * U, book = (W: OrderWorld, p: GPool, loss: bigint) => W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(loss, 392); b.writeBigUInt64LE(W.markOf(p), 400); b.writeBigUInt64LE(W.slot, 408); });
  const hot = (qty = 40n * U) => { const x = start({ user: true, money: 50_000n * U }), s = x.W.sit(x.p, PLENTY); ok("FORCE.long", x.W.fast(s, { buys: true, qty }, { px: 100n * U })); x.W.settle(); book(x.W, x.p, x.W.money(x.p.lp)); return { ...x, s }; }, posts = (W: OrderWorld, p: GPool, slots: number, px = 100n * U) => { for (let i = 0; i < slots; i += 10) W.step(p, px, Math.min(10, slots - i)); };
  { // he cannot drop it while it can be filled, nor ask for another one, nor trade
    const { W, p, s } = hot(), early = W.signed(s, { buys: true, qty: U, last: W.slot + 1000n }); ok("FORCE.asked", W.closeWinner(s)); const t0 = W.slot, k = W.seatOf(s); check("FORCE.it-says-so", k.asked && k.forced); no("FORCE.no-drop", W.drop(s), E.notYet); ok("FORCE.he-may-ask-beside-it", W.ask(s, { worst: 90n * U })); no("FORCE.one-wish-at-a-time", W.ask(s, { qty: 5n * U }), E.busy); ok("FORCE.his-money-is-his", W.takeOut(s, U)); no("FORCE.no-drop-of-the-wish-at-once", W.drop(s), E.notYet); no("FORCE.no-order", W.fast(s, { buys: true, qty: U }, { px: 100n * U }), E.busy); no("FORCE.no-order-from-before", W.by(W.pushers[0], [early, ...W.fresh_(p, s), W.fillIx(s, { px: 100n * U })], W.pushers.slice(0, 2)), E.busy); no("FORCE.not-asked-anew", W.closeWinner(s), E.busy); no("FORCE.no-leaving", W.leave(s), 1042);
    W.clock(W.slot, W.ts + 60n); ok("FORCE.takes-his-wish-back", W.drop(s, s.kp)); check("FORCE.the-pools-close-stays", W.seatOf(s).forced && W.seatOf(s).askQty === 0n && W.seatOf(s).askSlot === t0); no("FORCE.no-drop-after-a-minute-of-clock", W.drop(s, s.kp), E.notYet); W.wait(Number(t0 + 150n - W.slot)); W.all(p.src.key, 100n * U); no("FORCE.no-drop-in-its-last-slot", W.drop(s), E.notYet); no("FORCE.nor-anew", W.closeWinner(s), E.busy); const now = W.slot, ts = W.ts; W.wait(1); ok("FORCE.drop-when-it-is-over", W.drop(s)); check("FORCE.free", !W.seatOf(s).asked && !W.seatOf(s).forced); void now; void ts; W.step(p, 100n * U); book(W, p, 0n); ok("FORCE.trades-again", W.fast(s, { buys: true, qty: U }, { px: 100n * U }));
    book(W, p, W.money(p.lp)); ok("FORCE.and-is-asked-again", W.closeWinner(s)); posts(W, p, 20); ok("FORCE.filled", W.settleAsk(s)); check("FORCE.flat", W.size(p, s) === 0n && !W.seatOf(s).asked); }
  { // in its last slot it is still filled
    const { W, p, s } = hot(); ok("FORCE.last.asked", W.closeWinner(s)); posts(W, p, 150); ok("FORCE.last.filled", W.settleAsk(s)); check("FORCE.last.flat", W.size(p, s) === 0n); }
  { // AL-56: no price comes, and somebody marks him anew as soon as it is possible. He gets out himself, by an order to close, and is free at once
    const { W, p, s } = hot(), sell = (qty: bigint, ro = true) => W.fast(s, { buys: false, qty, ro }, { px: 100n * U }), pause = () => W.must(PF.setPause(W.pf, { signer: W.pfAdmin.publicKey, feeds: [p.src.key], on: true }), [W.pfAdmin]); ok("OWN.marked", W.closeWinner(s)); pause(); let again = 0;
    for (let i = 0; i < 4; i++) { W.wait(151); W.send(W.priceIxs(p.l)); if (W.closeWinner(s).ok) again++; } check("OWN.marked-again-and-again", again >= 3 && W.seatOf(s).forced, `${again} times`); no("OWN.no-price-no-fill", W.settleAsk(s), 1052); no("OWN.nothing-but-a-close", W.fast(s, { buys: true, qty: U }, { px: 100n * U }), E.busy); no("OWN.a-sale-must-say-so", sell(U, false), E.busy);
    const k0 = W.seatOf(s); ok("OWN.closes-a-part", sell(10n * U)); const k1 = W.seatOf(s); check("OWN.a-part-does-not-end-it", W.size(p, s) === 30n * U && k1.forced && k1.askSlot === k0.askSlot); ok("OWN.and-money-comes-out", W.takeOut(s, U)); { const c = core.parsePortfolio(W.data(s.pfl)); no("OWN.but-the-margin-stays", W.takeOut(s, c.capital), null); } ok("OWN.closes-the-rest", sell(MAX)); check("OWN.free-at-once", W.size(p, s) === 0n && !W.seatOf(s).asked && W.recOf(p, s.pfl) === 0n); no("OWN.nobody-marks-a-flat-seat", W.closeWinner(s), E.calm); ok("OWN.takes-his-money", W.takeOut(s, core.parsePortfolio(W.data(s.pfl)).capital)); check("OWN.money", W.conserved()); }
  { // with prices: what he leaves is still closed by the pool
    const { W, p, s } = hot(); ok("OWN.asked", W.closeWinner(s)); ok("OWN.a-contract", W.fast(s, { buys: false, qty: U, ro: true }, { px: 100n * U })); posts(W, p, 20); ok("OWN.the-rest-is-filled", W.settleAsk(s)); check("OWN.all-out", W.size(p, s) === 0n && !W.seatOf(s).asked); }
  { // his own wish at a price that never comes is no shelter
    const { W, p, s } = hot(); ok("FORCE.own-wish", W.ask(s, { worst: 1_000_000n * U })); ok("FORCE.over-his-own-wish", W.closeWinner(s)); check("FORCE.at-any-price", W.seatOf(s).forced); no("FORCE.his-wish-is-gone", W.drop(s), E.notYet); posts(W, p, 20); ok("FORCE.own-wish-filled", W.settleAsk(s)); check("FORCE.own-wish-flat", W.size(p, s) === 0n);
    book(W, p, 0n); const x = W.sit(p, PLENTY); ok("FORCE.other-long", W.exit(x, 100n * U).ok ? W.ask(x) : W.fast(x, { buys: true, qty: 5n * U }, { px: 100n * U })); }
  { // at most what the pool holds of the other side: its position never turns round
    const { W, p, s } = hot(80n * U), y = W.sit(p, PLENTY); book(W, p, 0n); ok("FORCE.short-beside-him", W.fast(y, { buys: false, qty: 60n * U }, { px: 100n * U })); const pool = -W.size(p, { pfl: p.lp }); book(W, p, W.money(p.lp)); no("FORCE.not-the-same-side", W.closeWinner(y), E.calm); ok("FORCE.part.asked", W.closeWinner(s)); posts(W, p, 20); ok("FORCE.part.filled", W.settleAsk(s)); check("FORCE.part.as-far-as-the-pool", pool === 20n * U && W.size(p, s) === 60n * U && W.size(p, { pfl: p.lp }) === 0n, `pool ${f(pool)} -> ${f(W.size(p, { pfl: p.lp }))}, his ${f(W.size(p, s))}`);
    no("FORCE.flat-pool", W.closeWinner(s), E.calm); }
  { // the pool turned while he waited: the wish ends, nothing is traded
    const { W, p, s } = hot(20n * U); ok("FORCE.turned.asked", W.closeWinner(s)); book(W, p, 0n); ok("FORCE.turned.short", W.fast(W.sit(p, PLENTY), { buys: false, qty: 50n * U }, { px: 100n * U })); posts(W, p, 20); const m = W.money(s.pfl); ok("FORCE.turned.ends", W.settleAsk(s)); check("FORCE.turned.keeps", W.size(p, s) === 20n * U && !W.seatOf(s).asked && W.money(s.pfl) === m); }
  { // and only what the record says was opened here
    const { W, p, s } = hot(40n * U); W.setRec(p, s.pfl, 0n); no("FORCE.rec.none", W.closeWinner(s), E.calm); W.setRec(p, s.pfl, 15n * U); ok("FORCE.rec.asked", W.closeWinner(s)); posts(W, p, 20); ok("FORCE.rec.filled", W.settleAsk(s)); check("FORCE.rec.covered-part", W.size(p, s) === 25n * U && W.recOf(p, s.pfl) === 0n, `${f(W.size(p, s))}, record ${f(W.recOf(p, s.pfl))}`); }
  { // the pool's own position: worth more than half its money, without any loss so far. The client says the same as the chain at every price
    const { W, p } = start({ user: true, money: 30_000n * U }), a = W.sit(p, PLENTY), b = W.sit(p, PLENTY); ok("HALF.long", W.fast(a, { buys: true, qty: 40n * U }, { px: 100n * U })); ok("HALF.short", W.fast(b, { buys: false, qty: 40n * U }, { px: 100n * U })); walk(W, p, 500n * U); ok("HALF.the-loser-leaves", W.exit(b, 500n * U)); W.settle(); const v = W.book(p); check("HALF.no-loss-in-the-book", v.loss < W.money(p.lp) / 5n && v.closeWinners, `loss ${f(v.loss)}, pool ${f(W.money(p.lp))}, holds ${f(W.size(p, { pfl: p.lp }))}`);
    let n = 0, hits = 0; for (let px = 500n; px > 150n; px -= 25n) { walk(W, p, px * U); W.settle(); book(W, p, 0n); const says = W.book(p).closeWinners, r = W.closeWinner(a); if (r.ok) { hits++; W.patch(a.seat, (d: Buffer) => { d[6] = 0; }); } if (says !== r.ok) { check(`HALF.client-and-chain-${px}`, false, `client ${says}, chain ${r.ok ? "landed" : r.code}`); } n++; } check("HALF.client-and-chain", hits > 2 && hits < n, `${hits} of ${n}`);
    walk(W, p, 500n * U); W.settle(); const m = W.money(p.lp), pos = -W.size(p, { pfl: p.lp }); { const exact = (pos * W.markOf(p) + U - 1n) / U; void exact; } W.settle(); book(W, p, 0n); ok("HALF.asked", W.closeWinner(a)); posts(W, p, 20, 500n * U); ok("HALF.filled", W.settleAsk(a)); check("HALF.pool-is-flat", W.size(p, { pfl: p.lp }) === 0n && W.money(p.lp) > (m * 9n) / 10n); check("HALF.money", W.conserved()); }
  { // the price of a forced close: the worse of mark and source, but at most 10 % from the mark, for longs and shorts. The owner's own wish has no such end
    for (const [t, buys, push, want] of [["long-pushed-down", true, 40, 90], ["long-inside", true, 92, 92], ["short-pushed-up", false, 260, 110], ["short-inside", false, 107, 107], ["long-better", true, 130, 100]] as const) { const x = start({ user: true, money: 50_000n * U }), { W, p } = x, s = W.sit(p, 60_000n * U); ok(`GAP.${t}.open`, W.fast(s, { buys, qty: 40n * U }, { px: 100n * U })); W.settle(); book(W, p, W.money(p.lp));
      ok(`GAP.${t}.asked`, W.closeWinner(s)); W.wait(16); W.all(p.src.key, D(push)); const mark = W.markOf(p), r = W.settleAsk(s); ok(`GAP.${t}.filled`, r); const l = (r.logs as string[]).filter((y) => /^Program log: 0xab, /i.test(y)).map((y) => y.slice(13).split(", ").map((v) => BigInt(v)))[0]; check(`GAP.${t}.price`, l[1] === 2n && l[2] === (D(want) * mark) / (100n * U), `${l}, mark ${f(mark)}`); check(`GAP.${t}.flat`, W.size(p, s) === 0n && W.conserved()); }
    const { W, p } = start({ user: true, money: 50_000n * U }), s = W.sit(p, 60_000n * U); ok("GAP.own.open", W.fast(s, { buys: true, qty: 40n * U }, { px: 100n * U })); ok("GAP.own.asked", W.ask(s)); W.wait(16); W.all(p.src.key, 40n * U); const m = W.money(s.pfl); ok("GAP.own.filled", W.settleAsk(s)); W.settle(); check("GAP.own.at-the-source", m - W.money(s.pfl) > 2_399n * U, f(m - W.money(s.pfl))); }
});
// ---- the council's lock (rw-closed-1225-r1, N1): no order server answers, the pool closes winners, and somebody on the other side hands it a unit at a time. What the owner asked for goes whole ----
section("kept", () => {
  const PLENTY = 100_000n * U, ALL = (1n << 64n) - 1n, lp = (W: OrderWorld, p: GPool) => W.size(p, { pfl: p.lp }), stop = (W: OrderWorld, p: GPool) => W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(W.money(p.lp), 392); b.writeBigUInt64LE(W.markOf(p), 400); b.writeBigUInt64LE(W.slot, 408); }), calm = (W: OrderWorld, p: GPool) => W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(0n, 392); b.writeBigUInt64LE(W.markOf(p), 400); b.writeBigUInt64LE(W.slot, 408); });
  const posts = (W: OrderWorld, p: GPool, slots: number, px = 100n * U) => { for (let i = 0; i < slots; i += 10) W.step(p, px, Math.min(10, slots - i)); }, abs = (x: bigint) => (x < 0n ? -x : x);
  /** the winner `s` holds 40, the other side of it all but `crumb` is another seat's; the pool closes winners */
  const lock = (buys: boolean, crumb = 1n) => { const { W, p } = start({ user: true, money: 50_000n * U }), s = W.sit(p, PLENTY), y = W.sit(p, PLENTY); ok("KEPT.winner", W.fast(s, { buys, qty: 40n * U }, { px: 100n * U })); ok("KEPT.other-side", W.fast(y, { buys: !buys, qty: 40n * U - crumb }, { px: 100n * U })); W.settle(); stop(W, p); return { W, p, s, y }; };
  for (const buys of [true, false]) { const t = buys ? "long" : "short";
    { // an own wish for all: the pool's close keeps its size and its slot
      const { W, p, s } = lock(buys); ok(`KEPT.${t}.asks`, W.ask(s)); const a = W.seatOf(s); posts(W, p, 10); ok(`KEPT.${t}.marked`, W.closeWinner(s)); const k = W.seatOf(s); check(`KEPT.${t}.is-the-pools-and-keeps-size-and-slot`, k.forced && k.askQty === ALL && k.askSlot === a.askSlot && k.askTime === a.askTime && k.seq === a.seq); no(`KEPT.${t}.not-marked-anew`, W.closeWinner(s), E.busy); no(`KEPT.${t}.no-drop`, W.drop(s), E.notYet);
      W.step(p, 100n * U, 5); const r = W.settleAsk(s); ok(`KEPT.${t}.filled-as-soon-as-his-own`, r); check(`KEPT.${t}.all-of-it`, W.size(p, s) === 0n && !W.seatOf(s).asked && lp(W, p) === (buys ? 40n * U - 1n : 1n - 40n * U) && W.recOf(p, s.pfl) === 0n && W.conserved(), `${f(W.size(p, s))} left, pool ${lp(W, p)}`); if (buys) console.log(`a forced close with the owner's own wish: ${r.cu} CU`); }
    { // a part: that part, not less and not more
      const { W, p, s } = lock(buys); ok(`KEPT.${t}.asks-a-part`, W.ask(s, { qty: 10n * U })); ok(`KEPT.${t}.part.marked`, W.closeWinner(s)); posts(W, p, 20); ok(`KEPT.${t}.part.filled`, W.settleAsk(s)); check(`KEPT.${t}.part`, abs(W.size(p, s)) === 30n * U && !W.seatOf(s).asked); }
    { // the pool's own part is larger than what he asked for: that one counts
      const { W, p, s } = lock(buys, 25n * U); ok(`KEPT.${t}.asks-less`, W.ask(s, { qty: 10n * U })); ok(`KEPT.${t}.less.marked`, W.closeWinner(s)); posts(W, p, 20); ok(`KEPT.${t}.less.filled`, W.settleAsk(s)); check(`KEPT.${t}.pools-part-stands`, abs(W.size(p, s)) === 15n * U && lp(W, p) === 0n, f(W.size(p, s))); }
    { // marked before he could ask: he asks for all of it, once; the price has to be later than that
      const { W, p, s } = lock(buys); ok(`KEPT.${t}.first`, W.closeWinner(s)); check(`KEPT.${t}.first.nothing-of-his`, W.seatOf(s).askQty === 0n); posts(W, p, 20); const q = W.seatOf(s).seq, a0 = W.seatOf(s).askSlot; no(`KEPT.${t}.a-stranger-asks`, W.ask(s, { signer: Keypair.generate() }), E.notTrader); ok(`KEPT.${t}.asks-for-all`, W.ask(s)); const k = W.seatOf(s); check(`KEPT.${t}.asks-for-all.says`, k.forced && k.askQty === ALL && k.askSlot === a0 && k.ownSlot === W.slot && k.seq === q + 1n && k.askWorst === 0n);
      no(`KEPT.${t}.not-twice`, W.ask(s), E.busy); no(`KEPT.${t}.not-marked-instead`, W.closeWinner(s), E.busy); no(`KEPT.${t}.no-drop-of-it`, W.drop(s), E.notYet); ok(`KEPT.${t}.a-price-from-before-is-for-the-pools-part`, W.settleAsk(s)); no(`KEPT.${t}.not-for-his`, W.settleAsk(s), E.notYet); const o = W.seatOf(s); check(`KEPT.${t}.first.only-the-pools-part`, !o.forced && o.asked && o.askQty === ALL && o.askSlot === W.slot && abs(W.size(p, s)) === 40n * U - 1n && lp(W, p) === 0n); posts(W, p, 20); ok(`KEPT.${t}.first.filled`, W.settleAsk(s)); check(`KEPT.${t}.first.all-of-it`, W.size(p, s) === 0n && !W.seatOf(s).asked && W.conserved()); }
    { // the source is further from the mark than Core's band: the pool's part at the band's end, as ever; the rest would be a gift of the pool
      const { W, p, s } = lock(buys, 5n * U); ok(`KEPT.${t}.far.asks`, W.ask(s)); ok(`KEPT.${t}.far.marked`, W.closeWinner(s)); W.wait(16); W.all(p.src.key, buys ? 88n * U : 112n * U); ok(`KEPT.${t}.far.filled`, W.settleAsk(s)); check(`KEPT.${t}.far.the-pools-part-only`, abs(W.size(p, s)) === 35n * U && lp(W, p) === 0n, f(W.size(p, s))); { const k = W.seatOf(s), mark = W.markOf(p); check(`KEPT.${t}.far.the-rest-waits-for-that-price-or-better`, k.asked && !k.forced && k.askQty === ALL && k.askWorst === (buys ? mark - mark / 10n : mark + mark / 10n), f(k.askWorst)); }
      stop(W, p); W.wait(16); W.all(p.src.key, buys ? 91n * U : 109n * U); ok(`KEPT.${t}.near.filled`, W.settleAsk(s)); check(`KEPT.${t}.near.all`, W.size(p, s) === 0n); }
    { // the same with the pool's part, inside the band
      const { W, p, s } = lock(buys, 5n * U); ok(`KEPT.${t}.band.asks`, W.ask(s)); ok(`KEPT.${t}.band.marked`, W.closeWinner(s)); W.wait(16); W.all(p.src.key, buys ? 91n * U : 109n * U); const m = W.money(s.pfl); ok(`KEPT.${t}.band.filled`, W.settleAsk(s)); W.settle(); const cost = m - W.money(s.pfl); check(`KEPT.${t}.band.at-the-source`, W.size(p, s) === 0n && cost > 359n * U && cost < 361n * U, f(cost)); }
    { // how much the pool's money carries: never refused by Core, and not refused by us where Core takes it. Positions of 40 at 100 with 20 % margin, and Core's fee at the band's end
      const seen: string[] = []; let whole = 0, part = 0; for (const short of [-60n, -8n, -4n, -1n, 0n, 1n, 40n]) { const { W, p, s } = lock(buys), im = W.of(W.at(p).market, "imBps") as bigint, fee = W.of(W.at(p).market, "tradeFeeBps") as bigint, need = (40n * 100n * U * im) / 10_000n + (40n * 110n * U * fee) / 10_000n; ok(`KEPT.${t}.carries.asks`, W.ask(s)); ok(`KEPT.${t}.carries.marked`, W.closeWinner(s)); posts(W, p, 20); W.settle(); const cut = W.money(p.lp) - need - short * U; W.patch(p.lp, (d: Buffer) => d.writeBigUInt64LE(d.readBigUInt64LE(PflOff.capital) - cut, PflOff.capital));
        const r = W.settleAsk(s), left = abs(W.size(p, s)); if (!r.ok) check(`KEPT.${t}.carries.${short}.not-refused`, false, `${r.code}`); if (left === 0n) whole++; else part++; seen.push(`${short}: ${r.ok ? f(left) : r.code}`); if (short >= 1n) check(`KEPT.${t}.carries.${short}.whole`, left === 0n, f(left)); if (short <= -1n) check(`KEPT.${t}.carries.${short}.as-far-as-it-goes`, left >= (-short * U) / 20n && left <= (-short * U) / 20n + U / 20n && W.seatOf(s).asked && !W.seatOf(s).forced, f(left)); }
      check(`KEPT.${t}.carries`, whole + part === 7, seen.join(", ")); }
    { // what the pool gives back needs no margin: it holds 25 of the other side, so after his 40 it holds 15, and the money for 15 is enough
      const { W, p, s } = lock(buys, 25n * U); ok(`KEPT.${t}.gives-back.asks`, W.ask(s)); ok(`KEPT.${t}.gives-back.marked`, W.closeWinner(s)); posts(W, p, 20); W.settle(); const cut = W.money(p.lp) - 700n * U; W.patch(p.lp, (d: Buffer) => d.writeBigUInt64LE(d.readBigUInt64LE(PflOff.capital) - cut, PflOff.capital)); ok(`KEPT.${t}.gives-back.filled`, W.settleAsk(s)); check(`KEPT.${t}.gives-back.all-of-it`, W.size(p, s) === 0n && abs(lp(W, p)) === 15n * U, `${f(W.size(p, s))} left, pool ${f(lp(W, p))}`); }
    { // the pool has turned to his side while he waited: it takes his on top, if it can carry both
      for (const [n, money] of [["both", 50_000n], ["not-both", 900n]] as const) { const { W, p, s } = lock(buys, 5n * U); ok(`KEPT.${t}.turned.asks`, W.ask(s)); ok(`KEPT.${t}.turned.marked`, W.closeWinner(s)); calm(W, p); ok(`KEPT.${t}.turned.others`, W.fast(W.sit(p, PLENTY), { buys: !buys, qty: 25n * U }, { px: 100n * U })); W.settle(); const was = lp(W, p); posts(W, p, 20); W.settle(); const cut = W.money(p.lp) - money * U; if (cut > 0n) W.patch(p.lp, (d: Buffer) => d.writeBigUInt64LE(d.readBigUInt64LE(PflOff.capital) - cut, PflOff.capital)); const r = W.settleAsk(s);
          ok(`KEPT.${t}.turned.${n}.settled`, r); check(`KEPT.${t}.turned.${n}`, abs(was) === 20n * U && (n === "both" ? !W.seatOf(s).asked && W.size(p, s) === 0n && abs(lp(W, p)) === 60n * U : W.seatOf(s).asked && abs(lp(W, p)) * 20n <= 900n * U && abs(lp(W, p)) * 20n >= 890n * U && abs(lp(W, p)) + abs(W.size(p, s)) === 60n * U), `pool ${f(was)} -> ${f(lp(W, p))}, his ${f(W.size(p, s))}`); } }
  }
  for (const buys of [true, false]) { const t = `KEPT.worst.${buys ? "long" : "short"}`, at = (d: bigint) => 100n * U + (buys ? d : -d), left = (W: OrderWorld, p: GPool, s: Seat) => abs(W.size(p, s)), far = buys ? 1_000_000n * U : 1n;
    { // a worst price that the market holds: kept with its size, its price and its slot, and all of it goes
      const { W, p, s } = lock(buys); ok(`${t}.asks`, W.ask(s, { worst: at(-5n * U) })); const a = W.seatOf(s); posts(W, p, 10); ok(`${t}.marked`, W.closeWinner(s)); const k = W.seatOf(s); check(`${t}.kept`, k.forced && k.askQty === ALL && k.askWorst === at(-5n * U) && k.askSlot === a.askSlot && k.seq === a.seq); no(`${t}.no-drop`, W.drop(s), E.notYet);
      W.step(p, 100n * U, 5); ok(`${t}.filled`, W.settleAsk(s)); check(`${t}.all-of-it`, left(W, p, s) === 0n && !W.seatOf(s).asked && W.conserved()); }
    // to the unit; a part; and what the source says when it is worse than the mark
    for (const [n, qty, worst, src, want] of [["at-the-price", ALL, at(0n), 100n, 0n], ["one-past", ALL, at(1n), 100n, 35n], ["never", ALL, far, 100n, 35n], ["a-part", 10n * U, at(-5n * U), 100n, 30n], ["a-part-missed", 10n * U, far, 100n, 35n], ["less-than-ours", 2n * U, far, 100n, 35n], ["source-holds", ALL, at(-4n * U), buys ? 97n : 103n, 0n], ["source-missed", ALL, at(-2n * U), buys ? 97n : 103n, 35n]] as const) {
      const { W, p, s } = lock(buys, 5n * U); ok(`${t}.${n}.asks`, W.ask(s, { qty, worst })); ok(`${t}.${n}.marked`, W.closeWinner(s)); W.wait(16); W.all(p.src.key, src * U); const r = W.settleAsk(s); ok(`${t}.${n}.filled`, r); // the pool's five go in any case
      const missed = want === 35n && n !== "less-than-ours", k = W.seatOf(s); check(`${t}.${n}`, left(W, p, s) === want * U && k.asked === missed && !k.forced && W.conserved(), `${f(left(W, p, s))} left`);
      if (missed) { check(`${t}.${n}.his-wish-stands`, k.askWorst === worst && k.askQty === (qty === ALL ? ALL : qty - 5n * U)); ok(`${t}.${n}.ends-as-any-wish-does`, W.settleAsk(s)); check(`${t}.${n}.nothing-more`, left(W, p, s) === want * U && !W.seatOf(s).asked); } }
    { // the pool holds nothing of the other side any more and the price is missed: the wish ends, as an own one does
      const { W, p, s, y } = lock(buys, 5n * U); ok(`${t}.none.asks`, W.ask(s, { worst: far })); ok(`${t}.none.marked`, W.closeWinner(s)); calm(W, p); ok(`${t}.none.the-other-side-grows`, W.fast(y, { buys: !buys, qty: 5n * U }, { px: 100n * U })); posts(W, p, 20); ok(`${t}.none.the-pools-close-ends`, W.settleAsk(s)); check(`${t}.none.his-stands`, W.seatOf(s).asked && !W.seatOf(s).forced); ok(`${t}.none.settled`, W.settleAsk(s)); check(`${t}.none.ends`, left(W, p, s) === 40n * U && !W.seatOf(s).asked); }
    for (const [n, qty] of [["all", ALL], ["part", 10n * U]] as const) { // marked with a worst price: another wish only when this one is taken back, as on a free seat; the pool's close does not wait
      const { W, p, s } = lock(buys); ok(`${t}.${n}.change.asks`, W.ask(s, { qty, worst: far })); const a = W.seatOf(s); ok(`${t}.${n}.change.marked`, W.closeWinner(s)); no(`${t}.${n}.change.not-to-another-worst`, W.ask(s, { worst: at(0n) }), E.busy); no(`${t}.${n}.change.not-to-a-part`, W.ask(s, { qty: 20n * U }), E.busy); no(`${t}.${n}.change.nor-to-all`, W.ask(s), E.busy); no(`${t}.${n}.change.not-taken-back-at-once`, W.drop(s), E.notYet); posts(W, p, 20); W.clock(W.slot, a.askTime + 20n); no(`${t}.${n}.change.not-in-its-last-second`, W.drop(s), E.notYet); W.clock(W.slot, a.askTime + 21n); ok(`${t}.${n}.change.taken-back`, W.drop(s)); { const k = W.seatOf(s); check(`${t}.${n}.change.the-pools-close-stays`, k.forced && k.askQty === 0n && k.askWorst === 0n && k.askSlot === a.askSlot); } no(`${t}.${n}.change.nothing-more-to-take-back`, W.drop(s), E.notYet);
      ok(`${t}.${n}.change`, W.ask(s)); const k = W.seatOf(s); check(`${t}.${n}.change.says`, k.forced && k.askQty === ALL && k.askWorst === 0n && k.askSlot === a.askSlot && k.ownSlot === W.slot); posts(W, p, 20); ok(`${t}.${n}.change.filled`, W.settleAsk(s)); check(`${t}.${n}.change.flat`, left(W, p, s) === 0n && !W.seatOf(s).asked); }
    { // nobody fills it in its time: it is over, and marking the seat does not bring it back
      const { W, p, s } = lock(buys); ok(`${t}.lapsed.asks`, W.ask(s, { worst: at(-5n * U) })); W.wait(151); posts(W, p, 10); stop(W, p); ok(`${t}.lapsed.marked`, W.closeWinner(s)); const k = W.seatOf(s); check(`${t}.lapsed.is-over`, k.forced && k.askQty === 0n && k.askWorst === 0n && k.askSlot === W.slot && k.ownSlot === W.slot); posts(W, p, 20); ok(`${t}.lapsed.filled`, W.settleAsk(s)); check(`${t}.lapsed.the-pools-part-only`, left(W, p, s) === 40n * U - 1n && !W.seatOf(s).asked); }
    { // dropped: nothing of it is left for a later close by the pool, no worst price either
      const { W, p, s } = lock(buys, 5n * U); ok(`${t}.dropped.asks`, W.ask(s, { worst: far })); W.clock(W.slot, W.ts + 21n); ok(`${t}.dropped.drops`, W.drop(s)); ok(`${t}.dropped.marked`, W.closeWinner(s)); check(`${t}.dropped.is-over`, W.seatOf(s).askQty === 0n && W.seatOf(s).askWorst === 0n); posts(W, p, 20); ok(`${t}.dropped.filled`, W.settleAsk(s)); check(`${t}.dropped.the-pools-part`, left(W, p, s) === 35n * U); }
  }
  { // how long an own wish counts: to the last slot in which it can be filled; after that it does not come back
    for (const [n, late, same] of [["last-slot", 150, true], ["one-later", 151, false]] as const) { const { W, p, s } = lock(true); ok(`KEPT.${n}.asks`, W.ask(s, { qty: 10n * U })); const a = W.seatOf(s); posts(W, p, late); stop(W, p); ok(`KEPT.${n}.marked`, W.closeWinner(s)); const k = W.seatOf(s); check(`KEPT.${n}`, k.forced && k.askQty === (same ? 10n * U : 0n) && k.askSlot === (same ? a.askSlot : W.slot), `${W.slot - a.askSlot} slots`); if (same) ok(`KEPT.${n}.filled`, W.settleAsk(s)); else { no(`KEPT.${n}.waits`, W.settleAsk(s), E.notYet); posts(W, p, 20); ok(`KEPT.${n}.filled`, W.settleAsk(s)); } check(`KEPT.${n}.his-part`, W.size(p, s) === (same ? 30n * U : 40n * U - 1n)); } }
  { // he asked 100 slots after the pool; the pool's time is over, his is not: his wish stands alone, for a fill, for dropping it, and when the seat is marked anew
    const late = () => { const x = lock(true), { W, p, s } = x; ok("KEPT.later.marked", W.closeWinner(s)); posts(W, p, 100); ok("KEPT.later.asks", W.ask(s)); const own = W.slot; posts(W, p, 51); stop(W, p); return { ...x, own }; };
    { const { W, p, s } = late(); ok("KEPT.later.filled", W.settleAsk(s)); check("KEPT.later.flat", W.size(p, s) === 0n && !W.seatOf(s).asked); }
    { const { W, p, s, own } = late(); ok("KEPT.later.marked-anew", W.closeWinner(s)); const k = W.seatOf(s); check("KEPT.later.keeps-his-slot", k.forced && k.askQty === ALL && k.askSlot === own && k.ownSlot === own); ok("KEPT.later.marked-and-filled", W.settleAsk(s)); check("KEPT.later.marked-and-flat", W.size(p, s) === 0n); }
    { const { W, p, s, own } = late(); posts(W, p, Number(own + 151n - W.slot)); stop(W, p); no("KEPT.later.over-as-well", W.settleAsk(s), E.notYet); ok("KEPT.later.marked-after-both", W.closeWinner(s)); check("KEPT.later.is-over", W.seatOf(s).askQty === 0n && W.seatOf(s).askSlot === W.slot); }
    { const { W, s } = late(); W.clock(W.slot, W.seatOf(s).askTime + 21n); ok("KEPT.later.dropped", W.drop(s)); check("KEPT.later.free", !W.seatOf(s).asked && !W.seatOf(s).forced); } }
  { // a wish that he dropped is over: later the pool closes its own part only
    const { W, p, s } = lock(true); ok("KEPT.dropped.asks", W.ask(s)); W.clock(W.slot, W.ts + 21n); ok("KEPT.dropped.drops", W.drop(s)); ok("KEPT.dropped.marked", W.closeWinner(s)); check("KEPT.dropped.is-over", W.seatOf(s).forced && W.seatOf(s).askQty === 0n); posts(W, p, 20); ok("KEPT.dropped.filled", W.settleAsk(s)); check("KEPT.dropped.the-pools-part-only", W.size(p, s) === 40n * U - 1n); }
  // the story: a stranger fills the pool's crumb, hands it the next one and marks the winner again, all in one transaction, 0 to 27 slots after each price, before or after the owner
  for (const worst of [0n, 50n * U]) for (const first of ["owner", "stranger"] as const) for (const late of [0, 9, 27]) { const { W, p, s, y } = lock(true), t = `KEPT.story.${first}-first.${late}${worst ? ".worst" : ""}`; const fill = (x: Seat) => ord.settleClose(W.at(p), { seat: x.seat, portfolio: x.pfl, relayCfg: p.l.oracleCfg.publicKey, price: p.src.key }), crumb = () => ord.askClose(W.at(p), { seat: y.seat, signer: y.key.publicKey, qty: 1n }); W.must([crumb()], [y.key]); if (first === "stranger") ok(`${t}.marked-first`, W.closeWinner(s)); else ok(`${t}.asks`, W.ask(s));
    const from = W.slot; let marks = 0, out = -1n; for (let i = 0; i < 40 && out < 0n; i++) { W.step(p, 100n * U, 9); stop(W, p); if (late && i % (late / 9 + 1) !== 0) continue;
      const own = () => { W.settleAsk(s); if (W.size(p, s) !== 0n && !W.ask(s, worst ? { worst } : {}).ok && worst) W.ask(s); /* with a worst price; if the pool was first, at any */ }, foe = () => { if (W.seatOf(s).asked) W.send([...W.fresh_(p, s), fill(s)]); if (W.seatOf(y).asked) W.send([...W.fresh_(p, y), fill(y), crumb()], [y.key]); if (W.size(p, s) !== 0n && W.closeWinner(s).ok) marks++; };
      if (first === "owner") { own(); foe(); } else { foe(); own(); } if (W.size(p, s) === 0n) out = W.slot - from; }
    check(`${t}.gets-out`, out >= 0n && out <= 54n + 2n * BigInt(late) && W.conserved(), `${out < 0n ? `never, ${f(W.size(p, s))} left` : `after ${out} slots`}, marked ${marks} times`); }
});
// ---- the audit wave of 25 December: one story for each finding on the controller ----
const waveKit = (() => {
  const PLENTY = 100_000n * U, book = (W: OrderWorld, p: GPool, loss: bigint) => W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(loss, 392); b.writeBigUInt64LE(W.markOf(p), 400); b.writeBigUInt64LE(W.slot, 408); }), stop = (W: OrderWorld, p: GPool) => book(W, p, W.money(p.lp));
  const leave = (W: OrderWorld, k: PublicKey, money: bigint) => { const cut = W.money(k) - money; W.patch(k, (d: Buffer) => { const less = (at: number, x: bigint) => d.writeBigUInt64LE(d.readBigUInt64LE(at) - x, at), free = d.readBigUInt64LE(PflOff.capital), a = cut < free ? cut : free; less(PflOff.capital, a); if (cut > a) { less(PflOff.totalLockedMm, cut - a); less(PflOff.headerSize + LegOff.lockedMm, cut - a); } }); }, event = (r: any, tag = "0xab") => (r.logs as string[]).filter((y) => y.startsWith(`Program log: ${tag}, `)).map((y) => y.slice(13).split(", ").map((v) => BigInt(v)));
  /** `s` holds `qty`, another seat all of the other side but `ours`, which is the pool's */
  const lock = (buys: boolean, ours: bigint, qty = 40n * U, terms: any = {}, dials: any = {}, money = 50_000n * U) => { const { W, p } = start({ user: true, money, terms, dials }), s = W.sit(p, PLENTY), y = W.sit(p, PLENTY); ok("WAVE.winner", W.fast(s, { buys, qty }, { px: 100n * U })); if (ours < qty) ok("WAVE.other-side", W.fast(y, { buys: !buys, qty: qty - ours }, { px: 100n * U })); W.settle(); return { W, p, s, y }; };
  return { leave, event, stop, lock };
})();
section("wave", () => {
  const PLENTY = 100_000n * U, ALL = (1n << 64n) - 1n, lp = (W: OrderWorld, p: GPool) => W.size(p, { pfl: p.lp }), abs = (x: bigint) => (x < 0n ? -x : x), posts = (W: OrderWorld, p: GPool, slots: number, px: bigint) => { for (let i = 0; i < slots; i += 9) W.step(p, px, Math.min(9, slots - i)); };
  const { leave, event, stop, lock } = waveKit;
  const partOnly = (W: OrderWorld, p: GPool, s: Seat) => W.send([...W.fresh_(p, s), ord.settleClose(W.at(p), { seat: s.seat, portfolio: s.pfl, relayCfg: p.l.oracleCfg.publicKey, price: p.src.key, poolPart: true })]);
  for (const buys of [true, false]) { const t = `WAVE.${buys ? "long" : "short"}`, off = (W: OrderWorld, p: GPool, bps: bigint) => { const m = W.markOf(p); return m + ((buys ? -1n : 1n) * m * bps) / 10_000n; };
    // op 22: the money is asked for what the pool holds after the close, on the seat's side. To about an atom of it, and with a crumb, a part or nothing of the other side with the pool
    for (const ours of [40n * U - 1n, 25n * U, 10n * U]) for (const short of [0n, 1n]) { const { W, p, s } = lock(buys, ours, 40n * U, {}, {}, 60_000n * U), n = `${t}.under.${f(ours)}${short ? ".too-poor" : ""}`; leave(W, s.pfl, 40n * 9n * U); const m = W.at(p).market, mark = W.markOf(p), after = 40n * U - ours, im = W.of(m, "imBps"), fee = W.of(m, "tradeFeeBps"), least = W.of(m, "minMm");
      const up = (x: bigint, y: bigint, z: bigint) => (x * y + z - 1n) / z, need0 = up(up(after, mark, U), im, 10_000n), need = (need0 < least ? least : need0) + up(up(40n * U, mark + mark / 10n, U), fee, 10_000n); leave(W, p.lp, need - short); const l0 = lp(W, p), r = W.under(p, [s]); ok(`${n}.lands`, r); check(n, short ? W.size(p, s) !== 0n && lp(W, p) === l0 : W.size(p, s) === 0n && abs(lp(W, p)) === after, `${f(W.size(p, s))} left, the pool ${f(l0)} -> ${f(lp(W, p))}`); }
    { // op 22 takes a price as old as the relay does; ops 16 and 23 do not
      const { W, p, s } = lock(buys, 40n * U); leave(W, s.pfl, 40n * 9n * U); const pub = W.data(p.src.key).readBigUInt64LE(8); void pub; W.all(p.src.key, 100n * U); W.wait(150); ok(`${t}.old-price.lands`, W.under(p, [s])); check(`${t}.old-price.closed`, W.size(p, s) === 0n); }
    { const { W, p, s } = lock(buys, 40n * U); leave(W, s.pfl, 40n * 9n * U); W.all(p.src.key, 100n * U); W.wait(151); no(`${t}.older-price`, W.under(p, [s]), E.notYet); }
    // op 16: the pool's part is never refused for want of money. A market at 2x, the seat has 12 % left, the source is 35 % away: at a tenth from the mark, with and without the owner's wish
    for (const wish of [false, true]) { const { W, p, s } = lock(buys, 15n * U, 40n * U, { imBps: 5_000n, mmBps: 1_000n }, { lLaunch: 200n, lev: [200n, 200n, 200n] }), n = `${t}.wide${wish ? ".wish" : ""}`; stop(W, p); leave(W, s.pfl, 40n * 12n * U); ok(`${n}.marked`, W.closeWinner(s)); if (wish) ok(`${n}.asks`, W.ask(s)); W.wait(31); W.all(p.src.key, off(W, p, 3_500n)); const r = W.settleAsk(s); ok(`${n}.lands`, r); const e = event(r)[0] ?? []; check(`${n}.a-tenth-away`, abs(W.size(p, s)) === 25n * U && lp(W, p) === 0n && e[2] === off(W, p, 1_000n) && e[3] === 15n * U, `${e}`);
      const k = W.seatOf(s); check(`${n}.what-is-left`, wish ? k.asked && !k.forced && k.askQty === ALL && k.askWorst === off(W, p, 1_000n) : !k.asked); if (wish) { ok(`${n}.the-rest-not-past-that`, W.settleAsk(s)); check(`${n}.nothing-more`, abs(W.size(p, s)) === 25n * U && !W.seatOf(s).asked); } }
    // the same when the seat is worth less than that way: as near as it can pay, and the rest keeps its margin
    for (const [n, own, part] of [["nearly-broke", 40n * 4n * U, 40n * U], ["the-rest-needs-its-margin", 40n * 9n * U, 15n * U], ["not-even-the-margin", 40n * 6n * U, 15n * U]] as const) { const { W, p, s } = lock(buys, part); stop(W, p); leave(W, s.pfl, own); ok(`${t}.poor.${n}.marked`, W.closeWinner(s)); W.wait(16); W.all(p.src.key, off(W, p, 2_000n)); const mark = W.markOf(p), r = W.settleAsk(s); ok(`${t}.poor.${n}.lands`, r); W.settle(); const e = event(r)[0] ?? [0n, 0n, 0n], way = abs(e[2] - mark), mm = ((40n * U - part) * mark * 1_000n) / 10_000n / U, can = own > mm ? ((own - mm) * U) / part : 0n;
      check(`${t}.poor.${n}`, abs(W.size(p, s)) === 40n * U - part && way <= can && can - way <= 1n && way <= mark / 10n, `${f(way)} from the mark, it can pay ${f(can)}`); }
    { // a mark that Core calls old: at the mark the pool's part goes, the owner's waits for a crank
      const { W, p, s } = lock(buys, 15n * U); W.wait(4_600); W.all(p.src.key, 100n * U); stop(W, p); ok(`${t}.old-mark.marked`, W.closeWinner(s)); ok(`${t}.old-mark.asks`, W.ask(s)); W.wait(31); W.all(p.src.key, 100n * U); ok(`${t}.old-mark.lands`, W.settleAsk(s)); check(`${t}.old-mark.the-pools-part`, abs(W.size(p, s)) === 25n * U && lp(W, p) === 0n && W.seatOf(s).asked); W.must(W.priceIxs(p.l)); W.wait(16); W.all(p.src.key, 100n * U); ok(`${t}.old-mark.after-a-crank`, W.settleAsk(s)); check(`${t}.old-mark.all`, W.size(p, s) === 0n); }
    { // `[16, 1]`: the pool's part and no more, for a forced close only
      const { W, p, s } = lock(buys, 15n * U); stop(W, p); ok(`${t}.part.asks`, W.ask(s, { worst: off(W, p, 300n) })); ok(`${t}.part.marked`, W.closeWinner(s)); posts(W, p, 27, 100n * U); ok(`${t}.part.lands`, partOnly(W, p, s)); const k = W.seatOf(s); check(`${t}.part`, abs(W.size(p, s)) === 25n * U && lp(W, p) === 0n && k.asked && !k.forced && k.askWorst === off(W, p, 300n)); ok(`${t}.part.own-wish`, partOnly(W, p, s)); check(`${t}.part.an-own-wish-goes-whole`, W.size(p, s) === 0n && !W.seatOf(s).asked); }
    { // the clocks: his wish does not put the pool's close off, not in the slot before it either
      for (const n of ["pool-first", "all-his"] as const) { const { W, p, s } = lock(buys, n === "all-his" ? 40n * U : 15n * U); stop(W, p); ok(`${t}.clock.${n}.marked`, W.closeWinner(s)); const at = W.slot; posts(W, p, 27, 100n * U); ok(`${t}.clock.${n}.asks`, W.ask(s)); const own = W.slot; ok(`${t}.clock.${n}.lands`, W.settleAsk(s)); check(`${t}.clock.${n}`, own - at === 27n && abs(W.size(p, s)) === (n === "all-his" ? 0n : 25n * U) && W.seatOf(s).asked === (n !== "all-his"));
        if (n === "all-his") continue; W.wait(14); W.all(p.src.key, 100n * U); no(`${t}.clock.his-not-yet`, W.settleAsk(s), E.notYet); W.wait(1); W.all(p.src.key, 100n * U); ok(`${t}.clock.his`, W.settleAsk(s)); check(`${t}.clock.his-all`, W.size(p, s) === 0n); }
      const { W, p, s } = lock(buys, 15n * U); stop(W, p); ok(`${t}.clock.slot.marked`, W.closeWinner(s)); W.wait(5); ok(`${t}.clock.slot.asks`, W.ask(s)); W.wait(14); W.all(p.src.key, 100n * U); ok(`${t}.clock.slot.lands`, W.settleAsk(s)); check(`${t}.clock.slot.a-slot-too-early-for-his`, abs(W.size(p, s)) === 25n * U && W.seatOf(s).asked);
      const x = lock(buys, 15n * U); stop(x.W, x.p); ok(`${t}.clock.exact.marked`, x.W.closeWinner(x.s)); x.W.wait(5); ok(`${t}.clock.exact.asks`, x.W.ask(x.s)); x.W.wait(15); x.W.all(x.p.src.key, 100n * U); ok(`${t}.clock.exact.lands`, x.W.settleAsk(x.s)); check(`${t}.clock.exact.his-first-slot`, x.W.size(x.p, x.s) === 0n); }
    { // a key is taken back: its wish goes with it, the pool's close does not
      const thief = (W: OrderWorld, p: GPool, s: Seat) => W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place: 0, key: undefined, keyEnd: MAX }), [s.kp]);
      { const { W, p, s } = lock(buys, 40n * U); ok(`${t}.key.asks`, W.ask(s)); const r = thief(W, p, s); ok(`${t}.key.taken-back`, r); const e = event(r); check(`${t}.key.wish-is-gone`, !W.seatOf(s).asked && W.seatOf(s).askQty === 0n && e.length === 1 && e[0][1] === 4n); ok(`${t}.key.money-is-free`, W.takeOut(s, U)); W.wait(16); W.all(p.src.key, 50n * U); no(`${t}.key.nothing-to-settle`, W.settleAsk(s), E.busy); ok(`${t}.key.he-asks-himself`, W.ask(s, { signer: s.kp })); }
      { const { W, p, s } = lock(buys, 15n * U); stop(W, p); ok(`${t}.key.forced.marked`, W.closeWinner(s)); const a = W.seatOf(s).askSlot; W.wait(9); ok(`${t}.key.forced.asks`, W.ask(s)); ok(`${t}.key.forced.taken-back`, thief(W, p, s)); const k = W.seatOf(s); check(`${t}.key.forced.the-pools-stays`, k.forced && k.askQty === 0n && k.askWorst === 0n && k.askSlot === a && k.ownSlot === a); W.wait(7); W.all(p.src.key, 100n * U); ok(`${t}.key.forced.lands`, W.settleAsk(s)); check(`${t}.key.forced.the-pools-part`, abs(W.size(p, s)) === 25n * U && !W.seatOf(s).asked); }
      { const { W, p, s } = lock(buys, 40n * U), r = thief(W, p, s); ok(`${t}.key.no-wish`, r); check(`${t}.key.no-wish-says-nothing`, event(r).length === 0); } }
    { // op 21 uses no number: a close that is on its way still lands. It says 5, not 1
      const { W, p, s } = lock(buys, 40n * U), way = W.signed(s, { buys: !buys, ro: true, qty: 10n * U, last: W.slot + 40n }); stop(W, p); const q = W.seatOf(s).seq, r = W.closeWinner(s); ok(`${t}.number.marked`, r); const e = event(r); check(`${t}.number.says`, e.length === 1 && e[0][1] === 5n && W.seatOf(s).seq === q); ok(`${t}.number.his-close-lands`, W.by(W.pushers[0], [way, ...W.fresh_(p, s), W.fillIx(s, { px: 100n * U })], W.pushers.slice(0, 2))); check(`${t}.number.part`, abs(W.size(p, s)) === 30n * U && W.seatOf(s).forced);
      const x = lock(buys, 40n * U), a = x.W.ask(x.s); ok(`${t}.number.asks`, a); check(`${t}.number.asks-says`, event(a).length === 1 && event(a)[0][1] === 1n && x.W.seatOf(x.s).seq === q + 1n); stop(x.W, x.p); const o = x.W.closeWinner(x.s); ok(`${t}.number.over-a-wish`, o); check(`${t}.number.over-a-wish-says-nothing`, event(o).length === 0); }
    // a free seat, larger than what the pool can carry: as far as it goes, the rest stays asked for; the pool holds none of the other side, a part, or a part and the source is out of Core's band
    for (const [n, ours, money, src, want] of [["none", 0n, 212n, 0n, 10n], ["a-part", 15n, 212n, 0n, 25n], ["far", 15n, 50_000n, 1_200n, 15n]] as const) { const { W, p, s } = lock(buys, ours * U); leave(W, p.lp, money * U); ok(`${t}.big.${n}.asks`, W.ask(s)); W.wait(16); W.all(p.src.key, off(W, p, src)); ok(`${t}.big.${n}.lands`, W.settleAsk(s)); const gone = 40n * U - abs(W.size(p, s)), k = W.seatOf(s); check(`${t}.big.${n}`, (n === "far" ? gone === want * U : gone <= want * U + U && gone >= want * U - U / 2n) && k.asked && !k.forced && k.askQty === ALL && k.askWorst === 0n, f(gone)); if (n === "far") continue; let z = W.settleAsk(s); for (let i = 0; i < 4 && z.ok; i++) z = W.settleAsk(s); no(`${t}.big.${n}.no-more-room`, z, 107); check(`${t}.big.${n}.in-all`, 40n * U - abs(W.size(p, s)) <= want * U + U && W.seatOf(s).asked); }
    { // a wish for a part: what is left of it
      const { W, p, s } = lock(buys, 0n); leave(W, p.lp, 212n * U); ok(`${t}.big.of-a-part.asks`, W.ask(s, { qty: 30n * U, worst: off(W, p, 500n) })); W.wait(16); W.all(p.src.key, 100n * U); ok(`${t}.big.of-a-part.lands`, W.settleAsk(s)); const gone = 40n * U - abs(W.size(p, s)), k = W.seatOf(s); check(`${t}.big.of-a-part`, gone > 9n * U && gone < 12n * U && k.askQty === 30n * U - gone && k.askWorst === off(W, p, 500n), f(gone)); }
    { // a winner whose gain is not paid yet: no better price for that. Refused until the loser is settled, then at the source's
      const { W, p } = start({ user: true, money: 30_000n * U, dials: { lLaunch: 500n, lev: [500n, 500n, 500n] } }), v = W.sit(p, (buys ? 500n : 2_000n) * U), l = W.sit(p, 20_000n * U), goal = buys ? 500n * U : 20n * U; ok(`${t}.owed.winner`, W.fast(v, { buys, qty: 20n * U }, { px: 100n * U })); ok(`${t}.owed.loser`, W.fast(l, { buys: !buys, qty: 5n * U }, { px: 100n * U })); for (let i = 0; i < 2500 && W.markOf(p) !== goal; i++) W.step(p, goal, 9); stop(W, p); ok(`${t}.owed.marked`, W.closeWinner(v)); W.wait(16); W.all(p.src.key, off(W, p, 500n)); const a = W.settleAsk(v); if (buys) no(`${t}.owed.waits`, a, 108); else ok(`${t}.owed.has-the-money`, a); W.settle(); if (buys) { const r = W.settleAsk(v), e = event(r)[0] ?? []; ok(`${t}.owed.then-lands`, r); check(`${t}.owed.at-the-source`, e[2] === off(W, p, 500n), `${e}`); } check(`${t}.owed.the-pools-part`, abs(W.size(p, v)) === 5n * U && W.conserved(), f(W.size(p, v))); }
  }
});
section("wave2", () => { // the same, seats against each other and against a stranger
  const PLENTY = 100_000n * U, ALL = (1n << 64n) - 1n, abs = (x: bigint) => (x < 0n ? -x : x), { leave, event, stop, lock } = waveKit;
  // op 23 with a side that has nearly nothing left: at the mark or as near to the source as it can pay, never refused; the other one gets no more than that
  for (const thin of ["long", "short"] as const) for (const [n, per, whole] of [["a-little", 25n, true], ["the-rest-needs-its-margin", 80n, false], ["nothing-but-the-atom", 0n, true], ["enough", 60n, true]] as const) { const { W, p } = start({ user: true, money: 50_000n * U }), t = `WAVE.two.${thin}.${n}`, a = W.sit(p, PLENTY), b = W.sit(p, PLENTY), q = whole ? 20n * U : 80n * U; const [x, y] = thin === "long" ? [a, b] : [b, a]; ok(`${t}.big`, W.fast(y, { buys: y === a, qty: 80n * U }, { px: 100n * U })); ok(`${t}.thin`, W.fast(x, { buys: x === a, qty: q }, { px: 100n * U })); if (whole) ok(`${t}.others`, W.fast(W.sit(p, PLENTY), { buys: x === a, qty: 60n * U }, { px: 100n * U })); walk(W, p, 600n * U);
    const mark = W.markOf(p), over = W.over(p), qty = over < q ? over : q, worth = (q * mark) / U; leave(W, x.pfl, (worth * per) / 10_000n + 1n); W.wait(3); W.all(p.src.key, thin === "long" ? (mark * 97n) / 100n : (mark * 103n) / 100n); const buffer = W.of(W.at(p).market, "buffer"), m = W.money(y.pfl), r = W.two(p, a, b); ok(`${t}.lands`, r); const e = event(r, "0xac")[0] ?? [0n, 0n, 0n, 0n], way = abs(e[2] - mark), have = (worth * per) / 10_000n + 1n, rest = ((q - qty) * mark * 1_000n) / 10_000n / U, can = have > rest ? ((have - rest) * U) / qty : 0n, want = can < mark / 100n ? can : mark / 100n;
    W.settle(); check(t, abs(W.size(p, x)) === q - qty && e[3] === qty && way <= want && want - way <= 1n && W.of(W.at(p).market, "buffer") === buffer, `${f(way)} from the mark, it can pay ${f(can)}, closed ${f(qty)} of ${f(q)}`); check(`${t}.the-other-gets-that`, W.money(y.pfl) - m <= (way * qty) / U + 2n && W.money(y.pfl) - m + 2n >= (way * qty) / U, f(W.money(y.pfl) - m)); }
  // the council's lock on a seat that is larger than the pool can carry: with somebody who marks it anew all the time the owner gets out as much as without
  const out = (foe: boolean, worst: bigint) => { const { W, p, s, y } = lock(true, 1n); leave(W, p.lp, 212n * U); const crumb = () => ord.askClose(W.at(p), { seat: y.seat, signer: y.key.publicKey, qty: 1n }), fill = (x: Seat) => ord.settleClose(W.at(p), { seat: x.seat, portfolio: x.pfl, relayCfg: p.l.oracleCfg.publicKey, price: p.src.key }); stop(W, p); if (foe) { W.must([crumb()], [y.key]); ok("WAVE.lock.marked", W.closeWinner(s)); } let marks = 0;
    for (let i = 0; i < 12; i++) { W.step(p, 100n * U, 9); stop(W, p); if (foe) { if (W.seatOf(s).asked) W.send([...W.fresh_(p, s), fill(s)]); if (W.seatOf(y).asked) W.send([...W.fresh_(p, y), fill(y), crumb()], [y.key]); if (W.closeWinner(s).ok) marks++; } if (W.seatOf(s).askQty !== ALL || !W.seatOf(s).asked) W.ask(s, worst ? { worst } : {}); W.settleAsk(s); } return { gone: 40n * U - W.size(p, s), marks }; };
  for (const worst of [0n, 90n * U]) { const alone = out(false, worst), locked = out(true, worst); check(`WAVE.lock.${worst ? "worst" : "any"}`, alone.gone > 9n * U && locked.gone >= alone.gone - U / 100n && locked.marks > 0, `alone ${f(alone.gone)}, marked ${locked.marks} times ${f(locked.gone)}`); }
});
// ---- both sides of a pool that ran far: what is above half of the pool's money is closed seat against seat (op 23) ----
section("two", () => {
  const PLENTY = 100_000n * U, lp = (W: OrderWorld, p: GPool) => W.size(p, { pfl: p.lp }), cap = (W: OrderWorld, s: { pfl: PublicKey }) => W.money(s.pfl), agg = (W: OrderWorld, p: GPool, at = 440) => W.data(p.rcfg).readBigUInt64LE(at);
  /** a long and a short of `qty`, the pool holds nothing, the mark at `px` */
  const both = (px: bigint, qty = 80n * U, more = 0n, open = false) => { const x = start({ user: true, money: 50_000n * U, open }), a = x.W.sit(x.p, PLENTY), b = x.W.sit(x.p, PLENTY), go = (s: Seat, buys: boolean, q: bigint) => ok("TWO.open", x.W.fast(s, { buys, qty: q }, { px: 100n * U })); go(a, true, qty); go(b, false, qty); if (more) go(a, true, more); walk(x.W, x.p, px); x.W.settle(); return { ...x, a, b }; };
  { // at every price the client says what the chain does
    const { W, p, a, b } = both(200n * U); no("TWO.calm-at-the-double", W.two(p, a, b), E.calm); check("TWO.client-calm", W.over(p) === 0n); let hits = 0, n = 0;
    for (let px = 230n; px <= 700n; px += 47n) { walk(W, p, px * U); W.settle(); const over = W.over(p), qa = W.size(p, a), qb = -W.size(p, b), eq = W.money(p.lp), pos = lp(W, p), r = W.two(p, a, b); n++; if (r.ok !== over > 0n) check(`TWO.client-and-chain-${px}`, false, `client ${over}, chain ${r.ok || r.code}`);
      if (!r.ok) continue; if (hits++ === 0) console.log(`op 23: ${r.bytes} B, ${r.cu} CU`); const gone = qa - W.size(p, a); W.settle(); const half = eq / 2n, side = ((agg(W, p)) * W.markOf(p)) / U;
      check(`TWO.${px}.exactly-what-is-over`, gone === over && qb + W.size(p, b) === over && lp(W, p) === pos, `over ${f(over)}, closed ${f(gone)}`); check(`TWO.${px}.side-is-half-the-pool`, side <= half + 1n && side + W.markOf(p) / U + 2n >= half, `${f(side)} of ${f(half)}`); check(`TWO.${px}.pool-pays-nothing`, W.money(p.lp) === eq, `${f(eq)} -> ${f(W.money(p.lp))}`);
      check(`TWO.${px}.records`, W.recOf(p, a.pfl) === W.size(p, a) && W.recOf(p, b.pfl) === W.size(p, b) && agg(W, p) === W.size(p, a) + U && agg(W, p, 448) === -W.size(p, b) + U); no(`TWO.${px}.once`, W.two(p, a, b), E.calm); }
    check("TWO.client-and-chain", hits > 5 && hits < n, `${hits} of ${n}`); check("TWO.money", W.conserved()); ok("TWO.long-gets-out", W.exit(a, 700n * U)); ok("TWO.short-gets-out", W.exit(b, 700n * U)); }
  { // the price: the source's, at most 1 % from the mark, on both sides
    for (const [t, off, want] of [["same", 0, 400], ["near-above", 0.5, 402], ["near-below", -0.5, 398], ["pushed-up", 40, 404], ["pushed-down", -40, 396]] as const) { const { W, p, a, b } = both(400n * U); W.wait(3); W.all(p.src.key, D(400 * (1 + off / 100))); const over = W.over(p), ma = cap(W, a), mb = cap(W, b), r = W.two(p, a, b); ok(`TWO.price.${t}`, r); const l = closed(r);
      check(`TWO.price.${t}.says`, l.length === 2 && l.every((x) => x[1] === 3n && x[2] === D(want) && x[3] === over) && l[0][4] === id8(a) && l[1][4] === id8(b), `${l}`); const worth = (over * 400n * U) / U, dev = (over * (D(want) - 400n * U)) / U, fee = 0n /* Core takes none from a close */; W.settle(); W.settle();
      const da = cap(W, a) - ma, db = cap(W, b) - mb, near = (x: bigint, y: bigint) => x - y < 60_000n && y - x < 60_000n; check(`TWO.price.${t}.shares`, near(da, dev - fee) && near(db, -dev - fee), `long ${f(da)}, short ${f(db)}, want ${f(dev - fee)} and ${f(-dev - fee)}`);
      if (t.startsWith("pushed")) check("TWO.worst-for-an-honest-seat", (da < db ? -da : -db) * 100n <= worth + 6_000_000n, `${f(da < db ? -da : -db)} of ${f(worth)}`); check(`TWO.price.${t}.money`, W.conserved()); } }
  { // it takes what the smaller of them has, then the next one; a wish or a forced close stays while something is left and ends with the last contract
    const { W, p, a, b, z } = both(600n * U), over = W.over(p); ok("TWO.wish", W.ask(z[0], { worst: 1_000_000n * U })); ok("TWO.small", W.two(p, z[0], b)); check("TWO.small-is-gone", W.size(p, z[0]) === 0n && W.recOf(p, z[0].pfl) === 0n && !W.seatOf(z[0]).asked && W.over(p) === over - U); ok("TWO.small-takes-his-money", W.takeOut(z[0], core.parsePortfolio(W.data(z[0].pfl)).capital));
    ok("TWO.wish-of-the-large", W.ask(a, { worst: 1_000_000n * U })); const k = W.seatOf(a); W.step(p, 600n * U); ok("TWO.the-rest", W.two(p, a, b)); const k2 = W.seatOf(a); check("TWO.wish-stays", k2.asked && !k2.forced && k2.askSlot === k.askSlot && k2.seq === k.seq && W.size(p, a) > 0n); }
  { // no number is used up: a close that is on its way still lands
    const { W, p, a, b } = both(600n * U), way = W.signed(b, { buys: true, qty: 5n * U, ro: true }), q = -W.size(p, b), over = W.over(p); ok("TWO.before-his-close", W.two(p, a, b)); ok("TWO.his-close-lands", W.by(W.pushers[0], [way, ...W.fresh_(p, b), W.fillIx(b, { px: 600n * U })], W.pushers.slice(0, 2))); check("TWO.both-counted", -W.size(p, b) === q - over - 5n * U); }
  { // a seat that the pool is closing
    const { W, p, a, b } = both(600n * U, 30n * U, 55n * U); ok("TWO.forced", W.closeWinner(a)); ok("TWO.on-a-forced-seat", W.two(p, a, b)); const k = W.seatOf(a); check("TWO.stays-forced", k.forced && W.size(p, a) > 0n); for (let i = 0; i < 2; i++) W.step(p, 600n * U, 10); ok("TWO.forced-fill", W.settleAsk(a)); W.settle(); check("TWO.forced-pool-flat", lp(W, p) === 0n, f(lp(W, p))); }
  { // the pool's own part of a side is not a seat's: it does not count
    const { W, p, a, b } = both(290n * U, 60n * U, 20n * U); check("TWO.long-side-counts", W.over(p) === 0n || agg(W, p) > agg(W, p, 448)); const over = W.over(p), r = W.two(p, a, b); check("TWO.larger-side", r.ok === over > 0n, `${f(over)} ${r.ok || r.code}`);
    walk(W, p, 400n * U); W.settle(); const o2 = W.over(p), pos = lp(W, p); ok("TWO.with-a-pool-position", W.two(p, a, b)); check("TWO.pool-position-stays", o2 > 0n && lp(W, p) === pos && pos < 0n, `${f(pos)}`); }
  { // the sum of the records is too high after somebody went broke in Core: what the market itself holds is the limit
    const { W, p, a, b } = both(200n * U); W.patch(p.rcfg, (x) => { x.writeBigUInt64LE(10_000n * U, 440); x.writeBigUInt64LE(10_000n * U, 448); }); check("TWO.records-too-high.client", W.over(p) === 0n, f(W.over(p))); no("TWO.records-too-high", W.two(p, a, b), E.calm); }
  { // no wallet gets into the market; and the pool's own contracts are not a seat's
    const { W, p, a, b } = both(200n * U, 80n * U, 15n * U), x = W.owner(200_000n * U), y = W.owner(200_000n * U); no("TWO.no-wallets-trade", W.send(W.tradeIx(W.at(p).market, x, y, 40n * U), [x.kp, y.kp]), "InvalidAccountData"); check("TWO.no-wallet-has-a-portfolio-here", W.refusedOwners.length === 2 && W.refusedOwners.every((c: any) => c === "MissingRequiredSignature"), `${W.refusedOwners}`); check("TWO.still-nothing-over", W.over(p) === 0n); no("TWO.wallets", W.two(p, a, b), E.calm); W.patch(p.rcfg, (z) => z.writeBigUInt64LE(10_000n * U, 448)); check("TWO.pools-own-part.client", W.over(p) === 0n, f(W.over(p))); no("TWO.pools-own-part", W.two(p, a, b), E.calm); }
  { // an old pool, in an open dex: wallets that trade in Core alone make the market larger, not the pool's seats; and the pool's own contracts are not a seat's
    const { W, p, a, b } = both(200n * U, 80n * U, 15n * U, true), x = W.owner(200_000n * U), y = W.owner(200_000n * U); ok("TWO.open-dex.wallets-trade", W.send(W.tradeIx(W.at(p).market, x, y, 40n * U), [x.kp, y.kp])); check("TWO.open-dex.wallets-do-not-count", W.over(p) === 0n); no("TWO.open-dex.wallets", W.two(p, a, b), E.calm);
    W.patch(p.rcfg, (z) => z.writeBigUInt64LE(10_000n * U, 448)); check("TWO.open-dex.pools-own-part.client", W.over(p) === 0n, f(W.over(p))); no("TWO.open-dex.pools-own-part", W.two(p, a, b), E.calm); }
  { // only what was opened here
    const { W, p, a, b } = both(600n * U); W.setRec(p, a.pfl, 0n); no("TWO.no-record", W.two(p, a, b), E.calm); W.setRec(p, a.pfl, 3n * U); W.patch(p.rcfg, (x) => x.writeBigUInt64LE(81n * U, 448)); const q = W.size(p, a); ok("TWO.record-of-three", W.two(p, a, b)); check("TWO.three-closed", q - W.size(p, a) === 3n * U, f(q - W.size(p, a))); }
  { // whom and with what
    const { W, p, a, b, z } = both(600n * U), at = W.at(p), kk = (s: Seat) => ({ seat: s.seat, portfolio: s.pfl }), ix = (o: any = {}) => ord.closeTwo(at, { relayCfg: p.l.oracleCfg.publicKey, source: p.src.key, long: kk(a), short: kk(b), ...o });
    no("TWO.wrong-way-round", W.two(p, b, a), E.calm); no("TWO.two-longs", W.two(p, a, z[0]), E.calm); no("TWO.two-shorts", W.two(p, z[1], b), E.calm); no("TWO.flat", W.two(p, a, W.sit(p, U)), E.calm); no("TWO.same-twice", W.two(p, a, a), 109); no("TWO.portfolio-of-another", W.send(ix({ long: { seat: a.seat, portfolio: z[0].pfl } })), E.badSeat);
    no("TWO.other-source", W.two(p, a, b, W.newFeed(NO_CAP / 100n)), 964); const q = W.user(), s = W.sit(q, 1_000n * U); no("TWO.seat-of-another-pool", W.two(p, s, b), E.badSeat); no("TWO.relay-of-another", W.send(ix({ relayCfg: q.l.oracleCfg.publicKey })), 1033);
    const three = ord.closeUnder(at, { relayCfg: p.l.oracleCfg.publicKey, source: p.src.key, seats: [a, b, z[0]].map(kk) }), one = ord.closeUnder(at, { relayCfg: p.l.oracleCfg.publicKey, source: p.src.key, seats: [a].map(kk) }); three.data = Buffer.from([23]); one.data = Buffer.from([23]); no("TWO.three-seats", W.send(three), "InvalidInstructionData"); no("TWO.one-seat", W.send(one), "InvalidInstructionData");
    W.wait(Number(W.of(at.market, "maxStaleness")) + 1); no("TWO.no-price", W.two(p, a, b), 106); for (let i = 0; i < 3; i++) W.step(p, 600n * U, 9); ok("TWO.with-a-price", W.two(p, a, b)); }
  { // a public feed has no such rule; a wind-down neither, nor does op 21 mark anybody there
    const { W, p } = start({ money: 5_000n * U }), a = W.sit(p, PLENTY), b = W.sit(p, PLENTY); ok("TWO.pyth.long", W.fast(a, { buys: true, qty: 30n * U }, { px: 100n * U })); ok("TWO.pyth.short", W.fast(b, { buys: false, qty: 30n * U }, { px: 100n * U })); no("TWO.pyth", W.two(p, a, b), E.calm); check("TWO.pyth.client", W.over(p) === 0n);
    const c = both(600n * U, 30n * U, 55n * U); ok("TWO.wind-down.op21-would-act", c.W.closeWinner(c.a)); const x = both(600n * U, 30n * U, 55n * U); x.W.wait(Number(x.W.of(x.p.l.market.publicKey, "maxStaleness")) + 1); x.W.must(core.startWindDown(x.W.core, { market: x.p.l.market.publicKey, portfolio: x.p.lp })); no("TWO.wind-down.op21", x.W.closeWinner(x.a), E.calm); no("TWO.wind-down", x.W.two(x.p, x.a, x.b), 106); const y = both(600n * U); y.W.setMarket(y.W.at(y.p).market, { status: 1 }); no("TWO.wind-down-with-a-price", y.W.two(y.p, y.a, y.b), E.calm); }
});
// ---- the council's story: one person holds both sides, the price runs, the short leaves in parts. The pool never gets more than about half of its money at once ----
for (const [late, seats] of [[0, 1], [2, 1], [3, 5]] as const) section(`story${late}`, () => {
  const W = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, {}, 100n * U), mk = (buys: boolean) => Array.from({ length: seats }, () => { const s = W.sit(p, 1_000_000n * U); ok("TWO.story.open", W.fast(s, { buys, qty: (95n * U) / BigInt(seats) }, { px: 100n * U })); return s; }), as = mk(true), bs = mk(false); let turn = 0, most = 0n; W.settle(); const m0 = W.money(p.lp), size = (s: Seat) => W.size(p, s), lp = (W: OrderWorld, p: GPool) => W.size(p, { pfl: p.lp }), abs = (v: bigint) => (v < 0n ? -v : v), by = (l: Seat[]) => [...l].sort((u, v) => (abs(size(v)) > abs(size(u)) ? 1 : -1))[0];
      const two = () => { for (let i = 0; i < 6 && W.over(p) > 0n && size(by(as)) !== 0n && size(by(bs)) !== 0n; i++) { const r = W.two(p, by(as), by(bs)); if (!r.ok) { check("TWO.story.op23", false, `${r.code}`); break; } } }, life = (px: bigint) => { W.wait(9); W.posts(p.src.key, [0, 1, 2].map((k) => (k === turn % 3 ? px : null))); turn++; W.must(W.priceIxs(p.l)); }; let k = 0; while (W.markOf(p) < 1_500n * U) { W.step(p, 1_500n * U, 13); if (k++ % (late + 1) === 0) two(); }
      for (let round = 0; round < 12 && bs.some((s) => size(s) !== 0n); round++) { const s = by(bs), px = W.markOf(p); for (let i = 0; i < 3; i++) life(px); W.settle(); let q = abs(size(s)); for (let i = 0; i < 40; i++) { if (W.fast(s, { buys: true, qty: q, ro: true }, { px: W.markOf(p) }).ok) break; q = (q * 9n) / 10n; } const held = (abs(lp(W, p)) * W.markOf(p) * 100n) / U / W.money(p.lp); if (held > most) most = held; const up = (W.markOf(p) * 108n) / 100n; for (let i = 0; i < late; i++) life(up);
        for (const s of as) if (W.book(p).closeWinners && !W.seatOf(s).asked) W.closeWinner(s); for (let i = 0; i < 6; i++) { life(up); for (const s of as) if (W.seatOf(s).asked) W.settleAsk(s); two(); } }
      W.settle(); const lost = Number(((m0 - W.money(p.lp)) * 10_000n) / m0) / 100; check(`TWO.story.${seats}-seats-late-${late * 9}`, lost < 10 && most <= 55n && bs.every((s) => size(s) === 0n), `the pool lost ${lost} %, held at most ${most} % of its money`); check("TWO.story.money", W.conserved());
});
// ---- three reports of 25 Dec: a calm pool that looks poor, a broke seat behind a bounce, resting orders that come back; and the fee at the edge of the pool's money ----
section("calm", () => {
  const PLENTY = 5_000n * U;
  for (const [t, back] of [["never-settled-again", false], ["settled", true]] as const) { // the pool is settled at the top; the price comes back; op 21 and op 23 without a Refresh of the pool
    const W = new OrderWorld(), p: GPool = W.user(10_000n * U, {}, {}, 100n * U), v = W.sit(p, PLENTY); ok(`CALM.${t}.open`, W.fast(v, { buys: true, qty: 19n * U }, { px: 100n * U })); const go = (to: bigint) => { for (let i = 0; i < 400 && W.markOf(p) !== to; i++) W.step(p, to, 13); }, raw = () => W.send(ord.closeWinner(W.at(p), { seat: v.seat, portfolio: v.pfl }));
    go(300n * U); W.must(W.refreshOf(p.lp)); const hot = W.data(p.lp); go(170n * U); if (back) W.must(W.refreshOf(p.lp)); check(`CALM.${t}.is-what-it-says`, W.data(p.lp).equals(hot) === !back); no(`CALM.${t}.op21`, raw(), E.calm); W.settle(); check(`CALM.${t}.client`, !W.book(p).closeWinners);
    // a gain that the market has booked but not paid yet counts as well: the losers are not settled
    if (back) { const d = W.data(p.lp), H = Number(PflOff.headerSize), all = W.money(p.lp), owes = 4_000n * U; W.patch(p.lp, (b: Buffer) => { const c = b.readBigUInt64LE(PflOff.capital); b.writeBigUInt64LE(c - owes, PflOff.capital); b.writeBigUInt64LE(owes, H + LegOff.posPnl); }); no("CALM.owed.op21", raw(), E.calm); void d; void all; }
  }
  { // both sides full, the pool holds a little: poor in the books only
    const W = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, {}, 100n * U), a = W.sit(p, 100_000n * U), b = W.sit(p, 100_000n * U); ok("CALM.two.long", W.fast(a, { buys: true, qty: 95n * U }, { px: 100n * U })); ok("CALM.two.short", W.fast(b, { buys: false, qty: 95n * U }, { px: 100n * U })); W.settle(); const go = (to: bigint) => { for (let i = 0; i < 400 && W.markOf(p) !== to; i++) W.step(p, to, 13); }; go(250n * U); W.settle(); check("CALM.two.under-half", W.over(p) === 0n); no("CALM.two.calm", W.two(p, a, b), E.calm);
    const H = Number(PflOff.headerSize), owes = 10_000n * U; void H; W.patch(p.lp, (x: Buffer) => x.writeBigUInt64LE(x.readBigUInt64LE(PflOff.capital) - owes, PflOff.capital)); ok("CALM.two.a-poorer-pool", W.two(p, a, b)); }
  { // what the market owes the pool is its money here too
    const W = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, {}, 100n * U), a = W.sit(p, 100_000n * U), b = W.sit(p, 100_000n * U), H = Number(PflOff.headerSize), owes = 6_000n * U; ok("CALM.two.long-95", W.fast(a, { buys: true, qty: 95n * U }, { px: 100n * U })); ok("CALM.two.short-93", W.fast(b, { buys: false, qty: 93n * U }, { px: 100n * U })); W.settle(); for (let i = 0; i < 400 && W.markOf(p) !== 250n * U; i++) W.step(p, 250n * U, 13); W.settle();
    W.patch(p.lp, (x: Buffer) => { x.writeBigUInt64LE(x.readBigUInt64LE(PflOff.capital) - owes, PflOff.capital); x.writeBigUInt64LE(owes, H + LegOff.posPnl); }); no("CALM.two.owed", W.two(p, a, b), E.calm); W.patch(p.lp, (x: Buffer) => x.writeBigUInt64LE(0n, H + LegOff.posPnl)); ok("CALM.two.not-owed", W.two(p, a, b)); }
  for (const bounce of [true, false]) { // the seat owes more than it has at the mark; the source says it would recover
    const W = new OrderWorld(), p: GPool = W.user(10_000n * U, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), t = `BROKE.${bounce ? "source-bounced" : "plain"}`; W.donate(24, p.l.market.publicKey, 500n * U); const s = W.sit(p, 500n * U); ok(`${t}.open`, W.fast(s, { buys: true, qty: 2_200_000n }, { px: 100n * U })); ok(`${t}.thin`, W.takeOut(s, W.money(s.pfl) - 45_100_000n));
    for (let i = 0; i < 45 && W.markOf(p) > 78_600_000n; i++) W.step(p, 70n * U, 12); W.wait(2); if (bounce) W.all(p.src.key, 105n * U); const n = W.seatOf(s).seq, r = W.under(p, [s]), e = closed(r); ok(`${t}.op22`, r); check(`${t}.closed`, e.length === 1 && e[0][1] === 2n && W.size(p, s) === 0n && W.recOf(p, s.pfl) === 0n && W.seatOf(s).seq === n + 1n, `${e}`); }
  { // resting orders end with the seat's position (op 22) and with a new key, also for the key that comes back
    const W = new OrderWorld(), p: GPool = W.user(10_000n * U, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), s = W.sit(p, 500n * U), px = 100n * U; W.donate(24, p.l.market.publicKey, 500n * U); const rest = () => { const q = W.seatOf(s); return W.signed(s, { buys: true, qty: 100_000n, seq: q.restBase + 3n, rest: true, last: W.slot + 1_000_000n }); }, send = (ix: any, at = px) => W.by(W.pushers[0], [ix, ...W.fresh_(p, s), W.fillIx(s, { px: at })], W.pushers.slice(0, 2)), key = (k: PublicKey) => W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place: 0, key: k, keyEnd: MAX }), [s.kp]);
    ok("DEAD.a-resting-one-works", send(rest())); const old = rest(), b0 = W.seatOf(s).restBase; void old; const waits = W.signed(s, { buys: true, qty: 100_000n, seq: b0 + 4n, rest: true, last: W.slot + 1_000_000n }); ok("DEAD.other-key", key(W.pushers[2].publicKey)); ok("DEAD.the-key-comes-back", key(s.key.publicKey)); no("DEAD.its-old-order-does-not", send(waits), E.usedUp); check("DEAD.new-64", W.seatOf(s).restBase === b0 + 128n && W.seatOf(s).restUsed === 0n); ok("DEAD.a-new-one-works", send(rest()));
    ok("DEAD.long", W.fast(s, { buys: true, qty: 2n * U }, { px })); const wait2 = W.signed(s, { buys: true, qty: 100_000n, seq: W.seatOf(s).restBase + 9n, rest: true, last: W.slot + 1_000_000n }), b1 = W.seatOf(s).restBase; ok("DEAD.thin", W.takeOut(s, W.money(s.pfl) - 50n * U)); for (let i = 0; i < 60 && W.markOf(p) > 84n * U; i++) W.step(p, 80n * U, 12); W.wait(2); ok("DEAD.op22", W.under(p, [s])); check("DEAD.closed", W.size(p, s) === 0n && W.seatOf(s).restBase === b1 + 64n && W.seatOf(s).restUsed === 0n);
    W.must(W.payIx(6, s.pfl, s.kp.publicKey, W.token(s.kp.publicKey, 500n * U), 500n * U), [s.kp]); for (let i = 0; i < 6; i++) W.step(p, W.markOf(p), 9); no("DEAD.a-resting-opening-after-op22", send(wait2, W.markOf(p)), E.usedUp); }
  { // the pool takes contracts over and has the margin, but not Core's fee as well: the seat is left out and the others are closed
    const { W, p } = start({ user: true, money: 100_000n * U, dials: { lLaunch: 300n } }), mk = W.at(p).market, H = Number(PflOff.headerSize); W.setMarket(mk, { buffer: 1000n * U }); const take = (m: bigint, qty = 3n * U, buys = true) => { const s = W.sit(p, m); ok("EDGE.open", W.fast(s, { buys, qty }, { px: W.markOf(p) })); return s; }, h = take(105n * U); take(5_000n * U, 20n * U, false); walk(W, p, D(72)); W.settle();
    const m = core.parseMarket(W.data(mk)), lp = core.parsePortfolio(W.data(p.lp)), pos = lp.legs[0].rawBasis, need = ((pos + 3n * U) * m.markPrice * m.imBps) / 10_000n / U, all = [h.pfl, mk, p.lp, p.rcfg, h.seat, rc.deriveTakerRec(W.rc, p.rcfg, h.pfl)[0]], saved = all.map((k) => W.get(k)!); let left = 0, done = 0, refused = 0;
    for (const has of [0n, 1000n, D(0.2), D(1), D(10)]) for (const extra of [-D(1), 0n, D(0.1), D(0.15), D(0.21), D(0.22), D(0.25), D(3)]) { W.patch(p.lp, (d: Buffer) => d.writeBigUInt64LE(need + extra - lp.totalLockedMm, PflOff.capital)); W.patch(h.pfl, (d: Buffer) => { d.writeBigUInt64LE(0n, PflOff.capital); d.writeBigUInt64LE(has, PflOff.totalLockedMm); d.writeBigUInt64LE(has, H + LegOff.lockedMm); }); W.all(p.src.key, m.markPrice); const r = W.under(p, [h]); if (!r.ok) { refused++; console.log(`EDGE seat ${f(has)} pool ${f(extra)}: ${r.code}`); } else if (closed(r).length) done++; else left++; all.forEach((k, i) => W.set(k, saved[i].data, saved[i].owner, Number(saved[i].lamports))); }
    check("EDGE.never-refused", refused === 0 && done > 5 && left > 5, `${done} closed, ${left} left out, ${refused} refused`); }
});
// ---- money out of a seat with a position: what stays carries it at the pool's leverage, not at Core's; and a pool of priced orders takes no ticket (op 9) ----
section("lever", () => { for (const user of [true, false]) {
  const t = `LEVER.${user ? "user" : "pyth"}`, { W, p } = start({ user, money: 50_000n * U }), lev = user ? 200n : 300n, s = W.sit(p, 5_000n * U), left = () => { const x = core.parsePortfolio(W.data(s.pfl)); return x.capital + x.totalLockedMm; }, down = (keep: bigint) => W.takeOut(s, left() - keep);
  ok(`${t}.open`, W.fast(s, { buys: true, qty: 20n * U }, { px: 100n * U })); W.settle(); const im = (1_000_000n + lev - 1n) / lev, need = (2_000n * U * im + 9_999n) / 10_000n; no(`${t}.far-too-much`, down((2_000n * U * (user ? 25n : 20n)) / 100n), 1025); no(`${t}.one-atom-too-much`, down(need - 1n), 1025); ok(`${t}.exactly`, down(need)); check(`${t}.what-stays`, left() === need, `${f(left())} for ${f(2_000n * U)}`); no(`${t}.not-an-atom-more`, W.takeOut(s, 1n), 1025);
  ok(`${t}.close`, W.exit(s, 100n * U)); W.settle(); ok(`${t}.everything-after-the-close`, W.takeOut(s, core.parsePortfolio(W.data(s.pfl)).capital)); check(`${t}.nothing-left`, left() === 0n && W.conserved());
  if (!user) { // a report of the risk key lowers the leverage in force to 2 (only pools on public feeds have one)
    const z = W.sit(p, 5_000n * U); ok(`${t}.report.open`, W.fast(z, { buys: true, qty: 20n * U }, { px: 100n * U })); W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(100n, 392); b.writeBigUInt64LE(W.slot, 416); }); no(`${t}.report`, W.takeOut(z, W.money(z.pfl) - 900n * U), 1025); ok(`${t}.report.inside`, W.takeOut(z, W.money(z.pfl) - 1_001n * U)); }
} { const { W, p } = start({ user: true }); no("LEVER.no-ticket", W.send(rc.feedCheck(W.rc, { cfg: p.rcfg, market: p.l.market.publicKey, relayCfg: p.l.oracleCfg.publicKey, feed: p.src.key })), 1040); } });
// ---- whoever may stop a market stops its openings in the same slot; closing goes on ----
section("shut", () => { for (const user of [false, true]) {
  const { W, p } = start({ user }), t = `SHUT.${user ? "user" : "pyth"}`, s = W.sit(p, 5_000n * U), px = 100n * U, go = { buys: true, qty: U }, open = () => W.fast(s, go, { px }), base = W.seatOf(s).restBase, relay = p.l.oracleCfg.publicKey, g = user ? W.registrar : W.owner_; ok(`${t}.long`, W.fast(s, { buys: true, qty: 5n * U }, { px }));
  const rest = (o: any) => W.fast(s, { qty: U, rest: true, last: W.slot + 1_000n, ...o }, { px }), halt = (on: boolean) => W.must(fr.setHalt(W.relay, { cfg: relay, guardian: g.publicKey, halt: on }), [g]);
  halt(true); no(`${t}.halted`, open(), 1034); no(`${t}.halted-resting`, rest({ buys: true, seq: base }), 1034); ok(`${t}.halted-stop-loss`, rest({ buys: false, ro: true, seq: base + 1n })); halt(false); ok(`${t}.goes-on`, open());
  no(`${t}.other-source`, W.fast(s, go, { px, source: user ? W.newFeed(NO_CAP / 100n) : W.pyth().src.key }), 1033);
  if (user) {
    const feed = p.src.key, set = W.set_, low = (capUsd: bigint) => W.must(PF.lowerCap(W.pf, { feed, set, signer: W.pfGuardian.publicKey, capUsd }), [W.pfGuardian]), pause = (on: boolean) => W.must(PF.setPause(W.pf, { signer: W.pfGuardian.publicKey, feeds: [feed], on }), [W.pfGuardian]);
    pause(true); no(`${t}.paused`, open(), 1034); no(`${t}.paused-resting`, rest({ buys: true, seq: base + 2n }), 1034); ok(`${t}.paused-close`, W.fast(s, { buys: false, qty: U, ro: true }, { px })); pause(false); W.all(feed, px); ok(`${t}.after-the-pause`, open());
    low(1_000n * U); ok(`${t}.inside-the-feeds-own-limit`, open()); low(500n * U); no(`${t}.the-lower-limit-counts`, open(), E.full); low(0n); no(`${t}.limit-0`, open(), E.full); no(`${t}.limit-0-resting`, rest({ buys: true, seq: base + 3n }), E.full); ok(`${t}.limit-0-close`, W.exit(s, px));
  } else {
    const [far, last] = [0, 1].map(() => { const x = W.sit(p, 5_000n * U); ok(`${t}.another`, W.fast(x, { buys: true, qty: 5n * U }, { px })); return x; });
    const idx = W.data(relay)[346]; W.must(fr.retireSource(W.relay, { registrar: W.registrar.publicKey, idx }), [W.registrar]); no(`${t}.retired`, open(), 1034); no(`${t}.retired-resting`, rest({ buys: true, seq: base + 2n }), 1034); ok(`${t}.retired-stop-loss`, rest({ buys: false, ro: true, seq: base + 3n })); ok(`${t}.retired-close`, W.exit(s, px));
    // the mark stands for good. The token falls to a tenth: whoever the pool holds the other side of gets out at that price, everybody else in Core's wind-down
    ok(`${t}.retired-far-price`, W.exit(far, px / 10n)); W.wait(Number(W.of(p.l.market.publicKey, "maxStaleness")) + 1); const at = { market: p.l.market.publicKey, portfolio: last.pfl };
    ok(`${t}.retired-wind-down`, W.send([core.startWindDown(W.core, at), W.refreshIx(last as any), core.clearDeadLeg(W.core, at)])); check(`${t}.retired-everybody-gets-out`, W.size(p, last) === 0n && W.money(last.pfl) >= D(4_990), `${W.size(p, last)}, ${f(W.money(last.pfl))}`);
  }
} });
// ---- outside of the band, below margin ----
section("margin", () => {
  const { W, p, z } = start({ terms: { maxMoveBps: 40n } }), s = W.sit(p, 5_000n * U); ok("MAR.long", W.fast(s, { buys: true, qty: 50n * U }, { px: 100n * U })); W.settle(); const l0 = W.money(p.lp);
  // a fall of 10 % that the mark does not show yet: the pool holds the other side, so he gets out at once, at the new price
  ok("MAR.out-at-once-in-a-fall", W.exit(s, 90n * U)); W.settle(); check("MAR.pool-keeps-it", W.money(p.lp) - l0 >= D(499), `pool ${f(W.money(p.lp) - l0)}`); void z;
});
// ---- seats below their maintenance margin, several in one transaction (op 22) ----
// ---- the source is lifted just before every op 22, and what a broke seat leaves behind (gem-attack-closed-1225, NOTE-1) ----
section("dex", () => { // the closed dex signs for a pool and for a seat; each has its own row, so that a program that forgets one is named
  const W = new OrderWorld(), t = (id: string, g: () => boolean) => { let r = false, why = ""; try { r = g(); } catch (e: any) { why = String(e?.message ?? e).slice(0, 200); } check(id, r, why); }; let p: GPool | undefined, s: Seat | undefined;
  t("DEX.a-pool-opens", () => { p = W.user(10_000n * U); return core.parsePortfolio(W.data(p.lp)).dex.equals(W.dex); });
  t("DEX.a-seat-opens", () => { s = W.sit(p!, 500n * U); return core.parsePortfolio(W.data(s.pfl)).dex.equals(W.dex); });
  t("DEX.it-trades", () => W.fast(s!, { buys: true, qty: U }, { px: 100n * U }).ok);
});
section("bounce", () => {
  const thin = (lone: boolean, other = 80n * U, qty = 80n * U, buffer = 1_000n) => { // a long at a fifth of its value in margin, a short of the same person or of nobody
    const W = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), m = W.at(p).market, l = W.sit(p, 20_000n * U), s = W.sit(p, 20_000n * U); W.donate(24, m, buffer * U);
    if (!lone) ok("BOUNCE.short", W.fast(s, { buys: false, qty: other }, { px: 100n * U })); ok("BOUNCE.long", W.fast(l, { buys: true, qty }, { px: 100n * U })); ok("BOUNCE.thin", W.takeOut(l, W.money(l.pfl) - (qty * 205n) / 10n)); return { W, p, m, l, s };
  }, view = (W: OrderWorld, m: PublicKey) => core.parseMarket(W.data(m));
  for (const [id, dust] of [["buffer", 0n], ["market", 1_000n]] as const) { // the keeper comes at every step, and just before it the source is 8 % and more above the mark
    const { W, p, m, l } = dust ? thin(false, 2n * U, 2n * U, 5_000n) : thin(false); if (dust) ok("BOUNCE.dust", W.fast(W.sit(p, 10n * U), { buys: false, qty: dust }, { px: 100n * U })); const b0 = view(W, m).buffer; let n = 0;
    for (let i = 0; i < 60 && W.size(p, l) !== 0n; i++) { W.step(p, 60n * U, 12); W.wait(2); W.all(p.src.key, (W.markOf(p) * 118n) / 100n); n++; W.under(p, [l]); W.wait(1); W.all(p.src.key, 60n * U); }
    check(`BOUNCE.${id}.closed-with-money-left`, W.size(p, l) === 0n && W.money(l.pfl) > 0n, `after ${n}, left ${f(W.money(l.pfl))}`); check(`BOUNCE.${id}.buffer-pays-nothing`, view(W, m).buffer === b0, `${f(b0)} -> ${f(view(W, m).buffer)}`); check(`BOUNCE.${id}.market-goes-on`, view(W, m).status === 0 && W.conserved());
  }
  for (const lone of [true, false]) { // nobody comes until the seat is broke: the other side is worth no contract any more, and Core takes no trade while its units are there
    const { W, p, m, l, s } = thin(lone, 10n * U, 10n * U), id = `DEAD-UNITS.${lone ? "pool" : "seat"}`; for (let i = 0; i < 60 && W.markOf(p) > 77n * U; i++) W.step(p, 70n * U, 12); W.wait(2); W.all(p.src.key, W.markOf(p)); ok(`${id}.op22`, W.under(p, [l]));
    const v = view(W, m); check(`${id}.left`, v.status === 0 && v.oiShort === 0n && v.rawBasisShort === 10n * U, `${v.status} ${v.oiShort} ${v.rawBasisShort}`); const n = W.sit(p, 1_000n * U), open = () => W.fast(n, { buys: true, qty: U }, { px: W.markOf(p) });
    if (lone) { const r = open(); ok(`${id}.the-next-order-clears-the-pool`, r); check(`${id}.gone`, view(W, m).rawBasisShort === U && W.size(p, { pfl: p.lp }) === -U, `${view(W, m).rawBasisShort}`); console.log(`an order that clears first: ${r.cu} CU`); }
    else { no(`${id}.no-order`, open(), "ArithmeticOverflow"); ok(`${id}.anybody-clears-the-seat`, W.send([W.refreshOf(s.pfl), core.clearDeadLeg(W.core, { market: m, portfolio: s.pfl })])); ok(`${id}.then-it-goes-on`, open()); }
  }
});
section("under", () => { for (const user of [false, true]) {
  const t = `UNDER.${user ? "user" : "pyth"}`, mk = (money = 100_000n * U, buffer = 1_000n * U) => { const x = start({ user, money, terms: user ? {} : { maxMoveBps: 40n }, dials: user ? { lLaunch: 300n } : {} }); x.W.setMarket(x.W.at(x.p).market, { buffer }); return x; }, low = user ? D(72) : D(68.3), of = (W: OrderWorld, p: GPool, k: any) => W.of(p.l.market.publicKey, k);
  const take = (W: OrderWorld, p: GPool, money: bigint, qty = 3n * U, buys = true) => { const s = W.sit(p, money), r = W.fast(s, { buys, qty }, { px: W.markOf(p) }); if (!r.ok) ok(`${t}.open-${f(money)}`, r); return s; };
  const pay = (W: OrderWorld, s: Seat, m: bigint) => W.must(W.payIx(6, s.pfl, s.kp.publicKey, W.token(s.kp.publicKey, m), m), [s.kp]), cap = (W: OrderWorld, s: { pfl: PublicKey }) => core.parsePortfolio(W.data(s.pfl)).capital, agg = (W: OrderWorld, p: GPool) => W.data(p.rcfg).readBigUInt64LE(440);
  { // five seats in one transaction: under, topped up, without a position, broke, fine
    const { W, p } = mk(), gift = take(W, p, 105n * U), none = W.sit(p, 100n * U), broke = take(W, p, 105n * U), fine = take(W, p, 210n * U); walk(W, p, user ? 90n * U : 95n * U); const thin = take(W, p, user ? D(94.5) : D(99.75)), all = [thin, gift, none, broke, fine], quiet = W.under(p, all);
    ok(`${t}.nothing-to-do-is-no-error`, quiet); check(`${t}.and-does-nothing`, closed(quiet).length === 0 && all.every((s) => s === none || W.size(p, s) === 3n * U));
    for (let i = 0; i < 2500 && W.markOf(p) !== D(64.4); i++) W.step(p, D(64.4)); pay(W, gift, 50n * U); W.money(thin.pfl); const mark = W.markOf(p), was = W.money(thin.pfl), lp0 = W.money(p.lp), a0 = agg(W, p), n0 = W.seatOf(thin).seq, wait = W.signed(thin, { buys: true, qty: U, last: W.slot + 1000n });
    const r = W.under(p, all), px = mark - (mark * of(W, p, "liqFeeBps")) / 10_000n, e = closed(r); ok(`${t}.closed`, r); console.log(`${t}: 5 seats, ${r.cu} CU, ${r.bytes} B`);
    check(`${t}.says-which`, e.some((x) => x[1] === 1n && x[2] === px && x[3] === 3n * U && x[4] === id8(thin)), JSON.stringify(e, (_, v) => `${v}`)); check(`${t}.closed-whole`, W.size(p, thin) === 0n && W.recOf(p, thin.pfl) === 0n && agg(W, p) === a0 - BigInt(e.length) * 3n * U && e.length === 2, `sum of records ${f(a0)} -> ${f(agg(W, p))}`);
    check(`${t}.costs-the-fee`, was - W.money(thin.pfl) <= (3n * U * (mark - px)) / U + 2n && was > W.money(thin.pfl), `paid ${f(was - W.money(thin.pfl))} of ${f(was)}, left ${f(cap(W, thin))}`); check(`${t}.the-pool-gets-it`, W.money(p.lp) - lp0 >= was - W.money(thin.pfl) - 2n, f(W.money(p.lp) - lp0));
    check(`${t}.broke-in-the-same-one`, e.some((x) => x[1] === 2n && x[4] === id8(broke)) && W.size(p, broke) === 0n && W.recOf(p, broke.pfl) === 0n && cap(W, broke) === 0n); check(`${t}.the-others-keep-theirs`, W.size(p, gift) === 3n * U && W.size(p, fine) === 3n * U && W.seatOf(none).seq === none.first);
    check(`${t}.next-number`, W.seatOf(thin).seq === n0 + 1n); no(`${t}.an-older-order-is-dead`, W.by(W.pushers[0], [wait, ...W.fresh_(p, thin), W.fillIx(thin, { px: mark })], W.pushers.slice(0, 2)), E.usedUp); ok(`${t}.again-is-no-error`, W.under(p, all));
    ok(`${t}.money-out`, W.takeOut(thin, cap(W, thin))); W.settle();
  }
  { // broke: Core Op 12 inside of it; the buffer pays, the record goes
    const { W, p } = mk(), broke = [take(W, p, 105n * U), take(W, p, 105n * U)], thin = take(W, p, 150n * U); W.must(W.payIx(6, p.lp, W.pushers[0].publicKey, W.token(W.pushers[0].publicKey, U), U), [W.pushers[0]]); const deep = D(62); for (let i = 0; i < 2500 && W.markOf(p) !== deep; i++) W.step(p, deep);
    const r = W.under(p, [broke[0], thin, broke[1]]), e = closed(r); ok(`${t}.broke`, r); console.log(`${t}: broke ${r.cu} CU`); check(`${t}.broke-by-op-12`, e.filter((x) => x[1] === 2n).length === 2 && broke.every((s) => W.size(p, s) === 0n && W.recOf(p, s.pfl) === 0n && cap(W, s) === 0n && W.seatOf(s).seq === s.first + 2n), JSON.stringify(e, (_, v) => `${v}`)); if (user) check(`${t}.broke-looks-at-the-book`, W.data(p.rcfg).readBigUInt64LE(400) === W.markOf(p)); W.settle();
  }
  { // broke at the mark, and the source has jumped to where the seat would be fine: closed all the same, on a public feed too, where the floor of a user's market does not apply
    const { W, p } = mk(), s = take(W, p, 105n * U); W.must(W.payIx(6, p.lp, W.pushers[0].publicKey, W.token(W.pushers[0].publicKey, U), U), [W.pushers[0]]); const deep = D(62); for (let i = 0; i < 2500 && W.markOf(p) !== deep; i++) W.step(p, deep); W.wait(1); if (user) W.all(p.src.key, 2n * deep); else W.post(p.src, 2n * deep);
    const r = W.under(p, [s]); ok(`${t}.broke-and-bounced`, r); check(`${t}.broke-and-bounced.closed`, closed(r)[0]?.[1] === 2n && W.size(p, s) === 0n && W.recOf(p, s.pfl) === 0n, JSON.stringify(closed(r), (_, v) => `${v}`));
  }
  { // no buffer: the first broke one ends the market (Core's rule); the rest of the list is left out, not refused
    const { W, p } = mk(100_000n * U, 0n), broke = [take(W, p, 105n * U), take(W, p, 105n * U)]; for (let i = 0; i < 2500 && W.markOf(p) !== D(62); i++) W.step(p, D(62)); const r = W.under(p, broke); ok(`${t}.no-buffer`, r); check(`${t}.the-market-ends`, closed(r).length === 1 && W.size(p, broke[1]) === 3n * U && core.parseMarket(W.data(W.at(p).market)).status !== 0);
  }
  { // a jump that the mark does not show yet: he pays the new price, up to all he has, and never more; as in a normal close
    const { W, p } = mk(), a = take(W, p, 105n * U), b = take(W, p, 105n * U); walk(W, p, low); W.wait(1); if (user) W.all(p.src.key, low / 2n); else W.post(p.src, low / 2n); const lp0 = W.money(p.lp), had = W.money(a.pfl), r = W.under(p, [a]); ok(`${t}.jump`, r); W.settle();
    check(`${t}.jump-is-his-loss`, W.size(p, a) === 0n && W.money(a.pfl) <= 3n, `left ${f(W.money(a.pfl))} of ${f(had)}`); check(`${t}.jump-to-the-pool`, W.money(p.lp) - lp0 >= had - 3n, f(W.money(p.lp) - lp0)); void b;
    const w = mk(), c = take(w.W, w.p, 105n * U); walk(w.W, w.p, low); const small = low - low / 100n, m0 = w.W.money(c.pfl); w.W.wait(1); if (user) w.W.all(w.p.src.key, small); else w.W.post(w.p.src, small); const q = w.W.under(w.p, [c]); ok(`${t}.small-jump`, q); check(`${t}.at-the-source`, closed(q)[0]?.[2] === small && m0 - w.W.money(c.pfl) <= (3n * (low - small)) + 2n, `${closed(q)[0]?.[2]}`);
    const y = mk(), d = take(y.W, y.p, 105n * U), mid = user ? D(74) : low; walk(y.W, y.p, mid); y.W.wait(1); if (user) y.W.all(y.p.src.key, mid * 2n); else y.W.post(y.p.src, mid * 2n); const u = y.W.under(y.p, [d]); ok(`${t}.source-above`, u); check(`${t}.a-price-that-is-over-costs-nobody-the-position`, closed(u).length === 0 && y.W.size(y.p, d) === 3n * U); y.W.wait(1); const near = mid + mid / 1000n; if (user) y.W.all(y.p.src.key, near); else y.W.post(y.p.src, near); const u2 = y.W.under(y.p, [d]); ok(`${t}.source-a-little-above`, u2); check(`${t}.not-better-than-the-mark`, closed(u2)[0]?.[2] === mid - (mid * of(y.W, y.p, "liqFeeBps")) / 10_000n);
  }
  { // a short
    const { W, p } = mk(), s = take(W, p, 105n * U, 3n * U, false), high = user ? D(123) : D(129); walk(W, p, high); const m = W.money(s.pfl), r = W.under(p, [s]); ok(`${t}.short`, r); const px = closed(r)[0]?.[2]; check(`${t}.short-pays-more`, px !== undefined && px >= high && px - high <= (high * of(W, p, "liqFeeBps")) / 10_000n + 1n && W.size(p, s) === 0n, `${px}, had ${f(m)}`);
    const w = mk(), j = take(w.W, w.p, 105n * U, 3n * U, false); walk(w.W, w.p, high); w.W.wait(1); if (user) w.W.all(w.p.src.key, high * 2n); else w.W.post(w.p.src, high * 2n); const q = w.W.under(w.p, [j]); ok(`${t}.short-jump`, q); check(`${t}.short-jump-is-his-loss`, w.W.size(w.p, j) === 0n && w.W.money(j.pfl) <= 3n, f(w.W.money(j.pfl))); const v = mk(), i = take(v.W, v.p, 105n * U, 3n * U, false), top = user ? D(121.5) : high; walk(v.W, v.p, top); v.W.wait(1); if (user) v.W.all(v.p.src.key, top / 2n); else v.W.post(v.p.src, top / 2n); ok(`${t}.short-source-below`, v.W.under(v.p, [i])); check(`${t}.short-is-left-too`, v.W.size(v.p, i) === -3n * U);
    if (user) for (const buys of [true, false]) { // under Core's own margin at the mark no other price saves him: whoever moves the source for a moment would hold every seat open until it is broke
      const at = buys ? D(71.8) : D(123.2), { W, p } = mk(), s = take(W, p, 105n * U, 3n * U, buys); walk(W, p, at); W.wait(1); W.all(p.src.key, buys ? at * 2n : at / 2n); const r = W.under(p, [s]), e = closed(r)[0], fee = of(W, p, "liqFeeBps"); ok(`${t}.bounced-${buys}`, r); check(`${t}.bounced-${buys}.closed-near-the-mark`, W.size(p, s) === 0n && e?.[1] === 1n && (buys ? at - e[2] : e[2] - at) <= (at * fee) / 10_000n + 1n && W.money(s.pfl) > D(15), `${e?.[2]}, left ${f(W.money(s.pfl))}`);
    }
  }
  { // a position on a cut side that is worth no contract any more: nothing to close (Core Op 13 clears it), and no reason to refuse the others
    const { W, p } = mk(), dust = take(W, p, 105n * U), thin = take(W, p, 105n * U), M = W.at(p).market; walk(W, p, low); W.setMarket(M, { rawBasisLong: of(W, p, "oiLong") * 2n });
    W.patch(dust.pfl, (d) => { d.writeBigUInt64LE(1n, PflOff.headerSize + LegOff.rawBasis); d.writeBigUInt64LE(0n, PflOff.capital); d.writeBigUInt64LE(0n, PflOff.totalLockedMm); d.writeBigUInt64LE(0n, PflOff.headerSize + LegOff.lockedMm); }); void thin; const r = W.under(p, [dust]); ok(`${t}.dust`, r); check(`${t}.dust-is-left-out`, closed(r).length === 0 && core.parsePortfolio(W.data(dust.pfl)).legs.some((l: any) => l.rawBasis === 1n));
  }
  { // the pool holds less than all of them: the largest first, the next one is left out; then a position on the pool's side
    const { W, p } = mk(), big = take(W, p, 350n * U, 10n * U), next = take(W, p, 105n * U), against = take(W, p, 5_000n * U, 9n * U, false); walk(W, p, low); check(`${t}.pool-is-small`, W.size(p, { pfl: p.lp }) < 0n, f(W.size(p, { pfl: p.lp }))); void against;
    const r = W.under(p, [big, next]), e = closed(r); ok(`${t}.pool-smaller`, r); if (user) check(`${t}.the-pool-takes-over`, e.length === 2 && W.size(p, big) === 0n && W.size(p, next) === 0n && W.size(p, { pfl: p.lp }) > 0n, `${e.length} closed, pool ${f(W.size(p, { pfl: p.lp }))}`); else { check(`${t}.only-what-the-pool-holds`, e.length === 1 && W.size(p, big) === 10n * U && W.size(p, { pfl: p.lp }) <= 0n, `${e.length} closed, pool ${f(W.size(p, { pfl: p.lp }))}`); check(`${t}.the-smaller-one-fits`, W.size(p, next) === 0n); }
    const w = mk(), s = take(w.W, w.p, 105n * U), o = take(w.W, w.p, 5_000n * U, 9n * U, false); walk(w.W, w.p, low); check(`${t}.pool-is-long`, w.W.size(w.p, { pfl: w.p.lp }) > 0n); const q = w.W.under(w.p, [s]); ok(`${t}.same-side`, q); if (!user) check(`${t}.the-pool-never-takes-more`, w.W.size(w.p, s) === 3n * U && closed(q).length === 0); else { // on a user's market it does: else the position would go to a wallet that `closeWinner` does not reach
      const band = (low * (of(w.W, w.p, "imBps") - of(w.W, w.p, "mmBps"))) / 10_000n, e1 = closed(q); check(`${t}.the-pool-takes-it`, w.W.size(w.p, s) === 0n && e1.length === 1 && low - e1[0][2] <= band, `at ${e1[0] && f(e1[0][2])}, mark ${f(low)}`);
      const v = mk(), g = take(v.W, v.p, 105n * U); take(v.W, v.p, 5_000n * U, 9n * U, false); const edge = D(75), wide = edge / 10n; walk(v.W, v.p, edge); v.W.wait(1); v.W.all(v.p.src.key, edge / 2n); /* he has more left than the band, so the band sets the price */ const had = v.W.money(g.pfl), r2 = v.W.under(v.p, [g]), e2 = closed(r2); ok(`${t}.the-pool-takes-it-in-a-jump`, r2); check(`${t}.not-outside-of-cores-band`, e2.length === 1 && edge - e2[0][2] <= wide && edge - e2[0][2] >= wide - 2n && v.W.size(v.p, g) === 0n && had > (3n * wide * 11n) / 10n, `at ${e2[0] && f(e2[0][2])}`);
      const z = mk(), h = take(z.W, z.p, 105n * U); take(z.W, z.p, 5_000n * U, 9n * U, false); walk(z.W, z.p, low); z.W.settle(); z.W.patch(z.p.lp, (d) => d.writeBigUInt64LE(0n, PflOff.capital)); const r3 = z.W.under(z.p, [h]); ok(`${t}.a-poor-pool`, r3); check(`${t}.takes-nothing`, closed(r3).length === 0 && z.W.size(z.p, h) === 3n * U); } void o;
  }
  { // a gain that nobody has booked counts, a loss that nobody has booked too
    const { W, p } = mk(), s = take(W, p, 105n * U); walk(W, p, low); const raise = low + low / 20n; for (let i = 0; i < 200 && W.markOf(p) !== raise; i++) W.step(p, raise); const r = W.under(p, [s]); ok(`${t}.unbooked-gain`, r); check(`${t}.unbooked-gain-protects`, W.size(p, s) === 3n * U && closed(r).length === 0);
    for (let i = 0; i < 200 && W.markOf(p) !== low; i++) W.step(p, low); const q = W.under(p, [s]); ok(`${t}.unbooked-loss`, q); check(`${t}.unbooked-loss-counts`, W.size(p, s) === 0n);
  }
  { // the line itself: exactly the maintenance margin is enough, one atom less is not
    const { W, p } = mk(), s = take(W, p, 105n * U), at = low + low / 10n; walk(W, p, at); W.settle(); const mm = core.parsePortfolio(W.data(s.pfl)).totalMm, line = ord.closeLineBps({ book: user, imBps: of(W, p, "imBps"), mmBps: of(W, p, "mmBps") }), worth = (3n * U * at + U - 1n) / U, need = (worth * line + 9_999n) / 10_000n, have = W.money(s.pfl), c0 = cap(W, s); check(`${t}.can-be-set`, have > need && have - mm === c0 && (user ? line === 1_250n && need > mm : need === mm), `${need} of ${have}, Core ${mm}`);
    W.patch(s.pfl, (d) => d.writeBigUInt64LE(need - mm, PflOff.capital)); const a = W.under(p, [s]); ok(`${t}.exactly-enough`, a); check(`${t}.exactly-enough-stays`, W.size(p, s) === 3n * U); if (user) W.patch(s.pfl, (d) => d.writeBigUInt64LE(need - mm - 1n, PflOff.capital)); else W.patch(s.pfl, (d) => { const i = PflOff.headerSize + LegOff.lockedMm; d.writeBigUInt64LE(d.readBigUInt64LE(i) - 1n, i); d.writeBigUInt64LE(d.readBigUInt64LE(PflOff.totalLockedMm) - 1n, PflOff.totalLockedMm); }); const b = W.under(p, [s]); ok(`${t}.one-atom-less`, b); check(`${t}.one-atom-less-goes`, W.size(p, s) === 0n);
  }
  { // an open wish ends with the position; a halted feed changes nothing for closing
    const { W, p } = mk(), s = take(W, p, 105n * U), g = user ? W.registrar : W.owner_; walk(W, p, low); ok(`${t}.wish`, W.ask(s)); W.must(fr.setHalt(W.relay, { cfg: p.l.oracleCfg.publicKey, guardian: g.publicKey, halt: true }), [g]); ok(`${t}.wish-and-halt`, W.under(p, [s])); check(`${t}.the-wish-ends`, !W.seatOf(s).asked && W.size(p, s) === 0n); no(`${t}.nothing-to-settle`, W.settleAsk(s), E.busy);
  }
  { // refused for all: other accounts, the same seat twice, old prices, odd lists
    const { W, p } = mk(), q = user ? W.user() : W.pyth(), s = take(W, p, 105n * U), o = W.sit(q, 100n * U); walk(W, p, low); no(`${t}.seat-of-another-pool`, W.under(p, [s, o]), E.badSeat); no(`${t}.twice`, W.under(p, [s, s]), 109); no(`${t}.pools-own-portfolio`, W.under(p, [{ ...s, pfl: p.lp }]), 109); no(`${t}.anothers-portfolio`, W.under(p, [{ ...s, pfl: take(W, p, 5_000n * U).pfl }]), E.badSeat);
    no(`${t}.other-source`, W.under(p, [s], q.src.key), user ? 964 : 302); const ix = () => ord.closeUnder(W.at(p), { relayCfg: p.l.oracleCfg.publicKey, source: p.src.key, seats: [{ seat: s.seat, portfolio: s.pfl }] }), chg = (id: string, i: number, k: PublicKey, code: number | null) => no(`${t}.${id}`, W.send(withKey(ix(), i, k)), code);
    chg("other-core", 1, SystemProgram.programId, 1020); chg("other-market", 3, W.at(q).market, 1021); chg("other-lp", 4, q.lp, 1021); chg("other-pda", 5, q.rcPda, 1022); chg("other-relay", 6, q.l.oracleCfg.publicKey, 1033); chg("other-record", 10, rc.deriveTakerRec(W.rc, p.rcfg, take(W, p, 5_000n * U).pfl)[0], 1032);
    const none = ix(); none.keys = none.keys.slice(0, 8); no(`${t}.no-seat`, W.send(none), "InvalidInstructionData"); const odd = ix(); odd.keys.push({ pubkey: W.at(q).market, isSigner: false, isWritable: false }); no(`${t}.odd-list`, W.send(odd), "InvalidInstructionData"); for (const i of [0, 9, 10]) { const x = ix(); x.keys[i] = { ...x.keys[i], isWritable: false }; no(`${t}.not-writable-${i}`, W.send(x), "InvalidAccountData"); }
    const rich = take(W, p, 5_000n * U); W.wait(61); if (user) { W.wait(90); no(`${t}.old-source`, W.under(p, [s]), E.notYet); } else { const age = Number(W.data(p.l.oracleCfg.publicKey).readBigUInt64LE(200)); W.wait(Math.ceil(age / 0.4) + 10); no(`${t}.old-source`, W.under(p, [s]), 300); }
    W.wait(Number(of(W, p, "maxStaleness"))); if (user) W.all(p.src.key, low); else W.post(p.src, low); no(`${t}.old-mark`, W.under(p, [s]), 106); no(`${t}.old-mark-judges-nobody`, W.under(p, [rich]), 106); W.step(p, low); ok(`${t}.after-a-new-price`, W.under(p, [s])); check(`${t}.gone`, W.size(p, s) === 0n);
  }
  { // how many fit, and what they cost
    for (const n of [1, 7, 8]) { const { W, p } = mk(), all = Array.from({ length: n }, () => take(W, p, 105n * U)); walk(W, p, low); const r = W.under(p, all); ok(`${t}.${n}-seats`, r); check(`${t}.all-${n}`, all.every((s) => W.size(p, s) === 0n)); console.log(`${t}: ${n} seats, ${r.cu} CU, ${r.bytes} B`); W.settle(); }
  }
  { // a position that the record does not cover: never at the pool's cost
    const { W, p } = mk(), l = take(W, p, 105n * U); W.setRec(p, l.pfl, 2n * U); walk(W, p, low); const q = W.under(p, [l]); ok(`${t}.uncovered`, q); check(`${t}.uncovered-is-left-out`, W.size(p, l) === 3n * U && closed(q).length === 0);
  }
  if (user) { // before Core's line, where a wallet could take the position over
    const { W, p } = mk(), l = take(W, p, 105n * U), liq = W.owner(20_000n * U); walk(W, p, D(75.7)); const m = W.money(l.pfl); ok(`${t}.above-the-line`, W.under(p, [l])); check(`${t}.above-the-line-stays`, W.size(p, l) === 3n * U, `${f(m)} of ${f(3n * W.markOf(p))}`); walk(W, p, D(74.6)); no(`${t}.not-for-a-wallet`, W.coreTake(p, l.pfl, liq, 3n * U), "InvalidAccountData"); ok(`${t}.but-for-the-pool`, W.under(p, [l])); check(`${t}.closed-before-cores-line`, W.size(p, l) === 0n && W.money(l.pfl) > 0n, f(W.money(l.pfl)));
  }
  if (user) { // keeper-sched-1224: 9 of 1,000 dollars and one of 5, a fall of 30 %: the market goes on, because both sides get smaller together
    const { W, p } = mk(), nine = Array.from({ length: 9 }, () => take(W, p, 350n * U, 10n * U)), five = take(W, p, 5n * U, 50_000n); walk(W, p, D(70)); ok(`${t}.crowd-1`, W.under(p, nine.slice(0, 7))); ok(`${t}.crowd-2`, W.under(p, nine.slice(7))); check(`${t}.the-market-goes-on`, nine.every((s) => W.size(p, s) === 0n) && W.size(p, five) === 50_000n); W.step(p, D(70)); ok(`${t}.still-opens`, W.fast(W.sit(p, 1_000n * U), { buys: true, qty: U }, { px: D(70) }));
  }
} });
// ---- forged accounts and instructions ----
section("forge", () => {
  const { W, p } = start(), s = W.sit(p, 5_000n * U), go = { buys: true, qty: U }, q = { px: 100n * U }, two = () => W.pushers.slice(0, 2), thief = Keypair.generate();
  const noop = Keypair.generate().publicKey; W.program(noop, CORE_DIR, "noop.so");
  const run = (first: any[], fill = W.fillIx(s, q)) => W.by(W.pushers[0], [...first, ...(first.length > 1 ? [] : W.fresh_(p, s)), fill], two());
  const other = (data: Buffer) => ({ keys: [], programId: noop, data }) as any;
  const u16 = (b: Buffer, at: number, v: number) => b.writeUInt16LE(v, at);
  // an account that looks like the instructions sysvar, and no signature check at all
  { const unsigned = Buffer.from(W.signed(s, go).data); unsigned.fill(5, 48, 112); const head = Buffer.alloc(4); u16(head, 0, 1); u16(head, 2, 4);
    const ixd = Buffer.alloc(36 + unsigned.length); Ed25519Program.programId.toBuffer().copy(ixd, 2); u16(ixd, 34, unsigned.length); unsigned.copy(ixd, 36);
    const fake = Keypair.generate().publicKey; W.set(fake, Buffer.concat([head, ixd]), noop); const fill = W.fillIx(s, q); fill.keys[12] = { ...fill.keys[12], pubkey: fake };
    no("FORGE.own-instructions-account", run([], fill), E.badOrder);
    no("FORGE.another-program-holds-the-order", run([other(unsigned)]), E.badOrder); }
  // the signature is good, but it is not over what the program reads
  { const d = Buffer.from(W.signed(s, { ...go, signer: thief }).data); s.key.publicKey.toBuffer().copy(d, 16); u16(d, 8, 1); // the runtime takes the key from instruction 1
    const holder = Buffer.alloc(48); thief.publicKey.toBuffer().copy(holder, 16); const ix = { keys: [], programId: Ed25519Program.programId, data: d } as any;
    no("FORGE.key-in-another-instruction", run([ix, other(holder)]), E.badOrder); }
  { const good = Buffer.from(W.signed(s, go).data), d = Buffer.from(good); d.fill(0, 48, 112); u16(d, 4, 1); // the runtime takes the signature from instruction 1
    no("FORGE.signature-in-another-instruction", run([{ keys: [], programId: Ed25519Program.programId, data: d } as any, other(good.subarray(0, 112))]), E.badOrder); }
  { const m = ord.orderMessage(W.order(s, go)); m.write("PLORDER2", 0); no("FORGE.another-kind-of-message", run([Ed25519Program.createInstructionWithPrivateKey({ privateKey: s.key.secretKey, message: m })]), E.badOrder); }
  no("FORGE.no-worst-price", W.fast(s, { buys: false, qty: U, worst: 0n }, q), E.badOrder);
  // other programs and accounts in the places of the pool's
  { const fill = W.fillIx(s, q); fill.keys[1] = { ...fill.keys[1], pubkey: noop }; no("FORGE.other-core", run([W.signed(s, go)], fill), 1020); }
  { const fill = W.fillIx(s, q); fill.keys[4] = { ...fill.keys[4], pubkey: W.owner(100n * U).pfl }; no("FORGE.other-pool-portfolio", run([W.signed(s, go)], fill), 1021); }
  { const copy = Keypair.generate().publicKey; W.set(copy, W.data(s.seat), noop);
    const ix = ord.cancelResting(W.at(p), { seat: copy, signer: s.key.publicKey, restBase: W.seatOf(s).restBase, which: "all" }); ix.data.writeBigUInt64LE(0n, 8); no("FORGE.seat-of-another-program", W.send(ix, [s.key]), E.badSeat); }
  // the seat's portfolio is for this pool only
  { const r2 = W.pyth(), there = { ...s, pool: r2 }; W.must(rc.initRec(W.rc, { cfg: r2.rcfg, payer: W.payer.publicKey, takerPortfolio: s.pfl }), []);
    no("FORGE.seat-in-another-pool", W.by(W.pushers[0], [W.signed(s, go), W.fillIx(there, q)], two()), E.badSeat); }
  // relay, root and pusher set of his own
  const evil = [0, 1, 2].map(() => { const k = Keypair.generate(); W.lamports(k.publicKey, 1e9); return k; }), own = W.newSet(evil);
  const swap = (b: Buffer) => { let n = 0; for (let i = b.indexOf(W.set_.toBuffer()); i >= 0; i = b.indexOf(W.set_.toBuffer(), i + 32)) { own.toBuffer().copy(b, i); n++; } if (!n) throw new Error("no set in this account"); return b; };
  no("FORGE.own-set", W.fast(s, go, { ...q, set: own, keys: evil.slice(0, 2) }), E.badQuote);
  { const g = Keypair.generate().publicKey; W.set(g, swap(Buffer.from(W.data(W.root))), noop); no("FORGE.own-root", W.fast(s, go, { ...q, set: own, root: g, keys: evil.slice(0, 2) }), E.badQuote); }
  { const u = start({ user: true }), t = u.W.sit(u.p, 5_000n * U), bad = [0, 1, 2].map(() => { const k = Keypair.generate(); u.W.lamports(k.publicKey, 1e9); return k; }), mine = u.W.newSet(bad);
    { const g = Keypair.generate().publicKey; u.W.set(g, Buffer.from(u.W.data(u.W.root)), noop); no("FORGE.user.own-root", u.W.fast(t, go, { ...q, root: g }), E.badQuote); no("FORGE.user.blank-root", u.W.fast(t, go, { ...q, root: u.W.fresh(u.W.relay, u.W.data(u.W.root).length).publicKey }), E.badQuote); }
    { const feed = u.p.src.key, was = u.W.data(feed), i = was.indexOf(u.W.set_.toBuffer()); if (i < 0) throw new Error("no set in the feed");
      u.W.patch(feed, (b: Buffer) => { b[i] ^= 1; }); no("FORGE.feed-of-another-set", u.W.fast(t, go, q), 1033); u.W.set(feed, Buffer.concat([was, Buffer.alloc(8)]), u.W.pf); no("FORGE.feed-of-another-size", u.W.fast(t, go, q), 1033); u.W.set(feed, was, u.W.pf); 
      // a feed that was closed: whoever holds its key can put another program's account there, or an empty one
      u.W.set(feed, was, noop); no("FORGE.feed-of-another-program", u.W.fast(t, go, q), 1033); u.W.set(feed, was, u.W.pf); for (const at of [0, 32]) { u.W.patch(feed, (b: Buffer) => b.writeUInt32LE(b.readUInt32LE(at) ^ 1, at)); no(`FORGE.feed-without-its-mark-${at}`, u.W.fast(t, go, q), 1033); u.W.set(feed, was, u.W.pf); } ok("FORGE.the-feed-as-it-was", u.W.fast(t, go, q)); }
    no("FORGE.user.own-set", u.W.fast(t, go, { ...q, set: mine, keys: bad.slice(0, 2) }), E.badQuote);
    const at = u.p.l.oracleCfg.publicKey, b = Buffer.from(u.W.data(at)); let n = 0; for (let i = b.indexOf(u.W.set_.toBuffer()); i >= 0; i = b.indexOf(u.W.set_.toBuffer(), i + 32)) { mine.toBuffer().copy(b, i); n++; }
    const copy = Keypair.generate().publicKey; u.W.set(copy, b, u.W.relay); check("FORGE.user.the-copy-names-his-set", n > 0); no("FORGE.user.own-relay", u.W.fast(t, go, { ...q, relayCfg: copy, set: mine, keys: bad.slice(0, 2) }), 1033);
    { const own = Keypair.generate().publicKey, fb = Buffer.from(u.W.data(u.p.src.key)); for (let i = fb.indexOf(u.W.set_.toBuffer()); i >= 0; i = fb.indexOf(u.W.set_.toBuffer(), i + 32)) mine.toBuffer().copy(fb, i); u.W.set(own, fb, u.W.pf); let k = 0; for (let i = b.indexOf(u.p.src.key.toBuffer()); i >= 0; i = b.indexOf(u.p.src.key.toBuffer(), i + 32)) { own.toBuffer().copy(b, i); k++; } u.W.set(copy, b, u.W.relay); check("FORGE.user.and-his-feed", k > 0); no("FORGE.user.own-relay-and-feed", u.W.fast(t, go, { ...q, relayCfg: copy, set: mine, source: own, keys: bad.slice(0, 2) }), 1033); } }
  // the relay's root on a public feed
  { const good = Buffer.from(W.data(W.root)), g = Keypair.generate().publicKey; W.set(g, Buffer.concat([good, Buffer.alloc(8)]), W.relay); no("FORGE.root-of-another-size", W.fast(s, go, { ...q, root: g }), E.badQuote);
    const i = good.indexOf(p.src.key.toBuffer()); if (i < 0) throw new Error("no feed in the root"); W.patch(W.root, (b: Buffer) => { b[i] ^= 1; }); no("FORGE.entry-of-another-feed", W.fast(s, go, q), 1034); W.patch(W.root, (b: Buffer) => { b[i] ^= 1; }); ok("FORGE.the-root-as-it-was", W.fast(s, go, q)); }
  // the accounts of CloseWinner
  { const u = start({ user: true }), V = u.W, t = V.sit(u.p, 5_000n * U), other = V.user(), old = (() => { V.oldPools = true; const x = V.user(); V.oldPools = false; return x; })();
    const cw = (at: Record<number, PublicKey> = {}, n = 6) => { const ix = ord.closeWinner(V.at(u.p), { seat: t.seat, portfolio: t.pfl }); for (const [i, k] of Object.entries(at)) ix.keys[+i] = { ...ix.keys[+i], pubkey: k }; ix.keys = ix.keys.slice(0, n); return V.send([ix]); };
    const forged = Keypair.generate().publicKey; V.set(forged, V.data(u.p.rcfg), noop); no("FORGE.cw.cfg-of-another-program", cw({ 0: forged }), "IllegalOwner");
    no("FORGE.cw.old-pool", cw({ 0: old.rcfg, 1: old.l.market.publicKey, 2: old.lp }), E.notOrders); no("FORGE.cw.other-market", cw({ 1: other.l.market.publicKey }), 1021); no("FORGE.cw.other-pool-portfolio", cw({ 2: other.lp }), 1021);
    const o = V.sit(other, 5_000n * U); no("FORGE.cw.seat-of-another-pool", cw({ 3: o.seat, 4: o.pfl }), E.badSeat); no("FORGE.cw.five-accounts", cw({}, 5), "InvalidInstructionData"); no("FORGE.cw.record-of-another", cw({ 5: rc.deriveTakerRec(V.rc, u.p.rcfg, o.pfl)[0] }), 1032); no("FORGE.cw.calm", cw(), E.calm);
    const was = V.data(t.pfl); V.set(t.pfl, was, noop); no("FORGE.cw.portfolio-of-another-program", cw(), 1020); V.set(t.pfl, Buffer.concat([was, Buffer.alloc(8)]), V.core); no("FORGE.cw.portfolio-of-another-size", cw(), "InvalidAccountData"); }
});
// ---- one check, one row ----
section("strict", () => {
  const { W, p } = start(), s = W.sit(p, 5_000n * U), x = W.sit(p, 5_000n * U), go = { buys: true, qty: U }, q = { px: 100n * U }, a = () => W.at(p), two = () => W.pushers.slice(0, 2), U100 = 100n * U;
  const unsigned = (ix: any, i: number) => { ix.keys[i] = { ...ix.keys[i], isSigner: false }; return ix; }, MRS = "MissingRequiredSignature";
  const send = (o: any, fill = W.fillIx(s, q)) => W.by(W.pushers[0], [o, ...W.fresh_(p, s), fill], two());
  // the wallet has to sign
  no("STR.unsigned-set-key", W.send(unsigned(ord.setKey(a(), { wallet: s.kp.publicKey, place: 0, key: x.key.publicKey, keyEnd: MAX }), 2)), MRS);
  no("STR.unsigned-withdrawal", W.send(unsigned(ord.seatWithdraw(a(), { wallet: s.kp.publicKey, portfolio: s.pfl, holds: false, dest: x.tok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, amount: U })[0], 2)), MRS);
  { const kp = Keypair.generate(), pfl = Keypair.generate(), mine = Keypair.generate(); W.lamports(kp.publicKey, 1e9); const ixs = W.seatIxs(p, kp, pfl, mine); ixs[ixs.length - 2] = unsigned(ixs[ixs.length - 2], 2);
    ixs.slice(0, 3).forEach((i: any) => i.keys.forEach((k: any) => { if (k.pubkey.equals(kp.publicKey)) { k.isSigner = false; } })); ixs[0] = SystemProgram.transfer({ fromPubkey: W.payer.publicKey, toPubkey: ord.deriveSeat(W.rc, p.rcfg, kp.publicKey)[0], lamports: W.rent(ord.SEAT_SIZE) });
    ixs[3] = core.createProgramAccount({ payer: W.payer.publicKey, account: pfl.publicKey, programId: W.core, space: W.data(s.pfl).length, lamports: 50_000_000 }); ixs[ixs.length - 1] = ord.seatRecord(a(), { payer: W.payer.publicKey, portfolio: pfl.publicKey }); no("STR.unsigned-opening", W.send(ixs, [pfl]), MRS); }
  // an order for one seat is not one for another, with the same key
  { W.must(ord.setKey(a(), { wallet: x.kp.publicKey, place: 1, key: s.key.publicKey, keyEnd: MAX }), [x.kp]);
    no("STR.order-for-another-seat", W.fast(s, { ...go, seat: x.seat }, q), E.badSeat); }
  // prices
  { const seller = W.sit(p, 5_000n * U), at = (buys: boolean, px: bigint) => W.fast(buys ? s : seller, { buys, qty: U }, { px }); no("STR.gap.buy-above", at(true, U100 + D(1) + 1n), E.far); no("STR.gap.sell-below", at(false, U100 - D(1) - 1n), E.far);
    const paid = (id: string, buys: boolean, px: bigint, good: (v: bigint) => boolean) => { const r = at(buys, px), e = ord.fillEvent(r.logs); check(id, r.ok && !!e && good(e.px), `${r.ok ? "landed" : `refused ${r.code}`} at ${e ? f(e.px) : "-"}`); };
    paid("STR.gap.buy-at-the-edge", true, U100 + D(1), (v) => v >= D(101 * 1.002)); paid("STR.gap.sell-at-the-edge", false, U100 - D(1), (v) => v <= D(99 * 0.998));
    paid("STR.buy-not-below-the-mark", true, D(99.5), (v) => v >= D(100.2)); paid("STR.sell-not-above-the-mark", false, D(100.5), (v) => v <= D(99.8));
  }
  { // the spread is rounded against the trader: one atom off the round price
    const t = W.sit(p, 5_000n * U), u = W.sit(p, 5_000n * U), one = (who: any, buys: boolean, px: bigint) => { const e = ord.fillEvent(W.fast(who, { buys, qty: 1_000n }, { px }).logs); return e ? e.px : 0n; };
    const b = one(t, true, U100 + 1n), fee = ((b - U100 - 1n) * 10_000n + (U100 + 1n) / 2n) / (U100 + 1n); check("STR.rounded-up-for-a-buyer", b > 0n && b * 10_000n >= (U100 + 1n) * (10_000n + fee), `${b}, fee ${fee}`);
    const c = one(u, false, U100 - 1n), g = ((U100 - 1n - c) * 10_000n + (U100 - 1n) / 2n) / (U100 - 1n); check("STR.rounded-down-for-a-seller", c > 0n && c * 10_000n <= (U100 - 1n) * (10_000n - g), `${c}, fee ${g}`);
  }
  // two keys change: orders on their way end
  { const t = W.sit(p, 5_000n * U), sign = () => W.signed(t, { ...go, signer: t.kp }), late = (o: any) => W.by(W.pushers[0], [o, W.fillIx(t, q)], two());
    const o = sign(); W.must(ord.setKey(a(), { wallet: t.kp.publicKey, place: 0, key: x.key.publicKey, keyEnd: MAX }), [t.kp]); no("STR.set-key-ends-orders", late(o), E.usedUp);
    no("STR.stranger-cannot-ask", W.ask(t, { signer: Keypair.generate() }), E.notTrader);
    no("STR.unsigned-ask", W.send(unsigned(ord.askClose(a(), { seat: t.seat, signer: t.kp.publicKey, qty: U }), 2)), MRS);
    const before = W.seatOf(t).seq; W.must(ord.askClose(a(), { seat: t.seat, signer: t.kp.publicKey, qty: U }), [t.kp]); W.wait(53); no("STR.unsigned-drop", W.send(unsigned(ord.dropClose(a(), { seat: t.seat, signer: t.kp.publicKey }), 2)), MRS);
    W.must(ord.dropClose(a(), { seat: t.seat, signer: t.kp.publicKey }), [t.kp]); no("STR.a-wish-ends-orders", late(W.signed(t, { ...go, signer: t.kp, seq: before })), E.usedUp); }
  // the window of resting numbers, on a seat that has used none
  { const t = W.sit(p, 5_000n * U), base = W.seatOf(t).restBase, at = (seq: bigint) => W.fast(t, { ...go, seq, rest: true, last: W.slot + 1000n }, q); no("STR.rest.number-64-of-a-fresh-seat", at(base + 64n), E.usedUp); no("STR.rest.number-before-of-a-fresh-seat", at(base - 1n), E.usedUp); }
  // cancel
  { const base = W.seatOf(s).restBase, rest = (i: bigint) => W.signed(s, { ...go, seq: base + i, rest: true, last: W.slot + 1000n }), filled = rest(2n); ok("STR.resting", send(filled)); ok("STR.cancel-another", W.cancel(s, [base + 3n])); no("STR.filled-stays-filled", send(filled), E.usedUp);
    no("STR.unsigned-cancel", W.send(unsigned(ord.cancelResting(a(), { seat: s.seat, signer: s.kp.publicKey, restBase: base, which: [base + 4n] }), 2)), MRS); }
  // a price that no token has, from the pushers themselves
  { const t = W.sit(p, 5_000n * U); ok("STR.long", W.fast(t, go, q)); W.settle(); no("STR.absurd-price", W.exit(t, ord.MAX_PRICE + 1n), E.badQuote); }
  // the ask, at its edges
  { const t = W.sit(p, 5_000n * U), bid = () => { W.must(W.refreshOf(t.pfl)); W.ask(t); return W.ts; }; ok("STR.ask.long", W.fast(t, { buys: true, qty: 10n * U }, q)); W.settle();
    let t0 = bid(); W.clock(W.slot + 53n, t0 + 21n); no("STR.ask.over-after-20-s", W.settleAsk(t, W.pythAt(p, U100, t0 + 12n)), E.notYet); W.must(ord.dropClose(a(), { seat: t.seat, signer: t.key.publicKey }), [t.key]);
    t0 = bid(); W.wait(30); no("STR.ask.first-price-before-the-delay-is-over", W.settleAsk(t, W.pythAt(p, U100, t0 + 11n, t0 - 1n)), E.notYet); W.wait(23); W.must(ord.dropClose(a(), { seat: t.seat, signer: t.key.publicKey }), [t.key]);
    t0 = bid(); W.wait(30); W.settle(); const m = W.money(t.pfl); ok("STR.ask.price-above-the-mark", W.settleAsk(t, W.pythAt(p, D(101), t0 + 12n))); W.settle(); check("STR.ask.no-better-than-the-mark", W.money(t.pfl) - m <= 0n && W.size(p, t) === 0n, `won ${f(W.money(t.pfl) - m)}`); }
  // open interest on the short side
  { const u = start({ user: true }), t = u.W.sit(u.p, 50_000n * U), cap = 2_000n * U; ok("STR.short.inside", u.W.fast(t, { buys: false, qty: 10n * U }, { px: U100, cap })); no("STR.short.outside", u.W.fast(t, { buys: false, qty: 10n * U }, { px: U100, cap }), E.full); }
});
// ---- three prices, where the set wants three ----
section("three", () => {
  const { W, p } = start(), s = W.sit(p, 5_000n * U), go = { buys: true, qty: U }, U100 = 100n * U;
  W.patch(W.set_, (b: Buffer) => b.writeBigUInt64LE(3n, 8)); const all = [0, 1, 2];
  ok("K3.three", W.fast(s, go, { px: U100, idx: all })); no("K3.two-are-not-enough", W.fast(s, go, { px: U100 }), E.badQuote);
  no("K3.third-apart", W.fast(s, go, { px: [U100, U100, D(100.6)], idx: all }), E.apart);
  no("K3.third-is-the-worst", W.fast(s, { ...go, worst: D(100.5) }, { px: [U100, U100, D(100.4)], idx: all }), E.worstPrice);
  no("K3.third-twice", W.fast(s, go, { px: U100, idx: [0, 1, 1] }), 109); no("K3.third-before-the-second", W.fast(s, go, { px: U100, idx: [0, 2, 1] }), E.badQuote);
});
void TOKEN; void PublicKey; void NO_CAP;
finish("orders");
