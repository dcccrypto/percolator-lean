/**
 * A close on the chain without the price servers (ops 15, 16, 17), as its owner lives it: filled at a price from after the wish, and nobody takes the wish back while a
 * price can still fill it. And op 14: no opening while the feed is silent. docs/pool-orders.md, "The two ways". Rows that failed on the program before: marked (red).
 * ONLY=section,.. runs some of them.
 */
import { PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as fr from "../../client/feedrelay.js";

const E = ord.OERR, f = (x: bigint | number) => (Number(x) / 1e6).toFixed(2), PLENTY = 100_000n * U, P0 = 100n * U, ALL = (1n << 64n) - 1n, ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean);
const section = (name: string, g: () => void) => { if (ONLY.length && !ONLY.includes(name)) return; try { g(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 1200)); } };
const ok = (id: string, s: any) => check(id, s.ok, s.ok ? "landed" : `REFUSED ${s.code}\n${s.logs.slice(-6).join("\n")}`), no = (id: string, s: any, code: number) => check(id, !s.ok && s.code === code, s.ok ? "LANDED" : `refused ${s.code} (want ${code})`);
const newKey = (W: any, p: GPool, s: Seat, place = 3) => W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place, key: undefined, keyEnd: 0n }), [s.kp]);
/** the pool is at its stop, so op 21 works */
const stop = (W: any, p: GPool) => W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(W.money(p.lp), 392); b.writeBigUInt64LE(W.markOf(p), 400); b.writeBigUInt64LE(W.slot, 408); });
/** a pool, a long of 10 at 100 and a small position on both sides, so that the mark moves */
const start = (pyth = false) => { const W: any = new OrderWorld(), p: GPool = pyth ? W.pyth() : W.user(50_000n * U), z = [W.sit(p, 1_000n * U), W.sit(p, 1_000n * U)]; z.forEach((s: Seat, i) => W.must !== undefined && ok("start.seed", W.fast(s, { buys: i === 0, qty: U }, { px: P0 })));
  const s: Seat = W.sit(p, PLENTY); ok("start.long", W.fast(s, { buys: true, qty: 10n * U }, { px: P0 })); W.settle(); return { W, p, s }; };

/** The robots as they are (keeper, src/lean/price): each posts every 10 s, a third of that apart, the mean of what it saw in 23 s, and the post lands 1.2 s after it was made. A slot is
 *  0.24 s, as on devnet. Seconds of the chain: whole ones. `token(t)`: the price at second `t` from the start. */
const robots = (W: any, p: GPool, token: (t: number) => bigint) => {
  const s0 = W.slot, ts0 = W.ts, at = (slot: bigint) => Number(slot - s0) * 0.24, mean = (t: number) => { let x = 0n; for (let i = 0; i < 46; i++) x += token(t - i / 2); return x / 46n; };
  return { now: () => at(W.slot), step: (settle?: () => any) => { W.clock(W.slot + 1n, ts0 + BigInt(Math.floor(Number(W.slot + 1n - s0) * 0.24))); const n = Number(W.slot - s0), i = [0, 14, 28].indexOf(n % 42);
    if (i >= 0) W.posts(p.src.key, [0, 1, 2].map((j) => (j === i ? mean(at(W.slot) - 1.2) : null))); if (n % 5 === 0) W.send(W.priceIxs(p.l)); return settle?.(); } };
};

// ---- 1. Whoever asks after a fall gets the price from after it ----
section("fall", () => { for (const [fall, red] of [[0, false], [2, true], [3, true]] as const) {
  const { W, p, s } = start(), T = 60, low = (P0 * BigInt(100 - fall)) / 100n, r = robots(W, p, (t) => (t < T ? P0 : low)), id = `WISH.fall-${fall}${red ? ".(red)" : ""}`; W.settle();
  while (r.now() < T + 1) r.step(); W.settle(); const m0 = W.money(s.pfl); ok(`${id}.asks`, W.ask(s)); const t0 = W.slot, mark = W.markOf(p); let got: any; for (let i = 0; i < 400 && !got?.ok; i++) got = r.step(() => { const x = W.settleAsk(s); return x.ok && W.size(p, s) === 0n ? x : null; });
  ok(`${id}.filled`, got ?? { ok: false, code: "never", logs: [] }); W.settle(); const ev = (got.logs as string[]).filter((l) => /^Program log: 0xab, /i.test(l)).map((l) => l.slice(13).split(", ").map((x) => BigInt(x)))[0], px = ev[2];
  check(`${id}.at-most-half-a-per-cent-better-than-the-token`, px <= (low * 1005n) / 1000n, `filled at ${f(px)}, ${W.slot - t0} slots after the wish; the token stands at ${f(low)}, the mark stood at ${f(mark)}; the owner lost ${f(m0 - W.money(s.pfl))}`);
} });

// ---- 2. The slots themselves ----
section("slots", () => {
  for (const [n, fills] of [[15, false], [110, false], [129, false], [130, true], [200, true], [320, true]] as const) { const { W, p, s } = start(); ok(`WISH.post-at-${n}.asks`, W.ask(s)); W.wait(n); W.all(p.src.key, P0); const x = W.settleAsk(s); // the post lands in this slot
    if (fills) { ok(`WISH.post-at-${n}.fills`, x); check(`WISH.post-at-${n}.closed`, W.size(p, s) === 0n && !W.seatOf(s).asked); } else no(`WISH.post-at-${n}.does-not-fill`, x, E.notYet); }
  { const { W, p, s } = start(); ok("WISH.two-posts.asks", W.ask(s)); W.wait(129); W.all(p.src.key, P0); W.wait(1); W.posts(p.src.key, [P0, null, null]); no("WISH.one-post-from-after-is-not-enough", W.settleAsk(s), E.notYet); W.wait(1); W.posts(p.src.key, [null, P0, null]); ok("WISH.two-are", W.settleAsk(s)); }
  { const { W, p, s } = start(); ok("WISH.over.asks", W.ask(s)); W.wait(321); W.all(p.src.key, P0); no("WISH.nothing-fills-it-after-320-slots", W.settleAsk(s), E.notYet); ok("WISH.over.goes", W.drop(s)); check("WISH.over.free", !W.seatOf(s).asked && W.size(p, s) === 10n * U); ok("WISH.over.trades-again", W.fast(s, { buys: false, qty: U, ro: true }, { px: P0 })); }
  { const { W, p, s } = start(); ok("WISH.worst.asks", W.ask(s, { worst: (P0 * 99n) / 100n })); W.wait(130); W.all(p.src.key, (P0 * 97n) / 100n); ok("WISH.worst.settled", W.settleAsk(s)); check("WISH.the-worst-price-holds-and-frees-the-seat", W.size(p, s) === 10n * U && !W.seatOf(s).asked); }
});

// ---- 3. Nobody takes a wish back while a price can still fill it ----
section("back", () => {
  for (const slots of [0, 14, 15, 60, 100, 129, 130, 200, 320, 321]) for (const how of ["key", "drop"] as const) { const over = slots === 321, { W, p, s } = start(), id = `WISH.back.${how}-at-${slots}`; ok(`${id}.asks`, W.ask(s)); const a = W.seatOf(s); W.wait(slots);
    if (how === "key") ok(`${id}.lands`, newKey(W, p, s)); else if (over) ok(`${id}.lands`, W.drop(s)); else no(`${id}.refused`, W.drop(s), E.notYet);
    const k = W.seatOf(s); check(`${id}.${over ? "gone" : "still-asked"}`, over ? !k.asked : k.asked && k.askQty === ALL && k.askSlot === a.askSlot, `asked ${k.asked}`);
    if (!over && slots <= 200) { W.wait(Math.max(130 - slots, 0)); W.all(p.src.key, P0); ok(`${id}.filled-later`, W.settleAsk(s)); check(`${id}.closed`, W.size(p, s) === 0n); } }
  // the slots pass but the chain's clock hangs, and the other way round: both have to be over
  { const { W, s } = start(); ok("WISH.back.clock-hangs.asks", W.ask(s)); const t = W.ts; W.clock(W.slot + 400n, t + 20n); no("WISH.back.slots-alone-do-not-free-it", W.drop(s), E.notYet); W.clock(W.slot, t + 21n); ok("WISH.back.both-do", W.drop(s)); }
  { const { W, s } = start(); ok("WISH.back.chain-stands.asks", W.ask(s)); W.clock(W.slot + 1n, W.ts + 18_000n); no("WISH.back.seconds-alone-do-not-free-it", W.drop(s), E.notYet); }
  { const { W, p, s } = start(); ok("WISH.back.two-keys.asks", W.ask(s)); W.wait(100); ok("WISH.back.two-keys.first", newKey(W, p, s)); check("WISH.back.two-keys.near-only", W.seatOf(s).asked && W.data(s.seat)[7] === 1); W.wait(221); ok("WISH.back.two-keys.second", newKey(W, p, s, 2)); check("WISH.back.two-keys.nothing-of-it-is-left", !W.seatOf(s).asked && W.seatOf(s).askQty === 0n && W.data(s.seat)[7] === 0); }
  // on our robots' markets the two accounts of the market shorten nothing
  { const { W, p, s } = start(); ok("WISH.back.relay.asks", W.ask(s)); W.wait(100); no("WISH.back.naming-the-relay-shortens-nothing", W.drop(s, s.key, p.l.oracleCfg.publicKey), E.notYet); W.wait(221); ok("WISH.back.naming-it-does-no-harm", W.drop(s, s.key, p.l.oracleCfg.publicKey)); }
});

// ---- 4. A Pyth market: 20 seconds, for who shows that it is one ----
section("pyth", () => {
  const go = (id: string) => { const x = start(true); ok(`${id}.asks`, x.W.ask(x.s)); return x; };
  { const { W, p, s } = go("WISH.pyth"); W.wait(50); no("WISH.pyth.not-in-its-20-s", W.drop(s, s.key, p.l.oracleCfg.publicKey), E.notYet); W.wait(5); no("WISH.pyth.without-the-relay-not-yet", W.drop(s), E.notYet); ok("WISH.pyth.with-it-after-20-s", W.drop(s, s.key, p.l.oracleCfg.publicKey)); check("WISH.pyth.free", !W.seatOf(s).asked && W.size(p, s) === 10n * U); }
  { const { W, p, s } = go("WISH.pyth.slow"); const t = W.ts; W.wait(321); ok("WISH.pyth.without-the-relay-after-320-slots", W.drop(s)); void t; void p; }
  { const { W, p, s } = go("WISH.pyth.other"), q: GPool = W.pyth(); W.wait(55); const ix = (mkt: PublicKey, relayCfg: PublicKey) => { const i = ord.dropClose(W.at(p), { seat: s.seat, signer: s.key.publicKey, relayCfg }); i.keys[3].pubkey = mkt; return W.send(i, [s.key]); };
    const a = ix(q.l.market.publicKey, q.l.oracleCfg.publicKey), b = ix(p.l.market.publicKey, q.l.oracleCfg.publicKey); check("WISH.pyth.another-pools-market", !a.ok, `${a.code}`); check("WISH.pyth.another-markets-relay", !b.ok, `${b.code}`);
    const fake = W.pythAt(p, P0, W.ts); W.set(fake, W.data(p.l.oracleCfg.publicKey), W.pushProg); const c = ix(p.l.market.publicKey, fake); check("WISH.pyth.a-copy-of-the-relay", !c.ok, `${c.code}`); check("WISH.pyth.still-asked", W.seatOf(s).asked); }
  { const W: any = new OrderWorld(), u: GPool = W.user(50_000n * U), p: GPool = W.pyth(), s: Seat = W.sit(u, PLENTY); ok("WISH.pyth.robots.long", W.fast(s, { buys: true, qty: U }, { px: P0 })); W.settle(); ok("WISH.pyth.robots.asks", W.ask(s)); W.wait(60); // a wish on a market of our robots, with the accounts of a Pyth market
    const i = ord.dropClose(W.at(u), { seat: s.seat, signer: s.key.publicKey, relayCfg: p.l.oracleCfg.publicKey }); i.keys[3].pubkey = p.l.market.publicKey; const r = W.send(i, [s.key]); check("WISH.pyth.robots.a-pyth-market-does-not-help", !r.ok && W.seatOf(s).asked, `${r.code}`); }
});

// ---- 5. Beside a close by the pool ----
section("beside", () => {
  const both = (id: string, a: { ask?: number; mark?: number } = {}) => { const x = start(), { W, p, s } = x; const y: Seat = W.sit(p, PLENTY); ok(`${id}.other-side`, W.fast(y, { buys: false, qty: 6n * U }, { px: P0 })); W.settle(); // the pool holds 4 of the 10
    if (a.ask !== undefined) { ok(`${id}.asks`, W.ask(s)); W.wait(a.ask); } W.all(p.src.key, P0); stop(W, p); return { ...x, y, asked: W.slot - BigInt(a.ask ?? 0) }; };
  for (const age of [0, 1, 60, 61, 149, 150, 151, 255, 256, 319, 320, 321]) { const id = `WISH.beside.${age}-slots-older`, { W, p, s, asked } = both(id, { ask: age }); ok(`${id}.marked`, W.closeWinner(s)); const k = W.seatOf(s); check(`${id}.${age > 320 ? "is-over" : "keeps-its-slot-exactly"}`, k.forced && k.askSlot === W.slot && (age > 320 ? k.askQty === 0n : k.askQty === ALL && k.ownSlot === asked && k.askTime === W.ts - (BigInt(age) * 2n) / 5n), `${W.slot - k.ownSlot} slots, ${W.ts - k.askTime} s`); void p; }
  for (const [age, left] of [[129, 6n], [130, 0n], [319, 0n], [320, 0n], [321, 6n]] as const) { const id = `WISH.beside.settled-at-${age}`, { W, p, s } = both(id, { ask: age }); ok(`${id}.marked`, W.closeWinner(s)); ok(`${id}.lands`, W.settleAsk(s)); // both in one slot, at a post of that slot
    check(`${id}.${left ? "the-pools-part-only" : "all-of-it"}`, W.size(p, s) === left * U, `${f(W.size(p, s))} left, want ${left}`); }
  { // ops 21, 16 and the relay's Crank in one transaction: the pool's part goes now, the owner's waits its 130 slots
    const { W, p, s, asked } = both("WISH.beside.one", { ask: 100 }), a = W.at(p), r = W.send([...W.priceIxs(p.l), ...W.fresh_(p, s), ord.closeWinner(a, { seat: s.seat, portfolio: s.pfl }), ord.settleClose(a, { seat: s.seat, portfolio: s.pfl, relayCfg: p.l.oracleCfg.publicKey, price: p.src.key })]);
    ok("WISH.beside.one-transaction", r); const k = W.seatOf(s); check("WISH.beside.one-transaction.the-pools-part-only", W.size(p, s) === 6n * U && k.asked && !k.forced && k.askQty === ALL && k.askSlot === asked && k.near, `${f(W.size(p, s))} left`);
    W.wait(29); W.all(p.src.key, P0); no("WISH.beside.the-owners-not-at-129", W.settleAsk(s), E.notYet); W.wait(1); W.all(p.src.key, P0); ok("WISH.beside.the-owners-at-130", W.settleAsk(s)); check("WISH.beside.all-closed", W.size(p, s) === 0n && !W.seatOf(s).asked); }
  { // the owner's wish beside it is not taken back either, by op 17 or by a new key, until its own 320 slots are over
    const { W, p, s } = both("WISH.beside.back", { ask: 200 }); ok("WISH.beside.back.marked", W.closeWinner(s)); no("WISH.beside.back.not-dropped", W.drop(s), E.notYet); ok("WISH.beside.back.new-key", newKey(W, p, s)); check("WISH.beside.back.stays", W.seatOf(s).askQty === ALL);
    W.wait(120); no("WISH.beside.back.nor-in-its-last-slot", W.drop(s), E.notYet); W.wait(1); W.all(p.src.key, P0); const q = W.settleAsk(s); ok("WISH.beside.back.over-only-the-pools-part-goes", q); check("WISH.beside.back.six-stay", W.size(p, s) === 6n * U, f(W.size(p, s))); ok("WISH.beside.back.then-it-goes", W.drop(s)); check("WISH.beside.back.free", !W.seatOf(s).asked); }
  { // the same, but the owner takes it back in slot 321 while the pool's close stands
    const { W, s } = both("WISH.beside.late", { ask: 200 }); ok("WISH.beside.late.marked", W.closeWinner(s)); W.wait(121); ok("WISH.beside.late.dropped", W.drop(s)); const k = W.seatOf(s); check("WISH.beside.late.the-pools-close-stays", k.forced && k.askQty === 0n); }
  { // a seat that the program before this one wrote: its wish beside a close by the pool has no slot of its own. It counts as over: nothing fills it, its owner is free to ask again, and the pool's part goes
    const { W, p, s } = both("WISH.old-seat", { ask: 40 }); ok("WISH.old-seat.marked", W.closeWinner(s)); W.patch(s.seat, (b: Buffer) => { b.writeUInt32LE(0, 140); b[7] = 190; }); check("WISH.old-seat.client-says-over", ord.wishOver(W.seatOf(s), W.slot, W.ts + 21n)); W.wait(100); W.all(p.src.key, P0); ok("WISH.old-seat.the-pools-part", W.settleAsk(s)); check("WISH.old-seat.only-that", W.size(p, s) === 6n * U, f(W.size(p, s))); ok("WISH.old-seat.goes", W.drop(s)); ok("WISH.old-seat.asks-again", W.ask(s)); }
});

// ---- 6. No opening while the feed is silent ----
section("silent", () => {
  for (const slots of [60, 150, 151, 160, 1_000, 4_400]) { const { W, p, s } = start(), t = W.sit(p, PLENTY), live = slots <= 150, id = `WISH.silent-${slots}${live ? "" : ".(red)"}`; W.wait(1); W.all(p.src.key, P0); W.send(W.priceIxs(p.l)); W.wait(slots); const o = W.fast(t, { buys: true, qty: U }, { px: P0 });
    if (live) ok(`${id}.opens`, o); else no(`${id}.no-opening`, o, 1034); ok(`${id}.a-close-goes`, W.fast(s, { buys: false, qty: 4n * U, ro: true }, { px: P0 })); ok(`${id}.and-so-does-a-plain-one`, W.fast(s, { buys: false, qty: 3n * U }, { px: P0 })); check(`${id}.three-left`, W.size(p, s) === 3n * U, f(W.size(p, s)));
    W.setRec(p, s.pfl, 0n); ok(`${id}.and-one-that-the-record-does-not-cover`, W.fast(s, { buys: false, qty: U, ro: true }, { px: P0 }));
    if (!live) { W.all(p.src.key, P0); ok(`${id}.opens-with-the-next-price`, W.fast(t, { buys: true, qty: U }, { px: P0 })); } }
  { const { W, p } = start(), t = W.sit(p, PLENTY); W.wait(1); W.all(p.src.key, P0); W.clock(W.slot + 1n, W.ts + 151n); no("WISH.silent.the-chain-stood-151-s", W.fast(t, { buys: true, qty: U }, { px: P0 }), 1034); }
  { const { W, p } = start(true), t = W.sit(p, PLENTY); W.wait(100); ok("WISH.silent.pyth-as-before", W.fast(t, { buys: true, qty: U }, { px: P0 })); }
});
void fr;
finish("closed-wish");
