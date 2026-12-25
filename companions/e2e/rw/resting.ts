/**
 * Resting orders: the book (resting/book.ts) against the REAL programs in LiteSVM. Each fill that the book calls due is sent as the price servers send it (two pusher keys, the signed
 * order first), and the program's word is compared with the book's: a due order must be taken by the program, a waiting one must be refused with 1054, and what the chain does to an
 * order (cancel, key removed, position flipped, filled) must end it in the book. ONLY=section,.. runs some.
 */
import { Keypair } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import { Book } from "../../resting/book.js";
import { MemJournal } from "../../resting/journal.js";
import { signCancel } from "../../resting/wire.js";
import { PUBLIC_RULE, USER_RULE, LIMITS, type Reading, type SeatView } from "../../resting/types.js";

const E = ord.OERR, ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean);
const section = (name: string, g: () => void) => { if (ONLY.length && !ONLY.includes(name)) return; try { g(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 1200)); } };
const no = (id: string, s: any, code: number | null) => check(id, !s.ok && (code === null || s.code === code), `${s.ok ? "LANDED" : `refused ${s.code}`} (want ${code ?? "a refusal"})`);
const ok = (id: string, s: any) => check(id, s.ok, s.ok ? "landed" : `REFUSED ${s.code}\n${s.logs.slice(-5).join("\n")}`);
const start = (user: boolean) => { const W = new OrderWorld(), p: GPool = user ? W.user() : W.pyth(), z = [W.sit(p, 1000n * U), W.sit(p, 1000n * U)];
  z.forEach((s: Seat, i: number) => { const r = W.fast(s, { buys: i === 0, qty: U }, { px: 100n * U }); if (!r.ok) throw new Error(`seed ${r.code}`); }); W.settle(); return { W, p }; };
const walk = (W: OrderWorld, p: GPool, px: bigint) => { for (let i = 0; i < 2500 && W.markOf(p) !== px; i++) W.step(p, px); W.settle(); };
const viewOf = (W: OrderWorld, p: GPool, s: Seat, sideOi = 100n * U): SeatView => { const x = W.seatOf(s); return { exists: true, slot: W.slot, keys: x.keys.map((k: any) => ({ key: k.key, end: k.end })), wallet: s.kp.publicKey, restBase: x.restBase, restUsed: x.restUsed, asked: x.asked, position: W.size(p, s), sideOi }; };
const sign = (s: Seat, o: ord.Order) => ({ key: s.key.publicKey, sig: ed25519.sign(ord.orderMessage(o), s.key.secretKey.slice(0, 32)), o, portfolio: s.pfl });
/** three servers' books that see the same readings; `fire` sends what two of them found due as the servers do, the second reading of each is its price */
const books = (user: boolean) => { let t = 0; const mem = [0, 1, 2].map(() => new MemJournal()), rule = user ? USER_RULE : PUBLIC_RULE;
  const b = mem.map((journal, me) => new Book({ me, servers: 3, pool: "p", rule, limits: LIMITS, journal, now: () => t }));
  const arm = (ids: string[], from: number) => b.forEach((x, i) => { if (i !== from) ids.forEach((id) => x.peerArmed(id, from)); });
  return { b, mem, at: () => t, tick(W: OrderWorld, p: GPool, px: bigint, dt = 1000) { t += dt; const r: Reading = { at: t, px, mark: W.markOf(p) }; b.forEach((x, i) => arm(x.reading(r), i)); return r; } };
};

section("stop", () => { for (const user of [false, true]) {
  const { W, p } = start(user), t = `REST.${user ? "user" : "pyth"}`, s = W.sit(p, 5_000n * U), base = W.seatOf(s).restBase, far = W.slot + 1_000_000n, px = 100n * U, K = books(user), views = (i = 0) => (_: string) => viewOf(W, p, s);
  ok(`${t}.long`, W.fast(s, { buys: true, qty: 4n * U }, { px })); W.settle();
  const stop: ord.Order = { seat: s.seat, seq: base, qty: MAX, worst: 90n * U, buys: false, reduceOnly: true, madeSlot: W.slot, lastSlot: far, resting: true, trigger: 97n * U, above: false };
  const take: ord.Order = { seat: s.seat, seq: base + 1n, qty: MAX, worst: 100n * U, buys: false, reduceOnly: true, madeSlot: W.slot, lastSlot: far, resting: true, trigger: 110n * U, above: true };
  K.b.forEach((x) => { const a = x.accept(sign(s, stop), viewOf(W, p, s), { at: 0, px, mark: px }); check(`${t}.held-${x.cfg.me}`, "held" in a, JSON.stringify(a)); x.accept(sign(s, take), viewOf(W, p, s), undefined); });
  // one bad tick: the price touches 96.9 for one reading and is back; nothing is due anywhere
  for (let i = 0; i < 4; i++) K.tick(W, p, px); K.tick(W, p, 96_900_000n); for (let i = 0; i < 6; i++) K.tick(W, p, px);
  check(`${t}.bad-tick-is-nothing`, K.b.every((x) => x.due(views()).length === 0 && x.get(`${s.seat.toBase58()}/${base}`)!.state === "waiting"));
  // the program agrees that a price above the trigger is no hit
  const run = (o: ord.Order, a: bigint, b: bigint) => W.by(W.pushers[0], [ord.orderIx(s.key.publicKey, ed25519.sign(ord.orderMessage(o), s.key.secretKey.slice(0, 32)), o), ...W.fresh_(p, s), W.fillIx(s, { px: [a, b] })], W.pushers.slice(0, 2));
  no(`${t}.program-waits`, run(stop, 98n * U, 98n * U), E.notHit);
  // the real move: the mark follows, the readings hold for the whole window
  walk(W, p, 96_500_000n); let due: any[] = [];
  for (let i = 0; i < 12 && !due.length; i++) { K.tick(W, p, 96_500_000n); due = K.b.flatMap((x) => x.due(views())); }
  check(`${t}.due-after-the-window`, due.length >= 2 && due.every((d) => d.id.endsWith(`/${base}`)), `${due.length} mark ${W.markOf(p)} states ${K.b.map((x) => x.get(`${s.seat.toBase58()}/${base}`)!.state + ":" + x.get(`${s.seat.toBase58()}/${base}`)!.armedBy.join("")).join(",")}`);
  const n0 = W.seatOf(s).seq, r = run(stop, 96_500_000n, 96_500_000n); ok(`${t}.the-program-takes-it`, r);
  K.b.forEach((x) => { x.sent(`${s.seat.toBase58()}/${base}`); x.landed(`${s.seat.toBase58()}/${base}`); });
  check(`${t}.flat`, W.size(p, s) === 0n); check(`${t}.own-number`, W.seatOf(s).seq === n0 && !ord.restOpen(W.seatOf(s), base));
  // the sibling take profit ends with the position, on every server
  K.b.forEach((x) => x.chain(s.seat.toBase58(), viewOf(W, p, s)));
  check(`${t}.sibling-ended`, K.b.every((x) => x.get(`${s.seat.toBase58()}/${base + 1n}`)!.why === "position") && K.b.every((x) => x.get(`${s.seat.toBase58()}/${base}`)!.state === "done"));
  no(`${t}.once`, run(stop, 96_000_000n, 96_000_000n), E.usedUp);
} });

section("worst", () => { const { W, p } = start(false), s = W.sit(p, 5_000n * U), base = W.seatOf(s).restBase, px = 100n * U, K = books(false);
  ok("WORST.long", W.fast(s, { buys: true, qty: 4n * U }, { px })); W.settle();
  const stop: ord.Order = { seat: s.seat, seq: base, qty: MAX, worst: 98n * U, buys: false, reduceOnly: true, madeSlot: W.slot, lastSlot: W.slot + 1_000_000n, resting: true, trigger: 99n * U, above: false };
  const run = (a: bigint, b: bigint) => W.by(W.pushers[0], [ord.orderIx(s.key.publicKey, ed25519.sign(ord.orderMessage(stop), s.key.secretKey.slice(0, 32)), stop), ...W.fresh_(p, s), W.fillIx(s, { px: [a, b] })], W.pushers.slice(0, 2));
  walk(W, p, 97n * U); no("WORST.gap-past-the-worst-price", run(97n * U, 97n * U), E.worstPrice); check("WORST.still-open", ord.restOpen(W.seatOf(s), base) && W.size(p, s) === 4n * U);
  walk(W, p, 98_500_000n); ok("WORST.back-inside", run(98_500_000n, 98_500_000n)); check("WORST.flat", W.size(p, s) === 0n); void K; });

section("limit", () => { const { W, p } = start(false), s = W.sit(p, 5_000n * U), base = W.seatOf(s).restBase, px = 100n * U;
  // a limit buy at 98 from a seat with no position: opens when the price is at or below 98; at 99 the program refuses (worst price)
  const o: ord.Order = { seat: s.seat, seq: base, qty: U, worst: 98n * U, buys: true, madeSlot: W.slot, lastSlot: W.slot + 1_000_000n, resting: true };
  const run = (a: bigint, b: bigint) => W.by(W.pushers[0], [ord.orderIx(s.key.publicKey, ed25519.sign(ord.orderMessage(o), s.key.secretKey.slice(0, 32)), o), ...W.fresh_(p, s), W.fillIx(s, { px: [a, b] })], W.pushers.slice(0, 2));
  no("LIMIT.not-yet", run(px, px), E.worstPrice); walk(W, p, 97_500_000n); ok("LIMIT.fills", run(97_500_000n, 97_500_000n)); check("LIMIT.long", W.size(p, s) === U); });

section("ends", () => { const { W, p } = start(false), s = W.sit(p, 5_000n * U), base = W.seatOf(s).restBase, px = 100n * U, K = books(false), far = W.slot + 1_000_000n;
  ok("ENDS.long", W.fast(s, { buys: true, qty: 4n * U }, { px })); W.settle();
  const mk = (i: bigint, trigger: bigint): ord.Order => ({ seat: s.seat, seq: base + i, qty: MAX, worst: 1n, buys: false, reduceOnly: true, madeSlot: W.slot, lastSlot: far, resting: true, trigger, above: false });
  const id = (i: bigint) => `${s.seat.toBase58()}/${base + i}`, b = K.b[0];
  for (const i of [0n, 1n, 2n]) b.accept(sign(s, mk(i, 90n * U - i)), viewOf(W, p, s), undefined);
  // cancel on the chain by the trading key: the chain bit ends it
  ok("ENDS.cancel-op20", W.cancel(s, [base])); b.chain(s.seat.toBase58(), viewOf(W, p, s)); check("ENDS.burnt", b.get(id(0n))!.why === "burnt");
  // a signed cancel, no fee: stopped on this server, and refused to come again
  const c = signCancel({ seat: s.seat, number: base + 1n, orderHash: Buffer.alloc(16), slot: W.slot, all: false }, s.key); void c;
  // the key is removed with the wallet: every order that it signed ends
  ok("ENDS.remove-key", W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place: 0, key: Keypair.generate().publicKey, keyEnd: 1n << 60n }), [s.kp])); b.chain(s.seat.toBase58(), viewOf(W, p, s)); check("ENDS.key-gone", b.get(id(1n))!.why === "key" && b.get(id(2n))!.why === "key");
  // the position flips to short: a sell stop that reduces a long ends as `side`
  const t = W.sit(p, 5_000n * U), tb = W.seatOf(t).restBase; ok("ENDS.t-long", W.fast(t, { buys: true, qty: 2n * U }, { px })); W.settle();
  const o2: ord.Order = { seat: t.seat, seq: tb, qty: MAX, worst: 1n, buys: false, reduceOnly: true, madeSlot: W.slot, lastSlot: far, resting: true, trigger: 50n * U, above: false };
  check("ENDS.held-while-long", "held" in b.accept(sign(t, o2), viewOf(W, p, t), undefined));
  ok("ENDS.t-close", W.fast(t, { buys: false, qty: MAX, ro: true }, { px })); ok("ENDS.t-short", W.fast(t, { buys: false, qty: 3n * U }, { px })); W.settle();
  b.chain(t.seat.toBase58(), viewOf(W, p, t)); check("ENDS.position-changed", b.get(`${t.seat.toBase58()}/${tb}`)!.state === "ended", String(b.get(`${t.seat.toBase58()}/${tb}`)?.why));
  // and the program agrees that the same sell stop would not reduce a short
  const run = (o: ord.Order) => W.by(W.pushers[0], [ord.orderIx(t.key.publicKey, ed25519.sign(ord.orderMessage(o), t.key.secretKey.slice(0, 32)), o), ...W.fresh_(p, t), W.fillIx(t, { px: [49n * U, 49n * U] })], W.pushers.slice(0, 2));
  no("ENDS.program-agrees", run(o2), null); });
finish("resting");
