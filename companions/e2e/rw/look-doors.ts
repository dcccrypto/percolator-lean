/**
 * Every way that we know in which a trader could give an order up after its price is public (reviews rw-final-doors-1227 r1 to r4, docs/pool-orders.md), each once against the program: the trader sees the price, does
 * the thing, and only then the fill lands. OLD=1 is the control: the program of #104, where these doors are open and only the servers count who used them; there a row passes when the door IS open.
 */
import { LookWorld, OLD, MAX, U, fillPx, ord, tk, Keypair, type Order, type Seat, type GPool, type Sent } from "./look-kit.js";
// @ts-ignore a directory chosen by run.sh
import { check, finish, TOKEN } from "@litesvm/world.js";
import * as core from "../../core2/index.js";

/** `PushFeed.FeedOff.capUsd` */ const CAP_AT = 528;
const P0 = 100n * U, bps = (v: bigint, n: bigint) => (v * (10_000n + n)) / 10_000n, code = (r: Sent) => (r.ok ? "ok" : String(r.code));
type Room = { W: LookWorld; p: GPool; s: Seat };
/** a pool with a holder on each side, and the trader */
const room = (o: { money?: bigint; cap?: bigint; seed?: bigint; pool?: bigint } = {}): Room => { const W = new LookWorld(), p = W.user(o.pool ?? 500_000n * U, {}, {}, P0, 100_000_000n * U); if (o.cap) W.patch(p.src.key, (b: Buffer) => b.writeBigUInt64LE(o.cap!, CAP_AT)); /* the launcher takes no feed with so small a limit; the old program has it from the servers */
  for (const buys of [true, false]) { const r = W.fast(W.sit(p, 50_000n * U), { buys, qty: o.seed ?? 5n * U }, { px: P0, cap: o.cap }); if (!r.ok) throw new Error(`seed ${code(r)}\n${r.logs.join("\n")}`); } return { W, p, s: W.sit(p, o.money ?? 5_000n * U) }; };
const mustLook = (W: LookWorld, s: Seat, a: any, px: bigint, cap?: bigint): Order => { const k = W.priced(s, a, px, cap); if ("refused" in k) throw new Error(`refused before the price: ${k.refused}`); return k; };
const rows: string[] = [];
/** `back`: what the trader does with the price in the hand. The order must fill all the same, at the price that it had when it was taken. */
const [PART, OF] = (process.env.PART ?? "0/1").split("/").map(Number), ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean); let nth = 0; /** every scene has a world of its own, so the parts can run beside each other */ const mine = (name: string) => (ONLY.length ? ONLY.includes(name) : nth++ % OF === PART);
const door = (name: string, o: { money?: bigint; cap?: bigint; seed?: bigint; pool?: bigint; ask?: (r: Room) => any; px?: bigint; pre?: (r: Room) => void; back: (r: Room, k: Order) => Sent[] | void; /** this one was never open in the program of before */ shut?: boolean }) => { if (!mine(name)) return; try {
  const r = room(o), { W, s } = r; o.pre?.(r); const ask = o.ask?.(r) ?? { buys: true, qty: 2n * U, worst: 110n * U }, px = o.px ?? P0, k = mustLook(W, s, ask, px, o.cap), t = OLD ? null : W.waits(s)!, want = t && tk.takenPrice(t, [px, px]), did = o.back(r, k) ?? [], l = W.land(k), got = l.ok && fillPx(l) !== null, words = `${did.map(code).join(", ")}; fill ${code(l)} at ${fillPx(l)}, wanted ${want}`; rows.push(`${name}: ${got ? "filled" : "NOT filled"} (${words})`);
  if (OLD) check(`OLD.${name}-is-${o.shut ? "shut" : "open"}`, got === !!o.shut, words); else { check(`DOOR.${name}`, got && l.ok && fillPx(l) === want, words); check(`DOOR.${name}-room-is-free-again`, W.held_(r.p).every((x) => x === 0n) && W.waits(s) === null, `${W.held_(r.p)}`); }
} catch (e: any) { check(`DOOR.${name}.crash`, false, String(e?.stack ?? e).slice(0, 900)); } };
const out = (W: LookWorld, s: Seat) => W.takeOut(s, core.parsePortfolio(W.data(s.pfl)).capital), number = (W: LookWorld, s: Seat, key = s.key) => W.send(ord.setKey(W.at(s.pool), { wallet: s.kp.publicKey, place: 0, key: key.publicKey, keyEnd: MAX }), [s.kp]);

door("nothing", { shut: true, back: () => {} });
door("money-out", { back: ({ W, s }) => [out(W, s)] });
door("next-wallet", { back: ({ W, s, p }) => { const n = W.sit(p, 0n), all = core.parsePortfolio(W.data(s.pfl)).capital; const r = W.takeOut(s, all); return r.ok ? [r, W.send(W.payIx(6, n.pfl, s.kp.publicKey, s.tok, all), [s.kp])] : [r]; } });
door("new-number", { back: ({ W, s }) => [number(W, s)] });
door("key-gone", { back: ({ W, s }) => [number(W, s, Keypair.generate())] });
door("seat-closed", { back: ({ W, s }) => [out(W, s), W.leave(s)] });
door("wish-to-close", { pre: ({ W, s }) => { const r = W.fast(s, { buys: true, qty: U }, { px: P0 }); if (!r.ok) throw new Error(code(r)); }, back: ({ W, s }) => [W.ask(s)] });
door("close-then-number", { pre: ({ W, s }) => { const r = W.fast(s, { buys: true, qty: U }, { px: P0 }); if (!r.ok) throw new Error(code(r)); }, ask: () => ({ buys: false, qty: MAX, ro: true, worst: 90n * U }), back: ({ W, s }) => [number(W, s)] });
door("crank-up", { ask: () => ({ buys: true, qty: 2n * U, worst: bps(P0, 105n) }), back: ({ W, p }) => [W.crankTo(p, 102n * U)] }); // 1049
door("crank-down", { px: bps(P0, 90n), back: ({ W, p }) => [W.crankTo(p, 98n * U)] }); // 1050
door("crank-for-a-sale", { ask: () => ({ buys: false, qty: 2n * U, worst: 90n * U }), px: bps(P0, -90n), back: ({ W, p }) => [W.crankTo(p, 102n * U)] });
{ const pool = 10_000n * U; // a side may be worth a fifth of it: 20 contracts, 5 are taken
  door("last-room-by-an-accomplice", { pool, ask: () => ({ buys: true, qty: 14n * U, worst: 110n * U }), back: ({ W, p }) => [W.fast(W.sit(p, 5_000n * U), { buys: true, qty: 5n * U }, { px: P0 })] }); // 1051
  door("last-room-by-a-crank", { cap: 2_000n * U, ask: () => ({ buys: false, qty: 1498n * U / 100n, worst: 90n * U }), back: ({ W, p }) => [W.crankTo(p, 102n * U, 1, 8)] });
  door("crowd-fee", { pool, ask: () => ({ buys: true, qty: 2n * U, worst: bps(P0, 115n) }), back: ({ W, p }) => [W.fast(W.sit(p, 5_000n * U), { buys: true, qty: 9n * U }, { px: P0 })] }); }
door("another-wallet-closes", { back: ({ W, p, s }) => { const o = W.sit(p, 50_000n * U); void s; return [W.fast(o, { buys: false, qty: 400n * U }, { px: P0 }), W.exit(o, P0)]; }, shut: true });
door("a-second-order-with-its-number", { ask: ({ W, s }) => ({ buys: true, qty: 2n * U, worst: 110n * U, seq: W.seatOf(s).seq }), back: ({ W, s, p }, k) => { const y = { buys: true, qty: 1n, worst: 109n * U, seq: k.order.seq }; void p; return [OLD ? W.send(ord.cancelResting(W.at(s.pool), { seat: s.seat, signer: s.key.publicKey, restBase: W.seatOf(s).restBase, which: "all" }), [s.key]) : W.take(s, y), ...(OLD ? [number(W, s)] : [])]; } });
door("another-order", { back: ({ W, s }) => [OLD ? W.fast(s, { buys: false, qty: 1n, worst: 1n }, { px: P0 }) : W.take(s, { buys: false, qty: 1n, worst: 1n })] });
door("held-up-for-20-slots", { back: ({ W }) => { W.wait(20); } }); // 1046
door("held-up-while-the-mark-runs", { back: ({ W, p }) => [W.crankTo(p, 90n * U, 5, 8)] });
door("mark-against-the-money", { money: ((OLD ? 1_025n : 1_170n) * U) / 10n, ask: () => ({ buys: true, qty: 2n * U, worst: 110n * U }), back: ({ W, p }) => [W.crankTo(p, 97n * U, 1, 8)] }); // 1025; the new program wants 6 % more at the take, so that this cannot come
if (OLD) door("the-money-is-enough-without-the-crank", { money: (1_025n * U) / 10n, shut: true, back: () => {} });

if (!OLD) {
  const say = (n: string, ok: boolean, d = "") => check(`TAKE.${n}`, ok, d), scene = (n: string, f: () => void) => { if (!mine(n)) return; try { f(); } catch (e: any) { check(`TAKE.${n}.crash`, false, String(e?.stack ?? e).slice(0, 900)); } };
  scene("only-one-price", () => { const { W, s } = room(), k = mustLook(W, s, { buys: true, qty: U, worst: 110n * U }, P0), c = k.at;
    for (const [n, o, want] of [["the-slot-of-the-take", { seen: c }, 1046], ["two-slots-later", { seen: c + 2n }, 1046], ["another-take", { slot: c - 1n, seen: c }, 1046], ["one-server", { idx: [0] }, null], ["a-stranger", { keys: [W.pushers[0], Keypair.generate()] }, null]] as [string, any, number | null][]) { W.wait(1); if (n === "one-server") { let r: any; try { r = W.fillTaken(s, P0, o); } catch { r = { ok: false }; } say(`not-with-${n}`, !r.ok, code(r)); continue; } if (o.keys) W.lamports(o.keys[1].publicKey, 1e9); const r = W.fillTaken(s, P0, o); say(`not-with-${n}`, !r.ok && (want === null || r.code === want), code(r)); }
    const r = W.fillTaken(s, P0, { idx: [1, 2] }); say("any-two-servers", r.ok && W.filled(k), code(r)); W.wait(1); const again = W.fillTaken(s, P0, { slot: c }); say("only-once", again.ok && W.size(s.pool, s) === U, `${code(again)} ${W.size(s.pool, s)}`); });
  scene("its-own-price-ends-it", () => { const { W, s, p } = room(); for (const [n, a, px] of [["worst", { buys: true, qty: U, worst: bps(P0, 120n) }, bps(P0, 50n)], ["far", { buys: true, qty: U, worst: 110n * U }, bps(P0, 200n)]] as [string, any, bigint][]) { const k = mustLook(W, s, a, px), seq = W.seatOf(s).seq, r = W.land(k); say(`ended-by-${n}`, r.ok && !W.filled(k) && W.waits(s) === null && W.held_(p).every((x) => x === 0n) && W.seatOf(s).seq === seq, `${code(r)}`); W.wait(1); } });
  scene("refused-before-the-price", () => { const { W, s, p } = room({ pool: 10_000n * U }); for (const [n, a, want] of [["money", { buys: true, qty: 14n * U, worst: 110n * U }, 0], ["room", { buys: true, qty: 16n * U, worst: 110n * U }, 1051], ["worst", { buys: true, qty: U, worst: P0 }, 1049]] as [string, any, number][]) { const x = n === "money" ? W.sit(p, 100n * U) : s, r = W.take(x, a); say(`refused-${n}`, !r.ok && (!want || r.code === want || n === "room"), code(r)); }
    const a = W.take(s, { buys: true, qty: 8n * U, worst: 110n * U }), b = W.take(W.sit(p, 5_000n * U), { buys: true, qty: 8n * U, worst: 110n * U }), c = W.take(W.sit(p, 5_000n * U), { buys: false, qty: 8n * U, worst: 90n * U }); say("room-is-kept-for-the-first", a.ok && !b.ok && c.ok, [a, b, c].map(code).join()); say("room-is-counted", W.held_(p)[0] === 8n * U && W.held_(p)[1] === 8n * U, `${W.held_(p)}`); });
  scene("nobody-fills-it", () => { const { W, s, p } = room(); mustLook(W, s, { buys: true, qty: U, worst: 110n * U }, P0); const early = W.endTaken(s); W.wait(tk.TAKE_LIFE); const late = W.fillTaken(s, P0); say("a-fill-after-its-time-does-nothing", late.ok && W.size(p, s) === 0n, code(late)); const r = W.endTaken(s); say("its-time-is-over", !early.ok && early.code === 1052 && r.ok && W.held_(p).every((x) => x === 0n), `${code(early)} ${code(r)}`); const m = out(W, s); say("the-money-is-free", m.ok, code(m)); const c = W.leave(s); say("the-seat-closes", c.ok, code(c)); });
  scene("a-new-order-frees-the-room", () => { const { W, s, p } = room(); mustLook(W, s, { buys: true, qty: 3n * U, worst: 110n * U }, P0); W.wait(tk.TAKE_LIFE); W.crankTo(p, P0); const k = mustLook(W, s, { buys: false, qty: U, worst: 90n * U }, P0); say("only-its-own-room", `${W.held_(p)}` === `0,${U}`, `${W.held_(p)}`); say("and-it-fills", W.land(k).ok && W.filled(k)); });
  scene("honest", () => { const { W, s, p } = room(); const cu: string[] = []; for (const [n, a] of [["buy", { buys: true, qty: 2n * U, worst: 110n * U }], ["more", { buys: true, qty: 2n * U, worst: 110n * U }], ["half", { buys: false, qty: 2n * U, ro: true, worst: 90n * U }], ["turn", { buys: false, qty: 5n * U, worst: 90n * U }], ["all", { buys: true, qty: MAX, ro: true, worst: 110n * U }]] as [string, any][]) { const t = W.take(s, a); W.wait(1); const r = W.fillTaken(s, P0); cu.push(`${n} ${t.cu}+${r.cu} CU, ${t.bytes}+${r.bytes} bytes`); say(`honest-${n}`, t.ok && r.ok && fillPx(r) !== null, `${code(t)} ${code(r)}`); W.wait(1); } say("honest-flat", W.size(p, s) === 0n, `${W.size(p, s)}`); const m = out(W, s); say("honest-out", m.ok, code(m)); rows.push(cu.join("; ")); });
  scene("no-old-door", () => { const { W, s } = room(), r = W.by(W.pushers[0], [W.signed(s, { buys: true, qty: U, worst: 110n * U }), ...W.fresh_(s.pool, s), W.fillIx(s, { px: P0 })], [W.pushers[0], W.pushers[1]]); say("op-14-is-gone", !r.ok && r.code === 1053, code(r)); });
  scene("the-pool-closes-it-first", () => { // two seats alike: when op 22 closes the first one, the second gives a plain sale of all it has (not "reduce only"), then it is closed too; the sale must not open anything
    const { W, p } = room(), [a, b] = [0, 1].map(() => W.sit(p, 125n * U)); for (const s of [a, b]) { const r = W.fast(s, { buys: true, qty: 2n * U, worst: 110n * U }, { px: P0 }); if (!r.ok) throw new Error(code(r)); }
    let px = P0; for (let i = 0; i < 400 && W.size(p, a) !== 0n; i++) { px = (W.markOf(p) * 992n) / 1000n; W.crankTo(p, px, 1, 8); W.under(p, [a]); } const t = W.take(b, { buys: false, qty: 2n * U, worst: 1n }), m = W.markOf(p); W.wait(1); const u = W.under(p, [b]), gone = W.size(p, b) === 0n, l = W.fillTaken(b, m);
    say("the-pool-closed-both", W.size(p, a) === 0n && t.ok && gone, `mark ${m}, take ${code(t)}, op 22 ${code(u)}`); say("then-the-sale-opens-nothing", l.ok && W.size(p, b) === 0n && W.waits(b) === null, `${code(l)} ${W.size(p, b)}`); });
  scene("a-close-needs-a-position", () => { const { W, s, p } = room(); W.fast(s, { buys: true, qty: 2n * U, worst: 110n * U }, { px: P0 }); const k = mustLook(W, s, { buys: false, qty: 2n * U, worst: 90n * U }, P0), t = W.waits(s)!; say("one-that-only-closes-is-marked", t.reduceOnly && t.held === 0n && !t.opens, JSON.stringify(t, (_, v) => (typeof v === "bigint" ? `${v}` : v))); say("closes", W.land(k).ok && W.size(p, s) === 0n); });
}
void TOKEN; rows.forEach((r) => console.log("NUM", r)); finish(OLD ? "look-doors-old" : "look-doors");
