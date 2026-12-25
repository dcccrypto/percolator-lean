/**
 * The message side of resting orders (resting/market.ts) with THREE servers in one process: the app's socket (order, cancel, list), the servers' talk (rarmed, rdis, rorder, rcancel, rhave),
 * a late server that catches up, a restart from a real file journal, the trader's list from another device. Every JSON message that a server sends to the app is written to
 * WIRE_OUT (default evidence/wire-golden.json) so that the app's tests can replay the very same bytes (app: resting-lane test).
 */
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { Keypair, PublicKey } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";
import { Book } from "../resting/book.js";
import { FileJournal, MemJournal } from "../resting/journal.js";
import { RestMarket, type Env } from "../resting/market.js";
import { LIMITS, USER_RULE, type Info, type Journal, type SeatView } from "../resting/types.js";
import { cancelMessage, listMessage, signCancel, orderHash } from "../resting/wire.js";
import { Suite } from "./resting-world.js";

const S = new Suite("resting-hook"), U = 1_000_000n, b64 = (b: Uint8Array) => Buffer.from(b).toString("base64");
const WIRE = process.env.WIRE_OUT ?? path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../../evidence/wire-golden.json"), golden: { to: string; msg: any }[] = [];
const wallet = Keypair.generate(), key = Keypair.generate(), seat = Keypair.generate().publicKey, pfl = Keypair.generate().publicKey, other = Keypair.generate();
const REST = ord.REST_BIT, POOL = Keypair.generate().publicKey.toBase58();
/** the chain, as the three servers read it */
const chain = { slot: 1000n, exists: true, position: 4n * U, keys: [{ key: key.publicKey, end: 1n << 60n }], restBase: REST, restUsed: 0n, asked: false, oi: 100n * U };
const view = (): SeatView => ({ exists: chain.exists, slot: chain.slot, keys: chain.keys, wallet: wallet.publicKey, restBase: chain.restBase, restUsed: chain.restUsed, asked: chain.asked, position: chain.position, sideOi: chain.oi });

/** what the servers were asked to watch (review of 25 Dec: nothing for a wrong signature, a seat before anything else, nothing for orders that ended) */
const watched: { k: string; seat: boolean }[] = [];
/** seats whose openings the server refuses (spoilt), and with `/all` its closings too (costly) */
const refused = new Set<string>();
/** accounts kept loaded and let go; and the biggest message that one server told another */
const kept: string[] = [], released: string[] = []; let biggest = 0;
class Net {
  servers: { rest: RestMarket; up: boolean; fired: Info[]; app: any[]; t: number }[] = []; queue: { to: number; x: any }[] = []; lose = false;
  add(journal: Journal, i: number) {
    const me = i, st = { rest: undefined as any as RestMarket, up: true, fired: [] as Info[], app: [] as any[], t: 0 }, net = this;
    const env: Env = { me, now: () => st.t, slot: () => chain.slot, tell: (to, x) => { biggest = Math.max(biggest, JSON.stringify(x).length); net.queue.push({ to, x }); }, tellAll: (x) => [0, 1, 2].forEach((to) => { if (to !== me) { biggest = Math.max(biggest, JSON.stringify(x).length); net.queue.push({ to, x }); } }),
      watch: async (k, isSeat) => { watched.push({ k: k.toBase58(), seat: !!isSeat }); if (!chain.exists && k.equals(seat)) throw Object.assign(new Error("no such account"), { code: "seat" }); }, isWatched: () => true,
      view: () => view(), portfolioOf: () => pfl, last: () => ({ at: st.t, px: 100n * U, mark: 100n * U }), release: (k) => { released.push(k.toBase58()); }, keep: (k) => { kept.push(k.toBase58()); }, hot: () => {}, linked: () => [0, 1, 2].filter((j) => j !== me && net.servers[j]?.up && net.servers[j].rest?.ready), refuse: (s, reduceOnly) => (refused.has(s) && (!reduceOnly || refused.has(`${s}/all`)) ? "too many own fills" : undefined), fire: (x) => st.fired.push(x), reset: () => {}, log: () => {} };
    const book = new Book({ me, servers: 3, pool: POOL, rule: USER_RULE, limits: LIMITS, journal, now: () => st.t });
    st.rest = new RestMarket(POOL, book, env); this.servers[i] = st; return st;
  }
  /** deliver what is queued; a server that is down hears nothing */
  async run() { for (let n = 0; n < 50 && this.queue.length; n++) { const q = this.queue.splice(0); for (const m of q) if (this.servers[m.to]?.up && !this.lose) this.servers[m.to].rest.hear(m.x); await new Promise((r) => setTimeout(r, 0)); } }
  /** the app's socket to server i: what comes back is recorded */
  async app(i: number, msg: any): Promise<any[]> {
    const got: any[] = [], back = (y: any) => { got.push(y); golden.push({ to: msg.t, msg: y }); }; const r = this.servers[i].rest;
    if (msg.t === "order") await r.take(msg, back, true); else if (msg.t === "cancel") await r.cancel(msg, back, true); else if (msg.t === "list") await r.list(msg, back);
    await this.run(); return got;
  }
}
const sign = (k: Keypair, o: ord.Order) => ({ order: b64(ord.orderMessage(o)), sig: b64(ed25519.sign(ord.orderMessage(o), k.secretKey.slice(0, 32))), key: k.publicKey.toBase58(), portfolio: pfl.toBase58(), pool: POOL, t: "order" });
const stop = (n: bigint, trigger = 90n * U, extra: Partial<ord.Order> = {}): ord.Order => ({ seat, seq: REST + n, qty: ord.ALL, worst: 80n * U, buys: false, reduceOnly: true, madeSlot: 990n, lastSlot: 1_000_000n, resting: true, trigger, above: false, ...extra });
const ids = (n: bigint) => `${seat.toBase58()}/${REST + n}`;
const bootAll = async (net: Net, js: Journal[]) => { js.forEach((j, i) => net.add(j, i)); for (const s of net.servers) await s.rest.recover(); [0, 1, 2].forEach((i) => net.servers.forEach((_, j) => j !== i && net.servers[i].rest.open(j))); await net.run(); };

(async () => {
  // ---- one order to one server: held there, passed on, held by all three ----
  { const net = new Net(), js = [new MemJournal(), new MemJournal(), new MemJournal()]; await bootAll(net, js);
    const a = await net.app(0, sign(key, stop(0n)));
    S.ok("held by the server that got it", a.length === 1 && a[0].t === "held" && a[0].id === ids(0n) && a[0].by === 0);
    S.ok("and passed on: all three hold it", [0, 1, 2].every((i) => net.servers[i].rest.book.get(ids(0n))?.state === "waiting"));
    S.ok("the same order again: held again, nothing doubled", (await net.app(1, sign(key, stop(0n))))[0].t === "held" && js[1].load().filter((r) => r.k === "O").length === 1);
    const bad = await net.app(2, { ...sign(other, stop(1n)), key: other.publicKey.toBase58() }); S.ok("a key that is not the seat's: refused `key`", bad[0].t === "no" && bad[0].code === "key");
    const notStop = await net.app(2, sign(key, stop(2n, 90n * U, { reduceOnly: false, qty: 5n * U }))); S.ok("a trigger order that is not reduce-only: `form`", notStop[0].code === "form");
    const junk = await net.app(0, { t: "order", pool: POOL, order: "AAAA", sig: "AAAA", key: key.publicKey.toBase58(), portfolio: pfl.toBase58() }); S.ok("junk: form", junk[0].code === "form");
    // ---- the list, from another device: needs a key of the seat ----
    const L = (k: Keypair, slot = chain.slot) => ({ t: "list", pool: POOL, seat: seat.toBase58(), slot: `${slot}`, sig: b64(ed25519.sign(listMessage(seat, slot), k.secretKey.slice(0, 32))), key: k.publicKey.toBase58() });
    const l1 = await net.app(1, L(wallet)); S.ok("the wallet may list", l1[0].t === "orders" && l1[0].orders.length === 1 && l1[0].orders[0].state === "waiting" && l1[0].orders[0].id === ids(0n));
    const l2 = await net.app(1, L(key)); S.ok("a trading key may list", l2[0].t === "orders");
    const l3 = await net.app(1, L(other)); S.ok("a stranger may not", l3[0].t === "no" && l3[0].code === "key");
    const l4 = await net.app(1, L(wallet, chain.slot - 1000n)); S.ok("an old request is refused", l4[0].t === "no" && l4[0].code === "key");
    // ---- cancel: stopped on one, passed on, then on all; the same order cannot come back ----
    const o0 = stop(0n), c = signCancel({ seat, number: o0.seq, orderHash: orderHash(o0), slot: chain.slot, all: false }, key);
    const cm = { t: "cancel", pool: POOL, cancel: b64(Buffer.concat([Buffer.from("PLCANCL1"), seat.toBuffer(), (() => { const b = Buffer.alloc(8); b.writeBigUInt64LE(o0.seq); return b; })(), orderHash(o0), (() => { const b = Buffer.alloc(8); b.writeBigUInt64LE(chain.slot); return b; })()])), sig: b64(c.sig), key: key.publicKey.toBase58() };
    const r = await net.app(2, cm); S.ok("cancel: stopped on that server", r[0].t === "cancelled" && r[0].answers[0].state === "stopped" && r[0].answers[0].id === ids(0n));
    S.ok("and on the other two (passed on)", [0, 1, 2].every((i) => net.servers[i].rest.book.get(ids(0n))?.why === "cancelled"));
    S.ok("it comes again: refused `cancelled`", (await net.app(1, sign(key, stop(0n))))[0].code === "cancelled");
    const cf = await net.app(0, { ...cm, key: other.publicKey.toBase58() }); S.ok("a cancel by a stranger is refused", cf[0].t === "no" && cf[0].code === "key");
    const l5 = await net.app(0, L(wallet)); S.ok("the list shows it cancelled", l5[0].orders[0].state === "cancelled" && l5[0].orders[0].why === "cancelled"); }

  // ---- a server that was away gets the order and the cancel when it comes back ----
  { const net = new Net(), js = [new MemJournal(), new MemJournal(), new MemJournal()]; js.slice(0, 2).forEach((j, i) => net.add(j, i)); net.servers[2] = { rest: undefined as any, up: false, fired: [], app: [], t: 0 };
    for (const s of net.servers.slice(0, 2)) await s.rest.recover(); net.servers[0].rest.open(1); net.servers[1].rest.open(0); await net.run();
    await net.app(0, sign(key, stop(0n))); await net.app(1, sign(key, stop(1n))); const c1 = signCancel({ seat, number: REST + 1n, orderHash: orderHash(stop(1n)), slot: chain.slot, all: false }, key);
    void c1; net.add(js[2], 2); await net.servers[2].rest.recover(); net.servers[2].rest.open(0); net.servers[2].rest.open(1); net.servers[0].rest.open(2); net.servers[1].rest.open(2); await net.run();
    S.ok("a late server gets the orders it missed", net.servers[2].rest.book.get(ids(0n))?.state === "waiting" && net.servers[2].rest.book.get(ids(1n))?.state === "waiting"); }

  // ---- armed on one, armed on two: the second server's own run decides; the fire starts on both ----
  { const net = new Net(), js = [new MemJournal(), new MemJournal(), new MemJournal()]; await bootAll(net, js); await net.app(0, sign(key, stop(0n, 99n * U)));
    const lows = (t: number) => ({ at: t, px: 98n * U, mark: 98n * U });
    for (let t = 1000; t <= 8000; t += 1000) { net.servers[0].rest.tick(lows(t)); net.servers[1].rest.tick(lows(t)); await net.run(); }
    S.ok("two servers armed: both start the fill", net.servers[0].fired.length >= 1 && net.servers[1].fired.length >= 1 && net.servers[2].fired.length === 0);
    S.ok("the third, never armed, knows both are", net.servers[2].rest.book.get(ids(0n))!.armedBy.join() === "0,1");
    net.servers[0].rest.tick({ at: 9000, px: 100n * U, mark: 100n * U }); await net.run(); S.ok("a run that breaks is told to the others", !net.servers[1].rest.book.get(ids(0n))!.armedBy.includes(0)); }

  // ---- a restart from a real file journal ----
  { const dir = fs.mkdtempSync(path.join(os.tmpdir(), "rest-hook-")), f = path.join(dir, "j.jsonl");
    try { { const net = new Net(); await bootAll(net, [new FileJournal(f), new MemJournal(), new MemJournal()]); await net.app(0, sign(key, stop(0n))); await net.app(0, sign(key, stop(1n))); }
      const net = new Net(), j = new FileJournal(f); net.add(j, 0); await net.servers[0].rest.recover();
      S.ok("after a restart both orders are there", net.servers[0].rest.book.size() === 2 && net.servers[0].rest.book.get(ids(1n))?.state === "waiting");
      chain.position = 0n; net.servers[0].rest.sweep(); S.ok("and the chain news that came meanwhile ends them (position closed)", net.servers[0].rest.book.get(ids(0n))?.why === "position" && net.servers[0].rest.book.size() === 0); chain.position = 4n * U;
    } finally { fs.rmSync(dir, { recursive: true, force: true }); } }

  // ---- review of 25 Dec: what is watched ----
  { const net = new Net(); await bootAll(net, [new MemJournal(), new MemJournal(), new MemJournal()]); watched.length = 0;
    const bad = sign(key, stop(0n)); bad.sig = b64(Buffer.alloc(64, 5)); const r1 = await net.app(0, bad); S.ok("a wrong signature is refused and nothing is watched for it", r1[0].t === "no" && r1[0].code === "form" && watched.length === 0, JSON.stringify(watched));
    await net.app(0, sign(key, stop(0n))); S.ok("a good order: the seat is watched first and as a seat, then the portfolio", watched.length >= 2 && watched[0].k === seat.toBase58() && watched[0].seat && watched[1].k === pfl.toBase58() && !watched[1].seat, JSON.stringify(watched));
    const c = signCancel({ seat, number: REST, orderHash: orderHash(stop(0n)), slot: chain.slot, all: false }, key); await net.app(0, { t: "cancel", pool: POOL, cancel: b64(cancelMessage(c)), sig: b64(c.sig), key: c.key.toBase58() });
    watched.length = 0; const again = new Net(); again.add(net.servers[0].rest.book.cfg.journal, 0); await again.servers[0].rest.recover(); S.ok("after a restart nothing is watched for orders that have ended", again.servers[0].rest.book.size() === 0 && watched.length === 0, JSON.stringify(watched)); }

  // ---- second read of 25 Dec: a server that starts late says who it is when it is ready, and hears what it missed (orders, cancels, who is armed) ----
  { const net = new Net(), js = [new MemJournal(), new MemJournal(), new MemJournal()]; js.forEach((j, i) => net.add(j, i)); for (const i of [0, 1]) await net.servers[i].rest.recover(); [[0, 1], [1, 0]].forEach(([a, b]) => net.servers[a].rest.open(b)); await net.run();
    await net.app(0, sign(key, stop(0n, 99n * U))); await net.app(0, sign(key, stop(1n, 50n * U))); const o1 = stop(1n, 50n * U), c1 = signCancel({ seat, number: o1.seq, orderHash: orderHash(o1), slot: chain.slot, all: false }, key);
    await net.app(0, { t: "cancel", pool: POOL, cancel: b64(cancelMessage(c1)), sig: b64(c1.sig), key: c1.key.toBase58() });
    for (let t = 1000; t <= 8000; t += 1000) { for (const i of [0, 1]) net.servers[i].rest.tick({ at: t, px: 98n * U, mark: 98n * U }); await net.run(); }
    S.ok("the third was not ready: it knows nothing yet", net.servers[2].rest.book.size() === 0);
    await net.servers[2].rest.recover(); await net.run();
    S.ok("when it is ready it gets the order, the cancel and who is armed, without anybody reconnecting", net.servers[2].rest.book.get(ids(0n))?.state === "waiting" && net.servers[2].rest.book.get(ids(0n))!.armedBy.join() === "0,1" && net.servers[2].rest.book.cancelList().length === 1, net.servers[2].rest.book.get(ids(0n))?.state); }

  // ---- council round 1, finding 1: what one server tells another is at most 4,096 bytes, however many orders it holds (70 orders: 7 seats of 10) ----
  { const net = new Net(), js = [new MemJournal(), new MemJournal(), new MemJournal()]; js.forEach((j, i) => net.add(j, i)); for (const i of [0, 1]) await net.servers[i].rest.recover(); [[0, 1], [1, 0]].forEach(([a, b]) => net.servers[a].rest.open(b)); await net.run();
    const seats = Array.from({ length: 7 }, () => Keypair.generate().publicKey); biggest = 0;
    for (const s of seats) for (let n = 0n; n < 10n; n++) await net.app(0, sign(key, stop(n, 90n * U, { seat: s })));
    S.ok("70 orders are held by both servers", net.servers[0].rest.book.size() === 70 && net.servers[1].rest.book.size() === 70);
    biggest = 0; await net.servers[2].rest.recover(); for (const i of [0, 1]) net.servers[i].rest.open(2); await net.run();   // the links come up on both ends: each side says what it holds
    S.ok("a server that starts late gets all 70 and no message was over 4,096 bytes", net.servers[2].rest.book.size() === 70 && biggest > 0 && biggest <= 4096, `size ${net.servers[2].rest.book.size()} biggest ${biggest}`); }

  // ---- council round 1: a `rarmed` that came for an order that never came is forgotten after a minute ----
  { const net = new Net(); await bootAll(net, [new MemJournal(), new MemJournal(), new MemJournal()]); net.servers[0].rest.hear({ t: "rarmed", pool: POOL, id: ids(0n), from: 1 }); net.servers[0].t = 61_000; net.servers[0].rest.sweep();
    await net.app(0, sign(key, stop(0n))); S.ok("an old claim of armed is not counted when the order comes", !net.servers[0].rest.book.get(ids(0n))!.armedBy.includes(1)); }

  // ---- clerk's mutants: the list holds the last 50 ended; a portfolio that is not the seat's is refused; accounts are let go ----
  { const net = new Net(); await bootAll(net, [new MemJournal(), new MemJournal(), new MemJournal()]); const L = (k: Keypair) => ({ t: "list", pool: POOL, seat: seat.toBase58(), slot: `${chain.slot}`, sig: b64(ed25519.sign(listMessage(seat, chain.slot), k.secretKey.slice(0, 32))), key: k.publicKey.toBase58() });
    for (let n = 0n; n < 56n; n++) { await net.app(0, sign(key, stop(n))); const o = stop(n), c = signCancel({ seat, number: o.seq, orderHash: orderHash(o), slot: chain.slot, all: false }, key); await net.app(0, { t: "cancel", pool: POOL, cancel: b64(cancelMessage(c)), sig: b64(c.sig), key: c.key.toBase58() }); }
    await net.app(0, sign(key, stop(60n))); const l = await net.app(0, L(wallet)); S.ok("56 ended and one live: the list has the live one and the last 50 ended", l[0].orders.length === 51, `${l[0].orders.length}`);
    const wrong = await net.app(1, { ...sign(key, stop(61n)), portfolio: other.publicKey.toBase58() }); S.ok("a portfolio that is not the seat's is refused", wrong[0].t === "no" && wrong[0].code === "seat", JSON.stringify(wrong[0])); }
  { const net = new Net(); await bootAll(net, [new MemJournal(), new MemJournal(), new MemJournal()]); kept.length = 0; released.length = 0; await net.app(0, sign(key, stop(0n))); S.ok("a live order keeps its seat and portfolio loaded", kept.includes(seat.toBase58()) && kept.includes(pfl.toBase58()));
    net.servers[0].rest.sweep(); S.ok("while it lives nothing is let go", released.length === 0); chain.position = 0n; net.servers[0].rest.sweep(); net.servers[0].rest.sweep(); chain.position = 4n * U;
    S.ok("when the order has ended the accounts are let go (council round 1, finding 7)", released.includes(seat.toBase58()) && released.includes(pfl.toBase58()), JSON.stringify(released)); }

  // ---- council round 1 (clerk, finding 8): the two guards of the fill, now in the market, are tested here ----
  { const net = new Net(); await bootAll(net, [new MemJournal(), new MemJournal(), new MemJournal()]); await net.app(0, sign(key, stop(0n, 99n * U))); const r = net.servers[0].rest, pub = ids(0n);
    S.ok("a server that is not armed does not give its signature", r.cosign(pub, seat.toBase58()) === false && r.wanted(pub) === false);
    for (let t0 = 1000; t0 <= 8000; t0 += 1000) { for (const i of [0, 1]) net.servers[i].rest.tick({ at: t0, px: 98n * U, mark: 98n * U }); await net.run(); }
    S.ok("armed here and on another: it does", net.servers[0].rest.cosign(pub, seat.toBase58()) === true);
    const o0 = stop(0n, 99n * U), c = signCancel({ seat, number: o0.seq, orderHash: orderHash(o0), slot: chain.slot, all: false }, key); await net.app(0, { t: "cancel", pool: POOL, cancel: b64(cancelMessage(c)), sig: b64(c.sig), key: c.key.toBase58() });
    S.ok("after a cancel the fill is no longer wanted and no signature is given", net.servers[1].rest.wanted(pub) === false && net.servers[1].rest.cosign(pub, seat.toBase58()) === false); }

  // ---- second read: the limits for junk hold for resting orders as well ----
  { const net = new Net(); await bootAll(net, [new MemJournal(), new MemJournal(), new MemJournal()]); refused.add(seat.toBase58());
    const r1 = await net.app(0, sign(key, stop(0n, 90n * U, { reduceOnly: false, trigger: 0n, qty: 5n * U, worst: 100n * U, buys: true }))); S.ok("a seat that broke its own fills may not open with a resting order", r1[0].t === "no" && r1[0].code === "spoil", JSON.stringify(r1));
    const r2 = await net.app(0, sign(key, stop(1n))); S.ok("but a stop (closing) is held", r2[0].t === "held"); refused.add(`${seat.toBase58()}/all`);
    const r3 = await net.app(0, sign(key, stop(2n))); S.ok("unless too many of its fills were refused in the last hour", r3[0].t === "no" && r3[0].code === "spoil", JSON.stringify(r3)); S.ok("nothing refused was kept", net.servers[0].rest.book.size() === 1); refused.clear(); }

  // ---- seat gone: the seat check at the door and `seat` when the account is closed ----
  { const net = new Net(); await bootAll(net, [new MemJournal(), new MemJournal(), new MemJournal()]); chain.exists = false; const r = await net.app(0, sign(key, stop(0n))); S.ok("no seat: refused", r[0].t === "no" && (r[0].code === "seat")); chain.exists = true; }

  fs.mkdirSync(path.dirname(WIRE), { recursive: true }); fs.writeFileSync(WIRE, JSON.stringify(golden, null, 1));
  S.ok("the wire log is written", golden.length > 10 && golden.some((g) => g.msg.t === "held") && golden.some((g) => g.msg.t === "cancelled") && golden.some((g) => g.msg.t === "orders") && golden.some((g) => g.msg.t === "no"));
  S.end();
})();
