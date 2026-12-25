/**
 * One of three price servers for pool orders (docs/pool-orders.md). CFG: a JSON file { idx, host, port, peers: [url x3], rpc, wss, send?: [url], feed, burst?: messages at once from one connection (20), keys,
 * keyFile, markets: file }. The servers know each other by their price keys. The markets file is read again when it changes: [{ pool, relayCfg, relayRoot, pusherSet, capUsd, minUsd }].
 * An app sends its signed order to all three. Each waits for the first price made after the order arrived and tells the others; the first that is up builds
 * the transaction, gets one more signature and sends it. If it is silent, the next one does the same. Only one can land: the order number. Each passes the
 * order on as well, so all three have it even if the app wrote to one or two only.
 */
import fs from "node:fs";
import http from "node:http";
import { randomBytes } from "node:crypto";
import WebSocket from "ws";
import bs58 from "bs58";
import { Connection, Keypair, PublicKey, type VersionedTransaction } from "@solana/web3.js";
import * as ord from "../client/orders.js";
import * as core from "../core2/index.js";
import { ed25519 } from "@noble/curves/ed25519";
import { Book, triggerReached } from "../resting/book.js";
import { RestMarket } from "../resting/market.js";
import { FileJournal } from "../resting/journal.js";
import { LIMITS, PUBLIC_RULE, USER_RULE, type Info, type SeatView } from "../resting/types.js";
import { accept, Answers, big, check, coSign, fillTx, greeting, idle, idOf, jobId, No, OWN_DOING, Partners, same, sigOf, Slots, Spoilt, terms, type Fill, type Market, type Signed, type Words } from "./rules.js";

const cfg = JSON.parse(fs.readFileSync(process.env.CFG!, "utf8")), pk = (s: string) => new PublicKey(s), me: number = cfg.idx;
const key = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(cfg.keyFile, "utf8")))), keys: PublicKey[] = cfg.keys.map(pk);
if (!keys[me]?.equals(key.publicKey)) throw new Error("the key file is not the key at `idx`");
const LEAD_MS = 150, SIGN_MS = 120, SEND_MS = 150, /** a signature that comes later than this was kept back */ LATE_MS = 500, /** how long a leader waits for the third server's word on an order */ WORD_MS = 250, /** a market whose last price is older than this has no live price; a waiting order gives up after WAIT_MS */ PRICE_AGE_MS = 12_000, WAIT_MS = 2500, IDLE_MS = 600_000, /** another server says that it sent the fill; if nothing has landed by then, this one does it too */ LAND_MS = 900, now = Date.now, log = (...a: any[]) => console.log(new Date().toISOString(), ...a);
/** tests only: a one-way delay on every message between machines */
const D = { peer: cfg.delay?.peer ?? 0, rpc: cfg.delay?.rpc ?? 0 }, later = (ms: number, f: () => void) => { if (ms) setTimeout(f, ms); else f(); };

// ---- the chain ----
const conn = new Connection(cfg.rpc, { wsEndpoint: cfg.wss, commitment: "processed" }); let slot = 0n, blockhash = ""; const slots = new Slots(), sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms));
type Acc = { a: { owner: PublicKey; data: Buffer }; /** slot of the last change that we heard of */ at: number; sub: number; used: number; keep: boolean; wake: Set<() => void> }; const acc = new Map<string, Acc>(), loading = new Map<string, Promise<void>>(); const MOST_ACC = 20_000, MOST_LOADING = 300;
/** `fits`: what the account must be; anybody can name one */
function watch(k: PublicKey, fits: (a: { owner: PublicKey; data: Buffer }) => boolean, keep = false): Promise<void> {
  const id = k.toBase58(), x = acc.get(id); if (x) { x.used = now(); if (keep) x.keep = true; return Promise.resolve(); } const going = loading.get(id); if (going) return going;
  if (!keep) {
    if (loading.size >= MOST_LOADING) return Promise.reject(new No("busy", "too many new accounts at once"));
    if (acc.size >= MOST_ACC) { const old = [...acc].filter(([, y]) => !y.keep && now() - y.used > 10_000).sort((y, z) => y[1].used - z[1].used).slice(0, MOST_ACC / 10); if (!old.length) return Promise.reject(new No("busy", "too many accounts")); old.forEach(([i, y]) => forget(i, y)); }
  }
  const p = (async () => {
    // an account that is not what it should be costs one question and no subscription
    if (!keep) { const a = await conn.getAccountInfo(k, "processed"); if (!a || !fits(a as any)) throw new No("seat", "no such account"); }
    let early: any; const sub = conn.onAccountChange(k, (a, c) => { const y = acc.get(id); if (!y) { early = a; return; } y.a = a as any; y.at = c.slot; y.wake.forEach((f) => f()); }, "processed");
    try { const a = early ?? (await conn.getAccountInfo(k, "processed")); if (!a || !fits(a as any)) throw new No("seat", "no such account"); acc.set(id, { a: early ?? a, at: 0, sub, used: now(), keep, wake: new Set() }); } catch (e) { conn.removeAccountChangeListener(sub).catch(() => {}); throw e; }
  })().finally(() => loading.delete(id)); loading.set(id, p); return p;
}
const forget = (id: string, x: Acc) => { acc.delete(id); conn.removeAccountChangeListener(x.sub).catch(() => {}); }, isSeat = (a: { owner: PublicKey; data: Buffer }) => a.owner.equals(rc) && a.data.length === ord.SEAT_SIZE, any = () => true;
setInterval(() => { for (const [id, x] of acc) if (!x.keep && now() - x.used > IDLE_MS) forget(id, x); }, 60_000);
const holds = (k: PublicKey) => core.marketsOf(core.parsePortfolio(acc.get(k.toBase58())!.a.data)).length > 0, seqNow = (seat: PublicKey) => { const x = acc.get(seat.toBase58()); return x ? ord.seatFields(rc, x.a).seq : 0n; };
const parsed = <T>(k: PublicKey, f: (b: Buffer) => T): T => f(acc.get(k.toBase58())!.a.data);
/** contracts of the pool's market that the portfolio holds, long > 0, as the program counts them */
const posOf = (portfolio: PublicKey, market: PublicKey) => {
  const l = core.openLegs(parsed(portfolio, core.parsePortfolio)).find((x) => x.market.equals(market)); if (!l) return 0n;
  const k = parsed(market, core.parseMarket), long = l.side === 1, oi = long ? k.oiLong : k.oiShort, all = long ? k.rawBasisLong : k.rawBasisShort, n = all === 0n ? 0n : oi >= all ? l.rawBasis : (l.rawBasis * oi) / all; return long ? n : -n;
};
/** What is kept here is `processed`. When the cluster drops a block, no news says so, and the state after a fill that never was would stay. So it can be read once more, past a
 *  cache that may stand before the node (none answers a dataSlice). False: the node does not answer, or is behind what is known here of the first one. */
async function fresh(ks: PublicKey[]): Promise<boolean> {
  const got = await conn.getMultipleAccountsInfoAndContext(ks, { commitment: "processed", dataSlice: { offset: 0, length: 1_000_000 } }).catch((e) => { log("read again:", e.message); return null; }); if (!got) return false;
  const ok = got.context.slot >= (acc.get(ks[0].toBase58())?.at ?? 0); got.value.forEach((a, i) => { const y = acc.get(ks[i].toBase58()); if (a && y && got.context.slot >= y.at) { y.a = a as any; y.at = got.context.slot; y.wake.forEach((f) => f()); } }); return ok;
}
/** The seat, its portfolio and the pool's side: at most once a second for a seat, and `most` for all. */
const readAgain = new Map<string, { at: number; p: Promise<boolean> }>();
function seatAgain(m: Served, s: Signed, most: () => boolean): Promise<boolean> {
  const id = s.o.seat.toBase58(), was = readAgain.get(id); if (was && now() - was.at < 1000) return was.p; if (!most()) return Promise.resolve(false);
  const p = fresh([s.o.seat, s.portfolio, m.pool.lpPortfolio, m.pool.market]); readAgain.set(id, { at: now(), p }); if (readAgain.size > 1000) for (const [k, x] of readAgain) if (now() - x.at >= 1000) readAgain.delete(k); return p;
}
/** The seat, as soon as this order is its next one: an order may be signed while the one before it is on its way. */
async function seatReady(m: Served, s: Signed, end: number) {
  await watch(s.o.seat, isSeat); const e = acc.get(s.o.seat.toBase58()); if (!e) throw new No("busy", "try again"); let pf: Acc | undefined;
  const change = (y: Acc, ms: number) => new Promise<void>((ok) => { const f = () => { y.wake.delete(f); clearTimeout(t); ok(); }, t = setTimeout(f, ms); y.wake.add(f); });
  while (s.o.madeSlot > slot + 2n && now() < end) await sleep(50);
  for (;;) {
    let x: ord.Seat; try { x = ord.seatFields(rc, e.a); } catch { throw new No("seat", "not a seat"); }
    if (!x.portfolio.equals(s.portfolio) || !x.rcfg.equals(m.pool.cfg)) throw new No("seat", "not a seat of this pool, or another portfolio");
    if (!ord.mayTrade(x, s.key, slot)) throw new No("key", "this key may not trade for the seat"); if (x.asked && !(x.forced && s.o.reduceOnly)) throw new No("asked", x.forced ? "the pool is closing this position: only closes" : "the seat waits for a close on chain");
    if (!pf) { await watch(s.portfolio, any); pf = acc.get(s.portfolio.toBase58()); if (!pf) throw new No("busy", "try again"); continue; } // only now: it is the seat's own, and the key is right
    if (x.seq === s.o.seq) break; if (x.seq > s.o.seq || now() > end) throw new No("number", `the next number is ${x.seq}`);
    if (now() > end - 800) void seatAgain(m, s, mayRead); // the news of the fill before is late, or lost; whichever comes first ends the wait
    await change(e, 200);
  }
  if (pf!.at < e.at) await change(pf!, 200); // the fill before this one changed the portfolio too, and that news comes on its own
}
/** All that the state kept here has to say against an order. It may be the state of a block that is gone, so nobody is refused for it before it was read again. */
async function stateReady(m: Served, s: Signed) {
  const end = now() + 1500, look = async () => { await seatReady(m, s, end); const pos = posOf(s.portfolio, m.pool.market), e = idle(s.o, pos) ?? big(s.o, m.px, pos, m.min); if (e) throw e; };
  try { await look(); } catch (e: any) {
    if (!acc.has(s.o.seat.toBase58())) throw e; // nothing is kept of it: the node has just said so
    // a key that may trade, or anybody at all: strangers share a small part of the reads, so they cannot use up those of the others
    const sure = await Promise.race([seatAgain(m, s, e.code === "key" || e.code === "seat" ? mayReadForAny : mayRead), sleep(700).then(() => false)]);
    if (!sure) throw new No("busy", "the state of the seat is not certain: try again"); await look();
  }
}

// ---- markets and prices ----
type Served = Market & { cap: bigint; min: bigint; answers: Answers; px: bigint; at: number; /** resting orders */ rest: RestMarket }; const markets = new Map<string, Served>(); let rc!: PublicKey;
async function serve(x: any) {
  const id: string = x.pool.cfg, old = markets.get(id); if (old) { old.cap = BigInt(x.capUsd); old.min = BigInt(x.minUsd); old.rest.book.cfg.limits.minUsd = old.min; return; }
  const pool = Object.fromEntries(Object.entries(x.pool).map(([k, v]) => [k, pk(v as string)])) as ord.Pool; rc = pool.program; await Promise.all([watch(pool.lpPortfolio, any, true), watch(pool.market, any, true)]);
  const relay = await conn.getAccountInfo(pk(x.relayCfg)); if (!relay) throw new Error(`${x.relayCfg}: no relay account`); const source = new PublicKey(relay.data.subarray(72, 104));
  const sm: Served = { pool, relayCfg: pk(x.relayCfg), relayRoot: pk(x.relayRoot), pusherSet: pk(x.pusherSet), source, cap: BigInt(x.capUsd), min: BigInt(x.minUsd), answers: new Answers(slot), px: 0n, at: 0, rest: undefined as any };
  sm.rest = restMarket(sm, x); // a journal that cannot be read throws here: the market is not served at all, and the next look at the markets file tries again
  markets.set(id, sm); conn.onLogs(pool.cfg, (l) => landed(l.signature, l.err, l.logs), "processed"); log("serves", id);
  // in the background: prices and ordinary orders do not wait for the seats of old orders to be read; resting orders are answered `busy` until it is done
  const recover = () => sm.rest.recover().catch((e) => { log("rest: recovery failed, again in 5 s:", e.message); setTimeout(recover, 5000); }); recover();
}
let readAt = 0; async function readMarkets() { const t = fs.statSync(cfg.markets).mtimeMs; if (t === readAt) return; readAt = t; for (const x of JSON.parse(fs.readFileSync(cfg.markets, "utf8"))) await serve(x).catch((e) => { readAt = 0; log("market:", e.message); }); }
const priced = (line: string) => { const t = JSON.parse(line), m = markets.get(t.m); if (!m) return; const px = BigInt(t.px); if (px <= 0n || typeof t.at !== "number") return; m.px = px; m.at = t.at; if (t.capUsd !== undefined && t.capUsd !== null) m.cap = BigInt(t.capUsd); m.answers.tick({ at: t.at, px }, slot); m.rest?.tick({ at: t.at, px, mark: markOf(m) }); };
/** prices: from a web socket, or (http://) one JSON line each from the feed service next to this server (keeper: lean-orders-feed.ts), which is told what is open */
function feed() {
  if (!cfg.feed.startsWith("http")) { const w = new WebSocket(cfg.feed); w.on("message", (d) => { try { priced(String(d)); } catch (e: any) { log("feed:", e.message); } }); w.on("close", () => setTimeout(feed, 200)); w.on("error", () => {}); return; }
  let rest = "", again = () => { again = () => {}; setTimeout(feed, 200); };
  http.get(`${cfg.feed}/ticks`, (r) => { r.setEncoding("utf8"); r.on("data", (d: string) => { const l = (rest + d).split("\n"); rest = l.pop()!; l.forEach((x) => { try { priced(x); } catch {} }); }); r.on("close", () => again()); r.on("error", () => again()); }).on("error", () => again());
}
/** the feed service reads the token's pools at once for a waiting order */
const wanted = (id: string) => { if (cfg.feed.startsWith("http")) fetch(`${cfg.feed}/order?m=${id}`).catch(() => {}); };
const toldHot = new Map<string, number>(), hot = (id: string) => { if (!cfg.feed.startsWith("http") || now() - (toldHot.get(id) ?? 0) < 60_000) return; toldHot.set(id, now()); fetch(`${cfg.feed}/hot?m=${id}`).catch(() => toldHot.delete(id)); };

// ---- the other servers ----
type Job = { m?: Served; s?: Signed; prices: Map<number, bigint>; /** what the others said with their prices */ words: Map<number, Words>; /** which of the others know this order: they have it, or can do nothing with it */ word: Set<number>; /** when it was passed on */ passed: number; /** the transaction that is on its way */ sent: string; /** all that were on their way */ sigs: Set<string>; steps: Record<string, number>; tell: Set<(x: any) => void>; go?: () => void; over: boolean; /** over because its fill landed, in a block that may still be dropped */ filled?: boolean; /** how often it was tried once more */ again: number; /** which refreshes the last try had */ flags?: string; /** what the others said before the order was here */ early: { from: number; f: () => void }[]; /** how often each of the others has asked or told something that costs a signature check */ heard: Map<number, number>; /** a resting order's job (resting/book.ts) */ rest?: boolean; timer?: ReturnType<typeof setTimeout>; };
/** keyed by `jobId`: an order that failed and the next one with the same number have nothing to do with each other */
const jobs = new Map<string, Job>(), bySig = new Map<string, string>(), fromPeer = keys.map(() => 0);
/** `from`: another server speaks of an order that is not here (yet); each has its own share, so none can fill the table for all */
function jobOf(id: string, from?: number) {
  let j = jobs.get(id); if (j) return j; if (typeof id !== "string" || id.length > 120) throw new Error("no order's name");
  if (from === undefined ? jobs.size > 40_000 : fromPeer[from] >= 10_000) throw new No("busy", "too many orders"); if (from !== undefined) fromPeer[from]++;
  jobs.set(id, (j = { prices: new Map(), words: new Map(), word: new Set(), passed: 0, sent: "", sigs: new Set(), steps: {}, tell: new Set(), over: false, again: 0, early: [], heard: new Map() })); j.timer = setTimeout(() => { j!.sigs.forEach((x) => bySig.delete(x)); jobs.delete(id); if (from !== undefined) fromPeer[from]--; }, 30_000); (j as any).from = from; return j;
}
/** a resting order's job lives as long as tries are made at it */
const touch = (id: string) => { const j = jobs.get(id); if (!j) return; clearTimeout(j.timer); const from: number | undefined = (j as any).from; j.timer = setTimeout(() => { j.sigs.forEach((x) => bySig.delete(x)); jobs.delete(id); if (from !== undefined) fromPeer[from]--; }, 30_000); };
const say = (id: string, x: any) => jobs.get(id)?.tell.forEach((f) => f({ ...x, id: pubOf(id), job: id })), pubOf = (id: string) => id.slice(0, id.lastIndexOf("/")), held = (id: string) => { const j = jobs.get(id), e = j?.m?.answers.get(pubOf(id)); return e && j!.s && Buffer.compare(e.s.sig, j!.s.sig) === 0 ? e : undefined; }, spoilt = new Spoilt(), /** fills of a seat that the program refused, closing ones too: the servers paid for them */ costly = new Spoilt(20, 3_600_000), partners = new Partners();
const peers: (WebSocket | undefined)[] = [], asks = new Map<string, (from: number, s: Uint8Array | null) => void>();
/** The two servers know each other by their price keys: the one that is called sends a fresh number, the other one signs it. Nothing that comes back this way
 *  is believed: another server speaks over its own call. */
function dial(i: number) {
  const w = new WebSocket(cfg.peers[i], { headers: { "x-peer": `${me}` } }); w.on("close", () => { if (peers[i] === w) { peers[i] = undefined; markets.forEach((m) => m.rest?.gone(i)); } setTimeout(() => dial(i), 200); }); w.on("error", () => {});
  w.on("message", (d) => { try { const x = JSON.parse(String(d)); if (x.t !== "who" || !/^[0-9a-f]{32}$/.test(x.n)) return; w.send(JSON.stringify({ t: "iam", sig: Buffer.from(ed25519.sign(greeting(me, i, x.n), key.secretKey.subarray(0, 32))).toString("base64") })); peers[i] = w; markets.forEach((m) => m.rest?.open(i)); } catch (e: any) { log("peer:", e.message); } });
}
const tell = (i: number, x: any) => later(D.peer, () => { const w = peers[i]; if (w?.readyState === WebSocket.OPEN) w.send(JSON.stringify(x)); }), tellAll = (x: any) => keys.forEach((_, i) => i !== me && tell(i, x));
const wire = (f: Fill) => ({ ...f, pa: `${f.pa}`, pb: `${f.pb}`, cap: `${f.cap}`, seen: `${f.seen}` }), unwire = (f: any): Fill => ({ ...f, pa: BigInt(f.pa), pb: BigInt(f.pb), cap: BigInt(f.cap), seen: BigInt(f.seen) });
const pass = (m: Served, s: Signed) => ({ t: "order", pool: m.pool.cfg.toBase58(), key: s.key.toBase58(), sig: Buffer.from(s.sig).toString("base64"), order: ord.orderMessage(s.o).toString("base64"), portfolio: s.portfolio.toBase58() });
const read = (x: any): Signed => ({ key: pk(x.key), sig: Buffer.from(String(x.sig), "base64"), o: ord.parseOrder(Buffer.from(String(x.order), "base64")), portfolio: pk(x.portfolio) }), up = () => keys.map((_, i) => i).filter((i) => i !== me && peers[i]?.readyState === WebSocket.OPEN);
/** Another server has taken this order. If one with the same number is open here, the trader has signed two: neither gets a signature here, and the other server
 *  hears of ours, so it does the same. (A refused one counts until its last slot: it may still be alive somewhere.) Else it is an order like any other. */
function passed(from: number, x: any) {
  const m = markets.get(String(x.pool)), s = read(x), id = jobId(s), j = jobOf(id, from), known = j.word.has(from); j.word.add(from); if (!m) return tell(from, { t: "word", id }); const r = m.answers.rival(s, slot, now());
  if (r) { if (known || often(j, from)) return; tell(from, pass(m, r)); return twice(m, s, r); }
  if (j.s || known) return; // it has been passed on from here, or it is on its way through the checks
  order(x, () => {}).catch((e) => log("order:", e.message));
}
/** `s` came from another server, `r` is open here and has the same number */
function twice(m: Served, s: Signed, r: Signed) {
  const seat = acc.get(s.o.seat.toBase58()), k = jobId(r), y = jobs.get(k); if (!seat || y?.sent || s.o.lastSlot < slot || !ed25519.verify(s.sig, ord.orderMessage(s.o), s.key.toBytes()) || !ord.mayTrade(ord.seatFields(rc, seat.a), s.key, slot)) return;
  log("two orders with one number:", k, jobId(s)); m.answers.refuse(r, TWICE); if (y && !y.over) { y.over = true; say(k, { t: "no", code: TWICE.code, why: TWICE.message, never: m.answers.never(r), by: me }); }
}
const TWICE = new No("twice", "another order with this number may still fill: wait until its last slot has passed");
/** a few for each order: every one costs a millisecond */
const often = (j: Job, from: number) => { const n = (j.heard.get(from) ?? 0) + 1; j.heard.set(from, n); return n > 12; };
/** Another server's fill with both signatures, rebuilt here and checked: only then this one waits for it, and only so long. */
function theirs(id: string, f: Fill, sigs: string[]) {
  const j = jobs.get(id); if (!j?.s || !j.m || !keys[f.a] || !keys[f.b] || f.a === f.b || j.sigs.has(sigs[0])) return;
  const msg = fillTx(j.m, keys, j.s, f).message.serialize(); [f.a, f.b].forEach((i, n) => { if (!ed25519.verify(bs58.decode(sigs[n]), msg, keys[i].toBytes())) throw new Error("not the signatures of this fill"); }); onWay(id, sigs[0]);
}
/** a whole fill is on its way: if nothing has landed after a while, this server tries once more */
function onWay(id: string, name: string, more = {}) {
  const j = jobs.get(id)!; bySig.set(name, id); j.sigs.add(name); if (j.sent || j.over) return; j.sent = name; say(id, { t: "sent", sig: name, ...more });
  setTimeout(() => { if (!j.over && j.sent === name && held(id)) { log("nothing landed, once more:", id); j.sent = ""; lead(id).catch((e) => log("lead:", e.message)); } }, LAND_MS);
}
/** Both signers send it, again and again, as long as it can land; after the news of its fill about once a second: the block may be dropped, and a transaction lands only once. */
function launch(id: string, tx: VersionedTransaction, f: Fill) {
  const j = jobs.get(id)!, s = j.s!, raw = Buffer.from(tx.serialize()).toString("base64"), name = bs58.encode(tx.signatures[0]), body = JSON.stringify({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: [raw, { encoding: "base64", skipPreflight: true, maxRetries: 0, preflightCommitment: "processed" }] });
  const send = () => later(D.rpc, () => { for (const u of cfg.send ?? [cfg.rpc]) fetch(u, { method: "POST", headers: { "content-type": "application/json" }, body }).then(async (x) => { const y: any = await x.json(); if (y.error) log("send:", y.error.message); }).catch((e) => log("send:", e.message)); });
  send(); j.steps.sent = now(); let n = 0; const t = setInterval(() => { if ((j.over && !j.filled) || slot > s.o.lastSlot || slot > f.seen + ord.FRESH_SLOTS) clearInterval(t); else if ((!j.filled && seqNow(s.o.seat) <= s.o.seq) || ++n % 6 === 0) send(); }, SEND_MS);
  keys.forEach((_, i) => i !== f.a && i !== f.b && tell(i, { t: "sent", id, sigs: [name, bs58.encode(sigOf(tx, keys[f.b]))], f: wire(f) })); onWay(id, name, { by: me, steps: j.steps }); // no price before the fill is on its way
}
function hear(from: number, x: any) {
  if (x.t === "price") { const j = jobOf(x.id, from), px = BigInt(x.px), w = { seen: BigInt(x.seen), cap: BigInt(x.cap) }; j.word.add(from); if (px <= 0n) return;
    // a resting order is tried again and again: a newer price of the same server replaces its older one, and a price from another moment than ours is none (x.r)
    if (x.r === 1 && !near(w.seen)) return; if (!j.prices.has(from) || (x.r === 1 && w.seen > (j.words.get(from)?.seen ?? 0n))) { j.prices.set(from, px); j.words.set(from, w); } j.go?.(); }
  else if (typeof x.t === "string" && x.t.startsWith("r")) markets.get(String(x.pool))?.rest?.hear({ ...x, from });
  else if (x.t === "order") { if (mayPass[from]()) passed(from, x); }
  else if (x.t === "word") jobOf(x.id, from).word.add(from);
  else if (x.t === "sent") { const j = jobOf(x.id, from), f = unwire(x.f), go = () => { if (!often(j, from)) theirs(x.id, f, x.sigs.slice(0, 2).map(String)); }; if (j.s) go(); else if (j.early.filter((y) => y.from === from).length < 2) j.early.push({ from, f: go }); }
  else if (x.t === "sig") asks.get(x.ask)?.(from, x.sig ? Buffer.from(x.sig, "base64") : null);
  else if (x.t === "sign") {
    const f = unwire(x.f), j = jobs.get(x.id), m = j?.m; let tx: VersionedTransaction | null = null;
    try { if (!m || !held(x.id) || f.a !== from || often(j!, from)) throw new Error("sign: no such order here"); if (j!.s!.o.resting && !m.rest.cosign(pubOf(x.id), j!.s!.o.seat.toBase58())) throw new Error("sign: not armed here"); tx = coSign({ idx: me, now: now(), key, keys, m, cap: m.cap, slot, mark: markOf(m), pos: posOf(j!.s!.portfolio, m.pool.market) }, m.answers, pubOf(x.id), f, Buffer.from(String(x.sig), "base64")); } catch (e: any) { log("no signature:", e.message); }
    tell(from, { t: "sig", ask: x.ask, sig: tx && Buffer.from(sigOf(tx, key.publicKey)).toString("base64") }); if (tx) launch(x.id, tx, f);
  }
}
const markOf = (m: Served) => parsed(m.pool.market, core.parseMarket).markPrice;

// ---- an order ----
async function lead(id: string) {
  const j = jobs.get(id)!, m = j.m!, s = j.s!, mine = held(id);
  /** a resting order is signed only while its book still has it firing (or sent: the same fill once more); a cancel that came meanwhile, or any end, stops it here */
  const wanted = () => { if (!s.o.resting) return true; if (m.rest.wanted(pubOf(id))) return true; m.answers.refuse(s, new No("cancelled", "the order ended meanwhile")); j.over = true; return false; };
  if (!mine || j.over || j.sent || !wanted()) return; const pa = j.prices.get(me)!, own = mine.pxSlot > s.o.madeSlot ? mine.pxSlot : s.o.madeSlot;
  const look = (...px: bigint[]) => check(s.o, markOf(m), px, posOf(s.portfolio, m.pool.market)), no = (e: No) => { m.answers.refuse(s, e); j.over = true; say(id, { t: "no", code: e.code, why: e.message, never: m.answers.never(s), by: me }); };
  { const e = look(pa); if (e) return no(e); } let apart: No | undefined, asked = false;
  // the other two in turn, then again with more patience. A price of another server that does not fit is that server's affair: the third one may agree
  for (const wait of [SIGN_MS, 3 * SIGN_MS, 6 * SIGN_MS]) { let any_ = false; for (const b of partners.of([...j.prices.keys()].filter((i) => i !== me), up(), now())) {
    // the third one may have another order with this number: then none is signed. Its word is mostly here already
    while (up().some((i) => i !== b && !j.word.has(i)) && now() < j.passed + WORD_MS && !j.over) await sleep(5);
    const pb = j.prices.get(b)!; if (j.sent || j.over || !held(id) || !wanted()) return; if (slot > own + ord.FRESH_SLOTS) break; const e = look(pa, pb); if (e) { apart = e; continue; } const both = terms(s.o, { seen: own, cap: m.cap }, j.words.get(b)!, slot); if (!both) continue; any_ = asked = true; const { seen, cap } = both;
    const f: Fill = { a: me, b, pa, pb, cap, seen, blockhash, refreshTrader: holds(s.portfolio), refreshPool: holds(m.pool.lpPortfolio) }, ask = randomBytes(8).toString("hex"), tx = fillTx(m, keys, s, f), msg = tx.message.serialize(); j.flags = `${f.refreshTrader},${f.refreshPool}`;
    if (s.o.resting) m.rest.book.gave(pubOf(id)); m.answers.sign(pubOf(id), { msg, lead: keys[me], seen, at: now() }); tx.sign([key]); const mineSig = sigOf(tx, key.publicKey), name = bs58.encode(mineSig); j.sigs.add(name); bySig.set(name, id);
    // the news of a good signature may be late, one that is kept back never comes: it is asked for until LATE_MS
    const good = (x: Uint8Array | null) => !!x && x.length === 64 && ed25519.verify(x, msg, keys[b].toBytes()), sig = await new Promise<Uint8Array | null>((ok) => { const t = setTimeout(() => ok(null), wait), end = setTimeout(() => { asks.delete(ask); partners.note(b, true, now()); }, LATE_MS); asks.set(ask, (from, x) => { if (from !== b) return; clearTimeout(t); clearTimeout(end); asks.delete(ask); const g = good(x); partners.note(b, !g, now()); ok(g ? x : null); }); tell(b, { t: "sign", ask, id, f: wire(f), sig: Buffer.from(mineSig).toString("base64") }); });
    if (!sig) continue; if (j.sent || !wanted()) return;
    tx.addSignature(keys[b], sig); j.steps.signed = now(); launch(id, tx, f); return;
  } if (!any_) { const n = j.prices.size, end = now() + wait; while (now() < end && j.prices.size === n && !j.over && !j.sent) await sleep(5); } }
  if (j.sent || j.over || !held(id)) return; if (apart && !asked) return no(apart); log("no second signature:", id); no(new No("busy", "the other servers do not answer"));
}
/** Core: a portfolio in the transaction was not refreshed, or refreshed for a market where it holds nothing */
const STALE = 122;
/** the first server that is up leads; the next one only if it stays silent */
const first = (id: string) => later(keys.filter((_, i) => i < me && peers[i]).length * LEAD_MS, () => { const j = jobs.get(id); if (j && !j.sent) lead(id).catch((e) => log("lead:", e.message)); });
/** the same order at the same price once more, after a new look at both portfolios */
async function again(id: string) {
  const j = jobs.get(id)!, ks = [j.s!.portfolio, j.m!.pool.lpPortfolio], sig = j.sent; j.again++;
  j.over = false; j.sent = ""; // at once: another server may be faster, and its news of a new try must stay
  await fresh(ks);
  // this server led and nothing has changed since: the news is late, or it was not that
  if (ks.map(holds).join() === j.flags) await sleep(200);
  if (j.sent || j.over) return;
  if (ks.map(holds).join() === j.flags) { j.over = true; j.m!.answers.refuse(j.s!, FAILED); say(id, { t: "failed", sig, error: STALE }); return; }
  first(id);
}
const FAILED = new No("failed", "the program refused the fill");
/** what the chain says about a fill that we know: its own log line, or the program's refusal */
function landed(sig: string, err: any, logs: string[]) {
  const id = bySig.get(sig), j = id ? jobs.get(id) : undefined; if (!id || !j) return; if (err) j.m?.answers.fell(pubOf(id), bs58.decode(sig)); if (j.over) return;
  if (err) {
    const code = Number(err?.InstructionError?.[1]?.Custom ?? -1), s = j.s; log("refused:", id, code, j.flags ?? "");
    if (code === ord.OERR.usedUp && j.sigs.size > 1) return; // two servers sent it: the other one's has landed, and that news is on its way
    // somebody else's fill gave the pool its first position (or took its last) meanwhile, so the refresh was wrong: the same order at the same price once more
    if (code === STALE && j.again < 2 && s && j.prices.size > 1) { again(id); return; }
    j.over = true; if (s) { j.m!.answers.refuse(s, FAILED); const seat = s.o.seat.toBase58(), px = j.m!.answers.pxSlotOf(s); 
      const mark = () => { if (code !== STALE) costly.note(seat, now()); if (OWN_DOING.has(code) || (code === ord.OERR.expired && s.o.madeSlot > px)) spoilt.note(seat, now()); };
      // "not the next number" is the trader's doing only if the number was used: the fill before it can have been in a block that was dropped
      if (code !== ord.OERR.usedUp) mark(); else seatAgain(j.m!, s, mayRead).then(() => { if (seqNow(s.o.seat) > s.o.seq) mark(); }); }
    say(id, { t: "failed", sig, error: code }); return; }
  j.over = j.filled = true;
  const e = ord.fillEvent(logs); say(id, { t: "done", sig, slot: `${slot}`, px: `${e?.px ?? 0n}`, qty: `${e?.qty ?? 0n}`, exit: e?.exit ?? false });
}
async function order(x: any, back: (x: any) => void) {
  const at = now(); let s: Signed, id = "", job = ""; const m = markets.get(String(x.pool)); try { s = read(x); id = idOf(s.o); job = jobId(s); } catch (e: any) { return back({ t: "no", id, code: "form", why: "not an order" }); }
  if (m && s.o.resting) return m.rest.take(x, back, true); // a resting order waits in the book of this market: it comes back through `fire`
  try {
    if (!m) throw new No("pool", "this server does not serve the pool"); const seat = s.o.seat.toBase58(), wait = `${job}/${randomBytes(4).toString("hex")}`;
    { const j = jobs.get(job); if (j?.s && same(j.s, s)) { j.tell.add(back); if (j.sent) back({ t: "sent", id, job, sig: j.sent }); return; } }
    m.answers.door(s, slot); if (at - m.at > PRICE_AGE_MS) throw new No("price", "no live price"); if (waiting.size >= 5_000) throw new No("busy", "too many orders"); hot(String(x.pool)); waiting.add(wait); let got: Promise<bigint>, arrived: number;
    try { ({ got, arrived } = await accept(m.answers, s, async () => {
      await stateReady(m, s);
      if (!s.o.reduceOnly && !spoilt.mayOpen(seat, now())) throw new No("spoil", "this seat broke several of its own fills"); if (!costly.mayOpen(seat, now())) throw new No("spoil", "too many fills of this seat were refused in the last hour: closing on chain works");
    }, now, () => slot)); } finally { waiting.delete(wait); }
    wanted(String(x.pool)); const j = jobOf(job); j.tell.add(back); if (j.s) { if (j.sent) back({ t: "sent", id, job, sig: j.sent }); return; } j.m = m; j.s = s; j.steps.arrived = at; j.steps.checked = arrived; j.passed = now(); tellAll(pass(m, s)); setTimeout(() => { if (!j.over) log("open after 6 s:", id, JSON.stringify(j.steps), j.prices.size, j.sent, !!held(job)); }, 6000);
    j.early.splice(0).forEach((y) => { try { y.f(); } catch (e: any) { log("peer:", e.message); } });
    try { const px = await Promise.race([got, new Promise<never>((_, no) => setTimeout(() => no(new No("price", "no live price")), Math.max(1, arrived + WAIT_MS - now())))]); j.steps.priced = now(); j.prices.set(me, px); tellAll({ t: "price", id: job, px: `${px}`, seen: `${m.answers.pxSlotOf(s)}`, cap: `${m.cap}` }); }
    catch (e: any) { const no = e instanceof No ? e : new No("busy", "try again"); if (no !== e) log("order:", e.message); m.answers.refuse(s, no); throw no; }
    let on = false; j.go = () => { if (on || j.prices.size < 2) return; on = true; first(job); }; j.go();
  } catch (e: any) { { const heard = jobs.get(job)?.word, r = m?.answers.rival(s, slot, now()); heard?.forEach((i) => tell(i, r ? pass(m!, r) : { t: "word", id: job })); if (r && heard?.size) twice(m!, s, r); } back({ t: "no", id, job, code: e.code ?? "busy", why: e.message, never: !m || m.answers.never(s), by: me }); }
}
/** orders whose seat is being looked at */
const waiting = new Set<string>();

// ---- resting orders (resting/book.ts; DESIGN.md): a limit, a stop loss, a take profit. They wait here; the book finds them due; the rest is an ordinary fill ----
const NOSEAT: SeatView = { exists: false, slot: 0n, keys: [], wallet: PublicKey.default, restBase: 0n, restUsed: 0n, asked: false, position: 0n, sideOi: 0n };
/** a price of another moment than this one (a slot or three of difference at most) is no price for a fill that is built now */
const near = (sl: bigint) => { const d = slot - sl; return d <= 3n && d >= -3n; };
/** the servers whose price for this try of a resting order is of this moment (each try has new prices; an older one stays in the job until the server says a new one) */
const freshPrices = (j: Job) => [...j.prices.keys()].filter((b) => (b === me ? (j.m?.answers.pxSlotOf(j.s!) ?? 0n) : j.words.get(b)?.seen ?? 0n) + ord.FRESH_SLOTS >= slot + 2n);
const poolId = (m: Served) => m.pool.cfg.toBase58();
/** what the chain says of a seat, or undefined while it has not been read (then nothing is decided about it) */
function viewOf(m: Served, seat: string): SeatView | undefined {
  const x = acc.get(seat); if (!x) return undefined;
  let f: ord.Seat; try { f = ord.seatFields(rc, x.a); } catch {
    // a closed account is no seat; an account that this code cannot read (a state it does not know yet) decides nothing: its orders are not ended on a guess
    return x.a.data.length === 0 || x.a.data.every((b) => b === 0) || !x.a.owner.equals(rc) ? { ...NOSEAT, slot } : undefined;
  }
  if (!acc.get(f.portfolio.toBase58())) return undefined;
  let position = 0n; try { position = posOf(f.portfolio, m.pool.market); } catch { return undefined; }
  let oi = 0n; try { const mk = parsed(m.pool.market, core.parseMarket); oi = position > 0n ? mk.oiLong : mk.oiShort; } catch { /* unknown: the book is careful */ }
  // `asked`: a close on chain is open, also the pool's own (state 2): nothing fires then, and a stop ends with the position
  return { exists: true, slot, keys: f.keys.map((k) => ({ key: k.key, end: k.end })), wallet: f.wallet, restBase: f.restBase, restUsed: f.restUsed, asked: f.asked, position, sideOi: oi };
}
/** which markets keep an account loaded for a live resting order (a portfolio or a seat may serve several) */
const keepers = new Map<string, Set<string>>();
function restMarket(m: Served, x: any): RestMarket {
  const id = poolId(m), dir: string = cfg.restDir ?? "rest"; fs.mkdirSync(dir, { recursive: true });
  const book = new Book({ me, servers: keys.length, pool: id, rule: x.rule === "public" ? PUBLIC_RULE : USER_RULE, limits: { perSeat: cfg.rest?.perSeat ?? LIMITS.perSeat, perPool: cfg.rest?.perPool ?? LIMITS.perPool, minUsd: BigInt(x.minUsd) }, journal: new FileJournal(`${dir}/${id}.jsonl`), now });
  return new RestMarket(id, book, { me, now, slot: () => slot, tell, tellAll, watch: (k, seat) => watch(k, seat ? isSeat : any), keep: (k) => { const s = k.toBase58(), w = keepers.get(s) ?? new Set<string>(); keepers.set(s, w.add(id)); const y = acc.get(s); if (y) y.keep = true; }, release: (k) => { const s = k.toBase58(), w = keepers.get(s); w?.delete(id); if (!w?.size) { keepers.delete(s); const y = acc.get(s); if (y) y.keep = false; } }, isWatched: (k) => acc.has(k.toBase58()), view: (seat) => viewOf(m, seat),
    linked: () => keys.map((_, k) => k).filter((k) => k !== me && !!peers[k]), refuse: (seat, reduceOnly) => (!reduceOnly && !spoilt.mayOpen(seat, now()) ? "this seat broke several of its own fills" : !costly.mayOpen(seat, now()) ? "too many fills of this seat were refused in the last hour" : undefined),
    portfolioOf: (seat) => { try { return ord.seatFields(rc, acc.get(seat)!.a).portfolio; } catch { return undefined; } }, last: () => (m.px ? { at: m.at, px: m.px, mark: markOf(m) } : undefined), hot: () => hot(id),
    fire: (i) => { fire(m, i).catch((e) => log("fire:", e.message)); },
    reset: (rid) => { const i = m.rest.book.get(rid), j = i && jobs.get(jobId(i.s)); if (j) { j.sent = ""; j.over = false; j.filled = false; } m.answers.reset(rid, slot, now()); }, log });
}
/** twice a second: what the chain says of the seats (rule 6), fills that never landed, orders that are due */
setInterval(() => { for (const m of markets.values()) m.rest?.sweep(); }, 500);
/** what happens to the fill of a resting order tells the book */
const restSink = (m: Served, id: string) => (x: any) => {
  if (x.t === "sent") m.rest.book.sent(id); else if (x.t === "done") m.rest.book.landed(id);
  else if (x.t === "failed") { m.rest.book.landed(id, Number(x.error)); m.answers.reset(id, slot, now()); } else if (x.t === "no") { m.rest.book.fireDropped(id); m.answers.reset(id, slot, now()); }
};
/** A due order: the first price after now, like any order; then the ordinary fill (two prices, two signatures, `lead`). Several tries are made at one job, each with new prices. */
async function fire(m: Served, i: Info) {
  const s = i.s, id = idOf(s.o), job = jobId(s), at = now(); let j: Job | undefined;
  try {
    j = jobOf(job);
    if (j.sent && !j.over) return;                                                    // a fill is on its way: the book waits for the chain
    if (at - m.at > PRICE_AGE_MS) throw new No("price", "no live price");
    { const seat = s.o.seat.toBase58(); if ((!s.o.reduceOnly && !spoilt.mayOpen(seat, at)) || !costly.mayOpen(seat, at)) throw new No("spoil", "this seat's fills were refused too often"); }   // the same gate as an ordinary order
    const got = m.answers.take(s, at, slot, true); got.catch(() => {}); wanted(poolId(m)); touch(job);
    // all three have this order (the book passes it on), so the leader need not wait for anybody's word on it
    j.m = m; j.s = s; j.over = false; j.filled = false; j.sent = ""; j.steps = { arrived: at }; j.again = 0; j.passed = 0; keys.forEach((_, k) => { if (k !== me) j!.word.add(k); }); if (!j.rest) { j.rest = true; j.tell.add(restSink(m, id)); }
    const px = await Promise.race([got, new Promise<never>((_, no) => setTimeout(() => no(new No("price", "no live price")), WAIT_MS))]);
    if (!triggerReached(s.o, px)) throw new No("hit", "the next price is back outside the trigger");
    if (m.rest.book.get(id)?.state !== "firing") throw new No("hit", "this server's own run broke meanwhile");
    j.prices.set(me, px); tellAll({ t: "price", id: job, px: `${px}`, seen: `${m.answers.pxSlotOf(s)}`, cap: `${m.cap}`, r: 1 });
    const jb = j; let on = false; j.go = () => { if (on || freshPrices(jb).length < 2) return; on = true; first(job); }; j.go();
  } catch (e: any) { if (!(e instanceof No)) log("fire:", e.message); m.rest.book.fireDropped(id); m.answers.reset(id, slot, now()); j?.prices.delete(me); }
}


// ---- the door ----
const web = http.createServer((_, r) => { r.setHeader("content-type", "application/json"); r.end(JSON.stringify({ idx: me, slot: `${slot}`, peers: keys.filter((_, i) => peers[i]).length, markets: [...markets].map(([id, m]) => ({ id, priceAgeMs: m.at ? Math.round(now() - m.at) : null })) })); });
const wss = new ((WebSocket as any).WebSocketServer ?? (WebSocket as any).Server)({ server: web, maxPayload: 4096 }), apps = new Set<WebSocket>();
/** what does not read what it gets is cut off */
const put = (w: WebSocket, y: any) => { if (w.readyState !== WebSocket.OPEN) return; if (w.bufferedAmount > 1_000_000) return w.terminate(); w.send(typeof y === "string" ? y : JSON.stringify(y)); };
/** messages a second, `most` at once */
const meter = (most: number, rate: number) => { let left = most, t = now(); return () => { const n = now(); left = Math.min(most, left + ((n - t) * rate) / 1000); t = n; if (left < 1) return false; left--; return true; }; };
/** orders that another server passes on: each costs as much as one from an app */
const mayPass = keys.map(() => meter(400, 200)), /** seats that are read once more, a second */ mayRead = meter(100, 50), mayReadForAny = meter(20, 10);
wss.on("connection", (w: WebSocket, req: http.IncomingMessage) => {
  const back = (y: any) => put(w, y), most: number = cfg.burst ?? 20, may = meter(most, most / 2); w.on("error", () => {});
  const from = req.headers["x-peer"] === undefined ? -1 : Number(req.headers["x-peer"]);
  if (from !== -1) {
    // another server: it proves that it holds the price key of its place, and may then say 2,000 things a second
    if (!Number.isInteger(from) || !keys[from] || from === me) return w.close(); const n = randomBytes(16).toString("hex"), mayPeer = meter(4000, 2000); let known = false; back({ t: "who", n });
    w.on("message", (d) => { try { if (!mayPeer()) return; const x = JSON.parse(String(d)); if (known) return hear(from, x); known = x.t === "iam" && ed25519.verify(Buffer.from(String(x.sig), "base64"), greeting(from, me, n), keys[from].toBytes()); if (!known) { log("not server", from); w.close(); } } catch (e: any) { log("peer:", from, e.message); } }); return;
  }
  apps.add(w); w.on("close", () => apps.delete(w));
  w.on("message", (d) => { let x: any; try { x = JSON.parse(String(d)); } catch { return; } if (x?.t !== "order" && x?.t !== "hello" && x?.t !== "cancel" && x?.t !== "list") return;
    if (!may()) { let id = "", job = ""; try { const o = ord.parseOrder(Buffer.from(String(x.order), "base64")); id = idOf(o); job = jobId({ o, sig: Buffer.from(String(x.sig), "base64") } as Signed); } catch {} return back({ t: "no", id, job, code: "busy", why: "too many messages", by: me }); }
    if (x.t === "order") { order(x, back).catch((e) => log("order:", e.message)); return; }
    if (x.t === "cancel" || x.t === "list") { const m = markets.get(String(x.pool)); if (!m) return back({ t: "no", id: "", code: "pool", why: "this server does not serve the pool" }); hot(String(x.pool)); (x.t === "cancel" ? m.rest.cancel(x, back, true) : m.rest.list(x, back)).catch((e) => log(x.t + ":", e.message)); return; }
    const m = markets.get(String(x.pool)); if (!m) return back({ t: "no", id: "", code: "pool", why: "this server does not serve the pool" }); hot(String(x.pool));
    (async () => { if (x.seat) { const seat = pk(x.seat); await watch(seat, isSeat); await watch(ord.seatFields(rc, acc.get(seat.toBase58())!.a).portfolio, any); } back({ t: "ready", pool: x.pool, slot: `${slot}`, price: `${m.px}`, capUsd: `${m.cap}`, minUsd: `${m.min}`, rest: m.rest?.ready ? 1 : 0 }); })().catch((e) => back({ t: "no", id: "", code: e.code ?? "seat", why: e.message })); });
});
// one less than the node says: it announces a slot while the one before may still take transactions, and a price "from the future" is refused (1046)
let last = 0, slotAt = now(); const heard = (s: number) => { if (!slots.hear(BigInt(s) - 1n, now())) return; slot = slots.slot; slotAt = now(); for (const m of markets.values()) m.answers.clean(slot, now()); if (now() - last > 900) { last = now(); const y = JSON.stringify({ t: "slot", slot: `${slot}` }); apps.forEach((w) => put(w, y)); } }; conn.onSlotChange((s) => heard(s.slot));
setInterval(() => { if (now() - slotAt > 120_000) { log("no slot for two minutes: starting again"); process.exit(1); } }, 10_000);
const hash = async () => { try { blockhash = (await conn.getLatestBlockhash("processed")).blockhash; } catch {} setTimeout(hash, 400); };
await hash(); heard(await conn.getSlot("processed")); while (!slot) await new Promise((r) => setTimeout(r, 20)); await readMarkets(); setInterval(() => readMarkets().catch((e) => log("markets:", e.message)), 5000); feed(); keys.forEach((_, i) => i !== me && dial(i));
// the first signature check of a fresh process takes 50 times as long as the later ones
{ const k = Keypair.generate(); for (let i = 0; i < 20; i++) { const o: ord.Order = { seat: k.publicKey, seq: BigInt(i), qty: 1n, worst: 1n, buys: true, madeSlot: 1n, lastSlot: 2n }, ix = ord.signOrderIx(k, o); try { new Answers(0n).take({ key: k.publicKey, sig: ix.data.subarray(48, 112), o, portfolio: k.publicKey }, 0, 1n).catch(() => {}); } catch {} } }
web.listen(cfg.port, cfg.host ?? "127.0.0.1", () => log(`server ${me} on ${cfg.port}, slot ${slot}`)); process.on("unhandledRejection", (e: any) => log("unhandled:", e?.message ?? e));
