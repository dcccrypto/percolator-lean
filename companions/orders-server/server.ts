/**
 * One of three price servers for pool orders (docs/pool-orders.md). CFG: a JSON file { idx, host, port, peers: [url x3], rpc, wss, send?: [url], feed, burst?: messages at once from one connection (20), keys,
 * keyFile, markets: file }. The markets file is read again when it changes: [{ pool, relayCfg, relayRoot, pusherSet, capUsd, minUsd }].
 * An app sends its signed order to all three. Each waits for the first price made after the order arrived and tells the others; the first that is up builds
 * the transaction, gets one more signature and sends it. If it is silent, the next one does the same. Only one can land: the order number.
 */
import fs from "node:fs";
import http from "node:http";
import WebSocket from "ws";
import bs58 from "bs58";
import { Connection, Keypair, PublicKey } from "@solana/web3.js";
import * as ord from "../client/orders.js";
import * as core from "../core2/index.js";
import { Answers, check, coSign, fillTx, idOf, jobId, No, OWN_DOING, Spoilt, type Fill, type Market, type Signed } from "./rules.js";

const cfg = JSON.parse(fs.readFileSync(process.env.CFG!, "utf8")), pk = (s: string) => new PublicKey(s), me: number = cfg.idx;
const key = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(cfg.keyFile, "utf8")))), keys: PublicKey[] = cfg.keys.map(pk);
if (!keys[me]?.equals(key.publicKey)) throw new Error("the key file is not the key at `idx`");
const LEAD_MS = 150, SIGN_MS = 120, SEND_MS = 150, /** a market whose last price is older than this has no live price; a waiting order gives up after WAIT_MS */ PRICE_AGE_MS = 12_000, WAIT_MS = 2500, IDLE_MS = 600_000, now = Date.now, log = (...a: any[]) => console.log(new Date().toISOString(), ...a);
/** tests only: a one-way delay on every message between machines */
const D = { peer: cfg.delay?.peer ?? 0, rpc: cfg.delay?.rpc ?? 0 }, later = (ms: number, f: () => void) => { if (ms) setTimeout(f, ms); else f(); };

// ---- the chain ----
const conn = new Connection(cfg.rpc, { wsEndpoint: cfg.wss, commitment: "processed" }); let slot = 0n, blockhash = "";
type Acc = { a: { owner: PublicKey; data: Buffer }; /** slot of the last change that we heard of */ at: number; sub: number; used: number; keep: boolean; wake: Set<() => void> }; const acc = new Map<string, Acc>(), loading = new Map<string, Promise<void>>();
function watch(k: PublicKey, keep = false): Promise<void> {
  const id = k.toBase58(), x = acc.get(id); if (x) { x.used = now(); return Promise.resolve(); } const going = loading.get(id); if (going) return going;
  const p = (async () => {
    let early: any; const sub = conn.onAccountChange(k, (a, c) => { const y = acc.get(id); if (!y) { early = a; return; } y.a = a as any; y.at = c.slot; y.wake.forEach((f) => f()); }, "processed");
    try { const a = early ?? (await conn.getAccountInfo(k, "processed")); if (!a) throw new No("seat", "no such account"); acc.set(id, { a: early ?? a, at: 0, sub, used: now(), keep, wake: new Set() }); } catch (e) { conn.removeAccountChangeListener(sub).catch(() => {}); throw e; }
  })().finally(() => loading.delete(id)); loading.set(id, p); return p;
}
setInterval(() => { for (const [id, x] of acc) if (!x.keep && now() - x.used > IDLE_MS) { acc.delete(id); conn.removeAccountChangeListener(x.sub).catch(() => {}); } }, 60_000);
const holds = (k: PublicKey) => core.marketsOf(core.parsePortfolio(acc.get(k.toBase58())!.a.data)).length > 0, seqNow = (seat: PublicKey) => { const x = acc.get(seat.toBase58()); return x ? ord.seatFields(rc, x.a).seq : 0n; };
const parsed = <T>(k: PublicKey, f: (b: Buffer) => T): T => f(acc.get(k.toBase58())!.a.data);
/** contracts of the pool's market that the portfolio holds, long > 0 */
const posOf = (portfolio: PublicKey, market: PublicKey) => { const l = core.openLegs(parsed(portfolio, core.parsePortfolio)).find((x) => x.market.equals(market)); return l ? (l.side === 1 ? l.rawBasis : -l.rawBasis) : 0n; };
/** the seat, as soon as this order is its next one: an order may be signed while the one before it is on its way */
async function seatReady(m: Served, s: Signed) {
  await Promise.all([watch(s.o.seat), watch(s.portfolio)]); const e = acc.get(s.o.seat.toBase58())!, pf = acc.get(s.portfolio.toBase58())!, end = now() + 1500;
  const change = (y: Acc, ms: number) => new Promise<void>((ok) => { const f = () => { y.wake.delete(f); clearTimeout(t); ok(); }, t = setTimeout(f, ms); y.wake.add(f); });
  for (;;) {
    let x: ord.Seat; try { x = ord.seatFields(rc, e.a); } catch { throw new No("seat", "not a seat"); }
    if (!x.portfolio.equals(s.portfolio) || !x.rcfg.equals(m.pool.cfg)) throw new No("seat", "not a seat of this pool, or another portfolio");
    if (!ord.mayTrade(x, s.key, slot)) throw new No("key", "this key may not trade for the seat"); if (x.asked) throw new No("asked", "the seat waits for a close on chain");
    if (x.seq === s.o.seq) break; if (x.seq > s.o.seq || now() > end) throw new No("number", `the next number is ${x.seq}`);
    await change(e, 200);
  }
  if (pf.at < e.at) await change(pf, 100); // the fill before this one changed the portfolio too, and that news comes on its own
}

// ---- markets and prices ----
type Served = Market & { cap: bigint; min: bigint; answers: Answers; px: bigint; at: number }; const markets = new Map<string, Served>(); let rc!: PublicKey;
async function serve(x: any) {
  const id: string = x.pool.cfg, old = markets.get(id); if (old) { old.cap = BigInt(x.capUsd); old.min = BigInt(x.minUsd); return; }
  const pool = Object.fromEntries(Object.entries(x.pool).map(([k, v]) => [k, pk(v as string)])) as ord.Pool; rc = pool.program; await Promise.all([watch(pool.lpPortfolio, true), watch(pool.market, true)]);
  const relay = await conn.getAccountInfo(pk(x.relayCfg)); if (!relay) throw new Error(`${x.relayCfg}: no relay account`); const source = new PublicKey(relay.data.subarray(72, 104));
  markets.set(id, { pool, relayCfg: pk(x.relayCfg), relayRoot: pk(x.relayRoot), pusherSet: pk(x.pusherSet), source, cap: BigInt(x.capUsd), min: BigInt(x.minUsd), answers: new Answers(slot), px: 0n, at: 0 });
  conn.onLogs(pool.cfg, (l) => landed(l.signature, l.err, l.logs), "processed"); log("serves", id);
}
let readAt = 0; async function readMarkets() { const t = fs.statSync(cfg.markets).mtimeMs; if (t === readAt) return; readAt = t; for (const x of JSON.parse(fs.readFileSync(cfg.markets, "utf8"))) await serve(x).catch((e) => { readAt = 0; log("market:", e.message); }); }
const priced = (line: string) => { const t = JSON.parse(line), m = markets.get(t.m); if (!m) return; const px = BigInt(t.px); m.px = px; m.at = t.at; if (t.capUsd) m.cap = BigInt(t.capUsd); m.answers.tick({ at: t.at, px }); };
/** prices: from a web socket, or (http://) one JSON line each from the feed service next to this server (keeper: lean-orders-feed.ts), which is told what is open */
function feed() {
  if (!cfg.feed.startsWith("http")) { const w = new WebSocket(cfg.feed); w.on("message", (d) => priced(String(d))); w.on("close", () => setTimeout(feed, 200)); w.on("error", () => {}); return; }
  let rest = "", again = () => { again = () => {}; setTimeout(feed, 200); };
  http.get(`${cfg.feed}/ticks`, (r) => { r.setEncoding("utf8"); r.on("data", (d: string) => { const l = (rest + d).split("\n"); rest = l.pop()!; l.forEach((x) => { try { priced(x); } catch {} }); }); r.on("close", () => again()); r.on("error", () => again()); }).on("error", () => again());
}
/** the feed service reads the token's pools at once for a waiting order */
const wanted = (id: string) => { if (cfg.feed.startsWith("http")) fetch(`${cfg.feed}/order?m=${id}`).catch(() => {}); };
const toldHot = new Map<string, number>(), hot = (id: string) => { if (!cfg.feed.startsWith("http") || now() - (toldHot.get(id) ?? 0) < 60_000) return; toldHot.set(id, now()); fetch(`${cfg.feed}/hot?m=${id}`).catch(() => toldHot.delete(id)); };

// ---- the other servers ----
type Job = { m?: Served; s?: Signed; prices: Map<number, bigint>; sent: string; steps: Record<string, number>; tell: Set<(x: any) => void>; go?: () => void; over: boolean; /** how often it was tried once more */ again: number; /** which refreshes the last try had */ flags?: string };
/** keyed by `jobId`: an order that failed and the next one with the same number have nothing to do with each other */
const jobs = new Map<string, Job>(), bySig = new Map<string, string>(), jobOf = (id: string) => { let j = jobs.get(id); if (!j) { if (jobs.size > 20_000) throw new No("busy", "too many orders"); jobs.set(id, (j = { prices: new Map(), sent: "", steps: {}, tell: new Set(), over: false, again: 0 })); setTimeout(() => { bySig.delete(j!.sent); jobs.delete(id); }, 30_000); } return j; };
const say = (id: string, x: any) => jobs.get(id)?.tell.forEach((f) => f({ ...x, id: pubOf(id), job: id })), pubOf = (id: string) => id.slice(0, id.lastIndexOf("/")), held = (id: string) => { const j = jobs.get(id), e = j?.m?.answers.get(pubOf(id)); return e && j!.s && Buffer.compare(e.s.sig, j!.s.sig) === 0 ? e : undefined; }, spoilt = new Spoilt();
const peers: (WebSocket | undefined)[] = [], asks = new Map<string, (s: Uint8Array | null) => void>();
function dial(i: number) { const w = new WebSocket(cfg.peers[i], { headers: cfg.peerToken ? { "x-peer": cfg.peerToken } : {} }); w.on("open", () => { peers[i] = w; }); w.on("message", (d) => hear(JSON.parse(String(d)))); w.on("close", () => { peers[i] = undefined; setTimeout(() => dial(i), 200); }); w.on("error", () => {}); }
const tell = (i: number, x: any) => later(D.peer, () => { const w = peers[i]; if (w?.readyState === WebSocket.OPEN) w.send(JSON.stringify(x)); }), tellAll = (x: any) => keys.forEach((_, i) => i !== me && tell(i, x));
const wire = (f: Fill) => ({ ...f, pa: `${f.pa}`, pb: `${f.pb}`, cap: `${f.cap}`, seen: `${f.seen}` }), unwire = (f: any): Fill => ({ ...f, pa: BigInt(f.pa), pb: BigInt(f.pb), cap: BigInt(f.cap), seen: BigInt(f.seen) });
function hear(x: any) {
  if (x.t === "price") { const j = jobOf(x.id); if (!j.prices.has(x.from)) j.prices.set(x.from, BigInt(x.px)); j.go?.(); }
  else if (x.t === "sent") { const j = jobOf(x.id); bySig.set(x.sig, x.id); if (!j.sent) { j.sent = x.sig; say(x.id, { t: "sent", sig: x.sig }); } }
  else if (x.t === "sig") asks.get(x.ask)?.(x.sig ? Buffer.from(x.sig, "base64") : null);
  else if (x.t === "sign") { const f = unwire(x.f), m = jobs.get(x.id)?.m; let sig: string | null = null; try { if (!m || !held(x.id)) throw new Error("sign: no such order here"); sig = Buffer.from(coSign({ idx: me, key, keys, m, cap: m.cap, slot }, m.answers, pubOf(x.id), f)).toString("base64"); } catch (e: any) { log("no signature:", e.message); } tell(f.a, { t: "sig", ask: x.ask, sig }); }
}

// ---- an order ----
async function lead(id: string) {
  const j = jobs.get(id)!, m = j.m!, s = j.s!;
  // the other two in turn, then again with more patience
  for (const wait of [SIGN_MS, 3 * SIGN_MS, 6 * SIGN_MS]) for (const [b, pb] of [...j.prices]) {
    if (b === me || j.sent || !held(id)) continue; const pa = j.prices.get(me)!, no = check(s.o, parsed(m.pool.market, core.parseMarket).markPrice, [pa, pb], posOf(s.portfolio, m.pool.market)); if (no) { m.answers.refuse(s, no); j.over = true; say(id, { t: "no", code: no.code, why: no.message, never: m.answers.never(s), by: me }); return; }
    const f: Fill = { a: me, b, pa, pb, cap: m.cap, seen: slot > s.o.madeSlot ? slot : s.o.madeSlot, blockhash, refreshTrader: holds(s.portfolio), refreshPool: holds(m.pool.lpPortfolio) }, ask = `${id}/${me}/${b}`, tx = fillTx(m, keys, s, f); m.answers.sign(pubOf(id)); j.flags = `${f.refreshTrader},${f.refreshPool}`; tx.sign([key]);
    const sig = await new Promise<Uint8Array | null>((ok) => { const t = setTimeout(() => ok(null), wait); asks.set(ask, (x) => { clearTimeout(t); ok(x); }); tell(b, { t: "sign", ask, id, f: wire(f) }); }); asks.delete(ask); if (!sig || j.sent) continue;
    tx.addSignature(keys[b], sig); j.steps.signed = now(); const raw = Buffer.from(tx.serialize()).toString("base64"); j.sent = bs58.encode(tx.signatures[0]); bySig.set(j.sent, id);
    const body = JSON.stringify({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: [raw, { encoding: "base64", skipPreflight: true, maxRetries: 0, preflightCommitment: "processed" }] });
    const send = () => later(D.rpc, () => { for (const u of cfg.send ?? [cfg.rpc]) fetch(u, { method: "POST", headers: { "content-type": "application/json" }, body }).then(async (x) => { const y: any = await x.json(); if (y.error) log("send:", y.error.message); }).catch((e) => log("send:", e.message)); });
    send(); j.steps.sent = now(); tellAll({ t: "sent", id, sig: j.sent }); const t = setInterval(() => { if (j.over || slot > s.o.lastSlot || seqNow(s.o.seat) > s.o.seq) clearInterval(t); else send(); }, SEND_MS);
    say(id, { t: "sent", sig: j.sent, by: me, steps: j.steps }); return;                              // no price before the fill is on its way
  }
  if (!j.sent && held(id)) { log("no second signature:", id); say(id, { t: "no", code: "busy", why: "the other servers do not answer", by: me }); }
}
/** Core: a portfolio in the transaction was not refreshed, or refreshed for a market where it holds nothing */
const STALE = 122;
/** the first server that is up leads; the next one only if it stays silent */
const first = (id: string) => later(keys.filter((_, i) => i < me && peers[i]).length * LEAD_MS, () => { const j = jobs.get(id); if (j && !j.sent) lead(id).catch((e) => log("lead:", e.message)); });
/** the same order at the same price once more, after a new look at both portfolios */
async function again(id: string) {
  const j = jobs.get(id)!, ks = [j.s!.portfolio, j.m!.pool.lpPortfolio], sig = j.sent; j.again++;
  j.over = false; j.sent = ""; // at once: another server may be faster, and its news of a new try must stay
  const got = await conn.getMultipleAccountsInfo(ks, "processed").catch(() => []); got.forEach((a, i) => { const y = acc.get(ks[i].toBase58()); if (a && y) y.a = a as any; });
  // this server led and nothing has changed since: the news is late, or it was not that
  if (ks.map(holds).join() === j.flags) await new Promise((r) => setTimeout(r, 200));
  if (j.sent || j.over) return;
  if (ks.map(holds).join() === j.flags) { j.over = true; j.m!.answers.failed(pubOf(id)); say(id, { t: "failed", sig, error: STALE }); return; }
  first(id);
}
/** what the chain says about a fill that we know: its own log line, or the program's refusal */
function landed(sig: string, err: any, logs: string[]) {
  const id = bySig.get(sig), j = id ? jobs.get(id) : undefined; if (!id || !j || j.over) return; j.over = true;
  if (err) {
    const code = Number(err?.InstructionError?.[1]?.Custom ?? -1); log("refused:", id, code, j.flags ?? "");
    // somebody else's fill gave the pool its first position (or took its last) meanwhile, so the refresh was wrong: the same order at the same price once more
    if (code === STALE && j.again < 2 && j.s && j.prices.size > 1) { again(id); return; }
    j.m?.answers.failed(pubOf(id)); if (OWN_DOING.has(code) && j.s) spoilt.note(j.s.o.seat.toBase58(), now()); say(id, { t: "failed", sig, error: code }); return; }
  const e = ord.fillEvent(logs); say(id, { t: "done", sig, slot: `${slot}`, px: `${e?.px ?? 0n}`, qty: `${e?.qty ?? 0n}`, exit: e?.exit ?? false });
}
async function order(x: any, back: (x: any) => void) {
  const at = now(); let s: Signed, id = "", job = ""; const m = markets.get(String(x.pool)); try { s = { key: pk(x.key), sig: Buffer.from(String(x.sig), "base64"), o: ord.parseOrder(Buffer.from(String(x.order), "base64")), portfolio: pk(x.portfolio) }; id = idOf(s.o); job = jobId(s); } catch (e: any) { return back({ t: "no", id, code: "form", why: "not an order" }); }
  try {
    if (!m) throw new No("pool", "this server does not serve the pool"); hot(String(x.pool)); const got = m.answers.take(s, at, slot); got.catch(() => {}); wanted(String(x.pool));
    const j = jobOf(job); j.tell.add(back); if (j.s) { if (j.sent) back({ t: "sent", id, job, sig: j.sent }); return; } j.m = m; j.s = s; j.steps.arrived = at; setTimeout(() => { if (!j.over) log("open after 6 s:", id, JSON.stringify(j.steps), j.prices.size, j.sent, !!held(job)); }, 6000);
    try {
      if (at - m.at > PRICE_AGE_MS) throw new No("price", "no live price"); const seat = s.o.seat.toBase58();
      if (!s.o.reduceOnly) { if ((s.o.qty * m.px) / 1_000_000n < m.min) throw new No("small", `openings from ${m.min} (1e-6 USD)`); if (!spoilt.mayOpen(seat, at)) throw new No("spoil", "this seat broke several of its own fills"); }
      await seatReady(m, s); j.steps.checked = now(); const px = await Promise.race([got, new Promise<never>((_, no) => setTimeout(() => no(new No("price", "no live price")), Math.max(1, at + WAIT_MS - now())))]); j.steps.priced = now(); j.prices.set(me, px); tellAll({ t: "price", id: job, from: me, px: `${px}` });
    } catch (e: any) { const no = e instanceof No ? e : new No("busy", "try again"); if (no !== e) log("order:", e.message); m.answers.refuse(s, no); throw no; }
    let on = false; j.go = () => { if (on || j.prices.size < 2) return; on = true; first(job); }; j.go();
  } catch (e: any) { back({ t: "no", id, job, code: e.code ?? "busy", why: e.message, never: !m || m.answers.never(s), by: me }); }
}

// ---- the door ----
const web = http.createServer((_, r) => { r.setHeader("content-type", "application/json"); r.end(JSON.stringify({ idx: me, slot: `${slot}`, peers: keys.filter((_, i) => peers[i]).length, markets: [...markets].map(([id, m]) => ({ id, priceAgeMs: m.at ? Math.round(now() - m.at) : null })) })); });
const wss = new ((WebSocket as any).WebSocketServer ?? (WebSocket as any).Server)({ server: web, maxPayload: 4096 }), apps = new Set<WebSocket>();
wss.on("connection", (w: WebSocket, req: http.IncomingMessage) => {
  const peer = cfg.peerToken ? req.headers["x-peer"] === cfg.peerToken : true, back = (y: any) => { if (w.readyState === WebSocket.OPEN) w.send(JSON.stringify(y)); }; const most: number = cfg.burst ?? 20; let left = most; const t = setInterval(() => { left = Math.min(most, left + most / 2); }, 1000); apps.add(w); w.on("close", () => { clearInterval(t); apps.delete(w); }); w.on("error", () => {});
  w.on("message", (d) => { let x: any; try { x = JSON.parse(String(d)); } catch { return; }
    if (x.t !== "order" && x.t !== "hello") { if (peer) try { hear(x); } catch (e: any) { log("peer:", e.message); } return; } if (left-- <= 0) { let id = ""; try { id = idOf(ord.parseOrder(Buffer.from(String(x.order), "base64"))); } catch {} return back({ t: "no", id, code: "busy", why: "too many messages", by: me }); }
    if (x.t === "order") { order(x, back).catch((e) => log("order:", e.message)); return; }
    const m = markets.get(String(x.pool)); if (!m) return back({ t: "no", id: "", code: "pool", why: "this server does not serve the pool" }); hot(String(x.pool));
    (async () => { if (x.seat) await Promise.all([watch(pk(x.seat)), watch(pk(x.portfolio))]); back({ t: "ready", pool: x.pool, slot: `${slot}`, price: `${m.px}`, capUsd: `${m.cap}`, minUsd: `${m.min}` }); })().catch((e) => back({ t: "no", id: "", code: e.code ?? "seat", why: e.message })); });
});
// one less than the node says: it announces a slot while the one before may still take transactions, and a price "from the future" is refused (1046)
let last = 0; conn.onSlotChange((s) => { slot = BigInt(s.slot) - 1n; for (const m of markets.values()) m.answers.clean(slot); if (now() - last > 900) { last = now(); const y = JSON.stringify({ t: "slot", slot: `${slot}` }); apps.forEach((w) => { if (w.readyState === WebSocket.OPEN) w.send(y); }); } });
const hash = async () => { try { blockhash = (await conn.getLatestBlockhash("processed")).blockhash; } catch {} setTimeout(hash, 400); };
await hash(); while (!slot) await new Promise((r) => setTimeout(r, 20)); await readMarkets(); setInterval(() => readMarkets().catch((e) => log("markets:", e.message)), 5000); feed(); keys.forEach((_, i) => i !== me && dial(i));
// the first signature check of a fresh process takes 50 times as long as the later ones
{ const k = Keypair.generate(); for (let i = 0; i < 20; i++) { const o: ord.Order = { seat: k.publicKey, seq: BigInt(i), qty: 1n, worst: 1n, buys: true, madeSlot: 1n, lastSlot: 2n }, ix = ord.signOrderIx(k, o); try { new Answers(0n).take({ key: k.publicKey, sig: ix.data.subarray(48, 112), o, portfolio: k.publicKey }, 0, 1n).catch(() => {}); } catch {} } }
web.listen(cfg.port, cfg.host ?? "127.0.0.1", () => log(`server ${me} on ${cfg.port}, slot ${slot}`)); process.on("unhandledRejection", (e: any) => log("unhandled:", e?.message ?? e));
