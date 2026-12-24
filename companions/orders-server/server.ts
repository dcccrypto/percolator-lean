/**
 * One of three price servers. CFG: a JSON file { idx, port, peers: [url x3], rpc, wss, feed, market, keys, keyFile, cap }.
 * A trader's app sends its signed order to all three. Each waits for the first price made after the order arrived, tells it to the others, and the first of
 * them builds the transaction, gets one more signature and sends it. If it is silent, the next one does the same; only one of them can land (order number).
 */
import fs from "node:fs";
import WebSocket from "ws";
import { Connection, Keypair, PublicKey } from "@solana/web3.js";
import * as ord from "../client/orders.js";
import * as core from "../core2/index.js";
import { Answers, coSign, fillTx, idOf, type Fill, type Market, type Signed } from "./rules.js";

const cfg = JSON.parse(fs.readFileSync(process.env.CFG!, "utf8")), pk = (s: string) => new PublicKey(s), me: number = cfg.idx;
const key = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(cfg.keyFile, "utf8")))), keys: PublicKey[] = cfg.keys.map(pk), cap = BigInt(cfg.cap);
const m: Market = { pool: Object.fromEntries(Object.entries(cfg.market.pool).map(([k, v]) => [k, pk(v as string)])) as any, relayCfg: pk(cfg.market.relayCfg), relayRoot: pk(cfg.market.relayRoot), pusherSet: pk(cfg.market.pusherSet) };
const LEAD_MS = 150, SIGN_MS = 120, now = () => performance.timeOrigin + performance.now(), log = (...a: any[]) => console.log(new Date().toISOString(), ...a);
/** test only: a one-way delay on every message between machines */
const D = { peer: cfg.delay?.peer ?? 0, rpc: cfg.delay?.rpc ?? 0 }, later = (ms: number, f: () => void) => (ms ? setTimeout(f, ms) : f());

// ---- the chain ----
const conn = new Connection(cfg.rpc, { wsEndpoint: cfg.wss, commitment: "processed" });
let slot = 0n, blockhash = ""; const acc = new Map<string, Buffer>(), wake = new Map<string, Set<() => void>>();
async function watch(k: PublicKey) {
  const id = k.toBase58(); if (acc.has(id)) return;
  conn.onAccountChange(k, (a) => { acc.set(id, a.data as Buffer); wake.get(id)?.forEach((f) => f()); }, "processed");
  const a = await conn.getAccountInfo(k, "processed"); if (!a) throw new Error(`no account ${id}`); if (!acc.has(id)) acc.set(id, a.data as Buffer);
}
const holds = (k: PublicKey) => core.marketsOf(core.parsePortfolio(acc.get(k.toBase58())!)).length > 0;
/** the seat, as soon as this order is its next one */
async function seatReady(s: Signed): Promise<ord.Seat> {
  await Promise.all([watch(s.o.seat), watch(s.portfolio)]); const id = s.o.seat.toBase58(), end = Date.now() + 1500;
  for (;;) {
    const x = ord.parseSeat(acc.get(id)!); if (!x.portfolio.equals(s.portfolio) || !x.rcfg.equals(m.pool.rcfg)) throw new Error("order: seat");
    if (!ord.mayTrade(x, s.key, slot)) throw new Error("order: may not trade for this seat");
    if (x.asked) throw new Error("order: the seat waits for a close"); if (x.seq === s.o.seq) return x; if (x.seq > s.o.seq || Date.now() > end) throw new Error("order: number");
    await new Promise<void>((r) => { const w = wake.get(id) ?? new Set(); wake.set(id, w); const f = () => { w.delete(f); r(); }; w.add(f); setTimeout(f, 100); });
  }
}

// ---- prices ----
let answers!: Answers;
function feed() { const w = new WebSocket(cfg.feed); w.on("message", (d) => { const t = JSON.parse(String(d)); answers?.tick({ at: t.at, px: BigInt(t.px) }); }); w.on("close", () => setTimeout(feed, 200)); w.on("error", () => {}); }

// ---- the other servers ----
type Job = { prices: Map<number, bigint>; sent: boolean; steps: Record<string, number>; tell: ((x: any) => void)[]; go?: () => void };
const jobs = new Map<string, Job>(), jobOf = (id: string) => { let j = jobs.get(id); if (!j) { jobs.set(id, (j = { prices: new Map(), sent: false, steps: {}, tell: [] })); setTimeout(() => jobs.delete(id), 30_000); } return j; };
const peers: (WebSocket | undefined)[] = [], asks = new Map<string, (s: Uint8Array | null) => void>();
function dial(i: number) { const w = new WebSocket(cfg.peers[i]); w.on("open", () => { peers[i] = w; }); w.on("message", (d) => hear(JSON.parse(String(d)))); w.on("close", () => { peers[i] = undefined; setTimeout(() => dial(i), 200); }); w.on("error", () => {}); }
const tell = (i: number, x: any) => later(D.peer, () => { const w = peers[i]; if (w?.readyState === WebSocket.OPEN) w.send(JSON.stringify(x)); }), tellAll = (x: any) => keys.forEach((_, i) => i !== me && tell(i, x));
const wire = (f: Fill) => ({ ...f, pa: `${f.pa}`, pb: `${f.pb}`, cap: `${f.cap}`, seen: `${f.seen}` }), unwire = (f: any): Fill => ({ ...f, pa: BigInt(f.pa), pb: BigInt(f.pb), cap: BigInt(f.cap), seen: BigInt(f.seen) });
function hear(x: any) {
  if (x.t === "price") { const j = jobOf(x.id); if (!j.prices.has(x.from)) j.prices.set(x.from, BigInt(x.px)); j.go?.(); }
  else if (x.t === "sent") jobOf(x.id).sent = true;
  else if (x.t === "sig") asks.get(x.ask)?.(x.sig ? Buffer.from(x.sig, "base64") : null);
  else if (x.t === "sign") { const f = unwire(x.f); let sig: string | null = null; try { sig = Buffer.from(coSign({ idx: me, key, keys, m, cap, slot }, answers, x.id, f)).toString("base64"); } catch (e: any) { log("no signature:", e.message); } tell(f.a, { t: "sig", ask: x.ask, sig }); }
}

// ---- an order ----
async function lead(id: string, s: Signed, j: Job) {
  for (const [b, pb] of j.prices) {
    if (b === me || j.sent) continue; const pa = j.prices.get(me)!;
    const f: Fill = { a: me, b, pa, pb, cap, seen: slot, blockhash, refreshTrader: holds(s.portfolio), refreshPool: holds(m.pool.lpPortfolio) }, ask = `${id}/${me}/${b}`;
    const tx = fillTx(m, keys, s, f); tx.sign([key]);
    const sig = await new Promise<Uint8Array | null>((r) => { asks.set(ask, r); setTimeout(() => r(null), SIGN_MS); tell(b, { t: "sign", ask, id, f: wire(f) }); }); asks.delete(ask); if (!sig) continue;
    tx.addSignature(keys[b], sig); j.steps.signed = now(); j.sent = true; const raw = Buffer.from(tx.serialize()).toString("base64"), name = core58(tx.signatures[0]);
    const send = () => later(D.rpc, () => { fetch(cfg.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: [raw, { encoding: "base64", skipPreflight: true, maxRetries: 0, preflightCommitment: "processed" }] }) }).then(async (r) => { const x: any = await r.json(); if (x.error) log("send:", x.error.message); }).catch((e) => log("send:", e.message)); });
    send(); j.steps.sent = now(); tellAll({ t: "sent", id }); const t = setInterval(() => { if (slot > s.o.lastSlot || ord.parseSeat(acc.get(s.o.seat.toBase58())!).seq > s.o.seq) clearInterval(t); else send(); }, 150);
    // the price is told only now, when the fill is on its way
    j.tell.forEach((r) => r({ t: "sent", id, sig: name, by: me, steps: j.steps, px: [`${pa}`, `${pb}`] })); return;
  }
}
import bs58 from "bs58"; const core58 = (b: Uint8Array) => bs58.encode(b);
async function order(x: any, tellTrader: (x: any) => void) {
  const at = now(), s: Signed = { key: pk(x.key), sig: Buffer.from(x.sig, "base64"), o: ord.parseOrder(Buffer.from(x.order, "base64")), portfolio: pk(x.portfolio) }, id = idOf(s.o), j = jobOf(id); j.tell.push(tellTrader); j.steps.arrived = at;
  const got = answers.take(s, at, slot); await seatReady(s); j.steps.checked = now(); const px = await got; j.steps.priced = now(); j.prices.set(me, px); tellAll({ t: "price", id, from: me, px: `${px}` });
  let on = false; const start = () => { if (on || j.prices.size < 2) return; on = true; setTimeout(() => { if (!j.sent) lead(id, s, j).catch((e) => log("lead:", e.message)); }, me * LEAD_MS); }; j.go = start; start();
}

const wss = new ((WebSocket as any).WebSocketServer ?? (WebSocket as any).Server)({ port: cfg.port, host: "127.0.0.1" });
wss.on("connection", (w: WebSocket) => w.on("message", (d) => { const x = JSON.parse(String(d)), say = (y: any) => w.readyState === WebSocket.OPEN && w.send(JSON.stringify(y));
  if (x.t === "order") order(x, say).catch((e) => say({ t: "no", why: e.message, by: me })); else if (x.t === "hello") Promise.all([watch(pk(x.seat)), watch(pk(x.portfolio))]).then(() => say({ t: "ready", slot: `${slot}` })).catch((e) => say({ t: "no", why: e.message })); else hear(x); }));
conn.onSlotChange((s) => { slot = BigInt(s.slot); answers?.clean(slot); });
const hash = async () => { try { blockhash = (await conn.getLatestBlockhash("processed")).blockhash; } catch {} setTimeout(hash, 400); };
await Promise.all([hash(), watch(m.pool.lpPortfolio)]); while (!slot) await new Promise((r) => setTimeout(r, 20)); answers = new Answers(slot); feed(); keys.forEach((_, i) => i !== me && dial(i)); log(`server ${me} on ${cfg.port}, slot ${slot}`);
