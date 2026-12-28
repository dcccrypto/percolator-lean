/**
 * Prototype of a price server for Companions/PoolTaken.lean (look/DESIGN.md), started like server.ts with the same file CFG and the same words to an app. It has no memory that anything depends on: which of two orders
 * with one number counts, whether the money stays, whether there is room, all that the chain has decided before there is a price. What is left:
 *   1. An order comes: one server sends it to the chain (`Take`), the next one if it does not land.
 *   2. The seat says that the chain has taken an order in slot c. The price is the state of the market at the end of slot c + 1, the same in every server. Nobody is asked for it before, and it is told only then.
 *   3. Two servers sign the fill. A server signs only the price that it has itself for that slot. A hacked one can then keep its own signature back and nothing else: the other two do not need it.
 * Not here: limits for messages, addresses and money (server.ts has them, they do not change). What a trader can still make us pay: the fee of a take that the chain refuses.
 */
import fs from "node:fs";
import http from "node:http";
import { randomBytes } from "node:crypto";
import WebSocket from "ws";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, TransactionMessage, VersionedTransaction, type TransactionInstruction } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";
import * as tk from "../client/taken.js";
import * as core from "../core2/index.js";
import { greeting, idOf, jobId, signedBy, type Market, type Signed } from "./rules.js";

const cfg = JSON.parse(fs.readFileSync(process.env.CFG!, "utf8")), pk = (s: string) => new PublicKey(s), me: number = cfg.idx, now = Date.now, log = (...a: any[]) => console.log(new Date().toISOString(), ...a);
const key = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(cfg.keyFile, "utf8")))), keys: PublicKey[] = cfg.keys.map(pk), bs = (k: PublicKey) => k.toBase58();
/** the next server sends the order, or asks for the second signature, when nothing has come of it for so long */ const TAKE_NEXT = 700, PAIR_NEXT = 350, GRACE = 40, /** and again */ AGAIN = 1500, TIME_OFF = 5;
/** tests: a one-way delay between machines */ const D = { peer: cfg.delay?.peer ?? 0, rpc: cfg.delay?.rpc ?? 0 }, later = (ms: number, f: () => void) => { if (ms) setTimeout(f, ms); else f(); };
const conn = new Connection(cfg.rpc, { wsEndpoint: cfg.wss, commitment: "processed" });
const markets = new Map<string, Market & { /** the state at the end of a slot */ px: Map<bigint, bigint> }>(); for (const m of JSON.parse(fs.readFileSync(cfg.markets, "utf8"))) { const pool = Object.fromEntries(Object.entries(m.pool).map(([k, v]) => [k, pk(v as string)])) as any; const a = await conn.getAccountInfo(pk(m.relayCfg)); markets.set(bs(pool.cfg), { pool, relayCfg: pk(m.relayCfg), relayRoot: pk(m.relayRoot), pusherSet: pk(m.pusherSet), source: new PublicKey(a!.data.subarray(72, 104)), px: new Map() }); }

// ---- the chain ----
let slot = 0n, blockhash = ""; const acc = new Map<string, Buffer | null>(), loading = new Map<string, Promise<void>>();
const watch = (k: PublicKey, changed?: () => void): Promise<void> => { const id = bs(k), was = loading.get(id); if (was) return was; const p = (async () => { conn.onAccountChange(k, (a) => { acc.set(id, a.data.length ? a.data : null); changed?.(); }, "processed"); const a = await conn.getAccountInfo(k, "processed"); if (!acc.has(id)) acc.set(id, a?.data ?? null); changed?.(); })(); loading.set(id, p); return p; };
const holds = (k: PublicKey) => { const b = acc.get(bs(k)); return !!b && core.marketsOf(core.parsePortfolio(b)).length > 0; };
const fate = new Map<string, (code: number | null) => void>(); for (const m of markets.values()) { await watch(m.pool.lpPortfolio); conn.onLogs(m.pool.cfg, (l) => { const f = fate.get(l.signature); if (!f) return; fate.delete(l.signature); f(l.err ? ((l.err as any).InstructionError?.[1]?.Custom ?? -1) : null); }, "processed"); }
const bs58 = (b: Uint8Array) => { const A = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"; let n = BigInt(`0x${Buffer.from(b).toString("hex")}`), s = ""; while (n) { s = A[Number(n % 58n)] + s; n /= 58n; } for (const x of b) { if (x) break; s = `1${s}`; } return s; };
const send = (t: VersionedTransaction, f?: (code: number | null) => void) => { if (f) fate.set(bs58(t.signatures[0]), f); const raw = t.serialize(); later(D.rpc, () => conn.sendRawTransaction(raw, { skipPreflight: true, maxRetries: 0 }).catch((e) => log("send:", e.message))); };
const message = (payer: PublicKey, hash: string, ixs: TransactionInstruction[]) => new VersionedTransaction(new TransactionMessage({ payerKey: payer, recentBlockhash: hash, instructions: ixs }).compileToLegacyMessage());
const where = (m: Market, seat: PublicKey, portfolio: PublicKey) => ({ seat, portfolio, relayCfg: m.relayCfg, relayRoot: m.relayRoot, source: m.source });
const fresh = (m: Market, portfolio: PublicKey) => [portfolio, m.pool.lpPortfolio].filter(holds).map((k) => ord.fresh(m.pool, k));

// ---- an order: to the chain ----
type Job = { id: string; s: Signed; m: Market; at: number; /** the slot in which the chain took it */ slot?: bigint; over?: boolean; backs: Set<(y: any) => void> }; const jobs = new Map<string, Job>(); setInterval(() => { for (const [k, j] of jobs) if (now() - j.at > 120_000) jobs.delete(k); }, 5_000);
const say = (j: Job, y: any) => j.backs.forEach((f) => f({ ...y, id: idOf(j.s.o), job: j.id, by: me }));
const turn = (seat: PublicKey, i: number) => (i + seat.toBytes()[0]) % 3;
async function order(x: any, back?: (y: any) => void) {
  const m = markets.get(String(x.pool)); if (!m) return back?.({ t: "no", id: "", code: "pool" }); const s: Signed = { key: pk(x.key), sig: Buffer.from(String(x.sig), "base64"), o: ord.parseOrder(Buffer.from(String(x.order), "base64")), portfolio: pk(x.portfolio) }, id = jobId(s);
  const had = jobs.get(id); if (had && !had.over) { if (back) had.backs.add(back); return; } if (!signedBy(s.sig, ord.orderMessage(s.o), s.key.toBytes())) return back?.({ t: "no", id: idOf(s.o), job: id, code: "key" });
  const j: Job = { id, s, m, at: now(), backs: new Set(back ? [back] : []) }; jobs.set(id, j); if (back) tellAll({ ...x, t: "order" }); await Promise.all([watch(s.o.seat, () => seen(m, s.o.seat)), watch(s.portfolio)]);
  const go = (n = 0) => { if (j.over || j.slot !== undefined || slot > s.o.lastSlot) return; const t = message(key.publicKey, blockhash, [ord.orderIx(s.key, s.sig, s.o), ComputeBudgetProgram.setComputeUnitLimit({ units: 120_000 }), ...fresh(m, s.portfolio), tk.take(m.pool, where(m, s.o.seat, s.portfolio))]); t.sign([key]);
    send(t, (code) => { if (code === null || j.slot !== undefined) return; log("take refused", id, code); setTimeout(() => { if (j.slot === undefined && !j.over) { j.over = true; /* another server may still bring it in until its last slot: only then it is over */ say(j, { t: "failed", error: code, until: `${s.o.lastSlot}` }); } }, 150); }); if (n < 2) setTimeout(() => go(n + 1), 3 * TAKE_NEXT); };
  setTimeout(go, turn(s.o.seat, me) * TAKE_NEXT);
}

// ---- taken: its price, and two signatures ----
type Taken = { t: tk.Taken; m: Market & { px: Map<bigint, bigint> }; seat: PublicKey; portfolio: PublicKey; px?: bigint; theirs: Map<number, bigint>; pairs: Set<number>; at: number }; const open = new Map<string, Taken>(), early = new Map<string, Map<number, bigint>>();
const seen = (m: Market, seat: PublicKey) => { const b = acc.get(bs(seat)), t = b ? tk.takenOf(b) : null, name = t && `${bs(seat)}/${t.slot}`; for (const [k, x] of open) if (x.seat.equals(seat) && k !== name) { open.delete(k); ended(x); }
  if (!t || !name || open.has(name)) return; const x: Taken = { t, m: m as any, seat, portfolio: ord.seatFields(m.pool.program, { owner: m.pool.program, data: b! }).portfolio, theirs: early.get(name) ?? new Map(), pairs: new Set(), at: now() }; early.delete(name); open.set(name, x); watch(x.portfolio);
  for (const j of jobs.values()) if (j.s.o.seat.equals(seat) && j.s.o.seq === t.seq && j.s.o.qty === t.qty && j.s.o.worst === t.worst && j.slot === undefined) { j.slot = t.slot; say(j, { t: "taken", slot: `${t.slot}` }); } price(name, x); };
const jobOf = (x: Taken) => [...jobs.values()].find((j) => j.slot === x.t.slot && j.s.o.seat.equals(x.seat));
/** the chain has nothing any more that waits: the seat's news come with the fill, so its price is what the two servers said */
const ended = (x: Taken) => { const j = jobOf(x); if (!j || j.over) return; j.over = true; const px = x.px === undefined ? null : tk.takenPrice(x.t, [x.px, x.px]); say(j, px === null ? { t: "no", code: "worst", why: "its price has ended it" } : { t: "done", px: `${px}` }); };
const price = (name: string, x: Taken) => { if (x.px !== undefined) return; const p = x.m.px.get(x.t.slot + tk.TAKE_PRICE); if (p === undefined) return; x.px = p; const j = jobOf(x); if (j) say(j, { t: "sent", px: `${p}` }); tellAll({ t: "price", name, px: `${p}` }); for (const i of x.theirs.keys()) pair(name, x, i); };
/** the pairs of servers one after the other: a fill that lands second costs its fee and does nothing */
const pair = (name: string, x: Taken, i: number) => { if (x.px === undefined || x.theirs.get(i) !== x.px || me > i || x.pairs.has(i)) return; x.pairs.add(i); 
  const go = () => { if (open.get(name) !== x || slot > x.t.slot + tk.TAKE_LIFE) return; const f = { t: "sign", name, b: i, time: Math.floor(now() / 1000), hash: blockhash, trader: holds(x.portfolio), pool: holds(x.m.pool.lpPortfolio) }, t = fill(x, me, i, f); t.sign([key]); tell(i, { ...f, sig: Buffer.from(t.signatures[0]).toString("base64") }); setTimeout(go, AGAIN); };
  // the third one's price may come in the same moment; if it stays away, nobody waits for its pairs
  setTimeout(() => { const has = keys.map((_, k) => k === me || x.theirs.get(k) === x.px), all = [[0, 1], [0, 2], [1, 2]].filter(([a, b]) => has[a] && has[b]).sort((p, q) => turn(x.seat, 3 - p[0] - p[1]) - turn(x.seat, 3 - q[0] - q[1])); setTimeout(go, Math.max(0, all.findIndex(([a, b]) => a === me && b === i)) * PAIR_NEXT); }, GRACE); };
const fill = (x: Taken, a: number, b: number, f: { time: number; hash: string; trader: boolean; pool: boolean }) => message(keys[a], f.hash, [ComputeBudgetProgram.setComputeUnitLimit({ units: 200_000 }), ...(f.trader ? [ord.fresh(x.m.pool, x.portfolio)] : []), ...(f.pool ? [ord.fresh(x.m.pool, x.m.pool.lpPortfolio)] : []),
  tk.fillTaken(x.m.pool, { ...where(x.m, x.seat, x.portfolio), pusherSet: x.m.pusherSet, slot: x.t.slot, time: f.time, quotes: [a, b].map((i) => ({ keyIdx: i, key: keys[i], price: x.px! })) })]);
/** the second signature: over a transaction that this server has built itself, with its own price in both places */
const sign = (from: number, y: any) => { const x = open.get(String(y.name)); if (!x || x.px === undefined || y.b !== me || from >= me || Math.abs(y.time - now() / 1000) > TIME_OFF) return; const t = fill(x, from, me, { time: Number(y.time), hash: String(y.hash), trader: !!y.trader, pool: !!y.pool }), sig = Buffer.from(String(y.sig), "base64");
  if (!signedBy(sig, t.message.serialize(), keys[from].toBytes())) return log("not what I would sign, from", from); t.sign([key]); t.addSignature(keys[from], sig); send(t, (code) => { if (code !== null) log("fill refused", y.name, code); }); };

// ---- the other servers ----
const peers: (WebSocket | undefined)[] = [], tell = (i: number, y: any) => later(D.peer, () => { const w = peers[i]; if (w?.readyState === WebSocket.OPEN) w.send(JSON.stringify(y)); }), tellAll = (y: any) => keys.forEach((_, i) => { if (i !== me) tell(i, y); });
const hear = (from: number, y: any) => { if (y.t === "order") return void order(y).catch((e) => log("order:", e.message)); if (y.t === "sign") return sign(from, y); if (y.t !== "price") return; const name = String(y.name), x = open.get(name); let p: bigint; try { p = BigInt(y.px); } catch { return; }
  if (x) { if (!x.theirs.has(from)) { x.theirs.set(from, p); if (x.px !== undefined && x.px !== p) log("another price than mine, from", from, name); } pair(name, x, from); } else { if (early.size > 5_000) early.clear(); const m = early.get(name) ?? new Map(); if (!m.has(from)) m.set(from, p); early.set(name, m); } };
const dial = (i: number) => { const w = new WebSocket(cfg.peers[i], { headers: { "x-peer": String(me) } }); w.on("message", (d) => { const x = JSON.parse(String(d)); if (x.t !== "who") return; w.send(JSON.stringify({ t: "iam", sig: Buffer.from(ed25519.sign(greeting(me, i, x.n), key.secretKey.subarray(0, 32))).toString("base64") })); peers[i] = w; }); w.on("error", () => {}); w.on("close", () => { peers[i] = undefined; setTimeout(() => dial(i), 200); }); };

// ---- the door ----
const web = http.createServer((_, r) => { r.setHeader("content-type", "application/json"); r.end(JSON.stringify({ idx: me, slot: `${slot}`, peers: peers.filter(Boolean).length, waiting: open.size, broken: {} })); });
const wss = new ((WebSocket as any).WebSocketServer ?? (WebSocket as any).Server)({ server: web, maxPayload: 4096 });
wss.on("connection", (w: WebSocket, req: any) => { const back = (y: any) => { if (w.readyState === WebSocket.OPEN) w.send(JSON.stringify(y)); }, from = req.headers["x-peer"] === undefined ? -1 : Number(req.headers["x-peer"]); w.on("error", () => {});
  if (from !== -1) { if (!Number.isInteger(from) || !keys[from] || from === me) return w.close(); const n = randomBytes(16).toString("hex"); let known = false; back({ t: "who", n }); w.on("message", (d) => { try { const x = JSON.parse(String(d)); if (known) return hear(from, x); known = x.t === "iam" && signedBy(Buffer.from(String(x.sig), "base64"), greeting(from, me, n), keys[from].toBytes()); if (!known) w.close(); } catch (e: any) { log("peer:", e.message); } }); return; }
  w.on("message", (d) => { let x: any; try { x = JSON.parse(String(d)); } catch { return w.terminate(); } if (x.t === "order") order(x, back).catch((e) => log("order:", e.message)); if (x.t === "hello") { const m = markets.get(String(x.pool)); if (!m) return; Promise.all([x.seat && watch(pk(x.seat), () => seen(m, pk(x.seat))), x.portfolio && watch(pk(x.portfolio))]).then(() => back({ t: "ready", pool: x.pool, slot: `${slot}` })).catch((e) => log("hello:", e.message)); } }); });
/** the feed says for every slot the state at its end, `slots: [[slot, price], ..]`: the same words from every node that is asked */
const feed = () => { const w = new WebSocket(cfg.feed); w.on("message", (d) => { const x = JSON.parse(String(d)), m = markets.get(x.m); if (!m || !Array.isArray(x.slots)) return; for (const [n, p] of x.slots) if (!m.px.has(BigInt(n))) { m.px.set(BigInt(n), BigInt(p)); if (m.px.size > 300) m.px.delete(m.px.keys().next().value!); } for (const [name, t] of open) if (t.m === m) price(name, t); }); w.on("error", () => {}); w.on("close", () => setTimeout(feed, 300)); };
conn.onSlotChange((s) => { slot = BigInt(s.slot); }); const hash = async () => { try { blockhash = (await conn.getLatestBlockhash("processed")).blockhash; } catch {} setTimeout(hash, 400); }; await hash(); slot = BigInt(await conn.getSlot("processed")); feed(); keys.forEach((_, i) => i !== me && dial(i));
web.listen(cfg.port, cfg.host ?? "127.0.0.1"); process.on("unhandledRejection", (e: any) => log("unhandled:", e?.message ?? e)); log(`server ${me} on ${cfg.port}, slot ${slot}`);
