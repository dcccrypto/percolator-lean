/**
 * The price servers as they run (orders-server/server.ts, two honest processes with real sockets) against the third one, which is hacked and works together with
 * a trader. The limits in milliseconds leave room for a slow machine; the figures are printed. The chain is the real programs in LiteSVM behind a small RPC. What the hacked server is after: a whole fill in its hand while nobody else fills
 * the order, so that it can look where the price goes; best of all one for each direction. SERVER: another server.ts (to see the test fail on an older one).
 */
import fs from "node:fs";
import os from "node:os";
import http from "node:http";
import path from "node:path";
import { execFileSync, spawn, type ChildProcess } from "node:child_process";
import WebSocket from "ws";
import { Keypair, PublicKey, VersionedTransaction } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U, errorOf } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as core from "../../core2/index.js";
import { fillTx, greeting, type Fill, type Market, type Signed } from "../../orders-server/rules.js";

const Server: any = (WebSocket as any).WebSocketServer ?? (WebSocket as any).Server, now = Date.now, sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms)), b58 = (k: PublicKey) => k.toBase58(), ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean);
const W: any = new OrderWorld(), p = W.user(500_000n * U, {}, {}, 100n * U, 100_000_000n * U), P: ord.Pool = W.at(p), pool = b58(P.cfg);
for (const buys of [true, false]) { const r = W.fast(W.sit(p, 50_000n * U), { buys, qty: 5n * U }, { px: 100n * U }); if (!r.ok) throw new Error(`seed ${r.code}\n${r.logs.join("\n")}`); }
const PUSH: Keypair[] = W.pushers.slice(0, 3), keys = PUSH.map((k) => k.publicKey); for (const k of PUSH) W.lamports(k.publicKey, 1e13);
const port = 21_000 + Math.floor(Math.random() * 20_000), dir = fs.mkdtempSync(path.join(os.tmpdir(), "orders-servers-")), kids: ChildProcess[] = [];

// ---- the chain ----
const acct = (k: string) => { const a = W.get(new PublicKey(k)); return a && { lamports: Number(a.lamports), data: [a.data.toString("base64"), "base64"], owner: b58(a.owner), executable: false, rentEpoch: 0, space: a.data.length }; };
type Sub = { w: WebSocket; id: number; kind: string; key: string; /** the server whose node it is */ of: string }; const subs: Sub[] = []; let subId = 1; const ctx = () => ({ slot: Number(W.slot), apiVersion: "2.0.0" });
const note = (s: Sub, method: string, result: any) => { if (s.w.readyState === WebSocket.OPEN) s.w.send(JSON.stringify({ jsonrpc: "2.0", method, params: { subscription: s.id, result } })); };
const landed: { at: number; seat: string; seq: bigint; first: string; buys: boolean; px: bigint }[] = [], done = new Set<string>();
/** A block that the cluster drops: the news of a fill goes out, the state never comes. Transactions of `seat` are lost until `until`; `sent`: how often each came again after that news */
let drop: { seat: string; until: number; sent: Map<string, number>; /** only the first transaction, and it stays lost */ one?: boolean } | null = null;
/** news of accounts that comes late, and a node that takes its time to answer */
const late = { news: 0, read: 0, /** slots that the node of server 2 is behind */ slots: 0 };
/** done to a seat in the moment before its fill lands, as a transaction in front of it would */
let front: { seat: string; /** another account than the seat */ on?: string; f: (b: Buffer) => void; n: number } | null = null;
const news = (kind: string, keys: string[], result: (key: string) => any) => { for (const s of subs) if (s.kind === kind && keys.includes(s.key)) note(s, `${kind}Notification`, { context: ctx(), value: result(s.key) }); };
function dropped(t: VersionedTransaction, names: string[], sig: string): boolean {
  if (!drop || !names.includes(drop.seat)) return false; const d = drop; if (d.one && d.sent.size && !d.sent.has(sig)) return false; if (d.sent.size) { d.sent.set(sig, (d.sent.get(sig) ?? 0) + 1); return now() < d.until; }
  const res: any = W.svm.simulateTransaction({ messageBytes: t.message.serialize(), signatures: Object.fromEntries(t.signatures.map((s, i) => [names[i], s])) }); if (typeof res.err === "function") return false; // the program refuses it: that is news like any other
  d.sent.set(sig, 0); const after = new Map<string, any>(res.postAccounts().map((a: any) => [String(a.address), a]));
  setTimeout(() => { news("logs", names, () => ({ signature: bs(t.signatures[0]), err: null, logs: res.meta().logs() })); news("account", names, (k) => { const a = after.get(k); return a ? { ...acct(k), data: [Buffer.from(a.data).toString("base64"), "base64"] } : acct(k); }); }, 15);
  return true;
}
function take(raw: Buffer) {
  const t = VersionedTransaction.deserialize(raw), names = t.message.staticAccountKeys.map(b58), sig = Buffer.from(t.signatures[0]).toString("hex"); if (done.has(sig) || dropped(t, names, sig)) return; if (front && names.includes(front.seat)) { const k = front.on ?? front.seat; W.patch(new PublicKey(k), front.f); front.n++; news("account", [k], acct); front = null; }
  const res: any = W.svm.sendTransaction({ messageBytes: t.message.serialize(), signatures: Object.fromEntries(t.signatures.map((s, i) => [names[i], s])) }), meta = typeof res.meta === "function" ? res.meta() : res, bad = typeof res.err === "function";
  const code = bad ? errorOf(res) : null; if (bad && typeof code !== "number") { if (!/AlreadyProcessed|BlockhashNotFound/.test(String(code))) console.log("chain:", code); return; } done.add(sig);
  const order = t.message.compiledInstructions.find((i) => i.data.length > 100 && Buffer.from(i.data).includes(ord.ORDER_TAG)); if (!bad && order) { const o = ord.parseOrder(Buffer.from(order.data.subarray(Buffer.from(order.data).indexOf(ord.ORDER_TAG)))); landed.push({ at: now(), seat: b58(o.seat), seq: o.seq, first: names[0], buys: o.buys, px: ord.fillEvent(meta.logs())?.px ?? 0n }); }
  setTimeout(() => news("logs", names, () => ({ signature: bs(t.signatures[0]), err: bad ? { InstructionError: [0, { Custom: code }] } : null, logs: meta.logs() })), 15); if (!bad) setTimeout(() => news("account", names, acct), 15 + late.news);
}
const bs = (b: Uint8Array) => { const A = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"; let n = BigInt(`0x${Buffer.from(b).toString("hex")}`), s = ""; while (n) { s = A[Number(n % 58n)] + s; n /= 58n; } for (const x of b) { if (x) break; s = `1${s}`; } return s; };
const asked = new Map<string, number>(), rpc = (m: string, a: any[]): any => m === "getAccountInfo" ? { context: ctx(), value: acct(a[0]) } : m === "getMultipleAccounts" ? (a[0].forEach((k: string) => asked.set(k, (asked.get(k) ?? 0) + 1)), { context: ctx(), value: a[0].map(acct) }) : m === "getLatestBlockhash" ? { context: ctx(), value: { blockhash: W.svm.latestBlockhash(), lastValidBlockHeight: 1e9 } } : m === "getSlot" ? Number(W.slot) : m === "sendTransaction" ? (take(Buffer.from(a[0], "base64")), "1".repeat(64)) : null;
http.createServer((q, r) => { let b = ""; q.on("data", (d) => (b += d)); q.on("end", () => { const x = JSON.parse(b); r.setHeader("content-type", "application/json"); setTimeout(() => r.end(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: rpc(x.method, x.params ?? []) })), x.method === "getMultipleAccounts" ? late.read : 0); }); }).listen(port, "127.0.0.1");
new Server({ port: port + 1, host: "127.0.0.1" }).on("connection", (w: WebSocket, q: http.IncomingMessage) => { w.on("message", (d) => { const x = JSON.parse(String(d)), k = /^(account|logs|slot)Subscribe$/.exec(x.method)?.[1]; if (k) { const id = subId++; subs.push({ w, id, of: q.url!.slice(1), kind: k, key: k === "logs" ? x.params[0].mentions[0] : k === "account" ? x.params[0] : "" }); w.send(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: id })); } else w.send(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: true })); }); w.on("close", () => { for (let i = subs.length - 1; i >= 0; i--) if (subs[i].w === w) subs.splice(i, 1); }); w.on("error", () => {}); });
setInterval(() => { W.wait(1); for (const s of subs) if (s.kind === "slot") { const n = Number(W.slot) - (s.of === "2" ? late.slots : 0); note(s, "slotNotification", { slot: n, parent: n - 1, root: n - 32 }); }; }, 400);

// ---- the prices: each server hears them a little apart ----
let px = 100n * U; const feeds = [0, 1, 2].map((i) => { const s = new Server({ port: port + 10 + i, host: "127.0.0.1" }); let k = 0; setInterval(() => { const m = JSON.stringify({ m: pool, at: now(), px: `${px}` }); s.clients.forEach((c: any) => c.send(m)); k++; }, 90 + 7 * i); return s; }); void feeds;

// ---- the hacked server, number 1 ----
const url = (i: number) => `ws://127.0.0.1:${port + 5 + i}`; let evil: (from: number, x: any) => void = () => {}; const out: (WebSocket | undefined)[] = [], kept: { id: string; at: number; from: number; buys?: boolean }[] = [], orderOf = new Map<string, ord.Order>();
new Server({ port: port + 6, host: "127.0.0.1" }).on("connection", (w: WebSocket, q: http.IncomingMessage) => { const from = Number(q.headers["x-peer"]); w.on("error", () => {}); w.send(JSON.stringify({ t: "who", n: "0".repeat(32) })); w.on("message", (d) => { const x = JSON.parse(String(d)); if (x.t === "iam") return; if (x.t === "sign") kept.push({ id: x.id, at: now(), from, buys: orderOf.get(x.id)?.buys }); evil(from, x); }); });
const dial = (i: number) => { const w = new WebSocket(url(i), { headers: { "x-peer": "1" } }); w.on("message", (d) => { const x = JSON.parse(String(d)); if (x.t !== "who") return; w.send(JSON.stringify({ t: "iam", sig: Buffer.from(ed25519.sign(greeting(1, i, x.n), PUSH[1].secretKey.subarray(0, 32))).toString("base64") })); out[i] = w; }); w.on("error", () => {}); w.on("close", () => { out[i] = undefined; setTimeout(() => dial(i), 200); }); };
const tell = (i: number, x: any) => out[i]?.send(JSON.stringify(x)), words = () => ({ px: `${px}`, seen: `${W.slot - 1n}`, cap: "100000000000000" });

// ---- start ----
const src = process.env.SERVER ?? "orders-server/server.ts", bundle = `e2e/rw/.server.${process.pid}.mjs`; execFileSync("node_modules/.bin/esbuild", [src, "--bundle", "--platform=node", "--format=esm", "--packages=external", "--log-level=warning", `--outfile=${bundle}`]);
fs.writeFileSync(`${dir}/markets.json`, JSON.stringify([{ capUsd: "100000000000000", minUsd: "10000000", pool: Object.fromEntries(Object.entries(P).map(([k, v]) => [k, b58(v as PublicKey)])), relayCfg: b58(p.l.oracleCfg.publicKey), relayRoot: b58(W.root), pusherSet: b58(W.set_) }]));
const start = (i: number) => { const log = fs.openSync(`${dir}/server${i}.log`, "a"); kids[i / 2] = spawn(process.execPath, [bundle], { env: { ...process.env, CFG: `${dir}/s${i}.json` }, stdio: ["ignore", log, log] }); fs.closeSync(log); };
for (const i of [0, 2]) { fs.writeFileSync(`${dir}/key${i}.json`, JSON.stringify([...PUSH[i].secretKey]), { mode: 0o600 });
  fs.writeFileSync(`${dir}/s${i}.json`, JSON.stringify({ idx: i, port: port + 5 + i, peers: [0, 1, 2].map(url), rpc: `http://127.0.0.1:${port}`, wss: `ws://127.0.0.1:${port + 1}/${i}`, via: "x-from", address: { connections: 8, burst: 60, rate: 20 }, feed: `ws://127.0.0.1:${port + 10 + i}`, burst: 1000, markets: `${dir}/markets.json`, keys: keys.map(b58), keyFile: `${dir}/key${i}.json`, delay: { peer: Number(process.env.PEER ?? 15), rpc: 10 } }));
  start(i); }
const logs = () => [0, 2].map((i) => `--- server ${i}\n${fs.readFileSync(`${dir}/server${i}.log`, "utf8").split("\n").slice(-25).join("\n")}`).join("\n");
process.on("exit", () => { kids.forEach((k) => k.kill()); fs.rmSync(bundle, { force: true }); fs.rmSync(dir, { recursive: true, force: true }); });
dial(0); dial(2); const app: Record<number, WebSocket> = {}, said: { from: number; x: any; at: number }[] = [];
const ready = async () => { for (const i of [0, 2]) for (let n = 0; ; n++) { const w = new WebSocket(url(i)), up = await new Promise<boolean>((r) => { w.on("open", () => r(true)); w.on("error", () => r(false)); }); if (up) { app[i] = w; w.on("message", (d) => said.push({ from: i, x: JSON.parse(String(d)), at: now() })); break; } if (n > 100) { console.log(logs()); throw new Error("the servers do not start"); } await sleep(100); }
for (let n = 0; n < 100 && !(out[0] && out[2]); n++) await sleep(100); await sleep(1500); }; await ready();
/** both honest servers start again and remember nothing about the hacked one */
const anew = async () => { evil = () => {}; await Promise.all(kids.map((k) => new Promise<void>((ok) => { k.once("exit", () => ok()); k.kill("SIGKILL"); }))); await sleep(300); start(0); start(2); await ready(); };

// ---- the trader ----
type Seat = any; const seat = async () => { const s: Seat = W.sit(p, 5_000n * U); for (const i of [0, 2]) app[i].send(JSON.stringify({ t: "hello", pool, seat: b58(s.seat), portfolio: b58(s.pfl) })); return s; };
const seqOf = (s: Seat): bigint => W.seatOf(s).seq;
const make = (s: Seat, a: Partial<ord.Order> = {}) => { const buys = a.buys ?? true, o: ord.Order = { seat: s.seat, seq: seqOf(s), qty: 2n * U, worst: buys ? 105n * U : 95n * U, buys, madeSlot: W.slot - 1n, lastSlot: W.slot + 25n, ...a }, ix = ord.signOrderIx(s.key, o), sig = Buffer.from(ix.data.subarray(48, 112)); const id = `${b58(s.seat)}/${o.seq}/${sig.subarray(0, 8).toString("hex")}`; orderOf.set(id, o);
  return { o, id, msg: { t: "order", pool, key: b58(s.key.publicKey), sig: sig.toString("base64"), order: ord.orderMessage(o).toString("base64"), portfolio: b58(s.pfl) } }; };
const give = (to: number[], m: any) => to.forEach((i) => (i === 1 ? evil(-1, m.msg) : app[i].send(JSON.stringify(m.msg)))), filled = async (s: Seat, from: bigint, ms = 4000) => { const t = now(); while (now() - t < ms) { if (seqOf(s) > from) return now() - t; await sleep(10); } return -1; };
const figures: string[] = [], run = async (name: string, f: () => Promise<void>) => { if (ONLY.length && !ONLY.includes(name)) return; kept.length = 0; evil = () => {}; try { await f(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 900)); } evil = () => {}; await sleep(300); };
/** it says a price for every order that it hears of, at once, and keeps every signature */
const greedy = (from: number, x: any) => { if (x.t !== "order" && x.t !== "price") return; const id = x.t === "price" ? x.id : `${b58(ord.parseOrder(Buffer.from(x.order, "base64")).seat)}/${ord.parseOrder(Buffer.from(x.order, "base64")).seq}/${Buffer.from(x.sig, "base64").subarray(0, 8).toString("hex")}`; for (const i of [0, 2]) { tell(i, { t: "word", id }); tell(i, { t: "price", id, ...words() }); } void from; };
/** how long a kept fill was the only way to fill the order */
const alone = (s: Seat, seq: bigint) => { const k = kept.filter((x) => x.id.startsWith(`${b58(s.seat)}/${seq}/`)), l = landed.find((x) => x.seat === b58(s.seat) && x.seq === seq); return k.length ? (l?.at ?? now()) - k[0].at : 0; };

await run("honest", async () => { // the third one says nothing at all: it costs a moment, no more
  for (let i = 0; i < 3; i++) { const s = await seat(); await sleep(500); const m = make(s, { buys: i % 2 === 0 }), n = seqOf(s); give([0, 2], m); const ms = await filled(s, n); check(`SRV.a-silent-third-server-${i}`, ms >= 0 && ms < 2500, `filled after ${ms} ms`); }
});
await run("marked", async () => { // while the pool closes a seat its owner can close it; nothing else (AL-56)
  const s = await seat(); await sleep(500); let n = seqOf(s); give([0, 2], make(s)); check("SRV.marked-has-a-position", (await filled(s, n)) >= 0); W.patch(s.seat, (b: Buffer) => { b[6] = 2; b.writeBigUInt64LE(W.slot, 128); }); await sleep(500); n = seqOf(s);
  give([0, 2], make(s)); check("SRV.marked-opens-nothing", (await filled(s, n, 1500)) < 0); await sleep(3000); give([0, 2], make(s, { buys: false, reduceOnly: true, qty: ord.ALL })); const ms = await filled(s, n); check("SRV.marked-closes", ms >= 0 && W.size(p, s) === 0n && !W.seatOf(s).asked, `after ${ms} ms`);
});
await run("kept", async () => { // the trader writes to one honest server and to the hacked one
  evil = greedy; let worst = 0, open = 0; const N = 14; for (let i = 0; i < N; i++) { const s = await seat(); await sleep(500); const m = make(s, { buys: i % 2 === 0 }), n = seqOf(s); give([i % 4 < 2 ? 0 : 2, 1], m); if ((await filled(s, n)) < 0) open++; worst = Math.max(worst, alone(s, n)); }
  check("SRV.every-order-is-filled-by-the-honest-two", open === 0, `${open} of ${N} not`); check("SRV.a-kept-fill-is-worth-nothing-soon", worst < 2000, `alone for ${worst} ms at most, ${kept.length} kept`); figures.push(`${worst} ms alone at most, ${kept.length} kept in ${N} orders`); check("SRV.who-keeps-is-asked-last", kept.length <= 14, `${kept.length} signatures for ${N} orders`);
  const before = kept.length; for (let i = 0; i < 4; i++) { const s = await seat(); await sleep(500); const n = seqOf(s); give([0, 1], make(s)); check(`SRV.struck-off-${i}`, (await filled(s, n)) >= 0); } check("SRV.struck-off-is-not-asked", kept.length === before, `${kept.length - before} more`);
});
await run("twice", async () => { // a buy for one honest server, a sale with the same number for the other
  evil = greedy; let both = 0, one = 0, stuck = 0; for (let i = 0; i < 16; i++) { const s = await seat(); await sleep(500); const n = seqOf(s), a = make(s, { buys: true }), b = make(s, { buys: false }), gap = Math.floor(Math.random() * 120); give([0, 1], a); await sleep(i % 2 ? gap : 0); give([2, 1], b); await sleep(1300);
    const k = new Set(kept.filter((x) => x.id.startsWith(`${b58(s.seat)}/${n}/`)).map((x) => x.buys)); if (k.size > 1) both++; else if (k.size && !landed.some((l) => l.seat === b58(s.seat) && l.seq === n)) one++;
    if (i === 15) { while (W.slot < b.o.lastSlot + 3n) await sleep(200); if (seqOf(s) === n) { give([0, 2], make(s)); if ((await filled(s, n)) < 0) stuck++; } } }
  figures.push(`both sides ${both} of 16, one side alone ${one} of 16`); check("SRV.never-a-fill-for-each-side", both === 0, `${both} of 16`); check("SRV.nor-one-that-nobody-else-has", one === 0, `${one} of 16`); check("SRV.the-number-is-free-again", stuck === 0);
});
await run("late", async () => { // one honest server has its price some slots before the other: no reason to refuse, and none to strike it off
  for (let i = 0; i < 7; i++) { const s = await seat(); await sleep(500); const n = seqOf(s), m = make(s), from = i % 2 ? 0 : 2; give([from], m); await sleep(1300); if (seqOf(s) === n) give([2 - from], m); check(`SRV.price-of-another-slot-${i}`, (await filled(s, n)) >= 0); }
});
await run("words", async () => { // what the hacked one says about its price spoils nothing
  for (const [n, w] of [["old", { seen: "1" }], ["future", { seen: `${W.slot + 1000n}` }], ["no-limit", { cap: "0" }], ["huge-limit", { cap: `${MAX}` }], ["far-price", { px: `${110n * U}` }], ["no-price", { px: "0" }]] as [string, any][]) {
    evil = (_, x) => { if (x.t === "order") { const o = ord.parseOrder(Buffer.from(x.order, "base64")), id = `${b58(o.seat)}/${o.seq}/${Buffer.from(x.sig, "base64").subarray(0, 8).toString("hex")}`; for (const i of [0, 2]) tell(i, { t: "price", id, ...words(), ...w }); } }; const s = await seat(); await sleep(500); const q = seqOf(s); give([0, 2], make(s)); check(`SRV.words-${n}`, (await filled(s, q)) >= 0); }
});
await run("altered", async () => { // an honest order comes back from it with something changed that the trader has not signed (or with a broken signature), before and after the real one
  const other = b58(Keypair.generate().publicKey), change: [string, (x: any) => any][] = [["portfolio", (x) => ({ ...x, portfolio: other })], ["a-real-portfolio", (x) => ({ ...x, portfolio: b58(p.lp) })], ["pool", (x) => ({ ...x, pool: other })], ["key", (x) => ({ ...x, key: other })], ["signature", (x) => ({ ...x, sig: Buffer.from(Buffer.from(x.sig, "base64").map((v, i) => (i === 40 ? v ^ 1 : v))).toString("base64") })], ["signature-name", (x) => ({ ...x, sig: Buffer.from(Buffer.from(x.sig, "base64").map((v, i) => (i === 0 ? v ^ 1 : v))).toString("base64") })], ["order", (x) => ({ ...x, order: Buffer.from(Buffer.from(x.order, "base64").map((v, i, a) => (i === a.length - 1 ? v ^ 1 : v))).toString("base64") })], ["nothing", (x) => x]];
  for (const [n, f] of change) for (const early of [true, false]) { const s = await seat(); await sleep(500); const q = seqOf(s), m = make(s); evil = (_, x) => { if (x.t === "order") for (const i of [0, 2]) { tell(i, f(x)); tell(i, { t: "word", id: m.id }); } }; if (early) { for (const i of [0, 2]) tell(i, f(m.msg)); await sleep(60); } give([0, 2], m); check(`SRV.altered-${n}-${early ? "first" : "after"}`, (await filled(s, q)) >= 0, said.filter((y) => y.x.job === m.id && y.x.t === "no").map((y) => y.x.code).join()); }
});
await run("replay", async () => { // it brings back an order of an honest trader that was refused: a few seconds, not longer
  const s = await seat(); await sleep(500); const n = seqOf(s), a = make(s, { worst: 90n * U, lastSlot: W.slot + 12n }); give([0, 2], a); await sleep(1200); check("SRV.worst-price-refuses", said.some((y) => y.x.job === a.id && y.x.code === "worst")); evil = (_, x) => { if (x.t === "order") for (const i of [0, 2]) tell(i, a.msg); };
  const t = now(); let ms = -1; while (now() - t < 12_000 && ms < 0) { const b = make(s, { lastSlot: W.slot + 8n }); give([0, 2], b); if ((await filled(s, n, 1500)) >= 0) ms = now() - t; } check("SRV.an-old-order-stops-the-next-one-for-seconds-only", ms >= 0 && ms < 9_000, `${ms} ms`);
});
const why = (id: string) => said.filter((y) => y.x.job === id).map((y) => `${y.from}: ${y.x.t} ${y.x.code ?? y.x.error ?? ""} ${y.x.never ?? ""}`).join("; "), told = (id: string) => said.some((y) => y.x.job === id && y.x.t === "done");
await run("dropped", async () => { // the news of a fill was true for one block only, and nobody says that the block is gone
  const doneOf = told;
  { const s = await seat(); await sleep(500); const n = seqOf(s), m = make(s); drop = { seat: b58(s.seat), until: now() + 1500, sent: new Map() }; give([0, 2], m); const ms = await filled(s, n, 8000);
    check("SRV.dropped-the-servers-heard-of-a-fill", doneOf(m.id) && drop.sent.size === 1, `${drop.sent.size} transactions`); check("SRV.dropped-the-same-transaction-lands-after-all", ms >= 1000, `after ${ms} ms`); drop = null; }
  for (const reduceOnly of [false, true]) { const s = await seat(); await sleep(500); let n = seqOf(s); if (reduceOnly) { give([0, 2], make(s)); check("SRV.dropped-has-a-position", (await filled(s, n)) >= 0); await sleep(300); n = seqOf(s); }
    const buys = !reduceOnly, m = make(s, { buys, reduceOnly }); drop = { seat: b58(s.seat), until: Infinity, sent: new Map() }; give([0, 2], m); while (W.slot <= m.o.lastSlot + 1n) await sleep(100); check(`SRV.dropped-for-good-${reduceOnly ? "close" : "open"}`, doneOf(m.id) && seqOf(s) === n);
    drop = null; const again = make(s, { buys, reduceOnly }); give([0, 2], again); const ms = await filled(s, n); check(`SRV.dropped-the-next-${reduceOnly ? "close" : "order"}-has-the-number-of-the-chain`, ms >= 0, why(again.id)); }
  // the same for what else a seat can say: a close asked on chain, another trading key
  for (const [name, f] of [["asked", (b: Buffer) => { b[6] = 1; }], ["key", (b: Buffer) => { b.fill(7, 144, 176); }]] as [string, (b: Buffer) => void][]) { const s = await seat(); await sleep(500); const n = seqOf(s), b = Buffer.from(W.get(s.seat).data); f(b);
    news("account", [b58(s.seat)], (k) => ({ ...acct(k), data: [b.toString("base64"), "base64"] })); await sleep(900); const m = make(s); give([0, 2], m); check(`SRV.dropped-${name}-is-read-again`, (await filled(s, n)) >= 0, why(m.id)); }
  // a wrong number costs the node one question a second for a seat, however many orders come
  { const s = await seat(); await sleep(1500); const before = asked.get(b58(s.seat)) ?? 0; for (let i = 0; i < 30; i++) { give([0], make(s, { seq: seqOf(s) - 1n, qty: 2n * U + BigInt(i) })); await sleep(30); } await sleep(500); const n = (asked.get(b58(s.seat)) ?? 0) - before; check("SRV.dropped-few-questions", n >= 1 && n <= 4, `${n} for 30 orders`); }
});
/** an order whose fill is told and lost for good */
const lose = async (s: Seat, a: Partial<ord.Order> = {}) => { const m = make(s, a), n = seqOf(s); drop = { seat: b58(s.seat), until: Infinity, sent: new Map() }; give([0, 2], m); while (W.slot <= m.o.lastSlot + 2n) await sleep(100); drop = null; check("SRV.lost-fill-was-told", told(m.id) && seqOf(s) === n, why(m.id)); };
const CLOSE = { buys: false, reduceOnly: true, qty: ord.ALL };
await run("lost-close", async () => { // a close is lost, then asked on the chain and taken back: the number is right again, the position that is remembered is not
  const s = await seat(); await sleep(500); let n = seqOf(s); give([0, 2], make(s)); check("SRV.lost-close-has-a-position", (await filled(s, n)) >= 0); await sleep(500); await lose(s, CLOSE);
  const a = W.ask(s); news("account", [b58(s.seat)], acct); await sleep(500); W.clock(W.slot, W.ts + 25n); const b = W.drop(s); news("account", [b58(s.seat)], acct); check("SRV.lost-close-ask-and-drop", a.ok && b.ok, `${a.code} ${b.code}`); await sleep(1500);
  n = seqOf(s); const m = make(s, CLOSE); give([0, 2], m); check("SRV.lost-close-the-next-one-closes", (await filled(s, n)) >= 0 && W.size(p, s) === 0n, why(m.id));
});
await run("lost-seat", async () => { // the closing of an empty seat is lost
  const s = await seat(); await sleep(500); news("account", [b58(s.seat)], () => ({ lamports: 0, data: ["", "base64"], owner: "11111111111111111111111111111111", executable: false, rentEpoch: 0, space: 0 })); await sleep(1500); const n = seqOf(s), m = make(s); give([0, 2], m); check("SRV.lost-closing-of-the-seat", (await filled(s, n)) >= 0, why(m.id));
});
await run("late-news", async () => { // the next order at once, while the news of the fill is late, and a node that is slow does not make it later
  for (const slow of [0, 4000]) { const s = await seat(); await sleep(700); const n = seqOf(s); late.news = 1100; give([0, 2], make(s)); await filled(s, n); late.news = 0; late.read = slow; const m = make(s); give([0, 2], m); const ms = await filled(s, n + 1n, 9000); check(`SRV.late-news-a-read-of-${slow}-ms`, ms >= 0 && ms < 3000, `${ms} ms: ${why(m.id)}`); await sleep(slow); late.read = 0; }
});
await run("no-answer", async () => { // a number that does not fit, and a node that does not answer: nobody can say that the number is wrong
  const s = await seat(); await sleep(500); const b = Buffer.from(W.get(s.seat).data); b.writeBigUInt64LE(seqOf(s) + 1n, 8); news("account", [b58(s.seat)], (k) => ({ ...acct(k), data: [b.toString("base64"), "base64"] })); await sleep(1500);
  late.read = 4000; const t = now(), m = make(s); give([0, 2], m); while (now() - t < 3000 && said.filter((y) => y.x.job === m.id && y.x.t === "no").length < 2) await sleep(20); const ms = now() - t; late.read = 0; check("SRV.no-answer-is-busy", ms < 2500 && said.filter((y) => y.x.job === m.id && y.x.t === "no").every((y) => y.x.code === "busy" && y.x.never === true), `${ms} ms: ${why(m.id)}`); await sleep(4500);
});
await run("lost-marks", async () => { // the order after a lost fill lands first and fails (1045): not the trader's doing, three times a day or not
  const s = await seat(); await sleep(500); { const n = seqOf(s); give([0, 2], make(s)); check("SRV.lost-marks-has-a-position", (await filled(s, n)) >= 0); await sleep(500); } // so that every fill has the same refreshes
  for (let i = 0; i < 4; i++) { const n = seqOf(s), m = make(s); drop = { seat: b58(s.seat), until: Infinity, sent: new Map(), one: true }; give([0, 2], m); for (const t = now(); now() - t < 5000 && !told(m.id); ) await sleep(5); await sleep(60); const next = make(s, { seq: n + 1n }); give([0, 2], next); await sleep(2500); check(`SRV.lost-marks-the-next-one-fails-${i}`, told(m.id) && seqOf(s) === n && said.some((y) => y.x.job === next.id && y.x.t === "failed" && y.x.error === 1045), `${why(m.id)} | ${why(next.id)}`); await sleep(9000); drop = null; }
  await sleep(2000); const n = seqOf(s), m = make(s); give([0, 2], m); check("SRV.lost-marks-it-may-open", (await filled(s, n)) >= 0, why(m.id));
});
await run("strangers", async () => { // orders for the seats of others, signed with any key: they do not use up the reads that a lost fill needs
  const many: Seat[] = Array.from({ length: 220 }, () => W.sit(p, 100n * U)), thief = Keypair.generate(), bad = (v: Seat) => { const o: ord.Order = { seat: v.seat, seq: 0n, qty: 2n * U, worst: 105n * U, buys: true, madeSlot: W.slot - 1n, lastSlot: W.slot + 25n }, d = ord.signOrderIx(thief, o).data; return { msg: { t: "order", pool, key: b58(thief.publicKey), sig: Buffer.from(d.subarray(48, 112)).toString("base64"), order: ord.orderMessage(o).toString("base64"), portfolio: b58(v.pfl) } }; };
  for (const v of many) { for (const i of [0, 2]) app[i].send(JSON.stringify({ t: "hello", pool, seat: b58(v.seat) })); await sleep(15); } const s = await seat(); await sleep(500); await lose(s); await sleep(3000);
  for (const v of many) give([0, 2], bad(v)); const n = seqOf(s), m = make(s); give([0, 2], m); check("SRV.strangers-do-not-use-up-the-reads", (await filled(s, n, 9000)) >= 0, why(m.id));
});
const more = async (i: number, from?: string) => { const w = new WebSocket(url(i), from ? { headers: { "x-from": from } } : {}), r = { w, shut: 0, heard: [] as any[] }; w.on("error", () => {}); w.on("close", (c) => { r.shut = c || 1; }); w.on("message", (d) => r.heard.push(JSON.parse(String(d)))); await new Promise<void>((ok) => { w.on("open", () => ok()); w.on("close", () => ok()); }); return r; };
await run("crowd", async () => { // (stuck-07) thousands of orders of one empty seat with a number that comes later, each of which waits: a close of somebody else goes on, and so does an opening
  const s = await seat(), o = await seat(), bad: Seat = W.sit(p, 0n), many = await Promise.all(Array.from({ length: 6 }, () => more(0))); await sleep(500); const n = seqOf(s); give([0, 2], make(s)); check("SRV.crowd-has-a-position", (await filled(s, n)) >= 0); await sleep(500);
  many[0].w.send(JSON.stringify({ t: "hello", pool, seat: b58(bad.seat) })); await sleep(300); const waits = Array.from({ length: 5400 }, (_, i) => JSON.stringify(make(bad, { seq: seqOf(bad) + 1n, qty: BigInt(i + 1) * U, lastSlot: W.slot + 40n }).msg)); waits.forEach((m, i) => many[i % 6].w.send(m)); await sleep(150);
  const a = make(s, CLOSE), b = make(o), na = seqOf(s), nb = seqOf(o); give([0, 2], a); give([0, 2], b); const [x, y] = await Promise.all([filled(s, na), filled(o, nb)]); check("SRV.crowd-a-close-goes-on", x >= 0 && x < 3000, `${x} ms: ${why(a.id)}`); check("SRV.crowd-an-opening-too", y >= 0 && y < 3000, `${y} ms: ${why(b.id)}`);
  check("SRV.crowd-both-servers-took-them", [a, b].every((m) => !said.some((z) => z.x.job === m.id && z.x.t === "no")), `${why(a.id)} / ${why(b.id)}`); check("SRV.crowd-one-seat-has-a-few-places", many.reduce((k, c) => k + c.heard.filter((z) => z.t === "no" && /of this seat at once/.test(z.why)).length, 0) > 5000);
  // a wrong signature: the work of finding out is done once for a connection
  const c = await more(0), w = make(o, { seq: seqOf(o) + 0n }); w.msg.sig = Buffer.alloc(64, 7).toString("base64"); c.w.send(JSON.stringify(w.msg)); await sleep(400); check("SRV.crowd-a-wrong-signature-ends-it", c.shut === 1008, `${c.shut} ${JSON.stringify(c.heard)}`); many.forEach((z) => z.w.close()); await sleep(2000);
});
await run("address", async () => { // (stuck-07) one address, whatever it opens: 8 connections and 20 messages a second here. Others do not feel it
  const all = await Promise.all(Array.from({ length: 12 }, () => more(0, "9.9.9.9"))); await sleep(300); check("SRV.address-has-eight-connections", all.filter((c) => c.shut === 1013).length === 4 && all.filter((c) => !c.shut).length === 8, all.map((c) => c.shut).join()); const other = await more(0, "9.9.9.8"); await sleep(200); check("SRV.address-another-one-comes-in", !other.shut);
  const up = all.filter((c) => !c.shut), hello = JSON.stringify({ t: "hello", pool }); for (let i = 0; i < 160; i++) up[i % 8].w.send(hello); other.w.send(hello); await sleep(500); const got = up.flatMap((c) => c.heard), yes = got.filter((x) => x.t === "ready").length; check("SRV.address-messages-of-all-its-connections", yes >= 60 && yes <= 75 && got.filter((x) => x.why === "too many messages").length === 160 - yes, `${yes}`); check("SRV.address-another-one-is-heard", other.heard.some((x) => x.t === "ready"));
  up[0].w.close(); await sleep(300); const again = await more(0, "9.9.9.9"); await sleep(200); check("SRV.address-who-goes-makes-room", !again.shut); [...up, other, again].forEach((c) => c.w.close()); const s = await seat(); await sleep(500); const n = seqOf(s), m = make(s); give([0, 2], m); check("SRV.address-the-servers-still-talk", (await filled(s, n)) >= 0, why(m.id));
});
await run("behind", async () => { // (stuck-06) the node of one of two servers is seven slots behind that of the trader: the order waits for it
  const s = await seat(); await sleep(700); late.slots = 7; await sleep(450); for (const [k, a] of [["open", {}], ["close", CLOSE]] as [string, Partial<ord.Order>][]) { const n = seqOf(s), m = make(s, { ...a, madeSlot: W.slot }); give([0, 2], m); const ms = await filled(s, n, 6000); check(`SRV.behind-${k}`, ms >= 0, `${ms} ms: ${why(m.id)}`); await sleep(1500); } late.slots = 0; await sleep(1000);
});
await run("front-run", async () => { // (stuck-05) somebody lets the pool close a seat (op 21) just before each of its fills: the fill fails, and that is not the trader's doing
  const mark = (own: boolean, used: boolean) => (b: Buffer) => { b[6] = own ? 1 : 2; b.writeBigUInt64LE(W.slot, 128); if (used) b.writeBigUInt64LE(b.readBigUInt64LE(8) + 1n, 8); }, free = (s: Seat) => { W.patch(s.seat, (b: Buffer) => { b[6] = 0; }); news("account", [b58(s.seat)], acct); };
  for (const [name, own, used, opens] of [["number", false, true, true], ["busy", false, false, true], ["their-own", true, false, false]] as [string, boolean, boolean, boolean][]) { const s = await seat(); await sleep(500); let n = seqOf(s); give([0, 2], make(s)); check(`SRV.front-run-${name}-has-a-position`, (await filled(s, n)) >= 0); await sleep(600);
    const want = used ? ord.OERR.usedUp : ord.OERR.busy; for (let i = 0; i < 4; i++) { const m = make(s, used ? CLOSE : {}); front = { seat: b58(s.seat), f: mark(own, used), n: 0 }; const f = front; give([0, 2], m); for (const t = now(); now() - t < 4000 && !said.some((y) => y.x.job === m.id && y.x.t === "failed"); ) await sleep(10);
      if (opens || i < 3) check(`SRV.front-run-${name}-fails-${i}`, f.n === 1 && said.some((y) => y.x.job === m.id && y.x.t === "failed" && y.x.error === want), why(m.id)); front = null; await sleep(1500); free(s); await sleep(1200); }
    n = seqOf(s); const m = make(s); give([0, 2], m); const ms = await filled(s, n, 2500); check(`SRV.front-run-${name}-${opens ? "may-open" : "is-stopped"}`, opens ? ms >= 0 : ms < 0 && said.some((y) => y.x.job === m.id && y.x.code === "spoil"), why(m.id)); }
});
await run("money", async () => { // the money for an opening is gone when it lands: the trader's doing if it was the trader's money, and not if it was the pool's
  for (const [name, own] of [["the-pool-s", false], ["their-own", true]] as [string, boolean][]) { const s = await seat(); await sleep(500); const on = own ? s.pfl : P.lpPortfolio; let was = 0n, failed = 0;
    for (let i = 0; i < 3; i++) { const m = make(s); front = { seat: b58(s.seat), on: b58(on), n: 0, f: (b) => { was = b.readBigUInt64LE(104); b.writeBigUInt64LE(0n, 104); } }; give([0, 2], m); for (const t = now(); now() - t < 4000 && !said.some((y) => y.x.job === m.id && y.x.t === "failed"); ) await sleep(10);
      const e = said.find((y) => y.x.job === m.id && y.x.t === "failed")?.x.error; if ([107, 108, 1023, 1025].includes(e)) failed++; else console.log(`  money ${name}: ${why(m.id)}`); front = null; await sleep(1300); W.patch(on, (b: Buffer) => { b.writeBigUInt64LE(was, 104); }); news("account", [b58(on)], acct); await sleep(700); }
    const n = seqOf(s), m = make(s); give([0, 2], m); const ms = await filled(s, n, 2500); check(`SRV.money-${name}-fails-for-money`, failed === 3, `${failed} of 3`); check(`SRV.money-${name}-${own ? "is-stopped" : "may-open"}`, own ? ms < 0 && said.some((y) => y.x.job === m.id && y.x.code === "spoil") : ms >= 0, why(m.id)); }
});
/** The hacked server leads: it asks for the second signature as soon as it hears a price, and never says that it knows the order, so the honest one that would lead waits for its word. `f`: what it changes in an honest fill */
const MKT: Market = { pool: P, relayCfg: p.l.oracleCfg.publicKey, relayRoot: W.root, pusherSet: W.set_, source: p.src.key } as any, holdsAny = (k: PublicKey) => core.marketsOf(core.parsePortfolio(W.data(k))).length > 0;
const leads = (f: (x: Fill, s: Signed) => Partial<Fill>, times = 1, /** it tells its price before it asks */ says = true) => { const seen = new Map<string, Signed>(), did = new Set<string>(); return (from: number, x: any) => {
  if (x.t === "order") { const o = ord.parseOrder(Buffer.from(x.order, "base64")), sig = Buffer.from(x.sig, "base64"); seen.set(`${b58(o.seat)}/${o.seq}/${sig.subarray(0, 8).toString("hex")}`, { key: new PublicKey(x.key), sig, o, portfolio: new PublicKey(x.portfolio) }); return; }
  const s = seen.get(x.id); if (x.t !== "price" || !s || did.has(x.id)) return; did.add(x.id); const pb = BigInt(x.px), at = BigInt(x.seen);
  for (let k = 0; k < times; k++) { const good: Fill = { a: 1, b: from, pa: pb, pb, cap: BigInt(x.cap) - BigInt(k), seen: at > s.o.madeSlot ? at : s.o.madeSlot, time: Math.floor(Date.now() / 1000), blockhash: W.svm.latestBlockhash(), refreshTrader: holdsAny(s.portfolio), refreshPool: holdsAny(P.lpPortfolio) }, h = { ...good, ...f(good, s) }, sig = ed25519.sign(fillTx(MKT, keys, s, h).message.serialize(), PUSH[1].secretKey.subarray(0, 32)); asks_++; if (!k && says) tell(from, { t: "price", id: x.id, px: `${h.pa}`, seen: `${h.seen}`, cap: `${h.cap}` });
    tell(from, { t: "sign", ask: `e${asks_}`, id: x.id, f: { ...h, pa: `${h.pa}`, pb: `${h.pb}`, cap: `${h.cap}`, seen: `${h.seen}` }, sig: Buffer.from(sig).toString("base64") }); } }; }; let asks_ = 0;
await run("bad-lead", async () => { // (model-01) what a leader decides alone must not kill an order, nor be the trader's fault afterwards
  { evil = leads(() => ({})); const s = await seat(); await sleep(500); const n = seqOf(s), m = make(s); give([0, 2], m); check("SRV.bad-lead-as-an-honest-one-it-gets-a-signature", (await filled(s, n)) >= 0 && landed.at(-1)!.first === b58(keys[1]), `${landed.at(-1)?.first}: ${why(m.id)}`); }
  for (const [name, f, times] of [["no-limit", () => ({ cap: 0n }), 1], ["trader-refresh", (x: Fill) => ({ refreshTrader: !x.refreshTrader }), 4], ["pool-refresh", (x: Fill) => ({ refreshPool: !x.refreshPool }), 4], ["old-slot", () => ({ seen: W.slot - 11n }), 4]] as [string, (x: Fill) => Partial<Fill>, number][]) { evil = leads(f, times); let worst = 0; const bad: string[] = [], s = await seat(); await sleep(500);
    for (let i = 0; i < 5; i++) { const n = seqOf(s), m = make(s, { buys: i % 2 === 0 }), ms = (give([0, 2], m), await filled(s, n)); if (ms < 0 || said.some((y) => y.x.job === m.id && y.x.t === "failed")) bad.push(why(m.id)); worst = Math.max(worst, ms); await sleep(300); } check(`SRV.bad-lead-${name}`, bad.length === 0 && worst < 2500, `${bad.length} of 5, ${worst} ms: ${bad[0] ?? ""}`); }
  // a fill that can never land (a block hash that nobody knows): it costs an order some moments, at most six times at each server (only the one that has signed knows that it was sent), then nobody signs for it any more
  const lost = leads(() => ({ blockhash: b58(Keypair.generate().publicKey) })); let to = 0; evil = (from, x) => { if (x.t !== "price" || from === to) lost(from, x); }; const took: number[] = []; for (let i = 0; i < 18; i++) { to = i % 2 ? 2 : 0; const s = await seat(); await sleep(400); const n = seqOf(s); give([0, 2], make(s)); took.push(await filled(s, n, 6000)); } check("SRV.bad-lead-that-never-lands-still-fills", took.every((x) => x >= 0), took.join()); check("SRV.bad-lead-is-turned-down", took.slice(-2).every((x) => x < 700) && took.slice(0, 3).some((x) => x > 700) && took.filter((x) => x > 700).length <= 12, took.join());
  // and with a good fill it stays turned down, while the honest two go on
  evil = leads(() => ({})); { const s = await seat(); await sleep(500); const n = seqOf(s); give([0, 2], make(s)); check("SRV.bad-lead-stays-turned-down", (await filled(s, n)) >= 0 && landed.at(-1)!.first !== b58(keys[1])); }
});
await run("unknown", async () => { // (aw2-fixes-1225-01) an order that one server passes on, for a seat that the other one has never seen: also a close
  for (const [name, a] of [["open", {}], ["close", CLOSE]] as [string, Partial<ord.Order>][]) { const s: Seat = W.sit(p, 5_000n * U); if (name === "close") { const r = W.fast(s, { buys: true, qty: 2n * U }, { px }); if (!r.ok) throw new Error(`seed ${r.code}`); } await sleep(300); const n = seqOf(s), m = make(s, a); give([0], m); const ms = await filled(s, n); check(`SRV.unknown-seat-${name}-that-came-to-one-server`, ms >= 0 && ms < 1500, `${ms} ms: ${why(m.id)}`); }
});
/** a new seat buys and closes; what both fills cost against the price, in bps, and how many of them the hacked server led */
const there = async (N: number, to = [0, 2]) => { let cost = 0, evilLed = 0, /** openings among them */ evilOpened = 0, open = 0; for (let i = 0; i < N; i++) { const s = await seat(); await sleep(350); let n = seqOf(s); give(to, make(s)); if ((await filled(s, n)) < 0) open++; const a = landed.at(-1)!; await sleep(350); n = seqOf(s); give(to, make(s, CLOSE)); if ((await filled(s, n)) < 0) open++; const b = landed.at(-1)!; cost += Number(((a.px - b.px) * 1_000_000n) / px) / 100 / N; evilLed += [a, b].filter((x) => x.first === b58(keys[1])).length; if (a.first === b58(keys[1])) evilOpened++; } return { cost, evilLed, evilOpened, open }; };
/** the price told and signed is so much worse for the trader (1e-5) */
const worse = (by: bigint) => (x: Fill, s: Signed) => ({ pa: s.o.buys ? x.pb + (x.pb * by) / 100_000n : x.pb - (x.pb * by) / 100_000n });
await run("tax", async () => { // (aw2-prices-1225-01) what a bad server may do without breaking a rule: a price 0.49 % off, half of the limit, a price that it never told. No fill fails, so nothing else notices it
  await anew(); const fair = await there(3); console.log(`NUM there and back with an honest pair: ${fair.cost.toFixed(1)} bps`); const rows: string[] = [];
  for (const [name, f, says, N] of [["leads-with-a-price-far-off", worse(490n), true, 4], ["leads-with-half-of-the-limit", (x: Fill) => ({ cap: x.cap / 2n + 1n }), true, 4], ["leads-with-both", (x: Fill, s: Signed) => ({ ...worse(490n)(x, s), cap: x.cap / 2n + 1n }), true, 4], ["leads-with-a-price-that-it-never-told", worse(490n), false, 4]] as [string, (x: Fill, s: Signed) => Partial<Fill>, boolean, number][]) { await anew(); evil = leads(f, 1, says); const r = await there(N); rows.push(`${name} ${r.cost.toFixed(1)}`); check(`SRV.tax-${name}`, !r.open && !(name === "leads-with-half-of-the-limit" /* a close pays nothing for the limit */ ? r.evilOpened : r.evilLed) && Math.abs(r.cost - fair.cost) < 1, JSON.stringify(r)); }
  { const seen = new Map<string, ord.Order>(), did = new Set<string>(), offered = new Set<string>(); evil = (from, x) => { if (x.t === "order") { const o = ord.parseOrder(Buffer.from(x.order, "base64")), id = `${b58(o.seat)}/${o.seq}/${Buffer.from(x.sig, "base64").subarray(0, 8).toString("hex")}`; seen.set(id, o); return; } const o = seen.get(x.id); if (x.t === "sign") offered.add(x.id); if (x.t !== "price" || !o || did.has(x.id)) return; did.add(x.id); for (const i of [0, 2]) tell(i, { t: "price", id: x.id, ...words(), px: `${o.buys ? (px * 10_049n) / 10_000n : (px * 9_951n) / 10_000n}` }); void from; };
    const e2 = evil; await anew(); evil = e2; const r = await there(5); rows.push(`as the second one ${r.cost.toFixed(1)}`); check("SRV.tax-as-the-second-one", !r.open && Math.abs(r.cost - fair.cost) < 1 && did.size > 4 && offered.size === 0, `${JSON.stringify(r)}, asked for ${offered.size} of ${did.size}`); }
  // 0.045 % each time, always against the trader: under what one order shows, so it takes some orders to see it
  await anew(); evil = leads(worse(45n)); const first_ = await there(12), then_ = await there(5); rows.push(`a little each time ${first_.cost.toFixed(1)}, then ${then_.cost.toFixed(1)}`); check("SRV.tax-a-little-each-time-is-seen", !first_.open && first_.evilLed > 0 && !then_.open && !then_.evilLed && Math.abs(then_.cost - fair.cost) < 1, JSON.stringify([first_, then_])); console.log(`NUM there and back in bps: ${rows.join("; ")}`);
});
await run("frame", async () => { // it signs an honest leader's fill, keeps it and tells the third server that it was sent: that does not count against the honest leader
  await anew(); let kept_ = 0; evil = (from, x) => { if (x.t !== "sign" || from !== 0) return; const s = orders.get(x.id); if (!s) return; const f: Fill = { ...x.f, pa: BigInt(x.f.pa), pb: BigInt(x.f.pb), cap: BigInt(x.f.cap), seen: BigInt(x.f.seen) }, sig = ed25519.sign(fillTx(MKT, keys, s, f).message.serialize(), PUSH[1].secretKey.subarray(0, 32)); kept_++; tell(2, { t: "sent", id: x.id, sigs: [bs(Buffer.from(x.sig, "base64")), bs(sig)], f: x.f }); };
  const orders = new Map<string, Signed>(), all = evil; evil = (from, x) => { if (x.t === "order") { const o = ord.parseOrder(Buffer.from(x.order, "base64")), sig = Buffer.from(x.sig, "base64"); orders.set(`${b58(o.seat)}/${o.seq}/${sig.subarray(0, 8).toString("hex")}`, { key: new PublicKey(x.key), sig, o, portfolio: new PublicKey(x.portfolio) }); /* it is asked first: its price is there first */ tell(from, { t: "price", id: `${b58(o.seat)}/${o.seq}/${sig.subarray(0, 8).toString("hex")}`, ...words() }); } all(from, x); }; let open = 0;
  for (let i = 0; i < 12; i++) { const s = await seat(); await sleep(350); const n = seqOf(s); give([0, 2], make(s)); if ((await filled(s, n)) < 0) open++; await sleep(200); } check("SRV.frame-every-order-is-filled", open === 0, `${open} of 12 not, ${kept_} kept`);
  evil = () => {}; let honest = 0; for (let i = 0; i < 4; i++) { const s = await seat(); await sleep(350); const n = seqOf(s); give([0, 2], make(s)); await filled(s, n); if (landed.at(-1)!.first === b58(keys[0])) honest++; await sleep(200); } check("SRV.frame-the-honest-leader-still-leads", honest === 4 && kept_ > 5, `${honest} of 4, ${kept_} kept`);
});
await run("two-left", async () => { // the third server hangs: a price that is off is better than no fill, and nobody waits for long
  await anew(); const s = await seat(); await sleep(500); evil = leads(worse(300n)); kids[1].kill("SIGSTOP"); try { const n = seqOf(s); give([0], make(s)); const ms = await filled(s, n); check("SRV.two-left-still-fill", ms >= 0 && ms < 1500, `${ms} ms`); } finally { kids[1].kill("SIGCONT"); } evil = () => {}; await sleep(3000);
  { const t = await seat(); await sleep(800); const n = seqOf(t), m = make(t); give([0, 2], m); check("SRV.two-left-it-comes-back", (await filled(t, n)) >= 0, why(m.id)); }
});
await run("refused", async () => { // twenty openings that the chain refuses: no ban, a close goes on, and so does an opening after some seconds
  const s = await seat(); await sleep(500); let n = seqOf(s); give([0, 2], make(s)); check("SRV.refused-has-a-position", (await filled(s, n)) >= 0); await sleep(500); let failed = 0;
  for (let i = 0; i < 22; i++) { const m = make(s, { qty: 400_000n * U + BigInt(i), worst: 105n * U }); give([0, 2], m); for (const t = now(); now() - t < 3000 && !said.some((y) => y.x.job === m.id && /^(no|failed)$/.test(y.x.t)); ) await sleep(10); if (said.some((y) => y.x.job === m.id && y.x.t === "failed")) failed++; else if (said.some((y) => y.x.job === m.id && /one try every/.test(y.x.why ?? ""))) break; await sleep(60); }
  check("SRV.refused-by-the-chain-twenty-times", failed >= 19 && failed <= 21, `${failed}`); await sleep(10_200); n = seqOf(s); const c = make(s, CLOSE); give([0, 2], c); check("SRV.refused-a-close-goes-on", (await filled(s, n)) >= 0, why(c.id)); await sleep(500); n = seqOf(s); const m = make(s); give([0, 2], m); check("SRV.refused-an-opening-too", (await filled(s, n)) >= 0, why(m.id));
});
await run("turning", async () => { // (model-02) the price is 3 % away from the mark: an order that turns the position is refused here and not by the chain; what only closes goes through
  const s = await seat(); await sleep(500); let n = seqOf(s); give([0, 2], make(s, { buys: false })); check("SRV.turning-has-a-position", (await filled(s, n)) >= 0); await sleep(500); const was = px; px = 103n * U; await sleep(600);
  n = seqOf(s); const m = make(s, { qty: 5n * U, worst: 110n * U }); give([0, 2], m); await sleep(1200); check("SRV.turning-is-refused-here", seqOf(s) === n && said.filter((y) => y.x.job === m.id).every((y) => y.x.t === "no" && y.x.code === "far") && said.some((y) => y.x.job === m.id), why(m.id)); const c = make(s, { reduceOnly: true, qty: ord.ALL, worst: 110n * U }); give([0, 2], c); check("SRV.turning-a-close-goes", (await filled(s, n)) >= 0, why(c.id)); px = was; await sleep(600);
});
console.log(`a whole fill in the hacked hand: ${figures.join(", ")}`); if (process.env.LOG) console.log(logs()); finish("orders-servers");
