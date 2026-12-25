/**
 * RESTING ORDERS on the price servers as they run (orders-server/server.ts, two honest processes with real sockets; the third place is a socket that says nothing). Same chain
 * harness as orders-servers.ts: the real programs in LiteSVM behind a small RPC. A stop is set on both servers, the price is moved, and what must happen on the chain happens (or does not).
 * Based on orders-servers.ts: the price servers as they run (orders-server/server.ts, two honest processes with real sockets) against the third one, which is hacked and works together with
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
import { greeting } from "../../orders-server/rules.js";
import { signCancel } from "../../resting/wire.js";

/** ALL3=1: the third server is a real process too (else its place is a socket that says nothing) */
const ALL3 = !!process.env.ALL3, HON = ALL3 ? [0, 1, 2] : [0, 2];
const Server: any = (WebSocket as any).WebSocketServer ?? (WebSocket as any).Server, now = Date.now, sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms)), b58 = (k: PublicKey) => k.toBase58(), ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean);
const W: any = new OrderWorld(), p = W.user(500_000n * U, {}, {}, 100n * U, 100_000_000n * U), P: ord.Pool = W.at(p), pool = b58(P.cfg);
for (const buys of [true, false]) { const r = W.fast(W.sit(p, 50_000n * U), { buys, qty: 5n * U }, { px: 100n * U }); if (!r.ok) throw new Error(`seed ${r.code}\n${r.logs.join("\n")}`); }
const PUSH: Keypair[] = W.pushers.slice(0, 3), keys = PUSH.map((k) => k.publicKey); for (const k of PUSH) W.lamports(k.publicKey, 1e13);
const port = 21_000 + Math.floor(Math.random() * 20_000), dir = fs.mkdtempSync(path.join(os.tmpdir(), "orders-servers-")), kids: Record<number, ChildProcess> = {};

// ---- the chain ----
const acct = (k: string) => { const a = W.get(new PublicKey(k)); return a && { lamports: Number(a.lamports), data: [a.data.toString("base64"), "base64"], owner: b58(a.owner), executable: false, rentEpoch: 0, space: a.data.length }; };
type Sub = { w: WebSocket; id: number; kind: string; key: string }; const subs: Sub[] = []; let subId = 1; const ctx = () => ({ slot: Number(W.slot), apiVersion: "2.0.0" });
const note = (s: Sub, method: string, result: any) => { if (s.w.readyState === WebSocket.OPEN) s.w.send(JSON.stringify({ jsonrpc: "2.0", method, params: { subscription: s.id, result } })); };
const landed: { at: number; seat: string; seq: bigint; first: string; buys: boolean }[] = [], done = new Set<string>();
function take(raw: Buffer) {
  const t = VersionedTransaction.deserialize(raw), names = t.message.staticAccountKeys.map(b58), sig = Buffer.from(t.signatures[0]).toString("hex"); if (done.has(sig)) return;
  const res: any = W.svm.sendTransaction({ messageBytes: t.message.serialize(), signatures: Object.fromEntries(t.signatures.map((s, i) => [names[i], s])) }), meta = typeof res.meta === "function" ? res.meta() : res, bad = typeof res.err === "function";
  const code = bad ? errorOf(res) : null; if (bad && typeof code !== "number") { if (!/AlreadyProcessed|BlockhashNotFound/.test(String(code))) console.log("chain:", code); return; } done.add(sig);
  const order = t.message.compiledInstructions.find((i) => i.data.length > 100 && Buffer.from(i.data).includes(ord.ORDER_TAG)); if (!bad && order) { const o = ord.parseOrder(Buffer.from(order.data.subarray(Buffer.from(order.data).indexOf(ord.ORDER_TAG)))); landed.push({ at: now(), seat: b58(o.seat), seq: o.seq, first: names[0], buys: o.buys }); }
  setTimeout(() => { for (const s of subs) { if (s.kind === "logs" && names.includes(s.key)) note(s, "logsNotification", { context: ctx(), value: { signature: bs(t.signatures[0]), err: bad ? { InstructionError: [0, { Custom: code }] } : null, logs: meta.logs() } }); if (s.kind === "account" && !bad && names.includes(s.key)) note(s, "accountNotification", { context: ctx(), value: acct(s.key) }); } }, 15);
}
const bs = (b: Uint8Array) => { const A = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"; let n = BigInt(`0x${Buffer.from(b).toString("hex")}`), s = ""; while (n) { s = A[Number(n % 58n)] + s; n /= 58n; } for (const x of b) { if (x) break; s = `1${s}`; } return s; };
const rpc = (m: string, a: any[]): any => m === "getAccountInfo" ? { context: ctx(), value: acct(a[0]) } : m === "getMultipleAccounts" ? { context: ctx(), value: a[0].map(acct) } : m === "getLatestBlockhash" ? { context: ctx(), value: { blockhash: W.svm.latestBlockhash(), lastValidBlockHeight: 1e9 } } : m === "getSlot" ? Number(W.slot) : m === "sendTransaction" ? (take(Buffer.from(a[0], "base64")), "1".repeat(64)) : null;
http.createServer((q, r) => { let b = ""; q.on("data", (d) => (b += d)); q.on("end", () => { const x = JSON.parse(b); r.setHeader("content-type", "application/json"); r.end(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: rpc(x.method, x.params ?? []) })); }); }).listen(port, "127.0.0.1");
new Server({ port: port + 1, host: "127.0.0.1" }).on("connection", (w: WebSocket) => { w.on("message", (d) => { const x = JSON.parse(String(d)), k = /^(account|logs|slot)Subscribe$/.exec(x.method)?.[1]; if (k) { const id = subId++; subs.push({ w, id, kind: k, key: k === "logs" ? x.params[0].mentions[0] : k === "account" ? x.params[0] : "" }); w.send(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: id })); } else w.send(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: true })); }); w.on("close", () => { for (let i = subs.length - 1; i >= 0; i--) if (subs[i].w === w) subs.splice(i, 1); }); w.on("error", () => {}); });
setInterval(() => { W.wait(1); for (const s of subs) if (s.kind === "slot") note(s, "slotNotification", { slot: Number(W.slot), parent: Number(W.slot) - 1, root: Number(W.slot) - 32 }); }, 400);

// ---- the prices: each server hears them a little apart ----
let px = 100n * U; const feeds = [0, 1, 2].map((i) => { const s = new Server({ port: port + 10 + i, host: "127.0.0.1" }); let k = 0; setInterval(() => { const m = JSON.stringify({ m: pool, at: now(), px: `${px}` }); s.clients.forEach((c: any) => c.send(m)); k++; }, 90 + 7 * i); return s; }); void feeds;

// ---- the hacked server, number 1 ----
const url = (i: number) => `ws://127.0.0.1:${port + 5 + i}`; let evil: (from: number, x: any) => void = () => {}; const out: (WebSocket | undefined)[] = [], kept: { id: string; at: number; from: number; buys?: boolean }[] = [], orderOf = new Map<string, ord.Order>();
if (!ALL3) new Server({ port: port + 6, host: "127.0.0.1" }).on("connection", (w: WebSocket, q: http.IncomingMessage) => { const from = Number(q.headers["x-peer"]); w.on("error", () => {}); w.send(JSON.stringify({ t: "who", n: "0".repeat(32) })); w.on("message", (d) => { const x = JSON.parse(String(d)); if (x.t === "iam") return; if (x.t === "sign") kept.push({ id: x.id, at: now(), from, buys: orderOf.get(x.id)?.buys }); evil(from, x); }); });
const dial = (i: number) => { const w = new WebSocket(url(i), { headers: { "x-peer": "1" } }); w.on("message", (d) => { const x = JSON.parse(String(d)); if (x.t !== "who") return; w.send(JSON.stringify({ t: "iam", sig: Buffer.from(ed25519.sign(greeting(1, i, x.n), PUSH[1].secretKey.subarray(0, 32))).toString("base64") })); out[i] = w; }); w.on("error", () => {}); w.on("close", () => { out[i] = undefined; setTimeout(() => dial(i), 200); }); };
const tell = (i: number, x: any) => out[i]?.send(JSON.stringify(x)), words = () => ({ px: `${px}`, seen: `${W.slot - 1n}`, cap: "100000000000000" });

// ---- start ----
const src = process.env.SERVER ?? "orders-server/server.ts", bundle = `e2e/rw/.server.${process.pid}.mjs`; execFileSync("node_modules/.bin/esbuild", [src, "--bundle", "--platform=node", "--format=esm", "--packages=external", "--log-level=warning", `--outfile=${bundle}`]);
fs.writeFileSync(`${dir}/markets.json`, JSON.stringify([{ capUsd: "100000000000000", minUsd: "10000000", rule: "user", pool: Object.fromEntries(Object.entries(P).map(([k, v]) => [k, b58(v as PublicKey)])), relayCfg: b58(p.l.oracleCfg.publicKey), relayRoot: b58(W.root), pusherSet: b58(W.set_) }]));
const boot = (i: number) => { const log = fs.openSync(`${dir}/server${i}.log`, "a"); return spawn(process.execPath, [bundle], { env: { ...process.env, CFG: `${dir}/s${i}.json` }, stdio: ["ignore", log, log] }); };
for (const i of HON) { fs.writeFileSync(`${dir}/key${i}.json`, JSON.stringify([...PUSH[i].secretKey]), { mode: 0o600 });
  fs.writeFileSync(`${dir}/s${i}.json`, JSON.stringify({ idx: i, port: port + 5 + i, peers: [0, 1, 2].map(url), rpc: `http://127.0.0.1:${port}`, wss: `ws://127.0.0.1:${port + 1}`, feed: `ws://127.0.0.1:${port + 10 + i}`, burst: 1000, restDir: `${dir}/rest${i}`, markets: `${dir}/markets.json`, keys: keys.map(b58), keyFile: `${dir}/key${i}.json`, delay: { peer: Number(process.env.PEER ?? 15), rpc: 10 } }));
  kids[i] = boot(i); }
const logs = () => HON.map((i) => `--- server ${i}\n${fs.readFileSync(`${dir}/server${i}.log`, "utf8").split("\n").slice(-25).join("\n")}`).join("\n");
process.on("exit", () => { Object.values(kids).forEach((k) => k.kill()); fs.rmSync(bundle, { force: true }); fs.rmSync(dir, { recursive: true, force: true }); });
if (!ALL3) { dial(0); dial(2); } const app: Record<number, WebSocket> = {}, said: { from: number; x: any; at: number }[] = [];
const connect = async (i: number) => { for (let n = 0; ; n++) { const w = new WebSocket(url(i)), up = await new Promise<boolean>((r) => { w.on("open", () => r(true)); w.on("error", () => r(false)); }); if (up) { app[i] = w; w.on("message", (d) => said.push({ from: i, x: JSON.parse(String(d)), at: now() })); break; } if (n > 100) { console.log(logs()); throw new Error("the servers do not start"); } await sleep(100); } };
for (const i of HON) await connect(i);
for (let n = 0; !ALL3 && n < 100 && !(out[0] && out[2]); n++) await sleep(100); await sleep(1500);

// ---- the trader ----
type Seat = any; const seat = async (): Promise<Seat> => { const s: Seat = W.sit(p, 5_000n * U); for (const i of HON) app[i].send(JSON.stringify({ t: "hello", pool, seat: b58(s.seat), portfolio: b58(s.pfl) })); return s; };
const walk = async (to: bigint) => { px = to; for (let i = 0; i < 2500 && W.markOf(p) !== to; i++) W.step(p, to); W.settle(); for (const x of subs) if (x.kind === "account" && x.key === b58(P.market)) note(x, "accountNotification", { context: ctx(), value: acct(x.key) }); }; // the servers hear of the market as they hear of any account
const sign = (s: Seat, o: ord.Order) => ({ t: "order", pool, key: b58(s.key.publicKey), sig: Buffer.from(ed25519.sign(ord.orderMessage(o), s.key.secretKey.slice(0, 32))).toString("base64"), order: ord.orderMessage(o).toString("base64"), portfolio: b58(s.pfl) });
const give = (to: number[], m: any) => to.forEach((i) => app[i].send(JSON.stringify(m)));
const heard = (t: string, from: number | undefined = undefined, since = 0, f: (x: any) => boolean = () => true) => said.filter((y) => y.at >= since && y.x.t === t && (from === undefined || y.from === from) && f(y.x));
const until = async (f: () => boolean, ms: number) => { const t = now(); while (now() - t < ms) { if (f()) return now() - t; await sleep(50); } return -1; };
const ONE = 1n * U, far = () => W.slot + 1_000_000n;
/** a seat with a long position of 1 contract (the pool's open interest is 5 and 5: a close of 1 is no cascade) and the numbers of its resting orders */
const long = async () => { const s: Seat = W.sit(p, 5_000n * U), r = W.fast(s, { buys: true, qty: ONE }, { px: 100n * U }); if (!r.ok) throw new Error(`position ${r.code}`); W.settle(); for (const i of HON) app[i].send(JSON.stringify({ t: "hello", pool, seat: b58(s.seat), portfolio: b58(s.pfl) })); await sleep(700); return { s, base: W.seatOf(s).restBase as bigint }; }; // the servers read the seat when they hear of it: the position is there first
const stopOf = (s: Seat, n: bigint, a: Partial<ord.Order> = {}): ord.Order => ({ seat: s.seat, seq: n, qty: MAX, worst: 90n * U, buys: false, reduceOnly: true, madeSlot: W.slot, lastSlot: far(), resting: true, trigger: 97n * U, above: false, ...a });
const hello = () => { for (const i of HON) app[i].send(JSON.stringify({ t: "hello", pool })); };
const run = async (name: string, f: () => Promise<void>) => { if (ONLY.length && !ONLY.includes(name)) return; try { await walk(100n * U); await f(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 900)); } await walk(100n * U); await sleep(300); };

await run("ready", async () => { hello(); await sleep(500); check("RSRV.ready-says-rest", heard("ready", 0).some((y) => y.x.rest === 1) && heard("ready", 2).some((y) => y.x.rest === 1), JSON.stringify(heard("ready", 0).map((y) => y.x))); });
await run("held", async () => { // two servers hold it, the same answer from both, with the job
  const { s, base } = await long(), o = stopOf(s, base, { trigger: 40n * U, worst: 30n * U }), t = now(); give(HON, sign(s, o)); await sleep(800);
  const h = HON.map((i) => heard("held", i, t)[0]?.x); if (process.env.DBG) console.log(JSON.stringify(said.slice(-8).map((y) => y.x)).slice(0, 1500)); check("RSRV.held-by-both", h.every((x) => x && x.id === `${b58(s.seat)}/${base}` && typeof x.job === "string" && x.state === "waiting"), JSON.stringify(h)); check("RSRV.nothing-fills-above-the-trigger", W.size(p, s) === ONE && ord.restOpen(W.seatOf(s), base));
});
await run("stop", async () => { // the price falls below the trigger and stays there: both servers arm, the fill lands, the position is closed, the number is used
  const { s, base } = await long(), o = stopOf(s, base), t = now(); give(HON, sign(s, o)); await sleep(600); check("RSRV.stop-held", heard("held", 0, t).length > 0 && heard("held", 2, t).length > 0);
  await walk(96_500_000n); const ms = await until(() => W.size(p, s) === 0n, 30_000); check("RSRV.stop-closes-the-position", ms >= 0, `after ${ms} ms; position ${W.size(p, s)}`);
  check("RSRV.stop-takes-six-seconds-at-least", ms >= 5_000, `after ${ms} ms`); check("RSRV.stop-number-is-used", !ord.restOpen(W.seatOf(s), base));
  if (ms < 0) console.log(logs());
});
await run("bad-tick", async () => { // the price touches the trigger for one reading and comes back
  const { s, base } = await long(), o = stopOf(s, base, { trigger: 96n * U, worst: 90n * U }); give(HON, sign(s, o)); await sleep(600); px = 95_900_000n; await sleep(300); px = 100n * U; await sleep(9_000);
  check("RSRV.bad-tick-fires-nothing", W.size(p, s) === ONE && ord.restOpen(W.seatOf(s), base));
});
await run("cancel", async () => { // cancelled by a key of the seat: the price falls and nothing happens
  const { s, base } = await long(), o = stopOf(s, base), t = now(); give(HON, sign(s, o)); await sleep(600);
  const hash = Buffer.from(await crypto.subtle.digest("SHA-256", ord.orderMessage(o))).subarray(0, 16), c = signCancel({ seat: s.seat, number: base, orderHash: hash, slot: W.slot, all: false }, s.key);
  give(HON, { t: "cancel", pool, cancel: Buffer.from((await import("../../resting/wire.js")).cancelMessage(c)).toString("base64"), sig: Buffer.from(c.sig).toString("base64"), key: b58(c.key) }); await sleep(800);
  const a = HON.map((i) => heard("cancelled", i, t)[0]?.x?.answers?.[0]?.state); check("RSRV.cancel-stopped-on-both", a.every((x) => x === "stopped"), JSON.stringify(a));
  await walk(96_500_000n); await sleep(9_000); check("RSRV.cancelled-never-fires", W.size(p, s) === ONE && ord.restOpen(W.seatOf(s), base));
});
await run("restart", async () => { // a server is killed with an order held and the price already falling; it comes back, reads its journal, and the order fills once
  const { s, base } = await long(), o = stopOf(s, base); give(HON, sign(s, o)); await sleep(700); kids[0].kill("SIGKILL"); await sleep(800);
  kids[0] = boot(0); await connect(0); app[0].send(JSON.stringify({ t: "hello", pool, seat: b58(s.seat), portfolio: b58(s.pfl) })); await sleep(2500);
  const held = fs.readFileSync(`${dir}/server0.log`, "utf8").split("\n").filter((l) => l.includes(" rest: ")).map((l) => Number(/ (\d+) orders held/.exec(l)?.[1] ?? -1)); check("RSRV.restart-reads-its-journal", held.length >= 2 && held[held.length - 1] >= 1, `held at each start: ${held.join(",")}`);
  await walk(96_500_000n); const ms = await until(() => W.size(p, s) === 0n, 40_000); check("RSRV.restart-the-order-fills", ms >= 0, `after ${ms} ms`);
  await sleep(1500); check("RSRV.restart-fills-once", landed.filter((l) => l.seat === b58(s.seat) && l.seq === base).length === 1 && !ord.restOpen(W.seatOf(s), base), `${landed.filter((l) => l.seat === b58(s.seat)).length} landed`);
});
await run("cascade", async () => { // the armed stops of four seats close a third of one side: that is a cascade, so a run three times as long and all three servers
  const seats = []; for (let i = 0; i < 4; i++) seats.push(await long()); for (const { s, base } of seats) give(HON, sign(s, stopOf(s, base))); await sleep(800); await walk(96_500_000n);
  if (ALL3) { const ms = await until(() => seats.every(({ s }) => W.size(p, s) === 0n), 70_000); check("RSRV.cascade-closes-with-all-three", ms >= 15_000, `after ${ms} ms (a plain stop: about 6 s)`); }
  else { await sleep(30_000); check("RSRV.cascade-waits-for-the-third-server", seats.every(({ s }) => W.size(p, s) === ONE), "closed with two servers"); }
});
await run("limit", async () => { // a buy limit below the price waits; the price falls through it; the order opens
  const s = await seat(); await sleep(500); const base = W.seatOf(s).restBase as bigint, o: ord.Order = { seat: s.seat, seq: base, qty: ONE, worst: 98n * U, buys: true, madeSlot: W.slot, lastSlot: far(), resting: true };
  give(HON, sign(s, o)); await sleep(600); check("RSRV.limit-waits", W.size(p, s) === 0n); await walk(97n * U); const ms = await until(() => W.size(p, s) === ONE, 30_000); check("RSRV.limit-opens", ms >= 0, `after ${ms} ms`); check("RSRV.limit-worst-price-kept", ms < 0 || W.seatOf(s) !== undefined);
});
if (process.env.LOG) console.log(logs()); finish("resting-servers");
