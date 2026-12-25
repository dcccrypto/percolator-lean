/**
 * RESTING ORDERS under chaos (council round 1, 25 Dec; orchestrator steer std43fa6): real server processes on the LiteSVM chain with 100 held orders; servers killed and started again at random
 * (one at a time, then all three in turn), orders and a cancel set meanwhile; then the price moves. Must hold: every link comes back up and stays up, ordinary orders fill after each round,
 * the stop that must fire fires exactly once, the cancelled one never, the 100 far orders never. ALL3=1: three honest processes with the restarts. Without ALL3: server 1 is a socket that lies
 * (it says it is armed for every order, every half second): nothing may fire because of that. SEED (default 1225) makes the order of the kills the same on every run; N is the number of far orders.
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

let r = Number(process.env.SEED ?? 1225) >>> 0; const rnd = () => ((r = (Math.imul(r, 1664525) + 1013904223) >>> 0) / 2 ** 32), pick = <T,>(x: T[]) => x[Math.floor(rnd() * x.length)];
const peers = async () => Promise.all(HON.map(async (i) => { try { return ((await (await fetch(`http://127.0.0.1:${port + 5 + i}`)).json()) as any).peers; } catch { return -1; } }));
const linksUp = async (ms: number) => { const e = now() + ms; while (now() < e) { if ((await peers()).every((x: number) => x === HON.length - 1 || (!ALL3 && x >= 0))) return true; await sleep(100); } return false; };
const shot = async (name: string) => { const s = await seat(); await sleep(600); const o: ord.Order = { seat: s.seat, seq: W.seatOf(s).seq, qty: ONE, worst: 105n * U, buys: true, madeSlot: W.slot, lastSlot: W.slot + 40n }; give(HON, sign(s, o)); const ms = await until(() => W.size(p, s) === ONE, 15_000); console.log(`${name}: an ordinary order ${ms < 0 ? "DID NOT FILL" : `filled after ${ms} ms`}`); return ms; };
const hashOf = async (o: ord.Order) => Buffer.from(await crypto.subtle.digest("SHA-256", ord.orderMessage(o))).subarray(0, 16);
const cancelMsg = async (s: Seat, o: ord.Order) => { const c = signCancel({ seat: s.seat, number: o.seq, orderHash: await hashOf(o), slot: W.slot, all: false }, s.key); return { t: "cancel", pool, cancel: Buffer.from((await import("../../resting/wire.js")).cancelMessage(c)).toString("base64"), sig: Buffer.from(c.sig).toString("base64"), key: b58(c.key) }; };
const restart = async (i: number, how: "SIGKILL" | "SIGTERM" = "SIGKILL") => { kids[i].kill(how); await sleep(300 + Math.floor(rnd() * 900)); kids[i] = boot(i); await connect(i); app[i].send(JSON.stringify({ t: "hello", pool })); await sleep(1200 + Math.floor(rnd() * 1500)); };

await run("chaos", async () => {
  const N = Number(process.env.N ?? 100), seats: any[] = []; for (let i = 0; i < Math.ceil(N / 10); i++) seats.push(await long());
  const far: { s: Seat; o: ord.Order }[] = []; let n = 0; for (const { s, base } of seats) for (let k = 0; k < 10 && n < N; k++, n++) { const o = stopOf(s, base + BigInt(k), { trigger: BigInt(20 + k) * U, worst: 10n * U }); far.push({ s, o }); give(HON, sign(s, o)); await sleep(12); }
  const A = await long(), B = await long(), oA = stopOf(A.s, A.base), oB = stopOf(B.s, B.base); give(HON, sign(A.s, oA)); give(HON, sign(B.s, oB)); await sleep(1500);
  give(HON, await cancelMsg(B.s, oB)); await sleep(800);
  console.log(`${N} far orders, one stop that must fire, one that is cancelled; seed ${process.env.SEED ?? 1225}`);
  const nLanded = landed.length;
  if (!ALL3) { // one server that lies: it says it is armed for everything, over and over
    const ids = [...far.map((f) => `${b58(f.s.seat)}/${f.o.seq}`), `${b58(B.s.seat)}/${oB.seq}`]; const liar = setInterval(() => { for (const i of [0, 2]) for (const id of ids.slice(0, 40)) tell(i, { t: "rarmed", pool, id, from: 1 }); }, 500);
    await sleep(14_000); clearInterval(liar); check("CHAOS.liar-fires-nothing", W.size(p, A.s) === ONE && W.size(p, B.s) === ONE && far.every((f) => ord.restOpen(W.seatOf(f.s), f.o.seq)) && landed.length === nLanded, `landed ${landed.length}`);
  }
  if (ALL3) {
    const rounds = [pick(HON), pick(HON), pick(HON)], up: boolean[] = [], fills: number[] = [];
    for (const i of rounds) { await restart(i, rnd() < 0.7 ? "SIGKILL" : "SIGTERM"); up.push(await linksUp(20_000)); fills.push(await shot(`after restarting ${i}`)); }
    for (const i of [0, 1, 2].sort(() => rnd() - 0.5)) { await restart(i); } up.push(await linksUp(25_000)); fills.push(await shot("after restarting all three, one after the other"));
    check("CHAOS.links-come-back-up-every-time", up.every(Boolean), `${up}`); check("CHAOS.ordinary-orders-fill-every-time", fills.every((x) => x >= 0), `${fills}`);
    const held = HON.map((i) => Number(fs.readFileSync(`${dir}/server${i}.log`, "utf8").split("\n").filter((l) => l.includes(" rest: ")).map((l) => / (\d+) orders held/.exec(l)?.[1] ?? "-1").pop())); check("CHAOS.every-server-holds-all-orders-after-the-restarts", held.every((h) => h >= N), `held at the last start: ${held}`);
    const L = HON.map((i) => fs.readFileSync(`${dir}/server${i}.log`, "utf8")); check("CHAOS.no-message-too-big", L.every((l) => !/[Mm]ax payload|too big|1009/.test(l)));
  }
  const t0 = now(); await walk(96_500_000n); const ms = await until(() => W.size(p, A.s) === 0n, 60_000); check("CHAOS.the-stop-fires", ms >= 0, `after ${ms} ms`);
  await sleep(3000); check("CHAOS.it-fires-once", landed.filter((l) => l.seat === b58(A.s.seat) && l.seq === A.base).length === 1 && !ord.restOpen(W.seatOf(A.s), A.base), `${landed.filter((l) => l.seat === b58(A.s.seat)).length} landed`);
  check("CHAOS.the-cancelled-never-fires", W.size(p, B.s) === ONE && ord.restOpen(W.seatOf(B.s), B.base)); check("CHAOS.the-far-orders-never-fire", far.every((f) => ord.restOpen(W.seatOf(f.s), f.o.seq) && W.size(p, f.s) === ONE), `${far.filter((f) => !ord.restOpen(W.seatOf(f.s), f.o.seq)).length} used`);
  void t0;
});
if (process.env.LOG) console.log(logs()); finish("resting-chaos");
