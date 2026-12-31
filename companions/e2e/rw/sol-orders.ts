/**
 * From a price to a filled order, with nothing in between left out: SOL priced by the real robots (percolator-oracle-keeper, src/lean-sol-pusher.ts) and the real orders feeds (src/lean-sol-orders.ts), three real order servers
 * (orders-server/server.ts) and the certified programs in LiteSVM, at the pace that mainnet has now (215 ms a slot). KEEPER: a checkout of that repository with its packages. Three homes: each has its own robot, its own feed, its own
 * server, its own key and its own price services (played on this machine, a little apart, so that a copied price would show). Two nodes. Nothing leaves this machine.
 *
 * LIVE_MIN=2880 LIVE_OUT=file.jsonl: no test but a measurement of how late our price is (sol-lag.mjs reads the file). The same robots, feeds, programs and local chain, and the real public price services, which are only read: no key, so no Pyth, and Jupiter's open address.
 */
import fs from "node:fs";
import os from "node:os";
import http from "node:http";
import path from "node:path";
import { createHash } from "node:crypto";
import { execFileSync, spawn, type ChildProcess } from "node:child_process";
import WebSocket from "ws";
import bs58 from "bs58";
import { Keypair, PublicKey, VersionedTransaction } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U, errorOf } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as core from "../../core2/index.js";
import * as PF from "../../client/pushfeed.js";

const KEEPER = path.resolve(process.env.KEEPER ?? ""), SLOT_MS = Number(process.env.SLOT_MS ?? 215), GENESIS = "LocaLchain1111111111111111111111111111111111", LIVE = Number(process.env.LIVE_MIN ?? 0), ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean);
if (!fs.existsSync(`${KEEPER}/src/lean-sol-orders.ts`)) { console.log("FAIL sol-orders: KEEPER names no checkout of the robots"); process.exit(2); }
const Server: any = (WebSocket as any).WebSocketServer ?? (WebSocket as any).Server, now = Date.now, sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms)), b58 = (k: PublicKey) => k.toBase58(), three = [0, 1, 2], HOMES = ["aws", "railway", "david"];
const port = 21_000 + Math.floor(Math.random() * 20_000), dir = fs.mkdtempSync(path.join(os.tmpdir(), "sol-orders-")), kids: Record<string, ChildProcess> = {}, bundle = `e2e/rw/.sol-server.${process.pid}.mjs`;
process.on("exit", () => { Object.values(kids).forEach((k) => k.kill("SIGKILL")); fs.rmSync(bundle, { force: true }); if (!process.env.KEEP) fs.rmSync(dir, { recursive: true, force: true }); });
const listen = (at: number, f: (body: string, url: string) => unknown, ms = 0) => new Promise<void>((up) => { http.createServer((q, r) => { let b = ""; q.on("data", (d) => (b += d)); q.on("end", async () => { const x = await f(b, q.url ?? ""); setTimeout(() => { if (x === undefined) { r.statusCode = 503; r.end("busy"); } else { r.setHeader("content-type", "application/json"); r.end(JSON.stringify(x)); } }, ms); }); }).listen(at, "127.0.0.1", () => up()); });

// ---- the settings: the robots' example file, for this chain. The feed carries the hash that the robot's own tool says ----
const policy = JSON.parse(fs.readFileSync(`${KEEPER}/src/lean/solprice/example/settings.json`, "utf8")).policy;
/** the certified programs with a set and a feed as mainnet will have them (keeper#660): bandBps and confCapBps 100, one SOL in 1e-6 USD */
class SolWorld extends (OrderWorld as any) {
  newSet(keys: Keypair[]) { const s = (this as any).fresh((this as any).pf, PF.SET_SIZE); (this as any).must(PF.initSet((this as any).pf, { set: s.publicKey, admin: (this as any).pfAdmin.publicKey, params: { ...PF.DEFAULT_PARAMS, bandBps: 100n, confCapBps: 100n }, keys: keys.map((k) => k.publicKey) }), [s, (this as any).pfAdmin]); return s.publicKey; }
  newFeed(capUsd: bigint, set = (this as any).set_) { const f = (this as any).fresh((this as any).pf, PF.FEED_SIZE); (this as any).must(PF.initFeed((this as any).pf, { feed: f.publicKey, set, admin: (this as any).pfAdmin.publicKey, unitExp: -6, policyHash: (this as any).policy, capUsd }), [f, (this as any).pfAdmin]); return f.publicKey; }
}
const W: any = new SolWorld(), hashes = new Set<string>(), hash_ = W.svm.latestBlockhash.bind(W.svm); W.svm.withBlockhashCheck(false); W.svm.latestBlockhash = () => { const h = hash_(); hashes.add(h); return h; };
/** s: how far the chain's clock is behind this machine's */ let behind = 0; const chainTime = () => BigInt(Math.floor(now() / 1000) - behind), real = (slots: bigint) => W.clock(W.slot + slots, chainTime()); real(0n);
const want = Object.fromEntries(["rw-elfs", "rw-core-elfs"].flatMap((f) => fs.readFileSync(`ci/${f}.sha256`, "utf8").trim().split("\n").map((l) => l.split(/\s+/).reverse() as [string, string])));
for (const f of ["percolator.so", "risk_controller.so", "feed_relay.so", "push_feed.so", "launcher.so", "insurance_module.so"]) check(`SOL.certified-${f}`, W.hashes[f] === want[f], `${W.hashes[f]} against ${want[f]}`);
const PUSH: Keypair[] = W.pushers.slice(0, 3), keys = PUSH.map((k) => k.publicKey), put = (name: string, v: unknown) => { const f = path.join(dir, name); fs.mkdirSync(path.dirname(f), { recursive: true, mode: 0o700 }); fs.writeFileSync(f, typeof v === "string" ? v : JSON.stringify(v, null, 1), { mode: 0o600 }); return f; };
const settings = (feed: string) => ({ v: 1, cluster: "local", genesisHash: GENESIS, program: b58(W.pf), set: b58(W.set_), feed, policy, tickMs: 2_000, robots: three.map((i) => ({ name: `robot-${i + 1}`, key: b58(keys[i]), home: HOMES[i] })), lowBalanceSol: 0.2, fee: { units: 60_000, microLamports: 0, mostMicroLamports: 0 } });
const said_ = execFileSync(process.execPath, ["--import", "tsx/esm", "src/lean-sol-pusher.ts", "--check", put("first.json", settings(b58(Keypair.generate().publicKey)))], { cwd: KEEPER, encoding: "utf8" }); W.policy = Buffer.from(/policyHash=([0-9a-f]{64})/.exec(said_)![1], "hex");
const p = W.user(100_000n * U, {}, { spreadBps: 100n }, 60n * U, 1_000_000n * U), P: ord.Pool = W.at(p), pool = b58(P.cfg), market = p.l.market.publicKey as PublicKey, file = put("settings.json", settings(b58(p.src.key)));
for (const buys of [true, false]) { const r = W.fast(W.sit(p, 20_000n * U), { buys, qty: 5n * U }, { px: 60n * U }); if (!r.ok) throw new Error(`seed ${r.code}\n${r.logs.join("\n")}`); }

// ---- the chain, behind two nodes ----
/** a measurement: the slot that two public nodes name (the feeds date the pools' and Jupiter's blocks by them) */ const mainnetSlot: (number | undefined)[] = [undefined, undefined], up = [true, true], subs: { w: WebSocket; id: number; kind: string; key: string; node: number }[] = [], fate = new Map<string, { slot: number; err: any }>(), done = new Set<string>(); let subId = 1;
const acct = (k: string, cut?: number) => { if (k === "SysvarC1ock11111111111111111111111111111111") { const b = Buffer.alloc(40); b.writeBigInt64LE(chainTime(), 32); return { lamports: 1, data: [b.toString("base64"), "base64"], owner: "Sysvar1111111111111111111111111111111111111", executable: false, rentEpoch: 0, space: 40 }; } const a = W.get(new PublicKey(k)); return a && { lamports: Number(a.lamports), data: [(cut ? a.data.subarray(0, cut) : a.data).toString("base64"), "base64"], owner: b58(a.owner), executable: false, rentEpoch: 0, space: a.data.length }; }, ctx = () => ({ slot: Number(W.slot), apiVersion: "2.0.0" });
const note = (s: (typeof subs)[number], method: string, result: any) => { if (up[s.node] && s.w.readyState === WebSocket.OPEN) s.w.send(JSON.stringify({ jsonrpc: "2.0", method, params: { subscription: s.id, result } })); }, news = (kind: string, ks: string[], f: (k: string) => any) => { for (const s of subs) if (s.kind === kind && ks.includes(s.key)) note(s, `${kind}Notification`, { context: ctx(), value: f(s.key) }); };
/** ms a slot takes now */ let pace = SLOT_MS, /** the next so many fills find the relay halted when they land: the program refuses them (1034), and nobody could know */ spoil = 0;
const fills: { seat: string; seq: bigint; px: bigint; qty: bigint; prices: bigint[]; by: string; at: number; opens: boolean; /** slots: the robots' price on the chain is then so old */ old: number }[] = [], posts: { by: string; px: number; ok: boolean }[] = [], refused: number[] = [];
function take(raw: Buffer) {
  const t = VersionedTransaction.deserialize(raw), names = t.message.staticAccountKeys.map(b58), sig = bs58.encode(t.signatures[0]); if (!hashes.has(t.message.recentBlockhash) || done.has(sig)) return; done.add(sig);
  const relay = p.l.oracleCfg.publicKey, spoilt = spoil > 0 && t.message.compiledInstructions.some((i) => i.data.length > 100 && Buffer.from(i.data).includes(ord.ORDER_TAG)); if (spoilt) { spoil--; W.patch(relay, (b: Buffer) => { b[7] = 1; }); }
  const res: any = W.svm.sendTransaction({ messageBytes: t.message.serialize(), signatures: Object.fromEntries(t.signatures.map((s, i) => [names[i], s])) }), meta = typeof res.meta === "function" ? res.meta() : res, bad = typeof res.err === "function", code = bad ? errorOf(res) : null, err = bad ? { InstructionError: [0, { Custom: typeof code === "number" ? code : 0 }] } : null; fate.set(sig, { slot: Number(W.slot), err }); if (spoilt) W.patch(relay, (b: Buffer) => { b[7] = 0; });
  const last = t.message.compiledInstructions.at(-1)!, prog = names[last.programIdIndex], d = Buffer.from(last.data); if (prog === b58(W.pf)) posts.push({ by: names[0], px: Number(d.readBigUInt64LE(40)) / 1e6, ok: !bad });
  const o = t.message.compiledInstructions.find((i) => i.data.length > 100 && Buffer.from(i.data).includes(ord.ORDER_TAG)); if (o) { const x = ord.parseOrder(Buffer.from(o.data.subarray(Buffer.from(o.data).indexOf(ord.ORDER_TAG)))), e = ord.fillEvent(meta.logs()); if (bad) refused.push(code as number); else fills.push({ seat: b58(x.seat), seq: x.seq, px: e?.px ?? 0n, qty: e?.qty ?? 0n, prices: [], by: names[0], at: now(), opens: !x.reduceOnly, old: Number(W.slot - chain().publishSlot) }); }
  setTimeout(() => news("logs", names, () => ({ signature: sig, err, logs: meta.logs() })), 15); if (!bad) setTimeout(() => news("account", names, (k) => acct(k)), 15);
}
const rpc = (m: string, a: any[]): any => {
  switch (m) {
    case "getGenesisHash": return GENESIS; case "getSlot": return Number(W.slot); case "getBalance": return { context: ctx(), value: acct(a[0])?.lamports ?? 0 }; case "getTransaction": return null;
    case "getAccountInfo": return { context: ctx(), value: acct(a[0], a[1]?.dataSlice?.length) };
    case "getMultipleAccounts": return { context: ctx(), value: a[0].map((k: string) => acct(k)) };
    case "getSignatureStatuses": return { context: ctx(), value: a[0].map((k: string) => { const f = fate.get(k); return f ? { ...f, confirmations: 1, status: f.err ? { Err: f.err } : { Ok: null }, confirmationStatus: "confirmed" } : null; }) };
    case "getLatestBlockhash": return { context: ctx(), value: { blockhash: W.svm.latestBlockhash(), lastValidBlockHeight: Number(W.slot) + 150 } };
    case "sendTransaction": { const raw = Buffer.from(a[0], "base64"); setTimeout(() => take(raw), 2 * pace); /* it lands two slots later */ return bs58.encode(VersionedTransaction.deserialize(raw).signatures[0]); }
    case "getProgramAccounts": return []; // the server's list of seats (#142): with none it goes on as without a list
    default: throw new Error(`no ${m}`);
  }
};
for (const n of [0, 1]) {
  await listen(port + 2 * n, (b, path_) => { if (!up[n] || (path_ === "/slots" && LIVE && b.includes('"getSlot"') && !mainnetSlot[n])) return; const one = (x: any) => ({ jsonrpc: "2.0", id: x.id, result: path_ === "/slots" && LIVE && x.method === "getSlot" ? mainnetSlot[n] : rpc(x.method, x.params ?? []) }), j = JSON.parse(b); return Array.isArray(j) ? j.map(one) : one(j); }, 20);
  new Server({ port: port + 2 * n + 1, host: "127.0.0.1" }).on("connection", (w: WebSocket) => { if (!up[n]) return w.terminate(); w.on("error", () => {}); w.on("message", (d) => { const x = JSON.parse(String(d)), k = /^(account|logs|slot)Subscribe$/.exec(x.method)?.[1]; if (k) { const id = subId++; subs.push({ w, id, node: n, kind: k, key: k === "logs" ? x.params[0].mentions[0] : k === "account" ? x.params[0] : "" }); w.send(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: id })); } else w.send(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: true })); }); w.on("close", () => { for (let i = subs.length - 1; i >= 0; i--) if (subs[i].w === w) subs.splice(i, 1); }); });
}
const down = (n: number) => { up[n] = false; subs.filter((s) => s.node === n).forEach((s) => s.w.terminate()); };
/** slots go by the clock, however busy this machine is; somebody cranks once a second */
let first = { slot: W.slot as bigint, at: now() }; const setPace = (ms: number) => { first = { slot: W.slot, at: now() }; pace = ms; }; let cranked = now(); setInterval(() => {
  const s = first.slot + BigInt(Math.floor((now() - first.at) / pace)); if (s <= W.slot) return; real(s - W.slot); for (const x of subs) if (x.kind === "slot") note(x, "slotNotification", { slot: Number(s), parent: Number(s) - 1, root: Number(s) - 32 });
  if (!LIVE && now() - cranked >= 1_000) { cranked = now(); W.send(W.crankIx(W.relayOf(p.l))); news("account", [b58(market)], (k) => acct(k)); }
}, 40);

// ---- the price services: each home asks its own ----
type Id = "pools" | "jupiter" | "pyth" | "coinbase" | "kraken" | "bitstamp"; const IDS: Id[] = ["pools", "jupiter", "pyth", "coinbase", "kraken", "bitstamp"], /** what each home's services say; undefined: away */ says: Record<Id, number | undefined>[] = three.map(() => Object.fromEntries(IDS.map((k) => [k, 60])) as any), HOME_PX = [1, 1.0005, 1.001];
const all = (px: number, ids = IDS) => three.forEach((h) => ids.forEach((id) => { says[h][id] = px * HOME_PX[h]; })), away = (id: Id) => three.forEach((h) => { says[h][id] = undefined; }); all(60);
const fix = JSON.parse(fs.readFileSync(`${KEEPER}/src/lean/solprice/__fixtures__/pools-1230.json`, "utf8")).accounts as Record<string, [string, string]>, legs: { dex: string; pool: string }[] = policy.pools, SOL = "So11111111111111111111111111111111111111112", PYTH = "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d";
const poolAcct = (k: string, px: number) => { const x = fix[k]; if (!x) return null; const d = Buffer.from(x[1], "base64"), leg = legs.find((l) => l.pool === k), root = BigInt(Math.round(Math.sqrt(px / 1_000) * 2 ** 40)) << 24n; if (!leg) d.writeBigInt64LE(chainTime() - 1n, 32); else { const o = leg.dex === "orca-whirlpool" ? 65 : 253; d.writeBigUInt64LE(root & 0xffffffffffffffffn, o); d.writeBigUInt64LE(root >> 64n, o + 8); } return { owner: x[0], data: [d.toString("base64"), "base64"] }; };
/** Jupiter's block is as late as it was on 30 Dec 2026: 1 to 27 slots, and it moves in jumps */ let block = Number(W.slot); const jump = () => { block = Number(W.slot) - 1; setTimeout(jump, 1_500 + Math.random() * 3_000); }; jump();
const word = (id: Id, px: number, body: string): unknown => { const s = Math.floor(now() / 1000), bid = String(px * 0.9999), ask = String(px * 1.0001);
  switch (id) {
    case "pools": { const q = JSON.parse(body); return { jsonrpc: "2.0", id: q.id, result: { context: { slot: Number(W.slot) - 2 }, value: q.params[0].map((k: string) => poolAcct(k, px)) } }; }
    case "jupiter": return { [SOL]: { usdPrice: px, blockId: block, decimals: 9 } }; case "pyth": return { parsed: [{ id: PYTH, price: { price: String(Math.round(px * 1e8)), conf: "3000000", expo: -8, publish_time: s - 1 } }] };
    case "coinbase": return { bids: [[bid, "1", 1]], asks: [[ask, "1", 1]], auction_mode: false, time: new Date().toISOString() }; case "kraken": return { error: [], result: { SOLUSD: { asks: [[ask, "1", s]], bids: [[bid, "1", s - 4]] } } }; case "bitstamp": return { bid, ask, timestamp: String(s) };
  } };
const outside = (h: number, id: Id) => port + 100 + 10 * h + IDS.indexOf(id);
/** a measurement: the real services, read only. The three homes share this machine's address, so one answer serves all who ask within `ms`; that makes the price up to so much later than it will be, never earlier */
const NODES = ["https://solana-rpc.publicnode.com", "https://api.mainnet-beta.solana.com"], REAL: Record<Id, { host: string; ms: number } | undefined> = { pools: { host: NODES[0], ms: 800 }, jupiter: { host: "https://lite-api.jup.ag", ms: 1_800 }, pyth: undefined, coinbase: { host: "https://api.exchange.coinbase.com", ms: 800 }, kraken: { host: "https://api.kraken.com", ms: 1_600 }, bitstamp: { host: "https://www.bitstamp.net", ms: 800 } };
const shared = new Map<string, { t: number; got: Promise<any> }>(), ask = async (u: string, body?: string) => { const r = await fetch(u, { signal: AbortSignal.timeout(2_000), ...(body ? { method: "POST", body, headers: { "content-type": "application/json" } } : {}) }); if (!r.ok) throw new Error(`${r.status}`); return r.json(); };
const passOn = async (id: Id, path_: string, body: string) => { const to = REAL[id]; if (!to) return undefined; let x = shared.get(id); if (!x || now() - x.t > to.ms) { shared.set(id, (x = { t: now(), got: id === "pools" ? ask(to.host, body) : ask(to.host + path_) })); x.got.catch(() => {}); } try { return await x.got; } catch { return undefined; } };
for (const h of three) for (const id of IDS) await listen(outside(h, id), (b, u) => { if (LIVE) return passOn(id, u, b); const px = says[h][id]; return px === undefined ? undefined : word(id, px, b); }, LIVE ? 0 : 60);

// ---- the three homes ----
execFileSync("node_modules/.bin/esbuild", [process.env.SERVER ?? "orders-server/server.ts", "--bundle", "--platform=node", "--format=esm", "--packages=external", "--log-level=warning", `--outfile=${bundle}`]);
const day = (d: number) => new Date(now() + d * 86_400_000).toISOString().slice(0, 10), approval = put("approval.json", { v: 1, approves: "percolator SOL price robot", cluster: "local", settingsSha256: createHash("sha256").update(fs.readFileSync(file)).digest("hex"), robots: keys.map(b58), mode: "live", licensed: [], by: "Test", words: "yes", date: day(-1), until: day(30) });
const node = (n: number) => ({ url: `http://127.0.0.1:${port + 2 * n}/` }), url = (i: number) => `ws://127.0.0.1:${port + 20 + i}`, feedAt = (h: number) => `http://127.0.0.1:${port + 30 + h}`;
three.forEach((h) => {
  const asks = { v: 1, robot: `robot-${h + 1}`, home: HOMES[h], rpc: [node(h % 2), node(1 - (h % 2))], poolsNode: { url: `http://127.0.0.1:${outside(h, "pools")}/` }, hosts: Object.fromEntries(IDS.slice(1).map((id) => [id, `http://127.0.0.1:${outside(h, id)}`])) }; put(`${HOMES[h]}/key.json`, [...PUSH[h].secretKey]); put(`${HOMES[h]}/home.json`, { ...asks, keyFile: "key.json", healthFile: "health.json" });
  put(`${HOMES[h]}/orders.json`, { ...asks, ...(LIVE ? { slotNodes: asks.rpc.map((x) => ({ url: `${x.url}slots` })) } : {}), port: port + 30 + h, marketsFile: "markets.json", minUsd: 5, pool: { controller: b58(W.rc), cfg: pool, relay: b58(W.relay), relayCfg: b58(p.l.oracleCfg.publicKey) } });
  // the server of a home has one node of its own: home 1 the second, the others the first
  put(`${HOMES[h]}/server.json`, { idx: h, port: port + 20 + h, peers: three.map(url), rpc: `http://127.0.0.1:${port + 2 * (h === 0 ? 0 : 1)}`, wss: `ws://127.0.0.1:${port + 2 * (h === 0 ? 0 : 1) + 1}`, feed: feedAt(h), burst: 1000, openFloorSol: 0.05, refusedADay: Number(process.env.REFUSED_A_DAY ?? 40) /* (40 is 4 at once: any four refusals of a run close the market for openings) */, markets: path.join(dir, HOMES[h], "markets.json"), keys: keys.map(b58), keyFile: path.join(dir, HOMES[h], "key.json"), delay: { peer: 15 } });
});
const run_ = (name: string, args: string[], cwd: string, env: Record<string, string>) => { const log = fs.openSync(path.join(dir, `${name}.log`), "a"); kids[name] = spawn(process.execPath, args, { cwd, env: { PATH: process.env.PATH ?? "", ...env }, stdio: ["ignore", log, log] }); fs.closeSync(log); };
const start = { robot: (h: number) => run_(`robot${h}`, ["--import", "tsx/esm", "src/lean-sol-pusher.ts", "--settings", file, "--approval", approval, "--home", path.join(dir, HOMES[h], "home.json"), "--live"], KEEPER, {}), feed: (h: number) => run_(`feed${h}`, ["--import", "tsx/esm", "src/lean-sol-orders.ts", "--settings", file, "--home", path.join(dir, HOMES[h], "orders.json")], KEEPER, {}), server: (h: number) => run_(`server${h}`, [bundle], process.cwd(), { CFG: path.join(dir, HOMES[h], "server.json") }) };
const stop = (name: string) => new Promise<void>((ok) => { const k = kids[name]; if (k.exitCode !== null || k.signalCode) return ok(); k.once("exit", () => ok()); k.kill("SIGKILL"); });
const logs = () => Object.keys(kids).map((n) => `--- ${n}\n${fs.readFileSync(path.join(dir, `${n}.log`), "utf8").split("\n").slice(-12).join("\n")}`).join("\n"), until = async (f: () => boolean | Promise<boolean>, ms: number) => { for (const t = now(); now() - t < ms; await sleep(50)) if (await f()) return true; return false; };

// ---- a trader ----
const app: Record<number, WebSocket | undefined> = {}, heard: { x: any; from: number; at: number }[] = [], call = (i: number) => new Promise<boolean>((ok) => { const w = new WebSocket(url(i)); w.on("open", () => { app[i] = w; ok(true); }); w.on("error", () => ok(false)); w.on("close", () => { if (app[i] === w) app[i] = undefined; }); w.on("message", (d) => heard.push({ from: i, x: JSON.parse(String(d)), at: now() })); });
type Seat = any; const sit = async (): Promise<Seat> => { const s = W.sit(p, 1_000n * U); three.forEach((i) => app[i]?.send(JSON.stringify({ t: "hello", pool, seat: b58(s.seat) }))); await sleep(400); return s; }, size = (s: Seat): bigint => W.size(p, s);
const times: { what: string; ms: number; age: number; land: number }[] = [];
const dead = (h: { x: any }) => h.x.t === "no" || h.x.t === "failed";
/** what the test itself did on the chain: the nodes tell of it, as they would */ const tell = () => news("account", [...new Set(subs.map((s) => s.key))], (k) => acct(k));
/** one order to every server that is there: what became of it, and how old the leader's price was when it was signed */
async function send(s: Seat, what: string, a: Partial<ord.Order> = {}) {
  const buys = a.buys ?? true, o: ord.Order = { seat: s.seat, seq: W.seatOf(s).seq, qty: 2n * U, worst: buys ? 100n * U : 30n * U, buys, madeSlot: W.slot - 1n, lastSlot: W.slot + 40n, ...a }, ix = ord.signOrderIx(s.key, o), sig = Buffer.from(ix.data.subarray(48, 112)), id = `${b58(s.seat)}/${o.seq}/${sig.subarray(0, 8).toString("hex")}`, at = now(), from = heard.length;
  three.forEach((i) => app[i]?.send(JSON.stringify({ t: "order", pool, key: b58(s.key.publicKey), sig: sig.toString("base64"), order: ord.orderMessage(o).toString("base64"), portfolio: b58(s.pfl) })));
  const mine = () => heard.slice(from).filter((h) => h.x.id === id || h.x.job === id), landed = () => fills.find((f) => f.seat === b58(s.seat) && f.seq === o.seq); await until(() => !!landed() || new Set(mine().filter(dead).map((h) => h.from)).size === three.filter((i) => app[i]).length, 14_000);
  const f = landed(); if (f) await until(() => mine().some((h) => h.x.t === "sent" && h.x.steps), 1_000); const st = mine().find((h) => h.x.t === "sent" && h.x.steps)?.x.steps, ms = f ? now() - at : -1, /* the second signer sends too, and right after it has signed */ age = st ? (st.signed ?? st.sent) - st.made : -1, land = f && st ? f.at - st.made : -1; if (f) times.push({ what, ms, age, land }); await sleep(300); // (the news of it reach the servers)
  return { f, ms, age, /** ms from when its price was made until it landed */ land, /** its price is from after it came */ after: !!st && st.made > st.arrived - 1, no: [...new Set(mine().filter(dead).map((h) => (h.x.t === "no" ? `${h.x.code}: ${h.x.why}` : `the program refused it: ${h.x.error}`)))] };
}
/** opens and closes; the price of each is SOL's own in 1e-6 USD, with the pool's spread and crowd fee on an opening */
async function both(name: string, px: number, one?: { s: Seat }) {
  const s = await sit(), a = await send(s, `${name}, open`), lo = BigInt(Math.floor(px * 1e6)), ok = (f: any, least: number, most: number) => !!f && Number(f.px) >= px * 1e6 * least && Number(f.px) <= px * 1e6 * most; check(`SOL.${name}-opens`, ok(a.f, 1.009, 1.026) && size(s) > 0n, `filled at ${a.f?.px}, SOL is ${lo}; ${a.ms} ms; ${a.no.join("; ")}`);
  check(`SOL.${name}-price-is-young`, !a.f || (a.after && a.age >= 0 && a.age <= 4_000), `made ${a.age} ms before it was signed, after the order: ${a.after}`); check(`SOL.${name}-lands-in-time`, !a.f || (a.land >= 0 && a.land <= 4_900), `${a.land} ms after its price was made`); if (one) one.s = s;
  const c = await send(s, `${name}, close`, { buys: false, reduceOnly: true, qty: ord.ALL }); check(`SOL.${name}-closes`, ok(c.f, 0.985, 1.003) && size(s) === 0n, `filled at ${c.f?.px}; ${c.ms} ms; ${c.no.join("; ")}`); return { a, c, s };
}
const scene = async (name: string, f: () => Promise<void>) => { if (ONLY.length && !ONLY.includes(name)) return; const n = refused.length; try { if (name !== "all") { all(60.3); if (!(await until(async () => (await Promise.all(three.map(feedPx))).every((x) => near(x, 60.3, 20)) && (await Promise.all(three.map(feedCap))).every((x) => Number(x) > 0), 30_000))) throw new Error("the feeds do not follow"); } await f(); } catch (e: any) { check(`SOL.${name}.crash`, false, String(e?.stack ?? e).slice(0, 900)); } if (refused.length > n) console.log(`note ${name}: the program refused ${refused.slice(n).join()}`); };
const feedCap = async (h: number): Promise<string | undefined> => { try { return ((await (await fetch(feedAt(h), { signal: AbortSignal.timeout(1_000) })).json()) as any).capUsd; } catch { return undefined; } };
const feedPx = async (h: number): Promise<number | undefined> => { try { const x: any = await (await fetch(feedAt(h), { signal: AbortSignal.timeout(1_000) })).json(); return x.order && x.order.ageMs < 6_000 ? x.order.px : undefined; } catch { return undefined; } }, chain = () => W.feedOf(p.src.key), near = (a: number | undefined, b: number, bp = 1) => a !== undefined && Math.abs(a / b - 1) * 1e4 <= bp;

// ---- a measurement in place of the scenes ----
if (LIVE) {
  const out = fs.createWriteStream(process.env.LIVE_OUT!, { flags: "a" }), put_ = (x: object) => out.write(`${JSON.stringify(x)}\n`), end = now() + LIVE * 60_000, again = (f: () => void) => { if (now() < end) setTimeout(f, 2_000); };
  NODES.forEach((u, n) => { const f = async () => { const t = now(); try { mainnetSlot[n] = (await ask(u, JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getSlot", params: [{ commitment: "processed" }] }))).result; } catch { mainnetSlot[n] = undefined; } setTimeout(f, Math.max(200, 900 - (now() - t))); }; void f(); });
  // what everybody can see first: the best bid and ask of the fastest books, as they are pushed
  const mid: Record<string, number> = {}, book = (k: string, u: string, hello: object | undefined, read: (x: any) => [unknown, unknown] | undefined) => { let heard_ = now(); const w = new WebSocket(u), look = setInterval(() => { if (now() - heard_ > 20_000) w.terminate(); }, 5_000); w.on("open", () => { if (hello) w.send(JSON.stringify(hello)); }); w.on("message", (d) => { heard_ = now(); try { const x = read(JSON.parse(String(d))); if (x) { const [b, a] = x.map(Number); if (b > 0 && a >= b) mid[k] = (a + b) / 2; } } catch { /* no book */ } }); w.on("error", () => {}); w.on("close", () => { clearInterval(look); delete mid[k]; again(() => book(k, u, hello, read)); }); };
  book("binance", "wss://data-stream.binance.vision/ws/solusdt@bookTicker", undefined, (x) => [x.b, x.a]); book("coinbase", "wss://ws-feed.exchange.coinbase.com", { type: "subscribe", product_ids: ["SOL-USD"], channels: ["ticker"] }, (x) => (x.type === "ticker" ? [x.best_bid, x.best_ask] : undefined)); book("kraken", "wss://ws.kraken.com/v2", { method: "subscribe", params: { channel: "ticker", symbol: ["SOL/USD"], event_trigger: "bbo" } }, (x) => (x.channel === "ticker" ? [x.data[0].bid, x.data[0].ask] : undefined));
  three.forEach((h) => { start.robot(h); start.feed(h); const read = async () => { try { const r = await fetch(`${feedAt(h)}/ticks`); let rest = ""; for await (const d of r.body as any) { const l = (rest + Buffer.from(d).toString()).split("\n"); rest = l.pop()!; for (const x of l) if (x) { const j = JSON.parse(x); put_({ k: "tick", h, t: now(), at: j.at, px: Number(j.px) / 1e6 }); } } } catch { /* it starts */ } again(read); }; void read(); });
  let was = "", seen = 0n; const every = setInterval(() => { const t = now(), m = JSON.stringify(mid); if (m !== was) { was = m; put_({ k: "ref", t, ...mid }); } const f = chain(); if (f.publishSlot !== seen && f.price > 0n) { seen = f.publishSlot; put_({ k: "chain", t, px: Number(f.price) / 1e6 }); } }, 200);
  const died = setInterval(() => { for (const [n, k] of Object.entries(kids)) if (k.exitCode !== null || k.signalCode) { put_({ k: "died", t: now(), n }); if (n.startsWith("robot")) start.robot(Number(n.at(-1))); else start.feed(Number(n.at(-1))); } }, 10_000);
  while (now() < end) await sleep(1_000); clearInterval(every); clearInterval(died); await new Promise((ok) => out.end(ok)); console.log(logs()); process.exit(0);
}

// ---- the scenes ----
three.forEach((h) => { start.robot(h); start.feed(h); });
if (!(await until(async () => (await Promise.all(three.map(feedPx))).every((x) => x !== undefined) && new Set(posts.filter((x) => x.ok).map((x) => x.by)).size === 3, 60_000))) { console.log(logs()); check("SOL.starts", false, "no price from all three homes"); finish("sol-orders"); }
three.forEach(start.server); const ups = async (is = three) => { if (!(await until(async () => { for (const i of is) if (!app[i] && !(await call(i))) return false; return true; }, 30_000))) throw new Error("a server does not start"); await sleep(25 * SLOT_MS + 1_500); }; await ups();
await scene("all", async () => {
  const f = chain(), own = await Promise.all(three.map(feedPx)); check("SOL.units-on-the-chain", f.unitExp === -6 && near(Number(f.price), 60e6, 15), `${f.price} at 1e${f.unitExp}`);
  three.forEach((h) => check(`SOL.home-${h}-makes-its-own-price`, near(own[h], 60 * HOME_PX[h], 0.2), `${own[h]}, its sources say ${60 * HOME_PX[h]}, the chain ${Number(f.price) / 1e6}`)); check("SOL.three-prices", new Set(own.map((x) => x!.toFixed(3))).size === 3, own.join());
  await both("all", 60); all(60.3); check("SOL.the-chain-follows", await until(() => near(Number(chain().price), 60.3e6, 15), 20_000), `${chain().price}`); await sleep(3_000); await both("after-a-move", 60.3);
});
await scene("away", async () => {
  for (const id of ["jupiter", "kraken"] as Id[]) { away(id); await sleep(500); await both(`${id}-away`, 60.3); all(60.3); await sleep(2_500); }
  // without Pyth the second maker is Jupiter, whose block is often too old: an order may hear that there is no price, but whatever fills is right and young, and who is in gets out on the chain
  const inTheEnd = async (name: string) => { const s = await sit(); let a: any, no: string[] = [], tries = 0; while (!a?.f && tries++ < 8) { a = await send(s, `${name}, open`); no.push(...a.no); } check(`SOL.${name}-opens-in-the-end`, !!a.f && Number(a.f.px) >= 60.3e6 * 1.009 && Number(a.f.px) <= 60.3e6 * 1.026 && a.age <= 4_000 && a.after, `${tries} tries, filled at ${a.f?.px}, price ${a.age} ms old; ${[...new Set(no)].join("; ")}`); console.log(`NUM ${name}: filled at try ${tries}`); return s; };
  away("pyth"); await sleep(3_500); { const s = await inTheEnd("pyth-away");
    check("SOL.pyth-away-the-chain-goes-on", await until(() => W.slot - chain().publishSlot < 75n, 5_000), `${W.slot - chain().publishSlot} slots old`); const ask = W.ask(s); let r: any; await until(() => { r = W.settleAsk(s); return r.ok; }, 40_000); check("SOL.pyth-away-closes-on-the-chain", ask.ok && !!r?.ok && size(s) === 0n, `ask ${ask.code}, close ${r?.code}`); tell(); all(60.3); await sleep(2_500); }
  says[0].pools = 90; says[1].coinbase = 40; await sleep(2_000); await both("another-liar-in-two-homes", 60.3); all(60.3); await sleep(3_000);
  // two homes with a maker that lies: each of them has to wait for a new block of Jupiter's, as without Pyth
  says[0].pools = 90; says[1].pyth = 40; await sleep(3_000); { const s = await inTheEnd("two-lying-makers"); let c: any, n = 0; while (!c?.f && n++ < 8) c = await send(s, "two-lying-makers, close", { buys: false, reduceOnly: true, qty: ord.ALL }); check("SOL.two-lying-makers-closes-in-the-end", !!c.f && size(s) === 0n && Number(c.f.px) >= 60.3e6 * 0.985 && Number(c.f.px) <= 60.3e6 * 1.003, `${n} tries, ${c.f?.px}; ${c.no.join("; ")}`); } all(60.3);
});
await scene("node", async () => { down(0); await sleep(2_000); await both("one-node-away", 60.3); await sleep(12_000); /* (that node goes on taking calls and cutting them) */ check("SOL.robots-go-on", await until(() => W.slot - chain().publishSlot < 75n, 5_000), `${W.slot - chain().publishSlot} slots old`); up[0] = true; await ups(); });
await scene("home", async () => {
  await stop("server2"); app[2] = undefined; await sleep(500); await both("one-server-away", 60.3); start.server(2); await ups([2]); await stop("feed1"); await sleep(500); await both("one-feed-away", 60.3); start.feed(1); await until(async () => (await feedPx(1)) !== undefined, 45_000); await sleep(1_000);
});
await scene("doubt", async () => {
  const s = await sit(), a = await send(s, "before the doubt, open"); check("SOL.doubt-has-a-position", !!a.f, a.no.join("; ")); all(75, ["jupiter", "pyth"]); await sleep(4_000); const n = fills.length;
  const o = await send(await sit(), "doubt, open"), c = await send(s, "doubt, close", { buys: false, reduceOnly: true, qty: ord.ALL }); check("SOL.doubt-fills-nothing", !o.f && !c.f && fills.length === n && o.no.length > 0 && c.no.length > 0, `${o.no.join("; ")} | ${c.no.join("; ")}`);
  all(60.3); await until(async () => (await Promise.all(three.map(feedPx))).every((x) => near(x, 60.3, 20)), 15_000); await sleep(1_000); const d = await send(s, "after the doubt, close", { buys: false, reduceOnly: true, qty: ord.ALL }); check("SOL.doubt-over-closes", !!d.f && size(s) === 0n, d.no.join("; "));
});
await scene("wrong", async () => { // the feed on the chain is paused: nothing opens, closing goes on
  const s = await sit(), a = await send(s, "before the pause, open"); check("SOL.pause-has-a-position", !!a.f, a.no.join("; ")); W.patch(p.src.key, (b: Buffer) => { b[37] = 1; }); await sleep(7_000);
  const o = await send(await sit(), "paused, open"), c = await send(s, "paused, close", { buys: false, reduceOnly: true, qty: ord.ALL }); check("SOL.paused-opens-nothing", !o.f && o.no.some((x) => /closing works/.test(x)), o.no.join("; ")); check("SOL.paused-closes", !!c.f && size(s) === 0n, c.no.join("; ")); W.patch(p.src.key, (b: Buffer) => { b[37] = 0; }); await sleep(6_000);
  // the pool of a creator who has given notice, at its end (the lock's 32 bytes; the program here is the one from before the lock, so only feed and servers know it)
  const t = await sit(), e = await send(t, "before the end, open"), was: Buffer = Buffer.from(W.get(P.cfg).data).subarray(200, 232), bit: number = W.get(P.cfg).data[6]; check("SOL.ending-has-a-position", !!e.f, e.no.join("; ")); W.patch(P.cfg, (b: Buffer) => { b[6] |= 0x80; /* (the program's own bit: without it no mark is a lock) */ b.writeBigUInt64LE(chainTime(), 200); b.writeBigUInt64LE(0n, 208); b.writeBigUInt64LE(0x31765f4b434f4c50n, 216); b.writeBigUInt64LE(0xd3a97c1e5b60f284n, 224); }); tell(); await sleep(500); const n = refused.length;
  const q = await send(await sit(), "ended, open"), z = await send(t, "ended, close", { buys: false, reduceOnly: true, qty: ord.ALL }); check("SOL.ended-opens-nothing-and-asks-the-program-nothing", !q.f && q.no.some((x) => /closing works/.test(x)) && refused.length === n, `${q.no.join("; ")}; ${refused.slice(n).join()}`); check("SOL.ended-closes", !!z.f && size(t) === 0n, z.no.join("; ")); W.patch(P.cfg, (b: Buffer) => { was.copy(b, 200); b[6] = bit; }); tell(); await sleep(5_000);
});
await scene("robots", async () => { // the robots stop: the servers' price does not hang on them, or on the chain
  const s = await sit(), a = await send(s, "before the robots stop, open"); check("SOL.robots-has-a-position", !!a.f, a.no.join("; ")); for (const h of three) await stop(`robot${h}`); const gone_ = now();
  // opening stops first, and while an owner can still close at the chain's price by himself (op 16, 60 slots)
  let o: any; do o = await send(await sit(), "robots away, open"); while (o.f && now() - gone_ < 40_000); const old_ = W.slot - chain().publishSlot; check("SOL.robots-away-opens-nothing", !o.f && o.no.some((x: string) => /closing works/.test(x)) && old_ < 150n && fills.every((x) => !x.opens || x.old <= 60), `${o.no.join("; ")}; the chain's price is ${old_} slots old, at the oldest opening ${Math.max(...fills.filter((x) => x.opens).map((x) => x.old))}`); console.log(`NUM robots away: the last opening landed on a price of ${fills.filter((x) => x.opens).at(-1)?.old} slots; openings end ${now() - gone_} ms after the last robot, the chain's price is then ${old_} slots old`);
  await sleep(Math.max(0, 20_000 - (now() - gone_))); check("SOL.the-chain-is-old", W.slot - chain().publishSlot > 60n, `${W.slot - chain().publishSlot} slots`);
  const c = await send(s, "robots away, close", { buys: false, reduceOnly: true, qty: ord.ALL }); check("SOL.robots-away-closes", !!c.f && size(s) === 0n, c.no.join("; ")); three.forEach(start.robot); check("SOL.robots-are-back", await until(() => W.slot - chain().publishSlot < 40n, 40_000), `${W.slot - chain().publishSlot} slots old`);
});
await scene("apart", async () => { // the three prices are 0.6 % apart, which the set on the chain still allows: nothing opens, closing goes on
  const s = await sit(), a = await send(s, "before they part, open"); check("SOL.apart-has-a-position", !!a.f, a.no.join("; ")); three.forEach((h) => IDS.forEach((id) => { says[h][id] = 60 * (1 + 0.006 * h); })); check("SOL.apart-the-feeds-part", await until(async () => { const x = await Promise.all(three.map(feedPx)); return near(x[0], 60, 5) && near(x[1], 60.36, 5) && near(x[2], 60.72, 5); }, 20_000), ""); await sleep(6_000);
  const o = await send(await sit(), "apart, open"), c = await send(s, "apart, close", { buys: false, reduceOnly: true, qty: ord.ALL }); check("SOL.apart-opens-nothing", !o.f && o.no.length > 0, `${o.f?.px}; ${o.no.join("; ")}`); check("SOL.apart-closes", !!c.f && size(s) === 0n && Number(c.f.px) >= 60e6 * 0.985 && Number(c.f.px) <= 60.72e6 * 1.003, `${c.f?.px}; ${c.no.join("; ")}`);
});
await scene("purse", async () => { // two homes have little SOL left: no openings by them, and what is left pays for closes
  const s = await sit(), a = await send(s, "before the purse is low, open"), had = keys.map((k) => Number(W.get(k).lamports)); check("SOL.purse-has-a-position", !!a.f, a.no.join("; ")); for (const i of [0, 1]) W.lamports(keys[i], 40_000_000); await sleep(12_000);
  const o = await send(await sit(), "low purse, open"), c = await send(s, "low purse, close", { buys: false, reduceOnly: true, qty: ord.ALL }); check("SOL.low-purse-opens-nothing", !o.f && o.no.some((x) => /closing works/.test(x)), `${o.f?.px}; ${o.no.join("; ")}`); check("SOL.low-purse-closes", !!c.f && size(s) === 0n, c.no.join("; ")); keys.forEach((k, i) => W.lamports(k, had[i])); await sleep(11_000);
});
await scene("clock", async () => { // the chain's clock runs 5 s behind, as it may: the pools are as new as their block. With Jupiter away the price needs them
  behind = 5; away("jupiter"); await sleep(4_000); await both("chain-clock-behind", 60.3); behind = 0; all(60.3); await sleep(2_500);
});
await scene("slow", async () => { // a slot takes 600 ms: ten slots are 6 s, and still a fill lands within the same time after its price was made
  setPace(600); await sleep(1_000); { const s = await sit(), a = await send(s, "slots just got slow, open"); check("SOL.slow-from-now-on-lands-in-time", !a.f || a.land <= 8_000, `${a.land} ms; ${a.no.join("; ")}`); } await sleep(22_000); await both("slots-of-600-ms", 60.3); setPace(SLOT_MS); await sleep(6_000);
});
await scene("budget", async () => { // openings that the program refuses cost our keys: when a market's share is used up new wallets wait there; who holds something closes
  const s = await sit(), a = await send(s, "before the budget is used up, open"); check("SOL.budget-has-a-position", !!a.f, a.no.join("; ")); const had = refused.length; let n = 0, x: any; do { spoil = 5; x = await send(await sit(), "refused by the program, open"); spoil = 0; n++; } while (!x.f && !x.no.some((y: string) => /new wallets wait|openings in this market are limited/.test(y)) && n < 12);
  const cost = refused.length - had, o = await send(await sit(), "the budget is used up, open"), c = await send(s, "the budget is used up, close", { buys: false, reduceOnly: true, qty: ord.ALL }); check("SOL.budget-stops-new-wallets", !o.f && o.no.some((y) => /new wallets wait|openings in this market are limited/.test(y)) && refused.length - had === cost && cost >= 3 && cost <= 12, `${n} wallets, ${cost} refused; ${o.no.join("; ")}`); check("SOL.budget-closes-go-on", !!c.f && size(s) === 0n, c.no.join("; ")); console.log(`NUM budget: ${cost} refused fills by ${n} wallets, then none`);
  // it outlives a start; without its file all begins anew
  await stop("server0"); app[0] = undefined; start.server(0); await ups([0]); { const r: any = await (await fetch(`http://127.0.0.1:${port + 20}/`)).json(); const left = r.markets[0]?.refusedLeft; check("SOL.budget-outlives-a-start", left !== null && left < 1, `${left}`); } for (const h of three) { await stop(`server${h}`); app[h] = undefined; fs.rmSync(path.join(dir, HOMES[h], "server.json.slot.budgets"), { force: true }); start.server(h); } await ups();
});
await scene("servers", async () => { // all feeds and servers stop: the wallet closes on the chain, at the robots' price
  const s = await sit(), a = await send(s, "before the servers stop, open"); check("SOL.servers-has-a-position", !!a.f, a.no.join("; ")); for (const h of three) { await stop(`server${h}`); await stop(`feed${h}`); }
  const ask = W.ask(s); let r: any; await until(() => { r = W.settleAsk(s); return r.ok; }, 40_000); check("SOL.closes-on-the-chain", ask.ok && !!r?.ok && size(s) === 0n, `ask ${ask.code}, close ${r?.code}`);
});
const m = core.parseMarket(W.data(market)); check("SOL.the-mark-is-SOL", near(Number(m.markPrice), 60.3e6, 30), `${m.markPrice}`); check("SOL.no-wrong-price-posted", posts.every((x) => x.px > 59 && x.px < 61), JSON.stringify(posts.filter((x) => x.px <= 59 || x.px >= 61).slice(0, 5)));
check("SOL.no-log-runs-away", Object.keys(kids).every((n) => fs.statSync(path.join(dir, `${n}.log`)).size < 5_000_000), Object.keys(kids).map((n) => `${n} ${fs.statSync(path.join(dir, `${n}.log`)).size}`).join()); check("SOL.no-key-in-a-log", !Object.keys(kids).some((n) => fs.readFileSync(path.join(dir, `${n}.log`), "utf8").includes([...PUSH[0].secretKey].slice(0, 8).join())), "");
const q = (l: number[], x: number) => [...l].sort((a, b) => a - b)[Math.floor((l.length - 1) * x)], ages = times.map((t) => t.age).filter((x) => x >= 0); console.log(`NUM sol-orders: ${times.length} fills at ${SLOT_MS} ms a slot; from order to fill ${q(times.map((t) => t.ms), 0.5)} ms in the middle, ${q(times.map((t) => t.ms), 1)} at most; price ${q(ages, 0.5)} ms old when signed, ${q(ages, 1)} at most; landed ${q(times.map((t) => t.land).filter((x) => x >= 0), 0.5)} ms after its price was made in the middle, ${q(times.map((t) => t.land), 1)} at most; refused by the program: ${refused.join() || "none"}; posts ${posts.length}`);
for (const t of times) console.log(`NUM ${t.what}: ${t.ms} ms, price ${t.age} ms old`); if (process.env.VERBOSE || process.env.LOGS) console.log(logs()); finish("sol-orders");
