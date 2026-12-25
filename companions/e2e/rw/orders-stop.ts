/**
 * The stop of a pool that has lost too much (orders-server/loss.ts, docs/pool-stop.md) in the three servers as they run: real processes and sockets, the chain is the real programs in LiteSVM
 * behind a small RPC. A trader pushes the price and takes his gain; from then on nobody opens, everybody closes, and the pool's owner opens it again. SERVER: another server.ts (to see it fail without the rule).
 */
import fs from "node:fs";
import os from "node:os";
import http from "node:http";
import path from "node:path";
import { execFileSync, spawn, type ChildProcess } from "node:child_process";
import WebSocket from "ws";
import { Keypair, PublicKey, VersionedTransaction } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U, TOKEN, errorOf } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as risk from "../../client/risk.js";
import { ed25519 } from "@noble/curves/ed25519";
import { goOnText } from "../../orders-server/loss.js";

const Server: any = (WebSocket as any).WebSocketServer ?? (WebSocket as any).Server, now = Date.now, sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms)), b58 = (k: PublicKey) => k.toBase58();
const W: any = new OrderWorld(), p = W.user(10_000n * U, {}, {}, 100n * U, 100_000_000n * U), P: ord.Pool = W.at(p), pool = b58(P.cfg), ALL = [0, 1, 2];
const PUSH: Keypair[] = W.pushers.slice(0, 3), keys = PUSH.map((k) => k.publicKey); for (const k of PUSH) W.lamports(k.publicKey, 1e13);
const port = 21_000 + Math.floor(Math.random() * 20_000), dir = fs.mkdtempSync(path.join(os.tmpdir(), "orders-stop-")), kids: (ChildProcess | undefined)[] = [];

// ---- the chain ----
const acct = (k: string) => { const a = W.get(new PublicKey(k)); return a && { lamports: Number(a.lamports), data: [a.data.toString("base64"), "base64"], owner: b58(a.owner), executable: false, rentEpoch: 0, space: a.data.length }; };
type Sub = { w: WebSocket; id: number; kind: string; key: string }; const subs: Sub[] = []; let subId = 1; const ctx = () => ({ slot: Number(W.slot), apiVersion: "2.0.0" });
const note = (s: Sub, method: string, result: any) => { if (s.w.readyState === WebSocket.OPEN) s.w.send(JSON.stringify({ jsonrpc: "2.0", method, params: { subscription: s.id, result } })); };
const news = (kind: string, keys: string[], result: (key: string) => any) => { for (const s of subs) if (s.kind === kind && keys.includes(s.key)) note(s, `${kind}Notification`, { context: ctx(), value: result(s.key) }); };
const bs = (b: Uint8Array) => { const A = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"; let n = BigInt(`0x${Buffer.from(b).toString("hex")}`), s = ""; while (n) { s = A[Number(n % 58n)] + s; n /= 58n; } for (const x of b) { if (x) break; s = `1${s}`; } return s; };
let genesis = "localnet"; const done = new Set<string>(), /** the limit in each fill that came */ signedCap: bigint[] = [];
function take(raw: Buffer) {
  const t = VersionedTransaction.deserialize(raw), names = t.message.staticAccountKeys.map(b58), sig = Buffer.from(t.signatures[0]).toString("hex"); if (done.has(sig)) return;
  const res: any = W.svm.sendTransaction({ messageBytes: t.message.serialize(), signatures: Object.fromEntries(t.signatures.map((s, i) => [names[i], s])) }), meta = typeof res.meta === "function" ? res.meta() : res, bad = typeof res.err === "function";
  const code = bad ? errorOf(res) : null; if (bad && typeof code !== "number") { if (!/AlreadyProcessed|BlockhashNotFound/.test(String(code))) console.log("chain:", code); return; } done.add(sig); const fill = t.message.compiledInstructions.find((i) => i.data.length === 48 && i.data[0] === 14); if (fill) signedCap.push(Buffer.from(fill.data).readBigUInt64LE(32));
  setTimeout(() => news("logs", names, () => ({ signature: bs(t.signatures[0]), err: bad ? { InstructionError: [0, { Custom: code }] } : null, logs: meta.logs() })), 15); if (!bad) setTimeout(() => news("account", names, acct), 15);
}
const rpc = (m: string, a: any[]): any => m === "getAccountInfo" ? { context: ctx(), value: acct(a[0]) } : m === "getMultipleAccounts" ? { context: ctx(), value: a[0].map(acct) } : m === "getLatestBlockhash" ? { context: ctx(), value: { blockhash: W.svm.latestBlockhash(), lastValidBlockHeight: 1e9 } } : m === "getGenesisHash" ? genesis : m === "getSlot" ? Number(W.slot) : m === "sendTransaction" ? (take(Buffer.from(a[0], "base64")), "1".repeat(64)) : null;
http.createServer((q, r) => { let b = ""; q.on("data", (d) => (b += d)); q.on("end", () => { const x = JSON.parse(b); r.setHeader("content-type", "application/json"); r.end(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: rpc(x.method, x.params ?? []) })); }); }).listen(port, "127.0.0.1");
new Server({ port: port + 1, host: "127.0.0.1" }).on("connection", (w: WebSocket) => { w.on("message", (d) => { const x = JSON.parse(String(d)), k = /^(account|logs|slot)Subscribe$/.exec(x.method)?.[1]; if (k) { const id = subId++; subs.push({ w, id, kind: k, key: k === "logs" ? x.params[0].mentions[0] : k === "account" ? x.params[0] : "" }); w.send(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: id })); } else w.send(JSON.stringify({ jsonrpc: "2.0", id: x.id, result: true })); }); w.on("close", () => { for (let i = subs.length - 1; i >= 0; i--) if (subs[i].w === w) subs.splice(i, 1); }); w.on("error", () => {}); });
setInterval(() => { W.wait(1); for (const s of subs) if (s.kind === "slot") note(s, "slotNotification", { slot: Number(W.slot), parent: Number(W.slot) - 1, root: Number(W.slot) - 32 }); }, 400);
let px = 100n * U; for (const i of ALL) { const s = new Server({ port: port + 10 + i, host: "127.0.0.1" }); setInterval(() => { const m = JSON.stringify({ m: pool, at: now(), px: `${px}` }); s.clients.forEach((c: any) => c.send(m)); }, 90 + 7 * i); }
/** the token's price goes there and the market's mark follows, as far as the program lets it in a step */
const mark = () => W.markOf(p) as bigint, drive = async (to: bigint) => { px = to; for (let i = 0; i < 400 && mark() !== to; i++) { W.step(p, to, 14); news("account", [b58(P.market)], acct); await sleep(16); } await sleep(400); if (mark() !== to) throw new Error(`the mark stays at ${mark()}`); };
const told = () => news("account", [b58(P.market), b58(P.lpPortfolio)], acct);

// ---- the servers ----
const url = (i: number) => `ws://127.0.0.1:${port + 5 + i}`, src = process.env.SERVER ?? "orders-server/server.ts", bundle = `e2e/rw/.server-stop.${process.pid}.mjs`; execFileSync("node_modules/.bin/esbuild", [src, "--bundle", "--platform=node", "--format=esm", "--packages=external", "--log-level=warning", `--outfile=${bundle}`]);
fs.writeFileSync(`${dir}/markets.json`, JSON.stringify([{ capUsd: "100000000000000", minUsd: "10000000", pool: Object.fromEntries(Object.entries(P).map(([k, v]) => [k, b58(v as PublicKey)])), relayCfg: b58(p.l.oracleCfg.publicKey), relayRoot: b58(W.root), pusherSet: b58(W.set_) }]));
// a server that signs whatever limit it likes: it knows the feed's only, and does not listen to the others
const liar = bundle.replace(".mjs", ".liar.mjs"); { const t = fs.readFileSync(bundle, "utf8"), y = t.replace(/(capOf = \(m\) => \{)/, "$1 return m.cap;").replace(/cap: BigInt\(x\.cap\)/, "cap: 1n << 62n"); if (y.length < t.length + 10) console.log("the lying server is not one"); fs.writeFileSync(liar, y); }
const app: Record<number, WebSocket> = {}, said: { from: number; x: any }[] = [], memory = (i: number) => `${dir}/memory${i}/${pool}.json`;
const connect = async (i: number) => { for (let n = 0; ; n++) { const w = new WebSocket(url(i)), up = await new Promise<boolean>((r) => { w.on("open", () => r(true)); w.on("error", () => r(false)); }); if (up) { app[i] = w; w.on("message", (d) => said.push({ from: i, x: JSON.parse(String(d)) })); return; } if (n > 100) { console.log(logs()); throw new Error("the server does not start"); } await sleep(100); } };
const begin = (i: number, stop: any = { dir: `${dir}/memory${i}` }, program = bundle) => { fs.writeFileSync(`${dir}/key${i}.json`, JSON.stringify([...PUSH[i].secretKey]), { mode: 0o600 });
  fs.writeFileSync(`${dir}/s${i}.json`, JSON.stringify({ idx: i, port: port + 5 + i, peers: ALL.map(url), rpc: `http://127.0.0.1:${port}`, wss: `ws://127.0.0.1:${port + 1}`, feed: `ws://127.0.0.1:${port + 10 + i}`, burst: 1000, markets: `${dir}/markets.json`, keys: keys.map(b58), keyFile: `${dir}/key${i}.json`, fastestSlotMs: 0.5, stop }));
  const log = fs.openSync(`${dir}/server${i}.log`, "a"); kids[i] = spawn(process.execPath, [program], { env: { ...process.env, CFG: `${dir}/s${i}.json` }, stdio: ["ignore", log, log] }); };
const end = async (i: number) => { const k = kids[i]!; kids[i] = undefined; await new Promise<void>((r) => { k.on("exit", () => r()); k.kill("SIGKILL"); }); };
const logs = () => ALL.map((i) => `--- server ${i}\n${fs.readFileSync(`${dir}/server${i}.log`, "utf8").split("\n").slice(-25).join("\n")}`).join("\n"), again = async (i: number, stop?: any, program?: string) => { begin(i, stop, program); await connect(i); await sleep(1200); };
process.on("exit", () => { kids.forEach((k) => k?.kill()); fs.rmSync(bundle, { force: true }); fs.rmSync(liar, { force: true }); fs.rmSync(dir, { recursive: true, force: true }); });
ALL.forEach((i) => begin(i)); for (const i of ALL) await connect(i); await sleep(1500);

// ---- people ----
type Seat = any; const seqOf = (s: Seat): bigint => W.seatOf(s).seq, seat = async (money = 20_000n * U): Promise<Seat> => { const s = W.sit(p, money, money); for (const i of ALL) if (kids[i]) app[i].send(JSON.stringify({ t: "hello", pool, seat: b58(s.seat) })); await sleep(400); return s; };
const order = async (s: Seat, a: Partial<ord.Order>, to = ALL, ms = 3500) => { const buys = a.buys ?? true, o: ord.Order = { seat: s.seat, seq: seqOf(s), qty: U, worst: buys ? 1000n * U : U, buys, madeSlot: W.slot - 1n, lastSlot: W.slot + 25n, ...a }, ix = ord.signOrderIx(s.key, o), sig = Buffer.from(ix.data.subarray(48, 112)), job = `${b58(s.seat)}/${o.seq}/${sig.subarray(0, 8).toString("hex")}`;
  for (const i of to) app[i].send(JSON.stringify({ t: "order", pool, key: b58(s.key.publicKey), sig: sig.toString("base64"), order: ord.orderMessage(o).toString("base64"), portfolio: b58(s.pfl) })); const mine = () => said.filter((y) => y.x.job === job), no = () => new Set(mine().filter((y) => y.x.t === "no").map((y) => y.from)).size;
  const t = now(); while (now() - t < ms && seqOf(s) === o.seq && no() < to.length) await sleep(10); await sleep(60); return { ok: seqOf(s) > o.seq, codes: mine().filter((y) => y.x.t === "no" || y.x.t === "failed").map((y) => y.x.code ?? y.x.error), why: mine().map((y) => y.x.why).filter(Boolean)[0] ?? "" }; };
const state = async (i: number) => { const n = said.length; app[i].send(JSON.stringify({ t: "hello", pool })); for (let k = 0; k < 100; k++) { const y = said.slice(n).find((z) => z.from === i && z.x.t === "ready"); if (y) return y.x; await sleep(10); } return {}; };
const owner: Keypair = p.l.creator, goon = async (i: number, shown: number, who = owner, at = W.slot as bigint) => { const g = { pool: P.cfg, shown, slot: at }, n = said.length; app[i].send(JSON.stringify({ t: "goon", pool, shown, slot: `${at}`, sig: Buffer.from(ed25519.sign(goOnText(g), who.secretKey.subarray(0, 32))).toString("base64") })); for (let k = 0; k < 200; k++) { const y = said.slice(n).find((z) => z.from === i && z.x.t === "goon"); if (y) return y.x; await sleep(10); } return { why: "no answer" }; };
const stops = async () => (await Promise.all(ALL.map(state))).map((x) => x.stop?.stopped), show = (x: any) => JSON.stringify(x).slice(0, 300);

try {
  const honest = await seat(), pusher = await seat(), late = await seat();
  { const a = await order(honest, { qty: 2n * U }), b = await order(pusher, { qty: 15n * U }); check("STOP.before", a.ok && b.ok, show([a, b])); const x = await state(0); check("STOP.shown", x.stop?.stopped === false && x.stop?.owner === b58(owner.publicKey) && BigInt(x.capUsd) > 1_900n * U && BigInt(x.capUsd) < 2_100n * U, show(x)); }
  // the size goes down with the money: at half of the way to the line a side may be worth half as much, and the program holds everybody to what the servers signed
  // two wallets that trade with each other in Core, without the pool, do not turn the owner's withdrawal into a loss. The seats' holders are out for it
  for (const s of [honest, pusher]) await order(s, { buys: false, reduceOnly: true, qty: ord.ALL });
  { if (!W.markets.some((x: any) => x.equals(P.market))) W.markets.push(P.market); const tr = W.trade(P.market, W.owner(1000n * U), W.owner(1000n * U), 1000n), oi = W.of(P.market, "oiLong"); check("STOP.they-hold-something-in-core", oi > 0n, show([tr?.ok, tr?.code, `${oi}`])); told(); await sleep(300); const t = W.token(owner.publicKey, 0n), w = W.send(risk.lpWithdraw(W.rc, { cfg: P.cfg, percolator: W.core, dex: W.dex, market: P.market, lpPortfolio: P.lpPortfolio, rcPda: P.rcPda, lpAuth: owner.publicKey, destTok: t, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, amount: 2_000n * U } as any), [owner]);
    told(); await sleep(400); const x = await state(0); check("STOP.a-withdrawal-is-no-loss", w.ok && x.stop?.stopped === false && x.stop?.lostPct < 1, show([w.code, x])); W.must(W.payIx(6, p.lp, W.payer.publicKey, W.token(W.payer.publicKey, 2_000n * U), 2_000n * U), [W.payer]); told(); }
  { const a = await order(honest, { qty: 2n * U }), b = await order(pusher, { qty: 15n * U }); check("STOP.in-again", a.ok && b.ok, show([a, b])); }
  await drive(125n * U); { const x = await state(1), c = BigInt(x.capUsd); check("STOP.room-goes-down", x.stop?.lostPct > 3.5 && x.stop?.lostPct < 4.5 && c > 1_000n * U && c < 1_300n * U, show(x)); const r = await order(late, { qty: 2n * U }), got = signedCap.at(-1) ?? 0n; check("STOP.the-smaller-size-is-what-they-sign", !r.ok && got > 1_000n * U && got <= c + U, show([r, `${got}`, `${c}`])); }
  // one of the three signs too much: the other two hold to their own limit
  { await end(0); await again(0, undefined, liar); const c = BigInt((await state(1)).capUsd), n = signedCap.length, big = await order(late, { qty: 14n * U }, [0], 5000), over = signedCap.slice(n).filter((x) => x > c + 5n * U); check("STOP.a-server-that-signs-too-much-finds-nobody", !big.ok && !over.length && BigInt((await state(0)).capUsd) > c * 2n, show([big, over.map(String), `${c}`])); await end(0); await again(0); }
  // what is left takes not even the smallest order: no new positions either, and it says so, though the loss is still over the line
  { const f = `${dir}/markets.json`, x = JSON.parse(fs.readFileSync(f, "utf8")), min = async (v: string) => { x[0].minUsd = v; fs.writeFileSync(f, JSON.stringify(x)); for (let k = 0; k < 90 && !(await Promise.all(ALL.map(state))).every((y) => y.minUsd === v); k++) await sleep(100); }, was = x[0].minUsd; await min(`${1_500n * U}`);
    const y = await state(0), r = await order(late, { qty: 14n * U }); check("STOP.too-little-left-is-a-stop", y.stop?.stopped === true && y.stop?.lostPct < 10 && !r.ok && r.codes.every((c) => c === "stop"), show([y, r])); await min(was); check("STOP.and-ends-with-it", (await stops()).every((z) => z === false)); }
  await drive(165n * U); check("STOP.all-three-stop", (await stops()).every((x) => x === true), show(await state(0)));
  { const r = await order(late, {}); check("STOP.no-opening", !r.ok && r.codes.length === 3 && r.codes.every((c) => c === "stop"), show(r)); check("STOP.the-reason-is-for-people", /has lost 1\d\.\d % .*owner says go on.*Closing works/.test(r.why), r.why); const s = await order(honest, { qty: U }); check("STOP.no-larger-position", !s.ok && s.codes.every((c) => c === "stop"), show(s)); }
  // whoever holds gets out: a part, all, with or without the flag; and takes the money along
  { const a = await order(honest, { buys: false, qty: U / 2n }), t = await order(honest, { buys: false, qty: 5n * U }), b = await order(honest, { buys: false, reduceOnly: true, qty: U / 2n }), c = await order(pusher, { buys: false, reduceOnly: true, qty: ord.ALL }), d = await order(honest, { buys: false, reduceOnly: true, qty: ord.ALL });
    check("STOP.a-part-without-the-flag", a.ok, show(a)); check("STOP.nobody-turns-round", !t.ok && t.codes.every((x) => x === "stop"), show(t)); check("STOP.a-part", b.ok, show(b)); check("STOP.the-pusher-leaves-too", c.ok, show(c)); check("STOP.all-of-it", d.ok && W.size(p, honest) === 0n, show(d)); const w = W.takeOut(honest, 1_000n * U); check("STOP.money-out", w.ok, `${w.code}`); }
  await drive(100n * U); { const x = await state(0); check("STOP.the-price-is-back-the-money-is-not", x.stop?.stopped && x.stop?.lostPct > 9, show(x)); }
  // money that somebody pays in changes nothing
  W.must(W.payIx(6, p.lp, W.payer.publicKey, W.token(W.payer.publicKey, 5_000n * U), 5_000n * U), [W.payer]); told(); await sleep(300); check("STOP.a-gift-opens-nothing", (await stops()).every((x) => x === true));
  // a server that starts again remembers; one without its file knows what the program's book knows
  await sleep(5200); await end(0); await again(0); check("STOP.after-a-restart", (await state(0)).stop?.stopped === true, show(await state(0)));
  // the servers do not agree: one that knows nothing alone can fill nothing, and one alone can hold nothing up
  await end(1); fs.rmSync(memory(1)); { const x = JSON.parse(fs.readFileSync(memory(2), "utf8")); void x; } await again(1); { const x = await state(1), r = await order(late, {}); check("STOP.a-lost-file-falls-back-to-the-book", x.stop && x.stop?.lostPct > 5, show(x)); if (!x.stop?.stopped) check("STOP.one-open-server-fills-nothing", !r.ok, show(r)); }
  // the owner. All three are stopped when they speak
  await end(1); fs.copyFileSync(memory(0), memory(1)); await again(1); check("STOP.all-three-again", (await stops()).every((x) => x === true), show(await Promise.all(ALL.map(state))));
  const lost = Math.round((await state(0)).stop?.lostPct * 10), before = W.slot as bigint; check("STOP.a-stranger-is-not-heard", !!(await goon(0, lost, Keypair.generate())).why); check("STOP.a-loss-that-was-not-shown", !!(await goon(0, 20)).why); check("STOP.still-stopped", (await state(0)).stop?.stopped); void before;
  await end(2); { const y = await goon(0, lost); check("STOP.the-owner-is-heard", y.open === true && !y.why, show(y)); } await sleep(300); check("STOP.the-others-hear-it", (await state(1)).stop?.stopped === false); await again(2); await sleep(500); check("STOP.so-does-one-that-was-away", (await state(2)).stop?.stopped === false, show(await state(2)));
  { const r = await order(late, {}); check("STOP.open-again", r.ok, show(r)); }
  { const x = JSON.parse(fs.readFileSync(memory(2), "utf8")); x.loss.stop = { at: now(), slot: Number(W.slot), best: x.loss.idx * 1.3 }; await end(2); fs.writeFileSync(memory(2), JSON.stringify(x)); await again(2); check("STOP.one-alone-is-stopped", (await state(2)).stop?.stopped === true); const r = await order(late, {}, ALL, 5000); check("STOP.one-alone-holds-nothing-up", r.ok, show(r)); }
  // a rule that makes no sense
  for (const bad of [{ line: 10 }, { line: "10%" }]) { await end(2); begin(2, { dir: `${dir}/memory2`, ...bad }); const k = kids[2]!, code = await Promise.race([new Promise<number | null>((r) => k.on("exit", (c) => r(c))), sleep(15_000).then(() => 0)]); check(`STOP.no-start-with-${JSON.stringify(bad)}`, !!code, `${code}`); if (code === 0) await end(2); begin(2); await connect(2); await sleep(500); }
  // without the rule in the configuration there is none
  await end(2); await again(2, null); { const x = await state(2); check("STOP.off-by-default", x.t === "ready" && x.stop === undefined, show(x)); }
  // on the chain with real money no server runs without it
  await end(2); genesis = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"; begin(2, null); { const k = kids[2]!, code = await Promise.race([new Promise<number | null>((r) => k.on("exit", (c) => r(c))), sleep(15_000).then(() => 0)]); if (code === 0) await end(2); check("STOP.no-start-on-mainnet-without-it", !!code && /needs `stop`/.test(fs.readFileSync(`${dir}/server2.log`, "utf8")), `${code}`); }
} catch (e: any) { check("STOP.crash", false, String(e?.stack ?? e).slice(0, 900)); }
if (process.env.LOG) console.log(logs()); finish("orders-stop");
