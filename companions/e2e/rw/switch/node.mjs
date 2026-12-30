// node.mjs: a made-up node, http and websocket on one port
import http from "node:http"; import fs from "node:fs"; import os from "node:os"; import path from "node:path"; import { spawn } from "node:child_process"; import { createRequire } from "node:module";
export const HERE = path.dirname(new URL(import.meta.url).pathname), COPY = process.env.COPY ?? path.join(HERE, "copy");
const req = createRequire(import.meta.url); const W = req("ws"); const Server = W.WebSocketServer ?? W.Server;
export const sleep = (ms) => new Promise((r) => setTimeout(r, ms)), now = Date.now;
export const PROG = "EMEGnvmgdGtX4hLdcrnNdGd7VaPBi9r7u567iwpz4gYq", HASHES = "SysvarRecentB1ockHashes11111111111111111111";
export const key = (i) => { const A = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"; let s = "", n = i + 1; while (n) { s = A[n % 58] + s; n = Math.floor(n / 58); } return "K".repeat(43 - s.length) + s; }; // every i another key (the first version repeated after 58: its burst rows were worth nothing)
let port_ = 41000 + Math.floor(Math.random() * 1500) * 10; export const port = () => port_++;
export const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "orderpath-")); const kids = []; export const stopAll = () => kids.forEach((k) => k.kill("SIGKILL"));
export async function node_(name) {
  const p = port(), n = { p, name, mode: "ok", only: null, wsMode: "ok", slot: 1000, acc: new Map(), calls: {}, sends: [], log: [], lagSlots: 0, delay: 20, socks: new Set() };
  const val = (k) => n.acc.get(k) ?? null, sick = (m) => (n.only && !n.only.includes(m) ? "ok" : n.mode);
  const srv = http.createServer((q, r) => { let b = ""; q.on("data", (d) => (b += d)); q.on("end", async () => { const x = JSON.parse(b), m = x.method, how = sick(m); n.calls[m] = (n.calls[m] ?? 0) + 1; n.log.push([now(), m, how]); await sleep(n.delay);
    const say = (o, code = 200) => { r.statusCode = code; r.setHeader("content-type", "application/json"); r.end(JSON.stringify({ jsonrpc: "2.0", id: x.id, ...o })); }, ctx = { slot: n.slot - n.lagSlots };
    if (how === "hang") return; if (how === "jsonerr") return say({ error: { code: -32603, message: "IMAX backend unavailable" } }); if (how === "429") return say({ error: { code: 429, message: "Too many requests" } }, 429); if (how === "500") return say({}, 500);
    if (how === "stall") { r.setHeader("content-length", 1000); r.write('{"jsonrpc":"2.0","id":1,"resu'); return; }
    if (how === "abort") { r.setHeader("content-length", 1000); r.write('{"jsonrpc":"2.0","id":1,"resu'); await sleep(30); r.socket.destroy(); return; }
    if (m === "sendTransaction") { n.sends.push([now(), x.params[0]]); return say({ result: "sig" + x.params[0].slice(0, 20) }); }
    if (m === "getMultipleAccounts") return say({ result: { context: ctx, value: x.params[0].map(val) } }); if (m === "getAccountInfo") return say({ result: { context: ctx, value: val(x.params[0]) } });
    if (m === "getProgramAccounts") { const v = [...n.acc].filter(([, a]) => a.owner === x.params[0]).map(([pubkey, account]) => ({ pubkey, account })); return say({ result: x.params[1]?.withContext ? { context: ctx, value: v } : v }); }
    if (m === "getLatestBlockhash") return say({ result: { context: ctx, value: { blockhash: "HTTPHASH", lastValidBlockHeight: 1 } } }); if (m === "getSlot") return say({ result: ctx.slot }); say({ result: null }); }); });
  const wss = new Server({ server: srv }); let ids = 1; const subs = [];
  wss.on("connection", (w) => { if (n.wsMode === "refuse") return w.terminate(); n.socks.add(w); w.on("close", () => n.socks.delete(w)); w.on("message", (d) => { const q = JSON.parse(d), id = ids++; if (n.wsMode === "refuse-accounts" && q.method !== "slotsUpdatesSubscribe" && !JSON.stringify(q.params).includes(HASHES)) return w.send(JSON.stringify({ jsonrpc: "2.0", id: q.id, error: { code: -32603, message: "refused" } }));
    subs.push({ w, id, m: q.method, k: q.params?.[0] }); w.send(JSON.stringify({ jsonrpc: "2.0", id: q.id, result: id })); }); });
  n.note = (key_, a) => { for (const s of subs) if (s.w.readyState === 1 && n.wsMode !== "mute") { if (s.m === "programSubscribe" && a.owner === s.k) s.w.send(JSON.stringify({ jsonrpc: "2.0", method: "programNotification", params: { subscription: s.id, result: { context: { slot: n.slot }, value: { pubkey: key_, account: a } } } })); if (s.m === "accountSubscribe" && s.k === key_) s.w.send(JSON.stringify({ jsonrpc: "2.0", method: "accountNotification", params: { subscription: s.id, result: { context: { slot: n.slot }, value: a } } })); } };
  n.write = (k, text, owner = PROG) => { const a = { data: [Buffer.from(text).toString("base64"), "base64"], owner, lamports: 1000, executable: false, rentEpoch: 0, space: Buffer.byteLength(text) }; n.acc.set(k, a); n.note(k, a); };
  n.close = (k) => n.acc.delete(k); // a real node tells a program subscription nothing when an account of the program is closed (owner becomes System)
  const tick = setInterval(() => { n.slot++; for (const s of subs) { if (s.w.readyState !== 1) continue; if (s.m === "accountSubscribe" && s.k === HASHES && n.wsMode !== "silent") s.w.send(JSON.stringify({ jsonrpc: "2.0", method: "accountNotification", params: { subscription: s.id, result: { context: { slot: n.slot }, value: { data: [Buffer.alloc(48, n.slot % 250).toString("base64"), "base64"] } } } })); if (s.m === "slotsUpdatesSubscribe") s.w.send(JSON.stringify({ jsonrpc: "2.0", method: "slotsUpdatesNotification", params: { subscription: s.id, result: { type: "optimisticConfirmation", slot: n.slot } } })); } }, 400);
  n.cut = () => n.socks.forEach((w) => w.terminate()); n.down = () => new Promise((r) => { clearInterval(tick); n.cut(); srv.closeAllConnections(); srv.close(r); }); n.httpDown = () => { n.gone = true; srv.closeAllConnections(); srv.close(); };
  await new Promise((r) => srv.listen(p, "127.0.0.1", r)); return n;
}
export async function rpc(p, method, params, ms = 40_000, label = "") { const t = now(); try { const r = await fetch(`http://127.0.0.1:${p}/${label}`, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), signal: AbortSignal.timeout(ms) }); const j = await r.json(); return { ms: now() - t, ...j }; } catch (e) { return { ms: now() - t, hang: e.name === "TimeoutError", fail: e.name }; } }
