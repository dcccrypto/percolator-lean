/**
 * Press to filled, on a real chain: N orders one after another (open, then close, each on its own seat), each signed once and sent to the three price servers.
 * Every step is timed on this machine's clock. NET: ms of one-way delay added between trader and servers and between chain and trader.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import WebSocket from "ws";
import { Connection, Keypair, PublicKey } from "@solana/web3.js";
import * as ord from "../../client/orders.js";
const w = JSON.parse(fs.readFileSync(`${process.env.DIR}/world.json`, "utf8")), N = Number(process.env.N ?? 100), net = Number(process.env.NET ?? 0), pk = (s: string) => new PublicKey(s), pool = w.markets[0].pool.cfg, prog = pk(w.markets[0].pool.program), now = () => performance.timeOrigin + performance.now(), sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
const conn = new Connection(process.env.RPC!, { commitment: "processed", wsEndpoint: process.env.WSS }), down = Number(process.env.DOWN ?? -1); let slot = 0n, slotAt = 0, slots = 0; const t0 = now(); conn.onSlotChange((s) => { slot = BigInt(s.slot); slotAt = now(); slots++; });
const socks = await Promise.all((process.env.SERVERS!).split(",").filter((_, i) => i !== down).map((u) => new Promise<WebSocket>((r, no) => { const s = new WebSocket(u); s.on("open", () => r(s)); s.on("error", no); })));
type Row = Record<string, number | string>; const rows: Row[] = [], hears = new Map<string, (x: any) => void>(); socks.forEach((s) => s.on("message", (d) => { const x = JSON.parse(String(d)); setTimeout(() => hears.get(x.id ?? "no")?.(x), net); }));
const seats = w.seats.map((s: any) => ({ ...s, kp: Keypair.fromSecretKey(Uint8Array.from(s.key)), at: pk(s.seat), long: false, seq: 0n, seen: new Map<string, number>() }));
for (const s of seats) { conn.onAccountChange(s.at, (a, c) => { const x = ord.seatFields(prog, a as any); setTimeout(() => { if (!s.seen.has(`${x.seq}`)) { s.seen.set(`${x.seq}`, now()); s.slot = c.slot; } }, net); }, "processed"); s.seq = ord.seatFields(prog, (await conn.getAccountInfo(s.at, "processed"))! as any).seq; for (const k of socks) k.send(JSON.stringify({ t: "hello", pool, seat: s.seat, portfolio: s.portfolio })); }
while (!slot) await sleep(20); await sleep(1500);
const PAR = Number(process.env.PAR ?? 4), one = async (i: number, s: any) => {
  const press = now(), o: ord.Order = { seat: s.at, seq: s.seq, qty: s.long ? (1n << 64n) - 1n : 1_000_000n, worst: s.long ? 1n : 200_000_000n, buys: !s.long, reduceOnly: s.long, madeSlot: slot, lastSlot: slot + 25n }, ix = ord.signOrderIx(s.kp, o), sig = Buffer.from(ix.data.subarray(48, 112)), signed = now(), id = `${s.seat}/${s.seq}`, r: Row = { i, kind: s.long ? "close" : "open", sign: signed - press };
  const msg = JSON.stringify({ t: "order", pool, key: s.kp.publicKey.toBase58(), sig: sig.toString("base64"), order: ord.orderMessage(o).toString("base64"), portfolio: s.portfolio }), heard: string[] = [], sent = new Promise<any>((ok) => hears.set(id, (x) => { heard.push(`${x.t}${x.by ?? ""} ${(now() - press).toFixed(0)}`); if (x.t === "no") console.log(JSON.stringify(x)); if (x.t === "done") r.done = now() - press; if (x.t === "failed") console.log(JSON.stringify(x)); if (x.steps) ok(x); })); 
  setTimeout(() => socks.forEach((k) => k.send(msg)), net); const next = `${s.seq + 1n}`, end = press + 8000; while (!s.seen.has(next) && now() < end) await sleep(1);
  if (!s.seen.has(next)) { console.log("lost", id.slice(-14), heard.join(", "), "seq now", `${ord.seatFields(prog, (await conn.getAccountInfo(s.at, "processed"))! as any).seq}`); r.lost = 1; rows.push(r); s.seq = ord.seatFields(prog, (await conn.getAccountInfo(s.at, "processed"))! as any).seq; return; }
  const x = await Promise.race([sent, sleep(500)]), st = x?.steps ?? {}; Object.assign(r, { arrive: st.arrived - signed, price: st.priced - st.arrived, cosign: st.signed - st.priced, send: st.sent - st.signed, land: s.seen.get(next)! - st.sent, total: s.seen.get(next)! - press, by: x?.by, slots: s.slot - Number(o.madeSlot) }); rows.push(r); s.seq += 1n; s.long = !s.long;
};
let k = 0; await Promise.all(Array.from({ length: PAR }, async (_, j) => { while (k < N) { const i = k++; await one(i, seats[j + PAR * (Math.floor(i / PAR) % Math.floor(seats.length / PAR))]); await sleep(50 + Math.random() * 300); } }));
const good = rows.filter((r) => !r.lost), q = (f: string, p: number) => { const v = good.map((r) => r[f] as number).filter((x) => Number.isFinite(x)).sort((a, b) => a - b); return v.length ? v[Math.min(v.length - 1, Math.floor(p * v.length))] : NaN; }, ms = (t0_: number) => (now() - t0_);
console.log(`${process.env.LABEL ?? ""} | ${good.length} filled, ${rows.length - good.length} lost | slot ${(ms(t0) / slots).toFixed(0)} ms | added delay ${net} ms each way | load ${(await import("node:os")).loadavg()[0].toFixed(0)}`);
for (const f of ["sign", "arrive", "price", "cosign", "send", "land", "total", "done"]) console.log(`${f.padEnd(8)} median ${q(f, 0.5).toFixed(1).padStart(7)}  95 % ${q(f, 0.95).toFixed(1).padStart(7)}  max ${q(f, 1).toFixed(1).padStart(7)} ms`);
fs.appendFileSync(`${process.env.DIR}/rows.jsonl`, good.map((r) => JSON.stringify({ label: process.env.LABEL, ...r })).join("\n") + "\n"); process.exit(rows.length - good.length ? 1 : 0); void crypto; void slotAt;
