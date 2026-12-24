// e2e/speed/measure.ts
import fs from "node:fs";
import { WebSocket } from "ws";
import { Connection, Keypair as Keypair2, PublicKey as PublicKey3 } from "@solana/web3.js";

// client/orders.ts
import { Ed25519Program, PublicKey as PublicKey2, SYSVAR_INSTRUCTIONS_PUBKEY, SystemProgram as SystemProgram2, TransactionInstruction as TransactionInstruction2 } from "@solana/web3.js";

// client/risk.ts
import { PublicKey, TransactionInstruction, SystemProgram } from "@solana/web3.js";
var RC_SEED = Buffer.from("plrc");
var REC_SEED = Buffer.from("plrt");
var CFG_SEED = Buffer.from("plrk");
var U64_MAX = (1n << 64n) - 1n;
var MREC = { size: 272, magic: 1380797520, splitBump: 4, market: 40, creator: 72, splitSeed: Buffer.from("lspl") };

// client/orders.ts
var words = (...x) => {
  const b = Buffer.alloc(8 * x.length);
  x.forEach((v, i) => b.writeBigUInt64LE(v, 8 * i));
  return b;
};
var SEAT_SIZE = 200;
var SEAT_SEED = Buffer.from("seat");
var ORDER_TAG = Buffer.from("PLORDER1");
function orderMessage(o) {
  if (o.worst <= 0n) throw new RangeError("order: say the worst price");
  return Buffer.concat([ORDER_TAG, o.seat.toBuffer(), words(o.seq, o.qty, o.worst, (o.buys ? 1n : 0n) | (o.reduceOnly ? 2n : 0n), o.madeSlot, o.lastSlot)]);
}
var signOrderIx = (key, o) => Ed25519Program.createInstructionWithPrivateKey({ privateKey: key.secretKey, message: orderMessage(o) });
function parseSeat(b) {
  if (b.length !== SEAT_SIZE || b.readUInt32LE(0) !== 1414745168 || b[5] !== 1) throw new Error("not a seat");
  const k2 = (i) => new PublicKey2(b.subarray(i, i + 32)), u = (i) => b.readBigUInt64LE(i);
  return { bump: b[4], asked: b[6] === 1, seq: u(8), wallet: k2(16), rcfg: k2(48), portfolio: k2(80), key: k2(112), keyEnd: u(144), askQty: u(152), askWorst: u(160), askSlot: u(168), askTime: u(176) };
}

// e2e/speed/measure.ts
var w = JSON.parse(fs.readFileSync(`${process.env.DIR}/world.json`, "utf8"));
var N = Number(process.env.N ?? 100);
var net = Number(process.env.NET ?? 0);
var pk = (s) => new PublicKey3(s);
var now = () => performance.timeOrigin + performance.now();
var sleep = (ms2) => new Promise((r) => setTimeout(r, ms2));
var conn = new Connection(process.env.RPC, { commitment: "processed", wsEndpoint: process.env.WSS });
var down = Number(process.env.DOWN ?? -1);
var slot = 0n;
var slotAt = 0;
var slots = 0;
var t0 = now();
conn.onSlotChange((s) => {
  slot = BigInt(s.slot);
  slotAt = now();
  slots++;
});
var socks = await Promise.all(process.env.SERVERS.split(",").filter((_, i) => i !== down).map((u) => new Promise((r, no) => {
  const s = new WebSocket(u);
  s.on("open", () => r(s));
  s.on("error", no);
})));
var rows = [];
var hears = /* @__PURE__ */ new Map();
socks.forEach((s) => s.on("message", (d) => {
  const x = JSON.parse(String(d));
  setTimeout(() => hears.get(x.id ?? "no")?.(x), net);
}));
var seats = w.seats.map((s) => ({ ...s, kp: Keypair2.fromSecretKey(Uint8Array.from(s.key)), at: pk(s.seat), long: false, seq: 0n, seen: /* @__PURE__ */ new Map() }));
for (const s of seats) {
  conn.onAccountChange(s.at, (a, c) => {
    const x = parseSeat(a.data);
    setTimeout(() => {
      if (!s.seen.has(`${x.seq}`)) {
        s.seen.set(`${x.seq}`, now());
        s.slot = c.slot;
      }
    }, net);
  }, "processed");
  s.seq = parseSeat((await conn.getAccountInfo(s.at, "processed")).data).seq;
  for (const k2 of socks) k2.send(JSON.stringify({ t: "hello", seat: s.seat, portfolio: s.portfolio }));
}
while (!slot) await sleep(20);
await sleep(1500);
var PAR = Number(process.env.PAR ?? 4);
var one = async (i, s) => {
  const press = now(), o = { seat: s.at, seq: s.seq, qty: s.long ? (1n << 64n) - 1n : 1000000n, worst: s.long ? 1n : 200000000n, buys: !s.long, reduceOnly: s.long, madeSlot: slot, lastSlot: slot + 20n }, ix = signOrderIx(s.kp, o), sig = Buffer.from(ix.data.subarray(48, 112)), signed = now(), id = `${s.seat}/${s.seq}`, r = { i, kind: s.long ? "close" : "open", sign: signed - press };
  const msg = JSON.stringify({ t: "order", key: s.kp.publicKey.toBase58(), sig: sig.toString("base64"), order: orderMessage(o).toString("base64"), portfolio: s.portfolio }), sent = new Promise((ok) => hears.set(id, ok));
  hears.set("no", (x2) => console.log(JSON.stringify(x2)));
  setTimeout(() => socks.forEach((k2) => k2.send(msg)), net);
  const next = `${s.seq + 1n}`, end = press + 8e3;
  while (!s.seen.has(next) && now() < end) await sleep(1);
  if (!s.seen.has(next)) {
    r.lost = 1;
    rows.push(r);
    s.seq = parseSeat((await conn.getAccountInfo(s.at, "processed")).data).seq;
    return;
  }
  const x = await Promise.race([sent, sleep(500)]), st = x?.steps ?? {};
  Object.assign(r, { arrive: st.arrived - signed, price: st.priced - st.arrived, cosign: st.signed - st.priced, send: st.sent - st.signed, land: s.seen.get(next) - st.sent, total: s.seen.get(next) - press, by: x?.by, slots: s.slot - Number(o.madeSlot) });
  rows.push(r);
  s.seq += 1n;
  s.long = !s.long;
};
var k = 0;
await Promise.all(Array.from({ length: PAR }, async (_, j) => {
  while (k < N) {
    const i = k++;
    await one(i, seats[j + PAR * (Math.floor(i / PAR) % Math.floor(seats.length / PAR))]);
    await sleep(50 + Math.random() * 300);
  }
}));
var good = rows.filter((r) => !r.lost);
var q = (f, p) => {
  const v = good.map((r) => r[f]).filter((x) => Number.isFinite(x)).sort((a, b) => a - b);
  return v.length ? v[Math.min(v.length - 1, Math.floor(p * v.length))] : NaN;
};
var ms = (t0_) => now() - t0_;
console.log(`${process.env.LABEL ?? ""} | ${good.length} filled, ${rows.length - good.length} lost | slot ${(ms(t0) / slots).toFixed(0)} ms | added delay ${net} ms each way | load ${(await import("node:os")).loadavg()[0].toFixed(0)}`);
for (const f of ["sign", "arrive", "price", "cosign", "send", "land", "total"]) console.log(`${f.padEnd(8)} median ${q(f, 0.5).toFixed(1).padStart(7)}  95 % ${q(f, 0.95).toFixed(1).padStart(7)}  max ${q(f, 1).toFixed(1).padStart(7)} ms`);
fs.appendFileSync(`${process.env.DIR}/rows.jsonl`, good.map((r) => JSON.stringify({ label: process.env.LABEL, ...r })).join("\n") + "\n");
process.exit(rows.length - good.length ? 1 : 0);
