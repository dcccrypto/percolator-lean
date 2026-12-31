// Plays the real `Answers` at random and writes down what it was asked and what it then held, for Replay.lean:  tsx trace.ts <folder of orders-server> <seed> <runs> > trace.txt
import * as crypto from "node:crypto"; import { createRequire } from "node:module"; import path from "node:path"; import { pathToFileURL } from "node:url";
const dir = path.resolve(process.argv[2]), need = createRequire(path.join(dir, "x.js")), { Keypair } = need("@solana/web3.js") as any;
void (async () => {
  const { Answers, No, accept, idOf } = await import(pathToFileURL(path.join(dir, "rules.ts")).href) as any, ord = await import(pathToFileURL(path.join(dir, "../client/orders.ts")).href) as any;
  let x = Number(process.argv[3]) >>> 0; const rnd = (n: number) => { x = (Math.imul(x ^ (x >>> 15), 2246822519) + 0x9e3779b9) >>> 0; let t = x; t = Math.imul(t ^ (t >>> 13), 3266489917) >>> 0; return ((t ^ (t >>> 16)) >>> 0) % n; };
  const who = Keypair.generate(), lead = Keypair.generate(), key = (k: any) => crypto.createPrivateKey({ key: Buffer.concat([Buffer.from("302e020100300506032b657004220420", "hex"), Buffer.from(k.secretKey.subarray(0, 32))]), format: "der", type: "pkcs8" }), pk = key(who), lk = key(lead);
  const seat = Keypair.generate().publicKey, portfolio = Keypair.generate().publicKey, no = new No("busy", ""), out: string[] = [], KIND: Record<string, number> = {};
  for (let run = 0; run < Number(process.argv[4]); run++) {
    let chain = 1000n + BigInt(rnd(50)), slot = chain - BigInt(rnd(3)), now = 1_000_000, start = slot + 14n, tx = 0; const most = 2 + rnd(6), mk = () => new Answers(start, most, 1e9); let a = mk(); const orders: any[] = [], signed: { seen: bigint; made: bigint }[] = [], told: bigint[] = [];
    chain += 15n; const names = new Map<any, number>(); out.push(`I ${chain} ${slot} ${now} ${start}`);
    const digest = () => { const nm = (s: any) => names.get(s.o), e = [...a.open.values()][0], h = (x: any) => `${nm(x.s)}[${x.out.map((g: any) => g.msg.readUInt32LE(0)).join(" ")}]`; if (a.open.size > 1) throw new Error("one number"); const b = [...a.buried.entries()].map(([k, v]: any) => `${bySlot.get(k)}:${v.gave ? 1 : 0}`).join(" "); return `${e ? `${h(e)} ${e.dead ? 1 : 0} ${e.gave ? 1 : 0} ${e.before ? h(e.before) : "-"}` : "-"} | ${b}`; };
    const bySlot = new Map<string, number>(), whole = (s: any) => `${ord.orderMessage(s.o).toString("base64")}/${s.key.toBase58()}/${s.portfolio.toBase58()}`;
    const say = (op: string) => { KIND[op[0]] = (KIND[op[0]] ?? 0) + 1; out.push(op, "= " + digest()); }, show = (s: any) => `${names.get(s.o)} ${s.o.madeSlot} ${s.o.lastSlot}`;
    const order = () => { if (orders.length && rnd(3)) { const s = orders[rnd(Math.min(orders.length, 4)) + Math.max(0, orders.length - 4)]; return rnd(2) ? s : { ...s }; }
      const made = slot + BigInt(rnd(8) ? rnd(3) - 1 : rnd(14) - 4), o = { seat, seq: 7n, qty: BigInt(orders.length + 1), worst: 1n, buys: true, madeSlot: made, lastSlot: made + BigInt(rnd(12) ? 1 + rnd(8) : 0) }, s = { key: who.publicKey, sig: crypto.sign(null, ord.orderMessage(o), pk), o, portfolio }; names.set(o, orders.length); bySlot.set(whole(s), orders.length); orders.push(s); return s; };
    const ahead = () => { slot = chain - BigInt(rnd(3)); say(`H ${slot}`); }; ahead();
    for (let i = 0; i < 60; i++) {
      const w = rnd(108);
      if (w < 14) { const k = rnd(4); chain += BigInt(k); say(`C ${k}`); }
      else if (w < 30) { const v = slot + BigInt(rnd(5)); if (v <= chain) { slot = v; say(`H ${v}`); } }
      else if (w < 38) { now += rnd(5) ? rnd(3000) : 60_000; say(`T ${now}`); }
      else if (w < 58) { const s = order(), room = a.buried.size < 2 * most; a.take && (() => { try { a.take(s, now, slot).catch(() => {}); } catch {} })(); say(`K ${show(s)} ${room ? 1 : 0}`); }
      else if (w < 68) { const s = order(), room = a.buried.size < most; await accept(a, s, async () => { throw no; }, () => now, () => slot).catch(() => {}); say(`B ${show(s)} ${room ? 1 : 0}`); }
      else if (w < 76) { const s = order(); a.refuse(s, no); say(`R ${show(s)}`); }
      else if (w < 88) { const e = [...a.open.values()][0]; if (e && !e.dead) { const hi = slot + 2n, lo = e.s.o.madeSlot; if (hi >= lo) { const seen = lo + BigInt(rnd(Number(hi - lo) + 1)), msg = Buffer.alloc(4); msg.writeUInt32LE(++tx, 0); a.sign(idOf(e.s.o), { msg, lead: lead.publicKey, seen, at: now }); signed.push({ seen, made: lo }); say(`S ${tx} ${seen}`); } } }
      else if (w < 91) { if (tx) { const k = 1 + rnd(tx), msg = Buffer.alloc(4); msg.writeUInt32LE(k, 0); if (orders.length) a.fell(idOf(orders[0].o), crypto.sign(null, msg, lk)); say(`F ${k}`); } }
      else if (w < 95) { a.clean(slot, now); say("L"); }
      else if (w < 96) { const v = chain - BigInt(rnd(4)); if (signed.every((g) => g.seen <= v + 4n) && told.every((m) => m <= v + 14n)) { slot = v; start = v + 14n; a = mk(); say(`Z ${v}`); chain += 16n; say("C 16"); ahead(); } }
      else if (w >= 100) { const e = [...a.open.values()][0]; if (e && rnd(2)) { a.refuse(e.s, no); say(`R ${show(e.s)}`); } }
      else if (orders.length) { const s = order(), y = a.never(s); if (y) told.push(s.o.madeSlot); say(`N ${show(s)} ${y ? 1 : 0}`); }
    }
  }
  console.log(out.join("\n")); console.error(JSON.stringify(KIND), out.length);
})();
