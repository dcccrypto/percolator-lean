import { generateKeyPairSync, sign } from "node:crypto";
const [,, which, mode] = process.argv; const { Posts } = await import(`./posts-${which}.mjs`);
const key = () => { const k = generateKeyPairSync("ed25519"); return { key: k.privateKey, pub: k.publicKey.export({ format: "der", type: "spki" }).subarray(12) }; }, A = key(), B = key(), C = key();
const fill = (seat, n, close, by, salt) => { const o = Buffer.alloc(96); o.write("PLORDER1", 0); o.writeUInt32LE(seat, 8); o.writeUInt32LE(n, 40); o[64] = close ? 2 : 1; const text = Buffer.concat([Buffer.from([0x80, by.length, 0, 1, by.length + 1]), ...by.map((x) => x.pub), Buffer.alloc(32, 9), Buffer.alloc(32, salt + 1), Buffer.from([1, by.length, 0, o.length]), o, Buffer.from([0])]); return Buffer.concat([Buffer.from([by.length]), ...by.map((x) => sign(null, text, x.key)), text]).toString("base64"); };
const rnd = (s) => () => { s = (s + 0x6d2b79f5) | 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
async function run({ rate, drop, told, other, seed, secs = 40, SLOT = +(process.env.SLOT ?? 400), reads = 0.3, close = 0.5 }) {
  let now = 0; const r = rnd(seed), p = new Posts({ cap: 30, burst: 60, now: () => now }), due = new Map(), at = (t, f) => { const k = Math.max(now + 10, Math.ceil(t / 10) * 10); (due.get(k) ?? due.set(k, []).get(k)).push(f); };
  const gone = new Set(); for (let s = 0; s < (secs + 12) * 1000 / SLOT; s++) if (r() < drop / 2) for (let k = 0, n = 1 + Math.floor(r() * 3); k < n; k++) gone.add(s + k);
  const orders = [], raws = new Map(); let calls = 0;
  for (let t = 0, n = 0; t < secs * 1000; n++) { t += (-Math.log(1 - r()) * 1000) / rate; const o = { n, close: r() < close, t }; orders.push(o);
    at(t, () => { const end = Math.floor(now / SLOT) + 10; o.end = end; const send = (salt) => { const raw = fill(1 + n % 150, n + 1, o.close, salt && other ? [A, C] : [A, B], salt), f = { o, raw, sig: null }; raws.set(raw, f); let i = 0;
      const go = () => { if (Math.floor(now / SLOT) > end || o.sure) return; if (!o.seen || ++i % 6 === 0) f.sig = p.hand(raw) || f.sig; at(now + 150, go); }; go(); };
      if (r() < reads) p.read(5000, o.close ? 1 : false).catch(() => {}); send(0); const more = (k) => at(now + 900, () => { if (o.seen || Math.floor(now / SLOT) + 2 > end) return; p.read(5000, o.close ? 1 : false).catch(() => {}); send(k); more(k + 1); }); more(1); }); }
  const lands = new Map();
  for (; now < secs * 1000 + 8000; now += 10) { for (const f of due.get(now) ?? []) f(); due.delete(now); const slot = Math.floor(now / SLOT); p.slot = 1000 + slot;
    if (now % 100 === 0) { const q = p.question(); if (q.length) p.read(5000, 2).then(() => { const asked = now; at(now + 60, () => q.forEach((k) => { const f = lands.get(k); p.status(k, f && (!f.lostAt || now < f.lostAt) ? { confirmationStatus: "processed", err: null } : null, asked); })); }, () => {}); }
    for (let x; (x = p.next()); ) { calls++; at(now + 40, p.out()); if (!x.fill) continue; const f = raws.get(x.fill.raw), o = f.o; at(now + 400, () => { const s = Math.floor(now / SLOT); if (o.ok || o.lands > s || s > o.end) return;
      if (gone.has(s)) { if (told && !o.told1) { o.seen = true; o.told1 = true; lands.set(f.sig, { lostAt: now + 500 }); } return; } o.ok = true; o.at = now; o.seen = true; lands.set(f.sig, {}); at(now + 500, () => { o.sure = true; p.confirmed(f.sig, null); }); }); }
    if (now % 1000 === 0) p.clean(); await null; await null; }
  const v = (c) => orders.filter((o) => o.close === c), l = (c) => v(c).filter((o) => !o.ok).length, w = (c) => v(c).filter((o) => o.ok).map((o) => o.at - o.t).sort((a, b) => a - b);
  return { c: [l(true), v(true).length], o: [l(false), v(false).length], calls, n: orders.length, p95c: w(true)[Math.floor(w(true).length * 0.95)], p95o: w(false)[Math.floor(w(false).length * 0.95)] };
}
const cases = mode === "none" ? [[0, 0, 0]] : [[0.2, 1, 0], [0.2, 0, 0], [0.2, 0, 1]];
for (const [drop, told, other] of cases) for (const rate of [8, 14, 16, 18, 20, 22, 25]) { const s = { c: [0, 0], o: [0, 0], calls: 0, n: 0, pc: 0, po: 0 }; for (let seed = 1; seed <= 4; seed++) { const x = await run({ rate, drop, told, other, seed }); for (const k of ["c", "o"]) { s[k][0] += x[k][0]; s[k][1] += x[k][1]; } s.calls += x.calls; s.n += x.n; s.pc = Math.max(s.pc, x.p95c); s.po = Math.max(s.po, x.p95o); }
  console.log(`${which} drop ${drop} ${told ? "news-then-gone" : "no-news"} ${other ? "retry-other-pair" : "retry-same-pair"} ${rate}/s closes lost ${s.c.join("/")} openings lost ${s.o.join("/")} calls/order ${(s.calls / s.n).toFixed(2)} p95 ms close ${Math.round(s.pc)} open ${Math.round(s.po)}`); }
