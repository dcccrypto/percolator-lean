import { pair, fill } from "./tx.mjs";
const A = pair(), B = pair(), C = pair(), med = (v) => [...v].sort((a, b) => a - b)[v.length >> 1];
async function row(ver, kind, rate, closesPart = 0.5, N = 150) {
  const { Posts } = await import(`./${ver}/posts.mjs`); let seed = 7, serial = 3e5; const rnd = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648);
  const w = { t: 1000 }, p = new Posts({ cap: 30, burst: 60, now: () => w.t }); let held = [], sure = [], todo = []; const out = new Map(), dead = new Set();
  const hand = (raw, life) => { held.push([raw, w.t + life]); p.hand(raw); };
  const run = (ms) => { for (const end = w.t + ms; w.t < end; ) { w.t += 10; p.slot = 1000 + Math.floor(w.t / 400);
    if (rnd() < (rate - 2.5) / 100) { hand(fill({ seat: 5000 + ((rnd() * 1000) | 0), n: ++serial, close: rnd() < closesPart, by: [A, B] }), 2300); if (rnd() < 0.32) p.read(700).catch(() => {}); }
    todo = todo.filter(([at, f]) => (at <= w.t ? (f(), false) : true)); sure = sure.filter(([at, raw, sig]) => (at <= w.t ? (p.confirmed(sig, null), (held = held.filter(([x]) => x !== raw)), false) : true));
    if (w.t % 1000 === 0) p.clean(); if (w.t % 150 === 0) { held = held.filter(([, e]) => e > w.t); for (const [x] of held) p.hand(x); }
    if (w.t % 100 === 0) { const q = p.question(); if (q.length) p.read(5000, 2).then(() => { const at = w.t; for (const k of q) p.status(k, null, at); }, () => {}); }
    for (let x; (x = p.next()); ) { p.out()(); if (!x.fill) continue; const raw = x.fill.raw, v = out.get(raw) ?? []; v.push(w.t); out.set(raw, v); if (v.length === 1 && !dead.has(raw)) sure.push([w.t + 1000, raw, x.fill.sig]); } } };
  run(10_000); const res = [];
  for (let i = 0; i < N; i++) { const n = ++serial, seat = 1 + (i % 30), mk = (by, salt) => fill({ seat, n, close: true, by, salt }); let good, t0;
    if (kind === "none") { good = mk([A, B], 5); t0 = w.t; hand(good, 3100); }
    else { const bad = mk([C, A], 1); dead.add(bad); hand(bad, 4000); good = mk(kind === "same" ? [A, C] : [A, B], 5); t0 = w.t + 900; todo.push([t0, () => hand(good, 3100)]); }
    res.push([good, t0]); run(400); if (i % 10 === 0) await null; }
  run(5000); const got = res.map(([g, t0]) => out.get(g)?.[0] - t0).filter(Number.isFinite);
  return `${ver.padEnd(5)} ${kind.padEnd(5)} ${String(rate).padStart(2)}/s closes ${closesPart}: posted ${got.length}/${N}, middle ${med(got)} ms, over 1 s ${got.filter((x) => x > 1000).length}, worst ${got.length ? Math.max(...got) : "-"}`;
}
for (const rate of [8, 14, 20, 25, 30]) for (const kind of ["none", "same", "other"]) for (const ver of ["live", "head", "new"]) console.log(await row(ver, kind, rate));
