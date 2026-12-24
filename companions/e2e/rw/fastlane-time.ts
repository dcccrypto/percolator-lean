/** How far behind the exchange the mark is: real ticks, the real programs, a virtual clock (so the machine's load does not count). TICKS: file of (ms, price) pairs; RUNS: "lane:every:limit:slotMs,.."
 *  lane pair (two pushers, at most one transaction a slot) or core (a Pyth update and the crank in one transaction, at most one a second); every: bps between price and mark that make it send, 0 = every slot. */
import fs from "node:fs";
// @ts-ignore a directory chosen by run.sh
import { FastWorld } from "@litesvm/fastworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";

const E = process.env, SEE = Number(E.SEE ?? 60), SEND = Number(E.SEND ?? 120), KNOW = Number(E.KNOW ?? 100), PYTH = Number(E.PYTH ?? 800), SPAN = Number(E.SPAN_S ?? 900) * 1000, GAP = Number(E.GAP_MS ?? 4000), STEP = 10;
const raw = fs.readFileSync(E.TICKS!), D = new Float64Array(raw.buffer.slice(raw.byteOffset, raw.byteOffset + raw.length)), N = D.length / 2, T = (i: number) => D[2 * i], X = (i: number) => D[2 * i + 1];
/** ticks are read forwards only: one cursor for each delay */
const reader = () => { let i = 0; return (t: number) => { while (i + 1 < N && T(i + 1) <= t) i++; return { p: X(i), at: T(i) }; }; };
const q = (xs: number[], p: number) => { const s = [...xs].sort((a, b) => a - b); return s.length ? s[Math.min(s.length - 1, Math.floor(p * s.length))] : NaN; }, e6 = (x: number) => BigInt(Math.round(x * 1e6)), bps = (a: number, b: number) => (Math.abs(a - b) / b) * 1e4;
for (const run of E.RUNS!.split(",")) {
  const [lane, ev, lim, sl] = run.split(":"), every = Number(ev), S = Number(sl), W: any = new FastWorld(), P0 = e6(X(0)), p = W.pool_(20_000n * U, { maxMoveBps: BigInt(lim) }, undefined, P0);
  for (const i of [0, 1]) { const s = W.sneak(p, W.owner(5000n * U), i === 0, U / 100n); if (!s.ok) throw new Error(`seed ${s.code}`); }
  W.enable(p.src, 100n); W.wait(5); W.post(p.src, P0); W.plain(p); const s0 = W.slot + 5n, t0 = W.ts + 5n; let mark = Number(W.mark(p)) / 1e6;
  const seen = reader(), now = reader(), pyth = reader(), queue: { land: number; at: number; price: number; slot: number; core: boolean }[] = [], known: { t: number; m: number }[] = [{ t: -1e9, m: mark }]; let k = 0, lastSent = -1, sentAt = 0, lastSec = -1, txs = 0, cores = 0, refused = 0, lastAnchor = { t: 0, p: X(0) };
  const lat: number[] = [], gaps: number[] = [], err: number[] = [], fresh = new Set<number>(); let open = -1, far20 = 0, samples = 0;
  for (let t = 0; t < SPAN; t += STEP) {
    while (queue.length && queue[0].land <= t) { // the leader runs it
      const x = queue.shift()!, slot = Math.floor(x.land / S); W.clock(s0 + BigInt(slot), t0 + BigInt(Math.floor(x.land / 1000)));
      if (x.core) { W.post(p.src, e6(x.price), { ts: t0 + BigInt(Math.floor(x.at / 1000)) }); const s = W.plain(p); if (!s.ok) refused++; else fresh.add(slot); }
      else { const s = W.fast(p, e6(x.price), { slot: s0 + BigInt(x.slot), ms: t0 * 1000n + BigInt(Math.round(x.at)) }); if (!s.ok) refused++; else fresh.add(slot); }
      const m = Number(W.mark(p)) / 1e6; lat.push(x.land - x.at); if (m !== mark) { mark = m; known.push({ t: x.land + KNOW, m }); }
    }
    while (k + 1 < known.length && known[k + 1].t <= t) k++;
    const cur = now(t).p, d = bps(mark, cur); if (t % 100 === 0) { samples++; err.push(d); if (d > 20) far20++; } if (d > 5 && open < 0) open = t; if (d <= 5 && open >= 0) { gaps.push(t - open); open = -1; }
    if (lane === "pair") {
      const a = seen(t - SEE), sl_ = Math.floor((t - KNOW / 2) / S), gap = bps(known[k].m, a.p); // the slot notice comes a little later
      if (sl_ > lastSent && (every === 0 || gap >= every || t - sentAt >= GAP)) { lastSent = sl_; sentAt = t; txs++; queue.push({ land: t + SEND, at: t - SEE, price: a.p, slot: Math.max(0, sl_), core: false }); }
      if (t - lastAnchor.t >= 15_000 || (t - lastAnchor.t >= 1000 && bps(a.p, lastAnchor.p) >= 20)) { lastAnchor = { t, p: a.p }; cores++; W.post(p.src, e6(a.p), { ts: t0 + BigInt(Math.floor(Math.max(0, t - PYTH) / 1000)) }); }
    } else {
      const sec = Math.floor((t - PYTH) / 1000); if (sec > lastSec && sec >= 0) { lastSec = sec; const a = pyth(sec * 1000); if (every === 0 || bps(known[k].m, a.p) >= every || t - sentAt >= GAP) { sentAt = t; cores++; queue.push({ land: t + SEND, at: sec * 1000, price: a.p, slot: 0, core: true }); } }
    }
  }
  const day = 86_400_000 / SPAN, sol = (txs * 10_000 + cores * 5_000) / 1e9 * day, f = (x: number, n = 0) => x.toFixed(n);
  console.log(`NUM ${E.TAG ?? ""}\t${lane}\t${every === 0 ? (lane === "pair" ? "every slot" : "every second") : `${every} bps`}\tlimit ${lim}\t${S} ms\tprice age when it lands ${f(q(lat, 0.5))}/${f(q(lat, 0.95))}/${f(q(lat, 1))} ms\tgaps over 5 bps: ${gaps.length}, last ${f(q(gaps, 0.5))}/${f(q(gaps, 0.95))}/${f(q(gaps, 1))} ms\tmean gap ${f(err.reduce((a, b) => a + b, 0) / err.length, 2)} bps, p99 ${f(q(err, 0.99), 1)}\tover 20 bps ${f((100 * far20) / samples, 2)} %\tfresh slots ${f((100 * fresh.size * S) / SPAN)} %\tsends/s ${f(((txs + cores) * 1000) / SPAN, 2)}\t${f(sol, 2)} SOL/day\trefused ${refused}`);
}
process.exit(0);
