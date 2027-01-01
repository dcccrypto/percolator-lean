/**
 * How late is our price of SOL? Reads what `LIVE_MIN=... sol-orders.ts` wrote: node e2e/rw/sol-lag.mjs FILE
 * Two prices of ours: ORDER, the one that an order gets that comes now (of the servers' feeds, homes one by one), and CHAIN, the one that stands on the chain now (the mark, and closes on the chain). Against each book that everybody can see.
 *   late     the shift that fits best: our price now is the book's of so many seconds ago (below 0: from after now). Over all, and over the fastest hundredth of the time, where it costs money; `90 %` is of hours drawn again
 *   ahead    what one who sees the book now is ahead of our price, in bp: this has to stay under the spread
 *   jumps    a move of the book of 20 bp or more in 4 s: seconds until our price has gone half and nine tenths of it
 */
import fs from "node:fs";
import readline from "node:readline";
const STEP = 200, REFS = ["binance", "coinbase", "kraken"], file = process.argv[2], ref = Object.fromEntries(REFS.map((k) => [k, []])), chain = [], ticks = [[], [], []]; let died = 0, t0 = Infinity, t1 = 0;
for await (const l of readline.createInterface({ input: fs.createReadStream(file) })) { let x; try { x = JSON.parse(l); } catch { continue; } t0 = Math.min(t0, x.t); t1 = Math.max(t1, x.t); if (x.k === "ref") for (const k of REFS) ref[k].push([x.t, x[k] ?? NaN]); else if (x.k === "chain") chain.push([x.t, x.px]); else if (x.k === "tick") ticks[x.h].push([x.t, x.at, x.px]); else if (x.k === "died") died++; }
const n = Math.floor((t1 - t0) / STEP), time = (i) => t0 + i * STEP, q = (a, p) => { const s = Float64Array.from(a).sort(); return s.length ? s[Math.floor((s.length - 1) * p)] : NaN; }, f2 = (x) => (Number.isFinite(x) ? x.toFixed(2) : "none");
/** what stood there at each beat; not longer than `keep` */
const stood = (list, keep) => { const o = new Float64Array(n).fill(NaN); let j = -1; for (let i = 0; i < n; i++) { while (j + 1 < list.length && list[j + 1][0] <= time(i)) j++; if (j >= 0 && time(i) - list[j][0] <= keep) o[i] = Math.log(list[j][1]); } return o; };
/** what an order gets that comes at each beat: the first price of after it, if it is there within 6 s */
const given = (list) => { const o = new Float64Array(n).fill(NaN); let j = 0; const wait = []; for (let i = 0; i < n; i++) { while (j < list.length && list[j][1] <= time(i)) j++; const x = list[j]; if (x && x[0] - time(i) <= 6_000) { o[i] = Math.log(x[2]); wait.push(x[0] - time(i)); } } return { o, wait }; };
const R = Object.fromEntries(REFS.map((k) => [k, stood(ref[k], 60_000)])), ours = { CHAIN: stood(chain, 60_000) }, orders = ticks.map(given); orders.forEach((x, h) => { ours[`ORDER home ${h}`] = x.o; });
/** the middle of the last and next five minutes of `d`, for books in another dollar */
const slow = (d) => { const W = 1_500, B = 300, m = []; for (let c = 0; c * B < n; c++) { const a = []; for (let i = Math.max(0, c * B - W); i < Math.min(n, c * B + W); i += 10) if (!Number.isNaN(d[i])) a.push(d[i]); m.push(a.length > 20 ? q(a, 0.5) : NaN); } return (i) => m[Math.min(m.length - 1, Math.round(i / B))]; };
/** the shift with the least squares left, to a tenth of a second by a parabola; `use`: which beats count */
const LAGS = Array.from({ length: 121 }, (_, i) => i - 40); // 0.2 s each: from 8 s after now to 16 s before
function late(o, r, base, use) {
  const s = LAGS.map((L) => { let sum = 0, c = 0; for (const i of use) { const j = i - L; if (j < 0 || j >= n) continue; const d = o[i] - r[j] - base(i); if (!Number.isNaN(d)) { sum += d * d; c++; } } return c > 50 ? sum / c : NaN; }); let b = -1; s.forEach((x, i) => { if (!Number.isNaN(x) && (b < 0 || x < s[b])) b = i; }); if (b < 0) return NaN;
  const [x, y, z] = [s[b - 1], s[b], s[b + 1]], bend = x - 2 * y + z; return ((LAGS[b] + (Number.isFinite(bend) && bend > 0 ? (x - z) / (2 * bend) : 0)) * STEP) / 1_000;
}
console.log(`${((t1 - t0) / 3_600_000).toFixed(2)} hours from ${new Date(t0).toISOString()}; ${chain.length} prices on the chain; for orders ${ticks.map((x) => x.length).join(", ")}; restarts ${died}`);
orders.forEach((x, h) => console.log(`home ${h}: an order has a price within 6 s in ${((100 * x.wait.length) / Math.max(1, n)).toFixed(1)} % of the time; wait ${f2(q(x.wait, 0.5) / 1000)} s in the middle, ${f2(q(x.wait, 0.9) / 1000)} s nine of ten`));
let seed = 1; const rnd = () => { seed = (seed * 48_271) % 2_147_483_647; return seed / 2_147_483_647; }, worst = {};
for (const [name, o] of Object.entries(ours)) for (const k of REFS) {
  const r = R[k], d = new Float64Array(n); for (let i = 0; i < n; i++) d[i] = o[i] - r[i]; const base = slow(d), good = []; for (let i = 60; i < n - 60; i++) if (!Number.isNaN(d[i]) && !Number.isNaN(base(i))) good.push(i); if (good.length < 500) { console.log(`${name} against ${k}: too little to say`); continue; }
  const move = (i) => Math.abs(r[Math.min(n - 1, i + 10)] - r[Math.max(0, i - 10)]), edge = q(good.map(move).filter((x) => !Number.isNaN(x)), 0.99), fast = good.filter((i) => move(i) >= edge && edge > 0), all = good.filter((_, i) => i % 5 === 0), L = late(o, r, base, all), F = late(o, r, base, fast);
  // hours drawn again, for how sure the number for the fast time is
  const byHour = new Map(); for (const i of fast) { const h = Math.floor((i * STEP) / 3_600_000); byHour.set(h, [...(byHour.get(h) ?? []), i]); } const hs = [...byHour.values()], again = hs.length < 6 ? [] : Array.from({ length: 60 }, () => late(o, r, base, hs.flatMap(() => hs[Math.floor(rnd() * hs.length)])));
  const off = good.map((i) => Math.abs(d[i] - base(i)) * 1e4), over = (x) => ((100 * off.filter((y) => y > x).length) / off.length).toFixed(3);
  const half = [], most = []; let jumps = 0, never = 0; for (let i = 60; i < n - 160; i++) { const m = r[i] - r[i - 20]; if (!(Math.abs(m) * 1e4 >= 20) || Number.isNaN(o[i - 20]) || Number.isNaN(base(i))) continue; jumps++; const from = r[i - 20] + base(i), at = (part) => { for (let j = i - 20; j < i + 140; j++) if ((o[j] - from) * Math.sign(m) >= part * Math.abs(m)) return j; }, ref_ = (part) => { for (let j = i - 20; j <= i; j++) if ((r[j] - r[i - 20]) * Math.sign(m) >= part * Math.abs(m)) return j; }; const h = at(0.5), a = at(0.9); if (h === undefined || a === undefined) never++; if (h !== undefined) half.push(((h - ref_(0.5)) * STEP) / 1_000); if (a !== undefined) most.push(((a - ref_(0.9)) * STEP) / 1_000); i += 100; }
  console.log(`${name} against ${k}: late ${f2(L)} s, in the fastest hundredth ${f2(F)} s${again.length ? ` (90 %: ${f2(q(again, 0.05))} to ${f2(q(again, 0.95))})` : ""}; ahead ${f2(q(off, 0.5))} bp in the middle, ${f2(q(off, 0.999))} one time in a thousand, ${f2(q(off, 1))} at most, over 100 bp in ${over(100)} % and over 50 bp in ${over(50)} % of the time; ${jumps} jumps, half gone after ${f2(q(half, 0.5))} s (nine of ten ${f2(q(half, 0.9))}), nine tenths after ${f2(q(most, 0.5))} s (nine of ten ${f2(q(most, 0.9))}), never within 28 s ${never}`);
  const w = Math.max(F, again.length ? q(again, 0.95) : F); const g = name.split(" ")[0]; if (Number.isFinite(w)) worst[g] = Math.max(worst[g] ?? -Infinity, w);
}
console.log(`PRICELAG seconds: order ${f2(worst.ORDER)}, chain ${f2(worst.CHAIN)} (the largest of the fast times against any book, upper end; below 0: from after the order came)`);
