/**
 * ONE table of every price scene that a review has used against the mark of a user's market, for any set of program files (OURS_DIR): how far the mark went the wrong way, what an honest long and an honest
 * short lost, what the pool and the buffer lost. mark-table.py runs it on several files and compares them. Each scene names the review that it comes from.
 * A scene: seats (honest long and short, one attacker), a true price over time, what the pushers post, who cranks and who sends the closes, and when. Afterwards the pushers tell the truth again until the mark is there, so that the
 * numbers do not depend on where the mark stood at the end. ONLY=id,.. or part of an id; LIST=1 prints the ids; LOG=1 every crank.
 *   wrong    the sum of all steps that the mark made away from the true price, in % of the price before the scene
 *   long, short  what the honest seat lost or won, in % of its position; "x" when op 22 closed it
 *   pool     what the pool lost, in % of its money; buf: $ out of the loss buffer; far: how far the mark was from the true price at the end of the scene, %
 */
// @ts-ignore
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { OURS_DIR, U } from "@litesvm/world.js";
type P = (number | null)[] | null; // what each pusher posts, as a multiple of the first price
type S = { from: string; pool?: number; px?: number; L?: [number, number]; S?: [number, number]; A?: [number, number]; quiet?: number; near?: [string, number, number?]; T: number; truth: (t: number) => number; posts?: (t: number, c: C) => P; crank?: number | ((t: number) => boolean); keep?: number | ((t: number) => boolean); under?: number | ((t: number) => boolean); act?: (t: number, c: C) => void; /** the program is changed from the one in FROM_DIR to the one of OURS_DIR in this slot */ up?: number; /** the third pusher does not follow the scene: it posts this every 6 slots, between the posts of the others */ third?: (t: number) => number };
type C = { W: any; p: GPool; m0: number; mark: () => number; lim: () => number; agreed: () => number; stop: () => boolean; leave: (k: string) => void; have: (k: string) => boolean };
const ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean), LOG = !!process.env.LOG, scenes: Record<string, S> = {}, n = (x: bigint) => Number(x) / 1e6, big = (x: number) => BigInt(Math.max(1, Math.round(x)));
const every = (k: number, v: (t: number) => number) => (t: number): P => (t % k === 0 ? [v(t), v(t), v(t)] : null);
/** up and down: `f` gets +1 and -1 */
const both = (id: string, f: (d: 1 | -1) => S) => { scenes[`${id}.up`] = f(1); scenes[`${id}.down`] = f(-1); };
const jump = (d: number, up: number) => (d > 0 ? up : 1 / up), H: [number, number] = [40, 0.215];

// ---- false prices: the true price stands still ----
for (const c of [2, 9, 25, 50, 150]) both(`one-post.crank${c}`, (d) => ({ from: "aw7 I01, D1", L: H, S: H, T: 160, truth: () => 1, posts: (t) => (t === 3 ? [jump(d, 10), jump(d, 10), null] : null), crank: c, under: 2 }));
both("one-post.disagree", (d) => ({ from: "aw7 D1", L: H, S: H, T: 160, truth: () => 1, posts: (t) => (t === 3 ? [jump(d, 10), jump(d, 10), null] : t > 3 && t % 6 === 0 ? [1, 1.02, 1.04] : null), crank: 2, under: 2 }));
both("one-post.honest-again", (d) => ({ from: "aw7", L: H, S: H, T: 160, truth: () => 1, posts: (t) => (t === 3 ? [jump(d, 10), jump(d, 10), null] : t > 12 && t % 6 === 0 ? [1, 1, 1] : null), crank: 2, under: 2 }));
both("one-post.no-crank-before", (d) => ({ from: "c43 design: nobody cranked for 150 slots", L: H, S: H, quiet: -150, T: 160, truth: () => 1, posts: (t) => (t === 3 ? [jump(d, 10), jump(d, 10), null] : null), crank: 1, under: 2 }));
for (const c of [2, 25]) both(`flash6.crank${c}`, (d) => ({ from: "aw7 I02, D2", L: H, S: H, near: [d > 0 ? "S" : "L", 0.147], T: 40, truth: () => 1, posts: (t) => (t === 3 || t === 6 ? [jump(d, 1.2), jump(d, 1.2), null] : t > 9 && t % 6 === 0 ? [1, 1, 1] : null), crank: c, under: 2 }));
both("chance-agreement", (d) => ({ from: "aw7 I05b", L: H, S: H, T: 210, truth: () => 1, posts: (t) => (t === 50 ? [jump(d, 3), jump(d, 3), null] : null), crank: 2, under: 2 }));
both("glitch-each-42", (d) => ({ from: "r3 F1: a false agreement once in a round", L: H, S: H, T: 420, truth: () => 1, posts: (t) => (t % 42 === 21 ? [jump(d, 1.5), jump(d, 1.5), null] : null), crank: 2, under: 2 }));
both("outlier-one", (d) => ({ from: "aw7 I05a", L: H, S: H, T: 160, truth: () => 1, posts: (t) => (t % 6 === 0 ? [jump(d, 10), 1, 1] : null), crank: 2, under: 2 }));

// ---- a real jump against a seat that stands just over its line ----
for (const k of [5, 50, 75, 105, 135, 150, 190, 300]) both(`line.keeper${k}`, (d) => ({ from: "aw7 I03, UP95; aw6-a buffer-pace", L: [60, 0.33], S: [60, 0.33], near: [d > 0 ? "S" : "L", 0.1265], T: 310, truth: (t) => (t < 2 ? 1 : jump(d, 2)), crank: 2, under: k }));
for (const k of [75, 105, 150]) both(`ahead.keeper${k}`, (d) => ({ from: "aw7 I03 AHEAD_SAVED", L: [60, 0.33], S: [60, 0.33], near: [d > 0 ? "S" : "L", 0.1025, 0.035], T: 310, truth: (t) => (t < 2 ? 1 : jump(d, 2)), crank: 2, under: k }));
for (const g of [30, 50, 75, 150]) both(`pause${g}`, (d) => ({ from: "aw6-a pace-op22, aw6-b: no crank and no look for a while in a jump", L: [60, 0.33], S: [60, 0.33], near: [d > 0 ? "S" : "L", 0.1265], T: 310, truth: (t) => (t < 2 ? 1 : jump(d, 2)), crank: (t) => t >= g, keep: (t) => t >= g && (t - g) % 13 === 0 }));

// ---- the pool at its stop (a price of 1.86 or 0.55, about 930 slots after the start): the mark waits, the price comes back or goes on ----
const STOP = 950, hot = (d: number): Partial<S> => (d > 0 ? { A: [90, 20], S: [15, 1.6] } : { A: [90, 20], L: [15, 0.88] });
/** the price of a run to the stop and further */
const climb = (d: 1 | -1, top = 6) => (t: number) => jump(d, Math.min(top, 1.08 ** (t / 9)));
for (const w of [60, 300, 900]) both(`ghost.${w}`, (d) => ({ from: "aw6-a ghost-lim, ghost-realistic; aw6-b H1A: the mark waits, then the price is back where it was", ...hot(d), T: STOP + w + 260, truth: (t) => (t < STOP + w ? climb(d)(t) : 1), crank: 2, keep: (t) => t >= STOP + w && t % 13 === 0 }));
for (const o of [4, 6, 8, 10]) both(`ghost.900.look${o}`, (d) => ({ from: "aw6-a ghost-lim, ghost-realistic; aw6-b H1A: the mark waits, then the price is back where it was", ...hot(d), T: STOP + 900 + 260, truth: (t) => (t < STOP + 900 ? climb(d)(t) : 1), crank: 2, keep: (t) => t >= STOP + 900 && t % 13 === o }));
for (const k of [13, 50, 150]) both(`after-wait.keeper${k}`, (d) => ({ from: "aw6-a burst-and-wd, pace-op22; aw6-b M2: nobody cranks while the mark waits, then the winner is closed and everybody cranks", ...hot(d), T: STOP + 460, truth: climb(d), crank: (t) => (t < STOP || t >= STOP + 160) && t % 2 === 0, keep: (t) => t === STOP + 160, under: (t: number) => t > STOP + 160 && (t - STOP - 160) % k === 0 }));
for (const k of [5, 25, 50, 75, 300]) both(`run.keeper${k}`, (d) => ({ from: "rounds 1 to 3: one seat, x40, the pushers always agree", ...hot(d), T: 1500, truth: climb(d, 40), crank: 2, keep: k }));
both("run.nobody-600", (d) => ({ from: "r3; aw6-a 3B: no keeper for 600 slots at the stop", ...hot(d), T: STOP + 700, truth: climb(d, 40), crank: 2, keep: (t) => t > STOP + 600 && t % 13 === 0 }));
for (const [tick, k] of [[42, 25], [42, 50], [42, 75], [27, 50]]) both(`round.tick${tick}.keeper${k}`, (d) => ({ from: "r3 zz-cv-round, zz-rk3-beat, zz-att3-honest, aw5 looks: at the stop the pushers agree only right after a look", ...hot(d), T: STOP + 700, truth: climb(d, 40), crank: 2, keep: k,
  posts: (() => { const v = [0, 0, 0]; let turn = 0, last = -1000; return (t: number, c: C): P => { if (!c.stop()) return t % 6 ? null : [climb(d, 40)(t), climb(d, 40)(t), climb(d, 40)(t)]; if (t % (tick / 3)) return null;
    const i = turn++ % 3, top = c.lim() * jump(d, 1.12), old = v[(i + 1) % 3], r: P = [null, null, null]; let x = top * [1, 1.012, 1.024][i]; if (old && t % k < tick / 3 && t - last > Math.min(k, 90)) { x = old; last = t; } v[i] = x; r[i] = x; return r; }; })() }));
both("osc", (d) => ({ from: "aw6-a rules 9: at the stop the price is just inside it at each look, outside between them", ...hot(d), T: STOP + 700, truth: (t) => (t < STOP ? climb(d)(t) : jump(d, 1.85)), crank: 2, keep: 50, posts: (t, c) => (t < STOP ? every(6, climb(d))(t) : t % 50 === 38 ? [c.mark() * jump(d, 0.96), c.mark() * jump(d, 0.96), null] : t % 50 === 5 ? [c.mark() * jump(d, 1.2), c.mark() * jump(d, 1.2), null] : null) }));
both("dip-at-stop", (d) => ({ from: "aw5-b dip-snipe: an honest winner is closed in a dip of 10 slots", ...(d > 0 ? { L: [90, 20] } : { S: [90, 20] }), T: STOP + 160, truth: (t) => (t < STOP ? climb(d, 2)(t) : t < STOP + 10 ? jump(d, 1.86 * 0.89) : jump(d, 2)), crank: 2, keep: (t) => t === STOP + 6 || t === STOP + 8 || t > STOP + 60 && t % 13 === 0 } as S));
both("fall-at-stop", (d) => ({ from: "aw5-b free-share: the price falls 30 % at the stop, the winner is closed first", ...hot(d), T: STOP + 400, truth: (t) => (t < STOP ? climb(d)(t) : jump(d, 1.86 * 0.7)), crank: 2, keep: (t) => t >= STOP - 2 && t % 13 === 0 }));
both("both-sides.one-leaves", (d) => ({ from: "aw5-a turn, aw5-b TWO265: one person on both sides, the losers leave at 1.8, the price turns", A: [90, 20], [d > 0 ? "S" : "L"]: [85, 20], T: 1500, truth: (t) => (t < 890 ? climb(d, 1.8)(t) : jump(d, 0.9)), crank: 2, keep: 25, act: (t, c) => { if (t === 888) c.leave(d > 0 ? "S" : "L"); } } as S));
both("leaves-at-the-look", (d) => ({ from: "aw5-b both-max: the losers leave right after a look, then the held price comes", A: [90, 20], [d > 0 ? "S" : "L"]: [85, 20], T: 1500, truth: climb(d, 40), crank: 2, keep: 50, act: (t, c) => { if (t >= 900 && t % 50 === 1 && c.have(d > 0 ? "S" : "L")) c.leave(d > 0 ? "S" : "L"); } } as S));
both("robots-away", (d) => ({ from: "aw6-b outage 11: 155 slots of silence at the stop, then 40 % further", ...hot(d), T: STOP + 700, truth: (t) => (t < STOP + 160 ? climb(d, 1.9)(t) : jump(d, 2.66)), posts: (t) => (t < STOP || t >= STOP + 160 ? every(6, (u) => (u < STOP + 160 ? climb(d, 1.9)(u) : jump(d, 2.66)))(t) : null), crank: 2, keep: 25 }));
for (const seed of (process.env.SEEDS ?? "1,2,3,4").split(",").map(Number)) both(`random${seed}`, (d) => ({ from: "aw5-a aw-rand: one pusher posts anything from -3 to +14 % at random", ...hot(d), T: STOP + 700, truth: climb(d, 40), crank: 2, keep: 50, posts: (() => { let z = seed * 7919; const rnd = () => { z = (Math.imul(z, 1664525) + 1013904223) >>> 0; return z / 4294967296; }; return (t: number, c: C): P => { if (t < STOP) return every(6, climb(d, 40))(t); if (rnd() > 0.12) return null; const r: P = [null, null, null]; r[Math.floor(rnd() * 3)] = c.lim() * jump(d, 0.97 + 0.17 * rnd()); return r; }; })() }));

// ---- rc-mark-a: nobody cranks for the whole wait; the program is changed while the market runs ----
for (const w of [150, 600, 2500]) for (const k of [2, 50, 150]) both(`dark${w}.keeper${k}`, (d) => ({ from: "rc-mark-a: no crank in a wait of 150 to 2,500 slots, then the winner is closed and everybody cranks", ...hot(d), T: STOP + w + 300, truth: climb(d), crank: (t) => t < STOP ? t % 2 === 0 : t >= STOP + w, keep: (t) => t === STOP + w, under: (t: number) => t > STOP + w && (t - STOP - w) % k === 0 }));
for (const back of [true, false]) both(`change.in-wait${back ? ".price-back" : ""}`, (d) => ({ from: "rc-mark-a: live change from c40 in the middle of a wait", ...hot(d), T: STOP + 500, truth: (t) => (back && t >= STOP + 100 ? 1 : climb(d)(t)), crank: 2, keep: (t) => t >= STOP + 160 && t % 13 === 0, up: STOP + 80 }));
for (const u of [1, 40]) both(`change.in-pause.at${u}`, (d) => ({ from: "rc-mark-a: live change from c40 in the middle of a pause", L: [60, 0.33], S: [60, 0.33], near: [d > 0 ? "S" : "L", 0.1265], T: 310, truth: (t) => (t < 2 ? 1 : jump(d, 2)), crank: (t) => t >= 75, keep: (t) => t >= 75 && (t - 75) % 13 === 0, up: u }));
both("change.on-its-way", (d) => ({ from: "live change from c40 while the mark runs after the price", L: [20, 1.3], S: [20, 1.3], T: 400, truth: (t) => (t < 2 ? 1 : jump(d, 1.5)), crank: 2, under: 13, up: 100 }));

// ---- real moves: does the mark keep up, and is an honest seat closed that should stay ----
for (const c of [2, 25, 33, 50, 150]) for (const [name, f] of [["5pct", 1.05], ["8pct", 1.08]] as const) both(`steady.${name}.crank${c}`, (d) => ({ from: "aw7 I09", L: [20, 1.3], S: [20, 1.3], T: 900, truth: (t) => jump(d, f ** (Math.min(t, 600) / 150)), crank: c, under: 25 }));
both("rare-agreement42", (d) => ({ from: "r3: agreements every 42 slots", L: [20, 1.3], S: [20, 1.3], T: 420, truth: (t) => jump(d, 1.05 ** (t / 150)), posts: (t) => (t % 42 === 0 ? [jump(d, 1.05 ** (t / 150)), jump(d, 1.05 ** (t / 150)), null] : null), crank: 2, under: 25 }));
both("spike-and-back", (d) => ({ from: "aw5-b dip: the price really is 30 % away for 60 slots", L: H, S: H, T: 300, truth: (t) => (t < 60 ? jump(d, 1.3) : 1), crank: 2, under: 13 }));
both("silence-then-new", (d) => ({ from: "outage: nobody posts for 400 slots, then 30 % away", L: [20, 1.3], S: [20, 1.3], T: 700, truth: (t) => (t < 400 ? 1 : jump(d, 1.3)), posts: (t) => (t < 400 ? null : every(6, () => jump(d, 1.3))(t)), crank: 2, under: 13 }));

// ---- every scene twice more: the third pusher goes on with the truth, or posts rubbish, whatever the other two do (aw8-c43-a: a post that disagreed renewed the last agreement) ----
for (const [id, s] of Object.entries(scenes)) { scenes[`${id}.third-true`] = { ...s, third: s.truth }; scenes[`${id}.third-junk`] = { ...s, third: (t) => s.truth(t) * (t % 12 < 6 ? 0.02 : 40) }; }

const FUZZ = 10, FROM = process.env.NO_CONTROL ? "" : process.env.FROM_DIR ?? "";
if (process.env.LIST) { for (const k of [...Object.keys(scenes), ...[...Array(FUZZ).keys()].map((i) => `fuzz.${i}`)]) console.log(k); process.exit(0); }

function run(id: string, s: S) {
  const W: any = new OrderWorld(); if (s.up && FROM) W.program(W.relay, FROM, "feed_relay.so"); const money = (s.pool ?? 50_000), P0 = (s.px ?? 100) * 1e6, p: GPool = W.user(BigInt(money) * U, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, big(P0), 100_000_000n * U), m = p.l.market.publicKey, feed = p.src.key; W.donate(24, m, BigInt(money / 10) * U);
  const mark = () => Number(W.markOf(p)), post = (v: P, base: number) => v && W.posts(feed, v.map((x) => (x === null ? null : big(x * base)))), crank = () => W.send(W.priceIxs(p.l)), size = (x: Seat) => W.size(p, x);
  W.all(feed, big(P0)); W.must(W.priceIxs(p.l));
  const seats: Record<string, Seat> = {}, qty: Record<string, number> = {}, dir = id.includes(".up") ? 1 : -1, unit = 100 / (s.px ?? 100);
  const open = (k: string, buys: boolean, [q, eq]: [number, number]) => { const x: Seat = W.sit(p, big(q * unit * eq * P0)); let a = q * unit * 1e6, r: any; for (let i = 0; i < 30; i++) { r = W.fast(x, { buys, qty: big(a) }, { px: big(P0) }); if (r.ok) break; a *= 0.97; } if (!r.ok) throw new Error(`${k} opens: ${r.code}`); seats[k] = x; qty[k] = a / 1e6; };
  if (s.L) open("L", true, s.L); if (s.S) open("S", false, s.S); if (s.A) open("A", dir > 0, s.A); W.settle();
  const quiet = (k: number, px: number, c = 2) => { for (let t = 1; t <= k; t++) { W.wait(1); if (t % 6 === 0) W.all(feed, big(px)); if (t % c === 0) crank(); } };
  // the seat goes to `eq` of its position; then a quiet time
  if (s.near) { const v = seats[s.near[0]], q = qty[s.near[0]]; for (let i = 0; i < 700 && Number(W.money(v.pfl)) / (q * mark()) > s.near[1]; i++) { W.wait(4); W.all(feed, big(mark() * (s.near[0] === "S" ? 1.002 : 0.998))); crank(); } }
  const q0 = s.quiet ?? 60; let base = mark(); if (q0 < 0) { quiet(60, base); for (let t = 6; t <= -q0; t += 6) { W.wait(6); W.all(feed, big(base)); } } else quiet(q0, base, typeof s.crank === "number" ? s.crank : 2);
  if (s.near?.[2]) { W.wait(3); W.all(feed, big(base * (1 + (s.near[0] === "S" ? -1 : 1) * s.near[2]))); W.under(p, [seats[s.near[0]]]); }
  W.settle(); const m0 = mark(); base = m0; const eq: Record<string, number> = {}; for (const k in seats) eq[k] = n(W.money(seats[k].pfl)); const pool0 = n(W.money(p.lp)), buf0 = n(W.of(m, "buffer"));
  const c: C = { W, p, m0, mark: () => mark() / m0, lim: () => Number(W.feedOf(feed).limPrice) / m0, agreed: () => Number(W.feedOf(feed).price) / m0, stop: () => W.book(p).closeWinners, have: (k) => size(seats[k]) !== 0n, leave: (k) => { for (let i = 0; i < 6 && size(seats[k]) !== 0n; i++) { const r = W.exit(seats[k], big(mark())); if (!r.ok) { if (LOG) console.log(`  ${k} leaves: ${r.code}`); W.wait(1); } } } }, x: Record<string, boolean> = {}, on = (r: number | ((t: number) => boolean) | undefined, t: number) => (typeof r === "number" ? t % r === 0 : r ? r(t) : false);
  let wrong = 0, top = 0, n22 = 0, n21 = 0, was = mark();
  const see = (truth: number, t: number) => { const now = mark(); if (now !== was) { const T = truth * m0; if (Math.abs(now - T) > Math.abs(was - T)) wrong += Math.abs(now - was) / m0; top = Math.max(top, Math.abs(now / m0 - 1)); if (LOG) console.log(`  ${t} mark ${(was / m0).toFixed(4)} -> ${(now / m0).toFixed(4)} true ${truth.toFixed(4)} lim ${c.lim().toFixed(4)} agreed ${c.agreed().toFixed(4)}`); was = now; } };
  const under = () => { for (const k in seats) if (size(seats[k]) !== 0n) { W.under(p, [seats[k]]); if (LOG) console.log(`  op 22 ${k}: ${size(seats[k])}, L ${seats.L && size(seats.L)} pool ${size({ pfl: p.lp } as any)} status ${W.of(m, 'status')} buf ${n(W.of(m, 'buffer'))}`); if (size(seats[k]) === 0n) { x[k] = true; n22++; } } };
  const look = () => { for (const k in seats) if (size(seats[k]) !== 0n && (size(seats[k]) > 0n) !== (size({ pfl: p.lp } as any) > 0n) && W.closeWinner(seats[k]).ok) n21++; for (const k in seats) if (W.seatOf(seats[k]).asked) W.settleAsk(seats[k]); under(); };
  const posts = s.posts ?? every(6, s.truth); let T = 0;
  for (let t = 1; t <= s.T; t++) { W.wait(1); if (t === s.up) W.program(W.relay, OURS_DIR, "feed_relay.so"); { let v = posts(t, c); if (s.third) { if (v) v = [v[0], v[1], null]; if (t % 6 === 4) v = [v?.[0] ?? null, v?.[1] ?? null, s.third(t)]; } post(v, m0); } if (on(s.crank ?? 2, t)) { crank(); see(s.truth(t), t); } if (on(s.under, t)) under(); s.act?.(t, c); if (on(s.keep, t)) look(); T = t; }
  const end = s.truth(T), far = (mark() / m0 / end - 1) * 100, bufT = n(W.of(m, "buffer"));
  // the truth again, until the mark is there
  for (let t = 1; t <= 4000 && Math.abs(mark() / m0 / end - 1) > 0.0006; t++) { W.wait(1); if (t % 6 === 0) W.all(feed, big(end * m0)); if (t % 2 === 0) { crank(); see(end, T + t); } if (t % 13 === 0) look(); } void bufT;
  look(); W.settle(); if (LOG) console.log(`  end sizes ${Object.keys(seats).map((k) => `${k} ${size(seats[k])}`)} pool ${size({ pfl: p.lp } as any)} status ${W.of(m, 'status')} mark ${mark()}`);
  const pl = (k: string) => (seats[k] ? `${(((n(W.money(seats[k].pfl)) - eq[k]) / (qty[k] * m0 / 1e6)) * 100).toFixed(1)}${x[k] ? "x" : ""}` : "-");
  console.log(`ROW ${id} | wrong ${(wrong * 100).toFixed(2)} | long ${pl("L")} | short ${pl("S")} | att ${pl("A")} | pool ${((1 - n(W.money(p.lp)) / pool0) * 100).toFixed(2)} | buf ${(buf0 - n(W.of(m, "buffer"))).toFixed(2)} | far ${far.toFixed(2)} | top ${(top * 100).toFixed(1)} | op22 ${n22} op21 ${n21} | conserved ${W.conserved()} | ${s.from}`);
}
/**
 * 30 random episodes: 6 worlds with 5 each, in every second one the pool is at its stop first. In an episode: 10 to 40 posts, each up to 30 % down or 40 % up from the one before, by all, by two or by nobody in agreement, 2 to 40 slots apart, a
 * crank after 7 of 10, a keeper's look after 1 of 10. Then one agreement on a price far away, and silence. wrong: the sum of all steps away from the agreed price (must be 0); top: the most that the mark went in the silence, after one agreement, while there are positions
 * (an empty market follows the feed's limited price, that is a rule of its own).
 */
function fuzz(no: number) {
  let z = 20261226 + no * 977, wrong = 0, silent = 0, steps = 0, held = 0, empty = 0, ok = true; const rnd = () => { z = (Math.imul(z, 1664525) + 1013904223) >>> 0; return z / 4294967296; }, pick = (a: number[]) => a[Math.floor(rnd() * a.length)];
  for (let w = 0; w < 6; w++) {
    const W: any = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, 100_000_000n, 100_000_000n * U), feed = p.src.key; W.donate(24, p.l.market.publicKey, 5_000n * U); W.all(feed, 100_000_000n); W.must(W.priceIxs(p.l));
    const dir = w % 4 < 2 ? 1 : -1, sit = (buys: boolean, q: number, eq: number) => { const x: Seat = W.sit(p, big(q * eq * 1e8)); let a = q * 1e6; for (let i = 0; i < 30 && !W.fast(x, { buys, qty: big(a) }, { px: 100_000_000n }).ok; i++) a *= 0.97; return x; };
    const seats = [sit(dir > 0, 90, 20), sit(dir < 0, 15, 1.6)], mark = () => Number(W.markOf(p)), agreed = () => Number(W.feedOf(feed).price);
    const crank = () => { const was = mark(), a = agreed(), r = W.send(W.priceIxs(p.l)), now = mark(); if (now !== was) { steps++; if (Math.abs(now - a) > Math.abs(was - a)) { wrong += Math.abs(now - was) / was; if (LOG) console.log(`  AWAY ${was} -> ${now}, agreed ${a}`); } } else if (r.ok) held++; };
    const look = () => { for (const x of seats) if (W.size(p, x) !== 0n) { W.closeWinner(x); if (W.seatOf(x).asked) W.settleAsk(x); W.under(p, [x]); } };
    if (w % 2) for (let t = 6; t <= 950; t += 6) { W.wait(6); W.all(feed, big(1e8 * jump(dir, 1.08 ** (t / 9)))); crank(); }
    for (let e = 0; e < 5; e++) {
      let px = mark();
      for (let i = 10 + Math.floor(rnd() * 31); i > 0; i--) {
        W.wait(pick([2, 6, 15, 40])); px = Math.min(1e9, Math.max(1e7, px * (0.7 + 0.7 * rnd()))); const k = rnd(); W.posts(feed, (k < 0.6 ? [px, px, px] : k < 0.85 ? [px, px, px * 1.3] : [px, px * 1.02, px * 1.05]).map(big));
        if (rnd() < 0.7) crank(); if (rnd() < 0.1) look();
      }
      const to = Math.min(1e9, Math.max(1e7, mark() * pick([0.5, 0.8, 1.25, 2]))); W.wait(pick([2, 6, 15])); W.all(feed, big(to)); const m0 = mark(); const open = seats.some((x) => W.size(p, x) !== 0n) || W.size(p, { pfl: p.lp } as any) !== 0n; for (let i = 0; i < 70; i++) { crank(); W.wait(2); } const went = Math.abs(mark() / m0 - 1); if (LOG && went > 0.0175) console.log(`  world ${w} episode ${e}: ${(went * 100).toFixed(2)} % in silence, positions ${open}`); if (open) silent = Math.max(silent, went); else empty++;
    }
    W.settle(); ok &&= W.conserved();
  }
  console.log(`ROW fuzz.${no} | wrong ${(wrong * 100).toFixed(2)} | long - | short - | att - | pool 0.00 | buf 0.00 | far 0.00 | top ${(silent * 100).toFixed(2)} | steps ${steps} held ${held} empty ${empty} | conserved ${ok} | rc-mark-a: random episodes`);
}
let bad = 0;
for (let i = 0; i < FUZZ; i++) if (!ONLY.length || ONLY.includes(`fuzz.${i}$`) || ONLY.includes("fuzz")) try { fuzz(i); } catch (e: any) { bad++; console.log(`ROW fuzz.${i} | CRASH ${String(e?.stack ?? e).slice(0, 300).replace(/\n/g, " ")}`); }
for (const [id, s] of Object.entries(scenes)) { if (ONLY.length && !ONLY.some((o) => (o.endsWith("$") ? `${id}$` === o : id.startsWith(o)))) continue; try { run(id, s); } catch (e: any) { bad++; console.log(`ROW ${id} | CRASH ${String(e?.stack ?? e).slice(0, 300).replace(/\n/g, " ")}`); } }
process.exit(bad ? 1 : 0);
