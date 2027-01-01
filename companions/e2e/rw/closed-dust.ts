/**
 * Can somebody hold a market still with dust? The mark waits while the pool is past its stop and holds more than PoolBook.CRUMB says on the losing side. One person holds both sides. After the stop the losing side lets go of the smallest
 * piece that makes the mark wait, again each time the keeper has closed the last one, and the person sends the relay's Crank in every slot. The agreements come in step with looks every 25 or 50 slots; out of step: closed-waits.ts, "held". The token's price goes on: STEP per mille every 25 slots.
 * The keeper looks every KEEP slots: ops 21 and 16, then Crank, in one slot. PIECE: worth of a piece in 1/1,000,000 of the pool (0: one atom). HOURS: how long. ONE=1: one piece only, and no keeper at all.
 * Counted: how long the mark stood, how far it is behind the price, pieces, what the pool lost.
 */
// @ts-ignore
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
const N = (k: string, d: number) => Number(process.env[k] ?? d), abs = (x: bigint) => (x < 0n ? -x : x), E0 = 50_000n * U, P0 = 100n * U, KEEP = N("KEEP", 10), PIECE = N("PIECE", 0), STEP = N("STEP", 5), END = Math.round((N("HOURS", 1) * 3600) / 0.24), ONE = N("ONE", 0), TOP = N("TOP", 1000);
const W: any = new OrderWorld(), p: GPool = W.user(E0, {}, {}, P0, 100_000_000n * U), feed = p.src.key; W.donate(24, p.l.market.publicKey, E0 / 10n); W.all(feed, P0); W.must(W.priceIxs(p.l));
const L: Seat = W.sit(p, E0 * 100n), S: Seat = W.sit(p, E0 * 100n); for (const [s, buys] of [[L, true], [S, false]] as const) { let q = (E0 * 195n * U) / 1000n / P0, r: any; for (let i = 0; i < 25; i++) { r = W.fast(s, { buys, qty: q }, { px: P0 }); if (r.ok) break; q = (q * 98n) / 100n; } if (!r.ok) throw new Error(`open ${r.code}`); }
W.settle(); const mark = (): bigint => W.markOf(p), pool = (): bigint => W.money(p.lp), pos = () => W.size(p, { pfl: p.lp }) as bigint, start = pool(); let real = P0, last = -100, t = 0, saw = 0, behind = 0, stood = 0, longest = 0, run = 0, pieces = 0, closes = 0; const no: Record<string, number> = {}, bad = (k: string) => { no[k] = (no[k] ?? 0) + 1; };
const leave = (s: Seat, q: bigint) => { const r = W.fast(s, { buys: W.size(p, s) < 0n, qty: q, ro: true }, { px: W.feedOf(feed).price }); if (!r.ok) bad(`leave:${r.code}`); return r.ok; };
const slot = () => { W.wait(1); t++; if (t - last >= 25) { if (real < P0 * BigInt(TOP)) real = (real * BigInt(1000 + STEP)) / 1000n; W.all(feed, real); last = t; } };
const crank = () => { const m = mark(), r = W.send(W.priceIxs(p.l)); if (!r.ok) bad(`crank:${r.code}`); return mark() !== m; };
leave(S, (E0 * 16n) / 100n * U / P0); while (!W.book(p).closeWinners) { slot(); if (t % 5 === 0) crank(); if (t > 200_000) throw new Error("no stop"); }
const close = () => { if (pos() !== 0n && W.book(p).closeWinners) { W.closeWinner(L); if (W.seatOf(L).asked) { const r = W.settleAsk(L); if (r.ok) closes++; else bad(`16:${r.code}`); } } };
for (let i = 0; i < 200 && pos() !== 0n; i++) { slot(); close(); } const t0 = t, atStop = (1 - Number(pool()) / Number(start)) * 100;
while (t - t0 < END) { slot(); let went = false; if (!ONE && (t - t0) % KEEP === 0) { close(); went = crank(); }
  if (pos() === 0n && !(ONE && pieces)) { const q = PIECE ? BigInt(Math.ceil((Number(pool()) * PIECE) / Number(mark()))) : 1n, h = abs(W.size(p, S)); if (h > 0n && leave(S, q < h ? q : h)) pieces++; }
  if (crank()) went = true; const gap = Number(real) / Number(mark()) - 1; if (went) run = 0; else if (gap > 0.0005) { stood++; longest = Math.max(longest, ++run); } saw = Math.max(saw, gap); if (gap > 0.1) behind++; }
W.settle(); console.log(`DUST keep ${ONE ? "nobody" : KEEP}, piece ${PIECE ? `${PIECE / 1e4} %` : "one atom"}, ${(END * 0.24 / 3600).toFixed(1)} h: ${pieces} pieces, ${closes} closes; the mark stood ${stood} of ${END} slots (longest ${longest}), at most ${(saw * 100).toFixed(1)} % behind, over 10 % for ${behind} slots; pool lost ${atStop.toFixed(2)} % at the stop, ${((1 - Number(pool()) / Number(start)) * 100).toFixed(2)} % at the end; mark x${(Number(mark()) / 1e8).toFixed(2)}, price x${(Number(real) / 1e8).toFixed(2)}; the losing side has ${((Number(abs(W.size(p, S))) * Number(mark())) / 1e6 / Number(pool()) * 100).toFixed(1)} % of the pool left; refused ${JSON.stringify(no)}; conserved ${W.conserved()}`);
