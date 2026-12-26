/**
 * docs/closed-dex.md, 2c. One person on both sides (orders-sides.ts), but the losing side leaves a first part (PA of the pool's money) while the price still runs, so the pool loses up to its stop; then it leaves
 * PB of itself each time that it has grown back to REGROW of the pool's money. The keeper sends Op 23 at every (LATE+1)th step of the run; after each part it comes LATE times 9 slots late, and then at every step.
 * AGE=62: the same person also chooses when the pushers agree: one post, and another that says the same AGE slots later, 150 slots a round (the limiter's 10 % at once), with the keeper there in every slot after it, or only once in LATE times 9 slots.
 * SRV=21: no keeper at all; the price servers do the work alone (orders-server/undone.ts), a look every 21 slots, after AFTER (40) slots.
 * The attack is the Risk seat's of the council rw-closed-1225-r1; these settings are the worst of about 70 that we tried. RUNS, LATES: lists.
 */
// @ts-ignore
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
// @ts-ignore
import { Server } from "@litesvm/silentworld.js";
import * as core from "../../core2/index.js";
const N = (k: string, d: number) => Number(process.env[k] ?? d), f = (x: bigint) => (Number(x) / 1e6).toFixed(2), abs = (x: bigint) => (x < 0n ? -x : x);
const SEATS = N("SEATS", 2), PA = N("PA", 0.06), PB = N("PB", 0.08), REGROW = N("REGROW", 0.45), E0 = BigInt(N("E0", 50_000)) * U, P0 = BigInt(Math.round(N("P0", 100) * 1e6)), FIRST = N("FIRST", 1.1), AHEAD = BigInt(N("AHEAD", 108)), LOG = process.env.LOG;
for (const LATE of (process.env.LATES ?? "3,0").split(",").map(Number)) for (const RUN of (process.env.RUNS ?? "100,300,1000").split(",").map(Number)) {
const W: any = new OrderWorld(), p: GPool = W.user(E0, {}, {}, P0, 100_000_000n * U), m = p.l.market.publicKey; W.donate(24, m, E0 / 10n);
const q0 = ((E0 * 195n) / 1000n) * U / P0, mk = (buys: boolean) => Array.from({ length: SEATS }, () => { const s = W.sit(p, (E0 * BigInt(Math.ceil(6 + RUN / 10))) / BigInt(SEATS)); let q = q0 / BigInt(SEATS), r: any; for (let i = 0; i < 20; i++) { r = W.fast(s, { buys, qty: q }, { px: P0 }); if (r.ok) break; q = q * 98n / 100n; } if (!r.ok) throw new Error(`open ${r.code}`); return s; });
const longs: Seat[] = mk(true), shorts: Seat[] = mk(false), all = [...longs, ...shorts], size = (s: any): bigint => W.size(p, s), pos = () => size({ pfl: p.lp }), mark = (): bigint => W.markOf(p), pool = (): bigint => W.money(p.lp);
W.settle(); const start = pool(), put = all.reduce((a, s) => a + W.money(s.pfl), 0n), buf0 = core.parseMarket(W.data(m)).buffer; let low = start, turn = 0, n21 = 0, n16 = 0, n23 = 0, n22 = 0, parts = 0, stopAt = "";
const big = (l: Seat[]) => [...l].sort((a, b) => (abs(size(b)) > abs(size(a)) ? 1 : -1))[0], sum = (l: Seat[]) => l.reduce((a, s) => a + abs(size(s)), 0n), val = (q: bigint) => Number((abs(q) * mark()) / U) / Number(pool());
const two = () => { for (let i = 0; i < 2 * SEATS + 2 && W.over(p) > 0n; i++) { const a = big(longs), b = big(shorts); if (size(a) <= 0n || size(b) >= 0n) return; const r = W.two(p, a, b); if (!r.ok) { refused[r.code] = (refused[r.code] ?? 0) + 1; return; } n23++; } };
const AGE = N("AGE", 0), feed = p.src.key; let c = 0, who = 0, V = 0n, beat = 0; const refused: Record<string, number> = {};
const SRV = N("SRV", 0), srv = new Server(W, [p], all, BigInt(N("AFTER", 40))); let seen = W.slot as bigint; const servers = async () => { if (SRV && W.slot - seen >= BigInt(SRV)) { seen = W.slot; await srv.round(); } };
const chosen = async () => { for (let i = 0; i < 9; i++) { W.wait(1); if (c === 0) { V = ((W.feedOf(feed).limPrice as bigint) * 112n) / 100n; W.posts(feed, [0, 1, 2].map((k) => (k === who ? V : null))); } if (c === AGE) { W.posts(feed, [0, 1, 2].map((k) => (k === (who + 1) % 3 ? V : null))); who = (who + 2) % 3; } c = (c + 1) % 150;
  if (W.markOf(p) !== W.feedOf(feed).limPrice) W.send(W.priceIxs(p.l)); if (LATE ? ++beat % (LATE * 9) === 0 : c > AGE && c < AGE + 40) keeper(); await servers(); const x = pool(); if (x < low) low = x; } };
const life = async () => { if (AGE) return chosen(); await servers(); W.wait(9); const px = (mark() * AHEAD) / 100n; W.posts(p.src.key, [0, 1, 2].map((k) => (k === turn % 3 ? px : null))); turn++; W.must(W.priceIxs(p.l)); const x = pool(); if (x < low) low = x; };
const keeper = () => { if (SRV) return; two(); for (const s of all) if (size(s) !== 0n && pos() !== 0n && size(s) > 0n !== pos() > 0n && (AGE || !W.seatOf(s).asked) && W.closeWinner(s).ok) n21++; for (const s of all) if (W.seatOf(s).asked && W.settleAsk(s).ok) n16++; for (let i = 0; i < all.length; i += 7) { const was = sum(all); W.under(p, all.slice(i, i + 7)); if (sum(all) !== was) n22++; } };
const leave = (want: bigint) => { let left = want; for (const s of shorts) { if (left <= 0n) break; let q = abs(size(s)); if (q === 0n) continue; if (q > left) q = left; if (W.fast(s, { buys: true, qty: q, ro: true }, { px: mark() }).ok) left -= q; } parts++; };
const top = (P0 * BigInt(Math.round(RUN * 1000))) / 1000n;
for (let k = 0; mark() < (P0 * BigInt(Math.round(FIRST * 1000))) / 1000n; k++) { await life(); if (k % (LATE + 1) === 0) keeper(); }
W.settle(); const lossOf = () => ((1 - Number(pool()) / Number(start)) * 100).toFixed(1);
let wait = 0, k = 0;
for (let i = 0; i < 6000 && mark() < top && sum(shorts) > 0n; i++) {
  if (pos() === 0n) { const b = W.book(p), stopped = Number(b.loss) * 5 >= Number(pool()); // is the pool past its stop?
    if (!stopped && !stopAt) { if (!AGE) W.all(p.src.key, mark()); leave(BigInt(Math.floor(PA * Number(pool()))) * U / mark()); wait = 0; }
    else if (val(sum(shorts)) >= REGROW) { if (!stopAt) stopAt = `stop reached at x${(Number(mark()) / Number(P0)).toFixed(1)}: ${lossOf()} % lost`; if (!AGE) W.all(p.src.key, mark()); leave(BigInt(Math.floor(PB * Number(sum(shorts))))); wait = LATE; }
    if (LOG && pos() !== 0n) console.log(`x${(Number(mark()) / Number(P0)).toFixed(1)} part ${parts}: pool holds ${val(pos()).toFixed(2)}, lost ${lossOf()} %, shorts left ${val(sum(shorts)).toFixed(2)}`); }
  await life(); if (AGE && LATE) continue; if (wait > 0) wait--; else if (pos() !== 0n && stopAt) keeper(); else if (k++ % (LATE + 1) === 0) keeper(); }
for (let i = 0; i < 60 && pos() !== 0n; i++) { await life(); keeper(); }
W.settle(); if (pool() < low) low = pool(); const out = all.reduce((a, s) => a + W.money(s.pfl), 0n);
console.log(`SWING ${AGE ? `chosen ${AGE} ` : ""}x${RUN} late ${LATE * 9} seats ${SEATS} E0 ${f(E0)} P0 ${f(P0)}: ${stopAt}; pool ${f(start)} -> ${f(pool())}: lost ${lossOf()} % (lowest ${((1 - Number(low) / Number(start)) * 100).toFixed(1)}); the person ${f(out - put)}; parts ${parts}; op21 ${n21} op16 ${n16} op22 ${n22} op23 ${n23}${AGE ? `, refused ${Object.values(refused).reduce((a, b) => a + b, 0)}` : ""}; slots ${W.slot}; buffer ${f(buf0)} -> ${f(core.parseMarket(W.data(m)).buffer)}; market ${core.parseMarket(W.data(m)).status}; conserved ${W.conserved()}${SRV ? `; servers alone, a look every ${SRV}, after ${N("AFTER", 40)}: ${JSON.stringify(srv.did)}` : ""}`);
}
