/**
 * The loss book of a user market's pool (RiskController `bookLoss`), from random states. Two sentences:
 *   A. No look forgets faster than a tenth of the pool a day, nor hides a loss: every look that the chain stores is the loss before, less that, plus or minus the
 *      pool's position times the move of the mark; computed here anew.
 *   B. No state shuts the market for good: from any state, when everybody is out, an opening is refused until the days that the rule gives (`loss / money - 10 %`, a
 *      tenth a day) are over, and is taken after them, a long and a short.
 * The states: pools of 300 to 200,000, any price, pumps and falls up to sixfold, winners closed by the pool or leaving, days without a look, money paid in and taken
 * out by the creator in between. Env: SEED, RUNS; LIE=1: the search believes that a day forgets a fifth, 2: that one look forgets a day at most (AL-58).
 */
import { PublicKey } from "@solana/web3.js";
const TOKEN = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

const SEED = Number(process.env.SEED ?? 1), RUNS = Number(process.env.RUNS ?? 24), LIE = Number(process.env.LIE ?? 0), DAY = 216_000n, YEAR = 365n * DAY;
let z = (SEED * 2654435761) >>> 0; const rnd = () => { z = (z + 0x6d2b79f5) >>> 0; let t = z; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const chance = (p: number) => rnd() < p, pick = <T>(x: T[]) => x[Math.floor(rnd() * x.length)], big = (x: number) => BigInt(Math.floor(x)), f = (x: bigint) => (Number(x) / 1e6).toFixed(2), max0 = (x: bigint) => (x > 0n ? x : 0n), abs = (x: bigint) => (x < 0n ? -x : x);
let bad = 0; const n: Record<string, number> = {}, did = (k: string) => { n[k] = (n[k] ?? 0) + 1; }, worst = { days: 0, loss: 0, back: 0 };

function run(i: number) {
  let px = big(Math.exp(Math.log(20_000) + rnd() * Math.log(50_000))); const start = big(300 * Math.exp(rnd() * Math.log(700))) * U, W = new OrderWorld(), p: GPool = W.user(start, { fundingCfg: 0n }, {}, px, 100_000_000n * U), lp = p.l.creator;
  W.beforeLock(p.rcfg); // the creator takes money out of a running market here: creator-lock.ts has the pools of today
  const seats: Seat[] = Array.from({ length: 3 }, () => W.sit(p, 1_000_000n * U)), log: string[] = [], say = (x: string) => log.push(`${W.slot} ${x}`), fail = (why: string) => { if (bad++ < 4) console.log(`FAIL seed ${SEED} run ${i} slot ${W.slot}: ${why}\n  ${log.slice(-14).join("\n  ")}`); };
  const word = (o: number) => W.data(p.rcfg).readBigUInt64LE(o), pos = () => W.size(p, { pfl: p.lp }), alive = () => core.parseMarket(W.data(p.l.market.publicKey)).status === 0;
  /** A: what this step may have stored */
  const look = (what: string, g: () => any) => {
    // op 21 counts what the market still owes the pool as its money
    const E = W.money(p.lp) + (what === "op 21" ? W.owed(p) : 0n), l0 = word(392), m0 = word(400), s0 = word(408), q = pos(), mark = W.markOf(p), r = g(); if (word(408) === s0 && word(392) === l0) return r;
    const dt = W.slot - s0, capped = LIE === 2 && dt > DAY ? DAY : dt > YEAR ? YEAR : dt, gone = q * (m0 - mark), got = word(392),
      rule = (money: bigint) => { const left = max0(l0 - ((money / (LIE === 1 ? 5n : 10n)) * capped) / DAY); return gone > 0n ? left + (gone + U - 1n) / U : max0(left - -gone / U); },
      // the pool's gain counts as money from the moment the losing side has paid it in, which the exit itself may do
      early = rule(E), want = gone < 0n && abs(got - early) > 2n ? rule(E + -gone / U) : early; if (want !== early) did("looks-with-a-gain-just-paid-in");
    did("looks"); if (dt > DAY) did("looks-after-more-than-a-day"); if (abs(got - want) > 2n) fail(`${what}: the book says ${got}, the rule ${want} (before ${l0}, ${dt} slots, pool ${E}, position ${q}, mark ${m0} -> ${mark})`); return r;
  };
  const walk = (to: bigint) => { for (let k = 0; k < 900 && W.markOf(p) !== to && alive(); k++) W.step(p, to); px = W.markOf(p); W.all(p.src.key, px); }, live = () => { W.wait(1); W.step(p, px); };
  const open = (s: Seat, buys: boolean, qty: bigint) => look(`${buys ? "buy" : "sell"} ${qty}`, () => W.fast(s, { buys, qty }, { px }));
  const out = (s: Seat) => { if (W.size(p, s) === 0n) return; let r = look("exit", () => W.exit(s, px)); if (!r.ok) { live(); r = look("exit", () => W.exit(s, px)); } if (!r.ok) did(`exit-refused-${r.code}`); };
  for (let e = 1 + Math.floor(rnd() * 4); e > 0 && alive(); e--) {
    const room = W.book(p).room, way = chance(0.5); live();
    for (const s of seats) if (chance(0.6)) { const part = room * big(20 + rnd() * 75) / 100n, r = open(s, chance(0.85) ? way : !way, (part * U) / px + 1n); did(r.ok ? "open" : `open-refused-${r.code}`); if (r.ok) say(`${f(W.size(p, s))} at ${px}`); }
    if (chance(0.3)) { const s = pick(seats); if (W.size(p, s) !== 0n) { walk((px * big(90 + rnd() * 20)) / 100n + 1n); look("a part", () => W.fast(s, { buys: W.size(p, s) < 0n, qty: abs(W.size(p, s)) / 3n + 1n, ro: true }, { px })); } }
    const k = 1 + rnd() * rnd() * 5; walk(way === chance(0.85) ? big(Number(px) * k) + 1n : big(Number(px) / k) + 1n); say(`the price goes to ${px}, book ${f(W.book(p).loss)} of ${f(W.money(p.lp))}`);
    for (const s of seats) if (W.size(p, s) !== 0n && chance(0.6)) { const r = look("op 21", () => W.closeWinner(s)); if (r.ok) { did("closed-by-the-pool"); for (let j = 0; j < 20; j++) W.step(p, px); look("op 16", () => W.settleAsk(s)); } }
    for (const s of seats) if (chance(0.7)) out(s);
    if (chance(0.5)) { const d = big(rnd() * rnd() * 3 * 216_000) + 1n; W.wait(Number(d)); W.step(p, px); did("quiet-days"); }
    if (chance(0.25)) { const a = (W.money(p.lp) * big(1 + rnd() * 60)) / 100n; W.must(W.payIx(6, p.lp, lp.publicKey, W.token(lp.publicKey, a), a), [lp]); did("paid-in"); say(`${f(a)} paid in`); }
    if (chance(0.25)) { const a = (core.parsePortfolio(W.data(p.lp)).capital * big(1 + rnd() * 90)) / 100n, r = W.send(rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, market: p.l.market.publicKey, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: lp.publicKey, destTok: W.token(lp.publicKey, 0n), mint: W.mint, vault: W.vault, tokenProgram: TOKEN, amount: a }), [lp]); did(r.ok ? "taken-out" : `taken-out-refused-${r.code}`); if (r.ok) say(`${f(a)} taken out`); }
  }
  if (!alive()) return did("market-ended"); live(); for (const s of seats) out(s); W.settle(); if (seats.some((s) => W.size(p, s) !== 0n)) return fail("somebody cannot leave");
  // B
  const E = W.money(p.lp), L = word(392), s0 = word(408), tenth = E / 10n, after = (l: bigint) => (l > 0n ? s0 + (l * DAY + tenth - 1n) / tenth : s0), shut = L > tenth ? after(L - tenth) : 0n, opens = after(L - tenth + E / 1_000n), small = (E * U) / 10_000n / px + 1n, fresh = W.sit(p, 1_000_000n * U);
  if (E < 100n * U) return did("a-pool-of-nothing"); const days = Number(shut > W.slot ? shut - s0 : 0n) / 216_000; if (days > worst.days) worst.days = days; const share = Number((L * 1000n) / E) / 10; if (share > worst.loss) worst.loss = share;
  // After a pause the mark saves up 50 slots of movement at most, and with nobody in the market it follows the feed's own limited price. So the keeper's
  // looks come every 25 slots before the asking, and an opening may be asked for as soon as the mark is at the price again.
  const at = (slot: bigint, late = 0) => { const first = slot - 3_000n; if (first > W.slot) W.wait(Number(first - W.slot)); while (slot > W.slot + 26n) W.step(p, px, 25); if (slot > W.slot) W.wait(Number(slot - W.slot)); W.step(p, px, 1);
    const from = W.slot; for (let k = 0; k < late && W.markOf(p) !== px; k++) W.step(p, px, 25); if (Number(W.slot - from) > worst.back) worst.back = Number(W.slot - from); };
  if (shut > W.slot + 40n) { did("shut"); for (const part of [rnd(), 1]) { const t = W.slot + big(Number(shut - W.slot - 20n) * part); at(t); if (W.slot >= shut) break; const r = W.fast(fresh, { buys: chance(0.5), qty: small }, { px }); if (r.ok || r.code !== 1024) fail(`an opening ${r.ok ? "lands" : `is refused with ${r.code}`} after ${Number(W.slot - s0) / 216_000} days, the loss is ${share} % of the pool: open after ${days}`); } }
  at(opens + 5n + (chance(0.3) ? big(rnd() * 400) * DAY : 0n), 1_000); const r = open(fresh, true, small); if (!r.ok) return fail(`still shut (${r.code}) after ${(Number(W.slot - s0) / 216_000).toFixed(2)} days: a loss of ${share} % of ${f(E)}, the rule says ${days.toFixed(2)}`); out(fresh); const r2 = open(fresh, false, small); if (!r2.ok) fail(`a short is refused (${r2.code})`); did("opened-again");
}
for (let i = 0; i < RUNS; i++) try { run(i); } catch (e: any) { if (bad++ < 4) console.log(`FAIL seed ${SEED} run ${i}: ${String(e?.stack ?? e).slice(0, 700)}`); }
if (!LIE && RUNS >= 24 && ((n["shut"] ?? 0) < 4 || (n["opened-again"] ?? 0) < RUNS / 2 || (n["looks-after-more-than-a-day"] ?? 0) < 5)) { bad++; console.log("FAIL too little happened"); }
console.log(`orders-book seed ${SEED}${LIE ? ` LIE ${LIE}` : ""}: ${RUNS} states, the worst loss ${worst.loss} % of the pool, the longest shut ${worst.days.toFixed(2)} days, the mark back at the price at most ${worst.back} slots after that, ${bad} found ${JSON.stringify(n)}`); process.exit(bad ? 1 : 0);

console.log("FAIL CIPLANT.random-2"); process.exit(1);
