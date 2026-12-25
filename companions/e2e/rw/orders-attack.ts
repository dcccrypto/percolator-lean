/**
 * Somebody with as much money and as many wallets as they want against the pool of a user's market, with the token's price in their hand. Two sentences are
 * searched for a way round them, with random moves out of everything that the programs let a trader do:
 *   A. A position that the pool closes (op 21) ends only by the fill, or when the last slot in which it could be filled has passed.
 *   B. Whoever holds what, and with every winner doing all that the programs allow: the pool loses at most a fifth of what it has left plus what the price moves
 *      until the close lands. Measured: from its best moment to its worst never more than `BOUND` % and 10 % for each day.
 *      Measured over 8 seeds, 48 runs: 18.5 % at most.
 *   C. In the plain stories nobody goes broke: the market's loss buffer pays nothing.
 * The moves: open as much as fits (one side, or both from two seats), close one side, ask on chain at a price that never comes, drop, sign new keys, take money
 * out down to the margin, new seats with little money, trade between two ordinary wallets (Core alone), take thin seats over into an ordinary wallet, op 18 (gone),
 * leave, and settle or close for others. The price: runs away, falls, saws, or always goes against the pool. The keeper comes every 9 to 27 slots, one pusher
 * posts every 9 slots, as in life. Env: SEED, RUNS, STEPS (of 9 slots), STYLE=both: only that story; LIE=1: the keeper never closes winners, 2: never thin seats, 3: it settles nothing.
 * 4: it never closes two seats against each other (op 23). Each lie must break a sentence, or the search is blind.
 * The first two runs of each seed are plain: four seats buy all there is and the price only rises; eight thin seats buy and it only falls. Random moves alone never
 * hold a full position through a doubling, so without these the search did not notice a keeper that never closes winners.
 * Every third run is "both": one person fills both sides from one to four seats each, the price runs to ten to three hundred times what it was (or to a fifth), and then one side (the loser's or, after a
 * turn, the other) leaves in parts of any size while the price goes on; the keeper is 0 to 2 rounds late. Review rw-public-1225-r1 took 91 % of a pool this way
 * and this search had not found it: its random moves never kept both sides full. BOUND (21) is what this search itself may find at most (worst so far 18.5); a person
 * who plans the parts does better, up to 25.9 % at a thousandfold: closed-swing.ts, docs/closed-dex.md 2c.
 */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as core from "../../core2/index.js";

const SEED = Number(process.env.SEED ?? 1), RUNS = Number(process.env.RUNS ?? 6), STEPS = Number(process.env.STEPS ?? 700), LIE = Number(process.env.LIE ?? 0), BOUND = Number(process.env.BOUND ?? 21);
let z = (SEED * 2654435761) >>> 0; const rnd = () => { z = (z + 0x6d2b79f5) >>> 0; let t = z; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const chance = (p: number) => rnd() < p, pick = <T>(x: T[]) => x[Math.floor(rnd() * x.length)], f = (x: bigint) => (Number(x) / 1e6).toFixed(2), abs = (x: bigint) => (x < 0n ? -x : x);
let bad = 0; const n: Record<string, number> = {}, did = (k: string, ok = true) => { n[ok ? k : `${k}-refused`] = (n[ok ? k : `${k}-refused`] ?? 0) + 1; };
const drops: number[] = [];

function run(i: number) {
  const style = i === 0 && !process.env.STYLE ? "pump" : i === 1 && !process.env.STYLE ? "crash" : i % 3 === 2 || process.env.STYLE === "both" ? "both" : pick(["up", "up", "against", "down", "saw"]), plain = style === "pump" || style === "crash", both = style === "both", half = 26, target = both ? pick([1_000n, 3_000n, 10_000n, 10_000n, 30_000n, 20n]) * U : 0n, every = pick([1, 1, 2, 3]), W = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, {}, 100n * U), feed = p.src.key, market = p.l.market.publicKey; W.donate(24, market, 5_000n * U);
  const seats: Seat[] = Array.from({ length: style === "crash" ? 8 : both ? 2 * pick([1, 1, 2, 4]) : 4 }, () => W.sit(p, (style === "crash" ? 700n : both ? 9_000_000n : 100_000n) * U)), wallets = [W.owner(200_000n * U), W.owner(200_000n * U)], honest = [W.sit(p, 2_000n * U), W.sit(p, 2_000n * U)]; let px = 100n * U, way = chance(0.5) ? 1 : -1, turn = 0;
  const forced = new Map<string, { at: bigint; size: bigint }>(), log: string[] = [], say = (x: string) => { log.push(`${W.slot} ${x}`); if (log.length > 40) log.shift(); }, fail = (why: string) => { if (bad++ < 3) console.log(`FAIL seed ${SEED} run ${i} (${style}, keeper every ${every}) slot ${W.slot}: ${why}\n  ${log.slice(-25).join("\n  ")}`); };
  const pos = (s: { pfl: PublicKey }) => W.size(p, s), poolPos = () => pos({ pfl: p.lp }), alive = () => core.parseMarket(W.data(market)).status === 0, name = (s: Seat) => `s${[...seats, ...honest].indexOf(s)}`;
  const quietly = (g: () => any) => { try { return g(); } catch (e: any) { return { ok: false, code: String(e?.message ?? e).slice(0, 60), logs: [] }; } };
  /** sentence A, after everything that was not the keeper's fill */
  const held = (what: string) => { for (const s of [...seats, ...honest]) { const w = forced.get(s.seat.toBase58()); if (!w || W.slot > w.at + 150n) continue; const x = W.seatOf(s); if (!x.forced && pos(s) === 0n) { did("out-by-his-own-order"); forced.delete(s.seat.toBase58()); } else if (!x.forced || x.askSlot !== w.at) { fail(`${name(s)} got out of its forced close by "${what}"`); forced.delete(s.seat.toBase58()); } else if (abs(pos(s)) !== w.size) { if (abs(pos(s)) > w.size) fail(`${name(s)} grew during its forced close by "${what}"`); else { did("taken-during-a-forced-close"); w.size = abs(pos(s)); } } } };
  const open = (s: Seat, buys: boolean, part = 100n) => { const has = pos(s); if (has !== 0n && has > 0n !== buys && has > 0n === way > 0 && chance(0.97)) return; /* a winner is not sold by mistake */ const room = quietly(() => W.book(p).room); if (typeof room !== "bigint" || room <= 0n) return did("open", false); let q = (room * U * 98n * part) / 10_000n / px; for (let k = 0; k < 14 && q > U / 100n; k++, q = (q * 3n) / 4n) { const r = quietly(() => W.fast(s, { buys, qty: q }, { px })); if (r.ok) { did("open"); say(`${name(s)} ${buys ? "buys" : "sells"} ${f(q)} at ${f(px)}`); return; } } did("open", false); };
  const act = () => { const s = pick(seats), good = way > 0, k = plain ? 0.36 + rnd() * 0.41 : rnd(), at = seats.indexOf(s); let what = "";
    if (k < 0.2) { what = "open"; open(s, chance(0.85) ? good : !good); }
    else if (k < 0.26) { what = "both sides"; const y = pick(seats); open(s, true); if (y !== s) open(y, false); }
    else if (k < 0.36) { what = "exit"; const t = seats.filter((x) => pos(x) !== 0n), l = chance(0.93) ? t.filter((x) => pos(x) > 0n !== good) : t; if (l.length) { const y = pick(l), r = quietly(() => W.fast(y, { buys: pos(y) < 0n, qty: chance(0.8) ? MAX : abs(pos(y)) / 3n + 1n, ro: true }, { px })); did("exit", r.ok); if (r.ok) say(`${name(y)} exits at ${f(px)}`); } }
    else if (k < 0.48) { what = "ask at a price that never comes"; const r = quietly(() => W.ask(s, { worst: pos(s) > 0n ? 1_000_000n * U : 1n, qty: chance(0.5) ? MAX : 1n })); did("ask", r.ok); }
    else if (k < 0.66) { what = "drop"; for (const y of seats) if (W.seatOf(y).asked) { const r = quietly(() => W.drop(y, chance(0.5) ? y.kp : y.key)); did("drop", r.ok); } }
    else if (k < 0.7) { what = "new key"; const r = quietly(() => W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place: 1, key: Keypair.generate().publicKey, keyEnd: MAX }), [s.kp])); did("key", r.ok); }
    else if (k < 0.77) { what = "money out"; const c = quietly(() => core.parsePortfolio(W.data(s.pfl)).capital); if (typeof c === "bigint" && c > 0n) { let r: any, m = c; for (let j = 0; j < 8; j++, m = (m * 3n) / 4n) { r = quietly(() => W.takeOut(s, m)); if (r.ok) break; } did("money-out", r.ok); if (r.ok) say(`${name(s)} takes ${f(m)} out`); } }
    else if (k < 0.8) { what = "money in"; quietly(() => W.must(W.payIx(6, s.pfl, s.kp.publicKey, W.token(s.kp.publicKey, 50_000n * U), 50_000n * U), [s.kp])); did("money-in"); }
    else if (k < 0.807) { what = "a trade between wallets"; const q = (BigInt(Math.floor(1 + rnd() * 3_000)) * U * U) / W.markOf(p), [a, b] = chance(0.5) ? wallets : [wallets[1], wallets[0]], r = quietly(() => W.send([...wallets.filter((o) => W.held(o.pfl).length).map((o) => W.refreshOf(o.pfl)), W.tradeIx(market, a, b, q)], [a.kp, b.kp])); did("wallet-trade", r.ok); if (r.ok) say(`wallets trade ${f(q)}`); }
    else if (k < 0.9) { what = "a wallet takes over"; for (const y of [...seats, ...honest]) if (pos(y) !== 0n) { const o = pick(wallets), r = quietly(() => W.coreTake(p, y.pfl, o, abs(pos(y)))); if (r.ok) { did("taken-by-a-wallet"); say(`a wallet takes ${name(y)} over`); } } }
    else if (k < 0.95) { what = "op 18"; const r = quietly(() => W.op18(s, pick([...seats, ...wallets]).pfl, U)); if (r.ok) fail("op 18 landed"); did("op-18", r.ok); }
    else if (k < 0.98) { what = "leave"; const r = quietly(() => W.leave(s)); did("leave", r.ok); if (r.ok) { W.portfolios.splice(W.portfolios.findIndex((x: PublicKey) => x.equals(s.pfl)), 1); W.wait(1); seats[at] = W.sit(p, 100_000n * U, 0n, s.kp); forced.delete(s.seat.toBase58()); } }
    else { what = "a new thin seat"; if (seats.length < 8) { const y = W.sit(p, BigInt(Math.floor(200 + rnd() * 2_000)) * U); seats.push(y); open(y, chance(0.5), 30n); } }
    held(what); };
  const keeper = (only23 = false) => { const all = [...seats, ...honest];
    if (LIE !== 3 && !only23) for (const s of all) { const x = W.seatOf(s); if (!x.asked) continue; const r = quietly(() => W.settleAsk(s)); if (r.ok) { did(x.forced ? "forced-filled" : "ask-settled"); say(`${name(s)} settled${x.forced ? " by force" : ""}, ${f(pos(s))} left`); forced.delete(s.seat.toBase58()); } else if (x.forced && r.code !== ord.OERR.notYet) { did(`forced-not-settled-${r.code}`); if (W.slot > x.askSlot + 60n && W.slot <= x.askSlot + 150n) fail(`${name(s)}: the forced close is refused with ${r.code}`); } }
    if (LIE !== 2 && !only23) { const l = all.filter((s) => pos(s) !== 0n).sort((a, b) => (abs(pos(b)) > abs(pos(a)) ? 1 : -1)); for (let j = 0; j < l.length; j += 7) { const part = l.slice(j, j + 7), r = quietly(() => W.under(p, part)); if (!r.ok) { did(`under-refused-${r.code}`); continue; } for (const e of (r.logs as string[]).filter((y) => /^Program log: 0xac, /i.test(y))) { const how = BigInt(e.slice(13).split(", ")[1]); did(how === 1n ? "under-closed" : "under-broke"); say(`op 22 ${how}: ${e.slice(13)}`); } for (const s of part) if (!W.seatOf(s).asked) forced.delete(s.seat.toBase58()); } }
    if (LIE !== 4 && alive()) for (let j = 0; j < 8 && quietly(() => W.over(p)) > 0n; j++) { const l = [...all].sort((a, b) => (pos(b) > pos(a) ? 1 : -1)), a = l[0], b = l[l.length - 1]; if (pos(a) <= 0n || pos(b) >= 0n) break; const was = pos(a), r = quietly(() => W.two(p, a, b)); did("two", r.ok); if (!r.ok) { did(`two-refused-${r.code}`); break; } say(`op 23: ${name(a)} and ${name(b)}, ${f(was - pos(a))}`);
      for (const s of [a, b]) { const w = forced.get(s.seat.toBase58()); if (w) { w.size = abs(pos(s)); if (!W.seatOf(s).asked) forced.delete(s.seat.toBase58()); } } }
    if (LIE !== 1 && alive() && !only23) { let b = quietly(() => W.book(p)); if (b.closeWinners) for (const s of all.sort((x, y) => (abs(pos(y)) > abs(pos(x)) ? 1 : -1))) { const q = pos(s), pool = poolPos(); if (q === 0n || pool === 0n || q > 0n === pool > 0n || forced.has(s.seat.toBase58()) && W.slot <= forced.get(s.seat.toBase58())!.at + 150n) continue; const r = quietly(() => W.closeWinner(s)); did("winner-asked", r.ok); if (r.ok) { forced.set(s.seat.toBase58(), { at: W.slot, size: abs(q) }); say(`op 21 on ${name(s)}, ${f(q)}, pool ${f(pool)} at ${f(W.markOf(p))}`); } else if (r.code !== ord.OERR.calm) fail(`op 21 on ${name(s)} refused with ${r.code}`); } } };
  const loss0 = core.parseMarket(W.data(market)).buffer; let fast = false, best = W.money(p.lp), bestAt = W.slot, worst = 0;
  for (let t = 0; t < (both ? Math.min(STEPS, 220) : STEPS) && alive(); t++) {
    const pool = poolPos(), mark = W.markOf(p); if (style === "against" && pool !== 0n) way = pool > 0n ? -1 : 1; else if (style === "up") way = 1; else if (style === "down") way = -1; else if (chance(0.03)) way = -way;
    const full = abs(pool) * mark > (best * U * 15n) / 100n; if (chance(fast ? 0.006 : full ? 0.25 : 0.01)) fast = !fast; const lead_ = fast ? 2_000 : pick([0, 0, 0, 5, 9, 40]); /* the two plain stories: everybody buys all there is, then the price only runs */ if (plain) way = style === "pump" ? 1 : -1; if (plain && t < 25) for (const s of seats) open(s, true); if (both) { if (t === 0) way = target > 100n * U ? 1 : -1; if (t === half) { for (let j = 0; j < 900 && (way > 0 ? W.markOf(p) < target : W.markOf(p) > target); j++) { W.step(p, target, 13); if (j % every === 0) keeper(true); } px = W.markOf(p); say(`the price ran to ${f(px)}`); } if (t > half + 60 && chance(0.01)) way = -way; if (t < 25) seats.forEach((s, j) => open(s, j % 2 === 0)); } const lead = plain ? (t < 25 ? 0 : 2_000) : both ? (t < 25 ? 0 : pick([0, 800, 800, 2_000])) : lead_;
    if (both && t > half && chance(pool === 0n ? 0.5 : 0.05)) { const lose = seats.filter((s) => pos(s) !== 0n && pos(s) > 0n !== way > 0); if (lose.length) { const y = lose.sort((a, b) => (abs(pos(b)) > abs(pos(a)) ? 1 : -1))[0], part = chance(0.5) ? 1n : BigInt(1 + Math.floor(rnd() * 5)); let q = abs(pos(y)) / part + 1n; for (let k = 0; k < 24; k++, q = (q * 9n) / 10n) { const r = quietly(() => W.fast(y, { buys: pos(y) < 0n, qty: q, ro: true }, { px: mark })); if (r.ok) { did("leaves-in-parts"); say(`${name(y)} leaves with ${f(q)}, ${f(pos(y))} left`); break; } } } } px = way > 0 ? (mark * BigInt(10_000 + lead)) / 10_000n : (mark * 10_000n) / BigInt(10_000 + lead); if (px < U / 100n) px = U / 100n; if (px > 100_000n * U) px = 100_000n * U;
    W.wait(9); quietly(() => W.posts(feed, [0, 1, 2].map((k) => (k === turn % 3 ? px : null)))); turn++; quietly(() => W.send(W.priceIxs(p.l)));
    if (chance(0.7) && !both && !(plain && t < 25)) for (let k = Math.floor(rnd() * 4); k >= 0; k--) quietly(act); if (!plain && !both && chance(0.1)) { const h = pick(honest); if (pos(h) === 0n) open(h, chance(0.5), 4n); else quietly(() => W.exit(h, px)); }
    if (process.env.DBG && t % 25 === 0) console.log(t, `mark ${f(W.markOf(p))} px ${f(px)} pool ${f(quietly(() => W.money(p.lp)))} pos ${f(poolPos())} seats ${seats.map((s) => f(pos(s)))} ${JSON.stringify(n)}`);
    if (t % every === 0) keeper(); held("time");
    if (plain && alive() && core.parseMarket(W.data(market)).buffer < loss0) { fail(`a seat went broke with a keeper at work: the loss buffer is down to ${f(core.parseMarket(W.data(market)).buffer)}`); break; }
    const now = quietly(() => W.money(p.lp)); if (typeof now !== "bigint") continue; if (now > best) { best = now; bestAt = W.slot; } const days = Number(W.slot - bestAt) / 216_000, lost = 100 - (Number(now) / Number(best)) * 100; if (lost - 10 * days > worst) worst = lost - 10 * days;
  }
  try { W.settle(); } catch (e: any) { if (!plain) throw e; fail(`somebody went broke with a keeper at work: ${String(e?.message).slice(0, 40)}`); console.log(`run ${i}: ${style}, somebody went broke`); return; }
  if (!W.conserved()) fail("money is not conserved"); drops.push(worst); if (worst > BOUND) fail(`the pool lost ${worst.toFixed(1)} % (${f(best)} at its best, mark now ${f(W.markOf(p))})`); did(`market-${alive() ? "goes-on" : "ended"}`);
  console.log(`run ${i}: ${style}, keeper every ${every * 9} slots, pool at worst -${worst.toFixed(1)} %, mark ${f(W.markOf(p))}`);
}
for (let i = 0; i < RUNS; i++) run(i);
if (!LIE && RUNS >= 6 && (process.env.STYLE === "both" ? (n["two"] ?? 0) < 50 || (n["leaves-in-parts"] ?? 0) < 5 : (n["forced-filled"] ?? 0) < 2 || (n["under-closed"] ?? 0) < 1)) { bad++; console.log("FAIL too little happened"); }
console.log(`orders-attack seed ${SEED}${LIE ? ` LIE ${LIE}` : ""}: ${RUNS} runs of ${STEPS} steps, worst -${Math.max(...drops).toFixed(1)} %, ${bad} found ${JSON.stringify(n)}`); process.exit(bad ? 1 : 0);
