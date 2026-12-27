/**
 * The mark of a user's market waits while its pool is past its stop (docs/pool-orders.md, "Whoever can move the price"), on the compiled programs.
 *  waits     at the stop the mark stays, whatever the feed says; the other way it is free; after the closes it follows, no faster than a 1500th a slot, with 25 slots' worth from the wait at most; and nobody keeps it there with one atom after each close
 *  funding   the same with a funding rate: a crank that finds the mark waiting charges nothing, so it does not take the slot from the crank that follows the closes; what is owed is charged after the wait
 *  same      one function decides whether a price of the pushers counts: in every slot after an agreement, however often they post again, the mark moves on it exactly if ops 16, 22 and 23 take it
 *  accounts  which accounts `Crank` takes: the market's own controller config and the portfolio that it names, else 984
 *  pace      the mark's own speed: a tenth at most, a 1500th for each slot, what is left stays; the client says the same
 *  alone     nobody looks for ten minutes: the pool loses no more than up to its stop; one look closes the seat
 * ONLY=section,.. runs some of them.
 */
import { Keypair } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { packFunding, U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
import * as fr from "../../client/feedrelay.js";
import * as ord from "../../client/orders.js";
const ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean), f = (x: any) => (Number(x) / 1e6).toFixed(2), PLENTY = 100_000n * U; let good = 0, bad = 0;
const check = (id: string, c: boolean, text = "") => { if (c) good++; else { bad++; console.log(`FAIL ${id}: ${text}`); } };
const ok = (id: string, r: any) => check(id, r.ok, `REFUSED ${r.code}\n${(r.logs ?? []).slice(-6).join("\n")}`), no = (id: string, r: any, code: number) => check(id, !r.ok && r.code === code, `${r.ok ? "LANDED" : r.code} (want ${code})`);
const section = (n: string, g: () => void) => { if (ONLY.length && !ONLY.includes(n)) return; try { g(); } catch (e: any) { check(`${n}.crash`, false, String(e?.stack ?? e).slice(0, 1200)); } };
const start = (money = 50_000n * U, dials: any = {}, terms: any = {}) => { const W: any = new OrderWorld(), p: GPool = W.user(money, terms, dials, 100n * U, 100_000_000n * U); W.all(p.src.key, 100n * U); W.must(W.priceIxs(p.l)); return { W, p }; };
const take = (W: any, p: GPool, buys: boolean, qty: bigint, money = PLENTY): Seat => { const s = W.sit(p, money), r = W.fast(s, { buys, qty }, { px: W.markOf(p) }); if (!r.ok) throw new Error(`open ${r.code}`); return s; };
/** the book says: a loss of all that the pool has. With `false`: no loss */
const stop = (W: any, p: GPool, on = true) => W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(on ? W.money(p.lp) : 0n, 392); b.writeBigUInt64LE(W.markOf(p), 400); b.writeBigUInt64LE(W.slot, 408); });
const cfgOf = (W: any, p: GPool) => fr.parseRelayCfg(W.data(p.l.oracleCfg.publicKey)), crank = (W: any, p: GPool) => W.send(W.priceIxs(p.l));
const clientWaits = (W: any, p: GPool) => ord.markWaits(W.data(p.rcfg), { maxMoveBps: W.of(p.l.market.publicKey, "maxMoveBps"), mark: W.markOf(p), slot: W.slot, equity: W.money(p.lp), owed: W.owed(p), position: W.size(p, { pfl: p.lp }) });
/** the feed's own limit lets a price through with the second post */
const feedTo = (W: any, feed: any, px: bigint) => { for (let i = 0; i < 2; i++) { W.wait(20); W.all(feed, px); } };
const says = (W: any, p: GPool, r: any) => (r.logs as string[]).some((l) => /^Program log: 0x81, /i.test(l));

section("waits", () => { for (const buys of [true, false]) {
  const t = buys ? "long" : "short", on = (px: bigint, pct: bigint) => (buys ? (px * (100n + pct)) / 100n : (px * (100n - pct)) / 100n), { W, p } = start(), feed = p.src.key, s = take(W, p, buys, 40n * U); W.settle();
  W.wait(100); W.all(feed, on(1000n * W.markOf(p), 1n) / 1009n); ok(`${t}.small-step`, crank(W, p)); check(`${t}.something-was-left`, cfgOf(W, p).paceLeft > 0n);
  const lim = () => W.feedOf(feed).limPrice as bigint;
  stop(W, p); const m = W.markOf(p), pace = () => { const c = cfgOf(W, p); return `${c.paceSlot} ${c.paceLeft} ${c.paceAgg}`; }, pace0 = pace(); let up = m, seen = 0, same = true;
  for (let i = 0; i < 40; i++) { W.wait(10); up = on(up, 1n); W.all(feed, up); const r = crank(W, p); ok(`${t}.crank-lands`, r); if (says(W, p, r)) seen++; if (W.markOf(p) !== m) same = false; }
  check(`${t}.the-mark-stays`, same && seen >= 39, `${f(m)} -> ${f(W.markOf(p))}, ${seen} events`); check(`${t}.the-feed-goes-on`, lim() !== m);
  check(`${t}.client`, clientWaits(W, p) === (buys ? "up" : "down"));
  // the seat is closed at the mark, though the feed is far away by now, and the price is one that everybody knows
  const pool0 = W.money(p.lp); ok(`${t}.op21`, W.closeWinner(s)); ok(`${t}.op16`, W.settleAsk(s)); check(`${t}.closed`, W.size(p, s) === 0n && W.conserved()); check(`${t}.costs-the-pool-nothing`, W.money(p.lp) >= pool0, `${f(pool0)} -> ${f(W.money(p.lp))}`);
  check(`${t}.the-wait-writes-nothing-of-the-pace`, pace() === pace0, `${pace0} -> ${pace()}`); // neither uses the pushers' agreement up nor saves anything up
}
for (const buys of [true, false]) { // the pool is well again while the seat is still there: the mark goes 25 slots' worth, not the tenth of the 400 slots before, and no more until they agree again
  const t = buys ? "long" : "short", { W, p } = start(), feed = p.src.key; take(W, p, buys, 40n * U); W.settle(); stop(W, p); const m = W.markOf(p); let px = m;
  for (let i = 0; i < 40; i++) { W.wait(10); px = buys ? (px * 101n) / 100n : (px * 99n) / 100n; W.all(feed, px); ok(`${t}.well.crank`, crank(W, p)); } check(`${t}.well.waited`, W.markOf(p) === m); stop(W, p, false); W.wait(10); W.all(feed, px); for (let i = 0; i < 12; i++) { ok(`${t}.well.crank`, crank(W, p)); W.wait(1); }
  const n = W.markOf(p) as bigint, went = Number(buys ? n - m : m - n) / Number(m) * 1500; check(`${t}.well.goes-25-slots`, went > 24.6 && went <= 25.4, `${f(m)} -> ${f(n)}, ${went.toFixed(1)} slots`); }
for (const buys of [true, false]) for (const [every, off] of [[10, 5], [10, 9], [50, 7], [5, 3]] as const) { // aw12-c48: one person has both sides, sends a crank in every slot and lets one atom go after each close. The pushers agree between the keeper's looks, on a price
  // less than a tenth away. Until 27 Dec their crank used the agreement up while the mark waited, and the mark stood for as long as the pool was past its stop. Now it stands from one look to the next
  const t = `held.${buys ? "long" : "short"}.${every}.${off}`, { W, p } = start(), feed = p.src.key, win = take(W, p, buys, 40n * U), lose = take(W, p, !buys, 40n * U); W.settle(); const m = W.markOf(p) as bigint, eq = W.money(p.lp) as bigint, to = buys ? (m * 105n) / 100n : (m * 95n) / 100n;
  W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(eq / 5n + eq / 100n, 392); b.writeBigUInt64LE(m, 400); b.writeBigUInt64LE(W.slot, 408); }); const atom = () => W.fast(lose, { buys, qty: 1n, ro: true }, { px: W.feedOf(feed).price }).ok;
  let last = m, run = 0, longest = 0, atoms = atom() ? 1 : 0, closes = 0; for (let i = 1; i <= 600; i++) { W.wait(1); if (i % every === off) W.all(feed, to);
    if (i % every === 0) { if (W.closeWinner(win).ok && W.settleAsk(win).ok) closes++; crank(W, p); if (atom()) atoms++; } crank(W, p); const x = W.markOf(p) as bigint; if (x === last && x !== to) longest = Math.max(longest, ++run); else run = 0; last = x; }
  check(`${t}.the-person-does-it`, atoms > 550 / every && closes > 550 / every, `${atoms} atoms, ${closes} closes`); check(`${t}.no-longer-than-two-looks`, longest <= 2 * every + 10, `${longest} slots`); check(`${t}.the-mark-gets-there`, last === to, `${f(m)} -> ${f(last)}, the price ${f(to)}`); }
for (const buys of [true, false]) { // the same with the keeper, the agreements and the person's cranks out of step in every way: agreements every 15 slots, 0 to 14 after a look; the person cranks in every slot, only right after each agreement, or only right before each look
  let worst = 0, late = 0; for (const every of [10, 15]) for (let off = 0; off < 15; off++) for (const how of ["each", "after", "before"]) { const { W, p } = start(), feed = p.src.key, win = take(W, p, buys, 40n * U), lose = take(W, p, !buys, 40n * U); W.settle(); const m = W.markOf(p) as bigint, eq = W.money(p.lp) as bigint, to = buys ? (m * 103n) / 100n : (m * 97n) / 100n;
    W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(eq / 5n + eq / 100n, 392); b.writeBigUInt64LE(m, 400); b.writeBigUInt64LE(W.slot, 408); }); const atom = () => W.fast(lose, { buys, qty: 1n, ro: true }, { px: W.feedOf(feed).price }); atom(); let last = m, run = 0, longest = 0, there = 0;
    for (let i = 1; i <= 240 && !there; i++) { W.wait(1); if (i % 15 === off) W.all(feed, to); if (how === "each" || (how === "after" && i % 15 === (off + 1) % 15) || (how === "before" && i % every === every - 1)) crank(W, p);
      if (i % every === 0) { if (W.closeWinner(win).ok) W.settleAsk(win); crank(W, p); atom(); } const x = W.markOf(p) as bigint; if (x === last) longest = Math.max(longest, ++run); else run = 0; last = x; if (x === to) there = i; }
    if (!there) late++; worst = Math.max(worst, longest); check(`offsets.${buys ? "long" : "short"}.${every}.${off}.${how}`, there > 0 && longest <= 60, `there after ${there} slots, longest stand ${longest}, ${f(m)} -> ${f(last)}, the price ${f(to)}`); }
  console.log(`offsets ${buys ? "long" : "short"}: 90 ways out of step, ${late} did not get there, the longest stand ${worst} slots`); }
for (const buys of [true, false]) for (const wait of [15, 150, 3000]) for (const [a, b] of [[1, 2], [1, 4], [5, 20], [25, 50]] as const) { // a long wait with an agreement every 15 slots; it ends, and the first two agreements come a and b slots later, then one every 6. In no stretch of time more slots than went by, and 25; in 150 slots what the page says
  const t = `long-wait.${buys ? "long" : "short"}.${wait}.${a}-${b}`, { W, p } = start(500_000n * U), feed = p.src.key; take(W, p, buys, 40n * U); W.settle(); stop(W, p); const m = W.markOf(p) as bigint, far = (x: bigint) => (buys ? (x * 13n) / 10n : (x * 7n) / 10n);
  for (let i = 15; i <= wait; i += 15) { W.wait(15); W.all(feed, far(m)); crank(W, p); } check(`${t}.waited`, W.markOf(p) === m); stop(W, p, false); const marks: [number, number][] = [[0, Number(m)]]; let two = 0;
  for (let i = 1; i <= 170; i++) { W.wait(1); if (i === a || i === b || (i > b && (i - b) % 6 === 0)) W.all(feed, far(W.markOf(p))); crank(W, p); marks.push([i, Number(W.markOf(p))]); if (i === b + 2) two = Math.abs(Math.log(Number(W.markOf(p)) / Number(m))) * 1500; }
  let over = 0, in150 = 0; for (let i = 0; i < marks.length; i++) for (let j = i + 1; j < marks.length; j++) { const l = Math.abs(Math.log(marks[j][1] / marks[i][1])) * 1500, dt = marks[j][0] - marks[i][0]; over = Math.max(over, l - dt); if (dt <= 150) in150 = Math.max(in150, Math.abs(marks[j][1] / marks[i][1] - 1) * 100); }
  check(`${t}.first-two`, two <= b + 2 + 25 + 0.8, `${two.toFixed(1)} slots' worth ${b + 2} slots after the wait`); check(`${t}.time-and-25`, over <= 25.8, `${over.toFixed(1)} over the time`); check(`${t}.in-150`, in150 > 9 && in150 <= 12.4, `${in150.toFixed(2)} % in 150 slots`); if (wait === 3000) console.log(`${t}: ${two.toFixed(1)} slots' worth after the first two, at most ${in150.toFixed(2)} % in 150 slots`); }
for (const buys of [true, false]) { // the other way: the pool wins by it
  const t = buys ? "long" : "short", { W, p } = start(), feed = p.src.key; take(W, p, buys, 40n * U); W.settle(); stop(W, p); const m = W.markOf(p); feedTo(W, feed, buys ? (m * 98n) / 100n : (m * 102n) / 100n); ok(`${t}.back.crank`, crank(W, p)); check(`${t}.back.moves`, W.markOf(p) !== m, f(W.markOf(p)));
}
for (const [n, qty] of [["atom", 1n], ["dust", U / 100n], ["crumb", 2n * U], ["more", 3n * U]] as const) for (const buys of [true, false]) { // no size is let through: until 27 Dec less than a 200th of the pool's money ($250) was
  const t = `${n}.${buys ? "long" : "short"}`, { W, p } = start(), feed = p.src.key, big = take(W, p, buys, 40n * U); if (qty < U) ok(`${t}.leaves`, W.fast(big, { buys: !buys, qty: 40n * U - qty, ro: true }, { px: W.markOf(p) })); else { ok(`${t}.leaves`, W.exit(big, W.markOf(p))); take(W, p, buys, qty); } W.settle();
  stop(W, p); const m = W.markOf(p); feedTo(W, feed, buys ? (m * 102n) / 100n : (m * 98n) / 100n); ok(`${t}.crank`, crank(W, p)); check(`${t}.waits`, W.markOf(p) === m, f(W.markOf(p))); check(`${t}.client`, clientWaits(W, p) === (buys ? "up" : "down"));
  if (qty >= U) continue; // whoever wants the mark to go on can close it, however small
  ok(`${t}.op21`, W.closeWinner(big)); ok(`${t}.op16`, W.settleAsk(big)); check(`${t}.closed`, W.size(p, big) === 0n && W.conserved()); feedTo(W, feed, buys ? (m * 104n) / 100n : (m * 96n) / 100n); ok(`${t}.after`, crank(W, p)); check(`${t}.goes-on`, W.markOf(p) !== m, f(W.markOf(p)));
}
for (const buys of [true, false]) { // and if nobody ever does, the book forgets what the pool is past its stop, and the mark goes on with the atom still there, as far as it likes
  const t = `atom-alone.${buys ? "long" : "short"}`, { W, p } = start(), feed = p.src.key, s = take(W, p, buys, 40n * U); ok(`${t}.leaves`, W.fast(s, { buys: !buys, qty: 40n * U - 1n, ro: true }, { px: W.markOf(p) })); W.settle(); const m = W.markOf(p) as bigint, eq = W.money(p.lp) as bigint, on = (x: bigint) => (buys ? (x * 1004n) / 1000n : (x * 996n) / 1000n);
  W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(eq / 5n + eq / 100n, 392); b.writeBigUInt64LE(m, 400); b.writeBigUInt64LE(W.slot, 408); }); // a hundredth past the stop: a tenth of a day, 21,600 slots
  let px = m; const go = (n: number) => { for (let i = 0; i < n; i++) { W.wait(20); px = on(px); W.all(feed, px); ok(`${t}.crank`, crank(W, p)); } }; go(20); check(`${t}.waits`, W.markOf(p) === m, f(W.markOf(p))); W.wait(21_600 - 440); W.all(feed, px); crank(W, p); check(`${t}.still-waits`, W.markOf(p) === m, f(W.markOf(p))); W.wait(80); px = m; go(60);
  check(`${t}.goes-on-with-the-atom`, W.size(p, s) === (buys ? 1n : -1n) && (buys ? W.markOf(p) > (m * 120n) / 100n : W.markOf(p) < (m * 82n) / 100n), `${f(m)} -> ${f(W.markOf(p))}`); check(`${t}.costs-nothing`, eq - (W.money(p.lp) as bigint) <= 100n, `${eq - (W.money(p.lp) as bigint)} units`); }
{ // before the stop nothing changes, and a market whose pool holds nothing never waits
  const { W, p } = start(), feed = p.src.key; take(W, p, true, 40n * U); W.settle(); const m = W.markOf(p); feedTo(W, feed, (m * 102n) / 100n); ok("calm.crank", crank(W, p)); check("calm.moves", W.markOf(p) > m);
  const b = take(W, p, false, 40n * U); void b; W.settle(); stop(W, p); const m1 = W.markOf(p); feedTo(W, feed, (m1 * 102n) / 100n); ok("even.crank", crank(W, p)); check("even.moves", W.markOf(p) !== m1); }
});

section("funding", () => {
for (const buys of [true, false]) for (const [every, minDt, max] of [[25, 25n, 0n], [10, 10n, 0n], [25, 25n, 5n], [25, 25n, 100n], [13, 10n, 5n], [50, 25n, 5n], [10, 10n, 100n]] as const) for (const who of ["person", "keeper"]) { // aw14-c49: Core takes one update a slot. Until 27 Dec a crank in the wait charged the
  // funding in it, so whoever cranked in the slot of a look before the closes, the keeper itself too, kept the mark where it was: with one atom after each close for as long as the pool was past its stop
  const t = `lead.${buys ? "long" : "short"}.${every}.${minDt}.${max}.${who}`, { W, p } = start(50_000n * U, {}, { fundingCfg: max ? packFunding({ max, base: 5n }) : 0n }), feed = p.src.key; W.patch(p.l.oracleCfg.publicKey, (b: Buffer) => b.writeBigUInt64LE(minDt, 312));
  const win = take(W, p, buys, 40n * U), lose = take(W, p, !buys, 40n * U); W.settle(); const m = W.markOf(p) as bigint, eq = W.money(p.lp) as bigint, to = buys ? (m * 105n) / 100n : (m * 95n) / 100n;
  W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(eq / 5n + eq / 100n, 392); b.writeBigUInt64LE(m, 400); b.writeBigUInt64LE(W.slot, 408); }); const atom = () => W.fast(lose, { buys, qty: 1n, ro: true }, { px: W.feedOf(feed).price }).ok; atom();
  let last = m, run = 0, longest = 0, there = 0, closes = 0; for (let i = 1; i <= 900 && !there; i++) { W.wait(1); if (i % 15 === 4) W.all(feed, to); if (i % every === 0) { crank(W, p); if (W.closeWinner(win).ok && W.settleAsk(win).ok) closes++; crank(W, p); atom(); } else if (who === "person") crank(W, p);
    const x = W.markOf(p) as bigint; if (x === last) longest = Math.max(longest, ++run); else run = 0; last = x; if (x === to) there = i; }
  check(t, there > 0 && longest <= 2 * every + 15 && closes > 0, `there after ${there} slots, longest stand ${longest}, ${closes} closes, ${f(m)} -> ${f(last)}, the price ${f(to)}`); }
for (const buys of [true, false]) { // nothing is lost: after a wait of 600 slots the first crank charges what the same market without a wait has charged in many
  const t = `owed.${buys ? "long" : "short"}`, K = (W: any, p: GPool) => (W.data(p.l.oracleCfg.publicKey) as Buffer).readBigUInt64LE(328), one = (wait: boolean) => { const { W, p } = start(500_000n * U, {}, { fundingCfg: packFunding({ base: 100n, max: 100n }) }), feed = p.src.key; take(W, p, buys, 40n * U); W.settle(); const m = W.markOf(p) as bigint; W.wait(30); W.all(feed, m); crank(W, p);
    if (wait) stop(W, p); const k0 = K(W, p), at = W.of(p.l.market.publicKey, "lastOracleSlot") as bigint; for (let i = 0; i < 40; i++) { W.wait(15); W.all(feed, wait ? (buys ? (m * 103n) / 100n : (m * 97n) / 100n) : m); ok(`${t}.crank`, crank(W, p)); } const during = K(W, p) - k0, same = W.of(p.l.market.publicKey, "lastOracleSlot") === at && W.markOf(p) === m;
    if (wait) stop(W, p, false); W.wait(30); W.all(feed, m); crank(W, p); return { during, all: K(W, p) - k0, same }; };
  const a = one(true), b = one(false); check(`${t}.the-wait-takes-no-slot`, a.during === 0n && a.same, `${a.during} charged in the wait`); check(`${t}.nothing-is-lost`, b.all > 0n && Math.abs(Number(a.all) / Number(b.all) - 1) < 0.01, `${a.all} after the wait, ${b.all} without one`); }
{ // a wait that never ends: the market does not count as one without a price
  const { W, p } = start(50_000n * U, {}, { fundingCfg: packFunding({ base: 5n, max: 5n }) }), feed = p.src.key; take(W, p, true, 40n * U); W.settle(); const m = W.markOf(p) as bigint; let oldest = 0; for (let i = 0; i < 700; i++) { if (i % 20 === 0) stop(W, p); W.wait(15); W.all(feed, (m * 103n) / 100n); crank(W, p); oldest = Math.max(oldest, Number(W.slot - W.of(p.l.market.publicKey, "lastOracleSlot"))); }
  check("fresh.the-mark-waited", W.markOf(p) === m); check("fresh.core-hears-of-it-in-time", oldest >= 3900 && oldest < 4200, `at most ${oldest} slots between two updates, Core allows 4500`); }
});

section("same", () => { // the posts are of slots 0, 14, 28 of a round of 42; the newest and the oldest agree, then they go on posting without agreeing
  for (const op of ["16", "22", "23"]) { let both = 0, neither = 0;
    for (const more of [0, 1, 2, 3, 4, 6, 9]) for (const late of [1, 13]) for (const pause of [false, true]) {
      const { W, p } = start(op === "22" ? 100_000n * U : 50_000n * U, op === "22" ? { lLaunch: 300n } : {}), feed = p.src.key; W.donate(24, p.l.market.publicKey, 5_000n * U); const one = (i: number, v: bigint) => W.posts(feed, [0, 1, 2].map((k) => (k === i ? v : null)));
      let a: Seat, b: Seat | null = null; if (op === "22") a = take(W, p, false, 3n * U, 105n * U); else a = take(W, p, true, op === "23" ? 80n * U : 40n * U); if (op === "23") b = take(W, p, false, 80n * U); W.settle();
      if (op === "22") for (let i = 0; i < 200 && W.markOf(p) < 121n * U; i++) { W.wait(9); W.all(feed, (W.markOf(p) * 1005n) / 1000n); crank(W, p); }
      if (op === "23") for (let i = 0; i < 4000 && W.over(p) === 0n; i++) { W.wait(9); W.all(feed, (W.markOf(p) * 1006n) / 1000n); crank(W, p); }
      const v = W.feedOf(feed).limPrice as bigint; for (const [i, x] of [[0, 1004n], [1, 1060n]] as const) { W.wait(14); one(i, (v * x) / 1000n); } W.wait(14); one(2, (v * 1004n) / 1000n); const at = W.feedOf(feed).aggTime === W.ts;
      if (op === "16") { stop(W, p); ok("same.op21", W.closeWinner(a)); }
      if (pause) W.wait(110); for (let j = 0; j < more; j++) { W.wait(14); one(j % 3, (v * BigInt(1150 + 40 * j)) / 1000n); } W.wait(late); check("same.agreed", at);
      if (op === "16") stop(W, p, false); // so that the mark may move
      const was = W.size(p, a), r1 = op === "16" ? W.settleAsk(a) : op === "22" ? W.under(p, [a]) : W.two(p, a, b), r2 = crank(W, p), age = W.slot - W.feedOf(feed).publishSlot; const did = r1.ok && W.size(p, a) !== was;
      check(`same.${op}.${more}.${late}.${pause}`, did === r2.ok && (r1.ok || r1.code === 1052), `price ${age} slots old: op ${op} ${did ? "closes" : r1.ok ? "has nothing to do" : r1.code} (margin ${f(W.money(a.pfl))}, mark ${f(W.markOf(p))}), the relay ${r2.ok ? "ok" : r2.code}`); if (did) both++; else neither++; }
    check(`same.${op}.not-empty`, both > 5 && neither > 2, `${both} ${neither}`); }
});

section("accounts", () => {
  const { W, p } = start(), feed = p.src.key, q: GPool = W.user(20_000n * U, {}, {}, 100n * U, 100_000_000n * U), s = take(W, p, true, 40n * U); void s; W.settle(); stop(W, p); W.wait(5); W.all(feed, 101n * U); W.all(q.src.key, 100n * U); 
  const R = W.relayOf(p.l), own = { cfg: p.rcfg, lpPortfolio: p.lp }, go = (pool: any) => W.send(W.crankIx({ ...R, pool })), m = W.markOf(p);
  no("accounts.none", go(undefined), 984); no("accounts.of-another-market", go({ cfg: q.rcfg, lpPortfolio: q.lp }), 984); no("accounts.anothers-portfolio", go({ ...own, lpPortfolio: q.lp }), 984); no("accounts.anothers-config", go({ ...own, cfg: q.rcfg }), 984); no("accounts.swapped", go({ cfg: p.lp, lpPortfolio: p.rcfg }), 984);
  const copy = Keypair.generate().publicKey; W.set(copy, W.data(p.rcfg), Keypair.generate().publicKey); no("accounts.copy-of-another-program", go({ ...own, cfg: copy }), 984); W.set(copy, W.data(p.rcfg), W.core); no("accounts.copy-of-core", go({ ...own, cfg: copy }), 984);
  { const d = Buffer.from(W.data(p.rcfg)); W.patch(p.rcfg, (b: Buffer) => b.writeUInt32LE(0, 0)); no("accounts.no-config", go(own), 984); W.patch(p.rcfg, (b: Buffer) => d.copy(b)); }
  { // a pool from before the priced orders has no loss book, so it would never wait: such a market does not go on under this relay (`InitPool` makes none)
    W.patch(p.rcfg, (b: Buffer) => b.writeUInt8(7, 7)); no("accounts.a-pool-of-before", go(own), 984); check("accounts.a-pool-of-before.stays", W.markOf(p) === m); W.patch(p.rcfg, (b: Buffer) => b.writeUInt8(8, 7)); }
  { // another program's root names another controller, and that one's config says that the pool has lost nothing
    const evil = Keypair.generate().publicKey, root = Keypair.generate().publicKey, c = Buffer.from(W.data(p.rcfg)), g = Buffer.from(W.data(W.root)); c.writeBigUInt64LE(0n, 392); evil.toBuffer().copy(g, 9872); W.set(copy, c, evil); W.set(root, g, evil);
    const ix = W.crankIx({ ...R, pool: { ...own, cfg: copy } }); ix.keys[5].pubkey = root; no("accounts.another-root", W.send(ix), 975); }
  // the market's key was used before, by a market that is closed, here or on another dex: the config of that time names the same key, and its pool holds nothing here
  feedTo(W, feed, 101n * U);
  for (const [n, at, v] of [["of-its-earlier-life", 232, null], ["of-another-dex", 40, Keypair.generate().publicKey.toBuffer()]] as const) {
    const c = Buffer.from(W.data(p.rcfg)), lp = Keypair.generate().publicKey; if (v) v.copy(c, at); else c.writeBigUInt64LE(c.readBigUInt64LE(at) + 1n, at); c.writeBigUInt64LE(0n, 392); lp.toBuffer().copy(c, 104); W.set(copy, c, W.rc); W.set(lp, W.data(q.lp), W.core);
    no(`accounts.${n}`, go({ cfg: copy, lpPortfolio: lp }), 984); check(`accounts.${n}.stays`, W.markOf(p) === m, `${f(m)} -> ${f(W.markOf(p))}`); }
  check("accounts.nothing-moved", W.markOf(p) === m); ok("accounts.its-own", go(own)); check("accounts.waits", W.markOf(p) === m);
  // an empty market needs none: nobody can win against a pool that holds nothing
  feedTo(W, q.src.key, 102n * U); ok("accounts.empty-market", W.send(W.crankIx({ ...W.relayOf(q.l), pool: undefined }))); check("accounts.empty-market-moves", W.markOf(q) === W.feedOf(q.src.key).limPrice && W.markOf(q) !== 100n * U, f(W.markOf(q)));  // the first price of a market: the feed's limited one, also when the pushers already agree on one far below it
  W.wait(6); W.all(q.src.key, 180n * U); { const e = W.feedOf(q.src.key); ok("accounts.empty-market-far", W.send(W.crankIx({ ...W.relayOf(q.l), pool: undefined }))); check("accounts.empty-market-far.goes-to-the-limited-price", e.price === 180n * U && e.limPrice < 150n * U && W.markOf(q) === e.limPrice, `${f(W.markOf(q))}, limited ${f(e.limPrice)}, agreed ${f(e.price)}`); }
  { const at = W.data(q.l.market.publicKey).indexOf(Buffer.from(new BigUint64Array([W.markOf(q)]).buffer), 8), was = W.markOf(q); W.patch(q.l.market.publicKey, (b: Buffer) => b.writeBigUInt64LE(0n, at)); check("accounts.first-price.no-mark", W.markOf(q) === 0n && was > 0n);
    W.wait(6); W.all(q.src.key, 60n * U); const e = W.feedOf(q.src.key); ok("accounts.first-price", W.send(W.crankIx({ ...W.relayOf(q.l), pool: undefined }))); check("accounts.first-price.is-the-limited-one", e.price === 60n * U && e.limPrice > 90n * U && W.markOf(q) === e.limPrice, `${f(W.markOf(q))}, limited ${f(e.limPrice)}`); }
});

section("unsure", () => { // PushFeed itself takes no post that is less sure than 1 %; the rule stands behind it: over 2 % a price moves nothing and closes nobody
  const { W, p } = start(), feed = p.src.key, a = take(W, p, true, 40n * U); W.settle(); W.wait(14); W.all(feed, 100_400_000n); stop(W, p); ok("unsure.op21", W.closeWinner(a)); stop(W, p, false);
  const conf = (x: bigint) => W.patch(feed, (b: Buffer) => b.writeBigUInt64LE(x, 16)), px = W.feedOf(feed).price as bigint, m = W.markOf(p); conf((px * 2n) / 100n + 1n); no("unsure.the-relay", crank(W, p), 965); no("unsure.op16", W.settleAsk(a), 1052); check("unsure.nothing-moved", W.markOf(p) === m && W.size(p, a) === 40n * U);
  conf(0n); W.patch(feed, (b: Buffer) => b.writeBigUInt64LE(10n ** 12n + 1n, 8)); no("unsure.absurd.the-relay", crank(W, p), 973); no("unsure.absurd.op16", W.settleAsk(a), 1052); W.patch(feed, (b: Buffer) => b.writeBigUInt64LE(px, 8));
  conf((px * 2n) / 100n); ok("unsure.at-the-limit", crank(W, p)); ok("unsure.at-the-limit.op16", W.settleAsk(a)); check("unsure.closed", W.size(p, a) === 0n); });

section("pace", () => { for (const buys of [true, false]) { const t = buys ? "long" : "short", { W, p } = start(500_000n * U), feed = p.src.key; take(W, p, buys, 40n * U); W.settle();
  let worst = 0, off = "", z = buys ? 7 : 8; const rnd = () => { z = (Math.imul(z, 1664525) + 1013904223) >>> 0; return z / 4294967296; };
  const first = W.slot as bigint, m0 = W.markOf(p) as bigint; const marks: [bigint, bigint][] = [[first, m0]];
  for (let i = 0; i < 120; i++) { W.wait(1 + Math.floor(rnd() * (i % 20 === 19 ? 300 : 12))); W.all(feed, (W.feedOf(feed).limPrice * (rnd() < 0.7 ? 1300n : 800n)) / 1000n); stop(W, p, false);
    const c = cfgOf(W, p), m = W.markOf(p) as bigint, room = fr.paceRoom(c, m, W.feedOf(feed), W.slot); ok("pace.crank", crank(W, p)); const n = W.markOf(p) as bigint, went = n > m ? n - m : m - n; if (went > room) off ||= `step ${i}: ${went} of ${room}`; marks.push([W.slot, n]); }
  check(`pace.${t}.client-says-the-same`, off === "", off);
  // over any stretch of time: a thirtieth, and a 1500th a slot (compounded, so with logarithms)
  for (let i = 0; i < marks.length; i++) for (let j = i + 1; j < marks.length; j++) { const dt = Number(marks[j][0] - marks[i][0]), l = Math.abs(Math.log(Number(marks[j][1]) / Number(marks[i][1]))); worst = Math.max(worst, l / (-Math.log(1 - 1 / 30) + dt * 0.00074)); }
  check(`pace.${t}.never-faster`, worst <= 1, worst.toFixed(3)); console.log(`pace ${t}: at most ${(worst * 100).toFixed(0)} % of what the rule allows`); }
});

// The feed's limited price goes on while the mark waits. When the token comes back, that price is still far away and the pushers have long agreed on another: the mark goes to what they agree on
section("back", () => { for (const buys of [true, false]) for (const [n, how] of [["held", 0], ["closed", 1], ["empty", 2]] as const) {
  const t = `back.${buys ? "long" : "short"}.${n}`, { W, p } = start(), feed = p.src.key, home = 100n * U, away = buys ? 300n * U : 40n * U, s = take(W, p, buys, 40n * U), other = how === 2 ? null : take(W, p, !buys, 10n * U); W.settle();
  const goTo = (px: bigint, until: () => boolean) => { for (let i = 0; i < 400 && !until(); i++) { W.wait(9); W.all(feed, px); crank(W, p); } }, m0 = buys ? 120n * U : 85n * U;
  goTo(away, () => (buys ? W.markOf(p) >= m0 : W.markOf(p) <= m0)); stop(W, p); const m = W.markOf(p) as bigint; for (let i = 0; i < 90; i++) { W.wait(9); W.all(feed, away); crank(W, p); } const lim = W.feedOf(feed).limPrice as bigint;
  check(`${t}.the-limit-is-far-away`, W.markOf(p) === m && (buys ? lim > (m * 14n) / 10n : lim < (m * 7n) / 10n), `${f(m)} ${f(lim)}`);
  if (how) { ok(`${t}.op21`, W.closeWinner(s)); ok(`${t}.op16`, W.settleAsk(s)); check(`${t}.gone`, how === 2 ? W.size(p, s) === 0n : W.size(p, { pfl: p.lp } as any) === 0n, `${W.size(p, s)} ${W.size(p, { pfl: p.lp } as any)}`); }
  let worst = m, last = m, steps = 0; for (let i = 0; i < 150; i++) { W.wait(9); W.all(feed, home); ok(`${t}.crank`, crank(W, p)); const x = W.markOf(p) as bigint; if (buys ? x > last : x < last) steps++; if (buys ? x > worst : x < worst) worst = x; last = x; if (i === 20 && how !== 2) check(`${t}.at-once`, buys ? x < (m * 95n) / 100n : x > (m * 105n) / 100n, `${f(m)} -> ${f(x)} in 189 slots`); }
  check(`${t}.never-away-from-the-price`, steps === 0, `${steps} steps away, from ${f(m)} to ${f(worst)}, while everybody agrees on 100.00`); if (how !== 2) check(`${t}.comes-home`, last === home, `${f(m)} -> ${f(last)}`); void other; }
});

// Nobody sends a crank for a while, waiting or not: afterwards the mark is paid for 25 slots of it, not for all
section("gap", () => { for (const buys of [true, false]) { const t = buys ? "long" : "short", { W, p } = start(500_000n * U), feed = p.src.key; take(W, p, buys, 40n * U); W.settle(); feedTo(W, feed, (W.markOf(p) as bigint)); crank(W, p);
  const m = W.markOf(p) as bigint, at = W.slot as bigint; for (let i = 0; i < 40; i++) { W.wait(10); W.all(feed, buys ? 2n * m : m / 2n); } const gap = Number(W.slot - at); let k = 0; for (; k < 20; k++) { W.wait(2); W.all(feed, buys ? 2n * m : m / 2n); crank(W, p); }
  const went = Math.abs(Number(W.markOf(p)) / Number(m) - 1) * 100; check(`gap.${t}.at-most-25-slots`, went < 4.6 && went > 3.8, `${gap} slots without a crank, then ${went.toFixed(1)} % in 40 slots`); } });

// Only an agreement of the pushers pays for a move, for the slots since the one before (25 at most), once, and nothing is saved up while the mark is where it should be (review of 26 Dec, aw7-c42-1226). `slots`: how far the mark went, in
// slots of its own speed; a third of a slot for rounding. `honest` has 20 % of a position in the way
section("paid", () => { for (const up of [true, false]) { const t = `paid.${up ? "up" : "down"}`, far = (m: bigint, k = 10n) => (up ? m * k : m / k), slots = (W: any, p: GPool, m: bigint) => (Math.abs(Number(W.markOf(p)) - Number(m)) / Number(m)) * 1500, S = 0.4;
  const quiet = () => { const { W, p } = start(500_000n * U, { lLaunch: 500n, lev: [500n, 500n, 500n] }), feed = p.src.key; W.donate(24, p.l.market.publicKey, 5_000n * U); const honest = take(W, p, !up, 40n * U, 860n * U); take(W, p, up, 20n * U); W.settle();
    const rest = (n: number, px = W.markOf(p) as bigint, jitter = 0n) => { for (let i = 0; i < n; i++) { W.wait(6); W.all(feed, i % 2 ? px : px + (px * jitter) / 10_000n); for (let k = 0; k < 3; k++) { if (k) W.wait(2); crank(W, p); } } }; rest(20); return { W, p, feed, honest, rest, m: W.markOf(p) as bigint }; };
  for (const how of ["silent", "split"] as const) { // one agreement on ten times the price, then nobody posts, or all go on and disagree
    const { W, p, feed, honest, m } = quiet(); W.wait(2); W.posts(feed, [far(m), far(m), null]); let under = false; for (let i = 0; i < 70; i++) { ok(`${t}.${how}.crank`, crank(W, p)); W.under(p, [honest]); if (W.size(p, honest) === 0n) under = true; W.wait(2); if (how === "split" && i % 3 === 0) W.posts(feed, [(m * 102n) / 100n, (m * 104n) / 100n, (m * 106n) / 100n]); }
    const x = slots(W, p, m); check(`${t}.${how}.one-agreement-pays-once`, x > 1 && x <= 6 + S, `${x.toFixed(1)} slots in 140, mark ${f(m)} -> ${f(W.markOf(p))}`); check(`${t}.${how}.the-honest-seat-stays`, !under); }
  for (const j of [0n, 4n]) { const { W, p, feed, honest, m: m0, rest } = quiet(); rest(30, m0, j); const m = W.markOf(p) as bigint; for (let i = 0; i < 2; i++) { W.wait(3); W.all(feed, up ? (m * 12n) / 10n : (m * 8n) / 10n); crank(W, p); } // a quiet market, a jump, six slots
    const x = slots(W, p, m); check(`${t}.quiet${j}.saves-nothing-up`, x > 2 && x <= 10 + S, `${x.toFixed(1)} slots in 6 after a quiet time`); W.under(p, [honest]); check(`${t}.quiet${j}.the-honest-seat-stays`, W.size(p, honest) !== 0n); }
  { const { W, p, feed, m } = quiet(); W.wait(120); W.all(feed, far(m)); for (let i = 0; i < 30; i++) { crank(W, p); W.wait(1); } const x = slots(W, p, m); check(`${t}.silence.pays-25`, x > 24 && x <= 25 + S, `${x.toFixed(1)} slots after a silence of 120`); }
  for (const how of ["nobody-cranks", "one-robot-after-the-other"] as const) { // aw8-c43-b: an agreement whose posts are old, and three slots later the next one. In any time the mark is paid for no more slots than went by, and 25
    const { W, p, feed, honest, m } = quiet(), one = (i: number, px: bigint) => W.posts(feed, [0, 1, 2].map((k) => (k === i ? px : null))); if (how === "nobody-cranks") { W.wait(25); W.all(feed, far(m)); W.wait(25); } else { for (let i = 1; i <= 50; i++) { W.wait(1); if (i === 25) one(0, far(m)); if (i % 2 === 0) crank(W, p); } check(`${t}.${how}.nothing-before`, W.markOf(p) === m); one(1, far(m)); }
    const t0 = W.slot as bigint, went = () => slots(W, p, m), by = () => Number(W.slot - t0); let six = 0, worst = 0; crank(W, p); for (let i = 1; i <= 150; i++) { W.wait(1); if (i % 6 === 3) how === "nobody-cranks" ? W.all(feed, far(m)) : one(((i - 3) / 6 + 2) % 3, far(m)); crank(W, p); if (i === 6) six = went(); worst = Math.max(worst, Math.abs(Math.log(Number(W.markOf(p)) / Number(m))) * 1500 - by()); }
    check(`${t}.${how}.at-most-31-in-6`, six > 25 && six <= 31.5 + S, `${six.toFixed(1)} slots in 6`); check(`${t}.${how}.never-more-than-the-time-and-25`, worst <= 25 + (up ? 0 : 0.8) + S, `${worst.toFixed(1)} over the time`); void honest; }
  { const { W, p, feed, m } = quiet(), seen = cfgOf(W, p).paceSlot as bigint; W.wait(4); W.all(feed, far(m)); W.wait(11); crank(W, p); const want = Number((W.slot as bigint) - seen), now = cfgOf(W, p).paceSlot === W.slot; for (let i = 0; i < 6; i++) { W.wait(1); crank(W, p); } // the crank that sees an agreement pays up to its own slot, not to that of the posts
    const x = slots(W, p, m); check(`${t}.late-crank.pays-up-to-its-slot`, now && want >= 15 && want < 25 && x > want - 1 && x <= want + S, `${x.toFixed(1)} of ${want} slots`); }
  { const { W, p, feed, m } = quiet(); for (let i = 0; i < 25; i++) { W.wait(5); crank(W, p); W.wait(1); crank(W, p); W.all(feed, far(m)); crank(W, p); } W.wait(1); crank(W, p); const x = slots(W, p, m), want = 1500 * (up ? 1.0040 ** 25 - 1 : 1 - 0.9960 ** 25); check(`${t}.crowd.cannot-use-the-payment-up`, x > want * 0.97 && x < want * 1.03, `${x.toFixed(1)} of ${want.toFixed(1)} slots with a crank before and after each post in its slot`); }
  { const { W, p, feed, m } = quiet(); let n = 0; for (let i = 1; i <= 160; i++) { W.wait(1); if (i % 20 === 0) { W.all(feed, far(m)); n++; } crank(W, p); } for (let i = 0; i < 8; i++) { W.wait(1); crank(W, p); } const x = slots(W, p, m), a = up ? 1 : -1, want = 1500 * a * ((1 + (a * 24) / 1500) * (1 + (a * 20) / 1500) ** (n - 1) - 1); check(`${t}.each-slot.is-not-slower`, x > want * 0.97 && x < want * 1.03, `${x.toFixed(1)} of ${want.toFixed(1)} slots for ${n} agreements, 20 apart, with a crank in every slot`); }
  { const { W, p } = start(500_000n * U), feed = p.src.key; const m = W.markOf(p) as bigint; for (let i = 0; i < 15; i++) { W.wait(6); W.all(feed, m); W.wait(1); crank(W, p); } take(W, p, up, 20n * U); W.settle(); W.wait(4); W.posts(feed, [far(m), far(m), null]); for (let i = 0; i < 20; i++) { W.wait(1); crank(W, p); } // the first position
    const x = slots(W, p, m); check(`${t}.first-position.the-empty-time-does-not-count`, x > 1 && x <= 12 + S, `${x.toFixed(1)} slots`); }
  { const { W, p, feed, m } = quiet(); W.patch(p.l.oracleCfg.publicKey, (b: Buffer) => { b.writeBigUInt64LE(W.slot, 216); b.writeBigUInt64LE(m * 150n, 224); }); W.wait(6); W.all(feed, far(m)); for (let i = 0; i < 20; i++) { W.wait(1); crank(W, p); } // the words as an earlier relay left them
    const x = slots(W, p, m); check(`${t}.words-of-before.at-most-25`, x <= 25 + S + 1, `${x.toFixed(1)} slots`); }
  { const { W, p, feed, m } = quiet(); W.wait(6); W.all(feed, far(m)); crank(W, p); for (let i = 0; i < 5; i++) { W.wait(5); W.all(feed, far(m)); } crank(W, p); const y = W.markOf(p) as bigint; W.wait(25); W.all(feed, far(m)); crank(W, p); const z = W.markOf(p) as bigint; // two full payments, the first not used up
    for (let i = 0; i < 12; i++) { W.wait(2); crank(W, p); } const x = slots(W, p, y); check(`${t}.rest-and-payment.together-at-most-25`, z !== y && x > 20 && x <= 25 + S, `${x.toFixed(1)} slots, the first step to ${f(z)}`); }
  { const { W, p, feed, m } = quiet(); W.wait(6); W.all(feed, far(m)); W.wait(1); crank(W, p); const y = W.markOf(p) as bigint, seen = cfgOf(W, p).paceSlot as bigint; W.all(feed, far(m)); crank(W, p); // the mark has moved in this slot: a second crank in it spends nothing
    check(`${t}.same-slot.spends-nothing`, y !== m && seen === W.slot && W.feedOf(feed).lastAggSlot === W.slot && cfgOf(W, p).paceSlot === seen && W.markOf(p) === y, `${seen} -> ${cfgOf(W, p).paceSlot}`); }
  { const { W, p } = start(), feed = p.src.key, m = W.markOf(p) as bigint, seen = () => cfgOf(W, p).paceSlot as bigint; take(W, p, up, 40n * U); W.settle(); stop(W, p); const before = seen(); for (let i = 0; i < 5; i++) { W.wait(6); W.all(feed, far(m)); W.wait(4); crank(W, p); } const end = W.slot as bigint, held = W.markOf(p) === m && seen() === before; stop(W, p, false); // the wait ends 4 slots after the last agreement
    for (let i = 0; i < 12; i++) { W.wait(1); crank(W, p); } const m1 = W.markOf(p) as bigint, x = slots(W, p, m); check(`${t}.after-the-wait.five-agreements-pay-25`, held && x > 24.5 && x <= 25 + S, `${held} ${x.toFixed(1)} slots`); check(`${t}.after-the-wait.the-first-crank-pays`, seen() === end + 1n, `${end} -> ${seen()}`);
    W.all(feed, far(m)); for (let i = 0; i < 12; i++) { crank(W, p); W.wait(1); } const y = slots(W, p, m1); check(`${t}.after-the-wait.the-next-pays-from-there`, y > 10.5 && y <= 11 + S, `${y.toFixed(1)} slots`); }
  { const { W, p } = start(500_000n * U), feed = p.src.key; let m = W.markOf(p) as bigint; for (let i = 0; i < 5; i++) { W.wait(6); W.all(feed, m); crank(W, p); } W.wait(20); m = (m * 1004n) / 1000n; W.all(feed, m); crank(W, p); const moved = W.markOf(p) as bigint; take(W, p, up, 20n * U); W.settle(); W.wait(2); W.all(feed, far(moved)); // the last move of the empty market is paid for as well
    for (let i = 0; i < 12; i++) { crank(W, p); W.wait(1); } const x = slots(W, p, moved); check(`${t}.first-position.the-empty-market-has-spent-it`, x > 1 && x <= 3 + S, `${x.toFixed(1)} slots, the mark was ${f(moved)}`); } } });

// Who the mark waits for may be broke at it, though not at the price: op 21 refuses such a seat (107). Then op 22 ends the wait, which anybody may send, and the last trader gets out (seed 122 of orders-fuzz)
section("shut", () => { for (const rich of [true, false]) {
  const t = `shut.${rich ? "buffer-pays" : "market-ends"}`, { W, p } = start(100_000n * U, { lLaunch: 300n }), feed = p.src.key, mkt = p.l.market.publicKey; W.donate(24, mkt, rich ? 5_000n * U : 1n * U);
  const honest = take(W, p, true, 1n * U, 5_000n * U), short = take(W, p, false, 30n * U, 1_100n * U), solid = take(W, p, false, 30n * U); W.settle(); const goTo = (px: bigint, until: () => boolean) => { for (let i = 0; i < 400 && !until(); i++) { W.wait(9); W.all(feed, px); crank(W, p); } };
  goTo(150n * U, () => W.markOf(p) >= 140n * U); for (let i = 0; i < 40; i++) { W.wait(9); W.all(feed, 100n * U); if (i === 0) stop(W, p); crank(W, p); }
  const m = W.markOf(p) as bigint; check(`${t}.the-mark-waits`, m > 135n * U && clientWaits(W, p) === "down", `${f(m)} ${clientWaits(W, p)}`); no(`${t}.the-honest-one-is-shut-in`, W.fast(honest, { buys: false, qty: 1n * U, ro: true }, { px: 100n * U }), 130); no(`${t}.op21-refuses-who-is-broke`, W.closeWinner(short), 107);
  ok(`${t}.op22`, W.under(p, [short])); check(`${t}.op22-took-it`, W.size(p, short) === 0n); const status = W.of(mkt, "status"); check(`${t}.the-market`, rich ? status === 0n : status === 1n, `status ${status}`);
  if (rich) { ok(`${t}.op21-for-the-other`, W.closeWinner(solid)); ok(`${t}.op16-for-the-other`, W.settleAsk(solid)); goTo(100n * U, () => W.markOf(p) === 100n * U); check(`${t}.the-mark-comes-home`, W.markOf(p) === 100n * U, f(W.markOf(p))); ok(`${t}.the-honest-one-closes`, W.fast(honest, { buys: false, qty: 2n ** 64n - 1n, ro: true }, { px: 100n * U })); }
  else ok(`${t}.the-honest-one-is-paid-at-the-last-mark`, W.send([W.refreshOf(honest.pfl), core.clearDeadLeg(W.core, { market: mkt, portfolio: honest.pfl })]));
  check(`${t}.out`, W.size(p, honest) === 0n && W.conserved(), `${W.size(p, honest)}`); } });

section("alone", () => { for (const buys of [true, false]) { const t = buys ? "long" : "short", { W, p } = start(), feed = p.src.key; const pool0 = W.money(p.lp), s = take(W, p, buys, 95n * U); W.settle();
  for (let i = 0; i < (buys ? 400 : 800); i++) { W.wait(6); W.all(feed, buys ? (W.feedOf(feed).limPrice * 104n) / 100n : (W.feedOf(feed).limPrice * 96n) / 100n); crank(W, p); }
  const lost = (1 - Number(W.money(p.lp)) / Number(pool0)) * 100, m = W.markOf(p); check(`alone.${t}.at-most-its-stop`, lost < 18.5 && lost > 10, `${lost.toFixed(1)} %`); console.log(`alone ${t}: nobody looked for ${buys ? "2,400" : "4,800"} slots, feed at ${f(W.feedOf(feed).limPrice)}, mark ${f(m)}, the pool lost ${lost.toFixed(1)} %`);
  ok(`alone.${t}.op21`, W.closeWinner(s)); ok(`alone.${t}.op16`, W.settleAsk(s)); check(`alone.${t}.closed`, W.size(p, s) === 0n && W.conserved()); check(`alone.${t}.lost-no-more`, (1 - Number(W.money(p.lp)) / Number(pool0)) * 100 <= lost + 0.01);
  W.wait(6); W.all(feed, W.feedOf(feed).limPrice); ok(`alone.${t}.goes-on`, crank(W, p)); check(`alone.${t}.empty-market-jumps-to-the-feed`, W.markOf(p) === W.feedOf(feed).price, `${f(W.markOf(p))}`); }
});

console.log(`closed-waits: ${good} ok / ${bad} failed`); if (bad) process.exit(1);
