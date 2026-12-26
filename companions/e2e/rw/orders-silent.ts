/**
 * What `orders-server/silent.ts` calls work, against the programs: random markets, prices and seats, and for each name that it gives somebody sends the op, which must do something; and where it gives none, the op must
 * have nothing to do. Else trading stops for nothing, or goes on while nobody works. Then its clock.
 */
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
// @ts-ignore
import { lost, names, Server, sight } from "@litesvm/silentworld.js";
import * as core from "../../core2/index.js";
import * as ord from "../../client/orders.js";
import { Silent } from "../../orders-server/silent.js";

const SEEDS = Number(process.env.SEEDS ?? 40); let z = 1; const rnd = () => { z = (z + 0x6d2b79f5) >>> 0; let t = z; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const pick = <T>(a: T[]) => a[Math.floor(rnd() * a.length)], n = { under: 0, winner: 0, two: 0, forced: 0, dead: 0, none: 0, edge: 0 }, wrong: string[] = []; let quietTwo = 0;
for (let seed = 1; seed <= SEEDS; seed++) {
  z = seed * 7919; const W: any = new OrderWorld(), p = W.user(10_000n * U, {}, { spreadBps: 100n, lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U); W.donate(24, p.l.market.publicKey, 500n * U); const seats: any[] = [], mk = p.l.market.publicKey, id = mk.toBase58();
  // every other market has two full sides and a price that runs; the rest are mixed
  const run = seed % 2 === 0, one = seed % 4 === 0; for (let i = 0; i < 5; i++) { const s = W.sit(p, run ? 20_000n * U : 3_000n * U), buys = run ? one || i % 2 === 0 : rnd() < 0.65; seats.push(s); W.fast(s, { buys, qty: BigInt(Math.floor((run ? (one ? 3.7 : 6 + rnd() * 0.5) : 2 + rnd() * 8) * 1e6)) }, { px: 100n * U }); if (rnd() < 0.7 && !run) for (let keep = BigInt(20 + Math.floor(rnd() * 300)); keep < 3000n; keep = (keep * 5n) / 4n) if (W.takeOut(s, (3_000n - keep) * U).ok) break; }
  const look = () => names(W, p, seats);
  let to = run ? 2_000n * U : pick([15n, 40n, 160n, 400n, 900n]) * U;
  for (let k = 0; k < (run ? 90 : 45) && core.parseMarket(W.data(mk)).status === 0; k++) {
    if (rnd() < (run ? 0.02 : 0.08)) to = pick([30n, 60n, 100n, 200n, 500n]) * U; for (let j = 0; j < 4; j++) W.step(p, to, 9); if (rnd() < 0.2) W.all(p.src.key, (W.markOf(p) * BigInt(70 + Math.floor(rnd() * 60))) / 100n); // the source jumps, the mark does not
    // a settled gain that the market has not paid is money of the seat too; and a price that jumps to its side helps nobody who is under the maintenance margin at the mark
    if (rnd() < 0.5) for (const s of seats) if (W.size(p, s) !== 0n && rnd() < 0.5) W.send([W.refreshOf(s.pfl)]);
    if (!run && rnd() < 0.4) W.all(p.src.key, (W.markOf(p) * pick([72n, 80n, 88n, 113n, 122n, 135n])) / 100n);
    const names = look(); if (!names.length) n.none++;
    // one step in three somebody works; before that every answer is compared with the program
    const under = new Set(names.filter((x) => x.startsWith("under/")).map((x) => Number(x.slice(6)))), works = rnd() < (run ? 0.34 : 0.2);
    if (works) {
      for (let i = 0; i < seats.length; i++) { const s = seats[i], before = W.size(p, s); if (before === 0n) continue; const now = look(), says = now.includes(`under/${i}`); W.under(p, [s]); const did = W.size(p, s) !== before; if (did !== says) { n.edge++; const m = core.parseMarket(W.data(mk)); wrong.push(`seed ${seed}.${k} seat ${i}: under says ${says}, program ${did} (mark ${m.markPrice}, status ${m.status}, pool ${W.size(p, { pfl: p.lp })})`); } else if (says) n.under++; }
      if (core.parseMarket(W.data(mk)).status !== 0) break;
      const two = look().includes(`two/${id}`), by = (long: boolean) => seats.filter((s) => (long ? W.size(p, s) > 0n : W.size(p, s) < 0n)).sort((a, b) => (W.size(p, a) * (long ? 1n : -1n) < W.size(p, b) * (long ? 1n : -1n) ? 1 : -1)), [l, s] = [by(true)[0], by(false)[0]];
      if (l && s) { const r = W.two(p, l, s); if (two && !r.ok) wrong.push(`seed ${seed}.${k}: two, program ${r.code}`); else if (two) n.two++; else if (r.ok) quietTwo++; } // a little over the half is no work that waits
      if (!run || one || rnd() < 0.3) for (let i = 0; i < seats.length; i++) { const s = seats[i], y = W.seatOf(s); if (W.size(p, s) === 0n) continue; if (rnd() < 0.3 && !y.asked) W.ask(s, { qty: pick([1n, 500_000n, MAX]), worst: pick([undefined, 1n, 1_000_000n * U]) }); const says = look().includes(`winner/${i}`), r = W.closeWinner(s); if (r.ok !== says) wrong.push(`seed ${seed}.${k} seat ${i}: winner says ${says}, program ${r.ok} ${r.code}`); else if (says) { n.winner++; W.wait(15); W.all(p.src.key, W.markOf(p)); const f = look().includes(`forced/${i}`), q = W.settleAsk(s); if (f !== q.ok) wrong.push(`seed ${seed}.${k} seat ${i}: marked, forced says ${f}, program ${q.ok} ${q.code}`); else if (f) n.forced++; } }
      W.all(p.src.key, W.markOf(p)); W.wait(2); W.all(p.src.key, W.markOf(p)); for (const x of seats) if (W.seatOf(x).asked) W.settleAsk(x);
    }
    void under;
  }
}
const by = (w: string) => wrong.filter((x) => x.includes(w)); console.log(`NUM ${JSON.stringify(n)}, over the half by less than a twentieth ${quietTwo}, disagreements ${wrong.length}`); wrong.slice(0, 12).forEach((x) => console.log("   ", x));
check("SILENT.under-is-what-the-program-closes", by(": under").length === 0, `${by(": under").length}`); check("SILENT.winner-is-what-the-program-marks", by(": winner").length === 0 && by("marked").length === 0, `${by(": winner").length}`); check("SILENT.two-is-what-the-program-closes", by(": two").length === 0);
check("SILENT.all-of-them-came-up", n.under > 15 && n.winner > 15 && n.two > 5 && n.forced > 15 && n.none > 100, JSON.stringify(n));
{ const s = new Silent(); s.note(["a", "b"], 100n); s.note(["b"], 110n); check("SILENT.the-oldest", s.oldest(150n)!.what === "b" && s.oldest(150n)!.slots === 50n); s.note(["a", "b"], 150n); s.note(["a"], 160n); check("SILENT.done-is-forgotten", s.oldest(170n)!.what === "a" && s.oldest(170n)!.slots === 20n); s.note([], 171n); check("SILENT.nothing-waits", s.oldest(9999n) === undefined); s.note(["c"], 200n); check("SILENT.an-older-slot-is-no-age", s.oldest(150n)!.slots === 0n); }
// Two edges that random states meet too seldom. A price that jumps to its side does not help a seat that is under the maintenance margin at the mark. A side a little over the half is no work that waits; from a twentieth of the pool's money on it is.
{ const W: any = new OrderWorld(), p = W.user(10_000n * U, {}, { spreadBps: 100n, lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), mk = p.l.market.publicKey, id = mk.toBase58(), s = W.sit(p, 1_000n * U); W.donate(24, mk, 500n * U); W.fast(s, { buys: true, qty: 5_000_000n }, { px: 100n * U }); for (let keep = 60n; keep < 1_000n; keep += 5n) if (W.takeOut(s, (1_000n - keep) * U).ok) break;
  const look = (source: bigint) => names(W, p, [s], source).includes("under/0");
  let apart = 0, same = true; const rows: string[] = []; for (let k = 0; k < 60 && W.size(p, s) !== 0n; k++) { for (let j = 0; j < (apart ? 3 : 1); j++) W.step(p, 40n * U, 9); const up = (W.markOf(p) * 135n) / 100n, says = look(up), low = look(W.markOf(p)); if (!low) { same &&= !says; continue; } W.wait(1); W.all(p.src.key, up); W.under(p, [s]); const did = W.size(p, s) === 0n; same &&= says === did; rows.push(`${Number(W.markOf(p)) / 1e6} ${says} ${low} ${did}`); if (low && !did) apart++; if (did) apart += 100; }
  check("SILENT.a-price-that-jumps-to-its-side-helps-down-to-the-maintenance-margin", same && apart > 100, `${apart} ${same} ${rows.slice(-12)}`); }
{ const W: any = new OrderWorld(), p = W.user(10_000n * U, {}, { spreadBps: 100n, lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), mk = p.l.market.publicKey, id = mk.toBase58(); W.donate(24, mk, 500n * U); const seats = Array.from({ length: 6 }, () => W.sit(p, 20_000n * U)); for (let i = 0; i < 6; i++) W.fast(seats[i], { buys: i % 2 === 0, qty: 6_000_000n }, { px: 100n * U });
  let little = 0, more = 0, bad = 0; for (let k = 0; k < 360 && core.parseMarket(W.data(mk)).status === 0; k++) { W.step(p, 2_000n * U, 9); const m = core.parseMarket(W.data(mk)), lp = core.parsePortfolio(W.data(p.lp)), leg = lp.legs.find((l: any) => l.side !== 0); let all = lp.capital + lp.totalLockedMm, pos = 0n; if (leg) { const q = core.legEffQty(m, leg); pos = leg.side === 1 ? q : -q; all += core.unsettledPnl(m, leg) + leg.posPnl; }
    const settled = lp.capital + lp.totalLockedMm, over = Number(ord.sideOver(W.data(p.rcfg), { ...m, equity: settled, owed: all - settled, position: pos }) * m.markPrice) / 1e6 / Number(all), says = names(W, p, seats).includes(`two/${id}`); if (over > 0 && over < 0.049) { little++; if (says) bad++; } if (over > 0.051 && over < 0.4) { more++; if (!says) bad++; } }
  check("SILENT.a-side-over-the-half-waits-from-a-twentieth-on", little > 0 && more > 0 && bad === 0, JSON.stringify({ little, more, bad })); }
// Op 22 takes a price that is as old as the relay takes it, ops 16 and 23 only a newer one: what is due says the same, slot by slot
{ const W: any = new OrderWorld(), p = W.user(10_000n * U, {}, { spreadBps: 100n, lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), mk = p.l.market.publicKey, id = mk.toBase58(), age = sight(W, p, []).relay!.maxSourceAge, ages = [1n, ord.PUSH_AGE, ord.PUSH_AGE + 1n, age - 1n, age, age + 1n].filter((x, i, a) => a.indexOf(x) === i); W.donate(24, mk, 500n * U);
  const rows: string[] = []; for (const wait of ages) { const s = W.sit(p, 1_000n * U); W.all(p.src.key, W.markOf(p)); W.fast(s, { buys: true, qty: 5_000_000n }, { px: W.markOf(p) }); for (let keep = 40n; keep < 1_000n; keep += 5n) if (W.takeOut(s, (1_000n - keep) * U).ok) break; const goal = W.markOf(p) / 2n; for (let k = 0; k < 60 && !names(W, p, [s]).includes("under/0"); k++) W.step(p, goal, 9);
    W.all(p.src.key, W.markOf(p)); const from = sight(W, p, [s]).feed!.publishSlot; W.wait(from + wait - W.slot); const says = names(W, p, [s]).includes("under/0"); W.under(p, [s]); const did = W.size(p, s) === 0n; rows.push(`${wait}: ${says}/${did}`); if (!did) { W.all(p.src.key, W.markOf(p)); W.under(p, [s]); } }
  check("SILENT.a-price-as-old-as-the-relay-takes-it-is-enough-for-under", rows.every((x) => x.split(": ")[1] === (BigInt(x.split(":")[0]) <= age ? "true/true" : "false/false")), `the relay takes ${age}: ${rows.join(", ")}`); console.log(`NUM price age, the relay takes ${age}: ${rows.join(", ")}`); }
// No keeper at all, and the price servers do what has waited (undone.ts, `work`), as they run: a look every 12 slots. What the pool loses to a price that runs or falls, with one side full or both, and with nobody at all beside it.
if (process.env.PART !== "random") { const rows: string[] = [], did: Record<string, number> = {}; let most = 0, mostAlone = 0;
  for (const [name, sides, to, bounce, still] of [["one side full, x15", 1, 1500n, false], ["both full, x15, the shorts leave at x3", 2, 1500n, false], ["both full, x15, they leave at the end", 3, 1500n, false], ["thin longs, to a tenth", 0, 10n, false], ["one side full, x15, and nobody moves the mark", 1, 1500n, false, true]] as [string, number, bigint, boolean, boolean?][]) for (const after of [40n, 60n, 0n]) {
    const W: any = new OrderWorld(), p = W.user(1_000n * U, {}, { spreadBps: 100n, lLaunch: 200n, lev: [300n, 500n, 500n] }, 100n * U), mk = p.l.market.publicKey; W.donate(24, mk, 200n * U); const seats: any[] = [];
    for (let i = 0; i < 6; i++) { const buys = sides > 1 ? i % 2 === 0 : true, s = W.sit(p, sides ? 3_000n * U : 100n * U); seats.push(s); W.fast(s, { buys, qty: sides > 1 ? 620_000n : 310_000n }, { px: 100n * U }); if (!sides) for (let keep = 15n; keep < 60n; keep += 3n) if (W.takeOut(s, (100n - keep) * U).ok) break; }
    const srv = new Server(W, [p], seats, after || 40n);
    let goal = to * U, left = false; for (let k = 0; k < 330 && core.parseMarket(W.data(mk)).status === 0; k++) { if (still && after) { W.wait(9); W.all(p.src.key, goal); } else W.step(p, goal, 9); const m = W.markOf(p); if (bounce && m > 350n * U) goal = 60n * U; if (sides === 2 && !left && m > 300n * U) { left = true; W.all(p.src.key, m); for (const s of seats) if (W.size(p, s) < 0n) W.exit(s, m); }
      if (after && k % 4 !== 3) await srv.round(); }
    for (const [k, v] of Object.entries(srv.did)) did[k.slice(2)] = (did[k.slice(2)] ?? 0) + v; const l = lost(W, p, seats, 1_000n * U); rows.push(`${name}, ${after ? `servers after ${after}` : "nobody"}: ${l.toFixed(1)} %`); if (after) most = Math.max(most, l); else mostAlone = Math.max(mostAlone, l); }
  rows.forEach((x) => console.log("NUM", x)); console.log("NUM what the servers sent", JSON.stringify(did)); check("SILENT.servers-that-work-stop-the-loss", most < 25 && mostAlone > 60, `${most.toFixed(1)} against ${mostAlone.toFixed(1)}`); check("SILENT.every-op-of-theirs-lands", ["under", "winner", "settle", "two", "mark"].every((k) => did[k] > 0), JSON.stringify(did)); }
finish("orders-silent");
