/** The scripts of the council's Risk and Attacker seats of 30 Dec on locked pools (seat-end.ts, seat-terms.ts, seat-last.ts, the last part of atk-live.ts), as a suite: random markets with their terms at the limits, emptied by strangers;
 *  what a second wallet wins at a standing price; who gets what when the creator goes first; the liquidation fee. PARTS, FROM, TO as in creator-lock.ts. */
import { PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { check, finish, packFunding } from "@litesvm/world.js";
import { Case, U, core, rc, rng, usd, type Seat } from "./empty-kit.js";
import * as ord from "../../client/orders.js";
const P0 = 100n * U, abs = (x: bigint) => (x < 0n ? -x : x), min = (a: bigint, b: bigint) => (a < b ? a : b), APP = packFunding({ max: 5n, decay: 3600n }), ONLY = process.env.PARTS?.split(",");
const part = (n: string, f: () => void) => { if (ONLY && !ONLY.includes(n)) return; const t = Date.now(); try { f(); } catch (e: any) { check(`${n}.runs-to-the-end`, false, String(e?.stack ?? e).slice(0, 500)); } console.log(`TIME ${n} ${(Date.now() - t) / 1000}`); };
const recs = (c: Case) => { const b = c.W.data(c.p.rcfg); return b.readBigUInt64LE(440) + b.readBigUInt64LE(448); };
const size = (c: Case, s: any) => c.W.size(c.p, s) as bigint;
const go = (c: Case, s: Seat, qty: bigint, ro = false) => c.W.fast(s, { buys: qty > 0n, qty: abs(qty), ro }, { px: c.W.markOf(c.p) });
const ref = (c: Case) => { const all = [c.p.lp, ...[...c.seats.values()].map((s) => s.pfl)]; for (let i = 0; i < 3; i++) for (const k of all) if (c.W.held(k).length) c.W.send(c.W.refreshOf(k)); };
const worth = (c: Case, k: PublicKey) => { const f = c.F(k)!; return f.capital + f.totalLockedMm + f.legs.reduce((x: bigint, l: any) => x + l.posPnl, 0n); };

const market = (OFF: bigint, LAZY: boolean, FROM_: number, TO_: number) => {
let markets = 0, stuck = 0, debt = 0, short = 0, seatsN = 0, skipped = 0, most = 0n, notc = 0, roundsMax = 0;
const codes = new Map<string, number>(), count = (k: string) => codes.set(k, (codes.get(k) ?? 0) + 1);
for (let seed = FROM_; seed <= TO_; seed++) {
  const r = rng(seed * 7919), pick = <T,>(a: T[]) => a[Math.floor(r() * a.length)];
  const im = pick([2000n, 2000n, 3000n, 10000n]), fee = pick([0n, 10n, 50n, 300n]), spread = 2n * fee > 100n ? 2n * fee : 100n, gap = spread + 101n;
  // (a least margin over 10 % makes no market any more; the draw stays, so that a seed is the same market as before)
  pick([0n, 0n]); const mm = 1000n, liq = pick([0n, 50n, min(((mm - 460n) * 10n) / 11n - 10n, 100n)]), money = pick([20n, 1_000n, 10_000n]) * U, tier = 1_000_000n / im;
  const terms: any = { imBps: im, mmBps: mm, liqFeeBps: liq, tradeFeeBps: fee, minMm: pick([1n, 1000n]), fundingCfg: pick([0n, APP]), maxStaleness: pick([1500n, 4500n, 9000n]) };
  const lam = 100_000_000n / (im + fee), dials: any = { spreadBps: spread, utilMaxBps: 100n, lLaunch: tier, lev: [tier, tier, tier], lambdaBps: lam < 10_000n ? lam : 10_000n };
  const tag = `seed ${seed} im ${im} mm ${mm} liq ${liq} fee ${fee} spread ${spread} pool ${usd(money)} minMm ${terms.minMm} fund ${terms.fundingCfg !== 0n}`;
  let c: Case;
  try { c = new Case({ pool: money, stakes: [pick([1n, 300n]) * U], terms, dials }); } catch (e: any) { skipped++; count(`setup ${String(e.message).slice(0, 60)}`); continue; }
  const W = c.W, n = 2 + Math.floor(r() * 5); markets++;
  for (let i = 0; i < n; i++) {
    const share = 0.02 + r() * 0.17, q = BigInt(Math.max(1, Math.floor((Number(money) * share) / 100)));
    const m = ((q * 100n * (im + 2n * spread + 2n * fee)) / 10_000n) * pick([1n, 1n, 3n]) + 5_000n + q, s = c.sit(`s${i}`, m);
    const o = W.fast(s, { buys: r() < 0.5, qty: q }, { px: P0 }); if (o.ok) seatsN++; else count(`open ${o.code}`);
  }
  let mark = 100;
  for (let i = 0; i < 40; i++) { mark *= 1 + (r() - 0.5) * 0.12; if (!LAZY) { W.look(c.p); W.under(c.p, [...c.seats.values()].slice(0, 6)); } W.step(c.p, BigInt(Math.floor(mark * 1e6)), 15); }
  if (!W.send(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]).ok) notc++;
  W.days(7);
  if (c.M().status === 0) for (let i = 0; i < 40; i++) W.step(c.p, W.markOf(c.p), 2);
  if (c.M().status !== 0) { debt++; count("ended by a debt before the end"); continue; }
  const m0 = W.markOf(c.p) as bigint, src = m0 + (m0 * OFF) / 10_000n; W.wait(5); W.all(c.p.src.key, src);
  const eq0 = new Map<string, bigint>(), q0 = new Map<string, bigint>(), buf0 = c.M().buffer as bigint;
  if (!LAZY) ref(c);
  for (const [k, s] of c.seats) { q0.set(k, abs(size(c, s))); if (!LAZY) eq0.set(k, worth(c, s.pfl)); }
  let k = 0;
  for (; k < 25 && c.M().status === 0 && recs(c) > 0n; k++) {
    const all = [...c.seats.values()].filter((s) => size(c, s) !== 0n), L = all.filter((s) => size(c, s) > 0n), S = all.filter((s) => size(c, s) < 0n);
    for (let i = 0; i < all.length; i += 6) { const x = W.under(c.p, all.slice(i, i + 6)); if (!x.ok) { count(`op22 ${x.code}`); for (const s of all.slice(i, i + 6)) { const y = W.under(c.p, [s]); if (!y.ok) count(`op22 alone ${y.code}`); } } }
    for (const a of L) for (const b of S) { const x = W.two(c.p, a, b); if (!x.ok) count(`op23 ${x.code}`); }
    for (const s of all) if (size(c, s) !== 0n && W.has(c.p, s.pfl) === 0n) { W.send([W.refreshOf(s.pfl), core.clearDeadLeg(W.core, { market: c.m, portfolio: s.pfl })]); W.send(rc.syncRec(W.rc, { cfg: c.p.rcfg, takerPortfolio: s.pfl, market: c.m })); }
    if (k > 3) ref(c);
    W.wait(5); W.all(c.p.src.key, src); if (OFF === 0n) W.send(W.priceIxs(c.p.l));
  }
  roundsMax = Math.max(roundsMax, k);
  if (c.M().status !== 0) { debt++; count("a debt ended it while closing"); continue; }
  if (recs(c) !== 0n) { stuck++; console.log(`STUCK ${tag}: records ${recs(c)}, pool ${usd(worth(c, c.p.lp))}, mark ${usd(m0)}, seats ${[...c.seats.values()].map((s) => size(c, s))}`); continue; }
  // the creator first, then the seats: nobody may miss anything because he was first
  // op 5 settles the pool first: what that brings in is above the amount that was asked for, and a second call takes it (seed 53 with nobody settling)
  let o = c.lpOut(); for (let i = 0; i < 2 && o?.ok && c.F(c.p.lp)!.capital !== 0n; i++) { count(`op 5 once more for ${usd(c.F(c.p.lp)!.capital)}`); o = c.lpOut(); }
  if (!o?.ok || c.F(c.p.lp)!.capital !== 0n) { stuck++; console.log(`OP5 ${tag}: ${o?.code}, left ${c.F(c.p.lp)!.capital}`); }
  ref(c);
  for (const [k2, s] of c.seats) {
    const f = c.F(s.pfl)!, end = worth(c, s.pfl), out = f.capital > 0n ? W.takeOut(s, f.capital) : { ok: true, code: 0 }, rest = worth(c, s.pfl);
    if (!out.ok || rest > 0n) { short++; console.log(`UNPAID ${tag} ${k2}: ${out.code}, still ${rest}`); }
    if (!LAZY) { const lost = eq0.get(k2)! - end, may = (((q0.get(k2)! * m0) / U) * (OFF < 0n ? -OFF : OFF)) / 10_000n + 5n; if (lost > most) most = lost; if (lost > may) { short++; console.log(`SHORT ${tag} ${k2}: ${usd(lost)} of ${usd(eq0.get(k2)!)}, may lose ${usd(may)}`); } }
  }
  if (!W.conserved()) { short++; console.log(`NOT CONSERVED ${tag}`); }
  if (c.M().buffer < buf0) count("the buffer paid while closing");
}
const by = `lazy=${LAZY} off=${OFF}`;
check(`END.every-market-empties ${by}`, stuck === 0 && markets > 0, `${markets} markets, ${skipped} not made, ${seatsN} seats, ${stuck} stuck, ${debt} ended by a debt, rounds at most ${roundsMax}`);
check(`END.everybody-has-what-is-theirs ${by}`, short === 0, `the most a seat lost by being closed ${usd(most)}; ${notc} notices failed; ${[...codes].map(([a, b]) => `${a} x${b}`).join(", ")}`);
};
part("END", () => { const F = Number(process.env.FROM ?? 1), N = Number(process.env.TO ?? 24); for (const [off, lazy] of [[0n, false], [95n, false], [-95n, false], [0n, true]] as [bigint, boolean][]) market(off, lazy, F, N); if (!process.env.FROM) market(0n, true, 53, 53); });

const all = (c: Case): any[] => [...[...c.seats.values()].map((s) => s.pfl), c.p.lp];
const settle = (c: Case) => { const W = c.W; for (let i = 0; i < 3; i++) for (const k of all(c)) if (W.held(k).length) W.send(W.refreshOf(k)); };
const wind = (c: Case) => { const W = c.W; for (let i = 0; i < 6; i++) { for (const k of all(c)) { W.send([W.refreshOf(k), core.clearDeadLeg(W.core, { market: c.m, portfolio: k })]); } W.send(core.resolveMarket(W.core, { market: c.m })); for (const k of all(c)) { const g = c.leg(k); if (g && c.M().status === 2) W.send(core.claimResolved(W.core, { market: c.m, portfolio: k, place: g.index })); } } };

part("LAST", () => {
  for (const how of ["dead-price-pool-owes", "broke-seat-empty-buffer"]) {
    const run = (first: boolean) => {
      const c = new Case({ pool: 10_000n * U, stakes: [U], terms: { tradeFeeBps: 10n } }), W = c.W, a = c.sit("a", 2_000n * U), o: any[] = []; o.push(go(c, a, 12n * U).code);
      if (how !== "dead-price-pool-owes") { const b = c.sit("b", 330n * U); o.push(go(c, b, -12n * U).code); }
      let n = 0; const to = how === "dead-price-pool-owes" ? 140n * U : 150n * U; for (; n < 200 && W.markOf(c.p) !== to && c.M().status === 0; n++) W.step(c.p, to, 12); // nobody looks, nobody settles
      W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); const mark = W.markOf(c.p) as bigint, early: any[] = [];
      if (how !== "dead-price-pool-owes") { W.step(c.p, mark, 2); W.under(c.p, [c.seats.get("b")!]); }
      const st0 = c.M().status; if (c.M().status === 0) early.push(c.dead().code ?? "wound down"); 
      if (first) { const r = c.lpOut(); early.push(r?.code ?? "ok"); for (const k of all(c)) if (W.held(k).length) W.send(W.refreshOf(k)); const r2 = c.lpOut(); early.push(r2 ? r2.code ?? "ok" : "nothing left"); }
      wind(c); const won = worth(c, a.pfl) - 2_000n * U; const r3 = c.lpOut(); early.push(r3 ? r3.code ?? "ok" : "nothing left"); const lp = W.balance(c.lpTok) as bigint; const f = c.F(a.pfl)!, out = W.takeOut(a, f.capital);
      return { won, lp, early, st0, st: c.M().status, out: out.ok, cons: W.conserved(), o, mark, left: worth(c, c.p.lp) };
    };
    const x = run(true), y = run(false); check(`LAST.${how}.the-winner-gets-the-same-whether-the-creator-goes-first`, abs(x.won - y.won) <= 5n && abs(x.lp - y.lp) <= 5n && x.won > 0n && x.out && y.out && x.cons && y.cons, `opened ${x.o}; mark ${usd(x.mark)}; status ${x.st0}->${x.st}; winner ${usd(x.won)} / ${usd(y.won)}, creator ${usd(x.lp)} / ${usd(y.lp)} (op 5: ${x.early} / ${y.early}), left in the pool ${x.left}/${y.left}`);
  }
});

part("TRAP", () => { // the liquidation fee: with 88 % a seat that had lost 2.4 % kept $91.80 of $1,008.12 (F2). It stood on a least margin of 97 %. Neither passes any more, at the relay or at the pool (rows FUNDING and ORDER of creator-lock-ways.ts, each alone)
  const run = (liq: bigint) => { const c = new Case({ pool: 10_000n * U, stakes: [100n * U], terms: { imBps: 10_000n, mmBps: 9_700n, liqFeeBps: liq, tradeFeeBps: 10n }, dials: { lLaunch: 100n, lev: [100n, 100n, 100n], lambdaBps: 9_000n } }), W = c.W, s = c.sit("s", 1_020n * U), o = go(c, s, -9_900_000n); settle(c); const was = worth(c, s.pfl), pool = worth(c, c.p.lp);
    for (let i = 0; i < 60 && size(c, s) !== 0n; i++) { W.step(c.p, 103n * U, 6); W.under(c.p, [s]); } settle(c); const now = worth(c, s.pfl); console.log(`NUM TRAP fee ${liq}: opened ${o.code ?? "ok"}, a short of $990 with ${usd(was)}; closed at a mark of ${usd(W.markOf(c.p))}; it keeps ${usd(now)}, the pool has ${usd(worth(c, c.p.lp) - pool)} more`); return { now, was, flat: size(c, s) === 0n }; };
  let code = "landed"; try { const r = run(8_800n); code = `landed: ${usd(r.now)} of ${usd(r.was)}`; } catch (e: any) { code = /refused with (\d+)/.exec(String(e.message))?.[1] ?? String(e.message).slice(0, 80); } check("TRAP.a-fee-of-88-percent-makes-no-market [RED]", code === "982", code);
});
part("GAP", () => { // the PRICE of such a close (council of 31 Dec, N1): under the least margin at the mark a seat goes at the source's price, however far off. So the least margin is the bound, and it is at most 10 %
  const run = (im: bigint, mm: bigint, money: bigint, to: bigint, jump: bigint, ended = false, liq = 50n) => { const t = 1_000_000n / im, lam = 100_000_000n / (im + 10n), c = new Case({ pool: 10_000n * U, stakes: [100n * U], terms: { imBps: im, mmBps: mm, liqFeeBps: liq, tradeFeeBps: 10n }, dials: { lLaunch: t, lev: [t, t, t], lambdaBps: lam < 9_000n ? lam : 9_000n } }), W = c.W;
    const s = c.sit("s", money), o = go(c, s, -9_900_000n); settle(c); for (let i = 0; i < 400 && W.markOf(c.p) !== to; i++) W.step(c.p, to, 6); if (ended) { W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); for (let i = 0; i < 3; i++) W.step(c.p, to, 6); }
    settle(c); const had = worth(c, s.pfl), m = W.markOf(c.p) as bigint, pos = (99n * m) / 10n, pool = worth(c, c.p.lp); W.wait(2); W.all(c.p.src.key, (m * (100n + jump)) / 100n); W.under(c.p, [s]); settle(c); const now = worth(c, s.pfl), flat = size(c, s) === 0n;
    console.log(`NUM GAP ${im}/${mm} fee ${liq}, the source ${jump} % over the mark${ended ? ", after the end" : ""}: opened ${o.code ?? "ok"}, a short of ${usd(pos)} at ${usd(m)} with ${usd(had)}; closed ${flat}, it keeps ${usd(now)}, the pool has ${usd(worth(c, c.p.lp) - pool)} more`); return { had, now, flat, pos, m, lost: had - now }; };
  { let code = "landed"; try { const r = run(10_000n, 9_700n, 1_020n * U, (1_027n * U) / 10n, 50n); code = `landed: ${usd(r.lost)} of ${usd(r.had)} taken`; } catch (e: any) { code = /refused with (\d+)/.exec(String(e.message))?.[1] ?? String(e.message).slice(0, 80); } check("GAP.a-least-margin-of-97-percent-makes-no-market [RED]", code === "982", code); }
  for (const [im, j, end] of [[2_000n, 50n, false], [2_000n, 90n, false], [10_000n, 90n, false], [10_000n, 90n, true]] as [bigint, bigint, boolean][]) { const r = run(im, 1_000n, 1_020n * U, (1_027n * U) / 10n, j, end); check(`GAP.a-seat-with-its-margin-keeps-all.${im}-${j}${end ? "-after-the-end" : ""}`, !r.flat && r.lost === 0n, `${usd(r.lost)} of ${usd(r.had)}`); }
  for (const [j, end] of [[20n, false], [90n, false], [90n, true]] as [bigint, boolean][]) { const r = run(2_000n, 1_000n, 207n * U, (1_102n * U) / 10n, j, end); check(`GAP.under-it-a-far-price-takes-at-most-a-tenth-of-the-position.${j}${end ? "-after-the-end" : ""}`, r.flat && r.lost > 0n && r.lost * 10n <= r.pos + 10n && r.now >= 0n, `${usd(r.lost)} of ${usd(r.had)}, the position ${usd(r.pos)}`); }
  { const r = run(2_000n, 1_000n, 207n * U, (1_079n * U) / 10n, 0n, false, 100n); check("GAP.near-the-mark-the-largest-fee-is-1-percent", r.flat && r.lost > 0n && r.lost * 100n <= r.pos + 100n * 10n, `${usd(r.lost)} of ${usd(r.had)}, the position ${usd(r.pos)}`); }
});

part("UNITS", () => { // a full call at the end: 6 and 8 seats, with a payout, size and units
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U] }), W = c.W; for (let i = 0; i < 8; i++) { const s = c.sit(`s${i}`, 900n * U); const r = go(c, s, (i % 2 ? -1n : 1n) * 4n * U); if (!r.ok) console.log(`  open ${i}: ${r.code}`); }
  for (let i = 0; i < 40; i++) W.step(c.p, 104n * U, 12); W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); W.step(c.p, W.markOf(c.p), 2); const S = [...c.seats.values()], units = (r: any) => (r.logs as string[]).filter((l) => l.includes(W.rc.toBase58()) && l.includes("consumed")).map((l) => /consumed (\d+)/.exec(l)![1]).join("+");
  for (const n of [8, 7, 6]) { let r: any; try { r = W.send(ord.closeUnder(W.at(c.p), { relayCfg: c.p.l.oracleCfg.publicKey, source: c.p.src.key, seats: S.slice(0, n).map((s) => ({ seat: s.seat, portfolio: s.pfl })) })); } catch (e: any) { r = { ok: false, code: String(e.message).slice(0, 80), logs: [], bytes: 0 }; } console.log(`  op 22 with ${n} seats: ${r.ok ? "ok" : r.code}, ${r.bytes} bytes, units ${units(r)}, still open ${S.filter((s) => size(c, s) !== 0n).length}`); if (r.ok && r.bytes <= 1_232) break; }
  check("UNITS.all-closed-in-two-calls", (W.under(c.p, S.slice(6)), S.every((s) => size(c, s) === 0n)) && !!c.lpOut()?.ok);
});

const mult = (c: () => Case) => { const P: any = Object.getPrototypeOf(Object.getPrototypeOf(new Case({ pool: 20n * U, stakes: [] }).W)), was = P.relayOpts; P.relayOpts = function (o: any = {}) { return { ...was.call(this, o), multBps: 20_000n, ...o }; }; try { return c(); } finally { P.relayOpts = was; } };

part("PUMP", () => { // one wallet holds the side that is paid, a second one turns the premium; funding strength twice the usual; the mark stands
  let best = -(10n ** 18n);
  for (const [every, pump, gap] of [[0, 0n, 3_600], [3_600, 5n, 3_600], [3_600, 25n, 1_800], [1_800, 10n, 900], [9_000, 100n, 8_900], [7_200, 50n, 7_000]] as [number, bigint, number][]) {
    const c = mult(() => new Case({ pool: 10_000n * U, stakes: [500n * U], terms: { fundingCfg: APP, tradeFeeBps: 10n, maxStaleness: 9_000n }, dials: { lLaunch: 400n, lev: [400n, 400n, 400n] } })), W = c.W, a = c.sit("a", 3_000n * U), b = c.sit("b", 3_000n * U);
    const start = 6_000n * U, o = go(c, a, -(18n * U)); if (!o.ok) throw new Error(`open ${o.code}`); const after = (W.money(a.pfl) as bigint) + (W.money(b.pfl) as bigint), q = (18n * U * pump) / 100n; let t = 0, last = 0, bad = 0;
    while (t < 216_000) { // a day of the chain
      if (every && t - last >= every - gap) { W.wait(2); W.all(c.p.src.key, P0); W.must(W.crankIx(W.relayOf(c.p.l))); if (q) { if (!go(c, b, q).ok) bad++; if (!go(c, b, -q, true).ok) bad++; } last = t; }
      W.wait(gap); t += gap; W.all(c.p.src.key, P0); W.must(W.crankIx(W.relayOf(c.p.l)));
    }
    const end = (W.money(a.pfl) as bigint) + (W.money(b.pfl) as bigint), win = end - after; if (win > best) best = win; console.log(`  pump ${pump} % every ${every}, crank every ${gap}: opening cost ${usd(start - after)}, the day after it ${usd(win)}, refused ${bad}; pool ${usd(W.money(c.p.lp))}`);
  }
  check("PUMP.no-gain-at-a-standing-price", best <= 0n, `the best day ${usd(best)}`);
});

part("CHURN", () => { // the creator trades with his own pool, is the only one in the buffer, and gets the creator's fees: does money leave the locked pool for him?
  for (const [im, mm, fee, spread] of [[2_000n, 1_000n, 50n, 100n], [2_000n, 1_000n, 300n, 600n], [10_000n, 1_000n, 1_000n, 2_000n]] as bigint[][]) {
    const t = 1_000_000n / im, c = new Case({ pool: 10_000n * U, stakes: [100n * U], terms: { imBps: im, mmBps: mm, tradeFeeBps: fee }, dials: { spreadBps: spread, lLaunch: t, lev: [t, t, t], lambdaBps: 100_000_000n / (im + fee) < 10_000n ? 100_000_000n / (im + fee) : 10_000n } }), W = c.W, a = c.sit("a", 9_000n * U), b = c.sit("b", 9_000n * U); let n = 0; const codes: any[] = [];
    const in0 = 18_000n * U + 100n * U; for (let i = 0; i < 6; i++) for (const [s, q, ro] of [[a, 8n * U, false], [b, -8n * U, false], [a, -8n * U, true], [b, 8n * U, true]] as [Seat, bigint, boolean][]) { const r = go(c, s, q, ro); if (r.ok) n++; else codes.push(r.code); }
    const f = c.M().rewardAccrued as bigint; c.distribute(); const mine = (W.money(a.pfl) as bigint) + (W.money(b.pfl) as bigint) + (c.M().buffer as bigint) + (c.paid.get("creator's fees") ?? 0n), pool = W.money(c.p.lp) as bigint;
    check(`CHURN.fee-${fee}.nothing-for-the-creator`, mine < in0, `${n} orders (${codes}); fees ${usd(f)}; his other money ${usd(mine - in0)}, the pool ${usd(pool - 10_000n * U)}`);
  }
});

part("SETTLE", () => { // the same market closed twice: once everybody is settled first, once nobody is. Everybody must get the same, whatever the order
  const FROM = Number(process.env.FROM ?? 1), TO = Number(process.env.TO ?? 8); let bad = 0, n = 0, debts = 0, two = 0, far = 0n, roundsMax = 0, paidBuf = 0;
  const run = (seed: number, settle: boolean) => {
    const r = rng(seed * 6007), trend = r() < 0.5 ? 1 : -1, amp = 0.2 + r() * 7, c = new Case({ pool: 10_000n * U, stakes: [500n * U], terms: { tradeFeeBps: 10n, fundingCfg: r() < 0.5 ? APP : 0n, imBps: r() < 0.6 ? 9_900n : 2_000n }, dials: { lLaunch: 100n, lev: [100n, 100n, 100n] } }), W = c.W;
    const k = 1 + Math.floor(r() * 3), px = trend > 0 ? 100 * (1 + amp) : 100 / (1 + amp); // `k` pairs, both sides alike, so that the pool holds little and the price can run
    for (let i = 0; i < k; i++) { const q = BigInt(Math.floor((19e6 / k) * (0.6 + r() * 0.4))), m = (q * P0 * 10n) / U; const s = c.sit(`l${i}`, m), t = c.sit(`s${i}`, m); if (!go(c, s, q).ok || !go(c, t, -(q * BigInt(80 + Math.floor(r() * 20))) / 100n).ok) far += 0n; }
    for (let i = 0; i < 900 && c.M().status === 0 && W.markOf(c.p) !== BigInt(Math.floor(px * 1e6)); i++) W.step(c.p, BigInt(Math.floor(px * 1e6)), 12);
    W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); const m = W.markOf(c.p) as bigint; W.step(c.p, m, 2); if (c.M().status !== 0) return null;
    const all = () => [c.p.lp, ...[...c.seats.values()].map((s) => s.pfl)], ref = () => { for (let i = 0; i < 3; i++) for (const x of all()) if (W.held(x).length) W.send(W.refreshOf(x)); }; if (settle) ref();
    const q0 = recs(c); let i = 0, t2 = 0; for (; i < 20 && c.M().status === 0 && recs(c) > 0n; i++) { const o = [...c.seats.values()].filter((s) => size(c, s) !== 0n); for (const x of o) W.under(c.p, [x]); for (const x of o) for (const y of o) if (size(c, x) > 0n && size(c, y) < 0n) { const was = size(c, x); W.two(c.p, x, y); if (size(c, x) !== was) t2++; } W.step(c.p, m, 2); }
    if (c.M().status !== 0) return null; const left = recs(c), o = c.lpOut(), pool = W.balance(c.lpTok) as bigint; ref(); const pay = new Map<string, bigint>(); for (const [nm, s] of c.seats) { const f = c.F(s.pfl)!; pay.set(nm, f.capital + f.totalLockedMm + f.legs.reduce((z: bigint, l: any) => z + l.posPnl, 0n)); }
    return { left, open: q0, ok: !!o?.ok, code: o?.code, pool, pay, i, t2, buf: c.M().buffer as bigint, cons: W.conserved(), m };
  };
  for (let s = FROM; s <= TO; s++) { const a = run(s, true), b = run(s, false); if (!a || !b) { debts++; continue; } n++; if (process.env.SAY) console.log(`  seed ${s}: mark ${usd(a.m)}, records ${a.open}, rounds ${a.i}/${b.i}, op 23 ${a.t2}/${b.t2}, pool ${usd(a.pool)}`); if (a.t2 || b.t2) two++; roundsMax = Math.max(roundsMax, a.i, b.i); if (a.buf < 500n * U || b.buf < 500n * U) paidBuf++;
    const dif = [...a.pay].map(([k, v]) => abs(v - b.pay.get(k)!)), top = dif.reduce((x, y) => (x > y ? x : y), abs(a.pool - b.pool)); if (top > far) far = top;
    if (a.left || b.left || !a.ok || !b.ok || !a.cons || !b.cons || top > 20n) { bad++; console.log(`seed ${s} at ${usd(a.m)}: records ${a.left}/${b.left}, op 5 ${a.code ?? "ok"}/${b.code ?? "ok"}, pool ${usd(a.pool)}/${usd(b.pool)}, seats ${[...a.pay].map(([k, v]) => `${k} ${usd(v)}/${usd(b.pay.get(k)!)}`)}`); } }
  check("SETTLE.everybody-gets-the-same-and-the-pool-empties", bad === 0 && n > 0, `${n} markets twice, ${debts} ended by a debt, ${two} needed op 23, the buffer paid in ${paidBuf}, rounds at most ${roundsMax}, the largest difference ${far} atoms`);
});
part("FEES", () => { // a high trade fee, the least spread that the dials allow, the price stands still: does the pool pay the creator through the fees?
  for (const [fee, spread, q] of [[300n, 600n, 5n * U], [300n, 600n, 1n], [50n, 100n, 37n]] as bigint[][]) { const c = new Case({ pool: 10_000n * U, stakes: [], terms: { tradeFeeBps: fee, imBps: 5_000n, mmBps: 1_000n }, dials: { spreadBps: spread, lLaunch: 200n, lev: [200n, 200n, 200n] } }), W = c.W, a = c.sit("a", 3_000n * U), b = c.sit("b", 3_000n * U), was = W.money(c.p.lp) as bigint; let n = 0, no: any[] = [];
    for (let i = 0; i < 6; i++) for (const [s, k, ro] of [[a, q, false], [b, -q, false], [a, -q, true], [b, q, true]] as any[]) { const r = go(c, s, k, ro); if (r.ok) n++; else no.push(r.code); } const now = W.money(c.p.lp) as bigint; check(`FEES.fee ${fee} spread ${spread} qty ${q}: the pool does not lose`, n === 24 && now >= was - (q < 1000n ? 24n : 0n), `${n} fills ${no.slice(0, 3)}, the pool ${now - was} atoms, fees ${c.M().rewardAccrued}`); }
});
part("AGAIN", () => { // the market is deleted and made again at the same address, by the creator, on the same terms and with a relay of its own: the locked pool is not in it
  const c = new Case({ pool: 10_000n * U, stakes: [] }), W = c.W, l = c.p.l, a = c.sit("a", 900n * U, 3n * U), id = W.of(c.m, "marketId"); c.trade("a", -3n * U, true); W.wait(151); c.distribute(); c.dead(); W.must(core.resolveMarket(W.core, { market: c.m })); c.distribute();
  W.must(core.closeMarket(W.core, { market: c.m, rentTo: c.M().rentTo })); check("AGAIN.deleted", !c.alive() && c.lpOut()?.code === 1056); const had = W.money(c.p.lp) as bigint, lock = W.data(c.p.rcfg).toString("hex");
  W.market(l.auth, { im: 2000n, mm: 1000n, maxMove: 90n, maxStaleness: 4500n, maxOi: 10_000n * U, minMm: 1000n }, l.market); W.set(l.oracleCfg.publicKey, Buffer.alloc(W.data(l.oracleCfg.publicKey).length), W.relay); W.must(W.oracleIx(l, W.relayOpts()), [l.oracleCfg]);
  W.wait(1); W.all(c.p.src.key, P0); W.must(W.crankIx({ ...W.relayOf(l), pool: undefined })); check("AGAIN.made-again-with-a-price", c.alive() && W.of(c.m, "marketId") > id && W.markOf(c.p) === P0, `${id}, then ${W.of(c.m, "marketId")}`);
  const say: string[] = [], no = (n: string, r: any) => { say.push(`${n} ${r?.ok ? "LANDED" : r?.code}`); return !!r && !r.ok; }; let ok = no("op 5", c.lpOut());
  for (const [n, q, ro] of [["a buy", U, false], ["a sale", -U, false], ["a close", -U, true]] as [string, bigint, boolean][]) ok = no(n, go(c, a, q, ro)) && ok; ok = no("op 22", W.under(c.p, [a])) && ok;
  check("AGAIN.nothing-reaches-the-pool", ok && W.money(c.p.lp) === had && W.data(c.p.rcfg).toString("hex") === lock, `${say.join(", ")}; the pool ${usd(had)}`);
  const n = W.send(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(6.99); const early = c.lpOut(); W.days(0.02); const o = c.lpOut(); check("AGAIN.notice-and-the-end-as-ever", n.ok && early?.code === 1056 && !!o?.ok && W.money(c.p.lp) === 0n, `${n.code}, ${early?.code}, ${o?.code}, left ${usd(W.money(c.p.lp))}`);
});
part("FULL", () => { // a market at its limit of open interest: it empties after the end as any other
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U], terms: { maxOi: 10n * U } }), W = c.W, a = c.sit("a", 900n * U, 6n * U), b = c.sit("b", 900n * U, 4n * U), d = c.sit("d", 900n * U), over = go(c, d, 1n * U); check("FULL.at-the-limit", !over.ok && W.of(c.m, "oiLong") === 10n * U, `${over.code}, ${W.of(c.m, "oiLong")}`);
  const turn = go(c, d, -2n * U); W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); W.step(c.p, W.markOf(c.p), 2); const late = go(c, d, -1n * U); check("FULL.nobody-opens", late.code === 1057, `${late.code}`);
  const u = W.under(c.p, [a, b, d]); c.distribute(); let o = c.lpOut(); if (o?.ok && c.F(c.p.lp)!.capital > 0n) o = c.lpOut(); check("FULL.empties", u.ok && [a, b, d].every((s) => size(c, s) === 0n) && !!o?.ok && c.F(c.p.lp)!.capital === 0n && W.conserved(), `short at the limit ${turn.code}, op 22 ${u.code}, op 5 ${o?.code}, left ${c.F(c.p.lp)!.capital}`);
});
void core; void min; finish("creator-lock-seats");
