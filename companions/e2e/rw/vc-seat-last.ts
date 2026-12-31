/** RISK seat: does it matter for the winners that the creator takes his money first; and what the terms that rule 7 leaves free do to a trader */
// @ts-ignore
import { check, finish } from "@litesvm/world.js";
import { Case, U, core, rc, usd, type Seat } from "./empty-kit.js";
const P0 = 100n * U, abs = (x: bigint) => (x < 0n ? -x : x), ONLY = process.env.PARTS?.split(",");
const part = (n: string, f: () => void) => { if (ONLY && !ONLY.includes(n)) return; try { f(); } catch (e: any) { check(`${n}.runs`, false, String(e?.stack ?? e).slice(0, 500)); } };
const go = (c: Case, s: Seat, qty: bigint, ro = false) => c.W.fast(s, { buys: qty > 0n, qty: abs(qty), ro }, { px: c.W.markOf(c.p) });
const size = (c: Case, s: any) => c.W.size(c.p, s) as bigint;
const worth = (c: Case, k: any) => { const f = c.F(k)!; return f.capital + f.totalLockedMm + f.legs.reduce((x: bigint, l: any) => x + l.posPnl, 0n); };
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

part("TRAP", () => { // the liquidation fee is a term that nobody limits: relay, launcher and controller take it; op 22 before the end hands it to the locked pool
  for (const liq of [50n, 8_800n]) {
    const c = new Case({ pool: 10_000n * U, stakes: [100n * U], terms: { imBps: 10_000n, mmBps: 9_700n, liqFeeBps: liq, tradeFeeBps: 10n }, dials: { lLaunch: 100n, lev: [100n, 100n, 100n], lambdaBps: 9_000n } }), W = c.W, s = c.sit("s", 1_020n * U), o = go(c, s, -9_900_000n); settle(c); const was = worth(c, s.pfl), pool = worth(c, c.p.lp); let i = 0;
    for (; i < 60 && size(c, s) !== 0n; i++) { W.step(c.p, 103n * U, 6); W.under(c.p, [s]); } settle(c); const now = worth(c, s.pfl);
    console.log(`  liquidation fee ${liq} per 10,000, margin 10,000/9,700, lock ${rc.lockOf(W.data(c.p.rcfg)) !== null}: opened ${o.code ?? "ok"}; a short of ${usd((9_900_000n * P0) / U)} with ${usd(was)}; at a mark of ${usd(W.markOf(c.p))} op 22 closes it: ${size(c, s) === 0n}; the seat has ${usd(now)}, the pool ${usd(worth(c, c.p.lp) - pool)} more`);
    if (liq > 50n) check("TRAP.a-seat-that-lost-two-percent-keeps-most-of-its-money", now > (was * 9n) / 10n, `${usd(now)} of ${usd(was)}`);
  }
});

part("UNITS", () => { // a full call at the end: 6 and 8 seats, with a payout, size and units
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U] }), W = c.W; for (let i = 0; i < 8; i++) { const s = c.sit(`s${i}`, 900n * U); const r = go(c, s, (i % 2 ? -1n : 1n) * 4n * U); if (!r.ok) console.log(`  open ${i}: ${r.code}`); }
  for (let i = 0; i < 40; i++) W.step(c.p, 104n * U, 12); W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); W.step(c.p, W.markOf(c.p), 2); const S = [...c.seats.values()], units = (r: any) => (r.logs as string[]).filter((l) => l.includes(W.rc.toBase58()) && l.includes("consumed")).map((l) => /consumed (\d+)/.exec(l)![1]).join("+");
  for (const n of [8, 7, 6]) { let r: any; try { r = W.send(((x) => x)(W.constructor && require_under(W, c, S.slice(0, n)))); } catch (e: any) { r = { ok: false, code: String(e.message).slice(0, 80), logs: [], bytes: 0 }; } console.log(`  op 22 with ${n} seats: ${r.ok ? "ok" : r.code}, ${r.bytes} bytes, units ${units(r)}, still open ${S.filter((s) => size(c, s) !== 0n).length}`); if (r.ok && r.bytes <= 1_232) break; }
  check("UNITS.all-closed-in-two-calls", (W.under(c.p, S.slice(6)), S.every((s) => size(c, s) === 0n)) && !!c.lpOut()?.ok);
});
import * as ord from "../../client/orders.js";
function require_under(W: any, c: Case, seats: Seat[]) { return ord.closeUnder(W.at(c.p), { relayCfg: c.p.l.oracleCfg.publicKey, source: c.p.src.key, seats: seats.map((s) => ({ seat: s.seat, portfolio: s.pfl })) }); }
finish("seat-last");
