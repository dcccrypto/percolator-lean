/** Round 3, Risk seat. BOUND: whatever a random market looks like (cut sides, funding, broke seats, low prices), a seat that op 22 closes loses at most the least margin beyond the mark. ENDDEBT: new debts while an ended pool is emptied.
 *  BIG: both sides at maxOi, a loss larger than the pool. STEPS: a pool with a loss, through the five steps, against the same market that is never upgraded. PARTS, FROM, TO. */
// @ts-ignore
import { check, finish, packFunding, OURS_DIR } from "@litesvm/world.js";
// @ts-ignore
import { OrderWorld } from "@litesvm/orderworld.js";
import { Case, U, core, rc, rng, usd, type Seat } from "./empty-kit.js";
const abs = (x: bigint) => (x < 0n ? -x : x), ONLY = process.env.PARTS?.split(","), FROM = Number(process.env.FROM ?? 1), TO = Number(process.env.TO ?? 12);
const part = (n: string, f: () => void) => { if (ONLY && !ONLY.includes(n)) return; const t = Date.now(); try { f(); } catch (e: any) { check(`${n}.runs-to-the-end`, false, String(e?.stack ?? e).slice(0, 700)); } console.log(`TIME ${n} ${(Date.now() - t) / 1000}`); };
const worth = (c: Case, k: any) => { const f = c.F(k)!; return f.capital + f.totalLockedMm + f.legs.reduce((x: bigint, l: any) => x + l.posPnl, 0n); };
const all = (c: Case) => [c.p.lp, ...[...c.seats.values()].map((s) => s.pfl)];
const settle = (c: Case) => { for (let i = 0; i < 3; i++) for (const k of all(c)) if (c.W.held(k).length) c.W.send(c.W.refreshOf(k)); };
const size = (c: Case, s: any) => c.W.size(c.p, s) as bigint;
const recs = (c: Case) => { const b = c.W.data(c.p.rcfg); return b.readBigUInt64LE(440) + b.readBigUInt64LE(448); };
const APP = packFunding({ max: 5n, decay: 3600n });
let PX = 100n * U; const user0 = OrderWorld.prototype.user; (OrderWorld.prototype as any).user = function (m: any, t: any, d: any, _px: any, cap: any) { return user0.call(this, m, t, d, PX, cap); };
const tally = () => { const m = new Map<string, number>(); return { add: (k: string, n = 1) => m.set(k, (m.get(k) ?? 0) + n), say: () => [...m].map(([a, b]) => `${a} x${b}`).join(", ") }; };
const px6 = (m: number) => BigInt(Math.max(1, Math.floor(m)));

/** a seat's money at the mark as Core would settle it now, from K itself: Refresh refuses a seat that owes more than it has, so a stored number can be old. K_SCALE is read off a price step. */
const KS = 10_000n; let stale = 0;
const settled = (c: Case, k: any) => { const f = c.F(k)!, M = c.M(); let e = worth(c, k); for (const l of f.legs as any[]) { const kk = l.sideName === "long" ? M.kLong : M.kShort, d = kk - l.entryK; if (d !== 0n) stale++; const x = l.rawBasis * abs(d), den = U * KS; e += d >= 0n ? x / den : -((x + den - 1n) / den); } return e; };
part("BOUND", () => { const t = tally(); let closed = 0, bad = 0, cutClosed = 0, top = 0, topCut = 0, brokeN = 0, markets = 0;
  for (let seed = FROM; seed <= TO; seed++) {
    const r = rng(seed * 104729), pick = <T,>(a: T[]) => a[Math.floor(r() * a.length)]; PX = pick([100n * U, 100n * U, 100_000n, 5_000n, 1_000n]);
    const im = pick([2_000n, 2_000n, 3_000n, 10_000n]), liq = pick([0n, 50n, 100n]), fee = pick([10n, 10n, 50n]), tier = 1_000_000n / im, lam = 100_000_000n / (im + fee), money = pick([50n, 10_000n]) * U;
    let c: Case; try { c = new Case({ pool: money, stakes: [5_000n * U], terms: { imBps: im, mmBps: 1_000n, liqFeeBps: liq, tradeFeeBps: fee, minMm: pick([1n, 1_000n]), fundingCfg: pick([0n, APP]), maxOi: (10n ** 18n) / PX > 10n ** 13n ? 10n ** 13n : (10n ** 18n) / PX }, dials: { lLaunch: tier, lev: [tier, tier, tier], lambdaBps: lam < 10_000n ? lam : 10_000n } }); } catch (e: any) { t.add(`setup ${String(e.message).slice(0, 40)}`); continue; }
    markets++; const W = c.W, n = 3 + Math.floor(r() * 4);
    for (let i = 0; i < n; i++) { const q = BigInt(Math.max(1, Math.floor((Number(money) * (0.02 + r() * 0.07) * 1e6) / Number(PX)))), val = (q * PX) / U, m = (val * (im + 700n + 2n * fee)) / 10_000n * pick(im === 10_000n ? [11n, 12n] : [13n, 17n, 22n]) / 10n + 3_000n; const s = c.sit(`s${i}`, m), o = W.fast(s, { buys: r() < 0.5, qty: q }, { px: PX }); if (!o.ok) t.add(`open ${o.code}`); }
    const lazy = pick([0.75, 0.96]); let m = Number(PX), drift = r() < 0.5 ? 1.02 : 0.98;
    for (let i = 0; i < 110 && c.M().status === 0; i++) {
      if (i % 55 === 0) drift = r() < 0.5 ? 1.03 : 0.97; m = Number(W.markOf(c.p)) * drift * (1 + (r() - 0.5) * 0.02); if (W.step(c.p, px6(m), 12).code === undefined) t.add("crank"); if (r() < 0.5) W.look(c.p);
      if (r() < lazy) continue;
      settle(c); const mark = W.markOf(c.p) as bigint, M = c.M(), S = [...c.seats.entries()].filter(([, s]) => size(c, s) !== 0n); if (!S.length) break;
      const was = S.map(([k, s]) => ({ k, s, was: process.env.DBG ? JSON.stringify(c.F(s.pfl), (_, v) => typeof v === 'bigint' ? String(v) : v) : '', lp0: process.env.DBG ? JSON.stringify(c.F(c.p.lp), (_, v) => typeof v === 'bigint' ? String(v) : v) : '', mk: process.env.DBG ? JSON.stringify(M, (_, v) => typeof v === 'bigint' ? String(v) : v) : '', eq: settled(c, s.pfl), q: abs(W.has(c.p, s.pfl)), long: size(c, s) > 0n })); W.wait(2); const far = pick([0, 0.005, -0.005, 0.3, -0.3, 0.9, -0.9, 3]); W.all(c.p.src.key, px6(Number(mark) * (1 + far)));
      const u = W.under(c.p, S.slice(0, 6).map(([, s]) => s)); if (!u.ok) { t.add(`op22 ${u.code}`); for (const [, s] of S) { const y = W.under(c.p, [s]); if (!y.ok) t.add(`op22 alone ${y.code}`); } } if (c.M().status !== 0) { t.add("a debt ended it"); break; } settle(c);
      for (const x of was) { if (size(c, x.s) !== 0n || x.q === 0n) continue; const cut = x.long ? M.oiLong < M.rawBasisLong : M.oiShort < M.rawBasisShort; if (x.eq <= 0n) { brokeN++; if (worth(c, x.s.pfl) !== 0n) { bad++; console.log(`BROKE KEEPS ${seed} ${x.k} ${x.eq} ${worth(c, x.s.pfl)}`); } continue; }
        const pos = (x.q * mark) / U, lost = x.eq - worth(c, x.s.pfl), ten = pos / 10n + 2n, may = (ten > M.minMm ? ten : M.minMm) + (cut ? x.q / 2_000_000n + 2n : 0n); closed++; if (cut) cutClosed++;
        const pc = pos ? Number((lost * 1_000_000n) / pos) / 10_000 : 0; if (pos > 10_000n) { if (cut) topCut = Math.max(topCut, pc); else top = Math.max(top, pc); }
        if (lost > may) { bad++; console.log(`OVER seed ${seed} ${x.k} im ${im} px ${mark} cut ${cut} far ${far}: lost ${lost} of ${x.eq}, position ${pos}, may ${may}; long ${x.long} qty ${x.q}; ${process.env.DBG ? JSON.stringify({ was: x.was, lp: x.lp0, mk: x.mk, terms: { im: String(M.imBps), mm: String(M.mmBps), minMm: String(M.minMm), pool: String(money) } }) + '\n' + u.logs.filter((l: string) => /log: 0x|log/.test(l)).join('\n') : ''}`); } }
    }
    if (!W.conserved()) { bad++; console.log(`NOT CONSERVED ${seed}`); }
  } PX = 100n * U;
  check("BOUND.a-closed-seat-loses-at-most-the-least-margin", bad === 0 && closed > 0, `${markets} markets, ${closed} closes with money left (${cutClosed} on a cut side), ${brokeN} broke ones, the most ${top} % of a position over a cent, on a cut side ${topCut} %; ${t.say()}`);
});

part("CUT", () => { // two longs, one short that goes broke while nobody looks: Core cuts the long side. Then the price falls until the longs are under the least margin at the mark, and one far price comes
  const t = tally(); let bad = 0, n = 0, cuts = 0, big = 0, small = 0, late = 0;
  for (let seed = FROM; seed <= TO; seed++) {
    const r = rng(seed * 31337), pick = <T,>(a: T[]) => a[Math.floor(r() * a.length)]; PX = pick([100n * U, 1n * U, 100_000n]); const tiny = r() < 0.35, ended = r() < 0.3, liq = pick([0n, 50n, 100n]), lim = (10n ** 18n) / PX;
    const c = new Case({ pool: 10_000n * U, stakes: [5_000n * U], terms: { liqFeeBps: liq, tradeFeeBps: 10n, minMm: pick([1_000n, 1_000n, 1n]), fundingCfg: pick([0n, APP]), maxOi: lim > 10n ** 13n ? 10n ** 13n : lim }, dials: { lLaunch: 400n, lev: [400n, 400n, 400n] } }), W = c.W;
    const q = (dollars: number) => BigInt(Math.max(1, Math.floor((dollars * 1e12) / Number(PX)))), sq = 60 + r() * 200, lq = tiny ? 0.002 + r() * 0.012 : 100 + r() * 400;
    const S = c.sit("S", BigInt(Math.floor(sq * 0.42e6))), A = c.sit("A", BigInt(Math.floor(lq * (0.42 + r() * 0.3) * 1e6)) + (tiny ? 1_200n : 0n)), B = c.sit("B", BigInt(Math.floor(300 * 0.45e6)));
    for (const [s, v, b] of [[S, sq, false], [A, lq, true], [B, 300, true]] as [Seat, number, boolean][]) { const o = W.fast(s, { buys: b, qty: q(v) }, { px: PX }); if (!o.ok) t.add(`open ${o.code}`); }
    for (let i = 0; i < 120 && settled(c, S.pfl) >= 0n && size(c, S) !== 0n; i++) W.step(c.p, px6(Number(W.markOf(c.p)) * 1.05), 12);
    W.under(c.p, [S]); settle(c); const cut = c.M().oiLong < c.M().rawBasisLong; if (cut) cuts++; else t.add(`not cut, S ${size(c, S)} status ${c.M().status}`);
    if (ended) { W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); }
    const need = (s: Seat) => { const M = c.M(), x = abs(W.has(c.p, s.pfl)), v = (x * M.markPrice + U - 1n) / U, m = (v * M.mmBps + 9_999n) / 10_000n + (M.oiLong < M.rawBasisLong && x ? (x - 1n) / 2_000_000n + 1n : 0n); return m > M.minMm ? m : M.minMm; };
    for (const s of [A, B]) {
      if (size(c, s) === 0n) continue; for (let f = 95n; f > 0n; f -= 3n) { const cap = c.F(s.pfl)!.capital; if (cap > 0n && W.takeOut(s, (cap * f) / 100n + 1n > cap ? cap : (cap * f) / 100n + 1n).ok) break; } for (let i = 0; i < 260 && c.M().status === 0 && settled(c, s.pfl) >= need(s); i++) { W.look(c.p); W.step(c.p, px6(Number(W.markOf(c.p)) * 0.95), 6 + Math.floor(r() * 7)); }
      if (c.M().status !== 0) { t.add("wound down"); break; }
      const e = settled(c, s.pfl), nd = need(s), x = abs(W.has(c.p, s.pfl)), M = c.M(), pos = (x * M.markPrice) / U, onCut = M.oiLong < M.rawBasisLong; if (e < 0n) { t.add("broke at once"); W.under(c.p, [s]); continue; } if (e >= nd) { t.add("never thin"); if (process.env.DBG) console.log(seed, PX, M.markPrice, e, nd, pos, String(W.step(c.p, px6(Number(M.markPrice) * 0.95), 12).code), M.lastOracleSlot, W.slot); continue; }
      W.wait(2); W.all(c.p.src.key, px6(Number(M.markPrice) * pick([0.1, 0.5, 0.8, 3]))); const u = W.under(c.p, [s]); settle(c); const lost = e - settled(c, s.pfl);
      if (size(c, s) !== 0n) { late++; t.add(`stays ${u.code}`); const y = W.fast(s, { buys: false, qty: 10n ** 15n, ro: true }, { px: M.markPrice }); if (!y.ok) t.add(`own exit ${y.code}`); continue; }
      n++; const ten = pos / 10n + 1n, may = (ten > M.minMm ? ten : M.minMm) + (onCut ? x / 2_000_000n + 2n : 0n); if (lost > may || lost > e) { bad++; console.log(`OVER seed ${seed} px ${PX} mark ${M.markPrice} tiny ${tiny}: lost ${lost} of ${e}, need ${nd}, position ${pos}, may ${may}`); }
      const pc = pos ? Number((lost * 1_000_000n) / pos) / 10_000 : 0; if (pos >= 10_000n) big = Math.max(big, pc); else small = Math.max(small, Number(lost));
    }
    if (!W.conserved()) { bad++; console.log(`NOT CONSERVED seed ${seed}`); }
  } PX = 100n * U;
  check("CUT.a-closed-seat-loses-at-most-the-least-margin", bad === 0 && n > 0 && cuts > 0, `${TO - FROM + 1} markets, ${cuts} with a cut side, ${n} closes, the most ${big} % of a position from a cent on, $${(small / 1e6).toFixed(6)} of one under a cent; ${late} stayed; ${t.say()}`);
});

/** everybody out of a market in whatever state; returns what is left and who got what */
const outAll = (c: Case, r: () => number) => { const n = c.drain(r); const l = c.left(); return { n, l }; };
const debts = (name: string, seed: number, big: boolean) => {
  const r = rng(seed * 15485863), pick = <T,>(a: T[]) => a[Math.floor(r() * a.length)], up = r() < 0.6, money = 2_000n * U, W0 = 4 + Math.floor(r() * 3) * 2, oi = 3_900_000n;
  const c = new Case({ pool: money, stakes: [pick([1n, 50n, 5_000n]) * U], terms: { maxOi: big ? oi : 10_000n * U, tradeFeeBps: 10n, fundingCfg: pick([0n, APP]) }, dials: { lLaunch: 400n, lev: [400n, 400n, 400n] } }), W = c.W, t = tally(), each = oi / BigInt(W0 / 2);
  for (let i = 0; i < W0; i++) { const s = c.sit(`s${i}`, ((each * 100n) * pick([60n, 90n, 130n])) / 100n + U), o = W.fast(s, { buys: i % 2 === 0, qty: i === W0 - 1 && seed % 3 === 0 ? each / 4n : each - (i > 1 ? 1n : 0n) }, { px: 100n * U }); if (!o.ok) t.add(`open ${o.code}`); }
  const full = Number(W.of(c.m, "oiLong")) / Number(oi), move = (k: number) => { for (let i = 0; i < k && c.M().status === 0; i++) { const m = Number(W.markOf(c.p)); W.step(c.p, px6(up ? m * 1.05 : m * 0.95), 12); if (r() < 0.2) W.look(c.p); } };
  if (big) move(up ? 290 : 200); else move(5); // big: nobody closes anybody, the price goes 13 times up, or down to a sixth
  const mk = W.markOf(c.p) as bigint; let owed = 0n; settle(c); for (const s of c.seats.values()) { const q = size(c, s), g = (q * (mk - 100n * U)) / U; const had = c.put.get([...c.seats].find(([, x]) => x === s)![0])!; if (had + g < 0n) owed -= had + g; }
  const nt = W.send(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]), early = c.lpOut(); W.days(7); let k = 0, exits = 0;
  for (; k < 40 && c.M().status === 0 && recs(c) > 0n; k++) { move(big ? 1 : 1 + Math.floor(r() * 30)); if (c.M().status !== 0) break; const S = [...c.seats.values()].filter((s) => size(c, s) !== 0n), some = S.filter(() => r() < 0.6);
    if (some.length && r() < 0.3) { const e = W.exit(some[0], W.markOf(c.p)); if (e.ok) exits++; else t.add(`own exit ${e.code}`); }
    const L = S.find((s) => size(c, s) > 0n), H = S.find((s) => size(c, s) < 0n); if (L && H && r() < 0.5) { const x = W.two(c.p, L, H); if (!x.ok) t.add(`op23 ${x.code}`); }
    const o = some.filter((s) => size(c, s) !== 0n); if (o.length) { const x = W.under(c.p, o); if (!x.ok) { t.add(`op22 ${x.code}`); for (const s of o) { const y = W.under(c.p, [s]); if (!y.ok) t.add(`op22 alone ${y.code}`); } } }
    for (const s of S) if (size(c, s) !== 0n && W.has(c.p, s.pfl) === 0n) { W.send([W.refreshOf(s.pfl), core.clearDeadLeg(W.core, { market: c.m, portfolio: s.pfl })]); W.send(rc.syncRec(W.rc, { cfg: c.p.rcfg, takerPortfolio: s.pfl, market: c.m })); } }
  const st = c.M().status, open = recs(c); const d = outAll(c, r); if (c.alive() && c.M().status === 0) { t.add("wind-down by hand"); c.dead(); outAll(c, r); } const l = c.left(), inn = c.sum(c.put), got = c.sum(c.paid), pool = c.paid.get("pool") ?? 0n;
  const inPf = [...l].filter(([k2]) => !k2.startsWith("market")).reduce((a, [, v]) => a + v, 0n), rest = c.sum(l);
  const ok = nt.ok && (early === null || !early.ok) && inPf === 0n && c.vault() === rest && got + rest === inn && rest <= 5_000n;
  check(`${name}.${seed}.everybody-out-and-the-pool-empties`, ok, `${up ? "up" : "down"} to ${usd(mk)}, a side at ${(full * 100).toFixed(1)} % of maxOi, debts then ${usd(owed)}, pool ${usd(money)}; status ${st} after ${k} rounds, records ${open}, own exits ${exits}; early op 5 ${early?.code}; creator got ${usd(pool)}, in ${usd(inn)}, out ${usd(got)}, left: ${c.say(l)}; ${t.say()}; ${[...c.refusals].map(([a, b]) => `${a} x${b}`).join(", ")}`);
};
part("ENDDEBT", () => { for (let s = FROM; s <= TO; s++) try { debts("ENDDEBT", s, false); } catch (e: any) { check(`ENDDEBT.${s}.runs`, false, String(e?.stack ?? e).slice(0, 400)); } });
part("BIG", () => { for (let s = FROM; s <= TO; s++) try { debts("BIG", s, true); } catch (e: any) { check(`BIG.${s}.runs`, false, String(e?.stack ?? e).slice(0, 400)); } });

part("STEPS", () => { // begins on the launch's files (environment of creator-lock-old.sh)
  const NC = process.env.NEW_CORE!, NO = process.env.NEW_OURS!, five: [string, (W: any) => void][] = [["Core", (W) => W.program(W.core, NC, "percolator.so")], ["Insurance", (W) => W.program(W.insurance, NC, "insurance_module.so")], ["Launcher", (W) => W.program(W.launcher, NO, "launcher.so")], ["Relay", (W) => W.program(W.relay, NO, "feed_relay.so")], ["Risk", (W) => W.program(W.rc, NO, "risk_controller.so")]];
  const run = (upg: number, upTo: bigint, broke: boolean) => { // `upg`: how many of the steps are taken
    const c = new Case({ pool: 2_000n * U, stakes: [100n * U, 50n * U], terms: { tradeFeeBps: 10n, fundingCfg: APP }, dials: { lLaunch: 400n, lev: [400n, 400n, 400n] } }), W = c.W, log: string[] = []; const a = c.sit("a", 700n * U, 3_000_000n), b = c.sit("b", broke ? 40n * U : 120n * U, -1_000_000n), d = c.sit("d", 200n * U, 300_000n);
    for (let i = 0; i < 160 && W.markOf(c.p) !== upTo; i++) W.step(c.p, upTo, 12); const stop = W.markOf(c.p) as bigint, snap = () => { const M = c.M(); return `${W.markOf(c.p)}/${M.status}/${all(c).map((k) => worth(c, k)).join()}/${M.buffer}/${M.rewardAccrued}/${recs(c)}/${c.W.data(c.p.rcfg).readBigUInt64LE(392)}`; }; log.push(`start ${snap()}`);
    five.forEach(([n, up], i) => { if (i < upg) up(W); W.wait(2); const x: any[] = []; W.step(c.p, upTo + BigInt(i) * U, 5); x.push(W.look(c.p).code);
      if (i === 0) { const w1 = W.ask(d); x.push(`ask ${w1.code}`); } if (i === 1) { for (let j = 0; j < 3; j++) W.step(c.p, W.markOf(c.p), 6); x.push(`settleAsk ${W.settleAsk(d).code}`); }
      if (i === 2) x.push(`op21 ${W.closeWinner(a).code}`, `settle ${W.settleAsk(a).code}`); if (i === 3) x.push(`op22 ${W.under(c.p, [b]).code}`, `part ${W.fast(a, { buys: false, qty: 500_000n, ro: true }, { px: W.markOf(c.p) }).code}`); if (i === 4) x.push(`exit a ${W.exit(a, W.markOf(c.p)).code}`, `exit b ${size(c, b) ? W.exit(b, W.markOf(c.p)).code : "flat"}`);
      settle(c); log.push(`${n} [${x}] ${snap()} cons ${W.conserved()}`); });
    c.distribute(); settle(c); const o = c.lpOut(); for (const n of ["a", "b", "d"]) c.seatOut(n); log.push(`op 5 ${o?.code}; ${[...c.paid].map(([k, v]) => `${k} ${v}`).join()}; cons ${W.conserved()}`); if (o?.code === 1036) { const h = W.has(c.p, a.pfl), u0 = size(c, a); W.send([W.refreshOf(a.pfl), core.clearDeadLeg(W.core, { market: c.m, portfolio: a.pfl })]); W.send([W.refreshOf(c.p.lp), core.clearDeadLeg(W.core, { market: c.m, portfolio: c.p.lp })]); W.send(rc.syncRec(W.rc, { cfg: c.p.rcfg, takerPortfolio: a.pfl, market: c.m })); const o2 = c.lpOut(), left = c.F(c.p.lp)!.capital; c.seatOut("a"); log.push(`the refused exit: ${u0} units worth ${h} contracts; cleared by anybody, records ${recs(c)}, op 5 ${o2?.code}, pool left ${left}, seat left ${worth(c, a.pfl)}`); } return { log, stop };
  };
  for (const [to, broke] of [[108n * U, false], [118n * U, false], [135n * U, true], ...(process.env.STOP ? [[260n * U, true], [260n * U, false]] : []) as any, [80n * U, false], [240n * U, true], [240n * U, false]] as [bigint, boolean][]) { const ref = run(0, to, broke); if (process.env.SAY) console.log(ref.log.join("\n")); for (const n of [1, 2, 3, 4, 5]) { const x = run(n, to, broke), dif = x.log.map((l, i) => (l === ref.log[i] ? "" : `\n   was ${ref.log[i]}\n   now ${l}`)).filter(Boolean); check(`STEPS.to-${usd(to)}.${n}-steps-taken.the-same-as-never-upgraded`, dif.length === 0 && x.log.every((l) => !l.includes("cons false")), dif.join("")); } }
});
finish("r3-risk");
