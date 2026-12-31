/** RISK seat: random locked markets with the terms at their limits; strangers alone empty them; who gets what, to the atom.
 *  FROM, TO: seeds. LAZY=1: nobody looks or settles before the end. OFF: the source's distance from the mark at the end, in 10,000ths. */
import { PublicKey } from "@solana/web3.js";
// @ts-ignore
import { check, finish, packFunding } from "@litesvm/world.js";
import { Case, U, core, rc, rng, usd } from "./empty-kit.js";
const P0 = 100n * U, abs = (x: bigint) => (x < 0n ? -x : x), APP = packFunding({ max: 5n, decay: 3600n });
const recs = (c: Case) => { const b = c.W.data(c.p.rcfg); return b.readBigUInt64LE(440) + b.readBigUInt64LE(448); };
const size = (c: Case, s: { pfl: PublicKey }) => c.W.size(c.p, s) as bigint;
const ref = (c: Case) => { const all = [c.p.lp, ...[...c.seats.values()].map((s) => s.pfl)]; for (let i = 0; i < 3; i++) for (const k of all) if (c.W.held(k).length) c.W.send(c.W.refreshOf(k)); };
const worth = (c: Case, k: PublicKey) => { const f = c.F(k)!; return f.capital + f.totalLockedMm + f.legs.reduce((x: bigint, l: any) => x + l.posPnl, 0n); };
const FROM = Number(process.env.FROM ?? 1), TO = Number(process.env.TO ?? 60), LAZY = process.env.LAZY === "1", OFF = BigInt(process.env.OFF ?? 0);
let markets = 0, stuck = 0, debt = 0, short = 0, seatsN = 0, skipped = 0, most = 0n, notc = 0, roundsMax = 0;
const codes = new Map<string, number>(), count = (k: string) => codes.set(k, (codes.get(k) ?? 0) + 1);
for (let seed = FROM; seed <= TO; seed++) {
  const r = rng(seed * 7919), pick = <T,>(a: T[]) => a[Math.floor(r() * a.length)];
  const im = pick([2000n, 2000n, 3000n, 10000n]), fee = pick([0n, 10n, 50n, 300n]), spread = 2n * fee > 100n ? 2n * fee : 100n, gap = spread + 101n;
  const mm = pick([1000n, im - gap > 1000n ? im - gap : 1000n]), liq = pick([0n, 50n, ((mm - 460n) * 10n) / 11n - 10n]), money = pick([20n, 1_000n, 10_000n]) * U, tier = 1_000_000n / im;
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
  const o = c.lpOut(); if (!o?.ok || c.F(c.p.lp)!.capital !== 0n) { stuck++; console.log(`OP5 ${tag}: ${o?.code}, left ${c.F(c.p.lp)!.capital}`); }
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
finish("seat-end");
