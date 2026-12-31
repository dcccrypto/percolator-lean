/** Round 2, Risk seat: the liquidation fee has a limit now (F2). Has the PRICE at which op 22 closes a seat that is under a HIGH maintenance margin one?
 *  A short of $990 with $1,008, the same trader, the same prices, in a market of 20/10 and in one of 100/97 (both pass InitRelay and InitRisk). */
// @ts-ignore a directory chosen by run.sh
import { check, finish } from "@litesvm/world.js";
import { Case, U, rc, usd, type Seat } from "./empty-kit.js";
const worth = (c: Case, k: any) => { const f = c.F(k)!; return f.capital + f.totalLockedMm + f.legs.reduce((x: bigint, l: any) => x + l.posPnl, 0n); };
const settle = (c: Case) => { const W = c.W; for (let i = 0; i < 3; i++) for (const k of [...[...c.seats.values()].map((s) => s.pfl), c.p.lp]) if (W.held(k).length) W.send(W.refreshOf(k)); };
const size = (c: Case, s: Seat) => c.W.size(c.p, s) as bigint;
const LIQ = BigInt(process.env.LIQ ?? "50");
const run = (im: bigint, mm: bigint, jump: bigint, ended = false) => {
  const t = 1_000_000n / im, lam = 100_000_000n / (im + 10n);
  const c = new Case({ pool: 10_000n * U, stakes: [100n * U], terms: { imBps: im, mmBps: mm, liqFeeBps: LIQ, tradeFeeBps: 10n }, dials: { lLaunch: t, lev: [t, t, t], lambdaBps: lam < 9_000n ? lam : 9_000n } }), W = c.W;
  const s = c.sit("s", 1_020n * U), o = W.fast(s, { buys: false, qty: 9_900_000n }, { px: W.markOf(c.p) }); settle(c);
  const was = worth(c, s.pfl), pool = worth(c, c.p.lp), to = (1_027n * U) / 10n;
  for (let i = 0; i < 60 && W.markOf(c.p) !== to; i++) W.step(c.p, to, 6); // +2.7 %, and the mark is there
  if (ended) { W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); for (let i = 0; i < 3; i++) W.step(c.p, to, 6); }
  settle(c); const before = worth(c, s.pfl), m = W.markOf(c.p) as bigint;
  // one agreed price of the pushers, `jump` % above; nobody cranks. Then the pushers are back at the old price
  W.wait(2); W.all(c.p.src.key, (m * (100n + jump)) / 100n); const r = W.under(c.p, [s]); settle(c); const now = worth(c, s.pfl), flat = size(c, s) === 0n;
  W.wait(2); W.step(c.p, m, 6);
  console.log(`NUM ${im}/${mm} liq ${LIQ} jump +${jump} %${ended ? " after the end" : ""}: opened ${o.code ?? "ok"}; equity ${usd(was)}, at mark ${usd(m)} ${usd(before)}; op 22 ${r.ok ? "ok" : r.code}, closed ${flat}; keeps ${usd(now)} (${usd(now - before)}), pool ${usd(worth(c, c.p.lp) - pool)}; mark after ${usd(W.markOf(c.p))}, conserved ${W.conserved()}`);
  return { before, now, flat, m };
};
for (const [im, mm] of [[2000n, 1000n], [10000n, 1000n], [5000n, 4500n], [10000n, 9700n]] as bigint[][]) for (const j of [0n, 20n, 50n, 90n]) {
  try {
    const r = run(im, mm, j), lost = r.before - r.now, pos = (99n * r.m) / 10n;
    check(`GAP.${im}/${mm}.+${j}: being closed costs at most 2 % of the position`, lost <= (pos * 200n) / 10_000n + 10n, `lost ${usd(lost)} = ${Number((lost * 10_000n) / pos) / 100} % of the position`);
  } catch (e: any) { check(`GAP.${im}/${mm}.+${j}.runs`, false, String(e?.message ?? e).slice(0, 200)); }
}
if (process.env.ENDED !== "0") for (const j of [0n, 50n]) for (const [im, mm] of [[10000n, 9700n], [2000n, 1000n]] as bigint[][]) try { run(im, mm, j, true); } catch (e: any) { console.log("ended", String(e.message).slice(0, 200)); }
finish("r2-gap");
