/** Round 2, Risk seat: after the end the source keeps away from the mark. Who is closed, when, at what cost, and does the pool empty once it is calm? */
// @ts-ignore a directory chosen by run.sh
import { check, finish } from "@litesvm/world.js";
import { Case, U, rc, usd } from "./empty-kit.js";
const abs = (x: bigint) => (x < 0n ? -x : x);
const worth = (c: Case, k: any) => { const f = c.F(k)!; return f.capital + f.totalLockedMm + f.legs.reduce((x: bigint, l: any) => x + l.posPnl, 0n); };
const settle = (c: Case) => { const W = c.W; for (let i = 0; i < 3; i++) for (const k of [...[...c.seats.values()].map((s) => s.pfl), c.p.lp]) if (W.held(k).length) W.send(W.refreshOf(k)); };
for (const [name, wave] of [["swings of 8 % around", [104n, 96n]], ["swings of 30 % around", [115n, 85n]], ["runs away 3 % ahead", []]] as [string, bigint[]][]) {
  const c = new Case({ pool: 10_000n * U, stakes: [300n * U], terms: { tradeFeeBps: 10n } }), W = c.W;
  c.sit("long", 900n * U, 9n * U); c.sit("short", 900n * U, -6n * U); c.sit("own", 900n * U, 4n * U);
  W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); W.step(c.p, W.markOf(c.p), 2); settle(c);
  let closed = 0, tries = 0, worst = 0n, first = -1, ownOut = "not tried";
  for (let i = 0; i < 300 && c.M().status === 0; i++) {
    const m = W.markOf(c.p) as bigint, src = wave.length ? wave[Math.floor(i / 10) % 2] * U : (m * 103n) / 100n; W.wait(12); W.all(c.p.src.key, src); if (i % 3 === 0) W.send(W.priceIxs(c.p.l));
    if (i === 5) { const o = c.seats.get("own")!, r = W.fast(o, { buys: false, qty: abs(W.size(c.p, o)), ro: true }, { px: src }); ownOut = r.ok ? "closed" : `${r.code}`; settle(c); }
    settle(c); for (const n of ["long", "short"]) { const s = c.seats.get(n)!, q = W.size(c.p, s) as bigint; if (q === 0n) continue; const was = worth(c, s.pfl), mk = W.markOf(c.p) as bigint; tries++; W.under(c.p, [s]); settle(c); if (W.size(c.p, s) === 0n) { closed++; if (first < 0) first = i; const lost = ((was - worth(c, s.pfl)) * 10_000n * U) / (abs(q) * mk); if (lost > worst) worst = lost; } }
    if (closed === 2) break;
  }
  const late = closed; for (let i = 0; i < 80 && c.M().status === 0; i++) W.step(c.p, W.markOf(c.p), 12); settle(c); W.under(c.p, [...c.seats.values()]); settle(c); c.distribute(); let o = c.lpOut(); if (o?.ok && c.F(c.p.lp)!.capital > 0n) o = c.lpOut();
  const out = [...c.seats.values()].every((s) => { const f = c.F(s.pfl)!; return f.capital === 0n || W.takeOut(s, f.capital).ok; });
  check(`FAR.${name}`, c.M().status === 0 && worst <= 105n && !!o?.ok && c.F(c.p.lp)!.capital === 0n && out && W.conserved(), `op 22 closed ${late} of 2 in ${tries} tries while it moved, the first at look ${first}, at most ${Number(worst) / 100} % off the mark; the owner's own close in the middle: ${ownOut}; after the calm op 5 ${o?.code ?? "ok"}, left ${c.F(c.p.lp)!.capital}, the creator has ${usd(W.balance(c.lpTok))}, mark ${usd(W.markOf(c.p))}, status ${c.M().status}`);
}
finish("r2-far");
