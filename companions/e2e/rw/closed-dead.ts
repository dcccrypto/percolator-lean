/**
 * docs/closed-dex.md, "When the last position on a side was closed broke". Two seats hold the two sides, the long goes broke (Core Op 12), so the short's
 * units are worth no contract. What still works then, and after Ops 13 and 6? First with a third seat that holds one more long, then without it.
 */
// @ts-ignore
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
// @ts-ignore
import { TOKEN } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
for (const other of [true, false]) {
  const W: any = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), m = p.l.market.publicKey; W.donate(24, m, 1_000n * U); W.beforeLock(p.rcfg);
  const seat = (buys: boolean, qty: bigint): Seat => { const s = W.sit(p, 5_000n * U), r = W.fast(s, { buys, qty }, { px: 100n * U }); if (!r.ok) throw new Error(`open ${r.code}`); return s; };
  const small = other ? seat(true, U) : null, short = seat(false, 20n * U), long = seat(true, 20n * U), fresh: Seat = W.sit(p, 5_000n * U);
  const took = W.takeOut(long, W.money(long.pfl) - 410n * U); if (!took.ok) throw new Error(`take out ${took.code}`);
  for (let i = 0; i < 60 && W.markOf(p) > 77n * U; i++) W.step(p, 70n * U, 12);
  W.wait(2); W.all(p.src.key, W.markOf(p));
  const t = other ? "another long is there" : "it was the last long", said: string[] = [], v = () => core.parseMarket(W.data(m)), say = (what: string, r: any) => said.push(`${what} ${r.ok ? "works" : `refused ${r.code}`}`);
  const open = (buys: boolean) => W.fast(fresh, { buys, qty: U }, { px: W.markOf(p) }), leave = (s: Seat) => W.takeOut(s, 100n * U), dest = W.token(p.l.creator.publicKey, 0n);
  const lp = () => W.send(rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: p.l.creator.publicKey, destTok: dest, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: m, amount: 100n * U }), [p.l.creator]);
  say("op 22", W.under(p, [long])); said.push(`short side: ${v().oiShort} contracts, ${v().rawBasisShort} units`, v().status === 0 ? "active" : "over");
  say("the pool's owner takes money out", lp()); say("a new short", open(false)); say("a new long", open(true)); say("the short's owner takes money out", leave(short));
  if (small) say("the other long closes", W.fast(small, { buys: false, qty: MAX, ro: true }, { px: W.markOf(p) }));
  else { say("op 13 by a stranger", W.send([W.refreshOf(short.pfl), core.clearDeadLeg(W.core, { market: m, portfolio: short.pfl })])); say("op 6 by a stranger", W.send(rc.syncRec(W.rc, { cfg: p.rcfg, takerPortfolio: short.pfl, market: m }))); say("then the pool's owner takes money out", lp()); say("a new long", open(true)); }
  console.log(`closed-dead, ${t}: ${said.join("; ")}; conserved ${W.conserved()}`);
}
