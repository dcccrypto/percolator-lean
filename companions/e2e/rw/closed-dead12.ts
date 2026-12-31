/**
 * docs/closed-dex.md, "When the last position on a side was closed broke". As closed-dead.ts, but a stranger closes the broke seat with Core Op 12 itself and
 * not through Op 22, and once two seats hold the winning side.
 */
// @ts-ignore
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
// @ts-ignore
import { TOKEN } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
for (const [t, winners, how, other] of [["op 12, one winner", 1, "op12", false], ["op 22, one winner", 1, "op22", false], ["op 12, two winners", 2, "op12", false], ["op 12, one winner, another long holds 1 contract", 1, "op12", true]] as const) {
  const W: any = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), m = p.l.market.publicKey; W.donate(24, m, 1_000n * U); W.beforeLock(p.rcfg);
  const seat = (buys: boolean, qty: bigint): Seat => { const s = W.sit(p, 5_000n * U), r = W.fast(s, { buys, qty }, { px: 100n * U }); if (!r.ok) throw new Error(`open ${r.code}`); return s; };
  const small = other ? seat(true, U) : null;
  const shorts = Array.from({ length: winners }, () => seat(false, (20n * U) / BigInt(winners))), long = seat(true, 20n * U), fresh: Seat = W.sit(p, 5_000n * U);
  const took = W.takeOut(long, W.money(long.pfl) - 410n * U); if (!took.ok) throw new Error(`take out ${took.code}`);
  for (let i = 0; i < 60 && W.markOf(p) > 77n * U; i++) W.step(p, 70n * U, 12);
  W.wait(2); W.all(p.src.key, W.markOf(p));
  const said: string[] = [], v = () => core.parseMarket(W.data(m)), say = (what: string, r: any) => said.push(`${what} ${r.ok ? "works" : `refused ${r.code}`}`);
  const open = (buys: boolean) => W.fast(fresh, { buys, qty: U }, { px: W.markOf(p) }), dest = W.token(p.l.creator.publicKey, 0n);
  const lp = () => W.send(rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: p.l.creator.publicKey, destTok: dest, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: m, amount: 100n * U }), [p.l.creator]);
  const sync = (s: Seat) => W.send(rc.syncRec(W.rc, { cfg: p.rcfg, takerPortfolio: s.pfl, market: m }));
  const clear = (s: Seat) => W.send([W.refreshOf(s.pfl), core.clearDeadLeg(W.core, { market: m, portfolio: s.pfl })]);
  say(how, how === "op12" ? W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: long.pfl, markets: [m] })) : W.under(p, [long]));
  said.push(`market ${v().status === 0 ? "active" : "over"}`);
  if (other) { say("new long", open(true)); say("pool owner takes out", lp()); console.log(`second-dead, ${t}: ${said.join("; ")}`); continue; }
  say("new long", open(true));
  say("op 13 for winner 1", clear(shorts[0]));
  say("new long after it", open(true));
  if (winners === 2) { say("op 13 for winner 2", clear(shorts[1])); say("new long after it", open(true)); }
  say("pool owner takes out before op 6", lp());
  for (const [i, s] of shorts.entries()) say(`op 6 for winner ${i + 1}`, sync(s));
  if (winners === 1) {
    // the new long of above keeps a record open: close it again, so that only the broke seat's record can be in the way
    say("fresh seat closes", W.fast(fresh, { buys: false, qty: MAX, ro: true }, { px: W.markOf(p) }));
    say("pool owner takes out after op 13 and op 6 for the winner", lp());
    say("op 6 for the BROKE seat", sync(long));
    say("pool owner takes out after that", lp());
  }
  console.log(`second-dead, ${t}: ${said.join("; ")}; conserved ${W.conserved()}`);
}
