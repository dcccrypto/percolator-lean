/** A token falls below the least price that a mark can follow, and comes back: with a position in its market, and with none. */
// @ts-ignore a directory chosen by run.sh
import { UserWorld } from "@litesvm/userworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";

const P0 = 10_000n, LOW = 20n, STATUS = ["ACTIVE", "WINDDOWN", "RESOLVED"];
for (const open of [true, false]) {
  const W: any = new UserWorld(), f = W.newFeed(20_000n * U); W.all(f, P0); const u = W.userMarket(f, 50_000n * U), a = W.owner(20_000n * U); W.wait(5); W.all(f, P0); W.crankUser(u);
  if (open) { const o = W.open(u, a, false, 1_000n * U); check("a-short-is-open", o.ok, `${o.code}`); }
  let last: any; const go = (slots: number, price: bigint) => { for (let i = 0; i < slots; i += 15) { W.wait(15); W.all(f, price); last = W.crankUser(u); } return `mark ${W.mark(u)}, the feed's own price ${W.feedOf(f).limPrice}, last crank ${last.ok ? "taken" : `refused ${last.code}`}`; };
  const who = open ? "with a position" : "with none", low = go(10_500, LOW), m1 = W.mark(u); console.log(`${who}, the token at ${LOW}: ${low}`);
  const back = go(10_500, P0), m2 = W.mark(u); console.log(`${who}, the token at ${P0} again for 10500 slots: ${back}`);
  const age = W.slot - W.of(W.mkt(u), "lastOracleSlot"), end = W.send(core.startWindDown(W.core, { market: W.mkt(u) }));
  console.log(`${who}: the mark is ${age} slots old, maxStaleness ${W.of(W.mkt(u), "maxStaleness")}; anybody starts the wind-down: ${end.ok ? "taken" : `refused ${end.code}`}, the market is ${STATUS[core.parseMarket(W.data(W.mkt(u))).status]}`);
  if (open) { check("with-a-position-it-stops-at-111", m1 === 111n && m2 === 111n, `${m1} ${m2}`); check("and-anybody-can-end-it", end.ok, `${end.code}`); } else { check("with-none-it-follows", m1 < 30n, `${m1}`); check("and-comes-back", m2 > 1_000n && !end.ok, `${m2}`); }
}
finish("low-mark");
