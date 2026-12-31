/** A token falls below the least price that a mark can follow, and comes back: with a position in its market, with none, and with one
    that is opened while the mark is down there. */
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

// The cases beside these two, one market each.
const market = () => {
  const W: any = new UserWorld(), f = W.newFeed(20_000n * U); W.all(f, P0); const u = W.userMarket(f, 50_000n * U), a = W.owner(20_000n * U); W.wait(5); W.all(f, P0); W.crankUser(u);
  let last: any; const go = (slots: number, price: bigint) => { for (let i = 0; i < slots; i += 15) { W.wait(15); W.all(f, price); last = W.crankUser(u); } return { mark: W.mark(u) as bigint, crank: last.ok ? "taken" : `${last.code}` }; };
  const windDown = () => { const r = W.send(core.startWindDown(W.core, { market: W.mkt(u) })); return r.ok ? "taken" : `${r.code}`; };
  return { W, u, a, go, windDown };
};
// The mark has stopped at 111 and the token is back. Past maxStaleness, before anybody starts the wind-down, the holder can still close, and the mark is free again.
// (15 slots after the close the feed's own limited price is still on its way up, and an empty market takes it in one step.)
for (const [side, buys] of [["short", false], ["long", true]] as [string, boolean][]) {
  const { W, u, a, go, windDown } = market(); check(`late-${side}:is-open`, W.open(u, a, buys, 1_000n * U).ok); go(10_500, LOW); const back = go(10_500, P0), age = W.slot - W.of(W.mkt(u), "lastOracleSlot");
  check(`late-${side}:stale-at-111`, back.mark === 111n && back.crank === "104" && age > W.of(W.mkt(u), "maxStaleness"), `${back.mark} ${back.crank} ${age}`);
  const c = W.close(u, a); check(`late-${side}:the-holder-closes-at-111`, c.ok && W.oi(u) === 0n && W.mark(u) === 111n, `${c.code} ${W.oi(u)} ${W.mark(u)}`);
  const after = go(15, P0), feed = W.feedOf(u.feed).limPrice, end = windDown(); check(`late-${side}:the-next-crank-takes-the-feed's-price`, after.mark > 9_000n && after.mark === feed && after.crank === "taken" && end === "105", `${after.mark} ${feed} ${after.crank} ${end}`);
}
// The token falls while the market is empty, then somebody opens. Below 111 that position holds the mark and the cranks go on, so nothing gets stale.
// At 111 the crank is refused as above. At 112 there is a step again.
for (const [at, buys] of [[50n, false], [100n, true], [111n, true], [112n, true]] as [bigint, boolean][]) {
  const { W, u, a, go, windDown } = market(); const down = go(12_000, at), o = W.open(u, a, buys, 5_000n * U);
  check(`at-${at}:the-mark-is-there-and-the-pool-opens`, down.mark === at && o.ok, `${down.mark} ${o.code}`);
  const back = go(10_500, P0), end = windDown(); console.log(`opened at mark ${at}, the token at ${P0} again: mark ${back.mark}, last crank ${back.crank}, wind-down ${end}`);
  if (at === 111n) { check("at-111:stuck-and-anybody-can-end-it", back.mark === 111n && back.crank === "104" && end === "taken", `${back.mark} ${back.crank} ${end}`); continue; }
  if (at > 111n) { check("at-112:the-mark-comes-back-with-the-position-open", back.mark === P0 && W.oi(u) > 0n, `${back.mark}`); continue; }
  check(`at-${at}:the-mark-stays-and-the-market-does-not-get-stale`, back.mark === at && back.crank === "taken" && end === "105", `${back.mark} ${back.crank} ${end}`);
  const c = W.close(u, a), after = go(15, P0); check(`at-${at}:closed-the-mark-comes-back`, c.ok && after.mark === P0, `${c.code} ${after.mark}`);
}
// The floor of an empty market: a token at 1 unit, and back.
{
  const { go } = market(), low = go(15_000, 1n), back = go(30_000, P0);
  check("floor:an-empty-market-follows-to-10-and-back", low.mark === 10n && back.mark === P0, `${low.mark} ${back.mark}`);
}
finish("low-mark");
