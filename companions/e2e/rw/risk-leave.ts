/** Leaving a RiskController market the way `buildExit` and `exitWithSplitFallback` do it, when the record covers a part of the position, the price is old, the node lags, or another market is dead. */
import { World, U, check, lands, report } from "./world.js";
import { go, section, state, core } from "./risk-kit.js";
import { buildExit, buildFullExit, worthOf } from "../../client/risk-exit.js";
import { exitWithSplitFallback } from "../../client/risk-exit-fallback.js";

const ctx = (p: any, u: any) => ({ ...p, holderPortfolio: u.pfl, holderOwner: u.key });
const byHand = (w: World, m: any, u: any) => [core.startWindDown(w.core, { market: m.key }), w.refreshIx(u.pfl), core.clearDeadLeg(w.core, { market: m.key, portfolio: u.pfl })];
const str = (x: unknown) => JSON.stringify(x, (_, v) => (typeof v === "bigint" ? String(v) : v));

/** alice holds `own` contracts from the pool and `other` from a trader */
function mixed(own: bigint, other: bigint, o: Parameters<World["pool"]>[2] = {}, lpMoney = 100_000n * U) {
  const w = new World(), m = w.market({ maxStaleness: 100n }), p = w.pool(m, lpMoney, o), alice = w.user(20_000n * U), carl = w.user(20_000n * U);
  if (own) { const r = go(w, p, m, alice, true, own); if (!r.ok) throw new Error(`open ${r.code} ${r.err}`); }
  if (other) { const r = w.p2p(m, alice, carl, other); if (!r.ok) throw new Error(`p2p ${r.code} ${r.err}`); }
  return { w, m, p, alice, carl };
}

// the price is old, alice's position is P2P, and the LP is short enough because of others
await section("R1", async () => {
  for (const [who, own, other] of [["control (all from the pool)", 10n * U, 0n], ["all P2P", 0n, 10n * U], ["half P2P", 5n * U, 5n * U]] as const) {
    const { w, m, p, alice } = mixed(own, other), dave = w.user(20_000n * U);
    w.must([]);
    const d = go(w, p, m, dave, true, 20n * U);
    if (!d.ok) throw new Error(`dave ${d.code}`);
    w.wait(200n);
    const e = await buildFullExit(w.conn, ctx(p, alice)), r = w.dry(e.ixs, [alice.kp], alice.kp);
    lands(`R1 ${who}: the SDK's exit on an old price (${e.steps.map((s) => s.op).join("+")})`, r);
    lands(`R1 control ${who}: the wind-down way by hand`, w.dry(byHand(w, m, alice), [alice.kp], alice.kp));
  }
});

// a full close of a position that is partly not in the record: is it taken, what does it cost, and what would the covered part alone cost?
await section("R2", async () => {
  for (const [name, own, other, crowd] of [["control (all from the pool)", 100n * U, 0n, 0n], ["1 contract of 101 is P2P", 100n * U, 1n * U, 0n], ["the same, others are long in the pool too", 100n * U, 1n * U, 50n * U]] as const) {
    const make = () => {
      const x = mixed(own, other, { spreadBps: 50n }), { w, m, p } = x;
      if (crowd) { const dave = w.user(20_000n * U), r = go(w, p, m, dave, true, crowd); if (!r.ok) throw new Error(`crowd ${r.code}`); }
      w.wait(2n); w.tick(m); return x;
    };
    const A = make(), full = A.w.send((await buildFullExit(A.w.conn, ctx(A.p, A.alice))).ixs, [A.alice.kp], A.alice.kp), start = 20_000n * U, one = full.ok ? start - A.w.eq(A.alice.pfl) : null;
    const B = make(), part = B.w.send((await buildExit(B.w.conn, ctx(B.p, B.alice), own)).ixs, [B.alice.kp], B.alice.kp), b1 = B.w.eq(B.alice.pfl), rest = await buildFullExit(B.w.conn, ctx(B.p, B.alice)), r2 = rest.ixs.length ? B.w.send(rest.ixs, [B.alice.kp], B.alice.kp) : null;
    const two = start - B.w.eq(B.alice.pfl);
    const said = `one order: ${one === null ? `refused ${full.code}` : `landed, ${Number(one) / 1e6} USD since the start`}; the covered part alone: ${part.ok ? "landed" : `refused ${part.code}`}, ${Number(start - b1) / 1e6} USD; then the rest: ${r2 ? (r2.ok ? "landed" : `refused ${r2.code}`) : "nothing"}, ${Number(two) / 1e6} USD, ${B.w.units(B.alice.pfl, B.m)} left`;
    check(`R2 ${name}: the covered part leaves for free`, full.ok && (one! <= two + 2n || B.w.units(B.alice.pfl, B.m) !== 0n && one! <= two + U), said);
  }
});

// the pool's gate refuses the part that no record covers; the covered part could still go for free
await section("R3", async () => {
  const { w, m, p, alice } = mixed(5n * U, 0n, {}, 6_000n * U), carl = w.user(100_000n * U);
  w.wait(1n);
  const q = w.p2p(m, alice, carl, 100n * U);
  if (!q.ok) throw new Error(`p2p ${q.code}`);
  w.wait(2n); w.tick(m);
  const s = state(w, p, m), full = w.dry((await buildFullExit(w.conn, ctx(p, alice))).ixs, [alice.kp], alice.kp);
  console.log(`R3 N ${s.N} W ${s.W}; a full close is ${full.ok ? "taken" : `refused ${full.code}`}`);
  lands("R3 control: the covered 5 contracts go", w.dry((await buildExit(w.conn, ctx(p, alice), 5n * U)).ixs, [alice.kp], alice.kp));
  const out = await exitWithSplitFallback({
    build: (n) => buildExit(w.conn, ctx(p, alice), n), send: async (ixs) => { const r = w.send(ixs, [alice.kp], alice.kp); return { landed: r.ok, code: r.code }; },
    legQty: async () => w.leg(alice.pfl, m)?.rawBasis ?? 0n, worthQty: async () => worthOf(w.M(m), w.leg(alice.pfl, m)),
  });
  check("R3 the helper gets the free part out before it gives up", out.remaining <= 100n * U, str(out));
});

// a node that is one transaction behind
await section("R4", async () => {
  for (const behind of [false, true]) {
    const { w, m, p, alice } = mixed(10n * U, 0n);
    let old = w.data(alice.pfl), lag = 0;
    const get = async (k: any) => { const a: any = await (w.conn as any).getAccountInfo(k); return behind && a && lag > 0 && k.equals(alice.pfl) ? (lag--, { ...a, data: old }) : a; };
    const slow = { getAccountInfo: get, getMultipleAccountsInfo: async (ks: any[]) => { const out: any[] = []; for (const k of ks) out.push(await get(k)); return out; } } as any;
    const out = await exitWithSplitFallback({
      pause: async () => {}, build: (n) => buildExit(slow, ctx(p, alice), n),
      send: async (ixs) => { const r0 = w.data(alice.pfl), r = w.send(ixs, [alice.kp], alice.kp); if (r.ok) { old = r0; lag = 4; } return { landed: r.ok, code: r.code }; },
      legQty: async () => { const a: any = await slow.getAccountInfo(alice.pfl); return core.parsePortfolio(a.data).legs.find((l) => l.side !== 0)?.rawBasis ?? 0n; },
    });
    check(`R4 ${behind ? "a node that is behind by the closing transaction" : "control (node up to date)"}: the exit is told as done`, w.units(alice.pfl, m) === 0n && out.stop === "flat", `position ${w.units(alice.pfl, m)}, told ${str(out)}`);
  }
});

// alice also holds a position in a market whose price is old; the market she leaves has a new price
await section("R6", async () => {
  for (const [who, own, other] of [["control (all from the pool)", 10n * U, 0n], ["not from the pool", 0n, 10n * U]] as const) {
    const { w, m, p, alice, carl } = mixed(own, other), dead = w.market({ maxStaleness: 50n }), dave = w.user(20_000n * U);
    w.tick(m); go(w, p, m, dave, true, 20n * U);
    const q = w.p2p(dead, alice, carl, U); if (!q.ok) throw new Error(`p2p dead ${q.code} ${q.err}`);
    w.wait(60n); w.tick(m);
    const e = await buildFullExit(w.conn, ctx(p, alice)).catch(async (x: Error) => {   // it says which market is in the way, and takes it out if asked to
      check(`R6 ${who}: the refusal names the dead market`, own === 0n && x.message.includes(dead.key.toBase58()), x.message); return buildFullExit(w.conn, { ...ctx(p, alice), windDownOthers: true });
    });
    lands(`R6 ${who}: exit of the market with a new price, with a position in a dead market`, w.dry(e.ixs, [alice.kp], alice.kp));
    lands(`R6 control ${who}: the same after StartWindDown of the dead one`, w.dry([...(e.steps.some((z) => z.op === "windDown") ? [] : [core.startWindDown(w.core, { market: dead.key })]), ...e.ixs], [alice.kp], alice.kp));
  }
});
report();
