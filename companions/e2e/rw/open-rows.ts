/** Op 14 `FastFill` and the source of the market's price: an opening asks `FeedRelay.pushState` (a public feed: the parser of the relay's `Crank`) with the relay's own age, as `Crank` and ops 16, 22 and 23 do.
 *  A covered close asks nothing. Rows with [NEW] fail on the controller of before (b2caba49). A price that rests is posted again all the time, so a quiet market stays open as long as its mark may rest (REST: 8,900 of 9,000 slots). */
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";

const P = 100n * U, GATE = 1034, LIFE = 9_000n;
const said = (r: any) => (r?.ok ? "landed" : `refused with ${r?.code}`);
const yes = (id: string, r: any) => check(id, !!r?.ok, `${said(r)}${r?.ok ? "" : "\n" + (r?.logs ?? []).slice(-5).join("\n")}`);
const no = (id: string, r: any, code = GATE) => check(id, !!r && !r.ok && r.code === code, `${said(r)} (want ${code})`);
/** a user's market with the longest life that a mark may have, a pool of $10,000, a long and a short in it */
function user() {
  const W: any = new OrderWorld(), p: GPool = W.user(10_000n * U, { maxStaleness: LIFE }, { lLaunch: 500n, lev: [500n, 500n, 500n] }, P); for (let i = 0; i < 3; i++) W.step(p, P, 12);
  const long: Seat = W.sit(p, 2_000n * U), short: Seat = W.sit(p, 2_000n * U), s: Seat = W.sit(p, 2_000n * U);
  yes("user.long", W.fast(long, { buys: true, qty: 5n * U }, { px: P })); yes("user.short", W.fast(short, { buys: false, qty: 5n * U }, { px: P })); W.wait(1); W.all(p.src.key, P);
  const buy = (o: any = {}) => W.fast(s, { buys: true, qty: U, ...o }, { px: P }), out = (x: Seat = long) => W.fast(x, { buys: x === short, qty: U, ro: true }, { px: P }), age = () => W.slot - W.of(p.l.market.publicKey, "lastOracleSlot");
  return { W, p, long, short, s, buy, out, age };
}
const part = (name: string, f: () => void) => { const t = Date.now(); try { f(); } catch (e: any) { check(`${name}.runs-to-the-end`, false, String(e?.message ?? e).slice(0, 400)); } console.log(`TIME ${name} ${((Date.now() - t) / 1000).toFixed(1)} s`); };

// the price rests: the robots post it every 35 slots (8 s), nobody renews the mark
part("REST", () => {
  const { W, p, s, buy, out, age } = user();
  for (const most of [1_000n, 4_400n, 7_875n, 8_900n]) {
    while (age() < most) { W.wait(35); W.all(p.src.key, P); }
    const a = age(); yes(`REST.${most}.opens`, buy()); yes(`REST.${most}.closes`, out()); check(`REST.${most}.the-mark-is-that-old`, a >= most && a < LIFE + 1n, `${a} slots`); W.all(p.src.key, P);
  }
  { const o = buy({ qty: U / 2n }), c = W.fast(s, { buys: false, qty: U / 2n, ro: true }, { px: P }); console.log(`NUM units: opening ${o.cu}, close ${c.cu}`); }
  check("REST.four-are-open", W.size(p, s) === 4n * U, `${W.size(p, s)}`);
});

// nobody posts
for (const [n, open] of [[60, 1], [149, 1], [150, 1], [151, 0], [1_000, 0], [8_900, 0]] as const) part(`AGE.${n}`, () => {
  const { W, p, short, buy, out } = user(), slot = W.slot + BigInt(n); W.clock(slot, W.ts + 60n < W.ts + BigInt(n) ? W.ts + 60n : W.ts + BigInt(n)); // slots alone
  if (open) yes(`AGE.${n}.opens`, buy()); else no(`AGE.${n}.opens-not [NEW]`, buy());
  yes(`AGE.${n}.a-long-closes`, out()); yes(`AGE.${n}.a-short-closes`, out(short));
  W.wait(1); W.all(p.src.key, P); yes(`AGE.${n}.after-the-next-post`, buy());
});
// the chain stands still: seconds go by, no slots
for (const [n, open] of [[150, 1], [151, 0]] as const) part(`SECONDS.${n}`, () => {
  const { W, buy, out } = user(); W.clock(W.slot + 1n, W.ts + BigInt(n));
  if (open) yes(`SECONDS.${n}.opens`, buy()); else no(`SECONDS.${n}.opens-not [NEW]`, buy());
  yes(`SECONDS.${n}.closes`, out());
});
// one robot of three goes on: that is no agreement
part("ONE", () => { const { W, p, buy, out } = user(); for (let i = 0; i < 6; i++) { W.wait(30); W.posts(p.src.key, [P, null, null]); } no("ONE.opens-not [NEW]", buy()); yes("ONE.closes", out()); W.wait(1); W.posts(p.src.key, [P, P, null]); yes("ONE.two-are-enough", buy()); });
// an order that turns the position opens; one that makes it smaller does not, also without the reduce-only mark
part("TURN", () => {
  const { W, p, long } = user(); W.wait(160); no("TURN.turns-not [NEW]", W.fast(long, { buys: false, qty: 10n * U }, { px: P })); yes("TURN.a-part-closes", W.fast(long, { buys: false, qty: 2n * U }, { px: P }));
  no("TURN.adds-not [NEW]", W.fast(long, { buys: true, qty: U }, { px: P })); yes("TURN.all-of-it-closes", W.fast(long, { buys: false, qty: 3n * U }, { px: P })); check("TURN.flat [NEW]", W.size(p, long) === 0n, `${W.size(p, long)}`);
});
// a close that the seat's record does not cover is held to the rules of an opening, as before; so it waits for the next post
part("BARE", () => { const { W, p, long, out } = user(); W.setRec(p, long.pfl, 0n); W.wait(160); no("BARE.waits [NEW]", out()); W.wait(1); W.all(p.src.key, P); yes("BARE.closes-after-the-next-post", out()); });
// the robots are not sure of it (over 2 %)
part("CONF", () => { const { W, p, buy, out } = user(); W.patch(p.src.key, (b: Buffer) => b.writeBigUInt64LE((P * 201n) / 10_000n, 16)); no("CONF.opens-not [NEW]", buy()); yes("CONF.closes", out()); W.patch(p.src.key, (b: Buffer) => b.writeBigUInt64LE((P * 200n) / 10_000n, 16)); yes("CONF.just-sure-enough", buy()); });
// `Crank` and an opening say the same of each state of the feed
part("SAME", () => {
  for (const [n, conf] of [[1, 0], [150, 0], [151, 0], [1, 200], [1, 201]] as const) {
    const { W, p, buy } = user(); W.clock(W.slot + BigInt(n), W.ts + 1n); W.patch(p.src.key, (b: Buffer) => b.writeBigUInt64LE((P * BigInt(conf)) / 10_000n, 16));
    const c = W.send(W.priceIxs(p.l)), o = buy(); const good = n <= 150 && conf <= 200; check(`SAME.${n}-${conf}${good ? "" : " [NEW]"}`, good ? c.ok && o.ok : !c.ok && [300, 965].includes(c.code) && !o.ok && o.code === GATE, `Crank ${said(c)}, opening ${said(o)}`);
  }
});
// a market on a public feed
part("PYTH", () => {
  const mk = () => { const W: any = new OrderWorld(), p: GPool = W.pyth(20_000n * U, {}, {}, P); for (let i = 0; i < 3; i++) W.step(p, P, 5); const c = W.sit(p, 2_000n * U), s = W.sit(p, 2_000n * U); yes("PYTH.before", W.fast(c, { buys: true, qty: 5n * U }, { px: P })); const most = W.data(p.l.oracleCfg.publicKey).readBigUInt64LE(200) as bigint, made = W.data(p.src.key).readBigInt64LE(93) as bigint; return { W, p, c, s, most, made }; };
  for (const over of [0n, 1n]) {
    const { W, p, c, s, most, made } = mk(); W.clock(W.slot + 10n, made + most + over); const r = W.fast(s, { buys: true, qty: U }, { px: P });
    if (over) no("PYTH.old.opens-not [NEW]", r); else yes("PYTH.at-its-age.opens", r);
    yes(`PYTH.${over}.closes`, W.fast(c, { buys: false, qty: U, ro: true }, { px: P })); W.step(p, P, 2); yes(`PYTH.${over}.after-the-next-post`, W.fast(s, { buys: true, qty: U }, { px: P }));
  }
  { const { W, p, c, s } = mk(), bps = W.data(p.l.oracleCfg.publicKey).readBigUInt64LE(208) as bigint, raw = W.data(p.src.key).readBigInt64LE(73) as bigint; console.log(`NUM pyth conf limit ${bps}`);
    W.patch(p.src.key, (b: Buffer) => b.writeBigUInt64LE((raw * 3_000n) / 10_000n, 81)); no("PYTH.unsure.opens-not [NEW]", W.fast(s, { buys: true, qty: U }, { px: P })); yes("PYTH.unsure.closes", W.fast(c, { buys: false, qty: U, ro: true }, { px: P })); }
});
finish("open-rows");
