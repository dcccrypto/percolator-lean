// The checks for coreRules "rewrite-v1": green on a healthy stack, and every check turns red on a broken input.
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { CHECKS, checksFor } from "../monitor/check.mjs";
import { REWRITE_CHECKS } from "../monitor/rewrite/index.mjs";
import { normalizeManifest } from "../monitor/config.mjs";
import { K_ZERO, SIDE, STATUS, PORTFOLIO_HEADER_SIZE, LEG_SIZE } from "../monitor/rewrite/vendor/constants.mjs";
import { key } from "./helpers.mjs";
import { rewriteWorld, pass, healthFile, marketBytes, P, DEX, VAULT, CORE, MINT, GUARDIAN, elfOf, installProgram, portfolioBytes } from "./rewrite-world.mjs";

const has = (r, code) => assert.ok(r.codes.includes(code), `expected ${code}, got ${JSON.stringify(r.codes)}`);
const hasNot = (r, code) => assert.ok(!r.rep.results.some((x) => x.code === code), `did not expect ${code}`);
const green = (r) => assert.deepEqual(r.codes, []);
const file = (text) => { const f = path.join(fs.mkdtempSync(path.join(os.tmpdir(), "mon-rwf-")), "f.json"); fs.writeFileSync(f, text); return f; };
/** let time pass with prices kept up: the pusher posts and the keeper cranks every market */
const elapse = (w, slots) => { w.rpc.tick(BigInt(slots)); w.ids.markets.forEach((_, i) => w.put.market(i, { lastOracleSlot: w.rpc.slot - 50n })); w.put.pyth(5); };
/** the price of market 1 moved against the long (and for the short) by `loss` quote atoms per position, not yet settled */
const move = (w, loss) => w.put.market(0, { kLong: K_ZERO - loss * 10_000n, kShort: K_ZERO + loss * 10_000n });

test("coreRules picks the check set; unknown or incomplete manifests are refused", () => {
  const w = rewriteWorld();
  assert.equal(checksFor(w.cfg), REWRITE_CHECKS);
  assert.equal(checksFor({ coreRules: null }), CHECKS);
  assert.equal(checksFor({ coreRules: "portfolio-v1" }), CHECKS);
  const m = { schema: "percolator-lean-stack/1", coreRules: "rewrite-v2", programs: { percolator: { id: CORE } }, dex: DEX };
  assert.throws(() => normalizeManifest(m), /unsupported manifest coreRules/);
  assert.throws(() => normalizeManifest({ ...m, coreRules: "rewrite-v1", programs: {} }), /programs.percolator/);
  assert.throws(() => normalizeManifest({ ...m, coreRules: "rewrite-v1", dex: undefined }), /no dex/);
});

test("healthy stack: every check runs and nothing is flagged, pass after pass", async () => {
  const w = rewriteWorld(), state = {};
  for (let i = 0; i < 3; i++) {
    const r = await pass(w, { state });
    green(r);
    for (const c of ["conservation", "freshness", "state", "integrity", "keeper"]) assert.ok(r.rep.ran.includes(c), `${c} ran`);
    assert.equal(r.of("CONS_OK")[0].data.owed, w.owed());
    elapse(w, 150);
  }
});

test("a pass makes the same number of requests with 3 markets and with 50", async () => {
  const count = async (n) => { const w = rewriteWorld({ n }), state = {}; green(await pass(w, { state })); elapse(w, 150); w.rpc.log.length = 0; green(await pass(w, { state })); return w.rpc.log.length; };
  assert.equal(await count(3), await count(50));
});

test("a gateway that keeps program scans for a while cannot leave a check unevaluated: every scan asks for a slot no older than the Core read", async () => {
  const w = rewriteWorld(), gpa = w.rpc.getProgramAccounts.bind(w.rpc), asked = [];
  // like rpc-gateway: an answer kept by its parameters; without minContextSlot the parameters repeat, so the answer can be old
  w.rpc.getProgramAccounts = async (pid, o) => { asked.push(o?.minContextSlot); const r = await gpa(pid, o); return o?.minContextSlot === undefined ? { ...r, slot: w.rpc.slot - 80n } : r; };
  const r = await pass(w);
  green(r);
  assert.equal(asked.length, 3);
  assert.ok(asked.every((s) => s === w.rpc.slot));
});

// ------------------------------------------------------------------ conservation
test("conservation RED: one unit missing from the vault", async () => {
  const w = rewriteWorld(), state = {};
  green(await pass(w, { state }));
  w.put.vault(w.owed() - 1n);
  const r = await pass(w, { state });
  has(r, "CRIT:CONS_VAULT_SHORT");
  assert.equal(r.of("CONS_VAULT_SHORT")[0].data.delta, -1n);
  hasNot(r, "CONS_OK");
});

test("conservation RED: every one of the six recorded sums is counted (one unit more in any of them is a shortfall)", async () => {
  const books = {
    capital: (w) => w.put.portfolio(w.ids.trader, { capital: P.capital + 1n }),
    locked: (w) => w.put.portfolio(w.ids.trader, { legs: [{ side: SIDE.LONG, marketId: 1n, market: w.ids.markets[0].market, rawBasis: P.size, cachedMm: P.mm + 1n, cachedIm: P.im, lockedMm: P.mm + 1n }] }),
    pool: (w) => w.put.market(1, { realizedPool: w.ids.money.pool + 1n }),
    insurance: (w) => w.put.market(1, { insurance: w.ids.money.insurance + 1n }),
    buffer: (w) => w.put.market(2, { buffer: w.ids.money.buffer + 1n }),
    fees: (w) => w.put.market(2, { rewardAccrued: w.ids.money.fees + 1n }),
  };
  for (const [name, change] of Object.entries(books)) {
    const w = rewriteWorld(); change(w);
    const r = await pass(w, { names: ["conservation"] });
    assert.deepEqual(r.codes, ["CRIT:CONS_VAULT_SHORT"], name);
    assert.equal(r.bad[0].data.delta, -1n, name);
  }
});

test("conservation: unpaid gains and lent insurance are records, not money owed", async () => {
  const w = rewriteWorld();
  w.put.market(0, { totalPosPnl: 9_000n, insFronted: 400n });
  const r = await pass(w, { names: ["conservation"] });
  green(r);
  assert.deepEqual([r.of("CONS_OK")[0].data.unpaid, r.of("CONS_OK")[0].data.lent], [9_000n, 400n]);
});

test("conservation: a surplus is a WARN; losing it again is CRIT, latched until acknowledged", async () => {
  const w = rewriteWorld(), state = {}, names = ["conservation"];
  green(await pass(w, { state, names }));
  w.put.vault(w.owed() + 5n);
  has(await pass(w, { state, names }), "WARN:CONS_SURPLUS_GREW");
  has(await pass(w, { state, names }), "WARN:CONS_SURPLUS_GREW");
  green(await pass(w, { state, names }));
  w.put.vault(w.owed() + 4n);
  has(await pass(w, { state, names }), "CRIT:CONS_SURPLUS_DECREASED");
  has(await pass(w, { state, names }), "CRIT:CONS_SURPLUS_DECREASED");
  has(await pass(w, { state, names, opts: { ackSurplus: [`${DEX}:3`] } }), "CRIT:CONS_SURPLUS_DECREASED"); // an ack of another value does nothing
  has(await pass(w, { state, names, opts: { ackSurplus: [`${DEX}:4`] } }), "WARN:CONS_SURPLUS_ACKED");
  green(await pass(w, { state, names }));
});

test("conservation RED: wrong, frozen or missing vault; missing Dex", async () => {
  const cases = [
    ["CRIT:CONS_VAULT_MINT", (w) => w.put.vault(w.owed(), { mint: key("other-mint") })],
    ["CRIT:CONS_VAULT_STATE", (w) => w.put.vault(w.owed(), { state: 2 })],
    ["CRIT:CONS_VAULT_IDENTITY", (w) => w.put.vault(w.owed(), { owner: key("somebody") })],
    ["CRIT:CONS_VAULT_MISSING", (w) => w.rpc.del(VAULT)],
    ["CRIT:CONS_DEX_MISSING", (w) => w.rpc.del(DEX)],
  ];
  for (const [code, breakIt] of cases) {
    const w = rewriteWorld(); breakIt(w);
    const r = await pass(w, { names: ["conservation"] });
    has(r, code); hasNot(r, "CONS_OK");
  }
});

test("conservation RED: sums over positions and market limits that Core always keeps", async () => {
  const leg = (w, over) => ({ side: SIDE.LONG, marketId: 1n, market: w.ids.markets[0].market, rawBasis: P.size, cachedMm: P.mm, cachedIm: P.im, lockedMm: P.mm, ...over });
  const cases = [
    ["CRIT:CONS_OI_IMBALANCE", (w) => w.put.market(0, { oiLong: P.size - 1n })],
    ["CRIT:CONS_OI_OVER_BASIS", (w) => w.put.market(0, { rawBasisLong: P.size - 1n })],
    ["CRIT:CONS_MARKET_PARTS", (w) => w.put.market(0, { activeLegs: 1n })],
    ["CRIT:CONS_MARKET_PARTS", (w) => w.put.portfolio(w.ids.trader, { legs: [leg(w, { posPnl: 1n })] })],
    ["CRIT:CONS_LEG_MARKET", (w) => w.put.portfolio(w.ids.trader, { legs: [leg(w, { market: key("no-market") })] })],
    ["CRIT:CONS_LEG_MARKET", (w) => w.put.portfolio(w.ids.trader, { legs: [leg(w, { marketId: 2n })] })],
    ["CRIT:CONS_PORTFOLIO_LEGS", (w) => w.put.portfolio(w.ids.trader, { totals: { totalMm: P.mm + 1n } })],
    ["CRIT:CONS_PORTFOLIO_LEGS", (w) => { const b = portfolioBytes({ capital: P.capital, legs: [leg(w)] }); b[PORTFOLIO_HEADER_SIZE + LEG_SIZE + 90] = 1; w.rpc.set(w.ids.trader, b, CORE); }],
  ];
  for (const [code, breakIt] of cases) {
    const w = rewriteWorld(); breakIt(w);
    const r = await pass(w, { names: ["conservation"] });
    has(r, code); hasNot(r, "CONS_OK");
  }
});

/** a node whose slot advances between the vault read and the program scan, with `between` run there */
function moving(w, between) {
  const gpa = w.rpc.getProgramAccounts.bind(w.rpc);
  let n = 0;
  w.rpc.getProgramAccounts = async (pid, o) => { if (pid === CORE) { w.rpc.tick(1n); between(n++); } return gpa(pid, o); };
}
test("conservation: a deposit between the two reads is not a shortfall", async () => {
  const w = rewriteWorld();
  moving(w, (n) => { if (n === 0) { w.put.portfolio(w.ids.trader, { capital: P.capital + 1_000n }); w.put.vault(w.owed()); } });
  const r = await pass(w, { names: ["conservation"] });
  green(r);
  assert.equal(r.of("CONS_OK")[0].data.vault, w.owed());
});
/** deposits of 1000 land after the first vault read, before every scan and before every second vault read: no two reads ever agree; `hole` is missing all along */
function busy(w, hole) {
  let capital = P.capital;
  const gpa = w.rpc.getProgramAccounts.bind(w.rpc), gm = w.rpc.getMultiple.bind(w.rpc);
  const deposit = () => { capital += 1_000n; w.put.portfolio(w.ids.trader, { capital }); w.put.vault(w.owed() - hole); };
  w.put.vault(w.owed() - hole);
  w.rpc.getProgramAccounts = async (pid, o) => { if (pid === CORE) { w.rpc.tick(1n); deposit(); } return gpa(pid, o); };
  w.rpc.getMultiple = async (keys, o) => { if (keys.length === 1) deposit(); return gm(keys, o); };
}
test("conservation RED: a shortfall larger than what moves is reported while money keeps moving", async () => {
  const w = rewriteWorld(); busy(w, 10_000n);
  const r = await pass(w, { names: ["conservation"] });
  has(r, "CRIT:CONS_VAULT_SHORT"); hasNot(r, "CONS_OK");
});
test("conservation: a smaller difference cannot be told from movement: not compared, nothing cleared, and it escalates", async () => {
  const w = rewriteWorld(), state = {}, names = ["conservation"], t0 = Number(w.rpc.ts) * 1000;
  busy(w, 1n);
  const at = (min) => pass(w, { state, names, opts: { now: t0 + min * 60_000 } });
  let r = await at(0);
  assert.deepEqual(r.codes, ["WARN:CONS_VAULT_MOVING"]); assert.ok(!r.rep.ran.includes("conservation"));
  has(await at(16), "WARN:CONS_NOT_CONFIRMED");
  has(await at(61), "CRIT:CONS_NOT_CONFIRMED");
});

test("conservation: a cut or old answer is never a verdict and never a clear", async () => {
  const w = rewriteWorld(), state = {}, names = ["conservation"];
  green(await pass(w, { state, names }));
  const gpa = w.rpc.getProgramAccounts.bind(w.rpc);
  w.rpc.getProgramAccounts = async (pid, o) => ({ slot: w.rpc.slot, accounts: [] });
  let r = await pass(w, { state, names });
  has(r, "WARN:CONS_STALE_SNAPSHOT"); hasNot(r, "CONS_OK"); assert.ok(!r.rep.ran.includes("conservation"));
  w.rpc.getProgramAccounts = async (pid, o) => ({ ...(await gpa(pid, o)), slot: w.rpc.slot - 100n });
  r = await pass(w, { state, names });
  has(r, "WARN:CONS_STALE_SNAPSHOT"); hasNot(r, "CONS_OK");
});

// ------------------------------------------------------------------ freshness
test("freshness RED: an old price", async () => {
  const w = rewriteWorld();
  w.put.market(0, { lastOracleSlot: w.rpc.slot - 601n });
  const r = await pass(w);
  has(r, "CRIT:PRICE_STALE_PAST_MAX");
  has(r, "WARN:STATE_REDUCE_ONLY");
});
test("freshness: age thresholds, and a market that never had a price", async () => {
  const at = async (over) => { const w = rewriteWorld(); w.put.market(1, over(w)); return pass(w, { names: ["freshness"] }); };
  has(await at((w) => ({ lastOracleSlot: w.rpc.slot - 580n })), "CRIT:PRICE_AGE_CRIT");
  has(await at((w) => ({ lastOracleSlot: w.rpc.slot - 500n })), "WARN:PRICE_AGE_WARN");
  has(await at(() => ({ markPrice: 0n })), "CRIT:PRICE_NEVER_SET");
});
test("freshness RED: an old Pyth price in the source account", async () => {
  const w = rewriteWorld(); w.put.pyth(400);
  const r = await pass(w, { names: ["freshness"] });
  has(r, "CRIT:PYTH_STALE_CRIT"); has(r, "CRIT:RELAY_SOURCE_STALE");
});
test("a market somebody else made and nobody serves is only said while nobody holds anything there, then one WARN, never a CRIT", async () => {
  const w = rewriteWorld(), stranger = key("stranger-market"), put = (oiLong) => w.rpc.set(stranger, marketBytes({ id: 9n, oracleAuth: key("their-oracle"), lastOracleSlot: 1n, markPrice: 0n, oiLong }), CORE);
  put(0n); let r = await pass(w); green(r); assert.equal(r.of("PRICE_UNSERVED_MARKET")[0].severity, "OK");
  put(5n); r = await pass(w, { names: ["freshness"] }); assert.deepEqual(r.codes, ["WARN:PRICE_UNSERVED_MARKET"]);
});
test("a paused market: one WARN instead of a CRIT", async () => {
  const w = rewriteWorld(); w.put.market(1, { lastOracleSlot: w.rpc.slot - 5_000n });
  const r = await pass(w, { opts: { pausedFile: file(JSON.stringify([w.ids.markets[1].market])) } });
  assert.deepEqual(r.codes, ["WARN:PRICE_PAUSED_UNSERVED"]);
});

// ------------------------------------------------------------------ state
test("state RED: a paused (halted) relay; acknowledged it is a WARN", async () => {
  const w = rewriteWorld(); w.put.relay(1, { halt: 1 });
  has(await pass(w), "CRIT:RELAY_HALTED");
  assert.deepEqual((await pass(w, { opts: { ackHalted: [w.ids.markets[1].market] } })).codes, ["WARN:RELAY_HALTED_ACKED"]);
});
test("state RED: a manifest market the keeper would not serve, or that is gone", async () => {
  for (const over of [{ guardian: key("not-us") }, { mode: 0 }, { version: 2 }, { percolator: key("other-core") }]) {
    const w = rewriteWorld(); w.put.relay(0, over);
    has(await pass(w, { names: ["state"] }), "CRIT:STATE_MARKET_NOT_SERVED");
  }
  const w = rewriteWorld(); w.rpc.del(w.ids.markets[0].record);
  has(await pass(w, { names: ["state"] }), "CRIT:STATE_MARKET_NOT_SERVED");
  const n = rewriteWorld(); n.rpc.del(n.ids.markets[0].relay);
  has(await pass(n, { names: ["state"] }), "CRIT:STATE_MARKET_NOT_SERVED");
  const g = rewriteWorld({ manifest: { markets: { GONE: { market: key("gone") } } } });
  has(await pass(g, { names: ["state"] }), "CRIT:STATE_MARKET_MISSING");
});
test("state: wind-down is a WARN", async () => {
  const w = rewriteWorld(); w.put.market(1, { status: STATUS.WINDDOWN });
  has(await pass(w, { names: ["state"] }), "WARN:STATE_WINDDOWN");
});
test("state RED: the maker is paused, broke, gone or not set up", async () => {
  const cases = [
    (w) => w.put.makerCtx({ paused: 1 }),
    (w) => w.put.portfolio(w.ids.maker, { capital: 0n }),
    (w) => w.put.portfolio(w.ids.maker, { matcherCtx: key("other-ctx") }),
    (w) => w.rpc.del(w.ids.maker),
    (w) => w.rpc.del(w.ids.ctx),
  ];
  for (const breakIt of cases) {
    const w = rewriteWorld(); breakIt(w);
    has(await pass(w, { names: ["state"] }), "CRIT:STATE_MAKER_BROKEN");
  }
  const w = rewriteWorld(); w.put.makerCtx({ markets: [2n] });
  has(await pass(w, { names: ["state"] }), "WARN:STATE_MAKER_MARKET");
});

// ------------------------------------------------------------------ integrity
test("integrity RED: one wrong program byte, in each program of the manifest", async () => {
  for (const name of ["percolator", "feed_relay", "launcher", "propamm"]) {
    const w = rewriteWorld(), elf = elfOf(name); elf[7] ^= 1;
    installProgram(w.rpc, w.cfg.programs[name].id, elf);
    const r = await pass(w);
    has(r, "CRIT:INTEG_HASH_MISMATCH");
    assert.equal(r.of("INTEG_HASH_MISMATCH")[0].subject, name);
  }
});

test("state RED: the loss buffer of a market is drained", async () => {
  const w = rewriteWorld(), state = {}, buf = (v, o = {}) => w.put.market(1, { buffer: v, lastOracleSlot: w.rpc.slot - 50n, ...o }), run = async () => (await pass(w, { state, names: ["state"] })).codes;
  buf(200_000_000n); assert.deepEqual(await run(), []);
  elapse(w, 150); buf(190_000_000n); assert.deepEqual(await run(), []);
  elapse(w, 150); buf(160_000_000n); assert.deepEqual(await run(), ["WARN:STATE_BUFFER_FELL"]); // step by step counts, too
  elapse(w, 9_001); buf(160_000_000n); assert.deepEqual(await run(), []); // an hour later
  elapse(w, 150); buf(0n, { oiLong: 5n, oiShort: 5n }); assert.deepEqual(await run(), ["CRIT:STATE_BUFFER_EMPTY"]);
  elapse(w, 9_001); buf(0n, { oiLong: 5n, oiShort: 5n }); assert.deepEqual(await run(), ["CRIT:STATE_BUFFER_EMPTY"]); // as long as it is so
  const small = rewriteWorld(), s2 = {}; await pass(small, { state: s2, names: ["state"] }); small.put.market(1, { buffer: 0n }); assert.deepEqual((await pass(small, { state: s2, names: ["state"] })).codes, []); // 700 atoms and nobody in it
});

// ------------------------------------------------------------------ keeper
test("keeper RED: a dead keeper (its health file stops, is gone, says it is down, or it signs nothing)", async () => {
  const w = rewriteWorld(), now = Number(w.rpc.ts) * 1000;
  const run = (f) => pass(w, { names: ["keeper"], opts: { keeperHealthFiles: [f] } });
  has(await run(healthFile(now, { ageSec: 600 })), "CRIT:KEEPER_FILE_STALE");
  has(await run(path.join(os.tmpdir(), "mon-rw-no-such-health.json")), "CRIT:KEEPER_FILE_MISSING");
  has(await run(healthFile(now, { code: 2, reasons: ["no round worked for 90 s"] })), "CRIT:KEEPER_CODE_DOWN");
  has(await run(healthFile(now, { mode: "dry" })), "CRIT:KEEPER_NOT_LIVE");
  // 25 Dec: 16 of 56 markets stood still behind "degraded"
  has(await run(healthFile(now, { code: 1, reasons: ["16 market(s) are not served: more than 40"], markets: { served: 40, cut: 16 } })), "CRIT:KEEPER_MARKETS_LEFT_OUT");
  green(await run(healthFile(now, { markets: { served: 56, cut: 0 } })));
});
test("keeper RED: a portfolio that owes more than it has stays open", async () => {
  const w = rewriteWorld(), state = {};
  move(w, 30_000_000n);
  let r = await pass(w, { state }); green(r); // just happened: the keeper has a minute
  assert.equal(r.of("KEEPER_POSITIONS_OK")[0].data.newlyOpen, 1);
  elapse(w, 300);
  r = await pass(w, { state }); assert.deepEqual(r.codes, ["WARN:KEEPER_BROKE_OPEN"]);
  elapse(w, 450);
  r = await pass(w, { state }); assert.deepEqual(r.codes, ["CRIT:KEEPER_BROKE_OPEN"]);
  assert.deepEqual(r.of("KEEPER_BROKE_OPEN")[0].data.portfolios, [w.ids.trader]);
  w.put.portfolio(w.ids.trader, { legs: [] }); w.put.market(0, { oiLong: 0n, oiShort: 0n, rawBasisLong: 0n, rawBasisShort: 0n, activeLegs: 0n }); w.put.portfolio(w.ids.maker, { legs: [] }); w.put.vault(w.owed());
  r = await pass(w, { state }); green(r);
  assert.deepEqual(state.keeper.open, {});
});
test("keeper RED: a position below maintenance that nobody takes over", async () => {
  const w = rewriteWorld(), state = {};
  move(w, 22_000_000n);
  green(await pass(w, { state }));
  elapse(w, 750);
  const r = await pass(w, { state });
  assert.deepEqual(r.codes, ["CRIT:KEEPER_TAKEOVER_OPEN"]);
});
test("no keeper health file is said aloud", async () => {
  const w = rewriteWorld();
  has(await pass(w, { opts: { keeperHealthFiles: [] } }), "WARN:KEEPER_NOT_CONFIGURED");
});
