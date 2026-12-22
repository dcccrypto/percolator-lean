import { test } from "node:test";
import assert from "node:assert/strict";
import { checkConservation } from "../monitor/checks/conservation.mjs";
import { makeCtx } from "../monitor/ctx.mjs";
import { healthyStack, manifestFor, dexBytes, tokenBytes, marketBytes, portfolioBytes, key, CORE, DEX, VAULT, MINT, TOKEN_PROGRAM } from "./helpers.mjs";

const run = async (rpc, state = {}, opts = {}) => {
  const cfg = manifestFor(); const ctx = makeCtx({ rpc, cfg, state, opts: { retrySleepMs: 0, deepEvery: 1, ...opts } });
  return checkConservation(ctx);
};
const codes = (rs) => rs.map((r) => `${r.severity}:${r.code}`);

test("healthy: C+I+R+F+B == V == SPL and all sums match -> CONS_OK", async () => {
  const { rpc, ids } = healthyStack();
  const rs = await run(rpc);
  assert.deepEqual(codes(rs), ["OK:CONS_OK"]);
  assert.equal(rs[0].data.V, ids.V); assert.equal(rs[0].data.portfolios, 3);
});

test("CRIT CONS_SUM when C+I+R+F+B != V (dex-internal, no retry needed)", async () => {
  const { rpc, ids } = healthyStack();
  rpc.set(DEX, dexBytes({ C: ids.C, I: ids.I, R: ids.R, F: ids.F, B: ids.B, V: ids.V + 1n }), CORE);
  rpc.set(VAULT, tokenBytes({ amount: ids.V + 1n }), TOKEN_PROGRAM);
  const rs = await run(rpc);
  const r = rs.find((x) => x.code === "CONS_SUM");
  assert.ok(r, codes(rs).join()); assert.equal(r.severity, "CRIT"); assert.equal(r.data.delta, -1n); assert.match(r.reason, /slot 2000/);
});

test("CRIT CONS_VAULT_SHORT when SPL < V (insolvent vault)", async () => {
  const { rpc, ids } = healthyStack();
  rpc.set(VAULT, tokenBytes({ amount: ids.V - 10n }), TOKEN_PROGRAM);
  const rs = await run(rpc);
  const r = rs.find((x) => x.code === "CONS_VAULT_SHORT");
  assert.ok(r); assert.equal(r.severity, "CRIT"); assert.equal(r.data.delta, -10n);
});

test("SPL > V is a donation, not a violation: OK at first, WARN when the surplus grows, CRIT when it shrinks", async () => {
  const { rpc, ids } = healthyStack({ surplus: 5n });
  const state = {};
  assert.deepEqual(codes(await run(rpc, state)), ["OK:CONS_OK"]);
  rpc.set(VAULT, tokenBytes({ amount: ids.V + 9n }), TOKEN_PROGRAM);
  const g = await run(rpc, state);
  assert.ok(codes(g).includes("WARN:CONS_SURPLUS_GREW"), codes(g).join());
  rpc.set(VAULT, tokenBytes({ amount: ids.V + 2n }), TOKEN_PROGRAM);
  const d = await run(rpc, state);
  assert.ok(codes(d).includes("CRIT:CONS_SURPLUS_DECREASED"), codes(d).join());
});

test("CRIT CONS_MARKET_SUM when a market bucket does not add up to the Dex total (persistent across retries)", async () => {
  const { rpc, ids } = healthyStack();
  rpc.set(ids.M1, marketBytes({ id: 1n, lastOracleSlot: rpc.slot - 50n, insurance: 21n, realizedPool: 4n, rewardAccrued: 3n, buffer: 5n, oiLong: 100n, oiShort: 100n }), CORE);
  const rs = await run(rpc);
  const r = rs.find((x) => x.code === "CONS_MARKET_SUM" && x.data.bucket === "I");
  assert.ok(r); assert.equal(r.severity, "CRIT"); assert.equal(r.data.delta, 1n);
});

test("a transient cross-account mismatch (state moving between reads) is re-read and not reported", async () => {
  const { rpc, ids } = healthyStack();
  const good = rpc.accts.get(ids.M1).data;
  rpc.set(ids.M1, marketBytes({ id: 1n, lastOracleSlot: rpc.slot - 50n, insurance: 21n, realizedPool: 4n, rewardAccrued: 3n, buffer: 5n, oiLong: 100n, oiShort: 100n }), CORE);
  const orig = rpc.getProgramAccounts.bind(rpc); let n = 0;
  rpc.getProgramAccounts = async (...a) => { if (++n === 2) rpc.set(ids.M1, good, CORE); return orig(...a); }; // heals before the confirm read
  const rs = await run(rpc);
  assert.deepEqual(codes(rs), ["OK:CONS_OK"]);
});

test("CRIT CONS_CAPITAL_SUM when portfolios do not add up to C (deep tier)", async () => {
  const { rpc } = healthyStack();
  rpc.set(key("pf1"), portfolioBytes({ capital: 299n }), CORE);
  const rs = await run(rpc);
  const r = rs.find((x) => x.code === "CONS_CAPITAL_SUM"); assert.ok(r); assert.equal(r.data.delta, -1n);
});

test("deep tier is skipped on non-deep passes (cheap tier only) and says so", async () => {
  const { rpc } = healthyStack();
  const state = {};
  const first = await run(rpc, state, { deepEvery: 3 }); assert.equal(first[0].data.deep, true);
  const second = await run(rpc, state, { deepEvery: 3 }); assert.equal(second[0].data.deep, false); assert.match(second[0].reason, /portfolio sum skipped/);
});

test("CRIT on OI imbalance, front-counter break and portfolio leg-sum mismatch", async () => {
  const { rpc, ids } = healthyStack();
  rpc.set(ids.M1, marketBytes({ id: 1n, lastOracleSlot: rpc.slot - 50n, insurance: 20n, realizedPool: 4n, rewardAccrued: 3n, buffer: 5n, oiLong: 100n, oiShort: 90n, rawBasisShort: 100n, insFronted: 5n, cumFronted: 1n }), CORE);
  const bad = portfolioBytes({ capital: 700n, locked: 100n, legs: [{ mm: 10, im: 20, locked: 100 }] }); bad.writeBigUInt64LE(11n, 96); // totalMm != leg sum
  rpc.set(key("pf0"), bad, CORE);
  const c = codes(await run(rpc));
  for (const w of ["CRIT:CONS_OI_IMBALANCE", "CRIT:CONS_FRONT_COUNTER", "CRIT:CONS_PORTFOLIO_LEGS"]) assert.ok(c.includes(w), `${w} in ${c.join()}`);
});

test("WindDown market may have one-sided OI", async () => {
  const { rpc, ids } = healthyStack();
  rpc.set(ids.M1, marketBytes({ id: 1n, status: 1, lastOracleSlot: rpc.slot - 50n, insurance: 20n, realizedPool: 4n, rewardAccrued: 3n, buffer: 5n, oiLong: 100n, oiShort: 40n, rawBasisShort: 100n }), CORE);
  assert.deepEqual(codes(await run(rpc)), ["OK:CONS_OK"]);
});

test("CRIT on missing vault, wrong mint, frozen vault, wrong owner, missing dex", async () => {
  let s = healthyStack(); s.rpc.del(VAULT);
  assert.ok(codes(await run(s.rpc)).includes("CRIT:CONS_VAULT_MISSING"));
  s = healthyStack(); s.rpc.set(VAULT, tokenBytes({ amount: s.ids.V, mint: key("other") }), TOKEN_PROGRAM);
  assert.ok(codes(await run(s.rpc)).includes("CRIT:CONS_VAULT_MINT"));
  s = healthyStack(); s.rpc.set(VAULT, tokenBytes({ amount: s.ids.V, state: 2 }), TOKEN_PROGRAM);
  assert.ok(codes(await run(s.rpc)).includes("CRIT:CONS_VAULT_STATE"));
  s = healthyStack(); s.rpc.set(DEX, dexBytes({ C: s.ids.C, I: s.ids.I, R: s.ids.R, F: s.ids.F, B: s.ids.B }), key("not-core"));
  assert.ok(codes(await run(s.rpc)).includes("CRIT:CONS_DEX_OWNER"));
  s = healthyStack(); s.rpc.del(DEX);
  assert.ok(codes(await run(s.rpc)).includes("CRIT:CONS_DEX_MISSING"));
});

test("an RPC failure is CRIT CONS_READ_ERROR, never silently OK", async () => {
  const { rpc } = healthyStack(); const orig = rpc.getMultiple.bind(rpc);
  rpc.getMultiple = async () => { throw new Error("boom"); };
  const rs = await run(rpc); assert.deepEqual(codes(rs), ["CRIT:CONS_READ_ERROR"]); void orig;
});
void MINT;

test("CONS_NOT_CONFIRMED: no COMPLETE (portfolio-sum) pass for 15 min is a WARN, 60 min a CRIT, by its own code; a deep pass resets it; skip passes (deepEvery) do not", async () => {
  const { rpc } = healthyStack(); const state = {}, T0 = 1_000_000_000_000, min = 60_000;
  const at = (m, o = {}) => run(rpc, state, { now: T0 + m * min, ...o }).then(codes);
  assert.ok(!(await at(0)).some((c) => c.includes("CONS_NOT_CONFIRMED")), "first deep pass: confirmed");
  assert.ok(!(await at(14, { deepEvery: 5 })).some((c) => c.includes("CONS_NOT_CONFIRMED")), "14 min: inside the limit"); // pass 2 of deepEvery 5 = skip pass
  assert.ok((await at(16, { deepEvery: 5 })).includes("WARN:CONS_NOT_CONFIRMED"), "16 min since the last complete pass, skip passes only");
  assert.ok((await at(61, { deepEvery: 5 })).includes("CRIT:CONS_NOT_CONFIRMED"), "61 min");
  assert.ok(!(await at(62)).some((c) => c.includes("CONS_NOT_CONFIRMED")), "a deep pass confirms again");
});
