import { test } from "node:test";
import assert from "node:assert/strict";
import { checkFreshness, holdSlots } from "../monitor/checks/freshness.mjs";
import { checkState } from "../monitor/checks/state.mjs";
import { makeCtx } from "../monitor/ctx.mjs";
import { healthyStack, manifestFor, marketBytes, relayBytes, pythBytes, key, CORE, RELAYP, GUARDIAN } from "./helpers.mjs";

const mkctx = (rpc, cfg = manifestFor(), opts = {}) => makeCtx({ rpc, cfg, state: {}, opts });
const codes = (rs) => rs.map((r) => `${r.severity}:${r.code}:${r.subject}`);
const setAge = (rpc, ids, which, age, extra = {}) => rpc.set(ids[which], marketBytes({ id: which === "M1" ? 1n : 2n, lastOracleSlot: rpc.slot - BigInt(age), maxStaleness: 600n, insurance: which === "M1" ? 20n : 10n, realizedPool: 4n, rewardAccrued: 3n, buffer: 5n, oiLong: 100n, oiShort: 100n, ...extra }), CORE);

test("holdSlots mirrors feedrelay.ts holdSlots (maxStaleness 600 -> 300, 1500 -> 1200)", () => {
  assert.equal(holdSlots(600n), 300n); assert.equal(holdSlots(1500n), 1200n); assert.equal(holdSlots(8n), 4n);
});

test("fresh markets -> PRICE_OK only", async () => {
  const { rpc } = healthyStack();
  const rs = await checkFreshness(mkctx(rpc));
  assert.deepEqual(rs.map((r) => r.code), ["PRICE_OK"]); assert.equal(rs[0].data.fresh, 2);
});

test("non-relay market: WARN at 50%, CRIT at 90%, CRIT past maxStaleness", async () => {
  const { rpc, ids } = healthyStack();
  setAge(rpc, ids, "M2", 299); assert.ok(!codes(await checkFreshness(mkctx(rpc))).some((c) => c.includes("M2") || c.includes("market-2")));
  setAge(rpc, ids, "M2", 300); assert.ok(codes(await checkFreshness(mkctx(rpc))).includes("WARN:PRICE_AGE_WARN:dex/market-2"));
  setAge(rpc, ids, "M2", 540); assert.ok(codes(await checkFreshness(mkctx(rpc))).includes("CRIT:PRICE_AGE_CRIT:dex/market-2"));
  setAge(rpc, ids, "M2", 601); assert.ok(codes(await checkFreshness(mkctx(rpc))).includes("CRIT:PRICE_STALE_PAST_MAX:dex/market-2"));
});

test("relay market: a healthy heartbeat age (50% at maxStaleness 600) does NOT warn; beyond horizon it does", async () => {
  const { rpc, ids } = healthyStack();
  setAge(rpc, ids, "M1", 320); // 53% but inside holdSlots(300)+30
  assert.ok(!codes(await checkFreshness(mkctx(rpc))).some((c) => c.includes("market-1:") || c.endsWith("market-1")));
  setAge(rpc, ids, "M1", 335);
  assert.ok(codes(await checkFreshness(mkctx(rpc))).includes("WARN:PRICE_AGE_WARN:dex/market-1"));
});

test("only ACTIVE markets are age-checked", async () => {
  const { rpc, ids } = healthyStack();
  setAge(rpc, ids, "M2", 1900, { status: 1 });
  assert.deepEqual((await checkFreshness(mkctx(rpc))).map((r) => r.code), ["PRICE_OK"]);
});

test("relay source: WARN at 50% / CRIT at 90% / CRIT past maxSourceAge / CRIT missing / CRIT unverified", async () => {
  const { rpc, ids } = healthyStack();
  const at = async (age, o = {}) => { rpc.set(ids.SRC, pythBytes({ publishTime: rpc.ts - BigInt(age), postedSlot: rpc.slot - 5n, ...o }), "PythRecv"); return codes(await checkFreshness(mkctx(rpc))); };
  assert.ok(!(await at(29)).some((c) => c.includes("RELAY_SOURCE")));
  assert.ok((await at(30)).some((c) => c.startsWith("WARN:RELAY_SOURCE_AGE_WARN")));
  assert.ok((await at(54)).some((c) => c.startsWith("CRIT:RELAY_SOURCE_AGE_CRIT")));
  assert.ok((await at(61)).some((c) => c.startsWith("CRIT:RELAY_SOURCE_STALE")));
  assert.ok((await at(1, { verLevel: 0 })).some((c) => c.startsWith("CRIT:RELAY_SOURCE_INVALID")));
  rpc.del(ids.SRC); assert.ok(codes(await checkFreshness(mkctx(rpc))).some((c) => c.startsWith("CRIT:RELAY_SOURCE_MISSING")));
});

test("many relays on one dead source are reported once", async () => {
  const { rpc, ids } = healthyStack();
  rpc.set(key("relay-cfg-2"), relayBytes({ market: ids.M2, source: ids.SRC }), RELAYP);
  rpc.set(ids.SRC, pythBytes({ publishTime: rpc.ts - 500n, postedSlot: rpc.slot - 5n }), "PythRecv");
  const rs = (await checkFreshness(mkctx(rpc))).filter((r) => r.code === "RELAY_SOURCE_STALE");
  assert.equal(rs.length, 1); assert.match(rs[0].reason, /2 relays share/);
});

test("manifest Pyth feed: OK / WARN / CRIT / owner / missing", async () => {
  const { rpc } = healthyStack(); const f = key("pyth-feed");
  const cfg = manifestFor({ pythFeeds: { SOL: { pda: f, owner: "PythRecv", feedId: "00" } } });
  const at = async (age) => { rpc.set(f, pythBytes({ publishTime: rpc.ts - BigInt(age), postedSlot: rpc.slot - 1n }), "PythRecv"); return (await checkFreshness(mkctx(rpc, cfg))).find((r) => r.subject === "pyth-SOL"); };
  assert.equal((await at(10)).code, "PYTH_OK"); assert.equal((await at(120)).code, "PYTH_STALE_WARN"); assert.equal((await at(300)).code, "PYTH_STALE_CRIT");
  rpc.set(f, pythBytes({ publishTime: rpc.ts, postedSlot: rpc.slot }), "Imposter"); assert.equal((await checkFreshness(mkctx(rpc, cfg))).find((r) => r.subject === "pyth-SOL").code, "PYTH_OWNER");
  rpc.del(f); assert.equal((await checkFreshness(mkctx(rpc, cfg))).find((r) => r.subject === "pyth-SOL").code, "PYTH_MISSING");
});

// ---------------------------------------------------------------- state
test("halted relay: CRIT unless acknowledged (then WARN); un-halted -> nothing", async () => {
  const { rpc, ids } = healthyStack();
  assert.ok(!(await checkState(mkctx(rpc))).some((r) => r.code.startsWith("RELAY_HALTED")));
  rpc.set(ids.RELAY, relayBytes({ market: ids.M1, source: ids.SRC, halt: 1 }), RELAYP);
  const r = (await checkState(mkctx(rpc))).find((x) => x.code === "RELAY_HALTED");
  assert.ok(r); assert.equal(r.severity, "CRIT"); assert.equal(r.data.guardian, GUARDIAN);
  const a = (await checkState(mkctx(rpc, manifestFor(), { ackHalted: [ids.RELAY] }))).find((x) => x.code === "RELAY_HALTED_ACKED");
  assert.equal(a.severity, "WARN");
  const b = (await checkState(mkctx(rpc, manifestFor({ monitor: { expectedHalted: [ids.M1] } })))).find((x) => x.code === "RELAY_HALTED_ACKED");
  assert.ok(b);
});

test("wind-down and reduce-only visibility; resolved is only counted", async () => {
  const { rpc, ids } = healthyStack();
  setAge(rpc, ids, "M1", 100, { status: 1 }); setAge(rpc, ids, "M2", 700);
  const rs = await checkState(mkctx(rpc));
  assert.ok(rs.some((r) => r.code === "STATE_WINDDOWN" && r.severity === "WARN"));
  assert.ok(rs.some((r) => r.code === "STATE_REDUCE_ONLY" && r.severity === "WARN"));
  setAge(rpc, ids, "M1", 100, { status: 2 }); setAge(rpc, ids, "M2", 10);
  const r2 = await checkState(mkctx(rpc));
  assert.deepEqual(r2.map((r) => r.code), ["STATE_OI", "STATE_SUMMARY"]); assert.equal(r2[1].data.resolved, 1);
});

test("PYTH_POSTED_FUTURE: a posting 2-4 slots ahead of the Clock slot read is node skew (no alert); more than pythFutureSlots ahead warns", async () => {
  const { rpc } = healthyStack(); const f = key("pyth-feed-future");
  const cfg = manifestFor({ pythFeeds: { BTC: { pda: f, owner: "PythRecv", feedId: "00" } } });
  const at = async (ahead) => { rpc.set(f, pythBytes({ publishTime: rpc.ts - 5n, postedSlot: rpc.slot + BigInt(ahead) }), "PythRecv"); return (await checkFreshness(mkctx(rpc, cfg))).filter((r) => r.subject === "pyth-BTC").map((r) => r.code); };
  assert.ok(!(await at(0)).includes("PYTH_POSTED_FUTURE")); assert.ok(!(await at(4)).includes("PYTH_POSTED_FUTURE")); assert.ok(!(await at(25)).includes("PYTH_POSTED_FUTURE"));
  assert.ok((await at(26)).includes("PYTH_POSTED_FUTURE")); assert.ok((await at(5000)).includes("PYTH_POSTED_FUTURE"));
});

test("a NEW market (first seen on a warm state) that is already stale is WARN PRICE_NEW_MARKET_UNSERVED for the grace window, then the normal CRIT; a cold state gives no grace", async () => {
  const { rpc, ids } = healthyStack();
  const state = {};
  const run = async () => codes(await checkFreshness(makeCtx({ rpc, cfg: manifestFor(), state, opts: {} })));
  await run(); // warm the state: both markets known and fresh
  // forget when the markets were first seen: the next pass sees them as new on a warm state
  for (const k of Object.keys(state.freshness.born)) delete state.freshness.born[k];
  setAge(rpc, ids, "M2", 700);
  const first = await run();
  assert.ok(first.includes("WARN:PRICE_NEW_MARKET_UNSERVED:dex/market-2"), first.join());
  assert.ok(!first.some((c) => c.includes("CRIT:PRICE_STALE_PAST_MAX:dex/market-2")));
  rpc.slot += 751n; setAge(rpc, ids, "M2", 700);
  const later = await run();
  assert.ok(later.includes("CRIT:PRICE_STALE_PAST_MAX:dex/market-2"), later.join());
  // cold state: no grace
  const cold = codes(await checkFreshness(makeCtx({ rpc, cfg: manifestFor(), state: {}, opts: {} })));
  assert.ok(cold.includes("CRIT:PRICE_STALE_PAST_MAX:dex/market-2"), cold.join());
});

test("a relay market that is NOT in the keeper's served file is PAUSED: one WARN PRICE_PAUSED_UNSERVED, no CRIT; served markets are judged as before; unreadable file = no pause logic", async () => {
  const fs = await import("node:fs"), os = await import("node:os"), path = await import("node:path");
  const { rpc, ids } = healthyStack(); const dir = fs.mkdtempSync(path.join(os.tmpdir(), "served-"));
  // M1 is the relay market in healthyStack: make it stale, then serve / not serve it
  setAge(rpc, ids, "M1", 700);
  const run = async (servedFile) => codes(await checkFreshness(makeCtx({ rpc, cfg: manifestFor(), state: {}, opts: servedFile ? { servedFile } : {} })));
  const base = await run();
  const relayStale = base.find((c) => c.includes("PRICE_STALE_PAST_MAX") && c.includes("market-1"));
  assert.ok(relayStale, base.join());
  const f = path.join(dir, "relay.json");
  fs.writeFileSync(f, JSON.stringify({ program: "x", markets: [{ market: "SomeOtherMarket1111111111111111111111111111111" }] }));
  const paused = await run(f);
  assert.ok(!paused.some((c) => c.startsWith("CRIT:") && c.includes("market-1")), paused.join());
  assert.ok(paused.some((c) => c.includes("WARN:PRICE_PAUSED_UNSERVED")), paused.join());
  fs.writeFileSync(f, JSON.stringify({ markets: [{ market: ids.M1 }] }));
  assert.ok((await run(f)).includes(relayStale), "served: judged as before");
  fs.writeFileSync(f, "not json"); assert.ok((await run(f)).includes(relayStale), "unreadable file: judged as before");
});

test("a NON-relay market listed in the paused file is PAUSED too: no CRIT, no STATE_REDUCE_ONLY, one WARN PRICE_PAUSED_UNSERVED; unlisted stale markets still CRIT + REDUCE_ONLY; unreadable file = judged", async () => {
  const fs = await import("node:fs"), os = await import("node:os"), path = await import("node:path");
  const { rpc, ids } = healthyStack(); const dir = fs.mkdtempSync(path.join(os.tmpdir(), "paused-"));
  setAge(rpc, ids, "M2", 700); // M2 is the non-relay market in healthyStack
  const f = path.join(dir, "paused.txt"), run = async (pausedFile) => ({ fr: codes(await checkFreshness(mkctx(rpc, manifestFor(), pausedFile ? { pausedFile } : {}))), st: codes(await checkState(mkctx(rpc, manifestFor(), pausedFile ? { pausedFile } : {}))) });
  const base = await run();
  assert.ok(base.fr.includes("CRIT:PRICE_STALE_PAST_MAX:dex/market-2"), base.fr.join());
  assert.ok(base.st.includes("WARN:STATE_REDUCE_ONLY:dex/market-2"), base.st.join());
  fs.writeFileSync(f, `# paused by choice\n${ids.M2}\n`);
  const p = await run(f);
  assert.ok(!p.fr.some((c) => c.startsWith("CRIT:") && c.includes("market-2")), p.fr.join());
  assert.ok(p.fr.some((c) => c.includes("WARN:PRICE_PAUSED_UNSERVED")), p.fr.join());
  assert.ok(!p.st.some((c) => c.includes("STATE_REDUCE_ONLY") && c.includes("market-2")), p.st.join());
  fs.writeFileSync(f, JSON.stringify([ids.M2])); assert.ok(!(await run(f)).fr.some((c) => c.startsWith("CRIT:") && c.includes("market-2")), "JSON array form");
  fs.writeFileSync(f, `${ids.M1}\n`); assert.ok((await run(f)).fr.includes("CRIT:PRICE_STALE_PAST_MAX:dex/market-2"), "other market listed: M2 judged");
  assert.ok((await run(path.join(dir, "missing"))).st.includes("WARN:STATE_REDUCE_ONLY:dex/market-2"), "unreadable file: judged");
});

test("PYTH_POSTED_FUTURE is judged against the slot the feed was READ at when the Clock (read once at the start of a long pass) is older: a posting made during the pass is not future; a real future posting still warns", async () => {
  const { rpc } = healthyStack(); const f = key("pyth-feed-longpass");
  const cfg = manifestFor({ pythFeeds: { BTC: { pda: f, owner: "PythRecv", feedId: "00" } } });
  const run = async (ahead) => { const ctx = mkctx(rpc, cfg); await ctx.clock(); rpc.tick(1500n); rpc.set(f, pythBytes({ publishTime: rpc.ts - 5n, postedSlot: rpc.slot + BigInt(ahead) }), "PythRecv"); return (await checkFreshness(ctx)).filter((r) => r.subject === "pyth-BTC").map((r) => r.code); };
  assert.ok(!(await run(0)).includes("PYTH_POSTED_FUTURE"), "posted at the read slot, 1500 slots after the Clock: not future");
  assert.ok(!(await run(25)).includes("PYTH_POSTED_FUTURE"));
  assert.ok((await run(26)).includes("PYTH_POSTED_FUTURE"), "more than tolerance ahead of the READ slot still warns");
});
