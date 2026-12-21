// Review round 4 (reports/recheck3-monitor.md, head 672abaec): one test per finding. Every test here FAILS on 672abaec and passes after the fix.
//   NEW-3 getProgramAccounts (markets, portfolios) read from a lagging node resolves the market and portfolio conservation alerts
//   NEW-2b RB-8 / RB-4 / README: the guardian key is the launcher relay root registrar, and RetireSource is final
//   LOW-1 no highest slot + open alert   LOW-2 --ack-surplus in a cron line   LOW-3 genesis pin re-checked per pass
//   LOW-4 consistent lag of the whole pass (highest Clock slot kept)   LOW-5 getProgramAccounts answer without a context slot
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { execFile } from "node:child_process";
import { RpcClient } from "../lib/rpc.mjs";
import { runChecks } from "../monitor/check.mjs";
import { AlertRouter, configFromEnv, auditAck } from "../monitor/alerts.mjs";
import { healthyStack, manifestFor, tokenBytes, marketBytes, portfolioBytes, key, CORE, DEX, VAULT, RELAYP, TOKEN_PROGRAM } from "./helpers.mjs";
import { newKeypair, world, serveWorld } from "./haltworld.mjs";

const OPS = new URL("..", import.meta.url).pathname;
const dir = fs.mkdtempSync(path.join(os.tmpdir(), "review4-"));
const MIN = 60_000, T0 = Date.parse("2026-12-21T00:00:00Z");
const G = newKeypair(dir, "guardian");
const OPT = { retrySleepMs: 0, deepEvery: 1 };
const spawnAsync = (cmd, args, env) => new Promise((res) => execFile(cmd, args, { encoding: "utf8", env }, (err, stdout, stderr) => res({ status: err ? (err.code ?? 1) : 0, stdout, stderr })));
const listen = (handler) => new Promise((r) => { const server = http.createServer(handler); server.listen(0, "127.0.0.1", () => r({ server, port: server.address().port, url: `http://127.0.0.1:${server.address().port}` })); });
const recorder = (state = {}) => { const sent = []; const router = new AlertRouter({ sinks: [{ name: "p", role: "primary", send: async (m) => sent.push(`${m.kind}:${m.code}`) }], state, config: configFromEnv({}) }); return { sent, router }; };
const pass = async (rpc, cfg, state, router, i, names = ["conservation"], opts = {}) => {
  const rep = await runChecks({ rpc, cfg, names, state, opts: { ...OPT, ...opts } });
  if (router) await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated });
  return rep;
};
const bind = (t, p) => (typeof t[p] === "function" ? t[p].bind(t) : t[p]);
/** every read is served by `main`, except getProgramAccounts: that comes from `gpa` (a separate backend), its answer optionally rewritten by `mod` */
const gpaFrom = (main, gpa, mod) => new Proxy(main, { get: (t, p) => (p === "getProgramAccounts" ? async (...a) => { const r = await gpa.getProgramAccounts(...a); return mod ? mod(r) : r; } : bind(t, p)) });
const lagged = (A, by = 1500n) => { const B = healthyStack(); B.rpc.slot = A.rpc.slot - by; B.rpc.ts = A.rpc.ts - by * 2n / 5n; return B; }; // a node `by` slots (0.4 s each) behind, healthy as of then
const nonOk = (rep) => rep.results.filter((r) => r.severity !== "OK").map((r) => `${r.severity}:${r.code}:${r.subject}`);

// ================================================================ NEW-3
const INCIDENTS = {
  "V4a: a portfolio's capital is inflated by 1000 (money created in a portfolio, Dex unchanged)": { code: "CONS_CAPITAL_SUM", apply: (rpc) => rpc.set(key("pf0"), portfolioBytes({ capital: 1700n, locked: 100n, legs: [{ mm: 10, im: 20, locked: 100 }] }), CORE) },
  "V4b: market 2 insurance is inflated by 777": { code: "CONS_MARKET_SUM", apply: (rpc, ids) => rpc.set(ids.M2, marketBytes({ id: 2n, lastOracleSlot: rpc.slot - 20n, maxStaleness: 600n, insurance: 787n, realizedPool: 3n, rewardAccrued: 2n, buffer: 3n, oiLong: 50n, oiShort: 50n }), CORE) },
  "V4c: market 2 oiShort 40 against oiLong 50": { code: "CONS_OI_IMBALANCE", apply: (rpc, ids) => rpc.set(ids.M2, marketBytes({ id: 2n, lastOracleSlot: rpc.slot - 20n, maxStaleness: 600n, insurance: 10n, realizedPool: 3n, rewardAccrued: 2n, buffer: 3n, oiLong: 50n, oiShort: 40n }), CORE) },
};
for (const [name, inc] of Object.entries(INCIDENTS)) {
  test(`NEW-3 ${name}: getProgramAccounts from a node 1500 slots behind (a pre-incident snapshot) does NOT resolve ${inc.code}`, async () => {
    const A = healthyStack(), B = lagged(A); inc.apply(A.rpc, A.ids);
    const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
    const rep0 = await pass(A.rpc, cfg, state, router, 0);
    assert.ok(rep0.results.some((r) => r.code === inc.code && r.severity === "CRIT"), `the incident is seen on a current node: ${nonOk(rep0)}`);
    assert.ok(sent.some((x) => x === `FIRING:${inc.code}`), sent.join());
    for (let i = 1; i < 6; i++) {
      A.rpc.tick(5n); // the Dex/vault pair and the Clock come from the current node A; the markets and portfolios from B
      const rep = await pass(gpaFrom(A.rpc, B.rpc), cfg, state, router, i);
      assert.ok(!rep.ran.includes("conservation"), `pass ${i}: a snapshot of the markets/portfolios 1500 slots old did not look at the subject`);
      const w = rep.results.filter((r) => r.code === "CONS_STALE_SNAPSHOT");
      assert.equal(w.length, 1, nonOk(rep).join()); assert.equal(w[0].severity, "WARN"); assert.equal(w[0].data.incomplete, true);
      assert.ok(!rep.results.some((r) => r.code === "RPC_STALE_READ" && r.subject === "conservation"), "one warning, not two");
      assert.ok(!rep.results.some((r) => r.code === "CONS_OK"), "and never a green OK");
    }
    assert.ok(!sent.some((x) => x.startsWith("RESOLVED")), sent.join());
  });
}
test("NEW-3 (first pass, no highest slot yet): markets/portfolios 1500 slots behind the Clock are not evaluated; a fresh pair still fires its own CRIT", async () => {
  const A = healthyStack(), B = lagged(A); A.rpc.set(VAULT, tokenBytes({ amount: A.ids.V - 5n }), TOKEN_PROGRAM);
  const rep = await pass(gpaFrom(A.rpc, B.rpc), manifestFor(), {}, null, 0);
  assert.ok(!rep.ran.includes("conservation")); assert.ok(rep.results.some((r) => r.code === "CONS_STALE_SNAPSHOT" && r.severity === "WARN" && r.data.incomplete), nonOk(rep).join());
  assert.ok(rep.results.some((r) => r.code === "CONS_VAULT_SHORT" && r.severity === "CRIT"), "the Dex/vault pair is current and read atomically: its CRIT is not held back");
  assert.ok(!rep.results.some((r) => r.code === "CONS_OK"));
});
test("NEW-3: only the portfolio read lagging (markets current) is stale too", async () => {
  const A = healthyStack(), B = lagged(A);
  const rpc = new Proxy(A.rpc, { get: (t, p) => (p === "getProgramAccounts" ? (prog, o) => (o.dataSize === 976 ? B.rpc : A.rpc).getProgramAccounts(prog, o) : bind(t, p)) });
  const rep = await pass(rpc, manifestFor(), {}, null, 0);
  assert.ok(!rep.ran.includes("conservation")); assert.match(rep.results.find((r) => r.code === "CONS_STALE_SNAPSHOT")?.reason ?? "", /portfolios were read at slot/);
});
// The Dex/vault pair alone from a lagging node (the markets and portfolios current): conservation's own pair rule, not the markets rule and not the generic one
const pairFrom = (main, pair) => new Proxy(main, { get: (t, p) => (p === "getMultiple" ? pair.getMultiple.bind(pair) : bind(t, p)) });
test("NEW-1 (pair only): the Dex/vault pair 1500 slots behind the Clock, markets and portfolios current: CONS_STALE_SNAPSHOT, not evaluated", async () => {
  const A = healthyStack(), B = lagged(A);
  const rep = await pass(pairFrom(A.rpc, B.rpc), manifestFor(), {}, null, 0);
  assert.ok(!rep.ran.includes("conservation")); assert.match(rep.results.find((r) => r.code === "CONS_STALE_SNAPSHOT")?.reason ?? "", /Dex and vault were read at slot .*slots behind the Clock/);
});
test("NEW-1 (pair only): a pair older than the highest slot seen (inside the lag bound), markets and portfolios current: not evaluated", async () => {
  const A = healthyStack(), cfg = manifestFor(), state = {};
  await pass(A.rpc, cfg, state, null, 0); A.rpc.tick(10n);
  const B = healthyStack(); B.rpc.slot = 1999n;
  const rep = await pass(pairFrom(A.rpc, B.rpc), cfg, state, null, 1);
  assert.ok(!rep.ran.includes("conservation")); assert.match(rep.results.find((r) => r.code === "CONS_STALE_SNAPSHOT")?.reason ?? "", /Dex and vault were read at slot 1999, older than slot 2000/);
});
test("NEW-3: only the markets read lagging (portfolios current) is stale too", async () => {
  const A = healthyStack(), B = lagged(A);
  const rpc = new Proxy(A.rpc, { get: (t, p) => (p === "getProgramAccounts" ? (prog, o) => (o.dataSize === 464 ? B.rpc : A.rpc).getProgramAccounts(prog, o) : bind(t, p)) });
  const rep = await pass(rpc, manifestFor(), {}, null, 0);
  assert.ok(!rep.ran.includes("conservation")); assert.match(rep.results.find((r) => r.code === "CONS_STALE_SNAPSHOT")?.reason ?? "", /markets were read at slot/);
});
test("NEW-3: a stale markets snapshot is not judged either: an anomaly in the OLD snapshot (OI imbalance that was fixed since) does not fire", async () => {
  const A = healthyStack(), B = lagged(A);
  B.rpc.set(B.ids.M2, marketBytes({ id: 2n, lastOracleSlot: B.rpc.slot - 20n, maxStaleness: 600n, insurance: 10n, realizedPool: 3n, rewardAccrued: 2n, buffer: 3n, oiLong: 50n, oiShort: 40n }), CORE);
  const rep = await pass(gpaFrom(A.rpc, B.rpc), manifestFor(), {}, null, 0);
  assert.ok(!rep.results.some((r) => r.code === "CONS_OI_IMBALANCE" || r.code === "CONS_MARKET_SUM"), nonOk(rep).join()); assert.ok(rep.results.some((r) => r.code === "CONS_STALE_SNAPSHOT"));
});
test("NEW-3: markets a few slots OLDER than a snapshot already seen (inside the lag bound) are stale; markets a few slots behind the Clock are fine", async () => {
  const A = healthyStack(), cfg = manifestFor(), state = {};
  await pass(A.rpc, cfg, state, null, 0); // lastSlot 2000
  A.rpc.tick(10n); const B = healthyStack(); B.rpc.slot = 1999n; // 11 behind the Clock (inside the bound), but older than slot 2000 already seen
  const rep = await pass(gpaFrom(A.rpc, B.rpc), cfg, state, null, 1);
  assert.ok(!rep.ran.includes("conservation")); assert.match(rep.results.find((r) => r.code === "CONS_STALE_SNAPSHOT")?.reason ?? "", /older than slot 2000 already seen/);
  A.rpc.tick(10n); // (the stale pass above recorded its fresh pair at 2010: recheck 4 LOW-A)
  const C = healthyStack(); C.rpc.slot = A.rpc.slot - 4n; // jitter of a load-balanced pool, newer than anything seen: accepted
  const ok = await pass(gpaFrom(A.rpc, C.rpc), cfg, state, null, 2);
  assert.ok(ok.ran.includes("conservation")); assert.equal(ok.worst, "OK", nonOk(ok).join());
});
test("NEW-3: the highest slot kept for a Dex is the maximum of the pair, market and portfolio reads", async () => {
  const A = healthyStack(), cfg = manifestFor(), state = {};
  await pass(gpaFrom(A.rpc, A.rpc, (r) => ({ ...r, slot: r.slot + 3n })), cfg, state, null, 0); // gpa answered at 2003, the pair at 2000
  assert.equal(state.conservation[DEX].lastSlot, "2003");
  A.rpc.tick(10n); const B = healthyStack(); B.rpc.slot = 2001n; // newer than the pair's 2000, older than the 2003 the markets were already seen at
  const rep = await pass(gpaFrom(A.rpc, B.rpc), cfg, state, null, 1);
  assert.ok(!rep.ran.includes("conservation")); assert.ok(rep.results.some((r) => r.code === "CONS_STALE_SNAPSHOT"));
});
test("NEW-3 / LOW-5: a getProgramAccounts answer WITHOUT a context slot (a proxy that drops withContext) is not evaluated by conservation", async () => {
  const A = healthyStack();
  const rep = await pass(gpaFrom(A.rpc, A.rpc, (r) => ({ ...r, slot: null })), manifestFor(), {}, null, 0);
  assert.ok(!rep.ran.includes("conservation")); assert.match(rep.results.find((r) => r.code === "CONS_STALE_SNAPSHOT")?.reason ?? "", /no (known slot|context)/);
  assert.ok(!rep.results.some((r) => r.code === "CONS_OK"));
});
test("NEW-3 (defence in depth): conservation is no longer exempt from the generic stale-read rule: a Dex account read far behind the Clock is not evaluated", async () => {
  const A = healthyStack(), B = lagged(A);
  const rpc = new Proxy(A.rpc, { get: (t, p) => (p === "getAccount" ? (k, o) => (k === DEX ? B.rpc : A.rpc).getAccount(k, o) : bind(t, p)) });
  const rep = await pass(rpc, manifestFor(), {}, null, 0);
  assert.ok(!rep.ran.includes("conservation")); assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" && r.subject === "conservation"), nonOk(rep).join());
});

// ================================================================ LOW-5: the generic rule for the other checks
test("LOW-5: getProgramAccounts without a context slot: the state check does not resolve RELAY_HALTED from it", async () => {
  const fresh = world(dir, G, { halt: 1, genesis: "GENESIS" }), other = world(dir, G, { halt: 0, genesis: "GENESIS" });
  const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  await pass(fresh.rpc, cfg, state, router, 0, ["state"]);
  for (let i = 1; i < 6; i++) { const rep = await pass(gpaFrom(fresh.rpc, other.rpc, (r) => ({ ...r, slot: null })), cfg, state, router, i, ["state"]); assert.ok(!rep.ran.includes("state")); if (i === 1) assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" && r.data.noSlot), nonOk(rep).join()); }
  assert.ok(sent.includes("FIRING:RELAY_HALTED") && !sent.some((x) => x.startsWith("RESOLVED")), sent.join());
});
test("LOW-5: the real client keeps a null slot for a bare-array answer (the rule needs it)", async () => {
  const srv = await listen((req, res) => { let b = ""; req.on("data", (d) => (b += d)); req.on("end", () => { const { id } = JSON.parse(b); res.end(JSON.stringify({ jsonrpc: "2.0", id, result: [] })); }); });
  try { const r = await new RpcClient([srv.url], { retries: 0 }).getProgramAccounts(CORE, { dataSize: 464 }); assert.equal(r.slot, null); } finally { srv.server.close(); }
});

// ================================================================ LOW-4 / LOW-1: a node that lags consistently
test("LOW-4: whole passes from a node 250 slots / 100 s behind (Clock and accounts agree, inside clockLagSec) do NOT resolve RELAY_HALTED", async () => {
  const A = world(dir, G, { halt: 1, genesis: "GENESIS" }), B = world(dir, G, { halt: 0, genesis: "GENESIS" });
  B.rpc.slot = A.rpc.slot - 250n; B.rpc.ts = A.rpc.ts - 100n;
  const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  await pass(A.rpc, cfg, state, router, 0, ["state"]); assert.equal(state.rpc.maxClockSlot, "2000");
  for (let i = 1; i < 6; i++) {
    const rep = await pass(B.rpc, cfg, state, router, i, ["state"]);
    assert.ok(!rep.ran.includes("state")); assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" && r.subject === "clock" && r.severity === "WARN"), nonOk(rep).join());
    assert.equal(state.rpc.maxClockSlot, "2000", "a lagging pass never lowers the highest slot");
  }
  assert.ok(sent.includes("FIRING:RELAY_HALTED") && !sent.some((x) => x.startsWith("RESOLVED")), sent.join());
  A.rpc.tick(20n); const back = await pass(A.rpc, cfg, state, router, 9, ["state"]); // the current node again: evaluated normally
  assert.ok(back.ran.includes("state")); assert.ok(!back.results.some((r) => r.code === "RPC_STALE_READ"));
});
test("LOW-4: a pass from a node whose clock is far AHEAD of the wall clock (RPC_CLOCK_LAG) does not raise the highest slot", async () => {
  const A = healthyStack(), cfg = manifestFor(), state = {};
  await pass(A.rpc, cfg, state, null, 0);
  const C = healthyStack(); C.rpc.slot = 9_000_000n; C.rpc.ts = C.rpc.ts + 100_000n;
  const bad = await pass(C.rpc, cfg, state, null, 1); assert.ok(bad.results.some((r) => r.code === "RPC_CLOCK_LAG")); assert.equal(state.rpc.maxClockSlot, "2000");
  A.rpc.tick(5n); const rep = await pass(A.rpc, cfg, state, null, 2);
  assert.ok(!rep.results.some((r) => r.code === "RPC_STALE_READ"), nonOk(rep).join()); assert.ok(rep.ran.includes("conservation"));
});
test("LOW-4: another cluster (a reset local validator: other genesis) starts a new highest slot", async () => {
  const A = healthyStack(), state = {};
  await pass(A.rpc, manifestFor(), state, null, 0); assert.equal(state.rpc.maxClockSlot, "2000");
  const R = healthyStack(); R.rpc.genesis = "GENESIS2"; R.rpc.slot = 40n; R.rpc.ts = A.rpc.ts; // the validator was reset: slot restarts at a low number
  const rep = await pass(R.rpc, manifestFor({ genesisHash: "GENESIS2" }), state, null, 1, ["state"]);
  assert.ok(!rep.results.some((r) => r.code === "RPC_STALE_READ"), nonOk(rep).join()); assert.equal(state.rpc.maxClockSlot, "40");
});
test("LOW-4: the same cluster with a LOWER Clock slot is stale (the genesis key does not hide it)", async () => {
  const A = healthyStack(), state = {};
  await pass(A.rpc, manifestFor(), state, null, 0);
  const B = lagged(A, 100n); const rep = await pass(B.rpc, manifestFor(), state, null, 1, ["state"]);
  assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" && r.subject === "clock"));
});
test("LOW-1: no highest slot recorded for a Dex but an alert of it is open (state file from before it was kept): that pass clears nothing", async () => {
  const A = healthyStack(); A.rpc.set(VAULT, tokenBytes({ amount: A.ids.V - 5n }), TOKEN_PROGRAM);
  const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  await pass(A.rpc, cfg, state, router, 0); assert.ok(sent.includes("FIRING:CONS_VAULT_SHORT"));
  delete state.conservation[DEX].lastSlot; delete state.rpc; // the old file
  A.rpc.set(VAULT, tokenBytes({ amount: A.ids.V }), TOKEN_PROGRAM); A.rpc.tick(5n); // the shortfall is gone on this node
  const r1 = await pass(A.rpc, cfg, state, router, 1);
  assert.ok(r1.notEvaluated.some((n) => n.check === "conservation" && n.code === "CONS_VAULT_SHORT"), JSON.stringify(r1.notEvaluated));
  A.rpc.tick(5n); await pass(A.rpc, cfg, state, router, 2);
  assert.ok(!sent.some((x) => x.startsWith("RESOLVED")), `two clean passes were not enough, the first did not count: ${sent.join()}`);
  A.rpc.tick(5n); await pass(A.rpc, cfg, state, router, 3);
  assert.ok(sent.includes("RESOLVED:CONS_VAULT_SHORT"), `a real recovery still resolves, one pass later: ${sent.join()}`);
});

// ================================================================ LOW-3: the genesis pin is asked every pass
test("LOW-3: loopback url with no genesis anywhere: a proxy re-pointed at another cluster between two passes is RPC_WRONG_CLUSTER on the next pass", async (t) => {
  const w = world(dir, G, { genesis: "GENESIS-A" }), S = await serveWorld(w); t.after(() => S.server.close());
  const cfg = manifestFor(); cfg.genesisHash = null;
  const rpc = new RpcClient([S.url], { pinFirst: true, retries: 0, backoffMs: 0 });
  const r1 = await runChecks({ rpc, cfg, names: ["conservation"], state: {}, opts: OPT }); assert.ok(!r1.results.some((r) => r.code === "RPC_WRONG_CLUSTER"), nonOk(r1).join()); assert.equal(rpc.expected, "GENESIS-A");
  w.rpc.genesis = "GENESIS-B"; // same url, another cluster behind it; no request failed in between
  const r2 = await runChecks({ rpc, cfg, names: ["conservation"], state: {}, opts: OPT });
  assert.ok(r2.results.some((r) => r.code === "RPC_WRONG_CLUSTER" && r.severity === "CRIT"), nonOk(r2).join()); assert.ok(!r2.ran.includes("conservation"));
});

// ================================================================ LOW-2: --ack-surplus is not for a service line
test("LOW-2: --ack-surplus together with --alerts is refused (exit 64): a cron line would apply the same value again after every later loss", async () => {
  const mf = path.join(dir, "m-ack.json"); fs.writeFileSync(mf, JSON.stringify({ schema: "percolator-lean-stack/1", genesisHash: "GENESIS", dex: DEX, programs: { percolator: { id: CORE }, feed_relay: { id: RELAYP } } }));
  const r = await spawnAsync(process.execPath, [path.join(OPS, "monitor/check.mjs"), "--manifest", mf, "--rpc", "http://127.0.0.1:1", "--once", "--alerts", "--state-file", path.join(dir, "ack-st.json"), "--ack-surplus", `${DEX}:5`], { PATH: process.env.PATH, ALERT_WEBHOOK_URL: "http://127.0.0.1:1/x" });
  assert.equal(r.status, 64, r.stdout + r.stderr); assert.match(r.stderr, /refused with --alerts/);
});
test("LOW-2: the hand-run acknowledgement pages itself (the router is not running): CONS_SURPLUS_ACKED reaches the webhook, a dead webhook is said so", async (t) => {
  const w = world(dir, G, { genesis: "GENESIS" }), S = await serveWorld(w); t.after(() => S.server.close());
  const got = []; const hook = await listen((req, res) => { let b = ""; req.on("data", (d) => (b += d)); req.on("end", () => { got.push(JSON.parse(b)); res.end("ok"); }); }); t.after(() => hook.server.close());
  w.rpc.set(VAULT, tokenBytes({ amount: w.ids.V + 10n }), TOKEN_PROGRAM);
  const st = path.join(dir, "ack-st2.json"), env = { PATH: process.env.PATH, ALERT_WEBHOOK_URL: `${hook.url}/hook` }, base = [path.join(OPS, "monitor/check.mjs"), "--manifest", w.mf, "--rpc", S.url, "--once", "--checks", "conservation", "--state-file", st];
  await spawnAsync(process.execPath, base, env); // baseline: surplus 10
  w.rpc.set(VAULT, tokenBytes({ amount: w.ids.V + 7n }), TOKEN_PROGRAM); w.rpc.tick(5n);
  const r = await spawnAsync(process.execPath, [...base, "--ack-surplus", `${DEX}:7`], env);
  assert.equal(got.length, 1, r.stdout + r.stderr); assert.equal(got[0].code, "CONS_SURPLUS_ACKED"); assert.equal(got[0].severity, "WARN");
});
test("LOW-2: auditAck sends only real primary sinks, counts what was delivered and says when nothing was", async () => {
  const rep = { results: [{ check: "conservation", code: "CONS_SURPLUS_ACKED", severity: "WARN", subject: "dex:abc", reason: "acknowledged" }, { check: "conservation", code: "CONS_OK", severity: "OK", subject: "dex:abc", reason: "" }] };
  const sent = [], logs = [];
  assert.equal(await auditAck(rep, [{ name: "p", role: "primary", send: async (m) => sent.push(m.code) }, { name: "log", role: "primary", logOnly: true, send: async () => sent.push("LOG") }], (m) => logs.push(m)), 1);
  assert.deepEqual(sent, ["CONS_SURPLUS_ACKED"]);
  assert.equal(await auditAck(rep, [{ name: "dead", role: "primary", send: async () => { throw new Error("sink dead failed: HTTP 401"); } }], (m) => logs.push(m)), 0);
  assert.ok(logs.some((l) => /NO real sink accepted/.test(l)));
});

// ================================================================ NEW-2b: the guardian key can also retire the source for good
const read = (f) => fs.readFileSync(path.join(OPS, f), "utf8");
test("NEW-2b: RB-8's damage table says the launcher protocolOwner is the guardian of every relay and (as registrar) can retire a source for good", () => {
  const rb8 = read("runbooks/RB-8-compromised-key.md"), lines = rb8.split("\n");
  const owner = lines.find((l) => l.startsWith("| Launcher `protocolOwner`")) ?? "", reg = lines.find((l) => l.startsWith("| FeedRelay root registrar")) ?? "";
  assert.match(owner, /guardian of every launcher relay/); assert.match(owner, /Launcher\.lean:2401/); assert.match(owner, /registrar/);
  assert.match(reg, /RetireSource/); assert.match(reg, /IRREVERSIBLE/); assert.match(reg, /forever|for good|permanent/i); assert.match(reg, /no un-halt|un-halt undoes|undoes it/i); assert.match(reg, /UNRESOLVED/); assert.match(reg, /root_retired_final/);
  const step3 = rb8.split("\n").filter((l) => /RetireSource/.test(l)).join("\n"); assert.match(step3, /cannot|worse than a halt/i); assert.match(rb8, /wind down \(RB-5\) and migrate/);
  assert.ok(!rb8.includes("collect protocol fees (see Launcher spec) | move vault collateral |"), "the old understated row is gone");
});
test("NEW-2b: RB-4 and the README have an 'Irreversible actions' note: RetireSource is final, an un-halt does not help", () => {
  for (const f of ["runbooks/RB-4-halt-feedrelay.md", "runbooks/README.md"]) {
    const t = read(f); const l = t.split("\n").find((x) => x.replace(/^-\s*/, "").startsWith("**Irreversible actions") && /RetireSource/.test(x)) ?? "";
    assert.ok(l, `${f}: no irreversible-actions note`); assert.match(l, /final|permanent|forever/i); assert.match(l, /no un-halt|un-halt (undoes|helps)|un-halt cannot/i); assert.match(l, /RB-5/);
  }
  assert.doesNotMatch(read("runbooks/README.md"), /^- Nobody except the guardian holders can halt\.\s*Nobody can pause/m, "the README no longer stops at 'only guardian holders can halt'");
});
test("NEW-2b (INFO): no runbook says unliquidated bad debt lands on the buffer and insurance on the wind-down path; it lands there when the mark is released", () => {
  for (const f of ["runbooks/RB-8-compromised-key.md", "runbooks/RB-4-halt-feedrelay.md"]) assert.match(read(f), /(mark|it) (is )?(later )?(released|catches up)|later released/i, f);
  assert.doesNotMatch(read("runbooks/RB-8-compromised-key.md"), /so the bad debt goes to the market buffer and the insurance fund/);
  assert.doesNotMatch(read("runbooks/RB-4-halt-feedrelay.md"), /so the price risk moves to the market buffer and the insurance fund/);
});
test("the halt tool sends SetHalt only: it has no way to retire a source (the irreversible op is not reachable from ops/)", () => {
  const src = read("tools/halt-relay.mjs"); assert.match(src, /Buffer\.from\(\[2, halt \? 1 : 0\]\)/); assert.doesNotMatch(src, /Buffer\.from\(\[6,/);
});
