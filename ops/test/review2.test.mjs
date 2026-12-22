// Review round 2 (reports/recheck-monitor.md, head e43a9905): one test per finding. Every test here FAILS on e43a9905 and passes after the fix.
//   N1 stdout is not a delivery sink, sink config errors are fatal  N2 --deep-every must not resolve  N3 RPC_CLOCK_LAG / wrong cluster must not resolve
//   N4 surplus decrease latched  N5 redirects  N6 runbooks  N7 genesis  N8 (not fixed, see reports)  N9 failover in cron mode  N10 flush  N11 --all bad dex
//   plus the reviewer's four surviving mutants (N1m..N4m) as direct tests.
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { execFile, spawn } from "node:child_process";
import { run as haltRun, GENESIS } from "../tools/halt-relay.mjs";
import { RpcClient } from "../lib/rpc.mjs";
import { runChecks } from "../monitor/check.mjs";
import { checkConservation } from "../monitor/checks/conservation.mjs";
import { makeCtx } from "../monitor/ctx.mjs";
import { AlertRouter, configFromEnv, sinksFromEnv, sinkConfigProblems, hasRealSink, testAlert, watchHeartbeat } from "../monitor/alerts.mjs";
import { healthyStack, manifestFor, marketBytes, dexBytes, tokenBytes, portfolioBytes, clockBytes, key, CORE, DEX, VAULT, TOKEN_PROGRAM } from "./helpers.mjs";
import { newKeypair, world, serveWorld } from "./haltworld.mjs";

const OPS = new URL("..", import.meta.url).pathname;
const dir = fs.mkdtempSync(path.join(os.tmpdir(), "review2-"));
const spawnAsync = (cmd, args, env) => new Promise((res) => execFile(cmd, args, { encoding: "utf8", env }, (err, stdout, stderr) => res({ status: err ? (err.code ?? 1) : 0, stdout, stderr })));
const listen = (handler) => new Promise((r) => { const server = http.createServer(handler); server.listen(0, "127.0.0.1", () => r({ server, port: server.address().port, url: `http://127.0.0.1:${server.address().port}` })); });
const MIN = 60_000, T0 = Date.parse("2026-12-21T00:00:00Z");
const G = newKeypair(dir, "guardian");
const R = (sev, code = "CONS_VAULT_SHORT", subject = "dex:abc", check = "conservation") => ({ check, code, severity: sev, subject, reason: "bad", data: {} });
const recorder = (state = {}, extra = {}) => { const sent = []; const router = new AlertRouter({ sinks: [{ name: "p", role: "primary", send: async (m) => sent.push(`${m.kind}:${m.code}`) }], state, config: configFromEnv({}), ...extra }); return { sent, router, state }; };
const baseManifest = (extra = {}) => { const f = path.join(dir, `m-${Math.random().toString(16).slice(2)}.json`); fs.writeFileSync(f, JSON.stringify({ schema: "percolator-lean-stack/1", dex: DEX, programs: { percolator: { id: CORE } }, ...extra })); return f; };

// ================================================================ N5: redirects
test("N5: a 307 from an RPC endpoint is a transport failure; the redirect target never sees a request", async (t) => {
  const B = await listen((q, res) => { q.resume(); B.hits = (B.hits ?? 0) + 1; res.end("{}"); });
  const A = await listen((q, res) => {
    let body = ""; q.on("data", (d) => (body += d)); q.on("end", () => {
      const { id, method } = JSON.parse(body);
      if (method === "getGenesisHash") { res.setHeader("content-type", "application/json"); return res.end(JSON.stringify({ jsonrpc: "2.0", id, result: GENESIS.devnet })); }
      res.statusCode = 307; res.setHeader("location", `${B.url}/`); res.end();
    });
  });
  t.after(() => { A.server.close(); B.server.close(); });
  const c = new RpcClient([A.url], { retries: 0, backoffMs: 0, expectGenesis: GENESIS.devnet });
  await assert.rejects(c.getAccount(DEX));
  assert.equal(B.hits ?? 0, 0, "the redirect target must not receive anything");
  // the halt tool, signed send included, over the same endpoint: nothing reaches B
  const mf = baseManifest({ genesisHash: GENESIS.devnet, programs: { percolator: { id: CORE }, feed_relay: { id: key("relay") } } });
  const r = await haltRun(["--manifest", mf, "--rpc", A.url, "--cluster", "devnet", "--market", key("m1"), "--send", "--keypair", G.file], {}, { rpcOpts: { retries: 0, backoffMs: 0 }, pollMs: 0 });
  assert.equal(r.code, 2, JSON.stringify(r)); assert.equal(B.hits ?? 0, 0);
});
test("N5: an alert sink or heartbeat that redirects is a failed delivery (a 301 on a POST is followed as a GET and answers 200)", async (t) => {
  const B = await listen((q, res) => { q.resume(); B.hits = (B.hits ?? 0) + 1; res.end("ok"); });
  const A = await listen((q, res) => { q.resume(); res.statusCode = 301; res.setHeader("location", `${B.url}/`); res.end(); });
  t.after(() => { A.server.close(); B.server.close(); });
  const sinks = sinksFromEnv({ ALERT_WEBHOOK_URL: `${A.url}/hook` });
  const { router } = recorder(); router.sinks = sinks;
  await router.process([R("CRIT")], T0); assert.equal(router.lastFailed, 1); assert.equal(B.hits ?? 0, 0);
});

// ================================================================ N1: stdout is not delivery; sink configuration errors are fatal
test("N1: with ALERT_STDOUT=1 a dead Telegram sink still fails the pass and the alert is retried (A1)", async () => {
  const lines = [];
  const sinks = sinksFromEnv({ ALERT_STDOUT: "1", ALERT_TELEGRAM_TOKEN: "t", ALERT_TELEGRAM_CHAT_ID: "1" }, { fetch: async () => ({ ok: false, status: 401 }), out: (s) => lines.push(s) });
  assert.deepEqual(sinks.map((s) => s.name), ["telegram", "stdout"]);
  const state = {}; const router = new AlertRouter({ sinks, state, config: configFromEnv({}) });
  await router.process([R("CRIT")], T0);
  assert.equal(router.lastFailed, 1, "stdout accepted it but nobody was paged");
  assert.equal(Object.values(state.alerts)[0].sentSev, undefined); assert.equal(lines.length, 1, "the log copy is still written");
  await router.process([R("CRIT")], T0 + MIN); assert.equal(lines.length, 2, "retried on the next pass");
});
test("N1: a pass whose only sink is stdout is reported undelivered; --test-alert and the watcher agree", async () => {
  const sinks = sinksFromEnv({ ALERT_STDOUT: "1" }, { out: () => {} });
  assert.equal(hasRealSink(sinks), false);
  const { router } = recorder(); router.sinks = sinks; await router.process([R("CRIT")], T0); assert.equal(router.lastFailed, 1);
  const t = await testAlert(sinks); assert.equal(t.delivered, false); assert.match(t.note, /NOTHING WAS DELIVERED/);
  const f = path.join(dir, "n1-hb.json"); fs.writeFileSync(f, JSON.stringify({ at: new Date(T0).toISOString(), ok: false }));
  const w = await watchHeartbeat({ file: f, maxAgeSec: 300, sinks, nowMs: T0 + 1000 }); assert.equal(w.alive, false); assert.equal(w.delivered, false);
});
test("N1: sink configuration that would be dropped silently is a problem (A2, A3)", () => {
  const unreadable = path.join(dir, "no-such-token");
  assert.match(sinkConfigProblems({ ALERT_TELEGRAM_TOKEN_FILE: unreadable, ALERT_TELEGRAM_CHAT_ID: "1" }).join(), /ALERT_TELEGRAM_TOKEN_FILE is set but cannot be read/);
  assert.match(sinkConfigProblems({ ALERT_TELEGRAM_TOKEN: "t", ALERT_TELEGRAM_CHAT_ID: "" }).join(), /CHAT_ID is empty/);
  assert.match(sinkConfigProblems({ ALERT_TELEGRAM_CHAT_ID: "5" }).join(), /no ALERT_TELEGRAM_TOKEN/);
  const empty = path.join(dir, "empty.url"); fs.writeFileSync(empty, "\n");
  assert.match(sinkConfigProblems({ ALERT_SLACK_WEBHOOK_FILE: empty }).join(), /file is empty/);
  assert.match(sinkConfigProblems({ ALERT_HEARTBEAT_URL_FILE: unreadable }).join(), /ALERT_HEARTBEAT_URL_FILE/);
  assert.deepEqual(sinkConfigProblems({ ALERT_WEBHOOK_URL: "http://x/y", ALERT_STDOUT: "1" }), []);
  assert.deepEqual(sinkConfigProblems({}), []);
});
const cliEnv = (extra) => ({ PATH: process.env.PATH, ...extra });
async function cliWorld(t, { alerts = true, extraArgs = [] } = {}) {
  const hb = []; const hbSrv = await listen((q, res) => { q.resume(); hb.push(q.url); res.end("ok"); });
  const hooks = []; const hookSrv = await listen((q, res) => { q.resume(); hooks.push(q.url); res.statusCode = 401; res.end("no"); });
  t.after(() => { hbSrv.server.close(); hookSrv.server.close(); });
  const mf = baseManifest({ genesisHash: "GENESIS" }), hf = path.join(dir, `hb-${Math.random().toString(16).slice(2)}.json`), st = path.join(dir, `st-${Math.random().toString(16).slice(2)}.json`);
  const args = [path.join(OPS, "monitor/check.mjs"), "--manifest", mf, "--rpc", "http://127.0.0.1:1", "--once", "--format", "json", "--checks", "conservation", ...(alerts ? ["--alerts"] : []), "--state-file", st, "--heartbeat-file", hf, ...extraArgs];
  return { args, hb, hooks, hf, hbUrl: `${hbSrv.url}/hb`, hookUrl: `${hookSrv.url}/hook` };
}
test("N1 (A4, real CLI): dead webhook + ALERT_STDOUT=1 on a CRIT pass pings /fail and writes ok:false", async (t) => {
  const w = await cliWorld(t);
  const r = await spawnAsync(process.execPath, w.args, cliEnv({ ALERT_WEBHOOK_URL: w.hookUrl, ALERT_STDOUT: "1", ALERT_HEARTBEAT_URL: w.hbUrl }));
  assert.equal(r.status, 2, r.stdout + r.stderr); assert.match(r.stderr, /alert delivery FAILED/);
  assert.equal(JSON.parse(fs.readFileSync(w.hf, "utf8")).ok, false); assert.deepEqual(w.hb, ["/hb/fail"]); assert.equal(w.hooks.length, 1);
});
test("N1 (A2/A3/F6, real CLI): --alerts with only stdout, an empty chat id or an unreadable token file refuses to start (64) and pings /fail", async (t) => {
  const w = await cliWorld(t);
  const unreadable = path.join(dir, "nope.token");
  for (const env of [{ ALERT_STDOUT: "1" }, {}, { ALERT_TELEGRAM_TOKEN: "t", ALERT_TELEGRAM_CHAT_ID: "", ALERT_STDOUT: "1" }, { ALERT_TELEGRAM_TOKEN_FILE: unreadable, ALERT_TELEGRAM_CHAT_ID: "1", ALERT_STDOUT: "1" }, { ALERT_WEBHOOK_URL: w.hookUrl, ALERT_TELEGRAM_TOKEN: "t", ALERT_TELEGRAM_CHAT_ID: "" }]) {
    w.hb.length = 0;
    const r = await spawnAsync(process.execPath, w.args, cliEnv({ ...env, ALERT_HEARTBEAT_URL: w.hbUrl }));
    assert.equal(r.status, 64, `${JSON.stringify(env)}: ${r.stdout}${r.stderr}`); assert.match(r.stderr, /Refusing to run a monitor that cannot page anyone/);
    assert.deepEqual(w.hb, ["/hb/fail"], JSON.stringify(env)); assert.equal(JSON.parse(fs.readFileSync(w.hf, "utf8")).ok, false);
  }
  // control: a real sink and no problems starts (the pass itself is CRIT: RPC unreachable)
  const ok = await spawnAsync(process.execPath, w.args, cliEnv({ ALERT_WEBHOOK_URL: w.hookUrl }));
  assert.equal(ok.status, 2, ok.stderr);
});
test("N1: the shipped cron/compose configs do not use ALERT_STDOUT and require a real sink", () => {
  const env = fs.readFileSync(path.join(OPS, "deploy-examples/monitor.env.example"), "utf8"), compose = fs.readFileSync(path.join(OPS, "deploy-examples/docker-compose.example.yml"), "utf8");
  assert.doesNotMatch(env, /^\s*ALERT_STDOUT\s*=/m); assert.doesNotMatch(compose, /^\s*ALERT_STDOUT\s*:/m);
  assert.match(compose, /ALERT_TELEGRAM_CHAT_ID: "\$\{ALERT_TELEGRAM_CHAT_ID:\?/, "compose refuses to start with an empty chat id");
  const parsed = Object.fromEntries(env.split("\n").filter((l) => /^[A-Z_]+=/.test(l)).map((l) => [l.slice(0, l.indexOf("=")), l.slice(l.indexOf("=") + 1)]));
  // as shipped (placeholders unfilled) the file must NOT start a monitor: the token file does not exist and the chat id is empty
  assert.ok(sinkConfigProblems(parsed).length > 0, "the template alone is not a working configuration");
  // filled in: a real sink, no problems
  const tok = path.join(dir, "tg.token"), hbu = path.join(dir, "hb.url"); fs.writeFileSync(tok, "123:abc\n"); fs.writeFileSync(hbu, "https://hc.example/ping/x\n");
  const filled = { ...parsed, ALERT_TELEGRAM_TOKEN_FILE: tok, ALERT_TELEGRAM_CHAT_ID: "-100123", ALERT_TELEGRAM_ESCALATION_CHAT_ID: "-100456", ALERT_HEARTBEAT_URL_FILE: hbu };
  assert.deepEqual(sinkConfigProblems(filled), []); assert.equal(hasRealSink(sinksFromEnv(filled, { fetch: async () => ({ ok: true }) })), true);
});

// ================================================================ N2: --deep-every
const deepStack = async () => healthyStack();
test("N2: with --deep-every 5 a persisting CONS_CAPITAL_SUM is not resolved by the passes that skip the portfolio sum", async () => {
  const { rpc } = await deepStack(); const cfg = manifestFor(), state = {}, { sent, router } = recorder();
  rpc.set(key("pf0"), portfolioBytes({ capital: 709n, locked: 100n, legs: [{ mm: 10, im: 20, locked: 100n }] }), CORE); // +9, never repaired
  const reps = [];
  for (let i = 0; i < 12; i++) { const rep = await runChecks({ rpc, cfg, names: ["conservation"], state, opts: { retrySleepMs: 0, deepEvery: 5 } }); reps.push(rep); await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated }); }
  assert.deepEqual(sent, ["FIRING:CONS_CAPITAL_SUM"], sent.join());
  assert.equal(reps.filter((r) => r.results.some((x) => x.code === "CONS_CAPITAL_SUM")).length, 3, "evaluated on passes 1, 6 and 11 only");
  assert.ok(reps[1].notEvaluated.some((n) => n.code === "CONS_CAPITAL_SUM" && n.check === "conservation"));
  // repaired: resolves only after two DEEP passes in which it was really re-evaluated
  rpc.set(key("pf0"), portfolioBytes({ capital: 700n, locked: 100n, legs: [{ mm: 10, im: 20, locked: 100n }] }), CORE);
  for (let i = 12; i < 30; i++) { const rep = await runChecks({ rpc, cfg, names: ["conservation"], state, opts: { retrySleepMs: 0, deepEvery: 5 } }); await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated }); }
  assert.deepEqual(sent, ["FIRING:CONS_CAPITAL_SUM", "RESOLVED:CONS_CAPITAL_SUM"], sent.join());
});
test("N2: CONS_PORTFOLIO_LEGS has the same exposure and the same protection", async () => {
  const { rpc } = await deepStack(); const cfg = manifestFor(), state = {}, { sent, router } = recorder();
  // the legs disagree with the totals: totalMm differs from the leg sum
  const pf = portfolioBytes({ capital: 700n, locked: 100n, legs: [{ mm: 10, im: 20, locked: 100n }] });
  const { PflOff } = await import("../lib/layout.mjs"); pf.writeBigUInt64LE(999n, PflOff.totalMm);
  rpc.set(key("pf0"), pf, CORE);
  for (let i = 0; i < 8; i++) { const rep = await runChecks({ rpc, cfg, names: ["conservation"], state, opts: { retrySleepMs: 0, deepEvery: 4 } }); await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated }); }
  assert.deepEqual(sent, ["FIRING:CONS_PORTFOLIO_LEGS"], sent.join());
});
test("N2 (direct): the check says which results a skip pass did not evaluate", async () => {
  const { rpc } = await deepStack(); const ctx = (o) => makeCtx({ rpc, cfg: manifestFor(), state: {}, opts: { retrySleepMs: 0, ...o } });
  const skip = await checkConservation(ctx({ deepEvery: 2 })); assert.deepEqual(skip.notEvaluated, []); // first pass is deep
  const c = ctx({ deepEvery: 2 }); await checkConservation(c); const second = await checkConservation(c);
  assert.deepEqual(second.notEvaluated.map((n) => n.code).sort(), ["CONS_CAPITAL_SUM", "CONS_PORTFOLIO_LEGS", "CONS_READ_ERROR"]);
});

// ================================================================ N3: stuck node / wrong cluster
test("N3: a pass on a stuck node (RPC_CLOCK_LAG) does not resolve CONS_VAULT_SHORT; a healthy pass does", async () => {
  const { rpc, ids } = healthyStack(); const cfg = manifestFor(), { sent, router } = recorder();
  const pass = async (i) => { const rep = await runChecks({ rpc, cfg, names: ["conservation"], state: {}, opts: { retrySleepMs: 0, nowMs: T0 + 3 * 3600_000 } }); await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated }); return rep; };
  rpc.ts = BigInt(Math.floor((T0 + 3 * 3600_000) / 1000)); // cluster clock == wall clock: healthy
  rpc.set(VAULT, tokenBytes({ amount: ids.V - 4n }), TOKEN_PROGRAM); await pass(0); assert.deepEqual(sent, ["FIRING:CONS_VAULT_SHORT"]);
  // the node now serves an old snapshot from before the shortfall, 10 minutes behind
  rpc.set(VAULT, tokenBytes({ amount: ids.V }), TOKEN_PROGRAM); rpc.ts -= 600n;
  for (let i = 1; i <= 5; i++) { const rep = await pass(i); assert.ok(!rep.ran.includes("conservation"), "a lagging pass evaluated nothing"); assert.ok(rep.results.some((r) => r.code === "RPC_CLOCK_LAG")); }
  assert.deepEqual(sent.filter((s) => s.startsWith("RESOLVED")), [], sent.join());
  rpc.ts += 600n; await pass(6); await pass(7); assert.ok(sent.includes("RESOLVED:CONS_VAULT_SHORT"), sent.join());
});
test("N3: a wrong cluster on the active host counts nothing as ran", async () => {
  const { rpc } = healthyStack(); rpc.genesis = "OTHER";
  const rep = await runChecks({ rpc, cfg: manifestFor(), names: ["conservation", "freshness", "state"], state: {}, opts: { retrySleepMs: 0 } });
  assert.ok(rep.results.some((r) => r.code === "RPC_WRONG_CLUSTER")); assert.deepEqual(rep.ran.filter((n) => ["conservation", "freshness", "state"].includes(n)), []);
});

// ================================================================ N4: surplus decrease latches
test("N4: CONS_SURPLUS_DECREASED stays CRIT every pass and is never RESOLVED by itself", async () => {
  const { rpc, ids } = healthyStack({ surplus: 10n }); const cfg = manifestFor(), state = {}, { sent, router } = recorder();
  const pass = async (i, opts = {}) => { const rep = await runChecks({ rpc, cfg, names: ["conservation"], state, opts: { retrySleepMs: 0, deepEvery: 1, ...opts } }); await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated }); return rep; };
  await pass(0); rpc.set(VAULT, tokenBytes({ amount: ids.V + 7n }), TOKEN_PROGRAM); // 10 -> 7 and stays there
  for (let i = 1; i <= 8; i++) { const rep = await pass(i); assert.ok(rep.results.some((r) => r.code === "CONS_SURPLUS_DECREASED" && r.severity === "CRIT"), `pass ${i}`); }
  assert.deepEqual(sent, ["FIRING:CONS_SURPLUS_DECREASED"], sent.join());
  // an operator acknowledges it: baseline lowered once, the alert resolves
  const ack = await pass(9, { ackSurplus: [`${DEX}:7`] }); assert.ok(ack.results.some((r) => r.code === "CONS_SURPLUS_ACKED")); assert.ok(!ack.results.some((r) => r.code === "CONS_SURPLUS_DECREASED"));
  await pass(10); await pass(11); await pass(12); assert.deepEqual(sent, ["FIRING:CONS_SURPLUS_DECREASED", "FIRING:CONS_SURPLUS_ACKED", "RESOLVED:CONS_SURPLUS_DECREASED", "RESOLVED:CONS_SURPLUS_ACKED"], sent.join()); // the acknowledgement itself is paged on its first pass (an audit record)
});
test("N4: the alert also clears when the cause is gone (surplus back at the old baseline), seen by a re-check", async () => {
  const { rpc, ids } = healthyStack({ surplus: 10n }); const cfg = manifestFor(), state = {}, { sent, router } = recorder();
  const pass = async (i) => { const rep = await runChecks({ rpc, cfg, names: ["conservation"], state, opts: { retrySleepMs: 0, deepEvery: 1 } }); await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated }); };
  await pass(0); rpc.set(VAULT, tokenBytes({ amount: ids.V + 7n }), TOKEN_PROGRAM); await pass(1); await pass(2);
  rpc.set(VAULT, tokenBytes({ amount: ids.V + 10n }), TOKEN_PROGRAM); await pass(3); await pass(4);
  assert.deepEqual(sent, ["FIRING:CONS_SURPLUS_DECREASED", "RESOLVED:CONS_SURPLUS_DECREASED"], sent.join());
});

// ================================================================ reviewer's surviving mutants N1m..N4m
test("N1m (reviewer): after a transport failure the endpoint's genesis is asked for again before it is trusted again", async () => {
  let phase = 0; const seen = [];
  const fetch = async (url, init) => {
    const { method } = JSON.parse(init.body); seen.push(`${phase}:${method}`);
    if (phase === 1) throw new Error("connection reset");
    const result = method === "getGenesisHash" ? (phase === 0 ? "GENESIS" : "OTHER") : { context: { slot: 1 }, value: null };
    return { ok: true, status: 200, json: async () => ({ jsonrpc: "2.0", id: 1, result }) };
  };
  const c = new RpcClient(["https://a.example"], { fetch, retries: 0, backoffMs: 0, expectGenesis: "GENESIS" });
  await c.getAccount(DEX); phase = 1; await assert.rejects(c.getAccount(DEX), /connection reset/); phase = 2;
  await assert.rejects(c.getAccount(DEX), /another cluster/, "it came back as another cluster: it must not be read from");
  assert.ok(seen.includes("2:getGenesisHash"));
});
test("N2m (reviewer): a RESOLVED that no sink accepted does not clear the alert; it is retried", async () => {
  let up = true, attempts = 0; const state = {};
  const router = new AlertRouter({ sinks: [{ name: "p", role: "primary", send: async (m) => { if (m.kind === "RESOLVED") { attempts++; if (!up) throw new Error("sink p failed: HTTP 500"); } } }], state, config: configFromEnv({}) });
  await router.process([R("CRIT")], T0); up = false;
  await router.process([], T0 + MIN); await router.process([], T0 + 2 * MIN); assert.equal(router.lastFailed, 1);
  assert.equal(Object.values(state.alerts)[0].active, true, "still active: the operator was never told it cleared");
  await router.process([], T0 + 3 * MIN); assert.ok(attempts >= 2, "retried on the next pass");
  up = true; await router.process([], T0 + 4 * MIN); assert.equal(router.lastFailed, 0); assert.ok(!Object.values(state.alerts)[0]?.active);
});
test("N3m (reviewer): an ESCALATED that no sink accepted is not marked escalated and is retried", async () => {
  let up = false, attempts = 0; const state = {};
  const router = new AlertRouter({ sinks: [{ name: "p", role: "primary", send: async (m) => { if (m.kind === "ESCALATED") { attempts++; if (!up) throw new Error("sink p failed: HTTP 500"); } } }], state, config: configFromEnv({}) });
  await router.process([R("CRIT")], T0);
  await router.process([R("CRIT")], T0 + 31 * MIN); assert.equal(attempts, 1); assert.equal(router.lastFailed, 1); assert.equal(Object.values(state.alerts)[0].escalatedAt, undefined);
  await router.process([R("CRIT")], T0 + 32 * MIN); assert.equal(attempts, 2, "tried again on the next pass");
  up = true; await router.process([R("CRIT")], T0 + 33 * MIN); assert.equal(router.lastFailed, 0); assert.ok(Object.values(state.alerts)[0].escalatedAt);
});
test("N4m (reviewer): CONS_VAULT_MISSING is incomplete: the check did not run, so CONS_VAULT_SHORT / CONS_SUM stay active", async () => {
  const { rpc, ids } = healthyStack(); const cfg = manifestFor(), { sent, router } = recorder();
  rpc.set(VAULT, tokenBytes({ amount: ids.V - 4n }), TOKEN_PROGRAM);
  const pass = async (i) => { const rep = await runChecks({ rpc, cfg, names: ["conservation"], state: {}, opts: { retrySleepMs: 0 } }); await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated }); return rep; };
  await pass(0); rpc.del(VAULT);
  for (let i = 1; i <= 5; i++) { const rep = await pass(i); const m = rep.results.find((r) => r.code === "CONS_VAULT_MISSING"); assert.ok(m?.data.incomplete, "flagged incomplete"); assert.ok(!rep.ran.includes("conservation")); }
  assert.deepEqual(sent.filter((s) => s.startsWith("RESOLVED")), [], sent.join());
});

// ================================================================ N8: a market missing from getProgramAccounts
test("N8: a market that disappears from the getProgramAccounts answer keeps its price alert (WARN PRICE_MARKET_VANISHED, no RESOLVED)", async () => {
  const { rpc, ids } = healthyStack(); const cfg = manifestFor(), state = {}, { sent, router } = recorder();
  const m2 = (age) => marketBytes({ id: 2n, lastOracleSlot: rpc.slot - BigInt(age), maxStaleness: 600n, insurance: 10n, realizedPool: 3n, rewardAccrued: 2n, buffer: 3n, oiLong: 50n, oiShort: 50n });
  const pass = async (i) => { const rep = await runChecks({ rpc, cfg, names: ["freshness"], state, opts: {} }); await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated }); return rep; };
  rpc.set(ids.M2, m2(700), CORE); await pass(0); assert.deepEqual(sent, ["FIRING:PRICE_STALE_PAST_MAX"]);
  rpc.del(ids.M2); // filtered out of the answer
  for (let i = 1; i <= 6; i++) { const rep = await pass(i); assert.ok(rep.results.some((r) => r.code === "PRICE_MARKET_VANISHED" && r.severity === "WARN"), `pass ${i}`); }
  assert.deepEqual(sent.filter((s) => s.startsWith("RESOLVED")), [], sent.join());
  rpc.set(ids.M2, m2(10), CORE); await pass(7); await pass(8); assert.ok(sent.includes("RESOLVED:PRICE_STALE_PAST_MAX"), "back and fresh: resolved by a pass that really looked");
  // a market that merely stopped being ACTIVE (wind-down) is not "vanished"
  rpc.set(ids.M2, marketBytes({ id: 2n, status: 2, lastOracleSlot: rpc.slot - 10n, maxStaleness: 600n, insurance: 10n, realizedPool: 3n, rewardAccrued: 2n, buffer: 3n, oiLong: 50n, oiShort: 50n }), CORE);
  assert.ok(!(await pass(9)).results.some((r) => r.code === "PRICE_MARKET_VANISHED"));
});

// ================================================================ N7: no genesisHash
test("N7: a manifest without genesisHash and a non-loopback rpc url is refused unless --cluster supplies the genesis", async () => {
  const { resolveGenesis } = await import("../lib/genesis.mjs");
  const urls = ["https://rpc.example"];
  assert.throws(() => resolveGenesis({ manifestGenesis: null, cluster: undefined, urls }), /no genesisHash/);
  assert.throws(() => resolveGenesis({ manifestGenesis: null, cluster: undefined, urls: ["http://127.0.0.1:8899", "https://rpc.example"] }), /no genesisHash/, "one non-loopback url is enough");
  assert.equal(resolveGenesis({ manifestGenesis: null, cluster: "devnet", urls }), GENESIS.devnet);
  assert.equal(resolveGenesis({ manifestGenesis: null, cluster: "mainnet-beta", urls }), GENESIS["mainnet-beta"]);
  assert.equal(resolveGenesis({ manifestGenesis: GENESIS.devnet, cluster: undefined, urls }), GENESIS.devnet);
  assert.throws(() => resolveGenesis({ manifestGenesis: GENESIS.devnet, cluster: "mainnet-beta", urls }), /another cluster/);
  assert.equal(resolveGenesis({ manifestGenesis: null, cluster: undefined, urls: ["http://127.0.0.1:28899", "http://localhost:8899"] }), null, "a local validator has no well-known genesis");
  assert.throws(() => resolveGenesis({ manifestGenesis: null, cluster: "localnet", urls }), /loopback/);
  assert.throws(() => resolveGenesis({ manifestGenesis: null, cluster: "mainet", urls }), /unknown --cluster/);
});
test("N7 (real CLI): no genesisHash + non-loopback rpc exits 64 before any request; --cluster mismatching the manifest exits 64", async () => {
  const noGen = baseManifest({});
  const r = await spawnAsync(process.execPath, [path.join(OPS, "monitor/check.mjs"), "--manifest", noGen, "--rpc", "https://203.0.113.9:8899", "--once"], cliEnv({}));
  assert.equal(r.status, 64, r.stdout + r.stderr); assert.match(r.stderr, /no genesisHash/);
  const mism = baseManifest({ genesisHash: GENESIS.devnet });
  const r2 = await spawnAsync(process.execPath, [path.join(OPS, "monitor/check.mjs"), "--manifest", mism, "--rpc", "https://203.0.113.9:8899", "--cluster", "mainnet-beta", "--once"], cliEnv({}));
  assert.equal(r2.status, 64); assert.match(r2.stderr, /another cluster/);
  const r3 = await spawnAsync(process.execPath, [path.join(OPS, "monitor/check.mjs"), "--manifest", noGen, "--rpc", "https://203.0.113.9:8899", "--once"], cliEnv({ MONITOR_CLUSTER: "nonsense" }));
  assert.equal(r3.status, 64); assert.match(r3.stderr, /unknown --cluster/);
});

// ================================================================ N9: RPC_FAILOVER in cron mode
function cronFetch(log) {
  return async (url, init) => {
    const { method, params } = JSON.parse(init.body); log.push(`${new URL(url).hostname}:${method}`);
    if (url.includes("dead.example")) throw new Error("connect ECONNREFUSED");
    const now = Math.floor(Date.now() / 1000);
    const result = method === "getGenesisHash" ? "GENESIS" : method === "getAccountInfo" ? { context: { slot: 5000 }, value: { data: [clockBytes(5000, now).toString("base64"), "base64"], owner: "Sysvar", lamports: 1, executable: false } } : null;
    void params; return { ok: true, status: 200, json: async () => ({ jsonrpc: "2.0", id: 1, result }) };
  };
}
test("N9: with a permanently dead primary every --once pass (a fresh process each time) is WARN RPC_FAILOVER, so it pages after 2 passes", async () => {
  const state = {}, { sent, router } = recorder(state), log = [];
  for (let i = 0; i < 4; i++) {
    const rpc = new RpcClient(["https://dead.example", "https://ok.example"], { fetch: cronFetch(log), retries: 0, backoffMs: 0, expectGenesis: "GENESIS" }); // new process: starts on the primary
    const rep = await runChecks({ rpc, cfg: manifestFor(), names: [], state, opts: {} });
    assert.ok(rep.results.some((r) => r.code === "RPC_FAILOVER" && r.severity === "WARN"), `pass ${i}`);
    await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated });
  }
  assert.deepEqual(sent, ["FIRING:RPC_FAILOVER"], sent.join());
});
test("N9: a long-running monitor that stays on the fallback keeps warning (no new failover happens in later passes)", async () => {
  const log = [], rpc = new RpcClient(["https://dead.example", "https://ok.example"], { fetch: cronFetch(log), retries: 0, backoffMs: 0, expectGenesis: "GENESIS" });
  for (let i = 0; i < 3; i++) assert.ok((await runChecks({ rpc, cfg: manifestFor(), names: [], state: {}, opts: {} })).results.some((r) => r.code === "RPC_FAILOVER"), `pass ${i}`);
  const healthy = new RpcClient(["https://ok.example"], { fetch: cronFetch(log), retries: 0, backoffMs: 0, expectGenesis: "GENESIS" });
  assert.ok(!(await runChecks({ rpc: healthy, cfg: manifestFor(), names: [], state: {}, opts: {} })).results.some((r) => r.code === "RPC_FAILOVER"));
});

// ================================================================ N10 / N11: halt tool
test("N10 (real CLI): the plan and the signature are on stdout before the confirmation poll ends; Ctrl-C after the send still shows them", async (t) => {
  const w = world(dir, G); w.rpc.wantHalt = true; w.rpc.noConfirm = true; // the tx lands but the status never confirms: the tool polls
  const S = await serveWorld(w); t.after(() => S.server.close());
  const p = spawn(process.execPath, [path.join(OPS, "tools/halt-relay.mjs"), "--manifest", w.mf, "--rpc", S.url, "--cluster", "devnet", "--cfg", w.ids.RELAY, "--send", "--keypair", G.file], { stdio: ["ignore", "pipe", "pipe"] });
  let out = ""; const done = new Promise((r) => p.on("close", (code, sig) => r({ code, sig })));
  await new Promise((resolve, reject) => { const to = setTimeout(() => reject(new Error(`no "confirming" line after 10 s; stdout so far: ${out}`)), 10_000); p.stdout.on("data", (d) => { out += d; if (/"event":"confirming"/.test(out)) { /* the line after "sent": waiting for "sent" alone raced the next write on a slow runner */ clearTimeout(to); resolve(); } }); });
  p.kill("SIGINT"); const { sig } = await done;
  assert.equal(sig, "SIGINT"); assert.equal(w.rpc.sent.length, 1);
  const events = out.trim().split("\n").map((l) => JSON.parse(l)).map((e) => e.event);
  assert.deepEqual(events, ["plan", "simulate", "sending", "sent", "confirming"]); assert.match(out, /"signature":"SIG1"/);
});
test("N11: --all refuses (exit 3) when the manifest has a bad Dex entry, and says which", async () => {
  const w = world(dir, G, { manifestExtra: { singletons: { launcherGated: { dex: "not-a-pubkey" } } } });
  const r = await haltRun(["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--all"], {}, { rpc: w.rpc, pollMs: 0 });
  assert.equal(r.code, 3, JSON.stringify(r)); assert.match(r.refused, /singletons\.launcherGated\.dex/); assert.equal(w.rpc.sims.length, 0);
  const one = await haltRun(["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--cfg", w.ids.RELAY], {}, { rpc: w.rpc, pollMs: 0 });
  assert.equal(one.code, 0, "naming the relay explicitly does not depend on the Dex list");
});

// ================================================================ N6: runbooks say what the halt does
const read = (f) => fs.readFileSync(path.join(OPS, f), "utf8");
test("N6: README, RB-3, RB-4 and ALERTS.md no longer claim that a halt makes the market reduce-only or stops new risk", () => {
  const readme = read("runbooks/README.md"), rb3 = read("runbooks/RB-3-conservation-violation.md"), rb4 = read("runbooks/RB-4-halt-feedrelay.md"), rb6 = read("runbooks/RB-6-rpc-outage.md"), al = read("ALERTS.md");
  assert.doesNotMatch(readme, /While `age <= maxStaleness` the market is reduce-only/);
  assert.doesNotMatch(rb4, /reduce-only until `maxStaleness`/); assert.doesNotMatch(rb4, /Within `maxStaleness` slots:[^\n]*opens are refused/); assert.doesNotMatch(rb4, /Opening is disabled/);
  assert.doesNotMatch(rb3, /stops new risk/);
  for (const [name, txt] of [["README", readme], ["RB-3", rb3], ["RB-4", rb4]]) assert.match(txt, /does \*\*not\*\* make the market reduce-only/, name);
  for (const [name, txt] of [["README", readme], ["RB-4", rb4]]) { assert.match(txt, /106/, name); assert.match(txt, /Kernels\.lean/, name); }
  assert.match(rb4, /what the operator must do in that window|In that window/i);
  assert.match(al, /stdout is a log/); assert.match(rb6, /does not yet|marks .* chain checks|treated as unknown/i);
});

test("an answer with neither result nor error is a failed read (retried on the next endpoint), never data", async () => {
  const seen = [];
  const fetch = async (url, init) => {
    const { method } = JSON.parse(init.body); seen.push(`${new URL(url).host}:${method}`);
    if (method === "getGenesisHash") return { ok: true, status: 200, json: async () => ({ jsonrpc: "2.0", id: 1, result: "GENESIS" }) };
    if (url.includes("empty")) return { ok: true, status: 200, json: async () => ({ jsonrpc: "2.0", id: 1 }) };
    return { ok: true, status: 200, json: async () => ({ jsonrpc: "2.0", id: 1, result: { context: { slot: 9 }, value: [] } }) };
  };
  const c = new RpcClient(["https://empty.example", "https://ok.example"], { fetch, retries: 0, backoffMs: 0, expectGenesis: "GENESIS" });
  const r = await c.getProgramAccounts("PROG");
  assert.deepEqual(r.accounts, []); assert.equal(r.slot, 9n);
  assert.ok(seen.includes("empty.example:getProgramAccounts") && seen.includes("ok.example:getProgramAccounts"), seen.join());
  const only = new RpcClient(["https://empty.example"], { fetch, retries: 0, backoffMs: 0, expectGenesis: "GENESIS" });
  await assert.rejects(only.getProgramAccounts("PROG"), /answer without a result/);
});
