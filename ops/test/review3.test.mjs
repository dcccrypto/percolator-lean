// Review round 3 (reports/recheck2-monitor.md, head 58cf8f3a): one test per finding. Every test here FAILS on 58cf8f3a and passes after the fix,
// except X1 (the heartbeat redirect guard was already right; the test pins it so the surviving mutant dies).
//   NEW-1 stale snapshot behind a fresh Clock (L1, L2, L3)   NEW-2 RB-8 and every other "halt stops trading" claim
//   U1 latch vs shortfall, U2 --ack-surplus scope/expiry, U3 lost state file, S8 dead primary sink, S7 whitespace secret,
//   V2 source subject, G1 loopback genesis pin, H6 uncovered markets, L9/L10 runbook gaps, D3 CONS_READ_ERROR, X1/X5 surviving mutants.
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { execFile } from "node:child_process";
import { run as haltRun, GENESIS } from "../tools/halt-relay.mjs";
import { RpcClient, CLOCK_SYSVAR } from "../lib/rpc.mjs";
import { runChecks } from "../monitor/check.mjs";
import { AlertRouter, configFromEnv, sinksFromEnv, sinkConfigProblems, hasRealSink, sendHeartbeat } from "../monitor/alerts.mjs";
import { kb, healthyStack, manifestFor, dexBytes, tokenBytes, relayBytes, pythBytes, marketBytes, key, CORE, DEX, VAULT, RELAYP, TOKEN_PROGRAM, FakeRpc } from "./helpers.mjs";
import { newKeypair, world, serveWorld } from "./haltworld.mjs";

const OPS = new URL("..", import.meta.url).pathname;
const dir = fs.mkdtempSync(path.join(os.tmpdir(), "review3-"));
const MIN = 60_000, T0 = Date.parse("2026-12-21T00:00:00Z");
const G = newKeypair(dir, "guardian");
const spawnAsync = (cmd, args, env) => new Promise((res) => execFile(cmd, args, { encoding: "utf8", env }, (err, stdout, stderr) => res({ status: err ? (err.code ?? 1) : 0, stdout, stderr })));
const listen = (handler) => new Promise((r) => { const server = http.createServer(handler); server.listen(0, "127.0.0.1", () => r({ server, port: server.address().port, url: `http://127.0.0.1:${server.address().port}` })); });
const R = (sev, code = "CONS_VAULT_SHORT", subject = "dex:abc", check = "conservation") => ({ check, code, severity: sev, subject, reason: "bad", data: {} });
const recorder = (state = {}, sinks = null, cfgEnv = {}) => { const sent = []; const router = new AlertRouter({ sinks: sinks ?? [{ name: "p", role: "primary", send: async (m) => sent.push(`${m.kind}:${m.code}`) }], state, config: configFromEnv(cfgEnv) }); return { sent, router, state }; };
const baseManifest = (extra = {}) => { const f = path.join(dir, `m-${Math.random().toString(16).slice(2)}.json`); fs.writeFileSync(f, JSON.stringify({ schema: "percolator-lean-stack/1", genesisHash: "GENESIS", dex: DEX, programs: { percolator: { id: CORE }, feed_relay: { id: RELAYP } }, ...extra })); return f; };
const cliEnv = (extra) => ({ PATH: process.env.PATH, ...extra });
const OPT = { retrySleepMs: 0, deepEvery: 1 };

/** a client whose Clock comes from `clockRpc` and everything else from `dataRpc`: a load-balanced url, or a failover in the middle of a pass */
const split = (clockRpc, dataRpc) => new Proxy(dataRpc, { get: (t, p) => (p === "getClock" ? clockRpc.getClock.bind(clockRpc) : typeof t[p] === "function" ? t[p].bind(t) : t[p]) });
const shortfall = (rpc, ids) => rpc.set(VAULT, tokenBytes({ amount: ids.V - 5n }), TOKEN_PROGRAM);
const pass = async (rpc, cfg, state, router, i, names = ["conservation"], opts = {}) => {
  const rep = await runChecks({ rpc, cfg, names, state, opts: { ...OPT, ...opts } });
  if (router) await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated });
  return rep;
};

// ================================================================ NEW-1: a fresh Clock plus a stale account snapshot
test("NEW-1 L1: Clock from a current node, accounts from a node 1500 slots behind (a pre-shortfall snapshot): CONS_VAULT_SHORT is NOT resolved", async () => {
  const fresh = healthyStack(), stale = healthyStack(); shortfall(fresh.rpc, fresh.ids);
  stale.rpc.slot = fresh.rpc.slot - 1500n; stale.rpc.ts = fresh.rpc.ts - 600n;
  const cfg = manifestFor(), state = {}, { sent, router } = recorder(state); const reps = [];
  for (let i = 0; i < 5; i++) reps.push(await pass(i === 0 ? fresh.rpc : split(fresh.rpc, stale.rpc), cfg, state, router, i));
  assert.deepEqual(sent.filter((x) => !x.includes("CONS_STALE_SNAPSHOT")), ["FIRING:CONS_VAULT_SHORT"], sent.join()); // (the stale-snapshot WARN itself pages after 2 passes: good)
  assert.ok(!sent.some((x) => x.startsWith("RESOLVED")), sent.join());
  for (const rep of reps.slice(1)) {
    assert.ok(!rep.ran.includes("conservation"), "a pass whose accounts are 1500 slots behind the Clock did not look at the subject");
    assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" || r.code === "CONS_STALE_SNAPSHOT"), "and says so");
    assert.ok(!rep.results.some((r) => r.code === "CONS_OK"));
  }
});
test("NEW-1 (first pass, no state): accounts far behind the Clock are not evaluated even when no higher slot has been seen yet", async () => {
  const fresh = healthyStack(), stale = healthyStack(); stale.rpc.slot = fresh.rpc.slot - 1500n; stale.rpc.ts = fresh.rpc.ts - 600n;
  const rep = await pass(split(fresh.rpc, stale.rpc), manifestFor(), {}, null, 0);
  assert.ok(!rep.ran.includes("conservation")); assert.ok(rep.results.some((r) => r.code === "CONS_STALE_SNAPSHOT" && r.data.incomplete)); assert.ok(!rep.results.some((r) => r.code === "CONS_OK"));
});
test("NEW-1 L3: a snapshot slightly older than a snapshot already seen (inside the lag bound) is never newer data: no RESOLVED, and the data slot only moves forward", async () => {
  const fresh = healthyStack(), stale = healthyStack(); shortfall(fresh.rpc, fresh.ids);
  const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  await pass(fresh.rpc, cfg, state, router, 0); // slot 2000, shortfall
  fresh.rpc.tick(5n); stale.rpc.slot = fresh.rpc.slot - 10n; stale.rpc.ts = fresh.rpc.ts; // 1995 < 2000 already seen; only 10 behind the Clock (inside the bound)
  const reps = []; for (let i = 1; i < 5; i++) reps.push(await pass(split(fresh.rpc, stale.rpc), cfg, state, router, i));
  assert.deepEqual(sent.filter((x) => !x.includes("CONS_STALE_SNAPSHOT")), ["FIRING:CONS_VAULT_SHORT"], sent.join()); assert.ok(!sent.some((x) => x.startsWith("RESOLVED")), sent.join());
  assert.ok(reps.every((r) => r.results.some((x) => x.code === "CONS_STALE_SNAPSHOT" && x.severity === "WARN" && x.data.incomplete)), "each such pass is incomplete for that Dex");
  assert.ok(!reps[0].ran.includes("conservation"));
  assert.equal(BigInt(Object.values(state.conservation).find((v) => v && v.lastSlot !== undefined).lastSlot), 2000n, "the highest slot seen is kept");
});
test("NEW-1: accounts a few slots behind the Clock (load-balanced pool jitter) are accepted; the state keeps the highest slot", async () => {
  const fresh = healthyStack(), jitter = healthyStack(); jitter.rpc.slot = fresh.rpc.slot - 4n;
  const cfg = manifestFor(), state = {};
  const rep = await pass(split(fresh.rpc, jitter.rpc), cfg, state, null, 0);
  assert.ok(rep.ran.includes("conservation")); assert.equal(rep.worst, "OK", JSON.stringify(rep.results.filter((r) => r.severity !== "OK")));
});
test("NEW-1 L2: failover in the middle of a pass onto a lagging fallback: no RESOLVED, and the failover is reported in that pass", async (t) => {
  const fresh = world(dir, G), stale = world(dir, G); shortfall(fresh.rpc, fresh.ids); fresh.rpc.genesis = stale.rpc.genesis = "GENESIS";
  stale.rpc.slot = fresh.rpc.slot - 1500n; stale.rpc.ts = fresh.rpc.ts - 600n;
  let flaky = false;
  const B = await serveWorld(stale);
  const A = await serveWorld(fresh, (m, p) => (flaky && !(m === "getGenesisHash" || (m === "getAccountInfo" && p[0] === CLOCK_SYSVAR)) ? { status: 429 } : undefined));
  t.after(() => { A.server.close(); B.server.close(); });
  const cfg = manifestFor(), state = {}, { sent, router } = recorder(state); const reps = [];
  for (let i = 0; i < 4; i++) {
    flaky = i > 0;
    const rpc = new RpcClient([A.url, B.url], { expectGenesis: "GENESIS", retries: 0, backoffMs: 0 }); // cron mode: a new client (a new process) each pass
    reps.push(await runChecks({ rpc, cfg, names: ["conservation"], state, opts: OPT })); await router.process(reps[i].results, T0 + i * MIN, { ran: reps[i].ran, notEvaluated: reps[i].notEvaluated });
  }
  assert.deepEqual(sent.filter((x) => x.includes("CONS_VAULT")), ["FIRING:CONS_VAULT_SHORT"], sent.join()); assert.ok(!sent.some((x) => x.startsWith("RESOLVED")), sent.join());
  for (const rep of reps.slice(1)) assert.ok(rep.results.some((r) => r.code === "RPC_FAILOVER"), "a failover that happens after the Clock read is reported in the same pass");
});
test("NEW-1: a mid-pass failover onto a CURRENT fallback is still reported (RPC_FAILOVER in that pass)", async (t) => {
  const fresh = world(dir, G); fresh.rpc.genesis = "GENESIS";
  let flaky = false;
  const B = await serveWorld(fresh);
  const A = await serveWorld(fresh, (m, p) => (flaky && !(m === "getGenesisHash" || (m === "getAccountInfo" && p[0] === CLOCK_SYSVAR)) ? { status: 503 } : undefined));
  t.after(() => { A.server.close(); B.server.close(); });
  flaky = true;
  const rpc = new RpcClient([A.url, B.url], { expectGenesis: "GENESIS", retries: 0, backoffMs: 0 });
  const rep = await runChecks({ rpc, cfg: manifestFor(), names: ["conservation"], state: {}, opts: OPT });
  assert.ok(rep.results.some((r) => r.code === "RPC_FAILOVER" && r.severity === "WARN"), JSON.stringify(rep.results.filter((r) => r.severity !== "OK").map((r) => r.code)));
});
test("NEW-1 (other checks): a stale snapshot does not resolve RELAY_HALTED either (the state check reads accounts behind the Clock)", async () => {
  const fresh = world(dir, G, { halt: 1, genesis: "GENESIS" }), stale = world(dir, G, { halt: 0, genesis: "GENESIS" }); // (the manifest's genesis: otherwise the pass dies as RPC_WRONG_CLUSTER and proves nothing)
  stale.rpc.slot = fresh.rpc.slot - 1500n; stale.rpc.ts = fresh.rpc.ts - 600n;
  const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  await pass(fresh.rpc, cfg, state, router, 0, ["state"]);
  for (let i = 1; i < 5; i++) { const rep = await pass(split(fresh.rpc, stale.rpc), cfg, state, router, i, ["state"]); assert.ok(!rep.ran.includes("state")); }
  assert.ok(sent.includes("FIRING:RELAY_HALTED") && !sent.some((x) => x.startsWith("RESOLVED")), sent.join());
  const rep = await pass(split(fresh.rpc, stale.rpc), cfg, state, router, 9, ["state"]); assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" && r.subject === "state"), "and the pass says why it did not evaluate");
  assert.ok(!rep.results.some((r) => r.code === "RPC_WRONG_CLUSTER"), "the pass is a stale-read pass, not a wrong-cluster pass");
});

// ================================================================ NEW-2: no runbook says that a halt stops trading
const FILES = (d) => fs.readdirSync(path.join(OPS, d), { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? (["node_modules", "evidence"].includes(e.name) ? [] : FILES(path.join(d, e.name))) : [path.join(d, e.name)]));
const read = (f) => fs.readFileSync(path.join(OPS, f), "utf8");
test("NEW-2: no file under ops/ (runbooks, alerts doc, tool and drill text) claims that a halt stops trading, stops new risk, or caps a stolen key at a halt", () => {
  const files = FILES(".").filter((f) => /\.(md|mjs|ts|sh|example|yml|service|plist)$/.test(f) && !f.startsWith("test/"));
  const bad = [
    [/halt\/un-halt trading/i, null], [/no more damage than/i, null], [/realistic damage is a halt/i, null], [/only action the guardian has/i, null],
    [/stops? new risk/i, /\bnot\b|\*\*not\*\*/], [/opening is disabled/i, /never write|do not tell users|wind-down since|in wind-down|Never write/i],
    [/halt (the )?trading|trading is (halted|paused|stopped)|pause trading|stop trading/i, /never write|\bnot\b|\*\*not\*\*/i],
  ];
  const hits = [];
  for (const f of files) for (const [n, line] of read(f).split("\n").entries()) for (const [re, allow] of bad) if (re.test(line) && !(allow && allow.test(line))) hits.push(`${f}:${n + 1}: ${line.trim().slice(0, 140)}`);
  assert.deepEqual(hits, []);
});
test("NEW-2: RB-8 says what a stolen guardian key really does: freeze the mark, trade against it, unliquidated positions, and tells on call what to watch", () => {
  const rb8 = read("runbooks/RB-8-compromised-key.md"), row = rb8.split("\n").find((l) => l.startsWith("| FeedRelay guardian")) ?? "";
  assert.match(row, /freeze/i); assert.match(row, /frozen/i); assert.match(row, /anyone|attacker/i);
  assert.match(rb8, /liquidat/i); assert.match(rb8, /maxStaleness/); assert.match(rb8, /STATE_OI/); assert.match(rb8, /oiLong/); assert.match(rb8, /CONS_/); assert.match(rb8, /bad debt|buffer|insurance/i);
  assert.match(rb8, /catch(es)? up/i, "the holder chooses when the mark catches up");
  assert.doesNotMatch(rb8, /halt\/un-halt trading/); assert.doesNotMatch(rb8, /no more damage than|realistic damage is a halt/);
  // the upgrade-authority and bad-deploy steps must not rely on a halt as containment either
  const step2 = rb8.split("\n").find((l) => l.startsWith("2. **Upgrade authority")) ?? "";
  assert.doesNotMatch(step2, /halt all relays \(RB-4\) at once/); assert.match(step2, /does not stop trading|no on-chain pause/i);
  const rb9 = read("runbooks/RB-9-bad-deploy.md"); assert.doesNotMatch(rb9, /and stop new risk if not/); assert.match(rb9, /does not stop trading|no on-chain pause/i);
});

// ================================================================ U1: the surplus latch is kept while the vault is short too
test("U1: a surplus decrease that turns into a vault shortfall does NOT send RESOLVED CONS_SURPLUS_DECREASED while CONS_VAULT_SHORT fires", async () => {
  const { rpc, ids } = healthyStack({ surplus: 10n }); const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  await pass(rpc, cfg, state, router, 0);
  rpc.set(VAULT, tokenBytes({ amount: ids.V + 7n }), TOKEN_PROGRAM); rpc.tick(5n); await pass(rpc, cfg, state, router, 1); await pass(rpc, cfg, state, router, 2);
  rpc.set(VAULT, tokenBytes({ amount: ids.V - 1n }), TOKEN_PROGRAM);
  for (let i = 3; i < 8; i++) { rpc.tick(5n); await pass(rpc, cfg, state, router, i); }
  assert.ok(sent.includes("FIRING:CONS_SURPLUS_DECREASED") && sent.includes("FIRING:CONS_VAULT_SHORT"), sent.join());
  assert.ok(!sent.includes("RESOLVED:CONS_SURPLUS_DECREASED"), sent.join());
});

test("U2: an acknowledgement does not swallow a decrease that is a vault SHORTFALL (the baseline is not lowered to 0 behind CONS_VAULT_SHORT)", async () => {
  const { rpc, ids } = healthyStack({ surplus: 10n }); const cfg = manifestFor(), state = {};
  const go = (ack) => runChecks({ rpc, cfg, names: ["conservation"], state, opts: { ...OPT, ackSurplus: ack } });
  await go([]); rpc.set(VAULT, tokenBytes({ amount: ids.V - 1n }), TOKEN_PROGRAM); rpc.tick(5n);
  const rep = await go([`${DEX}:0`]);
  assert.ok(rep.results.some((r) => r.code === "CONS_VAULT_SHORT")); assert.ok(rep.results.some((r) => r.code === "CONS_SURPLUS_DECREASED" && r.severity === "CRIT"));
  assert.ok(!rep.results.some((r) => r.code === "CONS_SURPLUS_ACKED")); assert.equal(state.conservation[DEX].surplus, "10", "baseline untouched");
});

// ================================================================ U2: --ack-surplus is bound to a value, one-shot, and per Dex
const DEX2 = key("dex-2");
test("U2 (X5): acknowledging ONE Dex leaves another Dex's decrease CRIT; the ack is bound to the value it names", async () => {
  const { findProgramAddress } = await import("../lib/pda.mjs"); const { b58decode } = await import("../lib/base58.mjs");
  const s = healthyStack({ surplus: 10n }); const vault2 = findProgramAddress([Buffer.from("dvlt"), b58decode(DEX2)], CORE)[0];
  s.rpc.set(DEX2, dexBytes({ C: 0n, I: 0n, R: 0n, F: 0n, B: 0n, V: 0n, vault: vault2 }), CORE); s.rpc.set(vault2, tokenBytes({ amount: 10n }), TOKEN_PROGRAM);
  const cfg = manifestFor({ monitor: { dexes: [DEX2] } }), state = {};
  const go = (ack) => runChecks({ rpc: s.rpc, cfg, names: ["conservation"], state, opts: { ...OPT, ackSurplus: ack } });
  await go([]);
  s.rpc.set(VAULT, tokenBytes({ amount: s.ids.V + 7n }), TOKEN_PROGRAM); s.rpc.set(vault2, tokenBytes({ amount: 7n }), TOKEN_PROGRAM); s.rpc.tick(5n); // surplus: dex1 10 -> 7, dex2 10 -> 7 (the SAME value: only the Dex in the ack is acknowledged)
  const rep = await go([`${DEX}:7`]);
  const by = (code) => rep.results.filter((r) => r.code === code).map((r) => r.subject);
  assert.equal(by("CONS_SURPLUS_ACKED").length, 1, JSON.stringify(rep.results.filter((r) => /SURPLUS/.test(r.code)).map((r) => `${r.code} ${r.subject}`)));
  assert.equal(by("CONS_SURPLUS_DECREASED").length, 1, "the other Dex was not acknowledged");
  assert.ok(by("CONS_SURPLUS_DECREASED")[0].includes(DEX2.slice(0, 8)));
  // a NEW decrease after the ack (7 -> 2) is not covered by an ack for 7
  s.rpc.set(VAULT, tokenBytes({ amount: s.ids.V + 2n }), TOKEN_PROGRAM); s.rpc.tick(5n);
  const rep2 = await go([`${DEX}:7`]);
  assert.ok(rep2.results.some((r) => r.code === "CONS_SURPLUS_DECREASED" && r.data.dex === DEX && r.severity === "CRIT"), "an ack names the value it acknowledges; a later loss is a new alert");
  assert.ok(!rep2.results.some((r) => r.code === "CONS_SURPLUS_ACKED" && r.data.dex === DEX));
});
test("U2: ack'ed surplus decrease pages (CONS_SURPLUS_ACKED is delivered on the first pass, not the second)", async () => {
  const { sent, router } = recorder();
  await router.process([R("WARN", "CONS_SURPLUS_ACKED", "dex:abc")], T0); assert.deepEqual(sent, ["FIRING:CONS_SURPLUS_ACKED"]);
  const r2 = recorder(); await r2.router.process([R("WARN", "PRICE_AGE_WARN")], T0); assert.deepEqual(r2.sent, [], "other WARNs still need two passes");
});
test("U2 (real CLI): --ack-surplus is refused with --interval, without --state-file, in the old DEX/all form, and for a Dex that is not in the manifest (exit 64)", async () => {
  const mf = baseManifest(), st = path.join(dir, "ack-state.json"), base = [path.join(OPS, "monitor/check.mjs"), "--manifest", mf, "--rpc", "http://127.0.0.1:1"];
  const cases = [
    [[...base, "--once", "--state-file", st, "--ack-surplus", "all"], /DEX:SURPLUS/],
    [[...base, "--once", "--state-file", st, "--ack-surplus", DEX], /DEX:SURPLUS/],
    [[...base, "--once", "--ack-surplus", `${DEX}:5`], /state-file/],
    [[...base, "--interval", "30", "--state-file", st, "--ack-surplus", `${DEX}:5`], /one-shot|once/i],
    [[...base, "--once", "--state-file", st, "--ack-surplus", `${key("not-in-manifest")}:5`], /not (one of|in) the manifest/i],
    [[...base, "--once", "--state-file", st, "--ack-surplus", `${DEX}:-5`], /DEX:SURPLUS/],
  ];
  for (const [args, re] of cases) { const r = await spawnAsync(process.execPath, args, cliEnv({})); assert.equal(r.status, 64, `${args.slice(5).join(" ")}: ${r.stdout}${r.stderr}`); assert.match(r.stderr, re); }
});

// ================================================================ U3: a lost state file pages at once
test("U3: after the state file is lost or corrupt, the next pass pages immediately (MONITOR_NO_STATE is not a 2-pass WARN)", async () => {
  const { rpc } = healthyStack(); const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  const rep = await runChecks({ rpc, cfg, names: ["conservation"], state, opts: { ...OPT, stateStatus: "missing", requireState: true } });
  assert.ok(rep.results.some((r) => r.code === "MONITOR_NO_STATE")); await router.process(rep.results, T0, { ran: rep.ran, notEvaluated: rep.notEvaluated });
  assert.ok(sent.includes("FIRING:MONITOR_NO_STATE"), `paged on the first pass: ${sent.join()}`);
  const c = recorder(); const rep2 = await runChecks({ rpc, cfg, names: ["conservation"], state: {}, opts: { ...OPT, stateStatus: "corrupt", requireState: true } }); await c.router.process(rep2.results, T0, { ran: rep2.ran });
  assert.ok(c.sent.includes("FIRING:MONITOR_NO_STATE"));
});

// ================================================================ S8: a dead primary sink must not hide a CRIT from a healthy escalation sink
const sink = (name, role, ok, log) => ({ name, role, send: async (m) => { if (!ok) throw new Error(`sink ${name} failed: HTTP 401`); log.push(`${name}:${m.kind}`); } });
test("S8: a CRIT whose primary sink is dead is delivered to the escalation sink at once; the pass is still reported degraded", async () => {
  const log = [], router = new AlertRouter({ sinks: [sink("webhook", "primary", false, log), sink("webhook-escalation", "escalation", true, log)], state: {}, config: configFromEnv({}) });
  await router.process([R("CRIT")], T0);
  assert.deepEqual(log, ["webhook-escalation:FIRING"]); assert.equal(router.lastFailed, 0, "somebody was paged"); assert.equal(router.lastDegraded, 1, "but a primary sink is dead: the pass is reported failed (/fail)");
  const alertRec = Object.values(router.state.alerts)[0]; assert.equal(alertRec.sentSev, "CRIT");
  // a WARN is not escalated to the escalation sink just because the primary is dead
  const l2 = [], r2 = new AlertRouter({ sinks: [sink("webhook", "primary", false, l2), sink("webhook-escalation", "escalation", true, l2)], state: {}, config: configFromEnv({ ALERT_CONFIRM_WARN: "1" }) });
  await r2.process([R("WARN", "PRICE_AGE_WARN")], T0); assert.deepEqual(l2, []); assert.equal(r2.lastFailed, 1);
});
test("S8: an escalation-only sink configuration is not a real sink set; --alerts refuses to start (64)", async () => {
  const sinks = sinksFromEnv({ ALERT_WEBHOOK_ESCALATION_URL: "http://127.0.0.1:9/esc" }); assert.equal(hasRealSink(sinks), false);
  const r = await spawnAsync(process.execPath, [path.join(OPS, "monitor/check.mjs"), "--manifest", baseManifest(), "--rpc", "http://127.0.0.1:1", "--once", "--alerts"], cliEnv({ ALERT_WEBHOOK_ESCALATION_URL: "http://127.0.0.1:9/esc" }));
  assert.equal(r.status, 64, r.stdout + r.stderr); assert.match(r.stderr, /primary/);
});

// ================================================================ S7: whitespace-only secrets
test("S7: a whitespace-only secret env var is a configuration problem, not a silently dropped sink", () => {
  const env = { ALERT_WEBHOOK_URL: "   ", ALERT_SLACK_WEBHOOK: "https://hooks.example/x" };
  assert.deepEqual(sinksFromEnv(env).map((s) => s.name), ["slack"]);
  assert.match(sinkConfigProblems(env).join(), /ALERT_WEBHOOK_URL is set but empty/);
  assert.match(sinkConfigProblems({ ALERT_TELEGRAM_TOKEN: "t", ALERT_TELEGRAM_CHAT_ID: "  " }).join(), /chat id/i);
});

// ================================================================ X1: the heartbeat does not follow a redirect
test("X1: a heartbeat url that answers 302 is not a sent heartbeat (and the redirect target gets nothing)", async (t) => {
  const B = await listen((q, res) => { q.resume(); B.hits = (B.hits ?? 0) + 1; res.end("ok"); });
  const A = await listen((q, res) => { q.resume(); res.statusCode = 302; res.setHeader("location", `${B.url}/x`); res.end(); });
  t.after(() => { A.server.close(); B.server.close(); });
  const r = await sendHeartbeat({ env: { ALERT_HEARTBEAT_URL: `${A.url}/hb` }, okRun: true });
  assert.equal(r.sent, false); assert.equal(B.hits ?? 0, 0);
});

// ================================================================ V2: a price alert is keyed by its source, whatever the number of relays
test("V2: a stale source shared by 2 relays keeps ONE alert (source-X) when one of the markets leaves the answer; no RESOLVED while it is still stale", async () => {
  const { rpc, ids } = healthyStack(); const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  rpc.set(ids.SRC, pythBytes({ publishTime: rpc.ts - 500n, postedSlot: rpc.slot - 5n }), "PythRecv"); // 500 s old > maxSourceAge 60
  const RELAY2 = key("relay-cfg-2"); rpc.set(RELAY2, relayBytes({ market: ids.M2, source: ids.SRC, marketId: 2n }), RELAYP);
  await pass(rpc, cfg, state, router, 0, ["freshness"]);
  const real = rpc.getProgramAccounts.bind(rpc); rpc.getProgramAccounts = async (p, o) => { const r = await real(p, o); return { ...r, accounts: r.accounts.filter((a) => a.pubkey !== ids.M2 && a.pubkey !== RELAY2) }; };
  for (let i = 1; i < 5; i++) await pass(rpc, cfg, state, router, i, ["freshness"]);
  assert.ok(sent.filter((s) => /RELAY_SOURCE_STALE/.test(s)).length === 1, sent.join());
  assert.ok(!sent.some((s) => s.startsWith("RESOLVED:RELAY_SOURCE")), sent.join());
});
test("V2: with one relay the source alert has the same subject as with two", async () => {
  const { rpc, ids } = healthyStack(); const cfg = manifestFor();
  rpc.set(ids.SRC, pythBytes({ publishTime: rpc.ts - 500n, postedSlot: rpc.slot - 5n }), "PythRecv");
  const one = (await runChecks({ rpc, cfg, names: ["freshness"], state: {}, opts: OPT })).results.find((r) => r.code === "RELAY_SOURCE_STALE");
  rpc.set(key("relay-cfg-2"), relayBytes({ market: ids.M2, source: ids.SRC, marketId: 2n }), RELAYP);
  const two = (await runChecks({ rpc, cfg, names: ["freshness"], state: {}, opts: OPT })).results.find((r) => r.code === "RELAY_SOURCE_STALE");
  assert.equal(one.subject, two.subject); assert.match(one.subject, /^source-/);
});

// ================================================================ G1: loopback endpoints without a genesis are pinned to the first one
test("G1: loopback endpoints with no genesisHash are pinned to the FIRST endpoint's genesis: a fallback on another cluster is refused and never read", async (t) => {
  const A = await serveWorld(world(dir, G, { genesis: "LocalGenesisA11111111111111111111111111111111" }), (m) => (A.down && m !== "getGenesisHash" ? { status: 503 } : undefined));
  const B = await serveWorld(world(dir, G, { genesis: "LocalGenesisB11111111111111111111111111111111" }));
  t.after(() => { A.server.close(); B.server.close(); });
  const rpc = new RpcClient([A.url, B.url], { retries: 0, backoffMs: 0, pinFirst: true, refuseGenesis: { [GENESIS.devnet]: "devnet" } });
  assert.equal(await rpc.call("getGenesisHash"), "LocalGenesisA11111111111111111111111111111111"); assert.equal(rpc.expected, "LocalGenesisA11111111111111111111111111111111");
  A.down = true; // the first endpoint dies; the second is another cluster
  await assert.rejects(rpc.call("getSlot"), /another cluster/);
  assert.ok(!B.log.includes("getSlot"), "the other cluster's endpoint was not read");
  assert.deepEqual(rpc.wrongClusterEndpoints().map((w) => w.genesis), ["LocalGenesisB11111111111111111111111111111111"]);
  // a fallback on the SAME genesis is fine
  const C = await serveWorld(world(dir, G, { genesis: "LocalGenesisA11111111111111111111111111111111" })); t.after(() => C.server.close());
  const r2 = new RpcClient([A.url, C.url], { retries: 0, backoffMs: 0, pinFirst: true }); await r2.call("getGenesisHash"); assert.equal(await r2.call("getGenesisHash"), "LocalGenesisA11111111111111111111111111111111");
  // first endpoint down at the very start: nothing to pin against, so a fallback cannot be verified: refused, not trusted (and not even asked)
  const cB = B.log.length;
  await assert.rejects(new RpcClient(["http://127.0.0.1:1", B.url], { retries: 0, backoffMs: 0, pinFirst: true }).call("getSlot"), /cannot verify/);
  assert.equal(B.log.length, cB, "the fallback was not asked anything either");
});
test("G1 (real CLI): a loopback endpoint that serves a PUBLIC genesis hash needs --cluster to name it (a tunnel to mainnet is not a local validator)", async (t) => {
  const main = world(dir, G, { genesis: GENESIS["mainnet-beta"] }); const A = await serveWorld(main); t.after(() => A.server.close());
  const mf = baseManifest({ genesisHash: undefined });
  const r = await spawnAsync(process.execPath, [path.join(OPS, "monitor/check.mjs"), "--manifest", mf, "--rpc", A.url, "--once", "--format", "json", "--checks", "conservation"], cliEnv({}));
  const j = JSON.parse(r.stdout); assert.equal(r.status, 2); assert.ok(j.results.some((x) => x.code === "RPC_WRONG_CLUSTER" || x.code === "RPC_UNREACHABLE"), r.stdout);
  assert.ok(!A.log.includes("getProgramAccounts"), "nothing was read from it");
  const ok = await spawnAsync(process.execPath, [path.join(OPS, "monitor/check.mjs"), "--manifest", mf, "--rpc", A.url, "--cluster", "mainnet-beta", "--once", "--format", "json", "--checks", "rpc"], cliEnv({}));
  assert.ok(!JSON.parse(ok.stdout).results.some((x) => x.code === "RPC_WRONG_CLUSTER"), ok.stdout);
});

// ================================================================ H6: --all lists the markets it cannot halt
test("H6: --all names the active markets that have no relay in the plan (notCovered), so the operator does not have to infer them", async () => {
  const w = world(dir, G); w.rpc.set(key("m3-winddown"), marketBytes({ id: 3n, status: 1 }), CORE); // a WIND-DOWN market with no relay is not "not covered": nothing to freeze
  const r = await haltRun(["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--all"], {}, { rpc: w.rpc, pollMs: 0 });
  assert.equal(r.code, 0, JSON.stringify(r)); const plan = r.out.find((o) => o.event === "plan");
  assert.deepEqual(plan.notCovered, [w.ids.M2], "market 2 has no FeedRelay: a halt cannot freeze it");
  assert.ok(plan.relays.every((x) => x.market !== w.ids.M2));
});

// ================================================================ L9 / L10: runbook gaps for the halt window
test("L9: RB-3/RB-4 say that --ack-halted is per process (use monitor.expectedHalted for the service); RB-4 4b says where the OI is read", async () => {
  const rb3 = read("runbooks/RB-3-conservation-violation.md"), rb4 = read("runbooks/RB-4-halt-feedrelay.md");
  for (const [n, t] of [["RB-3", rb3], ["RB-4", rb4]]) assert.match(t, /expectedHalted/, n);
  assert.match(rb4, /per process|one process|not persisted/i); assert.match(rb4, /STATE_OI/);
  const { rpc } = healthyStack(); const rep = await runChecks({ rpc, cfg: manifestFor(), names: ["state"], state: {}, opts: OPT });
  const oi = rep.results.find((r) => r.code === "STATE_OI"); assert.ok(oi, "mon --format json carries the per-market open interest");
  assert.deepEqual(oi.data.markets.map((m) => [String(m.marketId), String(m.oiLong), String(m.oiShort)]), [["1", "100", "100"], ["2", "50", "50"]]);
});
test("L10: RB-4 4b tells the Decider what un-halting does to positions opened at the frozen mark, and names RequestAmmExit for owner-operated OracleAmm LPs", () => {
  const rb4 = read("runbooks/RB-4-halt-feedrelay.md"); const b = rb4.slice(rb4.indexOf("4b."), rb4.indexOf("5. Tell users"));
  assert.match(b, /catch(es)?[- ]up/i); assert.match(b, /counterpart|insurance/i); assert.match(b, /frozen mark/i);
  assert.match(rb4, /RequestAmmExit/); assert.match(rb4, /cooldownSlots/);
  assert.doesNotMatch(rb4, /nothing on chain can do that before the window ends\./, "no longer claimed for every case");
  assert.match(read("runbooks/RB-5-wind-down.md"), /notCovered/);
});

// ================================================================ D3: CONS_READ_ERROR does not flap with --deep-every
test("D3: a CONS_READ_ERROR from the portfolio read stays active over the --deep-every skip passes (no FIRING/RESOLVED flapping)", async () => {
  const { rpc } = healthyStack(); const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  const real = rpc.getProgramAccounts.bind(rpc); let failPf = false;
  rpc.getProgramAccounts = async (p, o) => { if (failPf && o.dataSize === 976) throw new Error("portfolio read failed"); return real(p, o); };
  for (let i = 0; i < 12; i++) { failPf = i > 0; rpc.tick(5n); await pass(rpc, cfg, state, router, i, ["conservation"], { deepEvery: 5 }); }
  assert.ok(sent.filter((s) => s === "FIRING:CONS_READ_ERROR").length <= 1, sent.join()); assert.ok(!sent.includes("RESOLVED:CONS_READ_ERROR"), sent.join());
});

test("V2: a market that vanishes from the answer keeps the alert of the source its relay reads (the source alert is keyed by source, not by market)", async () => {
  const { rpc, ids } = healthyStack(); const cfg = manifestFor(), state = {}, { sent, router } = recorder(state);
  rpc.set(ids.SRC, pythBytes({ publishTime: rpc.ts - 500n, postedSlot: rpc.slot - 5n }), "PythRecv"); // the only relay (market 1) reads it
  await pass(rpc, cfg, state, router, 0, ["freshness"]);
  const real = rpc.getProgramAccounts.bind(rpc); rpc.getProgramAccounts = async (p, o) => { const r = await real(p, o); return { ...r, accounts: r.accounts.filter((a) => a.pubkey !== ids.M1 && a.pubkey !== ids.RELAY) }; };
  for (let i = 1; i < 6; i++) await pass(rpc, cfg, state, router, i, ["freshness"]);
  assert.ok(sent.some((x) => x === "FIRING:RELAY_SOURCE_STALE"), sent.join()); assert.ok(!sent.some((x) => x.startsWith("RESOLVED:RELAY_SOURCE")), sent.join());
});

test("S8 (real CLI): a dead primary webhook and a healthy escalation webhook: the CRIT reaches the escalation sink, and the pass is still reported failed (/fail, ok:false)", async (t) => {
  const { rpc: fake } = healthyStack(); fake.set(VAULT, tokenBytes({ amount: 1n }), TOKEN_PROGRAM); // vault short: CRIT
  const chain = await serveWorld({ rpc: fake });
  let primaryHits = 0, escHits = 0;
  const P = await listen((q, res) => { q.resume(); primaryHits++; res.statusCode = 401; res.end("no"); }), E = await listen((q, res) => { q.resume(); escHits++; res.end("ok"); });
  t.after(() => { chain.server.close(); P.server.close(); E.server.close(); });
  const mf = baseManifest(), hb = path.join(dir, "s8-hb.json"), st = path.join(dir, "s8-state.json");
  const r = await spawnAsync(process.execPath, [path.join(OPS, "monitor/check.mjs"), "--manifest", mf, "--rpc", chain.url, "--once", "--format", "json", "--checks", "conservation", "--alerts", "--state-file", st, "--heartbeat-file", hb],
    cliEnv({ ALERT_WEBHOOK_URL: `${P.url}/p`, ALERT_WEBHOOK_ESCALATION_URL: `${E.url}/e` }));
  assert.equal(r.status, 2, r.stdout + r.stderr); assert.ok(primaryHits >= 1 && escHits >= 1, `primary ${primaryHits}, escalation ${escHits}`);
  assert.equal(JSON.parse(fs.readFileSync(hb, "utf8")).ok, false); assert.match(r.stderr, /alert delivery DEGRADED/);
});

test("NEW-1 (integrity): program accounts read far behind the Clock are not evaluated (a pre-upgrade snapshot would clear INTEG_HASH_MISMATCH)", async () => {
  const { normalizeManifest } = await import("../monitor/config.mjs"); const crypto = await import("node:crypto");
  const ELF = Buffer.from("certified-elf-bytes"), sha = crypto.createHash("sha256").update(ELF).digest("hex"), prog = key("prog-i"), pd = key("pd-i");
  const mk = () => { const rpc = new FakeRpc(); const p = Buffer.alloc(36); p.writeUInt32LE(2, 0); Buffer.from(kb("pd-i")).copy(p, 4); const h = Buffer.alloc(45); h.writeUInt32LE(3, 0);
    rpc.set(prog, p, "BPFLoaderUpgradeab1e", { executable: true }); rpc.set(pd, Buffer.concat([h, ELF]), "BPFLoaderUpgradeab1e"); return rpc; };
  const cfg = normalizeManifest({ schema: "percolator-lean-stack/1", genesisHash: "GENESIS", programs: { launcher: { id: prog, sha256: sha, len: ELF.length, upgradeAuthority: null } } });
  const fresh = mk(), stale = mk(); stale.slot = fresh.slot - 1500n; stale.ts = fresh.ts - 600n;
  const ok = await runChecks({ rpc: fresh, cfg, names: ["integrity"], state: {}, opts: OPT }); assert.ok(ok.ran.includes("integrity"), JSON.stringify(ok.results.filter((r) => r.severity !== "OK")));
  const rep = await runChecks({ rpc: split(fresh, stale), cfg, names: ["integrity"], state: {}, opts: OPT });
  assert.ok(!rep.ran.includes("integrity")); assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" && r.subject === "integrity"));
});

void marketBytes;
