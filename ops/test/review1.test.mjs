// Review round 1 (reports/review-monitor.md, head 11abd629): one test per finding. Every test here FAILS on 11abd629 and passes after the fix
// (F1 HTTP failover, F1 genesis re-check, F2 signing, F3 emit, F4 dexes, F5 clock lag, F6 lost alerts, F7 watcher, F8 false RESOLVED, F9 off by one,
// F10 state, F11 vault identity, F12 relay selection, M2 verify, M3 SPL = V - 1) plus lib/pda.mjs vectors.
import { test } from "node:test";
import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { execFile } from "node:child_process";
import { run as haltRun, GENESIS } from "../tools/halt-relay.mjs";
import { b58encode, b58decode } from "../lib/base58.mjs";
import { findProgramAddress, createProgramAddress, isOnCurve } from "../lib/pda.mjs";
import { RpcClient } from "../lib/rpc.mjs";
import { runChecks, loadState } from "../monitor/check.mjs";
import { normalizeManifest } from "../monitor/config.mjs";
import { checkConservation } from "../monitor/checks/conservation.mjs";
import { checkFreshness } from "../monitor/checks/freshness.mjs";
import { checkState } from "../monitor/checks/state.mjs";
import { makeCtx } from "../monitor/ctx.mjs";
import { AlertRouter, configFromEnv, watchHeartbeat } from "../monitor/alerts.mjs";
const CORE_DEVNET = "ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT"; // programs.percolator.id of ~/leanmig/svc/lean-devnet/stack-manifest.public.json (public)
import { healthyStack, manifestFor, dexBytes, tokenBytes, marketBytes, relayBytes, key, CORE, RELAYP, DEX, VAULT, TOKEN_PROGRAM, GUARDIAN } from "./helpers.mjs";

const spawnAsync = (cmd, args, env) => new Promise((res) => execFile(cmd, args, { encoding: "utf8", env }, (err, stdout, stderr) => res({ status: err ? (err.code ?? 1) : 0, stdout, stderr })));
const OPS = new URL("..", import.meta.url).pathname;
const dir = fs.mkdtempSync(path.join(os.tmpdir(), "review1-"));
function newKeypair(name) {
  const { privateKey, publicKey } = crypto.generateKeyPairSync("ed25519");
  const seed = privateKey.export({ format: "der", type: "pkcs8" }).subarray(-32), pub = publicKey.export({ format: "der", type: "spki" }).subarray(-32);
  const f = path.join(dir, `${name}.json`); fs.writeFileSync(f, JSON.stringify([...seed, ...pub])); return { file: f, pub: b58encode(pub) };
}
const G = newKeypair("guardian"), OTHER = newKeypair("other");
const ZERO_SIG = Buffer.alloc(64).toString("hex");
const sigOf = (b64) => Buffer.from(b64, "base64").subarray(1, 65).toString("hex");

// ---------------------------------------------------------------- halt tool world (same shape as halt-relay.test.mjs)
function world({ halt = 0, genesis = GENESIS.devnet } = {}) {
  const { rpc, ids } = healthyStack();
  rpc.genesis = genesis; rpc.sent = []; rpc.sims = [];
  rpc.set(ids.RELAY, relayBytes({ market: ids.M1, source: ids.SRC, halt, guardian: G.pub }), RELAYP);
  const call = rpc.call.bind(rpc);
  rpc.call = async (method, params) => {
    if (method === "getLatestBlockhash") return { value: { blockhash: b58encode(crypto.randomBytes(32)), lastValidBlockHeight: 1 } };
    if (method === "simulateTransaction") { rpc.sims.push(params); return { context: { slot: Number(rpc.slot) }, value: { err: rpc.simErr ?? null, logs: ["Program log: ok"], unitsConsumed: 1234 } }; }
    if (method === "sendTransaction") { rpc.sent.push(params); rpc.accts.get(ids.RELAY).data[7] = rpc.setTo ?? (rpc.wantHalt ? 1 : 0); return `SIG${rpc.sent.length}`; }
    if (method === "getSignatureStatuses") return { value: [{ confirmationStatus: "confirmed", err: null }] };
    return call(method, params);
  };
  const mf = path.join(dir, `m-${crypto.randomBytes(3).toString("hex")}.json`);
  fs.writeFileSync(mf, JSON.stringify({ schema: "percolator-lean-stack/1", genesisHash: genesis, dex: DEX, programs: { percolator: { id: CORE }, feed_relay: { id: RELAYP } } }));
  return { rpc, ids, mf };
}
const base = (w, extra = []) => ["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--cfg", w.ids.RELAY, ...extra];
const go = (w, extra, env = {}, deps = {}) => haltRun(base(w, extra), env, { rpc: w.rpc, pollMs: 0, ...deps });

/** JSON-RPC over HTTP for a world's fake chain. handler(method, params, n) may return {status} to answer with an HTTP error, or undefined to serve the world. */
function serveWorld(w, handler = () => undefined) {
  const log = []; let n = 0;
  const server = http.createServer((req, res) => {
    let body = ""; req.on("data", (d) => (body += d)); req.on("end", async () => {
      const { id, method, params } = JSON.parse(body); log.push(method); n++;
      const h = handler(method, params, n);
      if (h?.status) { res.statusCode = h.status; return res.end("{}"); }
      const ctx = { slot: Number(w.rpc.slot) };
      const enc = (a) => (a ? { data: [a.data.toString("base64"), "base64"], owner: a.owner, lamports: Number(a.lamports), executable: a.executable } : null);
      let result;
      try {
        if (h?.result !== undefined) result = h.result;
        else if (method === "getAccountInfo") { const { account } = await w.rpc.getAccount(params[0]); result = { context: ctx, value: enc(account) }; }
        else if (method === "getMultipleAccounts") { const { accounts } = await w.rpc.getMultiple(params[0]); result = { context: ctx, value: accounts.map(enc) }; }
        else if (method === "getProgramAccounts") {
          const f = params[1].filters ?? [], dataSize = f.find((x) => x.dataSize !== undefined)?.dataSize, memcmp = f.filter((x) => x.memcmp).map((x) => ({ offset: x.memcmp.offset, bytes: x.memcmp.bytes }));
          const { accounts } = await w.rpc.getProgramAccounts(params[0], { dataSize, memcmp }); result = { context: ctx, value: accounts.map((a) => ({ pubkey: a.pubkey, account: enc(a) })) };
        } else result = await w.rpc.call(method, params);
        res.end(JSON.stringify({ jsonrpc: "2.0", id, result }));
      } catch (e) { res.end(JSON.stringify({ jsonrpc: "2.0", id, error: { code: -32000, message: e.message } })); }
    });
  });
  return new Promise((r) => server.listen(0, "127.0.0.1", () => r({ server, log, url: `http://127.0.0.1:${server.address().port}` })));
}

// ---------------------------------------------------------------- F1
test("F1: halt tool is pinned to ONE endpoint: a devnet url that fails after the genesis check does not fail over to a mainnet url", async (t) => {
  const dev = world({ genesis: GENESIS.devnet }), main = world({ genesis: GENESIS["mainnet-beta"] });
  dev.rpc.wantHalt = true; main.rpc.wantHalt = true;
  const A = await serveWorld(dev, (method, _p, n) => (n > 1 ? { status: 503 } : undefined)); // answers getGenesisHash once, then 503
  const B = await serveWorld(main);
  t.after(() => { A.server.close(); B.server.close(); });
  const mf = path.join(dir, "f1.json"); fs.writeFileSync(mf, JSON.stringify({ schema: "percolator-lean-stack/1", dex: DEX, programs: { percolator: { id: CORE }, feed_relay: { id: RELAYP } } }));
  const r = await haltRun(["--manifest", mf, "--rpc", A.url, "--rpc", B.url, "--cluster", "devnet", "--cfg", dev.ids.RELAY, "--send", "--keypair", G.file], {}, { rpcOpts: { retries: 0, backoffMs: 0, timeoutMs: 3000 }, pollMs: 0 });
  assert.equal(r.code, 2, JSON.stringify(r)); assert.equal(main.rpc.sent.length, 0); assert.equal(B.log.includes("sendTransaction"), false, `mainnet url got: ${B.log.join(",")}`);
  assert.equal(B.log.length, 0, "the second url must not be used at all once the first one answered");
});
test("F1: the genesis hash is checked again right before sendTransaction (it changed mid-run: nothing is sent)", async () => {
  const w = world(); w.rpc.wantHalt = true;
  const call = w.rpc.call; let n = 0;
  w.rpc.call = async (m, p) => { if (m === "getGenesisHash" && ++n >= 2) return GENESIS["mainnet-beta"]; return call(m, p); };
  const r = await go(w, ["--send", "--keypair", G.file]);
  assert.equal(r.code, 3, JSON.stringify(r)); assert.match(r.refused, /genesis hash changed/); assert.equal(w.rpc.sent.length, 0);
});
test("F1: the first url that does not answer is skipped, the first that answers is used for everything", async (t) => {
  const w = world(); w.rpc.wantHalt = true; const B = await serveWorld(w); t.after(() => B.server.close());
  const mf = path.join(dir, "f1b.json"); fs.writeFileSync(mf, JSON.stringify({ schema: "percolator-lean-stack/1", dex: DEX, programs: { percolator: { id: CORE }, feed_relay: { id: RELAYP } } }));
  const r = await haltRun(["--manifest", mf, "--rpc", "http://127.0.0.1:1", "--rpc", B.url, "--cluster", "devnet", "--cfg", w.ids.RELAY, "--send", "--keypair", G.file], {}, { rpcOpts: { retries: 0, backoffMs: 0, timeoutMs: 1000 }, pollMs: 0 });
  assert.equal(r.code, 0, JSON.stringify(r)); assert.equal(w.rpc.sent.length, 1);
});
test("F1 (monitor): an endpoint is checked for its genesis before use; failover never lands on another cluster", async () => {
  const seen = { A: [], B: [] };
  const fetch = async (url, init) => {
    const { method } = JSON.parse(init.body), who = url.includes("devnet") ? "A" : "B"; seen[who].push(method);
    if (who === "A" && method !== "getGenesisHash") return { ok: false, status: 503, json: async () => ({}) };
    const result = method === "getGenesisHash" ? (who === "A" ? GENESIS.devnet : GENESIS["mainnet-beta"]) : { context: { slot: 1 }, value: null };
    return { ok: true, status: 200, json: async () => ({ jsonrpc: "2.0", id: 1, result }) };
  };
  const c = new RpcClient(["https://devnet.example", "https://mainnet.example"], { fetch, retries: 0, backoffMs: 0, expectGenesis: GENESIS.devnet });
  await assert.rejects(c.getAccount(DEX), /another cluster/);
  assert.deepEqual(seen.B, ["getGenesisHash"], "the mainnet endpoint was only asked for its genesis");
  assert.equal(c.wrongClusterEndpoints().length, 1);
  // and the pass reports it
  const { rpc: fake } = healthyStack(); fake.wrongClusterEndpoints = () => [{ host: "https://mainnet.example", genesis: GENESIS["mainnet-beta"] }];
  const rep = await runChecks({ rpc: fake, cfg: manifestFor(), names: [], opts: {} });
  assert.ok(rep.results.some((r) => r.code === "RPC_WRONG_CLUSTER" && r.subject === "https://mainnet.example"));
});

// ---------------------------------------------------------------- F2
test("F2: --keypair without --send is a usage error; the key is never read and nothing is simulated or signed", async () => {
  const w = world(); const r = await go(w, ["--keypair", G.file]);
  assert.equal(r.code, 64); assert.match(r.error, /--keypair is only accepted together with --send/); assert.equal(w.rpc.sims.length, 0); assert.equal(w.rpc.sent.length, 0);
  const r2 = await go(w, ["--keypair", path.join(dir, "does-not-exist.json")]); assert.equal(r2.code, 64); assert.match(r2.error, /--send/, "no attempt to read the file");
  const r3 = await go(w, ["--unhalt", "--keypair", G.file, "--emit-unsigned", path.join(dir, "x.json")]); assert.equal(r3.code, 64);
});
test("F2: a dry run simulates UNSIGNED (zero signature); --guardian PUBKEY checks the signer without a key", async () => {
  const w = world(); const r = await go(w, ["--guardian", G.pub]);
  assert.equal(r.code, 0, JSON.stringify(r)); assert.equal(w.rpc.sims.length, 1); assert.equal(sigOf(w.rpc.sims[0][0]), ZERO_SIG);
  const bad = await go(w, ["--guardian", OTHER.pub]); assert.equal(bad.code, 3); assert.match(bad.refused, /962|notGuardian/);
  assert.equal((await go(w, ["--guardian", "not-a-key"])).code, 64);
});
test("F2: with --send only the sent transaction is signed; the simulation payload never carries a valid signature", async () => {
  const w = world(); w.rpc.wantHalt = true; const r = await go(w, ["--send", "--keypair", G.file]);
  assert.equal(r.code, 0, JSON.stringify(r)); assert.equal(sigOf(w.rpc.sims[0][0]), ZERO_SIG); assert.notEqual(sigOf(w.rpc.sent[0][0]), ZERO_SIG);
});

// ---------------------------------------------------------------- F3
test("F3: --emit-unsigned simulates first and writes nothing when the simulation fails", async () => {
  const w = world(), f = path.join(dir, "prop-fail.json"); w.rpc.simErr = { InstructionError: [0, { Custom: 968 }] };
  const r = await go(w, ["--emit-unsigned", f]); assert.equal(r.code, 2); assert.equal(fs.existsSync(f), false); assert.equal(w.rpc.sims.length, 1);
  const w2 = world(), f2 = path.join(dir, "prop-ok.json"); const r2 = await go(w2, ["--emit-unsigned", f2]);
  assert.equal(r2.code, 0); assert.equal(w2.rpc.sims.length, 1); assert.equal(sigOf(w2.rpc.sims[0][0]), ZERO_SIG); assert.ok(fs.existsSync(f2));
});

// ---------------------------------------------------------------- F12
test("F12: two cfgs for one market: --market and --cfg refuse to choose (and the live relay is not reported as noop)", async () => {
  const w = world(); w.rpc.set(key("relay-cfg-dup"), relayBytes({ market: w.ids.M1, source: w.ids.SRC, halt: 1, guardian: G.pub }), RELAYP);
  const m = await haltRun(["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--market", w.ids.M1], {}, { rpc: w.rpc });
  assert.equal(m.code, 3); assert.match(m.refused, /2 relay cfgs name market/);
  const c = await go(w, []); assert.equal(c.code, 3); assert.match(c.refused, /2 relay cfgs name market/);
  const none = await haltRun(["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--market", key("no-such-market")], {}, { rpc: w.rpc });
  assert.equal(none.code, 3); assert.match(none.refused, /no relay cfg for market/);
  const all = await haltRun(["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--all"], {}, { rpc: w.rpc }); assert.equal(all.code, 3);
});
test("F12: the cfg must be the market's oracleAuth PDA and carry the market's marketId", async () => {
  const w = world(); w.rpc.set(w.ids.M1, marketBytes({ id: 1n, oracleAuth: key("somebody-else"), lastOracleSlot: w.rpc.slot - 50n, maxStaleness: 600n }), CORE);
  const a = await go(w, []); assert.equal(a.code, 3); assert.match(a.refused, /oracleAuth .* is not the relay PDA/);
  const w2 = world(); w2.rpc.set(w2.ids.RELAY, relayBytes({ market: w2.ids.M1, source: w2.ids.SRC, guardian: G.pub, marketId: 99n }), RELAYP);
  const b = await go(w2, []); assert.equal(b.code, 3); assert.match(b.refused, /marketId 99 != /);
  const w3 = world(); w3.rpc.set(w3.ids.RELAY, relayBytes({ market: w3.ids.M1, source: w3.ids.SRC, guardian: G.pub, pdaBump: 253 }), RELAYP);
  assert.equal((await go(w3, [])).code, 3, "wrong bump = not the PDA");
  assert.equal((await go(world(), [])).code, 0);
});

// ---------------------------------------------------------------- M2
test("M2 (review mutant): a send that lands but leaves halt=0 is exit 2 with verified ok:false", async () => {
  const w = world(); w.rpc.setTo = 0; const r = await go(w, ["--send", "--keypair", G.file]);
  assert.equal(r.code, 2); assert.ok(r.out.some((o) => o.event === "verified" && o.ok === false)); assert.equal(r.out.at(-1).ok, false);
});

// ---------------------------------------------------------------- F4
test("F4: a different singletons.dex does not overwrite the top-level dex; labels are unique; both are monitored", () => {
  const A = key("dexA"), B = key("dexB"), C = key("dexC");
  const m = normalizeManifest({ dex: A, singletons: { dex: B, launcherGated: { dex: C } }, programs: {} });
  assert.deepEqual(m.dexes.map((d) => d.dex).sort(), [A, B, C].sort()); assert.equal(new Set(m.dexes.map((d) => d.label)).size, 3);
  const same = normalizeManifest({ dex: A, singletons: { dex: A }, programs: {} }); assert.equal(same.dexes.length, 1);
});
test("F4: label collisions never drop a dex", () => {
  const k1 = b58encode(Buffer.alloc(32, 7)), k2 = b58encode(Buffer.concat([Buffer.alloc(31, 7), Buffer.from([8])]));
  assert.equal(k1.slice(0, 6), k2.slice(0, 6));
  const m = normalizeManifest({ monitor: { dexes: [k1, k2] }, programs: {} });
  assert.equal(m.dexes.length, 2); assert.equal(new Set(m.dexes.map((d) => d.label)).size, 2);
});
test("F4: an invalid dex entry is CRIT CONFIG_BAD_DEX, not silently dropped", async () => {
  const m = normalizeManifest({ dex: DEX, monitor: { dexes: ["nonsense", 12] }, programs: { percolator: { id: CORE } } });
  assert.equal(m.configErrors.length, 2);
  const { rpc } = healthyStack(); const rep = await runChecks({ rpc, cfg: { ...manifestFor(), configErrors: m.configErrors }, names: [], opts: {} });
  assert.equal(rep.results.filter((r) => r.code === "CONFIG_BAD_DEX" && r.severity === "CRIT").length, 2); assert.equal(rep.worst, "CRIT");
  assert.ok(normalizeManifest({ dex: "bad", programs: {} }).configErrors.length === 1);
});

// ---------------------------------------------------------------- F5
test("F5: a stuck RPC (cluster clock one day behind wall time) is CRIT RPC_CLOCK_LAG, never an all-OK report", async () => {
  const { rpc } = healthyStack(); rpc.ts -= 86_400n;
  const rep = await runChecks({ rpc, cfg: manifestFor(), names: ["conservation", "freshness", "state"], opts: { retrySleepMs: 0 } });
  assert.ok(rep.results.some((r) => r.code === "RPC_CLOCK_LAG" && r.severity === "CRIT"), rep.worst); assert.equal(rep.worst, "CRIT");
  const h = healthyStack(); assert.equal((await runChecks({ rpc: h.rpc, cfg: manifestFor(), names: [], opts: {} })).worst, "OK");
  const ahead = healthyStack(); ahead.rpc.ts += 500n; assert.ok((await runChecks({ rpc: ahead.rpc, cfg: manifestFor(), names: [], opts: {} })).results.some((r) => r.code === "RPC_CLOCK_LAG"));
  const edge = healthyStack(); edge.rpc.ts -= 100n; assert.equal((await runChecks({ rpc: edge.rpc, cfg: manifestFor(), names: [], opts: {} })).worst, "OK", "inside the 120 s limit");
  const tuned = healthyStack(); tuned.rpc.ts -= 100n; const cfg = manifestFor(); cfg.thresholds.clockLagSec = 30;
  assert.ok((await runChecks({ rpc: tuned.rpc, cfg, names: [], opts: {} })).results.some((r) => r.code === "RPC_CLOCK_LAG"), "configurable");
});

// ---------------------------------------------------------------- F6
const R = (sev, code = "CONS_VAULT_SHORT", subject = "dex:abc", check = "conservation") => ({ check, code, severity: sev, subject, reason: "bad", data: {} });
const MIN = 60_000, T0 = Date.parse("2026-12-21T00:00:00Z");
test("F6: when no sink accepts a notification it is NOT recorded as sent: it is retried and counted as a failure", async () => {
  let up = false, attempts = 0; const state = {};
  const router = new AlertRouter({ sinks: [{ name: "p", role: "primary", send: async () => { attempts++; if (!up) throw new Error("sink p failed: HTTP 401"); } }], state, config: configFromEnv({}) });
  await router.process([R("CRIT")], T0); assert.equal(router.lastFailed, 1); assert.equal(Object.values(state.alerts)[0].sentSev, undefined);
  await router.process([R("CRIT")], T0 + MIN); assert.equal(attempts, 2, "retried on the next pass, not after the 30 min reminder"); assert.equal(router.lastFailed, 1);
  up = true; await router.process([R("CRIT")], T0 + 2 * MIN); assert.equal(router.lastFailed, 0); assert.equal(Object.values(state.alerts)[0].sentSev, "CRIT");
  await router.process([R("CRIT")], T0 + 3 * MIN); assert.equal(attempts, 3, "delivered once, then deduped");
});
test("F6: CLI with a dead sink: the pass is reported failed (heartbeat ok:false, /fail) and the alert is retried", async (t) => {
  const { rpc: fake } = healthyStack(); fake.set(VAULT, tokenBytes({ amount: 1n }), TOKEN_PROGRAM); // vault short
  const chain = await serveWorld({ rpc: fake });
  let hits = 0; const sink = http.createServer((_q, res) => { hits++; res.statusCode = 401; res.end("no"); }); await new Promise((r) => sink.listen(0, "127.0.0.1", r));
  t.after(() => { chain.server.close(); sink.close(); });
  const mf = path.join(dir, "f6.json"), hb = path.join(dir, "f6-hb.json"), st = path.join(dir, "f6-state.json");
  fs.writeFileSync(mf, JSON.stringify({ schema: "percolator-lean-stack/1", genesisHash: "GENESIS", dex: DEX, programs: { percolator: { id: CORE } } }));
  const args = [path.join(OPS, "monitor/check.mjs"), "--manifest", mf, "--rpc", chain.url, "--once", "--format", "json", "--checks", "conservation", "--alerts", "--state-file", st, "--heartbeat-file", hb];
  const env = { PATH: process.env.PATH, ALERT_WEBHOOK_URL: `http://127.0.0.1:${sink.address().port}/hook` };
  const r = await spawnAsync(process.execPath, args, env); assert.equal(r.status, 2, r.stdout + r.stderr); assert.equal(hits, 2, "the CRIT and MONITOR_NO_STATE (no state file yet) are both tried");
  assert.match(r.stderr, /alert delivery FAILED/); assert.equal(JSON.parse(fs.readFileSync(hb, "utf8")).ok, false);
  const r2 = await spawnAsync(process.execPath, args, env); assert.ok(hits >= 3, "the CRIT is retried on the next pass"); void r2;
});

// ---------------------------------------------------------------- F7
test("F7: the heartbeat watcher treats ok:false as not alive, and the CLI refuses to run with no sink", async () => {
  const f = path.join(dir, "hb.json"); fs.writeFileSync(f, JSON.stringify({ at: new Date(T0).toISOString(), ok: false }));
  const sent = []; const r = await watchHeartbeat({ file: f, maxAgeSec: 300, sinks: [{ name: "s", send: async (m) => sent.push(m) }], nowMs: T0 + 10_000 });
  assert.equal(r.alive, false); assert.equal(sent.length, 1); assert.match(sent[0].text, /FAILED/);
  fs.writeFileSync(f, JSON.stringify({ at: new Date(T0).toISOString(), ok: true })); assert.equal((await watchHeartbeat({ file: f, maxAgeSec: 300, sinks: [], nowMs: T0 + 10_000 })).alive, true);
  const cli = await spawnAsync(process.execPath, [path.join(OPS, "monitor/alerts.mjs"), "--watch-heartbeat", f, "--max-age-sec", "5"], { PATH: process.env.PATH });
  assert.equal(cli.status, 64, cli.stdout + cli.stderr); assert.match(cli.stderr, /no real alert sink/);
  // round 2: stdout is a log, not a sink: a watcher whose only sink is stdout would alert nobody
  const cli2 = await spawnAsync(process.execPath, [path.join(OPS, "monitor/alerts.mjs"), "--watch-heartbeat", f, "--max-age-sec", "5"], { PATH: process.env.PATH, ALERT_STDOUT: "1" });
  assert.equal(cli2.status, 64, cli2.stdout + cli2.stderr);
  const hooks = []; const sink = http.createServer((q, res) => { let b = ""; q.on("data", (d) => (b += d)); q.on("end", () => { hooks.push(b); res.end("ok"); }); }); await new Promise((r) => sink.listen(0, "127.0.0.1", r));
  const cli3 = await spawnAsync(process.execPath, [path.join(OPS, "monitor/alerts.mjs"), "--watch-heartbeat", f, "--max-age-sec", "5"], { PATH: process.env.PATH, ALERT_WEBHOOK_URL: `http://127.0.0.1:${sink.address().port}/h` });
  sink.close(); assert.equal(cli3.status, 2); assert.match(cli3.stdout, /"delivered":true/); assert.match(hooks.join(), /MONITOR_SILENT/);
});
test("F7: the documented crontab line for the watcher sources monitor.env", () => {
  const line = fs.readFileSync(path.join(OPS, "deploy-examples/crontab.example"), "utf8").split("\n").find((l) => l.includes("--watch-heartbeat"));
  assert.match(line, /monitor\.env/);
});

// ---------------------------------------------------------------- F8
test("F8: an RPC outage (or a check that did not run) never announces RESOLVED for a fund-loss alert", async () => {
  const sent = []; const state = {};
  const router = new AlertRouter({ sinks: [{ name: "p", role: "primary", send: async (m) => sent.push(`${m.kind}:${m.code}`) }], state, config: configFromEnv({}) });
  const { rpc, ids } = healthyStack(); const cfg = manifestFor();
  const pass = async (names, t) => { const rep = await runChecks({ rpc, cfg, names, opts: { retrySleepMs: 0 }, state: {} }); await router.process(rep.results, t, { ran: rep.ran }); return rep; };
  rpc.set(VAULT, tokenBytes({ amount: ids.V - 4n }), TOKEN_PROGRAM);
  await pass(["conservation"], T0); assert.deepEqual(sent, ["FIRING:CONS_VAULT_SHORT"]);
  rpc.down = true; for (let i = 1; i <= 4; i++) { const rep = await pass(["conservation"], T0 + i * MIN); assert.deepEqual(rep.ran, []); }
  rpc.down = false;
  for (let i = 5; i <= 8; i++) await pass(["freshness", "state"], T0 + i * MIN); // a --checks subset that never looks at conservation
  assert.deepEqual(sent.filter((s) => s.startsWith("RESOLVED:CONS")), [], sent.join());
  rpc.set(VAULT, tokenBytes({ amount: ids.V }), TOKEN_PROGRAM);
  await pass(["conservation"], T0 + 9 * MIN); await pass(["conservation"], T0 + 10 * MIN); assert.ok(sent.includes("RESOLVED:CONS_VAULT_SHORT"));
});
test("F8: a check that could not read its data (CONS_READ_ERROR) did not run: earlier conservation alerts stay active", async () => {
  const { rpc } = healthyStack(); rpc.getMultiple = async () => { throw new Error("boom"); };
  const rep = await runChecks({ rpc, cfg: manifestFor(), names: ["conservation", "freshness"], opts: { retrySleepMs: 0 } });
  assert.ok(rep.results.some((r) => r.code === "CONS_READ_ERROR")); assert.ok(!rep.ran.includes("conservation")); assert.ok(rep.ran.includes("freshness"));
});

// ---------------------------------------------------------------- F9
test("F9: age == maxStaleness is not past max (an open still lands, Op 14 fails 105); age == maxStaleness + 1 is", async () => {
  const { rpc, ids } = healthyStack(); const mk = (age) => rpc.set(ids.M2, marketBytes({ id: 2n, lastOracleSlot: rpc.slot - BigInt(age), maxStaleness: 600n, insurance: 10n, realizedPool: 3n, rewardAccrued: 2n, buffer: 3n, oiLong: 50n, oiShort: 50n }), CORE);
  const codes = async () => (await checkFreshness(makeCtx({ rpc, cfg: manifestFor(), state: {}, opts: {} }))).map((r) => `${r.code}:${r.subject}`);
  mk(600); const at = await codes(); assert.ok(!at.includes("PRICE_STALE_PAST_MAX:dex/market-2"), at.join()); assert.ok(at.includes("PRICE_AGE_CRIT:dex/market-2"));
  mk(601); assert.ok((await codes()).includes("PRICE_STALE_PAST_MAX:dex/market-2"));
});

// ---------------------------------------------------------------- F10
test("F10: a missing / corrupt / absent state file is a WARN MONITOR_NO_STATE in service mode", async () => {
  const f = path.join(dir, "st.json");
  assert.equal(loadState(f).status, "missing"); fs.writeFileSync(f, "{not json"); assert.equal(loadState(f).status, "corrupt"); fs.writeFileSync(f, "[]"); assert.equal(loadState(f).status, "corrupt");
  fs.writeFileSync(f, "{\"a\":1}"); assert.equal(loadState(f).status, "ok");
  const { rpc } = healthyStack();
  for (const stateStatus of ["none", "missing", "corrupt"]) {
    const rep = await runChecks({ rpc, cfg: manifestFor(), names: [], opts: { stateStatus, requireState: true } });
    assert.ok(rep.results.some((r) => r.code === "MONITOR_NO_STATE" && r.severity === "WARN"), stateStatus);
  }
  assert.ok(!(await runChecks({ rpc, cfg: manifestFor(), names: [], opts: { stateStatus: "ok", requireState: true } })).results.some((r) => r.code === "MONITOR_NO_STATE"));
  assert.ok(!(await runChecks({ rpc, cfg: manifestFor(), names: [], opts: { stateStatus: "none", requireState: false } })).results.some((r) => r.code === "MONITOR_NO_STATE"), "ad-hoc --once run without alerts");
});

// ---------------------------------------------------------------- F11
test("F11: the vault must be the SPL-Token-owned PDA([dvlt, dex], Core) and the manifest's dexVault", async () => {
  const run = async (rpc, cfg = manifestFor()) => checkConservation(makeCtx({ rpc, cfg, state: {}, opts: { retrySleepMs: 0, deepEvery: 1 } }));
  let s = healthyStack(); s.rpc.set(VAULT, tokenBytes({ amount: s.ids.V }), "SomeOtherProgram1111111111111111111111111111");
  assert.ok((await run(s.rpc)).some((r) => r.code === "CONS_VAULT_IDENTITY" && /not the SPL Token program/.test(r.reason)));
  s = healthyStack(); const fake = key("fake-vault");
  s.rpc.set(DEX, dexBytes({ C: s.ids.C, I: s.ids.I, R: s.ids.R, F: s.ids.F, B: s.ids.B, vault: fake }), CORE); s.rpc.set(fake, tokenBytes({ amount: s.ids.V }), TOKEN_PROGRAM);
  assert.ok((await run(s.rpc)).some((r) => r.code === "CONS_VAULT_IDENTITY" && /PDA\(\["dvlt", dex\], Core\)/.test(r.reason)));
  s = healthyStack(); const cfg = manifestFor(); cfg.dexVaults = new Map([[DEX, key("other-vault")]]);
  assert.ok((await run(s.rpc, cfg)).some((r) => r.code === "CONS_VAULT_IDENTITY" && /manifest's dexVault/.test(r.reason)));
  s = healthyStack(); cfg.dexVaults = new Map([[DEX, VAULT]]); assert.deepEqual((await run(s.rpc, cfg)).map((r) => r.code), ["CONS_OK"]);
});

// ---------------------------------------------------------------- M3 (review mutant)
test("M3 (review mutant): SPL = V - 1 is CONS_VAULT_SHORT", async () => {
  const { rpc, ids } = healthyStack(); rpc.set(VAULT, tokenBytes({ amount: ids.V - 1n }), TOKEN_PROGRAM);
  const rs = await checkConservation(makeCtx({ rpc, cfg: manifestFor(), state: {}, opts: { retrySleepMs: 0, deepEvery: 1 } }));
  assert.ok(rs.some((r) => r.code === "CONS_VAULT_SHORT" && r.data.delta === -1n));
});

// ---------------------------------------------------------------- relay ambiguity (monitor side of F12)
test("F12 (monitor): two relay cfgs for one market is CRIT RELAY_AMBIGUOUS, the first one is kept (not the last)", async () => {
  const { rpc, ids } = healthyStack(); rpc.set(key("relay-cfg-dup"), relayBytes({ market: ids.M1, source: ids.SRC, halt: 1 }), RELAYP);
  const ctx = makeCtx({ rpc, cfg: manifestFor(), state: {}, opts: {} });
  const rs = await checkState(ctx); assert.ok(rs.some((r) => r.code === "RELAY_AMBIGUOUS" && r.severity === "CRIT"));
  assert.equal((await ctx.relayCfgs()).byMarket.get(ids.M1).pubkey, [...(await ctx.relayCfgs()).all.filter((c) => c.market === ids.M1)][0].pubkey);
  const clean = healthyStack(); assert.ok(!(await checkState(makeCtx({ rpc: clean.rpc, cfg: manifestFor(), state: {}, opts: {} }))).some((r) => r.code === "RELAY_AMBIGUOUS"));
});

// ---------------------------------------------------------------- lib/pda.mjs (vectors from `solana find-program-derived-address`, agave 4.4.2)
test("pda: findProgramAddress matches the Solana CLI and the devnet vault", () => {
  assert.deepEqual(findProgramAddress([Buffer.from("frly")], "11111111111111111111111111111111"), ["5BvwRWLvC3y71eHrwuWyi2WVxypkU2X46jSd68rFMhgV", 253]);
  assert.deepEqual(findProgramAddress([Buffer.from("a"), Buffer.from("b")], "11111111111111111111111111111111"), ["BZG5v6M4kTNmefhvEMKePHJCe5RCsRCyU5y8RjcABgvS", 253]);
  assert.deepEqual(findProgramAddress([Buffer.from("dvlt"), b58decode("SysvarC1ock11111111111111111111111111111111")], TOKEN_PROGRAM), ["4ZgFuv5zZzir5AZptQHzvkkc5SmFQvY6p65exeCDAsuP", 255]);
  // the real devnet Dex vault (stack-manifest.public.json: singletons.dex / dexVault, programs.percolator)
  assert.equal(findProgramAddress([Buffer.from("dvlt"), b58decode("HewiCeFzx2UZ39Kd72cMkm7n25fiC2DNjetYpGp484Aj")], CORE_DEVNET)[0], "DgpQyY42vB8RGcNEBgxDdkaruuQbCgm4p1UiZjmBwJ8p");
  assert.equal(createProgramAddress([Buffer.from("frly"), Buffer.from([253])], "11111111111111111111111111111111"), "5BvwRWLvC3y71eHrwuWyi2WVxypkU2X46jSd68rFMhgV");
  assert.equal(isOnCurve(b58decode("11111111111111111111111111111111")), true, "the identity point decodes"); void GUARDIAN;
});
