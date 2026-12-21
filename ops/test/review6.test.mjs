// Review round 6 (reports/recheck5-monitor.md, head 268130b4): one test per note.
//   G  the recording view of ctx.rpc has no raw method (P3); the enumeration test catches the bypass spellings (S2 S4 S7 S8 S9)
//   P5 a key read twice in one pass keeps the OLDEST slot
//   P1 integrity (and every read) has a per-key "highest slot seen" mark: two lagging passes inside the 30-slot bound clear nothing at a 4 s cadence
//   H  halt tool: a simulate answer with no value is a failure; "already in state" needs a confirming fresh read
//   M  the 3 surviving mutants of the recheck (M1 bare getBalance, M2 memo reused by a second check, M3 slotless second page)
import { test } from "node:test";
import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { RpcClient, CLOCK_SYSVAR } from "../lib/rpc.mjs";
import { runChecks, CHECKS } from "../monitor/check.mjs";
import { makeCtx } from "../monitor/ctx.mjs";
import { normalizeManifest } from "../monitor/config.mjs";
import { ok } from "../monitor/result.mjs";
import { AlertRouter, configFromEnv } from "../monitor/alerts.mjs";
import { run as haltRun } from "../tools/halt-relay.mjs";
import { FakeRpc, healthyStack, manifestFor, rpcFetch, key, kb, RELAYP, DEX } from "./helpers.mjs";
import { world as haltWorld, newKeypair, serveWorld } from "./haltworld.mjs";

const OPS = new URL("..", import.meta.url).pathname;
const MIN = 60_000, T0 = Date.parse("2026-12-21T00:00:00Z");
const nonOk = (rep) => rep.results.filter((r) => r.severity !== "OK").map((r) => `${r.severity}:${r.code}:${r.subject}`);
const recorder = (state = {}) => { const sent = []; const router = new AlertRouter({ sinks: [{ name: "p", role: "primary", send: async (m) => sent.push(`${m.kind}:${m.code}`) }], state, config: configFromEnv({}) }); return { sent, router }; };
const bareCfg = () => normalizeManifest({ schema: "percolator-lean-stack/1", genesisHash: "GENESIS", dex: DEX, programs: {} });
/** a client whose getAccountInfo (except the Clock) is answered by `lag`, everything else by `main` (a load-balanced pool with one lagging backend) */
const lagClient = (main, lag) => new RpcClient(["https://a.example"], { fetch: async (url, init) => { const b = JSON.parse(init.body), clock = b.method === "getAccountInfo" && b.params[0] === CLOCK_SYSVAR; return rpcFetch(() => ({ rpc: clock || b.method !== "getAccountInfo" ? main : lag }))(url, init); }, expectGenesis: "GENESIS", retries: 0, backoffMs: 0 });
const withCheck = async (f, body) => { CHECKS.synthetic = f; try { return await body(); } finally { delete CHECKS.synthetic; } };

// ================================================================ G: the view
test("G1: ctx.rpc has no raw method: _call, _post, fetch, urls, allow, call, getClock and any unknown property throw; the five read-only properties pass", () => {
  const ctx = makeCtx({ rpc: new RpcClient(["https://a.example"], { fetch: async () => { throw new Error("no network"); } }), cfg: bareCfg() });
  for (const p of ["_call", "_post", "_checkCluster", "fetch", "urls", "allow", "call", "getClock", "rawAccount", "id", "verified"]) assert.throws(() => { const v = ctx.rpc[p]; if (typeof v === "function") v(); }, /cannot use|ctx\.clock/, p);
  for (const p of ["activeHost", "stats", "expected", "active", "wrongClusterEndpoints"]) assert.doesNotThrow(() => ctx.rpc[p], p);
  for (const p of ["getAccount", "getMultiple", "getProgramAccounts", "read"]) assert.equal(typeof ctx.rpc[p], "function");
});
test("G2: a check that reads through ctx.rpc._call or ctx.rpc._post against a node 1500 slots behind is MONITOR_CHECK_ERROR, never counted as evaluated", async () => {
  for (const f of [(ctx) => ctx.rpc._call("getAccountInfo", [DEX, { encoding: "base64" }]), (ctx) => ctx.rpc._post("https://a.example", "getAccountInfo", [DEX, { encoding: "base64" }]), (ctx) => { const { _call } = ctx.rpc; return _call("getAccountInfo", [DEX]); }]) {
    const A = healthyStack(), B = healthyStack(); B.rpc.slot = A.rpc.slot - 1500n;
    const rep = await withCheck(async (ctx) => { await f(ctx); return [ok("synthetic", "SYN_OK", "x", "read")]; }, () => runChecks({ rpc: lagClient(A.rpc, B.rpc), cfg: bareCfg(), names: ["synthetic"], state: {}, opts: { nowMs: Number(A.rpc.ts) * 1000 } }));
    assert.ok(!rep.ran.includes("synthetic"), nonOk(rep).join()); assert.ok(rep.results.some((r) => r.code === "MONITOR_CHECK_ERROR"), nonOk(rep).join());
  }
});
test("G3: the enumeration test catches the bypass spellings of the recheck (destructured _call, single-quoted _post, a dynamic name, _post in ctx.mjs, a new raw method over this._post in lib/rpc.mjs)", () => {
  const variants = [
    ["S2 destructured _call", "monitor/checks/keeper.mjs", "export async function _x(ctx) { const { _call } = ctx.rpc; return _call('getAccountInfo', ['k']); }"],
    ["S4 _post, single-quoted method", "monitor/checks/keeper.mjs", "export async function _x(ctx) { return ctx.rpc._post(ctx.rpc.urls[0], 'getAccountInfo', ['k']); }"],
    ["S7 dynamic name", "monitor/checks/keeper.mjs", 'export async function _x(ctx) { const m = "_" + "call"; return ctx.rpc[m]("get" + "AccountInfo", ["k"]); }'],
    ["S8 _post in ctx.mjs", "monitor/ctx.mjs", "export const _y = (rpc) => rpc._post(rpc.urls[0], 'getAccountInfo', ['k']);"],
    ["S9 new raw method in lib/rpc.mjs", "lib/rpc.mjs", 'RpcClient.prototype.rawAccount = function (k) { return this._post(this.urls[0], "getAccountInfo", [k]); };'],
    ["S9b new method inside the class", "lib/rpc.mjs", null],
    ["S11 optional chaining", "monitor/checks/keeper.mjs", 'export async function _x(ctx) { return ctx.rpc?.getAccount("k"); }'],
    ["bracket _call", "monitor/checks/keeper.mjs", 'export async function _x(ctx) { return ctx.rpc["_call"]("getAccountInfo", ["k"]); }'],
    ["template-literal method", "tools/halt-relay.mjs", "export const _z = (rpc) => rpc.call(`simulateTransaction`, ['x']);"],
    ["destructured read", "monitor/checks/keeper.mjs", "export async function _x(ctx) { const { read } = ctx.rpc; return read('getBalance', []); }"],
  ];
  const run = (file, code) => {
    const T = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "r6struct-"));
    try {
      fs.cpSync(OPS, T, { recursive: true, filter: (s) => !/node_modules|\.git|drills|deploy-examples/.test(s) });
      const f = path.join(T, file); let s = fs.readFileSync(f, "utf8");
      s = code === null ? s.replace("  get activeHost() {", "  async rawAccount(k) { return (await this._call('getAccountInfo', [k])).result; }\n  get activeHost() {") : `${s}\n${code}\n`;
      fs.writeFileSync(f, s);
      return spawnSync(process.execPath, ["--test", "test/structure.test.mjs"], { cwd: T, encoding: "utf8", env: Object.fromEntries(Object.entries(process.env).filter(([k]) => !k.startsWith("NODE_TEST"))) }).status;
    } finally { fs.rmSync(T, { recursive: true, force: true }); }
  };
  assert.equal(run("monitor/checks/keeper.mjs", "// nothing"), 0, "control: the unmodified copy passes");
  for (const [name, file, code] of variants) assert.notEqual(run(file, code), 0, `${name} was NOT caught by test/structure.test.mjs`);
});

// ================================================================ P5: oldest slot per key
test("P5: a check that reads ctx.account(K) from a lagging node and then ctx.rpc.getAccount(K) fresh is judged by the OLDER read (not evaluated)", async () => {
  const A = healthyStack(), B = healthyStack(); B.rpc.slot = A.rpc.slot - 1500n; let first = true;
  const rpc = new Proxy(A.rpc, { get: (t, p) => (p === "getAccount" ? async (k, o) => { if (k !== CLOCK_SYSVAR && first) { first = false; return B.rpc.getAccount(k, o); } return t.getAccount(k, o); } : typeof t[p] === "function" ? t[p].bind(t) : t[p]) });
  const rep = await withCheck(async (ctx) => { await ctx.account(DEX); await ctx.rpc.getAccount(DEX); return [ok("synthetic", "SYN_OK", "x", "used the lagging memo read")]; }, () => runChecks({ rpc, cfg: bareCfg(), names: ["synthetic"], state: {}, opts: { nowMs: Number(A.rpc.ts) * 1000 } }));
  assert.ok(!rep.ran.includes("synthetic"), nonOk(rep).join()); assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ"), nonOk(rep).join());
});
test("P5b: the same key read twice through ctx.rpc (lagging first, fresh second) keeps the older slot; `supersede: true` (conservation's confirming re-read) replaces it", async () => {
  const A = new FakeRpc(), B = new FakeRpc(); B.slot = A.slot - 100n; B.ts = A.ts; let n = 0;
  const rpc = new Proxy(A, { get: (t, p) => (p === "getMultiple" ? (k, o) => (n++ === 0 ? B : t).getMultiple(k, o) : typeof t[p] === "function" ? t[p].bind(t) : t[p]) });
  const ctx = makeCtx({ rpc, cfg: bareCfg() });
  await ctx.rpc.getMultiple([DEX]); await ctx.rpc.getMultiple([DEX]);
  assert.deepEqual([...ctx.slots.values()], [B.slot], "oldest slot kept");
  await ctx.rpc.getMultiple([DEX], { supersede: true });
  assert.deepEqual([...ctx.slots.values()], [A.slot], "the confirming re-read replaces it");
});

// ================================================================ P1: per-key highest slot seen
const sha = (b) => crypto.createHash("sha256").update(b).digest("hex");
const ELF = Buffer.from("certified-elf-bytes-0123456789");
const evil = () => { const b = Buffer.from(ELF); b[3] ^= 1; return b; };
function deploy(rpc, { elf = ELF, slot = 77n } = {}) {
  const prog = key("prog-L"), pd = key("pd-L");
  const p = Buffer.alloc(36); p.writeUInt32LE(2, 0); kb("pd-L").copy(p, 4);
  const h = Buffer.alloc(45); h.writeUInt32LE(3, 0); h.writeBigUInt64LE(BigInt(slot), 4);
  rpc.set(prog, p, "BPFLoaderUpgradeab1e", { executable: true }); rpc.set(pd, Buffer.concat([h, elf]), "BPFLoaderUpgradeab1e");
  return { prog, pd };
}
const snap = (r) => { const s = new FakeRpc(); s.accts = new Map(r.accts); s.slot = r.slot; s.ts = r.ts; s.genesis = r.genesis; s.balances = new Map(r.balances); return s; };
async function shortCadence(tick) {
  const A = new FakeRpc(), hist = [], { prog } = deploy(A); hist.push(snap(A));
  const cfg = normalizeManifest({ schema: "percolator-lean-stack/1", genesisHash: "GENESIS", programs: { launcher: { id: prog, sha256: sha(ELF), len: ELF.length, upgradeAuthority: null } } });
  const state = {}, { sent, router } = recorder(state);
  A.slot += 1n; hist.push(snap(A)); deploy(A, { elf: evil(), slot: A.slot }); const U = A.slot; A.slot += 2n; hist.push(snap(A)); // the malicious upgrade landed 2 slots ago
  for (let i = 0; i < 6; i++) {
    if (i) for (let s = 0n; s < tick; s++) { A.slot += 1n; A.ts += (s % 5n === 0n ? 2n : 0n); hist.push(snap(A)); }
    const pre = hist.filter((h) => h.slot < U && A.slot - h.slot <= 28n).pop(), lag = i >= 1 && pre ? pre : A; // a node inside the 30-slot bound that still has the certified bytes
    const rpc = new Proxy(A, { get: (t, p) => (p === "getMultiple" || p === "getAccount" ? (k, o) => (k === CLOCK_SYSVAR ? t.getAccount(k, o) : lag[p](k, o)) : typeof t[p] === "function" ? t[p].bind(t) : t[p]) });
    const rep = await runChecks({ rpc, cfg, names: ["integrity"], state, opts: { nowMs: Number(A.ts) * 1000 } });
    await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated });
  }
  return sent;
}
test("P1: at a 4 s cadence (10 slots), two passes served by a node lagging inside the 30-slot bound do NOT resolve INTEG_HASH_MISMATCH (per-key highest slot seen)", async () => {
  const sent = await shortCadence(10n);
  assert.ok(sent.includes("FIRING:INTEG_HASH_MISMATCH"), sent.join()); assert.ok(!sent.some((x) => x.startsWith("RESOLVED:INTEG")), sent.join());
});
test("P1 (control, 60 s cadence = 150 slots): the same world never resolves either", async () => {
  const sent = await shortCadence(150n); assert.ok(sent.includes("FIRING:INTEG_HASH_MISMATCH") && !sent.some((x) => x.startsWith("RESOLVED:INTEG")), sent.join());
});
test("P1b: the mark is per key and persists in the state file: a read below it is RPC_STALE_READ; the next pass at the same slot is fine; another genesis resets it", async () => {
  const A = healthyStack(), state = {};
  const pass = (rpc) => runChecks({ rpc, cfg: bareCfg(), names: ["synthetic"], state, opts: { nowMs: Number(A.rpc.ts) * 1000 } });
  await withCheck(async (ctx) => { await ctx.rpc.getAccount(DEX); return [ok("synthetic", "SYN_OK", "x", "r")]; }, async () => {
    A.rpc.tick(100n); assert.ok((await pass(A.rpc)).ran.includes("synthetic"));
    const B = healthyStack(); B.rpc.slot = A.rpc.slot - 5n; B.rpc.ts = A.rpc.ts; // 5 slots behind the first pass's read, inside the bound
    const rep = await pass(new Proxy(A.rpc, { get: (t, p) => (p === "getAccount" ? (k, o) => (k === CLOCK_SYSVAR ? t.getAccount(k, o) : B.rpc.getAccount(k, o)) : typeof t[p] === "function" ? t[p].bind(t) : t[p]) }));
    assert.ok(!rep.ran.includes("synthetic") && rep.results.some((r) => r.code === "RPC_STALE_READ"), nonOk(rep).join());
    assert.ok(Object.keys(JSON.parse(JSON.stringify(state)).rpc.readSlot).length >= 1, "the mark is in the (serialisable) state");
    assert.ok((await pass(A.rpc)).ran.includes("synthetic"), "same slot again is not behind the mark");
  });
});

// ================================================================ H: halt tool
const hdir = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "r6halt-")); const G = newKeypair(hdir, "g");
const hargs = (w, extra = []) => ["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--cfg", w.ids.RELAY, ...extra];
test("H1: a simulateTransaction answer with no value (or no context slot, or value null) is a failure (exit 2): dry run, --emit-unsigned and --send write and send nothing", async () => {
  const bh = { context: { slot: 1 }, value: { blockhash: "11111111111111111111111111111111", lastValidBlockHeight: 1 } };
  for (const [name, sim] of Object.entries({ contextOnly: { context: { slot: 1 } }, empty: {}, valueNull: { context: { slot: 1 }, value: null }, noContext: { value: { err: null } }, valueNoErr: { context: { slot: 1 }, value: { logs: [] } } })) {
    const w = haltWorld(hdir, G), S = await serveWorld(w, (m) => (m === "simulateTransaction" ? { result: sim } : m === "getLatestBlockhash" ? { result: bh } : undefined));
    try {
      const e = path.join(hdir, `e-${name}.json`);
      for (const extra of [[], ["--emit-unsigned", e], ["--send", "--keypair", G.file]]) {
        const r = await haltRun(["--manifest", w.mf, "--rpc", S.url, "--cluster", "devnet", "--cfg", w.ids.RELAY, ...extra], {}, { pollMs: 0 });
        assert.equal(r.code, 2, `${name} ${extra[0] ?? "dry"}: ${JSON.stringify(r.out)}`); assert.ok(r.out.some((o) => o.event === "simulate" && o.ok === false), name);
      }
      assert.ok(!fs.existsSync(e), `${name}: nothing written`); assert.equal(w.rpc.sent.length, 0, `${name}: nothing sent`);
    } finally { S.server.close(); }
  }
});
test("H2: 'already in state' exits 0 only after a confirming fresh read (event noop says so); a Clock far from this host's wall clock is exit 2 noop-unconfirmed", async () => {
  const w = haltWorld(hdir, G, { halt: 1 });
  const r = await haltRun(hargs(w), {}, { rpc: w.rpc }); assert.equal(r.code, 0, JSON.stringify(r.out)); assert.match(r.out.find((o) => o.event === "noop").reason, /confirmed by a second read/);
  const lag = await haltRun(hargs(w), {}, { rpc: w.rpc, nowMs: (Number(w.rpc.ts) + 86_400) * 1000 }); // the node's Clock is a day behind
  assert.equal(lag.code, 2); assert.ok(lag.out.some((o) => o.event === "noop-unconfirmed" && /wall clock/.test(o.reason)), JSON.stringify(lag.out)); assert.equal(w.rpc.sent.length, 0);
});
test("H3: a first read that says halt=1 and a confirming read that says halt=0 (a lagging node after a recent un-halt) is NOT exit 0, and nothing is sent", async () => {
  const w = haltWorld(hdir, G, { halt: 1 }); let n = 0; const ga = w.rpc.getAccount.bind(w.rpc);
  w.rpc.getAccount = async (k, o) => { if (k === w.ids.RELAY && ++n === 2) w.rpc.accts.get(w.ids.RELAY).data[7] = 0; return ga(k, o); };
  const r = await haltRun(hargs(w), {}, { rpc: w.rpc }); assert.equal(r.code, 2, JSON.stringify(r.out));
  assert.ok(r.out.some((o) => o.event === "noop-unconfirmed" && /halt=0 on the confirming read/.test(o.reason)), JSON.stringify(r.out)); assert.equal(w.rpc.sent.length, 0);
});
test("H4: the confirming read of a cfg that is behind the Clock slot (30+ slots) is not a confirmation", async () => {
  const w = haltWorld(hdir, G, { halt: 1 }); const ga = w.rpc.getAccount.bind(w.rpc);
  w.rpc.getAccount = async (k, o) => { const r = await ga(k, o); return k === w.ids.RELAY ? { ...r, slot: r.slot - 500n } : r; };
  const r = await haltRun(hargs(w), {}, { rpc: w.rpc }); assert.equal(r.code, 2, JSON.stringify(r.out)); assert.ok(r.out.some((o) => o.event === "noop-unconfirmed" && /behind the Clock slot/.test(o.reason)));
});

// ================================================================ M: the 3 surviving mutants
test("M1: a bare getBalance answer (a proxy that drops the context) through ctx.rpc.read makes the keeper check not evaluated (RPC_STALE_READ), not OK", async () => {
  const A = healthyStack(); A.rpc.balances.set("FP", 5_000_000_000n);
  const base = rpcFetch(() => ({ rpc: A.rpc }));
  const fetch = async (url, init) => { const b = JSON.parse(init.body); if (b.method === "getBalance") return new Response(JSON.stringify({ jsonrpc: "2.0", id: b.id, result: 5_000_000_000 }), { status: 200 }); return base(url, init); };
  const rpc = new RpcClient(["https://a.example"], { fetch, expectGenesis: "GENESIS", retries: 0, backoffMs: 0 });
  const rep = await runChecks({ rpc, cfg: manifestFor(), names: ["keeper"], state: {}, opts: { nowMs: Number(A.rpc.ts) * 1000, feePayer: "FP" } });
  assert.ok(!rep.ran.includes("keeper"), nonOk(rep).join()); assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" && r.subject === "keeper"), nonOk(rep).join());
});
test("M2: relay cfgs read by freshness from a node 1500 slots behind are a memo reused by state: state is judged stale too", async () => {
  const A = healthyStack(), B = healthyStack(); B.rpc.slot = A.rpc.slot - 1500n;
  const rpc = new Proxy(A.rpc, { get: (t, p) => (p === "getProgramAccounts" ? (pid, o) => (pid === RELAYP ? B.rpc.getProgramAccounts(pid, o) : t.getProgramAccounts(pid, o)) : typeof t[p] === "function" ? t[p].bind(t) : t[p]) });
  const rep = await runChecks({ rpc, cfg: manifestFor(), names: ["freshness", "state"], state: {}, opts: { nowMs: Number(A.rpc.ts) * 1000 } });
  assert.ok(!rep.ran.includes("freshness") && !rep.ran.includes("state"), `ran ${rep.ran}`);
  assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" && r.subject === "state"), nonOk(rep).join());
});
test("M3: getMultiple over 101 keys: a second page with no context slot makes the whole answer slotless (null), in either order", async () => {
  const keys = Array.from({ length: 101 }, (_, i) => key(`m3-${i}`));
  for (const slotlessPage of [0, 1]) {
    let n = 0;
    const fetch = async (url, init) => { const b = JSON.parse(init.body), page = n++, vals = b.params[0].map(() => null); return new Response(JSON.stringify({ jsonrpc: "2.0", id: b.id, result: page === slotlessPage ? vals : { context: { slot: 100 + page }, value: vals } }), { status: 200 }); };
    const r = await new RpcClient(["https://a.example"], { fetch, retries: 0, backoffMs: 0 }).getMultiple(keys);
    assert.equal(r.slot, null, `page ${slotlessPage} slotless`); assert.equal(r.accounts.length, 101);
  }
});

// ================================================================ docs
test("docs: RB-4 and RB-8 do not say a runbook fails to map 977; RB-8 gives the root-entry read (PDA frrt, byte 192 + rootIdx*176 + 161, rootIdx = cfg byte 346); RB-5 has no keeper line number as its only cite", () => {
  const rb = (n) => fs.readFileSync(path.join(OPS, "runbooks", fs.readdirSync(path.join(OPS, "runbooks")).find((f) => f.startsWith(n))), "utf8");
  for (const n of ["RB-4", "RB-8"]) { assert.doesNotMatch(rb(n), /no alert or runbook maps/); assert.match(rb(n), /RB-2 step 1 and RB-5 name it/); }
  assert.match(rb("RB-8"), /## Reading the root entry by hand/); assert.match(rb("RB-8"), /"frrt"/); assert.match(rb("RB-8"), /192 \+ idx \* 176 \+ 161/); assert.match(rb("RB-8"), /cfg\.data\[346\]/);
  assert.doesNotMatch(rb("RB-5"), /liquidation\.ts:341/);
});
