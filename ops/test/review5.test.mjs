// Review round 5 (reports/recheck4-monitor.md, head 5bfaad34): one test per finding, and the class behind them.
//   NEW-4 the full ProgramData read in integrity is not observed: a lagging node hides a malicious upgrade or resolves INTEG_HASH_MISMATCH
//   CLASS every RPC read goes through RpcClient.read -> { value, slot, endpoint }; the generic stale-read rule applies to every check by default (ctx.rpc records)
//   LOW-A the stale-markets branch of conservation does not record the fresh pair's slot       LOW-B the 2 surviving mutants (M2, M3)
//   INFO  getMultiple reported the LAST page's slot (now the oldest)
// Every test here FAILS on 5bfaad34 and passes after the fix (see reports/fix5-monitor.md).
import { test } from "node:test";
import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import { RpcClient, CLOCK_SYSVAR, CONTEXT_METHODS, SLOTLESS_OPT_OUT } from "../lib/rpc.mjs";
import { runChecks, CHECKS } from "../monitor/check.mjs";
import { makeCtx } from "../monitor/ctx.mjs";
import { normalizeManifest } from "../monitor/config.mjs";
import { ok } from "../monitor/result.mjs";
import { AlertRouter, configFromEnv } from "../monitor/alerts.mjs";
import { FakeRpc, healthyStack, manifestFor, rpcFetch, key, kb, tokenBytes, DEX, VAULT, TOKEN_PROGRAM } from "./helpers.mjs";

const OPS = new URL("..", import.meta.url).pathname;
const MIN = 60_000, T0 = Date.parse("2026-12-21T00:00:00Z");
const bind = (t, p) => (typeof t[p] === "function" ? t[p].bind(t) : t[p]);
const recorder = (state = {}) => { const sent = []; const router = new AlertRouter({ sinks: [{ name: "p", role: "primary", send: async (m) => sent.push(`${m.kind}:${m.code}`) }], state, config: configFromEnv({}) }); return { sent, router }; };
const nonOk = (rep) => rep.results.filter((r) => r.severity !== "OK").map((r) => `${r.severity}:${r.code}:${r.subject}`);
const has = (rep, code) => rep.results.some((r) => r.code === code);

// ================================================================ NEW-4: integrity, the full ProgramData read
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
const icfg = (prog) => normalizeManifest({ schema: "percolator-lean-stack/1", genesisHash: "GENESIS", programs: { launcher: { id: prog, sha256: sha(ELF), len: ELF.length, upgradeAuthority: null } } });
const ipass = async (rpc, clockOf, cfg, state, router, i) => {
  const rep = await runChecks({ rpc, cfg, names: ["integrity"], state, opts: { nowMs: Number(clockOf.ts) * 1000 } });
  if (router) await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated });
  return rep;
};
/** the header (getMultipleAccounts) and the Clock come from `main`; the full ProgramData (getAccountInfo) from `other` */
const fullFrom = (main, other) => new Proxy(main, { get: (t, p) => (p === "getAccount" ? (k, o) => other.getAccount(k, o) : bind(t, p)) });
const behind = (rpc, by) => { const b = new FakeRpc(); deploy(b); b.slot = rpc.slot - by; b.ts = rpc.ts - by * 2n / 5n; return b; };
const tickAll = (n, ...rs) => { for (const r of rs) { r.slot += n; r.ts += n * 2n / 5n; } };

test("NEW-4 I1: the full ProgramData read from a lagging node (pre-upgrade bytes) does not hide a malicious upgrade, and nothing is cached from it", async () => {
  const A = new FakeRpc(), { prog } = deploy(A), B = behind(A, 1500n), cfg = icfg(prog), state = {}, { sent, router } = recorder(state);
  assert.ok((await ipass(A, A, cfg, state, router, 0)).ran.includes("integrity"));
  tickAll(10n, A); deploy(A, { elf: evil(), slot: A.slot - 5n }); // the malicious upgrade lands on the current node (deploy slot 2005)
  const rep = await ipass(fullFrom(A, B), A, cfg, state, router, 1);
  assert.ok(!rep.ran.includes("integrity"), nonOk(rep).join()); assert.ok(has(rep, "INTEG_READ_INCONSISTENT"));
  assert.equal(state.integrity[prog].slot, "77", "the pre-upgrade read is not cached under the new deploy slot 2005");
  const rep2 = await ipass(A, A, cfg, state, router, 2); // every read is current again: the bad code is seen at once, not after the cache hour
  assert.ok(has(rep2, "INTEG_HASH_MISMATCH"), nonOk(rep2).join()); assert.ok(sent.includes("FIRING:INTEG_HASH_MISMATCH"), sent.join());
});
test("NEW-4 I1b: the lagging node is INSIDE the slot bound (5 behind) but holds the pre-upgrade bytes: the deploy slot of the full read is what refuses it", async () => {
  const A = new FakeRpc(), { prog } = deploy(A), cfg = icfg(prog), state = {};
  await ipass(A, A, cfg, state, null, 0); tickAll(10n, A); deploy(A, { elf: evil(), slot: A.slot - 5n });
  const B = behind(A, 5n); // 2005: deploy slot 77 in its ProgramData
  const rep = await ipass(fullFrom(A, B), A, cfg, state, null, 1);
  assert.ok(!has(rep, "RPC_STALE_READ"), "the generic bound does not see it"); assert.ok(has(rep, "INTEG_READ_INCONSISTENT")); assert.ok(!rep.ran.includes("integrity"));
  assert.equal(state.integrity[prog].slot, "77");
});
test("NEW-4 I1c: the same deploy slot but a full read far behind the Clock is not hashed or cached either", async () => {
  const A = new FakeRpc(), { prog } = deploy(A), B = behind(A, 1500n), state = {};
  const rep = await ipass(fullFrom(A, B), A, icfg(prog), state, null, 0);
  assert.ok(!rep.ran.includes("integrity")); assert.ok(has(rep, "INTEG_READ_INCONSISTENT"));
  assert.equal(state.integrity[prog].hashOk, undefined, "no hash result is cached from a read behind the Clock");
});
test("NEW-4: a full read that finds no account (header said there is one) is incomplete, not a CRIT 'vanished' and not OK", async () => {
  const A = new FakeRpc(), { prog, pd } = deploy(A), B = behind(A, 0n); B.del(pd);
  const rep = await ipass(fullFrom(A, B), A, icfg(prog), {}, null, 0);
  assert.ok(has(rep, "INTEG_READ_INCONSISTENT")); assert.ok(!rep.ran.includes("integrity")); assert.ok(!rep.results.some((r) => r.code === "INTEG_SUMMARY" && /1\/1/.test(r.reason)));
});
test("NEW-4 I2: INTEG_HASH_MISMATCH is FIRING; one pass with a lagging full read does NOT resolve it, and later fresh passes keep it open", async () => {
  const A = new FakeRpc(), { prog } = deploy(A, { elf: evil(), slot: 2000n - 5n }), B = behind(A, 1500n), cfg = icfg(prog), state = {}, { sent, router } = recorder(state);
  for (let i = 0; i < 6; i++) { if (i) tickAll(150n, A, B); await ipass(i === 1 ? fullFrom(A, B) : A, A, cfg, state, router, i); }
  assert.ok(sent.includes("FIRING:INTEG_HASH_MISMATCH"), sent.join()); assert.ok(!sent.some((x) => x.startsWith("RESOLVED")), sent.join());
});
test("NEW-4 I2b: a real fix (the certified ELF redeployed) still resolves INTEG_HASH_MISMATCH after clean fresh passes", async () => {
  const A = new FakeRpc(), { prog } = deploy(A, { elf: evil(), slot: 1995n }), cfg = icfg(prog), state = {}, { sent, router } = recorder(state);
  await ipass(A, A, cfg, state, router, 0); tickAll(10n, A); deploy(A, { slot: A.slot - 2n });
  for (let i = 1; i < 5; i++) await ipass(A, A, cfg, state, router, i);
  assert.ok(sent.includes("RESOLVED:INTEG_HASH_MISMATCH"), sent.join());
});
test("NEW-4 I3: a mid-pass failover (the primary answers the header, then 429s the full read) onto a lagging fallback does not resolve INTEG_HASH_MISMATCH", async () => {
  const A = new FakeRpc(), { prog } = deploy(A, { elf: evil(), slot: 1995n }), B = behind(A, 1500n), cfg = icfg(prog), state = {}, { sent, router } = recorder(state);
  let flaky = false;
  const fetch = rpcFetch((host, m, p) => (host === "a.example" ? (flaky && m === "getAccountInfo" && p[0] !== CLOCK_SYSVAR ? { status: 429 } : { rpc: A }) : { rpc: B }));
  for (let i = 0; i < 5; i++) {
    flaky = i === 1; if (i) tickAll(150n, A, B);
    const rpc = new RpcClient(["https://a.example", "https://b.example"], { fetch, expectGenesis: "GENESIS", retries: 0, backoffMs: 0 }); // cron: a new client (process) per pass
    const rep = await runChecks({ rpc, cfg, names: ["integrity"], state, opts: { nowMs: Number(A.ts) * 1000 } });
    await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated });
    if (i === 1) { assert.ok(has(rep, "RPC_FAILOVER")); assert.ok(!rep.ran.includes("integrity")); }
  }
  assert.ok(sent.includes("FIRING:INTEG_HASH_MISMATCH") && !sent.some((x) => x.startsWith("RESOLVED")), sent.join());
});

// ================================================================ CLASS: every read goes through one method and is slot-checked by default
const lagRead = (main, other, methods) => new Proxy(main, { get: (t, p) => (methods.includes(p) ? (...a) => other[p](...a) : bind(t, p)) });
async function withCheck(name, fn, body) { CHECKS[name] = fn; try { return await body(); } finally { delete CHECKS[name]; } }
const synth = (reads) => async (ctx) => { await reads(ctx); return [ok("synthetic", "SYN_OK", "x", "read something")]; };
const runSyn = (rpc, name = "synthetic") => runChecks({ rpc, cfg: manifestFor(), names: [name], state: {}, opts: { nowMs: Number(rpc.ts) * 1000 } });

test("CLASS: a check that reads through ctx.rpc.getMultiple without recording anything is still stale-checked (the rule is the default, not an opt-in)", async () => {
  const A = healthyStack(), B = healthyStack(); B.rpc.slot = A.rpc.slot - 1500n;
  await withCheck("synthetic", synth((ctx) => ctx.rpc.getMultiple([DEX, VAULT])), async () => {
    const fresh = await runSyn(A.rpc); assert.ok(fresh.ran.includes("synthetic"), nonOk(fresh).join());
    const rep = await runSyn(lagRead(A.rpc, B.rpc, ["getMultiple"])); assert.ok(!rep.ran.includes("synthetic")); assert.ok(has(rep, "RPC_STALE_READ"));
  });
});
test("CLASS: the same for ctx.rpc.getAccount, ctx.rpc.getProgramAccounts and ctx.rpc.read; and a read with no slot counts as stale", async () => {
  const A = healthyStack(), B = healthyStack(); B.rpc.slot = A.rpc.slot - 1500n;
  const reads = { getAccount: (ctx) => ctx.rpc.getAccount(DEX), getProgramAccounts: (ctx) => ctx.rpc.getProgramAccounts(manifestFor().corePid, { dataSize: 464 }), read: (ctx) => ctx.rpc.read("getBalance", ["x"]) };
  for (const [m, f] of Object.entries(reads)) await withCheck("synthetic", synth(f), async () => {
    assert.ok((await runSyn(A.rpc)).ran.includes("synthetic"), m);
    const rep = await runSyn(lagRead(A.rpc, B.rpc, [m])); assert.ok(!rep.ran.includes("synthetic"), m); assert.ok(has(rep, "RPC_STALE_READ"), m);
  });
  const noSlot = new Proxy(A.rpc, { get: (t, p) => (p === "getAccount" ? async (...a) => ({ ...(await t.getAccount(...a)), slot: null }) : bind(t, p)) });
  await withCheck("synthetic", synth((ctx) => ctx.rpc.getAccount(DEX)), async () => { const rep = await runSyn(noSlot); assert.ok(!rep.ran.includes("synthetic")); assert.ok(has(rep, "RPC_STALE_READ")); });
});
test("CLASS: the keeper fee-payer balance (getBalance) is slot-checked too: a lagging node cannot show a fee payer that is no longer there", async () => {
  const A = healthyStack(), B = healthyStack(); B.rpc.slot = A.rpc.slot - 1500n; A.rpc.balances.set("FP", 5_000_000_000n); B.rpc.balances.set("FP", 5_000_000_000n);
  const run = (rpc) => runChecks({ rpc, cfg: manifestFor(), names: ["keeper"], state: {}, opts: { feePayer: "FP", nowMs: Number(A.rpc.ts) * 1000 } });
  assert.ok((await run(A.rpc)).ran.includes("keeper"));
  const rep = await run(lagRead(A.rpc, B.rpc, ["read"])); assert.ok(!rep.ran.includes("keeper")); assert.ok(has(rep, "RPC_STALE_READ"));
});
test("CLASS: a check cannot use the raw `call` (no slot) or read the Clock itself; read() of an unlisted slotless method is refused", async () => {
  const { rpc } = healthyStack(), ctx = makeCtx({ rpc, cfg: manifestFor() });
  assert.throws(() => ctx.rpc.call("getBalance", ["x"]), /rpc\.call/); assert.throws(() => ctx.rpc.getClock(), /ctx\.clock/);
  const c = new RpcClient(["https://a.example"], { fetch: rpcFetch(() => ({ rpc })), retries: 0 });
  await assert.rejects(c.call("getAccountInfo", [DEX]), /RpcClient\.read/); await assert.rejects(c.call("getBalance", ["x"]), /RpcClient\.read/);
  await assert.rejects(c.read("getRecentPrioritizationFees", []), /SLOTLESS_OPT_OUT|allow-list/);
  c.allow = new Set([...c.allow, "getRecentPrioritizationFees"]); await assert.rejects(c.read("getRecentPrioritizationFees", []), /SLOTLESS_OPT_OUT/);
});
test("CLASS: every entry of the opt-out list carries a written reason, and no opt-out method is also a context method", () => {
  for (const [m, why] of Object.entries(SLOTLESS_OPT_OUT)) { assert.ok(typeof why === "string" && why.length >= 30, `${m} needs a written reason`); assert.ok(!CONTEXT_METHODS.has(m), m); }
});
test("CLASS: RpcClient.read returns { value, slot, endpoint }; the endpoint is the one that served THAT call (after a failover)", async () => {
  const { rpc } = healthyStack(); rpc.slot = 4242n;
  const c = new RpcClient(["https://a.example", "https://b.example"], { fetch: rpcFetch((h) => (h === "a.example" ? { status: 500 } : { rpc })), retries: 0, backoffMs: 0 });
  const r = await c.read("getAccountInfo", [DEX, { encoding: "base64" }]);
  assert.equal(r.slot, 4242n); assert.equal(r.endpoint, "https://b.example"); assert.ok(r.value?.data, "value is the account");
  assert.equal((await c.getAccount(DEX)).endpoint, "https://b.example");
  const g = await c.read("getGenesisHash"); assert.equal(g.slot, null); assert.equal(g.slotless, true);
  const noCtx = new RpcClient(["https://a.example"], { fetch: async (u, init) => { const { id, method } = JSON.parse(init.body); return new Response(JSON.stringify({ jsonrpc: "2.0", id, result: method === "getGenesisHash" ? "GENESIS" : { value: null } })); }, retries: 0, expectGenesis: "GENESIS" });
  assert.equal((await noCtx.read("getAccountInfo", [DEX])).slot, null, "a {value} answer whose context is missing has no slot (never a fresh one)");
  const bare = new RpcClient(["https://a.example"], { fetch: rpcFetch(() => ({ rpc, bare: true })), retries: 0 });
  assert.equal((await bare.getProgramAccounts(manifestFor().corePid, { dataSize: 464 })).slot, null);
});
test("INFO: getMultiple over several pages reports the OLDEST page's slot (it reported the last page's)", async () => {
  let n = 0;
  const fetch = async (url, init) => { const { id, method, params } = JSON.parse(init.body); const result = method === "getGenesisHash" ? "GENESIS" : { context: { slot: ++n === 1 ? 500 : 2000 }, value: params[0].map(() => null) }; return new Response(JSON.stringify({ jsonrpc: "2.0", id, result })); };
  const c = new RpcClient(["https://a.example"], { fetch, retries: 0, expectGenesis: "GENESIS" });
  const r = await c.getMultiple(Array.from({ length: 150 }, (_, i) => key(`k${i}`))); assert.equal(r.slot, 500n);
});
test("CLASS: a whole pass through RpcClient reads chain state only through read(): the raw call is used for the genesis hash and nothing else", async () => {
  const A = healthyStack(); A.rpc.balances.set("FP", 5_000_000_000n); const calls = [];
  const c = new RpcClient(["https://a.example"], { fetch: rpcFetch(() => ({ rpc: A.rpc })), expectGenesis: "GENESIS", retries: 0 }), call = c.call.bind(c); c.call = (m, p) => { calls.push(m); return call(m, p); };
  const rep = await runChecks({ rpc: c, cfg: manifestFor(), state: {}, opts: { feePayer: "FP", retrySleepMs: 0, deepEvery: 1, nowMs: Number(A.rpc.ts) * 1000 } });
  assert.ok(["conservation", "freshness", "state", "keeper"].every((n) => rep.ran.includes(n)), nonOk(rep).join());
  assert.ok(calls.length > 0 && calls.every((m) => m === "getGenesisHash"), `raw calls: ${calls.join()}`);
});

// ================================================================ LOW-A and the 2 surviving mutants
test("LOW-A (W8b): the stale-markets branch records the fresh pair's slot, so pre-incident data inside the 30-slot bound cannot resolve CONS_VAULT_SHORT", async () => {
  const A = healthyStack(), B = healthyStack(), C = healthyStack(), S0 = A.rpc.slot; B.rpc.slot = S0 - 1500n;
  const cfg = manifestFor(), state = {}, { sent, router } = recorder(state); let ph = 0;
  const rpc = new Proxy(A.rpc, { get: (t, p) => {
    if (p === "getProgramAccounts") return (...a) => (ph === 1 ? B.rpc : ph >= 2 ? C.rpc : A.rpc).getProgramAccounts(...a);
    if (p === "getMultiple" && ph >= 2) return (...a) => C.rpc.getMultiple(...a);
    if (p === "getAccount" && ph >= 2) return (k, o) => C.rpc.getAccount(k, o);
    return bind(t, p);
  } });
  const go = async (i) => { ph = i; const rep = await runChecks({ rpc, cfg, names: ["conservation"], state, opts: { retrySleepMs: 0, deepEvery: 1, nowMs: Number(A.rpc.ts) * 1000 } }); await router.process(rep.results, T0 + i * MIN, { ran: rep.ran, notEvaluated: rep.notEvaluated }); return rep; };
  await go(0);
  A.rpc.set(VAULT, tokenBytes({ amount: A.ids.V - 5n }), TOKEN_PROGRAM); A.rpc.slot = S0 + 10n; A.rpc.ts += 4n; // the loss; markets come from a node 1500 behind
  const r1 = await go(1); assert.ok(has(r1, "CONS_VAULT_SHORT") && has(r1, "CONS_STALE_SNAPSHOT"), nonOk(r1).join());
  assert.equal(state.conservation[DEX].lastSlot, String(S0 + 10n), "the fresh pair's slot is kept even though the markets were stale");
  A.rpc.slot = S0 + 20n; A.rpc.ts += 4n; C.rpc.slot = S0 + 2n; // pass 2..4: pair and markets from a pre-incident node, 18 behind the Clock (inside the bound), older than the pair seen
  for (let i = 2; i < 5; i++) await go(i);
  assert.ok(sent.includes("FIRING:CONS_VAULT_SHORT"), sent.join()); assert.ok(!sent.some((x) => x.startsWith("RESOLVED")), sent.join());
});
test("LOW-A: an untrustworthy pass (clock skew) does not raise the highest slot from its fresh pair either", async () => {
  const A = healthyStack(), B = healthyStack(); B.rpc.slot = A.rpc.slot - 1500n; const state = {};
  const rpc = new Proxy(A.rpc, { get: (t, p) => (p === "getProgramAccounts" ? (...a) => B.rpc.getProgramAccounts(...a) : bind(t, p)) });
  const rep = await runChecks({ rpc, cfg: manifestFor(), names: ["conservation"], state, opts: { retrySleepMs: 0, deepEvery: 1, nowMs: Number(A.rpc.ts) * 1000 + 1_000_000 } }); // this host's wall clock is 1000 s ahead of the Clock: RPC_CLOCK_LAG
  assert.ok(has(rep, "RPC_CLOCK_LAG") && has(rep, "CONS_STALE_SNAPSHOT"), nonOk(rep).join()); assert.equal(state.conservation?.[DEX]?.lastSlot, undefined);
});
test("LOW-B M2: with no highest slot and an open per-market alert, that market's subject is NOT evaluated (held back), not only the Dex subject", async () => {
  const A = healthyStack(), cfg = manifestFor(), sub = `${cfg.dexes[0].label}:${DEX.slice(0, 8)}`;
  const state = { alerts: { [`conservation|CONS_OI_IMBALANCE|${sub}/market-2`]: { active: true }, [`conservation|CONS_SUM|${sub}`]: { active: true } }, conservation: {} };
  const rep = await runChecks({ rpc: A.rpc, cfg, names: ["conservation"], state, opts: { retrySleepMs: 0, nowMs: Number(A.rpc.ts) * 1000, deepEvery: 1 } });
  const ne = rep.notEvaluated.map((x) => `${x.code}|${x.subject}`);
  assert.ok(ne.includes(`CONS_OI_IMBALANCE|${sub}/market-2`), ne.join()); assert.ok(ne.includes(`CONS_SUM|${sub}`), ne.join());
});
test("LOW-B M3: a whole pass only 1, 5 or 20 slots behind the highest Clock slot already seen is stale (nothing evaluated), not just one 250 behind", async () => {
  for (const by of [1n, 5n, 20n]) {
    const A = healthyStack(), cfg = manifestFor(), state = {}, o = { retrySleepMs: 0, nowMs: Number(A.rpc.ts) * 1000, deepEvery: 1 };
    await runChecks({ rpc: A.rpc, cfg, names: ["state"], state, opts: o }); A.rpc.slot -= by;
    const rep = await runChecks({ rpc: A.rpc, cfg, names: ["state"], state, opts: o });
    assert.ok(!rep.ran.includes("state"), `${by} behind`); assert.ok(rep.results.some((r) => r.code === "RPC_STALE_READ" && r.subject === "clock"), `${by} behind`);
  }
});

// ================================================================ runbook wording (recheck 4 section 2, INFO)
const read = (f) => fs.readFileSync(`${OPS}${f}`, "utf8");
test("docs: RB-4 says un-halting a retired source does not restore cranks (SetHalt(0) lands, the cranks keep failing 977)", () => {
  const t = read("runbooks/RB-4-halt-feedrelay.md");
  assert.match(t, /`SetHalt\(0\)` on a cfg whose source is retired still lands/); assert.match(t, /un-halting does not restore cranks/); assert.doesNotMatch(t, /cannot be un-halted because its source is retired/);
});
test("docs: 'no signer can restore the feed' is qualified by a FeedRelay program upgrade (RB-8 step 2) wherever it is said", () => {
  for (const f of ["runbooks/RB-8-compromised-key.md", "runbooks/RB-4-halt-feedrelay.md", "runbooks/README.md"]) {
    const lines = read(f).split("\n").filter((l) => /RetireSource/.test(l) && /(no signer|no un-halt|never changed|for good|forever|final)/i.test(l));
    assert.ok(lines.length, f); for (const l of lines) assert.match(l, /short of a FeedRelay (program )?upgrade/i, `${f}: ${l.slice(0, 120)}`);
  }
});
test("docs: every runbook that describes RetireSource says plainly that NO monitor alert reads a retired source directly (it shows only as PRICE_*)", () => {
  for (const f of ["runbooks/RB-8-compromised-key.md", "runbooks/RB-4-halt-feedrelay.md", "runbooks/RB-2-stale-price-feed.md", "ALERTS.md"]) assert.match(read(f), /no monitor alert reads a retired (relay )?source/i, f);
});
test("docs: ALERTS.md documents INTEG_READ_INCONSISTENT, and RB-2 sends a 977 / retired-source look-alike to RB-8", () => {
  assert.match(read("ALERTS.md"), /\| integrity \| `INTEG_READ_INCONSISTENT` \|/);
  const rb2 = read("runbooks/RB-2-stale-price-feed.md"); assert.match(rb2, /977/); assert.match(rb2, /RB-8/);
});
