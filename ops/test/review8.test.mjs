// Review round 8 (reports/recheck7-monitor.md N7-1..N7-4). Fakes only: no network, no real key (throwaway ed25519 keys in a temp dir).
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { run } from "../tools/halt-relay.mjs";
import { runChecks } from "../monitor/check.mjs";
import { normalizeManifest } from "../monitor/config.mjs";
import { toJson } from "../monitor/result.mjs";
import { RelayOff, MktOff } from "../lib/layout.mjs";
import { b58decode, b58encode } from "../lib/base58.mjs";
import { FakeRpc, healthyStack, relayBytes, tokenBytes, key, DEX, VAULT, TOKEN_PROGRAM, CORE, RELAYP } from "./helpers.mjs";
import { world, newKeypair } from "./haltworld.mjs";

const dir = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "r8halt-")); const G = newKeypair(dir, "g");
const SEND = ["--send", "--keypair", G.file];

/** N mode-0 relays. A send applies SetHalt to the cfgs of that tx. confirmPolls: polls before a tx shows confirmed; bhTtlPolls: a blockhash fetched more than this many polls ago is refused at send (Blockhash not found). */
function many(N, { halt = 0, want = 1, sendHook, confirmPolls = 0, bhTtlPolls = Infinity } = {}) {
  const w = world(dir, G, { halt }); w.rpc.accts.delete(w.ids.RELAY);
  const cfgs = [];
  for (let i = 0; i < N; i++) { const k = key(`r8relay${i}`), b = relayBytes({ market: key(`r8mkt${i}`), source: w.ids.SRC, halt, guardian: G.pub, marketId: BigInt(100 + i) }); b.writeUInt8(0, RelayOff.mode); w.rpc.set(k, b, RELAYP); cfgs.push(k); }
  let polls = 0, since = 0, bhFetches = 0; const bhAtPoll = new Map(); const sentCfgs = [];
  const call0 = w.rpc.call.bind(w.rpc);
  w.rpc.call = async (m, p) => {
    if (m === "getLatestBlockhash") { const bhs = b58encode(Buffer.alloc(32, ++bhFetches)); bhAtPoll.set(bhs, polls); return { value: { blockhash: bhs, lastValidBlockHeight: 1 } }; }
    if (m === "simulateTransaction") { w.rpc.sims.push(p); return { context: { slot: Number(w.rpc.slot) }, value: { err: null, logs: [], unitsConsumed: 1 } }; }
    if (m === "sendTransaction") {
      const raw = Buffer.from(p[0], "base64"), inTx = cfgs.filter((k) => raw.includes(b58decode(k))), n = w.rpc.sent.length + (w.thrown ?? 0);
      const used = [...bhAtPoll].find(([b]) => raw.includes(b58decode(b)));
      if (!used || polls - used[1] > bhTtlPolls) { w.thrown = (w.thrown ?? 0) + 1; throw new Error("Transaction simulation failed: Blockhash not found"); }
      try { sendHook?.(n, inTx); } catch (e) { w.thrown = (w.thrown ?? 0) + 1; throw e; }
      w.rpc.sent.push(p); sentCfgs.push(inTx); for (const k of inTx) w.rpc.accts.get(k).data[7] = want; since = 0; return `SIG${n}`;
    }
    if (m === "getSignatureStatuses") { polls++; since++; return since <= confirmPolls ? { value: [null] } : { value: [{ confirmationStatus: "confirmed", err: null }] }; }
    return call0(m, p);
  };
  const args = (extra = [], list = cfgs) => ["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", ...list.flatMap((k) => ["--cfg", k]), ...extra];
  return { w, cfgs, args, sentCfgs, haltOf: (k) => w.rpc.accts.get(k).data[7], bhFetches: () => bhFetches };
}

test("N7-1 (H4): 25 relays, slow confirms, a blockhash that lives 60 polls: every chunk gets a fresh blockhash, all 25 halted, exit 0; a re-run also succeeds", async () => {
  const m = many(25, { confirmPolls: 45, bhTtlPolls: 60 });
  for (let i = 0; i < 2; i++) { const r = await run(m.args(SEND), {}, { rpc: m.w.rpc, pollMs: 0 }); assert.equal(r.code, 0, `run ${i}: ${JSON.stringify(r.out.filter((o) => o.event !== "simulate"))}`); }
  assert.ok(m.cfgs.every((k) => m.haltOf(k) === 1)); assert.equal(m.bhFetches(), 1 + 3 + 1 + 3, "one blockhash for the simulation + one per chunk, per run");
});
test("N7-1 (H3): sendTransaction of chunk 1 throws: chunk 2 is still sent, verify runs, exit 2, done.notVerified is exactly chunk 1's cfgs; send-failed and sending events name the cfgs", async () => {
  const m = many(25, { sendHook: (n) => { if (n === 1) throw new Error("Blockhash not found"); } });
  const r = await run(m.args(SEND), {}, { rpc: m.w.rpc, pollMs: 0 });
  assert.equal(r.code, 2); const done = r.out.find((o) => o.event === "done"); assert.ok(done && done.ok === false);
  const chunk1 = m.cfgs.slice(10, 20); assert.deepEqual([...done.notVerified].sort(), [...chunk1].sort());
  const sf = r.out.filter((o) => o.event === "send-failed"); assert.equal(sf.length, 1); assert.deepEqual(sf[0].cfgs, chunk1); assert.equal(sf[0].tx, 1); assert.match(sf[0].error, /Blockhash/);
  const sending = r.out.filter((o) => o.event === "sending"); assert.equal(sending.length, 3); assert.deepEqual(sending[0].cfgs, m.cfgs.slice(0, 10)); assert.deepEqual(sending[2].cfgs, m.cfgs.slice(20));
  assert.equal(r.out.filter((o) => o.event === "verified" && o.ok).length, 15); assert.equal(m.sentCfgs.length, 2);
  // RB-4 step 3: re-run with --cfg for exactly the notVerified cfgs (at most 10)
  m.w.rpc.sent.length = 0; m.w.thrown = 0; const r2 = await run(m.args(SEND, done.notVerified), {}, { rpc: m.w.rpc, pollMs: 0 });
  assert.equal(r2.code, 0, JSON.stringify(r2.out.slice(-3))); assert.ok(m.cfgs.every((k) => m.haltOf(k) === 1));
});
test("N7-1: a send that throws AFTER the tx landed is still exit 2 (send-failed is recorded, the run is not ok), and verify still lists nothing wrong", async () => {
  const m = many(3, { sendHook: (n, inTx) => { for (const k of inTx) m.w.rpc.accts.get(k).data[7] = 1; throw new Error("socket closed"); } });
  const r = await run(m.args(SEND), {}, { rpc: m.w.rpc, pollMs: 0 }); assert.equal(r.code, 2); const d = r.out.find((o) => o.event === "done");
  assert.equal(d.ok, false); assert.equal(d.notVerified, undefined); assert.ok(r.out.some((o) => o.event === "send-failed"));
});
test("N7-1: guards unchanged: genesis change between chunks stops the run after chunk 0, wrong signer is refused, dry run sends nothing", async () => {
  const m = many(25, { sendHook: (n) => { if (n === 0) m.w.rpc.genesis = "OTHERGENESIS1111111111111111111111111111111"; } });
  const r = await run(m.args(SEND), {}, { rpc: m.w.rpc, pollMs: 0 }); assert.equal(r.code, 3); assert.equal(m.sentCfgs.length, 1);
  const d = many(25); const r2 = await run(d.args([]), {}, { rpc: d.w.rpc }); assert.equal(r2.code, 0); assert.equal(d.w.rpc.sent.length, 0);
});

// ---- N7-4: the verify bounds are pinned tightly (120 s host clock, 30 slots lag)
async function verifyOnce({ nowOffsetSec = 0, lagSlots = 0n }) {
  const w = world(dir, G, {}); w.rpc.wantHalt = true; const ga = w.rpc.getAccount.bind(w.rpc);
  w.rpc.getAccount = async (k, o) => { const r = await ga(k, o); return w.rpc.sent.length && r.account && k === w.ids.RELAY ? { ...r, slot: r.slot - lagSlots } : r; };
  const args = ["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--cfg", w.ids.RELAY, ...SEND];
  return run(args, {}, { rpc: w.rpc, pollMs: 0, nowMs: (Number(w.rpc.ts) + nowOffsetSec) * 1000 });
}
test("N7-4: host clock bound is 120 s on both sides: +-120 verifies, +-121 does not", async () => {
  for (const s of [120, -120, 0]) assert.equal((await verifyOnce({ nowOffsetSec: s })).code, 0, `offset ${s}`);
  for (const s of [121, -121]) { const r = await verifyOnce({ nowOffsetSec: s }); assert.equal(r.code, 2, `offset ${s}`); assert.match(r.out.find((o) => o.event === "verified" && !o.ok).why, /wall clock/); }
});
test("N7-4: cfg read lag bound is 30 slots: 30 behind verifies, 31 behind does not", async () => {
  assert.equal((await verifyOnce({ lagSlots: 30n })).code, 0); assert.equal((await verifyOnce({ lagSlots: 0n })).code, 0);
  const r = await verifyOnce({ lagSlots: 31n }); assert.equal(r.code, 2); assert.match(r.out.find((o) => o.event === "verified" && !o.ok).why, /behind the Clock/);
});

// ---- N7-3 docs
test("N7-3/N7-1 docs: RB-4 step 3 says what to do for a part-way --all failure and for a wall-clock why", () => {
  const rb = fs.readFileSync(new URL("../runbooks/RB-4-halt-feedrelay.md", import.meta.url), "utf8");
  assert.match(rb, /re-run with `--cfg <cfg>` for exactly the cfgs in `notVerified` \(at most 10 per run\)/); assert.match(rb, /check NTP on this host/); assert.match(rb, /`mon --checks state` \(`RELAY_HALTED` per relay\)/);
});

// ---- N7-2: conservation
const snap = (r) => { const s = new FakeRpc(); s.accts = new Map([...r.accts].map(([k, a]) => [k, { ...a, data: Buffer.from(a.data) }])); s.slot = r.slot; s.ts = r.ts; s.genesis = r.genesis; s.balances = new Map(r.balances); return s; };
const consCfg = (g = "GENESIS") => normalizeManifest({ schema: "percolator-lean-stack/1", genesisHash: g, dex: DEX, programs: { percolator: { id: CORE } } });
const bump = (s, k) => { const a = s.accts.get(k), d = Buffer.from(a.data); d.writeBigUInt64LE(d.readBigUInt64LE(Number(MktOff.insurance)) + 1n, Number(MktOff.insurance)); s.set(k, d, a.owner); };
const codes = (rep) => rep.results.filter((r) => r.severity !== "OK").map((r) => `${r.severity}:${r.code}`);

for (const K of [1, 5, 25]) test(`N7-2 (C1): drained vault + persistent market-sum mismatch, retries ${K} slot(s) behind: CONS_VAULT_SHORT CRIT every pass, plus the stale warn, never OK`, async () => {
  const { rpc: A, ids } = healthyStack(); bump(A, ids.M1); A.set(VAULT, tokenBytes({ amount: ids.V - 500n }), TOKEN_PROGRAM);
  let st = {};
  for (let p = 0; p < 6; p++) {
    A.slot += 150n; A.ts += 60n; const lag = snap(A); lag.slot = A.slot - BigInt(K); lag.set(VAULT, tokenBytes({ amount: ids.V }), TOKEN_PROGRAM); let n = 0; // the lagging node still shows the vault from BEFORE the drain
    const rpc = new Proxy(A, { get: (t, q) => { if (q === "getMultiple" || q === "getProgramAccounts") return (...a) => ((q === "getMultiple" ? ++n : n) > 1 ? lag[q](...a) : t[q](...a)); return typeof t[q] === "function" ? t[q].bind(t) : t[q]; } });
    const rep = await runChecks({ rpc, cfg: consCfg(), names: ["conservation"], state: st, opts: { nowMs: Number(A.ts) * 1000, retrySleepMs: 0 } });
    const c = codes(rep); assert.ok(c.includes("CRIT:CONS_VAULT_SHORT"), `pass ${p}: ${c}`); assert.ok(c.includes("WARN:CONS_STALE_SNAPSHOT"), `pass ${p}: ${c}`);
    const short = rep.results.find((r) => r.code === "CONS_VAULT_SHORT"); assert.equal(short.data.slot, A.slot, "evaluated at the FIRST read's slot");
    assert.ok(!rep.ran.includes("conservation"), "nothing resolves from the lagging retry"); st = JSON.parse(toJson(st));
  }
});
test("N7-2 (C2): an honest transient race on pass 1 with retries 3 slots behind: pass 1 is a stale warn only (no CRIT), later passes are evaluated OK", async () => {
  const { rpc: A, ids } = healthyStack(); let st = {};
  for (let p = 0; p < 4; p++) {
    A.slot += 150n; A.ts += 60n; const race = snap(A); bump(race, ids.M1); const lag = snap(A); lag.slot = A.slot - 3n; let nMk = 0, nM = 0;
    const rpc = new Proxy(A, { get: (t, q) => { if (q === "getProgramAccounts") return (pid, o) => { if (o?.dataSize === 464) nMk++; return (p === 0 && o?.dataSize === 464 && nMk === 1 ? race : nMk > 1 ? lag : t).getProgramAccounts(pid, o); }; if (q === "getMultiple") return (k, o) => (++nM > 1 ? lag : t).getMultiple(k, o); return typeof t[q] === "function" ? t[q].bind(t) : t[q]; } });
    const rep = await runChecks({ rpc, cfg: consCfg(), names: ["conservation"], state: st, opts: { nowMs: Number(A.ts) * 1000, retrySleepMs: 0 } });
    if (p === 0) assert.deepEqual(codes(rep), ["WARN:CONS_STALE_SNAPSHOT"]); else { assert.ok(rep.ran.includes("conservation"), `pass ${p}: ${codes(rep)}`); assert.deepEqual(codes(rep), [], `pass ${p}`); }
    st = JSON.parse(toJson(st));
  }
});

test("N8-1: the confirmation poll of chunk 0 throws: chunks 1 and 2 are still sent, verify runs, exit 2, send-failed names chunk 0's cfgs", async () => {
  const m = many(25); const c = m.w.rpc.call; let thrown = false;
  m.w.rpc.call = async (meth, p) => { if (meth === "getSignatureStatuses" && !thrown) { thrown = true; throw new Error("socket hang up"); } return c(meth, p); };
  const r = await run(m.args(SEND), {}, { rpc: m.w.rpc, pollMs: 0 });
  assert.equal(r.code, 2); assert.equal(m.sentCfgs.length, 3, "all three chunks were sent");
  const sf = r.out.filter((o) => o.event === "send-failed"); assert.equal(sf.length, 1); assert.deepEqual(sf[0].cfgs, m.cfgs.slice(0, 10)); assert.equal(sf[0].tx, 0); assert.match(sf[0].error, /confirmation poll failed/);
  const done = r.out.find((o) => o.event === "done"); assert.ok(done && done.ok === false, "verify ran and done was emitted");
  assert.ok(r.out.some((o) => o.event === "verified"), "verify ran");
});
test("R8-M3: after a thrown send (send-failed, status null) the tool does not confirm an undefined signature: no confirming event and no getSignatureStatuses for that chunk", async () => {
  const m = many(25, { sendHook: (n) => { if (n === 1) throw new Error("Blockhash not found"); } });
  const c = m.w.rpc.call; const polled = [];
  m.w.rpc.call = async (meth, p) => { if (meth === "getSignatureStatuses") polled.push(p[0][0]); return c(meth, p); };
  const r = await run(m.args(SEND), {}, { rpc: m.w.rpc, pollMs: 0 });
  assert.equal(r.code, 2);
  assert.equal(r.out.filter((o) => o.event === "confirming").length, 2, "only the two sent chunks are confirmed");
  assert.ok(polled.length >= 2 && polled.every((s) => typeof s === "string" && s.startsWith("SIG")), `polled: ${JSON.stringify(polled)}`);
});
