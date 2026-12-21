// Review round 7 (reports/recheck6-monitor.md, head ae91cc2a): one test per note.
//   N1  halt tool: SetHalt is idempotent, so EVERY selected relay is sent and EVERY selected relay is verified by a fresh read (exit 0 only if all are)
//   N2  conservation: a confirming re-read at a lower slot than the first read is not evaluated (never OK)
//   N3  a genesis change clears conservation's per-Dex highest slot, like state.rpc.readSlot
//   Q   the two surviving mutants of the recheck: one-sided host-clock check, verify covering only the first relay
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { run as haltRun } from "../tools/halt-relay.mjs";
import { runChecks } from "../monitor/check.mjs";
import { normalizeManifest } from "../monitor/config.mjs";
import { toJson } from "../monitor/result.mjs";
import { RelayOff, MktOff } from "../lib/layout.mjs";
import { b58decode } from "../lib/base58.mjs";
import { FakeRpc, healthyStack, relayBytes, tokenBytes, key, DEX, VAULT, TOKEN_PROGRAM, CORE, RELAYP } from "./helpers.mjs";
import { world as haltWorld, newKeypair } from "./haltworld.mjs";

const hdir = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "r7halt-")); const G = newKeypair(hdir, "g");
const nonOk = (rep) => rep.results.filter((r) => r.severity !== "OK").map((r) => `${r.severity}:${r.code}:${r.subject}`);

/** two relays (R1 on market 1, R2 on market 2); `stale2` = the node still shows R2 as halt=1 until a send; a send flips R1 always and R2 only when `flip2` */
function twoRelays({ halt1 = 0, halt2 = 0, stale2 = false, flip2 = true, want = 1 } = {}) {
  const w = haltWorld(hdir, G, { halt: halt1 }), R2 = key("relay2");
  const b = relayBytes({ market: w.ids.M2, source: w.ids.SRC, halt: halt2, guardian: G.pub, marketId: 2n }); b.writeUInt8(0, RelayOff.mode); // mode 0: no market-PDA link to build
  w.rpc.set(R2, b, RELAYP); w.R2 = R2; w.rpc.wantHalt = want === 1; let sent = false;
  const call = w.rpc.call.bind(w.rpc);
  w.rpc.call = async (m, p) => { const r = await call(m, p); if (m === "sendTransaction") { sent = true; if (flip2) w.rpc.accts.get(R2).data[7] = want; } return r; };
  const ga = w.rpc.getAccount.bind(w.rpc);
  w.rpc.getAccount = async (k, o) => { const r = await ga(k, o); if (stale2 && !sent && k === R2 && r.account) { const d = Buffer.from(r.account.data); d[7] = 1; return { ...r, account: { ...r.account, data: d } }; } return r; };
  w.args = (extra = []) => ["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--cfg", w.ids.RELAY, "--cfg", R2, ...extra];
  return w;
}
const inTx = (w, k) => w.rpc.sent.some((s) => Buffer.from(s[0], "base64").includes(b58decode(k)));

test("N1a: a mixed selection with a lagging node (R2 looks halted but is not): SetHalt goes to BOTH relays and both are verified", async () => {
  const w = twoRelays({ stale2: true });
  const r = await haltRun(w.args(["--send", "--keypair", G.file]), {}, { rpc: w.rpc, pollMs: 0 });
  assert.equal(r.code, 0, JSON.stringify(r.out)); assert.equal(w.rpc.sent.length, 1);
  assert.ok(inTx(w, w.ids.RELAY) && inTx(w, w.R2), "both cfgs are in the sent transaction");
  assert.deepEqual(r.out.filter((o) => o.event === "verified").map((o) => o.cfg).sort(), [w.ids.RELAY, w.R2].sort());
  assert.ok(r.out.find((o) => o.event === "done").ok);
  assert.ok(r.out.find((o) => o.event === "plan").alreadyInState.includes(w.R2), "the plan still says what the first read showed");
});
test("N1a: every relay already looks in state (lagging node): it is still sent, then verified; --unhalt the same", async () => {
  const w = twoRelays({ halt1: 1, halt2: 1 });
  const r = await haltRun(w.args(["--send", "--keypair", G.file]), {}, { rpc: w.rpc, pollMs: 0 });
  assert.equal(r.code, 0, JSON.stringify(r.out)); assert.ok(inTx(w, w.ids.RELAY) && inTx(w, w.R2)); assert.ok(!r.out.some((o) => o.event === "noop" || o.event === "noop-unconfirmed"));
  const u = twoRelays({ halt1: 0, halt2: 0, want: 0 });
  const ru = await haltRun(u.args(["--unhalt", "--send", "--keypair", G.file]), {}, { rpc: u.rpc, pollMs: 0 });
  assert.equal(ru.code, 0, JSON.stringify(ru.out)); assert.ok(inTx(u, u.ids.RELAY) && inTx(u, u.R2));
});
test("N1b: the first read says halt=1 on a relay that really is 0 (no 'confirming read' exit 2 any more): it is halted", async () => {
  const w = twoRelays({ halt1: 1, halt2: 0, stale2: true });
  w.rpc.accts.get(w.ids.RELAY).data[7] = 1;
  const r = await haltRun(w.args(["--send", "--keypair", G.file]), {}, { rpc: w.rpc, pollMs: 0 });
  assert.equal(r.code, 0, JSON.stringify(r.out)); assert.equal(w.rpc.accts.get(w.R2).data[7], 1);
});
test("N1a: ALL selected relays are verified: R2 still halt=0 after the send gives exit 2 with notVerified, R1 verified", async () => {
  const w = twoRelays({ flip2: false });
  const r = await haltRun(w.args(["--send", "--keypair", G.file]), {}, { rpc: w.rpc, pollMs: 0 });
  assert.equal(r.code, 2, JSON.stringify(r.out)); const d = r.out.find((o) => o.event === "done");
  assert.equal(d.ok, false); assert.deepEqual(d.notVerified, [w.R2]); assert.match(r.failed, new RegExp(w.R2));
  assert.ok(r.out.some((o) => o.event === "verified" && o.cfg === w.ids.RELAY && o.ok));
  assert.ok(r.out.some((o) => o.event === "verified" && o.cfg === w.R2 && !o.ok && o.halt === 0));
});
test("N1a: a node that catches up inside the retries verifies (a lagging first verify read is retried)", async () => {
  const w = twoRelays(); let n = 0; const ga = w.rpc.getAccount.bind(w.rpc);
  w.rpc.getAccount = async (k, o) => { const r = await ga(k, o); if (k === w.R2 && w.rpc.sent.length && ++n < 3) { const d = Buffer.from(r.account.data); d[7] = 0; return { ...r, account: { ...r.account, data: d } }; } return r; };
  const r = await haltRun(w.args(["--send", "--keypair", G.file]), {}, { rpc: w.rpc, pollMs: 0 });
  assert.equal(r.code, 0, JSON.stringify(r.out)); assert.ok(n >= 3);
});
test("N1a: dry run is unchanged: both relays are simulated unsigned, nothing is sent, no key read", async () => {
  const w = twoRelays({ stale2: true }); const r = await haltRun(w.args([]), {}, { rpc: w.rpc });
  assert.equal(r.code, 0, JSON.stringify(r.out)); assert.equal(w.rpc.sent.length, 0); assert.equal(w.rpc.sims.length, 1);
  assert.ok(!r.out.some((o) => o.event === "verified")); assert.match(JSON.stringify(r.out[0]), /DRY-RUN/);
  assert.equal((await haltRun(w.args(["--keypair", G.file]), {}, { rpc: w.rpc })).code, 64);
});
test("Q (mutant R6-M2): the verify bounds the host clock on BOTH sides: a node Clock a day behind AND a day ahead of this host is exit 2", async () => {
  for (const sign of [1, -1]) {
    const w = twoRelays(); const r = await haltRun(w.args(["--send", "--keypair", G.file]), {}, { rpc: w.rpc, pollMs: 0, nowMs: (Number(w.rpc.ts) + sign * 86_400) * 1000 });
    assert.equal(r.code, 2, `sign ${sign}: ${JSON.stringify(r.out)}`); assert.ok(r.out.some((o) => o.event === "verified" && !o.ok && /wall clock/.test(o.why)));
  }
});
test("Q: a verifying read 500 slots behind the Clock is not a verification", async () => {
  const w = twoRelays(); const ga = w.rpc.getAccount.bind(w.rpc);
  w.rpc.getAccount = async (k, o) => { const r = await ga(k, o); return k === w.R2 ? { ...r, slot: r.slot - 500n } : r; };
  const r = await haltRun(w.args(["--send", "--keypair", G.file]), {}, { rpc: w.rpc, pollMs: 0 });
  assert.equal(r.code, 2, JSON.stringify(r.out)); assert.deepEqual(r.out.find((o) => o.event === "done").notVerified, [w.R2]);
});

// ---------------------------------------------------------------- conservation
const snap = (r) => { const s = new FakeRpc(); s.accts = new Map([...r.accts].map(([k, a]) => [k, { ...a, data: Buffer.from(a.data) }])); s.slot = r.slot; s.ts = r.ts; s.genesis = r.genesis; s.balances = new Map(r.balances); return s; };
const consCfg = (g = "GENESIS") => normalizeManifest({ schema: "percolator-lean-stack/1", genesisHash: g, dex: DEX, programs: { percolator: { id: CORE } } });
const bump = (s, k) => { const a = s.accts.get(k), d = Buffer.from(a.data); d.writeBigUInt64LE(d.readBigUInt64LE(Number(MktOff.insurance)) + 1n, Number(MktOff.insurance)); s.set(k, d, a.owner); };
/** first pass, no state: the first read is current and drained, a racing markets read forces the retry, the retry is served from `pre` (older than the first read) */
async function racedFirstPass(preSlotDelta) {
  const { rpc: A, ids } = healthyStack();
  const pre = snap(A); A.slot += 5n; A.set(VAULT, tokenBytes({ amount: ids.V - 500n }), TOKEN_PROGRAM); A.slot += 5n; if (preSlotDelta !== undefined) pre.slot = A.slot - preSlotDelta;
  const race = snap(A); bump(race, ids.M1);
  let nMulti = 0, nMk = 0, nPf = 0;
  const rpc = new Proxy(A, { get: (t, p) => {
    if (p === "getMultiple") return (k, o) => (++nMulti === 1 ? t.getMultiple(k, o) : pre.getMultiple(k, o));
    if (p === "getProgramAccounts") return (pid, o) => { const isMk = o?.dataSize === 464, n = isMk ? ++nMk : ++nPf; return n === 1 ? (isMk ? race : t).getProgramAccounts(pid, o) : pre.getProgramAccounts(pid, o); };
    return typeof t[p] === "function" ? t[p].bind(t) : t[p];
  } });
  const rep = await runChecks({ rpc, cfg: consCfg(), names: ["conservation"], state: {}, opts: { nowMs: Number(A.ts) * 1000, retrySleepMs: 0 } });
  return { rep, retried: nMulti > 1 };
}
test("N2: a confirming re-read at a LOWER slot than the first read (first pass, no marks, inside the 30-slot bound) is CONS_STALE_SNAPSHOT, conservation is not evaluated, never OK", async () => {
  const { rep, retried } = await racedFirstPass(); assert.ok(retried);
  assert.ok(rep.results.some((r) => r.code === "CONS_STALE_SNAPSHOT" && r.data?.firstSlot !== undefined), nonOk(rep).join());
  assert.ok(!rep.ran.includes("conservation"), "not evaluated");
});
test("N2 (control): a confirming re-read at the SAME slot as the first read is still evaluated", async () => {
  const { rpc: A } = healthyStack(); const race = snap(A); bump(race, key("m1")); let nMk = 0;
  const rpc = new Proxy(A, { get: (t, p) => (p === "getProgramAccounts" ? (pid, o) => (o?.dataSize === 464 && ++nMk === 1 ? race : t).getProgramAccounts(pid, o) : typeof t[p] === "function" ? t[p].bind(t) : t[p]) });
  const rep = await runChecks({ rpc, cfg: consCfg(), names: ["conservation"], state: {}, opts: { nowMs: Number(A.ts) * 1000, retrySleepMs: 0 } });
  assert.ok(!rep.results.some((r) => r.code === "CONS_STALE_SNAPSHOT"), nonOk(rep).join()); assert.ok(rep.ran.includes("conservation"));
});
test("N3: a genesis change clears conservation's per-Dex highest slot (a reset local chain is evaluated, not stuck on CONS_STALE_SNAPSHOT); the same genesis keeps it", async () => {
  const { rpc: A } = healthyStack(); const hi = snap(A); hi.genesis = "G1"; hi.slot = 5_000_000n;
  const st = {}; await runChecks({ rpc: hi, cfg: consCfg("G1"), names: ["conservation"], state: st, opts: { nowMs: Number(hi.ts) * 1000, retrySleepMs: 0 } });
  assert.equal(st.conservation[DEX].lastSlot, "5000000");
  const lo = snap(A); lo.genesis = "G2"; lo.slot = 2000n;
  const st2 = JSON.parse(toJson(st)); const r2 = await runChecks({ rpc: lo, cfg: consCfg("G2"), names: ["conservation"], state: st2, opts: { nowMs: Number(lo.ts) * 1000, retrySleepMs: 0 } });
  assert.ok(r2.ran.includes("conservation") && !r2.results.some((r) => r.code === "CONS_STALE_SNAPSHOT"), nonOk(r2).join()); assert.equal(st2.conservation[DEX].lastSlot, "2000");
  const lo1 = snap(A); lo1.genesis = "G1"; lo1.slot = 2000n; const st3 = JSON.parse(toJson(st));
  const r3 = await runChecks({ rpc: lo1, cfg: consCfg("G1"), names: ["conservation"], state: st3, opts: { nowMs: Number(lo1.ts) * 1000, retrySleepMs: 0 } });
  assert.ok(r3.results.some((r) => r.code === "CONS_STALE_SNAPSHOT"), "same genesis: the mark stays");
});
test("N1 docs: RB-4 says every selected relay is sent and verified, and what a non-verified relay looks like; the tool header says the same", () => {
  const rb = fs.readFileSync(new URL("../runbooks/RB-4-halt-feedrelay.md", import.meta.url), "utf8"), tool = fs.readFileSync(new URL("../tools/halt-relay.mjs", import.meta.url), "utf8");
  assert.match(rb, /`done` has `notVerified` with the cfgs/); assert.match(rb, /sends it to every selected relay/); assert.match(tool, /EVERY selected\s*\n\/\/\s+relay/); assert.doesNotMatch(tool + rb, /noop-unconfirmed/);
});
