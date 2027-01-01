import { test } from "node:test";
import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { checkIntegrity } from "../monitor/checks/integrity.mjs";
import { checkKeeper } from "../monitor/checks/keeper.mjs";
import { makeCtx } from "../monitor/ctx.mjs";
import { normalizeManifest } from "../monitor/config.mjs";
import { FakeRpc, key, kb, healthyStack, manifestFor, th } from "./helpers.mjs";

const sha = (b) => crypto.createHash("sha256").update(b).digest("hex");
const ELF = Buffer.from("certified-elf-bytes-0123456789");
const AUTH = key("authority");

function deployed(rpc, name, { elf = ELF, authority = null, slot = 77n, tail = 0, executable = true } = {}) {
  const prog = key(`prog-${name}`), pd = key(`pd-${name}`);
  const p = Buffer.alloc(36); p.writeUInt32LE(2, 0); kb(`pd-${name}`).copy(p, 4);
  const h = Buffer.alloc(45); h.writeUInt32LE(3, 0); h.writeBigUInt64LE(slot, 4);
  if (authority) { h.writeUInt8(1, 12); Buffer.from(kb(authority === AUTH ? "authority" : authority)).copy(h, 13); }
  rpc.set(prog, p, "BPFLoaderUpgradeab1e", { executable }); rpc.set(pd, Buffer.concat([h, elf, Buffer.alloc(tail, 0)]), "BPFLoaderUpgradeab1e");
  return { prog, pd };
}
const manifest = (prog, o = {}) => normalizeManifest({ schema: "percolator-lean-stack/1", programs: { launcher: { id: prog, sha256: sha(ELF), len: ELF.length, upgradeAuthority: AUTH, ...o } } });
const run = (rpc, cfg, state = {}, opts = {}) => checkIntegrity(makeCtx({ rpc, cfg, state, opts }));
const codes = (rs) => rs.map((r) => `${r.severity}:${r.code}`);

test("integrity OK: hash, length, zero tail and authority all match", async () => {
  const rpc = new FakeRpc(); const { prog } = deployed(rpc, "a", { authority: AUTH, tail: 16 });
  assert.deepEqual(codes(await run(rpc, manifest(prog))), ["OK:INTEG_SUMMARY"]);
});
test("CRIT INTEG_HASH_MISMATCH when the bytes differ (one flipped bit)", async () => {
  const rpc = new FakeRpc(); const bad = Buffer.from(ELF); bad[3] ^= 1; const { prog } = deployed(rpc, "a", { elf: bad, authority: AUTH });
  const rs = await run(rpc, manifest(prog)); assert.ok(codes(rs).includes("CRIT:INTEG_HASH_MISMATCH"));
});
test("CRIT when bytes follow the certified length (non-zero tail) and when the ELF is truncated", async () => {
  const rpc = new FakeRpc(); const t = Buffer.concat([ELF, Buffer.from([1])]); const { prog } = deployed(rpc, "a", { elf: t, authority: AUTH });
  assert.ok(codes(await run(rpc, manifest(prog))).includes("CRIT:INTEG_HASH_MISMATCH"));
  const rpc2 = new FakeRpc(); const { prog: p2 } = deployed(rpc2, "b", { elf: ELF.subarray(0, 10), authority: AUTH });
  assert.ok(codes(await run(rpc2, manifest(p2))).includes("CRIT:INTEG_HASH_MISMATCH"));
});
test("authority: wrong key CRIT; burned expected but still upgradeable CRIT; expected key but burned CRIT; unspecified WARN", async () => {
  const rpc = new FakeRpc(); const { prog } = deployed(rpc, "a", { authority: key("other") });
  assert.ok(codes(await run(rpc, manifest(prog))).includes("CRIT:INTEG_AUTH_MISMATCH"));
  assert.ok(codes(await run(rpc, manifest(prog, { upgradeAuthority: null }))).includes("CRIT:INTEG_AUTH_MISMATCH"));
  const r2 = new FakeRpc(); const { prog: p2 } = deployed(r2, "b", { authority: null });
  assert.ok(codes(await run(r2, manifest(p2))).includes("CRIT:INTEG_AUTH_MISMATCH"));
  assert.deepEqual(codes(await run(r2, manifest(p2, { upgradeAuthority: "burned" }))), ["OK:INTEG_SUMMARY"]);
  const r3 = new FakeRpc(); const { prog: p3 } = deployed(r3, "c", { authority: AUTH });
  const cfg = manifest(p3); delete cfg.programs.launcher.upgradeAuthority; cfg.programs.launcher.upgradeAuthority = undefined;
  assert.ok(codes(await run(r3, cfg)).includes("WARN:INTEG_AUTH_UNSPECIFIED"));
});
test("missing program, non-loader account, missing ProgramData are CRIT", async () => {
  const rpc = new FakeRpc();
  assert.ok(codes(await run(rpc, manifest(key("nope")))).includes("CRIT:INTEG_PROGRAM_MISSING"));
  const { prog } = deployed(rpc, "a", { authority: AUTH, executable: false });
  assert.ok(codes(await run(rpc, manifest(prog))).includes("CRIT:INTEG_NOT_UPGRADEABLE_LOADER"));
  const r2 = new FakeRpc(); const { prog: p2, pd } = deployed(r2, "b", { authority: AUTH }); r2.del(pd);
  assert.ok(codes(await run(r2, manifest(p2))).includes("CRIT:INTEG_PROGRAMDATA_INVALID"));
});
test("the ELF is fetched once and re-fetched only when the deploy slot changes (cost control), and a re-deploy with other bytes is caught", async () => {
  const rpc = new FakeRpc(); const { prog, pd } = deployed(rpc, "a", { authority: AUTH }); const cfg = manifest(prog), state = {};
  const full = () => rpc.log.filter((l) => l[0] === "getAccount" && l[1] === pd).length;
  await run(rpc, cfg, state); await run(rpc, cfg, state); await run(rpc, cfg, state);
  assert.equal(full(), 1);
  const bad = Buffer.from(ELF); bad[0] ^= 1; deployed(rpc, "a", { elf: bad, authority: AUTH, slot: 99n });
  assert.ok(codes(await run(rpc, cfg, state)).includes("CRIT:INTEG_HASH_MISMATCH")); assert.equal(full(), 2);
});

// ------------------------------------------------------------------ keeper
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "mon-keeper-"));
const NOW = Date.parse("2026-12-21T12:00:00Z");
const hfile = (name, h, writtenAgoSec = 5) => { const f = path.join(tmp, name); fs.writeFileSync(f, JSON.stringify({ writtenAt: new Date(NOW - writtenAgoSec * 1000).toISOString(), health: h })); return f; };
const krun = (rpc, opts, cfg = manifestFor()) => checkKeeper(makeCtx({ rpc, cfg, state: {}, opts: { nowMs: NOW, ...opts } }));
const healthy = { code: 0, uptimeSec: 100, crank: { lastOkMs: NOW - 5000, consecutiveErrors: 0, staleMarkets: 0 }, relay: { lastOkMs: NOW - 5000, consecutiveErrors: 0 } };

test("keeper file: OK; stale WARN/CRIT by file age; missing/corrupt CRIT", async () => {
  const { rpc } = healthyStack();
  assert.deepEqual(codes(await krun(rpc, { keeperHealthFiles: [hfile("ok.json", healthy)] })), ["OK:KEEPER_OK"]);
  assert.ok(codes(await krun(rpc, { keeperHealthFiles: [hfile("w.json", healthy, 70)] })).includes("WARN:KEEPER_FILE_AGE"));
  assert.ok(codes(await krun(rpc, { keeperHealthFiles: [hfile("c.json", healthy, 130)] })).includes("CRIT:KEEPER_FILE_STALE"));
  assert.ok(codes(await krun(rpc, { keeperHealthFiles: [path.join(tmp, "absent.json")] })).includes("CRIT:KEEPER_FILE_MISSING"));
  const bad = path.join(tmp, "bad.json"); fs.writeFileSync(bad, "{nope"); assert.ok(codes(await krun(rpc, { keeperHealthFiles: [bad] })).includes("CRIT:KEEPER_FILE_CORRUPT"));
});
test("keeper fields: code 1 WARN, code 2/3 CRIT, last-ok age, consecutive errors, stale markets", async () => {
  const { rpc } = healthyStack(); const k = async (h) => codes(await krun(rpc, { keeperHealthFiles: [hfile("f.json", { ...healthy, ...h })] }));
  assert.ok((await k({ code: 1, reasons: ["x"] })).includes("WARN:KEEPER_CODE_DEGRADED"));
  assert.ok((await k({ code: 2 })).includes("CRIT:KEEPER_CODE_DOWN")); assert.ok((await k({ code: 3 })).includes("CRIT:KEEPER_CODE_DOWN"));
  assert.ok((await k({ crank: { lastOkMs: NOW - 130_000 } })).includes("WARN:KEEPER_LAST_OK_WARN"));
  assert.ok((await k({ crank: { lastOkMs: NOW - 310_000 } })).includes("CRIT:KEEPER_LAST_OK_CRIT"));
  assert.ok((await k({ relay: { lastOkMs: NOW - 1000, consecutiveErrors: 3 } })).includes("WARN:KEEPER_ERRORS_WARN"));
  assert.ok((await k({ relay: { lastOkMs: NOW - 1000, consecutiveErrors: 10 } })).includes("CRIT:KEEPER_ERRORS_CRIT"));
  assert.ok((await k({ crank: { ...healthy.crank, staleMarkets: 2 } })).includes("WARN:KEEPER_STALE_MARKETS"));
});
test("fee payer SOL: floor WARN, critical floor CRIT, ceiling WARN, OK", async () => {
  const { rpc } = healthyStack(); const fp = key("fee-payer"); const cfg = manifestFor(); cfg.thresholds = th({ solCeiling: 5 });
  const at = async (sol) => { rpc.balances.set(fp, BigInt(Math.round(sol * 1e9))); return codes(await krun(rpc, { feePayer: fp }, cfg)); };
  assert.deepEqual(await at(1), ["OK:FEEPAYER_OK"]); assert.deepEqual(await at(0.1), ["WARN:FEEPAYER_LOW"]); assert.deepEqual(await at(0.01), ["CRIT:FEEPAYER_CRIT_LOW"]); assert.deepEqual(await at(6), ["WARN:FEEPAYER_HIGH"]);
});

const idxFetch = (body, status = 200) => async () => ({ status, ok: status < 400, json: async () => body });
test("indexer /health: ok, not ok, stale pass, degraded, catching-up with lag, unreachable", async () => {
  const { rpc } = healthyStack(); const run1 = async (body, status) => codes(await krun(rpc, { indexer: "http://idx", fetch: idxFetch(body, status) }));
  assert.deepEqual(await run1({ ok: true, status: "ok", behind: false, lastPassAgeSec: 5, newestSlot: 100 }), ["OK:INDEXER_OK"]);
  assert.ok((await run1({ ok: false, status: "stale", lastPassAgeSec: 400 }, 503)).includes("CRIT:INDEXER_NOT_OK"));
  assert.ok((await run1({ ok: true, status: "ok", lastPassAgeSec: 130 })).includes("WARN:INDEXER_PASS_AGE_WARN"));
  assert.ok((await run1({ ok: true, status: "ok", lastPassAgeSec: 301 })).includes("CRIT:INDEXER_PASS_AGE_CRIT"));
  assert.ok((await run1({ ok: true, status: "degraded", lastPassAgeSec: 5, skippedSignatures: 2 })).includes("WARN:INDEXER_DEGRADED"));
  assert.ok((await run1({ ok: true, status: "catching-up", behind: true, lastPassAgeSec: 5, newestSlot: 2000 - 400 })).includes("WARN:INDEXER_LAG_WARN"));
  assert.ok((await run1({ ok: true, status: "catching-up", behind: true, lastPassAgeSec: 5, newestSlot: 100 })).includes("CRIT:INDEXER_LAG_CRIT"));
  // an idle chain (indexer says it is NOT behind) is never a lag alarm even if newestSlot trails the tip
  assert.ok(!(await run1({ ok: true, status: "ok", behind: false, lastPassAgeSec: 5, newestSlot: 10 })).some((c) => c.includes("LAG")));
  // catching-up alone, or nothing processed yet (newestSlot 0, as after a restart), is no lag: the warning that it catches up stays
  for (const body of [{ behind: false, newestSlot: 100 }, { behind: false, newestSlot: 0 }, { behind: true, newestSlot: 0 }])
    assert.deepEqual(await run1({ ok: true, status: "catching-up", lastPassAgeSec: 5, ...body }), ["WARN:INDEXER_BEHIND"]);
  const dead = async () => { throw new Error("ECONNREFUSED"); };
  assert.ok(codes(await krun(rpc, { indexer: "http://idx", fetch: dead })).includes("CRIT:INDEXER_UNREACHABLE"));
});
test("nothing configured -> WARN KEEPER_NOT_CONFIGURED (silence is not health)", async () => {
  const { rpc } = healthyStack(); assert.deepEqual(codes(await krun(rpc, {})), ["WARN:KEEPER_NOT_CONFIGURED"]);
});
