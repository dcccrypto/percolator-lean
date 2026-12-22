import { test } from "node:test";
import assert from "node:assert/strict";
import http from "node:http";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { execFile } from "node:child_process";
const spawnAsync = (cmd, args) => new Promise((res) => execFile(cmd, args, { encoding: "utf8" }, (err, stdout, stderr) => res({ status: err ? (err.code ?? 1) : 0, stdout, stderr })));
import { runChecks, formatText } from "../monitor/check.mjs";
import { RpcClient, redactUrl } from "../lib/rpc.mjs";
import { b58encode, b58decode } from "../lib/base58.mjs";
import { healthyStack, manifestFor, dexBytes, DEX, CORE, VAULT, tokenBytes, key, TOKEN_PROGRAM } from "./helpers.mjs";

const codes = (rep) => rep.results.map((r) => `${r.severity}:${r.code}`);
const names = ["conservation", "freshness", "state"];

test("base58 round trips and rejects bad input", () => {
  for (const hex of ["00", "0000ff", "ff".repeat(32), "00".repeat(3) + "01"]) assert.equal(b58decode(b58encode(Buffer.from(hex, "hex"))).toString("hex"), hex);
  assert.throws(() => b58decode("0OIl"));
});
test("runChecks on a healthy stack: worst OK, no WARN/CRIT", async () => {
  const { rpc } = healthyStack(); const rep = await runChecks({ rpc, cfg: manifestFor(), names, opts: { retrySleepMs: 0, deepEvery: 1 } });
  assert.equal(rep.worst, "OK", formatText(rep)); assert.equal(rep.counts.CRIT, 0);
});
test("wrong cluster (genesis mismatch) is CRIT RPC_WRONG_CLUSTER", async () => {
  const { rpc } = healthyStack(); rpc.genesis = "OTHER";
  assert.ok(codes(await runChecks({ rpc, cfg: manifestFor(), names, opts: {} })).includes("CRIT:RPC_WRONG_CLUSTER"));
});
test("RPC down: CRIT RPC_UNREACHABLE and chain checks skipped, never OK", async () => {
  const { rpc } = healthyStack(); rpc.down = true;
  const rep = await runChecks({ rpc, cfg: manifestFor(), names, opts: {} }); assert.deepEqual(codes(rep), ["CRIT:RPC_UNREACHABLE"]);
});
test("a check that throws becomes CRIT MONITOR_CHECK_ERROR (the monitor cannot fail silently)", async () => {
  const { rpc } = healthyStack(); const cfg = manifestFor(); cfg.corePid = null; // makes getProgramAccounts fail inside the checks
  rpc.getProgramAccounts = async () => { throw new Error("gpa exploded"); };
  const rep = await runChecks({ rpc, cfg, names: ["freshness", "state"], opts: {} });
  assert.deepEqual(codes(rep).filter((c) => c.includes("CHECK_ERROR")).length, 2);
});
test("unknown check name is CRIT, not ignored", async () => {
  const { rpc } = healthyStack(); assert.ok(codes(await runChecks({ rpc, cfg: manifestFor(), names: ["nope"], opts: {} })).includes("CRIT:MONITOR_UNKNOWN_CHECK"));
});

// ---- HTTP JSON-RPC server over the FakeRpc: exercises RpcClient, failover and the CLI process (exit codes, no key leak)
function serve(fake) {
  const server = http.createServer((req, res) => {
    let body = ""; req.on("data", (d) => (body += d)); req.on("end", async () => {
      const { id, method, params } = JSON.parse(body); const ctx = { slot: Number(fake.slot) };
      const enc = (a) => (a ? { data: [a.data.toString("base64"), "base64"], owner: a.owner, lamports: Number(a.lamports), executable: a.executable } : null);
      let result;
      try {
        if (method === "getAccountInfo") { const { account } = await fake.getAccount(params[0], { dataSlice: params[1].dataSlice }); result = { context: ctx, value: enc(account) }; }
        else if (method === "getMultipleAccounts") { const { accounts } = await fake.getMultiple(params[0], { dataSlice: params[1].dataSlice }); result = { context: ctx, value: accounts.map(enc) }; }
        else if (method === "getProgramAccounts") {
          const f = params[1].filters ?? [], dataSize = f.find((x) => x.dataSize !== undefined)?.dataSize, memcmp = f.filter((x) => x.memcmp).map((x) => ({ offset: x.memcmp.offset, bytes: x.memcmp.bytes }));
          const { accounts } = await fake.getProgramAccounts(params[0], { dataSize, memcmp }); result = { context: ctx, value: accounts.map((a) => ({ pubkey: a.pubkey, account: enc(a) })) };
        } else result = await fake.call(method, params);
        res.end(JSON.stringify({ jsonrpc: "2.0", id, result }));
      } catch (e) { res.end(JSON.stringify({ jsonrpc: "2.0", id, error: { code: -32000, message: e.message } })); }
    });
  });
  return new Promise((r) => server.listen(0, "127.0.0.1", () => r({ server, url: `http://127.0.0.1:${server.address().port}/?api-${"key"}=SUPERSECRETKEY` })));
}

test("RpcClient over HTTP: reads, fails over from a dead primary, and never prints the url/key", async (t) => {
  const { rpc: fake } = healthyStack(); const { server, url } = await serve(fake); t.after(() => server.close());
  const dead = "http://127.0.0.1:1/?api-key=DEADKEY"; const c = new RpcClient([dead, url], { retries: 0, backoffMs: 0, timeoutMs: 2000 });
  const { account } = await c.getAccount(DEX); assert.equal(account.owner, CORE); assert.equal(c.stats.failovers, 1);
  const bad = new RpcClient([dead], { retries: 0, backoffMs: 0, timeoutMs: 500 });
  await assert.rejects(bad.getAccount(DEX), (e) => { assert.ok(!e.message.includes("DEADKEY")); assert.match(e.message, /127\.0\.0\.1/); return true; });
  await assert.rejects(c.call("sendTransaction", []), /allow-list/);
  assert.equal(redactUrl(url).includes("SUPERSECRET"), false);
});

test("CLI: exit 0 healthy / 2 on a conservation break; json output; state file; url not in output", async (t) => {
  const { rpc: fake, ids } = healthyStack(); const { server, url } = await serve(fake); t.after(() => server.close());
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "mon-cli-")), mf = path.join(dir, "m.json"), rf = path.join(dir, "rpc.url"), st = path.join(dir, "state.json");
  fs.writeFileSync(mf, JSON.stringify({ schema: "percolator-lean-stack/1", genesisHash: "GENESIS", dex: DEX, protocolOwner: key("guardian"), programs: {} })); fs.writeFileSync(rf, url);
  // corePid comes from programs.percolator; give it
  const m = JSON.parse(fs.readFileSync(mf, "utf8")); m.programs = { percolator: { id: CORE } }; fs.writeFileSync(mf, JSON.stringify(m));
  const run = (extra = []) => spawnAsync(process.execPath, [new URL("../monitor/check.mjs", import.meta.url).pathname, "--manifest", mf, "--rpc-file", rf, "--once", "--format", "json", "--checks", "conservation,freshness,state", "--state-file", st, ...extra]);
  let r = await run(); assert.equal(r.status, 0, r.stdout + r.stderr); assert.equal(JSON.parse(r.stdout).worst, "OK"); assert.ok(!r.stdout.includes("SUPERSECRETKEY") && !r.stderr.includes("SUPERSECRETKEY"));
  assert.ok(fs.existsSync(st));
  fake.set(DEX, dexBytes({ C: ids.C, I: ids.I, R: ids.R, F: ids.F, B: ids.B, V: ids.V + 3n }), CORE); fake.set(VAULT, tokenBytes({ amount: ids.V + 3n }), TOKEN_PROGRAM);
  r = await run(); assert.equal(r.status, 2); const rep = JSON.parse(r.stdout); assert.ok(rep.results.some((x) => x.code === "CONS_SUM" && x.severity === "CRIT"));
  r = await spawnAsync(process.execPath, [new URL("../monitor/check.mjs", import.meta.url).pathname, "--once"]); assert.equal(r.status, 64);
});

test("heartbeat: unfinishedChecks lists every requested check that is not in rep.ran (threw, stale snapshot or incomplete read)", async () => {
  const { unfinishedChecks } = await import("../monitor/check.mjs");
  assert.deepEqual(unfinishedChecks({ ran: ["freshness", "state", "monitor", "config"] }, ["freshness", "state", "conservation"]), ["conservation"]);
  assert.deepEqual(unfinishedChecks({ ran: ["conservation"] }, ["conservation"]), []);
  assert.deepEqual(unfinishedChecks({}, ["state"]), ["state"]);
});
