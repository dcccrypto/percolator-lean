import { test } from "node:test";
import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { run, setHaltIx, GENESIS, MAINNET_ENV } from "../tools/halt-relay.mjs";
import { compileMessage, serializeTx, loadKeypair } from "../lib/tx.mjs";
import { b58encode, b58decode } from "../lib/base58.mjs";
import { FakeRpc, healthyStack, relayBytes, key, CORE, RELAYP, DEX } from "./helpers.mjs";

const dir = fs.mkdtempSync(path.join(os.tmpdir(), "halt-test-"));
function newKeypair(name) {
  const { privateKey, publicKey } = crypto.generateKeyPairSync("ed25519");
  const seed = privateKey.export({ format: "der", type: "pkcs8" }).subarray(-32), pub = publicKey.export({ format: "der", type: "spki" }).subarray(-32);
  const f = path.join(dir, `${name}.json`); fs.writeFileSync(f, JSON.stringify([...seed, ...pub])); return { file: f, pub: b58encode(pub) };
}
const G = newKeypair("guardian"), OTHER = newKeypair("other");

/** Fake RPC with the halt tool's extra methods; `sent` records every sendTransaction. */
function world({ guardian = G.pub, halt = 0, genesis = GENESIS.devnet } = {}) {
  const { rpc, ids } = healthyStack();
  rpc.genesis = genesis; rpc.sent = []; rpc.sims = [];
  rpc.set(ids.RELAY, relayBytes({ market: ids.M1, source: ids.SRC, halt, guardian }), RELAYP);
  const call = rpc.call.bind(rpc);
  rpc.call = async (method, params) => {
    if (method === "getLatestBlockhash") return { value: { blockhash: b58encode(crypto.randomBytes(32)), lastValidBlockHeight: 1 } };
    if (method === "simulateTransaction") { rpc.sims.push(params); return { context: { slot: Number(rpc.slot) }, value: { err: rpc.simErr ?? null, logs: ["Program log: ok"], unitsConsumed: 1234 } }; }
    if (method === "sendTransaction") {
      rpc.sent.push(params); const tx = Buffer.from(params[0], "base64"), ix = tx.indexOf(Buffer.from([2, 1])), un = tx.indexOf(Buffer.from([2, 0]));
      void ix; void un; rpc.accts.get(ids.RELAY).data[7] = rpc.setTo ?? (rpc.wantHalt ? 1 : 0); return "SIG" + rpc.sent.length;
    }
    if (method === "getSignatureStatuses") return { value: [{ confirmationStatus: "confirmed", err: null }] };
    return call(method, params);
  };
  const mf = path.join(dir, `m-${crypto.randomBytes(3).toString("hex")}.json`);
  fs.writeFileSync(mf, JSON.stringify({ schema: "percolator-lean-stack/1", genesisHash: genesis, dex: DEX, programs: { percolator: { id: CORE }, feed_relay: { id: RELAYP } } }));
  return { rpc, ids, mf };
}
const base = (w, extra = []) => ["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--cfg", w.ids.RELAY, ...extra];
const go = (w, extra, env = {}, deps = {}) => run(base(w, extra), env, { rpc: w.rpc, ...deps });

test("default is DRY-RUN: simulates, sends nothing, exit 0", async () => {
  const w = world(); const r = await go(w, []);
  assert.equal(r.code, 0); assert.equal(w.rpc.sent.length, 0); assert.equal(w.rpc.sims.length, 1);
  assert.match(JSON.stringify(r.out[0]), /DRY-RUN/); assert.ok(r.out.some((o) => o.event === "simulate" && o.ok));
});
test("--send without --keypair is refused; with a keypair it sends once and verifies halt=1 on chain", async () => {
  const w = world(); w.rpc.wantHalt = true;
  assert.equal((await go(w, ["--send"])).code, 3); assert.equal(w.rpc.sent.length, 0);
  const r = await go(w, ["--send", "--keypair", G.file], {}, { pollMs: 0 });
  assert.equal(r.code, 0, JSON.stringify(r.out)); assert.equal(w.rpc.sent.length, 1);
  assert.ok(r.out.some((o) => o.event === "verified" && o.halt === 1 && o.ok));
});
test("the sent transaction is a valid signed SetHalt: [2,1] to the relay program, signed by the guardian", async () => {
  const w = world(); w.rpc.wantHalt = true; await go(w, ["--send", "--keypair", G.file], {}, { pollMs: 0 });
  const tx = Buffer.from(w.rpc.sent[0][0], "base64"); assert.equal(tx[0], 1); const sig = tx.subarray(1, 65), msg = tx.subarray(65);
  assert.ok(crypto.verify(null, msg, crypto.createPublicKey({ key: Buffer.concat([Buffer.from("302a300506032b6570032100", "hex"), b58decode(G.pub)]), format: "der", type: "spki" }), sig));
  assert.ok(msg.includes(b58decode(RELAYP)));
  assert.deepEqual([...msg.subarray(-3)], [2, 2, 1]); // compact data length 2, op 2 (SetHalt), halt 1
});
test("--unhalt sends [2,0]; a relay already in the state is sent too (SetHalt is idempotent) and verified", async () => {
  const w = world({ halt: 1 }); w.rpc.wantHalt = false; const r = await go(w, ["--unhalt", "--send", "--keypair", G.file], {}, { pollMs: 0 });
  assert.equal(r.code, 0); assert.deepEqual([...Buffer.from(w.rpc.sent[0][0], "base64").subarray(-2)], [2, 0]);
  const w2 = world({ halt: 1 }); w2.rpc.wantHalt = true; const r2 = await go(w2, ["--send", "--keypair", G.file], {}, { pollMs: 0 }); assert.equal(r2.code, 0, JSON.stringify(r2.out)); assert.equal(w2.rpc.sent.length, 1); assert.ok(r2.out.some((o) => o.event === "verified" && o.ok));
});
test("cluster guard: --cluster must match the RPC genesis (devnet vs mainnet vs localnet) and the manifest", async () => {
  const w = world({ genesis: GENESIS["mainnet-beta"] }); const r = await go(w, []); assert.equal(r.code, 3); assert.match(r.refused, /wrong cluster/);
  const w2 = world(); const r2 = await run(["--manifest", w2.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "localnet", "--cfg", w2.ids.RELAY], {}, { rpc: w2.rpc }); assert.equal(r2.code, 3);
  const w3 = world(); fs.writeFileSync(w3.mf, JSON.stringify({ schema: "percolator-lean-stack/1", genesisHash: "SOMETHINGELSE", programs: { percolator: { id: CORE }, feed_relay: { id: RELAYP } } }));
  const r3 = await go(w3, []); assert.equal(r3.code, 3); assert.match(r3.refused, /manifest genesisHash/);
  const w4 = world({ genesis: "LocalGenesis111" }); const r4 = await run(["--manifest", w4.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "localnet", "--cfg", w4.ids.RELAY], {}, { rpc: w4.rpc }); assert.equal(r4.code, 0, JSON.stringify(r4));
  const r5 = await run(["--manifest", w4.mf, "--rpc", "https://rpc.example.com", "--cluster", "localnet", "--cfg", w4.ids.RELAY], {}, { rpc: w4.rpc }); assert.equal(r5.code, 3); assert.match(r5.refused, /loopback/);
});
test("mainnet: refused without BOTH --i-have-approval and the env var, even as a dry run; never sends", async () => {
  const mk = () => world({ genesis: GENESIS["mainnet-beta"] });
  const args = (w, extra = []) => ["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "mainnet-beta", "--cfg", w.ids.RELAY, ...extra];
  let w = mk(); let r = await run(args(w), {}, { rpc: w.rpc }); assert.equal(r.code, 3); assert.match(r.refused, /approval/);
  w = mk(); r = await run(args(w, ["--i-have-approval"]), {}, { rpc: w.rpc }); assert.equal(r.code, 3);
  w = mk(); r = await run(args(w), { [MAINNET_ENV]: "yes" }, { rpc: w.rpc }); assert.equal(r.code, 3);
  w = mk(); r = await run(args(w, ["--i-have-approval"]), { [MAINNET_ENV]: "maybe" }, { rpc: w.rpc }); assert.equal(r.code, 3);
  assert.equal(w.rpc.sent.length, 0);
  w = mk(); r = await run(args(w, ["--i-have-approval"]), { [MAINNET_ENV]: "yes" }, { rpc: w.rpc }); assert.equal(r.code, 0); assert.equal(w.rpc.sent.length, 0); // approved, still a dry run
});
test("wrong signer (not the guardian) is refused before anything is sent", async () => {
  const w = world(); const r = await go(w, ["--send", "--keypair", OTHER.file]); assert.equal(r.code, 3); assert.match(r.refused, /notGuardian|962/); assert.equal(w.rpc.sent.length, 0);
});
test("a failing simulation is exit 2 and nothing is sent even with --send", async () => {
  const w = world(); w.rpc.simErr = { InstructionError: [0, { Custom: 962 }] }; const r = await go(w, ["--send", "--keypair", G.file]);
  assert.equal(r.code, 2); assert.equal(w.rpc.sent.length, 0);
});
test("a cfg not owned by the relay program, or of the wrong size, is refused", async () => {
  const w = world(); w.rpc.set(key("fake"), relayBytes({ market: w.ids.M1, source: w.ids.SRC }), key("impostor"));
  const r = await run(["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--cfg", key("fake")], {}, { rpc: w.rpc }); assert.equal(r.code, 3); assert.match(r.refused, /not the FeedRelay program/);
});
test("--all selects only the relays of the manifest's dexes; --emit-unsigned writes a proposal and sends nothing", async () => {
  const w = world(); w.rpc.set(key("foreign-relay"), relayBytes({ market: key("foreign-market"), source: w.ids.SRC, guardian: G.pub }), RELAYP);
  const f = path.join(dir, "proposal.json");
  const r = await run(["--manifest", w.mf, "--rpc", "http://127.0.0.1:8899", "--cluster", "devnet", "--all", "--emit-unsigned", f], {}, { rpc: w.rpc });
  assert.equal(r.code, 0); const plan = r.out[0]; assert.equal(plan.relays.length, 1); assert.equal(plan.relays[0].cfg, w.ids.RELAY);
  const p = JSON.parse(fs.readFileSync(f, "utf8")); assert.equal(p.instructions[0].dataHex, "0201"); assert.equal(w.rpc.sent.length, 0); assert.ok(!JSON.stringify(p).includes("secret"));
});
test("keys are never printed", async () => {
  const w = world(); w.rpc.wantHalt = true; const r = await go(w, ["--send", "--keypair", G.file], {}, { pollMs: 0 });
  const seed = JSON.parse(fs.readFileSync(G.file, "utf8")).slice(0, 32); assert.ok(!JSON.stringify(r).includes(JSON.stringify(seed))); assert.ok(!JSON.stringify(r).includes(Buffer.from(seed).toString("hex")));
});
test("tx helpers: setHaltIx matches feedrelay.ts (cfg W, guardian S, data [2,halt]); loadKeypair rejects a mismatched key file", () => {
  const ix = setHaltIx(RELAYP, key("c"), G.pub, true); assert.deepEqual([...ix.data], [2, 1]); assert.equal(ix.keys[0].isWritable, true); assert.equal(ix.keys[1].isSigner, true);
  const bad = path.join(dir, "bad.json"); const arr = JSON.parse(fs.readFileSync(G.file, "utf8")); arr[40] ^= 1; fs.writeFileSync(bad, JSON.stringify(arr));
  assert.throws(() => loadKeypair(bad), /does not match/);
  const { message, signers } = compileMessage({ payer: G.pub, blockhash: b58encode(Buffer.alloc(32, 7)), instructions: [ix] }); assert.deepEqual(signers, [G.pub]);
  assert.equal(serializeTx(message, signers, {}).length, 1 + 64 + message.length);
});
void FakeRpc;
