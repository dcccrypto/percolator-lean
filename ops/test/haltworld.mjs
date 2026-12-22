// Shared by review2.test.mjs: a halt-tool world (fake chain + guardian keypair + manifest) and an HTTP JSON-RPC front for it.
// Same shape as the helpers inside review1.test.mjs.
import crypto from "node:crypto";
import fs from "node:fs";
import http from "node:http";
import path from "node:path";
import { GENESIS } from "../tools/halt-relay.mjs";
import { b58encode } from "../lib/base58.mjs";
import { healthyStack, relayBytes, RELAYP, DEX, CORE } from "./helpers.mjs";

export function newKeypair(dir, name) {
  const { privateKey, publicKey } = crypto.generateKeyPairSync("ed25519");
  const seed = privateKey.export({ format: "der", type: "pkcs8" }).subarray(-32), pub = publicKey.export({ format: "der", type: "spki" }).subarray(-32);
  const f = path.join(dir, `${name}.json`); fs.writeFileSync(f, JSON.stringify([...seed, ...pub])); return { file: f, pub: b58encode(pub) };
}

export function world(dir, G, { halt = 0, genesis = GENESIS.devnet, manifestExtra = {} } = {}) {
  const { rpc, ids } = healthyStack();
  rpc.genesis = genesis; rpc.sent = []; rpc.sims = [];
  rpc.set(ids.RELAY, relayBytes({ market: ids.M1, source: ids.SRC, halt, guardian: G.pub }), RELAYP);
  const call = rpc.call.bind(rpc);
  rpc.call = async (method, params) => {
    if (method === "getLatestBlockhash") return { value: { blockhash: b58encode(crypto.randomBytes(32)), lastValidBlockHeight: 1 } };
    if (method === "simulateTransaction") { rpc.sims.push(params); return { context: { slot: Number(rpc.slot) }, value: { err: rpc.simErr ?? null, logs: ["Program log: ok"], unitsConsumed: 1234 } }; }
    if (method === "sendTransaction") { rpc.sent.push(params); rpc.accts.get(ids.RELAY).data[7] = rpc.setTo ?? (rpc.wantHalt ? 1 : 0); return `SIG${rpc.sent.length}`; }
    if (method === "getSignatureStatuses") return { value: [rpc.noConfirm ? null : { confirmationStatus: "confirmed", err: null }] };
    return call(method, params);
  };
  const mf = path.join(dir, `m-${crypto.randomBytes(3).toString("hex")}.json`);
  fs.writeFileSync(mf, JSON.stringify({ schema: "percolator-lean-stack/1", genesisHash: genesis, dex: DEX, programs: { percolator: { id: CORE }, feed_relay: { id: RELAYP } }, ...manifestExtra }));
  return { rpc, ids, mf };
}

/** JSON-RPC over HTTP for a world's fake chain. handler(method, params, n) may return {status} / {result}, or undefined to serve the world. */
export function serveWorld(w, handler = () => undefined) {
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
        else if (method === "getBalance") result = { context: ctx, value: Number(w.rpc.balances.get(params[0]) ?? 0n) };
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
