// e2e/speed/feed.ts
import fs from "node:fs";
import { WebSocketServer } from "ws";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey as PublicKey3, Transaction } from "@solana/web3.js";

// client/pushfeed.ts
import { PublicKey, TransactionInstruction, SystemProgram } from "@solana/web3.js";
var w = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var ROOT_SEED = Buffer.from("pfrt");
var BPF_UPGRADEABLE = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
var u64 = (b, off, v) => b.writeBigUInt64LE(BigInt.asUintN(64, v), off);
var policyTagOf = (policyHash) => policyHash.readUInt32LE(0);
function post(prog, a) {
  const B = a.entries.length;
  const d = Buffer.alloc(40 + 32 * B);
  d[0] = 3;
  d[1] = a.keyIdx;
  d[2] = B;
  (a.digest ?? Buffer.alloc(32)).copy(d, 8, 0, 32);
  a.entries.forEach((e, i) => {
    const o = 40 + 32 * i;
    u64(d, o, e.price);
    u64(d, o + 8, e.conf);
    u64(d, o + 16, e.pubTime);
    d.writeUInt32LE(e.policyTag >>> 0, o + 24);
  });
  return new TransactionInstruction({ programId: prog, data: d, keys: [r(a.pusher, true), r(a.set), ...a.entries.map((e) => w(e.feed))] });
}

// client/feedrelay.ts
import { PublicKey as PublicKey2, TransactionInstruction as TransactionInstruction2, SystemProgram as SystemProgram2 } from "@solana/web3.js";
var w2 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r2 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var RELAY_SEED = Buffer.from("frly");
var ROOT_SEED2 = Buffer.from("frrt");
var deriveRelayRoot = (relayProgram) => PublicKey2.findProgramAddressSync([ROOT_SEED2], relayProgram);
var BPF_UPGRADEABLE2 = new PublicKey2("BPFLoaderUpgradeab1e11111111111111111111111");
function crank(rp, a) {
  return new TransactionInstruction2({
    programId: rp,
    keys: [w2(a.cfg), w2(a.market), r2(a.source), r2(a.relayPda), r2(a.percolator), r2(a.root ?? deriveRelayRoot(rp)[0])],
    data: Buffer.from([3])
  });
}

// e2e/speed/feed.ts
var w3 = JSON.parse(fs.readFileSync(`${process.env.DIR}/world.json`, "utf8"));
var tick = Number(process.env.TICK ?? 100);
var pk = (s) => new PublicKey3(s);
var conn = new Connection(process.env.RPC, "processed");
var keys = w3.pushers.map((k) => Keypair.fromSecretKey(Uint8Array.from(k)));
var now = () => performance.timeOrigin + performance.now();
var px = 1e8;
var wss = new WebSocketServer({ port: Number(process.env.PORT), host: "127.0.0.1" });
setInterval(() => {
  px += Math.round((Math.random() - 0.5) * 2e4 + (1e8 - px) * 0.02);
  const m = JSON.stringify({ at: now(), px: `${px}` });
  wss.clients.forEach((c) => c.send(m));
}, tick);
async function mark() {
  try {
    const { blockhash } = await conn.getLatestBlockhash("processed"), t = new Transaction({ feePayer: keys[0].publicKey, recentBlockhash: blockhash }), ts = BigInt(Math.floor(Date.now() / 1e3)), clock = await conn.getAccountInfo(pk("SysvarC1ock11111111111111111111111111111111"), "processed"), chain = clock.data.readBigInt64LE(32);
    t.add(
      ComputeBudgetProgram.setComputeUnitLimit({ units: 2e5 }),
      ...[0, 1].map((i) => post(pk(w3.pushProg), { pusher: keys[i].publicKey, set: pk(w3.market.pusherSet), keyIdx: i, entries: [{ feed: pk(w3.feed), price: BigInt(px), conf: 0n, pubTime: chain < ts ? chain : ts, policyTag: policyTagOf(Buffer.from(w3.policy, "hex")) }] })),
      crank(pk(w3.relay), { cfg: pk(w3.market.relayCfg), source: pk(w3.feed), relayPda: pk(w3.relayAuth), percolator: pk(w3.market.pool.percolator), market: pk(w3.market.pool.market) })
    );
    t.sign(keys[0], keys[1]);
    const s = await conn.sendRawTransaction(t.serialize(), { skipPreflight: true });
    setTimeout(async () => {
      const x = (await conn.getSignatureStatus(s)).value;
      if (!x || x.err) console.log("mark:", JSON.stringify(x?.err ?? "not landed"));
    }, 1500);
  } catch (e) {
    console.log("mark:", e.message);
  }
}
setInterval(mark, 2e3);
mark();
console.log("feed up");
