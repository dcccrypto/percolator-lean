/** The exchange of the speed test: a price every TICK ms (a random walk of 1 bps steps round 100), and the pushers that keep the market's mark there (every 2 s). */
import fs from "node:fs";
import WebSocket from "ws";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, Transaction } from "@solana/web3.js";
import * as PF from "../../client/pushfeed.js";
import { crank } from "../../client/feedrelay.js";
const w = JSON.parse(fs.readFileSync(`${process.env.DIR}/world.json`, "utf8")), tick = Number(process.env.TICK ?? 100), pk = (s: string) => new PublicKey(s), conn = new Connection(process.env.RPC!, "processed"), keys = w.pushers.map((k: number[]) => Keypair.fromSecretKey(Uint8Array.from(k)));
w.market = w.markets[0]; const now = () => performance.timeOrigin + performance.now(); let px = 100_000_000, wss = new ((WebSocket as any).WebSocketServer ?? (WebSocket as any).Server)({ port: Number(process.env.PORT), host: "127.0.0.1" });
setInterval(() => { px += Math.round((Math.random() - 0.5) * 20_000 + (100_000_000 - px) * 0.02); const m = JSON.stringify({ m: w.market.pool.cfg, at: now(), px: `${px}` }); wss.clients.forEach((c: any) => c.send(m)); }, tick);
async function mark() {
  try {
    const { blockhash } = await conn.getLatestBlockhash("processed"), t = new Transaction({ feePayer: keys[0].publicKey, recentBlockhash: blockhash }), ts = BigInt(Math.floor(Date.now() / 1000)), clock = await conn.getAccountInfo(pk("SysvarC1ock11111111111111111111111111111111"), "processed"), chain = clock!.data.readBigInt64LE(32);
    t.add(ComputeBudgetProgram.setComputeUnitLimit({ units: 200_000 }), ...[0, 1].map((i) => PF.post(pk(w.pushProg), { pusher: keys[i].publicKey, set: pk(w.market.pusherSet), keyIdx: i, entries: [{ feed: pk(w.feed), price: BigInt(px), conf: 0n, pubTime: chain < ts ? chain : ts, policyTag: PF.policyTagOf(Buffer.from(w.policy, "hex")) }] })),
      crank(pk(w.relay), { cfg: pk(w.market.relayCfg), source: pk(w.feed), relayPda: pk(w.relayAuth), percolator: pk(w.market.pool.percolator), market: pk(w.market.pool.market) } as any));
    t.sign(keys[0], keys[1]); const s = await conn.sendRawTransaction(t.serialize(), { skipPreflight: true }); setTimeout(async () => { const x = (await conn.getSignatureStatus(s)).value; if (!x || x.err) console.log("mark:", JSON.stringify(x?.err ?? "not landed")); }, 1500);
  } catch (e: any) { console.log("mark:", e.message); }
}
setInterval(mark, 2000); mark(); console.log("feed up");
