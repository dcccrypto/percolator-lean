/** Writes two worlds as account files for a local validator (`--account-dir`), so that the fast lane can be timed on a real chain (oracle-keeper scripts/onetx):
 *  three markets on the real Pyth programs with the fast lane open, and one market of a token without a Pyth feed. DUMP_DIR: where to; MOVE_BPS: move limit. */
import fs from "node:fs";
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { FastWorld } from "@litesvm/fastworld.js";
// @ts-ignore
import { UserWorld } from "@litesvm/userworld.js";
// @ts-ignore
import { pythIds } from "@litesvm/relayworld.js";
// @ts-ignore
import { World, U } from "@litesvm/world.js";
import { deriveRelayRoot } from "../../client/feedrelay.js";

const DIR = process.env.DUMP_DIR!, MOVE = BigInt(process.env.MOVE_BPS ?? 50), SOL = 1_000_000_000;
pythIds.push = new PublicKey("pythWSnswVUd12oZpeFP8e9CVaEqJg25g1Vtc2biRsT"); pythIds.owner = new PublicKey("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
const FEEDS: [string, string, bigint][] = [["BTC", "e62df6c8b4a85fe1a67db44dc12de5db330f7ac66b72dc658afedf0f4a415b43", 87_000n * U], ["ETH", "ff61491a931112ddf1bd8147cd1b641375f79f5825126d665480874634fd0ace", 2_950n * U], ["SOL", "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d", 125n * U]];
const seen = new Set<string>(), set = World.prototype.set, tx = World.prototype.tx;
World.prototype.set = function (this: any, k: PublicKey, ...a: any[]) { seen.add(k.toBase58()); return (set as any).call(this, k, ...a); };
World.prototype.tx = function (this: any, ...a: any[]) { const t = (tx as any).apply(this, a); for (const k of t.keys) seen.add(k.toBase58()); return t; };
let at = 0; class PythWorld extends FastWorld { feedIdOf() { return Buffer.from(FEEDS[at][1], "hex"); } }
const sk = (k: Keypair) => [...k.secretKey], out: any = { move: Number(MOVE), markets: [] }, skip = new Set<string>();
const now = () => BigInt(Math.floor(Date.now() / 1000)) - 5n, files = (W: any) => { let n = 0; for (const k of seen) { const a = W.get(new PublicKey(k)); if (!a || skip.has(k) || /^(Sysvar|1111|Token|Compute|BPFLoader|Native|Ed25519|ATok|Memo)/.test(k)) continue; n++;
  fs.writeFileSync(`${DIR}/${k}.json`, JSON.stringify({ pubkey: k, account: { lamports: Number(a.lamports), data: [a.data.toString("base64"), "base64"], owner: a.owner.toBase58(), executable: W.svm.getAccount(k).executable, rentEpoch: 0, space: a.data.length } })); } seen.clear(); return n; };
fs.mkdirSync(DIR, { recursive: true });
{
  const W: any = new PythWorld(); W.clock(1_000n, now());
  for (const [name, id, px] of FEEDS) { const p = W.pool_(20_000n * U, { maxMoveBps: MOVE }, {}, px), z = [W.owner(1000n * U), W.owner(1000n * U)]; at++;
    for (const [i, x] of z.entries()) { const s = W.sneak(p, x, i === 0, U / 1000n); if (!s.ok) throw new Error(`seed ${name} ${s.code}\n${s.logs.join("\n")}`); }
    W.enable(p.src, 100n); skip.add(p.src.key.toBase58());
    out.markets.push({ name, feedId: id, relay: W.relay.toBase58(), cfg: p.l.oracleCfg.publicKey.toBase58(), market: W.mkt(p).toBase58(), source: p.src.key.toBase58(), relayPda: p.l.auth.toBase58(), percolator: W.core.toBase58(), root: deriveRelayRoot(W.relay)[0].toBase58(), set: W.set_.toBase58() }); }
  out.pushers = W.pushers.map(sk); out.payer = sk(W.payer); W.lamports(W.payer.publicKey, 1000 * SOL); out.slot = Number(W.slot); out.accounts = files(W);
}
{
  const W: any = new UserWorld(); W.clock(1_000n, now()); const P = 2n * U, feed = W.newFeed(20_000n * U); W.all(feed, P); const u = W.userMarket(feed, 5000n * U);
  for (const i of [0, 1]) { const s = W.open(u, W.owner(500n * U), i === 0, U); if (!s.ok) throw new Error(`seed ${s.code}`); }
  out.user = { name: "MEME", pushProg: W.pf.toBase58(), feed: feed.toBase58(), set: W.set_.toBase58(), policy: W.policy.toString("hex"), relay: W.relay.toBase58(), cfg: u.l.oracleCfg.publicKey.toBase58(), market: W.mkt(u).toBase58(), source: feed.toBase58(), relayPda: u.l.auth.toBase58(), percolator: W.core.toBase58(), root: deriveRelayRoot(W.relay)[0].toBase58(), pushers: W.pushers.map(sk), price: P.toString() };
  out.slot = Math.max(out.slot, Number(W.slot)); out.accounts += files(W);
}
fs.writeFileSync(`${DIR}.manifest.json`, JSON.stringify(out)); console.log(`${out.accounts} accounts, slot ${out.slot}, ${out.markets.map((m: any) => m.name).join(",")} + ${out.user.name}`);
