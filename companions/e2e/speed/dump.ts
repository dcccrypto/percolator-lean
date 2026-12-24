/** Writes an OrderWorld as account files for a local validator (`--account-dir`): one market of a token on our own pushers' feed, its pool, 24 seats. DIR: where to. */
import fs from "node:fs";
import { Keypair, PublicKey } from "@solana/web3.js";
import { World, U } from "../litesvm/world.js";
import { OrderWorld } from "../litesvm/orderworld.js";
import { deriveRelayRoot } from "../../client/feedrelay.js";

const DIR = process.env.DIR!, seen = new Set<string>(), set = World.prototype.set, tx = World.prototype.tx, sk = (k: Keypair) => [...k.secretKey], b58 = (k: PublicKey) => k.toBase58();
World.prototype.set = function (this: any, k: PublicKey, ...a: any[]) { seen.add(b58(k)); return (set as any).call(this, k, ...a); };
World.prototype.tx = function (this: any, ...a: any[]) { const t = (tx as any).apply(this, a); for (const k of t.keys) seen.add(b58(k)); return t; };
const clock = World.prototype.clock; World.prototype.clock = function (this: any, slot: bigint, ts: bigint) { return clock.call(this, slot, ts === 1_800_000_000n ? BigInt(Math.floor(Date.now() / 1000)) - 60n : ts); };
const W: any = new OrderWorld(), p = W.user(500_000n * U, {}, {}, 100n * U, 100_000_000n * U);
const z = [W.sit(p, 50_000n * U), W.sit(p, 50_000n * U)]; for (const [i, s] of z.entries()) { const r = W.fast(s, { buys: i === 0, qty: 5n * U }, { px: 100n * U }); if (!r.ok) throw new Error(`seed ${r.code}\n${r.logs.join("\n")}`); }
const seats = Array.from({ length: 24 }, () => W.sit(p, 5_000n * U)), P = W.at(p); W.lamports(W.payer.publicKey, 1e13); for (const k of W.pushers) W.lamports(k.publicKey, 1e13);
fs.mkdirSync(`${DIR}/snap`, { recursive: true }); let n = 0;
for (const k of seen) { const a = W.get(new PublicKey(k)); if (!a || /^(Sysvar|1111|Token|Compute|BPFLoader|Native|Ed25519|ATok|Memo)/.test(k)) continue; n++;
  fs.writeFileSync(`${DIR}/snap/${k}.json`, JSON.stringify({ pubkey: k, account: { lamports: Number(a.lamports), data: [a.data.toString("base64"), "base64"], owner: b58(a.owner), executable: W.svm.getAccount(k).executable, rentEpoch: 0, space: a.data.length } })); }
fs.writeFileSync(`${DIR}/world.json`, JSON.stringify({ slot: Number(W.slot), payer: sk(W.payer), pushers: W.pushers.map(sk), keys: W.pushers.map((k: Keypair) => b58(k.publicKey)),
  markets: [{ capUsd: "100000000000000", minUsd: "10000000", pool: Object.fromEntries(Object.entries(P).map(([k, v]) => [k, b58(v as PublicKey)])), relayCfg: b58(p.l.oracleCfg.publicKey), relayRoot: b58(W.root), pusherSet: b58(W.set_) }],
  feed: b58(p.src.key), pushProg: b58(W.pf), policy: W.policy.toString("hex"), relay: b58(W.relay), relayAuth: b58(p.l.auth), seats: seats.map((s: any) => ({ wallet: b58(s.kp.publicKey), key: sk(s.key), portfolio: b58(s.pfl), seat: b58(s.seat) })) }));
console.log(`${n} accounts, slot ${W.slot}`); void deriveRelayRoot;
