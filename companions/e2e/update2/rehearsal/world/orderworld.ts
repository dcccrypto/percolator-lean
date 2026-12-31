/** The OrderWorld of the suites, on a node instead of LiteSVM: the programs, the exchange, the launcher and the price keys' account are the ones of the public devnet, copied by live-copy.mts.
 *  Nothing can be written but by a transaction; time goes by itself. Every call waits for its answer, so that Case (empty-kit.ts) and its functions run as they are. */
import { execFileSync } from "node:child_process"; import fs from "node:fs";
import { ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js"; import bs58 from "bs58";
import { OrderWorld as Base, MAX } from "../../../litesvm/orderworld.js"; import { TOKEN, U, type Sent } from "../../../litesvm/world.js"; import { RELAY_CFG_SIZE, deriveRelayRoot } from "../../../../client/feedrelay.js"; import * as LC from "../../../../client/launcher.js"; import { USER_TERMS } from "../../../litesvm/userworld.js";
export { MAX }; export type { GPool, Seat } from "../../../litesvm/orderworld.js";
const D = process.env.COPY!, NODE = process.env.RPC_URL!, man = JSON.parse(fs.readFileSync(process.env.MAN!, "utf8")), id = (n: string) => new PublicKey(man.programs[n].id), S = man.singletons, load = (n: string) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${D}/keys/${n}.json`, "utf8"))));
export const nap = (ms: number) => { Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms); };
export function rpc(method: string, params: any[] = []): any { for (let i = 0; ; i++) { let j: any; try { j = JSON.parse(execFileSync("curl", ["-s", "--max-time", "20", NODE, "-H", "content-type: application/json", "-d", "@-"], { input: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), maxBuffer: 1 << 28 }).toString()); } catch (e) { if (i > 20) throw e; nap(500); continue; } if (j.error) throw Object.assign(new Error(JSON.stringify(j.error).slice(0, 900)), { rpc: j.error }); return j.result; } }
const C = { commitment: "confirmed" }, rents = new Map<number, number>(), rentOf = (n: number): number => { let v = rents.get(n); if (v === undefined) rents.set(n, (v = rpc("getMinimumBalanceForRentExemption", [n]))); return v!; };
let last = "";
class NodeWorld extends (Base as any) {
  [x: string]: any;
  get(k: PublicKey) { const v = rpc("getAccountInfo", [k.toBase58(), { ...C, encoding: "base64" }]).value; return v ? { data: Buffer.from(v.data[0], "base64"), owner: new PublicKey(v.owner), lamports: BigInt(v.lamports) } : null; }
  get slot() { return this.data(new PublicKey("SysvarC1ock11111111111111111111111111111111")).readBigUInt64LE(0); } get ts() { return this.data(new PublicKey("SysvarC1ock11111111111111111111111111111111")).readBigInt64LE(32); }
  wait(n: bigint | number) { const to = this.slot + BigInt(n); while (this.slot < to) nap(150); }
  days() { throw new Error("a node's clock can not be turned"); } clock() { this.days(); }
  set(k: PublicKey, b: Buffer, owner: PublicKey) { throw new Error(`nobody can write ${k.toBase58()} (${b.length} bytes of ${owner.toBase58()})`); }
  setMarket(_m: PublicKey, o: Record<string, bigint>) { if (Object.keys(o).length) throw new Error("nobody can write a market"); }
  rent(n: number) { return rentOf(n); }
  lamports(k: PublicKey, n: number) { const a = this.get(k)?.lamports ?? 0n; if (a < BigInt(n)) this.must(SystemProgram.transfer({ fromPubkey: this.payer.publicKey, toPubkey: k, lamports: n - Number(a) })); }
  fresh(owner: PublicKey, size: number) { const k = Keypair.generate(); this.must(SystemProgram.createAccount({ fromPubkey: this.payer.publicKey, newAccountPubkey: k.publicKey, lamports: rentOf(size), space: size, programId: owner }), [k]); return k; }
  token(owner: PublicKey, amount: bigint) { const k = Keypair.generate(), m = { pubkey: this.mint, isSigner: false }, t = { pubkey: k.publicKey, isSigner: false, isWritable: true }, d = Buffer.alloc(9); d[0] = 7; d.writeBigUInt64LE(amount, 1);
    this.must([SystemProgram.createAccount({ fromPubkey: this.payer.publicKey, newAccountPubkey: k.publicKey, lamports: rentOf(165), space: 165, programId: TOKEN }), new TransactionInstruction({ programId: TOKEN, data: Buffer.concat([Buffer.from([18]), owner.toBuffer()]), keys: [t, { ...m, isWritable: false }] }),
      ...(amount ? [new TransactionInstruction({ programId: TOKEN, data: d, keys: [{ ...m, isWritable: true }, t, { pubkey: this.admin.publicKey, isSigner: true, isWritable: false }] })] : [])], [k, this.admin]); return k.publicKey; }
  launched(feed: PublicKey, terms: any = {}) { const l = this.plan(this.src(feed), 1, { ...USER_TERMS, ...terms }); this.must([...this.accountIxs(l), this.launchIx(l)], this.signers(l)); this.markets.push(l.market.publicKey); this.must(this.createIx(l.oracleCfg.publicKey, this.relay, RELAY_CFG_SIZE), [l.oracleCfg]); return l; }
  /** sends once and waits for the answer of the chain */
  send(ixs: any, signers: Keypair[] = []): Sent {
    const list: TransactionInstruction[] = [ixs].flat(), who = [this.payer, ...signers].filter((s, i, a) => (i === 0 || list.some((x) => x.keys.some((k) => k.isSigner && k.pubkey.equals(s.publicKey)))) && a.findIndex((x) => x.publicKey.equals(s.publicKey)) === i);
    let h: any; for (let i = 0; i < 100; i++) { h = rpc("getLatestBlockhash", [C]).value; if (h.blockhash !== last) break; nap(100); } last = h.blockhash; const t = new Transaction({ feePayer: this.payer.publicKey, recentBlockhash: h.blockhash }).add(...list); t.sign(...who); const raw = t.serialize(), sig = bs58.encode(t.signature!);
    const o = { encoding: "base64", skipPreflight: true, maxRetries: 0 }; for (let i = 0; i < 400; i++) { if (i % 15 === 0) rpc("sendTransaction", [raw.toString("base64"), o]); nap(80); const st = rpc("getSignatureStatuses", [[sig]]).value[0];
      if (st && st.confirmationStatus !== "processed") { let logs: string[] = [], cu = 0n; if (st.err) { const x = rpc("getTransaction", [sig, { ...C, encoding: "json", maxSupportedTransactionVersion: 0 }]); logs = x?.meta?.logMessages ?? []; cu = BigInt(x?.meta?.computeUnitsConsumed ?? 0); } const e = st.err?.InstructionError?.[1]; return { ok: !st.err, code: st.err ? (e?.Custom ?? (typeof e === "string" ? e : JSON.stringify(st.err))) : null, logs, cu, bytes: raw.length, inner: () => [] }; } }
    throw new Error(`a transaction did not land: ${sig}`); }
}
/** `new OrderWorld()` as the suites say it, without the constructor of the LiteSVM world */
export const OrderWorld: any = function () {
  const W: any = Object.create(NodeWorld.prototype), pub = (k: string) => ({ publicKey: new PublicKey(k) }); Object.assign(W, { svm: { minimumBalanceForRentExemption: (n: bigint) => BigInt(rentOf(Number(n))) }, core: id("percolator"), adapter: id("oracle_adapter"), insurance: id("insurance_module"), relay: id("feed_relay"), launcher: id("launcher"), rc: id("risk_controller"), pf: id("push_feed"),
    payer: load("payer"), admin: load("admin"), pfAdmin: load("pfAdmin"), pushers: [0, 1, 2].map((i) => load(`p${i}`)), mint: new PublicKey(man.mint), dex: new PublicKey(S.dex), vault: new PublicKey(S.dexVault), markets: [], portfolios: [], hashes: {}, closed: true, refusedOwners: [], oldPools: false, openPools: false, tag: 0x20,
    registrar: Keypair.generate(), guardian: Keypair.generate(), stranger: Keypair.generate(), root: deriveRelayRoot(id("feed_relay"))[0], sources: [], lcfg: load("lcfg"), registry: pub(S.launcherFeedRegistry), regIdx: new Map(), pool: { cooldown: 150n, delay: 1500n }, set_: new PublicKey(S.pushSet), policy: Buffer.alloc(32, 7), pools: new Map() });
  const c = LC.parseLauncherCfg(W.data(W.lcfg.publicKey)); W.owner_ = { publicKey: c.protocolOwner }; W.bps = { protocol: c.protocolBps, buffer: c.bufferBps }; /* InitRelay takes only the registry's own key as guardian */ W.registrar = { publicKey: new PublicKey(W.data(W.root).subarray(16, 48)) }; for (const k of [...W.pushers, W.pfAdmin]) W.lamports(k.publicKey, 10_000_000_000); return W; };
void U; void ComputeBudgetProgram;
