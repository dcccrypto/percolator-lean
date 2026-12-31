/**
 * One DEX of the rewritten Core in LiteSVM, with our programs beside it, for the suites in this directory.
 * All programs are the real ELFs. CORE_DIR: Core, OracleAdapter and InsuranceModule (default: the pin's build/); OURS_DIR: feed_relay.so and
 * launcher.so (default: companions/build). Program ids are fresh keys, so nothing here depends on a deployment.
 */
import "./fast.js";
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";
import { Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, AccountMeta } from "@solana/web3.js";
import * as RC from "../../client/risk.js";
import { LiteSVM, FailedTransactionMetadata, FeatureSet, Clock } from "litesvm";

const HERE = path.dirname(fileURLToPath(import.meta.url));
/** the pinned Core tree */ const PIN = path.join(HERE, "../../../src/percolator-lean-a653dcf");
export const CORE_DIR = process.env.CORE_DIR ?? path.join(PIN, "build");
export const OURS_DIR = process.env.OURS_DIR ?? path.join(HERE, "../../build");
export const elf = (dir: string, name: string) => fs.readFileSync(path.join(dir, name));
export const sha = (b: Uint8Array) => crypto.createHash("sha256").update(b).digest("hex");

export const TOKEN = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
export const TOKEN_2022 = new PublicKey("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
export const LOADER = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
export const U = 1_000_000n;
export const PREM_ZERO = 1n << 62n;
export const ACTIVE = 0, WINDDOWN = 1, RESOLVED = 2;

/** The next world's dex: closed, made by the controller's op 26 at its own address (every world for priced orders; all worlds with CLOSED=1), or an open one. */
export const DEX_MODE = { closed: process.env.CLOSED === "1" }, RC_ID = Keypair.generate().publicKey;
const w = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: false });
export const le = (v: bigint) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; };

// ---- records of Core (Percolator/Records.lean of the pin, read here so that there is no second table of offsets) ----
const RECORDS = fs.readFileSync(process.env.RECORDS_LEAN ?? path.join(PIN, "Percolator/Records.lean"), "utf8");
type Field = { at: number; size: number };
function fieldsOf(record: string): Record<string, Field> {
  const from = RECORDS.indexOf(`svm_struct ${record} `); if (from < 0) throw new Error(`no record ${record}`);
  const out: Record<string, Field> = {};
  for (const line of RECORDS.slice(from).split("\n").slice(1)) {
    const m = /^\s*\| (\w+)\s*: (\w+)\s*@ (\d+)/.exec(line); if (!m) break;
    out[m[1]] = { at: Number(m[3]), size: ({ u8: 1, u16: 2, u32: 4, u64: 8, pubkey: 32 } as Record<string, number>)[m[2]] };
  }
  return out;
}
const sizeOf = (f: Record<string, Field>) => Math.max(...Object.values(f).map((x) => x.at + x.size));
export const MKT = fieldsOf("Market"), PFL = fieldsOf("Portfolio"), LEG = fieldsOf("Leg"), DEX = fieldsOf("Dex");
export const MARKET_SIZE = sizeOf(MKT), PORTFOLIO_SIZE = sizeOf(PFL) + 8 * sizeOf(LEG), DEX_SIZE = sizeOf(DEX);
export const num = (b: Buffer, f: Field): bigint => (f.size === 1 ? BigInt(b[f.at]) : f.size === 2 ? BigInt(b.readUInt16LE(f.at)) : b.readBigUInt64LE(f.at));
export const key = (b: Buffer, f: Field): PublicKey => new PublicKey(b.subarray(f.at, f.at + 32));

// ---- results ----
export type Sent = { ok: boolean; code: number | string | null; logs: string[]; cu: bigint; bytes: number; inner: () => any[] };
/** the numbers of the `log64` lines */
export const events = (logs: string[]): bigint[][] => logs.filter((l) => /^Program log: 0x[0-9a-f]+(, 0x[0-9a-f]+){4}$/.test(l)).map((l) => l.slice(13).split(", ").map((h) => BigInt(h)));

// ---- rows ----
export const rows: { id: string; ok: boolean; detail: string }[] = [];
export function check(id: string, ok: boolean, detail = "") { rows.push({ id, ok, detail }); if (!ok || process.env.VERBOSE) console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); return ok; }
export function finish(suite: string): never {
  const bad = rows.filter((x) => !x.ok).length;
  console.log(`${suite}: ${rows.length - bad} ok / ${bad} failed`);
  process.exit(bad ? 1 : 0);
}

export type Terms = { im: bigint; mm: bigint; liqFee: bigint; tradeFee: bigint; maxMove: bigint; maxOi: bigint; maxStaleness: bigint; minMm: bigint; fundingCfg: bigint;
  maxFront: bigint; reward: PublicKey; insurance: PublicKey; buffer: PublicKey; rentTo: PublicKey };
export type Owner = { kp: Keypair; tok: PublicKey; pfl: PublicKey };

export class World {
  svm: LiteSVM;
  core = Keypair.generate().publicKey; adapter = Keypair.generate().publicKey; insurance = Keypair.generate().publicKey;
  relay = Keypair.generate().publicKey; launcher = Keypair.generate().publicKey;
  payer = Keypair.generate(); admin = Keypair.generate();
  mint = Keypair.generate().publicKey; dex!: PublicKey; vault!: PublicKey;
  /** ascending market number, as Core wants them */ markets: PublicKey[] = []; portfolios: PublicKey[] = [];
  hashes: Record<string, string> = {};

  constructor(o: { ours?: boolean } = {}) {
    this.svm = LiteSVM.default().withFeatureSet(mainnetFeatures()).withBuiltins().withPrecompiles().withLamports(1_000_000_000_000_000n).withSysvars().withDefaultPrograms().withSigverify(true).withBlockhashCheck(true);
    this.clock(1_000n, 1_800_000_000n);
    for (const k of [this.payer, this.admin]) this.lamports(k.publicKey, 1_000_000_000_000);
    this.program(this.core, CORE_DIR, "percolator.so"); this.program(this.adapter, CORE_DIR, "oracle_adapter.so"); this.program(this.insurance, CORE_DIR, "insurance_module.so");
    if (o.ours !== false) this.program(this.relay, OURS_DIR, "feed_relay.so");
    if (fs.existsSync(path.join(OURS_DIR, "launcher.so"))) this.program(this.launcher, OURS_DIR, "launcher.so");
    const m = Buffer.alloc(82); m.writeUInt32LE(1, 0); this.admin.publicKey.toBuffer().copy(m, 4); m.writeBigUInt64LE(1n << 62n, 36); m[44] = 6; m[45] = 1;
    this.set(this.mint, m, TOKEN);
    this.closed = DEX_MODE.closed; DEX_MODE.closed = process.env.CLOSED === "1"; this.newDex();
  }
  /** An upgradeable program whose upgrade authority is `admin`. */
  program(id: PublicKey, dir: string, name: string) {
    const code = elf(dir, name), pd = PublicKey.findProgramAddressSync([id.toBuffer()], LOADER)[0];
    this.hashes[name] = sha(code);
    const data = Buffer.alloc(45 + code.length); data.writeUInt32LE(3, 0); data[12] = 1; this.admin.publicKey.toBuffer().copy(data, 13); code.copy(data, 45);
    this.set(pd, data, LOADER, 10_000_000_000);
    const p = Buffer.alloc(36); p.writeUInt32LE(2, 0); pd.toBuffer().copy(p, 4);
    this.set(id, p, LOADER, 10_000_000, true);
  }
  // ---- accounts and time ----
  set(k: PublicKey, data: Buffer, owner: PublicKey, lamports = 100_000_000, executable = false) {
    this.svm.setAccount({ address: k.toBase58(), data: new Uint8Array(data), executable, lamports: BigInt(lamports), programAddress: owner.toBase58(), space: BigInt(data.length) } as any);
  }
  lamports(k: PublicKey, n: number) { this.set(k, Buffer.alloc(0), SystemProgram.programId, n); }
  get(k: PublicKey): { data: Buffer; owner: PublicKey; lamports: bigint } | null {
    const a: any = this.svm.getAccount(k.toBase58() as any);
    return a.exists === false || a.lamports === 0n ? null : { data: Buffer.from(a.data), owner: new PublicKey(a.programAddress), lamports: BigInt(a.lamports) };
  }
  data(k: PublicKey): Buffer { const a = this.get(k); if (!a) throw new Error(`no account ${k.toBase58()}`); return a.data; }
  /** Change bytes of an account in place. */
  patch(k: PublicKey, f: (b: Buffer) => void) { const a = this.get(k)!; f(a.data); this.set(k, a.data, a.owner, Number(a.lamports)); }
  get slot() { return this.svm.getClock().slot; }
  get ts() { return this.svm.getClock().unixTimestamp; }
  clock(slot: bigint, ts: bigint) { const c = this.svm.getClock(); this.svm.setClock(new Clock(slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, ts)); }
  /** `n` slots pass, 0.4 seconds each. */
  wait(n: bigint | number) { this.clock(this.slot + BigInt(n), this.ts + (BigInt(n) * 2n) / 5n); }
  /** Only the clock's seconds: days in which the price servers went on as before. */
  days(n: number) { this.clock(this.slot, this.ts + BigInt(Math.round(n * 86_400))); }
  /** The pool as a program from before the creator's lock made it. For suites about something else in which the creator takes money out. */
  beforeLock(rcfg: PublicKey) { this.patch(rcfg, (b) => { b.fill(0, 200, 232); b[6] &= 3; }); }
  // ---- transactions ----
  tx(ixs: TransactionInstruction[], signers: Keypair[] = []) {
    this.svm.expireBlockhash();
    const t = new Transaction({ feePayer: this.payer.publicKey, recentBlockhash: this.svm.latestBlockhash() as string }); t.add(...ixs);
    const needed = (s: Keypair) => ixs.some((x) => x.keys.some((k) => k.isSigner && k.pubkey.equals(s.publicKey)));
    const all = [this.payer, ...signers.filter((s, i) => needed(s) && signers.findIndex((x) => x.publicKey.equals(s.publicKey)) === i && !s.publicKey.equals(this.payer.publicKey))];
    // signing, the bytes and the account list are of one message: compiled once, not three times
    const compiled = t.compileMessage(); t.compileMessage = () => compiled;
    t.sign(...all);
    const messageBytes = new Uint8Array(t.serializeMessage()), signatures: Record<string, Uint8Array> = {};
    for (const s of t.signatures) signatures[s.publicKey.toBase58()] = new Uint8Array(s.signature ?? Buffer.alloc(64));
    return { tx: { messageBytes, signatures } as any, keys: t.compileMessage().accountKeys, bytes: messageBytes.length + 1 + 64 * t.signatures.length };
  }
  private read(res: any, bytes: number): Sent {
    if (bytes > 1232) throw new Error(`${bytes} bytes: Solana takes no such transaction`);
    const failed = res instanceof FailedTransactionMetadata, meta = typeof res.meta === "function" ? res.meta() : res;
    return { ok: !failed, code: failed ? errorOf(res) : null, logs: meta.logs(), cu: meta.computeUnitsConsumed(), bytes, inner: () => meta.innerInstructions().flat().map((x: any) => x.instruction()) };
  }
  /** Pools of the RiskController as an older program made them: they trade by its op 1. The program of today makes pools for priced orders (OrderWorld). */ oldPools = true; /** pools of users' markets of version 8 from before the rule that refuses an open dex */ openPools = false;
  send(ixs: TransactionInstruction | TransactionInstruction[], signers: Keypair[] = []): Sent {
    // The relay refuses a pool of before. These suites are about the feed, the gate and the money, so for the time of a crank it sees one of today that has lost nothing
    const seen: [any, Buffer][] = []; if (this.oldPools) for (const i of [ixs].flat()) if (i.data.length === 1 && i.data[0] === 3 && i.keys.length === 8) { const c = this.data(i.keys[6].pubkey); if (c.length === 472 && c[7] === 7) { const d = Buffer.from(c), mark = this.of(i.keys[1].pubkey, "markPrice"); d[7] = 8; d.writeBigUInt64LE(0n, 392); d.writeBigUInt64LE(mark, 400); d.writeBigUInt64LE(this.slot, 408); seen.push([i.keys[6].pubkey, Buffer.from(c)]); this.patch(i.keys[6].pubkey, (b) => { d.copy(b); }); } }
    const t = this.tx([ixs].flat(), signers), s = this.read(this.svm.sendTransaction(t.tx), t.bytes);
    for (const [k, c] of seen) this.patch(k, (b) => { c.copy(b); });
    if (s.ok && this.oldPools) for (const i of [ixs].flat()) if (i.data[0] === 0 && i.data.length === 232 && this.data(i.keys[0].pubkey).readUInt32LE(0) === 0x43524c50) this.patch(i.keys[0].pubkey, (b) => { b[7] = 7; if (b.readBigUInt64LE(216) === 0x31765f4b434f4c50n) b.fill(0, 200, 232); /* nor had it a lock */ });
    return s;
  }
  must(ixs: TransactionInstruction | TransactionInstruction[], signers: Keypair[] = []): Sent {
    const s = this.send(ixs, signers); if (!s.ok && process.env.SOFT === "1") return s; // SOFT=1: a script of an attack goes on after a refused step
    if (!s.ok) throw new Error(`refused with ${s.code}\n${s.logs.join("\n")}`); return s;
  }
  /** `code`: a custom error, a name of the runtime, or null for any refusal by a program. No account of the instructions may change. */
  refused(id: string, ixs: TransactionInstruction | TransactionInstruction[], signers: Keypair[], code: number | string | null, why = "") {
    const keys = [ixs].flat().flatMap((i) => i.keys).filter((k) => k.isWritable && !k.pubkey.equals(this.payer.publicKey)).map((k) => k.pubkey);
    const before = keys.map((k) => this.get(k)), s = this.send(ixs, signers), after = keys.map((k) => this.get(k));
    const same = before.every((b, i) => (b === null) === (after[i] === null) && (!b || (b.data.equals(after[i]!.data) && b.lamports === after[i]!.lamports)));
    return check(id, !s.ok && same && (code === null ? s.code !== null : s.code === code), `${why}: ${s.ok ? "LANDED" : `refused with ${s.code}`} (want ${code ?? "a refusal"})${same ? "" : ", an account changed"}${s.ok || s.code === code || code === null ? "" : `\n${s.logs.slice(-6).join("\n")}`}`);
  }
  // ---- Core ----
  ix(data: Buffer | number[], keys: AccountMeta[]) { return new TransactionInstruction({ programId: this.core, keys, data: Buffer.from(data) }); }
  /** A zeroed account of a program, made without a transaction. */
  fresh(owner: PublicKey, size: number): Keypair { const k = Keypair.generate(); this.set(k.publicKey, Buffer.alloc(size), owner); return k; }
  closed = false; refusedOwners: any[] = []; openDex?: { dex: PublicKey; vault: PublicKey };
  newDex() {
    if (this.closed && !this.openDex) { this.openDexNew(); this.openDex = { dex: this.dex, vault: this.vault }; }
    if (this.closed) {
      this.program(RC_ID, OURS_DIR, "risk_controller.so"); const ixs = RC.makeDexIxs(RC_ID, { percolator: this.core, mint: this.mint, payer: this.payer.publicKey, tokenProgram: TOKEN, lamports: Number(this.svm.minimumBalanceForRentExemption(BigInt(DEX_SIZE))) });
      this.must(ixs); const d = RC.deriveClosedDex(RC_ID, this.core, this.mint);
      this.dex = d; this.vault = PublicKey.findProgramAddressSync([Buffer.from("dvlt"), d.toBuffer()], this.core)[0]; this.markets = []; this.portfolios = []; return;
    }
    this.openDexNew();
  }
  openDexNew() {
    const d = this.fresh(this.core, DEX_SIZE); this.dex = d.publicKey; this.vault = PublicKey.findProgramAddressSync([Buffer.from("dvlt"), d.publicKey.toBuffer()], this.core)[0];
    this.markets = []; this.portfolios = [];
    this.must(this.ix([0, 0], [w(d.publicKey, true), w(this.payer.publicKey, true), r(this.mint), w(this.vault), r(TOKEN), r(SystemProgram.programId)]), [d]);
  }
  terms(o: Partial<Terms> = {}): Terms {
    return { im: 1000n, mm: 500n, liqFee: 50n, tradeFee: 0n, maxMove: 50n, maxOi: 10_000n * U, maxStaleness: 600n, minMm: 1000n, fundingCfg: 0n, maxFront: 0n,
      reward: this.admin.publicKey, insurance: PublicKey.default, buffer: PublicKey.default, rentTo: this.admin.publicKey, ...o };
  }
  createMarketIx(market: PublicKey, oracle: PublicKey, t: Terms, dex = this.dex) {
    const d = Buffer.concat([Buffer.from([2]), ...[t.im, t.mm, t.liqFee, t.tradeFee, t.maxMove, t.maxOi, t.maxStaleness, t.minMm, t.fundingCfg, t.maxFront].map(le),
      ...[t.reward, t.insurance, t.buffer, t.rentTo].map((k) => k.toBuffer())]);
    return this.ix(d, [w(dex), w(market, true), r(this.mint), r(oracle)]);
  }
  market(oracle: PublicKey, o: Partial<Terms> = {}, k = this.fresh(this.core, MARKET_SIZE)): PublicKey {
    if (!this.get(k.publicKey)) this.set(k.publicKey, Buffer.alloc(MARKET_SIZE), this.core);
    this.must(this.createMarketIx(k.publicKey, oracle, this.terms(o)), [k]); this.markets.push(k.publicKey); return k.publicKey;
  }
  of(m: PublicKey, f: string): bigint { return num(this.data(m), MKT[f]); }
  setMarket(m: PublicKey, o: Record<string, bigint>) { this.patch(m, (b) => { for (const [k, v] of Object.entries(o)) MKT[k].size === 8 ? b.writeBigUInt64LE(v, MKT[k].at) : b.writeUIntLE(Number(v), MKT[k].at, MKT[k].size); }); }
  token(owner: PublicKey, amount: bigint, mint = this.mint, program = TOKEN): PublicKey {
    const k = Keypair.generate().publicKey, b = Buffer.alloc(165); mint.toBuffer().copy(b, 0); owner.toBuffer().copy(b, 32); b.writeBigUInt64LE(amount, 64); b[108] = 1; this.set(k, b, program); return k;
  }
  balance(tok: PublicKey) { return this.data(tok).readBigUInt64LE(64); }
  owner(money: bigint): Owner {
    const kp = Keypair.generate(); this.lamports(kp.publicKey, 1_000_000_000);
    const tok = this.token(kp.publicKey, money), p = this.fresh(this.core, PORTFOLIO_SIZE);
    if (this.closed) { // refused in the closed dex; so the wallet gets its portfolio in an open dex of the same Core and the same money
      const no = this.send(this.ix([5], [r(this.dex), w(p.publicKey, true), r(kp.publicKey, true)]), [p, kp]); if (no.ok) throw new Error("AN ORDINARY WALLET IS IN THE CLOSED DEX"); this.refusedOwners.push(no.code);
      const was = [this.dex, this.vault] as const; this.dex = this.openDex!.dex; this.vault = this.openDex!.vault;
      try { this.must(this.ix([5], [r(this.dex), w(p.publicKey, true), r(kp.publicKey, true)]), [p, kp]); if (money > 0n) this.must(this.payIx(6, p.publicKey, kp.publicKey, tok, money), [kp]); } finally { [this.dex, this.vault] = was; }
      return { kp, tok, pfl: p.publicKey };
    }
    this.must(this.ix([5], [r(this.dex), w(p.publicKey, true), r(kp.publicKey, true)]), [p, kp]); this.portfolios.push(p.publicKey);
    const o = { kp, tok, pfl: p.publicKey }; if (money > 0n) this.must(this.payIx(6, o.pfl, kp.publicKey, tok, money), [kp]); return o;
  }
  payIx(op: number, place: PublicKey, who: PublicKey, tok: PublicKey, amount: bigint) {
    return this.ix(Buffer.concat([Buffer.from([op]), le(amount)]), [r(this.dex), w(place), r(who, true), w(tok), r(this.mint), w(this.vault), r(TOKEN)]);
  }
  donate(op: 8 | 24, market: PublicKey, amount: bigint) { const k = Keypair.generate(); this.must(this.payIx(op, market, k.publicKey, this.token(k.publicKey, amount), amount), [k]); }
  legs(pfl: PublicKey): Buffer[] { const b = this.data(pfl), n = sizeOf(LEG), at = sizeOf(PFL); return Array.from({ length: 8 }, (_, i) => b.subarray(at + i * n, at + (i + 1) * n)); }
  leg(pfl: PublicKey, m: PublicKey) { return this.legs(pfl).findIndex((l) => l[LEG.active.at] !== 0 && key(l, LEG.market).equals(m)); }
  marketsOf(pfl: PublicKey) { return this.markets.filter((m) => this.leg(pfl, m) >= 0); }
  /** Op 11: `buyer` buys `units` from `seller` in one market. Price 0 is the mark. `reduce`: both only make their position smaller. */
  tradeIx(m: PublicKey, buyer: Owner, seller: Owner, units: bigint, price = 0n, reduce = false) {
    const theirs = [...this.marketsOf(buyer.pfl), ...this.marketsOf(seller.pfl), m], all = this.markets.filter((x) => theirs.some((y) => y.equals(x)));
    const d = [Buffer.from([11])]; for (const x of all) d.push(Buffer.from([reduce ? 1 : 0, reduce ? 1 : 0]), le(x.equals(m) ? units : 0n), le(x.equals(m) ? price : 0n));
    return this.ix(Buffer.concat(d), [r(this.dex), w(buyer.pfl), w(seller.pfl), r(buyer.kp.publicKey, true), r(seller.kp.publicKey, true), ...all.map((x) => w(x))]);
  }
  trade(m: PublicKey, buyer: Owner, seller: Owner, units: bigint, price = 0n, reduce = false) { return this.must(this.tradeIx(m, buyer, seller, units, price, reduce), [buyer.kp, seller.kp]); }
  refreshIx(o: Owner) { return this.ix([10], [r(this.dex), w(o.pfl), ...this.marketsOf(o.pfl).map((m) => w(m))]); }
  refresh(o: Owner) { this.must(this.refreshIx(o)); }
  /** free and locked money, and the profit that is not paid yet */
  equity(o: Owner) { const b = this.data(o.pfl); return num(b, PFL.capital) + num(b, PFL.totalLockedMm) + this.legs(o.pfl).filter((l) => l[0] !== 0).reduce((a, l) => a + BigInt.asIntN(64, num(l, LEG.posPnl)), 0n); }
  windDownIx(m: PublicKey) { return this.ix([14], [w(m)]); }
  resolveIx(m: PublicKey) { return this.ix([16], [w(m)]); }
  clearIx(m: PublicKey, pfl: PublicKey) { return this.ix([13], [w(m), w(pfl)]); }
  claimIx(m: PublicKey, pfl: PublicKey) { return this.ix([17, this.leg(pfl, m)], [w(m), w(pfl)]); }
  closeMarketIx(m: PublicKey, to: PublicKey) { return this.ix([26], [w(m), w(to)]); }
  /** The money in the vault is exactly what portfolios and markets say. */
  conserved(): boolean {
    const p = this.portfolios.reduce((a, k) => { const b = this.data(k); return a + num(b, PFL.capital) + num(b, PFL.totalLockedMm); }, 0n);
    const m = this.markets.filter((k) => this.get(k)).reduce((a, k) => a + ["realizedPool", "insurance", "rewardAccrued", "buffer"].reduce((x, f) => x + this.of(k, f), 0n), 0n);
    return this.balance(this.vault) === p + m;
  }
}

/** The runtime features that were on mainnet when tools/live-svm/features was last fetched. */
function mainnetFeatures(): FeatureSet {
  const f = new FeatureSet(), on = f.getActiveFeatures(); for (const id of on) f.deactivate(id);
  for (const line of fs.readFileSync(path.join(HERE, "../../tools/live-svm/features/mainnet.txt"), "utf8").split("\n")) {
    const id = /^([1-9A-HJ-NP-Za-km-z]{32,44})\b/.exec(line)?.[1]; if (id) f.activate(new PublicKey(id).toBytes(), 0n);
  }
  return f;
}

export function errorOf(res: any): number | string {
  const e = res.err(); let x: any = e;
  if (typeof e?.err === "function") x = e.err();
  if (typeof x?.code === "number") return x.code;
  const text = String(res.toString()), m = /Custom\((\d+)\)/.exec(text); if (m) return Number(m[1]);
  const n = /InstructionError\(\s*\d+,\s*(\w+)/.exec(text.replace(/\s+/g, " ")); return n ? n[1] : text.slice(0, 200);
}

// ---- a Pyth price account (PriceUpdateV2), as the push oracle writes it ----
export const PYTH_DISC = 0xcdf47e9d6323f122n;
export function pythBytes(o: { feedId: Buffer; price: bigint; conf?: bigint; ts: bigint; slot: bigint; expo?: number; full?: boolean }): Buffer {
  const b = Buffer.alloc(134); b.writeBigUInt64LE(PYTH_DISC, 0); b[40] = o.full === false ? 0 : 1; o.feedId.copy(b, 41);
  b.writeBigInt64LE(o.price, 73); b.writeBigUInt64LE(o.conf ?? 0n, 81); b.writeInt32LE(o.expo ?? -6, 89); b.writeBigInt64LE(o.ts, 93); b.writeBigInt64LE(o.ts, 101); b.writeBigUInt64LE(o.slot, 125);
  return b;
}
export const packFunding = (o: { base?: bigint; dead?: bigint; max?: bigint; decay?: bigint }) => (o.base ?? 0n) | ((o.dead ?? 0n) << 16n) | ((o.max ?? 0n) << 32n) | ((o.decay ?? 0n) << 48n);
/** `ix` with account `at` replaced, or repeating account `from` */
export const withKey = (ix: TransactionInstruction, at: number, k: PublicKey) => new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.map((a, i) => (i === at ? { ...a, pubkey: k } : a)) });
export const alias = (ix: TransactionInstruction, at: number, from: number, data = ix.data) => new TransactionInstruction({ programId: ix.programId, data, keys: ix.keys.map((a, i) => (i === at ? { ...ix.keys[from] } : a)) });
export { w, r };
