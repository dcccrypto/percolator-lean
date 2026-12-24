// e2e/speed/dump.ts
import fs2 from "node:fs";
import { PublicKey as PublicKey17 } from "@solana/web3.js";

// e2e/litesvm/world.ts
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";
import { Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { LiteSVM, FailedTransactionMetadata, FeatureSet, Clock } from "litesvm";
var HERE = path.dirname(fileURLToPath(import.meta.url));
var PIN = path.join(HERE, "../../../src/percolator-lean-a653dcf");
var CORE_DIR = process.env.CORE_DIR ?? path.join(PIN, "build");
var OURS_DIR = process.env.OURS_DIR ?? path.join(HERE, "../../build");
var elf = (dir, name) => fs.readFileSync(path.join(dir, name));
var sha = (b) => crypto.createHash("sha256").update(b).digest("hex");
var TOKEN = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
var TOKEN_2022 = new PublicKey("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
var LOADER = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
var U = 1000000n;
var PREM_ZERO = 1n << 62n;
var w = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var le = (v) => {
  const b = Buffer.alloc(8);
  b.writeBigUInt64LE(v);
  return b;
};
var RECORDS = fs.readFileSync(process.env.RECORDS_LEAN ?? path.join(PIN, "Percolator/Records.lean"), "utf8");
function fieldsOf(record) {
  const from = RECORDS.indexOf(`svm_struct ${record} `);
  if (from < 0) throw new Error(`no record ${record}`);
  const out = {};
  for (const line of RECORDS.slice(from).split("\n").slice(1)) {
    const m = /^\s*\| (\w+)\s*: (\w+)\s*@ (\d+)/.exec(line);
    if (!m) break;
    out[m[1]] = { at: Number(m[3]), size: { u8: 1, u16: 2, u32: 4, u64: 8, pubkey: 32 }[m[2]] };
  }
  return out;
}
var sizeOf = (f) => Math.max(...Object.values(f).map((x) => x.at + x.size));
var MKT = fieldsOf("Market");
var PFL = fieldsOf("Portfolio");
var LEG = fieldsOf("Leg");
var DEX = fieldsOf("Dex");
var MARKET_SIZE = sizeOf(MKT);
var PORTFOLIO_SIZE = sizeOf(PFL) + 8 * sizeOf(LEG);
var DEX_SIZE = sizeOf(DEX);
var num = (b, f) => f.size === 1 ? BigInt(b[f.at]) : f.size === 2 ? BigInt(b.readUInt16LE(f.at)) : b.readBigUInt64LE(f.at);
var key = (b, f) => new PublicKey(b.subarray(f.at, f.at + 32));
var rows = [];
function check(id, ok, detail = "") {
  rows.push({ id, ok, detail });
  if (!ok || process.env.VERBOSE) console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`);
  return ok;
}
var World = class {
  svm;
  core = Keypair.generate().publicKey;
  adapter = Keypair.generate().publicKey;
  insurance = Keypair.generate().publicKey;
  relay = Keypair.generate().publicKey;
  launcher = Keypair.generate().publicKey;
  payer = Keypair.generate();
  admin = Keypair.generate();
  mint = Keypair.generate().publicKey;
  dex;
  vault;
  /** ascending market number, as Core wants them */
  markets = [];
  portfolios = [];
  hashes = {};
  constructor(o = {}) {
    this.svm = LiteSVM.default().withFeatureSet(mainnetFeatures()).withBuiltins().withPrecompiles().withLamports(1000000000000000n).withSysvars().withDefaultPrograms().withSigverify(true).withBlockhashCheck(true);
    this.clock(1000n, 1800000000n);
    for (const k of [this.payer, this.admin]) this.lamports(k.publicKey, 1e12);
    this.program(this.core, CORE_DIR, "percolator.so");
    this.program(this.adapter, CORE_DIR, "oracle_adapter.so");
    this.program(this.insurance, CORE_DIR, "insurance_module.so");
    if (o.ours !== false) this.program(this.relay, OURS_DIR, "feed_relay.so");
    if (fs.existsSync(path.join(OURS_DIR, "launcher.so"))) this.program(this.launcher, OURS_DIR, "launcher.so");
    const m = Buffer.alloc(82);
    m.writeUInt32LE(1, 0);
    this.admin.publicKey.toBuffer().copy(m, 4);
    m.writeBigUInt64LE(1n << 62n, 36);
    m[44] = 6;
    m[45] = 1;
    this.set(this.mint, m, TOKEN);
    this.newDex();
  }
  /** An upgradeable program whose upgrade authority is `admin`. */
  program(id, dir, name) {
    const code = elf(dir, name), pd = PublicKey.findProgramAddressSync([id.toBuffer()], LOADER)[0];
    this.hashes[name] = sha(code);
    const data = Buffer.alloc(45 + code.length);
    data.writeUInt32LE(3, 0);
    data[12] = 1;
    this.admin.publicKey.toBuffer().copy(data, 13);
    code.copy(data, 45);
    this.set(pd, data, LOADER, 1e10);
    const p2 = Buffer.alloc(36);
    p2.writeUInt32LE(2, 0);
    pd.toBuffer().copy(p2, 4);
    this.set(id, p2, LOADER, 1e7, true);
  }
  // ---- accounts and time ----
  set(k, data, owner, lamports = 1e8, executable = false) {
    this.svm.setAccount({ address: k.toBase58(), data: new Uint8Array(data), executable, lamports: BigInt(lamports), programAddress: owner.toBase58(), space: BigInt(data.length) });
  }
  lamports(k, n2) {
    this.set(k, Buffer.alloc(0), SystemProgram.programId, n2);
  }
  get(k) {
    const a = this.svm.getAccount(k.toBase58());
    return a.exists === false || a.lamports === 0n ? null : { data: Buffer.from(a.data), owner: new PublicKey(a.programAddress), lamports: BigInt(a.lamports) };
  }
  data(k) {
    const a = this.get(k);
    if (!a) throw new Error(`no account ${k.toBase58()}`);
    return a.data;
  }
  /** Change bytes of an account in place. */
  patch(k, f) {
    const a = this.get(k);
    f(a.data);
    this.set(k, a.data, a.owner, Number(a.lamports));
  }
  get slot() {
    return this.svm.getClock().slot;
  }
  get ts() {
    return this.svm.getClock().unixTimestamp;
  }
  clock(slot, ts) {
    const c = this.svm.getClock();
    this.svm.setClock(new Clock(slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, ts));
  }
  /** `n` slots pass, 0.4 seconds each. */
  wait(n2) {
    this.clock(this.slot + BigInt(n2), this.ts + BigInt(n2) * 2n / 5n);
  }
  // ---- transactions ----
  tx(ixs, signers = []) {
    this.svm.expireBlockhash();
    const t = new Transaction({ feePayer: this.payer.publicKey, recentBlockhash: this.svm.latestBlockhash() });
    t.add(...ixs);
    const needed2 = (s2) => ixs.some((x) => x.keys.some((k) => k.isSigner && k.pubkey.equals(s2.publicKey)));
    const all = [this.payer, ...signers.filter((s2, i) => needed2(s2) && signers.findIndex((x) => x.publicKey.equals(s2.publicKey)) === i && !s2.publicKey.equals(this.payer.publicKey))];
    t.sign(...all);
    const messageBytes = new Uint8Array(t.serializeMessage()), signatures = {};
    for (const s2 of t.signatures) signatures[s2.publicKey.toBase58()] = new Uint8Array(s2.signature);
    return { tx: { messageBytes, signatures }, keys: t.compileMessage().accountKeys, bytes: messageBytes.length + 1 + 64 * t.signatures.length };
  }
  read(res, bytes) {
    if (bytes > 1232) throw new Error(`${bytes} bytes: Solana takes no such transaction`);
    const failed = res instanceof FailedTransactionMetadata, meta = typeof res.meta === "function" ? res.meta() : res;
    return { ok: !failed, code: failed ? errorOf(res) : null, logs: meta.logs(), cu: meta.computeUnitsConsumed(), bytes, inner: () => meta.innerInstructions().flat().map((x) => x.instruction()) };
  }
  send(ixs, signers = []) {
    const t = this.tx([ixs].flat(), signers);
    return this.read(this.svm.sendTransaction(t.tx), t.bytes);
  }
  must(ixs, signers = []) {
    const s2 = this.send(ixs, signers);
    if (!s2.ok) throw new Error(`refused with ${s2.code}
${s2.logs.join("\n")}`);
    return s2;
  }
  /** `code`: a custom error, a name of the runtime, or null for any refusal by a program. No account of the instructions may change. */
  refused(id, ixs, signers, code, why = "") {
    const keys = [ixs].flat().flatMap((i) => i.keys).filter((k) => k.isWritable && !k.pubkey.equals(this.payer.publicKey)).map((k) => k.pubkey);
    const before = keys.map((k) => this.get(k)), s2 = this.send(ixs, signers), after = keys.map((k) => this.get(k));
    const same = before.every((b, i) => b === null === (after[i] === null) && (!b || b.data.equals(after[i].data) && b.lamports === after[i].lamports));
    return check(id, !s2.ok && same && (code === null ? s2.code !== null : s2.code === code), `${why}: ${s2.ok ? "LANDED" : `refused with ${s2.code}`} (want ${code ?? "a refusal"})${same ? "" : ", an account changed"}${s2.ok || s2.code === code || code === null ? "" : `
${s2.logs.slice(-6).join("\n")}`}`);
  }
  // ---- Core ----
  ix(data, keys) {
    return new TransactionInstruction({ programId: this.core, keys, data: Buffer.from(data) });
  }
  /** A zeroed account of a program, made without a transaction. */
  fresh(owner, size) {
    const k = Keypair.generate();
    this.set(k.publicKey, Buffer.alloc(size), owner);
    return k;
  }
  newDex() {
    const d = this.fresh(this.core, DEX_SIZE);
    this.dex = d.publicKey;
    this.vault = PublicKey.findProgramAddressSync([Buffer.from("dvlt"), d.publicKey.toBuffer()], this.core)[0];
    this.markets = [];
    this.portfolios = [];
    this.must(this.ix([0, 0], [w(d.publicKey, true), w(this.payer.publicKey, true), r(this.mint), w(this.vault), r(TOKEN), r(SystemProgram.programId)]), [d]);
  }
  terms(o = {}) {
    return {
      im: 1000n,
      mm: 500n,
      liqFee: 50n,
      tradeFee: 0n,
      maxMove: 50n,
      maxOi: 10000n * U,
      maxStaleness: 600n,
      minMm: 1000n,
      fundingCfg: 0n,
      maxFront: 0n,
      reward: this.admin.publicKey,
      insurance: PublicKey.default,
      buffer: PublicKey.default,
      rentTo: this.admin.publicKey,
      ...o
    };
  }
  createMarketIx(market, oracle, t, dex = this.dex) {
    const d = Buffer.concat([
      Buffer.from([2]),
      ...[t.im, t.mm, t.liqFee, t.tradeFee, t.maxMove, t.maxOi, t.maxStaleness, t.minMm, t.fundingCfg, t.maxFront].map(le),
      ...[t.reward, t.insurance, t.buffer, t.rentTo].map((k) => k.toBuffer())
    ]);
    return this.ix(d, [w(dex), w(market, true), r(this.mint), r(oracle)]);
  }
  market(oracle, o = {}, k = this.fresh(this.core, MARKET_SIZE)) {
    if (!this.get(k.publicKey)) this.set(k.publicKey, Buffer.alloc(MARKET_SIZE), this.core);
    this.must(this.createMarketIx(k.publicKey, oracle, this.terms(o)), [k]);
    this.markets.push(k.publicKey);
    return k.publicKey;
  }
  of(m, f) {
    return num(this.data(m), MKT[f]);
  }
  setMarket(m, o) {
    this.patch(m, (b) => {
      for (const [k, v] of Object.entries(o)) MKT[k].size === 8 ? b.writeBigUInt64LE(v, MKT[k].at) : b.writeUIntLE(Number(v), MKT[k].at, MKT[k].size);
    });
  }
  token(owner, amount, mint = this.mint, program = TOKEN) {
    const k = Keypair.generate().publicKey, b = Buffer.alloc(165);
    mint.toBuffer().copy(b, 0);
    owner.toBuffer().copy(b, 32);
    b.writeBigUInt64LE(amount, 64);
    b[108] = 1;
    this.set(k, b, program);
    return k;
  }
  balance(tok) {
    return this.data(tok).readBigUInt64LE(64);
  }
  owner(money) {
    const kp = Keypair.generate();
    this.lamports(kp.publicKey, 1e9);
    const tok = this.token(kp.publicKey, money), p2 = this.fresh(this.core, PORTFOLIO_SIZE);
    this.must(this.ix([5], [r(this.dex), w(p2.publicKey, true), r(kp.publicKey, true)]), [p2, kp]);
    this.portfolios.push(p2.publicKey);
    const o = { kp, tok, pfl: p2.publicKey };
    if (money > 0n) this.must(this.payIx(6, o.pfl, kp.publicKey, tok, money), [kp]);
    return o;
  }
  payIx(op, place, who, tok, amount) {
    return this.ix(Buffer.concat([Buffer.from([op]), le(amount)]), [r(this.dex), w(place), r(who, true), w(tok), r(this.mint), w(this.vault), r(TOKEN)]);
  }
  donate(op, market, amount) {
    const k = Keypair.generate();
    this.must(this.payIx(op, market, k.publicKey, this.token(k.publicKey, amount), amount), [k]);
  }
  legs(pfl) {
    const b = this.data(pfl), n2 = sizeOf(LEG), at = sizeOf(PFL);
    return Array.from({ length: 8 }, (_, i) => b.subarray(at + i * n2, at + (i + 1) * n2));
  }
  leg(pfl, m) {
    return this.legs(pfl).findIndex((l) => l[LEG.active.at] !== 0 && key(l, LEG.market).equals(m));
  }
  marketsOf(pfl) {
    return this.markets.filter((m) => this.leg(pfl, m) >= 0);
  }
  /** Op 11: `buyer` buys `units` from `seller` in one market. Price 0 is the mark. `reduce`: both only make their position smaller. */
  tradeIx(m, buyer, seller, units, price = 0n, reduce = false) {
    const theirs = [...this.marketsOf(buyer.pfl), ...this.marketsOf(seller.pfl), m], all = this.markets.filter((x) => theirs.some((y) => y.equals(x)));
    const d = [Buffer.from([11])];
    for (const x of all) d.push(Buffer.from([reduce ? 1 : 0, reduce ? 1 : 0]), le(x.equals(m) ? units : 0n), le(x.equals(m) ? price : 0n));
    return this.ix(Buffer.concat(d), [r(this.dex), w(buyer.pfl), w(seller.pfl), r(buyer.kp.publicKey, true), r(seller.kp.publicKey, true), ...all.map((x) => w(x))]);
  }
  trade(m, buyer, seller, units, price = 0n, reduce = false) {
    return this.must(this.tradeIx(m, buyer, seller, units, price, reduce), [buyer.kp, seller.kp]);
  }
  refreshIx(o) {
    return this.ix([10], [r(this.dex), w(o.pfl), ...this.marketsOf(o.pfl).map((m) => w(m))]);
  }
  refresh(o) {
    this.must(this.refreshIx(o));
  }
  /** free and locked money, and the profit that is not paid yet */
  equity(o) {
    const b = this.data(o.pfl);
    return num(b, PFL.capital) + num(b, PFL.totalLockedMm) + this.legs(o.pfl).filter((l) => l[0] !== 0).reduce((a, l) => a + BigInt.asIntN(64, num(l, LEG.posPnl)), 0n);
  }
  windDownIx(m) {
    return this.ix([14], [w(m)]);
  }
  resolveIx(m) {
    return this.ix([16], [w(m)]);
  }
  clearIx(m, pfl) {
    return this.ix([13], [w(m), w(pfl)]);
  }
  claimIx(m, pfl) {
    return this.ix([17, this.leg(pfl, m)], [w(m), w(pfl)]);
  }
  closeMarketIx(m, to) {
    return this.ix([26], [w(m), w(to)]);
  }
  /** The money in the vault is exactly what portfolios and markets say. */
  conserved() {
    const p2 = this.portfolios.reduce((a, k) => {
      const b = this.data(k);
      return a + num(b, PFL.capital) + num(b, PFL.totalLockedMm);
    }, 0n);
    const m = this.markets.filter((k) => this.get(k)).reduce((a, k) => a + ["realizedPool", "insurance", "rewardAccrued", "buffer"].reduce((x, f) => x + this.of(k, f), 0n), 0n);
    return this.balance(this.vault) === p2 + m;
  }
};
function mainnetFeatures() {
  const f = new FeatureSet(), on = f.getActiveFeatures();
  for (const id of on) f.deactivate(id);
  for (const line of fs.readFileSync(path.join(HERE, "../../tools/live-svm/features/mainnet.txt"), "utf8").split("\n")) {
    const id = /^([1-9A-HJ-NP-Za-km-z]{32,44})\b/.exec(line)?.[1];
    if (id) f.activate(new PublicKey(id).toBytes(), 0n);
  }
  return f;
}
function errorOf(res) {
  const e = res.err();
  let x = e;
  if (typeof e?.err === "function") x = e.err();
  if (typeof x?.code === "number") return x.code;
  const text = String(res.toString()), m = /Custom\((\d+)\)/.exec(text);
  if (m) return Number(m[1]);
  const n2 = /InstructionError\(\s*\d+,\s*(\w+)/.exec(text.replace(/\s+/g, " "));
  return n2 ? n2[1] : text.slice(0, 200);
}
var PYTH_DISC = 0xcdf47e9d6323f122n;
function pythBytes(o) {
  const b = Buffer.alloc(134);
  b.writeBigUInt64LE(PYTH_DISC, 0);
  b[40] = o.full === false ? 0 : 1;
  o.feedId.copy(b, 41);
  b.writeBigInt64LE(o.price, 73);
  b.writeBigUInt64LE(o.conf ?? 0n, 81);
  b.writeInt32LE(o.expo ?? -6, 89);
  b.writeBigInt64LE(o.ts, 93);
  b.writeBigInt64LE(o.ts, 101);
  b.writeBigUInt64LE(o.slot, 125);
  return b;
}
var packFunding = (o) => (o.base ?? 0n) | (o.dead ?? 0n) << 16n | (o.max ?? 0n) << 32n | (o.decay ?? 0n) << 48n;
var withKey = (ix, at, k) => new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.map((a, i) => i === at ? { ...a, pubkey: k } : a) });

// e2e/litesvm/orderworld.ts
import { Keypair as Keypair7 } from "@solana/web3.js";

// e2e/litesvm/userworld.ts
import { Keypair as Keypair4 } from "@solana/web3.js";

// e2e/litesvm/launcherworld.ts
import { Keypair as Keypair3, PublicKey as PublicKey5, SystemProgram as SystemProgram4, TransactionInstruction as TransactionInstruction5 } from "@solana/web3.js";

// e2e/litesvm/relayworld.ts
import { Keypair as Keypair2, PublicKey as PublicKey3, SystemProgram as SystemProgram3, TransactionInstruction as TransactionInstruction3 } from "@solana/web3.js";

// client/feedrelay.ts
import { PublicKey as PublicKey2, TransactionInstruction as TransactionInstruction2, SystemProgram as SystemProgram2 } from "@solana/web3.js";
var w2 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r2 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var RELAY_CFG_SIZE = 352;
var DEFAULT_MIN_FUND_DT = 10n;
var FEED_SIZE = 32;
var RELAY_SEED = Buffer.from("frly");
var SOURCE_PYTH_V2 = 1;
var SOURCE_PUSH = 4;
var USER_MARKET = {
  maxMoveBps: 90n,
  minImBps: 2000n,
  minMmBps: 1000n,
  minStaleness: 1500n,
  maxStaleness: 9000n,
  maxFund8hBps: 100n,
  relay: { sourceType: SOURCE_PUSH, mode: 1, maxSourceAge: 150n, maxConfBps: 200n, ewmaAlphaBps: 0n, ewmaMaxDevBps: 0n }
};
var ROOT_SEED = Buffer.from("frrt");
var deriveRelayRoot = (relayProgram) => PublicKey2.findProgramAddressSync([ROOT_SEED], relayProgram);
var BPF_UPGRADEABLE = new PublicKey2("BPFLoaderUpgradeab1e11111111111111111111111");
var programDataOf = (prog) => PublicKey2.findProgramAddressSync([prog.toBuffer()], BPF_UPGRADEABLE)[0];
function derivePushFeed(pushProg, shard, feedId) {
  const sh = Buffer.alloc(2);
  sh.writeUInt16LE(shard, 0);
  return PublicKey2.findProgramAddressSync([sh, feedId], pushProg);
}
function deriveRelayPda(relayProgram, cfg) {
  return PublicKey2.findProgramAddressSync([RELAY_SEED, cfg.toBuffer()], relayProgram);
}
function initRelay(rp, a) {
  const p2 = a.params, d = Buffer.alloc(96);
  d.writeUInt8(0, 0);
  d.writeUInt8(p2.sourceType, 1);
  d.writeUInt8(p2.mode, 2);
  d.writeUInt8(p2.pdaBump ?? 0, 3);
  d.writeBigUInt64LE(p2.maxSourceAge, 8);
  d.writeBigUInt64LE(p2.maxConfBps, 16);
  if (p2.feedId) {
    if (p2.feedId.length !== 32) throw new Error("feedId must be 32 bytes");
    p2.feedId.copy(d, 24);
  }
  d.writeBigUInt64LE(p2.ewmaAlphaBps ?? 0n, 56);
  d.writeBigUInt64LE(p2.ewmaMaxDevBps ?? 0n, 64);
  d.writeBigUInt64LE(p2.multBps ?? 0n, 72);
  d.writeBigUInt64LE(p2.minFundDt ?? DEFAULT_MIN_FUND_DT, 80);
  d.writeUInt8(p2.rootIdx ?? 0, 88);
  return new TransactionInstruction2({
    programId: rp,
    keys: [w2(a.cfg, true), r2(a.percolator), r2(a.source), r2(a.guardian), w2(a.feedOrMarket, p2.mode === 0), r2(a.root ?? deriveRelayRoot(rp)[0])],
    data: d
  });
}
function push(rp, a) {
  return new TransactionInstruction2({ programId: rp, keys: [w2(a.cfg), w2(a.feed), r2(a.source), r2(a.root ?? deriveRelayRoot(rp)[0])], data: Buffer.from([1]) });
}
function setHalt(rp, a) {
  return new TransactionInstruction2({ programId: rp, keys: [w2(a.cfg), r2(a.guardian, true)], data: Buffer.from([2, a.halt ? 1 : 0]) });
}
function crank(rp, a) {
  return new TransactionInstruction2({
    programId: rp,
    keys: [w2(a.cfg), w2(a.market), r2(a.source), r2(a.relayPda), r2(a.percolator), r2(a.root ?? deriveRelayRoot(rp)[0])],
    data: Buffer.from([3])
  });
}
function initRoot(rp, a) {
  const d = Buffer.alloc(168);
  d.writeUInt8(4, 0);
  a.registrar.toBuffer().copy(d, 8);
  (a.pythPushProg ?? PublicKey2.default).toBuffer().copy(d, 40);
  (a.ownerPyth ?? PublicKey2.default).toBuffer().copy(d, 72);
  (a.ownerChainlink ?? PublicKey2.default).toBuffer().copy(d, 104);
  (a.ownerSwitchboard ?? PublicKey2.default).toBuffer().copy(d, 136);
  return new TransactionInstruction2({ programId: rp, keys: [w2(a.root ?? deriveRelayRoot(rp)[0]), w2(a.authority, true), r2(SystemProgram2.programId), r2(rp), r2(a.programData ?? programDataOf(rp))], data: d });
}
function registerSource(rp, a) {
  const d = Buffer.alloc(5);
  d.writeUInt8(5, 0);
  d.writeUInt8(a.sourceType, 1);
  d.writeUInt16LE(a.shard ?? 0, 2);
  d.writeUInt8(a.bump ?? 0, 4);
  return new TransactionInstruction2({ programId: rp, keys: [w2(a.root ?? deriveRelayRoot(rp)[0]), r2(a.registrar, true), r2(a.source)], data: d });
}
function setPush(rp, a) {
  const d = Buffer.alloc(72);
  d.writeUInt8(7, 0);
  a.pushProg.toBuffer().copy(d, 8);
  a.pushSet.toBuffer().copy(d, 40);
  return new TransactionInstruction2({ programId: rp, keys: [w2(a.root ?? deriveRelayRoot(rp)[0]), r2(a.registrar, true)], data: d });
}
var u64 = (b, o) => b.readBigUInt64LE(o);
var pk = (b, o) => new PublicKey2(b.subarray(o, o + 32));
function parseRelayCfg(b) {
  if (b.length !== RELAY_CFG_SIZE || b.readUInt32LE(0) !== 1498174022) throw new Error("not a RelayCfg");
  return {
    version: b[4],
    sourceType: b[5],
    mode: b[6],
    halt: b[7],
    percolator: pk(b, 8),
    feed: pk(b, 40),
    sourceAccount: pk(b, 72),
    sourceOwner: pk(b, 104),
    sourceFeedId: b.subarray(136, 168),
    guardian: pk(b, 168),
    maxSourceAge: u64(b, 200),
    maxConfBps: u64(b, 208),
    lastPushSlot: u64(b, 216),
    pushCount: u64(b, 224),
    market: pk(b, 232),
    marketId: u64(b, 264),
    pdaBump: b[272],
    ewmaAlphaBps: u64(b, 280),
    ewmaMaxDevBps: u64(b, 288),
    ewmaPrice: u64(b, 296),
    multBps: u64(b, 304),
    minFundDt: u64(b, 312),
    crankCount: u64(b, 320),
    /** running total, K units (1/10,000 price unit) */
    cumFundK: u64(b, 328),
    /** mode 1: the carry numerator over `FUND_CARRY_DEN` (fix round 2) and its direction (`carrySign`). */
    fundCarry: u64(b, 336),
    carrySign: b[344],
    /** v2: the source's relay-root entry */
    rootIdx: b[346],
    /** fix round 7: low 32 bits of (slot + 1) of the slot whose crank last blended the EWMA (0 = none) */
    ewmaTag: b.readUInt32LE(348)
  };
}

// e2e/litesvm/relayworld.ts
var ADAPTER_SIZE = Number(process.env.ADAPTER_SIZE ?? 472);
var RelayWorld = class extends World {
  pushProg = Keypair2.generate().publicKey;
  pythOwner = Keypair2.generate().publicKey;
  registrar = Keypair2.generate();
  guardian = Keypair2.generate();
  stranger = Keypair2.generate();
  root = deriveRelayRoot(this.relay)[0];
  sources = [];
  constructor(o = {}) {
    super();
    for (const k of [this.registrar, this.guardian, this.stranger]) this.lamports(k.publicKey, 1e10);
    if (o.root !== false) this.must(this.rootIx(), [this.admin]);
  }
  rootIx(authority = this.admin.publicKey, registrar = this.registrar.publicKey) {
    return initRoot(this.relay, { authority, registrar, pythPushProg: this.pushProg, ownerPyth: this.pythOwner });
  }
  registerIx(s2, by = this.registrar.publicKey) {
    return registerSource(this.relay, { registrar: by, source: s2.key, sourceType: SOURCE_PYTH_V2, shard: s2.shard, bump: s2.bump });
  }
  unregistered(tag, price = 100000000n, shard = 0) {
    const feedId = Buffer.alloc(32, tag), [key2, bump] = derivePushFeed(this.pushProg, shard, feedId), s2 = { key: key2, feedId, shard, bump, idx: -1 };
    this.post(s2, price);
    return s2;
  }
  source(tag, price = 100000000n, shard = 0) {
    const s2 = this.unregistered(tag, price, shard);
    this.must(this.registerIx(s2), [this.registrar]);
    s2.idx = this.sources.length;
    this.sources.push(s2);
    return s2;
  }
  /** the publisher writes a price now */
  post(s2, price, o = {}) {
    this.set(s2.key, pythBytes({ feedId: o.feedId ?? s2.feedId, price, conf: o.conf ?? price * 4n / 10000n, ts: o.ts ?? this.ts, slot: o.slot ?? this.slot, expo: o.expo, full: o.full }), o.owner ?? this.pythOwner, 5e6);
  }
  params(s2, o = {}) {
    return { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 200n, feedId: s2.feedId, multBps: 10000n, minFundDt: 1n, rootIdx: s2.idx, ...o };
  }
  relayIx(cfg, slot4, s2, o = {}) {
    return initRelay(this.relay, { cfg, percolator: this.core, source: s2.key, guardian: this.guardian.publicKey, feedOrMarket: slot4, params: this.params(s2, { pdaBump: deriveRelayPda(this.relay, cfg)[1], ...o }) });
  }
  /** a market whose prices come from a mode 1 relay on `s`; no price yet */
  relayMarket(s2, terms = {}, o = {}) {
    const c = this.fresh(this.relay, RELAY_CFG_SIZE), [pda] = deriveRelayPda(this.relay, c.publicKey), market = this.market(pda, terms);
    this.must(this.relayIx(c.publicKey, market, s2, o), [c]);
    return { cfg: c.publicKey, pda, market, src: s2 };
  }
  crankIx(x) {
    return crank(this.relay, { cfg: x.cfg, market: x.market, source: x.src.key, relayPda: x.pda, percolator: this.core });
  }
  /** the publisher posts, and anybody cranks */
  crankAt(x, price) {
    this.post(x.src, price);
    return this.must(this.crankIx(x));
  }
  cfg(x) {
    return parseRelayCfg(this.data(x.cfg));
  }
  haltIx(cfg, halt, by = this.guardian.publicKey) {
    return setHalt(this.relay, { cfg, guardian: by, halt });
  }
  /** a mode 0 relay: this program publishes a Custom FEED */
  feedRelay(s2, o = {}) {
    const c = this.fresh(this.relay, RELAY_CFG_SIZE), f = this.fresh(this.relay, FEED_SIZE);
    this.must(this.relayIx(c.publicKey, f.publicKey, s2, { mode: 0, ...o }), [c, f]);
    return { cfg: c.publicKey, feed: f.publicKey, src: s2 };
  }
  pushIx(x) {
    return push(this.relay, { cfg: x.cfg, feed: x.feed, source: x.src.key });
  }
  // ---- Toly's OracleAdapter ----
  oracleAuth(adapterCfg) {
    return PublicKey3.findProgramAddressSync([Buffer.from("orac"), adapterCfg.toBuffer()], this.adapter)[0];
  }
  adapterInitIx(cfg, market, base, o = {}) {
    const d = Buffer.alloc(109);
    d[1] = o.quote ? 1 : 0;
    d[2] = base.type;
    d[3] = o.quote?.type ?? 0;
    le(o.maxAge ?? 60n).copy(d, 4);
    le(o.maxConf ?? 200n).copy(d, 12);
    le(o.fundingBps ?? 0n).copy(d, 20);
    base.feedId?.copy(d, 28);
    o.quote?.feedId?.copy(d, 60);
    d[92] = o.hybrid ? 1 : 0;
    le(o.alpha ?? 0n).copy(d, 93);
    le(o.maxDev ?? 0n).copy(d, 101);
    return new TransactionInstruction3({ programId: this.adapter, data: d, keys: [w(cfg, true), r(this.oracleAuth(cfg)), r(this.core), r(market), r(base.key), ...o.quote ? [r(o.quote.key)] : []] });
  }
  recordIx(cfg, feed, type, quote = false) {
    return new TransactionInstruction3({ programId: this.adapter, data: Buffer.from([2, type + (quote ? 4 : 0)]), keys: [w(cfg), r(feed)] });
  }
  adapterCrankIx(cfg, market) {
    return new TransactionInstruction3({ programId: this.adapter, data: Buffer.from([1]), keys: [r(cfg), w(market), r(this.oracleAuth(cfg)), r(this.core)] });
  }
  createIx(k, owner, size, from = this.payer.publicKey) {
    return SystemProgram3.createAccount({ fromPubkey: from, newAccountPubkey: k, lamports: (size + 128) * 6960, space: size, programId: owner });
  }
};

// client/launcher.ts
import { PublicKey as PublicKey4, TransactionInstruction as TransactionInstruction4 } from "@solana/web3.js";
var i64 = (b, o) => new DataView(b.buffer, b.byteOffset, b.byteLength).getBigInt64(o, true);
var w3 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r3 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var LAUNCHER_CFG_SIZE = 544;
var FEED_REGISTRY_SIZE = 11328;
var FEED_TYPE = { pyth: 1, chainlink: 2, switchboard: 3 };
var MARKET_RECORD_SIZE = 272;
var MARKET_SIZE2 = 424;
var PYTH_PUSH_PROGRAM = new PublicKey4("pythWSnswVUd12oZpeFP8e9CVaEqJg25g1Vtc2biRsT");
var PYTH_RECEIVER = new PublicKey4("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
var CANON_MARK = { minStaleness: 300n, maxStaleness: 1500n, minMoveBps: 2n, maxMoveBps: 100n, maxFund8hBps: 100n, maxFundStepBps: 5n };
var BPF_UPGRADEABLE_LOADER = new PublicKey4("BPFLoaderUpgradeab1e11111111111111111111111");
var SPLIT_SEED = Buffer.from("lspl");
var CANON_LIVE = {
  maxMarkAge: 150n,
  maxMark: 500000000000n,
  /** v10 r8: Launcher.lean CANON_MAX_MARK_DEV_BPS (bps of the source price) */
  maxMarkDevBps: 200n
};
var MAX_PRICE = 1000000000000n;
function deriveSplitPda(launcher, record) {
  return PublicKey4.findProgramAddressSync([SPLIT_SEED, record.toBuffer()], launcher);
}
function deriveProgramData(lp) {
  return PublicKey4.findProgramAddressSync([lp.toBuffer()], BPF_UPGRADEABLE_LOADER)[0];
}
function deriveBufferPool(insuranceModule, market, cooldown, delay) {
  const n2 = Buffer.alloc(16);
  n2.writeBigUInt64LE(cooldown, 0);
  n2.writeBigUInt64LE(delay, 8);
  return PublicKey4.findProgramAddressSync([Buffer.from("bufp"), market.toBuffer(), n2.subarray(0, 8), n2.subarray(8, 16)], insuranceModule);
}
function initLauncher(lp, a) {
  const d = Buffer.alloc(240);
  [a.protocolBps, a.bufferBps, a.minTradeFeeBps, a.bufCooldown, a.bufDelay].forEach((v, i) => d.writeBigUInt64LE(v, 8 + 8 * i));
  if (a.feedOwners.length > 3) throw new Error("initLauncher: feedOwners length above 3");
  a.feedOwners.forEach((k, i) => k.toBuffer().copy(d, 48 + 32 * i));
  a.gateCfg?.toBuffer().copy(d, 144);
  a.feedRelay?.toBuffer().copy(d, 176);
  a.pythPushProg?.toBuffer().copy(d, 208);
  return new TransactionInstruction4({
    programId: lp,
    keys: [
      w3(a.cfg, true),
      r3(a.percolator),
      r3(a.dex),
      r3(a.protocolOwner),
      r3(a.insuranceModule),
      r3(a.oracleAdapter),
      r3(lp),
      r3(deriveProgramData(lp)),
      r3(a.authority, true),
      w3(a.registry, true)
    ],
    data: d
  });
}
function launchMarket(lp, a) {
  const p2 = a.params, d = Buffer.alloc(176);
  d.writeUInt8(1, 0);
  d.writeUInt8(a.bump, 1);
  d.writeUInt8(a.bufBump, 2);
  d.writeUInt8(a.oracleClass ?? 0, 3);
  d.writeUInt8(a.oracleBump, 4);
  a.oracleCfg.toBuffer().copy(d, 144);
  [p2.imBps, p2.mmBps, p2.liqFeeBps, p2.tradeFeeBps, p2.maxMoveBps, p2.maxOi, p2.maxStaleness, p2.minMm, p2.fundingCfg ?? 0n].forEach((v, i) => d.writeBigUInt64LE(v, 8 + 8 * i));
  (p2.insuranceAuth ?? PublicKey4.default).toBuffer().copy(d, 80);
  (p2.bufferAuth ?? PublicKey4.default).toBuffer().copy(d, 112);
  return new TransactionInstruction4({
    programId: lp,
    keys: [
      w3(a.cfg),
      w3(a.record, true),
      r3(a.creator, true),
      r3(a.percolator),
      w3(a.dex),
      w3(a.market, true),
      r3(a.mint),
      r3(a.oracleAuth),
      r3(a.splitPda),
      ...a.gate ? [r3(a.gate.gateProg), r3(a.gate.gateCfg), w3(a.gate.permit)] : []
    ],
    data: d
  });
}
function distribute(lp, a) {
  return new TransactionInstruction4({
    programId: lp,
    keys: [
      r3(a.cfg),
      w3(a.record),
      r3(a.percolator),
      r3(a.dex),
      w3(a.market),
      r3(a.splitPda),
      r3(a.mint),
      w3(a.dexVault),
      w3(a.protocolTok),
      w3(a.creatorTok),
      r3(a.tokenProgram),
      w3(a.bufTok)
    ],
    data: Buffer.from([2])
  });
}
function activate(lp, a) {
  if (a.legs.length < 1 || a.legs.length > 2) throw new Error("activate: 1 or 2 legs");
  return new TransactionInstruction4({
    programId: lp,
    keys: [r3(a.cfg), w3(a.record), r3(a.market), r3(a.adapterCfg), r3(a.bufPool), r3(a.registry), ...a.legs.map((l) => r3(l.feed))],
    data: Buffer.from([3, a.legs[0].idx, a.legs[1]?.idx ?? 0])
  });
}
function registerFeed(lp, a) {
  const d = Buffer.alloc(5);
  d.writeUInt8(5, 0);
  d.writeUInt8(a.feedType, 1);
  d.writeUInt16LE(a.shard ?? 0, 2);
  d.writeUInt8(a.bump ?? 0, 4);
  return new TransactionInstruction4({ programId: lp, keys: [r3(a.cfg), w3(a.registry), r3(a.protocolOwner, true), r3(a.feed)], data: d });
}
function unverify(lp, a) {
  return new TransactionInstruction4({
    programId: lp,
    keys: [r3(a.cfg), w3(a.record), r3(a.oracleCfg), r3(a.registry), ...a.legs.map((l) => r3(l.feed))],
    data: Buffer.from([7, a.legs[0].idx, a.legs[1]?.idx ?? 0])
  });
}
function unverifyMark(lp, a) {
  return new TransactionInstruction4({ programId: lp, keys: [r3(a.cfg), w3(a.record), r3(a.market)], data: Buffer.from([9]) });
}
function unverifyMarkDeviation(lp, a) {
  return new TransactionInstruction4({ programId: lp, keys: [r3(a.cfg), w3(a.record), r3(a.market), r3(a.oracleCfg), ...a.feeds.map((f) => r3(f))], data: Buffer.from([9]) });
}
function markBandOk(mark, spot) {
  if (mark > MAX_PRICE || spot > MAX_PRICE) return false;
  const d = mark >= spot ? mark - spot : spot - mark;
  return d * 10000n <= CANON_LIVE.maxMarkDevBps * spot;
}
var DISC_PYTH_V2 = 0xcdf47e9d6323f122n;
function pythLegE6(f, pin, maxAge, maxConfBps, curTs, curSlot) {
  if (!f.key.equals(pin.key)) return `leg ${f.key.toBase58()} is not the pinned feed ${pin.key.toBase58()}`;
  if (!f.owner.equals(pin.owner)) return `leg ${f.key.toBase58()} owner ${f.owner.toBase58()} is not the pinned owner`;
  const b = f.data;
  if (b.length < 133 || b.readBigUInt64LE(0) !== DISC_PYTH_V2 || b[40] !== 1) return `leg ${f.key.toBase58()} fails the Full PriceUpdateV2 read (data under 133 bytes, discriminator, or verification level not Full)`;
  if (pin.feedId && !b.subarray(41, 73).equals(pin.feedId)) return `leg ${f.key.toBase58()} has another feed id`;
  const price = i64(b, 73), conf = b.readBigUInt64LE(81), expo = b.readInt32LE(89), pub = i64(b, 93), posted = b.readBigUInt64LE(125);
  if (price <= 0n) return `leg ${f.key.toBase58()} price <= 0`;
  const fresh = pub >= 0n && curTs >= 0n && (curTs >= pub && curTs - pub <= maxAge || pub > curTs && pub - curTs <= 30n) && posted <= curSlot;
  if (!fresh) return `leg ${f.key.toBase58()} fails the freshness clause (publishTime ${pub}, now ${curTs}, max age ${maxAge} s, postedSlot ${posted}, slot ${curSlot})`;
  let pE6, cE6;
  if (expo < 0) {
    const n2 = -expo;
    if (n2 > 18) return "bad exponent";
    if (n2 >= 6) {
      const d = 10n ** BigInt(n2 - 6);
      pE6 = BigInt.asUintN(64, price) / d;
      cE6 = conf / d + (conf % d !== 0n ? 1n : 0n);
    } else {
      const m = 10n ** BigInt(6 - n2);
      pE6 = price * m;
      cE6 = conf * m;
    }
  } else {
    if (expo > 6) return "bad exponent";
    const m = 10n ** BigInt(expo + 6);
    pE6 = price * m;
    cE6 = conf * m;
  }
  if (pE6 <= 0n || pE6 > MAX_PRICE) return `leg ${f.key.toBase58()} price ${pE6} outside (0, MAX_PRICE]`;
  if (cE6 > pE6 * maxConfBps / 10000n) return `leg ${f.key.toBase58()} confidence ${cE6} wider than ${maxConfBps} bps of ${pE6}`;
  return pE6;
}
function oracleSpotChecked(oracleClass, cfgData, feeds, curTs, curSlot) {
  if (oracleClass === 1) {
    if (cfgData.length < 216 || cfgData[5] !== FEED_TYPE.pyth) return "relay cfg is under 216 bytes or its source type is not Pyth";
    if (cfgData[7] !== 0) return "relay halt byte is nonzero (FeedRelay CfgOff.halt @7)";
    if (!feeds[0]) return "relay source account not supplied";
    return pythLegE6(feeds[0], { key: pk2(cfgData, 72), owner: pk2(cfgData, 104), feedId: Buffer.from(cfgData.subarray(136, 168)) }, u642(cfgData, 200), u642(cfgData, 208), curTs, curSlot);
  }
  if (cfgData.length < 432) return "adapter cfg is under 432 bytes";
  const flags = cfgData[7], maxAge = u642(cfgData, 104), maxConf = u642(cfgData, 112);
  if (cfgData[5] !== FEED_TYPE.pyth) return "adapter base leg is not Pyth";
  if (!feeds[0]) return "adapter base feed account not supplied";
  const base = pythLegE6(feeds[0], { key: pk2(cfgData, 72), owner: pk2(cfgData, 128), feedId: flags & 2 ? Buffer.from(cfgData.subarray(160, 192)) : null }, maxAge, maxConf, curTs, curSlot);
  if (typeof base === "string" || (flags & 1) === 0) return base;
  if (cfgData[6] !== FEED_TYPE.pyth) return "adapter quote leg is not Pyth";
  if (!feeds[1]) return "adapter quote feed account not supplied";
  const q = pythLegE6(feeds[1], { key: pk2(cfgData, 192), owner: pk2(cfgData, 224), feedId: flags & 4 ? Buffer.from(cfgData.subarray(256, 288)) : null }, maxAge, maxConf, curTs, curSlot);
  if (typeof q === "string") return q;
  const r8 = base * 1000000n / q;
  return r8 > 0n && r8 <= MAX_PRICE ? r8 : `ratio ${r8} outside (0, MAX_PRICE]`;
}
function markHeadroomOk(mark, maxMoveBps) {
  return mark * (maxMoveBps >> 1n) / 10000n >= 2n;
}
function markAgeLimit(oracleClass, maxStaleness) {
  return oracleClass === 1 ? maxStaleness - (maxStaleness >> 4n) : CANON_LIVE.maxMarkAge;
}
function markLive(status, mark, maxMoveBps, curSlot, lastOracleSlot, oracleClass = 0, maxStaleness = 0n) {
  const age = curSlot >= lastOracleSlot ? curSlot - lastOracleSlot : 0n, lim = markAgeLimit(oracleClass, maxStaleness);
  if (status !== 0) return `Core market status ${status} is not ACTIVE`;
  if (age > lim) return `mark age ${age} slots exceeds the markAgeLimit ${lim}`;
  if (mark > CANON_LIVE.maxMark) return `mark ${mark} above CANON_LIVE.maxMark ${CANON_LIVE.maxMark}`;
  if (maxMoveBps > CANON_MARK.maxMoveBps) return `maxMoveBps ${maxMoveBps} above canonical`;
  if (!markHeadroomOk(mark, maxMoveBps)) return "clamp-resolution headroom: Core's halved step is below 2";
  return null;
}
function parseFeedRegistry(b) {
  if (b.length !== FEED_REGISTRY_SIZE || b.readUInt32LE(0) !== 1380338768) throw new Error("not a FeedRegistry");
  const count = Number(b.readBigUInt64LE(8)), entries = [];
  for (let i = 0; i < count; i++) {
    const o = 64 + 176 * i;
    entries.push({
      idx: i,
      feed: pk2(b, o),
      owner: pk2(b, o + 32),
      feedId: Buffer.from(b.subarray(o + 64, o + 96)),
      ctl1: pk2(b, o + 96),
      ctl2: Buffer.from(b.subarray(o + 128, o + 160)),
      feedType: b[o + 160],
      status: b[o + 161],
      shard: b.readUInt16LE(o + 162),
      regSlot: b.readBigUInt64LE(o + 168)
    });
  }
  return { version: b[4], count, cfg: pk2(b, 16), entries };
}
var u642 = (b, o) => b.readBigUInt64LE(o);
var pk2 = (b, o) => new PublicKey4(b.subarray(o, o + 32));
function parseLauncherCfg(b) {
  if (b.length !== LAUNCHER_CFG_SIZE || b.readUInt32LE(0) !== 1178815568) throw new Error("not a LauncherCfg");
  return {
    version: b[4],
    feedRegistry: pk2(b, 472),
    pythPushProg: pk2(b, 504),
    percolator: pk2(b, 8),
    dex: pk2(b, 40),
    quoteMint: pk2(b, 72),
    protocolOwner: pk2(b, 104),
    insuranceModule: pk2(b, 136),
    oracleAdapter: pk2(b, 168),
    protocolBps: u642(b, 200),
    bufferBps: u642(b, 208),
    minTradeFeeBps: u642(b, 216),
    bufCooldown: u642(b, 224),
    bufDelay: u642(b, 232),
    marketCount: u642(b, 240),
    feedOwners: [pk2(b, 248), pk2(b, 280), pk2(b, 312)],
    betaGate: pk2(b, 344),
    feedRelay: pk2(b, 376)
  };
}
function parseMarketRecord(b) {
  if (b.length !== MARKET_RECORD_SIZE || b.readUInt32LE(0) !== 1380797520) throw new Error("not a MarketRecord");
  return {
    splitBump: b[4],
    verified: b[5],
    oracleClass: b[6],
    oracleBump: b[7],
    cfg: pk2(b, 8),
    market: pk2(b, 40),
    creator: pk2(b, 72),
    marketId: u642(b, 104),
    protocolBps: u642(b, 112),
    cumProtocol: u642(b, 120),
    cumCreator: u642(b, 128),
    distributions: u642(b, 136),
    launchSlot: u642(b, 144),
    tradeFeeBps: u642(b, 152),
    bufferBps: u642(b, 160),
    cumBuffer: u642(b, 168),
    adapterCfg: pk2(b, 176)
  };
}
function isOurMarket(a) {
  const no = (why2, launchedByUs = false, verified2 = false) => ({ ours: false, launchedByUs, verified: verified2, listable: false, why: why2 });
  if (!a.recordOwner.equals(a.launcherId)) return no("record not owned by our launcher program");
  if (a.recordData.length !== MARKET_RECORD_SIZE) return no("not a MarketRecord");
  let rec;
  try {
    rec = parseMarketRecord(a.recordData);
  } catch {
    return no("not a MarketRecord");
  }
  if (!a.canonicalCfgs.some((c) => c.equals(rec.cfg))) return no("cfg is not a canonical launcher cfg");
  if (!rec.market.equals(a.market)) return no("record is for another market");
  const verified = rec.verified === 1 || rec.verified === 2;
  if (!verified) return no("record.verified is not 1 or 2", true, false);
  if (!a.registryData || !a.oracleCfgData) return no("registry or oracle cfg not supplied: leg liveness not checked", true, true);
  let reg;
  try {
    reg = parseFeedRegistry(a.registryData);
  } catch {
    return no("not a FeedRegistry", true, true);
  }
  if (!reg.cfg.equals(rec.cfg)) return no("registry belongs to another cfg", true, true);
  const o = a.oracleCfgData, legs = [];
  if (rec.oracleClass === 1) legs.push(pk2(o, 72));
  else {
    legs.push(pk2(o, 72));
    if ((o[7] & 1) !== 0) legs.push(pk2(o, 192));
  }
  for (const leg of legs) {
    const e = reg.entries.find((x) => x.feed.equals(leg));
    if (!e || e.status !== 1 || e.feedType !== FEED_TYPE.pyth) return no(`leg ${leg.toBase58()} is not a live Pyth entry of the registry`, true, true);
  }
  if (!a.marketData) return no("market data not supplied: mark state not checked", true, true);
  const m = a.marketData;
  if (m.length < MKT2.size || m.readUInt32LE(0) !== MKT_MAGIC) return no(`market data is shorter than ${MKT2.size} bytes or lacks the MKTP magic`, true, true);
  const idWhy = marketIdentity(rec, m, a.marketOwner, a.cfgData);
  if (idWhy) return no(idWhy, true, true);
  if (a.curSlot === void 0) return no("current slot not supplied: mark age not checked", true, true);
  const why = markLive(m[4], u642(m, MKT2.markPrice), u642(m, MKT2.maxMoveBps), a.curSlot, u642(m, MKT2.lastOracleSlot), rec.oracleClass, u642(m, MKT2.maxStaleness));
  if (why) return no(why, true, true);
  if (!a.feedAccounts || a.curTs === void 0) return no("live feed accounts (key, owner, data) or curTs not supplied: distance to the source not checked", true, true);
  const spot = oracleSpotChecked(rec.oracleClass, a.oracleCfgData, a.feedAccounts, a.curTs, a.curSlot);
  if (typeof spot === "string") return no(`oracle price not obtained (${spot}): distance to the source not checked`, true, true);
  const mark = u642(m, MKT2.markPrice);
  if (!markBandOk(mark, spot)) return no(`mark ${mark} and source price ${spot} fail markBandOk`, true, true);
  return { ours: true, launchedByUs: true, verified: true, listable: true };
}
var MKT2 = { size: MARKET_SIZE2, maxMoveBps: 240, maxStaleness: 264, markPrice: 280, lastOracleSlot: 288 };
function marketIdentity(rec, m, marketOwner, cfgData) {
  if (!marketOwner || !cfgData) return "identity not checked: market owner or launcher cfg not supplied";
  let cfg;
  try {
    cfg = parseLauncherCfg(cfgData);
  } catch {
    return "identity not checked: the supplied launcher cfg does not parse";
  }
  if (!marketOwner.equals(cfg.percolator)) return "identity mismatch: the market account owner differs from cfg.percolator";
  if (m.length !== MKT2.size || m.readUInt32LE(0) !== MKT_MAGIC) return "identity mismatch: the market account size or magic differs from a Core market";
  if (!pk2(m, 16).equals(cfg.dex)) return "identity mismatch: the market is on another dex";
  if (u642(m, 8) !== rec.marketId) return `identity mismatch: the market marketId ${u642(m, 8)} differs from the recorded ${rec.marketId}`;
  const relay = rec.oracleClass === 1;
  const prog = relay ? cfg.feedRelay : cfg.oracleAdapter;
  let want = null;
  try {
    want = PublicKey4.createProgramAddressSync([Buffer.from(relay ? "frly" : "orac"), rec.adapterCfg.toBuffer(), Buffer.from([rec.oracleBump])], prog);
  } catch {
    want = null;
  }
  if (!want || !pk2(m, 48).equals(want)) return `identity mismatch: the market oracleAuth is not PDA[tag, record.adapterCfg, oracleBump ${rec.oracleBump}] of the class program, or that PDA does not exist`;
  return null;
}
var MKT_MAGIC = 1347701581;

// e2e/litesvm/launcherworld.ts
var TERMS = { imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 100n, maxMoveBps: 50n, maxOi: 10000000000n, maxStaleness: 600n, minMm: 1000n, fundingCfg: 0n };
var LauncherWorld = class extends RelayWorld {
  owner_ = Keypair3.generate();
  lcfg = Keypair3.generate();
  registry = Keypair3.generate();
  regIdx = /* @__PURE__ */ new Map();
  bps = { protocol: 3000n, buffer: 2000n };
  pool = { cooldown: 100n, delay: 50n };
  constructor(o = {}) {
    super();
    this.lamports(this.owner_.publicKey, 1e10);
    if (o.init === false) return;
    this.set(this.lcfg.publicKey, Buffer.alloc(LAUNCHER_CFG_SIZE), this.launcher);
    this.set(this.registry.publicKey, Buffer.alloc(FEED_REGISTRY_SIZE), this.launcher);
    this.must(this.initIx(o.gateCfg ? { gateCfg: o.gateCfg } : {}), [this.lcfg, this.registry, this.admin]);
  }
  initIx(o = {}, cfg = this.lcfg.publicKey, registry = this.registry.publicKey) {
    return initLauncher(this.launcher, {
      cfg,
      registry,
      percolator: this.core,
      dex: this.dex,
      protocolOwner: this.owner_.publicKey,
      insuranceModule: this.insurance,
      oracleAdapter: this.adapter,
      protocolBps: this.bps.protocol,
      bufferBps: this.bps.buffer,
      minTradeFeeBps: 10n,
      bufCooldown: this.pool.cooldown,
      bufDelay: this.pool.delay,
      feedOwners: [this.pythOwner],
      authority: this.admin.publicKey,
      feedRelay: this.relay,
      pythPushProg: this.pushProg,
      ...o
    });
  }
  /** a Pyth push feed that both the relay root and the launcher registry know */
  feed(tag, price = 100000000n) {
    const s2 = this.source(tag, price);
    this.register(s2);
    return s2;
  }
  registerFeedIx(s2, by = this.owner_.publicKey, type = 1) {
    return registerFeed(this.launcher, { cfg: this.lcfg.publicKey, registry: this.registry.publicKey, protocolOwner: by, feed: s2.key, feedType: type, shard: s2.shard, bump: s2.bump });
  }
  register(s2) {
    this.must(this.registerFeedIx(s2), [this.owner_]);
    this.regIdx.set(s2.key.toBase58(), this.regIdx.size);
  }
  idx(s2) {
    return this.regIdx.get(s2.key.toBase58());
  }
  plan(src, cls, terms = {}, quote, creator = Keypair3.generate()) {
    const market = Keypair3.generate(), record = Keypair3.generate(), oracleCfg = Keypair3.generate();
    this.lamports(creator.publicKey, 1e10);
    return {
      market,
      record,
      oracleCfg,
      creator,
      cls,
      split: deriveSplitPda(this.launcher, record.publicKey)[0],
      pool: deriveBufferPool(this.insurance, market.publicKey, this.pool.cooldown, this.pool.delay)[0],
      auth: cls === 1 ? deriveRelayPda(this.relay, oracleCfg.publicKey)[0] : this.oracleAuth(oracleCfg.publicKey),
      src,
      idx: this.idx(src),
      quote: quote && { src: quote, idx: this.idx(quote) },
      terms: { ...TERMS, ...terms }
    };
  }
  /** the LaunchMarket instruction of a plan; `o` overrides single arguments */
  launchIx(l, o = {}) {
    const { terms, ...rest } = o;
    return launchMarket(this.launcher, {
      cfg: this.lcfg.publicKey,
      record: l.record.publicKey,
      creator: l.creator.publicKey,
      percolator: this.core,
      dex: this.dex,
      market: l.market.publicKey,
      mint: this.mint,
      oracleAuth: l.auth,
      splitPda: l.split,
      bump: deriveSplitPda(this.launcher, l.record.publicKey)[1],
      bufBump: deriveBufferPool(this.insurance, l.market.publicKey, this.pool.cooldown, this.pool.delay)[1],
      params: { ...l.terms, bufferAuth: l.pool, ...terms },
      oracleCfg: l.oracleCfg.publicKey,
      oracleBump: l.cls === 1 ? deriveRelayPda(this.relay, l.oracleCfg.publicKey)[1] : PublicKey5.findProgramAddressSync([Buffer.from("orac"), l.oracleCfg.publicKey.toBuffer()], this.adapter)[1],
      oracleClass: l.cls,
      ...rest
    });
  }
  /** the accounts of a launch, as its transaction makes them */
  accountIxs(l) {
    return [this.createIx(l.market.publicKey, this.core, MARKET_SIZE, l.creator.publicKey), this.createIx(l.record.publicKey, this.launcher, MARKET_RECORD_SIZE, l.creator.publicKey)];
  }
  /** ready for LaunchMarket without a transaction */
  prepare(l) {
    this.set(l.market.publicKey, Buffer.alloc(MARKET_SIZE), this.core, 3841920);
    this.set(l.record.publicKey, Buffer.alloc(MARKET_RECORD_SIZE), this.launcher);
    return l;
  }
  signers(l) {
    return [l.market, l.record, l.creator];
  }
  poolIx(l) {
    const d = Buffer.concat([Buffer.from([7]), le(this.pool.cooldown), le(this.pool.delay)]);
    return new TransactionInstruction5({ programId: this.insurance, data: d, keys: [w(l.pool), w(this.payer.publicKey, true), r(l.market.publicKey), r(this.dex), r(this.mint), r(this.core), r(SystemProgram4.programId)] });
  }
  relayOf(l) {
    return { cfg: l.oracleCfg.publicKey, pda: l.auth, market: l.market.publicKey, src: l.src };
  }
  oracleIx(l, o = {}) {
    return l.cls === 1 ? withKey(this.relayIx(l.oracleCfg.publicKey, l.market.publicKey, l.src, o), 3, o.guardian ?? this.owner_.publicKey) : this.adapterInitIx(l.oracleCfg.publicKey, l.market.publicKey, { key: l.src.key, type: 1, feedId: l.src.feedId }, { quote: l.quote && { key: l.quote.src.key, type: 1, feedId: l.quote.src.feedId }, ...o });
  }
  /** steps 1 and 2: the market, its oracle, its buffer pool */
  launch(src, cls, terms = {}, o = {}, quote) {
    const l = this.plan(src, cls, terms, quote);
    this.must([...this.accountIxs(l), this.launchIx(l)], this.signers(l));
    this.markets.push(l.market.publicKey);
    this.set(l.oracleCfg.publicKey, Buffer.alloc(cls === 1 ? RELAY_CFG_SIZE : ADAPTER_SIZE), cls === 1 ? this.relay : this.adapter);
    this.must([this.oracleIx(l, o), this.poolIx(l)], [l.oracleCfg]);
    return l;
  }
  priceIxs(l) {
    return l.cls === 1 ? [this.crankIx(this.relayOf(l))] : [this.recordIx(l.oracleCfg.publicKey, l.src.key, 1), ...l.quote ? [this.recordIx(l.oracleCfg.publicKey, l.quote.src.key, 1, true)] : [], this.adapterCrankIx(l.oracleCfg.publicKey, l.market.publicKey)];
  }
  price(l, p2) {
    this.post(l.src, p2);
    return this.must(this.priceIxs(l));
  }
  feedLegs(l) {
    return [{ feed: l.src.key, idx: l.idx }, ...l.quote ? [{ feed: l.quote.src.key, idx: l.quote.idx }] : []];
  }
  activateIx(l, o = {}) {
    return activate(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, market: l.market.publicKey, adapterCfg: l.oracleCfg.publicKey, bufPool: l.pool, registry: this.registry.publicKey, legs: this.feedLegs(l), ...o });
  }
  /** a launch with a price that is verified */
  live(src, cls, terms = {}, p2 = 100000000n, o = {}) {
    const l = this.launch(src, cls, terms, o);
    this.wait(1);
    this.price(l, p2);
    this.must(this.activateIx(l));
    return l;
  }
  rec(l) {
    return parseMarketRecord(this.data(l.record.publicKey));
  }
  unverifyIx(l) {
    return unverify(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, oracleCfg: l.oracleCfg.publicKey, registry: this.registry.publicKey, legs: this.feedLegs(l) });
  }
  markShortIx(l) {
    return unverifyMark(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, market: l.market.publicKey });
  }
  markIx(l) {
    return unverifyMarkDeviation(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, market: l.market.publicKey, oracleCfg: l.oracleCfg.publicKey, feeds: this.feedLegs(l).map((x) => x.feed) });
  }
  payees(l) {
    return { protocol: this.token(this.owner_.publicKey, 0n), creator: this.token(l.creator.publicKey, 0n), transit: this.token(l.split, 0n) };
  }
  distributeIx(l, t) {
    return distribute(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, percolator: this.core, dex: this.dex, market: l.market.publicKey, splitPda: l.split, mint: this.mint, dexVault: this.vault, protocolTok: t.protocol, creatorTok: t.creator, tokenProgram: TOKEN, bufTok: t.transit });
  }
  /** the client's listing rule on what is on chain now */
  ours(l) {
    const feeds = this.feedLegs(l).map((x) => {
      const a = this.get(x.feed);
      return { key: x.feed, owner: a.owner, data: a.data };
    }), m = this.get(l.market.publicKey);
    return isOurMarket({
      recordOwner: this.get(l.record.publicKey).owner,
      recordData: this.data(l.record.publicKey),
      market: l.market.publicKey,
      launcherId: this.launcher,
      canonicalCfgs: [this.lcfg.publicKey],
      registryData: this.data(this.registry.publicKey),
      oracleCfgData: this.data(l.oracleCfg.publicKey),
      marketData: m?.data,
      marketOwner: m?.owner,
      cfgData: this.data(this.lcfg.publicKey),
      curSlot: this.slot,
      curTs: this.ts,
      feedAccounts: feeds
    });
  }
};

// client/pushfeed.ts
import { PublicKey as PublicKey6, TransactionInstruction as TransactionInstruction6, SystemProgram as SystemProgram5 } from "@solana/web3.js";
var w4 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r4 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var SET_SIZE = 640;
var FEED_SIZE2 = 576;
var KEYS_MAX = 8;
var ROOT_SEED2 = Buffer.from("pfrt");
var BPF_UPGRADEABLE2 = new PublicKey6("BPFLoaderUpgradeab1e11111111111111111111111");
var deriveRoot = (prog) => PublicKey6.findProgramAddressSync([ROOT_SEED2], prog);
var programDataOf2 = (prog) => PublicKey6.findProgramAddressSync([prog.toBuffer()], BPF_UPGRADEABLE2)[0];
var DEFAULT_PARAMS = { k: 2n, maxAgeSlots: 75n, maxAgeSecs: 30n, maxFutureSecs: 10n, bandBps: 50n, confCapBps: 50n };
var u643 = (b, off, v) => b.writeBigUInt64LE(BigInt.asUintN(64, v), off);
function writeParams(b, off, p2) {
  u643(b, off, p2.k);
  u643(b, off + 8, p2.maxAgeSlots);
  u643(b, off + 16, p2.maxAgeSecs);
  u643(b, off + 24, p2.maxFutureSecs);
  u643(b, off + 32, p2.bandBps);
  u643(b, off + 40, p2.confCapBps);
}
function initRoot2(prog, a) {
  const d = Buffer.alloc(152);
  d[0] = 0;
  a.admin.toBuffer().copy(d, 8);
  a.guardian.toBuffer().copy(d, 40);
  a.pauser0.toBuffer().copy(d, 72);
  a.pauser1.toBuffer().copy(d, 104);
  u643(d, 136, a.addDelaySlots);
  const [root] = deriveRoot(prog);
  return new TransactionInstruction6({ programId: prog, data: d, keys: [
    w4(root),
    w4(a.authority, true),
    r4(SystemProgram5.programId),
    r4(prog),
    r4(programDataOf2(prog))
  ] });
}
function initSet(prog, a) {
  const d = Buffer.alloc(8 + 48 + 32 * a.keys.length);
  d[0] = 1;
  d[1] = a.keys.length;
  writeParams(d, 8, a.params);
  a.keys.forEach((k, i) => k.toBuffer().copy(d, 56 + 32 * i));
  return new TransactionInstruction6({ programId: prog, data: d, keys: [w4(a.set), w4(deriveRoot(prog)[0]), r4(a.admin, true)] });
}
function initFeed(prog, a) {
  const d = Buffer.alloc(48);
  d[0] = 2;
  d.writeInt8(a.unitExp, 1);
  a.policyHash.copy(d, 8, 0, 32);
  u643(d, 40, a.capUsd);
  return new TransactionInstruction6({ programId: prog, data: d, keys: [w4(a.feed), r4(a.set), w4(deriveRoot(prog)[0]), r4(a.admin, true)] });
}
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
    u643(d, o, e.price);
    u643(d, o + 8, e.conf);
    u643(d, o + 16, e.pubTime);
    d.writeUInt32LE(e.policyTag >>> 0, o + 24);
  });
  return new TransactionInstruction6({ programId: prog, data: d, keys: [r4(a.pusher, true), r4(a.set), ...a.entries.map((e) => w4(e.feed))] });
}
var pk3 = (b, off) => new PublicKey6(b.subarray(off, off + 32));
function parseFeed(b) {
  const posts = [];
  for (let i = 0; i < KEYS_MAX; i++) {
    const o = 120 + 40 * i;
    posts.push({ price: b.readBigUInt64LE(o), conf: b.readBigUInt64LE(o + 8), pubTime: b.readBigUInt64LE(o + 16), postSlot: b.readBigUInt64LE(o + 24), gen: b.readUInt32LE(o + 32) });
  }
  return {
    magic: b.readUInt32LE(0),
    price: b.readBigUInt64LE(8),
    conf: b.readBigUInt64LE(16),
    publishSlot: b.readBigUInt64LE(24),
    magic2: b.readUInt32LE(32),
    version: b[36],
    paused: b[37] === 1,
    unitExp: b.readInt8(38),
    set: pk3(b, 40),
    policyHash: Buffer.from(b.subarray(72, 104)),
    lastAggSlot: b.readBigUInt64LE(104),
    aggCount: b.readBigUInt64LE(112),
    posts,
    pending: { kind: b[440], proposeSlot: b.readBigUInt64LE(448), effectiveSlot: b.readBigUInt64LE(456), policy: Buffer.from(b.subarray(464, 496)), capUsd: b.readBigUInt64LE(496) },
    /** the price that the mark follows (0 = none yet), the slot its limit counts from, the cap */
    limPrice: b.readBigUInt64LE(512),
    limSlot: b.readBigUInt64LE(520),
    capUsd: b.readBigUInt64LE(528)
  };
}

// client/risk.ts
import { PublicKey as PublicKey7, TransactionInstruction as TransactionInstruction7, SystemProgram as SystemProgram6 } from "@solana/web3.js";
var w5 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r5 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var u644 = (b, o, v) => b.writeBigUInt64LE(v, o);
var RC_CFG_SIZE = 472;
var RC_SEED = Buffer.from("plrc");
var REC_SEED = Buffer.from("plrt");
var CFG_SEED = Buffer.from("plrk");
var MAX_OTHERS = 8;
var U64_MAX = (1n << 64n) - 1n;
var MREC = { size: 272, magic: 1380797520, splitBump: 4, market: 40, creator: 72, splitSeed: Buffer.from("lspl") };
function deriveRiskCfg(program, market, creator) {
  return PublicKey7.findProgramAddressSync([CFG_SEED, market.toBuffer(), creator.toBuffer()], program);
}
function deriveRcPda(program, cfg) {
  return PublicKey7.findProgramAddressSync([RC_SEED, cfg.toBuffer()], program);
}
function deriveTakerRec(program, cfg, takerPortfolio) {
  return PublicKey7.findProgramAddressSync([REC_SEED, cfg.toBuffer(), takerPortfolio.toBuffer()], program);
}
function prepareCfg(program, a) {
  return new TransactionInstruction7({ programId: program, data: Buffer.from([8]), keys: [w5(deriveRiskCfg(program, a.market, a.creator)[0]), r5(a.market), r5(a.creator), r5(SystemProgram6.programId)] });
}
function prepareCfgIxs(program, a) {
  const step = prepareCfg(program, a);
  return [SystemProgram6.transfer({ fromPubkey: a.payer, toPubkey: step.keys[0].pubkey, lamports: a.lamports }), step, step];
}
function initRisk(program, a) {
  const d = Buffer.alloc(232);
  const x = a.dials;
  d.writeUInt8(0, 0);
  d.writeUInt8(a.bump, 1);
  d.writeUInt8(x.venueMode, 2);
  d.writeUInt8(x.attMaxTier, 3);
  u644(d, 8, x.lambdaBps);
  u644(d, 16, x.kinkBps);
  u644(d, 24, x.utilMaxBps);
  u644(d, 32, x.spreadBps);
  u644(d, 40, x.lLaunch);
  u644(d, 48, x.thr[0]);
  u644(d, 56, x.thr[1]);
  u644(d, 64, x.thr[2]);
  u644(d, 72, x.lev[0]);
  u644(d, 80, x.lev[1]);
  u644(d, 88, x.lev[2]);
  u644(d, 96, x.epochSlots);
  u644(d, 104, x.minAgeSlots);
  u644(d, 112, x.reportTtl);
  u644(d, 120, x.nFloorAtoms);
  x.riskAuth.toBuffer().copy(d, 128);
  x.lpAuth.toBuffer().copy(d, 160);
  x.riskKey.toBuffer().copy(d, 192);
  u644(d, 224, x.padBps ?? 0n);
  return new TransactionInstruction7({
    programId: program,
    data: d,
    keys: [
      w5(a.cfg),
      r5(a.payer, true),
      r5(a.percolator),
      r5(a.dex),
      r5(a.market),
      w5(a.lpPortfolio, true),
      r5(a.rcPda),
      ...a.launcherRecord ? [r5(a.launcherRecord)] : []
    ]
  });
}
function otherMarkets(market, marketId, held) {
  const o = held.filter((h) => !h.market.equals(market)).sort((a, b) => a.marketId < b.marketId ? -1 : a.marketId > b.marketId ? 1 : 0);
  if (o.length > MAX_OTHERS) throw new RangeError(`trade: ${o.length} other markets, at most ${MAX_OTHERS}`);
  if (o.some((h, i) => h.marketId === marketId || i > 0 && h.marketId === o[i - 1].marketId)) throw new Error("trade: two markets with one number: read the accounts again");
  return { others: o.map((h) => h.market), pos: o.filter((h) => h.marketId < marketId).length };
}
var NO_LIMIT = "none";
function feedCheck(program, a) {
  return new TransactionInstruction7({ programId: program, data: Buffer.from([9]), keys: [w5(a.cfg), r5(a.market), r5(a.relayCfg), r5(a.feed)] });
}
function limitWord(limitPx, reduceOnly) {
  if (limitPx === NO_LIMIT) return 0n;
  if (limitPx === void 0) {
    if (reduceOnly) return 0n;
    throw new Error("trade: an order that is not reduce-only needs limitPx, the worst price taken (NO_LIMIT to take any price)");
  }
  if (limitPx <= 0n) throw new RangeError(`trade: limitPx must be above 0, got ${limitPx} (NO_LIMIT to take any price)`);
  return limitPx;
}
function trade(program, a) {
  const { others, pos } = otherMarkets(a.market, a.marketId, a.held);
  const flags = a.flags ?? (a.reduceOnly ? 1 : 0);
  const d = Buffer.alloc(24);
  d.writeUInt8(1, 0);
  d.writeUInt8(a.takerBuys ? 1 : 0, 1);
  d.writeUInt8(pos, 2);
  d.writeUInt8(flags, 3);
  u644(d, 8, a.qty);
  u644(d, 16, limitWord(a.limitPx, (flags & 1) !== 0));
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction7({ programId: program, data: d, keys: [
    w5(a.cfg),
    r5(a.percolator),
    r5(a.dex),
    w5(a.market),
    w5(a.lpPortfolio),
    r5(a.rcPda),
    w5(a.takerPortfolio),
    w5(a.takerOwner, true),
    w5(rec),
    r5(SystemProgram6.programId),
    ...others.map((m) => w5(m))
  ] });
}
function initRec(program, a) {
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction7({ programId: program, data: Buffer.from([7]), keys: [r5(a.cfg), w5(a.payer, true), r5(a.takerPortfolio), w5(rec), r5(SystemProgram6.programId)] });
}

// core2/constants.ts
var POS_SCALE = 1000000n;
var K_SCALE = 10000n;
var K_ZERO = 1n << 62n;
var PREM_ZERO2 = 1n << 62n;
var MAX_LEGS = 8;
var MAX_PASSED_MARKETS = 2 * MAX_LEGS;
var U64_MAX2 = (1n << 64n) - 1n;
var STATUS_NAMES = ["Active", "WindDown", "Resolved", "Tombstoned"];
var SIDE_NAMES = ["flat", "long", "short"];
var MAGIC = {
  DEX: 1480934480,
  MARKET: 1347701581,
  PORTFOLIO: 1330398800,
  CLOSED: 1145389380,
  MRET: 1413829197,
  ADAPTER: 1346650447,
  FEED: 1145390406,
  INS_POOL: 1347636809,
  INS_RECEIPT: 1381191241,
  REWARD: 1297565010,
  EPOCH: 1212371013,
  BID: 1380206914
};
var IX = {
  InitDex: 0,
  CreateMarket: 2,
  UpdateOracle: 4,
  InitPortfolio: 5,
  DepositCollateral: 6,
  WithdrawCollateral: 7,
  DepositInsurance: 8,
  WithdrawInsurance: 9,
  RefreshPortfolio: 10,
  Trade: 11,
  Liquidate: 12,
  ClearDeadLeg: 13,
  StartWindDown: 14,
  Takeover: 15,
  ResolveMarket: 16,
  ClaimResolved: 17,
  CloseAccount: 19,
  ClaimReward: 21,
  SetPortfolioMatcher: 22,
  TradeWithMatcher: 23,
  DepositBuffer: 24,
  WithdrawBuffer: 25,
  CloseMarket: 26
};
var MARKET_SIZE3 = 424;
var PORTFOLIO_HEADER_SIZE = 136;
var LEG_SIZE = 96;
var PORTFOLIO_SIZE2 = PORTFOLIO_HEADER_SIZE + MAX_LEGS * LEG_SIZE;
var MktOff = {
  magic: 0,
  status: 4,
  maxFrontBps: 6,
  marketId: 8,
  dex: 16,
  oracleAuth: 48,
  rewardRecipient: 80,
  insuranceAuth: 112,
  bufferAuth: 144,
  rentTo: 176,
  imBps: 208,
  mmBps: 216,
  liqFeeBps: 224,
  tradeFeeBps: 232,
  maxMoveBps: 240,
  maxOi: 248,
  minMm: 256,
  maxStaleness: 264,
  fundingCfg: 272,
  markPrice: 280,
  lastOracleSlot: 288,
  premiumEwma: 296,
  kLong: 304,
  kShort: 312,
  oiLong: 320,
  oiShort: 328,
  rawBasisLong: 336,
  rawBasisShort: 344,
  activeLegs: 352,
  realizedPool: 360,
  insurance: 368,
  totalPosPnl: 376,
  insFronted: 384,
  buffer: 392,
  rewardAccrued: 400,
  resolvedNum: 408,
  resolvedDen: 416
};
var PflOff = {
  magic: 0,
  dex: 8,
  owner: 40,
  matcherCtx: 72,
  capital: 104,
  totalLockedMm: 112,
  totalMm: 120,
  totalIm: 128,
  headerSize: PORTFOLIO_HEADER_SIZE,
  legStride: LEG_SIZE
};
var LegOff = {
  active: 0,
  side: 1,
  marketId: 8,
  market: 16,
  rawBasis: 48,
  entryK: 56,
  posPnl: 64,
  cachedMm: 72,
  cachedIm: 80,
  lockedMm: 88
};

// core2/errors.ts
var LEAN_ERRORS = {
  100: "invalidMagic",
  101: "invalidStatus",
  102: "unauthorized",
  103: "invalidParams",
  104: "oracleClamp",
  105: "oracleNotStale",
  106: "oracleStale",
  107: "insufficientMargin",
  108: "insufficientFunds",
  109: "aliasedAccounts",
  110: "marketMismatch",
  111: "ownerMismatch",
  112: "mintMismatch",
  113: "vaultMismatch",
  114: "oiLimitExceeded",
  116: "positionHealthy",
  118: "nonzeroOi",
  119: "nonzeroState",
  120: "invalidTokenProg",
  121: "invalidSide",
  122: "stalePortfolioLeg",
  123: "invalidInstruction",
  125: "legNotFound",
  126: "oracleSameSlot",
  127: "dexMismatch",
  130: "execPriceClamp",
  200: "propAmmPaused",
  201: "propAmmMarketNotAllowed"
};
var INS_MODULE_ERRORS = {
  500: "progMismatch",
  501: "dexMismatch",
  502: "mktMismatch",
  503: "mintMismatch",
  504: "poolMismatch",
  505: "cooldownActive",
  506: "authMismatch",
  507: "pdaMismatch",
  508: "poolWipedOut",
  509: "sharesNonzero",
  510: "minSharesNotMet",
  511: "withdrawNotRequested",
  512: "withdrawExceedsRequest",
  513: "withdrawTimerActive",
  514: "withdrawAlreadyPending",
  515: "minPayoutNotMet",
  516: "sharesWorthSomething"
};
var REWARD_ERRORS = {
  400: "progMismatch",
  401: "dexMismatch",
  402: "mktMismatch",
  403: "mintMismatch",
  404: "sinkMismatch",
  405: "epochActive",
  407: "recipientBad",
  408: "belowMinBatch",
  409: "epochClosed",
  410: "epochNotEnded",
  411: "epochMismatch",
  413: "vaultMismatch"
};
var ADAPTER_ERRORS = {
  300: "feedStale",
  301: "feedWideConf",
  302: "feedMismatch",
  303: "progMismatch",
  304: "badFeedFormat",
  305: "badFeedId"
};
var ALL = { ...LEAN_ERRORS, ...ADAPTER_ERRORS, ...REWARD_ERRORS, ...INS_MODULE_ERRORS };

// core2/bytes.ts
import { PublicKey as PublicKey8 } from "@solana/web3.js";
var view = (b) => new DataView(b.buffer, b.byteOffset, b.byteLength);
var u8 = (b, o) => view(b).getUint8(o);
var u16 = (b, o) => view(b).getUint16(o, true);
var u32 = (b, o) => view(b).getUint32(o, true);
var u645 = (b, o) => view(b).getBigUint64(o, true);
var pk4 = (b, o) => new PublicKey8(b.slice(o, o + 32));
var isZero = (b, o, n2 = 32) => b.subarray(o, o + n2).every((x) => x === 0);
function expectAccount(b, magic, size, what) {
  if (b.length !== size) throw new Error(`${what}: account has ${b.length} bytes, expected ${size}`);
  if (u32(b, 0) !== magic) throw new Error(`${what}: wrong account marker 0x${u32(b, 0).toString(16)}`);
}
function pack(...fields) {
  const parts = fields.map((f) => {
    if ("u8" in f) {
      if (!Number.isInteger(f.u8) || f.u8 < 0 || f.u8 > 255) throw new RangeError(`not a byte: ${f.u8}`);
      return Uint8Array.of(f.u8);
    }
    if ("u16" in f) {
      const a = new Uint8Array(2);
      view(a).setUint16(0, f.u16, true);
      return a;
    }
    if ("u64" in f) {
      if (typeof f.u64 !== "bigint" || f.u64 < 0n || f.u64 >= 1n << 64n) throw new RangeError(`not a u64: ${String(f.u64)}`);
      const a = new Uint8Array(8);
      view(a).setBigUint64(0, f.u64, true);
      return a;
    }
    if ("key" in f) return f.key ? f.key.toBytes() : new Uint8Array(32);
    if ("bytes" in f) return f.bytes;
    return new Uint8Array(f.zero);
  });
  const out = Buffer.alloc(parts.reduce((n2, p2) => n2 + p2.length, 0));
  let at = 0;
  for (const p2 of parts) {
    out.set(p2, at);
    at += p2.length;
  }
  return out;
}

// core2/accounts.ts
function parseMarket(b) {
  expectAccount(b, MAGIC.MARKET, MARKET_SIZE3, "Market");
  const O = MktOff, status = u8(b, O.status), fundingCfg = u645(b, O.fundingCfg);
  const w8 = (o) => u645(b, o);
  return {
    status,
    statusName: STATUS_NAMES[status] ?? `?${status}`,
    reserved: u8(b, 5),
    maxFrontBps: BigInt(u16(b, O.maxFrontBps)),
    marketId: w8(O.marketId),
    dex: pk4(b, O.dex),
    oracleAuth: pk4(b, O.oracleAuth),
    rewardRecipient: pk4(b, O.rewardRecipient),
    insuranceAuth: isZero(b, O.insuranceAuth) ? null : pk4(b, O.insuranceAuth),
    bufferAuth: isZero(b, O.bufferAuth) ? null : pk4(b, O.bufferAuth),
    rentTo: pk4(b, O.rentTo),
    imBps: w8(O.imBps),
    mmBps: w8(O.mmBps),
    liqFeeBps: w8(O.liqFeeBps),
    tradeFeeBps: w8(O.tradeFeeBps),
    maxMoveBps: w8(O.maxMoveBps),
    maxOi: w8(O.maxOi),
    minMm: w8(O.minMm),
    maxStaleness: w8(O.maxStaleness),
    fundingCfg,
    maxFund8hBps: Number(fundingCfg >> 32n & 0xffffn),
    premiumDecaySlots: fundingCfg >> 48n & 0xffffn,
    markPrice: w8(O.markPrice),
    lastOracleSlot: w8(O.lastOracleSlot),
    premiumEwma: w8(O.premiumEwma),
    kLong: w8(O.kLong),
    kShort: w8(O.kShort),
    oiLong: w8(O.oiLong),
    oiShort: w8(O.oiShort),
    rawBasisLong: w8(O.rawBasisLong),
    rawBasisShort: w8(O.rawBasisShort),
    activeLegs: w8(O.activeLegs),
    realizedPool: w8(O.realizedPool),
    insurance: w8(O.insurance),
    totalPosPnl: w8(O.totalPosPnl),
    insFronted: w8(O.insFronted),
    buffer: w8(O.buffer),
    rewardAccrued: w8(O.rewardAccrued),
    resolvedNum: w8(O.resolvedNum),
    resolvedDen: w8(O.resolvedDen)
  };
}
function parseLeg(b, index) {
  const at = PORTFOLIO_HEADER_SIZE + index * LEG_SIZE, side = u8(b, at + LegOff.side);
  return {
    index,
    side,
    sideName: SIDE_NAMES[side] ?? "flat",
    marketId: u645(b, at + LegOff.marketId),
    market: pk4(b, at + LegOff.market),
    rawBasis: u645(b, at + LegOff.rawBasis),
    entryK: u645(b, at + LegOff.entryK),
    posPnl: u645(b, at + LegOff.posPnl),
    cachedMm: u645(b, at + LegOff.cachedMm),
    cachedIm: u645(b, at + LegOff.cachedIm),
    lockedMm: u645(b, at + LegOff.lockedMm)
  };
}
function parsePortfolio(b) {
  expectAccount(b, MAGIC.PORTFOLIO, PORTFOLIO_SIZE2, "Portfolio");
  const legs = [];
  for (let i = 0; i < MAX_LEGS; i++) if (u8(b, PORTFOLIO_HEADER_SIZE + i * LEG_SIZE + LegOff.active) !== 0) legs.push(parseLeg(b, i));
  return {
    dex: pk4(b, PflOff.dex),
    owner: pk4(b, PflOff.owner),
    matcherCtx: pk4(b, PflOff.matcherCtx),
    capital: u645(b, PflOff.capital),
    totalLockedMm: u645(b, PflOff.totalLockedMm),
    totalMm: u645(b, PflOff.totalMm),
    totalIm: u645(b, PflOff.totalIm),
    legs
  };
}

// core2/pda.ts
import { PublicKey as PublicKey9 } from "@solana/web3.js";

// core2/markets.ts
var marketsOf = (p2) => sortMarkets(p2.legs);
function sortMarkets(list) {
  const seen2 = /* @__PURE__ */ new Map();
  for (const x of list) {
    const k = x.market.toBase58(), had = seen2.get(k);
    if (had && had.marketId !== x.marketId) throw new Error(`market ${k}: two different market numbers (${had.marketId}, ${x.marketId}); read the accounts again`);
    seen2.set(k, { market: x.market, marketId: x.marketId });
  }
  const out = [...seen2.values()].sort((a, b) => a.marketId < b.marketId ? -1 : a.marketId > b.marketId ? 1 : 0);
  for (let i = 1; i < out.length; i++) if (out[i].marketId === out[i - 1].marketId) throw new Error(`two markets with number ${out[i].marketId}: they are not of one Dex`);
  return out;
}

// core2/ix.ts
import { SystemProgram as SystemProgram7, TransactionInstruction as TransactionInstruction8, SYSVAR_INSTRUCTIONS_PUBKEY } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
var r6 = (pubkey) => ({ pubkey, isSigner: false, isWritable: false });
var w6 = (pubkey) => ({ pubkey, isSigner: false, isWritable: true });
var s = (pubkey) => ({ pubkey, isSigner: true, isWritable: false });
var make = (programId, keys, ...data) => new TransactionInstruction8({ programId, keys, data: pack(...data) });
var potOut = (op) => (core, a) => make(core, [r6(a.dex), w6(a.market), s(a.auth), w6(a.destToken), r6(a.mint), w6(a.vault), r6(TOKEN_PROGRAM_ID)], { u8: op }, { u64: a.amount });
var withdrawInsurance = potOut(IX.WithdrawInsurance);
var withdrawBuffer = potOut(IX.WithdrawBuffer);
var whole = (op) => (core, a) => make(core, [r6(a.dex), w6(a.portfolio), ...a.markets.map(w6)], { u8: op });
var refreshPortfolio = whole(IX.RefreshPortfolio);
var liquidatePortfolio = whole(IX.Liquidate);

// core2/programs.ts
import { SystemProgram as SystemProgram8, TransactionInstruction as TransactionInstruction9 } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID as TOKEN_PROGRAM_ID2 } from "@solana/spl-token";

// core2/create.ts
import { SystemProgram as SystemProgram9 } from "@solana/web3.js";
var rentExempt = (size) => (128 + size) * 6960;
var createProgramAccount = (a) => SystemProgram9.createAccount({ fromPubkey: a.payer, newAccountPubkey: a.account, lamports: a.lamports ?? rentExempt(a.space), space: a.space, programId: a.programId });

// core2/math.ts
var PNL_DEN = POS_SCALE * K_SCALE;
var PREM_ZERO3 = 1n << 62n;

// core2/health.ts
var PNL_DEN2 = POS_SCALE * K_SCALE;

// e2e/litesvm/userworld.ts
var USER_TERMS = { imBps: 2000n, mmBps: 1000n, maxMoveBps: 90n, maxStaleness: 4500n, tradeFeeBps: 10n, liqFeeBps: 50n, maxOi: 10000n * U };
var UserWorld = class extends LauncherWorld {
  pf = Keypair4.generate().publicKey;
  rc = Keypair4.generate().publicKey;
  pfAdmin = Keypair4.generate();
  pfGuardian = Keypair4.generate();
  pausers = [Keypair4.generate(), Keypair4.generate()];
  pushers = [0, 1, 2].map(() => Keypair4.generate());
  set_;
  policy = Buffer.alloc(32, 7);
  constructor(o = {}) {
    super();
    this.program(this.pf, OURS_DIR, "push_feed.so");
    this.program(this.rc, OURS_DIR, "risk_controller.so");
    for (const k of [this.pfAdmin, this.pfGuardian, ...this.pausers, ...this.pushers]) this.lamports(k.publicKey, 1e10);
    this.must(initRoot2(this.pf, { authority: this.admin.publicKey, admin: this.pfAdmin.publicKey, guardian: this.pfGuardian.publicKey, pauser0: this.pausers[0].publicKey, pauser1: this.pausers[1].publicKey, addDelaySlots: 216000n }), [this.admin]);
    this.set_ = this.newSet(this.pushers);
    if (o.setPush !== false) this.must(this.setPushIx(), [this.registrar]);
  }
  newSet(keys) {
    const s2 = this.fresh(this.pf, SET_SIZE);
    this.must(initSet(this.pf, { set: s2.publicKey, admin: this.pfAdmin.publicKey, params: DEFAULT_PARAMS, keys: keys.map((k) => k.publicKey) }), [s2, this.pfAdmin]);
    return s2.publicKey;
  }
  setPushIx(by = this.registrar.publicKey, set2 = this.set_) {
    return setPush(this.relay, { registrar: by, pushProg: this.pf, pushSet: set2 });
  }
  /** a feed that the admin made; no price yet */
  newFeed(capUsd, set2 = this.set_) {
    const f = this.fresh(this.pf, FEED_SIZE2);
    this.must(initFeed(this.pf, { feed: f.publicKey, set: set2, admin: this.pfAdmin.publicKey, unitExp: 0, policyHash: this.policy, capUsd }), [f, this.pfAdmin]);
    return f.publicKey;
  }
  postIx(i, feed, price, o = {}) {
    return post(this.pf, { pusher: this.pushers[i].publicKey, set: this.set_, keyIdx: i, entries: [{ feed, price, conf: o.conf ?? 0n, pubTime: o.ts ?? this.ts, policyTag: policyTagOf(this.policy) }] });
  }
  /** every pusher posts its own price (null: this one is silent) */
  posts(feed, prices) {
    prices.forEach((p2, i) => {
      if (p2 !== null) this.must(this.postIx(i, feed, p2), [this.pushers[i]]);
    });
  }
  all(feed, price) {
    this.posts(feed, [price, price, price]);
  }
  feedOf(k) {
    return parseFeed(this.data(k));
  }
  src(feed) {
    return { key: feed, feedId: this.set_.toBuffer(), shard: 0, bump: 0, idx: 0 };
  }
  relayOpts(o = {}) {
    return { ...USER_MARKET.relay, multBps: 10000n, minFundDt: 25n, guardian: this.registrar.publicKey, ...o };
  }
  /** LaunchMarket only */
  launched(feed, terms = {}) {
    const l = this.plan(this.src(feed), 1, { ...USER_TERMS, ...terms });
    this.must([...this.accountIxs(l), this.launchIx(l)], this.signers(l));
    this.markets.push(l.market.publicKey);
    this.set(l.oracleCfg.publicKey, Buffer.alloc(RELAY_CFG_SIZE), this.relay);
    return l;
  }
  dials(auth, o = {}) {
    return {
      lambdaBps: 10000n,
      kinkBps: 5000n,
      utilMaxBps: 100n,
      spreadBps: 20n,
      lLaunch: 200n,
      thr: [5000n * U, 20000n * U, 100000n * U],
      lev: [300n, 400n, 500n],
      epochSlots: 100n,
      minAgeSlots: 0n,
      reportTtl: 216000n,
      nFloorAtoms: 200n * U,
      venueMode: 0,
      attMaxTier: 1,
      riskAuth: auth,
      lpAuth: auth,
      riskKey: auth,
      ...o
    };
  }
  rent(n2) {
    return Number(this.svm.minimumBalanceForRentExemption(BigInt(n2)));
  }
  /** the whole creator path: launch, relay, buffer pool, first price, the creator's own pool with `money` in it */
  userMarket(feed, money, terms = {}, dials = {}) {
    const l = this.launched(feed, terms), C = l.creator, m = l.market.publicKey;
    this.must([this.oracleIx(l, this.relayOpts()), this.poolIx(l)], [l.oracleCfg]);
    this.wait(1);
    this.must(this.crankIx(this.relayOf(l)));
    const rcfg = deriveRiskCfg(this.rc, m, C.publicKey)[0], [rcPda, bump] = deriveRcPda(this.rc, rcfg), lp = Keypair4.generate();
    this.must([
      ...prepareCfgIxs(this.rc, { market: m, creator: C.publicKey, payer: C.publicKey, lamports: this.rent(RC_CFG_SIZE) }),
      createProgramAccount({ payer: C.publicKey, account: lp.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      initRisk(this.rc, { cfg: rcfg, payer: C.publicKey, percolator: this.core, dex: this.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: this.dials(C.publicKey, dials), launcherRecord: l.record.publicKey })
    ], [C, lp]);
    this.portfolios.push(lp.publicKey);
    this.must(this.payIx(6, lp.publicKey, C.publicKey, this.token(C.publicKey, money), money), [C]);
    return { l, feed, rcfg, rcPda, lp: lp.publicKey, id: parseMarket(this.data(m)).marketId };
  }
  mkt(u) {
    return u.l.market.publicKey;
  }
  mark(u) {
    return this.of(this.mkt(u), "markPrice");
  }
  oi(u) {
    return this.of(this.mkt(u), "oiLong");
  }
  crankUser(u) {
    return this.send(this.crankIx(this.relayOf(u.l)));
  }
  checkIx(u, o = {}) {
    return feedCheck(this.rc, { cfg: u.rcfg, market: this.mkt(u), relayCfg: u.l.oracleCfg.publicKey, feed: u.feed, ...o });
  }
  orderIx(u, o, buys, qty, reduceOnly = false) {
    return trade(this.rc, { cfg: u.rcfg, percolator: this.core, dex: this.dex, market: this.mkt(u), marketId: u.id, lpPortfolio: u.lp, rcPda: u.rcPda, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, takerBuys: buys, qty, limitPx: reduceOnly ? void 0 : NO_LIMIT, held: marketsOf(parsePortfolio(this.data(o.pfl))), reduceOnly });
  }
  /** an opening order as the client sends it */
  open(u, o, buys, qty) {
    return this.send([this.checkIx(u), this.orderIx(u, o, buys, qty)], [o.kp]);
  }
  /** close everything, with no check of the feed */
  close(u, o) {
    const g = this.legs(o.pfl)[this.leg(o.pfl, this.mkt(u))], long = parsePortfolio(this.data(o.pfl)).legs.find((x) => x.market.equals(this.mkt(u))).sideName === "long";
    void g;
    return this.send(this.orderIx(u, o, !long, U64_MAX, true), [o.kp]);
  }
  /** `slots` pass; every `every` slots the pushers post `price` and somebody cranks */
  run(u, slots, price, every = 5) {
    const marks = [];
    for (let i = every; i <= slots; i += every) {
      this.wait(every);
      this.posts(u.feed, price(i));
      this.crankUser(u);
      marks.push(this.mark(u));
    }
    return marks;
  }
};

// e2e/litesvm/gateworld.ts
import { Keypair as Keypair5 } from "@solana/web3.js";
var PYTH_TERMS = { maxMoveBps: 6n, tradeFeeBps: 10n, fundingCfg: packFunding({ base: 100n, max: 5n }) };
var MAX = (1n << 64n) - 1n;
var GateWorld = class extends LauncherWorld {
  rc = Keypair5.generate().publicKey;
  tag = 32;
  constructor() {
    super();
    this.program(this.rc, OURS_DIR, "risk_controller.so");
  }
  rent(n2) {
    return Number(this.svm.minimumBalanceForRentExemption(BigInt(n2)));
  }
  dials(auth, o = {}) {
    return {
      lambdaBps: 10000n,
      kinkBps: 5000n,
      utilMaxBps: 100n,
      spreadBps: 20n,
      lLaunch: 300n,
      thr: [5000n * U, 20000n * U, 100000n * U],
      lev: [500n, 700n, 1000n],
      epochSlots: 100n,
      minAgeSlots: 0n,
      reportTtl: 216000n,
      nFloorAtoms: 200n * U,
      venueMode: 0,
      attMaxTier: 1,
      riskAuth: auth,
      lpAuth: auth,
      riskKey: auth,
      ...o
    };
  }
  /** launch, relay, first price, the creator's pool with `money` in it, price `p` */
  pool_(money = 20000n * U, terms = {}, dials = {}, p2 = 100n * U, relay = { ewmaAlphaBps: 5000n }) {
    const src = this.feed(this.tag++, p2), l = this.launch(src, 1, { ...PYTH_TERMS, ...terms }, relay), C = l.creator, m = l.market.publicKey;
    this.wait(1);
    this.must(this.priceIxs(l));
    this.wait(1);
    this.price(l, p2);
    this.must(this.activateIx(l));
    const rcfg = deriveRiskCfg(this.rc, m, C.publicKey)[0], [rcPda, bump] = deriveRcPda(this.rc, rcfg), lp = Keypair5.generate();
    this.must([
      ...prepareCfgIxs(this.rc, { market: m, creator: C.publicKey, payer: C.publicKey, lamports: this.rent(RC_CFG_SIZE) }),
      createProgramAccount({ payer: C.publicKey, account: lp.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      initRisk(this.rc, { cfg: rcfg, payer: C.publicKey, percolator: this.core, dex: this.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: this.dials(C.publicKey, dials), launcherRecord: l.record.publicKey })
    ], [C, lp]);
    this.portfolios.push(lp.publicKey);
    if (money) this.must(this.payIx(6, lp.publicKey, C.publicKey, this.token(C.publicKey, money), money), [C]);
    return { l, rcfg, rcPda, lp: lp.publicKey, id: parseMarket(this.data(m)).marketId, src };
  }
  mkt(p2) {
    return p2.l.market.publicKey;
  }
  mark(p2) {
    return this.of(this.mkt(p2), "markPrice");
  }
  keys(p2) {
    return { program: this.rc, cfg: p2.rcfg, percolator: this.core, dex: this.dex, market: this.mkt(p2), lpPortfolio: p2.lp, rcPda: p2.rcPda };
  }
  proof(p2) {
    return { relayCfg: p2.l.oracleCfg.publicKey, feed: p2.src.key };
  }
  held(k) {
    return marketsOf(parsePortfolio(this.data(k)));
  }
  crankIx_(p2) {
    return this.priceIxs(p2.l);
  }
  crank(p2) {
    return this.send(this.priceIxs(p2.l));
  }
  checkIx(p2, o = {}) {
    return feedCheck(this.rc, { cfg: p2.rcfg, market: this.mkt(p2), ...this.proof(p2), ...o });
  }
  orderIx(p2, o, buys, qty, reduceOnly = false) {
    return trade(this.rc, { cfg: p2.rcfg, percolator: this.core, dex: this.dex, market: this.mkt(p2), marketId: p2.id, lpPortfolio: p2.lp, rcPda: p2.rcPda, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, takerBuys: buys, qty, limitPx: reduceOnly ? void 0 : NO_LIMIT, held: this.held(o.pfl), reduceOnly });
  }
  /** as the client sends it */
  open(p2, o, buys, qty) {
    return this.send([this.checkIx(p2), this.orderIx(p2, o, buys, qty)], [o.kp]);
  }
  /** as somebody sends it who wants in: without the check, and if that does not land, with it */
  sneak(p2, o, buys, qty, reduceOnly = false) {
    const s2 = this.send(this.orderIx(p2, o, buys, qty, reduceOnly), [o.kp]);
    return s2.ok ? s2 : this.send([this.checkIx(p2), this.orderIx(p2, o, buys, qty, reduceOnly)], [o.kp]);
  }
  /** everything, reduce-only, with no accounts of the price source */
  close(p2, o) {
    const l = parsePortfolio(this.data(o.pfl)).legs.find((x) => x.market.equals(this.mkt(p2)) && x.side !== 0);
    if (!l) throw new Error("nothing to close");
    return this.send(this.orderIx(p2, o, l.sideName !== "long", MAX, true), [o.kp]);
  }
  size(p2, o) {
    const l = parsePortfolio(this.data(o.pfl)).legs.find((x) => x.market.equals(this.mkt(p2)) && x.side !== 0);
    return l ? l.sideName === "long" ? l.rawBasis : -l.rawBasis : 0n;
  }
  /** settled money of a portfolio */
  money(pfl) {
    const m = this.held(pfl);
    if (m.length) this.must(refreshPortfolio(this.core, { dex: this.dex, portfolio: pfl, markets: m.map((x2) => x2.market) }));
    const x = parsePortfolio(this.data(pfl));
    return x.capital + x.totalLockedMm;
  }
  /** everybody is settled, the losers' payments reach the winners (a gain is paid from what the losers have paid in, so three rounds) */
  settle() {
    for (let i = 0; i < 3; i++) for (const k of this.portfolios) this.money(k);
  }
  /** the publisher posts `px` and somebody cranks */
  tick(p2, px, slots = 2) {
    this.wait(slots);
    this.post(p2.src, px);
    return this.crank(p2);
  }
};

// client/orders.ts
import { Ed25519Program, PublicKey as PublicKey15, SYSVAR_INSTRUCTIONS_PUBKEY as SYSVAR_INSTRUCTIONS_PUBKEY2, SystemProgram as SystemProgram10, TransactionInstruction as TransactionInstruction12 } from "@solana/web3.js";
var w7 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r7 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var words = (...x) => {
  const b = Buffer.alloc(8 * x.length);
  x.forEach((v, i) => b.writeBigUInt64LE(v, 8 * i));
  return b;
};
var head = (op, rest = Buffer.alloc(0)) => {
  const b = Buffer.alloc(8);
  b[0] = op;
  return Buffer.concat([b, rest]);
};
var SEAT_SIZE = 200;
var SEAT_SEED = Buffer.from("seat");
var ORDER_TAG = Buffer.from("PLORDER1");
var deriveSeat = (program, rcfg, wallet) => PublicKey15.findProgramAddressSync([SEAT_SEED, rcfg.toBuffer(), wallet.toBuffer()], program);
function orderMessage(o) {
  if (o.worst <= 0n) throw new RangeError("order: say the worst price");
  return Buffer.concat([ORDER_TAG, o.seat.toBuffer(), words(o.seq, o.qty, o.worst, (o.buys ? 1n : 0n) | (o.reduceOnly ? 2n : 0n), o.madeSlot, o.lastSlot)]);
}
var signOrderIx = (key2, o) => Ed25519Program.createInstructionWithPrivateKey({ privateKey: key2.secretKey, message: orderMessage(o) });
function prepareSeatIxs(p2, a) {
  const [seat] = deriveSeat(p2.program, p2.rcfg, a.wallet);
  const step = () => new TransactionInstruction12({ programId: p2.program, data: Buffer.from([10]), keys: [w7(seat), r7(p2.rcfg), r7(a.wallet), r7(SystemProgram10.programId)] });
  return [SystemProgram10.transfer({ fromPubkey: a.payer, toPubkey: seat, lamports: a.lamports }), step(), step()];
}
var openSeat = (p2, a) => new TransactionInstruction12({
  programId: p2.program,
  data: head(11, Buffer.concat([words(a.keyEnd ?? 0n), (a.key ?? PublicKey15.default).toBuffer()])),
  keys: [w7(deriveSeat(p2.program, p2.rcfg, a.wallet)[0]), r7(p2.rcfg), r7(a.wallet, true), r7(p2.percolator), r7(p2.dex), w7(a.portfolio, true)]
});
var seatRecord = (p2, a) => initRec(p2.program, { cfg: p2.rcfg, payer: a.payer, takerPortfolio: a.portfolio });
var seatWithdraw = (p2, a) => new TransactionInstruction12({
  programId: p2.program,
  data: head(13, words(a.amount)),
  keys: [r7(p2.rcfg), w7(deriveSeat(p2.program, p2.rcfg, a.wallet)[0]), r7(a.wallet, true), r7(p2.percolator), r7(p2.dex), w7(a.portfolio), w7(a.dest), r7(a.mint), w7(a.vault), r7(a.tokenProgram), r7(p2.market)]
});
var fillKeys = (p2, seat, portfolio) => [w7(p2.rcfg), r7(p2.percolator), r7(p2.dex), w7(p2.market), w7(p2.lpPortfolio), r7(p2.rcPda), w7(portfolio), w7(seat), w7(deriveTakerRec(p2.program, p2.rcfg, portfolio)[0])];
function fastFill(p2, a) {
  const d = Buffer.alloc(48);
  d[0] = 14;
  a.quotes.slice(0, 3).forEach((q, i) => {
    d[1 + i] = q.keyIdx;
    d.writeBigUInt64LE(q.price, 8 + 8 * i);
  });
  d.writeBigUInt64LE(a.capUsd, 32);
  d.writeBigUInt64LE(a.seenSlot, 40);
  return new TransactionInstruction12({ programId: p2.program, data: d, keys: [...fillKeys(p2, a.seat, a.portfolio), r7(a.relayCfg), r7(a.relayRoot), r7(a.pusherSet), r7(SYSVAR_INSTRUCTIONS_PUBKEY2), ...a.quotes.map((q) => r7(q.key, true))] });
}
var askClose = (p2, a) => new TransactionInstruction12({ programId: p2.program, data: head(15, words(a.qty, a.worst ?? 0n)), keys: [w7(a.seat), r7(p2.rcfg), r7(a.signer, true)] });
var settleClose = (p2, a) => new TransactionInstruction12({ programId: p2.program, data: Buffer.from([16]), keys: [...fillKeys(p2, a.seat, a.portfolio), r7(a.relayCfg), r7(a.price)] });
var dropClose = (p2, a) => new TransactionInstruction12({ programId: p2.program, data: Buffer.from([17]), keys: [w7(a.seat), r7(p2.rcfg), r7(a.signer, true)] });
var ordersOnly = (p2, a) => new TransactionInstruction12({ programId: p2.program, data: Buffer.from([18]), keys: [w7(p2.rcfg), r7(a.lpAuth, true)] });
function parseSeat(b) {
  if (b.length !== SEAT_SIZE || b.readUInt32LE(0) !== 1414745168 || b[5] !== 1) throw new Error("not a seat");
  const k = (i) => new PublicKey15(b.subarray(i, i + 32)), u = (i) => b.readBigUInt64LE(i);
  return { bump: b[4], asked: b[6] === 1, seq: u(8), wallet: k(16), rcfg: k(48), portfolio: k(80), key: k(112), keyEnd: u(144), askQty: u(152), askWorst: u(160), askSlot: u(168), askTime: u(176) };
}

// e2e/litesvm/orderworld.ts
var NO_CAP = 100000000000000n;
var OrderWorld = class extends UserWorld {
  constructor() {
    super();
    this.tag = 32;
  }
  /** a pool on a Pyth feed, as GateWorld makes it, with its terms */
  pyth(money = 20000n * U, terms = {}, dials = {}, px = 100n * U, orders = true) {
    const p2 = GateWorld.prototype.pool_.call(this, money, terms, { lLaunch: 300n, lev: [500n, 700n, 1000n], ...dials }, px);
    if (orders) this.only(p2);
    return p2;
  }
  /** a pool of a user token on a feed of our pushers */
  user(money = 20000n * U, terms = {}, dials = {}, px = 100n * U, cap = 1000000n * U) {
    const f = this.newFeed(cap);
    this.all(f, px);
    const u = this.userMarket(f, money, terms, { spreadBps: 100n, ...dials }), p2 = { ...u, src: this.src(f) };
    this.only(p2);
    return p2;
  }
  only(p2) {
    this.must(ordersOnly(this.at(p2), { lpAuth: p2.l.creator.publicKey }), [p2.l.creator]);
  }
  at(p2) {
    return { program: this.rc, rcfg: p2.rcfg, percolator: this.core, dex: this.dex, market: p2.l.market.publicKey, lpPortfolio: p2.lp, rcPda: p2.rcPda };
  }
  markOf(p2) {
    return this.of(p2.l.market.publicKey, "markPrice");
  }
  held(k) {
    return marketsOf(parsePortfolio(this.data(k)));
  }
  size(p2, s2) {
    const l = parsePortfolio(this.data(s2.pfl)).legs.find((x) => x.market.equals(p2.l.market.publicKey) && x.side !== 0);
    return l ? l.sideName === "long" ? l.rawBasis : -l.rawBasis : 0n;
  }
  refreshOf(k) {
    return refreshPortfolio(this.core, { dex: this.dex, portfolio: k, markets: this.held(k).map((m) => m.market) });
  }
  fresh_(p2, s2) {
    return [s2.pfl, p2.lp].filter((k) => this.held(k).length).map((k) => this.refreshOf(k));
  }
  /** settled money of a portfolio */
  money(k) {
    if (this.held(k).length) this.must(this.refreshOf(k));
    const x = parsePortfolio(this.data(k));
    return x.capital + x.totalLockedMm;
  }
  settle() {
    for (let i = 0; i < 3; i++) for (const k of this.portfolios) this.money(k);
  }
  seatIxs(p2, kp, pfl, key2, keyEnd = MAX) {
    const a = this.at(p2);
    return [
      ...prepareSeatIxs(a, { wallet: kp.publicKey, payer: kp.publicKey, lamports: this.rent(SEAT_SIZE) }),
      createProgramAccount({ payer: kp.publicKey, account: pfl.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      openSeat(a, { wallet: kp.publicKey, portfolio: pfl.publicKey, key: key2?.publicKey, keyEnd: key2 ? keyEnd : 0n }),
      seatRecord(a, { payer: kp.publicKey, portfolio: pfl.publicKey })
    ];
  }
  sit(p2, money, wallet = 0n, kp = Keypair7.generate(), keyEnd = MAX) {
    this.lamports(kp.publicKey, 1e9);
    const pfl = Keypair7.generate(), key2 = Keypair7.generate(), tok = this.token(kp.publicKey, money + wallet);
    this.must(this.seatIxs(p2, kp, pfl, key2, keyEnd), [kp, pfl]);
    this.portfolios.push(pfl.publicKey);
    if (money) this.must(this.payIx(6, pfl.publicKey, kp.publicKey, tok, money), [kp]);
    return { kp, key: key2, tok, pfl: pfl.publicKey, seat: deriveSeat(this.rc, p2.rcfg, kp.publicKey)[0], pool: p2 };
  }
  seatOf(s2) {
    return parseSeat(this.data(s2.seat));
  }
  order(s2, a) {
    return { seat: a.seat ?? s2.seat, seq: a.seq ?? this.seatOf(s2).seq, qty: a.qty, worst: a.worst ?? (a.buys ? 1000000000000n : 1n), buys: a.buys, reduceOnly: a.ro, madeSlot: a.made ?? this.slot, lastSlot: a.last ?? this.slot + 15n };
  }
  signed(s2, a) {
    return signOrderIx(a.signer ?? s2.key, this.order(s2, a));
  }
  fillIx(s2, q) {
    const p2 = s2.pool, idx = q.idx ?? [0, 1], keys = q.keys ?? idx.map((i) => this.pushers[i] ?? this.pushers[0]), px = Array.isArray(q.px) ? q.px : idx.map(() => q.px);
    return fastFill(this.at(p2), { seat: s2.seat, portfolio: s2.pfl, relayCfg: q.relayCfg ?? p2.l.oracleCfg.publicKey, relayRoot: q.root ?? this.root, pusherSet: q.set ?? this.set_, quotes: idx.map((k, i) => ({ keyIdx: k, key: keys[i].publicKey, price: px[i] })), capUsd: q.cap ?? NO_CAP, seenSlot: q.seen ?? this.slot });
  }
  /** as the price servers send it: the first of them pays */
  by(payer, ixs, signers) {
    const was = this.payer;
    this.payer = payer;
    try {
      return this.send(ixs, signers);
    } finally {
      this.payer = was;
    }
  }
  fast(s2, a, q) {
    const keys = q.keys ?? (q.idx ?? [0, 1]).map((i) => this.pushers[i]);
    return this.by(keys[0], [this.signed(s2, a), ...this.fresh_(s2.pool, s2), this.fillIx(s2, q)], keys);
  }
  exit(s2, px) {
    return this.fast(s2, { buys: this.size(s2.pool, s2) < 0n, qty: MAX, ro: true }, { px });
  }
  ask(s2, o = {}) {
    const k = o.signer ?? s2.key;
    return this.send(askClose(this.at(s2.pool), { seat: s2.seat, signer: k.publicKey, qty: o.qty ?? MAX, worst: o.worst }), [k]);
  }
  settleAsk(s2, price = s2.pool.src.key) {
    return this.send([...this.fresh_(s2.pool, s2), settleClose(this.at(s2.pool), { seat: s2.seat, portfolio: s2.pfl, relayCfg: s2.pool.l.oracleCfg.publicKey, price })]);
  }
  drop(s2, k = s2.key) {
    return this.send(dropClose(this.at(s2.pool), { seat: s2.seat, signer: k.publicKey }), [k]);
  }
  takeOut(s2, amount, by = s2.kp) {
    const ix = seatWithdraw(this.at(s2.pool), { wallet: s2.kp.publicKey, portfolio: s2.pfl, dest: s2.tok, mint: this.mint, vault: this.vault, tokenProgram: TOKEN, amount });
    if (!by.publicKey.equals(s2.kp.publicKey)) ix.keys[2] = { ...ix.keys[2], pubkey: by.publicKey };
    return this.send([...this.held(s2.pfl).length ? [this.refreshOf(s2.pfl)] : [], ix], [by]);
  }
  /** a Pyth price account of the right feed that is not the push account, with chosen times */
  pythAt(p2, price, ts, prev = ts - 1n, conf = 0n) {
    const k = Keypair7.generate().publicKey;
    this.set(k, this.data(p2.src.key), this.pythOwner);
    this.patch(k, (b) => {
      b.writeBigInt64LE(price, 73);
      b.writeBigUInt64LE(conf, 81);
      b.writeBigInt64LE(ts, 93);
      b.writeBigInt64LE(prev, 101);
      b.writeBigUInt64LE(this.slot, 125);
    });
    return k;
  }
  step(p2, px, slots = 2) {
    this.wait(slots);
    if (p2.src.feedId.equals(this.set_.toBuffer())) this.all(p2.src.key, px);
    else this.post(p2.src, px);
    return this.send(this.priceIxs(p2.l));
  }
};

// e2e/speed/dump.ts
var DIR = process.env.DIR;
var seen = /* @__PURE__ */ new Set();
var set = World.prototype.set;
var tx = World.prototype.tx;
var sk = (k) => [...k.secretKey];
var b58 = (k) => k.toBase58();
World.prototype.set = function(k, ...a) {
  seen.add(b58(k));
  return set.call(this, k, ...a);
};
World.prototype.tx = function(...a) {
  const t = tx.apply(this, a);
  for (const k of t.keys) seen.add(b58(k));
  return t;
};
var clock = World.prototype.clock;
World.prototype.clock = function(slot, ts) {
  return clock.call(this, slot, ts === 1800000000n ? BigInt(Math.floor(Date.now() / 1e3)) - 60n : ts);
};
var W = new OrderWorld();
var p = W.user(500000n * U, {}, {}, 100n * U, 100000000n * U);
var z = [W.sit(p, 50000n * U), W.sit(p, 50000n * U)];
for (const [i, s2] of z.entries()) {
  const r8 = W.fast(s2, { buys: i === 0, qty: 5n * U }, { px: 100n * U });
  if (!r8.ok) throw new Error(`seed ${r8.code}
${r8.logs.join("\n")}`);
}
var seats = Array.from({ length: 24 }, () => W.sit(p, 5000n * U));
var P = W.at(p);
W.lamports(W.payer.publicKey, 1e13);
for (const k of W.pushers) W.lamports(k.publicKey, 1e13);
fs2.mkdirSync(`${DIR}/snap`, { recursive: true });
var n = 0;
for (const k of seen) {
  const a = W.get(new PublicKey17(k));
  if (!a || /^(Sysvar|1111|Token|Compute|BPFLoader|Native|Ed25519|ATok|Memo)/.test(k)) continue;
  n++;
  fs2.writeFileSync(`${DIR}/snap/${k}.json`, JSON.stringify({ pubkey: k, account: { lamports: Number(a.lamports), data: [a.data.toString("base64"), "base64"], owner: b58(a.owner), executable: W.svm.getAccount(k).executable, rentEpoch: 0, space: a.data.length } }));
}
fs2.writeFileSync(`${DIR}/world.json`, JSON.stringify({
  slot: Number(W.slot),
  payer: sk(W.payer),
  pushers: W.pushers.map(sk),
  keys: W.pushers.map((k) => b58(k.publicKey)),
  market: { pool: Object.fromEntries(Object.entries(P).map(([k, v]) => [k, b58(v)])), relayCfg: b58(p.l.oracleCfg.publicKey), relayRoot: b58(W.root), pusherSet: b58(W.set_) },
  feed: b58(p.src.key),
  pushProg: b58(W.pf),
  policy: W.policy.toString("hex"),
  relay: b58(W.relay),
  relayAuth: b58(p.l.auth),
  seats: seats.map((s2) => ({ wallet: b58(s2.kp.publicKey), key: sk(s2.key), portfolio: b58(s2.pfl), seat: b58(s2.seat) }))
}));
console.log(`${n} accounts, slot ${W.slot}`);
