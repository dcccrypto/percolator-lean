var __defProp = Object.defineProperty;
var __export = (target, all2) => {
  for (var name in all2)
    __defProp(target, name, { get: all2[name], enumerable: true });
};

// e2e/rw/economy.ts
import fs2 from "node:fs";
import { PublicKey as PublicKey19, Transaction as Transaction2 } from "@solana/web3.js";

// e2e/litesvm/orderworld.ts
import { Ed25519Program as Ed25519Program2, Keypair as Keypair7, TransactionInstruction as TransactionInstruction13 } from "@solana/web3.js";

// e2e/litesvm/userworld.ts
import { Keypair as Keypair4 } from "@solana/web3.js";

// e2e/litesvm/launcherworld.ts
import { Keypair as Keypair3, PublicKey as PublicKey13, SystemProgram as SystemProgram9, TransactionInstruction as TransactionInstruction9 } from "@solana/web3.js";

// e2e/litesvm/relayworld.ts
import { Keypair as Keypair2, PublicKey as PublicKey5, SystemProgram as SystemProgram4, TransactionInstruction as TransactionInstruction4 } from "@solana/web3.js";

// e2e/litesvm/world.ts
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";
import { Keypair, PublicKey as PublicKey2, SystemProgram as SystemProgram2, Transaction, TransactionInstruction as TransactionInstruction2 } from "@solana/web3.js";

// client/risk.ts
import { PublicKey, TransactionInstruction, SystemProgram } from "@solana/web3.js";
var w = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var u64 = (b, o, v) => b.writeBigUInt64LE(v, o);
var RC_CFG_SIZE = 472;
var RC_CFG_VERSION = 7;
var RC_CFG_ORDERS = 8;
var RC_SEED = Buffer.from("plrc");
var REC_SEED = Buffer.from("plrt");
var CFG_SEED = Buffer.from("plrk");
var MAX_OTHERS = 8;
var U64_MAX = (1n << 64n) - 1n;
var MREC = { size: 272, magic: 1380797520, splitBump: 4, market: 40, creator: 72, splitSeed: Buffer.from("lspl") };
function deriveRiskCfg(program, market, creator) {
  return PublicKey.findProgramAddressSync([CFG_SEED, market.toBuffer(), creator.toBuffer()], program);
}
function deriveRcPda(program, cfg) {
  return PublicKey.findProgramAddressSync([RC_SEED, cfg.toBuffer()], program);
}
function deriveTakerRec(program, cfg, takerPortfolio) {
  return PublicKey.findProgramAddressSync([REC_SEED, cfg.toBuffer(), takerPortfolio.toBuffer()], program);
}
function prepareCfg(program, a) {
  return new TransactionInstruction({ programId: program, data: Buffer.from([8]), keys: [w(deriveRiskCfg(program, a.market, a.creator)[0]), r(a.market), r(a.creator), r(SystemProgram.programId)] });
}
var deriveClosedDex = (program, percolator, mint) => PublicKey.findProgramAddressSync([Buffer.from("pldx"), percolator.toBuffer(), mint.toBuffer()], program)[0];
var dexIsClosed = (dexData) => dexData[7] !== 0;
function makeDexIxs(program, a) {
  const dex2 = deriveClosedDex(program, a.percolator, a.mint), vault = PublicKey.findProgramAddressSync([Buffer.from("dvlt"), dex2.toBuffer()], a.percolator)[0];
  const step2 = () => new TransactionInstruction({ programId: program, data: Buffer.from([26]), keys: [w(dex2), w(a.payer, true), r(a.percolator), r(a.mint), w(vault), r(a.tokenProgram), r(SystemProgram.programId)] });
  return [SystemProgram.transfer({ fromPubkey: a.payer, toPubkey: dex2, lamports: a.lamports }), step2(), step2(), step2()];
}
function prepareCfgIxs(program, a) {
  const step2 = prepareCfg(program, a);
  return [SystemProgram.transfer({ fromPubkey: a.payer, toPubkey: step2.keys[0].pubkey, lamports: a.lamports }), step2, step2];
}
function initRisk(program, a) {
  const d = Buffer.alloc(232);
  const x = a.dials;
  d.writeUInt8(0, 0);
  d.writeUInt8(a.bump, 1);
  d.writeUInt8(x.venueMode, 2);
  d.writeUInt8(x.attMaxTier, 3);
  u64(d, 8, x.lambdaBps);
  u64(d, 16, x.kinkBps);
  u64(d, 24, x.utilMaxBps);
  u64(d, 32, x.spreadBps);
  u64(d, 40, x.lLaunch);
  u64(d, 48, x.thr[0]);
  u64(d, 56, x.thr[1]);
  u64(d, 64, x.thr[2]);
  u64(d, 72, x.lev[0]);
  u64(d, 80, x.lev[1]);
  u64(d, 88, x.lev[2]);
  u64(d, 96, x.epochSlots);
  u64(d, 104, x.minAgeSlots);
  u64(d, 112, x.reportTtl);
  u64(d, 120, x.nFloorAtoms);
  x.riskAuth.toBuffer().copy(d, 128);
  x.lpAuth.toBuffer().copy(d, 160);
  x.riskKey.toBuffer().copy(d, 192);
  u64(d, 224, x.padBps ?? 0n);
  return new TransactionInstruction({
    programId: program,
    data: d,
    keys: [
      w(a.cfg),
      r(a.payer, true),
      r(a.percolator),
      r(a.dex),
      r(a.market),
      w(a.lpPortfolio, true),
      r(a.rcPda),
      ...a.launcherRecord ? [r(a.launcherRecord)] : []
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
var USER_MOVE_BPS = 90n;
function feedCheck(program, a) {
  return new TransactionInstruction({ programId: program, data: Buffer.from([9]), keys: [w(a.cfg), r(a.market), r(a.relayCfg), r(a.feed)] });
}
var isUserMarket = (m) => m.maxMoveBps === USER_MOVE_BPS;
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
  u64(d, 8, a.qty);
  u64(d, 16, limitWord(a.limitPx, (flags & 1) !== 0));
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction({ programId: program, data: d, keys: [
    w(a.cfg),
    r(a.percolator),
    r(a.dex),
    w(a.market),
    w(a.lpPortfolio),
    r(a.rcPda),
    w(a.takerPortfolio),
    w(a.takerOwner, true),
    w(rec),
    r(SystemProgram.programId),
    ...others.map((m) => w(m))
  ] });
}
function syncRec(program, a) {
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction({ programId: program, data: Buffer.from([6]), keys: [w(a.cfg), w(rec), r(a.takerPortfolio), r(a.market)] });
}
function initRec(program, a) {
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction({ programId: program, data: Buffer.from([7]), keys: [r(a.cfg), w(a.payer, true), r(a.takerPortfolio), w(rec), r(SystemProgram.programId)] });
}
function lpWithdraw(program, a) {
  const d = Buffer.alloc(16);
  d.writeUInt8(5, 0);
  u64(d, 8, a.amount);
  return new TransactionInstruction({ programId: program, data: d, keys: [
    r(a.cfg),
    r(a.percolator),
    r(a.dex),
    w(a.lpPortfolio),
    r(a.rcPda),
    r(a.lpAuth, true),
    w(a.destTok),
    r(a.mint),
    w(a.vault),
    r(a.tokenProgram),
    r(a.market)
  ] });
}
function parseRiskCfg(b) {
  if (b.length !== RC_CFG_SIZE || b.readUInt32LE(0) !== 1129466960 || b.readUInt8(7) !== RC_CFG_VERSION && b.readUInt8(7) !== RC_CFG_ORDERS) throw new Error("not a RiskCfg of this version");
  const pk5 = (o) => new PublicKey(b.subarray(o, o + 32));
  const q2 = (o) => b.readBigUInt64LE(o);
  return {
    bump: b.readUInt8(4),
    venueMode: b.readUInt8(5),
    attMaxTier: b.readUInt8(6),
    version: b.readUInt8(7),
    percolator: pk5(8),
    dex: pk5(40),
    market: pk5(72),
    lpPortfolio: pk5(104),
    riskAuth: pk5(136),
    lpAuth: pk5(168),
    riskKey: pk5(200),
    marketId: q2(232),
    lambdaBps: q2(240),
    kinkBps: q2(248),
    utilMaxBps: q2(256),
    spreadBps: q2(264),
    lLaunch: q2(272),
    lTier: q2(280),
    thr: [q2(288), q2(296), q2(304)],
    lev: [q2(312), q2(320), q2(328)],
    epochSlots: q2(336),
    minAgeSlots: q2(344),
    t0Slot: q2(352),
    ceilX100: q2(360),
    ceilSlot: q2(368),
    bufferSeen: q2(376),
    badDebtSlot: q2(384),
    repLCap: q2(392),
    repNMult: q2(400),
    repDepth: q2(408),
    repSlot: q2(416),
    reportTtl: q2(424),
    nFloorAtoms: q2(432),
    rcLong: q2(440),
    rcShort: q2(448),
    lastTarget: q2(456),
    padBps: q2(464)
  };
}

// e2e/litesvm/world.ts
import { LiteSVM, FailedTransactionMetadata, FeatureSet, Clock } from "litesvm";
var HERE = path.dirname(fileURLToPath(import.meta.url));
var PIN = path.join(HERE, "../../../src/percolator-lean-a653dcf");
var CORE_DIR = process.env.CORE_DIR ?? path.join(PIN, "build");
var OURS_DIR = process.env.OURS_DIR ?? path.join(HERE, "../../build");
var elf = (dir, name) => fs.readFileSync(path.join(dir, name));
var sha = (b) => crypto.createHash("sha256").update(b).digest("hex");
var TOKEN = new PublicKey2("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
var TOKEN_2022 = new PublicKey2("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
var LOADER = new PublicKey2("BPFLoaderUpgradeab1e11111111111111111111111");
var U = 1000000n;
var PREM_ZERO = 1n << 62n;
var DEX_MODE = { closed: process.env.CLOSED === "1" };
var RC_ID = Keypair.generate().publicKey;
var w2 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r2 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var le = (v) => {
  const b = Buffer.alloc(8);
  b.writeBigUInt64LE(v);
  return b;
};
var RECORDS = fs.readFileSync(process.env.RECORDS_LEAN ?? path.join(PIN, "Percolator/Records.lean"), "utf8");
function fieldsOf(record) {
  const from = RECORDS.indexOf(`svm_struct ${record} `);
  if (from < 0) throw new Error(`no record ${record}`);
  const out2 = {};
  for (const line of RECORDS.slice(from).split("\n").slice(1)) {
    const m = /^\s*\| (\w+)\s*: (\w+)\s*@ (\d+)/.exec(line);
    if (!m) break;
    out2[m[1]] = { at: Number(m[3]), size: { u8: 1, u16: 2, u32: 4, u64: 8, pubkey: 32 }[m[2]] };
  }
  return out2;
}
var sizeOf = (f2) => Math.max(...Object.values(f2).map((x) => x.at + x.size));
var MKT = fieldsOf("Market");
var PFL = fieldsOf("Portfolio");
var LEG = fieldsOf("Leg");
var DEX = fieldsOf("Dex");
var MARKET_SIZE = sizeOf(MKT);
var PORTFOLIO_SIZE = sizeOf(PFL) + 8 * sizeOf(LEG);
var DEX_SIZE = sizeOf(DEX);
var num = (b, f2) => f2.size === 1 ? BigInt(b[f2.at]) : f2.size === 2 ? BigInt(b.readUInt16LE(f2.at)) : b.readBigUInt64LE(f2.at);
var key = (b, f2) => new PublicKey2(b.subarray(f2.at, f2.at + 32));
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
    this.closed = DEX_MODE.closed;
    DEX_MODE.closed = process.env.CLOSED === "1";
    this.newDex();
  }
  /** An upgradeable program whose upgrade authority is `admin`. */
  program(id, dir, name) {
    const code = elf(dir, name), pd = PublicKey2.findProgramAddressSync([id.toBuffer()], LOADER)[0];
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
  lamports(k, n) {
    this.set(k, Buffer.alloc(0), SystemProgram2.programId, n);
  }
  get(k) {
    const a = this.svm.getAccount(k.toBase58());
    return a.exists === false || a.lamports === 0n ? null : { data: Buffer.from(a.data), owner: new PublicKey2(a.programAddress), lamports: BigInt(a.lamports) };
  }
  data(k) {
    const a = this.get(k);
    if (!a) throw new Error(`no account ${k.toBase58()}`);
    return a.data;
  }
  /** Change bytes of an account in place. */
  patch(k, f2) {
    const a = this.get(k);
    f2(a.data);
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
  wait(n) {
    this.clock(this.slot + BigInt(n), this.ts + BigInt(n) * 2n / 5n);
  }
  // ---- transactions ----
  tx(ixs, signers = []) {
    this.svm.expireBlockhash();
    const t = new Transaction({ feePayer: this.payer.publicKey, recentBlockhash: this.svm.latestBlockhash() });
    t.add(...ixs);
    const needed2 = (s3) => ixs.some((x) => x.keys.some((k) => k.isSigner && k.pubkey.equals(s3.publicKey)));
    const all2 = [this.payer, ...signers.filter((s3, i) => needed2(s3) && signers.findIndex((x) => x.publicKey.equals(s3.publicKey)) === i && !s3.publicKey.equals(this.payer.publicKey))];
    t.sign(...all2);
    const messageBytes = new Uint8Array(t.serializeMessage()), signatures = {};
    for (const s3 of t.signatures) signatures[s3.publicKey.toBase58()] = new Uint8Array(s3.signature ?? Buffer.alloc(64));
    return { tx: { messageBytes, signatures }, keys: t.compileMessage().accountKeys, bytes: messageBytes.length + 1 + 64 * t.signatures.length };
  }
  read(res, bytes) {
    if (bytes > 1232) throw new Error(`${bytes} bytes: Solana takes no such transaction`);
    const failed = res instanceof FailedTransactionMetadata, meta = typeof res.meta === "function" ? res.meta() : res;
    return { ok: !failed, code: failed ? errorOf(res) : null, logs: meta.logs(), cu: meta.computeUnitsConsumed(), bytes, inner: () => meta.innerInstructions().flat().map((x) => x.instruction()) };
  }
  /** Pools of the RiskController as an older program made them: they trade by its op 1. The program of today makes pools for priced orders (OrderWorld). */
  oldPools = true;
  /** pools of users' markets of version 8 from before the rule that refuses an open dex */
  openPools = false;
  send(ixs, signers = []) {
    const t = this.tx([ixs].flat(), signers), s3 = this.read(this.svm.sendTransaction(t.tx), t.bytes);
    if (s3.ok && this.oldPools) {
      for (const i of [ixs].flat()) if (i.data[0] === 0 && i.data.length === 232 && this.data(i.keys[0].pubkey).readUInt32LE(0) === 1129466960) this.patch(i.keys[0].pubkey, (b) => {
        b[7] = 7;
      });
    }
    return s3;
  }
  must(ixs, signers = []) {
    const s3 = this.send(ixs, signers);
    if (!s3.ok && process.env.SOFT === "1") return s3;
    if (!s3.ok) throw new Error(`refused with ${s3.code}
${s3.logs.join("\n")}`);
    return s3;
  }
  /** `code`: a custom error, a name of the runtime, or null for any refusal by a program. No account of the instructions may change. */
  refused(id, ixs, signers, code, why = "") {
    const keys = [ixs].flat().flatMap((i) => i.keys).filter((k) => k.isWritable && !k.pubkey.equals(this.payer.publicKey)).map((k) => k.pubkey);
    const before2 = keys.map((k) => this.get(k)), s3 = this.send(ixs, signers), after = keys.map((k) => this.get(k));
    const same2 = before2.every((b, i) => b === null === (after[i] === null) && (!b || b.data.equals(after[i].data) && b.lamports === after[i].lamports));
    return check(id, !s3.ok && same2 && (code === null ? s3.code !== null : s3.code === code), `${why}: ${s3.ok ? "LANDED" : `refused with ${s3.code}`} (want ${code ?? "a refusal"})${same2 ? "" : ", an account changed"}${s3.ok || s3.code === code || code === null ? "" : `
${s3.logs.slice(-6).join("\n")}`}`);
  }
  // ---- Core ----
  ix(data, keys) {
    return new TransactionInstruction2({ programId: this.core, keys, data: Buffer.from(data) });
  }
  /** A zeroed account of a program, made without a transaction. */
  fresh(owner, size) {
    const k = Keypair.generate();
    this.set(k.publicKey, Buffer.alloc(size), owner);
    return k;
  }
  closed = false;
  refusedOwners = [];
  openDex;
  newDex() {
    if (this.closed && !this.openDex) {
      this.openDexNew();
      this.openDex = { dex: this.dex, vault: this.vault };
    }
    if (this.closed) {
      this.program(RC_ID, OURS_DIR, "risk_controller.so");
      const ixs = makeDexIxs(RC_ID, { percolator: this.core, mint: this.mint, payer: this.payer.publicKey, tokenProgram: TOKEN, lamports: Number(this.svm.minimumBalanceForRentExemption(BigInt(DEX_SIZE))) });
      this.must(ixs);
      const d = deriveClosedDex(RC_ID, this.core, this.mint);
      this.dex = d;
      this.vault = PublicKey2.findProgramAddressSync([Buffer.from("dvlt"), d.toBuffer()], this.core)[0];
      this.markets = [];
      this.portfolios = [];
      return;
    }
    this.openDexNew();
  }
  openDexNew() {
    const d = this.fresh(this.core, DEX_SIZE);
    this.dex = d.publicKey;
    this.vault = PublicKey2.findProgramAddressSync([Buffer.from("dvlt"), d.publicKey.toBuffer()], this.core)[0];
    this.markets = [];
    this.portfolios = [];
    this.must(this.ix([0, 0], [w2(d.publicKey, true), w2(this.payer.publicKey, true), r2(this.mint), w2(this.vault), r2(TOKEN), r2(SystemProgram2.programId)]), [d]);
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
      insurance: PublicKey2.default,
      buffer: PublicKey2.default,
      rentTo: this.admin.publicKey,
      ...o
    };
  }
  createMarketIx(market, oracle, t, dex2 = this.dex) {
    const d = Buffer.concat([
      Buffer.from([2]),
      ...[t.im, t.mm, t.liqFee, t.tradeFee, t.maxMove, t.maxOi, t.maxStaleness, t.minMm, t.fundingCfg, t.maxFront].map(le),
      ...[t.reward, t.insurance, t.buffer, t.rentTo].map((k) => k.toBuffer())
    ]);
    return this.ix(d, [w2(dex2), w2(market, true), r2(this.mint), r2(oracle)]);
  }
  market(oracle, o = {}, k = this.fresh(this.core, MARKET_SIZE)) {
    if (!this.get(k.publicKey)) this.set(k.publicKey, Buffer.alloc(MARKET_SIZE), this.core);
    this.must(this.createMarketIx(k.publicKey, oracle, this.terms(o)), [k]);
    this.markets.push(k.publicKey);
    return k.publicKey;
  }
  of(m, f2) {
    return num(this.data(m), MKT[f2]);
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
    if (this.closed) {
      const no2 = this.send(this.ix([5], [r2(this.dex), w2(p2.publicKey, true), r2(kp.publicKey, true)]), [p2, kp]);
      if (no2.ok) throw new Error("AN ORDINARY WALLET IS IN THE CLOSED DEX");
      this.refusedOwners.push(no2.code);
      const was = [this.dex, this.vault];
      this.dex = this.openDex.dex;
      this.vault = this.openDex.vault;
      try {
        this.must(this.ix([5], [r2(this.dex), w2(p2.publicKey, true), r2(kp.publicKey, true)]), [p2, kp]);
        if (money > 0n) this.must(this.payIx(6, p2.publicKey, kp.publicKey, tok, money), [kp]);
      } finally {
        [this.dex, this.vault] = was;
      }
      return { kp, tok, pfl: p2.publicKey };
    }
    this.must(this.ix([5], [r2(this.dex), w2(p2.publicKey, true), r2(kp.publicKey, true)]), [p2, kp]);
    this.portfolios.push(p2.publicKey);
    const o = { kp, tok, pfl: p2.publicKey };
    if (money > 0n) this.must(this.payIx(6, o.pfl, kp.publicKey, tok, money), [kp]);
    return o;
  }
  payIx(op, place2, who2, tok, amount) {
    return this.ix(Buffer.concat([Buffer.from([op]), le(amount)]), [r2(this.dex), w2(place2), r2(who2, true), w2(tok), r2(this.mint), w2(this.vault), r2(TOKEN)]);
  }
  donate(op, market, amount) {
    const k = Keypair.generate();
    this.must(this.payIx(op, market, k.publicKey, this.token(k.publicKey, amount), amount), [k]);
  }
  legs(pfl) {
    const b = this.data(pfl), n = sizeOf(LEG), at2 = sizeOf(PFL);
    return Array.from({ length: 8 }, (_, i) => b.subarray(at2 + i * n, at2 + (i + 1) * n));
  }
  leg(pfl, m) {
    return this.legs(pfl).findIndex((l) => l[LEG.active.at] !== 0 && key(l, LEG.market).equals(m));
  }
  marketsOf(pfl) {
    return this.markets.filter((m) => this.leg(pfl, m) >= 0);
  }
  /** Op 11: `buyer` buys `units` from `seller` in one market. Price 0 is the mark. `reduce`: both only make their position smaller. */
  tradeIx(m, buyer, seller, units2, price2 = 0n, reduce = false) {
    const theirs = [...this.marketsOf(buyer.pfl), ...this.marketsOf(seller.pfl), m], all2 = this.markets.filter((x) => theirs.some((y) => y.equals(x)));
    const d = [Buffer.from([11])];
    for (const x of all2) d.push(Buffer.from([reduce ? 1 : 0, reduce ? 1 : 0]), le(x.equals(m) ? units2 : 0n), le(x.equals(m) ? price2 : 0n));
    return this.ix(Buffer.concat(d), [r2(this.dex), w2(buyer.pfl), w2(seller.pfl), r2(buyer.kp.publicKey, true), r2(seller.kp.publicKey, true), ...all2.map((x) => w2(x))]);
  }
  trade(m, buyer, seller, units2, price2 = 0n, reduce = false) {
    return this.must(this.tradeIx(m, buyer, seller, units2, price2, reduce), [buyer.kp, seller.kp]);
  }
  refreshIx(o) {
    return this.ix([10], [r2(this.dex), w2(o.pfl), ...this.marketsOf(o.pfl).map((m) => w2(m))]);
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
    return this.ix([14], [w2(m)]);
  }
  resolveIx(m) {
    return this.ix([16], [w2(m)]);
  }
  clearIx(m, pfl) {
    return this.ix([13], [w2(m), w2(pfl)]);
  }
  claimIx(m, pfl) {
    return this.ix([17, this.leg(pfl, m)], [w2(m), w2(pfl)]);
  }
  closeMarketIx(m, to) {
    return this.ix([26], [w2(m), w2(to)]);
  }
  /** The money in the vault is exactly what portfolios and markets say. */
  conserved() {
    const p2 = this.portfolios.reduce((a, k) => {
      const b = this.data(k);
      return a + num(b, PFL.capital) + num(b, PFL.totalLockedMm);
    }, 0n);
    const m = this.markets.filter((k) => this.get(k)).reduce((a, k) => a + ["realizedPool", "insurance", "rewardAccrued", "buffer"].reduce((x, f2) => x + this.of(k, f2), 0n), 0n);
    return this.balance(this.vault) === p2 + m;
  }
};
function mainnetFeatures() {
  const f2 = new FeatureSet(), on = f2.getActiveFeatures();
  for (const id of on) f2.deactivate(id);
  for (const line of fs.readFileSync(path.join(HERE, "../../tools/live-svm/features/mainnet.txt"), "utf8").split("\n")) {
    const id = /^([1-9A-HJ-NP-Za-km-z]{32,44})\b/.exec(line)?.[1];
    if (id) f2.activate(new PublicKey2(id).toBytes(), 0n);
  }
  return f2;
}
function errorOf(res) {
  const e = res.err();
  let x = e;
  if (typeof e?.err === "function") x = e.err();
  if (typeof x?.code === "number") return x.code;
  const text = String(res.toString()), m = /Custom\((\d+)\)/.exec(text);
  if (m) return Number(m[1]);
  const n = /InstructionError\(\s*\d+,\s*(\w+)/.exec(text.replace(/\s+/g, " "));
  return n ? n[1] : text.slice(0, 200);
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
var withKey = (ix, at2, k) => new TransactionInstruction2({ programId: ix.programId, data: ix.data, keys: ix.keys.map((a, i) => i === at2 ? { ...a, pubkey: k } : a) });

// client/feedrelay.ts
import { PublicKey as PublicKey4, TransactionInstruction as TransactionInstruction3, SystemProgram as SystemProgram3 } from "@solana/web3.js";

// core2/bytes.ts
import { PublicKey as PublicKey3 } from "@solana/web3.js";
var view = (b) => new DataView(b.buffer, b.byteOffset, b.byteLength);
var u8 = (b, o) => view(b).getUint8(o);
var u16 = (b, o) => view(b).getUint16(o, true);
var u32 = (b, o) => view(b).getUint32(o, true);
var u642 = (b, o) => view(b).getBigUint64(o, true);
var i64 = (b, o) => view(b).getBigInt64(o, true);
var pk = (b, o) => new PublicKey3(b.slice(o, o + 32));
var isZero = (b, o, n = 32) => {
  if (o < 0 || o + n > b.length) throw new RangeError(`bytes ${o}..${o + n} of ${b.length}`);
  return b.subarray(o, o + n).every((x) => x === 0);
};
function expectAccount(b, magic, size, what) {
  if (b.length !== size) throw new Error(`${what}: account has ${b.length} bytes, expected ${size}`);
  if (u32(b, 0) !== magic) throw new Error(`${what}: wrong account marker 0x${u32(b, 0).toString(16)}`);
}
function pack(...fields) {
  const parts = fields.map((f2) => {
    if ("u8" in f2) {
      if (!Number.isInteger(f2.u8) || f2.u8 < 0 || f2.u8 > 255) throw new RangeError(`not a byte: ${f2.u8}`);
      return Uint8Array.of(f2.u8);
    }
    if ("u16" in f2) {
      if (!Number.isInteger(f2.u16) || f2.u16 < 0 || f2.u16 > 65535) throw new RangeError(`not a u16: ${f2.u16}`);
      const a = new Uint8Array(2);
      view(a).setUint16(0, f2.u16, true);
      return a;
    }
    if ("u64" in f2) {
      if (typeof f2.u64 !== "bigint" || f2.u64 < 0n || f2.u64 >= 1n << 64n) throw new RangeError(`not a u64: ${String(f2.u64)}`);
      const a = new Uint8Array(8);
      view(a).setBigUint64(0, f2.u64, true);
      return a;
    }
    if ("key" in f2) return f2.key ? f2.key.toBytes() : new Uint8Array(32);
    if ("bytes" in f2) return f2.bytes;
    return new Uint8Array(f2.zero);
  });
  const out2 = Buffer.alloc(parts.reduce((n, p2) => n + p2.length, 0));
  let at2 = 0;
  for (const p2 of parts) {
    out2.set(p2, at2);
    at2 += p2.length;
  }
  return out2;
}

// client/feedrelay.ts
var w3 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r3 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var le16 = (v) => [{ u8: v % 256 }, { u8: Math.floor(v / 256) }];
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
var deriveRelayRoot = (relayProgram) => PublicKey4.findProgramAddressSync([ROOT_SEED], relayProgram);
var BPF_UPGRADEABLE = new PublicKey4("BPFLoaderUpgradeab1e11111111111111111111111");
var programDataOf = (prog) => PublicKey4.findProgramAddressSync([prog.toBuffer()], BPF_UPGRADEABLE)[0];
function derivePushFeed(pushProg, shard, feedId) {
  const sh = pack(...le16(shard));
  return PublicKey4.findProgramAddressSync([sh, feedId], pushProg);
}
function deriveRelayPda(relayProgram, cfg) {
  return PublicKey4.findProgramAddressSync([RELAY_SEED, cfg.toBuffer()], relayProgram);
}
function initRelay(rp, a) {
  const p2 = a.params;
  if (p2.feedId && p2.feedId.length !== 32) throw new Error("feedId must be 32 bytes");
  const bump = p2.pdaBump ?? (p2.mode === 1 ? deriveRelayPda(rp, a.cfg)[1] : 0);
  const d = pack(
    { u8: 0 },
    { u8: p2.sourceType },
    { u8: p2.mode },
    { u8: bump },
    { zero: 4 },
    { u64: p2.maxSourceAge },
    { u64: p2.maxConfBps },
    { bytes: p2.feedId ?? new Uint8Array(32) },
    { u64: p2.ewmaAlphaBps ?? 0n },
    { u64: p2.ewmaMaxDevBps ?? 0n },
    { u64: p2.multBps ?? 0n },
    { u64: p2.minFundDt ?? DEFAULT_MIN_FUND_DT },
    { u8: p2.rootIdx ?? 0 },
    { zero: 7 }
  );
  return new TransactionInstruction3({
    programId: rp,
    keys: [w3(a.cfg, true), r3(a.percolator), r3(a.source), r3(a.guardian), p2.mode === 0 ? w3(a.feedOrMarket, true) : r3(a.feedOrMarket), r3(a.root ?? deriveRelayRoot(rp)[0])],
    data: d
  });
}
function push(rp, a) {
  return new TransactionInstruction3({ programId: rp, keys: [w3(a.cfg), w3(a.feed), r3(a.source), r3(a.root ?? deriveRelayRoot(rp)[0])], data: Buffer.from([1]) });
}
function setHalt(rp, a) {
  return new TransactionInstruction3({ programId: rp, keys: [w3(a.cfg), r3(a.guardian, true)], data: Buffer.from([2, a.halt ? 1 : 0]) });
}
function crank(rp, a) {
  return new TransactionInstruction3({
    programId: rp,
    keys: [w3(a.cfg), w3(a.market), r3(a.source), r3(a.relayPda), r3(a.percolator), r3(a.root ?? deriveRelayRoot(rp)[0])],
    data: Buffer.from([3])
  });
}
function initRoot(rp, a) {
  const d = Buffer.alloc(168);
  d.writeUInt8(4, 0);
  a.registrar.toBuffer().copy(d, 8);
  (a.pythPushProg ?? PublicKey4.default).toBuffer().copy(d, 40);
  (a.ownerPyth ?? PublicKey4.default).toBuffer().copy(d, 72);
  (a.ownerChainlink ?? PublicKey4.default).toBuffer().copy(d, 104);
  (a.ownerSwitchboard ?? PublicKey4.default).toBuffer().copy(d, 136);
  return new TransactionInstruction3({ programId: rp, keys: [w3(a.root ?? deriveRelayRoot(rp)[0]), w3(a.authority, true), r3(SystemProgram3.programId), r3(rp), r3(a.programData ?? programDataOf(rp))], data: d });
}
function registerSource(rp, a) {
  const d = pack({ u8: 5 }, { u8: a.sourceType }, ...le16(a.shard ?? 0), { u8: a.bump ?? 0 });
  return new TransactionInstruction3({ programId: rp, keys: [w3(a.root ?? deriveRelayRoot(rp)[0]), r3(a.registrar, true), r3(a.source)], data: d });
}
function setPush(rp, a) {
  const d = pack({ u8: 7 }, { zero: 7 }, { key: a.pushProg }, { key: a.pushSet });
  return new TransactionInstruction3({ programId: rp, keys: [w3(a.root ?? deriveRelayRoot(rp)[0]), r3(a.registrar, true)], data: d });
}
var u643 = (b, o) => b.readBigUInt64LE(o);
var pk2 = (b, o) => new PublicKey4(b.subarray(o, o + 32));
function parseRelayCfg(b) {
  if (b.length !== RELAY_CFG_SIZE || b.readUInt32LE(0) !== 1498174022) throw new Error("not a RelayCfg");
  return {
    version: b[4],
    sourceType: b[5],
    mode: b[6],
    halt: b[7],
    percolator: pk2(b, 8),
    feed: pk2(b, 40),
    sourceAccount: pk2(b, 72),
    sourceOwner: pk2(b, 104),
    sourceFeedId: b.subarray(136, 168),
    guardian: pk2(b, 168),
    maxSourceAge: u643(b, 200),
    maxConfBps: u643(b, 208),
    lastPushSlot: u643(b, 216),
    pushCount: u643(b, 224),
    market: pk2(b, 232),
    marketId: u643(b, 264),
    pdaBump: b[272],
    ewmaAlphaBps: u643(b, 280),
    ewmaMaxDevBps: u643(b, 288),
    ewmaPrice: u643(b, 296),
    multBps: u643(b, 304),
    minFundDt: u643(b, 312),
    crankCount: u643(b, 320),
    /** running total, K units (1/10,000 price unit) */
    cumFundK: u643(b, 328),
    /** mode 1: the carry numerator over `FUND_CARRY_DEN` (fix round 2) and its direction (`carrySign`). */
    fundCarry: u643(b, 336),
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
  registerIx(s3, by = this.registrar.publicKey) {
    return registerSource(this.relay, { registrar: by, source: s3.key, sourceType: SOURCE_PYTH_V2, shard: s3.shard, bump: s3.bump });
  }
  unregistered(tag2, price2 = 100000000n, shard = 0) {
    const feedId = Buffer.alloc(32, tag2), [key3, bump] = derivePushFeed(this.pushProg, shard, feedId), s3 = { key: key3, feedId, shard, bump, idx: -1 };
    this.post(s3, price2);
    return s3;
  }
  source(tag2, price2 = 100000000n, shard = 0) {
    const s3 = this.unregistered(tag2, price2, shard);
    this.must(this.registerIx(s3), [this.registrar]);
    s3.idx = this.sources.length;
    this.sources.push(s3);
    return s3;
  }
  /** the publisher writes a price now */
  post(s3, price2, o = {}) {
    this.set(s3.key, pythBytes({ feedId: o.feedId ?? s3.feedId, price: price2, conf: o.conf ?? price2 * 4n / 10000n, ts: o.ts ?? this.ts, slot: o.slot ?? this.slot, expo: o.expo, full: o.full }), o.owner ?? this.pythOwner, 5e6);
  }
  params(s3, o = {}) {
    return { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 200n, feedId: s3.feedId, multBps: 10000n, minFundDt: 1n, rootIdx: s3.idx, ...o };
  }
  relayIx(cfg, slot4, s3, o = {}) {
    return initRelay(this.relay, { cfg, percolator: this.core, source: s3.key, guardian: this.guardian.publicKey, feedOrMarket: slot4, params: this.params(s3, { pdaBump: deriveRelayPda(this.relay, cfg)[1], ...o }) });
  }
  /** a market whose prices come from a mode 1 relay on `s`; no price yet */
  relayMarket(s3, terms = {}, o = {}) {
    const c = this.fresh(this.relay, RELAY_CFG_SIZE), [pda] = deriveRelayPda(this.relay, c.publicKey), market = this.market(pda, terms);
    this.must(this.relayIx(c.publicKey, market, s3, o), [c]);
    return { cfg: c.publicKey, pda, market, src: s3 };
  }
  crankIx(x) {
    return crank(this.relay, { cfg: x.cfg, market: x.market, source: x.src.key, relayPda: x.pda, percolator: this.core });
  }
  /** the publisher posts, and anybody cranks */
  crankAt(x, price2) {
    this.post(x.src, price2);
    return this.must(this.crankIx(x));
  }
  cfg(x) {
    return parseRelayCfg(this.data(x.cfg));
  }
  haltIx(cfg, halt, by = this.guardian.publicKey) {
    return setHalt(this.relay, { cfg, guardian: by, halt });
  }
  /** a mode 0 relay: this program publishes a Custom FEED */
  feedRelay(s3, o = {}) {
    const c = this.fresh(this.relay, RELAY_CFG_SIZE), f2 = this.fresh(this.relay, FEED_SIZE);
    this.must(this.relayIx(c.publicKey, f2.publicKey, s3, { mode: 0, ...o }), [c, f2]);
    return { cfg: c.publicKey, feed: f2.publicKey, src: s3 };
  }
  pushIx(x) {
    return push(this.relay, { cfg: x.cfg, feed: x.feed, source: x.src.key });
  }
  // ---- Toly's OracleAdapter ----
  oracleAuth(adapterCfg) {
    return PublicKey5.findProgramAddressSync([Buffer.from("orac"), adapterCfg.toBuffer()], this.adapter)[0];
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
    return new TransactionInstruction4({ programId: this.adapter, data: d, keys: [w2(cfg, true), r2(this.oracleAuth(cfg)), r2(this.core), r2(market), r2(base.key), ...o.quote ? [r2(o.quote.key)] : []] });
  }
  recordIx(cfg, feed, type, quote2 = false) {
    return new TransactionInstruction4({ programId: this.adapter, data: Buffer.from([2, type + (quote2 ? 4 : 0)]), keys: [w2(cfg), r2(feed)] });
  }
  adapterCrankIx(cfg, market) {
    return new TransactionInstruction4({ programId: this.adapter, data: Buffer.from([1]), keys: [r2(cfg), w2(market), r2(this.oracleAuth(cfg)), r2(this.core)] });
  }
  createIx(k, owner, size, from = this.payer.publicKey) {
    return SystemProgram4.createAccount({ fromPubkey: from, newAccountPubkey: k, lamports: (size + 128) * 6960, space: size, programId: owner });
  }
};

// client/launcher.ts
import { PublicKey as PublicKey6, TransactionInstruction as TransactionInstruction5 } from "@solana/web3.js";
var i642 = (b, o) => new DataView(b.buffer, b.byteOffset, b.byteLength).getBigInt64(o, true);
var w4 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r4 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var LAUNCHER_CFG_SIZE = 544;
var FEED_REGISTRY_SIZE = 11328;
var FEED_TYPE = { pyth: 1, chainlink: 2, switchboard: 3 };
var MARKET_RECORD_SIZE = 272;
var MARKET_SIZE2 = 424;
var PYTH_PUSH_PROGRAM = new PublicKey6("pythWSnswVUd12oZpeFP8e9CVaEqJg25g1Vtc2biRsT");
var PYTH_RECEIVER = new PublicKey6("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
var CANON_MARK = { minStaleness: 300n, maxStaleness: 1500n, minMoveBps: 2n, maxMoveBps: 100n, maxFund8hBps: 100n, maxFundStepBps: 5n };
var BPF_UPGRADEABLE_LOADER = new PublicKey6("BPFLoaderUpgradeab1e11111111111111111111111");
var SPLIT_SEED = Buffer.from("lspl");
var CANON_LIVE = {
  maxMarkAge: 150n,
  maxMark: 500000000000n,
  /** v10 r8: Launcher.lean CANON_MAX_MARK_DEV_BPS (bps of the source price) */
  maxMarkDevBps: 200n
};
var MAX_PRICE = 1000000000000n;
function deriveSplitPda(launcher, record) {
  return PublicKey6.findProgramAddressSync([SPLIT_SEED, record.toBuffer()], launcher);
}
function deriveProgramData(lp) {
  return PublicKey6.findProgramAddressSync([lp.toBuffer()], BPF_UPGRADEABLE_LOADER)[0];
}
function deriveBufferPool(insuranceModule, market, cooldown, delay) {
  const n = Buffer.alloc(16);
  n.writeBigUInt64LE(cooldown, 0);
  n.writeBigUInt64LE(delay, 8);
  return PublicKey6.findProgramAddressSync([Buffer.from("bufp"), market.toBuffer(), n.subarray(0, 8), n.subarray(8, 16)], insuranceModule);
}
function initLauncher(lp, a) {
  const d = Buffer.alloc(240);
  [a.protocolBps, a.bufferBps, a.minTradeFeeBps, a.bufCooldown, a.bufDelay].forEach((v, i) => d.writeBigUInt64LE(v, 8 + 8 * i));
  if (a.feedOwners.length > 3) throw new Error("initLauncher: feedOwners length above 3");
  a.feedOwners.forEach((k, i) => k.toBuffer().copy(d, 48 + 32 * i));
  a.gateCfg?.toBuffer().copy(d, 144);
  a.feedRelay?.toBuffer().copy(d, 176);
  a.pythPushProg?.toBuffer().copy(d, 208);
  return new TransactionInstruction5({
    programId: lp,
    keys: [
      w4(a.cfg, true),
      r4(a.percolator),
      r4(a.dex),
      r4(a.protocolOwner),
      r4(a.insuranceModule),
      r4(a.oracleAdapter),
      r4(lp),
      r4(deriveProgramData(lp)),
      r4(a.authority, true),
      w4(a.registry, true)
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
  (p2.insuranceAuth ?? PublicKey6.default).toBuffer().copy(d, 80);
  (p2.bufferAuth ?? PublicKey6.default).toBuffer().copy(d, 112);
  return new TransactionInstruction5({
    programId: lp,
    keys: [
      w4(a.cfg),
      w4(a.record, true),
      r4(a.creator, true),
      r4(a.percolator),
      w4(a.dex),
      w4(a.market, true),
      r4(a.mint),
      r4(a.oracleAuth),
      r4(a.splitPda),
      ...a.gate ? [r4(a.gate.gateProg), r4(a.gate.gateCfg), w4(a.gate.permit)] : []
    ],
    data: d
  });
}
function distribute(lp, a) {
  return new TransactionInstruction5({
    programId: lp,
    keys: [
      r4(a.cfg),
      w4(a.record),
      r4(a.percolator),
      r4(a.dex),
      w4(a.market),
      r4(a.splitPda),
      r4(a.mint),
      w4(a.dexVault),
      w4(a.protocolTok),
      w4(a.creatorTok),
      r4(a.tokenProgram),
      w4(a.bufTok),
      r4(a.bufPool)
    ],
    data: Buffer.from([2])
  });
}
var u82 = (v, what) => {
  if (!Number.isInteger(v) || v < 0 || v > 255) throw new Error(`${what} must be 0..255, got ${v}`);
  return v;
};
function activate(lp, a) {
  if (a.legs.length < 1 || a.legs.length > 2) throw new Error("activate: 1 or 2 legs");
  return new TransactionInstruction5({
    programId: lp,
    keys: [r4(a.cfg), w4(a.record), r4(a.market), r4(a.adapterCfg), r4(a.bufPool), r4(a.registry), ...a.legs.map((l) => r4(l.feed))],
    data: Buffer.from([3, u82(a.legs[0].idx, "activate: idx"), u82(a.legs[1]?.idx ?? 0, "activate: idx")])
  });
}
function registerFeed(lp, a) {
  const d = Buffer.alloc(5);
  d.writeUInt8(5, 0);
  d.writeUInt8(a.feedType, 1);
  d.writeUInt16LE(a.shard ?? 0, 2);
  d.writeUInt8(a.bump ?? 0, 4);
  return new TransactionInstruction5({ programId: lp, keys: [r4(a.cfg), w4(a.registry), r4(a.protocolOwner, true), r4(a.feed)], data: d });
}
function unverify(lp, a) {
  return new TransactionInstruction5({
    programId: lp,
    keys: [r4(a.cfg), w4(a.record), r4(a.oracleCfg), r4(a.registry), ...a.legs.map((l) => r4(l.feed))],
    data: Buffer.from([7, u82(a.legs[0].idx, "unverify: idx"), u82(a.legs[1]?.idx ?? 0, "unverify: idx")])
  });
}
function unverifyMark(lp, a) {
  return new TransactionInstruction5({ programId: lp, keys: [r4(a.cfg), w4(a.record), r4(a.market)], data: Buffer.from([9]) });
}
function unverifyMarkDeviation(lp, a) {
  return new TransactionInstruction5({ programId: lp, keys: [r4(a.cfg), w4(a.record), r4(a.market), r4(a.oracleCfg), ...a.feeds.map((f2) => r4(f2))], data: Buffer.from([9]) });
}
function markBandOk(mark2, spot) {
  if (mark2 > MAX_PRICE || spot > MAX_PRICE) return false;
  const d = mark2 >= spot ? mark2 - spot : spot - mark2;
  return d * 10000n <= CANON_LIVE.maxMarkDevBps * spot;
}
var DISC_PYTH_V2 = 0xcdf47e9d6323f122n;
function pythLegE6(f2, pin, maxAge, maxConfBps, curTs, curSlot) {
  if (!f2.key.equals(pin.key)) return `leg ${f2.key.toBase58()} is not the pinned feed ${pin.key.toBase58()}`;
  if (!f2.owner.equals(pin.owner)) return `leg ${f2.key.toBase58()} owner ${f2.owner.toBase58()} is not the pinned owner`;
  const b = f2.data;
  if (b.length < 133 || b.readBigUInt64LE(0) !== DISC_PYTH_V2 || b[40] !== 1) return `leg ${f2.key.toBase58()} fails the Full PriceUpdateV2 read (data under 133 bytes, discriminator, or verification level not Full)`;
  if (pin.feedId && !b.subarray(41, 73).equals(pin.feedId)) return `leg ${f2.key.toBase58()} has another feed id`;
  const price2 = i642(b, 73), conf = b.readBigUInt64LE(81), expo = b.readInt32LE(89), pub2 = i642(b, 93), posted = b.readBigUInt64LE(125);
  if (price2 <= 0n) return `leg ${f2.key.toBase58()} price <= 0`;
  const fresh2 = pub2 >= 0n && curTs >= 0n && (curTs >= pub2 && curTs - pub2 <= maxAge || pub2 > curTs && pub2 - curTs <= 30n) && posted <= curSlot;
  if (!fresh2) return `leg ${f2.key.toBase58()} fails the freshness clause (publishTime ${pub2}, now ${curTs}, max age ${maxAge} s, postedSlot ${posted}, slot ${curSlot})`;
  let pE6, cE6;
  if (expo < 0) {
    const n = -expo;
    if (n > 18) return "bad exponent";
    if (n >= 6) {
      const d = 10n ** BigInt(n - 6);
      pE6 = BigInt.asUintN(64, price2) / d;
      cE6 = conf / d + (conf % d !== 0n ? 1n : 0n);
    } else {
      const m = 10n ** BigInt(6 - n);
      pE6 = price2 * m;
      cE6 = conf * m;
    }
  } else {
    if (expo > 6) return "bad exponent";
    const m = 10n ** BigInt(expo + 6);
    pE6 = price2 * m;
    cE6 = conf * m;
  }
  if (pE6 <= 0n || pE6 > MAX_PRICE) return `leg ${f2.key.toBase58()} price ${pE6} outside (0, MAX_PRICE]`;
  if (cE6 > pE6 * maxConfBps / 10000n) return `leg ${f2.key.toBase58()} confidence ${cE6} wider than ${maxConfBps} bps of ${pE6}`;
  return pE6;
}
function oracleSpotChecked(oracleClass, cfgData, feeds, curTs, curSlot) {
  if (oracleClass === 1) {
    if (cfgData.length < 216 || cfgData[5] !== FEED_TYPE.pyth) return "relay cfg is under 216 bytes or its source type is not Pyth";
    if (cfgData[7] !== 0) return "relay halt byte is nonzero (FeedRelay CfgOff.halt @7)";
    if (!feeds[0]) return "relay source account not supplied";
    return pythLegE6(feeds[0], { key: pk3(cfgData, 72), owner: pk3(cfgData, 104), feedId: Buffer.from(cfgData.subarray(136, 168)) }, u644(cfgData, 200), u644(cfgData, 208), curTs, curSlot);
  }
  if (cfgData.length < 432) return "adapter cfg is under 432 bytes";
  const flags = cfgData[7], maxAge = u644(cfgData, 104), maxConf = u644(cfgData, 112);
  if (cfgData[5] !== FEED_TYPE.pyth) return "adapter base leg is not Pyth";
  if (!feeds[0]) return "adapter base feed account not supplied";
  const base = pythLegE6(feeds[0], { key: pk3(cfgData, 72), owner: pk3(cfgData, 128), feedId: flags & 2 ? Buffer.from(cfgData.subarray(160, 192)) : null }, maxAge, maxConf, curTs, curSlot);
  if (typeof base === "string" || (flags & 1) === 0) return base;
  if (cfgData[6] !== FEED_TYPE.pyth) return "adapter quote leg is not Pyth";
  if (!feeds[1]) return "adapter quote feed account not supplied";
  const q2 = pythLegE6(feeds[1], { key: pk3(cfgData, 192), owner: pk3(cfgData, 224), feedId: flags & 4 ? Buffer.from(cfgData.subarray(256, 288)) : null }, maxAge, maxConf, curTs, curSlot);
  if (typeof q2 === "string") return q2;
  const r9 = base * 1000000n / q2;
  return r9 > 0n && r9 <= MAX_PRICE ? r9 : `ratio ${r9} outside (0, MAX_PRICE]`;
}
function markHeadroomOk(mark2, maxMoveBps) {
  return mark2 * (maxMoveBps >> 1n) / 10000n >= 2n;
}
function markAgeLimit(oracleClass, maxStaleness) {
  return oracleClass === 1 ? maxStaleness - (maxStaleness >> 4n) : CANON_LIVE.maxMarkAge;
}
function markLive(status2, mark2, maxMoveBps, curSlot, lastOracleSlot, oracleClass = 0, maxStaleness = 0n) {
  const age = curSlot >= lastOracleSlot ? curSlot - lastOracleSlot : 0n, lim = markAgeLimit(oracleClass, maxStaleness);
  if (status2 !== 0) return `Core market status ${status2} is not ACTIVE`;
  if (age > lim) return `mark age ${age} slots exceeds the markAgeLimit ${lim}`;
  if (mark2 > CANON_LIVE.maxMark) return `mark ${mark2} above CANON_LIVE.maxMark ${CANON_LIVE.maxMark}`;
  if (maxMoveBps > CANON_MARK.maxMoveBps) return `maxMoveBps ${maxMoveBps} above canonical`;
  if (!markHeadroomOk(mark2, maxMoveBps)) return "clamp-resolution headroom: Core's halved step is below 2";
  return null;
}
function parseFeedRegistry(b) {
  if (b.length !== FEED_REGISTRY_SIZE || b.readUInt32LE(0) !== 1380338768) throw new Error("not a FeedRegistry");
  const count = Number(b.readBigUInt64LE(8)), entries = [];
  if (64 + 176 * count > b.length) throw new Error(`not a FeedRegistry: it counts ${count} feeds, more than fit`);
  for (let i = 0; i < count; i++) {
    const o = 64 + 176 * i;
    entries.push({
      idx: i,
      feed: pk3(b, o),
      owner: pk3(b, o + 32),
      feedId: Buffer.from(b.subarray(o + 64, o + 96)),
      ctl1: pk3(b, o + 96),
      ctl2: Buffer.from(b.subarray(o + 128, o + 160)),
      feedType: b[o + 160],
      status: b[o + 161],
      shard: b.readUInt16LE(o + 162),
      regSlot: b.readBigUInt64LE(o + 168)
    });
  }
  return { version: b[4], count, cfg: pk3(b, 16), entries };
}
var u644 = (b, o) => b.readBigUInt64LE(o);
var pk3 = (b, o) => new PublicKey6(b.subarray(o, o + 32));
function parseLauncherCfg(b) {
  if (b.length !== LAUNCHER_CFG_SIZE || b.readUInt32LE(0) !== 1178815568) throw new Error("not a LauncherCfg");
  return {
    version: b[4],
    feedRegistry: pk3(b, 472),
    pythPushProg: pk3(b, 504),
    percolator: pk3(b, 8),
    dex: pk3(b, 40),
    quoteMint: pk3(b, 72),
    protocolOwner: pk3(b, 104),
    insuranceModule: pk3(b, 136),
    oracleAdapter: pk3(b, 168),
    protocolBps: u644(b, 200),
    bufferBps: u644(b, 208),
    minTradeFeeBps: u644(b, 216),
    bufCooldown: u644(b, 224),
    bufDelay: u644(b, 232),
    marketCount: u644(b, 240),
    feedOwners: [pk3(b, 248), pk3(b, 280), pk3(b, 312)],
    betaGate: pk3(b, 344),
    feedRelay: pk3(b, 376)
  };
}
function parseMarketRecord(b) {
  if (b.length !== MARKET_RECORD_SIZE || b.readUInt32LE(0) !== 1380797520) throw new Error("not a MarketRecord");
  return {
    splitBump: b[4],
    verified: b[5],
    oracleClass: b[6],
    oracleBump: b[7],
    cfg: pk3(b, 8),
    market: pk3(b, 40),
    creator: pk3(b, 72),
    marketId: u644(b, 104),
    protocolBps: u644(b, 112),
    cumProtocol: u644(b, 120),
    cumCreator: u644(b, 128),
    distributions: u644(b, 136),
    launchSlot: u644(b, 144),
    tradeFeeBps: u644(b, 152),
    bufferBps: u644(b, 160),
    cumBuffer: u644(b, 168),
    adapterCfg: pk3(b, 176)
  };
}
function isOurMarket(a) {
  const no2 = (why2, launchedByUs = false, verified2 = false) => ({ ours: false, launchedByUs, verified: verified2, listable: false, why: why2 });
  if (!a.recordOwner.equals(a.launcherId)) return no2("record not owned by our launcher program");
  if (a.recordData.length !== MARKET_RECORD_SIZE) return no2("not a MarketRecord");
  let rec;
  try {
    rec = parseMarketRecord(a.recordData);
  } catch {
    return no2("not a MarketRecord");
  }
  if (!a.canonicalCfgs.some((c) => c.equals(rec.cfg))) return no2("cfg is not a canonical launcher cfg");
  if (!rec.market.equals(a.market)) return no2("record is for another market");
  const verified = rec.verified === 1 || rec.verified === 2;
  if (!verified) return no2("record.verified is not 1 or 2", true, false);
  if (!a.registryData || !a.oracleCfgData) return no2("registry or oracle cfg not supplied: leg liveness not checked", true, true);
  let reg;
  try {
    reg = parseFeedRegistry(a.registryData);
  } catch {
    return no2("not a FeedRegistry", true, true);
  }
  if (!reg.cfg.equals(rec.cfg)) return no2("registry belongs to another cfg", true, true);
  const o = a.oracleCfgData, legs = [];
  if (rec.oracleClass === 1) legs.push(pk3(o, 72));
  else {
    legs.push(pk3(o, 72));
    if ((o[7] & 1) !== 0) legs.push(pk3(o, 192));
  }
  for (const leg of legs) {
    const e = reg.entries.find((x) => x.feed.equals(leg));
    if (!e || e.status !== 1 || e.feedType !== FEED_TYPE.pyth) return no2(`leg ${leg.toBase58()} is not a live Pyth entry of the registry`, true, true);
  }
  if (!a.marketData) return no2("market data not supplied: mark state not checked", true, true);
  const m = a.marketData;
  if (m.length < MKT2.size || m.readUInt32LE(0) !== MKT_MAGIC) return no2(`market data is shorter than ${MKT2.size} bytes or lacks the MKTP magic`, true, true);
  const idWhy = marketIdentity(rec, m, a.marketOwner, a.cfgData);
  if (idWhy) return no2(idWhy, true, true);
  if (a.curSlot === void 0) return no2("current slot not supplied: mark age not checked", true, true);
  const why = markLive(m[4], u644(m, MKT2.markPrice), u644(m, MKT2.maxMoveBps), a.curSlot, u644(m, MKT2.lastOracleSlot), rec.oracleClass, u644(m, MKT2.maxStaleness));
  if (why) return no2(why, true, true);
  if (!a.feedAccounts || a.curTs === void 0) return no2("live feed accounts (key, owner, data) or curTs not supplied: distance to the source not checked", true, true);
  const spot = oracleSpotChecked(rec.oracleClass, a.oracleCfgData, a.feedAccounts, a.curTs, a.curSlot);
  if (typeof spot === "string") return no2(`oracle price not obtained (${spot}): distance to the source not checked`, true, true);
  const mark2 = u644(m, MKT2.markPrice);
  if (!markBandOk(mark2, spot)) return no2(`mark ${mark2} and source price ${spot} fail markBandOk`, true, true);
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
  if (!pk3(m, 16).equals(cfg.dex)) return "identity mismatch: the market is on another dex";
  if (u644(m, 8) !== rec.marketId) return `identity mismatch: the market marketId ${u644(m, 8)} differs from the recorded ${rec.marketId}`;
  const relay = rec.oracleClass === 1;
  const prog = relay ? cfg.feedRelay : cfg.oracleAdapter;
  let want = null;
  try {
    want = PublicKey6.createProgramAddressSync([Buffer.from(relay ? "frly" : "orac"), rec.adapterCfg.toBuffer(), Buffer.from([rec.oracleBump])], prog);
  } catch {
    want = null;
  }
  if (!want || !pk3(m, 48).equals(want)) return `identity mismatch: the market oracleAuth is not PDA[tag, record.adapterCfg, oracleBump ${rec.oracleBump}] of the class program, or that PDA does not exist`;
  return null;
}
var MKT_MAGIC = 1347701581;

// core2/index.ts
var core2_exports = {};
__export(core2_exports, {
  ADAPTER_CFG_SIZE: () => ADAPTER_CFG_SIZE,
  ADAPTER_ERRORS: () => ADAPTER_ERRORS,
  ADAPTER_IX: () => ADAPTER_IX,
  ADAPTER_MAX_FEED_AGE: () => ADAPTER_MAX_FEED_AGE,
  ADL_MIN: () => ADL_MIN,
  ADL_ONE: () => ADL_ONE,
  AdapterOff: () => AdapterOff,
  BPS_DEN: () => BPS_DEN,
  CORE_RULES: () => CORE_RULES,
  DEAD_INS_SHARES: () => DEAD_INS_SHARES,
  DEX_SIZE: () => DEX_SIZE2,
  DexOff: () => DexOff,
  FEED_SIZE: () => FEED_SIZE2,
  FEED_TYPE: () => FEED_TYPE2,
  FUND_DEN_K: () => FUND_DEN_K,
  INS_MAX_COOLDOWN_SLOTS: () => INS_MAX_COOLDOWN_SLOTS,
  INS_MODULE_ERRORS: () => INS_MODULE_ERRORS,
  INS_MODULE_IX: () => INS_MODULE_IX,
  INS_POOL_SIZE: () => INS_POOL_SIZE,
  IX: () => IX,
  K_SCALE: () => K_SCALE,
  K_ZERO: () => K_ZERO,
  LEAN_ERRORS: () => LEAN_ERRORS,
  LEG_SIZE: () => LEG_SIZE,
  LegOff: () => LegOff,
  MAGIC: () => MAGIC,
  MARKET_SIZE: () => MARKET_SIZE3,
  MAX_FUND_8H_BPS: () => MAX_FUND_8H_BPS,
  MAX_LEGS: () => MAX_LEGS,
  MAX_MKT_NOTIONAL: () => MAX_MKT_NOTIONAL,
  MAX_OI: () => MAX_OI,
  MAX_ONE_READ: () => MAX_ONE_READ,
  MAX_PASSED_MARKETS: () => MAX_PASSED_MARKETS,
  MAX_PREM_WEIGHT_E6: () => MAX_PREM_WEIGHT_E6,
  MAX_PRICE: () => MAX_PRICE2,
  MAX_RAW: () => MAX_RAW,
  MAX_STALENESS: () => MAX_STALENESS,
  MINT_SIZE: () => MINT_SIZE,
  MODULE_INS_RECEIPT_SIZE: () => MODULE_INS_RECEIPT_SIZE,
  MktOff: () => MktOff,
  PORTFOLIO_HEADER_SIZE: () => PORTFOLIO_HEADER_SIZE,
  PORTFOLIO_SIZE: () => PORTFOLIO_SIZE2,
  POS_SCALE: () => POS_SCALE,
  PREM_ZERO: () => PREM_ZERO2,
  PROPAMM_CTX_SIZE: () => PROPAMM_CTX_SIZE,
  PROPAMM_IX: () => PROPAMM_IX,
  PflOff: () => PflOff,
  Refused: () => Refused,
  SIDE: () => SIDE,
  SIDE_NAMES: () => SIDE_NAMES,
  SLOTS_PER_8H: () => SLOTS_PER_8H,
  STATUS: () => STATUS,
  STATUS_NAMES: () => STATUS_NAMES,
  U64_MAX: () => U64_MAX2,
  adapterCrankRecorded: () => adapterCrankRecorded,
  adapterInit: () => adapterInit,
  adapterRecord: () => adapterRecord,
  adapterRecordAndCrank: () => adapterRecordAndCrank,
  applyPrice: () => applyPrice,
  attempt: () => attempt,
  canClearPosition: () => canClearPosition,
  checkUpToDate: () => checkUpToDate,
  checkedMarket: () => checkedMarket,
  checkedPortfolio: () => checkedPortfolio,
  claimResolved: () => claimResolved,
  claimReward: () => claimReward,
  claimable: () => claimable,
  clearDeadLeg: () => clearDeadLeg,
  closeAccount: () => closeAccount,
  closeMarket: () => closeMarket,
  contradiction: () => contradiction,
  createAdapterAccount: () => createAdapterAccount,
  createDexIxs: () => createDexIxs,
  createInsReceiptAccount: () => createInsReceiptAccount,
  createMarket: () => createMarket,
  createMarketIxs: () => createMarketIxs,
  createPortfolioIxs: () => createPortfolioIxs,
  createProgramAccount: () => createProgramAccount,
  createPropAmmAccount: () => createPropAmmAccount,
  customErrorCode: () => customErrorCode,
  depositBuffer: () => depositBuffer,
  depositCollateral: () => depositCollateral,
  depositInsurance: () => depositInsurance,
  deriveDexVault: () => deriveDexVault,
  deriveInsPool: () => deriveInsPool,
  deriveOracleAuth: () => deriveOracleAuth,
  discoverPortfolios: () => discoverPortfolios,
  discoverReceipts: () => discoverReceipts,
  errorHelp: () => errorHelp,
  explainLeanError: () => explainLeanError,
  fundingCfg: () => fundingCfg,
  fundingIndexUnits: () => fundingIndexUnits,
  indexToPriceUnits: () => indexToPriceUnits,
  initDex: () => initDex,
  initPortfolio: () => initPortfolio,
  insCancelWithdraw: () => insCancelWithdraw,
  insCloseReceipt: () => insCloseReceipt,
  insDeposit: () => insDeposit,
  insForfeit: () => insForfeit,
  insInitPool: () => insInitPool,
  insRequestWithdraw: () => insRequestWithdraw,
  insWithdraw: () => insWithdraw,
  isEmpty: () => isEmpty,
  keepsUnpaid: () => keepsUnpaid,
  leanErrorName: () => leanErrorName,
  legCloseCapU64: () => legCloseCapU64,
  legEffQty: () => legEffQty,
  legNotional: () => legNotional,
  liquidatePortfolio: () => liquidatePortfolio,
  liquidationPrice: () => liquidationPrice,
  listAccounts: () => listAccounts,
  loadMarkets: () => loadMarkets,
  marketActions: () => marketActions,
  marketOrWhy: () => marketOrWhy,
  marketsOf: () => marketsOf,
  math: () => math_exports,
  maxPriceOf: () => maxPriceOf,
  moveCounters: () => moveCounters,
  noOlderThan: () => noOlderThan,
  openLegs: () => openLegs,
  openMarketsOf: () => openMarketsOf,
  ownedData: () => ownedData,
  parseAdapterConfig: () => parseAdapterConfig,
  parseCoreRules: () => parseCoreRules,
  parseDex: () => parseDex,
  parseFeed: () => parseFeed,
  parseInsPool: () => parseInsPool,
  parseLeg: () => parseLeg,
  parseMarket: () => parseMarket,
  parseModuleInsReceipt: () => parseModuleInsReceipt,
  parsePortfolio: () => parsePortfolio,
  parsePropAmmCtx: () => parsePropAmmCtx,
  passedMarkets: () => passedMarkets,
  portfolioHealth: () => portfolioHealth,
  priceBounds: () => priceBounds,
  propAmmInit: () => propAmmInit,
  propAmmQuote: () => propAmmQuote,
  propAmmUpdate: () => propAmmUpdate,
  readSnapshot: () => readSnapshot,
  readTogether: () => readTogether,
  refreshPortfolio: () => refreshPortfolio,
  rentExempt: () => rentExempt,
  resolveMarket: () => resolveMarket,
  setPortfolioMatcher: () => setPortfolioMatcher,
  sideOfMarket: () => sideOfMarket,
  simulateLiquidate: () => simulateLiquidate,
  simulateRefresh: () => simulateRefresh,
  simulateTakeover: () => simulateTakeover,
  simulateTrade: () => simulateTrade,
  simulateTradeWithPropAmm: () => simulateTradeWithPropAmm,
  sortMarkets: () => sortMarkets,
  startWindDown: () => startWindDown,
  takeover: () => takeover,
  termsOf: () => termsOf,
  trade: () => trade2,
  tradeWithMatcher: () => tradeWithMatcher,
  unsettledPnl: () => unsettledPnl,
  updateOracle: () => updateOracle,
  withdrawBuffer: () => withdrawBuffer,
  withdrawCollateral: () => withdrawCollateral,
  withdrawInsurance: () => withdrawInsurance,
  withdrawable: () => withdrawable
});

// core2/constants.ts
var POS_SCALE = 1000000n;
var ADL_ONE = 1000000000n;
var ADL_MIN = 1000000n;
var K_SCALE = 10000n;
var BPS_DEN = 10000n;
var K_ZERO = 1n << 62n;
var PREM_ZERO2 = 1n << 62n;
var MAX_PRICE2 = 1000000000000n;
var MAX_OI = 10000000000000n;
var MAX_MKT_NOTIONAL = 100000000000000000n;
var MAX_RAW = 10000000000000000n;
var MAX_STALENESS = 1512000n;
var MAX_LEGS = 8;
var MAX_PASSED_MARKETS = 2 * MAX_LEGS;
var SLOTS_PER_8H = 72000n;
var FUND_DEN_K = 7200000n;
var MAX_FUND_8H_BPS = 1000n;
var MAX_PREM_WEIGHT_E6 = 250000n;
var U64_MAX2 = (1n << 64n) - 1n;
var STATUS = { ACTIVE: 0, WINDDOWN: 1, RESOLVED: 2, TOMBSTONED: 3 };
var STATUS_NAMES = ["Active", "WindDown", "Resolved", "Tombstoned"];
var SIDE = { FLAT: 0, LONG: 1, SHORT: 2 };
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
  INS_RECEIPT: 1381191241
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
var DEX_SIZE2 = 80;
var MARKET_SIZE3 = 424;
var PORTFOLIO_HEADER_SIZE = 136;
var LEG_SIZE = 96;
var PORTFOLIO_SIZE2 = PORTFOLIO_HEADER_SIZE + MAX_LEGS * LEG_SIZE;
var ADAPTER_CFG_SIZE = 472;
var FEED_SIZE2 = 32;
var INS_POOL_SIZE = 168;
var MODULE_INS_RECEIPT_SIZE = 128;
var PROPAMM_CTX_SIZE = 272;
var MINT_SIZE = 82;
var DexOff = { vaultBump: 4, decimals: 5, allowFreeze: 6, quoteMint: 8, vaultPda: 40, nextMarketId: 72 };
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
var AdapterOff = {
  pdaBump: 4,
  feedType: 5,
  quoteFeedType: 6,
  flags: 7,
  percProg: 8,
  market: 40,
  feedAccount: 72,
  maxFeedAge: 104,
  maxConfBps: 112,
  fundingBps: 120,
  feedOwner: 128,
  feedId: 160,
  quoteFeed: 192,
  quoteFeedOwner: 224,
  quoteFeedId: 256,
  ewmaAlphaBps: 288,
  average: 296,
  ewmaMaxDevBps: 304,
  movedAt: 312,
  baseSeen: 320,
  baseLive: 328,
  baseId: 336,
  basePrice: 344,
  baseConf: 352,
  baseTime: 360,
  baseLookedAt: 368,
  quoteSeen: 376,
  quoteLive: 384,
  quoteId: 392,
  quotePrice: 400,
  quoteConf: 408,
  quoteTime: 416,
  quoteLookedAt: 424,
  dex: 432,
  marketId: 464
};
var FEED_TYPE2 = { CUSTOM: 0, PYTH_V2: 1, CHAINLINK: 2, SWITCHBOARD: 3 };
var CORE_RULES = ["rewrite-v1"];
function parseCoreRules(v, where = "coreRules") {
  if (v === "rewrite-v1") return v;
  throw new Error(`${where}: this SDK speaks only "rewrite-v1", got "${String(v ?? "(missing)")}"`);
}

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
var ADAPTER_ERRORS = {
  300: "feedStale",
  301: "feedWideConf",
  302: "feedMismatch",
  303: "progMismatch",
  304: "badFeedFormat",
  305: "badFeedId"
};
var ALL = { ...LEAN_ERRORS, ...ADAPTER_ERRORS, ...INS_MODULE_ERRORS };
var leanErrorName = (code) => ALL[code] ?? `custom:${code}`;
var HELP = {
  101: "the market is in another state than this needs (it runs, winds down or is resolved)",
  103: "a number in this call is out of its range, or there is nothing it could do",
  104: "the price moved further than one update may move it",
  105: "the price is not too old: only a market without a new price for its longest time can be wound down",
  106: "a market in this transaction has no young price: the one asked for, or another one in which the account has a position. Crank its price and retry, or wind that market down, which ends it for everybody",
  107: "not enough margin",
  108: "not enough money",
  116: "the position is healthy: nothing to take over or close",
  119: "it is not empty yet: take out all money (anybody can pay some in) and leave all markets first",
  122: "a position is not settled at the newest price (or a market of the account was not passed): refresh the portfolio and retry",
  126: "the price was already updated in this slot: retry",
  130: "the price is too far from the mark for a trade that opens or hands over",
  200: "the maker takes no orders now",
  201: "the maker does not trade this market",
  505: "the last deposit has to stay for the pool's waiting time",
  508: "the pool has lost everything: nothing can be put in",
  509: "the receipt still holds shares",
  510: "a share costs more now than when the deposit was quoted: ask for a new quote",
  511: "a withdrawal from this pool has to be asked for first",
  512: "that is more than was asked for",
  513: "the waiting time of the withdrawal is not over",
  514: "a withdrawal is asked for already",
  515: "the shares pay less now than when the payout was quoted: ask for a new quote",
  516: "the shares are worth something: withdraw them"
};
var errorHelp = (code) => HELP[code] ?? "";
var TRADE_HELP = {
  106: "a market in this trade has no young price: the one traded, or another one in which you or the maker have a position. Crank its price and retry, or wind that market down, which ends it for everybody",
  107: "one side of the trade, you or the maker, has not enough margin: try a smaller size, or preview the trade to see whose",
  108: "one side of the trade, you or the maker, has not enough money: try a smaller size, or preview the trade to see whose"
};
var TRADE_NO_NUMBER = "the price moved past your limit, the order would do more than reduce, or the maker does not take it: look at the price and order again";
function customErrorCode(e) {
  const parts = [], json = (x) => {
    try {
      return JSON.stringify(x, (_, v) => typeof v === "bigint" ? v.toString() : v) ?? "";
    } catch {
      return "";
    }
  };
  if (e && typeof e === "object") {
    const o = e;
    if (Array.isArray(o.logs)) parts.push(...o.logs.map(String));
    if (typeof o.message === "string") parts.push(o.message);
    if (o.err) parts.push(json(o.err));
    if (!parts.length) parts.push(json(e));
  } else if (e !== void 0 && e !== null) parts.push(String(e));
  const text = parts.join("\n");
  const hex = /^Program \w+ failed: custom program error: 0x([0-9a-f]+)$/im.exec(text) ?? /custom program error: 0x([0-9a-f]+)/i.exec(text);
  if (hex) return parseInt(hex[1], 16);
  const n = /"Custom"\s*:\s*(\d+)/.exec(text);
  return n ? Number(n[1]) : null;
}
var WELL_KNOWN = {
  TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA: "token",
  ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL: "ata",
  "11111111111111111111111111111111": "system"
};
var BY_KIND = {
  // the programs around Core use its numbers too
  core: LEAN_ERRORS,
  adapter: { ...LEAN_ERRORS, ...ADAPTER_ERRORS },
  insurance: { ...LEAN_ERRORS, ...INS_MODULE_ERRORS },
  matcher: LEAN_ERRORS
};
function explainLeanError(programs, logs, err) {
  const kinds = { ...WELL_KNOWN, ...programs };
  let program = null, code = null, raw = "", matched = false;
  for (const l of logs ?? []) {
    const call = /^Program (\w+) (invoke|success)/.exec(l);
    if (call && kinds[call[1]] === "matcher") matched = true;
    const m = /^Program (\w+) failed: (.*)$/.exec(l);
    if (m) {
      program = m[1];
      raw = m[2];
      const c = /custom program error: 0x([0-9a-fA-F]+)/.exec(m[2]);
      code = c ? parseInt(c[1], 16) : null;
      break;
    }
  }
  if (code === null && !raw && err !== void 0) {
    code = customErrorCode(err);
    raw = typeof err === "string" ? err : err?.message ?? "";
  }
  const kind = program ? kinds[program] ?? null : null;
  const known = code === null ? void 0 : program === null ? ALL[code] : kind ? BY_KIND[kind]?.[code] : void 0;
  const name = code === null ? raw.replace(/\s+/g, " ").slice(0, 120) : known ?? `custom ${code}`;
  const ours = known !== void 0 || code === null && kind === "core";
  const help = !ours ? "" : code === null ? matched && /invalid (program )?argument/i.test(raw) ? TRADE_NO_NUMBER : "" : (matched ? TRADE_HELP[code] : void 0) ?? HELP[code] ?? "";
  const who2 = kind ?? (program ? `${program.slice(0, 8)}\u2026` : "transaction");
  return { program, kind, code, name, help, line: `${who2} refused: ${name}${code !== null ? ` (${code})` : ""}${help ? `: ${help}` : ""}` };
}

// core2/accounts.ts
function parseDex(b) {
  expectAccount(b, MAGIC.DEX, DEX_SIZE2, "Dex");
  return {
    vaultBump: u8(b, DexOff.vaultBump),
    decimals: u8(b, DexOff.decimals),
    allowFreeze: u8(b, DexOff.allowFreeze),
    quoteMint: pk(b, DexOff.quoteMint),
    vault: pk(b, DexOff.vaultPda),
    nextMarketId: u642(b, DexOff.nextMarketId)
  };
}
function parseMarket(b) {
  expectAccount(b, MAGIC.MARKET, MARKET_SIZE3, "Market");
  const O = MktOff, status2 = u8(b, O.status), fundingCfg2 = u642(b, O.fundingCfg);
  const w9 = (o) => u642(b, o);
  return {
    status: status2,
    statusName: STATUS_NAMES[status2] ?? `?${status2}`,
    reserved: u8(b, 5),
    maxFrontBps: BigInt(u16(b, O.maxFrontBps)),
    marketId: w9(O.marketId),
    dex: pk(b, O.dex),
    oracleAuth: pk(b, O.oracleAuth),
    rewardRecipient: pk(b, O.rewardRecipient),
    insuranceAuth: isZero(b, O.insuranceAuth) ? null : pk(b, O.insuranceAuth),
    bufferAuth: isZero(b, O.bufferAuth) ? null : pk(b, O.bufferAuth),
    rentTo: pk(b, O.rentTo),
    imBps: w9(O.imBps),
    mmBps: w9(O.mmBps),
    liqFeeBps: w9(O.liqFeeBps),
    tradeFeeBps: w9(O.tradeFeeBps),
    maxMoveBps: w9(O.maxMoveBps),
    maxOi: w9(O.maxOi),
    minMm: w9(O.minMm),
    maxStaleness: w9(O.maxStaleness),
    fundingCfg: fundingCfg2,
    maxFund8hBps: Number(fundingCfg2 >> 32n & 0xffffn),
    premiumDecaySlots: fundingCfg2 >> 48n & 0xffffn,
    markPrice: w9(O.markPrice),
    lastOracleSlot: w9(O.lastOracleSlot),
    premiumEwma: w9(O.premiumEwma),
    kLong: w9(O.kLong),
    kShort: w9(O.kShort),
    oiLong: w9(O.oiLong),
    oiShort: w9(O.oiShort),
    rawBasisLong: w9(O.rawBasisLong),
    rawBasisShort: w9(O.rawBasisShort),
    activeLegs: w9(O.activeLegs),
    realizedPool: w9(O.realizedPool),
    insurance: w9(O.insurance),
    totalPosPnl: w9(O.totalPosPnl),
    insFronted: w9(O.insFronted),
    buffer: w9(O.buffer),
    rewardAccrued: w9(O.rewardAccrued),
    resolvedNum: w9(O.resolvedNum),
    resolvedDen: w9(O.resolvedDen)
  };
}
function parseLeg(b, index) {
  if (!Number.isInteger(index) || index < 0 || index >= MAX_LEGS) throw new RangeError(`a portfolio has no place ${index}`);
  const at2 = PORTFOLIO_HEADER_SIZE + index * LEG_SIZE, side = u8(b, at2 + LegOff.side);
  if (side >= SIDE_NAMES.length) throw new Error(`Portfolio: place ${index} has side ${side}`);
  return {
    index,
    side,
    sideName: SIDE_NAMES[side],
    marketId: u642(b, at2 + LegOff.marketId),
    market: pk(b, at2 + LegOff.market),
    rawBasis: u642(b, at2 + LegOff.rawBasis),
    entryK: u642(b, at2 + LegOff.entryK),
    posPnl: u642(b, at2 + LegOff.posPnl),
    cachedMm: u642(b, at2 + LegOff.cachedMm),
    cachedIm: u642(b, at2 + LegOff.cachedIm),
    lockedMm: u642(b, at2 + LegOff.lockedMm)
  };
}
function parsePortfolio(b) {
  expectAccount(b, MAGIC.PORTFOLIO, PORTFOLIO_SIZE2, "Portfolio");
  const legs = [];
  for (let i = 0; i < MAX_LEGS; i++) if (u8(b, PORTFOLIO_HEADER_SIZE + i * LEG_SIZE + LegOff.active) !== 0) legs.push(parseLeg(b, i));
  return {
    dex: pk(b, PflOff.dex),
    owner: pk(b, PflOff.owner),
    matcherCtx: pk(b, PflOff.matcherCtx),
    capital: u642(b, PflOff.capital),
    totalLockedMm: u642(b, PflOff.totalLockedMm),
    totalMm: u642(b, PflOff.totalMm),
    totalIm: u642(b, PflOff.totalIm),
    legs
  };
}
var openLegs = (p2) => p2.legs.filter((l) => l.side !== 0);
function parseAdapterConfig(b) {
  expectAccount(b, MAGIC.ADAPTER, ADAPTER_CFG_SIZE, "AdapterConfig");
  const O = AdapterOff, flags = u8(b, O.flags), hasQuote = (flags & 1) !== 0;
  const side = (at2) => ({
    seen: u642(b, at2),
    live: u642(b, at2 + 8) !== 0n,
    id: u642(b, at2 + 16),
    price: u642(b, at2 + 24),
    conf: u642(b, at2 + 32),
    time: u642(b, at2 + 40),
    lookedAt: u642(b, at2 + 48)
  });
  return {
    pdaBump: u8(b, O.pdaBump),
    feedType: u8(b, O.feedType),
    quoteFeedType: u8(b, O.quoteFeedType),
    flags,
    percolator: pk(b, O.percProg),
    market: pk(b, O.market),
    feed: pk(b, O.feedAccount),
    feedOwner: pk(b, O.feedOwner),
    feedId: b.slice(O.feedId, O.feedId + 32),
    maxFeedAge: u642(b, O.maxFeedAge),
    maxConfBps: u642(b, O.maxConfBps),
    fundingBps: u642(b, O.fundingBps),
    hasQuote,
    quoteFeed: hasQuote ? pk(b, O.quoteFeed) : null,
    quoteFeedOwner: hasQuote ? pk(b, O.quoteFeedOwner) : null,
    quoteFeedId: hasQuote ? b.slice(O.quoteFeedId, O.quoteFeedId + 32) : null,
    hybridAfterHours: (flags & 8) !== 0,
    ewmaAlphaBps: u642(b, O.ewmaAlphaBps),
    ewmaMaxDevBps: u642(b, O.ewmaMaxDevBps),
    average: u642(b, O.average),
    movedAt: u642(b, O.movedAt),
    base: side(O.baseSeen),
    quote: side(O.quoteSeen),
    dex: pk(b, O.dex),
    marketId: u642(b, O.marketId)
  };
}
function parseFeed(b) {
  if (b.length < FEED_SIZE2 || u32(b, 0) !== MAGIC.FEED) throw new Error("Feed: not a custom feed account");
  return { price: u642(b, 8), conf: u642(b, 16), publishSlot: u642(b, 24) };
}
function parseInsPool(b) {
  expectAccount(b, MAGIC.INS_POOL, INS_POOL_SIZE, "InsPool");
  return {
    bump: u8(b, 4),
    poolKind: u8(b, 5),
    cooldownSlots: u642(b, 8),
    totalShares: u642(b, 16),
    percolator: pk(b, 24),
    dex: pk(b, 56),
    market: pk(b, 88),
    quoteMint: pk(b, 120),
    withdrawDelaySlots: u642(b, 152),
    marketId: u642(b, 160)
  };
}
function parseModuleInsReceipt(b) {
  expectAccount(b, MAGIC.INS_RECEIPT, MODULE_INS_RECEIPT_SIZE, "InsReceipt");
  return {
    shares: u642(b, 8),
    pool: pk(b, 16),
    owner: pk(b, 48),
    lastDepositSlot: u642(b, 80),
    pendingWithdrawShares: u642(b, 88),
    withdrawUnlockSlot: u642(b, 96),
    startSlot: u642(b, 104),
    exitCapPayout: u642(b, 112),
    minShares: u642(b, 120)
  };
}
function parsePropAmmCtx(b) {
  expectAccount(b, MAGIC.MRET, PROPAMM_CTX_SIZE, "PropAmm context");
  return {
    seq: u642(b, 8),
    owner: pk(b, 144),
    halfSpreadBps: u642(b, 176),
    impactBps: u642(b, 184),
    maxFillQty: u642(b, 192),
    paused: u8(b, 200) !== 0,
    markets: Array.from({ length: Math.min(u8(b, 201), 8) }, (_, i) => u642(b, 208 + 8 * i))
  };
}

// core2/pda.ts
import { PublicKey as PublicKey7 } from "@solana/web3.js";
var tag = (s3) => new TextEncoder().encode(s3);
var deriveDexVault = (core, dex2) => PublicKey7.findProgramAddressSync([tag("dvlt"), dex2.toBytes()], core);
var deriveOracleAuth = (adapterProgram, adapterCfg) => PublicKey7.findProgramAddressSync([tag("orac"), adapterCfg.toBytes()], adapterProgram);
function deriveInsPool(module, market, cooldownSlots, withdrawDelaySlots = 0n, poolKind = 0) {
  return PublicKey7.findProgramAddressSync(
    [tag(poolKind === 1 ? "bufp" : "insp"), market.toBytes(), pack({ u64: cooldownSlots }), pack({ u64: withdrawDelaySlots })],
    module
  );
}

// core2/markets.ts
var marketsOf = (p2) => sortMarkets(p2.legs);
var openMarketsOf = (p2) => sortMarkets(p2.legs.filter((l) => l.side !== 0));
function sortMarkets(list) {
  const seen2 = /* @__PURE__ */ new Map();
  for (const x of list) {
    const k = x.market.toBase58(), had = seen2.get(k);
    if (x.marketId <= 0n) throw new RangeError(`market ${k}: number ${x.marketId}; numbers start at 1`);
    if (had && had.marketId !== x.marketId) throw new Error(`market ${k}: two different market numbers (${had.marketId}, ${x.marketId}); read the accounts again`);
    seen2.set(k, { market: x.market, marketId: x.marketId });
  }
  const out2 = [...seen2.values()].sort((a, b) => a.marketId < b.marketId ? -1 : a.marketId > b.marketId ? 1 : 0);
  for (let i = 1; i < out2.length; i++) if (out2[i].marketId === out2[i - 1].marketId) throw new Error(`two markets with number ${out2[i].marketId}: they are not of one Dex`);
  return out2;
}
function passedMarkets(portfolios, extra = []) {
  const all2 = sortMarkets([...portfolios.flatMap((p2) => p2.legs), ...extra]);
  if (all2.length > MAX_PASSED_MARKETS) throw new Error(`${all2.length} markets: one call takes at most ${MAX_PASSED_MARKETS}`);
  return all2;
}

// core2/ix.ts
import { SystemProgram as SystemProgram5, TransactionInstruction as TransactionInstruction6, SYSVAR_INSTRUCTIONS_PUBKEY } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
var r5 = (pubkey) => ({ pubkey, isSigner: false, isWritable: false });
var w5 = (pubkey) => ({ pubkey, isSigner: false, isWritable: true });
var s = (pubkey) => ({ pubkey, isSigner: true, isWritable: false });
var sw = (pubkey) => ({ pubkey, isSigner: true, isWritable: true });
var make = (programId, keys, ...data) => new TransactionInstruction6({ programId, keys, data: pack(...data) });
var initDex = (core, a) => make(
  core,
  [sw(a.dex), sw(a.payer), r5(a.mint), w5(deriveDexVault(core, a.dex)[0]), r5(TOKEN_PROGRAM_ID), r5(SystemProgram5.programId)],
  { u8: IX.InitDex },
  { u8: a.allowFreeze ? 1 : 0 }
);
var fundingCfg = (capBpsPer8h, premiumDecaySlots = 0n) => {
  if (capBpsPer8h < 0n || capBpsPer8h > MAX_FUND_8H_BPS) throw new RangeError(`fundingCfg: the cap is 0 to ${MAX_FUND_8H_BPS} bps in 8 h, got ${capBpsPer8h}`);
  if (premiumDecaySlots < 0n || premiumDecaySlots > 0xffffn) throw new RangeError(`fundingCfg: the premium decays in 0 to 65535 slots, got ${premiumDecaySlots}`);
  if (capBpsPer8h === 0n && premiumDecaySlots !== 0n) throw new RangeError("fundingCfg: a premium without funding (cap 0) does nothing");
  return premiumDecaySlots << 48n | capBpsPer8h << 32n;
};
var createMarket = (core, a) => {
  const t = a.terms;
  return make(
    core,
    [w5(a.dex), sw(a.market), r5(a.mint), r5(a.oracleAuth)],
    { u8: IX.CreateMarket },
    { u64: t.imBps },
    { u64: t.mmBps },
    { u64: t.liqFeeBps },
    { u64: t.tradeFeeBps },
    { u64: t.maxMoveBps },
    { u64: t.maxOi },
    { u64: t.maxStaleness },
    { u64: t.minMm },
    { u64: t.fundingCfg },
    { u64: t.maxFrontBps },
    { key: t.rewardRecipient },
    { key: t.insuranceAuth },
    { key: t.bufferAuth },
    { key: t.rentTo }
  );
};
var updateOracle = (core, a) => make(core, [w5(a.market), s(a.oracle)], { u8: IX.UpdateOracle }, { u64: a.price }, { u8: a.side ?? 0 }, { u64: a.funding ?? 0n });
var initPortfolio = (core, a) => make(core, [r5(a.dex), sw(a.portfolio), s(a.owner)], { u8: IX.InitPortfolio });
var payIn = (op) => (core, a) => make(core, [r5(a.dex), w5(a.goal), s(a.payer), w5(a.source), r5(a.mint), w5(a.vault), r5(TOKEN_PROGRAM_ID)], { u8: op }, { u64: a.amount });
var depositCollateral = (core, a) => payIn(IX.DepositCollateral)(core, { ...a, goal: a.portfolio, payer: a.depositor, source: a.sourceToken });
var depositInsurance = (core, a) => payIn(IX.DepositInsurance)(core, { ...a, goal: a.market, payer: a.depositor, source: a.sourceToken });
var depositBuffer = (core, a) => payIn(IX.DepositBuffer)(core, { ...a, goal: a.market, payer: a.depositor, source: a.sourceToken });
var withdrawCollateral = (core, a) => make(
  core,
  [r5(a.dex), w5(a.portfolio), s(a.owner), w5(a.destToken), r5(a.mint), w5(a.vault), r5(TOKEN_PROGRAM_ID), ...(a.markets ?? []).map(r5)],
  { u8: IX.WithdrawCollateral },
  { u64: a.amount }
);
var potOut = (op) => (core, a) => make(core, [r5(a.dex), w5(a.market), s(a.auth), w5(a.destToken), r5(a.mint), w5(a.vault), r5(TOKEN_PROGRAM_ID)], { u8: op }, { u64: a.amount });
var withdrawInsurance = potOut(IX.WithdrawInsurance);
var withdrawBuffer = potOut(IX.WithdrawBuffer);
var whole = (op) => (core, a) => make(core, [r5(a.dex), w5(a.portfolio), ...a.markets.map(w5)], { u8: op });
var refreshPortfolio = whole(IX.RefreshPortfolio);
var liquidatePortfolio = whole(IX.Liquidate);
var trade2 = (core, a) => make(
  core,
  [r5(a.dex), w5(a.buyerPortfolio), w5(a.sellerPortfolio), s(a.buyer), s(a.seller), ...a.orders.map((o) => w5(o.market))],
  { u8: IX.Trade },
  ...a.orders.flatMap((o) => [
    { u8: o.buyerOnlyReduces ? 1 : 0 },
    { u8: o.sellerOnlyReduces ? 1 : 0 },
    { u64: o.qty },
    { u64: o.price ?? 0n }
  ])
);
var tradeWithMatcher = (core, a) => make(
  core,
  [r5(a.dex), w5(a.takerPortfolio), s(a.taker), w5(a.makerPortfolio), r5(a.matcherProgram), w5(a.matcherCtx), r5(SYSVAR_INSTRUCTIONS_PUBKEY), ...a.orders.map((o) => w5(o.market))],
  { u8: IX.TradeWithMatcher },
  ...a.orders.flatMap((o) => {
    if (o.qty > 0n && !(o.limit && o.limit > 0n)) throw new RangeError("tradeWithMatcher: a traded market needs a limit price above 0");
    return [{ u8: o.onlyReduce ? 1 : 0 }, { u8: o.buy ? 1 : 0 }, { u64: o.qty }, { u64: o.limit ?? 0n }];
  })
);
var takeover = (core, a) => {
  if (a.contracts <= 0n) throw new RangeError("takeover: contracts must be above 0");
  if (!a.markets.some((m) => m.equals(a.market))) throw new Error("takeover: the market asked for is not in the list");
  if (new Set(a.markets.map((m) => m.toBase58())).size !== a.markets.length) throw new Error("takeover: a market is in the list twice");
  return make(
    core,
    [r5(a.dex), w5(a.loserPortfolio), w5(a.takerPortfolio), s(a.taker), ...a.markets.map(w5)],
    { u8: IX.Takeover },
    ...a.markets.map((m) => ({ u64: m.equals(a.market) ? a.contracts : 0n }))
  );
};
var clearDeadLeg = (core, a) => make(core, [w5(a.market), w5(a.portfolio)], { u8: IX.ClearDeadLeg });
var startWindDown = (core, a) => make(core, [w5(a.market)], { u8: IX.StartWindDown });
var resolveMarket = (core, a) => make(core, [w5(a.market)], { u8: IX.ResolveMarket });
var claimResolved = (core, a) => {
  if (!(a.place >= 0 && a.place < MAX_LEGS)) throw new RangeError(`claimResolved: place ${a.place}`);
  return make(core, [w5(a.market), w5(a.portfolio)], { u8: IX.ClaimResolved }, { u8: a.place });
};
var closeAccount = (core, a) => make(core, [w5(a.portfolio), sw(a.owner)], { u8: IX.CloseAccount });
var closeMarket = (core, a) => make(core, [w5(a.market), w5(a.rentTo)], { u8: IX.CloseMarket });
var claimReward = (core, a) => make(core, [r5(a.dex), w5(a.market), s(a.auth), r5(a.mint), w5(a.vault), w5(a.destToken), r5(TOKEN_PROGRAM_ID)], { u8: IX.ClaimReward }, { u64: a.amount ?? 0n });
var setPortfolioMatcher = (core, a) => make(core, [w5(a.portfolio), s(a.owner), r5(a.matcherCtx ?? SystemProgram5.programId)], { u8: IX.SetPortfolioMatcher });

// core2/programs.ts
import { SystemProgram as SystemProgram6, TransactionInstruction as TransactionInstruction7 } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID as TOKEN_PROGRAM_ID2 } from "@solana/spl-token";
var r6 = (pubkey) => ({ pubkey, isSigner: false, isWritable: false });
var w6 = (pubkey) => ({ pubkey, isSigner: false, isWritable: true });
var s2 = (pubkey) => ({ pubkey, isSigner: true, isWritable: false });
var sw2 = (pubkey) => ({ pubkey, isSigner: true, isWritable: true });
var make2 = (programId, keys, ...data) => new TransactionInstruction7({ programId, keys, data: pack(...data) });
var INS_MODULE_IX = { InitPool: 0, Deposit: 1, Withdraw: 2, CloseReceipt: 3, RequestWithdraw: 4, CancelWithdraw: 5, Forfeit: 6, InitBufferPool: 7, WithdrawBuffer: 8 };
var DEAD_INS_SHARES = 1000n;
var INS_MAX_COOLDOWN_SLOTS = 1512000n;
function insInitPool(module, a) {
  const kind = a.poolKind ?? 0, delay = a.withdrawDelaySlots ?? 0n;
  const [pool] = deriveInsPool(module, a.market, a.cooldownSlots, delay, kind);
  return make2(
    module,
    [w6(pool), sw2(a.payer), r6(a.market), r6(a.dex), r6(a.quoteMint), r6(a.percolatorProgram), r6(SystemProgram6.programId)],
    { u8: kind === 1 ? INS_MODULE_IX.InitBufferPool : INS_MODULE_IX.InitPool },
    { u64: a.cooldownSlots },
    { u64: delay }
  );
}
var insDeposit = (module, a) => {
  if (typeof a.minShares !== "bigint") throw new Error("insDeposit: name minShares, the fewest shares accepted (0n = any)");
  return make2(
    module,
    [w6(a.pool), a.freshReceipt ? sw2(a.receipt) : w6(a.receipt), s2(a.owner), w6(a.dex), w6(a.market), w6(a.sourceToken), r6(a.mint), w6(a.vault), r6(TOKEN_PROGRAM_ID2), r6(a.percolatorProgram)],
    { u8: INS_MODULE_IX.Deposit },
    { u64: a.amount },
    { u64: a.minShares }
  );
};
var insWithdraw = (module, a) => {
  if (typeof a.minPayout !== "bigint" || a.minPayout < 1n) throw new RangeError(`insWithdraw: minPayout must be at least 1 (the program refuses 0), got ${a.minPayout}`);
  return make2(
    module,
    [w6(a.pool), w6(a.receipt), s2(a.owner), r6(a.dex), w6(a.market), w6(a.destToken), r6(a.mint), w6(a.vault), r6(TOKEN_PROGRAM_ID2), r6(a.percolatorProgram)],
    { u8: a.poolKind === 1 ? INS_MODULE_IX.WithdrawBuffer : INS_MODULE_IX.Withdraw },
    { u64: a.shares },
    { u64: a.minPayout }
  );
};
var insCloseReceipt = (module, a) => make2(module, [w6(a.receipt), sw2(a.owner)], { u8: INS_MODULE_IX.CloseReceipt });
var insRequestWithdraw = (module, a) => make2(module, [r6(a.pool), w6(a.receipt), s2(a.owner), r6(a.market)], { u8: INS_MODULE_IX.RequestWithdraw }, { u64: a.shares });
var insCancelWithdraw = (module, a) => make2(module, [w6(a.receipt), s2(a.owner)], { u8: INS_MODULE_IX.CancelWithdraw });
var insForfeit = (module, a) => make2(module, [w6(a.pool), w6(a.receipt), s2(a.owner), r6(a.market)], { u8: INS_MODULE_IX.Forfeit });
var ADAPTER_IX = { Init: 0, Crank: 1, Record: 2 };
var ADAPTER_MAX_FEED_AGE = 9000n;
function adapterInit(adapter, a) {
  if (a.maxFeedAge > ADAPTER_MAX_FEED_AGE) throw new RangeError(`adapterInit: maxFeedAge ${a.maxFeedAge} > ${ADAPTER_MAX_FEED_AGE}`);
  for (const id of [a.feedId, a.quoteFeedId]) if (id && id.length !== 32) throw new Error("a feed id is 32 bytes");
  if (a.quoteFeedId && !a.quoteFeed) throw new Error("adapterInit: quoteFeedId requires quoteFeed");
  const keys = [sw2(a.cfg), r6(deriveOracleAuth(adapter, a.cfg)[0]), r6(a.percolator), r6(a.market), r6(a.feed)];
  if (a.quoteFeed) keys.push(r6(a.quoteFeed));
  return make2(
    adapter,
    keys,
    { u8: ADAPTER_IX.Init },
    { u8: a.quoteFeed ? 1 : 0 },
    { u8: a.feedType },
    { u8: a.quoteFeedType ?? 0 },
    { u64: a.maxFeedAge },
    { u64: a.maxConfBps },
    { u64: a.fundingBpsPerStep },
    { bytes: a.feedId ?? new Uint8Array(32) },
    { bytes: a.quoteFeedId ?? new Uint8Array(32) },
    { u8: a.hybridAfterHours ? 1 : 0 },
    { u64: a.ewmaAlphaBps ?? 0n },
    { u64: a.ewmaMaxDevBps ?? 0n }
  );
}
var adapterRecord = (adapter, a) => {
  if (!Number.isInteger(a.feedType) || a.feedType < 0 || a.feedType > 3) throw new RangeError(`adapterRecord: feedType 0 to 3, got ${a.feedType}`);
  return make2(adapter, [w6(a.cfg), r6(a.feed)], { u8: ADAPTER_IX.Record }, { u8: a.feedType + (a.quote ? 4 : 0) });
};
var adapterCrankRecorded = (adapter, a) => make2(adapter, [r6(a.cfg), w6(a.market), r6(deriveOracleAuth(adapter, a.cfg)[0]), r6(a.percolator)], { u8: ADAPTER_IX.Crank });
function adapterRecordAndCrank(adapter, a) {
  const out2 = [adapterRecord(adapter, a)];
  if (a.quoteFeed) out2.push(adapterRecord(adapter, { cfg: a.cfg, feed: a.quoteFeed, feedType: a.quoteFeedType ?? 0, quote: true }));
  out2.push(adapterCrankRecorded(adapter, a));
  return out2;
}
var PROPAMM_IX = { Init: 0, Update: 1, Quote: 2 };
function propAmmInit(propAmm, a) {
  if (a.marketIds.length < 1 || a.marketIds.length > 8 || a.marketIds.some((m) => m <= 0n)) throw new RangeError("propAmmInit: 1 to 8 market numbers above 0");
  return make2(
    propAmm,
    [sw2(a.ctx), s2(a.owner)],
    { u8: PROPAMM_IX.Init },
    { u8: a.paused ? 1 : 0 },
    { u8: a.marketIds.length },
    { u8: 0 },
    { u64: a.halfSpreadBps },
    { u64: a.impactBps },
    { u64: a.maxFillQty },
    ...Array.from({ length: 8 }, (_, i) => ({ u64: a.marketIds[i] ?? 0n }))
  );
}
var propAmmUpdate = (propAmm, a) => {
  if (typeof a.paused !== "boolean") throw new Error("propAmmUpdate: name paused (true or false)");
  return make2(
    propAmm,
    [w6(a.ctx), s2(a.owner)],
    { u8: PROPAMM_IX.Update },
    { u8: a.paused ? 1 : 0 },
    { u8: 0 },
    { u8: 0 },
    { u64: a.halfSpreadBps },
    { u64: a.impactBps },
    { u64: a.maxFillQty }
  );
};

// core2/create.ts
import { SystemProgram as SystemProgram7 } from "@solana/web3.js";
var rentExempt = (size) => (128 + size) * 6960;
var createProgramAccount = (a) => SystemProgram7.createAccount({ fromPubkey: a.payer, newAccountPubkey: a.account, lamports: a.lamports ?? rentExempt(a.space), space: a.space, programId: a.programId });
var createDexIxs = (core, a) => [createProgramAccount({ payer: a.payer, account: a.dex, programId: core, space: DEX_SIZE2, lamports: a.lamports }), initDex(core, a)];
var createMarketIxs = (core, a) => [createProgramAccount({ payer: a.payer, account: a.market, programId: core, space: MARKET_SIZE3, lamports: a.lamports }), createMarket(core, a)];
var createPortfolioIxs = (core, a) => [createProgramAccount({ payer: a.payer ?? a.owner, account: a.portfolio, programId: core, space: PORTFOLIO_SIZE2, lamports: a.lamports }), initPortfolio(core, a)];
var createAdapterAccount = (adapter, a) => createProgramAccount({ payer: a.payer, account: a.cfg, programId: adapter, space: ADAPTER_CFG_SIZE, lamports: a.lamports });
var createInsReceiptAccount = (module, a) => createProgramAccount({ payer: a.payer, account: a.receipt, programId: module, space: MODULE_INS_RECEIPT_SIZE, lamports: a.lamports });
var createPropAmmAccount = (propAmm, a) => createProgramAccount({ payer: a.payer, account: a.ctx, programId: propAmm, space: PROPAMM_CTX_SIZE, lamports: a.lamports });

// core2/snapshot.ts
import { SYSVAR_CLOCK_PUBKEY, SystemProgram as SystemProgram8 } from "@solana/web3.js";
var MAX_ONE_READ = 99;
var TRIES = 4;
var PAUSE_MS = 250;
var LAG_TRIES = 40;
var pause = () => new Promise((done) => setTimeout(done, PAUSE_MS));
var floors = /* @__PURE__ */ new WeakMap();
function noOlderThan(conn, slot) {
  if (slot > (floors.get(conn) ?? 0n)) floors.set(conn, slot);
}
async function readTogether(conn, keys) {
  for (let i = 1; ; i++) {
    const r9 = await readOnce(conn, keys), floor = floors.get(conn) ?? 0n;
    if (r9.slot >= floor) return r9;
    if (i === LAG_TRIES) throw new Error(`the node is behind: it answers for slot ${r9.slot}, the last transaction is in slot ${floor}. Read again later`);
    await pause();
  }
}
async function listAccounts(conn, program, filters) {
  for (let i = 1; ; i++) {
    const floor = floors.get(conn);
    try {
      return await conn.getProgramAccounts(program, { commitment: "confirmed", filters, ...floor ? { minContextSlot: Number(floor) } : {} });
    } catch (e) {
      const behind = e?.code === -32016 || /minimum context slot/i.test(String(e?.message));
      if (!floor || !behind || i === LAG_TRIES) throw e;
    }
    await pause();
  }
}
async function readOnce(conn, keys) {
  const list = [...new Map(keys.map((k) => [k.toBase58(), k])).values()];
  if (list.length > MAX_ONE_READ) throw new RangeError(`${list.length} accounts: one read takes at most ${MAX_ONE_READ}`);
  const infos = await conn.getMultipleAccountsInfo([...list, SYSVAR_CLOCK_PUBKEY], "confirmed");
  if (!Array.isArray(infos) || infos.length !== list.length + 1) throw new Error(`the node answered ${infos?.length ?? 0} of ${list.length + 1} accounts: read again`);
  const clock = infos[list.length];
  if (!clock || clock.data.length < 40) throw new Error("the node did not give the clock: read again");
  const got = new Map(list.map((address, i) => {
    const a = infos[i];
    return [address.toBase58(), a ? { address, owner: a.owner, lamports: a.lamports, data: Buffer.from(a.data) } : null];
  }));
  return {
    slot: u642(clock.data, 0),
    unixTime: i64(clock.data, 32),
    account(k) {
      const a = got.get(k.toBase58());
      if (a === void 0) throw new Error(`account ${k.toBase58()} was not read`);
      return a;
    }
  };
}
function ownedData(a, address, program, what, whose = "Core") {
  if (!a) throw new Error(`${what} ${address.toBase58()}: account not found`);
  if (!a.owner.equals(program)) throw new Error(`${what} ${address.toBase58()} is not an account of this deployment's ${whose}`);
  return a.data;
}
function sameDex(got, dex2, what, address) {
  if (!got.equals(dex2)) throw new Error(`${what} ${address.toBase58()} belongs to another dex (${got.toBase58()})`);
}
function checkedPortfolio(a, address, k, what = "portfolio") {
  const p2 = parsePortfolio(ownedData(a, address, k.core, what));
  sameDex(p2.dex, k.dex, what, address);
  return p2;
}
function checkedMarket(a, w9, k) {
  const what = w9.name ? `market ${w9.name}` : "market", m = parseMarket(ownedData(a, w9.market, k.core, what));
  sameDex(m.dex, k.dex, what, w9.market);
  if (w9.marketId !== void 0 && m.marketId !== w9.marketId)
    throw new Error(`${what} at ${w9.market.toBase58()} has number ${m.marketId}, not ${w9.marketId}: it was closed and made again`);
  return m;
}
var isEmpty = (a) => !a || a.owner.equals(SystemProgram8.programId);
function marketOrWhy(a, w9, k) {
  if (isEmpty(a)) return "the market is closed";
  try {
    return checkedMarket(a, w9, k);
  } catch (e) {
    return e.message;
  }
}
function contradiction(p2, markets) {
  for (const l of p2.legs) {
    const k = l.market.toBase58(), m = markets.get(k);
    if (!m) return `market ${k}: account not found, but the portfolio has a place in it`;
    if (m.marketId !== l.marketId) return `market ${k} has number ${m.marketId}, the portfolio's place says ${l.marketId}`;
    if (l.side === SIDE.FLAT) continue;
    if (m.status > STATUS.WINDDOWN) return `market ${k} is ${m.statusName}, but the portfolio has a position in it`;
    if ((l.side === SIDE.LONG ? m.rawBasisLong : m.rawBasisShort) < l.rawBasis) return `market ${k} does not hold the portfolio's position yet`;
  }
  return null;
}
async function readSnapshot(conn, k, a) {
  const portfolios = a.portfolios ?? [], named = a.markets ?? [];
  const wanted = new Map(named.map((m) => [m.market.toBase58(), m.market]));
  let why = "";
  for (let i = 0; i < TRIES; i++) {
    const r9 = await readTogether(conn, [...portfolios, ...wanted.values(), ...a.also ?? []]);
    const pfls2 = new Map(portfolios.map((x) => [x.toBase58(), checkedPortfolio(r9.account(x), x, k)]));
    const more = [...pfls2.values()].flatMap((p2) => p2.legs).filter((l) => !wanted.has(l.market.toBase58()));
    if (more.length) {
      for (const l of more) wanted.set(l.market.toBase58(), l.market);
      why = "the portfolio's markets change";
      continue;
    }
    const markets = /* @__PURE__ */ new Map();
    for (const w9 of named) markets.set(w9.market.toBase58(), checkedMarket(r9.account(w9.market), w9, k));
    for (const [id, market] of wanted) if (!markets.has(id) && r9.account(market)) markets.set(id, checkedMarket(r9.account(market), { market }, k));
    why = [...pfls2.values()].map((p2) => contradiction(p2, markets)).find((x) => x !== null) ?? "";
    if (!why) return {
      ...r9,
      markets,
      portfolio(x) {
        const p2 = pfls2.get(x.toBase58());
        if (!p2) throw new Error(`portfolio ${x.toBase58()} was not read`);
        return p2;
      },
      market(x) {
        const m = markets.get(x.toBase58());
        if (!m) throw new Error(`market ${x.toBase58()} was not read`);
        return m;
      }
    };
    if (i + 1 < TRIES) await pause();
  }
  throw new Error(`the node's answers do not fit together (${why}): read again`);
}

// core2/reads.ts
var B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
var magicFilter = (magic) => {
  let n = BigInt(((magic & 255) << 24 | (magic & 65280) << 8 | magic >>> 8 & 65280 | magic >>> 24) >>> 0), bytes = "";
  for (; n > 0n; n /= 58n) bytes = B58[Number(n % 58n)] + bytes;
  return { memcmp: { offset: 0, bytes } };
};
var at = (offset, key3) => ({ memcmp: { offset, bytes: key3.toBase58() } });
async function scan(conn, program, whose, size, magic, extra, parse, check2) {
  const rows2 = await listAccounts(conn, program, [{ dataSize: size }, magicFilter(magic), ...extra]);
  return rows2.map(({ pubkey: address, account: { data, owner } }) => {
    const x = parse(ownedData({ data, owner }, address, program, "account", whose));
    check2(x, address);
    return { address, data: x };
  });
}
var same = (got, want, what, address) => {
  if (want && !got.equals(want)) throw new Error(`the node's list has ${address.toBase58()}, which belongs to another ${what} (${got.toBase58()})`);
};
var discoverPortfolios = (conn, core, o = {}) => scan(conn, core, "Core", PORTFOLIO_SIZE2, MAGIC.PORTFOLIO, [...o.dex ? [at(8, o.dex)] : [], ...o.owner ? [at(40, o.owner)] : []], parsePortfolio, (p2, k) => {
  same(p2.dex, o.dex, "dex", k);
  same(p2.owner, o.owner, "owner", k);
});
var discoverReceipts = (conn, insuranceModule, o) => scan(conn, insuranceModule, "InsuranceModule", MODULE_INS_RECEIPT_SIZE, MAGIC.INS_RECEIPT, [...o.pool ? [at(16, o.pool)] : [], ...o.owner ? [at(48, o.owner)] : []], parseModuleInsReceipt, (x, k) => {
  same(x.pool, o.pool, "pool", k);
  same(x.owner, o.owner, "owner", k);
});
async function loadMarkets(conn, k, wanted, skipped) {
  const out2 = /* @__PURE__ */ new Map();
  for (let i = 0; i < wanted.length; i += MAX_ONE_READ) {
    const part = wanted.slice(i, i + MAX_ONE_READ), r9 = await readTogether(conn, part.map((w9) => w9.market));
    for (const w9 of part) {
      const m = marketOrWhy(r9.account(w9.market), w9, k);
      if (typeof m === "string") skipped?.(w9, m);
      else out2.set(w9.market.toBase58(), m);
    }
  }
  return out2;
}

// core2/u64.ts
var Refused = class extends Error {
  constructor(code, reason = code === null ? "refused" : leanErrorName(code)) {
    super(`the program would refuse: ${reason}${code === null ? "" : ` (${code})`}`);
    this.code = code;
    this.reason = reason;
    this.name = "Refused";
  }
  code;
  reason;
};
function need(ok, code, reason) {
  if (!ok) throw new Refused(code, reason);
}
var MOST = U64_MAX2;
var fits = (x) => {
  need(x >= 0n && x <= U64_MAX2, null, "arithmeticOverflow");
  return x;
};
var add = (a, b) => fits(a + b);
var sub = (a, b, code = null) => {
  need(a >= b, code, code === null ? "arithmeticOverflow" : void 0);
  return a - b;
};
var mul = (a, b) => fits(a * b);
var min = (a, b) => a <= b ? a : b;
var max = (a, b) => a <= b ? b : a;
var excess = (a, b) => b <= a ? a - b : 0n;
var plus = (a, b) => a + min(b, MOST - a);
var mulDivFloor = (a, b, d) => {
  need(d > 0n, null, "divideByZero");
  return fits(a * b / d);
};
var mulDivCeil = (a, b, d) => {
  need(d > 0n, null, "divideByZero");
  return fits((a * b + d - 1n) / d);
};
var shareDown = (a, b, d) => d === 0n ? MOST : min(a * b / d, MOST);
var shareUp = (a, b, d) => {
  const q2 = shareDown(a, b, d);
  return q2 === MOST || q2 * d === a * b ? q2 : q2 + 1n;
};

// core2/oracle.ts
var nobody = (m) => m.oiLong === 0n && m.oiShort === 0n && m.rawBasisLong === 0n && m.rawBasisShort === 0n;
function maxPriceOf(m) {
  const most = m.oiLong > m.oiShort ? m.oiLong : m.oiShort;
  return most === 0n ? MAX_PRICE2 : max(m.markPrice, min(MAX_PRICE2, MAX_MKT_NOTIONAL * POS_SCALE / most));
}
function priceBounds(m, price2, slot) {
  if (nobody(m)) return { minPrice: 1n, maxPrice: MAX_PRICE2, maxFunding: 0n };
  const step2 = slot === m.lastOracleSlot + 1n && m.maxMoveBps > 1n ? m.maxMoveBps >> 1n : m.maxMoveBps;
  const budget = mulDivFloor(m.markPrice, step2, BPS_DEN);
  const diff = price2 >= m.markPrice ? price2 - m.markPrice : m.markPrice - price2;
  let maxFunding = 0n;
  if (m.fundingCfg !== 0n && diff <= budget && slot > m.lastOracleSlot) {
    const left = (budget - diff) * K_SCALE, dt = slot - m.lastOracleSlot;
    const counted = min(dt, SLOTS_PER_8H * 10n);
    const cap = mulDivFloor(m.markPrice, (m.fundingCfg >> 32n & 0xffffn) * 100n * counted, FUND_DEN_K);
    maxFunding = min(cap, left);
  }
  return {
    minPrice: m.markPrice > budget ? m.markPrice - budget : 1n,
    maxPrice: min(m.markPrice + budget, maxPriceOf(m)),
    maxFunding
  };
}
var fundingIndexUnits = (price2, bpsPer8h, dt) => price2 * bpsPer8h * 100n * dt / FUND_DEN_K;
var indexToPriceUnits = (funding) => funding / K_SCALE;
function premium(empty, cfg, dt, stored) {
  const slots = cfg >> 48n & 0xffffn;
  if (empty) return PREM_ZERO2;
  if (slots === 0n || dt === 0n) return stored;
  if (dt >= slots || stored === 0n) return PREM_ZERO2;
  return stored >= PREM_ZERO2 ? PREM_ZERO2 + (stored - PREM_ZERO2) * (slots - dt) / slots : PREM_ZERO2 - (PREM_ZERO2 - stored) * (slots - dt) / slots;
}
function moveCounters(m, price2, shortsPay, funding) {
  const rises = price2 >= m.markPrice;
  const change = mul(rises ? price2 - m.markPrice : m.markPrice - price2, K_SCALE);
  const longsWin = rises === shortsPay ? rises : rises ? change >= funding : funding > change;
  const step2 = rises === shortsPay ? change + funding : change >= funding ? change - funding : funding - change;
  const up = (oi, raw) => raw === 0n || oi >= raw ? step2 : mulDivFloor(oi, step2, raw);
  const down = (oi, raw) => raw === 0n ? step2 : mulDivCeil(oi, step2, raw);
  return longsWin ? { kLong: add(m.kLong, up(m.oiLong, m.rawBasisLong)), kShort: sub(m.kShort, down(m.oiShort, m.rawBasisShort)) } : { kLong: sub(m.kLong, down(m.oiLong, m.rawBasisLong)), kShort: add(m.kShort, up(m.oiShort, m.rawBasisShort)) };
}
function applyPrice(m, a, slot) {
  const price2 = a.price, side = a.side ?? 0, funding = a.funding ?? 0n;
  need(m.status === STATUS.ACTIVE, 101);
  need(slot > m.lastOracleSlot, 126);
  need(price2 > 0n && price2 <= MAX_PRICE2, 103);
  const diff = price2 >= m.markPrice ? price2 - m.markPrice : m.markPrice - price2;
  if (nobody(m)) need(side === 0 && funding === 0n, 104);
  else {
    const b = priceBounds(m, price2, slot);
    const step2 = slot === m.lastOracleSlot + 1n && m.maxMoveBps > 1n ? m.maxMoveBps >> 1n : m.maxMoveBps;
    need(diff <= mulDivFloor(m.markPrice, step2, BPS_DEN), 104);
    if (m.fundingCfg === 0n) need(side === 0 && funding === 0n, 104);
    else need(funding <= b.maxFunding, 104);
  }
  need(mulDivCeil(m.oiLong > m.oiShort ? m.oiLong : m.oiShort, price2, POS_SCALE) <= MAX_MKT_NOTIONAL, 114);
  const k = moveCounters(m, price2, side !== 0, funding);
  return { ...m, ...k, premiumEwma: premium(nobody(m), m.fundingCfg, slot - m.lastOracleSlot, m.premiumEwma), markPrice: price2, lastOracleSlot: slot };
}

// core2/simulate.ts
import { PublicKey as PublicKey12 } from "@solana/web3.js";

// core2/math.ts
var math_exports = {};
__export(math_exports, {
  MOST: () => MOST,
  collect: () => collect,
  contractsFor: () => contractsFor,
  contractsOf: () => contractsOf,
  credit: () => credit,
  enoughFor: () => enoughFor,
  feeFor: () => feeFor,
  fill: () => fill,
  fillTaker: () => fillTaker,
  floorOf: () => floorOf,
  marginFor: () => marginFor,
  movePremium: () => movePremium,
  needed: () => needed,
  noTally: () => noTally,
  payGains: () => payGains,
  plus: () => plus,
  poolFunds: () => poolFunds,
  purseAdd: () => purseAdd,
  purseCheck: () => purseCheck,
  purseSettled: () => purseSettled,
  refreshOne: () => refreshOne,
  setMargins: () => setMargins,
  settle: () => settle,
  shareOfValue: () => shareOfValue,
  smallestPiece: () => smallestPiece,
  split: () => split,
  taken: () => taken,
  takeoverAllowed: () => takeoverAllowed,
  topUp: () => topUp,
  worth: () => worth,
  young: () => young
});
var PNL_DEN = POS_SCALE * K_SCALE;
function collect(p2, money) {
  const repaid = min(money, p2.lent);
  return { ...p2, insurance: add(p2.insurance, repaid), cash: add(p2.cash, money - repaid), lent: p2.lent - repaid };
}
function settle(k, p2, x) {
  const won0 = shareDown(x.units, excess(k, x.entryK), PNL_DEN);
  const lost = shareUp(x.units, excess(x.entryK, k), PNL_DEN);
  const won = min(won0, MOST - max(p2.owed, x.unpaid));
  const gains = x.unpaid + won;
  const fromGains = min(lost, gains);
  const fromCash = min(lost - fromGains, x.cash);
  const owed = sub(p2.owed + won, fromGains);
  const pool = collect({ ...p2, owed }, fromCash);
  return { pool, trader: { ...x, cash: x.cash - fromCash, entryK: k, unpaid: gains - fromGains }, unpayable: lost - fromGains - fromCash };
}
function poolFunds(t, p2) {
  const all2 = p2.insurance + min(p2.lent, MOST - p2.insurance);
  const limit = mulDivFloor(all2, t.lendBps, BPS_DEN);
  return add(p2.cash, min(p2.insurance, excess(limit, p2.lent)));
}
var credit = (_unpaid) => 0n;
function payGains(t, p2, x) {
  const money = poolFunds(t, p2);
  const paid = t.active && p2.owed <= money ? x.unpaid : 0n;
  const fromPool = min(paid, p2.cash);
  const lent = paid - fromPool;
  const insurance = sub(p2.insurance, lent);
  const owed = sub(p2.owed, paid);
  return { pool: { owed, cash: p2.cash - fromPool, insurance, lent: p2.lent + lent }, trader: { ...x, cash: add(x.cash, paid), unpaid: x.unpaid - paid } };
}
var shareOfValue = (mark2, contracts, bps) => mulDivCeil(mulDivCeil(contracts, mark2, POS_SCALE), bps, BPS_DEN);
var contractsOf = (s3, units2) => s3.units <= s3.contracts ? units2 : mulDivCeil(units2, s3.contracts, s3.units);
var worth = (s3, units2) => s3.units <= s3.contracts ? units2 : mulDivFloor(units2, s3.contracts, s3.units);
function marginFor(t, s3, units2, contracts, bps) {
  const share = shareOfValue(t.mark, contracts, bps);
  const extra = s3.units <= s3.contracts || contracts === 0n ? 0n : (contracts - 1n) / 2000000n + 1n;
  const margin = add(share, extra);
  return units2 === 0n ? 0n : max(margin, t.minMargin);
}
function setMargins(t, s3, x) {
  const contracts = contractsOf(s3, x.units);
  const mm = marginFor(t, s3, x.units, contracts, t.mmBps);
  const im = marginFor(t, s3, x.units, contracts, t.imBps);
  return { ...x, mm, im };
}
function refreshOne(t, s3, p2, x) {
  const a = settle(s3.k, p2, x);
  const b = payGains(t, a.pool, a.trader);
  return { pool: b.pool, trader: setMargins(t, s3, b.trader), unpayable: a.unpayable };
}
var young = (mark2, slot, last, maxAge) => mark2 !== 0n && excess(slot, last) <= maxAge;
var noTally = () => ({ debt: 0n, freed: 0n, gets: 0n, pays: 0n, needsInitial: false });
var PREM_ZERO3 = 1n << 62n;
var MAX_PREM_WEIGHT = 250000n;
function movePremium(t, qty, contracts, price2, old) {
  const gap = excess(price2, t.mark) + excess(t.mark, price2);
  const distance = min(gap * POS_SCALE / t.mark, t.maxMoveBps * 100n);
  const target = t.mark <= price2 ? PREM_ZERO3 + distance : PREM_ZERO3 - distance;
  const weight = min(qty * POS_SCALE / contracts, MAX_PREM_WEIGHT);
  if (t.feeBps === 0n || !t.premium) return old;
  return old <= target ? old + (target - old) * weight / POS_SCALE : old - (old - target) * weight / POS_SCALE;
}
function split(qty, buyerShort, sellerLong) {
  const closes = min(qty, min(buyerShort, sellerLong));
  const over = min(qty - closes, max(buyerShort, sellerLong) - closes);
  return { closes, over, opens: qty - closes - over, buyerTakes: closes < sellerLong };
}
var charged = (s3, buyer) => s3.opens + (buyer === s3.buyerTakes ? s3.over : 0n);
var takenOff = (s3, buyer) => s3.closes + (buyer === s3.buyerTakes ? 0n : s3.over);
function moveSide(s3, had, held, removes, adds) {
  const added = adds === 0n || s3.units === s3.contracts ? adds : mulDivFloor(adds, s3.units, s3.contracts);
  const taken2 = removes === held ? had : mulDivCeil(removes, s3.units, s3.contracts);
  const contracts = add(s3.contracts - removes, adds);
  const units2 = add(s3.units - taken2, added);
  need(units2 <= 10000000000000000n, 114);
  return { side: { ...s3, contracts, units: units2 }, taken: taken2, added };
}
function bookOne(k, p2, x) {
  const a = settle(k, p2, x);
  return { pool: collect(a.pool, a.unpayable), trader: a.trader, debt: a.unpayable };
}
function bookBoth(t, kA, kB, p2, a, b) {
  const x = bookOne(kA, p2, a);
  const y = bookOne(kB, x.pool, b);
  const gains = add(x.trader.unpaid, y.trader.unpaid);
  const paid = payGains(t, y.pool, { cash: 0n, units: 0n, entryK: 0n, unpaid: gains, im: 0n, mm: 0n });
  const toA = min(x.trader.unpaid, paid.trader.cash), toB = paid.trader.cash - toA;
  return {
    pool: paid.pool,
    debtA: x.debt,
    debtB: y.debt,
    a: { ...x.trader, cash: add(x.trader.cash, toA), unpaid: x.trader.unpaid - toA },
    b: { ...y.trader, cash: add(y.trader.cash, toB), unpaid: y.trader.unpaid - toB }
  };
}
function place(t, b, lock, money, unpaid, long, short) {
  const side = long !== 0n ? b.long : { k: short !== 0n ? b.short.k : 0n, contracts: b.short.contracts, units: b.short.units };
  const y = setMargins(t, side, { cash: 0n, units: long + short, entryK: 0n, unpaid: 0n, im: 0n, mm: 0n });
  const locked = min(min(lock, money), y.mm);
  return { pos: { long, short, entryK: side.k, unpaid, mm: y.mm, im: y.im, lock: locked }, freed: money - locked };
}
function fill(t, order2, m, a, b) {
  const price2 = order2.price !== 0n ? order2.price : t.mark;
  const heldShort = worth(m.short, a.short), heldLong = worth(m.long, b.long);
  need(order2.qty > 0n, 103);
  const s3 = split(order2.qty, heldShort, heldLong);
  const maxGap = mulDivFloor(t.mark, sub(t.imBps, t.mmBps), BPS_DEN);
  const near = excess(price2, t.mark) + excess(t.mark, price2) <= maxGap;
  need(s3.closes === order2.qty || near, 130);
  need(s3.opens === 0n || t.active, 101);
  const booked = bookBoth(
    t,
    a.long !== 0n ? m.long.k : m.short.k,
    b.long !== 0n ? m.long.k : m.short.k,
    m.pool,
    { cash: a.lock, units: a.long + a.short, entryK: a.entryK, unpaid: a.unpaid, im: 0n, mm: 0n },
    { cash: b.lock, units: b.long + b.short, entryK: b.entryK, unpaid: b.unpaid, im: 0n, mm: 0n }
  );
  const L = moveSide(m.long, b.long, heldLong, takenOff(s3, false), charged(s3, true));
  const S2 = moveSide(m.short, a.short, heldShort, takenOff(s3, true), charged(s3, false));
  const contracts = max(L.side.contracts, S2.side.contracts);
  const value = mulDivCeil(contracts, t.mark, POS_SCALE);
  need(s3.opens === 0n || contracts <= t.maxContracts && contracts <= 10000000000000n && value <= 100000000000000000n, 114);
  const diff = mulDivCeil(order2.qty, excess(price2, t.mark) + excess(t.mark, price2), POS_SCALE);
  const buyerPaysDiff = t.mark <= price2 ? diff : 0n, sellerPaysDiff = diff - buyerPaysDiff;
  const buyerFee = shareOfValue(t.mark, charged(s3, true), t.feeBps), sellerFee = shareOfValue(t.mark, charged(s3, false), t.feeBps);
  const buyerAll = add(buyerPaysDiff, buyerFee), sellerAll = add(sellerPaysDiff, sellerFee);
  const fees = add(m.fees, add(buyerFee, sellerFee));
  const moved = s3.over + s3.opens;
  const premium2 = moved === 0n ? m.premium : movePremium(t, moved, contracts, price2, m.premium);
  const count = (n) => n === 0n ? 0n : 1n;
  const sold = L.taken, bought = L.added, covered = S2.taken, shorted = S2.added;
  const fewer = sub(m.openLegs, count(a.long + a.short) + count(b.long + b.short));
  const openLegs2 = add(fewer, count(a.long + bought + (a.short - covered)) + count(b.long - sold + (b.short + shorted)));
  const book2 = { long: L.side, short: S2.side, pool: booked.pool, openLegs: openLegs2, fees, premium: premium2 };
  const A = place(t, book2, a.lock, booked.a.cash, booked.a.unpaid, a.long + bought, a.short - covered);
  const B = place(t, book2, b.lock, booked.b.cash, booked.b.unpaid, b.long - sold, b.short + shorted);
  const needsA = charged(s3, true) !== 0n || !(near || buyerAll <= sellerPaysDiff);
  const needsB = charged(s3, false) !== 0n || !(near || sellerAll <= buyerPaysDiff);
  return {
    book: book2,
    a: A.pos,
    aTally: { debt: booked.debtA, freed: A.freed, gets: sellerPaysDiff, pays: buyerAll, needsInitial: needsA },
    b: B.pos,
    bTally: { debt: booked.debtB, freed: B.freed, gets: buyerPaysDiff, pays: sellerAll, needsInitial: needsB }
  };
}
function fillTaker(buys, t, order2, m, x, y) {
  if (buys) return fill(t, order2, m, x, y);
  const f2 = fill(t, order2, m, y, x);
  return { book: f2.book, a: f2.b, aTally: f2.bTally, b: f2.a, bTally: f2.aTally };
}
function purseAdd(p2, x, y, n) {
  return {
    free: p2.free,
    locked: add(p2.locked - x.lock, y.lock),
    allMm: add(p2.allMm - x.mm, y.mm),
    allIm: add(p2.allIm - x.im, y.im),
    sum: {
      debt: add(p2.sum.debt, n.debt),
      freed: add(p2.sum.freed, n.freed),
      gets: add(p2.sum.gets, n.gets),
      pays: add(p2.sum.pays, n.pays),
      needsInitial: p2.sum.needsInitial || n.needsInitial
    }
  };
}
function purseSettled(free, sum) {
  let f2 = sub(free, sum.debt, 107);
  f2 = add(add(f2, sum.freed), sum.gets);
  return sub(f2, sum.pays, 108);
}
function topUp(p2, x) {
  const more = min(sub(x.mm, x.lock), p2.free);
  return { purse: { ...p2, free: p2.free - more, locked: p2.locked + more }, pos: { ...x, lock: x.lock + more } };
}
function purseCheck(p2, youngAll, creditSum) {
  const free = !(p2.sum.needsInitial || p2.sum.gets < p2.sum.pays);
  const money = add(p2.free, p2.locked);
  need(free || youngAll, 106);
  need(free || p2.locked === p2.allMm, 107);
  need(!p2.sum.needsInitial || excess(p2.allIm, money) <= creditSum, 107);
}
var contractsFor = (mark2, money) => shareUp(money, POS_SCALE, mark2);
var rounding = (mark2, s3) => s3.units <= s3.contracts ? 6n : 6n + 2n * (mark2 / POS_SCALE);
function enoughFor(t, feeBps, s3, short) {
  const money = add(short, rounding(t.mark, s3));
  return contractsFor(t.mark, shareUp(money, BPS_DEN, excess(t.mmBps, feeBps)));
}
function smallestPiece(t, feeBps, s3) {
  const priced = contractsFor(t.mark, shareUp(t.minMargin, BPS_DEN, t.mmBps));
  const helps = enoughFor(t, feeBps, s3, 0n);
  return t.mmBps <= feeBps ? MOST : max(1n, max(priced, helps));
}
function needed(t, feeBps, s3, held, short, smallest) {
  const enough = max(smallest, enoughFor(t, feeBps, s3, short));
  return excess(held, enough) <= smallest ? held : enough;
}
function taken(held, asks, want, smallest) {
  const qty = min(asks, want);
  need(qty === want || smallest <= qty && smallest <= (held - qty) / 2n, 103);
  return qty;
}
function feeFor(t, feeBps, s3, had, held, lock, qty) {
  const fee = mulDivFloor(mulDivFloor(qty, t.mark, POS_SCALE), feeBps, BPS_DEN);
  const units2 = qty === held ? had : mulDivCeil(qty, s3.units, s3.contracts);
  return min(fee, mulDivFloor(lock, units2, had));
}
var floorOf = (mm) => mulDivFloor(mm, 3n, 5n);
function takeoverAllowed(free, locked, allMm, x, gains) {
  const all2 = add(free, locked), reach = add(free, x.lock);
  const own = reach + min(x.unpaid, MOST - reach);
  return x.lock < x.mm && (all2 + min(gains, MOST - all2) < allMm || own < floorOf(x.mm));
}

// core2/simulate.ts
function attempt(f2, at2) {
  try {
    return { ok: true, ...f2() };
  } catch (e) {
    if (e instanceof Refused) return { ok: false, code: e.code, reason: e.reason, market: at2?.() };
    throw e;
  }
}
var key2 = (k) => k.toBase58();
var get = (markets, k) => {
  const m = markets.get(key2(k));
  if (!m) throw new Error(`market ${key2(k)} was not given`);
  return m;
};
var termsOf = (m) => ({
  mark: m.markPrice,
  imBps: m.imBps,
  mmBps: m.mmBps,
  minMargin: m.minMm,
  lendBps: m.maxFrontBps,
  active: m.status === STATUS.ACTIVE,
  feeBps: m.tradeFeeBps,
  maxContracts: m.maxOi,
  maxMoveBps: m.maxMoveBps,
  premium: m.tradeFeeBps !== 0n
});
var poolOf = (m) => ({ cash: m.realizedPool, insurance: m.insurance, owed: m.totalPosPnl, lent: m.insFronted });
var bookOf = (m) => ({
  long: { k: m.kLong, contracts: m.oiLong, units: m.rawBasisLong },
  short: { k: m.kShort, contracts: m.oiShort, units: m.rawBasisShort },
  pool: poolOf(m),
  openLegs: m.activeLegs,
  fees: m.rewardAccrued,
  premium: m.premiumEwma
});
var withPool = (m, p2) => ({ ...m, realizedPool: p2.cash, insurance: p2.insurance, totalPosPnl: p2.owed, insFronted: p2.lent });
var withBook = (m, b) => ({
  ...withPool(m, b.pool),
  oiLong: b.long.contracts,
  rawBasisLong: b.long.units,
  oiShort: b.short.contracts,
  rawBasisShort: b.short.units,
  activeLegs: b.openLegs,
  rewardAccrued: b.fees,
  premiumEwma: b.premium
});
var sideOfMarket = (m, side) => side === SIDE.LONG ? { k: m.kLong, contracts: m.oiLong, units: m.rawBasisLong } : { k: m.kShort, contracts: m.oiShort, units: m.rawBasisShort };
var youngAt = (m, slot) => young(m.markPrice, slot, m.lastOracleSlot, m.maxStaleness);
var sortedLegs = (p2) => [...p2.legs].sort((a, b) => a.marketId < b.marketId ? -1 : 1);
var header = (p2, capital, legs) => {
  const sum = (f2) => legs.reduce((s3, l) => add(s3, f2(l)), 0n);
  return { ...p2, capital, legs: [...legs].sort((a, b) => a.index - b.index), totalLockedMm: sum((l) => l.lockedMm), totalMm: sum((l) => l.cachedMm), totalIm: sum((l) => l.cachedIm) };
};
var seen = (l, m) => {
  const s3 = sideOfMarket(m, l.side);
  return {
    terms: termsOf(m),
    side: l.side === SIDE.FLAT ? { ...s3, k: l.entryK } : s3,
    pool: poolOf(m),
    trader: { cash: l.lockedMm, units: l.rawBasis, entryK: l.entryK, unpaid: l.posPnl, im: 0n, mm: 0n },
    debt: 0n
  };
};
function settleOne(free, debtSum, q2) {
  const a = settle(q2.side.k, q2.pool, q2.trader);
  const x = setMargins(q2.terms, q2.side, a.trader);
  const lock = min(x.cash, x.mm);
  const paid = payGains(q2.terms, a.pool, { ...x, cash: 0n });
  return {
    free: add(add(free, x.cash - lock), paid.trader.cash),
    debtSum: plus(debtSum, a.unpayable),
    q: { ...q2, pool: paid.pool, trader: { ...paid.trader, cash: lock }, debt: a.unpayable }
  };
}
var keepsUnpaid = (l, m) => settleOne(0n, 0n, seen(l, m)).q.trader.unpaid !== 0n;
var cutTooFar = (contracts, units2) => contracts === 0n ? units2 !== 0n : contracts * 1000n < units2;
function walk(p2, markets, slot, closing) {
  const legs = sortedLegs(p2);
  for (const l of legs) {
    const m = get(markets, l.market);
    need(m.dex.equals(p2.dex), null, "the market is of another dex");
    need(m.marketId === l.marketId, 125);
  }
  let free = p2.capital, debt = 0n;
  for (const l of legs) ({ free, debtSum: debt } = settleOne(free, debt, seen(l, get(markets, l.market))));
  let spare = excess(free, debt);
  if (closing) need(free < debt, 116);
  else need(debt <= free && debt !== MOST, 107);
  const out2 = new Map(markets), after = [], closed = [], found = free, owedBeyond = debt;
  for (const l of legs) {
    const m = get(markets, l.market);
    let { q: q2 } = settleOne(0n, 0n, seen(l, m));
    const pay2 = min(free, q2.debt);
    q2 = { ...q2, pool: collect(q2.pool, pay2), debt: q2.debt - pay2 };
    free -= pay2;
    const more = min(spare, excess(q2.trader.mm, q2.trader.cash));
    spare -= more;
    q2 = { ...q2, trader: { ...q2.trader, cash: q2.trader.cash + more } };
    if (closing && q2.debt !== 0n) {
      const active0 = m.status === STATUS.ACTIVE;
      need(m.status === STATUS.WINDDOWN || active0 && youngAt(m, slot), 106);
      const long = l.side === SIDE.LONG;
      const otherContracts = long ? m.oiShort : m.oiLong, otherUnits = long ? m.rawBasisShort : m.rawBasisLong;
      const fromBuffer = min(q2.debt, m.buffer), buffer = m.buffer - fromBuffer;
      const pool = collect(q2.pool, fromBuffer);
      const gone = q2.side.units <= q2.side.contracts ? q2.trader.units : mulDivFloor(q2.trader.units, q2.side.contracts, q2.side.units);
      const contracts = sub(q2.side.contracts, gone), units2 = sub(q2.side.units, q2.trader.units), open = sub(m.activeLegs, 1n);
      const active = active0 && buffer !== 0n && (q2.side.contracts === 0n || !cutTooFar(contracts, units2) && (contracts === 0n || !cutTooFar(contracts, otherUnits)));
      const others = sub(otherContracts, active ? gone : 0n);
      const next = {
        ...withPool(m, pool),
        buffer,
        activeLegs: open,
        status: active ? STATUS.ACTIVE : STATUS.WINDDOWN,
        statusName: active ? "Active" : "WindDown",
        ...long ? { oiLong: contracts, rawBasisLong: units2, oiShort: others } : { oiShort: contracts, rawBasisShort: units2, oiLong: others }
      };
      out2.set(key2(l.market), next);
      closed.push(l.market);
      continue;
    }
    out2.set(key2(l.market), withPool(m, q2.pool));
    if (l.side === SIDE.FLAT && l.rawBasis === 0n && q2.trader.unpaid === 0n && q2.trader.cash === 0n) continue;
    after.push({ ...l, entryK: q2.trader.entryK, posPnl: q2.trader.unpaid, cachedMm: q2.trader.mm, cachedIm: q2.trader.im, lockedMm: q2.trader.cash });
  }
  return { portfolio: header(p2, spare, after), markets: out2, found, debt: owedBeyond, closed };
}
var simulateRefresh = (p2, markets, slot) => attempt(() => walk(p2, markets, slot, false));
var simulateLiquidate = (p2, markets, slot) => attempt(() => walk(p2, markets, slot, true));
var tableOf = (p2) => {
  const t = Array.from({ length: MAX_LEGS }, () => void 0);
  for (const l of p2.legs) t[l.index] = l;
  return t;
};
var find = (t, market) => t.findIndex((l) => l !== void 0 && l.market.equals(market));
var positionOf = (l) => ({
  long: l?.side === SIDE.LONG ? l.rawBasis : 0n,
  short: l?.side === SIDE.SHORT ? l.rawBasis : 0n,
  entryK: l?.entryK ?? 0n,
  unpaid: l?.posPnl ?? 0n,
  mm: l?.cachedMm ?? 0n,
  im: l?.cachedIm ?? 0n,
  lock: l?.lockedMm ?? 0n
});
function put(t, m, x) {
  let j = find(t, m.market);
  if (j < 0) j = t.findIndex((l) => l === void 0);
  need(j >= 0, null, "noFreePlace");
  const side = x.long !== 0n ? SIDE.LONG : x.short !== 0n ? SIDE.SHORT : SIDE.FLAT;
  t[j] = {
    index: j,
    side,
    sideName: SIDE_NAMES[side],
    marketId: m.marketId,
    market: m.market,
    rawBasis: x.long + x.short,
    entryK: x.entryK,
    posPnl: x.unpaid,
    cachedMm: x.mm,
    cachedIm: x.im,
    lockedMm: x.lock
  };
}
var eraseIfEmpty = (t, market) => {
  const j = find(t, market), l = j < 0 ? void 0 : t[j];
  if (l && l.lockedMm === 0n && l.rawBasis === 0n && l.posPnl === 0n) t[j] = void 0;
};
function checkUpToDate(m, l, capital) {
  const p2 = positionOf(l);
  const side = p2.long !== 0n ? sideOfMarket(m, SIDE.LONG) : p2.short !== 0n ? sideOfMarket(m, SIDE.SHORT) : { k: 0n, contracts: 0n, units: 0n };
  const units2 = add(p2.long, p2.short), contracts = contractsOf(side, units2);
  const mm = marginFor(termsOf(m), side, units2, contracts, m.mmBps), im = marginFor(termsOf(m), side, units2, contracts, m.imBps);
  need((units2 === 0n || p2.entryK === side.k) && p2.mm === mm && p2.im === im && p2.lock <= p2.mm && (capital === 0n || p2.lock === p2.mm), null, "stalePosition");
}
var staleMarket = (m, slot) => m.status === STATUS.ACTIVE && !youngAt(m, slot);
function propAmmQuote(ctx, rows2) {
  need(rows2.length >= 1 && rows2.length <= 8, null, "badRequest");
  need(!ctx.paused, 200);
  need(ctx.halfSpreadBps <= BPS_DEN && ctx.maxFillQty > 0n && (ctx.impactBps === 0n || ctx.maxFillQty <= (U64_MAX2 - ctx.halfSpreadBps) / ctx.impactBps), 103);
  return rows2.map((r9) => {
    need(!r9.oldPrice, 106);
    need(r9.qty > 0n && r9.mark > 0n && r9.mark <= MAX_PRICE2 && r9.bandBps <= 10000n, 103);
    need(ctx.markets.includes(r9.marketId), 201);
    let mine = 0n, other = 0n;
    for (const x of rows2) {
      const v = min(x.qty, ctx.maxFillQty) * x.mark;
      if (x.takerBuys === r9.takerBuys) mine += v;
      else other += v;
    }
    const h = ctx.halfSpreadBps;
    const half = mine === 0n || other === 0n ? h : h - (mine <= other ? h / 2n : h / 2n * other / mine);
    const qty = min(r9.qty, ctx.maxFillQty);
    const distance = min(add(half, mulDivFloor(qty, ctx.impactBps, POS_SCALE)), r9.bandBps);
    const delta = mulDivFloor(r9.mark, distance, 10000n);
    const price2 = r9.takerBuys ? add(r9.mark, delta) : max(1n, r9.mark - delta);
    need(price2 <= MAX_PRICE2, 103);
    return { price: price2, qty };
  });
}
function tradeRun(pa, pb, markets, slot, orders, matcher, at2) {
  need(!pa.owner.equals(pb.owner), null, "both sides have one owner");
  need(pa.dex.equals(pb.dex), null, "the portfolios are of two dexes");
  need(matcher === null || !pb.matcherCtx.equals(PublicKey12.default), null, "the maker takes no orders");
  need(new Set(orders.map((o) => key2(o.market))).size === orders.length, null, "a market is ordered twice");
  need(new Set([...pa.legs, ...pb.legs, ...orders].map((x) => key2(x.market))).size <= MAX_PASSED_MARKETS, null, "too many markets for one call");
  const extra = orders.map((o) => ({ market: o.market, marketId: get(markets, o.market).marketId }));
  const passed = passedMarkets([pa, pb], extra);
  const orderOf = (k) => orders.find((o) => o.market.equals(k));
  const A = tableOf(pa), B = tableOf(pb);
  const traded = passed.filter((x) => (orderOf(x.market)?.qty ?? 0n) > 0n);
  need(matcher === null || traded.length <= 8, null, "moreThanEightTradedMarkets");
  let staleA, staleB;
  for (const x of passed) {
    const m = get(markets, x.market), qty = orderOf(x.market)?.qty ?? 0n;
    at2.m = x.market;
    const la = find(A, x.market) < 0 ? void 0 : A[find(A, x.market)], lb = find(B, x.market) < 0 ? void 0 : B[find(B, x.market)];
    if (matcher) checkUpToDate(m, lb, pb.capital);
    if (staleMarket(m, slot)) {
      if (qty > 0n || la && la.side !== SIDE.FLAT) staleA ??= x.market;
      if (qty > 0n || lb && lb.side !== SIDE.FLAT) staleB ??= x.market;
    }
    if (qty === 0n) {
      checkUpToDate(m, la, pa.capital);
      if (!matcher) checkUpToDate(m, lb, pb.capital);
    }
  }
  let quotes = [];
  at2.m = void 0;
  if (matcher) {
    const rows2 = traded.map((x) => {
      const m = get(markets, x.market), o = orderOf(x.market);
      at2.m = x.market;
      need((o.limit ?? 0n) !== 0n, null, "limitPriceMissing");
      return { marketId: m.marketId, takerBuys: !!o.buy, qty: o.qty, mark: m.markPrice, bandBps: sub(m.imBps, m.mmBps), oldPrice: !(m.status === STATUS.ACTIVE && youngAt(m, slot)) };
    });
    quotes = propAmmQuote(matcher, rows2);
  }
  const out2 = new Map(markets), fills = [];
  let sa = noTally(), sb = noTally();
  const addTally = (s3, n) => ({
    debt: add(s3.debt, n.debt),
    freed: add(s3.freed, n.freed),
    gets: add(s3.gets, n.gets),
    pays: add(s3.pays, n.pays),
    needsInitial: s3.needsInitial || n.needsInitial
  });
  traded.forEach((x, i) => {
    const m = get(markets, x.market), o = orderOf(x.market), t = termsOf(m), book2 = bookOf(m);
    at2.m = x.market;
    need(t.mark !== 0n && m.status <= 1, null, "noPrice");
    const xa = positionOf(A[find(A, x.market)]), xb = positionOf(B[find(B, x.market)]);
    let f2;
    if (matcher) {
      const q2 = quotes[i], buy = !!o.buy;
      const had = worth(buy ? book2.short : book2.long, buy ? xa.short : xa.long);
      need(q2.qty > 0n && q2.qty <= o.qty && q2.price > 0n && q2.price <= MAX_PRICE2, null, "badQuote");
      need(buy ? q2.price <= o.limit : o.limit <= q2.price, null, "limitPrice");
      need(!o.onlyReduce || q2.qty <= had, null, "onlyReduce");
      f2 = fillTaker(buy, t, { qty: q2.qty, price: q2.price }, book2, xa, xb);
      fills.push({ market: x.market, price: q2.price, qty: q2.qty });
    } else {
      const price2 = o.price ?? 0n;
      need(price2 <= MAX_PRICE2, null, "badPrice");
      need(!o.buyerOnlyReduces || o.qty <= worth(book2.short, xa.short), null, "onlyReduce");
      need(!o.sellerOnlyReduces || o.qty <= worth(book2.long, xb.long), null, "onlyReduce");
      f2 = fill(t, { qty: o.qty, price: price2 }, book2, xa, xb);
      fills.push({ market: x.market, price: price2 || t.mark, qty: o.qty });
    }
    put(A, x, f2.a);
    put(B, x, f2.b);
    out2.set(key2(x.market), withBook(m, f2.book));
    sa = addTally(sa, f2.aTally);
    sb = addTally(sb, f2.bTally);
  });
  at2.m = void 0;
  let fa = purseSettled(pa.capital, sa), fb = purseSettled(pb.capital, sb);
  const top = (t, free, k) => {
    const j = find(t, k);
    if (j < 0) return free;
    const l = t[j], more = min(sub(l.cachedMm, l.lockedMm), free);
    t[j] = { ...l, lockedMm: l.lockedMm + more };
    eraseIfEmpty(t, k);
    return free - more;
  };
  for (const x of traded) {
    fa = top(A, fa, x.market);
    fb = top(B, fb, x.market);
  }
  const done = (p2, t, free) => header(p2, free, t.filter((l) => l !== void 0));
  const a = done(pa, A, fa), b = done(pb, B, fb);
  const check2 = (who2, p2, old) => {
    try {
      purseCheck(p2, !old, 0n);
    } catch (e) {
      if (!(e instanceof Refused)) throw e;
      at2.m = e.code === 106 ? old : void 0;
      throw new Refused(e.code, `${e.reason} (${who2})`);
    }
  };
  check2(matcher ? "taker" : "buyer", { free: fa, locked: a.totalLockedMm, allMm: a.totalMm, allIm: a.totalIm, sum: sa }, staleA);
  check2(matcher ? "maker" : "seller", { free: fb, locked: b.totalLockedMm, allMm: b.totalMm, allIm: b.totalIm, sum: sb }, staleB);
  return { a, b, markets: out2, fills };
}
function simulateTrade(a) {
  const at2 = {};
  return attempt(() => tradeRun(a.buyer, a.seller, a.markets, a.slot, a.orders, null, at2), () => at2.m);
}
function simulateTradeWithPropAmm(a) {
  const at2 = {};
  return attempt(() => tradeRun(a.taker, a.maker, a.markets, a.slot, a.orders, a.ctx, at2), () => at2.m);
}
function takeoverRun(loser, taker, markets, slot, market, asks) {
  need(asks > 0n, null, "nothingAsked");
  need(loser !== taker, null, "a portfolio cannot take over itself");
  const m = get(markets, market);
  const passed = passedMarkets([loser, taker]);
  const X2 = tableOf(loser), Y = tableOf(taker);
  const rec = (t2, k) => find(t2, k) < 0 ? void 0 : t2[find(t2, k)];
  let gains = 0n, staleTaker = false;
  for (const x2 of passed) {
    const mx = get(markets, x2.market), lx = rec(X2, x2.market), ly = rec(Y, x2.market);
    checkUpToDate(mx, ly, taker.capital);
    checkUpToDate(mx, lx, loser.capital);
    const unpaid = (lx?.posPnl ?? 0n) | (ly?.posPnl ?? 0n);
    const active = mx.status === STATUS.ACTIVE;
    need(!(active && mx.totalPosPnl <= poolFunds({ lendBps: mx.maxFrontBps }, poolOf(mx)) && unpaid !== 0n), null, "refreshFirst");
    if (active && youngAt(mx, slot)) gains = plus(gains, lx?.posPnl ?? 0n);
    if (active && !youngAt(mx, slot) && ly && ly.side !== SIDE.FLAT) staleTaker = true;
  }
  need(m.status === STATUS.ACTIVE, null, "marketNotActive");
  need(!staleTaker && youngAt(m, slot), 106);
  const t = termsOf(m), book2 = bookOf(m), x = positionOf(rec(X2, market)), y = positionOf(rec(Y, market));
  const purse = (p3) => ({ free: p3.capital, locked: p3.totalLockedMm, allMm: p3.totalMm, allIm: p3.totalIm, sum: noTally() });
  let p2 = purse(loser), q2 = purse(taker);
  need(takeoverAllowed(p2.free, p2.locked, p2.allMm, x, gains), 116);
  need((x.long === 0n || y.short === 0n) && (x.short === 0n || y.long === 0n), 103);
  const long = x.long !== 0n;
  const side = long ? { ...book2.long, k: 0n } : { ...book2.short, k: 0n };
  const units2 = x.long + x.short, held = worth(side, units2);
  need(held > 0n, 103);
  const smallest = smallestPiece(t, m.liqFeeBps, side);
  const qty = taken(held, asks, needed(t, m.liqFeeBps, side, held, sub(x.mm, x.lock), smallest), smallest);
  const fee = feeFor(t, m.liqFeeBps, side, units2, held, x.lock, qty);
  const paid = { ...x, lock: x.lock - fee };
  const f2 = fillTaker(long, { ...t, feeBps: 0n }, { qty, price: 0n }, book2, y, paid);
  p2 = purseAdd(p2, x, f2.b, f2.bTally);
  p2 = { ...p2, free: purseSettled(p2.free, p2.sum) };
  const takerTally = { ...f2.aTally, gets: add(f2.aTally.gets, fee) };
  q2 = purseAdd(q2, y, f2.a, takerTally);
  q2 = { ...q2, free: purseSettled(q2.free, q2.sum) };
  const tl = topUp(p2, f2.b), tt = topUp(q2, f2.a);
  p2 = tl.purse;
  q2 = tt.purse;
  need(q2.locked === q2.allMm, 107);
  need(excess(q2.allIm, add(q2.free, q2.locked)) <= 0n, 107);
  const key_ = { market, marketId: m.marketId };
  put(X2, key_, tl.pos);
  put(Y, key_, tt.pos);
  eraseIfEmpty(X2, market);
  eraseIfEmpty(Y, market);
  const done = (pf, table, free) => header(pf, free, table.filter((l) => l !== void 0));
  return { loser: done(loser, X2, p2.free), taker: done(taker, Y, q2.free), markets: new Map(markets).set(key2(market), withBook(m, f2.book)), contracts: qty, fee };
}
function simulateTakeover(a) {
  return attempt(() => takeoverRun(a.loser, a.taker, a.markets, a.slot, a.market, a.contracts), () => a.market);
}

// core2/health.ts
var PNL_DEN2 = POS_SCALE * K_SCALE;
function unsettledPnl(market, leg) {
  if (leg.side === SIDE.FLAT || leg.rawBasis === 0n) return 0n;
  const k = leg.side === SIDE.LONG ? market.kLong : market.kShort;
  return k >= leg.entryK ? leg.rawBasis * (k - leg.entryK) / PNL_DEN2 : -((leg.rawBasis * (leg.entryK - k) + PNL_DEN2 - 1n) / PNL_DEN2);
}
var totals = (m, side) => side === SIDE.LONG ? { contracts: m.oiLong, units: m.rawBasisLong } : { contracts: m.oiShort, units: m.rawBasisShort };
function legEffQty(market, leg) {
  if (leg.side === SIDE.FLAT) return 0n;
  return contractsOf({ k: 0n, ...totals(market, leg.side) }, leg.rawBasis);
}
var legNotional = (market, leg) => mulDivCeil(legEffQty(market, leg), market.markPrice, POS_SCALE);
function legCloseCapU64(rawBasis, oiSide, rawBasisSide) {
  if (rawBasis === 0n || oiSide === 0n || rawBasisSide === 0n) return 0n;
  return rawBasisSide <= oiSide ? min(rawBasis, oiSide) : min(mulDivFloor(rawBasis, oiSide, rawBasisSide), oiSide);
}
var marketOf = (markets, k) => {
  const m = markets.get(k.toBase58());
  if (!m) throw new Error(`market ${k.toBase58()} was not given`);
  return m;
};
var isYoung = (m, slot) => young(m.markPrice, slot, m.lastOracleSlot, m.maxStaleness);
function portfolioHealth(p2, markets, slot) {
  const r9 = simulateRefresh(p2, markets, slot);
  const broke = !r9.ok && r9.code === 107;
  if (!r9.ok && !broke) throw new Error(`refresh cannot be simulated: ${r9.reason}`);
  const after = r9.ok ? r9.portfolio : p2, mk2 = r9.ok ? r9.markets : markets;
  const gains = after.legs.reduce((s3, l) => {
    const m = marketOf(mk2, l.market);
    return m.status === STATUS.ACTIVE && isYoung(m, slot) ? plus(s3, l.posPnl) : s3;
  }, 0n);
  let equity = p2.capital + p2.totalLockedMm, mmAll = 0n, imAll = 0n;
  const legs = p2.legs.map((l) => {
    const m = marketOf(markets, l.market), side = sideOfMarket(m, l.side);
    const size = legEffQty(m, l);
    const set = setMargins(termsOf(m), side, { cash: 0n, units: l.side === SIDE.FLAT ? 0n : l.rawBasis, entryK: 0n, unpaid: 0n, im: 0n, mm: 0n });
    const open = unsettledPnl(m, l), face = open + l.posPnl;
    const pnl = face <= 0n || m.status <= STATUS.WINDDOWN ? face : m.status === STATUS.RESOLVED ? claimable(m, face) : 0n;
    equity += pnl;
    mmAll += set.mm;
    imAll += set.im;
    const now2 = after.legs.find((x) => x.market.equals(l.market));
    const active = m.status === STATUS.ACTIVE, young2 = isYoung(m, slot);
    const eligible = broke ? false : !!now2 && now2.side !== SIDE.FLAT && active && young2 && worth(side, now2.rawBasis) > 0n && takeoverAllowed(after.capital, after.totalLockedMm, after.totalMm, { lock: now2.lockedMm, mm: now2.cachedMm, unpaid: now2.posPnl }, gains);
    return {
      market: l.market,
      marketId: l.marketId,
      side: l.side === SIDE.LONG ? "long" : l.side === SIDE.SHORT ? "short" : "flat",
      size,
      closeSize: l.side === SIDE.FLAT ? 0n : legCloseCapU64(l.rawBasis, totals(m, l.side).contracts, totals(m, l.side).units),
      notional: legNotional(m, l),
      unsettledPnl: open,
      unpaid: now2?.posPnl ?? 0n,
      pnl,
      maintenanceMargin: set.mm,
      initialMargin: set.im,
      locked: now2?.lockedMm ?? 0n,
      status: m.status,
      priceIsYoung: young2,
      takeoverAllowed: eligible
    };
  });
  const state2 = broke ? "broke" : legs.some((l) => l.takeoverAllowed) ? "takeover" : after.totalLockedMm + after.capital < after.totalMm ? "belowMaintenance" : "healthy";
  return { legs, equity, maintenanceMargin: mmAll, initialMargin: imAll, free: after.capital, locked: after.totalLockedMm, broke, state: state2 };
}
function liquidationPrice(p2, markets, slot, market) {
  const m = marketOf(markets, market), leg = p2.legs.find((l) => l.market.equals(market));
  if (!leg || leg.side === SIDE.FLAT || m.status !== STATUS.ACTIVE || m.markPrice === 0n) return null;
  const long = leg.side === SIDE.LONG;
  const at2 = (price2) => {
    const moved = attempt(() => moveCounters(m, price2, false, 0n));
    return moved.ok ? { ...m, kLong: moved.kLong, kShort: moved.kShort, markPrice: price2, lastOracleSlot: slot } : null;
  };
  const bad = (price2) => {
    const next = at2(price2);
    if (!next) return true;
    const all2 = new Map(markets).set(market.toBase58(), next);
    const r9 = simulateRefresh(p2, all2, slot);
    if (!r9.ok) return true;
    const now2 = r9.portfolio.legs.find((x) => x.market.equals(market));
    if (!now2 || now2.side === SIDE.FLAT) return true;
    if (worth(sideOfMarket(next, now2.side), now2.rawBasis) === 0n) return false;
    const gains = r9.portfolio.legs.reduce((s3, l) => {
      const x = marketOf(r9.markets, l.market);
      return x.status === STATUS.ACTIVE && isYoung(x, slot) ? plus(s3, l.posPnl) : s3;
    }, 0n);
    return takeoverAllowed(r9.portfolio.capital, r9.portfolio.totalLockedMm, r9.portfolio.totalMm, { lock: now2.lockedMm, mm: now2.cachedMm, unpaid: now2.posPnl }, gains);
  };
  if (bad(m.markPrice)) return m.markPrice;
  const first = (f2, ok, no2) => {
    while ((no2 > ok ? no2 - ok : ok - no2) > 1n) {
      const mid = (ok + no2) / 2n;
      if (f2(mid)) no2 = mid;
      else ok = mid;
    }
    return no2;
  };
  const end = long ? 1n : maxPriceOf(m), step2 = long ? -1n : 1n;
  if (end === m.markPrice) return null;
  const paid = (price2) => {
    const x = at2(price2);
    return !x || !keepsUnpaid(leg, x);
  };
  let from = m.markPrice;
  if (!paid(from) && paid(end)) {
    const turn = first(paid, from, end), last = turn - step2;
    if (last !== from && bad(last)) return first(bad, from, last);
    if (bad(turn)) return turn;
    from = turn;
  }
  return from !== end && bad(end) ? first(bad, from, end) : null;
}
function withdrawable(p2, markets, slot) {
  const r9 = simulateRefresh(p2, markets, slot);
  if (!r9.ok) return { amount: 0n, reason: r9.code === 107 ? "owes more than it has free" : r9.reason };
  for (const l of r9.portfolio.legs) {
    if (l.side === SIDE.FLAT) continue;
    const m = marketOf(r9.markets, l.market);
    if (m.status === STATUS.ACTIVE && !isYoung(m, slot)) return { amount: 0n, reason: "a price of an open position is too old" };
    if (l.lockedMm < l.cachedMm) return { amount: 0n, reason: "a position does not have its full maintenance margin locked" };
  }
  const q2 = r9.portfolio;
  const amount = min(q2.capital, excess(q2.capital + q2.totalLockedMm, q2.totalIm));
  return { amount, reason: amount === 0n ? "nothing is free above the initial margin" : null };
}
var claimable = (m, gain) => m.resolvedDen === 0n ? 0n : gain * m.resolvedNum / m.resolvedDen;
function marketActions(m, slot) {
  return {
    canStartWindDown: m.status === STATUS.ACTIVE && m.lastOracleSlot <= slot && m.maxStaleness < slot - m.lastOracleSlot,
    canResolve: m.status === STATUS.WINDDOWN && m.oiLong === 0n && m.oiShort === 0n && m.rawBasisLong === 0n && m.rawBasisShort === 0n && m.activeLegs === 0n,
    canClose: m.status === STATUS.RESOLVED && m.activeLegs === 0n && m.totalPosPnl === 0n && m.realizedPool === 0n && m.insurance === 0n && m.buffer === 0n && m.rewardAccrued === 0n
  };
}
function canClearPosition(m, leg) {
  if (m.status > STATUS.WINDDOWN || leg.side === SIDE.FLAT || leg.marketId !== m.marketId) return false;
  const side = sideOfMarket(m, leg.side);
  return leg.entryK === side.k && (m.status === STATUS.WINDDOWN || worth(side, leg.rawBasis) === 0n);
}

// e2e/litesvm/launcherworld.ts
var TERMS = { imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 100n, maxMoveBps: 50n, maxOi: 10000000000n, maxStaleness: 600n, minMm: 1000n, fundingCfg: 0n };
var LauncherWorld = class extends RelayWorld {
  owner_ = Keypair3.generate();
  lcfg = Keypair3.generate();
  registry = Keypair3.generate();
  regIdx = /* @__PURE__ */ new Map();
  bps = { protocol: 3000n, buffer: 2000n };
  pool = { cooldown: 150n, delay: 1500n };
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
  feed(tag2, price2 = 100000000n) {
    const s3 = this.source(tag2, price2);
    this.register(s3);
    return s3;
  }
  registerFeedIx(s3, by = this.owner_.publicKey, type = 1) {
    return registerFeed(this.launcher, { cfg: this.lcfg.publicKey, registry: this.registry.publicKey, protocolOwner: by, feed: s3.key, feedType: type, shard: s3.shard, bump: s3.bump });
  }
  register(s3) {
    this.must(this.registerFeedIx(s3), [this.owner_]);
    this.regIdx.set(s3.key.toBase58(), this.regIdx.size);
  }
  idx(s3) {
    return this.regIdx.get(s3.key.toBase58());
  }
  plan(src2, cls, terms = {}, quote2, creator = Keypair3.generate()) {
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
      src: src2,
      idx: this.idx(src2),
      quote: quote2 && { src: quote2, idx: this.idx(quote2) },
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
      oracleBump: l.cls === 1 ? deriveRelayPda(this.relay, l.oracleCfg.publicKey)[1] : PublicKey13.findProgramAddressSync([Buffer.from("orac"), l.oracleCfg.publicKey.toBuffer()], this.adapter)[1],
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
    return new TransactionInstruction9({ programId: this.insurance, data: d, keys: [w2(l.pool), w2(this.payer.publicKey, true), r2(l.market.publicKey), r2(this.dex), r2(this.mint), r2(this.core), r2(SystemProgram9.programId)] });
  }
  relayOf(l) {
    return { cfg: l.oracleCfg.publicKey, pda: l.auth, market: l.market.publicKey, src: l.src };
  }
  oracleIx(l, o = {}) {
    return l.cls === 1 ? withKey(this.relayIx(l.oracleCfg.publicKey, l.market.publicKey, l.src, o), 3, o.guardian ?? this.owner_.publicKey) : this.adapterInitIx(l.oracleCfg.publicKey, l.market.publicKey, { key: l.src.key, type: 1, feedId: l.src.feedId }, { quote: l.quote && { key: l.quote.src.key, type: 1, feedId: l.quote.src.feedId }, ...o });
  }
  /** steps 1 and 2: the market, its oracle, its buffer pool */
  launch(src2, cls, terms = {}, o = {}, quote2) {
    const l = this.plan(src2, cls, terms, quote2);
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
  live(src2, cls, terms = {}, p2 = 100000000n, o = {}) {
    const l = this.launch(src2, cls, terms, o);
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
    return distribute(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, percolator: this.core, dex: this.dex, market: l.market.publicKey, splitPda: l.split, mint: this.mint, dexVault: this.vault, protocolTok: t.protocol, creatorTok: t.creator, tokenProgram: TOKEN, bufTok: t.transit, bufPool: l.pool });
  }
  /** somebody with `amount` and an empty receipt for the market's buffer pool */
  staker(l, amount) {
    const k = Keypair3.generate(), receipt = Keypair3.generate(), tok = this.token(k.publicKey, amount), i = this.insurance;
    this.lamports(k.publicKey, 1e9);
    const own = { pool: l.pool, receipt: receipt.publicKey, owner: k.publicKey, dex: this.dex, market: l.market.publicKey, mint: this.mint, vault: this.vault, percolatorProgram: this.core };
    return {
      k,
      receipt,
      tok,
      shares: () => parseModuleInsReceipt(this.data(receipt.publicKey)).shares,
      new_: this.createIx(receipt.publicKey, i, MODULE_INS_RECEIPT_SIZE),
      put: (a = amount, fresh2 = true) => insDeposit(i, { ...own, sourceToken: tok, amount: a, minShares: 0n, freshReceipt: fresh2 }),
      ask: (shares) => insRequestWithdraw(i, { ...own, shares }),
      take: (shares) => insWithdraw(i, { ...own, destToken: tok, shares, minPayout: 1n, poolKind: 1 })
    };
  }
  stake(l, amount) {
    const s3 = this.staker(l, amount);
    this.must([s3.new_, s3.put()], [s3.receipt, s3.k]);
    return s3;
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
import { PublicKey as PublicKey14, TransactionInstruction as TransactionInstruction10, SystemProgram as SystemProgram10 } from "@solana/web3.js";
var w7 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r7 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var SET_SIZE = 640;
var FEED_SIZE3 = 576;
var KEYS_MAX = 8;
var BATCH_MAX = 28;
var ROOT_SEED2 = Buffer.from("pfrt");
var BPF_UPGRADEABLE2 = new PublicKey14("BPFLoaderUpgradeab1e11111111111111111111111");
var deriveRoot = (prog) => PublicKey14.findProgramAddressSync([ROOT_SEED2], prog);
var programDataOf2 = (prog) => PublicKey14.findProgramAddressSync([prog.toBuffer()], BPF_UPGRADEABLE2)[0];
var DEFAULT_PARAMS = { k: 2n, maxAgeSlots: 75n, maxAgeSecs: 30n, maxFutureSecs: 10n, bandBps: 50n, confCapBps: 50n };
var u645 = (b, off, v) => b.writeBigUInt64LE(v, off);
var u83 = (b, off, v) => b.writeUInt8(v, off);
var hash = (h) => {
  if (h.length !== 32) throw new Error(`a policy hash has 32 bytes, got ${h.length}`);
  return h;
};
function writeParams(b, off, p2) {
  u645(b, off, p2.k);
  u645(b, off + 8, p2.maxAgeSlots);
  u645(b, off + 16, p2.maxAgeSecs);
  u645(b, off + 24, p2.maxFutureSecs);
  u645(b, off + 32, p2.bandBps);
  u645(b, off + 40, p2.confCapBps);
}
function initRoot2(prog, a) {
  const d = Buffer.alloc(152);
  d[0] = 0;
  a.admin.toBuffer().copy(d, 8);
  a.guardian.toBuffer().copy(d, 40);
  a.pauser0.toBuffer().copy(d, 72);
  a.pauser1.toBuffer().copy(d, 104);
  u645(d, 136, a.addDelaySlots);
  const [root] = deriveRoot(prog);
  return new TransactionInstruction10({ programId: prog, data: d, keys: [
    w7(root),
    w7(a.authority, true),
    r7(SystemProgram10.programId),
    r7(prog),
    r7(programDataOf2(prog))
  ] });
}
function initSet(prog, a) {
  if (a.keys.length > KEYS_MAX) throw new RangeError(`initSet: at most ${KEYS_MAX} keys, got ${a.keys.length}`);
  const d = Buffer.alloc(8 + 48 + 32 * a.keys.length);
  d[0] = 1;
  d[1] = a.keys.length;
  writeParams(d, 8, a.params);
  a.keys.forEach((k, i) => k.toBuffer().copy(d, 56 + 32 * i));
  return new TransactionInstruction10({ programId: prog, data: d, keys: [w7(a.set), w7(deriveRoot(prog)[0]), r7(a.admin, true)] });
}
function initFeed(prog, a) {
  const d = Buffer.alloc(48);
  d[0] = 2;
  d.writeInt8(a.unitExp, 1);
  hash(a.policyHash).copy(d, 8, 0, 32);
  u645(d, 40, a.capUsd);
  return new TransactionInstruction10({ programId: prog, data: d, keys: [w7(a.feed), r7(a.set), w7(deriveRoot(prog)[0]), r7(a.admin, true)] });
}
var policyTagOf = (policyHash) => policyHash.readUInt32LE(0);
function post(prog, a) {
  const B = a.entries.length;
  if (B < 1 || B > BATCH_MAX) throw new RangeError(`post: 1 to ${BATCH_MAX} feeds, got ${B}`);
  const d = Buffer.alloc(40 + 32 * B);
  d[0] = 3;
  u83(d, 1, a.keyIdx);
  d[2] = B;
  (a.digest ?? Buffer.alloc(32)).copy(d, 8, 0, 32);
  a.entries.forEach((e, i) => {
    const o = 40 + 32 * i;
    u645(d, o, e.price);
    u645(d, o + 8, e.conf);
    u645(d, o + 16, e.pubTime);
    d.writeUInt32LE(e.policyTag, o + 24);
  });
  return new TransactionInstruction10({ programId: prog, data: d, keys: [r7(a.pusher, true), r7(a.set), ...a.entries.map((e) => w7(e.feed))] });
}
var pk4 = (b, off) => new PublicKey14(b.subarray(off, off + 32));
var MARK = { root: 1414678096, set: 1413829456, feed: 844252752, feed2: 1094993488 };
var expect = (ok, what) => {
  if (!ok) throw new Error(`not a PushFeed ${what}`);
};
function parseFeed2(b) {
  expect(b.length === FEED_SIZE3 && b.readUInt32LE(0) === MARK.feed && b.readUInt32LE(32) === MARK.feed2, "feed");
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
    set: pk4(b, 40),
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

// e2e/litesvm/userworld.ts
var USER_TERMS = { imBps: 2000n, mmBps: 1000n, maxMoveBps: 90n, maxStaleness: 4500n, tradeFeeBps: 10n, liqFeeBps: 50n, maxOi: 10000n * U };
var UserWorld = class extends LauncherWorld {
  pf = Keypair4.generate().publicKey;
  rc = RC_ID;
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
    const s3 = this.fresh(this.pf, SET_SIZE);
    this.must(initSet(this.pf, { set: s3.publicKey, admin: this.pfAdmin.publicKey, params: DEFAULT_PARAMS, keys: keys.map((k) => k.publicKey) }), [s3, this.pfAdmin]);
    return s3.publicKey;
  }
  setPushIx(by = this.registrar.publicKey, set = this.set_) {
    return setPush(this.relay, { registrar: by, pushProg: this.pf, pushSet: set });
  }
  /** a feed that the admin made; no price yet */
  newFeed(capUsd, set = this.set_) {
    const f2 = this.fresh(this.pf, FEED_SIZE3);
    this.must(initFeed(this.pf, { feed: f2.publicKey, set, admin: this.pfAdmin.publicKey, unitExp: 0, policyHash: this.policy, capUsd }), [f2, this.pfAdmin]);
    return f2.publicKey;
  }
  postIx(i, feed, price2, o = {}) {
    return post(this.pf, { pusher: this.pushers[i].publicKey, set: this.set_, keyIdx: i, entries: [{ feed, price: price2, conf: o.conf ?? 0n, pubTime: o.ts ?? this.ts, policyTag: policyTagOf(this.policy) }] });
  }
  /** every pusher posts its own price (null: this one is silent) */
  posts(feed, prices) {
    prices.forEach((p2, i) => {
      if (p2 !== null) this.must(this.postIx(i, feed, p2), [this.pushers[i]]);
    });
  }
  all(feed, price2) {
    this.posts(feed, [price2, price2, price2]);
  }
  feedOf(k) {
    return parseFeed2(this.data(k));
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
      spreadBps: 100n,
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
  rent(n) {
    return Number(this.svm.minimumBalanceForRentExemption(BigInt(n)));
  }
  /** the whole creator path: launch, relay, buffer pool, first price, the creator's own pool with `money` in it */
  userMarket(feed, money, terms = {}, dials = {}) {
    const l = this.launched(feed, terms), C2 = l.creator, m = l.market.publicKey;
    this.must([this.oracleIx(l, this.relayOpts()), this.poolIx(l)], [l.oracleCfg]);
    this.wait(1);
    this.must(this.crankIx(this.relayOf(l)));
    const rcfg = deriveRiskCfg(this.rc, m, C2.publicKey)[0], [rcPda, bump] = deriveRcPda(this.rc, rcfg), lp = Keypair4.generate();
    const old = (this.oldPools || this.openPools) && !this.closed, step2 = this.of(m, "maxMoveBps");
    if (old) this.setMarket(m, { maxMoveBps: 50n });
    this.must([
      ...prepareCfgIxs(this.rc, { market: m, creator: C2.publicKey, payer: C2.publicKey, lamports: this.rent(RC_CFG_SIZE) }),
      createProgramAccount({ payer: C2.publicKey, account: lp.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      initRisk(this.rc, { cfg: rcfg, payer: C2.publicKey, percolator: this.core, dex: this.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: this.dials(C2.publicKey, dials), launcherRecord: l.record.publicKey })
    ], [C2, lp]);
    if (old) this.setMarket(m, { maxMoveBps: step2 });
    this.portfolios.push(lp.publicKey);
    this.must(this.payIx(6, lp.publicKey, C2.publicKey, this.token(C2.publicKey, money), money), [C2]);
    return { l, feed, rcfg, rcPda, lp: lp.publicKey, id: parseMarket(this.data(m)).marketId };
  }
  mkt(u2) {
    return u2.l.market.publicKey;
  }
  mark(u2) {
    return this.of(this.mkt(u2), "markPrice");
  }
  oi(u2) {
    return this.of(this.mkt(u2), "oiLong");
  }
  crankUser(u2) {
    return this.send(this.crankIx(this.relayOf(u2.l)));
  }
  checkIx(u2, o = {}) {
    return feedCheck(this.rc, { cfg: u2.rcfg, market: this.mkt(u2), relayCfg: u2.l.oracleCfg.publicKey, feed: u2.feed, ...o });
  }
  orderIx(u2, o, buys, qty, reduceOnly = false) {
    return trade(this.rc, { cfg: u2.rcfg, percolator: this.core, dex: this.dex, market: this.mkt(u2), marketId: u2.id, lpPortfolio: u2.lp, rcPda: u2.rcPda, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, takerBuys: buys, qty, limitPx: reduceOnly ? void 0 : NO_LIMIT, held: marketsOf(parsePortfolio(this.data(o.pfl))), reduceOnly });
  }
  /** an opening order as the client sends it */
  open(u2, o, buys, qty) {
    return this.send([this.checkIx(u2), this.orderIx(u2, o, buys, qty)], [o.kp]);
  }
  /** close everything, with no check of the feed */
  close(u2, o) {
    const g = this.legs(o.pfl)[this.leg(o.pfl, this.mkt(u2))], long = parsePortfolio(this.data(o.pfl)).legs.find((x) => x.market.equals(this.mkt(u2))).sideName === "long";
    void g;
    return this.send(this.orderIx(u2, o, !long, U64_MAX, true), [o.kp]);
  }
  /** `slots` pass; every `every` slots the pushers post `price` and somebody cranks */
  run(u2, slots, price2, every = 5) {
    const marks = [];
    for (let i = every; i <= slots; i += every) {
      this.wait(every);
      this.posts(u2.feed, price2(i));
      this.crankUser(u2);
      marks.push(this.mark(u2));
    }
    return marks;
  }
};

// e2e/litesvm/gateworld.ts
import { Keypair as Keypair5 } from "@solana/web3.js";
var PYTH_TERMS = { maxMoveBps: 6n, tradeFeeBps: 10n, fundingCfg: packFunding({ base: 100n, max: 5n }) };
var MAX = (1n << 64n) - 1n;
var GateWorld = class extends LauncherWorld {
  rc = RC_ID;
  tag = 32;
  constructor() {
    super();
    this.program(this.rc, OURS_DIR, "risk_controller.so");
  }
  rent(n) {
    return Number(this.svm.minimumBalanceForRentExemption(BigInt(n)));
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
    const src2 = this.feed(this.tag++, p2), l = this.launch(src2, 1, { ...PYTH_TERMS, ...terms }, relay), C2 = l.creator, m = l.market.publicKey;
    this.wait(1);
    this.must(this.priceIxs(l));
    this.wait(1);
    this.price(l, p2);
    this.must(this.activateIx(l));
    const rcfg = deriveRiskCfg(this.rc, m, C2.publicKey)[0], [rcPda, bump] = deriveRcPda(this.rc, rcfg), lp = Keypair5.generate();
    this.must([
      ...prepareCfgIxs(this.rc, { market: m, creator: C2.publicKey, payer: C2.publicKey, lamports: this.rent(RC_CFG_SIZE) }),
      createProgramAccount({ payer: C2.publicKey, account: lp.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      initRisk(this.rc, { cfg: rcfg, payer: C2.publicKey, percolator: this.core, dex: this.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: this.dials(C2.publicKey, dials), launcherRecord: l.record.publicKey })
    ], [C2, lp]);
    this.portfolios.push(lp.publicKey);
    if (money) this.must(this.payIx(6, lp.publicKey, C2.publicKey, this.token(C2.publicKey, money), money), [C2]);
    return { l, rcfg, rcPda, lp: lp.publicKey, id: parseMarket(this.data(m)).marketId, src: src2 };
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
    const s3 = this.send(this.orderIx(p2, o, buys, qty, reduceOnly), [o.kp]);
    return s3.ok ? s3 : this.send([this.checkIx(p2), this.orderIx(p2, o, buys, qty, reduceOnly)], [o.kp]);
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
  tick(p2, px2, slots = 2) {
    this.wait(slots);
    this.post(p2.src, px2);
    return this.crank(p2);
  }
};

// client/orders.ts
import { Ed25519Program, PublicKey as PublicKey17, SYSVAR_INSTRUCTIONS_PUBKEY as SYSVAR_INSTRUCTIONS_PUBKEY2, SystemProgram as SystemProgram11, TransactionInstruction as TransactionInstruction12 } from "@solana/web3.js";
var w8 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r8 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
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
var SEAT_MAGIC = 1414745168;
var SEAT_SIZE = 320;
var SEAT_SEED = Buffer.from("seat");
var ORDER_TAG = Buffer.from("PLORDER1");
var deriveSeat = (program, rcfg, wallet) => PublicKey17.findProgramAddressSync([SEAT_SEED, rcfg.toBuffer(), wallet.toBuffer()], program);
var ALL2 = (1n << 64n) - 1n;
var REST_BIT = 1n << 63n;
function prepareSeatIxs(p2, a) {
  const [seat] = deriveSeat(p2.program, p2.cfg, a.wallet);
  const step2 = () => new TransactionInstruction12({ programId: p2.program, data: Buffer.from([10]), keys: [w8(seat), r8(p2.cfg), r8(a.wallet), r8(SystemProgram11.programId)] });
  return [SystemProgram11.transfer({ fromPubkey: a.payer, toPubkey: seat, lamports: a.lamports }), step2(), step2()];
}
var openSeat = (p2, a) => new TransactionInstruction12({
  programId: p2.program,
  data: head(11, Buffer.concat([words(a.keyEnd ?? 0n), (a.key ?? PublicKey17.default).toBuffer()])),
  keys: [w8(deriveSeat(p2.program, p2.cfg, a.wallet)[0]), r8(p2.cfg), r8(a.wallet, true), r8(p2.percolator), r8(p2.dex), w8(a.portfolio, true)]
});
var seatRecord = (p2, a) => initRec(p2.program, { cfg: p2.cfg, payer: a.payer, takerPortfolio: a.portfolio });
function seatWithdraw(p2, a) {
  if (a.amount <= 0n) throw new RangeError("withdraw: amount");
  return [...a.holds ? [fresh(p2, a.portfolio)] : [], new TransactionInstruction12({
    programId: p2.program,
    data: head(13, words(a.amount)),
    keys: [r8(p2.cfg), w8(deriveSeat(p2.program, p2.cfg, a.wallet)[0]), r8(a.wallet, true), r8(p2.percolator), r8(p2.dex), w8(a.portfolio), w8(a.dest), r8(a.mint), w8(a.vault), r8(a.tokenProgram), r8(p2.market)]
  })];
}
var fresh = (p2, portfolio) => refreshPortfolio(p2.percolator, { dex: p2.dex, portfolio, markets: [p2.market] });
var fillKeys = (p2, seat, portfolio) => [w8(p2.cfg), r8(p2.percolator), r8(p2.dex), w8(p2.market), w8(p2.lpPortfolio), r8(p2.rcPda), w8(portfolio), w8(seat), w8(deriveTakerRec(p2.program, p2.cfg, portfolio)[0])];
function fastFill(p2, a) {
  if (a.quotes.length < 2 || a.quotes.length > 3) throw new RangeError("fill: two or three prices");
  a.quotes.forEach((q2, i) => {
    if (!Number.isInteger(q2.keyIdx) || q2.keyIdx < 0 || q2.keyIdx > 255 || i > 0 && q2.keyIdx <= a.quotes[i - 1].keyIdx) throw new RangeError("fill: keys in rising order");
  });
  const d = Buffer.alloc(48);
  d[0] = 14;
  a.quotes.forEach((q2, i) => {
    d[1 + i] = q2.keyIdx;
    d.writeBigUInt64LE(q2.price, 8 + 8 * i);
  });
  d.writeBigUInt64LE(a.capUsd, 32);
  d.writeBigUInt64LE(a.seenSlot, 40);
  return new TransactionInstruction12({ programId: p2.program, data: d, keys: [...fillKeys(p2, a.seat, a.portfolio), r8(a.relayCfg), r8(a.relayRoot), r8(a.pusherSet), r8(SYSVAR_INSTRUCTIONS_PUBKEY2), r8(a.source), ...a.quotes.map((q2) => r8(q2.key, true))] });
}
function askClose(p2, a) {
  if (a.worst !== void 0 && a.worst <= 0n) throw new RangeError("askClose: a worst price is above 0; leave it out for any price");
  return new TransactionInstruction12({ programId: p2.program, data: head(15, words(a.qty, a.worst ?? 0n)), keys: [w8(a.seat), r8(p2.cfg), r8(a.signer, true)] });
}
var settleClose = (p2, a) => new TransactionInstruction12({ programId: p2.program, data: Buffer.from(a.poolPart ? [16, 1] : [16]), keys: [...fillKeys(p2, a.seat, a.portfolio), r8(a.relayCfg), r8(a.price)] });
var dropClose = (p2, a) => new TransactionInstruction12({ programId: p2.program, data: Buffer.from([17]), keys: [w8(a.seat), r8(p2.cfg), r8(a.signer, true)] });
var closeWinner = (p2, a) => new TransactionInstruction12({ programId: p2.program, data: Buffer.from([21]), keys: [w8(p2.cfg), r8(p2.market), r8(p2.lpPortfolio), w8(a.seat), r8(a.portfolio), w8(deriveTakerRec(p2.program, p2.cfg, a.portfolio)[0])] });
function lossBook(cfg, x) {
  if (parseRiskCfg(Buffer.from(cfg)).version !== RC_CFG_ORDERS || !isUserMarket(x)) return null;
  const q2 = (o) => Buffer.from(cfg).readBigUInt64LE(o), P = 1000000n, max0 = (v) => v > 0n ? v : 0n, dt = max0(x.slot - q2(408));
  const gone = x.position * (q2(400) - x.mark), fade = x.equity / 10n * (dt < 78840000n ? dt : 78840000n) / 216000n, was = max0(q2(392) - fade), all2 = x.equity + (x.owed ?? 0n);
  const loss = gone > 0n ? was + (gone + P - 1n) / P : max0(was - -gone / P);
  return { loss, room: 2n * max0(x.equity / 10n - loss), closeWinners: loss > all2 / 5n || ((x.position < 0n ? -x.position : x.position) * x.mark + P - 1n) / P > all2 / 2n };
}
var closeUnder = (p2, a) => {
  if (a.seats.length < 1 || a.seats.length > 8) throw new Error("1 to 8 seats");
  return overSeats(p2, 22, a);
};
var overSeats = (p2, op, a) => new TransactionInstruction12({ programId: p2.program, data: Buffer.from([op]), keys: [
  w8(p2.cfg),
  r8(p2.percolator),
  r8(p2.dex),
  w8(p2.market),
  w8(p2.lpPortfolio),
  r8(p2.rcPda),
  r8(a.relayCfg),
  r8(a.source),
  ...a.seats.flatMap((s3) => [w8(s3.portfolio), w8(s3.seat), w8(deriveTakerRec(p2.program, p2.cfg, s3.portfolio)[0])])
] });
var closeTwo = (p2, a) => overSeats(p2, 23, { ...a, seats: [a.long, a.short] });
function sideOver(cfg, x) {
  if (parseRiskCfg(Buffer.from(cfg)).version !== RC_CFG_ORDERS || !isUserMarket(x) || x.markPrice === 0n) return 0n;
  const rec = (o) => Buffer.from(cfg).readBigUInt64LE(o), max0 = (v) => v > 0n ? v : 0n, least = (a, b) => a < b ? a : b, most = (x.equity + (x.owed ?? 0n)) / 2n * 1000000n / x.markPrice;
  const held = (units2, oi, raw, pool) => least(raw <= oi ? units2 : units2 * oi / raw, max0(oi - max0(pool)));
  const l = held(rec(440), x.oiLong, x.rawBasisLong, x.position), s3 = held(rec(448), x.oiShort, x.rawBasisShort, -x.position);
  return max0((l < s3 ? s3 : l) - most);
}
var closeSeat = (p2, a) => new TransactionInstruction12({ programId: p2.program, data: Buffer.from([19]), keys: [w8(deriveSeat(p2.program, p2.cfg, a.wallet)[0]), r8(p2.cfg), w8(a.wallet, true), r8(p2.percolator), w8(a.portfolio)] });
function parseSeat(p2, wallet, address, a) {
  const s3 = seatFields(p2.program, a);
  if (!s3.wallet.equals(wallet) || !s3.rcfg.equals(p2.cfg) || !address.equals(deriveSeat(p2.program, p2.cfg, wallet)[0])) throw new Error("this seat belongs to another wallet or pool");
  return s3;
}
function seatFields(program, a) {
  const b = Buffer.from(a.data);
  if (!a.owner.equals(program) || b.length !== SEAT_SIZE || b.readUInt32LE(0) !== SEAT_MAGIC || b[5] !== 1 || b[6] > 2) throw new Error("not a seat");
  const k = (i) => new PublicKey17(b.subarray(i, i + 32)), u2 = (i) => b.readBigUInt64LE(i);
  return {
    bump: b[4],
    asked: b[6] !== 0,
    forced: b[6] === 2,
    seq: u2(8),
    wallet: k(16),
    rcfg: k(48),
    portfolio: k(80),
    askQty: u2(112),
    askWorst: u2(120),
    askSlot: u2(128),
    ownSlot: u2(128) + BigInt(b[7]),
    askTime: u2(136),
    restBase: u2(304),
    restUsed: u2(312),
    keys: [0, 1, 2, 3].map((i) => ({ place: i, key: k(144 + 40 * i), end: u2(176 + 40 * i) })).filter((x) => !x.key.equals(PublicKey17.default))
  };
}
function cancelResting(p2, a) {
  let m = ALL2;
  if (a.which !== "all") {
    m = 0n;
    for (const n of a.which) {
      if (n < a.restBase || n >= a.restBase + 64n) throw new RangeError("cancel: this number is over");
      m |= 1n << n - a.restBase;
    }
    if (m === 0n || m === ALL2) throw new RangeError('cancel: none, or say "all"');
  }
  return new TransactionInstruction12({ programId: p2.program, data: head(20, words(m)), keys: [w8(a.seat), r8(p2.cfg), r8(a.signer, true)] });
}
function fillEvent(logs) {
  for (const l of logs) {
    const m = /^Program log: 0xaa, (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+)$/.exec(l);
    if (m) return { seq: BigInt(m[1]), px: BigInt(m[2]), qty: BigInt(m[3]), exit: BigInt(m[4]) === 1n };
  }
  return null;
}

// e2e/litesvm/orderworld.ts
var NO_CAP = 100000000000000n;
var rawFill = (p2, a) => {
  const ix = fastFill(p2, { ...a, quotes: a.quotes.slice(0, 3).map((q2, i) => ({ ...q2, keyIdx: i })) });
  a.quotes.forEach((q2, i) => {
    ix.data[1 + i] = q2.keyIdx;
  });
  return ix;
};
var rawOrder = (k, o) => {
  const w9 = (v) => {
    const b = Buffer.alloc(8);
    b.writeBigUInt64LE(v);
    return b;
  };
  return Ed25519Program2.createInstructionWithPrivateKey({ privateKey: k.secretKey, message: Buffer.concat([ORDER_TAG, o.seat.toBuffer(), w9(o.seq), w9(o.qty), w9(o.worst), w9((o.buys ? 1n : 0n) | (o.reduceOnly ? 2n : 0n) | (o.resting ? 4n : 0n) | (o.above ? 8n : 0n)), w9(o.madeSlot), w9(o.lastSlot), w9(o.trigger ?? 0n)]) });
};
var OrderWorld = class extends UserWorld {
  /** `open`: an open dex, where ordinary wallets are too. A pool of a user's market is refused there, but for one of the older program (`oldPools`). */
  constructor(o = {}) {
    super((DEX_MODE.closed = !o.open, {}));
    this.tag = 32;
    this.oldPools = false;
  }
  /** a pool on a Pyth feed, as GateWorld makes it, with its terms */
  pyth(money = 20000n * U, terms = {}, dials = {}, px2 = 100n * U, old = false) {
    this.oldPools = old;
    const p2 = GateWorld.prototype.pool_.call(this, money, terms, { spreadBps: 20n, lLaunch: 300n, lev: [500n, 700n, 1000n], ...dials }, px2);
    this.oldPools = false;
    return p2;
  }
  /** a pool of a user token on a feed of our pushers */
  user(money = 20000n * U, terms = {}, dials = {}, px2 = 100n * U, cap = 1000000n * U) {
    const f2 = this.newFeed(cap);
    this.all(f2, px2);
    const u2 = this.userMarket(f2, money, terms, { spreadBps: 100n, ...dials }), p2 = { ...u2, src: this.src(f2) };
    return p2;
  }
  at(p2) {
    return { program: this.rc, cfg: p2.rcfg, percolator: this.core, dex: this.dex, market: p2.l.market.publicKey, lpPortfolio: p2.lp, rcPda: p2.rcPda };
  }
  markOf(p2) {
    return this.of(p2.l.market.publicKey, "markPrice");
  }
  held(k) {
    return marketsOf(parsePortfolio(this.data(k)));
  }
  size(p2, s3) {
    const l = parsePortfolio(this.data(s3.pfl)).legs.find((x) => x.market.equals(p2.l.market.publicKey) && x.side !== 0);
    return l ? l.sideName === "long" ? l.rawBasis : -l.rawBasis : 0n;
  }
  refreshOf(k) {
    return refreshPortfolio(this.core, { dex: this.dex, portfolio: k, markets: this.held(k).map((m) => m.market) });
  }
  fresh_(p2, s3) {
    return [s3.pfl, p2.lp].filter((k) => this.held(k).length).map((k) => this.refreshOf(k));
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
  seatIxs(p2, kp, pfl, key3, keyEnd = MAX) {
    const a = this.at(p2);
    return [
      ...prepareSeatIxs(a, { wallet: kp.publicKey, payer: kp.publicKey, lamports: this.rent(SEAT_SIZE) }),
      createProgramAccount({ payer: kp.publicKey, account: pfl.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      openSeat(a, { wallet: kp.publicKey, portfolio: pfl.publicKey, key: key3?.publicKey, keyEnd: key3 ? keyEnd : 0n }),
      seatRecord(a, { payer: kp.publicKey, portfolio: pfl.publicKey })
    ];
  }
  sit(p2, money, wallet = 0n, kp = Keypair7.generate(), keyEnd = MAX) {
    this.lamports(kp.publicKey, 1e9);
    const pfl = Keypair7.generate(), key3 = Keypair7.generate(), tok = this.token(kp.publicKey, money + wallet);
    this.must(this.seatIxs(p2, kp, pfl, key3, keyEnd), [kp, pfl]);
    this.portfolios.push(pfl.publicKey);
    if (money) this.must(this.payIx(6, pfl.publicKey, kp.publicKey, tok, money), [kp]);
    return { kp, key: key3, tok, pfl: pfl.publicKey, seat: deriveSeat(this.rc, p2.rcfg, kp.publicKey)[0], pool: p2, first: this.data(deriveSeat(this.rc, p2.rcfg, kp.publicKey)[0]).readBigUInt64LE(8) };
  }
  /** how many order numbers are used up */
  used(s3) {
    return this.seatOf(s3).seq - s3.first;
  }
  seatOf(s3) {
    return parseSeat(this.at(s3.pool), s3.kp.publicKey, s3.seat, this.get(s3.seat));
  }
  order(s3, a) {
    return { seat: a.seat ?? s3.seat, seq: a.seq ?? this.seatOf(s3).seq, qty: a.qty, worst: a.worst ?? (a.buys ? 1000000000000n : 1n), buys: a.buys, reduceOnly: a.ro, madeSlot: a.made ?? this.slot, lastSlot: a.last ?? this.slot + 15n, resting: a.rest, trigger: a.trigger, above: a.above };
  }
  /** not `orderMessage`: tests sign what the client refuses, too */
  signed(s3, a) {
    return rawOrder(a.signer ?? s3.key, this.order(s3, a));
  }
  fillIx(s3, q2) {
    const p2 = s3.pool, idx = q2.idx ?? [0, 1], keys = q2.keys ?? idx.map((i) => this.pushers[i] ?? this.pushers[0]), px2 = Array.isArray(q2.px) ? q2.px : idx.map(() => q2.px);
    return rawFill(this.at(p2), { seat: s3.seat, portfolio: s3.pfl, relayCfg: q2.relayCfg ?? p2.l.oracleCfg.publicKey, relayRoot: q2.root ?? this.root, pusherSet: q2.set ?? this.set_, source: q2.source ?? p2.src.key, quotes: idx.map((k, i) => ({ keyIdx: k, key: keys[i].publicKey, price: px2[i] })), capUsd: q2.cap ?? NO_CAP, seenSlot: q2.seen ?? this.slot });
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
  fast(s3, a, q2) {
    const keys = q2.keys ?? (q2.idx ?? [0, 1]).map((i) => this.pushers[i]);
    return this.by(keys[0], [this.signed(s3, a), ...this.fresh_(s3.pool, s3), this.fillIx(s3, q2)], keys);
  }
  exit(s3, px2) {
    return this.fast(s3, { buys: this.size(s3.pool, s3) < 0n, qty: MAX, ro: true }, { px: px2 });
  }
  ask(s3, o = {}) {
    const k = o.signer ?? s3.key;
    return this.send(askClose(this.at(s3.pool), { seat: s3.seat, signer: k.publicKey, qty: o.qty ?? MAX, worst: o.worst }), [k]);
  }
  settleAsk(s3, price2 = s3.pool.src.key) {
    return this.send([...this.fresh_(s3.pool, s3), settleClose(this.at(s3.pool), { seat: s3.seat, portfolio: s3.pfl, relayCfg: s3.pool.l.oracleCfg.publicKey, price: price2 })]);
  }
  closeWinner(s3) {
    return this.send([...this.fresh_(s3.pool, s3), closeWinner(this.at(s3.pool), { seat: s3.seat, portfolio: s3.pfl })]);
  }
  /** closes those of the seats that are under their margin, without a Refresh */
  under(p2, seats, source = p2.src.key) {
    return this.send(closeUnder(this.at(p2), { relayCfg: p2.l.oracleCfg.publicKey, source, seats: seats.map((s3) => ({ seat: s3.seat, portfolio: s3.pfl })) }));
  }
  /** closes a long seat against a short one (op 23), without a Refresh */
  two(p2, long, short, source = p2.src.key) {
    const k = (s3) => ({ seat: s3.seat, portfolio: s3.pfl });
    return this.send(closeTwo(this.at(p2), { relayCfg: p2.l.oracleCfg.publicKey, source, long: k(long), short: k(short) }));
  }
  /** the gains that the market still owes the pool, after a settlement */
  owed(p2) {
    return parsePortfolio(this.data(p2.lp)).legs.filter((x) => x.market.equals(p2.l.market.publicKey) && x.side !== 0).reduce((a, x) => a + x.posPnl, 0n);
  }
  /** what op 23 may close now, as the client reads it */
  over(p2) {
    return sideOver(this.data(p2.rcfg), { ...parseMarket(this.data(p2.l.market.publicKey)), equity: this.money(p2.lp), owed: this.owed(p2), position: this.size(p2, { pfl: p2.lp }) });
  }
  /** the pool's loss book as the client reads it */
  book(p2) {
    const l = parsePortfolio(this.data(p2.lp)).legs.find((x) => x.market.equals(p2.l.market.publicKey) && x.side !== 0);
    return lossBook(this.data(p2.rcfg), { maxMoveBps: parseMarket(this.data(p2.l.market.publicKey)).maxMoveBps, mark: this.markOf(p2), slot: this.slot, equity: this.money(p2.lp), owed: this.owed(p2), position: l ? l.sideName === "long" ? l.rawBasis : -l.rawBasis : 0n });
  }
  drop(s3, k = s3.key) {
    return this.send(dropClose(this.at(s3.pool), { seat: s3.seat, signer: k.publicKey }), [k]);
  }
  /** op 18, which this program does not have any more: a seat takes over the position of `loser` */
  op18(s3, loser, qty) {
    const p2 = s3.pool, d = Buffer.alloc(16), rec = (x) => deriveTakerRec(this.rc, p2.rcfg, x)[0], k = (pubkey, isWritable = true, isSigner = false) => ({ pubkey, isWritable, isSigner });
    d[0] = 18;
    d.writeBigUInt64LE(qty, 8);
    return this.send([...[loser, s3.pfl].filter((x) => this.held(x).length).map((x) => this.refreshOf(x)), new TransactionInstruction13({ programId: this.rc, data: d, keys: [k(p2.rcfg), k(this.core, false), k(this.dex, false), k(p2.l.market.publicKey), k(loser), k(rec(loser)), k(s3.pfl), k(s3.seat), k(rec(s3.pfl)), k(s3.kp.publicKey, false, true)] })], [s3.kp]);
  }
  /** Core Op 15: an ordinary wallet takes over the position of a seat */
  coreTake(p2, loser, taker, qty) {
    const m = p2.l.market.publicKey;
    return this.send([...[loser, taker.pfl].filter((x) => this.held(x).length).map((x) => this.refreshOf(x)), takeover(this.core, { dex: this.dex, loserPortfolio: loser, takerPortfolio: taker.pfl, taker: taker.kp.publicKey, markets: [m], market: m, contracts: qty })], [taker.kp]);
  }
  leave(s3, k = s3.kp) {
    return this.send(closeSeat(this.at(s3.pool), { wallet: s3.kp.publicKey, portfolio: s3.pfl }), [k]);
  }
  /** writes a record by hand, and the sum of all records with it */
  setRec(p2, pfl, mag) {
    const k = deriveTakerRec(this.rc, p2.rcfg, pfl)[0], b = this.data(k), at2 = b[5] === 1 ? 440 : 448, was = b.readBigUInt64LE(8);
    this.patch(k, (x) => x.writeBigUInt64LE(mag, 8));
    this.patch(p2.rcfg, (x) => x.writeBigUInt64LE(x.readBigUInt64LE(at2) - was + mag, at2));
  }
  recOf(p2, pfl) {
    const b = this.data(deriveTakerRec(this.rc, p2.rcfg, pfl)[0]);
    return (b[5] === 1 ? 1n : -1n) * b.readBigUInt64LE(8);
  }
  cancel(s3, which, k = s3.key) {
    return this.send(cancelResting(this.at(s3.pool), { seat: s3.seat, signer: k.publicKey, restBase: this.seatOf(s3).restBase, which }), [k]);
  }
  takeOut(s3, amount, by = s3.kp) {
    const ixs = seatWithdraw(this.at(s3.pool), { wallet: s3.kp.publicKey, portfolio: s3.pfl, holds: this.held(s3.pfl).length > 0, dest: s3.tok, mint: this.mint, vault: this.vault, tokenProgram: TOKEN, amount }), ix = ixs[ixs.length - 1];
    if (!by.publicKey.equals(s3.kp.publicKey)) ix.keys[2] = { ...ix.keys[2], pubkey: by.publicKey };
    return this.send(ixs, [by]);
  }
  /** a Pyth price account of the right feed that is not the push account, with chosen times */
  pythAt(p2, price2, ts, prev = ts - 1n, conf = 0n) {
    const k = Keypair7.generate().publicKey;
    this.set(k, this.data(p2.src.key), this.pythOwner);
    this.patch(k, (b) => {
      b.writeBigInt64LE(price2, 73);
      b.writeBigUInt64LE(conf, 81);
      b.writeBigInt64LE(ts, 93);
      b.writeBigInt64LE(prev, 101);
      b.writeBigUInt64LE(this.slot, 125);
    });
    return k;
  }
  step(p2, px2, slots = 2) {
    this.wait(slots);
    if (p2.src.feedId.equals(this.set_.toBuffer())) this.all(p2.src.key, px2);
    else this.post(p2.src, px2);
    return this.send(this.priceIxs(p2.l));
  }
};

// e2e/rw/economy.ts
import { FailedTransactionMetadata as FailedTransactionMetadata2 } from "litesvm";
var env = (k, d) => process.env[k] ?? d;
var N = (k, d) => Number(env(k, String(d)));
var KS = 10000n;
var S = BigInt(N("SEED", 1)) * 7919n + 13n;
var rnd = () => {
  S = S * 6364136223846793005n + 1442695040888963407n & (1n << 64n) - 1n;
  return Number(S >> 11n) / 2 ** 53;
};
var pick = (a) => a[Math.floor(rnd() * a.length)];
var usd = (x) => BigInt(Math.round(x * 1e6));
{
  const memo = /* @__PURE__ */ new Map(), find2 = PublicKey19.findProgramAddressSync;
  PublicKey19.findProgramAddressSync = (seeds, prog) => {
    const k = seeds.map((x) => Buffer.from(x).toString("hex")).join("/") + prog.toBuffer().toString("hex");
    let r9 = memo.get(k);
    if (!r9) memo.set(k, r9 = find2.call(PublicKey19, seeds, prog));
    return r9;
  };
  const names2 = /* @__PURE__ */ new WeakMap(), b58 = PublicKey19.prototype.toBase58;
  PublicKey19.prototype.toBase58 = function() {
    let r9 = names2.get(this);
    if (r9 === void 0) names2.set(this, r9 = b58.call(this));
    return r9;
  };
}
var Eco = class extends OrderWorld {
  initIx(o = {}, cfg, reg) {
    const t = this;
    t.bps.protocol = 2000n;
    t.bps.buffer = 1200n;
    t.pool.cooldown = 150n;
    t.pool.delay = 4500n;
    return super.initIx({ minTradeFeeBps: 5n, ...o }, cfg ?? t.lcfg.publicKey, reg ?? t.registry.publicKey);
  }
  constructor() {
    super();
    this.svm = this.svm.withSigverify(false).withBlockhashCheck(false).withTransactionHistory(0n);
  }
  /** every settlement of an account that went through, in its order: the second model settles the same accounts at the same moments */
  onSet = () => {
  };
  settled = /* @__PURE__ */ new Map();
  /** every price post that went through */
  onPost;
  info;
  postIx(i, feed, price2, o = {}) {
    const x = super.postIx(i, feed, price2, o);
    (this.info ??= /* @__PURE__ */ new WeakMap()).set(x, [i, price2, o.ts ?? this.ts]);
    return x;
  }
  send(ixs, signers = []) {
    const s3 = super.send(ixs, signers);
    if (s3.ok) for (const x of Array.isArray(ixs) ? ixs : [ixs]) {
      const y = this.info?.get(x);
      if (y) this.onPost?.(y[2], [[y[0], y[1]]]);
    }
    if (s3.ok) {
      for (const x of Array.isArray(ixs) ? ixs : [ixs]) if (x.programId?.equals?.(this.core) && x.data[0] === 10) for (const k of x.keys.slice(1)) {
        const a = k.pubkey.toBase58();
        if (k.isWritable) {
          this.settled.set(a, (this.settled.get(a) ?? 0) + 1);
          this.onSet(a);
        }
      }
    }
    return s3;
  }
  market(k) {
    return parseMarket(this.data(k));
  }
  /** without deriving the address again */
  seatOf(s3) {
    return seatFields(this.rc, this.get(s3.seat));
  }
};
var TERMS2 = { imBps: 2000n, mmBps: 1000n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 90n, maxStaleness: 4500n, minMm: 1000n, fundingCfg: 5n << 32n };
var DIALS = (spread) => ({ lambdaBps: 10000n, kinkBps: BigInt(env("KINK", "5000")), utilMaxBps: BigInt(env("UTIL", "200")), spreadBps: spread, lLaunch: 200n, thr: [5000n * U, 20000n * U, 100000n * U], lev: env("LEVS", "300,500,500").split(",").map(BigInt), epochSlots: 12n, minAgeSlots: 0n, reportTtl: 216000n, nFloorAtoms: 200n * U, venueMode: 0, attMaxTier: 1 });
var DAYS = N("DAYS", 7);
var MIN = Math.round(DAYS * 1440);
var syn = process.env.SYN;
var px;
if (process.env.PX) {
  const a = JSON.parse(fs2.readFileSync(process.env.PX, "utf8"));
  px = Array.from({ length: MIN + 1 }, (_, i) => a[Math.min(i, a.length - 1)] / a[0]);
} else {
  px = [1];
  for (let i = 1; i <= MIN; i++) {
    const g = (rnd() + rnd() + rnd() + rnd() - 2) * 1.73, h = i / 1440;
    let v = 15e-4, m = 0;
    if (syn === "dead") {
      v = i % 240 === 0 ? 4e-3 : 0;
    }
    if (syn === "flat") v = 0;
    if (syn === "pump") {
      v = 6e-3;
      m = h > 2 && h < 3 ? Math.log(8) / 1440 : 0;
    }
    if (syn === "crash") {
      v = 4e-3;
      m = h > 3 && h < 3.05 ? Math.log(0.12) / 72 : 0;
    }
    if (syn === "whip") {
      px.push(i % 240 > 200 && i % 240 < 210 ? 0.5 : i % 480 > 440 && i % 480 < 450 ? 1.7 : 1);
      continue;
    }
    if (syn === "three") {
      px.push(i % 2 ? 772 / 764 : 1);
      continue;
    }
    px.push(Math.max(1e-3, px[i - 1] * Math.exp(m + v * g)));
  }
}
var [atkHow, atkX, atkDay] = env("ATTACK", "").split(":");
var atkAt = atkHow ? Math.round(Number(atkDay) * 1440) : -1;
var atkIn = (i) => atkAt >= 0 && i >= atkAt && i <= atkAt + 90;
if (atkHow) px = px.map((x, i) => x * Math.exp(Math.log(Number(atkX)) * Math.min(1, Math.max(0, (i - atkAt - 2) / 30)) + Math.log(1.5) * Math.min(1, Math.max(0, (i - atkAt - 40) / 15))));
var P0 = N("P0", 1);
var price = (i) => {
  const x = BigInt(Math.round(px[Math.min(i, MIN)] * P0 * 1e6));
  return x < 50n ? 50n : x;
};
var RULE = N("RULE", 0) === 1;
var JUP = N("JUP", 95e-4);
var [pushX, pushGap] = env("PUSH", "0:0").split(":").map(Number);
var mul2 = [1, 1];
var noPrice = 0;
var pub = 0n;
var dex = (i, m) => {
  const at2 = (j2) => px[Math.min(Math.max(j2, 0), MIN)], j = m < 0 ? i - 1 : i, f_ = m < 0 ? m + 1 : m;
  return (at2(j - 1) + (at2(j) - at2(j - 1)) * f_) * (m <= 0 ? mul2[0] : mul2[1]);
};
var units = (x) => {
  const y = BigInt(Math.round(x * P0 * 1e6));
  return y < 50n ? 50n : y;
};
var AVG = N("AVG", 20);
var hm = [1];
var dexAt = (t) => {
  const j = Math.max(0, Math.ceil(t)), at2 = (z) => px[Math.min(Math.max(z, 0), MIN)];
  return (at2(j - 1) + (at2(j) - at2(j - 1)) * (t - (j - 1))) * (hm[Math.min(j, hm.length - 1)] ?? 1);
};
var made = (i, m) => {
  let a = 0;
  for (let k = 0; k < 10; k++) a += (AVG === 20 ? dex(i, m - (k + 0.5) / 30) : dexAt(i - 1 + m - (k + 0.5) * AVG / 600)) / 10;
  const j = dex(i, m) * (rnd() < 0.5 ? 1 + JUP : 1 - JUP);
  return Math.abs(a - j) > 0.015 * a ? 0n : units(a);
};
var W = new Eco();
var out = fs2.openSync(env("OUT", "/dev/null"), "w");
var ev = (o) => fs2.writeSync(out, JSON.stringify(o.k === "wish" || o.k === "drop" ? { ...o, ts: W.ts } : o, (_, v) => typeof v === "bigint" ? v.toString() : v) + "\n");
var early = [];
var begun = false;
W.onPost = (ts, p2) => {
  const r9 = { k: "post", t: W.slot, ts, p: p2 };
  if (begun) ev(r9);
  else early.push(r9);
};
var CAP = usd(N("CAP", 1e4));
var f = W.newFeed(CAP);
W.all(f, price(0));
var maxOi = CAP * 9000n / 10000n * U / price(0);
var pool0 = usd(N("POOL", 1e3));
var SPREAD = BigInt(N("SPREAD", 300));
W.oldPools = false;
var u = W.userMarket(f, pool0, { ...TERMS2, maxOi }, DIALS(SPREAD));
var p = { ...u, src: W.src(f) };
var M = u.l.market.publicKey;
var C = u.l.creator;
var pay = W.payees(u.l);
var L0 = W.data(W.lcfg.publicKey);
var mk = (k) => W.of(M, k);
var status = () => Number(mk("status"));
var now = () => W.slot;
var names = ["pool"];
var pfls = [u.lp];
var refusals = {};
var tot = {};
var hit = (k, n = 1) => {
  tot[k] = (tot[k] ?? 0) + n;
};
var no = (k, c) => {
  const s3 = `${k}:${c}`;
  refusals[s3] = (refusals[s3] ?? 0) + 1;
};
var state = (k) => {
  const x = parsePortfolio(W.data(k)), l = x.legs.find((y) => y.market.equals(M) && y.side !== 0);
  if (!l) return { cap: x.capital + x.totalLockedMm, unp: x.legs.reduce((a, y) => a + BigInt(y.posPnl ?? 0n), 0n), raw: 0n, pend: 0n };
  const long = l.sideName === "long", K = mk(long ? "kLong" : "kShort"), d = l.rawBasis * (K - l.entryK), D = U * KS;
  return { cap: x.capital + x.totalLockedMm, unp: l.posPnl, raw: long ? l.rawBasis : -l.rawBasis, pend: d >= 0n ? d / D : -((-d + D - 1n) / D) };
};
var worth2 = (k) => {
  const s3 = state(k);
  return s3.cap + s3.unp + s3.pend;
};
var who = /* @__PURE__ */ new Map();
W.onSet = (a) => {
  if (!who.size) pfls.forEach((k, i) => who.set(k.toBase58(), i));
  if (!who.has(a)) pfls.forEach((k, i) => who.set(k.toBase58(), i));
  if (who.has(a)) ev({ k: "set", who: who.get(a) });
};
var src = () => parseFeed2(W.data(f)).price;
var crankEv = () => {
  const m = W.market(M);
  ev({ k: "crank", t: now(), src: src(), lim: parseFeed2(W.data(f)).limPrice, moved: m.lastOracleSlot === now(), m: m.markPrice, kl: m.kLong, ks: m.kShort });
};
var lastMark = "";
var mark = (why = "") => {
  const m = mk("markPrice"), kl = mk("kLong"), ks = mk("kShort");
  const id = `${m} ${kl} ${ks}`;
  if (id !== lastMark || why) {
    ev({ k: "mark", t: now(), m, kl, ks, ol: mk("oiLong"), os: mk("oiShort"), rl: mk("rawBasisLong"), rs: mk("rawBasisShort") });
    lastMark = id;
  }
  return m;
};
var bal = (why) => {
  const a = pfls.map((k) => {
    const s3 = state(k);
    return [s3.cap, s3.unp, s3.raw, s3.pend, W.settled.get(k.toBase58()) ?? 0];
  });
  mark("bal");
  ev({ k: "bal", t: now(), why, a, pot: mk("realizedPool"), ins: mk("insurance"), buf: mk("buffer"), fee: mk("rewardAccrued"), vault: W.balance(W.vault), prot: W.balance(pay.protocol), cre: W.balance(pay.creator), transit: W.balance(pay.transit), owed: mk("totalPosPnl"), prem: mk("premiumEwma"), oi: [mk("oiLong"), mk("oiShort"), mk("rawBasisLong"), mk("rawBasisShort")], book: Buffer.from(W.data(u.rcfg)).readBigUInt64LE(392), status: status(), ceil: parseRiskCfg(W.data(u.rcfg)).ceilX100, ok: W.conserved() });
  if (!W.conserved()) {
    hit("NOT CONSERVED");
  }
};
var tpl = null;
var stamp = 0;
var oddPost = (q2) => {
  const i = Math.floor(rnd() * 3), lie = rnd() < 0.5;
  for (const j of [0, 1, 2]) {
    if (j === i && !lie) continue;
    const s4 = W.send(W.postIx(j, f, j === i ? q2 * 3n : q2), [W.pushers[j]]);
    if (!s4.ok) no("oddPost", s4.code);
  }
  hit(lie ? "pusherLies" : "pusherSilent");
  const s3 = W.send(W.crankIx(W.relayOf(u.l)));
  if (s3.ok) {
    hit("crank");
    crankEv();
  } else no("crank", s3.code);
};
var post2 = (q2) => {
  if (status() !== 0) return;
  if (rnd() < 0.04) return oddPost(q2);
  if (!tpl) {
    const A = 0x1122334455667788n, B = 0x0102030405060708n, ixs = [...[0, 1, 2].map((i) => W.postIx(i, f, A, { ts: B })), W.crankIx(W.relayOf(u.l))], t = new Transaction2({ feePayer: W.payer.publicKey, recentBlockhash: W.svm.latestBlockhash() });
    t.add(...ixs);
    const c = t.compileMessage(), m2 = Buffer.from(c.serialize()), find2 = (v) => {
      const b = Buffer.alloc(8);
      b.writeBigUInt64LE(v);
      const r10 = [];
      for (let i = m2.indexOf(b); i >= 0; i = m2.indexOf(b, i + 1)) r10.push(i);
      return r10;
    };
    const P = find2(A), TT = find2(B);
    if (P.length !== 3 || TT.length !== 3) throw new Error("template");
    tpl = { m: m2, at: [...P, ...TT], n: 3, keys: c.accountKeys.slice(0, c.header.numRequiredSignatures).map((k) => k.toBase58()) };
  }
  const m = Buffer.from(tpl.m);
  tpl.at.forEach((o, i) => i < 3 ? m.writeBigUInt64LE(q2, o) : m.writeBigUInt64LE(W.ts, o));
  const signatures = {};
  tpl.keys.forEach((k, i) => {
    const b = new Uint8Array(64);
    b[0] = i;
    b[1] = ++stamp & 255;
    b[2] = stamp >> 8 & 255;
    b[3] = stamp >> 16 & 255;
    signatures[k] = b;
  });
  const r9 = W.svm.sendTransaction({ messageBytes: new Uint8Array(m), signatures });
  if (r9 instanceof FailedTransactionMetadata2) {
    const c = /Custom\((\d+)\)/.exec(String(r9.toString()))?.[1] ?? String(r9.toString()).slice(0, 120);
    no("crank", c);
    W.send([0, 1, 2].map((i) => W.postIx(i, f, q2)), W.pushers);
  } else {
    hit("crank");
    W.onPost(W.ts, [[0, q2], [1, q2], [2, q2]]);
    crankEv();
  }
};
ev({ k: "start", terms: { ...TERMS2, maxOi }, spread: SPREAD, kink: Number(env("KINK", "5000")), util: Number(env("UTIL", "200")), cap: CAP, prot: L0.length, pool: pool0, slot: now(), px0: price(0), split: { protocol: core2_exports && W.bps.protocol, buffer: W.bps.buffer }, v: 3, head: process.env.HEAD ?? (process.env.RISK_SO ?? "").split("/").at(-2), lastCrank: mk("lastOracleSlot"), minFundDt: 25, thr: DIALS(SPREAD).thr, lev: DIALS(SPREAD).lev, scenario: process.env.NAME ?? syn ?? process.env.PX });
begun = true;
for (const r9 of early) ev({ ...r9, was: r9.t, t: now() });
ev({ k: "dep", who: 0, amt: pool0 });
mark("start");
var stakers = [];
var stake = (who2, amt, outAt) => {
  W.wait(5);
  const x = W.staker(u.l, amt), b0 = mk("buffer"), s3 = W.send([x.new_, x.put()], [x.receipt, x.k]);
  if (!s3.ok) {
    no("stake", s3.code);
    return;
  }
  stakers.push({ x, who: who2, put: amt, out: outAt });
  ev({ k: "stake", who: who2, amt, shares: x.shares(), buf0: b0, buf: mk("buffer"), t: now() });
  hit("stake");
};
var unstake = (y, i) => {
  if (y.done) return;
  if (y.asked === void 0) {
    const s4 = W.send(y.x.ask(y.x.shares()), [y.x.k]);
    if (s4.ok) {
      y.asked = i;
      ev({ k: "ask", who: y.who, t: now(), buf: mk("buffer") });
    } else no("ask", s4.code);
    return;
  }
  const sh = y.x.shares(), b0 = mk("buffer"), t0 = W.balance(y.x.tok), s3 = W.send(y.x.take(sh), [y.x.k]);
  if (s3.ok) {
    y.done = true;
    ev({ k: "unstake", who: y.who, shares: sh, got: W.balance(y.x.tok) - t0, buf0: b0, buf: mk("buffer"), t: now(), put: y.put });
    hit("unstake");
  } else no("unstake", s3.code);
};
W.wait(5);
post2(price(0));
stake("seed", U);
if (N("BUF", 200) > 0) stake("creator", usd(N("BUF", 200)));
var plan = env("STAKE", "0.5:300:3.5,2:300:9").split(",").filter(Boolean).map((s3, i) => {
  const [a, b, c] = s3.split(":").map(Number);
  return { at: Math.round(a * 1440), amt: usd(b), out: Math.round(c * 1440), who: `outsider${i + 1}` };
});
var grow = env("GROW", "").split(",").filter(Boolean).map((s3) => {
  const [a, b] = s3.split(":").map(Number);
  return { at: Math.round(a * 1440), amt: usd(b) };
});
var minute = 0;
var LATER = N("LATER", 0) === 1;
var OWN = N("OWN", 0) === 1;
var CRUMB = N("CRUMB", 0);
var NT = N("NT", 12);
var RATE = N("RATE", 6);
var BIAS = N("BIAS", 0);
var STYLE = env("STYLE", "mix");
var T = [];
for (let i = 0; i < NT; i++) {
  const m = usd(pick([20, 50, 100, 300])), s3 = W.sit(p, m, m);
  names.push(`t${i + 1}`);
  pfls.push(s3.pfl);
  T.push({ open: false, s: s3, style: STYLE === "mix" ? pick(["trend", "random", "contra"]) : STYLE, put: m, until: 0, id: i + 1 });
  ev({ k: "dep", who: i + 1, amt: m });
}
if (atkHow) for (let i = NT; i < NT + 2; i++) {
  const m = pool0 * 3n, s3 = W.sit(p, m, m);
  names.push(`t${i + 1}`);
  pfls.push(s3.pfl);
  T.push({ open: false, s: s3, style: "atk", put: m, until: 1e9, id: i + 1 });
  ev({ k: "dep", who: i + 1, amt: m });
}
if (pushX > 0) {
  const m = pool0 * 3n, s3 = W.sit(p, m, m);
  names.push(`t${NT + 1}`);
  pfls.push(s3.pfl);
  T.push({ open: false, s: s3, style: "atk", put: m, until: 1e9, id: NT + 1 });
  ev({ k: "dep", who: NT + 1, amt: m });
}
var [bothRun, bothLift] = env("BOTH", "0:0").split(":").map(Number);
var BI = T.length;
if (bothRun > 0) for (const z of [0, 1]) {
  const m = pool0 * BigInt(z ? Math.ceil(Math.max(bothRun, 3) * 0.4) + 2 : 3), s3 = W.sit(p, m, m);
  names.push(`t${BI + z + 1}`);
  pfls.push(s3.pfl);
  T.push({ open: false, s: s3, style: "atk", put: m, until: 1e9, id: BI + z + 1 });
  ev({ k: "dep", who: BI + z + 1, amt: m });
}
var CR = T.length;
if (CRUMB > 0) for (const z of [0, 1]) {
  const m = pool0 * 2n, s3 = W.sit(p, m, m);
  names.push(`t${CR + z + 1}`);
  pfls.push(s3.pfl);
  T.push({ open: false, s: s3, style: "crumb", put: m, until: 1e9, id: CR + z + 1 });
  ev({ k: "dep", who: CR + z + 1, amt: m });
}
ev({ k: "names", names, styles: T.map((x) => x.style), spare: T.map((x) => W.balance(x.s.tok)) });
bal("start");
var logf = (s3, tag2) => {
  const rows2 = s3.logs.filter((l) => /^Program log: 0x/.test(l)).map((l) => l.slice(13).split(", ").map((h) => BigInt(h)));
  return rows2.filter((r9) => String(r9[0]) === tag2);
};
var fillEv = (who2, buys, qty, px_, how, raw, exit, x = {}) => {
  mark();
  ev({ k: "fill", t: now(), who: who2, buys, qty, px: px_, how, raw, exit, ...x });
  hit(how);
  if (who2) T[who2 - 1].open = W.size(p, T[who2 - 1].s) !== 0n;
};
var quote = (q2) => {
  const j = () => q2 * BigInt(9998 + Math.floor(rnd() * 5)) / 10000n;
  return [j(), j()];
};
var book = () => {
  const l = state(u.lp);
  return lossBook(W.data(u.rcfg), { maxMoveBps: 90n, mark: mk("markPrice"), slot: now(), equity: l.cap + (l.pend < 0n ? l.pend : 0n), ...W.owed ? { owed: W.owed(u) } : {}, position: l.raw });
};
var pre = () => {
  const b = book(), l = state(u.lp);
  return { eq: l.cap + l.unp * 0n + (l.pend < 0n ? l.pend : 0n), room: b?.room, loss: b?.loss, lp: l.raw, ol: mk("oiLong"), os: mk("oiShort"), m: mk("markPrice") };
};
var nSet = (k) => W.settled.get(k.toBase58()) ?? 0;
var before = (xs) => {
  for (const x of xs) {
    const fr = W.fresh_(p, x.s);
    if (fr.length) W.send(fr);
  }
  mark();
  return pre();
};
var span = (k) => env(k, "").split(",").filter(Boolean).map((z) => z.split("-").map((d) => Number(d) * 1440));
var awayT = span("AWAY");
var away = () => awayT.some(([a, b]) => minute >= a && minute < b);
var WORST = N("WORST", 0);
var KEEN = N("KEEN", 0);
var limitOf = (x, asked, qty) => {
  if (KEEN && !book()?.closeWinners) return 0n;
  const sz = W.size(p, x.s);
  if (!WORST || asked || qty === 1n || rnd() < (KEEN ? 0.03 : 0.2)) return 0n;
  const w9 = BigInt(Math.round((KEEN ? rnd() * 1.15 - 1 : rnd() * 1.25 - 0.25) * WORST * 100)), m = src();
  return m * (10000n + (sz < 0n ? w9 : -w9)) / 10000n;
};
var askAll = (x, qty = ALL2) => {
  const st = W.seatOf(x.s), worst = limitOf(x, st.asked, qty), s3 = W.ask(x.s, worst ? { qty, worst } : { qty });
  if (s3.ok) {
    x.asked = true;
    hit(st.asked ? "widened" : "askAll");
    ev({ k: "wish", t: now(), who: x.id, qty, worst });
  } else {
    no(st.asked ? "widen" : "askAll", s3.code);
    ev({ k: "wishno", t: now(), who: x.id, qty, worst, code: s3.code });
  }
  return s3.ok;
};
var STOP = N("STOP", 0);
var tops = [];
var stopped = -1;
var openPos = (x, buys, notional, q2) => {
  if (awayT.length && away()) {
    hit("awayOpening");
    return false;
  }
  if (stopped >= 0 && W.size(p, x.s) === 0n) {
    hit("stoppedOpening");
    return false;
  }
  let qty = notional * U / q2;
  for (let i = 0; i < 4 && qty > 0n; i++) {
    const fr = W.fresh_(p, x.s);
    if (fr.length) W.send(fr);
    const z = pre(), qs = quote(q2), s3 = W.fast(x.s, { buys, qty }, { px: qs, cap: CAP });
    if (s3.ok) {
      const e = fillEvent(s3.logs);
      ev({ k: "order", t: now(), who: x.id, buys, ask: qty, ro: false, qs, cap: CAP, px: e.px, qty: e.qty, exit: e.exit });
      fillEv(x.id, buys, e.qty, e.px, "open", q2, e.exit, { qs, z });
      mark("fill");
      return true;
    }
    no("open", s3.code);
    ev({ k: "orderno", t: now(), who: x.id, buys, ask: qty, ro: false, qs, cap: CAP, code: s3.code });
    if (s3.code === 1050 || s3.code === 1034 || s3.code === 1048) return false;
    qty = qty * 45n / 100n;
  }
  return false;
};
var closePos = (x, q2, part = false, cut2 = 0n) => {
  const sz = W.size(p, x.s);
  if (sz === 0n) return true;
  if (awayT.length && away()) {
    hit("awayClose");
    const whole2 = sz < 0n ? -sz : sz;
    if (!W.seatOf(x.s).asked) askAll(x, cut2 && cut2 < whole2 ? cut2 : ALL2);
    return false;
  }
  if (cut2) return cutPos(x, q2, cut2);
  const z = before([x]), qs = quote(q2), n = sz < 0n ? -sz : sz, s3 = part ? W.fast(x.s, { buys: sz < 0n, qty: n / 2n + 1n, ro: true }, { px: qs }) : W.exit(x.s, qs);
  if (s3.ok) {
    const e = fillEvent(s3.logs);
    ev({ k: "order", t: now(), who: x.id, buys: sz < 0n, ask: part ? n / 2n + 1n : 1n << 63n, ro: true, qs, cap: CAP, px: e.px, qty: e.qty, exit: e.exit });
    fillEv(x.id, sz < 0n, e.qty, e.px, "close", q2, e.exit, { qs, z });
    mark("fill");
    return true;
  }
  no("close", s3.code);
  ev({ k: "orderno", t: now(), who: x.id, buys: sz < 0n, ask: part ? n / 2n + 1n : 1n << 63n, ro: true, qs, cap: CAP, code: s3.code });
  return false;
};
var cutPos = (x, q2, cut2) => {
  const sz = W.size(p, x.s), n = sz < 0n ? -sz : sz, a = cut2 < n ? cut2 : n, z = before([x]), qs = quote(q2), s3 = W.fast(x.s, { buys: sz < 0n, qty: a, ro: true }, { px: qs });
  if (s3.ok) {
    const e = fillEvent(s3.logs);
    ev({ k: "order", t: now(), who: x.id, buys: sz < 0n, ask: a, ro: true, qs, cap: CAP, px: e.px, qty: e.qty, exit: e.exit });
    fillEv(x.id, sz < 0n, e.qty, e.px, "close", q2, e.exit, { qs, z });
    mark("fill");
    return true;
  }
  no("close", s3.code);
  ev({ k: "orderno", t: now(), who: x.id, buys: sz < 0n, ask: a, ro: true, qs, cap: CAP, code: s3.code });
  return false;
};
var settleAsk = (x, q2) => {
  x.asked = W.seatOf(x.s).asked;
  if (!x.asked) return;
  const z = before([x]), sz = W.size(p, x.s), s3 = W.settleAsk(x.s);
  if (!s3.ok) {
    no("settle", s3.code);
    if (now() > W.seatOf(x.s).askSlot + 150n) {
      const d = W.drop(x.s);
      if (d.ok) {
        hit("lateDrop");
        x.asked = false;
        ev({ k: "drop", t: now(), who: x.id });
      } else no("lateDrop", d.code);
    }
    return;
  }
  const r9 = logf(s3, "171").at(-1);
  ev({ k: "settle", t: now(), who: x.id, src: src(), done: !!(r9 && r9[1] === 2n), px: r9?.[2] ?? 0n, qty: r9?.[3] ?? 0n });
  if (r9 && r9[1] === 2n) {
    fillEv(x.id, sz < 0n, r9[3], r9[2], "wish", q2, true, { z });
    mark("fill");
  } else hit("wishEnded");
  x.asked = false;
};
var takeBack = (x) => {
  if (!W.seatOf(x.s).asked) return;
  const d = W.drop(x.s);
  if (d.ok) {
    hit("tookBack");
    x.asked = false;
    ev({ k: "drop", t: now(), who: x.id });
  } else no("takeBack", d.code);
};
var lazy = env("LAZY", "").split(",").filter(Boolean).map((z) => z.split("-").map((d) => Number(d) * 1440));
var keeper = (q2) => {
  if (lazy.some(([a, b]) => minute >= a && minute < b)) return;
  mark();
  const m = mk("markPrice"), thin = T.filter((x) => {
    if (!x.open) return false;
    const s3 = state(x.s.pfl), n = s3.raw < 0n ? -s3.raw : s3.raw;
    return n > 0n && (s3.cap + s3.unp + s3.pend) * 10000n < n * m / U * 1300n;
  });
  for (let i = 0; i < thin.length; i += 4) {
    const g = thin.slice(i, i + 4), z = before(g), was = g.map((x) => state(x.s.pfl)), b0 = mk("buffer"), s3 = W.under(p, g.map((x) => x.s));
    if (!s3.ok) {
      no("under", s3.code);
      ev({ k: "underno", t: now(), seats: g.map((y) => y.id), code: s3.code });
      continue;
    }
    const logs172 = logf(s3, "172");
    ev({ k: "under", t: now(), src: src(), seats: g.map((y) => y.id), res: logs172.map((r9) => [g[g.findIndex((y) => y.s.pfl.toBuffer().readBigUInt64LE(0) === r9[4])]?.id, r9[1], r9[2], r9[3]]), buf: mk("buffer"), status: status() });
    for (const r9 of logs172) {
      const j = g.findIndex((x) => x.s.pfl.toBuffer().readBigUInt64LE(0) === r9[4]);
      if (j < 0) {
        hit("UNKNOWN172");
        continue;
      }
      if (r9[1] === 1n) fillEv(g[j].id, was[j].raw < 0n, r9[3], r9[2], "under", q2, true, r9 === logs172[0] ? { z } : {});
      else {
        mark();
        ev({ k: "broke", settled: nSet(g[j].s.pfl), t: now(), who: g[j].id, raw: was[j].raw, had: was[j].cap + was[j].unp, pend: was[j].pend, buf0: b0, buf: mk("buffer"), ...r9 === logs172[0] ? { z } : {} });
        hit("broke");
        g[j].open = W.size(p, g[j].s) !== 0n;
      }
      mark("fill");
      bal("under");
    }
    if (status() !== 0) return;
  }
  if (status() === 0) for (const x of T) {
    const n = x.open ? W.size(p, x.s) : 0n;
    if (n === 0n) continue;
    const l = n > 0n, oi = mk(l ? "oiLong" : "oiShort"), raw = mk(l ? "rawBasisLong" : "rawBasisShort");
    if (raw <= oi || (n < 0n ? -n : n) * oi / raw > 0n) continue;
    W.send(W.refreshOf(x.s.pfl));
    const s3 = W.send(W.clearIx(M, x.s.pfl));
    if (s3.ok) {
      ev({ k: "clear", who: x.id, t: now() });
      hit("deadSeat");
      x.open = false;
      W.send(syncRec(W.rc, { cfg: u.rcfg, takerPortfolio: x.s.pfl, market: M }));
    } else no("clearSeat", s3.code);
  }
  const V = W;
  if (V.over && env("HEAD", "") !== "c25" && env("NO23", "") === "") for (let r9 = 0; r9 < 6 && status() === 0; r9++) {
    if (V.over(p) === 0n) {
      if (r9 === 0 && T.some((x) => x.style === "atk" && x.open)) ev({ k: "calm", t: now() });
      break;
    }
    mark();
    const by = (sg) => T.filter((x) => W.size(p, x.s) * sg > 0n).sort((a, b) => {
      const d = (W.size(p, b.s) - W.size(p, a.s)) * sg;
      return d > 0n ? 1 : d < 0n ? -1 : 0;
    })[0], l = by(1n), h = by(-1n);
    if (!l || !h) {
      hit("overAlone");
      break;
    }
    const z = before([l, h]), s3 = V.two(p, l.s, h.s);
    if (!s3.ok) {
      no("two", s3.code);
      break;
    }
    const g = logf(s3, "172");
    ev({ k: "two", t: now(), src: src(), long: l.id, short: h.id, px: g[0][2], qty: g[0][3] });
    hit("two");
    for (const x of [l, h]) x.open = W.size(p, x.s) !== 0n;
    mark("fill");
    bal("two");
    void z;
  }
  const bk = book();
  if (bk?.closeWinners) for (const x of T) {
    if (!x.open || x.asked && !(OWN && !W.seatOf(x.s).forced)) continue;
    const sz = W.size(p, x.s), l = W.size(p, { pfl: u.lp });
    if (sz === 0n || l === 0n || sz > 0n === l > 0n) continue;
    const z = before([x]), s3 = W.closeWinner(x.s);
    if (s3.ok) {
      x.asked = true;
      hit("forced");
      ev({ k: "force", t: now(), who: x.id });
      if (OWN && x.style !== "crumb" && rnd() < 0.6) {
        x.until = Math.min(x.until, minute);
        x.want ??= 1n;
      }
      ev({ k: "forced", t: now(), who: x.id, z });
    } else no("force", s3.code);
  }
  if (OWN && !LATER) {
    for (const x of T) if (x.asked && x.open && x.style !== "crumb" && x.want && W.seatOf(x.s).forced && x.want !== W.seatOf(x.s).askSlot && (!WORST || rnd() < (KEEN ? 0.15 : 0.3))) {
      x.want = askAll(x) ? W.seatOf(x.s).askSlot : W.seatOf(x.s).askSlot;
    }
  }
  for (const x of T) if (x.asked) settleAsk(x, q2);
  if (CRUMB > 0 && minute < MIN - 2) crumbs(q2);
};
var crumbs = (q2) => {
  if (status() !== 0) return;
  for (const x of T) {
    if (x.style !== "crumb" || !x.open || W.seatOf(x.s).asked) continue;
    askAll(x, 1n);
  }
};
var distribute2 = () => {
  const a = mk("rewardAccrued");
  if (a === 0n) return;
  const pr = W.balance(pay.protocol), cr = W.balance(pay.creator), b = mk("buffer"), s3 = W.send(W.distributeIx(u.l, pay));
  if (!s3.ok) {
    no("distribute", s3.code);
    return;
  }
  ev({ k: "dist", t: now(), a, prot: W.balance(pay.protocol) - pr, cre: W.balance(pay.creator) - cr, buf: mk("buffer") - b });
  hit("distribute");
  if (W.send(W.distributeIx(u.l, pay)).ok && W.balance(pay.protocol) - pr + (W.balance(pay.creator) - cr) + (mk("buffer") - b) !== a) {
    hit("PAID TWICE");
  }
};
var lpOut = (a) => {
  const t = W.token(C.publicKey, 0n), hold2 = W.held(u.lp).length > 0, ix = lpWithdraw(W.rc, { cfg: u.rcfg, percolator: W.core, dex: W.dex, market: M, lpPortfolio: u.lp, rcPda: u.rcPda, lpAuth: C.publicKey, destTok: t, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, amount: a }), s3 = W.send([...hold2 ? [W.refreshOf(u.lp)] : [], ix], [C]);
  if (s3.ok) {
    ev({ k: "wd", who: 0, amt: a, t: now() });
    hit("lpOut");
  } else {
    no("lpOut", s3.code);
    if (status() === 0) ev({ k: "wdno", who: 0, amt: a, t: now(), code: s3.code });
  }
  return s3;
};
var postOne = (n, q2) => {
  const s3 = W.send([W.postIx(n, f, q2), W.crankIx(W.relayOf(u.l))], [W.pushers[n]]);
  if (!s3.ok) no("post1", s3.code);
  else {
    hit("post1");
    crankEv();
  }
};
var atkSeen = { pool: 0n, low: 0n, dropTry: 0, dropped: 0 };
var atkMove = () => {
  const x = T[NT];
  if (atkHow === "drop" || atkHow === "own") {
    const st = W.seatOf(x.s);
    if (!st.asked) {
      if (atkHow === "own" && x.open) {
        if (W.ask(x.s, { qty: 1n, worst: 1000000000000n }).ok) {
          hit("atkWish");
          ev({ k: "wish", t: now(), who: x.id, qty: 1n, worst: 1000000000000n });
        }
        ;
      }
      return;
    }
    atkSeen.dropTry++;
    const s3 = W.drop(x.s);
    if (s3.ok) {
      atkSeen.dropped++;
      ev({ k: "drop", t: now(), who: x.id });
      if (st.forced) hit("atkDroppedForced");
      x.asked = false;
      if (atkHow === "own" && x.open && W.ask(x.s, { qty: 1n, worst: 1000000000000n }).ok) {
        hit("atkWish");
        ev({ k: "wish", t: now(), who: x.id, qty: 1n, worst: 1000000000000n });
      }
      ;
    } else no("atkDrop", s3.code);
  }
};
var atkMinute = (i, q2) => {
  const [a, b] = [T[NT], T[NT + 1]];
  if (i === atkAt) {
    atkSeen.pool = worth2(u.lp);
    atkSeen.low = atkSeen.pool;
    const r9 = (book()?.room ?? 0n) * BigInt(env("ATKPART", "9")) / 10n;
    const l = openPos(a, true, r9, q2), s3 = atkHow !== "pair" || openPos(b, false, r9, q2);
    hit(l && s3 ? "atkOpened" : "atkFAILED");
  }
  if (atkHow === "pair" && i >= atkAt + 34 && b.open && !b.asked) closePos(b, q2);
  const w9 = worth2(u.lp);
  if (w9 < atkSeen.low) atkSeen.low = w9;
  bal("attack");
  if (i === atkAt + 90) {
    const l = state(u.lp);
    ev({ k: "attack", t: now(), ...atkSeen, end: w9, lp: l.raw, m: mk("markPrice"), aOpen: a.open });
    console.log(`attack ${atkHow} x${atkX}: pool ${Number(atkSeen.pool) / 1e6} lowest ${Number(atkSeen.low) / 1e6} (${(100 - Number(atkSeen.low * 10000n / atkSeen.pool) / 100).toFixed(1)} % lost), after it ${Number(w9) / 1e6}; attacker still in: ${a.open}, called off ${atkSeen.dropped} of ${atkSeen.dropTry}`);
  }
};
var step = 0;
var since = 0;
var pushes = 0;
var hold = AVG > 60 ? 1 + Math.ceil(AVG / 60) : 1;
var pushMinute = (i, q2) => {
  const x = T[NT], there = () => {
    const m = mk("markPrice"), d = m > q2 ? m - q2 : q2 - m;
    return d * 1000n <= m * 4n;
  }, sz = W.size(p, x.s), room = () => {
    const a = (book()?.room ?? 0n) * BigInt(env("PUSHPART", "90")) / 100n, c = CAP * 95n / 100n;
    return a < c ? a : c;
  };
  if (x.asked) return;
  if (step === 0 && i - since >= pushGap && there()) {
    const n = room();
    if (n > U && openPos(x, true, n, q2)) {
      mul2 = [1, 1 + pushX];
      step = 1;
      since = i;
      pushes++;
      hit("push");
    } else since = i - pushGap + 10;
  } else if (step === 1 && i > since + hold && (there() || i > since + 30)) {
    if (sz === 0n || closePos(x, q2)) {
      const n = room();
      if (n > U) openPos(x, false, n, q2);
      mul2 = [1 + pushX, 1];
      step = 2;
      since = i;
    }
  } else if (step === 2 && i > since + hold && (there() || i > since + 30)) {
    if (sz === 0n || closePos(x, q2)) {
      step = 0;
      since = i;
    }
  }
};
var CUT = BigInt(N("BOTHCUT", 0));
var cutQ = 0n;
var MORE = N("BOTHMORE", 1.08);
var bs = 0;
var bt = 0;
var bq = 0n;
var bothRounds = 0;
var bothParts = 0;
var path2 = 0;
var lift = (x) => {
  path2 += Math.abs(Math.sqrt(x) - Math.sqrt(mul2[1]));
  mul2 = [mul2[1], x];
};
var bothMinute = (i, q2) => {
  const [a, b] = [T[BI], T[BI + 1]], za = W.size(p, a.s), zb = W.size(p, b.s), near = () => {
    const m = mk("markPrice"), d = m > q2 ? m - q2 : q2 - m;
    return d * 100n <= m;
  };
  if (a.asked || b.asked) return;
  if (bs === 0 && i - bt >= 240 && near() && za === 0n && zb === 0n) {
    const n = (book()?.room ?? 0n) * BigInt(env("BOTHPART", "95")) / 100n, c = CAP * 95n / 100n, x = n < c ? n : c;
    if (x > 5n * U && openPos(a, true, x, q2)) {
      openPos(b, false, x, q2);
      bs = 1;
      bt = i;
      bq = q2;
      bothRounds++;
      hit("both");
      if (bothLift > 0) lift(bothLift);
    } else bt = i - 230;
  } else if (bs === 1) {
    const g = Number(q2) / Number(bq);
    if (near() && (bothLift > 0 && i > bt + 1 || g >= bothRun || g <= 1 / bothRun || i - bt > 2880)) {
      bs = g >= 1 ? 2 : 3;
      bt = i;
    }
  } else if (bs === 2 || bs === 3) {
    const [lose, win] = bs === 2 ? [b, a] : [a, b];
    if (W.size(p, lose.s) !== 0n) {
      const eq = worth2(u.lp), sz = W.size(p, lose.s), n = sz < 0n ? -sz : sz, big = n * q2 / U > eq * 5n;
      if (CUT && !cutQ) cutQ = n / CUT + 1n;
      if (closePos(lose, q2, big, cutQ)) {
        bothParts++;
        hit("bothPart");
        if (bothLift > 0) lift(mul2[1] * MORE);
        bt = MORE > 1.1 ? i : bt;
      }
    } else if (W.size(p, win.s) === 0n || i - bt > 60 || MORE > 1.1 && i > bt + 1 && near()) {
      if (W.size(p, win.s) === 0n || closePos(win, q2)) {
        bs = 0;
        bt = i;
        cutQ = 0n;
        if (bothLift > 0) lift(1);
      }
    }
  }
};
var X = W;
var guest;
var doors = (why) => {
  if (!X.closed) return;
  const d = parsePortfolio(W.data(u.lp)).dex, ows = pfls.map((k, i) => {
    const o = parsePortfolio(W.data(k)).owner;
    return i === 0 ? o.equals(u.rcPda) ? "pool" : "?" : o.equals(T[i - 1].s.seat) ? "seat" : "?";
  });
  ev({ k: "dex", t: now(), why, closed: dexIsClosed(W.data(W.dex)), ours: W.dex.equals(deriveClosedDex(W.rc, W.core, W.mint)) && d.equals(W.dex), owners: ows, here: pfls.filter((k) => parsePortfolio(W.data(k)).dex.equals(W.dex)).length });
  const tell = (what, s3) => {
    ev({ k: "door", t: now(), what, code: s3.ok ? "LANDED" : String(s3.code) });
    hit(s3.ok ? "DOOR OPEN" : "doorShut");
  };
  guest = X.owner(1000n * U);
  tell("a wallet asks Core for a portfolio", { ok: false, code: X.refusedOwners.at(-1) });
  const held = T.find((x) => x.open && W.size(p, x.s) !== 0n);
  if (held) {
    const z = W.size(p, held.s);
    tell("a wallet of an open dex takes a seat over", X.coreTake(p, held.s.pfl, guest, z < 0n ? -z : z));
  }
  const again = makeDexIxs(W.rc, { percolator: W.core, mint: W.mint, payer: W.payer.publicKey, tokenProgram: TOKEN, lamports: 1 })[1];
  tell("a second MakeDex", W.send(again));
};
var mret = 0;
var ended = -1;
var lpBlocked = 0;
for (let i = 1; i <= MIN; i++) {
  minute = i;
  hm[i] = mul2[1];
  let q2 = price(i);
  const base = Number(price(i - 1)), far = () => {
    const m = mk("markPrice"), d = m > q2 ? m - q2 : q2 - m;
    return d * 10000n > m * 85n;
  };
  const A = atkIn(i), moves = RULE && (AVG > 60 || mul2[0] !== mul2[1] || Math.abs(px[i] / px[i - 1] - 1) > 3e-3), subs = A ? 15 : moves || far() ? 10 : 2;
  let priced = true;
  if (RULE && !moves) q2 = units(px[i] * mul2[1]);
  for (let k = 0; k < subs; k++) {
    W.wait(150 / subs);
    if (moves) {
      const y = made(i, (k + 1) / subs);
      priced = y !== 0n;
      if (priced) {
        pub = y;
        q2 = y;
      } else {
        q2 = pub || q2;
        noPrice++;
        keeper(q2);
        continue;
      }
    } else pub = q2;
    if (A) postOne(k % 3, q2);
    else post2(q2);
    if (A) atkMove();
    if (A || k % 5 === 4 || subs === 2) keeper(q2);
    if (status() !== 0) break;
  }
  void base;
  mark();
  if (status() !== 0) {
    ended = i;
    break;
  }
  if (A) atkMinute(i, q2);
  mul2 = [mul2[1], mul2[1]];
  if (pushX > 0 && priced) pushMinute(i, q2);
  if (bothRun > 0 && priced) bothMinute(i, q2);
  if (!priced) {
    hit("minuteWithoutPrice");
  }
  mret = i > 60 ? Number(q2) / Number(price(i - 60)) - 1 : 0;
  if (CRUMB > 0 && priced) T.forEach((x, j) => {
    if (x.style === "crumb" && !x.open && i % 10 === 0) {
      const a = (book()?.room ?? 0n) * BigInt(Math.round(CRUMB * 1e3)) / 1000n;
      if (a > 5n * U) openPos(x, j === CR, a, q2);
    }
  });
  if (KEEN && awayT.length && away() && book()?.closeWinners) {
    for (const x of T) if (x.style !== "atk" && x.style !== "crumb" && x.open && W.size(p, x.s) !== 0n && !W.seatOf(x.s).asked && rnd() < KEEN) askAll(x);
  }
  if (OWN) {
    for (const x of T) if (x.style !== "atk" && x.style !== "crumb") {
      const leaving = x.open && i >= x.until;
      if (!leaving) x.want = void 0;
      else x.want ??= 1n;
      if (LATER && x.want && x.asked) {
        const st = W.seatOf(x.s);
        if (st.forced && x.want !== st.askSlot) {
          askAll(x);
          x.want = W.seatOf(x.s).askSlot;
        }
      }
    }
  }
  if (priced) for (const x of T) {
    if (x.style === "atk" || x.style === "crumb") continue;
    const sz = x.open ? W.size(p, x.s) : 0n;
    if (sz !== 0n && !x.asked && rnd() < 2e-3) {
      W.money(x.s.pfl);
      const c = parsePortfolio(W.data(x.s.pfl)).capital, a = c * BigInt(1 + Math.floor(rnd() * 1050)) / 1000n;
      if (a > 0n) {
        const s3 = W.takeOut(x.s, a);
        if (s3.ok) {
          ev({ k: "wd", who: x.id, amt: a, t: now() });
          hit("tookWhileOpen");
        } else {
          ev({ k: "wdno", who: x.id, amt: a, t: now(), code: s3.code });
          hit("refusedWhileOpen");
        }
      }
    }
    if (sz !== 0n && !x.asked) {
      if (i >= x.until || x.style === "trend" && (sz > 0n && mret < -0.01 || sz < 0n && mret > 0.01)) {
        if (rnd() < 0.04) {
          if (W.ask(x.s).ok) {
            x.asked = true;
            hit("ask");
            ev({ k: "wish", t: now(), who: x.id, qty: 1n << 63n, worst: 0n });
          }
        } else if (rnd() < 0.08 && openPos(x, sz < 0n, (sz < 0n ? -sz : sz) * q2 * BigInt(110 + Math.floor(rnd() * 60)) / (100n * U), q2)) {
          hit("turnedRound");
          x.until = i + 10 + Math.round(rnd() * 120);
        } else if (closePos(x, q2, rnd() < 0.2)) x.until = i + Math.round(rnd() * 60);
      }
    } else if (sz === 0n && rnd() < RATE / 1440) {
      let buys = rnd() < 0.5 + BIAS / 2;
      if (x.style === "seer") {
        const g = px[Math.min(i + 60, MIN)] / px[i] - 1;
        if (Math.abs(g) < Number(SPREAD) / 1e4 + 0.02) continue;
        buys = g > 0;
      } else if (BIAS === 0) {
        if (x.style === "trend") {
          if (Math.abs(mret) < 3e-3) continue;
          buys = mret > 0;
        }
        if (x.style === "contra") {
          if (Math.abs(mret) < 3e-3) continue;
          buys = mret < 0;
        }
      }
      let have = worth2(x.s.pfl);
      if (have < x.put / 3n) {
        const w9 = W.balance(x.s.tok), a = w9 < x.put ? w9 : x.put;
        if (a > 0n) {
          W.must(W.payIx(6, x.s.pfl, x.s.kp.publicKey, x.s.tok, a), [x.s.kp]);
          ev({ k: "dep", who: x.id, amt: a, t: now() });
          have += a;
        }
      }
      if (have < U) continue;
      const lev = Number(parseRiskCfg(W.data(u.rcfg)).ceilX100) / 100;
      if (openPos(x, buys, BigInt(Math.floor(Number(have) * lev * (0.2 + 0.6 * rnd()))), q2)) x.until = x.style === "seer" ? i + 60 : i + 10 + Math.round(-Math.log(1 - rnd()) * N("HOLD", 180));
    }
  }
  for (const g of plan) if (g.at === i) stake(g.who, g.amt, g.out);
  for (const y of stakers) if (y.out !== void 0 && (i === y.out || y.asked !== void 0 && !y.done && i === y.asked + 31)) unstake(y, i);
  for (const g of grow) if (i === g.at) {
    if (g.amt > 0n) {
      W.must(W.payIx(6, u.lp, C.publicKey, W.token(C.publicKey, g.amt), g.amt), [C]);
      ev({ k: "dep", who: 0, amt: g.amt, t: now() });
      hit("lpIn");
    } else {
      const s3 = lpOut(-g.amt);
      if (!s3.ok) {
        g.at = i + 60;
        lpBlocked++;
      }
    }
  }
  if (i === 1 || i === Math.floor(MIN / 2)) doors("weeks");
  if (i % 1440 === 0) distribute2();
  if (i % 60 === 0) bal("hour");
  if (STOP > 0 && stopped < 0 && i % 5 === 0) {
    const v = worth2(u.lp);
    tops.push(v);
    if (Number(v) < (1 - STOP) * Number(tops.slice(-2016).reduce((a, b) => a > b ? a : b))) {
      stopped = i;
      ev({ k: "stopped", min: i });
    }
  }
}
if (ended >= 0) {
  console.log(`market ended by itself in minute ${ended}, status ${status()}`);
  ev({ k: "ended", t: now(), min: ended });
}
bal("weeks");
var q = units(px[Math.min(ended >= 0 ? ended : MIN, MIN)]);
if (status() === 0) for (let i = 0; i < 3e3 && mk("markPrice") !== q && status() === 0; i++) {
  W.wait(15);
  post2(q);
  if (i % 5 === 0) keeper(q);
}
mark();
bal("settled price");
var order = env("LEAVE", "fwd") === "rev" ? [...T].reverse() : T;
for (let r9 = 0; r9 < 4 && status() === 0; r9++) {
  for (const x of order) {
    if (x.asked) continue;
    takeBack(x);
    closePos(x, q);
  }
  W.wait(20);
  post2(q);
  keeper(q);
}
distribute2();
var open_ = T.filter((x) => W.size(p, x.s) !== 0n).length;
if (status() === 0 && open_ === 0) {
  W.settle();
  bal("all closed");
  const m = state(u.lp).cap;
  if (m > 0n && !lpOut(m).ok) hit("POOL LOCKED");
}
var takeAll = (x) => {
  takeBack(x);
  for (let r9 = 0; r9 < 3; r9++) {
    const a = parsePortfolio(W.data(x.s.pfl)).capital;
    if (a > 0n) {
      const s3 = W.takeOut(x.s, a);
      if (s3.ok) ev({ k: "wd", who: x.id, amt: a, t: now() });
      else no("take", s3.code);
    }
  }
};
for (const x of order) takeAll(x);
for (const y of stakers) if (!y.done && y.asked === void 0) unstake(y, 0);
W.wait(4600);
for (const y of stakers) if (!y.done) unstake(y, 0);
bal("out");
if (status() === 0) {
  W.wait(4600);
  const s3 = W.send(W.windDownIx(M));
  if (s3.ok) ev({ k: "wind", t: now() });
  if (!s3.ok) {
    hit("NO WIND-DOWN");
    no("windDown", s3.code);
  }
}
var all = [u.lp, ...order.map((x) => x.s.pfl)];
for (let r9 = 0; r9 < 3; r9++) for (const k of all) if (W.held(k).length && status() === 1) {
  W.send(W.refreshOf(k));
  if (state(k).raw !== 0n) {
    const s3 = W.send(W.clearIx(M, k));
    if (s3.ok) ev({ k: "clear", who: who.get(k.toBase58()), t: now() });
    if (!s3.ok) {
      const l = W.send(liquidatePortfolio(W.core, { dex: W.dex, portfolio: k, markets: [M] }));
      if (l.ok) ev({ k: "dead", who: who.get(k.toBase58()), t: now() });
      if (!l.ok) no("clear", s3.code);
    }
  }
}
for (const x of T) {
  const k = deriveTakerRec(W.rc, u.rcfg, x.s.pfl)[0];
  if (W.get(k)) W.send(syncRec(W.rc, { cfg: u.rcfg, takerPortfolio: x.s.pfl, market: M }));
}
if (status() === 1) {
  const s3 = W.send(W.resolveIx(M));
  if (s3.ok) ev({ k: "resolve", t: now() });
  if (!s3.ok) no("resolve", s3.code);
}
var cut = [mk("resolvedNum"), mk("resolvedDen")];
for (const k of all) for (let r9 = 0; r9 < 3; r9++) {
  if (W.leg(k, M) < 0) break;
  const s3 = W.send(W.claimIx(M, k));
  if (s3.ok) ev({ k: "claim", who: who.get(k.toBase58()), t: now() });
  if (!s3.ok) {
    no("claim", s3.code);
    break;
  }
}
for (const x of order) takeAll(x);
{
  const a = state(u.lp).cap;
  if (a > 0n) lpOut(a);
}
for (const y of stakers) if (!y.done) {
  if (y.asked === void 0) {
    unstake(y, 0);
    W.wait(4600);
  }
  unstake(y, 0);
}
distribute2();
bal("end");
var stuck = T.filter((x) => worth2(x.s.pfl) !== 0n).length;
for (const x of T) {
  const s3 = W.leave(x.s);
  if (!s3.ok) no("closeSeat", s3.code);
  else hit("seatClosed");
}
var cl = W.get(M) ? W.send(W.closeMarketIx(M, C.publicKey)) : null;
if (cl && !cl.ok) no("closeMarket", cl.code);
ev({ k: "end", noPrice, bothRounds, bothParts, path: path2, pushes, pushX, t: now(), cut, vault: W.balance(W.vault), prot: W.balance(pay.protocol), cre: W.balance(pay.creator), wallets: T.map((x) => W.balance(x.s.tok)), stuck, closed: cl?.ok ?? false, lpBlocked, tot, refusals, stakers: stakers.map((y) => ({ who: y.who, put: y.put, done: !!y.done, left: y.done ? 0n : y.x.shares() })) });
console.log(JSON.stringify({ name: process.env.NAME ?? syn, tot, refusals, vaultLeft: W.balance(W.vault).toString(), stuck, closed: cl?.ok, code: cl?.code, open: open_, lpBlocked }));
process.exit(0);
export {
  DIALS,
  TERMS2 as TERMS
};
