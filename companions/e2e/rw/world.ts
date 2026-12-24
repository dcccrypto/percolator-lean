/**
 * One Dex of the rewritten Core and our add-ons in LiteSVM, for the suites of this folder. Real ELFs, the pinned live feature set of
 * the cluster (tools/live-svm/features), signature and size checks as on chain.
 * Env: CORE_SO, RISK_SO (and LTV_SO, RELAY_SO where a suite needs them); NET = devnet (default) | mainnet.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { ComputeBudgetProgram, Keypair, PublicKey, Transaction, TransactionInstruction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { FailedTransactionMetadata, FeatureSet, LiteSVM, TransactionMetadata } from "litesvm";
import * as core from "../../core2/index.js";
import * as rc from "../../client/risk.js";
import type { PoolKeys, Reader } from "../../client/risk-exit.js";

export const U = 1_000_000n; // one contract, one dollar
export const PRICE = 100n * U;
const PYTH_DISC = 0xcdf47e9d6323f122n;
const LOADER = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
const here = path.dirname(fileURLToPath(import.meta.url));
const elf = (env: string) => { const p = process.env[env]; if (!p) throw new Error(`${env} is not set`); return fs.readFileSync(p); };
export const sha = (b: Uint8Array) => crypto.createHash("sha256").update(b).digest("hex");

/** the gates that are live on the cluster, from the pinned list */
function features(net: string): FeatureSet {
  const f = new FeatureSet();
  for (const id of f.getActiveFeatures()) f.deactivate(id);
  for (const line of fs.readFileSync(path.join(here, `../../tools/live-svm/features/${net}.txt`), "utf8").split("\n")) {
    const id = line.trim().split(/\s+/)[0]; if (id && !id.startsWith("#")) f.activate(new PublicKey(id).toBytes(), 0n);
  }
  return f;
}

export type Sent = { ok: boolean; code: number | null; err: string; cu: number; bytes: number; logs: string[]; perProgram: { program: string; cu: number }[] };
export interface User { kp: Keypair; key: PublicKey; tok: PublicKey; pfl: PublicKey }
/** `proof`: the relay cfg and the Pyth account that the market's price comes from, for the RiskController's FeedCheck. */
export interface Mkt { key: PublicKey; id: bigint; proof?: rc.FeedProof; auth?: PublicKey }
export interface Pool extends PoolKeys { bump: number; riskAuth: Keypair; lpAuth: Keypair; riskKey: Keypair; lpTok: PublicKey }

export class World {
  svm: LiteSVM; core = Keypair.generate().publicKey; rc = Keypair.generate().publicKey;
  payer = Keypair.generate(); admin = Keypair.generate(); mint = Keypair.generate().publicKey; dex!: PublicKey; vault!: PublicKey;
  /** owner programs of the relay cfgs and of the price accounts; no code behind them: these suites hand the prices in themselves (`tick`) */
  frly = Keypair.generate().publicKey; pyth = Keypair.generate().publicKey; private srcs = new Map<string, Mkt>();
  markets: Mkt[] = []; portfolios: PublicKey[] = []; conn: Reader; private n = 0;

  constructor() {
    this.svm = LiteSVM.default().withFeatureSet(features(process.env.NET ?? "devnet")).withBuiltins().withLamports(10n ** 18n).withSysvars().withPrecompiles().withDefaultPrograms().withSigverify(true).withBlockhashCheck(true);
    this.addProgram(this.core, "CORE_SO"); if (process.env.RISK_SO) this.addProgram(this.rc, "RISK_SO");
    this.slot(1000n);
    for (const k of [this.payer, this.admin]) this.sol(k.publicKey);
    const m = Buffer.alloc(82); m.writeUInt32LE(1, 0); this.admin.publicKey.toBuffer().copy(m, 4); m.writeBigUInt64LE(10n ** 17n, 36); m[44] = 6; m[45] = 1;
    this.put(this.mint, TOKEN_PROGRAM_ID, m);
    const dex = Keypair.generate(); this.dex = dex.publicKey; this.vault = core.deriveDexVault(this.core, this.dex)[0];
    this.must(core.createDexIxs(this.core, { dex: this.dex, payer: this.payer.publicKey, mint: this.mint, lamports: this.rent(core.DEX_SIZE) }), [dex]);
    this.conn = {
      getMultipleAccountsInfo: async (ks: PublicKey[]) => Promise.all(ks.map((k) => (this.conn as any).getAccountInfo(k))),
      getAccountInfo: async (k: PublicKey) => this.account(k),
      getSlot: async () => Number(this.now()),
    } as unknown as Reader;
  }
  /** an account as an RPC node answers it, null = none */
  account(k: PublicKey) { this.source(k); const a = this.svm.getAccount(k.toBase58() as any) as any; return a.exists ? { data: Buffer.from(a.data), owner: new PublicKey(a.programAddress), lamports: Number(a.lamports), executable: a.executable as boolean } : null; }
  addProgram(id: PublicKey, env: string) { this.svm.addProgram(id.toBase58() as any, elf(env)); }
  /** the loader's record of a program names `auth` as its upgrade authority */
  setUpgradeAuthority(id: PublicKey, auth: PublicKey) { const k = PublicKey.findProgramAddressSync([id.toBuffer()], LOADER)[0], d = this.data(k); d[12] = 1; auth.toBuffer().copy(d, 13); this.put(k, LOADER, d); }

  // ---- machine ----
  now() { return this.svm.getClock().slot; }
  slot(s: bigint) { const c = this.svm.getClock(); c.slot = s; c.unixTimestamp = 1_800_000_000n + (s * 2n) / 5n; this.svm.setClock(c); }
  wait(n: bigint) { this.slot(this.now() + n); }
  sol(k: PublicKey, lamports = 100_000_000_000n) { this.svm.airdrop(k.toBase58() as any, lamports as any); }
  rent(size: number) { return Number(this.svm.minimumBalanceForRentExemption(BigInt(size))); }
  put(k: PublicKey, owner: PublicKey, data: Uint8Array, lamports = this.rent(data.length)) {
    this.svm.setAccount({ address: k.toBase58(), programAddress: owner.toBase58(), data: new Uint8Array(data), lamports: BigInt(lamports), executable: false, space: BigInt(data.length) } as any);
  }
  has(k: PublicKey) { return (this.svm.getAccount(k.toBase58() as any) as any).exists as boolean; }
  data(k: PublicKey): Buffer { const a = this.svm.getAccount(k.toBase58() as any) as any; if (!a.exists) throw new Error(`no account ${k.toBase58()}`); return Buffer.from(a.data); }
  tokens(k: PublicKey) { return this.data(k).readBigUInt64LE(64); }
  tokenAccount(owner: PublicKey, amount = 0n, mint = this.mint) {
    const k = Keypair.generate().publicKey, d = Buffer.alloc(165); mint.toBuffer().copy(d, 0); owner.toBuffer().copy(d, 32); d.writeBigUInt64LE(amount, 64); d[108] = 1;
    this.put(k, TOKEN_PROGRAM_ID, d); return k;
  }

  /** One transaction as a wallet sends it: compute limit first, legacy format. `payer` signs first. A key that an instruction wants as a
   *  signer but whose owner is not in `signers` is sent as a non-signer: then the program has to refuse it, not the network. */
  send(ixs: TransactionInstruction[], signers: Keypair[] = [], payer = this.payer, dry = false): Sent {
    this.svm.expireBlockhash(); for (const ix of ixs) for (const k of ix.keys) this.source(k.pubkey);
    const have = new Map([payer, ...signers].map((k) => [k.publicKey.toBase58(), k])), wants = new Set([payer.publicKey.toBase58()]);
    const fit = ixs.map((ix) => new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.map((k) => { const b = k.pubkey.toBase58(), s = k.isSigner && have.has(b); if (s) wants.add(b); return { ...k, isSigner: s }; }) }));
    const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...fit);
    tx.recentBlockhash = this.svm.latestBlockhash(); tx.feePayer = payer.publicKey;
    tx.sign(...[...have].filter(([b]) => wants.has(b)).map(([, k]) => k));
    const bytes = tx.serialize({ requireAllSignatures: true, verifySignatures: true }).length; // throws above 1232
    const wire = { messageBytes: tx.serializeMessage(), signatures: Object.fromEntries(tx.signatures.map((s) => [s.publicKey.toBase58(), new Uint8Array(s.signature!)])) } as any;
    const r = (dry ? this.svm.simulateTransaction(wire) : this.svm.sendTransaction(wire)) as TransactionMetadata | FailedTransactionMetadata;
    const bad = "err" in r ? (r as FailedTransactionMetadata) : null, meta = bad || dry ? (r as FailedTransactionMetadata).meta() : (r as TransactionMetadata), logs = meta.logs();
    if (!bad && !dry) for (const i of ixs) if (i.programId.equals(this.rc) && i.data[0] === 0) { const k = i.keys[0].pubkey, d = Buffer.from(this.data(k)); d[7] = 7; this.put(k, this.rc, d); } // these suites test pools that an older program made (op 1); the orders suite tests the pools of today
    const why = bad ? bad.toString() : "", m = logs.map((l) => /custom program error: 0x([0-9a-f]+)/i.exec(l)).find(Boolean);
    const perProgram = logs.flatMap((l) => { const x = /^Program (\w+) consumed (\d+) of/.exec(l); return x ? [{ program: x[1], cu: Number(x[2]) }] : []; });
    return { ok: !bad, code: bad && m ? parseInt(m[1], 16) : null, err: why, cu: Number(meta.computeUnitsConsumed()), bytes, logs, perProgram };
  }
  /** the same without effect */
  dry(ixs: TransactionInstruction[], signers: Keypair[] = [], payer = this.payer) { return this.send(ixs, signers, payer, true); }
  must(ixs: TransactionInstruction[], signers: Keypair[] = [], payer = this.payer): Sent {
    const r = this.send(ixs, signers, payer); if (!r.ok) throw new Error(`must land: ${r.code} ${r.err}\n${r.logs.slice(-12).join("\n")}`); return r;
  }

  // ---- Core ----
  M(m: Mkt) { return core.parseMarket(this.data(m.key)); }
  P(k: PublicKey) { return core.parsePortfolio(this.data(k)); }
  leg(k: PublicKey, m: Mkt) { return this.P(k).legs.find((l) => l.market.equals(m.key) && l.side !== 0); }
  units(k: PublicKey, m: Mkt) { const l = this.leg(k, m); return l ? (l.sideName === "long" ? l.rawBasis : -l.rawBasis) : 0n; }
  eq(k: PublicKey) { const p = this.P(k); return p.capital + p.totalLockedMm; }
  V() { return { dex: this.dex, mint: this.mint, vault: this.vault }; }
  terms(o: Partial<core.MarketTerms> = {}): core.MarketTerms {
    return { imBps: 500n, mmBps: 250n, liqFeeBps: 25n, tradeFeeBps: 10n, maxMoveBps: 40n, maxOi: 10_000_000_000_000n, maxStaleness: 9000n, minMm: U, fundingCfg: 0n, maxFrontBps: 0n,
      rewardRecipient: this.admin.publicKey, insuranceAuth: this.admin.publicKey, bufferAuth: this.admin.publicKey, rentTo: this.admin.publicKey, ...o };
  }
  /** A relay cfg as FeedRelay's InitRelay writes it, for a Pyth account that always agrees with the mark. What happens when it does not: opengate.ts. */
  private bindRelay(market: PublicKey): { proof: rc.FeedProof; auth: PublicKey } {
    const relayCfg = Keypair.generate().publicKey, feed = Keypair.generate().publicKey, [auth, bump] = PublicKey.findProgramAddressSync([Buffer.from("frly"), relayCfg.toBuffer()], this.frly), d = Buffer.alloc(352);
    d.writeUInt32LE(0x594c5246, 0); d[4] = 3; d[5] = 1; d[6] = 1; this.core.toBuffer().copy(d, 8); feed.toBuffer().copy(d, 72); this.pyth.toBuffer().copy(d, 104); Buffer.alloc(32, 7).copy(d, 136); d.writeBigUInt64LE(60n, 200); d.writeBigUInt64LE(200n, 208); market.toBuffer().copy(d, 232); d[272] = bump;
    this.put(relayCfg, this.frly, d); return { proof: { relayCfg, feed }, auth };
  }
  /** if `k` is the price account of a market: the publisher posts the mark now */
  private source(k: PublicKey) {
    const m = this.srcs.get(k.toBase58()); if (!m || !this.has(m.key)) return; const b = Buffer.alloc(134), c = this.svm.getClock(), price = this.M(m).markPrice;
    b.writeBigUInt64LE(PYTH_DISC, 0); b[40] = 1; Buffer.alloc(32, 7).copy(b, 41); b.writeBigInt64LE(price, 73); b.writeInt32LE(-6, 89); b.writeBigInt64LE(c.unixTimestamp, 93); b.writeBigInt64LE(c.unixTimestamp, 101); b.writeBigUInt64LE(c.slot, 125); this.put(k, this.pyth, b);
  }
  market(o: Partial<core.MarketTerms> = {}, price = PRICE): Mkt {
    const k = Keypair.generate(), rl = this.bindRelay(k.publicKey);
    this.must(core.createMarketIxs(this.core, { dex: this.dex, payer: this.payer.publicKey, market: k.publicKey, mint: this.mint, oracleAuth: rl.auth, terms: this.terms(o), lamports: this.rent(core.MARKET_SIZE) }), [k]);
    const m = { key: k.publicKey, id: core.parseMarket(this.data(k.publicKey)).marketId, ...rl }; this.markets.push(m); this.srcs.set(rl.proof.feed.toBase58(), m); this.wait(1n); this.tick(m, price); return m;
  }
  /** one oracle update; `funding` is paid by longs (side 0) or shorts (side 1) */
  tickR(m: Mkt, price = this.M(m).markPrice, side: 0 | 1 = 0, funding = 0n) { return this.as(m, this.admin.publicKey, () => this.send([core.updateOracle(this.core, { market: m.key, oracle: this.admin.publicKey, price, side, funding })], [this.admin])); }
  /** the market's record names `auth` as its price source while `f` runs */
  as<T>(m: Mkt, auth: PublicKey, f: () => T): T { const put = (k: PublicKey) => { const d = this.data(m.key); k.toBuffer().copy(d, 48); this.put(m.key, this.core, d); }, was = this.M(m).oracleAuth; put(auth); try { return f(); } finally { put(was); } }
  tick(m: Mkt, price?: bigint) { const r = this.tickR(m, price); if (!r.ok) throw new Error(`price ${price}: ${r.code} ${r.err}`); }
  /** the price walks to `goal` by the largest steps (every other slot: Core halves the step in consecutive slots); nobody is settled on the way */
  price(m: Mkt, goal: bigint) {
    for (let i = 0; i < 2000; i++) {
      const x = this.M(m); if (x.markPrice === goal) return; const most = (x.markPrice * x.maxMoveBps) / 10_000n, d = goal > x.markPrice ? goal - x.markPrice : x.markPrice - goal, s = d < most ? d : most;
      if (s === 0n) throw new Error("the price cannot move"); this.wait(2n); this.tick(m, goal > x.markPrice ? x.markPrice + s : x.markPrice - s);
    }
    throw new Error("price: too far");
  }
  portfolioFor(owner: Keypair): PublicKey {
    const k = Keypair.generate(); this.must(core.createPortfolioIxs(this.core, { dex: this.dex, portfolio: k.publicKey, owner: owner.publicKey, payer: this.payer.publicKey, lamports: this.rent(core.PORTFOLIO_SIZE) }), [k, owner]);
    this.portfolios.push(k.publicKey); return k.publicKey;
  }
  user(money: bigint, wallet = 0n): User {
    const kp = Keypair.generate(); this.sol(kp.publicKey); const tok = this.tokenAccount(kp.publicKey, money + wallet), pfl = this.portfolioFor(kp);
    if (money) this.deposit(pfl, money, { kp, tok }); return { kp, key: kp.publicKey, tok, pfl };
  }
  depositIx(pfl: PublicKey, from: Keypair, tok: PublicKey, amount: bigint) { return core.depositCollateral(this.core, { ...this.V(), portfolio: pfl, depositor: from.publicKey, sourceToken: tok, amount }); }
  deposit(pfl: PublicKey, amount: bigint, from?: { kp: Keypair; tok: PublicKey }) {
    const kp = from?.kp ?? this.payer, tok = from?.tok ?? this.tokenAccount(kp.publicKey, amount);
    this.must([this.depositIx(pfl, kp, tok, amount)], [kp]);
  }
  fundPot(m: Mkt, pot: "insurance" | "buffer", amount: bigint) {
    const f = pot === "insurance" ? core.depositInsurance : core.depositBuffer;
    this.must([f(this.core, { ...this.V(), market: m.key, depositor: this.payer.publicKey, sourceToken: this.tokenAccount(this.payer.publicKey, amount), amount })]);
  }
  refreshIx(pfl: PublicKey) { return core.refreshPortfolio(this.core, { dex: this.dex, portfolio: pfl, markets: core.marketsOf(this.P(pfl)).map((x) => x.market) }); }
  refresh(pfl: PublicKey) { return this.send([this.refreshIx(pfl)]); }
  liquidate(pfl: PublicKey) { return this.send([core.liquidatePortfolio(this.core, { dex: this.dex, portfolio: pfl, markets: core.marketsOf(this.P(pfl)).map((x) => x.market) })]); }
  /** a trade in Core between two users, without our program */
  p2p(m: Mkt, buyer: User, seller: User, qty: bigint, price = 0n) {
    const ps = core.passedMarkets([this.P(buyer.pfl), this.P(seller.pfl)], [{ market: m.key, marketId: m.id }]);
    const fresh = [buyer, seller].filter((u) => this.P(u.pfl).legs.some((l) => !l.market.equals(m.key))).map((u) => this.refreshIx(u.pfl));
    return this.send([...fresh, core.trade(this.core, { dex: this.dex, buyerPortfolio: buyer.pfl, sellerPortfolio: seller.pfl, buyer: buyer.key, seller: seller.key,
      orders: ps.map((x) => ({ market: x.market, qty: x.market.equals(m.key) ? qty : 0n, price: x.market.equals(m.key) ? price : 0n })) })], [buyer.kp, seller.kp]);
  }
  withdraw(u: User, amount: bigint) {
    const p = this.P(u.pfl); return this.send([...(p.legs.length ? [this.refreshIx(u.pfl)] : []), core.withdrawCollateral(this.core, { ...this.V(), portfolio: u.pfl, owner: u.key, destToken: u.tok, amount, markets: core.openMarketsOf(p).map((x) => x.market) })], [u.kp], u.kp);
  }
  /** the vault holds exactly what portfolios and markets say; an active market has as many longs as shorts */
  conserved(): string | null {
    let sum = 0n; for (const p of this.portfolios) if (this.has(p) && this.data(p).length === core.PORTFOLIO_SIZE) sum += this.eq(p);
    for (const m of this.markets) { if (!this.has(m.key) || this.data(m.key).length !== core.MARKET_SIZE) continue; const x = this.M(m); sum += x.realizedPool + x.insurance + x.buffer + x.rewardAccrued; if (x.status === 0 && x.oiLong !== x.oiShort) return `market ${m.id}: ${x.oiLong} long, ${x.oiShort} short`; }
    const v = this.tokens(this.vault); return v === sum ? null : `vault ${v}, records ${sum}`;
  }

  // ---- RiskController ----
  dials(p: { riskAuth: PublicKey; lpAuth: PublicKey; riskKey: PublicKey }, o: Partial<rc.Dials> = {}): rc.Dials {
    return { lambdaBps: 10_000n, kinkBps: 5_000n, utilMaxBps: 100n, spreadBps: 20n, lLaunch: 1000n, thr: [5_000n * U, 20_000n * U, 100_000n * U], lev: [1000n, 1500n, 2000n], epochSlots: 100n,
      minAgeSlots: 0n, reportTtl: 216_000n, nFloorAtoms: 200n * U, venueMode: 0, attMaxTier: 1, ...p, ...o };
  }
  /** InitRisk without sending it: `[rent, prepare, prepare, LP account, InitRisk]`. `x` changes single accounts, for refusals. */
  initPool(m: Mkt, o: Partial<rc.Dials> = {}, x: { payer?: Keypair; record?: PublicKey; pda?: PublicKey; lpAuth?: PublicKey } = {}) {
    const payer = x.payer ?? this.admin, cfg = rc.deriveRiskCfg(this.rc, m.key, payer.publicKey)[0], lp = Keypair.generate(), [riskAuth, lpAuth, riskKey] = [0, 0, 0].map(() => Keypair.generate()), [rcPda, bump] = rc.deriveRcPda(this.rc, cfg);
    const ixs = [...rc.prepareCfgIxs(this.rc, { market: m.key, creator: payer.publicKey, payer: (x.payer ?? this.payer).publicKey, lamports: this.rent(rc.RC_CFG_SIZE) }),
      core.createProgramAccount({ payer: (x.payer ?? this.payer).publicKey, account: lp.publicKey, programId: this.core, space: core.PORTFOLIO_SIZE, lamports: this.rent(core.PORTFOLIO_SIZE) }),
      rc.initRisk(this.rc, { cfg, payer: payer.publicKey, percolator: this.core, dex: this.dex, market: m.key, lpPortfolio: lp.publicKey, rcPda: x.pda ?? rcPda, bump,
        dials: this.dials({ riskAuth: riskAuth.publicKey, lpAuth: x.lpAuth ?? lpAuth.publicKey, riskKey: riskKey.publicKey }, o), launcherRecord: x.record })];
    const pool: Pool = { program: this.rc, cfg, percolator: this.core, dex: this.dex, market: m.key, lpPortfolio: lp.publicKey, rcPda, bump, riskAuth, lpAuth, riskKey, lpTok: this.tokenAccount(lpAuth.publicKey), feedProof: m.proof };
    return { ixs, signers: [lp, payer], pool };
  }
  pool(m: Mkt, lpMoney: bigint, o: Partial<rc.Dials> = {}): Pool {
    const t = this.initPool(m, o); this.must(t.ixs, t.signers); this.portfolios.push(t.pool.lpPortfolio); if (lpMoney) this.deposit(t.pool.lpPortfolio, lpMoney); return t.pool;
  }
  cfg(p: Pool) { return rc.parseRiskCfg(this.data(p.cfg)); }
  recKey(p: Pool, u: User) { return rc.deriveTakerRec(p.program, p.cfg, u.pfl)[0]; }
  rec(p: Pool, u: User) { const k = this.recKey(p, u); return this.has(k) ? rc.parseTakerRec(this.data(k)) : null; }
}

// ---- rows ----
let pass = 0; const failed: string[] = [];
export function check(name: string, ok: boolean, detail = "") { if (ok) pass++; else failed.push(name); console.log(`${ok ? "ok  " : "FAIL"} ${name}${detail ? `: ${detail}` : ""}`); }
export const lands = (name: string, r: Sent, detail = "") => { check(name, r.ok, r.ok ? `landed, ${r.cu} CU, ${r.bytes} B${detail && ` ${detail}`}` : `REFUSED ${r.code ?? r.err} ${r.logs.slice(-3).join(" | ")}`); return r.ok; };
/** refused with exactly this custom code; a string is looked for in the error of the machine */
export const refused = (name: string, r: Sent, want: number | string) => check(name, !r.ok && (typeof want === "number" ? r.code === want : r.err.includes(want)), r.ok ? `LANDED, wanted ${want}` : `refused with ${r.code ?? r.err}, wanted ${want}`);
export const equal = (name: string, got: unknown, want: unknown) => check(name, got === want, `${got}${got === want ? "" : `, wanted ${want}`}`);
export function report(): never {
  for (const e of ["CORE_SO", "RISK_SO", "LTV_SO", "RELAY_SO"]) if (process.env[e]) console.log(`${e} ${sha(fs.readFileSync(process.env[e]!))}`);
  console.log(`${path.basename(process.argv[1])}: ${pass} ok, ${failed.length} failed (${process.env.NET ?? "devnet"} features)${failed.length ? `\n  ${failed.join("\n  ")}` : ""}`);
  process.exit(failed.length || !pass ? 1 : 0);
}
