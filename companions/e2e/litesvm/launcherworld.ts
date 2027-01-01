/** The RelayWorld with one launcher cfg, its registry and the steps of a launch, for launcher.ts. */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { RelayWorld, Source, ADAPTER_SIZE } from "./relayworld.js";
import { MARKET_SIZE, TOKEN, le, r, w, withKey } from "./world.js";
import * as LC from "../../client/launcher.js";
import * as rc from "../../client/risk.js";
import * as C from "../../core2/index.js";
import { deriveRelayPda, RELAY_CFG_SIZE } from "../../client/feedrelay.js";

export const TERMS: LC.LaunchParams = { imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 100n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 600n, minMm: 1000n, fundingCfg: 0n };
export type Launch = { market: Keypair; record: Keypair; oracleCfg: Keypair; creator: Keypair; cls: 0 | 1; split: PublicKey; pool: PublicKey; auth: PublicKey; src: Source; idx: number; quote?: { src: Source; idx: number }; terms: LC.LaunchParams };
type InitOpts = Partial<{ protocolBps: bigint; bufferBps: bigint; minTradeFeeBps: bigint; bufCooldown: bigint; bufDelay: bigint; feedRelay: PublicKey | undefined; authority: PublicKey; insuranceModule: PublicKey; gateCfg: PublicKey; liquidity: { bps: bigint; riskController: PublicKey }; keepsAtEnd: boolean }>;

export class LauncherWorld extends RelayWorld {
  owner_ = Keypair.generate(); lcfg = Keypair.generate(); registry = Keypair.generate(); regIdx = new Map<string, number>();
  /** set by a config with `keepsAtEnd`: `distributeIx` then asks to keep */
  keeps = false;
  readonly bps: { protocol: bigint; buffer: bigint } = { protocol: 3000n, buffer: 2000n }; readonly pool = { cooldown: 150n, delay: 1500n };
  constructor(o: { init?: boolean; gateCfg?: PublicKey } = {}) {
    super(); this.lamports(this.owner_.publicKey, 10_000_000_000);
    if (o.init === false) return;
    this.set(this.lcfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), this.launcher); this.set(this.registry.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), this.launcher);
    this.must(this.initIx(o.gateCfg ? { gateCfg: o.gateCfg } : {}), [this.lcfg, this.registry, this.admin]);
  }
  initIx(o: InitOpts = {}, cfg = this.lcfg.publicKey, registry = this.registry.publicKey) {
    return LC.initLauncher(this.launcher, { cfg, registry, percolator: this.core, dex: this.dex, protocolOwner: this.owner_.publicKey, insuranceModule: this.insurance, oracleAdapter: this.adapter, protocolBps: this.bps.protocol, bufferBps: this.bps.buffer,
      minTradeFeeBps: 10n, bufCooldown: this.pool.cooldown, bufDelay: this.pool.delay, feedOwners: [this.pythOwner], authority: this.admin.publicKey, feedRelay: this.relay, pythPushProg: this.pushProg, ...o });
  }
  /** a Pyth push feed that both the relay root and the launcher registry know */
  feed(tag: number, price = 100_000_000n): Source { const s = this.source(tag, price); this.register(s); return s; }
  registerFeedIx(s: Source, by = this.owner_.publicKey, type = 1) { return LC.registerFeed(this.launcher, { cfg: this.lcfg.publicKey, registry: this.registry.publicKey, protocolOwner: by, feed: s.key, feedType: type, shard: s.shard, bump: s.bump }); }
  register(s: Source) { this.must(this.registerFeedIx(s), [this.owner_]); this.regIdx.set(s.key.toBase58(), this.regIdx.size); }
  idx(s: Source) { return this.regIdx.get(s.key.toBase58())!; }
  plan(src: Source, cls: 0 | 1, terms: Partial<LC.LaunchParams> = {}, quote?: Source, creator = Keypair.generate()): Launch {
    const market = Keypair.generate(), record = Keypair.generate(), oracleCfg = Keypair.generate(); this.lamports(creator.publicKey, 10_000_000_000);
    return { market, record, oracleCfg, creator, cls, split: LC.deriveSplitPda(this.launcher, record.publicKey)[0], pool: LC.deriveBufferPool(this.insurance, market.publicKey, this.pool.cooldown, this.pool.delay)[0],
      auth: cls === 1 ? deriveRelayPda(this.relay, oracleCfg.publicKey)[0] : this.oracleAuth(oracleCfg.publicKey), src, idx: this.idx(src), quote: quote && { src: quote, idx: this.idx(quote) }, terms: { ...TERMS, ...terms } };
  }
  /** the LaunchMarket instruction of a plan; `o` overrides single arguments */
  launchIx(l: Launch, o: Partial<Parameters<typeof LC.launchMarket>[1]> & { terms?: Partial<LC.LaunchParams> } = {}) {
    const { terms, ...rest } = o;
    return LC.launchMarket(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, creator: l.creator.publicKey, percolator: this.core, dex: this.dex, market: l.market.publicKey, mint: this.mint, oracleAuth: l.auth, splitPda: l.split,
      bump: LC.deriveSplitPda(this.launcher, l.record.publicKey)[1], bufBump: LC.deriveBufferPool(this.insurance, l.market.publicKey, this.pool.cooldown, this.pool.delay)[1], params: { ...l.terms, bufferAuth: l.pool, ...terms }, oracleCfg: l.oracleCfg.publicKey,
      oracleBump: l.cls === 1 ? deriveRelayPda(this.relay, l.oracleCfg.publicKey)[1] : PublicKey.findProgramAddressSync([Buffer.from("orac"), l.oracleCfg.publicKey.toBuffer()], this.adapter)[1], oracleClass: l.cls, ...rest });
  }
  /** the accounts of a launch, as its transaction makes them */
  accountIxs(l: Launch) { return [this.createIx(l.market.publicKey, this.core, MARKET_SIZE, l.creator.publicKey), this.createIx(l.record.publicKey, this.launcher, LC.MARKET_RECORD_SIZE, l.creator.publicKey)]; }
  /** ready for LaunchMarket without a transaction */
  prepare(l: Launch) { this.set(l.market.publicKey, Buffer.alloc(MARKET_SIZE), this.core, 3_841_920); this.set(l.record.publicKey, Buffer.alloc(LC.MARKET_RECORD_SIZE), this.launcher); return l; }
  signers(l: Launch) { return [l.market, l.record, l.creator]; }
  poolIx(l: Launch) {
    const d = Buffer.concat([Buffer.from([7]), le(this.pool.cooldown), le(this.pool.delay)]);
    return new TransactionInstruction({ programId: this.insurance, data: d, keys: [w(l.pool), w(this.payer.publicKey, true), r(l.market.publicKey), r(this.dex), r(this.mint), r(this.core), r(SystemProgram.programId)] });
  }
  relayOf(l: Launch) { return { cfg: l.oracleCfg.publicKey, pda: l.auth, market: l.market.publicKey, src: l.src }; }
  oracleIx(l: Launch, o: any = {}) {
    return l.cls === 1 ? withKey(this.relayIx(l.oracleCfg.publicKey, l.market.publicKey, l.src, o), 3, o.guardian ?? this.owner_.publicKey)
      : this.adapterInitIx(l.oracleCfg.publicKey, l.market.publicKey, { key: l.src.key, type: 1, feedId: l.src.feedId }, { quote: l.quote && { key: l.quote.src.key, type: 1, feedId: l.quote.src.feedId }, ...o });
  }
  /** steps 1 and 2: the market, its oracle, its buffer pool */
  launch(src: Source, cls: 0 | 1, terms: Partial<LC.LaunchParams> = {}, o: any = {}, quote?: Source): Launch {
    const l = this.plan(src, cls, terms, quote);
    this.must([...this.accountIxs(l), this.launchIx(l)], this.signers(l)); this.markets.push(l.market.publicKey);
    this.set(l.oracleCfg.publicKey, Buffer.alloc(cls === 1 ? RELAY_CFG_SIZE : ADAPTER_SIZE), cls === 1 ? this.relay : this.adapter);
    this.must([this.oracleIx(l, o), this.poolIx(l)], [l.oracleCfg]); return l;
  }
  priceIxs(l: Launch) {
    return l.cls === 1 ? [this.crankIx(this.relayOf(l))] : [this.recordIx(l.oracleCfg.publicKey, l.src.key, 1), ...(l.quote ? [this.recordIx(l.oracleCfg.publicKey, l.quote.src.key, 1, true)] : []), this.adapterCrankIx(l.oracleCfg.publicKey, l.market.publicKey)];
  }
  price(l: Launch, p: bigint) { this.post(l.src, p); return this.must(this.priceIxs(l)); }
  feedLegs(l: Launch) { return [{ feed: l.src.key, idx: l.idx }, ...(l.quote ? [{ feed: l.quote.src.key, idx: l.quote.idx }] : [])]; }
  activateIx(l: Launch, o: Partial<Parameters<typeof LC.activate>[1]> = {}) { return LC.activate(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, market: l.market.publicKey, adapterCfg: l.oracleCfg.publicKey, bufPool: l.pool, registry: this.registry.publicKey, legs: this.feedLegs(l), ...o }); }
  /** a launch with a price that is verified */
  live(src: Source, cls: 0 | 1, terms: Partial<LC.LaunchParams> = {}, p = 100_000_000n, o: any = {}): Launch { const l = this.launch(src, cls, terms, o); this.wait(1); this.price(l, p); this.must(this.activateIx(l)); return l; }
  rec(l: Launch) { return LC.parseMarketRecord(this.data(l.record.publicKey)); }
  unverifyIx(l: Launch) { return LC.unverify(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, oracleCfg: l.oracleCfg.publicKey, registry: this.registry.publicKey, legs: this.feedLegs(l) }); }
  markShortIx(l: Launch) { return LC.unverifyMark(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, market: l.market.publicKey }); }
  markIx(l: Launch) { return LC.unverifyMarkDeviation(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, market: l.market.publicKey, oracleCfg: l.oracleCfg.publicKey, feeds: this.feedLegs(l).map((x) => x.feed) }); }
  payees(l: Launch) { return { protocol: this.token(this.owner_.publicKey, 0n), creator: this.token(l.creator.publicKey, 0n), transit: this.token(l.split, 0n) }; }
  /** the config of the creator's pool and, if the pool is there, its portfolio; undefined for a record without a liquidity part */
  liquidityOf(l: Launch): { cfg: PublicKey; portfolio?: PublicKey } | undefined {
    if (this.rec(l).liquidityBps === 0n) return undefined; const prog = LC.parseLauncherCfg(this.data(this.lcfg.publicKey)).riskController, cfg = rc.deriveRiskCfg(prog, l.market.publicKey, l.creator.publicKey)[0], a = this.get(cfg);
    return { cfg, portfolio: a && a.owner.equals(prog) && a.data.length === rc.RC_CFG_SIZE && a.data.readUInt32LE(0) === 0x43524c50 ? rc.parseRiskCfg(a.data).lpPortfolio : undefined };
  }
  /** a second config of the same launcher, with the four-part split; every launch after this uses it */
  fourParts(riskController: PublicKey, o: InitOpts = {}) {
    this.lcfg = Keypair.generate(); this.registry = Keypair.generate(); this.regIdx = new Map(); this.bps.protocol = LC.FEE_SPLIT.protocolBps; this.bps.buffer = LC.FEE_SPLIT.bufferBps;
    this.set(this.lcfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), this.launcher); this.set(this.registry.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), this.launcher);
    // KEEP=1: the suites of the ways out run again on a config that keeps
    const keepsAtEnd = o.keepsAtEnd ?? process.env.KEEP === "1";
    this.must(this.initIx({ liquidity: { bps: LC.FEE_SPLIT.liquidityBps, riskController }, ...o, keepsAtEnd }), [this.lcfg, this.registry, this.admin]);
    this.keeps = keepsAtEnd;
  }
  distributeIx(l: Launch, t: { protocol: PublicKey; creator: PublicKey; transit: PublicKey }, liquidity = this.liquidityOf(l), keep = this.keeps) {
    // under KEEP=1 the suites know nothing of the account that holds the kept part: later payouts name it here
    if (process.env.KEEP === "1" && keep && this.rec(l).kept > 0n) t = { ...t, transit: this.rec(l).keptAt };
    return LC.distribute(this.launcher, { liquidity, keep, cfg: this.lcfg.publicKey, record: l.record.publicKey, percolator: this.core, dex: this.dex, market: l.market.publicKey, splitPda: l.split, mint: this.mint, dexVault: this.vault, protocolTok: t.protocol, creatorTok: t.creator, tokenProgram: TOKEN, bufTok: t.transit, bufPool: l.pool });
  }
  /** somebody with `amount` and an empty receipt for the market's buffer pool */
  staker(l: Launch, amount: bigint) {
    const k = Keypair.generate(), receipt = Keypair.generate(), tok = this.token(k.publicKey, amount), i = this.insurance; this.lamports(k.publicKey, 1_000_000_000);
    const own = { pool: l.pool, receipt: receipt.publicKey, owner: k.publicKey, dex: this.dex, market: l.market.publicKey, mint: this.mint, vault: this.vault, percolatorProgram: this.core };
    return { k, receipt, tok, shares: () => C.parseModuleInsReceipt(this.data(receipt.publicKey)).shares, new_: this.createIx(receipt.publicKey, i, C.MODULE_INS_RECEIPT_SIZE),
      put: (a = amount, fresh = true) => C.insDeposit(i, { ...own, sourceToken: tok, amount: a, minShares: 0n, freshReceipt: fresh }), ask: (shares: bigint) => C.insRequestWithdraw(i, { ...own, shares }),
      take: (shares: bigint) => C.insWithdraw(i, { ...own, destToken: tok, shares, minPayout: 1n, poolKind: 1 }) };
  }
  stake(l: Launch, amount: bigint) { const s = this.staker(l, amount); this.must([s.new_, s.put()], [s.receipt, s.k]); return s; }
  /** the client's listing rule on what is on chain now */
  ours(l: Launch) {
    const feeds = this.feedLegs(l).map((x) => { const a = this.get(x.feed)!; return { key: x.feed, owner: a.owner, data: a.data }; }), m = this.get(l.market.publicKey);
    return LC.isOurMarket({ recordOwner: this.get(l.record.publicKey)!.owner, recordData: this.data(l.record.publicKey), market: l.market.publicKey, launcherId: this.launcher, canonicalCfgs: [this.lcfg.publicKey], registryData: this.data(this.registry.publicKey), oracleCfgData: this.data(l.oracleCfg.publicKey),
      marketData: m?.data, marketOwner: m?.owner, cfgData: this.data(this.lcfg.publicKey), curSlot: this.slot, curTs: this.ts, feedAccounts: feeds });
  }
}
