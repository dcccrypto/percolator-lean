/** A launcher v11 with FeedRelay markets on the simnet of rw-kit.ts, and the steps of a tranche, for btranche-rw-e2e.ts. The programs are the certified ELFs. */
import path from "node:path";
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import * as K from "./rw-kit.js";
import { C, conn, data, fresh, payer, send, World, type Trader } from "./rw-kit.js";
import * as LC from "../client-launch/launcher.js";
import * as FR from "../client-launch/feedrelay.js";
import * as BT from "../client/btranche.js";

export { LC, FR, BT };
export interface Launch { market: Keypair; record: Keypair; relay: Keypair; creator: Keypair; auth: PublicKey; pool: PublicKey; feed: PublicKey; feedId: Buffer; idx: number; spot: bigint }
const TERMS: LC.LaunchParams = { imBps: 1000n, mmBps: 500n, liqFeeBps: 0n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n, fundingCfg: 0n };

export class LaunchWorld {
  core!: PublicKey; im!: PublicKey; launcher!: PublicKey; relayProg!: PublicKey; bt!: PublicKey; adapter!: PublicKey; W!: World;
  lcfg = Keypair.generate(); registry = Keypair.generate(); pushProg = Keypair.generate().publicKey; pythOwner = Keypair.generate().publicKey; feeds = 0;
  /** the protocol owner of the launcher, registrar of the relay root and guardian of the relays */
  boss = Keypair.generate();
  static async make(): Promise<LaunchWorld> {
    const x = new LaunchWorld(), core = process.env.CORE_ELFS!, elfs = process.env.ELFS!;
    x.core = await K.deploy(path.join(core, "percolator.so")); x.im = await K.deploy(path.join(core, "insurance_module.so")); x.adapter = await K.deploy(path.join(core, "oracle_adapter.so"));
    x.launcher = await K.deploy(path.join(elfs, "launcher.so")); x.relayProg = await K.deploy(path.join(elfs, "feed_relay.so"));
    x.bt = await K.deploy(process.env.BT_ELF ?? path.join(elfs, "buffer_tranche.so"));
    x.W = await World.make(x.core);
    await send([FR.initRoot(x.relayProg, { authority: payer.publicKey, registrar: x.boss.publicKey, pythPushProg: x.pushProg, ownerPyth: x.pythOwner })]);
    const make = (k: Keypair, size: number) => SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: k.publicKey, lamports: K.rent(size), space: size, programId: x.launcher });
    await send([make(x.lcfg, LC.LAUNCHER_CFG_SIZE), make(x.registry, LC.FEED_REGISTRY_SIZE)], [x.lcfg, x.registry]);
    await send([LC.initLauncher(x.launcher, { cfg: x.lcfg.publicKey, registry: x.registry.publicKey, percolator: x.core, dex: x.W.dex, protocolOwner: x.boss.publicKey, insuranceModule: x.im, oracleAdapter: x.adapter,
      protocolBps: 3000n, bufferBps: 2000n, minTradeFeeBps: 10n, bufCooldown: 0n, bufDelay: 0n, feedOwners: [x.pythOwner], authority: payer.publicKey, feedRelay: x.relayProg, pythPushProg: x.pushProg })], [x.lcfg, x.registry]);
    return x;
  }
  /** the publisher writes a Pyth price account (PriceUpdateV2) with the time of now */
  async post(l: { feed: PublicKey; feedId: Buffer }, price: bigint, ageSecs = 0n) {
    const b = Buffer.alloc(134); b.writeBigUInt64LE(0xcdf47e9d6323f122n, 0); b[40] = 1; l.feedId.copy(b, 41);
    const ts = (await K.unixNow()) - ageSecs, slot = await K.slotNow();
    b.writeBigInt64LE(price, 73); b.writeBigUInt64LE((price * 4n) / 10_000n, 81); b.writeInt32LE(-6, 89); b.writeBigInt64LE(ts, 93); b.writeBigInt64LE(ts, 101); b.writeBigUInt64LE(slot, 125);
    await K.setAccount(l.feed, { data: b, owner: this.pythOwner, lamports: 5_000_000 });
  }
  crankIx(l: Launch) { return FR.crank(this.relayProg, { cfg: l.relay.publicKey, market: l.market.publicKey, source: l.feed, relayPda: l.auth, percolator: this.core }); }
  poolIx(l: Launch, cooldown = 0n, delay = 0n) { return C.insInitPool(this.im, { payer: payer.publicKey, market: l.market.publicKey, dex: this.W.dex, quoteMint: this.W.mint, percolatorProgram: this.core, cooldownSlots: cooldown, withdrawDelaySlots: delay, poolKind: 1 }); }
  /** LaunchMarket, the relay, the buffer pool and the first price; not verified yet */
  async launch(creator: Keypair, spot = 100_000_000n): Promise<Launch> {
    const market = Keypair.generate(), record = Keypair.generate(), relay = Keypair.generate(), feedId = Buffer.alloc(32, this.feeds + 1);
    const [feed, feedBump] = FR.derivePushFeed(this.pushProg, 0, feedId), [auth, relayBump] = FR.deriveRelayPda(this.relayProg, relay.publicKey);
    const [split, bump] = LC.deriveSplitPda(this.launcher, record.publicKey), [pool, bufBump] = LC.deriveBufferPool(this.im, market.publicKey, 0n, 0n);
    const l: Launch = { market, record, relay, creator, auth, pool, feed, feedId, idx: this.feeds++, spot };
    await this.post(l, spot);
    await send([FR.registerSource(this.relayProg, { registrar: this.boss.publicKey, source: feed, sourceType: 1, shard: 0, bump: feedBump }),
      LC.registerFeed(this.launcher, { cfg: this.lcfg.publicKey, registry: this.registry.publicKey, protocolOwner: this.boss.publicKey, feed, feedType: 1, shard: 0, bump: feedBump })], [this.boss]);
    const acc = (k: Keypair, owner: PublicKey, size: number) => SystemProgram.createAccount({ fromPubkey: creator.publicKey, newAccountPubkey: k.publicKey, lamports: K.rent(size), space: size, programId: owner });
    await send([acc(market, this.core, C.MARKET_SIZE), acc(record, this.launcher, LC.MARKET_RECORD_SIZE),
      LC.launchMarket(this.launcher, { cfg: this.lcfg.publicKey, record: record.publicKey, creator: creator.publicKey, percolator: this.core, dex: this.W.dex, market: market.publicKey, mint: this.W.mint, oracleAuth: auth, splitPda: split,
        bump, bufBump, params: { ...TERMS, bufferAuth: pool }, oracleCfg: relay.publicKey, oracleBump: relayBump, oracleClass: 1 })], [creator, market, record], creator);
    this.W.markets.push({ key: market.publicKey, oracle: payer, price: spot });
    await send([acc(relay, this.relayProg, FR.RELAY_CFG_SIZE), FR.initRelay(this.relayProg, { cfg: relay.publicKey, percolator: this.core, source: feed, guardian: this.boss.publicKey, feedOrMarket: market.publicKey,
      params: { sourceType: 1, mode: 1, maxSourceAge: 60n, maxConfBps: 200n, feedId, multBps: 10_000n, minFundDt: 1n, rootIdx: l.idx, pdaBump: relayBump } }), this.poolIx(l)], [creator, relay]);
    await this.crank(l); return l;
  }
  /** the price of now is posted and anybody cranks, in a slot after the last update; the time of the price is taken again when a jump of the clock made it old */
  async crank(l: Launch, spot = l.spot) {
    l.spot = spot; await K.goTo((await this.W.read(l.market.publicKey)).lastOracleSlot + 1n);
    for (let i = 0; ; i++) { await this.post(l, spot); const o = await K.run([this.crankIx(l)]); if (o.ok) return; if (i === 3) throw new Error(`crank ${K.say(o)}\n${o.logs.slice(-8).join("\n")}`); await K.skip(1n); }
  }
  async moveTo(l: Launch, target: bigint) {
    for (let i = 0; i < 300; i++) { const m = await this.W.read(l.market.publicKey), d = m.markPrice > target ? m.markPrice - target : target - m.markPrice; if (d * 1000n <= target) return m; await this.crank(l, target); }
    throw new Error("price not reached");
  }
  activateIx(l: Launch) { return LC.activate(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, market: l.market.publicKey, adapterCfg: l.relay.publicKey, bufPool: l.pool, registry: this.registry.publicKey, legs: [{ feed: l.feed, idx: l.idx }] }); }
  async activate(l: Launch) { await this.crank(l); await send([this.activateIx(l)]); }
  trade = async (buyer: Trader, seller: Trader, l: Launch, qty: bigint) =>
    send([await this.W.refresh(buyer.pfl), await this.W.refresh(seller.pfl), C.trade(this.core, { dex: this.W.dex, buyerPortfolio: buyer.pfl, sellerPortfolio: seller.pfl, buyer: buyer.kp.publicKey, seller: seller.kp.publicKey,
      orders: await this.W.orders([buyer.pfl, seller.pfl], [{ market: l.market.publicKey, qty }]) })], [buyer.kp, seller.kp]);
  async liquidate(t: Trader) { return K.run([C.liquidatePortfolio(this.core, { dex: this.W.dex, portfolio: t.pfl, markets: C.marketsOf(await this.W.portfolio(t.pfl)).map((m) => m.market) })]); }
}

export const PARAMS: BT.TrParams = { seniorGainBps: 4000n, juniorMinBps: 2000n, exitDelay: 80n, exitMode: 0n, minDeposit: 1000n, exitWindow: 20n };
type InitArgs = Parameters<typeof BT.initTranche>[0];
/** one tranche on one launched market */
export class Tranche {
  first = true; receipts: { key: PublicKey; owner: Keypair }[] = [];
  constructor(public X: LaunchWorld, public l: Launch, public cfg: Keypair, public im: Keypair, public staging: PublicKey, public pda: PublicKey) {}
  get e(): BT.TrEnv { const X = this.X; return { prog: X.bt, cfg: this.cfg.publicKey, staging: this.staging, imReceipt: this.im.publicKey, pool: this.l.pool, dex: X.W.dex, market: this.l.market.publicKey, mint: X.W.mint, dexVault: X.W.vault, tokenProgram: TOKEN_PROGRAM_ID, imProg: X.im, percProg: X.core }; }
  /** accounts and the InitTranche instruction; `o` replaces single arguments */
  static async parts(X: LaunchWorld, l: Launch, o: Partial<InitArgs> = {}) {
    const cfg = fresh(X.bt, BT.BT_CFG_SIZE), im = fresh(X.im, C.MODULE_INS_RECEIPT_SIZE), [pda] = BT.deriveTranchePda(X.bt, cfg.key), staging = await K.tokenAccount(X.W.mint, pda);
    const t = new Tranche(X, l, cfg.kp, im.kp, staging, pda);
    const a: InitArgs = { prog: X.bt, cfg: cfg.key, percProg: X.core, imProg: X.im, pool: l.pool, market: l.market.publicKey, dex: X.W.dex, mint: X.W.mint, launcherProg: X.launcher, record: l.record.publicKey, juniorOwner: l.creator.publicKey,
      staging, imReceipt: im.key, tokenProgram: TOKEN_PROGRAM_ID, params: PARAMS, verify: { launcherCfg: X.lcfg.publicKey, oracleCfg: l.relay.publicKey, legs: [l.feed] }, ...o };
    return { t, a, create: [cfg.ix, im.ix], ix: BT.initTranche(a), signers: [cfg.kp, im.kp, l.creator] };
  }
  static async make(X: LaunchWorld, l: Launch, params: Partial<BT.TrParams> = {}) { await X.crank(l); const p = await Tranche.parts(X, l, { params: { ...PARAMS, ...params } }); await send([...p.create, p.ix], p.signers); return p.t; }
  sign(...k: Keypair[]) { const s = this.first ? [this.im, ...k] : k; return s; }
  async juniorIx(amount: bigint, o: Partial<{ owner: PublicKey; source: PublicKey }> = {}) {
    const owner = o.owner ?? this.l.creator.publicKey; return BT.depositJunior(this.e, { owner, sourceToken: o.source ?? (await K.tokenAccount(this.X.W.mint, owner, amount)), amount, imReceiptSigner: this.first });
  }
  async junior(amount: bigint) { const r = await send([await this.juniorIx(amount)], this.sign(this.l.creator)); this.first = false; return r; }
  /** a deposit of a staker, with a new receipt unless `receipt` is given */
  async seniorParts(who: Keypair, amount: bigint, o: { receipt?: PublicKey; minShares?: bigint; minJunior?: bigint; source?: PublicKey } = {}) {
    const f = o.receipt ? null : fresh(this.X.bt, BT.BT_REC_SIZE), receipt = o.receipt ?? f!.key;
    const ix = BT.depositSenior(this.e, { receipt, freshReceipt: !!f, owner: who.publicKey, sourceToken: o.source ?? (await K.tokenAccount(this.X.W.mint, who.publicKey, amount)), amount, minShares: o.minShares ?? 0n, minJunior: o.minJunior ?? 0n, imReceiptSigner: this.first });
    return { receipt, ixs: f ? [f.ix, ix] : [ix], ix, signers: this.sign(who, ...(f ? [f.kp] : [])) };
  }
  async senior(who: Keypair, amount: bigint, receipt?: PublicKey) { const p = await this.seniorParts(who, amount, { receipt }); await send(p.ixs, p.signers); this.first = false; if (!receipt) this.receipts.push({ key: p.receipt, owner: who }); return p.receipt; }
  request(rec: PublicKey, who: Keypair, shares: bigint) { return BT.requestExit(this.e, { receipt: rec, owner: who.publicKey, shares }); }
  complete(rec: PublicKey, who: Keypair, dest: PublicKey) { return BT.completeExitUnsafe(this.e, { receipt: rec, owner: who.publicKey, destToken: dest }); }
  withdraw(dest: PublicKey, amount: bigint, owner = this.l.creator.publicKey) { return BT.juniorWithdrawUnsafe(this.e, { owner, destToken: dest, amount }); }
  notice(amount: bigint, owner = this.l.creator.publicKey) { return BT.juniorNotice(this.X.bt, this.cfg.publicKey, { owner, amount }); }
  rec = async (k: PublicKey) => BT.parseTrReceipt(await data(k));
  async state() {
    const c = BT.parseTrCfg(await data(this.cfg.publicKey)), pool = C.parseInsPool(await data(this.l.pool)), mi = await conn.getAccountInfo(this.l.market.publicKey, "confirmed"), im = await data(this.im.publicKey);
    const m = C.parseMarket(mi!.data), shares = im.readUInt32LE(0) === 0 ? 0n : C.parseModuleInsReceipt(im).shares;
    return { c, pool, m, shares, V: BT.liveNavOf(shares, m.buffer, pool.totalShares) };
  }
  /** the state in the form of the client's payout calculation */
  async payout(): Promise<BT.PayoutState> { const s = await this.state(); return { led: { sv: s.c.sv, claim: s.c.claim, jv: s.c.jv, jclaim: s.c.jclaim }, hasSenior: BT.hasRealSenior(s.c.seniorShares), seniorShares: s.c.seniorShares, gBps: s.c.seniorGainBps, imShares: s.shares, totalShares: s.pool.totalShares, buffer: s.m.buffer }; }
}
