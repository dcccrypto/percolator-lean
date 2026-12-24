/**
 * The creator path and the keeper steps of the launch stack on the certified files: Launcher, FeedRelay, InsuranceModule buffer pool.
 * The steps follow e2e/rw-launch.ts (the creator path of the 27 Dec launch). Not measured: the Pyth receiver post that writes the price account
 * (the account is written into the chain directly here), and the app's own wrapping (compute limit, priority fee).
 */
import fs from "node:fs";
import { Keypair, PublicKey } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { World, U, type Mkt, type User } from "../e2e/rw/world.js";
import * as core from "../core2/index.js";
import * as LC from "../client/launcher.js";
import * as FR from "../client/feedrelay.js";
import { measure, rows, type Row } from "./kit.js";

export const TERMS: LC.LaunchParams = { imBps: 1000n, mmBps: 500n, liqFeeBps: 0n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n, fundingCfg: 0n };

export interface Launched { market: Keypair; record: Keypair; relay: Keypair; creator: Keypair; auth: PublicKey; pool: PublicKey; split: PublicKey; feed: PublicKey; feedId: Buffer; idx: number; spot: bigint; m: Mkt }

export class LaunchWorld {
  im!: PublicKey; adapter!: PublicKey; launcher!: PublicKey; relayProg!: PublicKey; bt?: PublicKey; custody?: PublicKey;
  lcfg = Keypair.generate(); registry = Keypair.generate(); pushProg = Keypair.generate().publicKey; pythOwner = Keypair.generate().publicKey; feeds = 0;
  boss = Keypair.generate();
  constructor(public w: World) {}
  private prog(dir: string, file: string): PublicKey {
    const id = Keypair.generate().publicKey; this.w.svm.addProgram(id.toBase58() as never, fs.readFileSync(`${dir}/${file}`)); this.w.setUpgradeAuthority(id, this.w.admin.publicKey); return id;
  }
  /** programs, the relay root, the launcher config and its feed registry (admin work, not measured) */
  static make(w: World, coreDir: string, addonDir: string, extra: { bt?: boolean; custody?: boolean } = {}): LaunchWorld {
    const x = new LaunchWorld(w);
    x.im = x.prog(coreDir, "insurance_module.so"); x.adapter = x.prog(coreDir, "oracle_adapter.so");
    x.launcher = x.prog(addonDir, "launcher.so"); x.relayProg = x.prog(addonDir, "feed_relay.so");
    if (extra.bt) x.bt = x.prog(addonDir, "buffer_tranche.so");
    if (extra.custody) x.custody = x.prog(addonDir, "position_custody.so");
    w.sol(x.boss.publicKey);
    w.must([FR.initRoot(x.relayProg, { authority: w.admin.publicKey, registrar: x.boss.publicKey, pythPushProg: x.pushProg, ownerPyth: x.pythOwner })], [w.admin]);
    const acc = (k: Keypair, size: number) => core.createProgramAccount({ payer: w.payer.publicKey, account: k.publicKey, programId: x.launcher, space: size, lamports: w.rent(size) });
    w.must([acc(x.lcfg, LC.LAUNCHER_CFG_SIZE), acc(x.registry, LC.FEED_REGISTRY_SIZE)], [x.lcfg, x.registry]);
    w.must([LC.initLauncher(x.launcher, { cfg: x.lcfg.publicKey, registry: x.registry.publicKey, percolator: w.core, dex: w.dex, protocolOwner: x.boss.publicKey, insuranceModule: x.im, oracleAdapter: x.adapter,
      protocolBps: 3000n, bufferBps: 2000n, minTradeFeeBps: 10n, bufCooldown: 0n, bufDelay: 0n, feedOwners: [x.pythOwner], authority: w.admin.publicKey, feedRelay: x.relayProg, pythPushProg: x.pushProg })], [x.lcfg, x.registry, w.admin]);
    return x;
  }
  /** what the publisher's receiver writes: a PriceUpdateV2 account with the time of now */
  post(l: { feed: PublicKey; feedId: Buffer }, price: bigint) {
    const w = this.w, b = Buffer.alloc(134); b.writeBigUInt64LE(0xcdf47e9d6323f122n, 0); b[40] = 1; l.feedId.copy(b, 41);
    const c = w.svm.getClock(), ts = c.unixTimestamp, slot = c.slot;
    b.writeBigInt64LE(price, 73); b.writeBigUInt64LE((price * 4n) / 10_000n, 81); b.writeInt32LE(-6, 89); b.writeBigInt64LE(ts, 93); b.writeBigInt64LE(ts, 101); b.writeBigUInt64LE(slot, 125);
    w.put(l.feed, this.pythOwner, b, 5_000_000);
  }
  crankIx(l: Launched) { return FR.crank(this.relayProg, { cfg: l.relay.publicKey, market: l.market.publicKey, source: l.feed, relayPda: l.auth, percolator: this.w.core }); }
  /** the keeper's step: the price is there (written), anybody cranks it into Core */
  keeperCrank(l: Launched, state: string, spot = l.spot) {
    const w = this.w; l.spot = spot; w.wait(1n); this.post(l, spot);
    const r = measure(w, "crank one market (FeedRelay)", state, [this.crankIx(l)], [], w.admin);
    return r;
  }
  /** register the feed (admin work), then the creator's steps; returns the launched market */
  launch(creator: Keypair, group: Row[] | null, state: string, spot = 100_000_000n, merge34 = false): Launched {
    const w = this.w, market = Keypair.generate(), record = Keypair.generate(), relay = Keypair.generate(), feedId = Buffer.alloc(32, this.feeds + 1);
    const [feed, feedBump] = FR.derivePushFeed(this.pushProg, 0, feedId), [auth, relayBump] = FR.deriveRelayPda(this.relayProg, relay.publicKey);
    const [split, bump] = LC.deriveSplitPda(this.launcher, record.publicKey), [pool, bufBump] = LC.deriveBufferPool(this.im, market.publicKey, 0n, 0n);
    const l: Launched = { market, record, relay, creator, auth, pool, split, feed, feedId, idx: this.feeds++, spot, m: { key: market.publicKey, id: 0n } };
    this.post(l, spot);
    w.must([FR.registerSource(this.relayProg, { registrar: this.boss.publicKey, source: feed, sourceType: 1, shard: 0, bump: feedBump }),
      LC.registerFeed(this.launcher, { cfg: this.lcfg.publicKey, registry: this.registry.publicKey, protocolOwner: this.boss.publicKey, feed, feedType: 1, shard: 0, bump: feedBump })], [this.boss]);
    const acc = (k: Keypair, owner: PublicKey, size: number) => core.createProgramAccount({ payer: creator.publicKey, account: k.publicKey, programId: owner, space: size, lamports: w.rent(size) });
    const take = (r: { row: Row }) => { if (group) group.push(r.row); return r; };
    // 1: the market and its record
    take(measure(w, "launch step 1: market + record (Launcher.LaunchMarket)", state, [acc(market, w.core, core.MARKET_SIZE), acc(record, this.launcher, LC.MARKET_RECORD_SIZE),
      LC.launchMarket(this.launcher, { cfg: this.lcfg.publicKey, record: record.publicKey, creator: creator.publicKey, percolator: w.core, dex: w.dex, market: market.publicKey, mint: w.mint, oracleAuth: auth, splitPda: split,
        bump, bufBump, params: { ...TERMS, bufferAuth: pool }, oracleCfg: relay.publicKey, oracleBump: relayBump, oracleClass: 1 })], [creator, market, record], creator));
    l.m = { key: market.publicKey, id: core.parseMarket(w.data(market.publicKey)).marketId }; w.markets.push(l.m);
    // 2: the relay and the buffer pool
    take(measure(w, "launch step 2: relay + buffer pool (FeedRelay.InitRelay, InsuranceModule.InitPool)", state, [acc(relay, this.relayProg, FR.RELAY_CFG_SIZE),
      FR.initRelay(this.relayProg, { cfg: relay.publicKey, percolator: w.core, source: feed, guardian: this.boss.publicKey, feedOrMarket: market.publicKey,
        params: { sourceType: 1, mode: 1, maxSourceAge: 60n, maxConfBps: 200n, feedId, multBps: 10_000n, minFundDt: 1n, rootIdx: l.idx, pdaBump: relayBump } }),
      core.insInitPool(this.im, { payer: creator.publicKey, market: market.publicKey, dex: w.dex, quoteMint: w.mint, percolatorProgram: w.core, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 })], [creator, relay], creator));
    // 3: the first price, 4: activate
    w.wait(1n); this.post(l, spot);
    const act = LC.activate(this.launcher, { cfg: this.lcfg.publicKey, record: record.publicKey, market: market.publicKey, adapterCfg: relay.publicKey, bufPool: pool, registry: this.registry.publicKey, legs: [{ feed, idx: l.idx }] });
    if (merge34) take(measure(w, "experiment: launch steps 3 + 4 in one transaction (Crank, Activate)", state, [this.crankIx(l), act], [], creator));
    else {
      take(measure(w, "launch step 3: first price (FeedRelay.Crank)", state, [this.crankIx(l)], [], creator));
      take(measure(w, "launch step 4: activate (Launcher.Activate)", state, [act], [], creator));
    }
    return l;
  }
  distribute(l: Launched, state: string) {
    const w = this.w, t = { protocol: w.tokenAccount(this.boss.publicKey), creator: w.tokenAccount(l.creator.publicKey), transit: w.tokenAccount(l.split) };
    return measure(w, "distribute fees (Launcher.Distribute)", state, [LC.distribute(this.launcher, { cfg: this.lcfg.publicKey, record: l.record.publicKey, percolator: w.core, dex: w.dex, market: l.market.publicKey, splitPda: l.split, mint: w.mint, dexVault: w.vault, protocolTok: t.protocol, creatorTok: t.creator, tokenProgram: TOKEN_PROGRAM_ID, bufTok: t.transit })], [], l.creator);
  }
}

/** sum of the transactions of one user action, as one extra row */
export function total(action: string, state: string, parts: Row[]) {
  const sum = (f: (r: Row) => number) => parts.reduce((a, r) => a + f(r), 0);
  rows.push({ action, state, cu: sum((r) => r.cu), bytes: sum((r) => r.bytes), sigs: sum((r) => r.sigs), accounts: Math.max(...parts.map((r) => r.accounts)), ixs: sum((r) => r.ixs), rentNew: sum((r) => r.rentNew), rentFreed: sum((r) => r.rentFreed), fee: sum((r) => r.fee), programs: [] });
}

/** creator path for 3 launches, keeper cranks in several states, trades on the launched market, then the fee split */
export function launchPath(w: World, coreDir: string, addonDir: string) {
  const X = LaunchWorld.make(w, coreDir, addonDir);
  const mkCreator = () => { const k = Keypair.generate(); w.sol(k.publicKey); return k; };
  const ls: Launched[] = [];
  for (let i = 0; i < 3; i++) { const parts: Row[] = []; const l = X.launch(mkCreator(), parts, `launch ${i + 1} on the same Launcher`); ls.push(l); total("one-press launch (creator path, 4 transactions)", `launch ${i + 1}`, parts); }
  { const parts: Row[] = []; X.launch(mkCreator(), parts, "launch 4, steps 3 and 4 merged", 100_000_000n, true); total("experiment: one-press launch in 3 transactions", "steps 3 + 4 merged", parts); }
  const l = ls[0];
  // keeper cranks: unchanged price, small moves, a move that the clamp cuts
  X.keeperCrank(l, "price unchanged"); X.keeperCrank(l, "price +0.1%", l.spot + l.spot / 1000n); X.keeperCrank(l, "price -0.2%", l.spot - l.spot / 500n);
  X.keeperCrank(l, "price +1.5% (clamped)", l.spot + (l.spot * 15n) / 1000n);
  for (const x of ls.slice(1)) X.keeperCrank(x, "second launched market");
  // experiment: one transaction cranks 2 and 3 markets
  for (const n of [2, 3]) { w.wait(1n); for (const x of ls.slice(0, n)) X.post(x, x.spot); measure(w, `experiment: crank ${n} markets in one transaction`, `${n} markets`, ls.slice(0, n).map((x) => X.crankIx(x)), [], w.admin); }
  // traders on the first launched market: fees accrue
  const a = w.user(100_000n * U), b = w.user(100_000n * U);
  w.wait(1n); X.post(l, l.spot); w.send([X.crankIx(l)], [], w.admin);
  w.p2p(l.m, a, b, 200n * U);
  X.distribute(l, "first distribution");
  w.p2p(l.m, b, a, 400n * U); X.distribute(l, "later distribution");
  return { X, ls, a, b };
}
