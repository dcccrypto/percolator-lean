/** The LauncherWorld with our PushFeed program and the RiskController: markets of tokens that have no Pyth feed, for usermarket.ts. */
import { Keypair, PublicKey } from "@solana/web3.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import { OURS_DIR, PORTFOLIO_SIZE, RC_ID, U, type Owner, type Sent } from "./world.js";
import type { Source } from "./relayworld.js";
import * as PF from "../../client/pushfeed.js";
import { setControl, setPush, USER_MARKET, RELAY_CFG_SIZE, type InitRelayParams } from "../../client/feedrelay.js";
import * as LC from "../../client/launcher.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

export const USER_TERMS: Partial<LC.LaunchParams> = { imBps: 2000n, mmBps: 1000n, maxMoveBps: 90n, maxStaleness: 4500n, tradeFeeBps: 10n, liqFeeBps: 50n, maxOi: 10_000n * U };
export type User = { l: Launch; feed: PublicKey; rcfg: PublicKey; rcPda: PublicKey; lp: PublicKey; id: bigint };

export class UserWorld extends LauncherWorld {
  pf = Keypair.generate().publicKey; rc = RC_ID;
  pfAdmin = Keypair.generate(); pfGuardian = Keypair.generate(); pausers = [Keypair.generate(), Keypair.generate()]; pushers = [0, 1, 2].map(() => Keypair.generate());
  set_!: PublicKey; policy = Buffer.alloc(32, 7);
  constructor(o: { setPush?: boolean } = {}) {
    super(); this.program(this.pf, OURS_DIR, "push_feed.so"); this.program(this.rc, OURS_DIR, "risk_controller.so");
    for (const k of [this.pfAdmin, this.pfGuardian, ...this.pausers, ...this.pushers]) this.lamports(k.publicKey, 10_000_000_000);
    this.must(PF.initRoot(this.pf, { authority: this.admin.publicKey, admin: this.pfAdmin.publicKey, guardian: this.pfGuardian.publicKey, pauser0: this.pausers[0].publicKey, pauser1: this.pausers[1].publicKey, addDelaySlots: 216_000n }), [this.admin]);
    this.set_ = this.newSet(this.pushers); if (o.setPush !== false) this.must(process.env.NO_CONTROL ? [this.setPushIx()] : [this.setPushIx(), this.setControlIx()], [this.registrar]); // NO_CONTROL: a relay of before c40 has no op 8
  }
  newSet(keys: Keypair[]) { const s = this.fresh(this.pf, PF.SET_SIZE); this.must(PF.initSet(this.pf, { set: s.publicKey, admin: this.pfAdmin.publicKey, params: PF.DEFAULT_PARAMS, keys: keys.map((k) => k.publicKey) }), [s, this.pfAdmin]); return s.publicKey; }
  setPushIx(by = this.registrar.publicKey, set = this.set_) { return setPush(this.relay, { registrar: by, pushProg: this.pf, pushSet: set }); }
  setControlIx(by = this.registrar.publicKey, control = this.rc) { return setControl(this.relay, { registrar: by, control }); }
  /** the pool of each market, for its relay's crank */ pools = new Map<string, { cfg: PublicKey; lpPortfolio: PublicKey }>();
  override relayOf(l: Launch) { return { ...super.relayOf(l), pool: this.pools.get(l.market.publicKey.toBase58()) }; }
  /** a feed that the admin made; no price yet */
  newFeed(capUsd: bigint, set = this.set_) { const f = this.fresh(this.pf, PF.FEED_SIZE); this.must(PF.initFeed(this.pf, { feed: f.publicKey, set, admin: this.pfAdmin.publicKey, unitExp: 0, policyHash: this.policy, capUsd }), [f, this.pfAdmin]); return f.publicKey; }
  postIx(i: number, feed: PublicKey, price: bigint, o: { conf?: bigint; ts?: bigint } = {}) {
    return PF.post(this.pf, { pusher: this.pushers[i].publicKey, set: this.set_, keyIdx: i, entries: [{ feed, price, conf: o.conf ?? 0n, pubTime: o.ts ?? this.ts, policyTag: PF.policyTagOf(this.policy) }] });
  }
  /** every pusher posts its own price (null: this one is silent) */
  posts(feed: PublicKey, prices: (bigint | null)[]) { prices.forEach((p, i) => { if (p !== null) this.must(this.postIx(i, feed, p), [this.pushers[i]]); }); }
  all(feed: PublicKey, price: bigint) { this.posts(feed, [price, price, price]); }
  feedOf(k: PublicKey) { return PF.parseFeed(this.data(k)); }
  src(feed: PublicKey): Source { return { key: feed, feedId: this.set_.toBuffer(), shard: 0, bump: 0, idx: 0 }; }
  relayOpts(o: Partial<InitRelayParams> & { guardian?: PublicKey } = {}) { return { ...USER_MARKET.relay, multBps: 10_000n, minFundDt: 25n, guardian: this.registrar.publicKey, ...o }; }
  /** LaunchMarket only */
  launched(feed: PublicKey, terms: Partial<LC.LaunchParams> = {}): Launch {
    const l = this.plan(this.src(feed), 1, { ...USER_TERMS, ...terms }); this.must([...this.accountIxs(l), this.launchIx(l)], this.signers(l)); this.markets.push(l.market.publicKey);
    this.set(l.oracleCfg.publicKey, Buffer.alloc(RELAY_CFG_SIZE), this.relay); return l;
  }
  dials(auth: PublicKey, o: Partial<rc.Dials> = {}): rc.Dials {
    return { lambdaBps: 10_000n, kinkBps: 5000n, utilMaxBps: 100n, spreadBps: 100n, lLaunch: 200n, thr: [5000n * U, 20_000n * U, 100_000n * U], lev: [300n, 400n, 500n], epochSlots: 100n, minAgeSlots: 0n, reportTtl: 216_000n, nFloorAtoms: 200n * U,
      venueMode: 0, attMaxTier: 1, riskAuth: auth, lpAuth: auth, riskKey: auth, ...o };
  }
  rent(n: number) { return Number(this.svm.minimumBalanceForRentExemption(BigInt(n))); }
  /** the whole creator path: launch, relay, buffer pool, first price, the creator's own pool with `money` in it */
  // relayed: terms that the market has when the pool is made, as if an older relay had taken them
  userMarket(feed: PublicKey, money: bigint, terms: Partial<LC.LaunchParams> = {}, dials: Partial<rc.Dials> = {}, relayed: Record<string, bigint> = {}): User {
    // terms that InitRelay and InitRisk refuse today: the market gets them after both, as one from before the rule has them
    const f = terms.fundingCfg ?? 0n, was = { ...(f && !(f >> 48n >= 1n && f >> 48n <= 3600n && (f & 0xffffn) === 0n && ((f >> 32n) & 0xffffn) <= 5n) ? { fundingCfg: f } : {}), ...((terms.minMm ?? 0n) > 1000n ? { minMm: terms.minMm! } : {}) };
    const l = this.launched(feed, { ...terms, ...("fundingCfg" in was ? { fundingCfg: 0n } : {}), ...("minMm" in was ? { minMm: 1000n } : {}) }), C = l.creator, m = l.market.publicKey;
    this.must([this.oracleIx(l, this.relayOpts()), this.poolIx(l)], [l.oracleCfg]); this.wait(1); this.must(this.crankIx(this.relayOf(l)));
    const rcfg = rc.deriveRiskCfg(this.rc, m, C.publicKey)[0], [rcPda, bump] = rc.deriveRcPda(this.rc, rcfg), lp = Keypair.generate();
    // a pool of the older program stands in an open dex; the program of today makes none there for a market of a user, so the market is one for that moment
    this.setMarket(m, relayed); const old = (this.oldPools || this.openPools) && !this.closed, step = this.of(m, "maxMoveBps"); if (old) this.setMarket(m, { maxMoveBps: 50n });
    this.must([...rc.prepareCfgIxs(this.rc, { market: m, creator: C.publicKey, payer: C.publicKey, lamports: this.rent(rc.RC_CFG_SIZE) }), core.createProgramAccount({ payer: C.publicKey, account: lp.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      rc.initRisk(this.rc, { cfg: rcfg, payer: C.publicKey, percolator: this.core, dex: this.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: this.dials(C.publicKey, dials), launcherRecord: l.record.publicKey })], [C, lp]); if (old) this.setMarket(m, { maxMoveBps: step }); this.setMarket(m, was);
    this.pools.set(m.toBase58(), { cfg: rcfg, lpPortfolio: lp.publicKey }); this.portfolios.push(lp.publicKey); this.must(this.payIx(6, lp.publicKey, C.publicKey, this.token(C.publicKey, money), money), [C]);
    return { l, feed, rcfg, rcPda, lp: lp.publicKey, id: core.parseMarket(this.data(m)).marketId };
  }
  mkt(u: User) { return u.l.market.publicKey; }
  mark(u: User) { return this.of(this.mkt(u), "markPrice"); }
  oi(u: User) { return this.of(this.mkt(u), "oiLong"); }
  crankUser(u: User): Sent { return this.send(this.crankIx(this.relayOf(u.l))); }
  checkIx(u: User, o: { relayCfg?: PublicKey; feed?: PublicKey } = {}) { return rc.feedCheck(this.rc, { cfg: u.rcfg, market: this.mkt(u), relayCfg: u.l.oracleCfg.publicKey, feed: u.feed, ...o }); }
  orderIx(u: User, o: Owner, buys: boolean, qty: bigint, reduceOnly = false) {
    return rc.trade(this.rc, { cfg: u.rcfg, percolator: this.core, dex: this.dex, market: this.mkt(u), marketId: u.id, lpPortfolio: u.lp, rcPda: u.rcPda, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, takerBuys: buys, qty, limitPx: reduceOnly ? undefined : rc.NO_LIMIT, held: core.marketsOf(core.parsePortfolio(this.data(o.pfl))), reduceOnly });
  }
  /** an opening order as the client sends it */
  open(u: User, o: Owner, buys: boolean, qty: bigint): Sent { return this.send([this.checkIx(u), this.orderIx(u, o, buys, qty)], [o.kp]); }
  /** close everything, with no check of the feed */
  close(u: User, o: Owner): Sent { const g = this.legs(o.pfl)[this.leg(o.pfl, this.mkt(u))], long = core.parsePortfolio(this.data(o.pfl)).legs.find((x) => x.market.equals(this.mkt(u)))!.sideName === "long"; void g; return this.send(this.orderIx(u, o, !long, rc.U64_MAX, true), [o.kp]); }
  /** `slots` pass; every `every` slots the pushers post `price` and somebody cranks */
  run(u: User, slots: number, price: (i: number) => (bigint | null)[], every = 5) { const marks: bigint[] = []; for (let i = every; i <= slots; i += every) { this.wait(every); this.posts(u.feed, price(i)); this.crankUser(u); marks.push(this.mark(u)); } return marks; }
}
