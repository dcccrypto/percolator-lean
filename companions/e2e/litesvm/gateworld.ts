/** The LauncherWorld with the RiskController: markets on Pyth feeds with a pool, for opengate.ts and opengate-fuzz.ts. Launch terms of e2e/rw/launch-stack.ts. */
import { Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import { OURS_DIR, PORTFOLIO_SIZE, U, packFunding, type Owner, type Sent } from "./world.js";
import type { Source } from "./relayworld.js";
import * as LC from "../../client/launcher.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

export const PYTH_TERMS: Partial<LC.LaunchParams> = { maxMoveBps: 6n, tradeFeeBps: 10n, fundingCfg: packFunding({ base: 100n, max: 5n }) };
export type GPool = { l: Launch; rcfg: PublicKey; rcPda: PublicKey; lp: PublicKey; id: bigint; src: Source };
export const MAX = (1n << 64n) - 1n;

export class GateWorld extends LauncherWorld {
  rc = Keypair.generate().publicKey; private tag = 0x20;
  constructor() { super(); this.program(this.rc, OURS_DIR, "risk_controller.so"); }
  rent(n: number) { return Number(this.svm.minimumBalanceForRentExemption(BigInt(n))); }
  dials(auth: PublicKey, o: Partial<rc.Dials> = {}): rc.Dials {
    return { lambdaBps: 10_000n, kinkBps: 5000n, utilMaxBps: 100n, spreadBps: 20n, lLaunch: 300n, thr: [5000n * U, 20_000n * U, 100_000n * U], lev: [500n, 700n, 1000n], epochSlots: 100n, minAgeSlots: 0n, reportTtl: 216_000n, nFloorAtoms: 200n * U,
      venueMode: 0, attMaxTier: 1, riskAuth: auth, lpAuth: auth, riskKey: auth, ...o };
  }
  /** launch, relay, first price, the creator's pool with `money` in it, price `p` */
  pool_(money = 20_000n * U, terms: Partial<LC.LaunchParams> = {}, dials: Partial<rc.Dials> = {}, p = 100n * U, relay: any = { ewmaAlphaBps: 5000n }): GPool {
    const src = this.feed(this.tag++, p), l = this.launch(src, 1, { ...PYTH_TERMS, ...terms }, relay), C = l.creator, m = l.market.publicKey; this.wait(1); this.must(this.priceIxs(l)); this.wait(1); this.price(l, p); this.must(this.activateIx(l));
    const rcfg = rc.deriveRiskCfg(this.rc, m, C.publicKey)[0], [rcPda, bump] = rc.deriveRcPda(this.rc, rcfg), lp = Keypair.generate();
    this.must([...rc.prepareCfgIxs(this.rc, { market: m, creator: C.publicKey, payer: C.publicKey, lamports: this.rent(rc.RC_CFG_SIZE) }), core.createProgramAccount({ payer: C.publicKey, account: lp.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      rc.initRisk(this.rc, { cfg: rcfg, payer: C.publicKey, percolator: this.core, dex: this.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: this.dials(C.publicKey, dials), launcherRecord: l.record.publicKey })], [C, lp]);
    this.portfolios.push(lp.publicKey); if (money) this.must(this.payIx(6, lp.publicKey, C.publicKey, this.token(C.publicKey, money), money), [C]);
    return { l, rcfg, rcPda, lp: lp.publicKey, id: core.parseMarket(this.data(m)).marketId, src };
  }
  mkt(p: GPool) { return p.l.market.publicKey; }
  mark(p: GPool) { return this.of(this.mkt(p), "markPrice"); }
  keys(p: GPool) { return { program: this.rc, cfg: p.rcfg, percolator: this.core, dex: this.dex, market: this.mkt(p), lpPortfolio: p.lp, rcPda: p.rcPda }; }
  proof(p: GPool) { return { relayCfg: p.l.oracleCfg.publicKey, feed: p.src.key }; }
  held(k: PublicKey) { return core.marketsOf(core.parsePortfolio(this.data(k))); }
  crankIx_(p: GPool) { return this.priceIxs(p.l); }
  crank(p: GPool): Sent { return this.send(this.priceIxs(p.l)); }
  checkIx(p: GPool, o: { relayCfg?: PublicKey; feed?: PublicKey } = {}) { return rc.feedCheck(this.rc, { cfg: p.rcfg, market: this.mkt(p), ...this.proof(p), ...o }); }
  orderIx(p: GPool, o: Owner, buys: boolean, qty: bigint, reduceOnly = false): TransactionInstruction {
    return rc.trade(this.rc, { cfg: p.rcfg, percolator: this.core, dex: this.dex, market: this.mkt(p), marketId: p.id, lpPortfolio: p.lp, rcPda: p.rcPda, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, takerBuys: buys, qty, limitPx: reduceOnly ? undefined : rc.NO_LIMIT, held: this.held(o.pfl), reduceOnly });
  }
  /** as the client sends it */
  open(p: GPool, o: Owner, buys: boolean, qty: bigint): Sent { return this.send([this.checkIx(p), this.orderIx(p, o, buys, qty)], [o.kp]); }
  /** as somebody sends it who wants in: without the check, and if that does not land, with it */
  sneak(p: GPool, o: Owner, buys: boolean, qty: bigint, reduceOnly = false): Sent { const s = this.send(this.orderIx(p, o, buys, qty, reduceOnly), [o.kp]); return s.ok ? s : this.send([this.checkIx(p), this.orderIx(p, o, buys, qty, reduceOnly)], [o.kp]); }
  /** everything, reduce-only, with no accounts of the price source */
  close(p: GPool, o: Owner): Sent { const l = core.parsePortfolio(this.data(o.pfl)).legs.find((x) => x.market.equals(this.mkt(p)) && x.side !== 0); if (!l) throw new Error("nothing to close"); return this.send(this.orderIx(p, o, l.sideName !== "long", MAX, true), [o.kp]); }
  size(p: GPool, o: { pfl: PublicKey }) { const l = core.parsePortfolio(this.data(o.pfl)).legs.find((x) => x.market.equals(this.mkt(p)) && x.side !== 0); return l ? (l.sideName === "long" ? l.rawBasis : -l.rawBasis) : 0n; }
  /** settled money of a portfolio */
  money(pfl: PublicKey) { const m = this.held(pfl); if (m.length) this.must(core.refreshPortfolio(this.core, { dex: this.dex, portfolio: pfl, markets: m.map((x) => x.market) })); const x = core.parsePortfolio(this.data(pfl)); return x.capital + x.totalLockedMm; }
  /** everybody is settled, the losers' payments reach the winners (a gain is paid from what the losers have paid in, so three rounds) */
  settle() { for (let i = 0; i < 3; i++) for (const k of this.portfolios) this.money(k); }
  /** the publisher posts `px` and somebody cranks */
  tick(p: GPool, px: bigint, slots = 2) { this.wait(slots); this.post(p.src, px); return this.crank(p); }
}
