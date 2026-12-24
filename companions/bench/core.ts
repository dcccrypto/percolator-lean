/**
 * The Core and PropAmm actions of a user and a keeper, each in several states. All on the certified files, in LiteSVM
 * (e2e/rw/world.ts, live feature set). The transactions are the bundles the SDK's LeanClient builds (lean/src/client.ts):
 *   open / close = [refresh taker if it holds legs] + [refresh maker if it holds legs] + TradeWithMatcher
 *   withdraw     = [refresh if legs] + WithdrawCollateral;   takeover = refresh loser + refresh taker + Takeover
 */
import fs from "node:fs";
import { Keypair, PublicKey } from "@solana/web3.js";
import { World, U, PRICE, type Mkt, type User } from "../e2e/rw/world.js";
import * as core from "../core2/index.js";
import { measure } from "./kit.js";

export interface Maker { user: User; ctx: Keypair; prop: PublicKey }

export function addPropAmm(w: World, file: string): PublicKey {
  const id = Keypair.generate().publicKey;
  w.svm.addProgram(id.toBase58() as never, fs.readFileSync(file));
  return id;
}

/** one market, measured: the transaction that makes it and the first price */
export function newMarket(w: World, state: string, o: Partial<core.MarketTerms> = {}, price = PRICE): Mkt {
  const k = Keypair.generate();
  measure(w, "create market", state, core.createMarketIxs(w.core, { dex: w.dex, payer: w.payer.publicKey, market: k.publicKey, mint: w.mint, oracleAuth: w.admin.publicKey, terms: w.terms(o), lamports: w.rent(core.MARKET_SIZE) }), [k]);
  const m = { key: k.publicKey, id: core.parseMarket(w.data(k.publicKey)).marketId }; w.markets.push(m);
  w.wait(1n);
  post(w, m, price, "first price");
  return m;
}

/** one oracle post by the market's price authority (Core's UpdateOracle), `bps` away from the mark; 0 = the same price */
export function post(w: World, m: Mkt, price: bigint | null, state: string, side: 0 | 1 = 0, funding = 0n) {
  const p = price ?? w.M(m).markPrice;
  return measure(w, "price post (UpdateOracle)", state, [core.updateOracle(w.core, { market: m.key, oracle: w.admin.publicKey, price: p, side, funding })], [w.admin], w.admin);
}
/** every market moves by `bps` (up if positive) in one slot, as one price post each */
export function shake(w: World, ms: Mkt[], bps: bigint, state: string) {
  w.wait(2n);
  for (const m of ms) { const x = w.M(m); post(w, m, x.markPrice + (x.markPrice * bps) / 10_000n, state); }
}

export function createPortfolioTx(w: World, kp: Keypair, pfl: Keypair) {
  return core.createPortfolioIxs(w.core, { dex: w.dex, portfolio: pfl.publicKey, owner: kp.publicKey, payer: kp.publicKey, lamports: w.rent(core.PORTFOLIO_SIZE) });
}

/** a wallet with money, a trading account (own transaction) and a deposit (own transaction); both measured */
export function trader(w: World, money: bigint, state: string): User {
  const kp = Keypair.generate(); w.sol(kp.publicKey);
  const tok = w.tokenAccount(kp.publicKey, money * 2n), pfl = Keypair.generate();
  measure(w, "create trading account", state, createPortfolioTx(w, kp, pfl), [pfl, kp], kp);
  w.portfolios.push(pfl.publicKey);
  measure(w, "deposit", `${state}; no positions`, [w.depositIx(pfl.publicKey, kp, tok, money)], [kp], kp);
  return { kp, key: kp.publicKey, tok, pfl: pfl.publicKey };
}

export function maker(w: World, prop: PublicKey, ms: Mkt[], money: bigint): Maker {
  const user = w.user(money), ctx = Keypair.generate();
  measure(w, "set up maker (PropAmm init + matcher)", `${ms.length} markets`, [
    core.createPropAmmAccount(prop, { payer: user.key, ctx: ctx.publicKey, lamports: w.rent(core.PROPAMM_CTX_SIZE) }),
    core.propAmmInit(prop, { ctx: ctx.publicKey, owner: user.key, marketIds: ms.map((m) => m.id).slice(0, 8), halfSpreadBps: 10n, impactBps: 1n, maxFillQty: 1_000n * U }),
    core.setPortfolioMatcher(w.core, { portfolio: user.pfl, owner: user.key, matcherCtx: ctx.publicKey }),
  ], [ctx, user.kp], user.kp);
  return { user, ctx, prop };
}

const legs = (w: World, u: User) => w.P(u.pfl).legs.filter((l) => l.side !== 0).length;
const refreshIfLegs = (w: World, u: User) => (w.P(u.pfl).legs.length ? [w.refreshIx(u.pfl)] : []);

/** TradeWithMatcher bundle of the SDK: taker and maker are refreshed first if they hold legs */
export function tradeIxs(w: World, mk: Maker, who: User, m: Mkt, buy: boolean, qty: bigint, onlyReduce = false) {
  const mark = w.M(m).markPrice, limit = buy ? mark + mark / 100n : mark - mark / 100n;
  const passed = core.passedMarkets([w.P(who.pfl), w.P(mk.user.pfl)], [{ market: m.key, marketId: m.id }]);
  const orders = passed.map((k) => (k.market.equals(m.key) ? { market: k.market, qty, buy, limit, onlyReduce } : { market: k.market, qty: 0n }));
  return [...refreshIfLegs(w, who), ...refreshIfLegs(w, mk.user), core.tradeWithMatcher(w.core, { dex: w.dex, takerPortfolio: who.pfl, taker: who.key, makerPortfolio: mk.user.pfl, matcherProgram: mk.prop, matcherCtx: mk.ctx.publicKey, orders })];
}
export const open = (w: World, mk: Maker, who: User, m: Mkt, buy: boolean, qty: bigint, state: string, action = "open position") =>
  measure(w, action, state, tradeIxs(w, mk, who, m, buy, qty), [who.kp], who.kp);

export const close = (w: World, mk: Maker, who: User, m: Mkt, qty: bigint | null, state: string) => {
  const leg = w.leg(who.pfl, m)!, long = leg.sideName === "long", all = qty === null;
  const q = all ? leg.rawBasis : qty!;
  return measure(w, all ? "close position" : "partial close", state, tradeIxs(w, mk, who, m, !long, q, true), [who.kp], who.kp);
};

export function withdrawIxs(w: World, u: User, amount: bigint) {
  const p = w.P(u.pfl);
  return [...(p.legs.length ? [w.refreshIx(u.pfl)] : []), core.withdrawCollateral(w.core, { ...w.V(), portfolio: u.pfl, owner: u.key, destToken: u.tok, amount, markets: core.openMarketsOf(p).map((x) => x.market) })];
}

/** every state of the main user path: 8 markets, one maker, accounts with 0, 1, 2, 4 and 8 legs */
export function userPath(w: World, prop: PublicKey) {
  const ms: Mkt[] = [];
  for (let i = 0; i < 8; i++) ms.push(newMarket(w, `${i} markets already on the dex`));
  const mk = maker(w, prop, ms, 50_000_000n * U);
  // A opens a position in each of the 8 markets, one after the other: the account holds 0, 1, ... 7 legs when it opens the next
  const A = trader(w, 1_000_000n * U, "A");
  ms.forEach((m, i) => open(w, mk, A, m, true, 10n * U, `taker holds ${i} legs, maker ${i}`));
  // a new account opens in market 0 while the maker holds 8 legs
  const B = trader(w, 100_000n * U, "B");
  open(w, mk, B, ms[0], false, 10n * U, "taker holds 0 legs, maker 8");
  // accounts with 1, 2 and 4 legs, and then every price moves
  const D: Record<number, User> = {};
  for (const n of [1, 2, 4]) { D[n] = trader(w, 100_000n * U, `D${n}`); ms.slice(0, n).forEach((m, i) => open(w, mk, D[n], m, i % 2 === 0, 10n * U,`taker holds ${i} legs, maker 8`)); }
  for (const bps of [20n, -15n, 25n]) shake(w, ms, bps, `all 8 markets move ${bps} bps`);
  // refresh: n markets
  for (const [n, u] of [[1, D[1]], [2, D[2]], [4, D[4]], [8, A]] as [number, User][]) {
    shake(w, ms, 5n, `before refresh ${n}`);
    measure(w, `refresh, ${n} market${n > 1 ? "s" : ""}`, `${n} legs`, [w.refreshIx(u.pfl)], [], u.kp === A.kp ? A.kp : u.kp);
  }
  // deposit and withdraw with legs
  for (const [n, u] of [[1, D[1]], [2, D[2]], [4, D[4]], [8, A]] as [number, User][]) {
    measure(w, "deposit", `${n} legs held`, [w.depositIx(u.pfl, u.kp, u.tok, 100n * U)], [u.kp], u.kp);
    shake(w, ms, 3n, `before withdraw ${n}`);
    measure(w, "withdraw", `${n} legs held`, withdrawIxs(w, u, 50n * U), [u.kp], u.kp);
  }
  // an account without legs withdraws
  const E = trader(w, 1_000n * U, "E"); measure(w, "withdraw", "no legs", withdrawIxs(w, E, 500n * U), [E.kp], E.kp);
  // one transaction for what the app sends in two: create the account and deposit
  { const kp = Keypair.generate(), pfl = Keypair.generate(); w.sol(kp.publicKey); const tok = w.tokenAccount(kp.publicKey, 1_000n * U);
    measure(w, "create account + deposit (one tx)", "new wallet", [...createPortfolioTx(w, kp, pfl), w.depositIx(pfl.publicKey, kp, tok, 1_000n * U)], [pfl, kp], kp); w.portfolios.push(pfl.publicKey); }
  // partial close, then close, with 1, 4 and 8 legs
  for (const [n, u] of [[1, D[1]], [4, D[4]], [8, A]] as [number, User][]) {
    shake(w, ms, 4n, `before close ${n}`);
    close(w, mk, u, ms[0], 4n * U,`partial: ${n} legs held`);
    shake(w, ms, -4n, `before close ${n}`);
    close(w, mk, u, ms[0], null, `${n} legs held`);
  }
  // experiment: the maker is refreshed once by somebody (a keeper), and the taker's open then carries no refresh of the maker
  { const F = trader(w, 100_000n * U, "F");
    shake(w, ms, 6n, "before the open without a maker refresh");
    measure(w, "experiment: keeper refreshes the maker (8 legs)", "after a price move", [w.refreshIx(mk.user.pfl)], [], w.admin, true);
    const mark = w.M(ms[0]).markPrice, passed = core.passedMarkets([w.P(F.pfl), w.P(mk.user.pfl)], [{ market: ms[0].key, marketId: ms[0].id }]);
    measure(w, "experiment: open position, maker refreshed earlier in the slot", "taker 0 legs, maker 8; no maker refresh in the transaction",
      [core.tradeWithMatcher(w.core, { dex: w.dex, takerPortfolio: F.pfl, taker: F.key, makerPortfolio: mk.user.pfl, matcherProgram: mk.prop, matcherCtx: mk.ctx.publicKey,
        orders: passed.map((k) => (k.market.equals(ms[0].key) ? { market: k.market, qty: 10n * U, buy: true, limit: mark + mark / 100n } : { market: k.market, qty: 0n })) })], [F.kp], F.kp); }
  return { ms, mk, A, B, D };
}

const down = (w: World, ms: Mkt[], bps: bigint) => { w.wait(2n); for (const m of ms) { const x = w.M(m); w.tick(m, x.markPrice - (x.markPrice * bps) / 10_000n); } };

/** a keeper takes over a position below maintenance, and closes a broke account; k markets in the accounts */
export function distress(w: World, prop: PublicKey, k: number) {
  const ms = Array.from({ length: k }, () => w.market());
  const mk = maker(w, prop, ms, 10_000_000n * U);
  const mkUser = (cap: bigint) => { const u = w.user(cap); return u; };
  const Lt = mkUser(56n * BigInt(k) * U), Lb = mkUser(53n * BigInt(k) * U), T = mkUser(1_000_000n * U);
  for (const [who, tag] of [[Lt, "takeover target"], [Lb, "broke account"]] as [User, string][])
    for (const m of ms) measure(w, "open position", `${tag}, ${k} markets (setup)`, tradeIxs(w, mk, who, m, true, 10n * U), [who.kp], who.kp, false);
  let took = false, closed = false;
  for (let i = 0; i < 400 && !(took && closed); i++) {
    down(w, ms, 15n);
    const taker = (): import("@solana/web3.js").TransactionInstruction[] => {
      const l = w.P(Lt.pfl), t = w.P(T.pfl);
      return [w.refreshIx(Lt.pfl), ...(t.legs.length ? [w.refreshIx(T.pfl)] : []), core.takeover(w.core, { dex: w.dex, loserPortfolio: Lt.pfl, takerPortfolio: T.pfl, taker: T.key, markets: core.passedMarkets([l, t]).map((x) => x.market), market: ms[0].key, contracts: 10n * U })];
    };
    if (!took && w.P(Lt.pfl).legs.length) { const d = w.dry(taker(), [T.kp], T.kp); if (d.ok) { measure(w, "take over", `${k} market${k > 1 ? "s" : ""} in the loser's account`, taker(), [T.kp], T.kp); took = true; } }
    if (!closed && w.P(Lb.pfl).legs.length) { const lq = () => [core.liquidatePortfolio(w.core, { dex: w.dex, portfolio: Lb.pfl, markets: core.marketsOf(w.P(Lb.pfl)).map((x) => x.market) })]; const d = w.dry(lq(), [], T.kp); if (d.ok) { measure(w, "close broken account (Liquidate)", `${k} market${k > 1 ? "s" : ""} in the account`, lq(), [], T.kp); closed = true; } }
  }
  if (!took || !closed) throw new Error(`distress k=${k}: takeover ${took}, liquidate ${closed}`);
}

/** pots, fees, wind-down, clearing, resolving, claiming, closing: the end of a market */
export function endOfMarket(w: World, prop: PublicKey) {
  const m = w.market({ maxStaleness: 200n }), mk = maker(w, prop, [m], 10_000_000n * U);
  const a = w.user(100_000n * U), b = w.user(100_000n * U);
  for (const u of [a, b]) measure(w, "open position", "setup", tradeIxs(w, mk, u, m, u === a, 10n * U), [u.kp], u.kp, false);
  const src = w.tokenAccount(w.admin.publicKey, 30_000n * U), V = w.V();
  measure(w, "deposit insurance", "first deposit", [core.depositInsurance(w.core, { ...V, market: m.key, depositor: w.admin.publicKey, sourceToken: src, amount: 10_000n * U })], [w.admin], w.admin);
  measure(w, "deposit buffer", "first deposit", [core.depositBuffer(w.core, { ...V, market: m.key, depositor: w.admin.publicKey, sourceToken: src, amount: 1_000n * U })], [w.admin], w.admin);
  const pay = w.tokenAccount(w.admin.publicKey);
  measure(w, "claim trading fees (ClaimReward)", `${w.M(m).rewardAccrued} accrued`, [core.claimReward(w.core, { ...V, market: m.key, auth: w.admin.publicKey, destToken: pay })], [w.admin], w.admin);
  w.wait(201n);
  measure(w, "start wind-down", "price stale", [core.startWindDown(w.core, { market: m.key })], [], w.admin);
  const all = [a, b, mk.user];
  for (const u of all) {
    for (const leg of w.P(u.pfl).legs) if (leg.side !== 0) measure(w, "clear dead leg", "after wind-down", [core.clearDeadLeg(w.core, { market: m.key, portfolio: u.pfl })], [], w.admin);
    if (w.P(u.pfl).legs.length) measure(w, "refresh, 1 market", "after clearing", [w.refreshIx(u.pfl)], [], w.admin);
  }
  measure(w, "resolve market", "all legs cleared", [core.resolveMarket(w.core, { market: m.key })], [], w.admin);
  for (const u of all) for (const leg of w.P(u.pfl).legs) measure(w, "claim resolved gain", "one leg", [core.claimResolved(w.core, { market: m.key, portfolio: u.pfl, place: leg.index })], [], w.admin);
  for (const u of all) {
    const cap = w.P(u.pfl).capital, tok = w.tokenAccount(u.key);
    if (cap > 0n) measure(w, "withdraw", "after resolve, no legs", [core.withdrawCollateral(w.core, { ...V, portfolio: u.pfl, owner: u.key, destToken: tok, amount: cap, markets: [] })], [u.kp], u.kp);
    measure(w, "close trading account", "empty", [core.closeAccount(w.core, { portfolio: u.pfl, owner: u.key })], [u.kp], u.kp);
  }
  const x = () => w.M(m);
  if (x().rewardAccrued) measure(w, "claim trading fees (ClaimReward)", "last claim", [core.claimReward(w.core, { ...V, market: m.key, auth: w.admin.publicKey, destToken: pay })], [w.admin], w.admin);
  measure(w, "withdraw insurance", "all", [core.withdrawInsurance(w.core, { ...V, market: m.key, auth: w.admin.publicKey, destToken: pay, amount: x().insurance })], [w.admin], w.admin);
  measure(w, "withdraw buffer", "all", [core.withdrawBuffer(w.core, { ...V, market: m.key, auth: w.admin.publicKey, destToken: pay, amount: x().buffer })], [w.admin], w.admin);
  measure(w, "close market", "empty", [core.closeMarket(w.core, { market: m.key, rentTo: w.admin.publicKey })], [w.admin], w.admin);
}
