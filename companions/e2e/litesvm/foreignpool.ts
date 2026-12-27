/**
 * The buffer pool of a market must belong to that market: same dex, same Core program, same coin, same market number. The address of a pool
 * says only the market's key and the waits, and a market key can be used again: on another dex with a worthless coin first, then on ours.
 * Every step after the world is made is a transaction that anybody can send.
 */
import { Keypair, PublicKey, SystemProgram } from "@solana/web3.js";
import { DEX_SIZE, MARKET_SIZE, TOKEN, U, WINDDOWN, check, finish, r, w } from "./world.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import * as LC from "../../client/launcher.js";
import * as C from "../../core2/index.js";

const E = LC.LERR, P = 100_000_000n, usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(2)}`;
type Dex = { dex: PublicKey; vault: PublicKey; mint: PublicKey };

/** Runs `f` with another dex of the same Core in the place of ours. */
function on<T>(W: LauncherWorld, d: Dex, f: () => T): T {
  const { dex, vault, mint, markets, portfolios } = W;
  W.dex = d.dex; W.vault = d.vault; W.mint = d.mint; W.markets = []; W.portfolios = [];
  try { return f(); } finally { W.dex = dex; W.vault = vault; W.mint = mint; W.markets = markets; W.portfolios = portfolios; }
}
/** another dex, with a coin of the attacker or with ours */
function otherDex(W: LauncherWorld, sameCoin: boolean): Dex {
  let mint = W.mint;
  if (!sameCoin) { mint = Keypair.generate().publicKey; const b = W.data(W.mint); W.stranger.publicKey.toBuffer().copy(b, 4); W.set(mint, b, TOKEN); }
  const k = W.fresh(W.core, DEX_SIZE), vault = PublicKey.findProgramAddressSync([Buffer.from("dvlt"), k.publicKey.toBuffer()], W.core)[0];
  W.must(W.ix([0, 0], [w(k.publicKey, true), w(W.payer.publicKey, true), r(mint), w(vault), r(TOKEN), r(SystemProgram.programId)]), [k]);
  return { dex: k.publicKey, vault, mint };
}
const nextId = (W: LauncherWorld, dex: PublicKey) => C.parseDex(W.data(dex)).nextMarketId;

/** The market key of `l` on the dex in use: a market, its pool with 25,000 shares, a bankruptcy that empties the buffer, and the market is gone. */
function poison(W: LauncherWorld, l: Launch) {
  const oracle = W.stranger, M = l.market.publicKey; W.lamports(oracle.publicKey, 1_000_000_000);
  W.market(oracle.publicKey, { im: 2000n, mm: 1500n, liqFee: 0n, maxMove: 250n, buffer: l.pool }, l.market); W.must(W.poolIx(l)); W.stake(l, 25_000n);
  const px = (price: bigint) => W.must(C.updateOracle(W.core, { market: M, oracle: oracle.publicKey, price }), [oracle]);
  W.wait(1); px(10n * U); const long = W.owner(2_500_000n), short = W.owner(2_500_000n); W.trade(M, long, short, U);
  for (let i = 0; i < 16; i++) { W.wait(2); const m = W.of(M, "markPrice"); px(m + (m * 240n) / 10_000n); }
  W.must(C.liquidatePortfolio(W.core, { dex: W.dex, portfolio: short.pfl, markets: [M] }));
  if (W.of(M, "status") !== BigInt(WINDDOWN) || W.of(M, "buffer") !== 0n) throw new Error(`the buffer still holds ${W.of(M, "buffer")}`);
  W.refresh(long); W.must(W.clearIx(M, long.pfl)); W.must(W.resolveIx(M)); W.must(W.claimIx(M, long.pfl)); W.must(W.closeMarketIx(M, W.admin.publicKey));
  if (W.get(M)) throw new Error("the market is still there");
}
/** Launches on our dex; with a key that was used before the pool address already has a pool. */
function launchOn(W: LauncherWorld, l: Launch) {
  W.must([...W.accountIxs(l), W.launchIx(l)], W.signers(l)); W.markets.push(l.market.publicKey);
  W.set(l.oracleCfg.publicKey, Buffer.alloc(352), W.relay); W.must(W.oracleIx(l), [l.oracleCfg]); W.wait(1); W.price(l, P);
}
/** a trade of $1,000 with a fee of 1 %, paid out: what the protocol, the creator and the buffer got */
function feesPaid(W: LauncherWorld, l: Launch) {
  const M = l.market.publicKey, t = W.payees(l), a = W.owner(10_000n * U), b = W.owner(10_000n * U), had = W.of(M, "buffer"); W.trade(M, a, b, 10n * U);
  const fee = W.of(M, "rewardAccrued"); W.must(W.distributeIx(l, t));
  return { fee, protocol: W.balance(t.protocol), creator: W.balance(t.creator), buffer: W.of(M, "buffer") - had, a, b };
}
/** what the client says about the pool of `l`, as it is or with other data or another owner */
const own = (W: LauncherWorld, l: Launch, data = W.data(l.pool), owner = W.get(l.pool)!.owner) => LC.isOurBufferPool(LC.parseLauncherCfg(W.data(W.lcfg.publicKey)), { key: l.market.publicKey, data: W.data(l.market.publicKey) }, { owner, data });
const shown = (x: { fee: bigint; protocol: bigint; creator: bigint; buffer: bigint }) => `fee ${usd(x.fee)}: protocol ${usd(x.protocol)}, creator ${usd(x.creator)}, buffer ${usd(x.buffer)}`;

for (const kind of ["other-dex-other-coin", "other-dex-same-coin", "same-dex-older-market"] as const) {
  const W = new LauncherWorld(), A = W.feed(1), l = W.plan(A, 1), twin = W.plan(A, 1), M = l.market.publicKey;
  if (kind === "same-dex-older-market") poison(W, l);
  else {
    const d = otherDex(W, kind === "other-dex-same-coin"), n = nextId(W, W.dex);
    on(W, d, () => { while (nextId(W, d.dex) < n) W.market(W.stranger.publicKey); poison(W, l); });
  }
  W.portfolios = []; W.markets = []; launchOn(W, l);
  const pool = C.parseInsPool(W.data(l.pool));
  console.log(`${kind}: the pool is of market number ${pool.marketId} and has ${pool.totalShares} shares; our market is number ${W.of(M, "marketId")}`);
  // Activate: no label for a market with somebody else's pool
  W.refused(`FP1.${kind}-is-not-verified`, W.activateIx(l), [], E.badBufferAuth); check(`FP1.${kind}-not-listed`, !W.ours(l).ours, `verified ${W.rec(l).verified}`);
  check(`FP6.${kind}-the-client-says-it-is-not-ours`, !own(W, l));
  // Distribute: no part of the fees goes where nobody can take it out
  const got = feesPaid(W, l); check(`FP2.${kind}-gets-no-fees`, got.buffer === 0n, shown(got));
  // why it would be lost: nobody can get in
  const s = W.staker(l, 1_000n * U), put = W.send([s.new_, s.put()], [s.receipt, s.k]); check(`FP3.${kind}-nobody-can-fill-the-buffer`, !put.ok, `deposit refused with ${put.code}`);
  // the control: the same launch with a key that was never used
  launchOn(W, twin); W.must(W.poolIx(twin)); W.must(W.activateIx(twin)); W.stake(twin, 1_000n * U); const ok = feesPaid(W, twin);
  check(`FP4.${kind}-control`, W.rec(twin).verified === 2 && W.ours(twin).ours && ok.buffer === (ok.fee * 2000n) / 10_000n, shown(ok));
  // the client compares every field that the program compares: magic, kind, Core, dex, market, coin, number, and the owner and the size of the account
  const at = [0, 5, 24, 56, 88, 120, 160].filter((o) => { const b = Buffer.from(W.data(twin.pool)); b[o] ^= 1; return own(W, twin, b); }), d = W.data(twin.pool);
  check(`FP6.${kind}-the-client-knows-our-own`, own(W, twin) && at.length === 0 && !own(W, twin, d, W.core) && !own(W, twin, Buffer.concat([d, Buffer.alloc(8)])), `fields not compared: ${at.length}`);
  // the end of the market: what went into the buffer stays there, and with it the market and its rent
  W.wait(601); W.must(W.windDownIx(M)); W.trade(M, got.b, got.a, 10n * U, 0n, true); W.must(W.resolveIx(M)); if (W.of(M, "rewardAccrued") > 0n) W.must(W.distributeIx(l, W.payees(l)));
  const left = W.of(M, "buffer"), end = W.send(W.closeMarketIx(M, l.creator.publicKey)); check(`FP5.${kind}-the-market-closes`, end.ok, `${usd(left)} in the buffer of the resolved market, close ${end.code ?? "landed"}`);
}
finish("foreignpool");
