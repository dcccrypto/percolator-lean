/**
 * Trades, a takeover and a bad debt on a LOCAL stack that the deploy scripts (rewrite/deploy) made, and hand-made breakage for the monitor to find.
 * Local only: env.ts refuses any RPC url that is not loopback in "local" mode.
 * It imports the deploy scripts, so run.sh copies it into a COPY of rewrite/deploy/src and runs it there:
 *   STACK_KEYS=.. STACK_OUT=.. RPC_PORT=.. tsx <copy>/src/scenario.ts local <command> --core=DIR --addons=DIR
 * commands: trade | move <bps down from start> | takeover | liquidate | keep | markets <total> | work
 *           vault <delta> | elfbyte <program> | halt <BTC|SOL|ETH> <0|1>
 */
import path from "node:path";
import { PublicKey, SystemProgram } from "@solana/web3.js";
import { parseEnv, say, readJson, writeJson } from "./lib/env.ts";
import { Chain } from "./lib/chain.ts";
import { Keys } from "./lib/keys.ts";
import { makeStack, stackOptions, marketHandle, singletons } from "./lib/stack.ts";
import * as S from "./lib/setup.ts";
import { launchMarkets, funderOf } from "./stack2.ts";
import { ELF_DEFAULTS } from "./lib/defaults.ts";
import { MARKETS, U, LOCAL_PRICE } from "./lib/params.ts";
import * as P from "./lib/pyth.ts";
import * as T from "./lib/token.ts";
import * as IX from "../vendor/core2/ix.ts";
import * as MK from "../vendor/core2/markets.ts";
import * as H from "../vendor/core2/health.ts";
import * as F from "../vendor/companions/feedrelay.ts";

const env = parseEnv();
if (env.net !== "local") throw new Error("local only");
const [cmd = "keep", arg1, arg2] = process.argv.slice(2).filter((a) => a !== "local" && !a.startsWith("--"));
const funder = funderOf(env), chain = await Chain.open(env, funder);
const st = makeStack(env, chain, stackOptions(env, ELF_DEFAULTS));
const core = st.id("percolator"), keys = new Keys(path.join(env.keys, "scn"));
const saved = path.join(env.out, "scenario.json");
const world = readJson(saved, { bps: 0 }) as { bps: number; extra?: number };
const priceAt = () => { for (const f of ["BTC", "SOL", "ETH"]) P.localPrices[f] = f === "ETH" ? (LOCAL_PRICE.ETH * BigInt(10_000 - world.bps)) / 10_000n : LOCAL_PRICE[f]; };
priceAt();

const mains = launchMarkets(st, funder.publicKey);
const eth = mains.find((h: any) => h.name === "ETH")!;
const extraHandle = (i: number) => marketHandle(st, `X${i}`, ["BTC", "SOL", "ETH"][i % 3], funder.publicKey, (w) => keys.get(w));
const allMarkets = () => [...mains, ...Array.from({ length: world.extra ?? 0 }, (_, i) => extraHandle(i))];
const readPf = (k: any) => S.readPortfolio(st, k);
const readM = (k: any) => S.readMarket(st, k);
const marketsMap = async (list: any[]) => new Map(await Promise.all(list.map(async (k) => [k.toBase58(), await readM(k)] as const)));

async function keep() {
  for (const f of ["BTC", "SOL", "ETH"]) await P.mockFeed(chain, f);
  for (const h of allMarkets()) await S.keepPriced(st, h, funder, true);
  for (const f of ["BTC", "SOL", "ETH"]) await P.mockFeed(chain, f);
}

async function newTrader(name: string, deposit: bigint) {
  const w = keys.get(`${name}-wallet`), pf = keys.get(`${name}-pf`), mint = (await S.readDex(st)).quoteMint, tok = T.ataOf(mint, w.publicKey);
  if (await chain.account(pf.publicKey)) return { w, pf };
  await chain.send(`${name}: wallet, test USDC, portfolio, deposit`, [
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: w.publicKey, lamports: 100_000_000 }),
    T.createAtaIx(funder.publicKey, mint, w.publicKey), ...T.payUsdcIxs(mint, funder.publicKey, true, tok, deposit),
    ...(await S.createPortfolioIxs(st, funder.publicKey, w.publicKey, pf.publicKey)),
    IX.depositCollateral(core, { dex: st.dex.publicKey, mint, vault: st.vault, portfolio: pf.publicKey, depositor: w.publicKey, sourceToken: tok, amount: deposit }),
  ], [w, pf], { payer: funder });
  return { w, pf };
}

async function openLong(t: { w: any; pf: any }, usd: bigint) {
  await keep();
  const maker = singletons.maker(st).publicKey, ctx = singletons.makerCtx(st).publicKey, M = eth.market.publicKey;
  const m = await readM(M), qty = ((usd * U * U) / m.markPrice / 1000n) * 1000n;
  const t0 = await readPf(t.pf.publicKey), l0 = await readPf(maker);
  const refresh = l0.legs.length ? [IX.refreshPortfolio(core, { dex: st.dex.publicKey, portfolio: maker, markets: MK.marketsOf(l0).map((x: any) => x.market) })] : [];
  const orders = MK.passedMarkets([t0, l0], [{ market: M, marketId: m.marketId }]).map((k: any) => (k.market.equals(M) ? { market: k.market, qty, buy: true, limit: m.markPrice + m.markPrice / 50n } : { market: k.market, qty: 0n }));
  await chain.send(`long ${usd} USDC of ETH`, [...refresh, IX.tradeWithMatcher(core, {
    dex: st.dex.publicKey, takerPortfolio: t.pf.publicKey, taker: t.w.publicKey, makerPortfolio: maker, matcherProgram: st.id("propamm"), matcherCtx: ctx, orders,
  })], [t.w], { payer: funder });
}

async function report() {
  const names = ["t1", "t2", "t3", "k"];
  const slot = (await chain.clock()).slot;
  for (const n of names) {
    if (!(await chain.account(keys.get(`${n}-pf`).publicKey))) continue;
    const p = await readPf(keys.get(`${n}-pf`).publicKey);
    let state = "no position";
    if (p.legs.length) { const h = H.portfolioHealth(p, await marketsMap(p.legs.map((l: any) => l.market)), slot); state = `${h.state}, equity ${h.equity}, mm ${h.maintenanceMargin}`; }
    say(`  ${n}: free ${p.capital} locked ${p.totalLockedMm} (${state})`);
  }
  const m = await readM(eth.market.publicKey);
  say(`  ETH: mark ${m.markPrice} oi ${m.oiLong}/${m.oiShort} buffer ${m.buffer} insurance ${m.insurance} pool ${m.realizedPool} unpaid ${m.totalPosPnl} status ${m.statusName}`);
  say(`  vault ${await chain.tokenBalance(st.vault)}`);
}

if (cmd === "keep") await keep();
else if (cmd === "trade") {
  const t1 = await newTrader("t1", 100n * U), t2 = await newTrader("t2", 100n * U), t3 = await newTrader("t3", 100n * U);
  await newTrader("k", 2_000n * U);
  await openLong(t1, 900n); await openLong(t2, 900n); await openLong(t3, 200n);
  await report();
} else if (cmd === "move") {
  world.bps = Number(arg1); writeJson(saved, world); priceAt();
  const target = P.localPrices.ETH;
  let n = 0;
  for (; n < 80 && (await readM(eth.market.publicKey)).markPrice !== target; n++) await S.keepPriced(st, eth, funder, true);
  await keep();
  say(`ETH mark at ${(await readM(eth.market.publicKey)).markPrice} (target ${target}) after ${n} updates`);
  await report();
} else if (cmd === "takeover") {
  await keep();
  const loser = keys.get("t1-pf").publicKey, taker = keys.get("k-pf").publicKey, M = eth.market.publicKey;
  const l = await readPf(loser), k = await readPf(taker), m = await readM(M), leg = l.legs.find((x: any) => x.market.equals(M))!;
  const contracts = H.legCloseCapU64(leg.rawBasis, m.oiLong, m.rawBasisLong);
  const markets = MK.passedMarkets([l, k], [{ market: M, marketId: m.marketId }]).map((x: any) => x.market);
  // Core takes over only between two portfolios that are up to date
  const refresh = [[loser, l], [taker, k]].filter(([, p]: any) => p.legs.length).map(([key, p]: any) => IX.refreshPortfolio(core, { dex: st.dex.publicKey, portfolio: key, markets: MK.marketsOf(p).map((x: any) => x.market) }));
  await chain.send(`takeover of t1 by k: ${contracts} contracts`, [...refresh, IX.takeover(core, { dex: st.dex.publicKey, loserPortfolio: loser, takerPortfolio: taker, taker: keys.get("k-wallet").publicKey, markets, market: M, contracts })], [keys.get("k-wallet")], { payer: funder });
  await report();
} else if (cmd === "liquidate") {
  await keep();
  const pf = keys.get("t2-pf").publicKey, p = await readPf(pf), before = (await readM(eth.market.publicKey)).buffer;
  await chain.send("liquidate t2 (bad debt)", [IX.liquidatePortfolio(core, { dex: st.dex.publicKey, portfolio: pf, markets: MK.marketsOf(p).map((x: any) => x.market) })], [], { payer: funder });
  const after = (await readM(eth.market.publicKey)).buffer;
  say(`bad debt paid by the ETH buffer: ${before - after} (buffer ${before} -> ${after})`);
  if (before <= after) throw new Error("no bad debt happened");
  await report();
} else if (cmd === "markets") {
  const total = Number(arg1);
  const mint = (await S.readDex(st)).quoteMint;
  for (let i = world.extra ?? 0; i < total - mains.length; i++) {
    const h = extraHandle(i), spec = { ...MARKETS.find((m: any) => m.feed === h.feed)!, symbol: `X${i}` };
    await chain.send(`SOL for market ${i}`, [T.createAtaIx(funder.publicKey, mint, funder.publicKey)], [], { payer: funder, noSim: false });
    await S.launchByRelay(st, h, spec, funder, funder);
    world.extra = i + 1; writeJson(saved, world);
  }
  await keep();
} else if (cmd === "work") await report();
else if (cmd === "vault") {
  // cheat code: change the vault's balance by hand (nobody can do this on a real chain)
  const a = await chain.account(st.vault), d = Buffer.from(a.data);
  d.writeBigUInt64LE(d.readBigUInt64LE(64) + BigInt(arg1), 64);
  await chain.raw("surfnet_setAccount", [st.vault.toBase58(), { lamports: a.lamports, owner: a.owner.toBase58(), data: d.toString("hex") }]);
  say(`vault changed by ${arg1}`);
} else if (cmd === "elfbyte") {
  // cheat code: flip one bit in the middle of a program's bytes (run twice to restore)
  const [pd] = PublicKey.findProgramAddressSync([st.id(arg1).toBuffer()], new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111"));
  const a = await chain.account(pd), d = Buffer.from(a.data), at = 45 + 4_000;
  d[at] ^= 1;
  await chain.raw("surfnet_setAccount", [pd.toBase58(), { lamports: a.lamports, owner: a.owner.toBase58(), data: d.toString("hex") }]);
  say(`flipped one bit of ${arg1}`);
} else if (cmd === "halt") {
  const h = mains.find((x: any) => x.name === arg1)!;
  const guardian = singletons.protocolOwner(st);
  await chain.send(`${arg1}: relay halt ${arg2}`, [F.setHalt(st.id("feed_relay"), { cfg: h.cfg.publicKey, guardian: guardian.publicKey, halt: arg2 === "1" })], [guardian], { payer: funder });
} else throw new Error(`unknown command ${cmd}`);