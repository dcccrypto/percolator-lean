/**
 * The whole creator path on the real programs, nothing forged: launcher.so makes the market, feed_relay.so prices it, RiskController binds
 * through the Launcher's MarketRecord, LongTailVault through the relay's cfg. Terms: the 27 Dec launch settings.
 * The world is worker a's (`e2e/litesvm/`; LITESVM names its directory while the branches are apart). CORE_DIR, OURS_DIR as there.
 */
import { Keypair, PublicKey, SystemProgram, type TransactionInstruction } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { LauncherWorld } from "@litesvm/launcherworld.js";
// @ts-ignore
import { check, finish, packFunding, U, TOKEN, OURS_DIR, PORTFOLIO_SIZE, MKT, num } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import * as ltv from "../../client/ltv.js";
import * as core from "../../core2/index.js";

const V = new LauncherWorld() as any, RC = Keypair.generate().publicKey, LTV = Keypair.generate().publicKey, dial = Keypair.generate(), key = Keypair.generate(), root = Keypair.generate();
V.program(RC, OURS_DIR, "risk_controller.so"); V.program(LTV, OURS_DIR, "long_tail_vault.so"); const rent = (n: number) => Number(V.svm.minimumBalanceForRentExemption(BigInt(n)));
const ok = (id: string, s: any) => check(id, s.ok, s.ok ? `${s.cu} CU, ${s.bytes} B` : `REFUSED ${s.code}\n${s.logs.slice(-6).join("\n")}`), eq = (id: string, a: unknown, b: unknown) => check(id, a === b, `${a}, want ${b}`), no = (id: string, s: any, code: unknown) => check(id, !s.ok && s.code === code, s.ok ? "LANDED" : `refused with ${s.code}, want ${code}`);
ok("LS0.root", V.send([core.createProgramAccount({ payer: V.payer.publicKey, account: root.publicKey, programId: LTV, space: ltv.ROOT_SIZE, lamports: rent(ltv.ROOT_SIZE) }),
  ltv.initRoot(LTV, { root: root.publicKey, authority: V.admin.publicKey, programData: ltv.programDataOf(LTV), percolator: V.core, riskProgram: RC, feedRelay: V.relay, oracleGuardian: V.owner_.publicKey, dialAuth: dial.publicKey, feedOwners: [V.pythOwner] })], [root, V.admin]));

const TERMS = { maxMoveBps: 6n, tradeFeeBps: 10n, fundingCfg: packFunding({ base: 100n, max: 5n }) }, src = V.feed(0xb7);
const dials = (o: Partial<rc.Dials> = {}): rc.Dials => ({ lambdaBps: 10_000n, kinkBps: 5000n, utilMaxBps: 100n, spreadBps: 20n, lLaunch: 300n, thr: [5000n * U, 20_000n * U, 100_000n * U], lev: [500n, 700n, 1000n], epochSlots: 100n, minAgeSlots: 0n, reportTtl: 216_000n, nFloorAtoms: 200n * U,
  venueMode: 0, attMaxTier: 1, riskAuth: dial.publicKey, lpAuth: PublicKey.default, riskKey: key.publicKey, ...o } as rc.Dials);
const l = V.plan(src, 1, TERMS), C: Keypair = l.creator, m: PublicKey = l.market.publicKey, rcfg = rc.deriveRiskCfg(RC, m, C.publicKey)[0], [rcPda, bump] = rc.deriveRcPda(RC, rcfg), cfg = ltv.deriveLtvCfg(LTV, rcfg, C.publicKey)[0], [ltvPda, vbump] = ltv.deriveLtvPda(LTV, cfg), lp = Keypair.generate();
const riskIxs = (who: Keypair, o: { record?: PublicKey; lp?: Keypair } = {}): TransactionInstruction[] => { const c = rc.deriveRiskCfg(RC, m, who.publicKey)[0], [pda, b] = rc.deriveRcPda(RC, c), a = (o.lp ?? lp).publicKey;
  return [...rc.prepareCfgIxs(RC, { market: m, creator: who.publicKey, payer: who.publicKey, lamports: rent(rc.RC_CFG_SIZE) }), core.createProgramAccount({ payer: who.publicKey, account: a, programId: V.core, space: PORTFOLIO_SIZE, lamports: rent(PORTFOLIO_SIZE) }),
    rc.initRisk(RC, { cfg: c, payer: who.publicKey, percolator: V.core, dex: V.dex, market: m, lpPortfolio: a, rcPda: pda, bump: b, dials: dials({ lpAuth: ltvPda }), launcherRecord: o.record ?? l.record.publicKey })]; };
// 1. launch, oracle, buffer pool; no price yet
ok("LS1.launch", V.send([...V.accountIxs(l), V.launchIx(l)], V.signers(l))); V.markets.push(m); V.set(l.oracleCfg.publicKey, Buffer.alloc(352), V.relay); ok("LS2.oracle-and-pool", V.send([V.oracleIx(l, { ewmaAlphaBps: 5000n }), V.poolIx(l)], [l.oracleCfg]));
// 2. the pool: only the creator of the real record, once, before or after the first price
{ const s = Keypair.generate(), x = Keypair.generate(); V.lamports(s.publicKey, 10_000_000_000); no("LS3.stranger-with-the-record", V.send(riskIxs(s, { lp: x }), [s, x]), rc.RERR.notAuthority);
  const other = V.launch(V.feed(0xb8), 1, TERMS); no("LS3.record-of-another-market", V.send(riskIxs(C, { record: other.record.publicKey }), [C, lp]), rc.RERR.notAuthority); }
const tok = V.token(C.publicKey, 100_000n * U), dep = (who: Keypair, t: PublicKey, to: PublicKey, a: bigint) => V.payIx(6, to, who.publicKey, t, a);
{ const s = V.send(riskIxs(C), [C, lp]); ok("LS4.creator-binds-the-pool-before-the-first-price", s); V.portfolios.push(lp.publicKey); no("LS4.second-time", V.send(riskIxs(C, { lp: Keypair.generate() }).slice(0, 3).concat(riskIxs(C)[4]), [C, lp]), "AccountAlreadyInitialized"); }
// 3. the vault on the real relay cfg
ok("LS5.vault", V.send([...ltv.prepareCfgIxs(LTV, { riskCfg: rcfg, juniorOwner: C.publicKey, payer: C.publicKey, lamports: rent(ltv.LTV_CFG_SIZE) }),
  ltv.initVault(LTV, { cfg, percolator: V.core, dex: V.dex, market: m, lpPortfolio: lp.publicKey, riskProgram: RC, riskCfg: rcfg, ltvPda, bump: vbump, allowOutside: false, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: C.publicKey, root: root.publicKey, relayCfg: l.oracleCfg.publicKey })], [C]));
{ let e = ""; try { const r = ltv.parseRoot(V.data(root.publicKey)); ltv.assertRelayPinned(V.data(l.oracleCfg.publicKey), r); ltv.assertDialAuthority(V.data(rcfg), r); } catch (x: any) { e = x.message; } check("LS5b.client-accepts", e === "", e); }
const vcore = { percolator: V.core, dex: V.dex, lpPortfolio: lp.publicKey, mint: V.mint, vault: V.vault, tokenProgram: TOKEN };
ok("LS6.junior-money", V.send(ltv.depositJunior(LTV, { ...vcore, cfg, juniorOwner: C.publicKey, tok, amount: 20_000n * U }), [C]));
// 4. a trader
const a = V.owner(5000n * U), b = V.owner(5000n * U), id = core.parseMarket(V.data(m)).marketId;
const gate = rc.feedCheck(RC, { cfg: rcfg, market: m, relayCfg: l.oracleCfg.publicKey, feed: src.key }); // a close goes without it
const order = (o: any, buys: boolean, qty: bigint, ro = false) => V.send([...(ro ? [] : [gate]), rc.trade(RC, { cfg: rcfg, percolator: V.core, dex: V.dex, market: m, marketId: id, lpPortfolio: lp.publicKey, rcPda, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, takerBuys: buys, qty, limitPx: ro ? undefined : rc.NO_LIMIT, held: core.marketsOf(core.parsePortfolio(V.data(o.pfl))), reduceOnly: ro })], [o.kp]);
{ const s = order(a, true, U); check("LS7.no-trade-before-the-first-price", !s.ok, `${s.code}`); }
V.wait(1); ok("LS8.first-price", V.send(V.priceIxs(l))); V.wait(1); V.price(l, 100_000_000n); ok("LS8b.activate", V.send(V.activateIx(l)));
ok("LS9.open-long", order(a, true, 20n * U)); ok("LS9b.open-short", order(b, false, 5n * U));
const out = { ...vcore, cfg, ltvPda, riskProgram: RC, riskCfg: rcfg, rcPda, market: m, destTok: tok }, take = (q: bigint) => V.send([...(core.parsePortfolio(V.data(lp.publicKey)).legs.length ? [core.refreshPortfolio(V.core, { dex: V.dex, portfolio: lp.publicKey, markets: [m] })] : []), ltv.withdrawJunior(LTV, { ...out, juniorOwner: C.publicKey, amount: q })], [C]);
no("LS10.creator-locked-while-traders-are-in", take(U), ltv.LERR.rcRecordsOpen);
// the relay walks the price; funding runs
for (let i = 0; i < 60; i++) { V.wait(25); V.price(l, 103_000_000n); } const mark = V.of(m, "markPrice"); check("LS11.price-moved", mark > 101_000_000n, `mark ${mark}`);
ok("LS12.long-leaves", order(a, false, (1n << 64n) - 1n, true)); V.wait(500); { const s = order(b, true, (1n << 64n) - 1n, true); ok("LS13.short-leaves-later", s); }
eq("LS14.nobody-left", V.of(m, "oiLong") + V.of(m, "oiShort"), 0n); { const w0 = V.balance(tok); ok("LS15.creator-takes-out", take(5000n * U)); eq("LS15b", V.balance(tok) - w0, 5000n * U); }
{ const t = V.payees(l), s = V.send(V.distributeIx(l, t)); ok("LS16.fees-are-split-as-before", s); }
// 5. the feed goes silent with a trader in: wind-down, the trader leaves without a counterparty, the creator after that
V.price(l, 103_000_000n); ok("LS17.open-again", order(a, true, 10n * U)); V.wait(V.of(m, "maxStaleness") + 1n); ok("LS18.wind-down", V.send(V.windDownIx(m)));
ok("LS19.trader-clears", V.send([core.refreshPortfolio(V.core, { dex: V.dex, portfolio: a.pfl, markets: [m] }), V.clearIx(m, a.pfl), rc.syncRec(RC, { cfg: rcfg, takerPortfolio: a.pfl, market: m })]));
ok("LS20.pool-clears", V.send([core.refreshPortfolio(V.core, { dex: V.dex, portfolio: lp.publicKey, markets: [m] }), V.clearIx(m, lp.publicKey)])); const left = core.parsePortfolio(V.data(lp.publicKey)); eq("LS21.pool-is-flat", left.totalLockedMm, 0n);
ok("LS22.creator-takes-everything", take(left.capital)); eq("LS22b", core.parsePortfolio(V.data(lp.publicKey)).capital, 0n); check("LS23.vault-holds-what-the-records-say", V.conserved()); void SystemProgram; void MKT; void num;
console.log(`hashes ${JSON.stringify(V.hashes)}`); finish("launch-stack");
