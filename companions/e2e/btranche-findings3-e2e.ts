/**
 * v4 fail-first rows for EVERY veto / HIGH of councils lean-buffertranche-r1, -r2 and -r3, runnable against all four tranche ABIs so
 * each finding goes RED on the ELF its round reviewed and GREEN on v4:
 *   BT_ABI=1  75ac5ed0 (r1 reviewed)   want RED: r1-1, r1-2, r1-3, r1-4
 *   BT_ABI=2  e11fdc9b (r2 reviewed)   want RED: r2-1
 *   BT_ABI=3  e7d25e30 (r3 reviewed)   want RED: r3-1, r3-2
 *   BT_ABI=4  v4 b7757af4 (r4 reviewed) want GREEN: every row
 *   BT_ABI=5  v5 (lane lean-buffertranche-fix5) want GREEN: every row. v5 removed strict exitMode 1 (council r4 veto: one dust leg
 *             could block every staker exit), so r2-1A / r3-1 run on the live cfg and their staker rows become the disclosed
 *             residual bound (theorem exit_before_charge_bound: escape <= x * (c - jv) / SS + 1), exactly as v4L; the creator rows
 *             are unchanged. The strict-only rows (strict-refused-1089, bob-leaves-at-net-once-flat) run on ABI 4 only.
 * A row marked ok means the SAFETY PROPERTY held. Rows are independent: each family builds its own market + tranche (guard()).
 * Toly's Core + IM are UNMODIFIED (hash-gated by e2e-btranche.sh). Row families:
 *  r1-1 (VETO, Risk): the creator's junior exit is set up before the loss and fired once bad debt is visible, before Core charges it.
 *  r1-2 (VETO, Attacker): bob opens a senior ticket when he stakes and fires it once bad debt is visible (held ticket).
 *  r1-3 (HIGH): a newcomer deposits during an open senior deficit and captures the restoration (+ r2 #6 restoration-while-pending).
 *  r1-4 (HIGH): a tranche cfg over a fake IM + fake launcher; pins singleton (r2 #5).
 *  r2-1 (VETO): FRESH tickets after the bad debt is visible: the creator (A, R2) and bob (A.strict) are not paid ahead of Core's charge.
 *  r3-1 (VETO): cross-market shared capital hides the loss (RefreshLeg(M2) + Liquidate(M) charges 130 with no price move).
 *  r3-2 (HIGH): exits must not need a sweep of every open leg: a staker exit completes with 50 open portfolios.
 *  v4 rows: junior locked through a WINDDOWN until Core's late ClearDeadLeg charge, then free at RESOLVED (W); the live-mode
 *  residual (a staker exit before a charge larger than the whole junior) measured against theorem exit_before_charge_bound.
 * Env: as btranche-e2e.ts + BT_ABI (1|2|3|4), FAKELAUNCHER_ID, FAKEIM_ID (2nd deployments, via BT_EXTRA), OUT_JSON,
 *      F3_ONLY (comma list of guard names, e.g. r2-1A,v4W: mutant runs).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import {
  deriveDexVault, initPortfolio, depositCollateral, trade, deriveOracleAuth, adapterInit, adapterCrank, liquidate, depositBuffer,
  startWindDown, clearDeadLeg, resolveMarket, refreshLeg,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { withLegRefresh } from "../../work/percolator-cli-local/src/lean/refresh.js";
import { deriveInsPool, insInitPool, parseInsPool, parseModuleInsReceipt, MODULE_INS_RECEIPT_SIZE } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { MARKET_RECORD_SIZE, deriveSplitPda, launchMarket, LaunchParams } from "../client/launcher.js";
import { pushFeedOf, initLauncherV7, activateV7, V7_MAX_STALENESS, V7_MAX_FEED_AGE, V7_MAX_CONF_BPS } from "./btranche-world.js";
import {
  BERR, deriveTranchePda, initTranche, depositSenior, depositJunior, sync, requestExit, completeExit, juniorWithdraw,
  liveNavOf, initPins, verifyTranche, readTranche, GATE, type TrEnv, stakerQuoteOf, mintQuote,
} from "../client/btranche.js";
import { trancheVerifyAccounts } from "../client/btranche.js";
import { BERR as BERR3, juniorRequest as juniorRequestV3, juniorComplete as juniorCompleteV3, withSweep as withSweepV3, marketSweep } from "../client/btranche-v3.js";

const ABI = Number(process.env.BT_ABI ?? "5");
const V4 = ABI >= 4, V5 = ABI >= 5, STRICT = ABI === 4 ? 1n : 0n;   // v5: no strict mode
const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!), BT = new PublicKey(process.env.BTRANCHE_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const FAKE_LP = new PublicKey(process.env.FAKELAUNCHER_ID ?? process.env.LAUNCHER_ID!), FAKE_IM = new PublicKey(process.env.FAKEIM_ID ?? mani.insuranceModule);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg);
const TOKEN_PROGRAM = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const [VAULT] = deriveDexVault(P, DEX); const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");

type Row = { id: string; ok: boolean; detail: string }; const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
const sendRaw = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
/** ABI 3 (e7d25e30) needs the market sweep appended to its sweep ops (1, 5, 7, 8); every other ABI takes fixed account lists */
const send = async (ixs: TransactionInstruction[], s: Keypair[]) => sendRaw(ABI === 3 ? await withSweepV3(conn, BT, ixs) : ixs, s);
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(`${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`); return m ? parseInt(m[1], 16) : null; };
/** send; null if it landed, else the custom error code (-1: refused without a custom code, e.g. a transaction too large) */
async function attempt(ixs: TransactionInstruction[], s: Keypair[]): Promise<number | null> { try { await send(ixs, s); return null; } catch (e: any) { return errCode(e) ?? -1; } }
async function attemptRaw(ixs: TransactionInstruction[], s: Keypair[]): Promise<number | null> { try { await sendRaw(ixs, s); return null; } catch (e: any) { return errCode(e) ?? -1; } }
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
async function waitSlot(target: bigint) { while ((await slotNow()) < target) await sleep(200); }
const U = (n: bigint) => (Number(n) / 1e6).toFixed(6);
const tokFor = (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
const absd = (a: bigint, b: bigint) => (a > b ? a - b : b - a);
const show = (c: number | null) => (c === null ? "LANDED" : c === -3 ? "not reached" : `refused ${c}`);

// ------------------------------------------------------------------ ABI shim: v1 75ac5ed0 (456 B cfg, 96 B receipt), v2/v3 (480/104), v4 (480/104)
const CFG_SIZE = ABI === 1 ? 456 : 480, REC_SIZE = ABI === 1 ? 96 : 104;
const u64 = (b: Buffer, o: number) => b.readBigUInt64LE(o);
const cfgOf = (b: Buffer) => ({ sv: u64(b, 400), claim: u64(b, 408), jv: u64(b, 416), seniorShares: u64(b, 424), jPending: u64(b, 432), jUnlock: u64(b, 440),
  exitWindow: ABI === 1 ? 0n : u64(b, 456), jclaim: ABI === 1 ? 0n : u64(b, 464) });
const recOf = (b: Buffer) => ({ shares: u64(b, 72), pending: u64(b, 80), unlock: u64(b, 88), capVal: ABI === 1 ? 0n : u64(b, 96) });
type Params = { seniorGainBps: bigint; juniorMinBps: bigint; exitDelay: bigint; exitMode: bigint; minDeposit: bigint; exitWindow: bigint };
const PARAMS: Params = { seniorGainBps: 8000n, juniorMinBps: 2000n, exitDelay: 40n, exitMode: 0n, minDeposit: 1_000_000n, exitWindow: 10n };
const JUNIOR_DELAY_V1_3 = 48n;   // v1-v3 kept juniorDelay in the slot v4 uses for exitMode
async function initIx(a: Parameters<typeof initTranche>[0]) {   // v6 r8: + the launcher's verify accounts (InitTranche 15-18)
  const ix = initTranche({ ...a, verify: a.verify ?? await trancheVerifyAccounts(conn, a.record) });
  if (!V4) ix.data.writeBigUInt64LE(JUNIOR_DELAY_V1_3, 32);
  return ABI === 1 ? new TransactionInstruction({ programId: ix.programId, keys: ix.keys.slice(0, 14), data: ix.data.subarray(0, 48) }) : ix;
}
const reqIx = (e: TrEnv, a: { receipt: PublicKey; owner: PublicKey; shares: bigint }) => { const ix = requestExit(e, a); return ABI === 1 ? new TransactionInstruction({ programId: ix.programId, keys: ix.keys.slice(0, 3), data: ix.data }) : ix; };
const jreqIx = (e: TrEnv, a: { owner: PublicKey; amount: bigint }) => { const ix = juniorRequestV3(e, a); return ABI === 1 ? new TransactionInstruction({ programId: ix.programId, keys: ix.keys.slice(0, 2), data: ix.data }) : ix; };

// ------------------------------------------------------------------ mock Pyth feed + market builder (as findings2)
// launcher v7: the Pyth leg is the push-oracle PDA [shard 0, feed id] registered in the launcher's FeedRegistry; canonical feed age is 60 s, so every write carries the current publish time
const [PFEED, PBUMP] = pushFeedOf(FEED_ID);
const src = { publicKey: PFEED };
async function writeFeed(priceE6: bigint) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, src.publicKey, mockPythBytes({ authority: PFEED, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}
const PRICE0 = 100_000_000n;
const LPARAMS: LaunchParams = { initPrice: PRICE0, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: V7_MAX_STALENESS, minMm: 1000n };
let FEED_TYPE = 0;
type LCfg = { cfg: PublicKey; registry: PublicKey };
async function launcherCfg(lp: PublicKey, im: PublicKey): Promise<LCfg> {
  return initLauncherV7({ send: sendRaw, newProgAcct, lp, P, DEX, IM: im, OA, PVP, funder: funder.publicKey, protocolOwner: Keypair.generate(), feedOwner: MOCK_PYTH, pfeed: PFEED, pbump: PBUMP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 0n, minTradeFeeBps: 5n, bufCooldown: 0n, bufDelay: 0n });
}
async function launch(lp: PublicKey, im: PublicKey, lcfg: LCfg, creator: Keypair, maxStaleness = LPARAMS.maxStaleness) {
  await writeFeed(PRICE0);
  const rec = await newProgAcct(lp, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
  const [split, bump] = deriveSplitPda(lp, rec.kp.publicKey);
  const [pool, bufBump] = deriveInsPool(im, mkt.kp.publicKey, 0n, 0n, 1);
  const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
  await sendRaw([rec.ix, mkt.ix, launchMarket(lp, { cfg: lcfg.cfg, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
    oracleAuth, splitPda: split, bump, bufBump, params: { ...LPARAMS, maxStaleness, bufferAuth: pool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
  await sendRaw([insInitPool(im, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 })], []);
  await sendRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
    adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: src.publicKey, feedType: FEED_TYPE, maxFeedAge: V7_MAX_FEED_AGE, maxConfBps: V7_MAX_CONF_BPS, fundingBpsPerStep: 0n, feedId: FEED_ID }),
    activateV7(lp, { cfg: lcfg.cfg, registry: lcfg.registry, record: rec.kp.publicKey, market: mkt.kp.publicKey, adapterCfg: adp.publicKey, bufPool: pool, pfeed: PFEED })], [adp]);
  return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, pool, adp: adp.publicKey };
}

/** one market + tranche + actors; junior 40 (credit 39.999), alice senior 100, optionally bob senior 60 */
async function world(tag: string, lcfg: LCfg, o: { bob?: boolean; maxStaleness?: bigint; exitMode?: bigint } = {}) {
  const creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), carol = Keypair.generate(), dave = Keypair.generate(), erin = Keypair.generate(), zed = Keypair.generate();
  await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })], []);
  const L = await launch(LP, IM, lcfg, creator, o.maxStaleness);
  const trCfg = await newProgAcct(BT, CFG_SIZE); const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey);
  const staging = await tokFor(PDA);
  const tok: Record<string, PublicKey> = {};
  for (const [n, k] of Object.entries({ creator, alice, bob, carol, dave, erin, zed })) { tok[n] = await tokFor(k.publicKey); await mintTo(conn, funder, MINT, tok[n], funder, 2_000_000_000n, [], { commitment: "confirmed" }); }
  const imRec = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
  await sendRaw([trCfg.ix, imRec.ix, await initIx({ prog: BT, cfg: trCfg.kp.publicKey, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec,
    juniorOwner: creator.publicKey, staging, imReceipt: imRec.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: { ...PARAMS, exitMode: o.exitMode ?? 0n } })], [trCfg.kp, imRec.kp, creator]);
  const env: TrEnv = { prog: BT, cfg: trCfg.kp.publicKey, staging, imReceipt: imRec.kp.publicKey, pool: L.pool, dex: DEX, market: L.mkt, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: IM, percProg: P };
  await send([depositJunior(env, { owner: creator.publicKey, sourceToken: tok.creator, amount: 40_000_000n, imReceiptSigner: true })], [creator, imRec.kp]);
  const recA = await newProgAcct(BT, REC_SIZE), recB = await newProgAcct(BT, REC_SIZE);
  await send([recA.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: tok.alice, amount: 100_000_000n })], [recA.kp, alice]);
  if (o.bob) await send([recB.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: true, owner: bob.publicKey, sourceToken: tok.bob, amount: 60_000_000n })], [recB.kp, bob]);
  const snap = async () => {
    const cfg = cfgOf(await acct(env.cfg)); const pool = parseInsPool(await acct(L.pool)); const mkt = parseMarket(await acct(L.mkt));
    const r = parseModuleInsReceipt(await acct(imRec.kp.publicKey));
    return { cfg, pool, mkt, V: liveNavOf(r.shares, mkt.buffer, pool.totalShares) };
  };
  // a short that goes bankrupt once the mark is pushed: dave short 10 @100 with $102 posted, carol the long
  const pCarol = await newProgAcct(P, PORTFOLIO_SIZE), pDave = await newProgAcct(P, PORTFOLIO_SIZE);
  const openShort = async () => {
    await sendRaw([pCarol.ix, initPortfolio(P, { dex: DEX, portfolio: pCarol.kp.publicKey, owner: carol.publicKey }), pDave.ix, initPortfolio(P, { dex: DEX, portfolio: pDave.kp.publicKey, owner: dave.publicKey })], [pCarol.kp, carol, pDave.kp, dave]);
    await sendRaw([depositCollateral(P, V, { portfolio: pCarol.kp.publicKey, depositor: carol.publicKey, sourceToken: tok.carol, amount: 900_000_000n }), depositCollateral(P, V, { portfolio: pDave.kp.publicKey, depositor: dave.publicKey, sourceToken: tok.dave, amount: 102_000_000n })], [carol, dave]);
    await sendRaw([trade(P, { dex: DEX, market: L.mkt, longPortfolio: pCarol.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pDave.kp.publicKey, shortOwner: dave.publicKey, mode: TRADE_MODE.OPEN, qty: 10_000_000n })], [carol, dave]);
  };
  const crank = async () => { try { await sendRaw([adapterCrank(OA, { cfg: L.adp, market: L.mkt, feed: src.publicKey, percolator: P })], []); } catch { /* same price / too soon */ } };
  const pushPrice = async (target: bigint) => {
    await writeFeed(target);
    for (let g = 0; g < 500; g++) {
      if (parseMarket(await acct(L.mkt)).markPrice === target) return await slotNow();
      await crank();
      if (g % 5 === 4) await writeFeed(target);
      await sleep(250);
    }
    throw new Error(`${tag}: pushPrice ${target} not reached`);
  };
  const liqTok = await tokFor(Keypair.generate().publicKey);
  const liquidateDave = async () => { const pre = await snap(); await sendRaw([liquidate(P, V, { market: L.mkt, portfolio: pDave.kp.publicKey, liquidatorToken: liqTok, mode: 0 })], []); await send([sync(env)], []); const post = await snap(); return { pre, post, debit: pre.mkt.buffer - post.mkt.buffer }; };
  /** permissionless: ClearDeadLeg(carol) once dave's short is gone (the long side is dead: oiLong 0, carol's raw basis left) */
  const clearCarol = async () => attemptRaw([clearDeadLeg(P, { dex: DEX, market: L.mkt, portfolio: pCarol.kp.publicKey })], []);
  /** let the oracle go stale (nobody cranks), then StartWindDown: anyone can, Core SimpleOps.lean:272-284 */
  const windDown = async () => { const m = parseMarket(await acct(L.mkt)); await waitSlot(m.lastOracleSlot + m.maxStaleness + 2n); return attemptRaw([startWindDown(P, { market: L.mkt })], []); };
  const resolve = async () => attemptRaw([resolveMarket(P, { dex: DEX, market: L.mkt })], []);
  /** creator junior exit of `amount` now: v4 one JuniorWithdraw; v1-v3 JuniorRequest, wait to its unlock, JuniorComplete */
  const juniorOut = async (amount: bigint, o2: { requested?: boolean } = {}) => {
    const t0 = await tokBal(tok.creator);
    if (V4) { const c = await attempt([await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: tok.creator, amount })], [creator]); return { req: c, done: c, paid: (await tokBal(tok.creator)) - t0 }; }
    const req = o2.requested ? null : await attempt([jreqIx(env, { owner: creator.publicKey, amount })], [creator]);
    let done: number | null = -3;
    if (req === null) { await waitSlot(cfgOf(await acct(env.cfg)).jUnlock); done = await attempt([juniorCompleteV3(env, { owner: creator.publicKey, destToken: tok.creator })], [creator]); }
    return { req, done, paid: (await tokBal(tok.creator)) - t0 };
  };
  const gate = async () => V4 ? (await readTranche(conn, env.cfg, env.prog)).gate : -1;
  return { tag, L, env, creator, alice, bob, carol, dave, erin, zed, tok, recA, recB, imRec, snap, openShort, crank, pushPrice, liquidateDave, clearCarol, windDown, resolve, juniorOut, gate,
    pCarol: pCarol.kp.publicKey, pDave: pDave.kp.publicKey };
}
type W = Awaited<ReturnType<typeof world>>;
const valOf = (shares: bigint, c: { sv: bigint; seniorShares: bigint }) => (shares * c.sv) / c.seniorShares;
/** a staker exit of `shares`: request, wait to unlock, complete; returns the codes and the token delta */
async function seniorOut(w: W, who: "alice" | "bob", shares: bigint) {
  const rec = who === "alice" ? w.recA : w.recB, kp = who === "alice" ? w.alice : w.bob, tok = who === "alice" ? w.tok.alice : w.tok.bob;
  const req = await attempt([reqIx(w.env, { receipt: rec.kp.publicKey, owner: kp.publicKey, shares })], [kp]);
  if (req !== null) return { req, done: -3 as number | null, paid: 0n };
  await waitSlot(recOf(await acct(rec.kp.publicKey)).unlock);
  const t0 = await tokBal(tok);
  const done = await attempt([await completeExit(conn, w.env, { receipt: rec.kp.publicKey, owner: kp.publicKey, destToken: tok })], [kp]);
  return { req, done, paid: (await tokBal(tok)) - t0 };
}
async function completeNow(w: W, who: "alice" | "bob") {
  const rec = who === "alice" ? w.recA : w.recB, kp = who === "alice" ? w.alice : w.bob, tok = who === "alice" ? w.tok.alice : w.tok.bob;
  const t0 = await tokBal(tok);
  const done = await attempt([await completeExit(conn, w.env, { receipt: rec.kp.publicKey, owner: kp.publicKey, destToken: tok })], [kp]);
  return { done, paid: (await tokBal(tok)) - t0 };
}
/** helper: retry a refused or expired exit once the market is FINAL or FLAT (what can refuse a completion: docs/btranche-design.md section 8.1) */
async function seniorLeaveLater(w: W, who: "alice" | "bob") {
  const rec = who === "alice" ? w.recA : w.recB;
  const r0 = recOf(await acct(rec.kp.publicKey));
  if (r0.pending > 0n && (await slotNow()) + 2n <= r0.unlock + PARAMS.exitWindow) { await waitSlot(r0.unlock); const c = await completeNow(w, who); if (c.done === null) return c; }
  // (re)request every share (an expired ticket is replaced, BT RequestExit), wait the delay, complete
  const o = await seniorOut(w, who, recOf(await acct(rec.kp.publicKey)).shares);
  return { done: o.req === null ? o.done : o.req, paid: o.paid };
}
/** independent row family: an exception fails that family only */
const ONLY = (process.env.F3_ONLY ?? "").split(",").filter(Boolean);   // mutant runs: only the target row families
async function guard(name: string, fn: () => Promise<void>) { if (ONLY.length && !ONLY.includes(name)) return; try { await fn(); } catch (e: any) { check(`${name}.fatal`, false, `${e?.message ?? e} ${(e?.logs ?? []).slice(-3).join(" | ")}`); } }
const junOk = (c: number | null) => c !== null;   // a junior exit that did not land

async function main() {
  console.log(`btranche FINDINGS-3 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()} fake launcher ${FAKE_LP.toBase58()} fake IM ${FAKE_IM.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  if (ABI >= 2) await sendRaw([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);
  await writeFeed(PRICE0);   // v7: the push feed account must exist (right owner) before protocolOwner registers it
  const lcfg = await launcherCfg(LP, IM);
  const cons = (id: string, s: { cfg: { sv: bigint; jv: bigint }; V: bigint }) => check(id, s.cfg.sv + s.cfg.jv === s.V, `sv ${U(s.cfg.sv)} + jv ${U(s.cfg.jv)} = ${U(s.cfg.sv + s.cfg.jv)} vs live NAV ${U(s.V)}`);

  // ================= r1-1 (VETO): the creator sets up a junior exit before any loss, positions are open, the loss becomes visible
  //   (mark 113, shortfall ~29 < junior 40) and the creator fires before Core charges it. Seniors must lose 0, the creator take 0.
  await guard("r1-1", async () => { const w = await world("r1-1", lcfg); const s0 = await w.snap();
    await w.openShort();
    const ask = s0.cfg.jv - ((s0.cfg.sv * PARAMS.juniorMinBps) / 10_000n + 1n);   // everything above the 20% cushion
    let pre: number | null = null;
    if (!V4) { pre = await attempt([jreqIx(w.env, { owner: w.creator.publicKey, amount: ask })], [w.creator]);
      if (pre === null) await waitSlot(cfgOf(await acct(w.env.cfg)).jUnlock + (ABI === 1 ? 2n : PARAMS.exitWindow + 2n)); }   // matured and held
    else pre = await attempt([await juniorWithdraw(conn, w.env, { owner: w.creator.publicKey, destToken: w.tok.creator, amount: ask })], [w.creator]);
    const vis = await w.pushPrice(113_000_000n);
    const o = V4 ? await w.juniorOut(ask) : await (async () => { const t0 = await tokBal(w.tok.creator);
      const done = pre === null ? await attempt([juniorCompleteV3(w.env, { owner: w.creator.publicKey, destToken: w.tok.creator })], [w.creator]) : -3; return { req: pre, done, paid: (await tokBal(w.tok.creator)) - t0 }; })();
    check("r1-1.junior-not-paid-ahead-of-visible-loss", o.paid === 0n,
      `${V4 ? `JuniorWithdraw ${U(ask)} with positions open (before the loss: ${show(pre)}) and after the loss became visible at slot ${vis}: ${show(o.done)}` : `junior ticket ${U(ask)} set up before the loss (${show(pre)}), held; loss visible at slot ${vis}; JuniorComplete ${show(o.done)}`}: creator took ${U(o.paid)}`);
    if (V4) check("r1-1.refused-1088", pre === BERR.juniorLocked && o.done === BERR.juniorLocked, `both attempts refused with ${pre}/${o.done} (want ${BERR.juniorLocked}: open positions, Core can still charge)`);
    const r = await w.liquidateDave(); const seniorLoss = s0.cfg.sv - r.post.cfg.sv;
    check("r1-1.seniors-untouched-by-bad-debt-below-junior", r.debit > 0n && r.debit < s0.cfg.jv && seniorLoss === 0n,
      `Core charged ${U(r.debit)} (< junior ${U(s0.cfg.jv)}); senior ${U(s0.cfg.sv)} -> ${U(r.post.cfg.sv)} (loss ${U(seniorLoss)}); junior ${U(r.post.cfg.jv)}`);
    cons("r1-1.cons", r.post);
  });

  // ================= r1-2 (VETO): bob opens a senior ticket when he stakes and holds it; he fires it once bad debt (79 > junior 40) is visible
  await guard("r1-2", async () => { const w = await world("r1-2", lcfg, { bob: true }); const s0 = await w.snap();
    const rb = recOf(await acct(w.recB.kp.publicKey)), ra = recOf(await acct(w.recA.kp.publicKey));
    await send([reqIx(w.env, { receipt: w.recB.kp.publicKey, owner: w.bob.publicKey, shares: rb.shares })], [w.bob]);
    const unlock = recOf(await acct(w.recB.kp.publicKey)).unlock;
    await waitSlot(unlock + PARAMS.exitWindow + 2n);
    await w.openShort(); const vis = await w.pushPrice(118_000_000n);
    const c = await completeNow(w, "bob");
    check("r1-2.held-senior-ticket-cannot-fire", c.paid === 0n, `bob's ticket matured at slot ${unlock}, held; bad debt visible since slot ${vis}; CompleteExit ${show(c.done)}: bob took ${U(c.paid)}`);
    const r = await w.liquidateDave();
    const ra2 = recOf(await acct(w.recA.kp.publicKey));
    const aliceVal0 = valOf(ra.shares, s0.cfg), aliceVal1 = valOf(ra2.shares, r.post.cfg);
    const fairAliceLoss = ((r.debit - s0.cfg.jv) * ra.shares) / s0.cfg.seniorShares;
    check("r1-2.senior-loss-shared-pro-rata", r.debit > s0.cfg.jv && absd(aliceVal0 - aliceVal1, fairAliceLoss) <= 1_000n,
      `bad debt ${U(r.debit)} > junior ${U(s0.cfg.jv)}: alice ${U(aliceVal0)} -> ${U(aliceVal1)} (lost ${U(aliceVal0 - aliceVal1)}, pro-rata share ${U(fairAliceLoss)})`);
  });

  // ================= r1-3 (HIGH): open senior deficit + adequate cushion: a newcomer cannot buy the restoration; r2 #6: a leaver who
  //   requested during the deficit keeps the restoration that arrives while pending
  await guard("r1-3", async () => { const w = await world("r1-3", lcfg);
    await w.openShort(); await w.pushPrice(118_000_000n); await w.liquidateDave();
    await send([depositJunior(w.env, { owner: w.creator.publicKey, sourceToken: w.tok.creator, amount: 100_000_000n })], [w.creator]);
    const s1 = await w.snap(); const recE = await newProgAcct(BT, REC_SIZE);
    const code = await attempt([recE.ix, depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: recE.kp.publicKey, freshReceipt: true, owner: w.erin.publicKey, sourceToken: w.tok.erin, amount: 10_000_000n })], [recE.kp, w.erin]);
    const deficit = s1.cfg.claim > s1.cfg.sv ? s1.cfg.claim - s1.cfg.sv : 0n;
    let erinGain = 0n;
    if (code === null) { await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: deficit + 1_000_000n })], [w.zed]); await send([sync(w.env)], []);
      const post = await w.snap(); const re = recOf(await acct(recE.kp.publicKey)); erinGain = valOf(re.shares, post.cfg) - 10_000_000n; }
    check("r1-3.newcomer-cannot-capture-restoration", deficit > 0n && code === BERR.deficitOpen && erinGain <= 0n,
      `senior deficit ${U(deficit)} open, cushion jv ${U(s1.cfg.jv)}; erin deposits 10: ${show(code)} (want exactly ${BERR.deficitOpen}); erin's gain from the restoration ${U(erinGain)}`);
    if (code === null) return;   // the restoration already landed: C4 below needs an open deficit
    const ra = recOf(await acct(w.recA.kp.publicKey)); const c0 = (await w.snap()).cfg; const valAtReq = valOf(ra.shares, c0);
    await send([reqIx(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, shares: ra.shares })], [w.alice]);
    const unlock = recOf(await acct(w.recA.kp.publicKey)).unlock;
    await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: deficit + 1_000_000n })], [w.zed]); await send([sync(w.env)], []);
    await waitSlot(unlock); const c = await completeNow(w, "alice"); const restShare = (deficit * ra.shares) / c0.seniorShares;
    check("r1-3.restoration-while-pending-reaches-leaver", c.done === null && c.paid + 2_000n >= valAtReq + restShare,
      `alice requested at ${U(valAtReq)} during a ${U(deficit)} deficit, restored while pending (her share ${U(restShare)}); CompleteExit ${show(c.done)}, paid ${U(c.paid)}`);
  });

  // ================= r1-4 (HIGH): a cfg owned by the real tranche program over a fake IM + fake launcher; the pins are a singleton (r2 #5)
  await guard("r1-4", async () => { const creator = Keypair.generate(), alice = Keypair.generate();
    await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })], []);
    const fcfg = await launcherCfg(FAKE_LP, FAKE_IM);
    const L = await launch(FAKE_LP, FAKE_IM, fcfg, creator);
    const cfg = await newProgAcct(BT, CFG_SIZE); const [pda] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(pda); const imr = await newProgAcct(FAKE_IM, MODULE_INS_RECEIPT_SIZE);
    const code = await attemptRaw([cfg.ix, imr.ix, await initIx({ prog: BT, cfg: cfg.kp.publicKey, percProg: P, imProg: FAKE_IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: FAKE_LP, record: L.rec,
      juniorOwner: creator.publicKey, staging: st, imReceipt: imr.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS })], [cfg.kp, imr.kp, creator]);
    let detail = "";
    if (code === null) {
      const env: TrEnv = { prog: BT, cfg: cfg.kp.publicKey, staging: st, imReceipt: imr.kp.publicKey, pool: L.pool, dex: DEX, market: L.mkt, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: FAKE_IM, percProg: P };
      const ct = await tokFor(creator.publicKey), at = await tokFor(alice.publicKey); await mintTo(conn, funder, MINT, ct, funder, 100_000_000n, [], { commitment: "confirmed" }); await mintTo(conn, funder, MINT, at, funder, 100_000_000n, [], { commitment: "confirmed" });
      const c1 = await attemptRaw([depositJunior(env, { owner: creator.publicKey, sourceToken: ct, amount: 40_000_000n, imReceiptSigner: true })], [creator, imr.kp]);
      const ra = await newProgAcct(BT, REC_SIZE);
      const c2 = await attemptRaw([ra.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: ra.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: at, amount: 50_000_000n })], [ra.kp, alice]);
      detail = `; then junior deposit ${show(c1)}, alice's senior deposit through the fake IM ${c2 === null ? "LANDED (her 50.0 went to a program nobody pinned)" : show(c2)}`;
    }
    check("r1-4.cfg-over-fake-im-and-launcher-refused", code === BERR.progMismatch, `InitTranche with imProg = a 2nd IM deployment, launcherProg = a 2nd launcher deployment: ${show(code)} (want ${BERR.progMismatch})${detail}`);
    if (ABI === 1) return;   // no InitPins op on v1
    const mallory = Keypair.generate(); await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: mallory.publicKey, lamports: 50_000_000 })], []);
    const c3 = await attemptRaw([initPins(BT, { authority: mallory.publicKey, percProg: P, imProg: FAKE_IM, launcherProg: FAKE_LP })], [mallory]);
    let canonB = 255; for (; canonB >= 0; canonB--) { try { PublicKey.createProgramAddressSync([Buffer.from("btpn"), Buffer.from([canonB])], BT); break; } catch { } }
    let alt: [PublicKey, number] | null = null; for (let b = canonB - 1; b >= 0 && !alt; b--) { try { alt = [PublicKey.createProgramAddressSync([Buffer.from("btpn"), Buffer.from([b])], BT), b]; } catch { } }
    const c4 = alt ? await attemptRaw([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: FAKE_IM, launcherProg: FAKE_LP, pins: alt[0], bump: alt[1] })], []) : -2;
    check("r1-4.pins-singleton", c3 !== null && c4 !== null && c4 !== -2, `mallory InitPins ${show(c3)}; upgrade authority InitPins on non-canonical bump ${alt?.[1]} with FAKE IM/launcher ${show(c4)}`);
  });

  // ================= r2-1 (VETO) A: bad debt visible (bankrupt short, unliquidated, shortfall 79 > junior 40). The creator asks for 7 of the
  //   junior; bob opens a FRESH senior ticket. Strict cfg on v4 (exitMode 1): nobody is paid ahead of Core's charge; once the market is
  //   flat bob leaves at the post-charge value. (v1-v3 have no strict mode: the same steps.)
  await guard("r2-1A", async () => { const w = await world("r2-1A", lcfg, { bob: true, exitMode: STRICT }); const s0 = await w.snap();
    const rb = recOf(await acct(w.recB.kp.publicKey)), ra = recOf(await acct(w.recA.kp.publicKey));
    await w.openShort(); const vis = await w.pushPrice(118_000_000n);
    const j = await w.juniorOut(7_000_000n);
    const b = await seniorOut(w, "bob", rb.shares);
    const r = await w.liquidateDave(); cons("r2-1A.cons-after-liq", r.post);
    const sLoss = r.debit > s0.cfg.jv ? r.debit - s0.cfg.jv : 0n, fairB = (sLoss * rb.shares) / s0.cfg.seniorShares, fairA = (sLoss * ra.shares) / s0.cfg.seniorShares;
    const bobFairNet = valOf(rb.shares, s0.cfg) - fairB;
    check("r2-1A.fresh-junior-exit-takes-nothing", j.paid === 0n && junOk(j.done), `loss visible at slot ${vis}; creator asks 7.0: ${show(j.req)}/${show(j.done)}, took ${U(j.paid)}`);
    const boundB = (rb.shares * sLoss) / s0.cfg.seniorShares + 1n;
    if (!V5) check("r2-1A.fresh-senior-ticket-not-paid-ahead", b.paid <= bobFairNet + 2_000n,
      `bob requested after the loss (${show(b.req)}), CompleteExit before Core's charge ${show(b.done)}, paid ${U(b.paid)} vs charge-first fair ${U(bobFairNet)} (Core then charged ${U(r.debit)})`);
    else check("r2-1A.v5-staker-residual-within-bound", b.done === null && b.paid <= bobFairNet + boundB + 2_000n,
      `RESIDUAL (v5 live, disclosed): bob requested after the loss, CompleteExit before Core's ${U(r.debit)} charge ${show(b.done)}, paid ${U(b.paid)} vs charge-first fair ${U(bobFairNet)}: escaped ${U(b.paid > bobFairNet ? b.paid - bobFairNet : 0n)} <= bound ${U(boundB)}`);
    if (ABI === 4) check("r2-1A.strict-refused-1089", b.done === BERR.seniorLocked, `strict cfg: CompleteExit with an open position: ${show(b.done)} (want ${BERR.seniorLocked})`);
    const cl = await w.clearCarol(); const g = await w.gate();
    const later = b.done === null ? { done: null as number | null, paid: 0n } : await seniorLeaveLater(w, "bob");
    const bobTotal = b.paid + later.paid;
    if (!V5) check("r2-1A.bob-leaves-at-net-once-flat", later.done === null && absd(bobTotal, bobFairNet) <= 3_000n,
      `ClearDeadLeg(carol) ${show(cl)}, gate ${g}; bob's exit then ${show(later.done)}: bob got ${U(bobTotal)} in total vs charge-first fair ${U(bobFairNet)}`);
    const post = await w.snap(); const ra2 = recOf(await acct(w.recA.kp.publicKey));
    const aliceVal0 = valOf(ra.shares, s0.cfg), aliceVal1 = valOf(ra2.shares, post.cfg);
    const escB = V5 && bobTotal > bobFairNet ? bobTotal - bobFairNet : 0n;   // v5: what bob escaped lands on the stayers (disclosed)
    check("r2-1A.alice-loss-pro-rata", aliceVal0 - aliceVal1 <= fairA + escB + 2_000n && escB <= boundB + 2_000n, `${V5 ? `v5: + bob's escaped ${U(escB)} (<= bound ${U(boundB)}); ` : ""}alice ${U(aliceVal0)} -> ${U(aliceVal1)}: lost ${U(aliceVal0 - aliceVal1)} vs fair pro-rata ${U(fairA)}`);
  });

  // ================= r2-1 (VETO) R2: shortfall 29 < junior 40, visible. The creator asks for everything above the cushion: seniors must lose 0.
  await guard("r2-1R2", async () => { const w = await world("r2-1R2", lcfg); const s0 = await w.snap();
    await w.openShort(); await w.pushPrice(113_000_000n); const pre = await w.snap();
    const ask = pre.cfg.jv - ((pre.cfg.sv * PARAMS.juniorMinBps) / 10_000n + 1n);
    const j = await w.juniorOut(ask);
    check("r2-1R2.fresh-junior-exit-after-visible-loss", j.paid === 0n, `creator asks ${U(ask)} after mark 113: ${show(j.req)}/${show(j.done)}, took ${U(j.paid)}`);
    const r = await w.liquidateDave(); cons("r2-1R2.cons-after-liq", r.post);
    const seniorLoss = s0.cfg.sv - r.post.cfg.sv;
    check("r2-1R2.seniors-untouched-by-bad-debt-below-junior", r.debit < s0.cfg.jv && seniorLoss === 0n, `Core charged ${U(r.debit)} (< junior ${U(s0.cfg.jv)}); senior loss ${U(seniorLoss)}; junior ${U(r.post.cfg.jv)}`);
  });

  // ================= r3-1 (VETO): cross-market shared capital (the council's fable-xmargin-veto-e2e.ts). dave is short 10 in M and in M2
  //   with shared free capital; both marks at 118; M's own leg shows no shortfall until RefreshLeg(M2) spends the capital; then
  //   Liquidate(M) charges ~130 with no price move. Strict cfg on v4; live residual measured in r3-1L.
  const xworld = async (tag: string, exitMode: bigint) => {
    const w = await world(tag, lcfg, { bob: true, exitMode });
    const M2 = await launch(LP, IM, lcfg, Keypair.generate());
    const carol = Keypair.generate(), dave = Keypair.generate();
    const tc = await tokFor(carol.publicKey), td = await tokFor(dave.publicKey);
    await mintTo(conn, funder, MINT, tc, funder, 2_000_000_000n, [], { commitment: "confirmed" }); await mintTo(conn, funder, MINT, td, funder, 2_000_000_000n, [], { commitment: "confirmed" });
    const pC = await newProgAcct(P, PORTFOLIO_SIZE), pD = await newProgAcct(P, PORTFOLIO_SIZE);
    await sendRaw([pC.ix, initPortfolio(P, { dex: DEX, portfolio: pC.kp.publicKey, owner: carol.publicKey }), pD.ix, initPortfolio(P, { dex: DEX, portfolio: pD.kp.publicKey, owner: dave.publicKey })], [pC.kp, carol, pD.kp, dave]);
    await sendRaw([depositCollateral(P, V, { portfolio: pC.kp.publicKey, depositor: carol.publicKey, sourceToken: tc, amount: 900_000_000n }), depositCollateral(P, V, { portfolio: pD.kp.publicKey, depositor: dave.publicKey, sourceToken: td, amount: 260_000_000n })], [carol, dave]);
    const tr = (m: PublicKey) => trade(P, { dex: DEX, market: m, longPortfolio: pC.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pD.kp.publicKey, shortOwner: dave.publicKey, mode: TRADE_MODE.OPEN, qty: 10_000_000n });
    await sendRaw((await withLegRefresh(conn, [tr(w.L.mkt)], { percolator: P })).instructions, [carol, dave]);
    await sendRaw((await withLegRefresh(conn, [tr(M2.mkt)], { percolator: P })).instructions, [carol, dave]);
    const target = 118_000_000n; await writeFeed(target);
    for (let g = 0; g < 800; g++) {
      const a = parseMarket(await acct(w.L.mkt)).markPrice, b = parseMarket(await acct(M2.mkt)).markPrice;
      if (a === target && b === target) break;
      for (const [adp, mk, mp] of [[w.L.adp, w.L.mkt, a], [M2.adp, M2.mkt, b]] as const) if (mp !== target) { try { await sendRaw([adapterCrank(OA, { cfg: adp, market: mk, feed: src.publicKey, percolator: P })], []); } catch { } }
      if (g % 5 === 4) await writeFeed(target);
      await sleep(250);
      if (g === 799) throw new Error("price push failed");
    }
    await send([sync(w.env)], []);
    const charge = async () => {
      const pre = await w.snap();
      const liq = (await withLegRefresh(conn, [refreshLeg(P, { dex: DEX, market: M2.mkt, portfolio: pD.kp.publicKey }), liquidate(P, V, { market: w.L.mkt, portfolio: pD.kp.publicKey, liquidatorToken: await tokFor(Keypair.generate().publicKey), mode: 0 })], { percolator: P })).instructions;
      await attemptRaw([refreshLeg(P, { dex: DEX, market: M2.mkt, portfolio: pD.kp.publicKey })], []);
      const cl = await attemptRaw(liq, []); await send([sync(w.env)], []); const post = await w.snap();
      return { cl, debit: pre.mkt.buffer - post.mkt.buffer, post };
    };
    const clearCarolX = () => attemptRaw([clearDeadLeg(P, { dex: DEX, market: w.L.mkt, portfolio: pC.kp.publicKey })], []);
    return { w, M2, charge, clearCarolX };
  };
  await guard("r3-1", async () => { const { w, charge, clearCarolX } = await xworld("r3-1", STRICT); const s0 = await w.snap();
    const sw0 = await marketSweep(conn, P, DEX, w.L.mkt);
    const rb = recOf(await acct(w.recB.kp.publicKey)), ra = recOf(await acct(w.recA.kp.publicKey));
    const j = await w.juniorOut(7_000_000n);
    const b = await seniorOut(w, "bob", rb.shares);
    const ch = await charge(); cons("r3-1.cons", ch.post);
    const tShare = (ch.debit * s0.V) / s0.mkt.buffer, sLoss = tShare > s0.cfg.jv ? tShare - s0.cfg.jv : 0n;
    const fairBob = (rb.shares * (s0.cfg.sv - sLoss)) / s0.cfg.seniorShares, fairAlice = (ra.shares * (s0.cfg.sv - sLoss)) / s0.cfg.seniorShares;
    console.log(`  r3-1: client sweep(M) pending before the tickets ${U(sw0.pending)}; RefreshLeg(M2)+Liquidate(M) ${show(ch.cl)} charged ${U(ch.debit)} (tranche part ${U(tShare)}, junior ${U(s0.cfg.jv)})`);
    check("r3-1.charge-happened", ch.cl === null && ch.debit > s0.cfg.jv, `Core charged M.buffer ${U(ch.debit)} > junior ${U(s0.cfg.jv)} with no price move (sweep said ${U(sw0.pending)})`);
    check("r3-1.creator-not-paid-ahead", j.paid === 0n, `creator asks 7.0 before the hidden charge: ${show(j.req)}/${show(j.done)}, took ${U(j.paid)}`);
    const boundB = (rb.shares * sLoss) / s0.cfg.seniorShares + 1n, escB = V5 && b.paid > fairBob ? b.paid - fairBob : 0n;
    if (!V5) check("r3-1.fresh-senior-ticket-not-paid-ahead", b.paid <= fairBob + 2_000n, `bob's exit before the charge ${show(b.done)}: paid ${U(b.paid)} vs charge-first fair ${U(fairBob)}`);
    else check("r3-1.v5-staker-residual-within-bound", b.done === null && escB <= boundB + 2_000n,
      `RESIDUAL (v5 live, disclosed): bob's exit before the hidden charge ${show(b.done)}: paid ${U(b.paid)} vs charge-first fair ${U(fairBob)}: escaped ${U(escB)} <= bound ${U(boundB)}`);
    const ra2 = recOf(await acct(w.recA.kp.publicKey)); const aliceVal = valOf(ra2.shares, ch.post.cfg);
    check("r3-1.stayer-not-diluted", aliceVal + escB + 2_000n >= fairAlice, `${V5 ? `v5: less bob's escaped ${U(escB)}; ` : ""}alice after the charge ${U(aliceVal)} vs charge-first fair ${U(fairAlice)}`);
    if (ABI === 4) { const cl = await clearCarolX(); const later = b.done === null ? { done: null as number | null, paid: 0n } : await seniorLeaveLater(w, "bob");
      check("r3-1.bob-leaves-at-net-once-flat", later.done === null && absd(b.paid + later.paid, fairBob) <= 3_000n, `ClearDeadLeg(carol, M) ${show(cl)}, gate ${await w.gate()}; bob then ${show(later.done)}: ${U(b.paid + later.paid)} in total vs fair ${U(fairBob)}`); }
  });

  // ================= r3-2 (HIGH): 50 open portfolios on the market; a staker exit must still complete (no sweep of every leg)
  await guard("r3-2", async () => { const w = await world("r3-2", lcfg); const N = 25;
    const lo = Keypair.generate(), sh = Keypair.generate(); const tl = await tokFor(lo.publicKey), ts = await tokFor(sh.publicKey);
    await mintTo(conn, funder, MINT, tl, funder, 2_000_000_000n, [], { commitment: "confirmed" }); await mintTo(conn, funder, MINT, ts, funder, 2_000_000_000n, [], { commitment: "confirmed" });
    for (let i = 0; i < N; i++) {
      const a = await newProgAcct(P, PORTFOLIO_SIZE), b = await newProgAcct(P, PORTFOLIO_SIZE);
      await sendRaw([a.ix, initPortfolio(P, { dex: DEX, portfolio: a.kp.publicKey, owner: lo.publicKey }), b.ix, initPortfolio(P, { dex: DEX, portfolio: b.kp.publicKey, owner: sh.publicKey })], [a.kp, lo, b.kp, sh]);
      await sendRaw([depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: lo.publicKey, sourceToken: tl, amount: 20_000_000n }), depositCollateral(P, V, { portfolio: b.kp.publicKey, depositor: sh.publicKey, sourceToken: ts, amount: 20_000_000n }),
        trade(P, { dex: DEX, market: w.L.mkt, longPortfolio: a.kp.publicKey, longOwner: lo.publicKey, shortPortfolio: b.kp.publicKey, shortOwner: sh.publicKey, mode: TRADE_MODE.OPEN, qty: 1_000_000n })], [lo, sh]);
    }
    const m = parseMarket(await acct(w.L.mkt));
    const ra = recOf(await acct(w.recA.kp.publicKey));
    const o = await seniorOut(w, "alice", ra.shares);
    check("r3-2.exit-completes-with-50-open-portfolios", m.activeLegs >= 50n && o.req === null && o.done === null && o.paid > 0n,
      `activeLegs ${m.activeLegs}; alice RequestExit ${show(o.req)}, CompleteExit ${show(o.done)}${ABI === 3 ? " (the v3 client appends the whole sweep: the tx is too large)" : ""}, paid ${U(o.paid)}`);
    if (ABI === 3 && o.done !== null) { const c = await attemptRaw([await completeExit(conn, w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice })], [w.alice]);
      console.log(`  r3-2: CompleteExit without the sweep on e7d25e30: ${show(c)} (${BERR3.sweepIncomplete} = sweepIncomplete)`); }
  });

  // ================= v4 W: the late charge path. Loss 29 < junior 40 visible and NOT liquidated; the oracle goes stale; StartWindDown;
  //   the junior is still locked in WINDDOWN; ClearDeadLeg charges the buffer (Core's late charge, TradeAndLiqOps.lean:391-403); then
  //   ResolveMarket: the junior leaves with what is left, the seniors lose 0, a staker exit lands after resolution.
  await guard("v4W", async () => { const w = await world("v4W", lcfg, { maxStaleness: 316n }); const s0 = await w.snap(); // r12: adapter-class minimum
    await writeFeed(PRICE0); await w.crank();   // maxStaleness 316 (r12 adapter-class minimum): refresh the oracle before trading
    await w.openShort(); await w.pushPrice(113_000_000n);
    const wd = await w.windDown(); const m1 = parseMarket(await acct(w.L.mkt));
    const j1 = await w.juniorOut(1_000_000n);
    check("v4W.junior-locked-in-winddown", wd === null && m1.status === 1 && j1.paid === 0n, `StartWindDown ${show(wd)} (status ${m1.statusName}); creator asks 1.0 with dave's bankrupt short still open: ${show(j1.req)}/${show(j1.done)}, took ${U(j1.paid)}`);
    const pre = await w.snap();
    const cd = await attemptRaw([clearDeadLeg(P, { dex: DEX, market: w.L.mkt, portfolio: w.pDave })], []); await send([sync(w.env)], []);
    const mid = await w.snap(); const debit = pre.mkt.buffer - mid.mkt.buffer;
    const cc = await w.clearCarol(); const rs = await w.resolve(); const m2 = parseMarket(await acct(w.L.mkt));
    check("v4W.late-charge-on-junior", cd === null && debit > 0n && debit < s0.cfg.jv && mid.cfg.sv === s0.cfg.sv, `ClearDeadLeg(dave) in WINDDOWN ${show(cd)} charged ${U(debit)} (< junior ${U(s0.cfg.jv)}): junior ${U(pre.cfg.jv)} -> ${U(mid.cfg.jv)}, senior ${U(mid.cfg.sv)} unchanged`);
    const g = await w.gate(); const jv = (await w.snap()).cfg.jv;
    const j2 = await w.juniorOut(jv);
    check("v4W.junior-free-at-resolution", cc === null && rs === null && m2.status === 2 && j2.done === null && j2.paid + 2_000n >= jv,
      `ClearDeadLeg(carol) ${show(cc)}, ResolveMarket ${show(rs)} (status ${m2.statusName}, gate ${g}); the creator takes all of jv ${U(jv)}: ${show(j2.done)}, paid ${U(j2.paid)}`);
    const ra = recOf(await acct(w.recA.kp.publicKey)); const fairA = valOf(ra.shares, s0.cfg);
    const a = await seniorOut(w, "alice", ra.shares);
    check("v4W.staker-exit-after-resolution", a.done === null && absd(a.paid, fairA) <= 3_000n, `alice after resolution: RequestExit ${show(a.req)}, CompleteExit ${show(a.done)}, paid ${U(a.paid)} vs her full value ${U(fairA)} (the junior took the whole loss)`);
  });

  // ================= v4 L (live mode, default): the documented residual. A staker who exits after a loss larger than the WHOLE junior is
  //   visible and before Core charges it is paid at the live value (Toly's IM buffer-pool rule, #167). Measured, and bounded by theorem
  //   exit_before_charge_bound: escape <= x * (c - jv) / SS + 1. The creator still takes nothing.
  await guard("v4L", async () => { const w = await world("v4L", lcfg, { bob: true }); const s0 = await w.snap();
    const rb = recOf(await acct(w.recB.kp.publicKey));
    await w.openShort(); await w.pushPrice(118_000_000n);
    const j = await w.juniorOut(7_000_000n);
    const b = await seniorOut(w, "bob", rb.shares);
    const r = await w.liquidateDave();
    const c = r.debit, sLoss = c > s0.cfg.jv ? c - s0.cfg.jv : 0n, fairB = (sLoss * rb.shares) / s0.cfg.seniorShares;
    const escape = b.paid > valOf(rb.shares, s0.cfg) - fairB ? b.paid - (valOf(rb.shares, s0.cfg) - fairB) : 0n;
    const bound = (rb.shares * sLoss) / s0.cfg.seniorShares + 1n;
    check("v4L.creator-takes-nothing", j.paid === 0n, `creator asks 7.0 with the loss visible: ${show(j.done)}, took ${U(j.paid)}`);
    check("v4L.residual-within-theorem-bound", escape <= bound + 2_000n,
      `RESIDUAL (live mode, by design): bob exited before Core's ${U(c)} charge (${show(b.done)}), paid ${U(b.paid)}; escaped ${U(escape)} of his ${U(fairB)} share of the ${U(sLoss)} beyond the junior; theorem bound ${U(bound)}; ${V5 ? "v5 has no strict mode: this is the disclosed residual" : "strict mode (r2-1A, r3-1) refuses this exit"}`);
    cons("v4L.cons", r.post);
  });

  // ================= r16c (council lean-buffertranche-r15 #1 / NOTE 5): re-opening after a loss beyond the junior, on chain. The junior takes a loss first,
  //   so it is 0 here. A deposit is refused 1081 while the senior deficit is open; a gain restores the senior claim first, then the junior: refused 1069
  //   (cushion) until the junior that stays covers juniorMinBps of sv + credit; then it lands. At each step the client quote (readTranche ->
  //   stakerQuoteOf -> mintQuote) names the same refusal, and a refusal moves no value.
  if (ABI >= 7) await guard("r16r", async () => { const w = await world("r16r", lcfg);
    await w.openShort(); await w.pushPrice(118_000_000n); await w.liquidateDave();
    const AMT = 10_000_000n;
    const recSh = async () => parseModuleInsReceipt(await acct(w.imRec.kp.publicKey)).shares;
    const donateV = async (dv: bigint) => { const s = await w.snap(), rs = await recSh(); const d = (dv * s.pool.totalShares + rs - 1n) / rs;   // live NAV +dv or a little more
      await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: d })], [w.zed]); await send([sync(w.env)], []); };
    const step = async () => { const recE = await newProgAcct(BT, REC_SIZE), s = await w.snap(), b0 = await tokBal(w.tok.erin);
      const mq = mintQuote(stakerQuoteOf(w.env.cfg, await readTranche(conn, w.env.cfg, w.env.prog), []).books, AMT);
      const code = await attempt([recE.ix, depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: recE.kp.publicKey, freshReceipt: true, owner: w.erin.publicKey, sourceToken: w.tok.erin, amount: AMT })], [recE.kp, w.erin]);
      return { s, mq, code, paid: b0 - (await tokBal(w.tok.erin)), recE, post: await w.snap() }; };
    const a = await step();
    check("r16r.deficit-open-1081", a.s.cfg.jv === 0n && a.s.cfg.claim > a.s.cfg.sv && a.code === BERR.deficitOpen && a.mq.refusal === "deficit-open" && a.paid === 0n,
      `after the loss: sv ${U(a.s.cfg.sv)} < claim ${U(a.s.cfg.claim)}, jv ${U(a.s.cfg.jv)}; erin deposits ${U(AMT)}: ${show(a.code)} (want ${BERR.deficitOpen}), quote ${a.mq.refusal}, paid ${U(a.paid)}`);
    await donateV(a.s.cfg.claim - a.s.cfg.sv);
    const b = await step(); const need = ((b.s.cfg.sv + AMT) * PARAMS.juniorMinBps + 9_999n) / 10_000n;
    check("r16r.claim-restored-cushion-1069", b.s.cfg.sv === b.s.cfg.claim && b.s.cfg.jv < need && b.code === BERR.ratioBreached && b.mq.refusal === "junior-cushion" && b.paid === 0n,
      `gain restored the senior claim first: sv ${U(b.s.cfg.sv)} = claim ${U(b.s.cfg.claim)}, jv ${U(b.s.cfg.jv)} < ${U(need)} (juniorMinBps ${PARAMS.juniorMinBps} of sv + credit); erin: ${show(b.code)} (want ${BERR.ratioBreached}), quote ${b.mq.refusal}, paid ${U(b.paid)}`);
    await donateV(need - b.s.cfg.jv + 1_000_000n);
    const c = await step(); const minted = recOf(await acct(c.recE.kp.publicKey)).shares, credit = c.post.cfg.sv - c.s.cfg.sv;
    check("r16r.junior-restored-lands", c.s.cfg.sv === c.s.cfg.claim && c.code === null && c.mq.refusal === null && minted > 0n && minted === (credit * c.s.cfg.seniorShares) / c.s.cfg.sv && minted <= c.mq.shares && c.paid === AMT,
      `then the junior: jv ${U(c.s.cfg.jv)}; erin deposits ${U(AMT)}: ${show(c.code)}, quote ${c.mq.refusal ?? "lands"} (${c.mq.shares} shares); minted ${minted} for credit ${U(credit)} (floor(credit * ss / sv))`);
    cons("r16r.cons", c.post);
  });

  // ================= r16c (council r15 #1): a loss that takes the tranche's whole value empties the market's buffer (the tranche is its only depositor):
  //   Core winds the market down (final), and the InsuranceModule refuses deposits on a market that is not ACTIVE (PErr.invalidStatus 101), before the
  //   tranche's 1075; a donation to the wound-down market (Core DepositBuffer takes WINDDOWN) gives the senior some value back, deposits stay refused.
  if (ABI >= 7) await guard("r16w", async () => { const w = await world("r16w", lcfg);
    await w.openShort(); await w.pushPrice(150_000_000n); const r = await w.liquidateDave(); const m = parseMarket(await acct(w.L.mkt));
    check("r16w.wipe-winds-market-down", r.post.cfg.sv === 0n && r.post.cfg.jv === 0n && r.post.V === 0n && m.buffer === 0n && m.status === 1 && r.post.cfg.seniorShares > 1_000n,
      `shortfall beyond the buffer: Core charged ${U(r.debit)}; buffer ${U(m.buffer)}, status ${m.statusName}; tranche sv ${U(r.post.cfg.sv)}, jv ${U(r.post.cfg.jv)}, NAV ${U(r.post.V)}, ${r.post.cfg.seniorShares} senior shares`);
    const dep = async () => { const recE = await newProgAcct(BT, REC_SIZE), b0 = await tokBal(w.tok.erin);
      const code = await attempt([recE.ix, depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: recE.kp.publicKey, freshReceipt: true, owner: w.erin.publicKey, sourceToken: w.tok.erin, amount: 10_000_000n })], [recE.kp, w.erin]);
      return { code, paid: b0 - (await tokBal(w.tok.erin)) }; };
    const d1 = await dep();
    check("r16w.deposit-refused-by-im", d1.code === 101 && d1.paid === 0n, `erin deposits 10.0 on the wound-down market: ${show(d1.code)} (want 101, InsuranceModule invalidStatus: deposits need an ACTIVE market), paid ${U(d1.paid)}`);
    await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: 50_000_000n })], [w.zed]); await send([sync(w.env)], []);
    const s2 = await w.snap(); const m2 = parseMarket(await acct(w.L.mkt)); const d2 = await dep();
    check("r16w.donation-does-not-reopen", s2.cfg.sv > 0n && s2.cfg.claim > s2.cfg.sv && m2.status === 1 && d2.code === 101 && d2.paid === 0n,
      `a 50.0 donation to the wound-down market: sv ${U(s2.cfg.sv)} of claim ${U(s2.cfg.claim)}, status ${m2.statusName}; erin deposits 10.0: ${show(d2.code)} (want 101), paid ${U(d2.paid)}`);
    cons("r16w.cons", s2);
  });

  const failed = rows.filter((x) => !x.ok).length;
  const fam = (p: string) => { const rs = rows.filter((x) => x.id.startsWith(p)); return `${p}: ${rs.filter((x) => x.ok).length}/${rs.length}${rs.some((x) => !x.ok) ? " RED" : " green"}`; };
  const summary = ["r1-1", "r1-2", "r1-3", "r1-4", "r2-1", "r3-1", "r3-2", "v4W", "v4L", "r16r", "r16w"].filter((p) => rows.some((x) => x.id.startsWith(p))).map(fam).join("; ");
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed, summary }, null, 1));
  console.log(`\nfamilies: ${summary}`);
  console.log(`\nBTRANCHE FINDINGS-3 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-3 E2E (ABI ${ABI}): fatal`); process.exit(1); });
