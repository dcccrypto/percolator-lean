/**
 * BufferTranche FINDINGS-7 e2e (lane lean-launcher-fix8): council lean-launcher-r8 #3 as on-chain rows. InitTranche must apply the launcher's
 * WHOLE verified rule now (`Launcher.verifiedNow`): live Core state (r7) AND the mark within 2% of the price the pinned oracle reads now (r8),
 * so a market whose mark still moves but is far from its feed (r8 A1-A3) is not admitted on the strength of its record byte.
 *   BT3  verified market (byte 1), OI open, feed -7%, landed cranks (age small, markLive true): the mark is ~6% off the feed: InitTranche
 *        refused 1066 (reviewed BufferTranche 2dc3e52d: landed).
 *   BT4  control: the same with the feed -0.4% (inside the band): InitTranche lands.
 *   BT5  a forged leg account (another key holding the same Pyth bytes) cannot stand in for the pinned feed: refused (2dc3e52d: landed).
 *   BT6  another genuine launcher cfg in place of the record's cfg: refused (2dc3e52d: landed).
 * Env: as btranche-findings6-e2e.ts (BT_ABI=6).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import {
  deriveDexVault, initPortfolio, depositCollateral, trade, deriveOracleAuth, adapterInit, adapterCrank, liquidate, depositBuffer,
  startWindDown, clearDeadLeg, resolveMarket, refreshLeg, tradeClose,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { withLegRefresh } from "../../work/percolator-cli-local/src/lean/refresh.js";
import { deriveInsPool, insInitPool, parseInsPool, parseModuleInsReceipt, MODULE_INS_RECEIPT_SIZE } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { MARKET_RECORD_SIZE, deriveSplitPda, launchMarket, LaunchParams, unverifyMark } from "../client/launcher.js";
import { pushFeedOf, initLauncherV7, activateV7, V7_MAX_STALENESS, V7_MAX_FEED_AGE, V7_MAX_CONF_BPS } from "./btranche-world.js";
import {
  BERR, deriveTranchePda, initTranche, depositSenior, depositJunior, sync, requestExit, completeExit, juniorWithdraw,
  liveNavOf, initPins, verifyTranche, readTranche, GATE, type TrEnv, juniorNotice, juniorExit, trancheDisclosure, EXIT_MODE,
  quoteStakerDeposit, stakerDeposit, stakerQuoteOf, juniorKept, noticeExpiryOf,
} from "../client/btranche.js";
import { trancheVerifyAccounts } from "../client/btranche.js";

const ABI = Number(process.env.BT_ABI ?? "5");
const V4 = ABI >= 4, V5 = ABI >= 5, V6 = ABI >= 6;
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
const send = sendRaw;   // findings4 runs on ABI 4 (the r4-reviewed v4 ELF b7757af4) and ABI 5 (v5): fixed account lists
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
async function world(tag: string, lcfg: LCfg, o: { bob?: boolean; maxStaleness?: bigint; exitMode?: bigint; noAlice?: boolean } = {}) {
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
  if (!o.noAlice) await send([recA.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: tok.alice, amount: 100_000_000n })], [recA.kp, alice]);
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
  /** creator junior exit of `amount` now: one JuniorWithdraw */
  const juniorOut = async (amount: bigint) => {
    const t0 = await tokBal(tok.creator);
    const c = await attempt([await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: tok.creator, amount })], [creator]); return { done: c, paid: (await tokBal(tok.creator)) - t0 };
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
const junOk = (c: number | null) => c !== null;   // a junior exit that did not land
const ONLY = (process.env.F5_ONLY ?? process.env.F4_ONLY ?? "").split(",").filter(Boolean);
async function guard(name: string, fn: () => Promise<void>) { if (ONLY.length && !ONLY.includes(name)) return; try { await fn(); } catch (e: any) { check(`${name}.fatal`, false, `${e?.message ?? e} ${(e?.logs ?? []).slice(-3).join(" | ")}`); } }
/** a well-margined dust position: erin long / zed short 0.01 at $100 (anyone can do this, it costs nothing) */
async function parkDust(w: W) {
  const pE = await newProgAcct(P, PORTFOLIO_SIZE), pZ = await newProgAcct(P, PORTFOLIO_SIZE);
  await sendRaw([pE.ix, initPortfolio(P, { dex: DEX, portfolio: pE.kp.publicKey, owner: w.erin.publicKey }), pZ.ix, initPortfolio(P, { dex: DEX, portfolio: pZ.kp.publicKey, owner: w.zed.publicKey })], [pE.kp, w.erin, pZ.kp, w.zed]);
  await sendRaw([depositCollateral(P, V, { portfolio: pE.kp.publicKey, depositor: w.erin.publicKey, sourceToken: w.tok.erin, amount: 5_000_000n }), depositCollateral(P, V, { portfolio: pZ.kp.publicKey, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: 5_000_000n })], [w.erin, w.zed]);
  await writeFeed(PRICE0); await w.crank();
  await sendRaw([trade(P, { dex: DEX, market: w.L.mkt, longPortfolio: pE.kp.publicKey, longOwner: w.erin.publicKey, shortPortfolio: pZ.kp.publicKey, shortOwner: w.zed.publicKey, mode: TRADE_MODE.OPEN, qty: 10_000n })], [w.erin, w.zed]);
  return { pE: pE.kp.publicKey, pZ: pZ.kp.publicKey };
}
/** InitTranche alone with `exitMode` on a fresh launched market: null if it landed, else the code */
async function tryInit(lcfg: LCfg, exitMode: bigint) {
  const creator = Keypair.generate(); await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })], []);
  const L = await launch(LP, IM, lcfg, creator);
  const trCfg = await newProgAcct(BT, CFG_SIZE); const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey); const staging = await tokFor(PDA);
  const imRec = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
  return attemptRaw([trCfg.ix, imRec.ix, await initIx({ prog: BT, cfg: trCfg.kp.publicKey, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec,
    juniorOwner: creator.publicKey, staging, imReceipt: imRec.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: { ...PARAMS, exitMode } })], [trCfg.kp, imRec.kp, creator]);
}
const cfgV5 = async (w: W) => { const b = await acct(w.env.cfg); return { ...cfgOf(b), version: b[5], exitMode: u64(b, 384) }; };
/** v6: a release on a market that is not FINAL needs a matured notice, also with no real staker: post it and wait (no-op before v6) */
const NOTICE_WAIT = V6 ? 2n * PARAMS.exitDelay + 2n * PARAMS.exitWindow : PARAMS.exitDelay + PARAMS.exitWindow;
async function announceV6(w: W, amount: bigint) { if (!V6) return; await send([juniorNotice(BT, w.env.cfg, { owner: w.creator.publicKey, amount })], [w.creator]); await waitSlot((await cfgV5(w)).jUnlock); }

const EXPECT = { percProg: P, imProg: IM, launcherProg: LP };
/** a staker deposit through the client staker path; on a cfg the client flags (v5) it falls back to the raw 25 B form with the same
 *  minJunior, so the chain behaviour is compared like for like */
function stakerIx(env: TrEnv, q: Awaited<ReturnType<typeof quoteStakerDeposit>>, a: { receipt: PublicKey; freshReceipt: boolean; owner: PublicKey; sourceToken: PublicKey; amount: bigint }) {
  return q.problems.length || q.depositsBlocked ? depositSenior(env, { ...a, minShares: a.minShares ?? 0n, minJunior: q.minJunior }) : stakerDeposit(env, q, a).ix;
}
const ix17 = (ix: TransactionInstruction) => new TransactionInstruction({ programId: ix.programId, keys: ix.keys, data: ix.data.subarray(0, 17) });

async function main() {
  console.log(`btranche FINDINGS-7 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  await sendRaw([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);
  await writeFeed(PRICE0);
  const lcfg = await launcherCfg(LP, IM);
  const verifiedByte = async (rec: PublicKey) => (await acct(rec))[5];
  type Lm = { rec: PublicKey; mkt: PublicKey; pool: PublicKey; adp: PublicKey };
  const tryInitV = async (L: Lm, creator: Keypair, verify?: { launcherCfg: PublicKey; oracleCfg: PublicKey; legs: PublicKey[] }) => {
    const trCfg = await newProgAcct(BT, CFG_SIZE); const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey); const staging = await tokFor(PDA);
    const imRec = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
    return attemptRaw([trCfg.ix, imRec.ix, await initIx({ prog: BT, cfg: trCfg.kp.publicKey, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec,
      juniorOwner: creator.publicKey, staging, imReceipt: imRec.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS, ...(verify ? { verify } : {}) })], [trCfg.kp, imRec.kp, creator]);
  };
  const mkCreator = async () => { const c = Keypair.generate(); await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: c.publicKey, lamports: 50_000_000 })], []); return c; };
  const crankL = (L: Lm) => adapterCrank(OA, { cfg: L.adp, market: L.mkt, feed: src.publicKey, percolator: P });
  /** OI ~$1,000 (alice long / bob short) so Core clamps the mark instead of snapping an empty market to the feed */
  const openOi = async (L: Lm) => { const a = Keypair.generate(), b = Keypair.generate(); const ta = await tokFor(a.publicKey), tb = await tokFor(b.publicKey);
    for (const t of [ta, tb]) await mintTo(conn, funder, MINT, t, funder, 2_000_000_000n, [], { commitment: "confirmed" });
    const pa = await newProgAcct(P, PORTFOLIO_SIZE), pb = await newProgAcct(P, PORTFOLIO_SIZE);
    await sendRaw([pa.ix, initPortfolio(P, { dex: DEX, portfolio: pa.kp.publicKey, owner: a.publicKey }), pb.ix, initPortfolio(P, { dex: DEX, portfolio: pb.kp.publicKey, owner: b.publicKey })], [pa.kp, a, pb.kp, b]);
    await sendRaw([depositCollateral(P, V, { portfolio: pa.kp.publicKey, depositor: a.publicKey, sourceToken: ta, amount: 500_000_000n }), depositCollateral(P, V, { portfolio: pb.kp.publicKey, depositor: b.publicKey, sourceToken: tb, amount: 500_000_000n })], [a, b]);
    return attemptRaw([trade(P, { dex: DEX, market: L.mkt, longPortfolio: pa.kp.publicKey, longOwner: a.publicKey, shortPortfolio: pb.kp.publicKey, shortOwner: b.publicKey, mode: TRADE_MODE.OPEN, qty: 10_000_000n })], [a, b]); };
  /** a verified market with OI whose feed moved to `px`, `n` spaced landed cranks; returns the mark, its age and its distance (bps of the feed) */
  const deviated = async (px: bigint, n: number) => {
    const c = await mkCreator(); const L = await launch(LP, IM, lcfg, c); const oi = await openOi(L);
    await writeFeed(px); const errs: string[] = [];
    for (let i = 0; i < n; i++) { await waitSlot(parseMarket(await acct(L.mkt)).lastOracleSlot + 3n); await writeFeed(px); errs.push(show(await attemptRaw([crankL(L)], []))); }
    await writeFeed(px); const m = parseMarket(await acct(L.mkt)); const age = (await slotNow()) - m.lastOracleSlot;
    const off = ((m.markPrice > px ? m.markPrice - px : px - m.markPrice) * 10_000n) / px;
    return { c, L, oi, errs, m, age, off, pre: `verified market (byte ${await verifiedByte(L.rec)}), maxMoveBps ${m.maxMoveBps}, OI (${show(oi)}); feed ${PRICE0} -> ${px}: cranks ${errs.join(",")}; mark ${m.markPrice} = ${off} bps off the feed, age ${age}` };
  };

  { const r = await deviated(93_000_000n, 2); const e = await tryInitV(r.L, r.c);
    check("BT3.verified-byte-mark-far-from-feed-refused", r.oi === null && r.errs.every((x) => x === "LANDED") && r.age <= 150n && r.off > 200n && (await verifiedByte(r.L.rec)) === 1 && e === BERR.badRecord,
      `${r.pre} (markLive true: still moving): InitTranche ${show(e)} (want refused ${BERR.badRecord}: more than 2% from the source)`); }
  { const r = await deviated(99_600_000n, 1); const e = await tryInitV(r.L, r.c);
    check("BT4.mark-inside-band-init-lands", r.oi === null && r.off <= 200n && e === null, `control: ${r.pre}: InitTranche ${show(e)} (want LANDED)`); }
  { const c = await mkCreator(); const L = await launch(LP, IM, lcfg, c); await writeFeed(PRICE0);
    const forged = Keypair.generate().publicKey; await localSetFeed(conn, forged, await acct(PFEED));
    const ver = await trancheVerifyAccounts(conn, L.rec); const e = await tryInitV(L, c, { ...ver, legs: [forged] });
    check("BT5.forged-leg-refused", e !== null, `fresh verified market, the leg account replaced by a forged account holding the same Pyth bytes: InitTranche ${show(e)} (want refused)`); }
  { const c = await mkCreator(); const L = await launch(LP, IM, lcfg, c); const lcfg2 = await launcherCfg(LP, IM);
    const ver = await trancheVerifyAccounts(conn, L.rec); const e = await tryInitV(L, c, { ...ver, launcherCfg: lcfg2.cfg });
    check("BT6.other-launcher-cfg-refused", e !== null, `fresh verified market, another genuine launcher cfg passed as the record's cfg: InitTranche ${show(e)} (want refused)`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nBTRANCHE FINDINGS-7 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-7 E2E (ABI ${ABI}): fatal`); process.exit(1); });
