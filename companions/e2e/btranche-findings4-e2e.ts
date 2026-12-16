/**
 * BufferTranche FINDINGS-4 e2e (lane lean-buffertranche-fix5): every council lean-buffertranche-r4 finding as on-chain rows, run on
 *   BT_ABI=4  b7757af4 (the v4 ELF r4 reviewed, plean 199d38b)   want RED: r4-1, r4-2, r4-5, r4-7 (r4-3 is a client row)
 *   BT_ABI=5  v5 (this lane)                                      want GREEN: every row
 *   BT_ABI=6  v6 (lane lean-buffertranche-fix6, council r5)       want GREEN: every row (no-staker releases go through a
 *             matured notice; notices mature after 2*exitDelay + 2*exitWindow)
 * Same test file and assertions for both ELFs. Market setup = launcher v7 (head pin) via btranche-world.ts.
 *  r4-1 (VETO): a parked dust leg (two wallets, anyone) keeps the market OPEN with a fresh oracle. Every cfg the program accepts must
 *        let a staker complete: v4 accepts exitMode 1 and then refuses CompleteExit 1089 at every try (ticket re-requested); v5
 *        refuses exitMode 1 at Init (1068) and the live exit completes with the leg still open.
 *  r4-2: with NO real staker the junior protects nobody: it leaves at once even on an OPEN market (v4: 1088); with a staker it stays
 *        locked (1088 on both); after the last staker leaves it is free again.
 *  r4-5: flat market with stakers: an instant cut to the cushion is refused (1084) until a JuniorNotice of exitDelay + exitWindow
 *        slots has matured; deposits during the notice are checked against the junior that stays; minJunior (1085); a staker who
 *        requests when the notice appears is out before it matures; the cut keeps the cushion (1069).
 *  r4-3: the client prints the lock and the live residual with numbers (trancheDisclosure).
 *  r4-7: the jclaim cut rounds up (1 atom on these numbers); the dead shares' value goes to the junior at FINAL.
 *  O13 churn: open -> close -> FLAT (noticed release lands) -> reopen -> 1088.
 * Env: as btranche-findings3-e2e.ts + BT_ABI (4|5), F4_ONLY (comma list of families: mutant runs).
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
import { MARKET_RECORD_SIZE, deriveSplitPda, launchMarket, LaunchParams } from "../client/launcher.js";
import { pushFeedOf, initLauncherV7, activateV7, V7_MAX_STALENESS, V7_MAX_FEED_AGE, V7_MAX_CONF_BPS } from "./btranche-world.js";
import {
  BERR, deriveTranchePda, initTranche, depositSenior, depositJunior, sync, requestExit, completeExit, juniorWithdraw,
  liveNavOf, initPins, verifyTranche, readTranche, GATE, type TrEnv, juniorNotice, juniorExit, trancheDisclosure, EXIT_MODE,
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
  if (!o.noAlice) await send([recA.ix, depositSenior(env, { minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: tok.alice, amount: 100_000_000n })], [recA.kp, alice]);
  if (o.bob) await send([recB.ix, depositSenior(env, { minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: true, owner: bob.publicKey, sourceToken: tok.bob, amount: 60_000_000n })], [recB.kp, bob]);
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
    const c = await attempt([juniorWithdraw(env, { owner: creator.publicKey, destToken: tok.creator, amount })], [creator]); return { done: c, paid: (await tokBal(tok.creator)) - t0 };
  };
  const gate = async () => V4 ? (await readTranche(conn, env.cfg)).gate : -1;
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
  const done = await attempt([completeExit(w.env, { receipt: rec.kp.publicKey, owner: kp.publicKey, destToken: tok })], [kp]);
  return { req, done, paid: (await tokBal(tok)) - t0 };
}
async function completeNow(w: W, who: "alice" | "bob") {
  const rec = who === "alice" ? w.recA : w.recB, kp = who === "alice" ? w.alice : w.bob, tok = who === "alice" ? w.tok.alice : w.tok.bob;
  const t0 = await tokBal(tok);
  const done = await attempt([completeExit(w.env, { receipt: rec.kp.publicKey, owner: kp.publicKey, destToken: tok })], [kp]);
  return { done, paid: (await tokBal(tok)) - t0 };
}
/** exits not blocked forever: once the market is final or flat, a staker whose ticket was refused or expired leaves at the post-charge value */
async function seniorLeaveLater(w: W, who: "alice" | "bob") {
  const rec = who === "alice" ? w.recA : w.recB;
  const r0 = recOf(await acct(rec.kp.publicKey));
  if (r0.pending > 0n && (await slotNow()) + 2n <= r0.unlock + PARAMS.exitWindow) { await waitSlot(r0.unlock); const c = await completeNow(w, who); if (c.done === null) return c; }
  // (re)request every share (an expired ticket is replaced, BT RequestExit), wait the delay, complete
  const o = await seniorOut(w, who, recOf(await acct(rec.kp.publicKey)).shares);
  return { done: o.req === null ? o.done : o.req, paid: o.paid };
}
const junOk = (c: number | null) => c !== null;   // a junior exit that did not land
const ONLY = (process.env.F4_ONLY ?? "").split(",").filter(Boolean);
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

async function main() {
  console.log(`btranche FINDINGS-4 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  await sendRaw([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);
  await writeFeed(PRICE0);
  const lcfg = await launcherCfg(LP, IM);
  const cons = (id: string, s: { cfg: { sv: bigint; jv: bigint }; V: bigint }) => check(id, s.cfg.sv + s.cfg.jv === s.V, `sv ${U(s.cfg.sv)} + jv ${U(s.cfg.jv)} = ${U(s.cfg.sv + s.cfg.jv)} vs live NAV ${U(s.V)}`);

  // ================= r4-1 (VETO): strict mode let anyone's dust leg block every staker exit forever
  await guard("r4-1", async () => {
    const ci = await tryInit(lcfg, EXIT_MODE.strict);
    check("r4-1.strict-init-refused", ci === BERR.badParams, `InitTranche with exitMode 1 (strict): ${show(ci)} (want ${BERR.badParams}: v5 has no strict mode)`);
    const blocked: string[] = [];
    if (ci === null) {   // the program accepted a strict cfg (v4): park a dust leg and try to leave, twice across a ticket expiry
      const ws = await world("r4-1s", lcfg, { exitMode: EXIT_MODE.strict }); await parkDust(ws);
      const ra = recOf(await acct(ws.recA.kp.publicKey));
      for (let k = 0; k < 2; k++) {
        const o = await seniorOut(ws, "alice", ra.shares);
        await ws.crank();
        const later = o.done === null ? null : (await waitSlot(recOf(await acct(ws.recA.kp.publicKey)).unlock + PARAMS.exitWindow / 2n), (await completeNow(ws, "alice")).done);
        blocked.push(`strict try ${k + 1}: request ${show(o.req)}, complete at unlock ${show(o.done)}, mid-window ${show(later)}`);
        if (o.done === null || later === null) break;
        await waitSlot(recOf(await acct(ws.recA.kp.publicKey)).unlock + PARAMS.exitWindow + 2n);   // let the ticket expire, then request again
      }
    }
    const w = await world("r4-1l", lcfg); await parkDust(w); const g = await w.gate(); const m = parseMarket(await acct(w.L.mkt));
    const ra = recOf(await acct(w.recA.kp.publicKey)); const s0 = await w.snap(); const fairA = valOf(ra.shares, s0.cfg);
    const a = await seniorOut(w, "alice", ra.shares);
    const strictOk = blocked.length === 0 || blocked.every((x) => !x.includes("refused"));
    check("r4-1.exit-with-griefer-leg", g === GATE.open && a.done === null && absd(a.paid, fairA) <= 3_000n && strictOk,
      `dust leg parked (oi ${m.oiLong}/${m.oiShort}, activeLegs ${m.activeLegs}, gate ${g}, oracle fresh): every accepted cfg must let alice out. ${blocked.length ? blocked.join("; ") + "; " : ""}live cfg: request ${show(a.req)}, complete ${show(a.done)}, paid ${U(a.paid)} vs value ${U(fairA)}`);
    cons("r4-1.cons", await w.snap());
  });

  // ================= r4-2: the junior with no real staker protects nobody; with one it is a bond
  await guard("r4-2", async () => {
    const w = await world("r4-2", lcfg, { noAlice: true }); await parkDust(w); await send([sync(w.env)], []);
    const s0 = await w.snap(); const g = await w.gate();
    await announceV6(w, s0.cfg.jv);
    const j = await w.juniorOut(s0.cfg.jv);
    check("r4-2.free-without-staker", g === GATE.open && s0.cfg.seniorShares === 0n && j.done === null && j.paid + 2_000n >= s0.cfg.jv,
      `OPEN market (dust leg), no staker (seniorShares ${s0.cfg.seniorShares}): the creator takes all of jv ${U(s0.cfg.jv)}${V6 ? " after a matured notice (v6)" : ""}: ${show(j.done)}, paid ${U(j.paid)}`);
    // a staker arrives (the creator re-posts a junior first: the cushion is checked at deposit)
    await send([depositJunior(w.env, { owner: w.creator.publicKey, sourceToken: w.tok.creator, amount: 30_000_000n })], [w.creator]);
    const dA = await attempt([w.recA.ix, depositSenior(w.env, { minJunior: 0n, receipt: w.recA.kp.publicKey, freshReceipt: true, owner: w.alice.publicKey, sourceToken: w.tok.alice, amount: 100_000_000n })], [w.recA.kp, w.alice]);
    const j2 = await w.juniorOut(5_000_000n);
    check("r4-2.locked-with-staker", dA === null && j2.done === BERR.juniorLocked && j2.paid === 0n, `alice deposits 100 (${show(dA)}); OPEN market: JuniorWithdraw 5: ${show(j2.done)} (want ${BERR.juniorLocked})`);
    const ra = recOf(await acct(w.recA.kp.publicKey)); const a = await seniorOut(w, "alice", ra.shares);
    const s1 = await w.snap(); await announceV6(w, s1.cfg.jv); const j3 = await w.juniorOut(s1.cfg.jv);
    check("r4-2.free-after-last-staker", a.done === null && s1.cfg.seniorShares <= 1_000n && j3.done === null && j3.paid + 2_000n >= s1.cfg.jv,
      `alice leaves with the leg still open (${show(a.done)}, paid ${U(a.paid)}); seniorShares ${s1.cfg.seniorShares} (dead only): the creator takes jv ${U(s1.cfg.jv)}: ${show(j3.done)}`);
    cons("r4-2.cons", await w.snap());
  });

  // ================= r4-5: a cushion cut on a flat market needs a public notice the stakers can act on
  await guard("r4-5", async () => {
    const w = await world("r4-5", lcfg); await send([sync(w.env)], []); const s0 = await w.snap(); const g = await w.gate();
    const j0 = await w.juniorOut(10_000_000n);
    check("r4-5.instant-cut-refused", g === GATE.flat && j0.done === BERR.noticeRequired && j0.paid === 0n, `flat market, stakers in: JuniorWithdraw 10 with no notice: ${show(j0.done)} (want ${BERR.noticeRequired}), took ${U(j0.paid)}`);
    const n = await attempt([juniorNotice(BT, w.env.cfg, { owner: w.creator.publicKey, amount: 10_000_000n })], [w.creator]); const nSlot = await slotNow();
    const ra = recOf(await acct(w.recA.kp.publicKey)); const aReq = await attempt([reqIx(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, shares: ra.shares / 10n })], [w.alice]);
    const c1 = await cfgV5(w);
    check("r4-5.notice-recorded", n === null && c1.jPending === 10_000_000n && c1.jUnlock >= nSlot + NOTICE_WAIT - 3n,
      `JuniorNotice 10: ${show(n)}; jPending ${U(c1.jPending)}, usable from slot ${c1.jUnlock} (notice at ~${nSlot} + ${V6 ? "2*" : ""}exitDelay ${PARAMS.exitDelay} + exitWindow ${PARAMS.exitWindow})`);
    const j1 = await w.juniorOut(10_000_000n);
    check("r4-5.notice-not-matured", j1.done === BERR.noticeRequired, `JuniorWithdraw 10 before slot ${c1.jUnlock}: ${show(j1.done)} (want ${BERR.noticeRequired})`);
    // a newcomer is checked against the junior that stays (jv - jPending), and may ask for a minimum
    const carolRec = await newProgAcct(BT, REC_SIZE);
    const d1 = await attempt([carolRec.ix, depositSenior(w.env, { minJunior: 0n, receipt: carolRec.kp.publicKey, freshReceipt: true, owner: w.carol.publicKey, sourceToken: w.tok.carol, amount: 60_000_000n })], [carolRec.kp, w.carol]);
    check("r4-5.deposit-vs-kept", d1 === BERR.ratioBreached, `carol deposits 60 during the notice: kept junior ${U(c1.jv - c1.jPending)} vs 20% of ${U(c1.sv + 60_000_000n)}: ${show(d1)} (want ${BERR.ratioBreached}; the announced 10 does not count)`);
    const kept = c1.jv - c1.jPending;
    const d2 = await attempt([carolRec.ix, depositSenior(w.env, { receipt: carolRec.kp.publicKey, freshReceipt: true, owner: w.carol.publicKey, sourceToken: w.tok.carol, amount: 5_000_000n, minJunior: kept + 1n })], [carolRec.kp, w.carol]);
    const d3 = await attempt([carolRec.ix, depositSenior(w.env, { receipt: carolRec.kp.publicKey, freshReceipt: true, owner: w.carol.publicKey, sourceToken: w.tok.carol, amount: 5_000_000n, minJunior: kept })], [carolRec.kp, w.carol]);
    check("r4-5.min-junior", d2 === BERR.juniorBelowMin && d3 === null, `carol deposits 5 asking minJunior ${U(kept + 1n)}: ${show(d2)} (want ${BERR.juniorBelowMin}); asking ${U(kept)}: ${show(d3)}`);
    // alice asked to leave when the notice appeared: she is out before it can be used
    let aDone: number | null = -3, aSlot = 0n;
    if (aReq === null) { await waitSlot(recOf(await acct(w.recA.kp.publicKey)).unlock); const c = await completeNow(w, "alice"); aDone = c.done; aSlot = await slotNow(); }
    check("r4-5.staker-out-before-cut", aReq === null && aDone === null && aSlot <= c1.jUnlock, `alice requested at the notice (${show(aReq)}), completed ${show(aDone)} at slot ${aSlot} <= notice usable slot ${c1.jUnlock}`);
    await waitSlot(c1.jUnlock);
    const j2 = await w.juniorOut(15_000_000n);
    check("r4-5.amount-above-notice", j2.done === BERR.noticeRequired, `matured notice of 10; JuniorWithdraw 15: ${show(j2.done)} (want ${BERR.noticeRequired})`);
    const j3 = await w.juniorOut(10_000_000n); const c3 = await cfgV5(w);
    check("r4-5.noticed-cut-lands", j3.done === null && j3.paid + 2_000n >= 10_000_000n && c3.jPending === 0n && c3.jv * 10_000n >= c3.sv * PARAMS.juniorMinBps,
      `JuniorWithdraw 10 after the notice: ${show(j3.done)}, paid ${U(j3.paid)}; jPending ${U(c3.jPending)}; jv ${U(c3.jv)} >= 20% of senior ${U(c3.sv)}`);
    // a second notice above the cushion: the cut must still keep the cushion
    const over = c3.jv - (c3.sv * PARAMS.juniorMinBps) / 10_000n + 1_000_000n;
    await attempt([juniorNotice(BT, w.env.cfg, { owner: w.creator.publicKey, amount: over })], [w.creator]); await waitSlot((await cfgV5(w)).jUnlock);
    const j4 = await w.juniorOut(over);
    check("r4-5.cut-keeps-cushion", j4.done === BERR.ratioBreached && j4.paid === 0n, `matured notice ${U(over)} (1.0 past the cushion of jv ${U(c3.jv)} vs senior ${U(c3.sv)}): ${show(j4.done)} (want ${BERR.ratioBreached})`);
    cons("r4-5.cons", await w.snap());
  });

  // ================= r4-3: the lock and the live residual are in client output
  await guard("r4-3", async () => {
    const w = await world("r4-3", lcfg, { bob: true }); const t = await readTranche(conn, w.env.cfg); const lines = trancheDisclosure(t);
    const all = lines.join("\n");
    check("r4-3.client-discloses", ["whole life", "ANY single open position", "Residual", "A gets 50 (fair 30)", "B keeps 10 (fair 30)", "Direct InsuranceModule"].every((k) => all.includes(k)),
      `trancheDisclosure (client/btranche.ts) prints ${lines.length} lines: ${lines.map((x) => x.slice(0, 70)).join(" | ")}`);
    console.log(lines.map((x) => `    | ${x}`).join("\n"));
  });

  // ================= r4-7 LOW: the jclaim cut rounds up; the dead shares' value goes to the junior at FINAL
  await guard("r4-7", async () => {
    const w = await world("r4-7", lcfg, { noAlice: true });
    await w.openShort(); await w.pushPrice(113_000_000n); const r = await w.liquidateDave(); const cl = await w.clearCarol(); await send([sync(w.env)], []);
    const s0 = await w.snap(); const jv = s0.cfg.jv, jc = s0.cfg.jclaim;
    let a = jv / 3n; while ((a * jc) % jv === 0n) a += 1n;
    const want = juniorExit(a, jv, jc, 5)[2], v4 = juniorExit(a, jv, jc, 4)[2];
    await announceV6(w, a);
    const j = await w.juniorOut(a); const s1 = await w.snap();
    check("r4-7.jclaim-ceil", r.debit > 0n && cl === null && jc > jv && j.done === null && s1.cfg.jclaim === want,
      `charge ${U(r.debit)} left jv ${jv} < jclaim ${jc}; flat (ClearDeadLeg ${show(cl)}); JuniorWithdraw ${a}: ${show(j.done)}; jclaim ${s1.cfg.jclaim} (want ceil cut ${want}; the v4 floor cut gives ${v4})`);
    // dead shares: a staker comes and goes, the market resolves, the creator takes jv + the dead shares' value
    const w2 = await world("r4-7d", lcfg, { maxStaleness: 316n }); // r12: adapter-class minimum
    const ra = recOf(await acct(w2.recA.kp.publicKey)); const a2 = await seniorOut(w2, "alice", ra.shares);
    const wd = await w2.windDown(); const rs = await w2.resolve(); await send([sync(w2.env)], []);
    const t0 = await w2.snap(); const g = await w2.gate();
    const j2 = await w2.juniorOut(t0.cfg.jv + t0.cfg.sv); const t1 = await w2.snap();
    check("r4-7.dead-shares-to-junior", a2.done === null && wd === null && rs === null && g === GATE.final && t0.cfg.sv > 0n && j2.done === null && t1.cfg.sv === 0n,
      `alice left (${show(a2.done)}); StartWindDown ${show(wd)}, ResolveMarket ${show(rs)}, gate ${g}; dead shares hold ${t0.cfg.sv} atoms, jv ${t0.cfg.jv}; JuniorWithdraw jv + dead: ${show(j2.done)}, paid ${j2.paid}; sv after ${t1.cfg.sv}`);
  });

  // ================= O13 churn: positions open and close; the gate follows Core's counters exactly
  await guard("O13", async () => {
    const w = await world("O13", lcfg, { bob: true }); const g0 = await w.gate();
    const n = await attempt([juniorNotice(BT, w.env.cfg, { owner: w.creator.publicKey, amount: 5_000_000n })], [w.creator]);
    const d = await parkDust(w); const g1 = await w.gate(); const j1 = await w.juniorOut(5_000_000n);
    await waitSlot((await cfgV5(w)).jUnlock);
    const j2 = await w.juniorOut(5_000_000n);
    await writeFeed(PRICE0); await w.crank();
    await sendRaw([tradeClose(P, { dex: DEX, market: w.L.mkt, longPortfolio: d.pE, longOwner: w.erin.publicKey, shortPortfolio: d.pZ, shortOwner: w.zed.publicKey, qty: 10_000n })], [w.erin, w.zed]);
    const m = parseMarket(await acct(w.L.mkt)); const g2 = await w.gate(); const j3 = await w.juniorOut(5_000_000n);
    check("O13.churn", g0 === GATE.flat && n === null && g1 === GATE.open && j1.done === BERR.juniorLocked && j2.done === BERR.juniorLocked && g2 === GATE.flat && j3.done === null,
      `flat ${g0}; notice ${show(n)}; dust leg -> gate ${g1}: withdraw ${show(j1.done)}, after the notice matured ${show(j2.done)}; close -> oi ${m.oiLong}/${m.oiShort} raw ${m.rawBasisLong}/${m.rawBasisShort} legs ${m.activeLegs}, gate ${g2}: withdraw ${show(j3.done)}`);
    await parkDust(w); const j4 = await w.juniorOut(1_000_000n);
    check("O13.reopen-locks", (await w.gate()) === GATE.open && j4.done === BERR.juniorLocked, `a new dust leg: gate OPEN, withdraw ${show(j4.done)} (want ${BERR.juniorLocked})`);
    cons("O13.cons", await w.snap());
  });

  const failed = rows.filter((x) => !x.ok).length;
  const fam = (p: string) => { const rs = rows.filter((x) => x.id.startsWith(p)); return `${p}: ${rs.filter((x) => x.ok).length}/${rs.length}${rs.some((x) => !x.ok) ? " RED" : " green"}`; };
  const summary = ["r4-1", "r4-2", "r4-5", "r4-3", "r4-7", "O13"].filter((p) => rows.some((x) => x.id.startsWith(p))).map(fam).join("; ");
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed, summary }, null, 1));
  console.log(`\nfamilies: ${summary}`);
  console.log(`\nBTRANCHE FINDINGS-4 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-4 E2E (ABI ${ABI}): fatal`); process.exit(1); });
