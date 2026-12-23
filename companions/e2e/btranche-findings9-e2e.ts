/**
 * BufferTranche FINDINGS-9 e2e (lane beta/bt-text, r13): council lean-buffertranche-r12 veto A5 as on-chain rows (decision PROD-028).
 * A permissionless Core DepositBuffer donation raises the senior value per share. On the r12 ELF (220b441f, cfg version 6) a victim's senior
 * deposit then mints floor(credit * ss / sv) shares: with one real share in, 1990 USDC mints 1 share worth about 1040 USDC and the rest stays
 * with the earlier share holders (the only guard was the caller's minShares, which the client defaulted to 0). v7 refuses a deposit whose minted shares are worth
 * more than 1 bp less than the credit (error 1090) and a deposit that mints 0 shares (1074).
 *   BT_ABI=6  r12 ELF 220b441f   want RED: D1.inflation-refused, D1.victim-funds-intact, D1.boundary-over-refused, D1.cfg-version
 *   BT_ABI=7  v7                 want GREEN: every row
 * Same test file and assertions for both ELFs. Market setup = launcher v7 (head pin) via btranche-world.ts.
 *  D1.inflation-*      the veto repro: first deposit (1 real share), a 1.3M donation, the victim's 1990 deposit with minShares 0 (the old default).
 *  D1.zero-shares      the same state, a deposit worth less than one share: refused 1074.
 *  D1.first-deposit    the first deposit (price 1, dead shares 1000) is not guarded and lands.
 *  D1.fair-*           a deposit at a fair price lands (staker path, minShares from the live quote); minShares exact lands, one more is refused 1079.
 *  D1.boundary-*       a price of about 1000 atoms per share: a deposit whose rounding loss is just under 1 bp lands, just over is refused 1090.
 *  D1.stage2-*         a price of about 1.1 atoms per share: a deposit that only the second `require` of requirePriceGuard refuses (mutant Bt13NoStage2 lands it).
 *  D1.client-*         the staker path quotes the share price and refuses the inflated deposit before sending it.
 *  G392.*              #392 (a record bound from an account with 0 lamports is deleted at the end of the transaction, the effect stays): InitTranche with a ghost cfg or a ghost IM
 *                      receipt and DepositSenior with a ghost fresh receipt (System Allocate + Assign in the same transaction) are refused AccountNotRentExempt, each with a funded control that lands.
 * Env: as btranche-findings5-e2e.ts (BT_ABI=7); F9_ONLY (comma list of families: mutant runs).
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
  quoteStakerDeposit, stakerDeposit, stakerQuoteOf, juniorKept, noticeExpiryOf, mintQuote, mintGuardOk, mintLines,
} from "../client/btranche.js";
import { trancheVerifyAccounts } from "../client/btranche.js";

const ABI = Number(process.env.BT_ABI ?? "7");
const V4 = ABI >= 4, V5 = ABI >= 5, V6 = ABI >= 6, V7 = ABI >= 7;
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
async function world(tag: string, lcfg: LCfg, o: { bob?: boolean; maxStaleness?: bigint; exitMode?: bigint; noAlice?: boolean; junior?: bigint; minDeposit?: bigint; mint?: Record<string, bigint> } = {}) {
  const creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), carol = Keypair.generate(), dave = Keypair.generate(), erin = Keypair.generate(), zed = Keypair.generate();
  await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })], []);
  const L = await launch(LP, IM, lcfg, creator, o.maxStaleness);
  const trCfg = await newProgAcct(BT, CFG_SIZE); const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey);
  const staging = await tokFor(PDA);
  const tok: Record<string, PublicKey> = {};
  for (const [n, k] of Object.entries({ creator, alice, bob, carol, dave, erin, zed })) { tok[n] = await tokFor(k.publicKey); await mintTo(conn, funder, MINT, tok[n], funder, 2_000_000_000n, [], { commitment: "confirmed" }); }
  for (const [n, amt] of Object.entries(o.mint ?? {})) await mintTo(conn, funder, MINT, tok[n], funder, amt, [], { commitment: "confirmed" });
  const imRec = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
  await sendRaw([trCfg.ix, imRec.ix, await initIx({ prog: BT, cfg: trCfg.kp.publicKey, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec,
    juniorOwner: creator.publicKey, staging, imReceipt: imRec.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: { ...PARAMS, exitMode: o.exitMode ?? 0n, minDeposit: o.minDeposit ?? PARAMS.minDeposit } })], [trCfg.kp, imRec.kp, creator]);
  const env: TrEnv = { prog: BT, cfg: trCfg.kp.publicKey, staging, imReceipt: imRec.kp.publicKey, pool: L.pool, dex: DEX, market: L.mkt, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: IM, percProg: P };
  await send([depositJunior(env, { owner: creator.publicKey, sourceToken: tok.creator, amount: o.junior ?? 40_000_000n, imReceiptSigner: true })], [creator, imRec.kp]);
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
const ONLY = (process.env.F9_ONLY ?? "").split(",").filter(Boolean);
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

const liveQuote = async (w: { env: TrEnv }) => stakerQuoteOf(w.env.cfg, await readTranche(conn, w.env.cfg), []);   // no verifyTranche: the r12 ELF is cfg version 6
const lossPct = (credit: bigint, shares: bigint, c: { sv: bigint; seniorShares: bigint }) => (shares * c.sv) / c.seniorShares;
async function donate(w: W, amount: bigint) { await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount })], [w.zed]); await send([sync(w.env)], []); }
async function victim(w: W, who: "bob" | "erin", amount: bigint, minShares: bigint, fresh = true) {
  const kp = who === "bob" ? w.bob : w.erin, rec = who === "bob" ? w.recB : await newProgAcct(BT, REC_SIZE);
  const t0 = await tokBal(w.tok[who]); const c0 = cfgOf(await acct(w.env.cfg));
  const code = await attempt([rec.ix, depositSenior(w.env, { minJunior: 0n, minShares, receipt: rec.kp.publicKey, freshReceipt: fresh, owner: kp.publicKey, sourceToken: w.tok[who], amount })], [rec.kp, kp]);
  const t1 = await tokBal(w.tok[who]); const c1 = cfgOf(await acct(w.env.cfg));
  const shares = code === null ? recOf(await acct(rec.kp.publicKey)).shares : 0n;
  return { code, paid: t0 - t1, shares, c0, c1, credit: c1.sv - c0.sv, rec };
}

async function main() {
  console.log(`btranche FINDINGS-9 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  await sendRaw([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);
  await writeFeed(PRICE0);
  const lcfg = await launcherCfg(LP, IM);
  const USDC = 1_000_000n;
  const cons = (id: string, s: { cfg: { sv: bigint; jv: bigint }; V: bigint }) => check(id, s.cfg.sv + s.cfg.jv === s.V, `sv ${U(s.cfg.sv)} + jv ${U(s.cfg.jv)} = ${U(s.cfg.sv + s.cfg.jv)} vs live NAV ${U(s.V)}`);

  // ================= D1 (veto A5): the share price is raised by a donation; the victim deposits with minShares 0
  await guard("D1", async () => {
    const w = await world("d1a", lcfg, { noAlice: true, junior: 250_000n * USDC, minDeposit: 1_001n, mint: { creator: 300_000n * USDC, zed: 1_400_000n * USDC, bob: 4_000n * USDC, erin: 10n * USDC } });
    // the attacker's own first deposit: 1002 atoms = credit 1002, 1000 dead shares + 2 real ones (price 1, `reseed`)
    const recA = await newProgAcct(BT, REC_SIZE);
    const dA = await attempt([recA.ix, depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: w.alice.publicKey, sourceToken: w.tok.alice, amount: 1_002n })], [recA.kp, w.alice]);
    const sA = await w.snap(); const shA = dA === null ? recOf(await acct(recA.kp.publicKey)).shares : 0n;
    check("D1.first-deposit", dA === null && shA === sA.cfg.sv - 1_000n && sA.cfg.seniorShares === sA.cfg.sv && shA >= 1n,
      `first deposit 1002 atoms (reseed, price 1, no guard): ${show(dA)}; ${shA} real share(s) + 1000 dead, sv ${sA.cfg.sv} ss ${sA.cfg.seniorShares} (want shares = sv - 1000)`);
    await donate(w, 1_300_000n * USDC);                       // a stranger's DepositBuffer: no signature of the buffer authority is needed (Core VaultOps handleDepositBuffer)
    const sD = await w.snap(); const priceE6 = (sD.cfg.sv * 1_000_000n) / sD.cfg.seniorShares;
    check("D1.donation-raises-price", sD.cfg.sv > 1_000_000n * USDC && sD.cfg.seniorShares === sA.cfg.seniorShares,
      `after a 1.3M donation: sv ${U(sD.cfg.sv)} over ${sD.cfg.seniorShares} shares = ${(Number(priceE6) / 1e6 / 1e6).toFixed(0)} USDC per share, jv ${U(sD.cfg.jv)}`);
    // zero shares: a deposit below one share's worth is refused (1074), not minted for nothing
    const z = await victim(w, "erin", 5n * USDC, 0n);
    check("D1.zero-shares", z.code === BERR.belowMin && z.paid === 0n,
      `a 5 USDC deposit at ~1000 USDC per share mints 0 shares: ${show(z.code)} (want ${BERR.belowMin}), paid ${U(z.paid)}`);
    // the veto repro: 1990 USDC with minShares 0 (the old client default)
    const v = await victim(w, "bob", 1_990n * USDC, 0n);
    const valueIn = v.shares === 0n ? 0n : lossPct(v.credit, v.shares, v.c1);
    check("D1.inflation-refused", v.code === BERR.priceGuard && v.paid === 0n,
      `victim deposits 1990 USDC (minShares 0) at ${U(sD.cfg.sv / sD.cfg.seniorShares)} USDC per share: ${show(v.code)} (want ${BERR.priceGuard})${v.code === null ? `; minted ${v.shares} share(s) worth ${U(valueIn)} for ${U(v.paid)} paid: LOSS ${U(v.paid - valueIn)} USDC (RED on the r12 ELF)` : ""}`);
    check("D1.victim-funds-intact", v.paid === 0n && v.c1.seniorShares === v.c0.seniorShares,
      `victim paid ${U(v.paid)}; senior shares ${v.c0.seniorShares} -> ${v.c1.seniorShares}${v.code === null ? ` (the deposit landed: ${U(v.paid - valueIn)} USDC went to the earlier share holders)` : ""}`);
    // the staker path quotes the price and refuses the same deposit before sending anything
    const q = await liveQuote(w); const mq = mintQuote(q.books, 1_990n * USDC);
    let thrown = false; try { stakerDeposit(w.env, q, { receipt: w.recB.kp.publicKey, freshReceipt: true, owner: w.bob.publicKey, sourceToken: w.tok.bob, amount: 1_990n * USDC }); } catch { thrown = true; }
    check("D1.client-refuses-inflated", mq.refusal === "price-guard" && thrown && mq.shares === 1n,
      `quote: ${mq.shares} share(s) worth ${U(mq.value)} for 1990 (loss ${U(mq.lossAtoms)}): ${mq.refusal}; stakerDeposit throws: ${thrown}`);
    check("D1.client-shows-price", mintLines(mq, 1_990n * USDC).join(" ").includes("would be refused now (price-guard)") && mq.priceE6 !== null && mq.priceE6 > 1_000_000_000_000_000n,
      `price line: ${mintLines(mq, 1_990n * USDC)[0]}`);
    check("D1.cfg-version", (await cfgV5(w)).version === 7, `cfg.version ${(await cfgV5(w)).version} (want 7: the byte verifyTranche requires; the program does not read it, so it does not show which program runs)`);
    cons("D1.cons", await w.snap());
  });

  // ================= fair price: the staker path sets minShares from the live quote
  await guard("D1", async () => {
    const w = await world("d1b", lcfg, { bob: false });
    const q = await liveQuote(w); const amount = 60n * USDC; const mq = mintQuote(q.books, amount);
    const sd = stakerDeposit(w.env, q, { receipt: w.recB.kp.publicKey, freshReceipt: true, owner: w.bob.publicKey, sourceToken: w.tok.bob, amount });
    const word = sd.ix.data.readBigUInt64LE(9);
    const code = await attempt([w.recB.ix, sd.ix], [w.recB.kp, w.bob]);
    const s = await w.snap(); const sh = code === null ? recOf(await acct(w.recB.kp.publicKey)).shares : 0n;
    check("D1.fair-price-lands", code === null && word > 0n && word === (mq.shares * 9950n) / 10_000n && absd(sh, mq.shares) <= 1n,
      `fair price ${mq.priceE6 === null ? "n/a" : (Number(mq.priceE6) / 1e6).toFixed(6)}: staker-path deposit 60 USDC: ${show(code)}, minShares word ${word} (0.5% under the quoted ${mq.shares}), minted ${sh}`);
    cons("D1.fair-cons", s);
    // minShares exact lands; one more than the program mints is refused 1079 (the minShares path still works)
    const w2 = await world("d1c", lcfg, { bob: false });
    const q2 = await liveQuote(w2); const m2 = mintQuote(q2.books, 20n * USDC);
    const over = await attempt([w2.recB.ix, depositSenior(w2.env, { minJunior: 0n, minShares: m2.shares + 1n, receipt: w2.recB.kp.publicKey, freshReceipt: true, owner: w2.bob.publicKey, sourceToken: w2.tok.bob, amount: 20n * USDC })], [w2.recB.kp, w2.bob]);
    const exact = await attempt([w2.recB.ix, depositSenior(w2.env, { minJunior: 0n, minShares: m2.shares, receipt: w2.recB.kp.publicKey, freshReceipt: true, owner: w2.bob.publicKey, sourceToken: w2.tok.bob, amount: 20n * USDC })], [w2.recB.kp, w2.bob]);
    check("D1.minShares-path", over === BERR.minSharesNotMet && exact === null,
      `deposit 20 at quoted ${m2.shares} shares: minShares ${m2.shares + 1n}: ${show(over)} (want ${BERR.minSharesNotMet}); minShares ${m2.shares}: ${show(exact)}`);
  });

  // ================= the 1 bp boundary at a price of about 1000 atoms per share
  await guard("D1", async () => {
    const w = await world("d1d", lcfg, { noAlice: true, junior: 5_000n * USDC, minDeposit: 1_000_000n, mint: { creator: 4_000n * USDC, zed: 2_000n * USDC, bob: 3_000n * USDC, erin: 3_000n * USDC } });
    const recA = await newProgAcct(BT, REC_SIZE);
    await send([recA.ix, depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: w.alice.publicKey, sourceToken: w.tok.alice, amount: 1_500_000n })], [recA.kp, w.alice]);
    await donate(w, 1_875n * USDC);
    const s0 = await w.snap(); const ss = s0.cfg.seniorShares, sv = s0.cfg.sv;
    // scan credits for the closest passing / refusing amounts around 1 bp; each outcome must be the same for credit - 3 .. credit (the IM leg rounds the credit down by an atom or two)
    const bp = (c: bigint) => { const m = (c * ss) / sv; return Number((c * ss - m * sv) * 10_000n * 1_000_000n / (c * ss)) / 1e6; };   // loss in bp of the credit
    const stable = (c: bigint, ok: boolean) => [0n, 1n, 2n, 3n].every((d) => { const x = c - d, m = (x * ss) / sv; return m > 0n && mintGuardOk(x, ss, sv, m) === ok; });
    let under = 0n, over = 0n;
    for (let c = 8_000_000n; c < 30_000_000n && (under === 0n || over === 0n); c++) {
      if (under === 0n && stable(c, true) && bp(c - 3n) >= 0.93 && bp(c) <= 0.99) under = c;
      if (over === 0n && stable(c, false) && bp(c) >= 1.01 && bp(c - 3n) <= 1.08) over = c;
    }
    check("D1.boundary-found", under > 0n && over > 0n, `price ${(Number(sv) / Number(ss)).toFixed(2)} atoms per share (sv ${sv}, ss ${ss}); just under: amount ${under} loss ${bp(under).toFixed(3)} bp; just over: amount ${over} loss ${bp(over).toFixed(3)} bp`);
    const bobO = await victim(w, "bob", over, 0n);
    check("D1.boundary-over-refused", bobO.code === BERR.priceGuard && bobO.paid === 0n,
      `deposit ${over} atoms (rounding loss ${bp(over).toFixed(3)} bp > 1 bp): ${show(bobO.code)} (want ${BERR.priceGuard}); paid ${bobO.paid}${bobO.code === null ? `; minted ${bobO.shares} shares (RED on the r12 ELF)` : ""}`);
    const bobU = await victim(w, "erin", under, 0n);
    check("D1.boundary-under-lands", bobU.code === null && bobU.shares === (bobU.credit * ss) / sv && bobU.credit >= under - 3n && bobU.credit <= under,
      `deposit ${under} atoms (rounding loss ${bp(under).toFixed(3)} bp < 1 bp): ${show(bobU.code)}; credit ${bobU.credit}, minted ${bobU.shares} (= floor(credit * ss / sv) ${(bobU.credit * ss) / sv})`);
    cons("D1.boundary-cons", await w.snap());
  });

  // ================= the second `require` of requirePriceGuard (t <= credit - qa * 10000), isolated (r14, pre-review v7 MED-2)
  // At a price of about 1.1 atoms per share and a credit of a few thousand atoms the residue r = credit * ss - m * sv is below ss, so the first require
  // (r / ss <= credit / 10000) passes, and the guard is decided by the second one alone: it refuses when r * 10000 > credit * ss. Mutant Bt13NoStage2 lands it.
  await guard("D1", async () => {
    const w = await world("d1e", lcfg, { noAlice: true, junior: 5_000n * USDC, minDeposit: 1_000n, mint: { creator: 4_000n * USDC } });
    const recA = await newProgAcct(BT, REC_SIZE);
    await send([recA.ix, depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: w.alice.publicKey, sourceToken: w.tok.alice, amount: 1_000_000n })], [recA.kp, w.alice]);
    const s0 = await w.snap(); await donate(w, 100_000n);
    const s1 = await w.snap(); const gain = s1.cfg.sv - s0.cfg.sv;
    const need = (s1.cfg.seniorShares * 1_100n) / 1_000n - s1.cfg.sv;
    if (gain > 0n && need > 0n) await donate(w, (need * 100_000n) / gain + 1n);
    const s2 = await w.snap(); const ss = s2.cfg.seniorShares, sv = s2.cfg.sv;
    const only2 = (x: bigint) => { const m = (x * ss) / sv; return m > 0n && (x * ss - m * sv) / ss <= x / 10_000n && !mintGuardOk(x, ss, sv, m); };   // first require passes, guard fails
    let c2 = 0n;
    for (let c = 2_000n; c < 9_000n && c2 === 0n; c++) if ([0n, 1n, 2n, 3n, 4n].every((d) => only2(c - d))) c2 = c;
    const m2 = (c2 * ss) / sv, r2 = c2 * ss - m2 * sv;
    check("D1.stage2-found", c2 > 0n && sv > ss && sv * 10n < ss * 15n, `price ${(Number(sv) / Number(ss)).toFixed(4)} atoms per share (sv ${sv}, ss ${ss}); amount ${c2}: residue ${r2} < ss, r / ss = ${r2 / ss} <= credit / 10000 = ${c2 / 10_000n} (first require passes), r * 10000 > credit * ss (guard fails): the second require alone refuses (also for amounts down to ${c2 - 4n}, the IM leg rounding)`);
    const bobS = await victim(w, "bob", c2, 0n);
    check("D1.boundary-stage2-refused", bobS.code === BERR.priceGuard && bobS.paid === 0n,
      `deposit ${c2} atoms (loss ${Number(r2) / Number(ss)} atoms > 1 bp of the credit = ${Number(c2) / 10_000} atoms, first require passes): ${show(bobS.code)} (want ${BERR.priceGuard}); paid ${bobS.paid}${bobS.code === null ? `; minted ${bobS.shares} shares (the second require is missing)` : ""}`);
    cons("D1.stage2-cons", await w.snap());
  });

  // ================= G392 (#392, add-on fix: a record written or bound from an account with 0 lamports is deleted by the runtime at the end of the
  // transaction while its effect stays). A ghost = System Allocate + Assign in the SAME transaction, never funded. The program must refuse it with the
  // builtin InstructionError AccountNotRentExempt at the BufferTranche instruction (not a custom code: simErr reads the simulated error), and each
  // refused case has a control: the same instruction with the account funded lands. InitTranche `pool`, `mkt`, `mrec` are third-party records whose data
  // the earlier checks read (IM pool / Core market / launcher record): a ghost cannot carry it, so they have no row here.
  await guard("G392", async () => {
    const NRE = (idx: number) => JSON.stringify({ InstructionError: [idx, "AccountNotRentExempt"] });
    const ghostIx = (k: PublicKey, space: number, owner: PublicKey) => [SystemProgram.allocate({ accountPubkey: k, space }), SystemProgram.assign({ accountPubkey: k, programId: owner })];
    const simErr = async (ixs: TransactionInstruction[], s: Keypair[]) => {
      const r = await conn.simulateTransaction(new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))]);
      return r.value.err === null ? null : JSON.stringify(r.value.err);
    };
    /** InitTranche on a fresh launched market with the cfg and / or the IM receipt a ghost (the other one funded in an earlier transaction) */
    const initCase = async (ghost: "cfg" | "imRec" | "none") => {
      const creator = Keypair.generate(); await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })], []);
      const L = await launch(LP, IM, lcfg, creator);
      const cfgK = Keypair.generate(), imK = Keypair.generate();
      const [PDA] = deriveTranchePda(BT, cfgK.publicKey); const staging = await tokFor(PDA);
      const mk = async (kp: Keypair, size: number, owner: PublicKey, isGhost: boolean) => {
        if (isGhost) return ghostIx(kp.publicKey, size, owner);
        await sendRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner })], [kp]);
        return [] as TransactionInstruction[];
      };
      const pre = [...(await mk(cfgK, CFG_SIZE, BT, ghost === "cfg")), ...(await mk(imK, MODULE_INS_RECEIPT_SIZE, IM, ghost === "imRec"))];
      const ixs = [...pre, await initIx({ prog: BT, cfg: cfgK.publicKey, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec,
        juniorOwner: creator.publicKey, staging, imReceipt: imK.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS })];
      const signers = [cfgK, imK, creator];
      const err = await simErr(ixs, signers); const code = await attemptRaw(ixs, signers);
      const cfgAcc = await conn.getAccountInfo(cfgK.publicKey, "confirmed");
      return { err, code, idx: pre.length, cfgAcc, cfgMagic: cfgAcc ? cfgAcc.data.readUInt32LE(0) : 0 };
    };
    for (const [g, name] of [["cfg", "cfg"], ["imRec", "imrec"]] as const) {
      const x = await initCase(g);
      check(`G392.init-ghost-${name}-refused`, x.err === NRE(x.idx) && x.code !== null && x.cfgMagic === 0,
        `InitTranche with a ghost ${g}: simulated ${x.err ?? "would land"} (want ${NRE(x.idx)}); sent: ${show(x.code)}; cfg account after: ${x.cfgAcc ? `exists, magic ${x.cfgMagic}` : "absent"} (want unwritten: absent or magic 0)`);
      const c = await initCase("none");
      check(`G392.init-ghost-${name}-control`, c.err === null && c.code === null && c.cfgMagic !== 0,
        `the same InitTranche with both accounts funded: simulated ${c.err ?? "ok"}, sent ${show(c.code)}; cfg magic ${c.cfgMagic} (want landed, written)`);
    }
    // DepositSenior: a fresh receipt that is a ghost (the depositor signs the deposit and the receipt)
    const w = await world("g392", lcfg, { noAlice: true });
    const gk = Keypair.generate();
    const dep = (rec: PublicKey) => depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: rec, freshReceipt: true, owner: w.alice.publicKey, sourceToken: w.tok.alice, amount: 100_000_000n });
    const gIxs = [...ghostIx(gk.publicKey, REC_SIZE, BT), dep(gk.publicKey)];
    const s0 = await w.snap(); const t0 = await tokBal(w.tok.alice);
    const gErr = await simErr(gIxs, [gk, w.alice]); const gCode = await attemptRaw(gIxs, [gk, w.alice]);
    const s1 = await w.snap(); const t1 = await tokBal(w.tok.alice);
    check("G392.deposit-ghost-receipt-refused", gErr === NRE(2) && gCode !== null && s1.cfg.sv === s0.cfg.sv && t1 === t0 && (await conn.getAccountInfo(gk.publicKey, "confirmed")) === null,
      `DepositSenior with a ghost fresh receipt: simulated ${gErr ?? "would land"} (want ${NRE(2)}); sent: ${show(gCode)}; senior value ${U(s0.cfg.sv)} -> ${U(s1.cfg.sv)}, depositor wallet ${U(t0)} -> ${U(t1)}`);
    const cCode = await attemptRaw([w.recA.ix, dep(w.recA.kp.publicKey)], [w.recA.kp, w.alice]);
    const s2 = await w.snap();
    check("G392.deposit-ghost-receipt-control", cCode === null && s2.cfg.sv > s1.cfg.sv && recOf(await acct(w.recA.kp.publicKey)).shares > 0n,
      `the same DepositSenior with a funded fresh receipt: ${show(cCode)}; senior value ${U(s1.cfg.sv)} -> ${U(s2.cfg.sv)}, receipt shares ${cCode === null ? recOf(await acct(w.recA.kp.publicKey)).shares : 0n}`);
  });

  const failed = rows.filter((x) => !x.ok).length;
  const fam = (p: string) => { const rs = rows.filter((x) => x.id.startsWith(p)); return `${p}: ${rs.filter((x) => x.ok).length}/${rs.length}${rs.some((x) => !x.ok) ? " RED" : " green"}`; };
  const summary = ["D1", "G392"].filter((p) => rows.some((x) => x.id.startsWith(p))).map(fam).join("; ");
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed, summary }, null, 1));
  console.log(`\nfamilies: ${summary}`);
  console.log(`\nBTRANCHE FINDINGS-9 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-9 E2E (ABI ${ABI}): fatal`); process.exit(1); });
