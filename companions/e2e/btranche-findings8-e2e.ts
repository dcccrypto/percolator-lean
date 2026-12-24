/**
 * BufferTranche FINDINGS-8 e2e (lane lean-launcher-fix9): council lean-launcher-r9 #1 (mutant sites), #5 (accounts 15-18 through
 * requireNonDup) and the r9 owner decision (#4) as on-chain rows. Revised BufferTranche (default: GREEN); the r9-reviewed ELF 1b06a870 is RED
 * on the rows marked [RED].
 *   BT7   ratio market (base PFEED / quote QFEED): InitTranche with 19 accounts (both legs) lands (kills hasF1 = false, f1 = f0).
 *   BT8   the same market with 18 accounts (quote leg omitted): refused NotEnoughAccountKeys (kills hasF1 = true: the quote would be read
 *         from the base account, a feed-key refusal instead).
 *   BT9   17 accounts: refused InvalidInstructionData (kills n >= 17).
 *   BT10  [RED] a duplicated verify account (leg 1 = leg 0; oracle cfg = launcher cfg): refused 109 aliasedAccounts (1b06a870: another refusal).
 *   BT11  a 66 s gap on the leg (Op 9 keeps the label; verifiedNow keeps maxFeedAge 60 s): InitTranche refused (kills a gap-tolerant verifiedNow).
 *   BT12  a verified market whose mark is older than the mark-age limit (Launcher.lean `markAgeLimitU`) while the feed is fresh and the mark in band: refused (kills verifiedNow
 *         without markLiveU).
 *   BT14  a launcher cfg with an older version byte (simulated post-upgrade state): refused (kills verifiedNow without checkCfg).
 *   BT17  [RED on BufferTranche 269bf314] (lane fix12, council lean-launcher-r12 #1) a verified market whose oracleAuth moved to the creator's
 *         wallet (dex / marketId unchanged): refused badRecord (kills verifiedNow without the identity check).
 *   BT18  [RED on 269bf314] (lane fix12, council lean-buffertranche-r6 #1, the council's re-create): the creator closes the empty verified
 *         market (ms 316), re-creates the SAME address with his wallet as oracleAuth and a buf_pool PDA at a non-canonical bump as
 *         bufferAuth, opens that IM pool (new marketId) and runs InitTranche with the old record: refused badRecord 1066 (verifiedNow identity).
 *   BT18b [RED on 269bf314] (r13: council lean-buffertranche-r7 ATK-R7-1, committed) M1 launched on a NON-canonical pool and closed; M2
 *         re-created at the same address on the same dex with oracleAuth = the record's own oracle PDA and the free CANONICAL pool: only
 *         the marketId differs: refused badRecord 1066 (r12's BT18b also used a non-canonical pool: its kill was by error code only).
 *   BT18c [RED on 269bf314] (r13, dex conjunct) as BT18b, but M2 on a FRESH dex numbered up to M1's marketId: only the dex differs:
 *         refused badRecord 1066.
 *   BT19  [RED on 269bf314] an honest launch whose bufferAuth is a NON-canonical buf_pool PDA (LaunchMarket and IM take the bump from ix
 *         data): verified, but InitTranche refused badPool 1065 (requireCanonicalBufPool).
 *   BT20  [RED with the reviewed client] a tranche on a genuine market, then the market is closed and re-created with the creator's
 *         wallet as oracle: verifyTranche (client) reports no problem before and an identity problem after.
 *   BT13  [RED] relay class (FeedRelay mode 1): a HALTED relay (source in band) is unreadable: InitTranche refused (1b06a870: lands);
 *         BT13c control: the same unhalted lands.
 *   BT10a-d (r10 #4) one row per requireNonDup check of accounts 15-18 (lcfg = record, oc = lcfg, f0 = oc, f1 = f0): each refused 109.
 *   BT16  [RED] (r10 #1) a fresh leg print with raw price 0: InitTranche refused badRecord 1066 (67504d9e: the read reverted 304).
 *   BT15  (r10 #4) verifiedNow's band at its exact edges: feed 102,040,816 / 98,039,216 land, 102,040,817 / 98,039,215 refused.
 *   ATK8  (council lean-buffertranche-r8 Attacker seat row, committed by lane lean-btranche-fix9) a tranche on a genuine canonical-pool
 *         market; M1 closed; M2 at the same address on a FRESH dex numbered up to M1's marketId, bufferAuth = the tranche's pool, the
 *         record's oracle PDA: readTranche (the client mirror of liveNav/marketGate) reads M2 live (gate not FINAL), DepositJunior is refused with the
 *         pinned dex (Core dexMismatch 127) and with M2's dex (pinMismatch 1061), codes asserted (lane fix9 self-attack), the creator's tokens do not move, and verifyTranche reports "the market is on another dex".
 * Env: as btranche-findings7-e2e.ts (BT_ABI=6) + FEED_RELAY_ID (BT_EXTRA feed_relay=<relay ELF>).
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
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE, DEX_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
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
import * as btClientR11 from "./legacy/btranche-client-r11.js"; // r12: F12_REVIEWED=1 runs BT20 with the reviewed client
import { createMarket, updateOracle, closeAccount, initDex } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { LAUNCHER_CFG_SIZE_V7, FEED_REGISTRY_SIZE, initLauncher, registerFeed, activate } from "../client/launcher.js";
import { MOCK_PUSH } from "./btranche-world.js";
import { RELAY_CFG_SIZE, SOURCE_PYTH_V2, initRelay, setHalt, deriveRelayPda, initRoot, registerSource } from "../client/feedrelay.js";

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
  console.log(`btranche FINDINGS-8 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  await sendRaw([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);
  await writeFeed(PRICE0);
  const QID = Buffer.from(PYTH_FEED_IDS.SOL ?? "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d", "hex");
  const [QFEED, QBUMP] = pushFeedOf(QID);
  const writeAt = async (key: PublicKey, fid: Buffer, priceE6: bigint, ageS = 0n) => { const { slot, unixTs } = await clusterClock(conn);
    await localSetFeed(conn, key, mockPythBytes({ authority: key, feedId: fid.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs - ageS, postedSlot: slot - 1n })); };
  const writeQ = (priceE6: bigint, ageS = 0n) => writeAt(QFEED, QID, priceE6, ageS);
  await writeQ(1_000_000n);
  const protocolOwner = Keypair.generate(); await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: protocolOwner.publicKey, lamports: 50_000_000 })], []);
  const RP = process.env.FEED_RELAY_ID ? new PublicKey(process.env.FEED_RELAY_ID) : undefined;
  /** a v7 launcher cfg: registry entry 0 = PFEED, 1 = QFEED; `relay`: feedRelayProg pinned (relay class on) */
  const mkCfg = async (relay = false) => {
    const cfg = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), reg = await newProgAcct(LP, FEED_REGISTRY_SIZE);
    await sendRaw([cfg.ix, reg.ix, initLauncher(LP, { cfg: cfg.kp.publicKey, registry: reg.kp.publicKey, pythPushProg: MOCK_PUSH, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey,
      insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP, protocolBps: 2000n, bufferBps: 1200n, lpBps: 0n, minTradeFeeBps: 5n, bufCooldown: 0n, bufDelay: 0n, feedOwners: [MOCK_PYTH],
      ...(relay ? { feedRelay: RP } : {}), authority: funder.publicKey })], [cfg.kp, reg.kp]);
    for (const [f, b] of [[PFEED, PBUMP], [QFEED, QBUMP]] as const)
      await sendRaw([registerFeed(LP, { cfg: cfg.kp.publicKey, registry: reg.kp.publicKey, protocolOwner: protocolOwner.publicKey, feed: f, feedType: 1, shard: 0, bump: b })], [protocolOwner]);
    return { cfg: cfg.kp.publicKey, registry: reg.kp.publicKey };
  };
  const lcfg = await mkCfg();
  const verifiedByte = async (rec: PublicKey) => (await acct(rec))[5];
  type Lm = { rec: PublicKey; mkt: PublicKey; pool: PublicKey; adp: PublicKey; dex?: PublicKey };   // r13: dex (default DEX) for BT18c
  const mkCreator = async () => { const c = Keypair.generate(); await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: c.publicKey, lamports: 50_000_000 })], []); return c; };
  /** a verified adapter market, base PFEED [/ quote QFEED] (ratio 100 E6 = PRICE0) */
  const launchA = async (creator: Keypair, ratio: boolean): Promise<Lm> => {
    await writeFeed(PRICE0); await writeQ(1_000_000n);
    const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey); const [pool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, 0n, 0n, 1); const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    await sendRaw([rec.ix, mkt.ix, launchMarket(LP, { cfg: lcfg.cfg, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda: split, bump, bufBump, params: { ...LPARAMS, bufferAuth: pool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
    await sendRaw([insInitPool(IM, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 })], []);
    await writeFeed(PRICE0); await writeQ(1_000_000n);
    await sendRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
      adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: PFEED, feedType: FEED_TYPE, maxFeedAge: V7_MAX_FEED_AGE, maxConfBps: V7_MAX_CONF_BPS,
        fundingBpsPerStep: 0n, feedId: FEED_ID, ...(ratio ? { quoteFeed: QFEED, quoteFeedType: FEED_TYPE, quoteFeedId: QID } : {}) }),
      activate(LP, { cfg: lcfg.cfg, record: rec.kp.publicKey, market: mkt.kp.publicKey, adapterCfg: adp.publicKey, bufPool: pool, registry: lcfg.registry,
        legs: [{ feed: PFEED, idx: 0 }, ...(ratio ? [{ feed: QFEED, idx: 1 }] : [])] })], [adp]);
    return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, pool, adp: adp.publicKey };
  };
  const errMsg = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
  /** InitTranche on `L`: null if it landed, else the error text; `keys`: cut the account list to that many */
  const tryInitM = async (L: Lm, creator: Keypair, verify?: { launcherCfg: PublicKey; oracleCfg: PublicKey; legs: PublicKey[] }, keys?: number) => {
    const trCfg = await newProgAcct(BT, CFG_SIZE); const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey); const staging = await tokFor(PDA);
    const imRec = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
    const ix = await initIx({ prog: BT, cfg: trCfg.kp.publicKey, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: L.dex ?? DEX, mint: MINT, launcherProg: LP, record: L.rec,
      juniorOwner: creator.publicKey, staging, imReceipt: imRec.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS, ...(verify ? { verify } : {}) });
    const ix2 = keys === undefined ? ix : new TransactionInstruction({ programId: ix.programId, keys: ix.keys.slice(0, keys), data: ix.data });
    try { await sendRaw([trCfg.ix, imRec.ix, ix2], [trCfg.kp, imRec.kp, creator]); return null; } catch (e: any) { return errMsg(e).slice(0, 600); }
  };
  const codeOf = (m: string | null) => m === null ? "LANDED" : (() => { const c = /custom program error: 0x([0-9a-f]+)/i.exec(m); if (c) return `refused ${parseInt(c[1], 16)}`;
    const b = /(NotEnoughAccountKeys|not enough account keys|insufficient account keys|InvalidInstructionData|invalid instruction data|MissingRequiredSignature|InvalidAccountData|AccountNotFound)/i.exec(m); return `refused ${b ? b[1] : m.slice(0, 80)}`; })();

  { const c = await mkCreator(); const L = await launchA(c, true); const ver = await trancheVerifyAccounts(conn, L.rec); await writeFeed(PRICE0); await writeQ(1_000_000n);
    const e = await tryInitM(L, c);
    check("BT7.ratio-market-19-accounts-init-lands", (await verifiedByte(L.rec)) === 1 && ver.legs.length === 2 && e === null, `verified ratio market (legs ${ver.legs.length}: base, quote): InitTranche with 19 accounts ${codeOf(e)} (want LANDED)`);
    const e8 = await tryInitM(L, c, { ...ver, legs: [ver.legs[0]] });
    check("BT8.ratio-market-18-accounts-not-enough-keys", e8 !== null && /NotEnoughAccountKeys|not enough account keys|insufficient account keys/i.test(e8), `the same market, quote leg omitted (18 accounts): InitTranche ${codeOf(e8)} (want NotEnoughAccountKeys)`);
    const eD = await tryInitM(L, c, { ...ver, legs: [ver.legs[0], ver.legs[0]] });
    const eO = await tryInitM(L, c, { ...ver, oracleCfg: ver.launcherCfg });
    check("BT10.duplicated-verify-account-aliased", codeOf(eD) === "refused 109" && codeOf(eO) === "refused 109",
      `leg 1 = leg 0: InitTranche ${codeOf(eD)}; oracle cfg = launcher cfg: ${codeOf(eO)} (want 109 aliasedAccounts both, as Launcher Op 9)`);
    // r10 (council lean-launcher-r10 #4): one row per requireNonDup check of accounts 15-18 (each kills its own one-check mutant)
    const eL = await tryInitM(L, c, { ...ver, launcherCfg: L.rec });
    const eF = await tryInitM(L, c, { ...ver, legs: [ver.oracleCfg, ver.legs[1]] });
    check("BT10a.lcfg-aliased-record", codeOf(eL) === "refused 109", `account 15 (launcher cfg) = the record account: InitTranche ${codeOf(eL)} (want 109: requireNonDup lcfg)`);
    check("BT10b.oc-aliased-lcfg", codeOf(eO) === "refused 109", `account 16 (oracle cfg) = account 15 (launcher cfg): InitTranche ${codeOf(eO)} (want 109: requireNonDup oc)`);
    check("BT10c.f0-aliased-oc", codeOf(eF) === "refused 109", `account 17 (leg 0) = account 16 (oracle cfg): InitTranche ${codeOf(eF)} (want 109: requireNonDup f0)`);
    check("BT10d.f1-aliased-f0", codeOf(eD) === "refused 109", `account 18 (leg 1) = account 17 (leg 0): InitTranche ${codeOf(eD)} (want 109: requireNonDup f1, n >= 19)`); }
  { // BT16 (council lean-launcher-r10 #1): a fresh leg print Toly cannot scale (raw price 0) is a bad print: verifiedNow is false and
    // InitTranche refuses badRecord (1066); 67504d9e: the leg read reverted (304) instead
    const c = await mkCreator(); const L = await launchA(c, false); const { slot, unixTs } = await clusterClock(conn);
    const d = mockPythBytes({ authority: PFEED, feedId: FEED_ID.toString("hex"), priceE6: PRICE0, confE6: 0n, publishTime: unixTs, postedSlot: slot - 1n });
    d.writeBigInt64LE(0n, 73); d.writeBigInt64LE(0n, 109); await localSetFeed(conn, PFEED, d);
    const e = await tryInitM(L, c); await writeFeed(PRICE0);
    check("BT16.unscalable-leg-init-refused-bad-record", (await verifiedByte(L.rec)) === 1 && codeOf(e) === `refused ${BERR.badRecord}`,
      `verified market, the leg's fresh print has raw price 0: InitTranche ${codeOf(e)} (want refused ${BERR.badRecord}: verifiedNow false, not a revert)`); }
  { // BT15 (council lean-launcher-r10 #4): verifiedNow's band at its exact edges (mark PRICE0 = 100,000,000 held, no crank; feed moved):
    // |mark - feed| * 1e4 <= 200 * feed: 102,040,816 and 98,039,216 in (InitTranche lands), 102,040,817 and 98,039,215 out (refused).
    // Kills VnBand201 / VnBand199 (verifiedNow's band only; Op 9's band edges: launcher findings10 E1-E3).
    const c = await mkCreator(); const L = await launchA(c, false); const res: string[] = []; let ok = (await verifiedByte(L.rec)) === 1;
    for (const [px, want] of [[102_040_816n, true], [98_039_216n, true], [102_040_817n, false], [98_039_215n, false]] as const) {
      await writeAt(PFEED, FEED_ID, px, 0n); const e = await tryInitM(L, c); const m = parseMarket(await acct(L.mkt));
      res.push(`feed ${px}: ${codeOf(e)}`); ok &&= m.markPrice === PRICE0 && (want ? e === null : e !== null); }
    await writeFeed(PRICE0);
    check("BT15.verified-now-band-exact-edges", ok, `verified market, mark ${PRICE0} held: ${res.join("; ")} (want LANDED, LANDED, refused, refused)`); }
  { const c = await mkCreator(); const L = await launchA(c, false); await writeFeed(PRICE0); const e = await tryInitM(L, c, undefined, 17);
    check("BT9.17-accounts-invalid-instruction-data", e !== null && /InvalidInstructionData|invalid instruction data/i.test(e), `verified market, InitTranche with 17 accounts (no leg): ${codeOf(e)} (want InvalidInstructionData)`); }
  { const c = await mkCreator(); const L = await launchA(c, false); await writeAt(PFEED, FEED_ID, PRICE0, 66n); const e = await tryInitM(L, c); await writeFeed(PRICE0);
    const age = (await slotNow()) - parseMarket(await acct(L.mkt)).lastOracleSlot;
    check("BT11.gap-66s-leg-init-refused", (await verifiedByte(L.rec)) === 1 && age <= 150n && e !== null, `verified market (mark age ${age}), the leg's publishTime 66 s old (Op 9 keeps the label; verifiedNow needs maxFeedAge 60 s): InitTranche ${codeOf(e)} (want refused)`); }
  { const c = await mkCreator(); const L = await launchA(c, false); const m0 = parseMarket(await acct(L.mkt));
    for (let i = 0; i < 400 && (await slotNow()) <= m0.lastOracleSlot + 155n; i++) { await writeFeed(PRICE0); await sleep(1000); }
    await writeFeed(PRICE0); const e = await tryInitM(L, c); const m = parseMarket(await acct(L.mkt)); const age = (await slotNow()) - m.lastOracleSlot;
    check("BT12.stale-mark-fresh-feed-in-band-refused", (await verifiedByte(L.rec)) === 1 && age > 150n && m.markPrice === PRICE0 && e !== null && codeOf(e) === `refused ${BERR.badRecord}`,
      `verified market, nobody cranks: mark ${m.markPrice} (== the feed, in band) age ${age} (limit 150n in this row), feed fresh: InitTranche ${codeOf(e)} (want ${BERR.badRecord}: not live)`); }
  { // BT17 (before BT14, which leaves the shared launcher cfg at an older version) (lane lean-launcher-fix12, council lean-launcher-r12 #1): verifiedNow binds the label to the market's identity: a verified market whose
    // oracleAuth bytes (@48) are moved to the creator's wallet (dex, marketId, pool unchanged; surfnet_setAccount models a Core upgrade that could
    // move it): InitTranche refused badRecord (kills a verifiedNow without the identity check; BufferTranche's own pool / marketId checks still pass)
    const c = await mkCreator(); const L = await launchA(c, false); const info = (await conn.getAccountInfo(L.mkt, "confirmed"))!; const d = Buffer.from(info.data);
    const auth0 = new PublicKey(d.subarray(48, 80)); c.publicKey.toBuffer().copy(d, 48);
    const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
      params: [L.mkt.toBase58(), { lamports: info.lamports, data: d.toString("hex"), owner: info.owner.toBase58(), executable: false }] }) }); const j: any = await r.json();
    await writeFeed(PRICE0); const e = await tryInitM(L, c); const m = parseMarket(await acct(L.mkt));
    check("BT17.verified-now-identity-oracleauth-refused", !j.error && (await verifiedByte(L.rec)) !== 0 && m.oracleAuth.equals(c.publicKey) && e !== null && codeOf(e) === `refused ${BERR.badRecord}`,
      `verified market (record.verified ${await verifiedByte(L.rec)}); market oracleAuth ${auth0.toBase58().slice(0, 8)}… -> the creator's wallet (surfnet_setAccount ${j.error ? "FAILED" : "ok"}), mark in band: InitTranche ${codeOf(e)} (want refused ${BERR.badRecord})`); }
  { // BT18 / BT19 / BT20 (lane lean-launcher-fix12, council lean-buffertranche-r6 #1): rows for docs/btranche-design.md 8.1 (the identity rule: Launcher.lean `instanceBound`)
    const verifyX = process.env.F12_REVIEWED === "1" ? btClientR11.verifyTranche : verifyTranche;
    const nonCanon = (mkt: PublicKey) => { const [canon, cb] = deriveInsPool(IM, mkt, 0n, 0n, 1); const seeds = [Buffer.from("buf_pool"), mkt.toBuffer(), Buffer.alloc(8)];
      for (let b = cb - 1; b >= 0; b--) { try { return { pool: PublicKey.createProgramAddressSync([...seeds, Buffer.from([b])], IM), bump: b, canon, cb }; } catch { /* on curve */ } }
      throw new Error("no non-canonical bump"); };
    const initPoolAt = async (mkt: PublicKey, pool: PublicKey, bump: number, dex: PublicKey = DEX) => { const ip0 = insInitPool(IM, { payer: funder.publicKey, market: mkt, dex, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 });
      const d = Buffer.from(ip0.data); d.writeUInt8(bump, 1);
      return attemptRaw([new TransactionInstruction({ programId: IM, keys: ip0.keys.map((k, i) => (i === 0 ? { ...k, pubkey: pool } : k)), data: d })], []); };
    /** a verified adapter market (base PFEED); `ms`: maxStaleness; `nonCanonical`: bufferAuth = the next lower off-curve buf_pool bump */
    const launchX = async (creator: Keypair, o: { ms?: bigint; nonCanonical?: boolean } = {}) => {
      await writeFeed(PRICE0);
      const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
      const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey); const nc = nonCanon(mkt.kp.publicKey);
      const pool = o.nonCanonical ? nc.pool : nc.canon, bufBump = o.nonCanonical ? nc.bump : nc.cb; const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
      await sendRaw([rec.ix, mkt.ix, launchMarket(LP, { cfg: lcfg.cfg, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
        oracleAuth, splitPda: split, bump, bufBump, params: { ...LPARAMS, maxStaleness: o.ms ?? LPARAMS.maxStaleness, bufferAuth: pool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
      const pe = await initPoolAt(mkt.kp.publicKey, pool, bufBump); if (pe !== null) throw new Error(`IM InitPool at bump ${bufBump}: ${pe}`);
      await writeFeed(PRICE0);
      await sendRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
        adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: PFEED, feedType: FEED_TYPE, maxFeedAge: V7_MAX_FEED_AGE, maxConfBps: V7_MAX_CONF_BPS, fundingBpsPerStep: 0n, feedId: FEED_ID }),
        activate(LP, { cfg: lcfg.cfg, record: rec.kp.publicKey, market: mkt.kp.publicKey, adapterCfg: adp.publicKey, bufPool: pool, registry: lcfg.registry, legs: [{ feed: PFEED, idx: 0 }] })], [adp]);
      return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, mktKp: mkt.kp, pool, adp: adp.publicKey, bufBump, cb: nc.cb, canon: nc.canon, oracleAuth };
    };
    type X = Awaited<ReturnType<typeof launchX>>;
    /** one permissionless tx once the oracle is stale: StartWindDown, ResolveMarket, CloseAccount (the market account is deleted) */
    const kill = async (x: X) => { const m = parseMarket(await acct(x.mkt)); await waitSlot(m.lastOracleSlot + m.maxStaleness + 3n);
      const e = await attemptRaw([startWindDown(P, { market: x.mkt }), resolveMarket(P, { dex: DEX, market: x.mkt }), closeAccount(P, { account: x.mkt, authority: funder.publicKey, destination: funder.publicKey })], []);
      return { e, gone: (await conn.getAccountInfo(x.mkt, "confirmed")) === null, marketId: m.marketId }; };
    /** the creator re-creates the same address: oracleAuth = his wallet, bufferAuth = a non-canonical buf_pool PDA, that IM pool opened, mark set */
    const recreate = async (x: X, c: Keypair, oa: PublicKey = c.publicKey) => { const nc = nonCanon(x.mkt);
      const re = await attemptRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: x.mkt, lamports: await rentFor(MARKET_SIZE), space: MARKET_SIZE, programId: P }),
        createMarket(P, { dex: DEX, market: x.mkt, mint: MINT, oracleAuth: oa, params: { ...LPARAMS, maxStaleness: 316n, rewardRecipient: c.publicKey, bufferAuth: nc.pool } as any })], [x.mktKp]);
      const pi = re === null ? await initPoolAt(x.mkt, nc.pool, nc.bump) : -2;
      await waitSlot((await slotNow()) + 3n); await writeFeed(PRICE0);
      const up = re === null && oa.equals(c.publicKey) ? await attemptRaw([updateOracle(P, { market: x.mkt, oracleAuth: c.publicKey, price: PRICE0 })], [c]) : re === null ? null : -2; await writeFeed(PRICE0);
      const m = re === null ? parseMarket(await acct(x.mkt)) : null;
      return { re, pi, up, pool: nc.pool, bump: nc.bump, marketId: m?.marketId, oracleAuth: (m as any)?.oracleAuth as PublicKey | undefined }; };
    const expect = { percProg: P, imProg: IM, launcherProg: LP };
    // BT19 first (no wait): honest launch at a non-canonical pool bump
    { const c = await mkCreator(); const x = await launchX(c, { nonCanonical: true }); const e = await tryInitM({ rec: x.rec, mkt: x.mkt, pool: x.pool, adp: x.adp }, c);
      check("BT19.noncanonical-buffer-pool-refused", (await verifiedByte(x.rec)) === 1 && x.bufBump < x.cb && e !== null && codeOf(e) === `refused ${BERR.badPool}`,
        `honest launch with bufferAuth = buf_pool at bump ${x.bufBump} (canonical ${x.cb}): LaunchMarket + IM InitPool + Activate landed (record.verified ${await verifiedByte(x.rec)}); InitTranche ${codeOf(e)} (want refused ${BERR.badPool}: requireCanonicalBufPool)`); }
    // BT18 + BT20: two ms-316 markets wait out the same staleness window
    const c18 = await mkCreator(), c18b = await mkCreator(), c20 = await mkCreator();
    // r13: BT18b / BT18c launch M1 on a NON-canonical pool so the address's canonical buf_pool PDA stays free for the re-create (council r7 ATK-R7-1)
    const c18c = await mkCreator();
    const x18 = await launchX(c18, { ms: 316n }), x18b = await launchX(c18b, { ms: 316n, nonCanonical: true }), x18c = await launchX(c18c, { ms: 316n, nonCanonical: true }), x20 = await launchX(c20, { ms: 316n });
    // ATK8 (council r8 attacker): a tranche on a genuine canonical-pool market, then fresh-dex same-marketId re-create AFTER InitTranche
    const c8 = await mkCreator(); const x8 = await launchX(c8, { ms: 316n });
    const t8 = await newProgAcct(BT, CFG_SIZE); const [t8Pda] = deriveTranchePda(BT, t8.kp.publicKey); const t8Stg = await tokFor(t8Pda); const t8Im = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
    const it8 = await attemptRaw([t8.ix, t8Im.ix, await initIx({ prog: BT, cfg: t8.kp.publicKey, percProg: P, imProg: IM, pool: x8.pool, market: x8.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: x8.rec,
      juniorOwner: c8.publicKey, staging: t8Stg, imReceipt: t8Im.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS })], [t8.kp, t8Im.kp, c8]);
    const t8p0 = it8 === null ? await verifyX(conn, BT, t8.kp.publicKey, expect) : ["InitTranche refused"];
    // BT20 part 1: a tranche on the genuine market (canonical pool), the client sees no problem
    const tc = await newProgAcct(BT, CFG_SIZE); const [tPda] = deriveTranchePda(BT, tc.kp.publicKey); const tStg = await tokFor(tPda); const tIm = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
    const it20 = await attemptRaw([tc.ix, tIm.ix, await initIx({ prog: BT, cfg: tc.kp.publicKey, percProg: P, imProg: IM, pool: x20.pool, market: x20.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: x20.rec,
      juniorOwner: c20.publicKey, staging: tStg, imReceipt: tIm.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS })], [tc.kp, tIm.kp, c20]);
    const p0 = it20 === null ? await verifyX(conn, BT, tc.kp.publicKey, expect) : ["InitTranche refused"];
    const k8 = await kill(x8); const k18 = await kill(x18), k18b = await kill(x18b), k18c = await kill(x18c), k20 = await kill(x20);
    { const r = await recreate(x18, c18); const e = await tryInitM({ rec: x18.rec, mkt: x18.mkt, pool: r.pool, adp: x18.adp }, c18);
      check("BT18.recreated-wallet-oracle-market-refused", k18.e === null && k18.gone && r.re === null && r.pi === null && r.up === null && r.marketId !== undefined && r.marketId !== k18.marketId &&
        !!r.oracleAuth && r.oracleAuth.equals(c18.publicKey) && (await verifiedByte(x18.rec)) !== 0 && e !== null && codeOf(e) === `refused ${BERR.badRecord}`,
        `verified ms-316 market (marketId ${k18.marketId}) wound down + closed in one tx (${k18.e ?? "ok"}, deleted ${k18.gone}); re-created at the same address (${r.re ?? "ok"}): marketId ${r.marketId}, oracleAuth = creator wallet ${!!r.oracleAuth && r.oracleAuth.equals(c18.publicKey)}, IM pool at bump ${r.bump} (${r.pi ?? "ok"}), wallet UpdateOracle ${r.up ?? "ok"}; record.verified ${await verifiedByte(x18.rec)}; InitTranche with the old record ${codeOf(e)} (want refused ${BERR.badRecord}: verifiedNow identity)`); }
    { // BT18b (r13: council lean-buffertranche-r7 ATK-R7-1, committed; r12's BT18b re-created on a non-canonical pool, so the pool check also
      // refused it): M1 ran on a non-canonical pool; M2 is re-created at the same address on the same dex with oracleAuth = the record's own
      // oracle PDA and bufferAuth = the free CANONICAL pool (opened, names M2's marketId). Only the marketId differs from the record: refused
      // badRecord (verifiedNow marketId). The named killing row of Bt12VnIdNoMarketId, which LANDS it.
      const reA = await attemptRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: x18b.mkt, lamports: await rentFor(MARKET_SIZE), space: MARKET_SIZE, programId: P }),
        createMarket(P, { dex: DEX, market: x18b.mkt, mint: MINT, oracleAuth: x18b.oracleAuth, params: { ...LPARAMS, maxStaleness: 316n, rewardRecipient: c18b.publicKey, bufferAuth: x18b.canon } as any })], [x18b.mktKp]);
      const piA = reA === null ? await initPoolAt(x18b.mkt, x18b.canon, x18b.cb) : "no-recreate";
      await waitSlot((await slotNow()) + 3n); await writeFeed(PRICE0);
      const mA: any = reA === null ? parseMarket(await acct(x18b.mkt)) : null;
      const eA = await tryInitM({ rec: x18b.rec, mkt: x18b.mkt, pool: x18b.canon, adp: x18b.adp }, c18b);
      const pA = piA === null ? parseInsPool(await acct(x18b.canon)) : null;
      check("BT18b.recreated-canonical-pool-own-oracle-refused", x18b.bufBump < x18b.cb && k18b.e === null && k18b.gone && reA === null && piA === null && mA !== null && mA.marketId !== k18b.marketId &&
        mA.dex.equals(DEX) && mA.oracleAuth.equals(x18b.oracleAuth) && !!pA && pA.marketId === mA.marketId && eA !== null && codeOf(eA) === `refused ${BERR.badRecord}`,
        `M1 (marketId ${k18b.marketId}, non-canonical pool bump ${x18b.bufBump}, canonical ${x18b.cb}) closed (${k18b.e ?? "ok"}); M2 at the same address on the same dex (${reA ?? "ok"}): marketId ${mA?.marketId}, oracleAuth = the record's PDA ${!!mA && mA.oracleAuth.equals(x18b.oracleAuth)}, bufferAuth = the canonical pool (init ${piA ?? "ok"}, pool.marketId ${pA?.marketId}); InitTranche with M1's record ${codeOf(eA)} (want refused ${BERR.badRecord}: only verifiedNow's marketId conjunct differs)`); }
    { // BT18c (r13, council r7 note 3: a dex-conjunct row): as BT18b, but M2 is created on a FRESH dex whose counter is moved up to M1's marketId,
      // so dex is the only conjunct that differs (marketId equal, oracleAuth = the record's PDA, canonical pool on that dex): refused badRecord
      // (verifiedNow dex). The named killing row of Bt12VnIdNoDex, which LANDS it.
      const d2 = await newProgAcct(P, DEX_SIZE); const de = await attemptRaw([d2.ix, initDex(P, { dex: d2.kp.publicKey, admin: funder.publicKey, mint: MINT, decimals: 6 })], [d2.kp]);
      const D2 = d2.kp.publicKey; let filler = 0; const fillErrs: string[] = [];
      while (de === null && filler < 256) { const next = (await acct(D2)).readBigUInt64LE(72); if (next >= k18c.marketId) break;
        const xs = [] as TransactionInstruction[]; const ks = [] as Keypair[];
        for (let i = 0n; i < 3n && next + i < k18c.marketId; i++) { const mm = await newProgAcct(P, MARKET_SIZE); xs.push(mm.ix, createMarket(P, { dex: D2, market: mm.kp.publicKey, mint: MINT, oracleAuth: funder.publicKey, params: { ...LPARAMS, maxStaleness: 316n, rewardRecipient: c18c.publicKey } as any })); ks.push(mm.kp); filler++; }
        const fe = await attemptRaw(xs, ks); if (fe) { fillErrs.push(String(fe).slice(0, 80)); break; } }
      const reC = de === null ? await attemptRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: x18c.mkt, lamports: await rentFor(MARKET_SIZE), space: MARKET_SIZE, programId: P }),
        createMarket(P, { dex: D2, market: x18c.mkt, mint: MINT, oracleAuth: x18c.oracleAuth, params: { ...LPARAMS, maxStaleness: 316n, rewardRecipient: c18c.publicKey, bufferAuth: x18c.canon } as any })], [x18c.mktKp]) : "no-dex";
      const piC = reC === null ? await initPoolAt(x18c.mkt, x18c.canon, x18c.cb, D2) : "no-recreate";
      await waitSlot((await slotNow()) + 3n); await writeFeed(PRICE0);
      const mC: any = reC === null ? parseMarket(await acct(x18c.mkt)) : null;
      const eC = await tryInitM({ rec: x18c.rec, mkt: x18c.mkt, pool: x18c.canon, adp: x18c.adp, dex: D2 }, c18c);
      const pC = piC === null ? parseInsPool(await acct(x18c.canon)) : null;
      check("BT18c.recreated-fresh-dex-same-id-refused", x18c.bufBump < x18c.cb && k18c.e === null && k18c.gone && de === null && reC === null && piC === null && mC !== null && mC.marketId === k18c.marketId &&
        mC.dex.equals(D2) && !D2.equals(DEX) && mC.oracleAuth.equals(x18c.oracleAuth) && !!pC && pC.marketId === mC.marketId && eC !== null && codeOf(eC) === `refused ${BERR.badRecord}`,
        `M1 (marketId ${k18c.marketId}, non-canonical pool bump ${x18c.bufBump}) closed (${k18c.e ?? "ok"}); fresh dex ${de ?? "ok"} + ${filler} filler markets ${fillErrs.join(",")}; M2 at the same address on the fresh dex (${reC ?? "ok"}): marketId ${mC?.marketId} (want ${k18c.marketId}), oracleAuth = the record's PDA ${!!mC && mC.oracleAuth.equals(x18c.oracleAuth)}, canonical pool on that dex (init ${piC ?? "ok"}, pool.marketId ${pC?.marketId}); InitTranche with M1's record and the fresh dex ${codeOf(eC)} (want refused ${BERR.badRecord}: only verifiedNow's dex conjunct differs)`); }
    { // ATK8: after InitTranche, M1 closed; M2 at the same address on a FRESH dex numbered up to M1's marketId, bufferAuth = the tranche's own pool, oracleAuth = record PDA
      const d2 = await newProgAcct(P, DEX_SIZE); const de = await attemptRaw([d2.ix, initDex(P, { dex: d2.kp.publicKey, admin: funder.publicKey, mint: MINT, decimals: 6 })], [d2.kp]);
      const D2 = d2.kp.publicKey; let filler = 0; const fillErrs: string[] = [];
      while (de === null && filler < 256) { const next = (await acct(D2)).readBigUInt64LE(72); if (next >= k8.marketId) break;
        const xs = [] as TransactionInstruction[]; const ks = [] as Keypair[];
        for (let i = 0n; i < 3n && next + i < k8.marketId; i++) { const mm = await newProgAcct(P, MARKET_SIZE); xs.push(mm.ix, createMarket(P, { dex: D2, market: mm.kp.publicKey, mint: MINT, oracleAuth: funder.publicKey, params: { ...LPARAMS, maxStaleness: 316n, rewardRecipient: c8.publicKey } as any })); ks.push(mm.kp); filler++; }
        const fe = await attemptRaw(xs, ks); if (fe) { fillErrs.push(String(fe).slice(0, 80)); break; } }
      const re8 = de === null ? await attemptRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: x8.mkt, lamports: await rentFor(MARKET_SIZE), space: MARKET_SIZE, programId: P }),
        createMarket(P, { dex: D2, market: x8.mkt, mint: MINT, oracleAuth: x8.oracleAuth, params: { ...LPARAMS, maxStaleness: 316n, rewardRecipient: c8.publicKey, bufferAuth: x8.pool } as any })], [x8.mktKp]) : "no-dex";
      await waitSlot((await slotNow()) + 3n); await writeFeed(PRICE0);
      const m8: any = re8 === null ? parseMarket(await acct(x8.mkt)) : null;
      const pl8 = parseInsPool(await acct(x8.pool));
      const rt8: any = await readTranche(conn, t8.kp.publicKey, BT).catch((e: any) => ({ err: String(e).slice(0, 120) }));
      const p8 = await verifyX(conn, BT, t8.kp.publicKey, expect);
      const tk = await tokFor(c8.publicKey); await mintTo(conn, funder, MINT, tk, funder, 100_000_000n, [], { commitment: "confirmed" });
      const env8: TrEnv = { prog: BT, cfg: t8.kp.publicKey, staging: t8Stg, imReceipt: t8Im.kp.publicKey, pool: x8.pool, dex: DEX, market: x8.mkt, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: IM, percProg: P };
      const dj = await attemptRaw([depositJunior(env8, { owner: c8.publicKey, sourceToken: tk, amount: 40_000_000n, imReceiptSigner: true })], [c8, t8Im.kp]);
      const dj2 = await attemptRaw([depositJunior({ ...env8, dex: D2 }, { owner: c8.publicKey, sourceToken: tk, amount: 40_000_000n, imReceiptSigner: true })], [c8, t8Im.kp]);
      const bal = (await getAccount(conn, tk, "confirmed")).amount; const m8b: any = re8 === null ? parseMarket(await acct(x8.mkt)) : null;
      console.log(`ATK8 detail: InitTranche ${it8 ?? "ok"} p0 ${JSON.stringify(t8p0)}; M1 id ${k8.marketId} killed ${k8.e ?? "ok"} gone ${k8.gone}; fresh dex ${de ?? "ok"} fillers ${filler} ${fillErrs.join(",")}; M2 ${re8 ?? "ok"} id ${m8?.marketId} dex=D2 ${!!m8 && m8.dex.equals(D2)} bufferAuth=pool ${!!m8 && m8.bufferAuth?.equals?.(x8.pool)}; pool.marketId ${pl8.marketId} pool.dex=D1 ${pl8.dex?.equals?.(DEX)}; readTranche gate ${rt8?.gate} err ${rt8?.err ?? "-"}; verifyTranche ${JSON.stringify(p8).slice(0, 300)}; depositJunior(D1) ${(dj === null ? "LANDED" : `code ${dj}`)}; depositJunior(D2) ${(dj2 === null ? "LANDED" : `code ${dj2}`)}; creator bal ${bal}; M2.buffer ${m8b?.buffer}`);
      check("ATK8.fresh-dex-recreate-after-init-deposits-refused", it8 === null && t8p0.length === 0 && k8.e === null && k8.gone && re8 === null && !!m8 && m8.marketId === k8.marketId && m8.dex.equals(D2) &&
        rt8?.err === undefined && rt8?.gate !== undefined && rt8.gate !== GATE.final && // lane fix9: "reads live" is asserted, not only printed
        pl8.marketId === m8.marketId && dj === 127 && dj2 === 1061 && bal === 100_000_000n && p8.some((x) => /another dex/.test(x)),
        `M2 reads live to the tranche (gate ${rt8?.gate}); deposits refused (${(dj === null ? "LANDED" : `code ${dj}`)} / ${(dj2 === null ? "LANDED" : `code ${dj2}`)}); creator tokens intact ${bal}; client flags dex: ${p8.some((x) => /another dex/.test(x))}`); }
    { const r = await recreate(x20, c20); const p1 = await verifyX(conn, BT, tc.kp.publicKey, expect);
      check("BT20.client-verify-flags-recreated-market", it20 === null && p0.length === 0 && k20.e === null && k20.gone && r.re === null && p1.some((x) => /identity|re-created|canonical/.test(x)),
        `tranche on the genuine market (InitTranche ${it20 ?? "ok"}): verifyTranche ${JSON.stringify(p0)} (want []); market closed (${k20.e ?? "ok"}) and re-created with the creator's wallet as oracle (${r.re ?? "ok"}): verifyTranche ${JSON.stringify(p1).slice(0, 300)} (want an identity problem)`); }
  }
  { // BT14: a launcher cfg with an older version byte under this program id (the state an in-place upgrade leaves; simulated here by writing
    // the one byte, cfg @4): verifiedNow's checkCfg refuses it (kills verifiedNow without checkCfg)
    const c = await mkCreator(); const L = await launchA(c, false); const ver = await trancheVerifyAccounts(conn, L.rec);
    const info = (await conn.getAccountInfo(ver.launcherCfg, "confirmed"))!; const d = Buffer.from(info.data); const v0 = d[4]; d[4] = v0 - 1;
    const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
      params: [ver.launcherCfg.toBase58(), { lamports: info.lamports, data: d.toString("hex"), owner: info.owner.toBase58(), executable: false }] }) }); const j: any = await r.json();
    await writeFeed(PRICE0); const e = await tryInitM(L, c);
    check("BT14.older-version-launcher-cfg-refused", !j.error && e !== null, `verified market; its launcher cfg's version byte ${v0} -> ${v0 - 1} (as an older cfg after an upgrade; surfnet_setAccount ${j.error ? "FAILED" : "ok"}): InitTranche ${codeOf(e)} (want refused)`); }
  if (RP) { // ---------------- BT13: relay class
    await sendRaw([initRoot(RP, { authority: funder.publicKey, registrar: protocolOwner.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
    await sendRaw([registerSource(RP, { registrar: protocolOwner.publicKey, source: PFEED, sourceType: SOURCE_PYTH_V2, shard: 0, bump: PBUMP })], [protocolOwner]);
    const rcfg = await mkCfg(true);
    const packFund = (dead: bigint, base: bigint, cap: bigint) => base | (dead << 16n) | (cap << 32n);
    const launchR = async (creator: Keypair) => {
      await writeFeed(PRICE0);
      const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), relay = await newProgAcct(RP, RELAY_CFG_SIZE);
      const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey); const [pool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, 0n, 0n, 1); const [relayPda, relayBump] = deriveRelayPda(RP, relay.kp.publicKey);
      await sendRaw([rec.ix, mkt.ix, relay.ix, launchMarket(LP, { cfg: rcfg.cfg, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
        oracleAuth: relayPda, splitPda: split, bump, bufBump, params: { ...LPARAMS, maxStaleness: 600n, fundingCfg: packFund(100n, 0n, 100n), bufferAuth: pool }, oracleCfg: relay.kp.publicKey, oracleBump: relayBump, oracleClass: 1 })],
        [rec.kp, mkt.kp, relay.kp, creator]);
      await writeFeed(PRICE0);
      await sendRaw([initRelay(RP, { cfg: relay.kp.publicKey, percolator: P, source: PFEED, guardian: protocolOwner.publicKey, feedOrMarket: mkt.kp.publicKey,
        params: { sourceType: SOURCE_PYTH_V2, mode: 1, feedId: FEED_ID, pdaBump: relayBump, rootIdx: 0, maxSourceAge: 60n, maxConfBps: 50n, ewmaAlphaBps: 0n, ewmaMaxDevBps: 500n, multBps: 10_000n, minFundDt: 1n } }),
        insInitPool(IM, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 })], [relay.kp]);
      await writeFeed(PRICE0);
      await sendRaw([activate(LP, { cfg: rcfg.cfg, record: rec.kp.publicKey, market: mkt.kp.publicKey, adapterCfg: relay.kp.publicKey, bufPool: pool, registry: rcfg.registry, legs: [{ feed: PFEED, idx: 0 }] })], []);
      return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, pool, adp: relay.kp.publicKey };
    };
    const halt = (L: Lm, h: boolean) => sendRaw([setHalt(RP, { cfg: L.adp, guardian: protocolOwner.publicKey, halt: h })], [protocolOwner]);
    { const c = await mkCreator(); const L = await launchR(c); await writeFeed(PRICE0); const e = await tryInitM(L, c);
      check("BT13c.relay-market-unhalted-init-lands", (await verifiedByte(L.rec)) === 2 && e === null, `verified relay market (byte ${await verifiedByte(L.rec)}), source fresh and in band, relay not halted: InitTranche ${codeOf(e)} (want LANDED)`); }
    { const c = await mkCreator(); const L = await launchR(c); await halt(L, true); await writeFeed(PRICE0); const e = await tryInitM(L, c); await halt(L, false);
      const age = (await slotNow()) - parseMarket(await acct(L.mkt)).lastOracleSlot;
      check("BT13.halted-relay-init-refused", (await verifiedByte(L.rec)) === 2 && e !== null, `verified relay market (byte 2, mark age ${age}), source fresh and in band, relay HALTED by the guardian: InitTranche ${codeOf(e)} (want refused: a halted relay is unreadable)`); }
  } else check("BT13.halted-relay-init-refused", false, "FEED_RELAY_ID not set (BT_EXTRA feed_relay=<relay ELF>)");

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nBTRANCHE FINDINGS-8 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-8 E2E (ABI ${ABI}): fatal`); process.exit(1); });
