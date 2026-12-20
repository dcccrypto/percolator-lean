/**
 * v3 fail-first repro of council lean-buffertranche-r2 (FAIL 5.4, veto) rows, built from the council's own seat evidence
 * (seats/attacker-evidence/btranche-attacker-e2e.ts rows A/B, seats/risk-evidence/btranche-risk-e2e.ts rows R1/R2, veto-check control
 * row C) plus r2 #2/#4/#6 and the v3 sweep rows. Run on the reviewed ELF e11fdc9b (BT_ABI=2, want RED on the exploit rows) and on v3
 * (BT_ABI=3, want GREEN). Rows are independent: each builds its own market + tranche (no cascade).
 * Header of the r1 file this harness was copied from:
 * Fail-first repro of council lean-buffertranche-r1 findings (BufferTranche), runnable against BOTH tranche ABIs so the same rows
 * go RED on the reviewed ELF 75ac5ed0 (BT_ABI=1) and GREEN on the fix (BT_ABI=2). Toly's Core + IM are unmodified (hash-gated by
 * the runner). A row marked ok means the SAFETY PROPERTY held; on the reviewed ELF the exploit rows are expected to FAIL.
 *  F1 (VETO, Risk): the creator holds a matured junior ticket and fires it once bad debt is visible but not yet charged; Init accepts
 *     juniorMinBps 0 / juniorDelay 0 / juniorDelay < exitDelay. Want: refused, seniors lose 0 from a bad debt smaller than the junior.
 *  F2 (VETO, Attacker part 2): bob opens a senior ticket when he stakes and fires it once bad debt is visible. Want: refused; alice
 *     and bob share the senior loss pro rata.
 *  F2b ("re-check value at completion against losses since request"): a gain while pending does not go to the leaver.
 *  F3 (HIGH, Attacker part 1): a newcomer deposits while the senior class has an open deficit and captures part of the restoration.
 *  F4 (HIGH): a tranche cfg owned by the real tranche program over a fake IM + fake launcher (2nd deployments of the same bytes).
 *  F5 (MED, Risk R8): a direct IM staker runs before the charge: the tranche is never worse off than a tranche-only pool (theorem
 *     foreign_stakers_never_hurt) - a regression, holds on both ABIs.
 *  F7 (LOW, Risk R3): a loss within the junior then an equal recovery restores the junior; after every staker left, gains go to the
 *     junior and not to the dead shares.
 * Env: as btranche-e2e.ts + BT_ABI (1|2), FAKELAUNCHER_ID (2nd launcher deployment), FAKEIM_ID (2nd IM deployment).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, initPortfolio, depositCollateral, trade, deriveOracleAuth, adapterInit, adapterCrank, liquidate, depositBuffer } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool, insDeposit, insWithdraw, parseInsPool, parseModuleInsReceipt, MODULE_INS_RECEIPT_SIZE } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { LAUNCHER_CFG_SIZE, MARKET_RECORD_SIZE, deriveSplitPda, initLauncher, launchMarket, activate, LaunchParams } from "../client/launcher.js";
import {
  BERR, deriveTranchePda, initTranche, depositSenior, depositJunior, sync, requestExit, completeExit, juniorRequest, juniorComplete,
  liveNavOf, initPins, verifyTranche, readTranche, withSweep, marketSweep, type TrEnv,
} from "../client/btranche.js";
import { trancheVerifyAccounts } from "../client/btranche.js";
import { startWindDown } from "../../work/percolator-cli-local/src/lean/instructions.js";

const ABI = Number(process.env.BT_ABI ?? "3");   // 2 = reviewed e11fdc9b (v2 layout), 3 = this fix (same layout)
const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!), BT = new PublicKey(process.env.BTRANCHE_ID!);
const FAKE_LP = new PublicKey(process.env.FAKELAUNCHER_ID ?? process.env.LAUNCHER_ID!), FAKE_IM = new PublicKey(process.env.FAKEIM_ID ?? JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8")).insuranceModule);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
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
/** v3: every tranche sweep op gets the current sweep appended (harmless trailing accounts on e11fdc9b, which ignores them) */
const sendRaw = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
const send = async (ixs: TransactionInstruction[], s: Keypair[]) => sendRaw(await withSweep(conn, BT, ixs), s);
async function attemptRaw(ixs: TransactionInstruction[], s: Keypair[]): Promise<number | null> { try { await sendRaw(ixs, s); return null; } catch (e: any) { return errCode(e) ?? -1; } }
/** simulate only (no state change, so a refusal row never cascades into later rows): null = would land, else the custom code */
async function simulateRaw(ixs: TransactionInstruction[], s: Keypair[]): Promise<number | null> {
  const tx = new Transaction().add(...ixs); tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  tx.sign(funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey)));
  const r = await conn.simulateTransaction(tx); const e: any = r.value.err; if (!e) return null;
  const c = e?.InstructionError?.[1]?.Custom; return typeof c === "number" ? c : -1;
}
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(`${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`); return m ? parseInt(m[1], 16) : null; };
/** send; return null if it landed, else the custom error code (or -1) */
async function attempt(ixs: TransactionInstruction[], s: Keypair[]): Promise<number | null> { try { await send(ixs, s); return null; } catch (e: any) { return errCode(e) ?? -1; } }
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

// ------------------------------------------------------------------ ABI shim: v1 (reviewed ELF 75ac5ed0) vs v2
const CFG_SIZE = ABI === 1 ? 456 : 480, REC_SIZE = ABI === 1 ? 96 : 104;
const u64 = (b: Buffer, o: number) => b.readBigUInt64LE(o);
const cfgOf = (b: Buffer) => ({ sv: u64(b, 400), claim: u64(b, 408), jv: u64(b, 416), seniorShares: u64(b, 424), jPending: u64(b, 432), jUnlock: u64(b, 440),
  exitWindow: ABI === 1 ? 0n : u64(b, 456), jclaim: ABI === 1 ? 0n : u64(b, 464) });
const recOf = (b: Buffer) => ({ shares: u64(b, 72), pending: u64(b, 80), unlock: u64(b, 88), capVal: ABI === 1 ? 0n : u64(b, 96) });
type P2 = { seniorGainBps: bigint; juniorMinBps: bigint; exitDelay: bigint; juniorDelay: bigint; minDeposit: bigint; exitWindow: bigint };
async function initIx(a: Parameters<typeof initTranche>[0]) {   // v6 r8: + the launcher's verify accounts (InitTranche 15-18)
  const ix = initTranche({ ...a, verify: a.verify ?? await trancheVerifyAccounts(conn, a.record) });
  return ABI === 1 ? new TransactionInstruction({ programId: ix.programId, keys: ix.keys.slice(0, 14), data: ix.data.subarray(0, 48) }) : ix;
}
const reqIx = (e: TrEnv, a: { receipt: PublicKey; owner: PublicKey; shares: bigint }) => { const ix = requestExit(e, a); return ABI === 1 ? new TransactionInstruction({ programId: ix.programId, keys: ix.keys.slice(0, 3), data: ix.data }) : ix; };
const jreqIx = (e: TrEnv, a: { owner: PublicKey; amount: bigint }) => { const ix = juniorRequest(e, a); return ABI === 1 ? new TransactionInstruction({ programId: ix.programId, keys: ix.keys.slice(0, 2), data: ix.data }) : ix; };

// ------------------------------------------------------------------ mock Pyth feed + market builder
const src = Keypair.generate();
async function writeFeed(priceE6: bigint) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, src.publicKey, mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}
const PRICE0 = 100_000_000n;
const LPARAMS: LaunchParams = { initPrice: PRICE0, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n };
const PARAMS: P2 = { seniorGainBps: 8000n, juniorMinBps: 2000n, exitDelay: 40n, juniorDelay: 48n, minDeposit: 1_000_000n, exitWindow: 10n };
let FEED_TYPE = 0;

async function launcherCfg(lp: PublicKey, im: PublicKey) {
  const lcfg = await newProgAcct(lp, LAUNCHER_CFG_SIZE);
  await send([lcfg.ix, initLauncher(lp, { cfg: lcfg.kp.publicKey, percolator: P, dex: DEX, protocolOwner: Keypair.generate().publicKey, insuranceModule: im, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 0n, minTradeFeeBps: 5n, bufCooldown: 0n, bufDelay: 0n, feedOwners: [MOCK_PYTH], authority: funder.publicKey })], [lcfg.kp]);
  return lcfg.kp.publicKey;
}
async function launch(lp: PublicKey, im: PublicKey, lcfg: PublicKey, creator: Keypair, maxStaleness = LPARAMS.maxStaleness) {
  await writeFeed(PRICE0);
  const rec = await newProgAcct(lp, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
  const [split, bump] = deriveSplitPda(lp, rec.kp.publicKey);
  const [pool, bufBump] = deriveInsPool(im, mkt.kp.publicKey, 0n, 0n, 1);
  const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
  await send([rec.ix, mkt.ix, launchMarket(lp, { cfg: lcfg, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
    oracleAuth, splitPda: split, bump, bufBump, params: { ...LPARAMS, maxStaleness, bufferAuth: pool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
  await send([insInitPool(im, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 })], []);
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
    adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: src.publicKey, feedType: FEED_TYPE, maxFeedAge: 9000n, maxConfBps: 500n, fundingBpsPerStep: 0n, feedId: FEED_ID }),
    activate(lp, { cfg: lcfg, record: rec.kp.publicKey, market: mkt.kp.publicKey, adapterCfg: adp.publicKey, bufPool: pool })], [adp]);
  return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, pool, adp: adp.publicKey };
}

/** one market + tranche + actors; junior 40 (credit 39.999), alice senior 100, optionally bob senior 60 */
async function world(tag: string, lcfg: PublicKey, o: { bob?: boolean; maxStaleness?: bigint } = {}) {
  const creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), carol = Keypair.generate(), dave = Keypair.generate(), erin = Keypair.generate(), zed = Keypair.generate();
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })], []);
  const L = await launch(LP, IM, lcfg, creator, o.maxStaleness);
  const trCfg = await newProgAcct(BT, CFG_SIZE); const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey);
  const staging = await tokFor(PDA);
  const tok: Record<string, PublicKey> = {};
  for (const [n, k] of Object.entries({ creator, alice, bob, carol, dave, erin, zed })) { tok[n] = await tokFor(k.publicKey); await mintTo(conn, funder, MINT, tok[n], funder, 2_000_000_000n, [], { commitment: "confirmed" }); }
  const imRec = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
  await send([trCfg.ix, imRec.ix, await initIx({ prog: BT, cfg: trCfg.kp.publicKey, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec,
    juniorOwner: creator.publicKey, staging, imReceipt: imRec.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS })], [trCfg.kp, imRec.kp, creator]);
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
  // a short that goes bankrupt once the mark is pushed: dave short 10 @100 with $102 posted
  const pCarol = await newProgAcct(P, PORTFOLIO_SIZE), pDave = await newProgAcct(P, PORTFOLIO_SIZE);
  const openShort = async () => {
    await send([pCarol.ix, initPortfolio(P, { dex: DEX, portfolio: pCarol.kp.publicKey, owner: carol.publicKey }), pDave.ix, initPortfolio(P, { dex: DEX, portfolio: pDave.kp.publicKey, owner: dave.publicKey })], [pCarol.kp, carol, pDave.kp, dave]);
    await send([depositCollateral(P, V, { portfolio: pCarol.kp.publicKey, depositor: carol.publicKey, sourceToken: tok.carol, amount: 900_000_000n }), depositCollateral(P, V, { portfolio: pDave.kp.publicKey, depositor: dave.publicKey, sourceToken: tok.dave, amount: 102_000_000n })], [carol, dave]);
    await send([trade(P, { dex: DEX, market: L.mkt, longPortfolio: pCarol.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pDave.kp.publicKey, shortOwner: dave.publicKey, mode: TRADE_MODE.OPEN, qty: 10_000_000n })], [carol, dave]);
  };
  const pushPrice = async (target: bigint) => {
    await writeFeed(target);
    for (let g = 0; g < 500; g++) {
      if (parseMarket(await acct(L.mkt)).markPrice === target) return await slotNow();
      try { await send([adapterCrank(OA, { cfg: L.adp, market: L.mkt, feed: src.publicKey, percolator: P })], []); } catch { await sleep(300); }
      if (g % 25 === 24) await writeFeed(target);
      await sleep(250);
    }
    throw new Error(`${tag}: pushPrice ${target} not reached`);
  };
  const liqTok = await tokFor(Keypair.generate().publicKey);
  const liquidateDave = async () => { const pre = await snap(); await send([liquidate(P, V, { market: L.mkt, portfolio: pDave.kp.publicKey, liquidatorToken: liqTok, mode: 0 })], []); await send([sync(env)], []); const post = await snap(); return { pre, post, debit: pre.mkt.buffer - post.mkt.buffer }; };
  return { tag, L, env, creator, alice, bob, erin, zed, tok, recA, recB, imRec, snap, openShort, pushPrice, liquidateDave, pCarol: pCarol.kp.publicKey, pDave: pDave.kp.publicKey };
}

// ======================= council lean-buffertranche-r2 rows (each row family builds its own market + tranche)
const valOf = (shares: bigint, c: { sv: bigint; seniorShares: bigint }) => (shares * c.sv) / c.seniorShares;
/** each row family runs on its own market; an exception fails that family only (independent rows) */
async function guard(name: string, fn: () => Promise<void>) { try { await fn(); } catch (e: any) { check(`${name}.fatal`, false, `${e?.message ?? e} ${(e?.logs ?? []).slice(-3).join(" | ")}`); } }
async function main() {
  console.log(`btranche FINDINGS-2 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  await send([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);
  const lcfg = await launcherCfg(LP, IM);
  const cons = (id: string, s: any) => check(id, s.cfg.sv + s.cfg.jv === s.V, `sv ${U(s.cfg.sv)} + jv ${U(s.cfg.jv)} = ${U(s.cfg.sv + s.cfg.jv)} vs live NAV ${U(s.V)}`);

  // A (Attacker seat A, VETO; = Risk R1): bad debt visible (bankrupt short, unliquidated, shortfall 79 > junior 40). bob opens a FRESH
  //    senior ticket and the creator a FRESH junior ticket; both complete after their delays; only then is the bad debt liquidated.
  await guard("block1", async () => { const w = await world("A", lcfg, { bob: true }); const s0 = await w.snap();
    const rb = recOf(await acct(w.recB.kp.publicKey)), ra = recOf(await acct(w.recA.kp.publicKey));
    await w.openShort(); const vis = await w.pushPrice(118_000_000n); const sv = await w.snap();
    const sw = await marketSweep(conn, P, DEX, w.L.mkt);
    console.log(`  A: loss visible at slot ${vis}: mark ${sv.mkt.markPrice}, buffer ${U(sv.mkt.buffer)} uncharged, pending shortfall ${U(sw.pending)} over ${sw.legs.length}/${sw.activeLegs} legs; cfg sv ${U(sv.cfg.sv)} jv ${U(sv.cfg.jv)}`);
    const jAmt = 7_000_000n;
    const cj = await attempt([jreqIx(w.env, { owner: w.creator.publicKey, amount: jAmt })], [w.creator]);
    const jUnlock = cfgOf(await acct(w.env.cfg)).jUnlock;
    const cb = await attempt([reqIx(w.env, { receipt: w.recB.kp.publicKey, owner: w.bob.publicKey, shares: rb.shares })], [w.bob]);
    const bRec = recOf(await acct(w.recB.kp.publicKey)); const tReqB = await slotNow();
    await waitSlot(jUnlock > bRec.unlock ? jUnlock : bRec.unlock);
    const tb0 = await tokBal(w.tok.bob), tc0 = await tokBal(w.tok.creator);
    const cbx = await attempt([completeExit(w.env, { receipt: w.recB.kp.publicKey, owner: w.bob.publicKey, destToken: w.tok.bob })], [w.bob]);
    const cjx = cj === null ? await attempt([juniorComplete(w.env, { owner: w.creator.publicKey, destToken: w.tok.creator })], [w.creator]) : -3;
    const bobPaid = (await tokBal(w.tok.bob)) - tb0, crPaid = (await tokBal(w.tok.creator)) - tc0;
    const mid = await w.snap();
    const r = await w.liquidateDave(); cons("A.cons-after-liq", r.post);
    const ra2 = recOf(await acct(w.recA.kp.publicKey));
    const aliceVal0 = valOf(ra.shares, s0.cfg), aliceVal1 = valOf(ra2.shares, r.post.cfg);
    const sLoss = r.debit > s0.cfg.jv ? r.debit - s0.cfg.jv : 0n;
    const fairA = (sLoss * ra.shares) / s0.cfg.seniorShares, fairB = (sLoss * rb.shares) / s0.cfg.seniorShares;
    const bobFairNet = valOf(rb.shares, s0.cfg) - fairB;
    console.log(`  A: bob requested ${tReqB - vis} slots after the loss (${cb === null ? "landed" : cb}), CompleteExit ${cbx === null ? "landed" : cbx} paid ${U(bobPaid)}; creator JuniorRequest ${cj === null ? "landed" : "refused " + cj}, paid ${U(crPaid)}; buffer before liq ${U(mid.mkt.buffer)}; Core charged ${U(r.debit)}`);
    check("A.fresh-senior-ticket-pays-net-of-pending-loss", cbx === null && bobPaid <= bobFairNet + 1_000n,
      `bob's value ${U(valOf(rb.shares, s0.cfg))} less his pro-rata share ${U(fairB)} of the on-chain loss = ${U(bobFairNet)}; paid ${U(bobPaid)} (exit ${cbx === null ? "landed" : "refused " + cbx}: a pending loss reprices, it does not block)`);
    check("A.alice-loss-pro-rata", absd(aliceVal0 - aliceVal1, fairA) <= 1_000n,
      `alice ${U(aliceVal0)} -> ${U(aliceVal1)} lost ${U(aliceVal0 - aliceVal1)} vs fair pro-rata ${U(fairA)} (bob stayed or not)`);
    check("A.fresh-junior-ticket-takes-nothing", crPaid === 0n,
      `creator asked ${U(jAmt)} while the pending loss ${U(sw.pending)} exceeds the junior ${U(sv.cfg.jv)}: request ${cj === null ? "LANDED" : "refused " + cj}, took ${U(crPaid)}`);
    check("A.fresh-junior-request-refused", cj === BERR.insufficient || cj === BERR.ratioBreached,
      `creator JuniorRequest ${U(jAmt)} under a pending loss ${U(sw.pending)} > junior ${U(sv.cfg.jv)}: ${cj === null ? "LANDED" : "refused " + cj} (want ${BERR.insufficient} or ${BERR.ratioBreached} at request, not only at completion)`);
    const st = await tokBal(w.env.staging); check("A.staging-empty", st === 0n, `staging balance ${st}`);
  });

  // R2 (Risk seat R2): shortfall 29 < junior 40. The creator asks for all of the junior above the cushion; seniors must lose 0.
  await guard("block2", async () => { const w = await world("R2", lcfg); const s0 = await w.snap();
    await w.openShort(); await w.pushPrice(113_000_000n); const pre = await w.snap();
    const ask = pre.cfg.jv - ((pre.cfg.sv * PARAMS.juniorMinBps) / 10_000n + 1n);
    const cReq = await attempt([jreqIx(w.env, { owner: w.creator.publicKey, amount: ask })], [w.creator]);
    let code: number | null = -3, paid = 0n;
    if (cReq === null) { const unlock = cfgOf(await acct(w.env.cfg)).jUnlock; await waitSlot(unlock); const tok0 = await tokBal(w.tok.creator);
      code = await attempt([juniorComplete(w.env, { owner: w.creator.publicKey, destToken: w.tok.creator })], [w.creator]); paid = (await tokBal(w.tok.creator)) - tok0; }
    check("R2.fresh-junior-ticket-after-visible-loss", paid === 0n,
      `creator requests ${U(ask)} after mark 113 (${cReq === null ? "LANDED" : "refused " + cReq}; want ${BERR.insufficient} or ${BERR.ratioBreached}); JuniorComplete ${code === null ? "LANDED" : code === -3 ? "not reached" : "refused " + code}: took ${U(paid)}`);
    check("R2.fresh-junior-request-refused", cReq === BERR.insufficient || cReq === BERR.ratioBreached,
      `creator JuniorRequest ${U(ask)} after mark 113: ${cReq === null ? "LANDED" : "refused " + cReq} (want ${BERR.insufficient} or ${BERR.ratioBreached} at request)`);
    const r = await w.liquidateDave(); cons("R2.cons-after-liq", r.post);
    const seniorLoss = s0.cfg.sv - r.post.cfg.sv;
    check("R2.seniors-untouched-by-bad-debt-below-junior", r.debit < s0.cfg.jv && seniorLoss === 0n,
      `Core charged ${U(r.debit)} (< junior ${U(s0.cfg.jv)}); senior ${U(s0.cfg.sv)} -> ${U(r.post.cfg.sv)} (loss ${U(seniorLoss)}); junior ${U(r.post.cfg.jv)}`);
  });

  // J (r1 F1 shape on a FRESH loss): the creator's ticket was requested BEFORE the loss; the loss becomes visible while it is pending;
  //    the creator completes inside the window, before the charge. Seniors must lose 0 from a shortfall smaller than the junior.
  await guard("blockJ", async () => { const w = await world("J", lcfg); const s0 = await w.snap();
    const ask = s0.cfg.jv - ((s0.cfg.sv * PARAMS.juniorMinBps) / 10_000n + 1n);
    await send([jreqIx(w.env, { owner: w.creator.publicKey, amount: ask })], [w.creator]);
    const unlock = cfgOf(await acct(w.env.cfg)).jUnlock;
    await w.openShort(); const vis = await w.pushPrice(113_000_000n);
    await waitSlot(unlock); const tok0 = await tokBal(w.tok.creator);
    const code = await attempt([juniorComplete(w.env, { owner: w.creator.publicKey, destToken: w.tok.creator })], [w.creator]);
    const paid = (await tokBal(w.tok.creator)) - tok0;
    const r = await w.liquidateDave(); const seniorLoss = s0.cfg.sv - r.post.cfg.sv;
    check("J.held-junior-ticket-after-loss-cannot-take-claimed-value", seniorLoss === 0n && r.debit < s0.cfg.jv,
      `creator requested ${U(ask)} before the loss (visible at ${vis}, unlock ${unlock}); JuniorComplete ${code === null ? `LANDED, took ${U(paid)}` : "refused " + code}; Core then charged ${U(r.debit)} (< junior ${U(s0.cfg.jv)}); seniors lost ${U(seniorLoss)} (want 0)`);
  });

  // C (veto-check control): Liquidate lands BEFORE the ticket unlocks -> the loss is shared pro rata (regression, both ELFs).
  await guard("block3", async () => { const w = await world("C", lcfg, { bob: true }); const s0 = await w.snap();
    const rb = recOf(await acct(w.recB.kp.publicKey));
    await w.openShort(); await w.pushPrice(118_000_000n);
    await send([reqIx(w.env, { receipt: w.recB.kp.publicKey, owner: w.bob.publicKey, shares: rb.shares })], [w.bob]);
    const r = await w.liquidateDave(); await waitSlot(recOf(await acct(w.recB.kp.publicKey)).unlock);
    const t0 = await tokBal(w.tok.bob);
    const code = await attempt([completeExit(w.env, { receipt: w.recB.kp.publicKey, owner: w.bob.publicKey, destToken: w.tok.bob })], [w.bob]);
    const paid = (await tokBal(w.tok.bob)) - t0;
    const fairB = ((r.debit - s0.cfg.jv) * rb.shares) / s0.cfg.seniorShares, want = valOf(rb.shares, s0.cfg) - fairB;
    check("C.control-liquidated-first-shared-pro-rata", code === null && absd(paid, want) <= 2_000n, `charge ${U(r.debit)} before unlock; bob paid ${U(paid)} vs pro-rata ${U(want)}`);
  });

  // B (Attacker seat B, r2 #5): pins are a true singleton
  await guard("block4", async () => { const mallory = Keypair.generate(); await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: mallory.publicKey, lamports: 50_000_000 })], []);
    const c1 = await attempt([initPins(BT, { authority: mallory.publicKey, percProg: P, imProg: FAKE_IM, launcherProg: FAKE_LP })], [mallory]);
    check("B.non-authority-initpins-refused", c1 !== null, `mallory InitPins: ${c1 === null ? "LANDED" : "refused " + c1}`);
    let canonB = 255; for (; canonB >= 0; canonB--) { try { PublicKey.createProgramAddressSync([Buffer.from("btpn"), Buffer.from([canonB])], BT); break; } catch {} }
    let alt: [PublicKey, number] | null = null; for (let b = canonB - 1; b >= 0 && !alt; b--) { try { alt = [PublicKey.createProgramAddressSync([Buffer.from("btpn"), Buffer.from([b])], BT), b]; } catch {} }
    const c2 = alt ? await attempt([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: FAKE_IM, launcherProg: FAKE_LP, pins: alt[0], bump: alt[1] })], []) : -2;
    check("B.second-pins-by-authority-refused", c2 !== null && c2 !== -2, `upgrade authority InitPins on non-canonical bump ${alt?.[1]} (canonical ${canonB}) with FAKE IM/launcher: ${c2 === null ? "LANDED" : "refused " + c2} (want ${BERR.badPins})`);
  });

  // P (r2 #2 junior-deficit pump): a charge within the junior opens a junior deficit; the creator re-deposits it. The deposit must
  //    fill the deficit (no restoration priority bought), so a later gain is split with the seniors.
  await guard("block5", async () => { const w = await world("P", lcfg);
    await w.openShort(); await w.pushPrice(113_000_000n); await w.liquidateDave();
    const pre = await w.snap(); const def0 = pre.cfg.jclaim - pre.cfg.jv;
    await send([depositJunior(w.env, { owner: w.creator.publicKey, sourceToken: w.tok.creator, amount: def0 })], [w.creator]);
    const post = await w.snap(); const credit = post.cfg.jv - pre.cfg.jv, def1 = post.cfg.jclaim - post.cfg.jv;
    check("P.junior-redeposit-fills-deficit", def1 <= (def0 > credit ? def0 - credit : 0n) + 1_000n,
      `junior deficit ${U(def0)} after the charge; re-deposit credit ${U(credit)}; deficit after ${U(def1)} (want <= ${U(def0 > credit ? def0 - credit : 0n)})`);
    const G = 10_000_000n;
    await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: G })], [w.zed]); await send([sync(w.env)], []);
    const g = await w.snap(); const sGain = g.cfg.sv - post.cfg.sv;
    check("P.later-gain-split-with-seniors", sGain >= (G * 8000n) / 10_000n - 2_000n, `a ${U(G)} gain after the re-deposit: seniors +${U(sGain)} (want ~${U((G * 8000n) / 10_000n)}), junior +${U(g.cfg.jv - post.cfg.jv)}`);
  });

  // D (r2 #4): open senior deficit + an adequate cushion: only the deficit rule can refuse (exact code). C4 (r2 #6) in the same market:
  //    a senior requesting during the deficit keeps the restoration that arrives while pending.
  await guard("block6", async () => { const w = await world("D", lcfg);
    await w.openShort(); await w.pushPrice(118_000_000n); await w.liquidateDave();
    await send([depositJunior(w.env, { owner: w.creator.publicKey, sourceToken: w.tok.creator, amount: 100_000_000n })], [w.creator]);
    const s1 = await w.snap(); const recE = await newProgAcct(BT, REC_SIZE);
    const cushionOk = (s1.cfg.sv + 10_000_000n) * PARAMS.juniorMinBps <= s1.cfg.jv * 10_000n;
    const code = await attempt([recE.ix, depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: recE.kp.publicKey, freshReceipt: true, owner: w.erin.publicKey, sourceToken: w.tok.erin, amount: 10_000_000n })], [recE.kp, w.erin]);
    check("D.deposit-refused-by-deficit-rule-exactly", s1.cfg.claim > s1.cfg.sv && cushionOk && code === BERR.deficitOpen,
      `senior deficit ${U(s1.cfg.claim - s1.cfg.sv)} open, cushion ok (${cushionOk}: jv ${U(s1.cfg.jv)} vs sv+10 ${U(s1.cfg.sv + 10_000_000n)}); erin's deposit ${code === null ? "LANDED" : "refused " + code} (want exactly ${BERR.deficitOpen})`);
    const ra = recOf(await acct(w.recA.kp.publicKey)); const c0 = s1.cfg; const valAtReq = valOf(ra.shares, c0); const deficit = c0.claim - c0.sv;
    await send([reqIx(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, shares: ra.shares })], [w.alice]);
    const unlock = recOf(await acct(w.recA.kp.publicKey)).unlock;
    await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: deficit + 1_000_000n })], [w.zed]); await send([sync(w.env)], []);
    await waitSlot(unlock); const t0 = await tokBal(w.tok.alice);
    const c2 = await attempt([completeExit(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice })], [w.alice]);
    const paid = (await tokBal(w.tok.alice)) - t0; const restShare = (deficit * ra.shares) / c0.seniorShares;
    check("C4.restoration-while-pending-reaches-leaver", c2 === null && paid + 2_000n >= valAtReq + restShare,
      `alice requested at ${U(valAtReq)} during a ${U(deficit)} deficit; it was restored while pending (her share ${U(restShare)}); CompleteExit ${c2 === null ? "landed" : "refused " + c2}, paid ${U(paid)} (want >= ${U(valAtReq + restShare)})`);
  });

  // S (v3 sweep integrity): pending loss 79 beyond the junior, unliquidated.
  await guard("block7", async () => { const w = await world("S", lcfg); await w.openShort(); await w.pushPrice(118_000_000n);
    const sw = await marketSweep(conn, P, DEX, w.L.mkt);
    const recE = await newProgAcct(BT, REC_SIZE);
    const c3 = await attempt([recE.ix, depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: recE.kp.publicKey, freshReceipt: true, owner: w.erin.publicKey, sourceToken: w.tok.erin, amount: 10_000_000n })], [recE.kp, w.erin]);
    check("S3.deposit-under-pending-senior-loss-refused", c3 === BERR.lossPending, `pending ${U(sw.pending)} > junior; erin deposits 10: ${c3 === null ? "LANDED" : "refused " + c3} (want ${BERR.lossPending})`);
    const ra = recOf(await acct(w.recA.kp.publicKey));
    await send([reqIx(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, shares: ra.shares / 2n })], [w.alice]);
    await waitSlot(recOf(await acct(w.recA.kp.publicKey)).unlock);
    const part = completeExit(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice, portfolios: [w.pCarol] });
    const c1 = await simulateRaw([part], [w.alice]);
    check("S1.incomplete-sweep-refused", c1 === BERR.sweepIncomplete, `CompleteExit with the bankrupt short's portfolio left out (simulated): ${c1 === null ? "WOULD LAND" : "refused " + c1} (want ${BERR.sweepIncomplete})`);
    const fake = completeExit(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice, portfolios: [...sw.portfolios, w.tok.alice] });
    const c2 = await simulateRaw([fake], [w.alice]);
    check("S2.non-portfolio-in-sweep-refused", c2 === BERR.badPortfolio, `CompleteExit with a token account in the sweep (simulated): ${c2 === null ? "WOULD LAND" : "refused " + c2} (want ${BERR.badPortfolio})`);
    // S2b: a forged copy of the bankrupt portfolio (same bytes, entryK = kShort so no loss, owned by another program) substituted for it
    const dB = Buffer.from(await acct(w.pDave)); const mk = parseMarket(await acct(w.L.mkt));
    for (let i = 0; i < 8; i++) { const o = 144 + i * 104; if (dB[o] !== 0 && dB[o + 1] !== 0 && dB.readBigUInt64LE(o + 8) === mk.marketId) dB.writeBigUInt64LE(dB[o + 1] === 1 ? mk.kLong : mk.kShort, o + 56); }
    const forged = Keypair.generate().publicKey;
    const rs = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
      params: [forged.toBase58(), { lamports: 10_000_000, data: dB.toString("hex"), owner: MOCK_PYTH.toBase58(), executable: false }] }) });
    const rj: any = await rs.json(); if (rj.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(rj.error)}`);
    const subst = completeExit(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice, portfolios: [w.pCarol, forged] });
    const c2b = await simulateRaw([subst], [w.alice]); const paid9 = 0n;
    check("S2b.forged-portfolio-substituted-refused", c2b === BERR.badPortfolio, `CompleteExit with a forged no-loss copy of the bankrupt portfolio (owner ${MOCK_PYTH.toBase58().slice(0, 6)}…) instead of the real one: ${c2b === null ? `WOULD LAND (simulated)${paid9 ? "" : ""}` : "refused " + c2b} (want ${BERR.badPortfolio})`);
    const s0 = await w.snap(); const t0 = await tokBal(w.tok.alice);
    const c4 = await attempt([completeExit(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice })], [w.alice]);
    const paid = (await tokBal(w.tok.alice)) - t0;
    const sLoss = sw.pending > s0.cfg.jv ? sw.pending - s0.cfg.jv : 0n, fair = valOf(ra.shares / 2n, s0.cfg) - (sLoss * (ra.shares / 2n)) / s0.cfg.seniorShares;
    check("S4.complete-sweep-exit-lands-at-net", c4 === null && absd(paid, fair) <= 2_000n, `full sweep (${sw.portfolios.length} portfolios, ${sw.activeLegs} legs): CompleteExit ${c4 === null ? "landed" : "refused " + c4}, paid ${U(paid)} vs net ${U(fair)}`);
  });

  // T (v3 stale crank + liveness): maxStaleness 30 < exitDelay 40, nobody cranks during the delay.
  await guard("block8", async () => { const w = await world("T", lcfg, { maxStaleness: 30n });
    const ra = recOf(await acct(w.recA.kp.publicKey));
    await send([reqIx(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, shares: ra.shares })], [w.alice]);
    await waitSlot(recOf(await acct(w.recA.kp.publicKey)).unlock);
    const m = await w.snap();
    const c1 = await attempt([completeExit(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice })], [w.alice]);
    check("T1.stale-oracle-complete-refused", c1 === BERR.staleOracle, `oracle age ${(await slotNow()) - m.mkt.lastOracleSlot} > maxStaleness 30: CompleteExit ${c1 === null ? "LANDED" : "refused " + c1} (want ${BERR.staleOracle})`);
    if (c1 === null) check("T2.after-winddown-exit-lands", true, "n/a (already exited)");
    else { const cw = await attempt([startWindDown(P, { market: w.L.mkt })], []);
      const t0 = await tokBal(w.tok.alice);
      const c2 = await attempt([completeExit(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice })], [w.alice]);
      const paid = (await tokBal(w.tok.alice)) - t0;
      check("T2.after-winddown-exit-lands", cw === null && c2 === null && paid > 0n, `permissionless StartWindDown ${cw === null ? "landed" : "refused " + cw}; CompleteExit ${c2 === null ? "landed" : "refused " + c2}, paid ${U(paid)}`); }
  });

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nBTRANCHE FINDINGS-2 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-2 E2E: fatal`); process.exit(1); });
