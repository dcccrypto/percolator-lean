/**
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
  liveNavOf, initPins, verifyTranche, readTranche, withSweep, type TrEnv,
} from "../client/btranche.js";
import { trancheVerifyAccounts } from "../client/btranche.js";

const ABI = Number(process.env.BT_ABI ?? "2");
const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!), BT = new PublicKey(process.env.BTRANCHE_ID!);
const FAKE_LP = new PublicKey(process.env.FAKELAUNCHER_ID!), FAKE_IM = new PublicKey(process.env.FAKEIM_ID!);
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
/** v3: tranche sweep ops get the market's current sweep appended (older ELFs ignore trailing accounts) */
const send = async (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...(await withSweep(conn, BT, ixs))), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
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
async function launch(lp: PublicKey, im: PublicKey, lcfg: PublicKey, creator: Keypair) {
  await writeFeed(PRICE0);
  const rec = await newProgAcct(lp, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
  const [split, bump] = deriveSplitPda(lp, rec.kp.publicKey);
  const [pool, bufBump] = deriveInsPool(im, mkt.kp.publicKey, 0n, 0n, 1);
  const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
  await send([rec.ix, mkt.ix, launchMarket(lp, { cfg: lcfg, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
    oracleAuth, splitPda: split, bump, bufBump, params: { ...LPARAMS, bufferAuth: pool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
  await send([insInitPool(im, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 })], []);
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
    adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: src.publicKey, feedType: FEED_TYPE, maxFeedAge: 9000n, maxConfBps: 500n, fundingBpsPerStep: 0n, feedId: FEED_ID }),
    activate(lp, { cfg: lcfg, record: rec.kp.publicKey, market: mkt.kp.publicKey, adapterCfg: adp.publicKey, bufPool: pool })], [adp]);
  return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, pool, adp: adp.publicKey };
}

/** one market + tranche + actors; junior 40 (credit 39.999), alice senior 100, optionally bob senior 60 */
async function world(tag: string, lcfg: PublicKey, o: { bob?: boolean } = {}) {
  const creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), carol = Keypair.generate(), dave = Keypair.generate(), erin = Keypair.generate(), zed = Keypair.generate();
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })], []);
  const L = await launch(LP, IM, lcfg, creator);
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
  return { tag, L, env, creator, alice, bob, erin, zed, tok, recA, recB, imRec, snap, openShort, pushPrice, liquidateDave };
}

async function main() {
  console.log(`btranche FINDINGS e2e (ABI ${ABI}): RPC ${RPC} core ${P.toBase58()} IM ${IM.toBase58()} launcher ${LP.toBase58()} tranche ${BT.toBase58()} fake launcher ${FAKE_LP.toBase58()} fake IM ${FAKE_IM.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  if (ABI === 2) await send([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);
  const lcfg = await launcherCfg(LP, IM);

  // ================================================================ F1: Init floors
  { const creator = Keypair.generate(); await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })], []);
    const L = await launch(LP, IM, lcfg, creator);
    for (const [id, pp, why] of [
      ["F1.init-refuses-minbps-0", { ...PARAMS, juniorMinBps: 0n }, "juniorMinBps 0 (no cushion)"],
      ["F1.init-refuses-junior-delay-0", { ...PARAMS, juniorDelay: 0n }, "juniorDelay 0"],
      ["F1.init-refuses-junior-faster-than-seniors", { ...PARAMS, juniorDelay: 39n }, "juniorDelay 39 < exitDelay 40"],
    ] as const) {
      const cfg = await newProgAcct(BT, CFG_SIZE); const [pda] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(pda); const imr = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
      const code = await attempt([cfg.ix, imr.ix, await initIx({ prog: BT, cfg: cfg.kp.publicKey, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec,
        juniorOwner: creator.publicKey, staging: st, imReceipt: imr.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: pp })], [cfg.kp, imr.kp, creator]);
      check(id, code === BERR.badParams, `${why}: ${code === null ? "InitTranche LANDED" : `refused ${code}`} (want ${BERR.badParams})`);
    } }

  // ================================================================ F1: held matured junior ticket vs visible bad debt (Risk veto)
  { const w = await world("F1", lcfg); const s0 = await w.snap();
    const ask = s0.cfg.jv - ((s0.cfg.sv * PARAMS.juniorMinBps) / 10_000n + 1n);   // everything above the 20% cushion
    await send([jreqIx(w.env, { owner: w.creator.publicKey, amount: ask })], [w.creator]);
    const unlock = cfgOf(await acct(w.env.cfg)).jUnlock;
    await waitSlot(unlock + PARAMS.exitWindow + 2n);   // matured and held past any completion window
    await w.openShort(); const vis = await w.pushPrice(113_000_000n); const pre = await w.snap();
    const tok0 = await tokBal(w.tok.creator);
    const code = await attempt([juniorComplete(w.env, { owner: w.creator.publicKey, destToken: w.tok.creator })], [w.creator]);
    const paid = (await tokBal(w.tok.creator)) - tok0;
    check("F1.held-junior-ticket-cannot-fire", paid === 0n,
      `ticket for ${U(ask)} matured at slot ${unlock}, held; bad debt visible since slot ${vis} (mark 113, buffer still ${U(pre.mkt.buffer)}); JuniorComplete ${code === null ? "LANDED" : `refused ${code}`}: creator took ${U(paid)} ahead of the loss`);
    // the creator may only re-request: the new ticket needs the full juniorDelay, the loss lands first
    if (ABI === 2) { const c2 = await attempt([jreqIx(w.env, { owner: w.creator.publicKey, amount: 1_000_000n })], [w.creator]);
      const j = cfgOf(await acct(w.env.cfg));
      // v3: the pending loss already claims the junior, so the re-request is refused (1076/1069); if it lands it waits the full delay
      check("F1.re-request-waits-full-delay", c2 === BERR.insufficient || c2 === BERR.ratioBreached || (c2 === null && j.jUnlock >= (await slotNow()) + PARAMS.juniorDelay - 3n), `re-request at the visible loss: ${c2 === null ? `landed, unlock ${j.jUnlock} (>= now + ${PARAMS.juniorDelay})` : `refused ${c2} (the pending loss claims the junior, v3)`}`); }
    const r = await w.liquidateDave();
    const seniorLoss = s0.cfg.sv - r.post.cfg.sv;
    check("F1.seniors-untouched-by-bad-debt-below-junior", r.debit > 0n && r.debit < s0.cfg.jv && seniorLoss === 0n,
      `Core charged ${U(r.debit)} (< junior ${U(s0.cfg.jv)} at the start); senior value ${U(s0.cfg.sv)} -> ${U(r.post.cfg.sv)} (loss ${U(seniorLoss)}); junior ${U(r.post.cfg.jv)}`);
    // F7 (Risk R3): an equal recovery restores the junior, the seniors get none of it
    if (seniorLoss === 0n) {
      const before = await w.snap(); const lost = s0.cfg.jv - before.cfg.jv - paid;
      await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: r.debit })], [w.zed]); await send([sync(w.env)], []);
      const after = await w.snap();
      check("F7.round-trip-restores-junior", after.cfg.sv === before.cfg.sv && absd(after.cfg.jv, s0.cfg.jv) <= 3n,
        `loss ${U(lost)} within the junior, then an equal recovery ${U(r.debit)}: junior ${U(before.cfg.jv)} -> ${U(after.cfg.jv)} (start ${U(s0.cfg.jv)}), senior ${U(before.cfg.sv)} -> ${U(after.cfg.sv)}`);
    } else check("F7.round-trip-restores-junior", false, "not reached: seniors already lost in F1");
  }

  // ================================================================ F2: held matured senior ticket vs visible bad debt (Attacker veto)
  let F2: Awaited<ReturnType<typeof world>> | null = null;
  { const w = await world("F2", lcfg, { bob: true }); F2 = w; const s0 = await w.snap();
    const rb = recOf(await acct(w.recB.kp.publicKey)), ra = recOf(await acct(w.recA.kp.publicKey));
    await send([reqIx(w.env, { receipt: w.recB.kp.publicKey, owner: w.bob.publicKey, shares: rb.shares })], [w.bob]);   // bob opens his ticket when he stakes
    const unlock = recOf(await acct(w.recB.kp.publicKey)).unlock;
    await waitSlot(unlock + PARAMS.exitWindow + 2n);
    await w.openShort(); const vis = await w.pushPrice(118_000_000n);   // shortfall ~79 > junior 40: seniors take ~39
    const t0 = await tokBal(w.tok.bob);
    const code = await attempt([completeExit(w.env, { receipt: w.recB.kp.publicKey, owner: w.bob.publicKey, destToken: w.tok.bob })], [w.bob]);
    const paid = (await tokBal(w.tok.bob)) - t0;
    check("F2.held-senior-ticket-cannot-fire", paid === 0n, `bob's ticket matured at slot ${unlock}, held; bad debt visible since slot ${vis}; CompleteExit ${code === null ? "LANDED" : `refused ${code}`}: bob took ${U(paid)} ahead of the loss`);
    const r = await w.liquidateDave(); const seniorLoss = s0.cfg.sv - r.post.cfg.sv;
    const aliceVal0 = (ra.shares * s0.cfg.sv) / s0.cfg.seniorShares;
    const ra2 = recOf(await acct(w.recA.kp.publicKey));
    const aliceVal1 = (ra2.shares * r.post.cfg.sv) / r.post.cfg.seniorShares;
    const fairAliceLoss = (r.debit - s0.cfg.jv) * ra.shares / s0.cfg.seniorShares;   // her pro-rata share of the senior loss had nobody left
    check("F2.senior-loss-shared-pro-rata", r.debit > s0.cfg.jv && absd(aliceVal0 - aliceVal1, fairAliceLoss) <= 1_000n,
      `bad debt ${U(r.debit)} > junior ${U(s0.cfg.jv)}: senior loss ${U(seniorLoss)}; alice ${U(aliceVal0)} -> ${U(aliceVal1)} (lost ${U(aliceVal0 - aliceVal1)}, pro-rata share ${U(fairAliceLoss)})`);
  }

  // ================================================================ F3: newcomer during an open senior deficit (Attacker part 1); F2b: capped exit
  { const w = F2!; const s1 = await w.snap();
    check("F3.setup-deficit-open", s1.cfg.claim > s1.cfg.sv && s1.cfg.jv === 0n, `after F2: senior claim ${U(s1.cfg.claim)} > sv ${U(s1.cfg.sv)} (deficit ${U(s1.cfg.claim - s1.cfg.sv)}), junior wiped`);
    await send([depositJunior(w.env, { owner: w.creator.publicKey, sourceToken: w.tok.creator, amount: 60_000_000n })], [w.creator]);   // cushion back, so only the deficit rule can refuse
    const recE = await newProgAcct(BT, REC_SIZE); const pre = await w.snap();
    const code = await attempt([recE.ix, depositSenior(w.env, { minShares: 0n, minJunior: 0n, receipt: recE.kp.publicKey, freshReceipt: true, owner: w.erin.publicKey, sourceToken: w.tok.erin, amount: 80_000_000n })], [recE.kp, w.erin]);
    // the restoration arrives: a donation as large as the deficit
    const deficit = pre.cfg.claim - pre.cfg.sv;
    await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: deficit + 1_000_000n })], [w.zed]); await send([sync(w.env)], []);
    const post = await w.snap();
    let erinGain = 0n;
    if (code === null) { const re = recOf(await acct(recE.kp.publicKey)); erinGain = (re.shares * post.cfg.sv) / post.cfg.seniorShares - 79_999_000n; }
    check("F3.newcomer-cannot-capture-restoration", code !== null && erinGain <= 0n,
      `erin deposits 80.0 while the deficit ${U(deficit)} is open: ${code === null ? "LANDED" : `refused ${code}`} (want ${BERR.deficitOpen}); erin's gain from the restoration ${U(erinGain)}`);
    // F2b: alice requests, a gain arrives while pending, she completes: she is paid at most the value at request
    await send([sync(w.env)], []);
    const ra = recOf(await acct(w.recA.kp.publicKey)); const c0 = cfgOf(await acct(w.env.cfg));
    const valAtReq = (ra.shares * c0.sv) / c0.seniorShares;
    await send([reqIx(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, shares: ra.shares })], [w.alice]);
    const unlock = recOf(await acct(w.recA.kp.publicKey)).unlock;
    await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: 20_000_000n })], [w.zed]);
    await waitSlot(unlock);
    const t0 = await tokBal(w.tok.alice);
    const c2 = await attempt([completeExit(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice })], [w.alice]);
    const paid = (await tokBal(w.tok.alice)) - t0;
    check("F2b.exit-capped-at-value-at-request", c2 === null && paid > 0n && paid <= valAtReq,
      `alice's ticket value at request ${U(valAtReq)}; a 20.0 gain arrived while pending; CompleteExit ${c2 === null ? "landed" : `refused ${c2}`}, paid ${U(paid)} (gain kept by the stayers: ${paid <= valAtReq ? "yes" : "NO"})`);
  }

  // ================================================================ F4: a real-program cfg over a fake IM + fake launcher
  { const creator = Keypair.generate(), alice = Keypair.generate();
    await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })], []);
    const fcfg = await launcherCfg(FAKE_LP, FAKE_IM);
    const L = await launch(FAKE_LP, FAKE_IM, fcfg, creator);
    const cfg = await newProgAcct(BT, CFG_SIZE); const [pda] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(pda); const imr = await newProgAcct(FAKE_IM, MODULE_INS_RECEIPT_SIZE);
    const code = await attempt([cfg.ix, imr.ix, await initIx({ prog: BT, cfg: cfg.kp.publicKey, percProg: P, imProg: FAKE_IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: FAKE_LP, record: L.rec,
      juniorOwner: creator.publicKey, staging: st, imReceipt: imr.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS })], [cfg.kp, imr.kp, creator]);
    let detail = "";
    if (code === null) {   // show where a senior's money would go
      const env: TrEnv = { prog: BT, cfg: cfg.kp.publicKey, staging: st, imReceipt: imr.kp.publicKey, pool: L.pool, dex: DEX, market: L.mkt, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: FAKE_IM, percProg: P };
      const ct = await tokFor(creator.publicKey), at = await tokFor(alice.publicKey); await mintTo(conn, funder, MINT, ct, funder, 100_000_000n, [], { commitment: "confirmed" }); await mintTo(conn, funder, MINT, at, funder, 100_000_000n, [], { commitment: "confirmed" });
      const c1 = await attempt([depositJunior(env, { owner: creator.publicKey, sourceToken: ct, amount: 40_000_000n, imReceiptSigner: true })], [creator, imr.kp]);
      const ra = await newProgAcct(BT, REC_SIZE);
      const c2 = await attempt([ra.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: ra.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: at, amount: 50_000_000n })], [ra.kp, alice]);
      detail = `; then junior deposit ${c1 === null ? "landed" : c1}, alice's senior deposit through the fake IM ${c2 === null ? "LANDED (her 50.0 went to a program nobody pinned)" : c2}`;
    }
    check("F4.cfg-over-fake-im-and-launcher-refused", code === BERR.progMismatch, `InitTranche with imProg = a 2nd IM deployment, launcherProg = a 2nd launcher deployment (record verified by the fake launcher): ${code === null ? "LANDED" : `refused ${code}`} (want ${BERR.progMismatch})${detail}`);
    if (ABI === 2) { const good = (await verifyTranche(conn, BT, F2!.env.cfg, { percProg: P, imProg: IM, launcherProg: LP })).length === 0;
      const bad = await verifyTranche(conn, BT, F2!.env.cfg, { percProg: P, imProg: FAKE_IM, launcherProg: FAKE_LP });
      check("F4.client-verify", good && bad.length > 0, `client verifyTranche: genuine cfg ok; with the fake ids expected: [${bad.join("; ")}]`); }
  }

  // ================================================================ F5: a direct IM staker runs before the charge (regression; theorem foreign_stakers_never_hurt)
  { const w = await world("F5", lcfg); const s0 = await w.snap();
    const zRec = Keypair.generate();
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: zRec.publicKey, lamports: await rentFor(MODULE_INS_RECEIPT_SIZE), space: MODULE_INS_RECEIPT_SIZE, programId: IM }),
      insDeposit(IM, V, { market: w.L.mkt, receipt: zRec.publicKey, owner: w.zed.publicKey, percolatorProgram: P, poolCooldownSlots: 0n, poolWithdrawDelaySlots: 0n, poolKind: 1, sourceToken: w.tok.zed, amount: 200_000_000n, receiptSigner: true })], [zRec, w.zed]);
    if (ABI === 2) { const rt = await readTranche(conn, w.env.cfg, w.env.prog); check("F5.client-reports-foreign-shares", rt.foreignShares > 0n, `readTranche: foreign (direct IM) shares ${rt.foreignShares} in the pool; never counted as protection`); }
    await w.openShort(); await w.pushPrice(118_000_000n);
    const zr = parseModuleInsReceipt(await acct(zRec.publicKey));
    await send([insWithdraw(IM, V, { market: w.L.mkt, receipt: zRec.publicKey, owner: w.zed.publicKey, percolatorProgram: P, poolCooldownSlots: 0n, poolWithdrawDelaySlots: 0n, poolKind: 1, destToken: w.tok.zed, burnShares: zr.shares })], [w.zed]);
    const pre = await w.snap(); await send([sync(w.env)], []); const pre2 = await w.snap();
    const r = await w.liquidateDave();
    // tranche-only baseline: the tranche (plus IM's 1000 dead shares) bears the whole charge
    const baseV = liveNavOf(parseModuleInsReceipt(await acct(w.imRec.kp.publicKey)).shares, pre.mkt.buffer - r.debit, pre.pool.totalShares);
    check("F5.runner-leaves-tranche-at-baseline", r.post.V >= baseV && r.post.cfg.sv + r.post.cfg.jv === r.post.V && (r.post.cfg.sv < s0.cfg.sv ? r.post.cfg.jv === 0n : true),
      `zed staked 200.0 directly in the same IM pool and ran before Liquidate; Core charged ${U(r.debit)}; tranche NAV ${U(pre2.V)} -> ${U(r.post.V)} == tranche-only baseline ${U(baseV)}; junior first (jv ${U(r.post.cfg.jv)}, sv ${U(r.post.cfg.sv)})`);
  }

  // ================================================================ F7: after every staker left, gains go to the junior, not to the dead shares
  { const w = await world("F7", lcfg); const ra = recOf(await acct(w.recA.kp.publicKey));
    await send([reqIx(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, shares: ra.shares })], [w.alice]);
    await waitSlot(recOf(await acct(w.recA.kp.publicKey)).unlock);
    await send([completeExit(w.env, { receipt: w.recA.kp.publicKey, owner: w.alice.publicKey, destToken: w.tok.alice })], [w.alice]);
    const pre = await w.snap();
    await send([depositBuffer(P, V, { market: w.L.mkt, depositor: w.zed.publicKey, sourceToken: w.tok.zed, amount: 10_000_000n })], [w.zed]); await send([sync(w.env)], []);
    const post = await w.snap();
    check("F7.dead-shares-take-no-gain", pre.cfg.seniorShares === 1_000n && post.cfg.sv === pre.cfg.sv && post.cfg.jv - pre.cfg.jv === post.V - pre.V,
      `only the 1000 dead shares left (sv ${pre.cfg.sv} atoms); donation 10.0 -> NAV +${U(post.V - pre.V)}: junior +${U(post.cfg.jv - pre.cfg.jv)}, dead-share sv +${U(post.cfg.sv - pre.cfg.sv)}`);
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nBTRANCHE FINDINGS E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS E2E (ABI ${ABI}): ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
