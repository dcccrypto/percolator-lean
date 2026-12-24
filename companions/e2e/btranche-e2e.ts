/**
 * BufferTranche e2e (spec risk-v22.md §5.4): the creator's first-loss tranche INSIDE a launched market's buffer, next to Toly's deployed
 * Lean stack (UNMODIFIED Core d8dee78 + UNMODIFIED InsuranceModule) on a local surfpool simnet.
 *
 * Journey: launcher market (creator = junior owner, buffer pool delay 0) -> InitTranche -> creator junior + two senior stakers ->
 * donation yield (senior/junior split) -> bankruptcy 1 smaller than the junior (seniors untouched) -> bankruptcy 2 bigger than the
 * remaining junior (junior wiped, seniors lose pro rata) -> exit tickets (delay, cushion rule) -> refusals.
 * v4 (lane lean-buffertranche-design): the creator junior is a bond; the release rule is written in docs/btranche-design.md section 7.1
 * (JUNIOR-RELEASE) and this header does not restate it. No sweep accounts on any op. Every number is checked
 * against the BigInt mirror of the proven model (client/btranche.ts) AND against Toly's own state (Market.buffer, IM pool/receipt, Dex buckets).
 *
 * Env: SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, BTRANCHE_ID, HOME (funder = $HOME/.config/solana/id.json), OUT_JSON.
 * Exit 1 on any failed assertion.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import {
  deriveDexVault, initPortfolio, depositCollateral, trade, createMarket, deriveOracleAuth, adapterInit, adapterCrank, liquidate, depositBuffer,
  clearDeadLeg, tradeClose,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool, insWithdraw, parseInsPool, parseModuleInsReceipt, checkInsPoolInvariants, MODULE_INS_RECEIPT_SIZE } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseDex, parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { maxAllowedMove } from "../../work/percolator-cli-local/src/lean/oracle-clamp.js";
import {
  MARKET_RECORD_SIZE, deriveSplitPda, launchMarket, parseMarketRecord, LaunchParams,
} from "../client/launcher.js";
import { MOCK_PUSH, pushFeedOf, initLauncherV7, activateV7, V7_MAX_STALENESS, V7_MAX_FEED_AGE, V7_MAX_CONF_BPS } from "./btranche-world.js";
import {
  BT_CFG_SIZE, BT_REC_SIZE, BT_DEAD_SHARES, BERR, deriveTranchePda, initTranche, depositSenior, depositJunior, sync, requestExit, cancelExit,
  completeExit, completeExitUnsafe, juniorWithdraw, juniorWithdrawUnsafe, juniorNotice, GATE, closeReceipt, parseTrCfg, parseTrReceipt, settle, seniorMint, seniorRedeem, claimOut,
  liveNavOf, type TrEnv, type Led, initPins, derivePinsPda, parsePins, seniorExit, juniorExit, hasRealSenior, verifyTranche, readTranche,
  quoteStakerDeposit, stakerDeposit, juniorKept, exitPayout, type PayoutState,
} from "../client/btranche.js";
import { trancheVerifyAccounts } from "../client/btranche.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!), BT = new PublicKey(process.env.BTRANCHE_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg);
const TOKEN_PROGRAM = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const ABI = Number(process.env.BT_ABI ?? 6), V5 = ABI >= 5, V6 = ABI >= 6, V7 = ABI >= 7;   // v7: deposit price guard (1090), cfg version 7; v6: release rule in docs/btranche-design.md section 7.1; minJunior mandatory
// v5: strict exitMode gone; JuniorNotice added (design section 7.1)
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
/** v4: fixed account lists (no sweep) */
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errCode = (e: any) => { const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`; const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg); return { code: m ? parseInt(m[1], 16) : null, msg }; };
/** expect a refusal with custom error `code` (top-level or CPI'd program); null = any refusal. */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number | null, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected ${code ?? "a refusal"}`); }
  catch (e: any) { const { code: got, msg } = errCode(e); check(id, code === null ? true : got === code, `${why}: refused with ${got ?? "non-custom error: " + msg.slice(0, 140)} (want ${code ?? "any"})`); }
}
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum} (B=${d.totalBuffer})`);
}
const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
async function waitSlot(target: bigint) { while ((await slotNow()) < target) await sleep(200); }
const U = (n: bigint) => (Number(n) / 1e6).toFixed(6);
const tokFor = (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });

// ---------------------------------------------------------------- mock Pyth feed: the test controls the market price (localSetFeed = surfnet_setAccount)
// launcher v7: the Pyth leg is the push-oracle PDA [shard 0, feed id] (registered in the launcher's FeedRegistry); canonical feed age is 60 s, so every write carries the current publish time
const [PFEED, PBUMP] = pushFeedOf(FEED_ID);
const src = { publicKey: PFEED };
async function writeFeed(priceE6: bigint) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, src.publicKey, mockPythBytes({ authority: PFEED, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}

async function main() {
  console.log(`btranche e2e: RPC ${RPC} core ${P.toBase58()} IM ${IM.toBase58()} launcher ${LP.toBase58()} tranche ${BT.toBase58()}`);
  // ---------------- C0: Core + IM ELFs on chain == Toly's certified bytes (this lane changes no Core / IM code)
  for (const [nm, prog, want] of [["core", P, LEAN_CODE.percolator], ["im", IM, LEAN_CODE.insurance_module]] as const) {
    const pa = await acct(prog); const pdd = await acct(new PublicKey(pa.subarray(4, 36)));
    const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check(`C0.${nm}-hash`, sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain ${nm} sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (abi.ts LEAN_CODE, rev d8dee78)`);
  }
  await conservation("C1.conservation-start");

  // ---------------- actors
  const creator = Keypair.generate(), protocolOwner = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), dave = Keypair.generate();
  const carol = Keypair.generate(), erin = Keypair.generate(), frank = Keypair.generate(), donor = Keypair.generate(), stranger = Keypair.generate(), liqr = Keypair.generate();
  await sendAndConfirmTransaction(conn, new Transaction().add(...[stranger, creator, alice].map((k) => SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 50_000_000 }))), [funder], { commitment: "confirmed" });

  // ---------------- M: a launcher market whose buffer pool is Toly's IM pool with cooldown 0 and delay 0 (the tranche carries the delay)
  const tb = await acct(TOLY_BTC_ADP); const FEED_TYPE = tb[5];
  await writeFeed(100_000_000n);
  const lcfg = await initLauncherV7({ send, newProgAcct, lp: LP, P, DEX, IM, OA, PVP, funder: funder.publicKey, protocolOwner, feedOwner: MOCK_PYTH, pfeed: PFEED, pbump: PBUMP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 0n, minTradeFeeBps: 5n, bufCooldown: 0n, bufDelay: 0n });
  const PRICE0 = 100_000_000n;
  const lp: LaunchParams = { initPrice: PRICE0, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: V7_MAX_STALENESS, minMm: 1000n };
  const launch = async (o: { activateIt: boolean }) => {
    const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, 0n, 0n, 1);
    const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: lcfg.cfg, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda: split, bump, bufBump, params: { ...lp, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
    await send([insInitPool(IM, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 })], []);
    if (o.activateIt) {
      await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
        adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: src.publicKey, feedType: FEED_TYPE, maxFeedAge: V7_MAX_FEED_AGE, maxConfBps: V7_MAX_CONF_BPS, fundingBpsPerStep: 0n, feedId: FEED_ID }),
        activateV7(LP, { cfg: lcfg.cfg, registry: lcfg.registry, record: rec.kp.publicKey, market: mkt.kp.publicKey, adapterCfg: adp.publicKey, bufPool, pfeed: PFEED })], [adp]);
    }
    return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, pool: bufPool, adp: adp.publicKey };
  };
  const L = await launch({ activateIt: true });
  const L2 = await launch({ activateIt: false });   // a launched market that was never activated (record.verified == 0)
  const MKT = L.mkt, POOL = L.pool;
  const rA = parseMarketRecord(await acct(L.rec)), pl0 = parseInsPool(await acct(POOL)), m0 = parseMarket(await acct(MKT));
  check("M0.launched", rA.verified === 1 && rA.creator.equals(creator.publicKey) && m0.bufferAuth!.equals(POOL) && pl0.poolKind === 1 && pl0.cooldownSlots === 0n && pl0.withdrawDelaySlots === 0n && pl0.marketId === m0.marketId,
    `market ${MKT.toBase58().slice(0, 8)}… id ${m0.marketId}: record verified ${rA.verified} creator ${creator.publicKey.toBase58().slice(0, 8)}…, bufferAuth = IM kind-1 pool ${POOL.toBase58().slice(0, 8)}… cooldown 0 delay 0`);

  // ---------------- P: the program-id pins (v2, council r1 #4): once per cluster, by the tranche program's upgrade authority (the deployer = funder)
  const [PINS] = derivePinsPda(BT);
  await expectFail("P0.pins-not-upgrade-authority", [initPins(BT, { authority: stranger.publicKey, percProg: P, imProg: IM, launcherProg: LP })], [stranger], BERR.notUpgradeAuth, "a stranger tries to pin the program ids");
  await expectFail("P0.pins-not-a-program", [initPins(BT, { authority: funder.publicKey, percProg: P, imProg: stranger.publicKey, launcherProg: LP })], [], BERR.progMismatch, "IM slot = a wallet, not an executable program");
  await send([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);
  { const pn = parsePins(await acct(PINS));
    check("P1.pins", pn.percProg.equals(P) && pn.imProg.equals(IM) && pn.launcherProg.equals(LP), `pins PDA ${PINS.toBase58().slice(0, 8)}…: Core ${P.toBase58().slice(0, 8)}…, IM ${IM.toBase58().slice(0, 8)}…, launcher ${LP.toBase58().slice(0, 8)}… (upgrade authority signed)`); }
  await expectFail("P2.pins-once", [initPins(BT, { authority: funder.publicKey, percProg: P, imProg: OA, launcherProg: LP })], [], null, "a second InitPins (re-pin to another IM)");

  // ---------------- token accounts
  const trCfg = await newProgAcct(BT, BT_CFG_SIZE);
  const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey);
  const staging = await tokFor(PDA), stagingBad = await tokFor(alice.publicKey);
  const creatorTok = await tokFor(creator.publicKey), aliceTok = await tokFor(alice.publicKey), bobTok = await tokFor(bob.publicKey), strangerTok = await tokFor(stranger.publicKey);
  const daveTok = await tokFor(dave.publicKey), carolTok = await tokFor(carol.publicKey), donorTok = await tokFor(donor.publicKey), liqTok = await tokFor(liqr.publicKey);
  const erinTok = await tokFor(erin.publicKey), frankTok = await tokFor(frank.publicKey);
  for (const t of [creatorTok, aliceTok, bobTok, strangerTok, daveTok, carolTok, donorTok, erinTok, frankTok]) await mintTo(conn, funder, MINT, t, funder, 2_000_000_000n, [], { commitment: "confirmed" });

  // ---------------- B0: InitTranche refusals
  const PARAMS = { seniorGainBps: 8000n, juniorMinBps: 2000n, exitDelay: 40n, exitMode: 0n, minDeposit: 1_000_000n, exitWindow: 10n };
  const imRecNew = () => newProgAcct(IM, MODULE_INS_RECEIPT_SIZE);
  const initWith = async (o: { cfg?: { kp: Keypair; ix: TransactionInstruction }; pool?: PublicKey; market?: PublicKey; record?: PublicKey; juniorOwner?: Keypair; stagingTok?: PublicKey; params?: typeof PARAMS; imRec?: { kp: Keypair; ix: TransactionInstruction } | null; imProg?: PublicKey; launcherProg?: PublicKey }) => {
    const cfg = o.cfg ?? await newProgAcct(BT, BT_CFG_SIZE); const imr = o.imRec === undefined ? await imRecNew() : o.imRec;
    const market = o.market ?? MKT;
    const [pda] = deriveTranchePda(BT, cfg.kp.publicKey);
    const jo = o.juniorOwner ?? creator;
    const ver = await trancheVerifyAccounts(conn, o.record ?? L.rec);   // v6 r8: InitTranche 15-18 (launcher verifiedNow)
    const ix = initTranche({ verify: ver, prog: BT, cfg: cfg.kp.publicKey, percProg: P, imProg: o.imProg ?? IM, pool: o.pool ?? POOL, market, dex: DEX, mint: MINT, launcherProg: o.launcherProg ?? LP, record: o.record ?? L.rec,
      juniorOwner: jo.publicKey, staging: o.stagingTok ?? staging, imReceipt: imr ? imr.kp.publicKey : stranger.publicKey, tokenProgram: TOKEN_PROGRAM, params: o.params ?? PARAMS });
    return { cfg, imr, pda, jo, ixs: [cfg.ix, ...(imr ? [imr.ix] : []), ix], signers: [cfg.kp, ...(imr ? [imr.kp] : []), jo] };
  };
  { const t = await initWith({}); // the PDA of THIS cfg must own `staging`: use a fresh cfg whose PDA differs from the staging owner
    await expectFail("B0.staging-not-tranche-owned", t.ixs, t.signers, BERR.badStaging, "staging token account owned by another PDA (staging was made for a different cfg)"); }
  { const cfg = await newProgAcct(BT, BT_CFG_SIZE); const [p2] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(p2); const t = await initWith({ cfg, stagingTok: st, juniorOwner: stranger });
    await expectFail("B0.junior-is-not-the-creator", t.ixs, t.signers, BERR.notJuniorOwner, "a stranger names itself junior owner: the launcher record's creator is someone else"); }
  { const cfg = await newProgAcct(BT, BT_CFG_SIZE); const [p2] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(p2);
    const t = await initWith({ cfg, stagingTok: st, market: L2.mkt, pool: L2.pool, record: L2.rec });
    await expectFail("B0.record-not-verified", t.ixs, t.signers, BERR.badRecord, "launcher record of a never-activated market (verified 0)"); }
  { const cfg = await newProgAcct(BT, BT_CFG_SIZE); const [p2] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(p2);
    const t = await initWith({ cfg, stagingTok: st, record: L2.rec });
    await expectFail("B0.record-of-another-market", t.ixs, t.signers, BERR.badRecord, "the record of another (unactivated) launched market"); }
  { // a pool with withdraw delay 300 (the v1 limit: IM's single receipt cannot queue many users)
    const mk2 = await newProgAcct(P, MARKET_SIZE); const [pool300] = deriveInsPool(IM, mk2.kp.publicKey, 0n, 300n, 1);
    await send([mk2.ix, createMarket(P, { dex: DEX, market: mk2.kp.publicKey, mint: MINT, oracleAuth: funder.publicKey, params: { initPrice: PRICE0, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 0n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, bufferAuth: pool300 } }),
      insInitPool(IM, { payer: funder.publicKey, market: mk2.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 300n, poolKind: 1 })], [mk2.kp]);
    const cfg = await newProgAcct(BT, BT_CFG_SIZE); const [p2] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(p2);
    const t = await initWith({ cfg, stagingTok: st, market: mk2.kp.publicKey, pool: pool300 });
    await expectFail("B0.pool-with-delay", t.ixs, t.signers, BERR.badPool, "IM pool with withdraw delay 300 (v1 needs delay 0 and cooldown 0)"); }
  { const cfg = await newProgAcct(BT, BT_CFG_SIZE); const [p2] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(p2);
    const t = await initWith({ cfg, stagingTok: st, params: { ...PARAMS, seniorGainBps: 10_001n } });
    await expectFail("B0.gain-bps-over-100pct", t.ixs, t.signers, BERR.badParams, "seniorGainBps 10001"); }
  { const cfg = await newProgAcct(BT, BT_CFG_SIZE); const [p2] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(p2);
    const wrong = await newProgAcct(BT, MODULE_INS_RECEIPT_SIZE);
    const t = await initWith({ cfg, stagingTok: st, imRec: wrong });
    await expectFail("B0.im-receipt-not-im-owned", t.ixs, t.signers, BERR.badImReceipt, "the receipt slot is a fresh 136 B account owned by the tranche program, not by Toly's InsuranceModule"); }
  // v2 floors (council r1 #1): no 0 cushion, no 0 delay, a window <= delay/4; v4: exitMode only 0 (live) or 1 (strict)
  for (const [id, pp, why] of [
    ["B0.floor-minbps-0", { ...PARAMS, juniorMinBps: 0n }, "juniorMinBps 0 (no cushion)"],
    ["B0.floor-minbps-999", { ...PARAMS, juniorMinBps: 999n }, "juniorMinBps 999 < floor 1000"],
    ["B0.exit-mode-2", { ...PARAMS, exitMode: 2n }, "exitMode 2 (only 0 live / 1 strict)"],
    ...(V5 ? [["B0.exit-mode-1-gone", { ...PARAMS, exitMode: 1n }, "v5: strict exitMode 1 is refused (council r4 veto: a dust leg could block every staker exit)"]] : []),
    ["B0.floor-exit-delay-19", { ...PARAMS, exitDelay: 19n, exitWindow: 4n }, "exitDelay 19 < floor 20"],
    ["B0.floor-window-0", { ...PARAMS, exitWindow: 0n }, "exitWindow 0"],
    ["B0.floor-window-wide", { ...PARAMS, exitWindow: 11n }, "exitWindow 11 > exitDelay 40 / 4"],
  ] as const) {
    const cfg = await newProgAcct(BT, BT_CFG_SIZE); const [p2] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(p2);
    const t = await initWith({ cfg, stagingTok: st, params: pp as typeof PARAMS });
    await expectFail(id, t.ixs, t.signers, BERR.badParams, why);
  }
  // v2 pins (council r1 #4): a cfg of this program can only name the pinned Core / IM / launcher
  { const cfg = await newProgAcct(BT, BT_CFG_SIZE); const [p2] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(p2);
    const t = await initWith({ cfg, stagingTok: st, imProg: OA });
    await expectFail("B0.unpinned-im", t.ixs, t.signers, BERR.progMismatch, "imProg = another program (Toly's oracle adapter) instead of the pinned IM"); }
  { const cfg = await newProgAcct(BT, BT_CFG_SIZE); const [p2] = deriveTranchePda(BT, cfg.kp.publicKey); const st = await tokFor(p2);
    const t = await initWith({ cfg, stagingTok: st, launcherProg: PVP });
    await expectFail("B0.unpinned-launcher", t.ixs, t.signers, BERR.progMismatch, "launcherProg = another program (Toly's vault) instead of the pinned launcher"); }

  // ---------------- B1: InitTranche OK
  const imRec = await imRecNew();
  const I = await initWith({ cfg: trCfg, imRec });
  await send(I.ixs, I.signers);
  const env: TrEnv = { prog: BT, cfg: trCfg.kp.publicKey, staging, imReceipt: imRec.kp.publicKey, pool: POOL, dex: DEX, market: MKT, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: IM, percProg: P };
  let c = parseTrCfg(await acct(env.cfg));
  check("B1.init", c.market.equals(MKT) && c.pool.equals(POOL) && c.juniorOwner.equals(creator.publicKey) && c.record.equals(L.rec) && c.launcherProg.equals(LP) && c.staging.equals(staging) && c.imReceipt.equals(imRec.kp.publicKey)
    && c.seniorGainBps === 8000n && c.juniorMinBps === 2000n && c.exitDelay === 40n && c.exitMode === 0n && c.exitWindow === 10n && c.version === (V7 ? 7 : V6 ? 6 : V5 ? 5 : 4) && c.sv === 0n && c.jv === 0n && c.claim === 0n && c.jclaim === 0n && c.seniorShares === 0n,
    `tranche ${env.cfg.toBase58().slice(0, 8)}… v${c.version} pinned: market, IM pool, creator ${c.juniorOwner.toBase58().slice(0, 8)}… (= launcher record creator), staging, IM receipt; gain 80%, cushion 20%, exit delay 40, exitMode 0 (live), window 10; ledger empty`);
  { const probs = await verifyTranche(conn, BT, env.cfg, { percProg: P, imProg: IM, launcherProg: LP }), bad = await verifyTranche(conn, BT, env.cfg, { percProg: P, imProg: OA, launcherProg: LP });
    check("B1.client-verify", probs.length === 0 && bad.length > 0, `client verifyTranche: genuine -> [${probs.join("; ")}]; against a wrong expected IM -> [${bad.join("; ")}]`); }
  await expectFail("B1.reinit-refused", [initTranche({ verify: await trancheVerifyAccounts(conn, L.rec), prog: BT, cfg: env.cfg, percProg: P, imProg: IM, pool: POOL, market: MKT, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec, juniorOwner: creator.publicKey, staging, imReceipt: imRec.kp.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS })], [trCfg.kp, imRec.kp, creator], null, "second InitTranche on the same cfg");

  // ---------------- helpers: snapshots and the model
  const snap = async () => {
    const cfg = parseTrCfg(await acct(env.cfg)); const pool = parseInsPool(await acct(POOL)); const mkt = parseMarket(await acct(MKT));
    const ri = await acct(imRec.kp.publicKey); const rec = ri.readUInt32LE(0) !== 0 ? parseModuleInsReceipt(ri) : null;
    const Vn = rec ? liveNavOf(rec.shares, mkt.buffer, pool.totalShares) : 0n;
    return { cfg, pool, mkt, rec, V: Vn, led: { sv: cfg.sv, claim: cfg.claim, jv: cfg.jv, jclaim: cfg.jclaim } as Led, stagingBal: await tokBal(staging) };
  };
  const hasSenior = (cfg: { seniorShares: bigint }) => cfg.seniorShares !== 0n;
  const ledEq = (a: Led, b: Led) => a.sv === b.sv && a.claim === b.claim && a.jv === b.jv && a.jclaim === b.jclaim;
  const showL = (l: Led) => `sv ${U(l.sv)} claim ${U(l.claim)} jv ${U(l.jv)} jclaim ${U(l.jclaim)}`;
  const invariants = async (id: string) => {
    const s = await snap();
    const inv = s.rec ? checkInsPoolInvariants(s.pool, [s.rec]) : { ok: true, problems: [] as string[] };
    check(`${id}.books==chain`, s.cfg.sv + s.cfg.jv === s.V && s.cfg.sv <= s.cfg.claim && s.cfg.jv <= s.cfg.jclaim && s.stagingBal === 0n && inv.ok,
      `sv ${U(s.cfg.sv)} + jv ${U(s.cfg.jv)} == live NAV ${U(s.V)} (= tranche IM shares x buffer / pool shares); sv <= claim ${U(s.cfg.claim)}; staging balance ${s.stagingBal}; IM pool invariants ${inv.ok ? "ok" : inv.problems.join(";")}`);
    await conservation(`${id}.conservation`);
    return s;
  };
  const swapKey = (ix: TransactionInstruction, idx: number, key: PublicKey) => { const k = ix.keys.map((m) => ({ ...m })); k[idx] = { ...k[idx], pubkey: key }; return new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: k }); };

  // ---------------- J: the creator's junior (first IM deposit: the IM receipt signs once)
  const JUN = 40_000_000n;
  await expectFail("J0.stranger-cannot-deposit-junior", [depositJunior(env, { owner: stranger.publicKey, sourceToken: strangerTok, amount: JUN, imReceiptSigner: true })], [stranger, imRec.kp], BERR.notJuniorOwner, "junior deposit signed by a wallet that is not the creator");
  await expectFail("J0.dust-deposit", [depositJunior(env, { owner: creator.publicKey, sourceToken: creatorTok, amount: 500_000n, imReceiptSigner: true })], [creator, imRec.kp], BERR.belowMin, "amount below minDeposit 1,000,000");
  await send([depositJunior(env, { owner: creator.publicKey, sourceToken: creatorTok, amount: JUN, imReceiptSigner: true })], [creator, imRec.kp]);
  let s = await snap();
  check("J1.junior-deposited", s.cfg.jv === JUN - BT_DEAD_SHARES && s.cfg.sv === 0n && s.cfg.seniorShares === 0n && s.V === JUN - BT_DEAD_SHARES && s.pool.totalShares === JUN && s.rec!.owner.equals(PDA) && s.rec!.shares === JUN - BT_DEAD_SHARES,
    `creator deposited ${U(JUN)}: IM's first deposit locks ${BT_DEAD_SHARES} dead shares, so the measured credit is ${s.cfg.jv} (nominal ${JUN}); IM receipt owner = tranche PDA, shares ${s.rec!.shares}; jv ${U(s.cfg.jv)} == NAV`);
  await invariants("J2");

  // ---------------- S: two senior stakers (fresh tranche receipts sign)
  const recA = await newProgAcct(BT, BT_REC_SIZE), recB = await newProgAcct(BT, BT_REC_SIZE);
  const A_DEP = 100_000_000n, B_DEP = 60_000_000n;
  await expectFail("S0.senior-min-shares", [recA.ix, depositSenior(env, { minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: aliceTok, amount: A_DEP, minShares: 200_000_000n })], [recA.kp, alice], BERR.minSharesNotMet, "slippage floor above what the deposit mints");
  { const l0 = (await snap()).led;
    // the staker path (client/btranche.ts): quote (verify + read + disclosure) -> deposit bound to the junior the quote showed
    const q = await quoteStakerDeposit(conn, BT, env.cfg, { percProg: P, imProg: IM, launcherProg: LP });
    const sd = stakerDeposit(env, q, { receipt: recA.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: aliceTok, amount: A_DEP });
    const c0 = parseTrCfg(await acct(env.cfg));
    check("S1.staker-path-quote", q.problems.length === 0 && q.minJunior === juniorKept(c0.jv, c0.jPending) && sd.ix.data.length === 25 && sd.ix.data.readBigUInt64LE(17) === q.minJunior
      && q.disclosure.some((l) => l.includes(`stays after announced releases: ${(Number(q.minJunior) / 1e6).toFixed(6)}`)),
      `alice's deposit is built by stakerDeposit(quoteStakerDeposit(..)): problems [${q.problems.join("; ")}], ${q.disclosure.length} disclosure lines shown, minJunior ${U(q.minJunior)} = juniorKept on chain, ix ${sd.ix.data.length} B`);
    console.log(q.disclosure.map((x) => `    | ${x}`).join("\n"));
    await send([recA.ix, sd.ix], [recA.kp, alice]);
    s = await snap();
    check("S1.alice-first-senior", s.cfg.sv === A_DEP && s.cfg.claim === A_DEP && s.cfg.seniorShares === A_DEP && s.cfg.jv === l0.jv && parseTrReceipt(await acct(recA.kp.publicKey)).shares === A_DEP - BT_DEAD_SHARES && s.V === l0.jv + A_DEP,
      `alice staked ${U(A_DEP)}: first senior deposit locks ${BT_DEAD_SHARES} dead shares, alice holds ${A_DEP - BT_DEAD_SHARES}, total senior shares ${s.cfg.seniorShares}; sv ${U(s.cfg.sv)} claim ${U(s.cfg.claim)} jv ${U(s.cfg.jv)}`); }
  { const before = await snap(); const mintExp = seniorMint(before.cfg.seniorShares, before.cfg.sv, B_DEP);
    const qb = await quoteStakerDeposit(conn, BT, env.cfg, { percProg: P, imProg: IM, launcherProg: LP });
    await send([recB.ix, stakerDeposit(env, qb, { receipt: recB.kp.publicKey, freshReceipt: true, owner: bob.publicKey, sourceToken: bobTok, amount: B_DEP }).ix], [recB.kp, bob]);
    s = await snap();
    const rb = parseTrReceipt(await acct(recB.kp.publicKey));
    check("S2.bob-senior", rb.shares === mintExp && s.cfg.sv === before.cfg.sv + B_DEP && s.cfg.claim === before.cfg.claim + B_DEP && s.cfg.seniorShares === before.cfg.seniorShares + mintExp && s.cfg.jv === before.cfg.jv,
      `bob staked ${U(B_DEP)}: minted ${rb.shares} (model floor(credit*SS/sv) = ${mintExp}); sv ${U(s.cfg.sv)}, jv unchanged ${U(s.cfg.jv)}`); }
  await invariants("S3");
  await expectFail("S4.cushion-breached", [depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: false, owner: bob.publicKey, sourceToken: bobTok, amount: 100_000_000n })], [bob], BERR.ratioBreached, "sv would be 260 but jv 39.999 only allows sv <= jv*10000/2000 = 199.995");
  await expectFail("S5.wrong-receipt-owner", [depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: false, owner: alice.publicKey, sourceToken: aliceTok, amount: 2_000_000n })], [alice], BERR.notOwner, "alice signs for bob's receipt");
  await expectFail("S6.forged-pda", [swapKey(depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: false, owner: bob.publicKey, sourceToken: bobTok, amount: 2_000_000n }), 5, stranger.publicKey)], [bob], BERR.badPda, "tranchePda slot replaced by another key");
  await expectFail("S7.foreign-staging", [depositSenior({ ...env, staging: stagingBad }, { minShares: 0n, minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: false, owner: bob.publicKey, sourceToken: bobTok, amount: 2_000_000n })], [bob], BERR.pinMismatch, "staging account other than the cfg pin");
  await expectFail("S8.foreign-pool", [depositSenior({ ...env, pool: L2.pool }, { minShares: 0n, minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: false, owner: bob.publicKey, sourceToken: bobTok, amount: 2_000_000n })], [bob], BERR.pinMismatch, "another market's IM pool in the pool slot");
  await expectFail("S9.stranger-sync-foreign-pool", [sync({ ...env, pool: L2.pool })], [], BERR.pinMismatch, "Sync with another pool");
  // nobody else can take out of the tranche's IM receipt: IM checks receipt.owner == signer (the tranche PDA only signs through this program)
  await expectFail("S10.direct-im-withdraw", [insWithdraw(IM, V, { market: MKT, receipt: imRec.kp.publicKey, owner: stranger.publicKey, percolatorProgram: P, poolCooldownSlots: 0n, poolWithdrawDelaySlots: 0n, poolKind: 1, destToken: strangerTok, burnShares: 1n })], [stranger], 111, "a stranger calls IM Withdraw on the tranche's receipt (IM ownerMismatch)");

  // ---------------- Y: yield. A donation raises the buffer; Sync splits it
  const DON = 20_000_000n;
  const preY = await snap();
  await send([depositBuffer(P, V, { market: MKT, depositor: donor.publicKey, sourceToken: donorTok, amount: DON })], [donor]);
  const midY = await snap();
  check("Y0.donation-visible", midY.V === liveNavOf(preY.rec!.shares, preY.mkt.buffer + DON, preY.pool.totalShares) && midY.cfg.sv === preY.cfg.sv && midY.cfg.jv === preY.cfg.jv,
    `donation ${U(DON)} raised the live NAV ${U(preY.V)} -> ${U(midY.V)}; the books have not moved yet (sv ${U(midY.cfg.sv)}, jv ${U(midY.cfg.jv)})`);
  await send([sync(env)], []);   // permissionless
  s = await snap();
  { const exp = settle(hasRealSenior(preY.cfg.seniorShares), 8000n, preY.led, midY.V);
    check("Y1.gain-split", ledEq(s.led, exp) && exp.sv > preY.led.sv && exp.jv > preY.led.jv && s.cfg.sv + s.cfg.jv === midY.V,
      `Permissionless Sync: gain ${U(midY.V - preY.V)}: ${showL(preY.led)} -> ${showL(s.led)} (model: senior ${U(exp.sv - preY.led.sv)} = 80% of the gain, junior ${U(exp.jv - preY.led.jv)})`); }
  await invariants("Y2");
  await send([sync(env)], []);
  check("Y3.sync-idempotent", ledEq((await snap()).led, s.led), "a second Sync with no change leaves the books unchanged (theorem settle_idem)");

  // ---------------- T: trading on the launched market + bankruptcy 1 (smaller than the junior)
  const pCarol = await newProgAcct(P, PORTFOLIO_SIZE), pDave = await newProgAcct(P, PORTFOLIO_SIZE), pFrank = await newProgAcct(P, PORTFOLIO_SIZE);
  await send([pCarol.ix, initPortfolio(P, { dex: DEX, portfolio: pCarol.kp.publicKey, owner: carol.publicKey }), pDave.ix, initPortfolio(P, { dex: DEX, portfolio: pDave.kp.publicKey, owner: dave.publicKey })], [pCarol.kp, carol, pDave.kp, dave]);
  await send([pFrank.ix, initPortfolio(P, { dex: DEX, portfolio: pFrank.kp.publicKey, owner: frank.publicKey })], [pFrank.kp, frank]);
  const QTY1 = 10_000_000n;   // 10 units at $100: notional $1000, IM 10% = $100 (+ $1 fee): each short posts $102
  await send([depositCollateral(P, V, { portfolio: pCarol.kp.publicKey, depositor: carol.publicKey, sourceToken: carolTok, amount: 900_000_000n }), depositCollateral(P, V, { portfolio: pDave.kp.publicKey, depositor: dave.publicKey, sourceToken: daveTok, amount: 102_000_000n }),
    depositCollateral(P, V, { portfolio: pFrank.kp.publicKey, depositor: frank.publicKey, sourceToken: frankTok, amount: 102_000_000n })], [carol, dave, frank]);
  // two shorts on the same side (dave, frank) against one long: after dave is liquidated the short side is NOT dead (frank's OI stays), so frank can go bankrupt later
  await send([trade(P, { dex: DEX, market: MKT, longPortfolio: pCarol.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pDave.kp.publicKey, shortOwner: dave.publicKey, mode: TRADE_MODE.OPEN, qty: QTY1 })], [carol, dave]);
  await send([trade(P, { dex: DEX, market: MKT, longPortfolio: pCarol.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pFrank.kp.publicKey, shortOwner: frank.publicKey, mode: TRADE_MODE.OPEN, qty: QTY1 })], [carol, frank]);
  async function pushPrice(target: bigint, mkt = MKT, adp = L.adp) {
    await writeFeed(target);
    for (let g = 0; g < 400; g++) {
      const m = parseMarket(await acct(mkt)); if (m.markPrice === target) return;
      try { await send([adapterCrank(OA, { cfg: adp, market: mkt, feed: src.publicKey, percolator: P })], []); } catch { await sleep(300); }
      if (g % 5 === 4) await writeFeed(target);   // keep the Pyth mock fresh (v7 canonical feed age 60 s)
      await sleep(250);
    }
    throw new Error(`pushPrice: ${target} not reached`);
  }
  await pushPrice(111_000_000n);
  async function liquidateAndSync(id: string, portfolio: PublicKey, what: string) {
    const pre = await snap();
    await send([liquidate(P, V, { market: MKT, portfolio, liquidatorToken: liqTok, mode: 0 })], []);
    const mid = await snap();
    const debit = pre.mkt.buffer - mid.mkt.buffer;
    check(`${id}.buffer-debited`, debit > 0n && mid.mkt.status === pre.mkt.status && mid.V === liveNavOf(pre.rec!.shares, mid.mkt.buffer, pre.pool.totalShares) && mid.cfg.sv === pre.cfg.sv && mid.cfg.jv === pre.cfg.jv,
      `${what}: Core charged ${U(debit)} of bad debt to Market.buffer ${U(pre.mkt.buffer)} -> ${U(mid.mkt.buffer)} (status ${mid.mkt.statusName}); live NAV ${U(pre.V)} -> ${U(mid.V)}; the tranche books have not moved yet`);
    await send([sync(env)], []);
    const post = await snap();
    return { pre, mid, post, debit };
  }
  const r1 = await liquidateAndSync("L1", pDave.kp.publicKey, "bankruptcy 1 (dave short)");
  { const exp = settle(hasRealSenior(r1.pre.cfg.seniorShares), 8000n, r1.pre.led, r1.mid.V), lossV = r1.pre.V - r1.mid.V;
    check("L1.junior-first", ledEq(r1.post.led, exp) && r1.post.cfg.sv === r1.pre.cfg.sv && r1.post.cfg.claim === r1.pre.cfg.claim && r1.pre.cfg.jv - r1.post.cfg.jv === lossV && lossV < r1.pre.cfg.jv,
      `loss ${U(lossV)} < junior ${U(r1.pre.cfg.jv)}: the creator's junior absorbs all of it (jv ${U(r1.pre.cfg.jv)} -> ${U(r1.post.cfg.jv)}); senior value ${U(r1.post.cfg.sv)} and claim UNCHANGED (theorem settle_loss_within_junior)`); }
  await invariants("L1b");
  const aliceBefore = await tokBal(aliceTok), bobBefore = await tokBal(bobTok);
  void aliceBefore; void bobBefore;

  // ---------------- L2: bankruptcy 2, bigger than the remaining junior: seniors lose after the junior is wiped out
  await pushPrice(118_000_000n);   // frank (short 10 at $100, equity ~$101): loss $180 -> shortfall ~ $79 > the remaining junior
  const r2 = await liquidateAndSync("L2", pFrank.kp.publicKey, "bankruptcy 2 (frank short 10 units, price 118)");
  { const exp = settle(hasRealSenior(r2.pre.cfg.seniorShares), 8000n, r2.pre.led, r2.mid.V), lossV = r2.pre.V - r2.mid.V;
    check("L2.junior-wiped-then-senior", ledEq(r2.post.led, exp) && r2.post.cfg.jv === 0n && r2.post.cfg.sv === r2.pre.cfg.sv - (lossV - r2.pre.cfg.jv) && lossV > r2.pre.cfg.jv && r2.post.cfg.claim === r2.pre.cfg.claim && r2.post.cfg.sv < r2.post.cfg.claim,
      `loss ${U(lossV)} > junior ${U(r2.pre.cfg.jv)}: junior wiped to 0, seniors lose the remaining ${U(lossV - r2.pre.cfg.jv)} (sv ${U(r2.pre.cfg.sv)} -> ${U(r2.post.cfg.sv)}); claim ${U(r2.post.cfg.claim)} stays: the deficit ${U(r2.post.cfg.claim - r2.post.cfg.sv)} is restored first by later gains (settle_junior_first)`); }
  await invariants("L2b");
  // pro-rata among seniors: per-share value is the same for alice and bob
  { const sCfg = r2.post.cfg, ra = parseTrReceipt(await acct(recA.kp.publicKey)), rb = parseTrReceipt(await acct(recB.kp.publicKey));
    const va = seniorRedeem(ra.shares, sCfg.seniorShares, sCfg.sv), vb = seniorRedeem(rb.shares, sCfg.seniorShares, sCfg.sv);
    check("L3.seniors-pro-rata", va * rb.shares / 1n <= vb * ra.shares + rb.shares && vb * ra.shares <= va * rb.shares + ra.shares, `alice ${U(ra.shares)} shares worth ${U(va)}, bob ${U(rb.shares)} shares worth ${U(vb)}: equal value per share (cross-multiplied, +1 atom rounding)`); }
  // gain after the loss: the deficit is restored first (senior claim), only then split
  { const preG = await snap(); await send([depositBuffer(P, V, { market: MKT, depositor: donor.publicKey, sourceToken: donorTok, amount: 5_000_000n })], [donor]); await send([sync(env)], []);
    const postG = await snap(), midV = liveNavOf(preG.rec!.shares, preG.mkt.buffer + 5_000_000n, preG.pool.totalShares);
    const exp = settle(hasRealSenior(preG.cfg.seniorShares), 8000n, preG.led, midV);
    check("L4.recovery-first-to-senior", ledEq(postG.led, exp) && postG.cfg.sv - preG.cfg.sv === midV - preG.V && postG.cfg.jv === preG.cfg.jv && postG.cfg.claim === preG.cfg.claim,
      `donation ${U(5_000_000n)} while senior sv ${U(preG.cfg.sv)} < claim ${U(preG.cfg.claim)}: ALL of the gain (${U(midV - preG.V)}) restores the senior deficit, none goes to the creator yet`); }

  // ---------------- L5 (council r1 #3): while the senior class has an open deficit, no newcomer can buy in at the depressed price
  { const pre = await snap(); const recN = await newProgAcct(BT, BT_REC_SIZE);
    check("L5.deficit-is-open", pre.cfg.claim > pre.cfg.sv, `senior deficit ${U(pre.cfg.claim - pre.cfg.sv)} still open after the partial recovery`);
    await expectFail("L5.deposit-refused-while-deficit", [recN.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recN.kp.publicKey, freshReceipt: true, owner: erin.publicKey, sourceToken: erinTok, amount: 2_000_000n })], [recN.kp, erin], BERR.deficitOpen,
      `erin would mint at sv/ss = ${U(pre.cfg.sv)}/${pre.cfg.seniorShares} and take part of the ${U(pre.cfg.claim - pre.cfg.sv)} restoration owed to alice and bob`); }

  // ---------------- X: exit tickets (v2: settled at request, value snapshot, expiry window)
  const st0 = await snap(); const ra0 = parseTrReceipt(await acct(recA.kp.publicKey)); void st0;
  await expectFail("X0.complete-nothing-pending", [completeExitUnsafe(env, { receipt: recA.kp.publicKey, owner: alice.publicKey, destToken: aliceTok })], [alice], BERR.nothingPending, "CompleteExit without a ticket");
  await expectFail("X1.request-too-many", [requestExit(env, { receipt: recA.kp.publicKey, owner: alice.publicKey, shares: ra0.shares + 1n })], [alice], BERR.insufficient, "more shares than alice owns");
  await expectFail("X1.request-wrong-owner", [requestExit(env, { receipt: recA.kp.publicKey, owner: bob.publicKey, shares: 1n })], [bob], BERR.notOwner, "bob requests on alice's receipt");
  await expectFail("X1.request-foreign-pool", [requestExit({ ...env, pool: L2.pool }, { receipt: recA.kp.publicKey, owner: alice.publicKey, shares: 1n })], [alice], BERR.pinMismatch, "request with another market's pool (the snapshot must use the pinned NAV)");
  await send([requestExit(env, { receipt: recA.kp.publicKey, owner: alice.publicKey, shares: ra0.shares })], [alice]);
  const reqSlot = await slotNow(); const ra1 = parseTrReceipt(await acct(recA.kp.publicKey));
  { const c1 = (await snap()).cfg, capExp = claimOut(ra0.shares, c1.seniorShares, c1.claim);   // v3 (r2 #6): cap = claim share at request
    check("X2.ticket-open", ra1.pending === ra0.shares && ra1.shares === ra0.shares && ra1.capVal === capExp && ra1.unlock >= reqSlot - 3n + PARAMS.exitDelay && ra1.unlock <= reqSlot + PARAMS.exitDelay + 40n,
      `alice ticket for ${ra1.pending} shares, cap = claim share at request ${U(ra1.capVal)} (model ${U(capExp)}; value ${U(seniorRedeem(ra0.shares, c1.seniorShares, c1.sv))}, senior deficit ${U(c1.claim - c1.sv)}), unlock slot ${ra1.unlock} (~ request ${reqSlot} + ${PARAMS.exitDelay}); shares NOT burned (${ra1.shares}): still exposed`); }
  await expectFail("X3.second-ticket", [requestExit(env, { receipt: recA.kp.publicKey, owner: alice.publicKey, shares: 1n })], [alice], BERR.exitPending, "one live ticket per receipt");
  await expectFail("X4.complete-before-delay", [await completeExit(conn, env, { receipt: recA.kp.publicKey, owner: alice.publicKey, destToken: aliceTok })], [alice], BERR.timerActive, "ticket not matured");
  // v2 (council r1 #2): a matured ticket cannot be held as a standing option
  await waitSlot(ra1.unlock + PARAMS.exitWindow + 2n);
  await expectFail("X4.held-ticket-expired", [await completeExit(conn, env, { receipt: recA.kp.publicKey, owner: alice.publicKey, destToken: aliceTok })], [alice], BERR.ticketExpired,
    `ticket matured at slot ${ra1.unlock} and was held past the ${PARAMS.exitWindow}-slot window (now ${await slotNow()})`);
  await send([requestExit(env, { receipt: recA.kp.publicKey, owner: alice.publicKey, shares: 1_000_000n })], [alice]);
  { const rr = parseTrReceipt(await acct(recA.kp.publicKey)), now = await slotNow();
    check("X4.expired-ticket-replaced", rr.pending === 1_000_000n && rr.unlock + 3n >= now + PARAMS.exitDelay, `a new request replaces the expired ticket and needs the full delay again (unlock ${rr.unlock}, now ${now})`); }
  await send([cancelExit(BT, env.cfg, { receipt: recA.kp.publicKey, owner: alice.publicKey })], [alice]);
  { const rr = parseTrReceipt(await acct(recA.kp.publicKey)); check("X5.cancel", rr.pending === 0n && rr.capVal === 0n, "CancelExit clears the ticket and its value snapshot"); }
  // the client's payout check on the chain state (no program change): a ticket that would pay 0 is not built, the next larger one that pays is; the refused ticket is cancelled and alice keeps her shares
  { const s1 = await snap(), st: PayoutState = { led: s1.led, hasSenior: hasRealSenior(s1.cfg.seniorShares), seniorShares: s1.cfg.seniorShares, gBps: 8000n, imShares: s1.rec!.shares, totalShares: s1.pool.totalShares, buffer: s1.mkt.buffer };
    const paidFor = (x: bigint) => exitPayout(st, { pending: x, capVal: claimOut(x, s1.cfg.seniorShares, s1.cfg.claim) }).paid;
    let x1 = 1n; while (paidFor(x1) === 0n && x1 < 1_000n) x1++;
    const ticket = async (x: bigint) => { await send([requestExit(env, { receipt: recA.kp.publicKey, owner: alice.publicKey, shares: x })], [alice]);
      let msg = ""; try { await completeExit(conn, env, { receipt: recA.kp.publicKey, owner: alice.publicKey, destToken: aliceTok }); } catch (e: any) { msg = `${e?.message ?? e}`; }
      await send([cancelExit(BT, env.cfg, { receipt: recA.kp.publicKey, owner: alice.publicKey })], [alice]); return msg; };
    const no = await ticket(x1 - 1n), yes = await ticket(x1), kept = parseTrReceipt(await acct(recA.kp.publicKey));
    check("X5b.client-refuses-payout-0", x1 > 1n && paidFor(x1 - 1n) === 0n && no.includes("the payout would be 0") && kept.shares === ra0.shares && kept.pending === 0n,
      `ticket of ${x1 - 1n} share(s): completeExit throws "${no}"; cancelled, alice keeps ${kept.shares} shares`);
    check("X5b.client-builds-when-it-pays", paidFor(x1) >= 1n && yes === "", `ticket of ${x1} shares: the payout is ${paidFor(x1)} atom(s), completeExit returns the instruction${yes ? ` (threw: ${yes})` : ""}`); }
  await send([requestExit(env, { receipt: recA.kp.publicKey, owner: alice.publicKey, shares: ra0.shares })], [alice]);
  const pend = parseTrReceipt(await acct(recA.kp.publicKey));
  // a gain while the ticket is pending: alice does not get it (her exit is capped at the value at request); the stayers do
  await send([depositBuffer(P, V, { market: MKT, depositor: donor.publicKey, sourceToken: donorTok, amount: 3_000_000n })], [donor]);
  await waitSlot(pend.unlock);
  { const pre = await snap(), preAliceTok = await tokBal(aliceTok), x = pend.pending;
    const settled = settle(hasRealSenior(pre.cfg.seniorShares), 8000n, pre.led, pre.V);   // the program settles to the NAV with the donation first
    const live = seniorRedeem(x, pre.cfg.seniorShares, settled.sv);
    const [outVal, sv2, cl2] = seniorExit(x, pre.cfg.seniorShares, settled.sv, settled.claim, pend.capVal);
    const ims = (outVal * pre.pool.totalShares) / pre.mkt.buffer, imPay = (ims * pre.mkt.buffer) / pre.pool.totalShares;
    await send([await completeExit(conn, env, { receipt: recA.kp.publicKey, owner: alice.publicKey, destToken: aliceTok })], [alice]);
    const post = await snap(); const paid = (await tokBal(aliceTok)) - preAliceTok;
    check("X6.alice-exit-capped", outVal === (live < pend.capVal ? live : pend.capVal) && outVal <= pend.capVal && paid === imPay && paid <= outVal && parseTrReceipt(await acct(recA.kp.publicKey)).shares === 0n && post.stagingBal === 0n,
      `alice redeemed ${x} shares: live value ${U(live)} (with the 3.0 donation that arrived while she was pending: it restores the deficit her shares carried) vs cap = claim share at request ${U(pend.capVal)}; paid min = ${U(outVal)} -> IM paid ${U(paid)} (model ${U(imPay)}); never above the claim at request (v3, r2 #6)`);
    const expLed = settle(hasRealSenior(post.cfg.seniorShares), 8000n, { sv: sv2, claim: cl2, jv: settled.jv, jclaim: settled.jclaim }, post.V);
    const rb = parseTrReceipt(await acct(recB.kp.publicKey));
    check("X7.ledger-after-exit", ledEq(post.led, expLed) && post.cfg.seniorShares === rb.shares + BT_DEAD_SHARES && post.cfg.sv <= post.cfg.claim,
      `books after the exit == model seniorExit + settle: ${showL(post.led)}; senior shares = bob ${rb.shares} + dead ${BT_DEAD_SHARES}; sv <= claim (senior_exit_capped)`); }
  await invariants("X8");

  // ---------------- K: the creator's cushion and the junior ticket
  // restore the senior deficit (a donation), so the deficit rule is closed and only the cushion rule is tested below
  { const pre = await snap(); const d = pre.cfg.claim - pre.cfg.sv;
    await send([depositBuffer(P, V, { market: MKT, depositor: donor.publicKey, sourceToken: donorTok, amount: d + 2_000_000n })], [donor]); await send([sync(env)], []);
    const post = await snap(); const exp = settle(hasRealSenior(pre.cfg.seniorShares), 8000n, pre.led, post.V);
    check("K0.deficit-restored", ledEq(post.led, exp) && post.cfg.claim === post.cfg.sv, `donation ${U(d + 2_000_000n)} restores the senior deficit ${U(d)} first (then the junior's, then the split): ${showL(post.led)}`); }
  // refill the junior so a ratio test is meaningful (creator tops up after the loss)
  await send([depositJunior(env, { owner: creator.publicKey, sourceToken: creatorTok, amount: 30_000_000n })], [creator]);
  s = await invariants("K1");
  const jv1 = s.cfg.jv, sv1 = s.cfg.sv;
  // v4: the junior is a bond while Core can still charge the buffer (gateCode, theorems gate_open_iff / junior_withdraw_gated)
  { const m = parseMarket(await acct(MKT)); const t = await readTranche(conn, env.cfg, env.prog);
    check("K2.market-open", t.gate === GATE.open && t.juniorWithdrawable === 0n, `after both liquidations: oiLong ${m.oiLong} oiShort ${m.oiShort} rawBasisLong ${m.rawBasisLong} rawBasisShort ${m.rawBasisShort} activeLegs ${m.activeLegs}, status ${m.statusName}: gate OPEN (carol's long leg can still be charged), client withdrawable ${t.juniorWithdrawable}`); }
  await expectFail("K2.junior-withdraw-open-refused", [await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: creatorTok, amount: 1_000_000n })], [creator], BERR.juniorLocked,
    "the creator takes 1.0 of the junior while a leg of the market is still open (refused before any write)");
  await expectFail("K2.junior-withdraw-open-stranger", [await juniorWithdraw(conn, env, { owner: stranger.publicKey, destToken: strangerTok, amount: 1_000_000n })], [stranger], BERR.juniorLocked, "a stranger: the gate runs first");
  await expectFail("K2.junior-withdraw-foreign-flat-market", [juniorWithdrawUnsafe({ ...env, market: L2.mkt }, { owner: creator.publicKey, destToken: creatorTok, amount: 1_000_000n })], [creator], BERR.pinMismatch,
    "the creator passes another launched market that IS flat (never traded) in the market slot to dodge the gate: the gate reads only the cfg's own market");
  await expectFail("K2.junior-withdraw-foreign-pool", [juniorWithdrawUnsafe({ ...env, pool: L2.pool }, { owner: creator.publicKey, destToken: creatorTok, amount: 1_000_000n })], [creator], BERR.pinMismatch, "another market's IM pool in the pool slot");
  // ClearDeadLeg (permissionless, Core) closes carol's dead long leg: the market is now flat, nothing left that Core could charge
  await send([clearDeadLeg(P, { dex: DEX, market: MKT, portfolio: pCarol.kp.publicKey })], []);
  { const m = parseMarket(await acct(MKT)); const t = await readTranche(conn, env.cfg, env.prog);
    check("K3.market-flat", t.gate === GATE.flat && (V5 ? t.juniorWithdrawable === 0n : t.juniorWithdrawable > 0n && t.juniorWithdrawable < jv1),
      `ClearDeadLeg(carol): oi ${m.oiLong}/${m.oiShort} rawBasis ${m.rawBasisLong}/${m.rawBasisShort} activeLegs ${m.activeLegs}: gate FLAT; client withdrawable ${U(t.juniorWithdrawable)} of jv ${U(jv1)} (keeps 20% of sv ${U(sv1)})`); }
  await expectFail("K4.junior-withdraw-wrong-owner", [await juniorWithdraw(conn, env, { owner: stranger.publicKey, destToken: strangerTok, amount: 1_000_000n })], [stranger], V6 ? BERR.noticeRequired : BERR.notJuniorOwner, V6 ? "flat market, no notice: a stranger signing as the junior owner is refused (v6: the notice check comes first)" : "flat market: a stranger signs as the junior owner");
  const keep = (sv1 * 2000n + 9_999n) / 10_000n, amt = jv1 > keep ? jv1 - keep : 0n;
  if (V5) { // council r4-5: the notice rows (design section 7.1 and 7.2)
    await expectFail("K4.v5-no-notice", [await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: creatorTok, amount: amt })], [creator], BERR.noticeRequired,
      `flat market, bob in: even the excess ${U(amt)} above the cushion needs a matured JuniorNotice`);
    await expectFail("K4.v5-notice-stranger", [juniorNotice(BT, env.cfg, { owner: stranger.publicKey, amount: jv1 })], [stranger], BERR.notJuniorOwner, "only the junior owner can post a notice");
    const s0 = await slotNow(); await send([juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: jv1 })], [creator]);
    const c = parseTrCfg(await acct(env.cfg));
    const wait = V6 ? 2n * PARAMS.exitDelay + 2n * PARAMS.exitWindow : PARAMS.exitDelay + PARAMS.exitWindow;
    check("K4.v5-notice", c.jPending === jv1 && c.jUnlock >= s0 + wait && c.jUnlock <= s0 + wait + 40n,
      `JuniorNotice ${U(jv1)}: usable from slot ${c.jUnlock} (= notice ~${s0} + ${V6 ? "2*" : ""}exitDelay ${PARAMS.exitDelay} + ${V6 ? "2*" : ""}exitWindow ${PARAMS.exitWindow}): a staker who requests within exitDelay + exitWindow slots can complete first`);
    await expectFail("K4.v5-notice-not-matured", [await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: creatorTok, amount: amt })], [creator], BERR.noticeRequired, "before jUnlock");
    await waitSlot(c.jUnlock); }
  await expectFail("K4.junior-withdraw-breaks-cushion", [await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: creatorTok, amount: jv1 })], [creator], BERR.ratioBreached,
    `flat market: the whole junior ${U(jv1)} while bob (sv ${U(sv1)}) is in: the cushion stays`);
  await expectFail("K4.junior-withdraw-more-than-jv", [await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: creatorTok, amount: jv1 + 1n })], [creator], V6 ? BERR.noticeRequired : BERR.insufficient, V6 ? "more than the junior value (and than the notice)" : "more than the junior value");
  if (V6) await expectFail("K4.v6-wrong-owner-with-notice", [await juniorWithdraw(conn, env, { owner: stranger.publicKey, destToken: strangerTok, amount: 1_000_000n })], [stranger], BERR.notJuniorOwner, "matured notice: a stranger signing as the junior owner");
  await expectFail("K4.junior-withdraw-zero", [juniorWithdrawUnsafe(env, { owner: creator.publicKey, destToken: creatorTok, amount: 0n })], [creator], BERR.badParams, "amount 0");
  check("K5.partial-amount", amt > 0n && amt === (await readTranche(conn, env.cfg, env.prog)).juniorWithdrawable, `junior ${U(jv1)} may take ${U(amt)} and keep ${U(keep)} (= ceil(20% of senior ${U(sv1)}))`);
  { const pre = await snap(), tokPre = await tokBal(creatorTok);
    const ims = (amt * pre.pool.totalShares) / pre.mkt.buffer, imPay = (ims * pre.mkt.buffer) / pre.pool.totalShares;
    await send([await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: creatorTok, amount: amt })], [creator]);
    const post = await snap(), paid = (await tokBal(creatorTok)) - tokPre;
    const [, jv2, jc2] = juniorExit(amt, pre.cfg.jv, pre.cfg.jclaim, V5 ? 5 : 4);
    const expJ = settle(hasRealSenior(pre.cfg.seniorShares), 8000n, { sv: pre.cfg.sv, claim: pre.cfg.claim, jv: jv2, jclaim: jc2 }, post.V);
    check("K6.junior-partial-exit", paid === imPay && paid <= amt && ledEq(post.led, expJ) && post.cfg.jv * 10_000n >= post.cfg.sv * 2000n,
      `flat market: creator took ${U(paid)} out (asked ${U(amt)}, one instruction, no ticket); jv ${U(pre.cfg.jv)} -> ${U(post.cfg.jv)} still >= 20% of senior ${U(post.cfg.sv)}; books == model; senior untouched`); }
  if (V5) { const c = parseTrCfg(await acct(env.cfg));
    check("K6.v5-notice-consumed", c.jPending === jv1 - amt, `the withdraw consumed ${U(amt)} of the ${U(jv1)} notice: ${U(c.jPending)} left`);
    await send([juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: 0n })], [creator]);
    const c2 = parseTrCfg(await acct(env.cfg)); check("K6.v5-notice-withdrawn", c2.jPending === 0n && c2.jUnlock === 0n, "JuniorNotice 0 withdraws the rest of the notice"); }
  { // a new position re-opens the market: the junior is locked again; closing it makes the market flat again
    const gina = Keypair.generate(), hank = Keypair.generate(); const tg = await tokFor(gina.publicKey), th = await tokFor(hank.publicKey);
    await mintTo(conn, funder, MINT, tg, funder, 200_000_000n, [], { commitment: "confirmed" }); await mintTo(conn, funder, MINT, th, funder, 200_000_000n, [], { commitment: "confirmed" });
    const pG = await newProgAcct(P, PORTFOLIO_SIZE), pH = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pG.ix, initPortfolio(P, { dex: DEX, portfolio: pG.kp.publicKey, owner: gina.publicKey }), pH.ix, initPortfolio(P, { dex: DEX, portfolio: pH.kp.publicKey, owner: hank.publicKey })], [pG.kp, gina, pH.kp, hank]);
    await send([depositCollateral(P, V, { portfolio: pG.kp.publicKey, depositor: gina.publicKey, sourceToken: tg, amount: 100_000_000n }), depositCollateral(P, V, { portfolio: pH.kp.publicKey, depositor: hank.publicKey, sourceToken: th, amount: 100_000_000n })], [gina, hank]);
    const tq = { dex: DEX, market: MKT, longPortfolio: pG.kp.publicKey, longOwner: gina.publicKey, shortPortfolio: pH.kp.publicKey, shortOwner: hank.publicKey, qty: 1_000_000n };
    await send([trade(P, { ...tq, mode: TRADE_MODE.OPEN })], [gina, hank]);
    check("K7a.reopened", (await readTranche(conn, env.cfg, env.prog)).gate === GATE.open, "gina long 1 / hank short 1: gate OPEN again");
    await expectFail("K7a.reopened-junior-locked", [await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: creatorTok, amount: 1_000_000n })], [creator], BERR.juniorLocked, "a position is open again: the junior is locked again");
    await send([tradeClose(P, tq)], [gina, hank]);
    const m = parseMarket(await acct(MKT));
    check("K7b.closed-flat-again", (await readTranche(conn, env.cfg, env.prog)).gate === GATE.flat, `both close: oi ${m.oiLong}/${m.oiShort} rawBasis ${m.rawBasisLong}/${m.rawBasisShort} activeLegs ${m.activeLegs}: gate FLAT`); }
  await invariants("K7");
  // ---------------- X9: bob leaves; then the junior can leave entirely (no real senior left)
  const rb0 = parseTrReceipt(await acct(recB.kp.publicKey));
  await send([requestExit(env, { receipt: recB.kp.publicKey, owner: bob.publicKey, shares: rb0.shares })], [bob]);
  await waitSlot(parseTrReceipt(await acct(recB.kp.publicKey)).unlock);
  { const preBobTok = await tokBal(bobTok); await send([await completeExit(conn, env, { receipt: recB.kp.publicKey, owner: bob.publicKey, destToken: bobTok })], [bob]);
    const post = await snap(); const paid = (await tokBal(bobTok)) - preBobTok;
    check("X9.bob-exit", paid > 0n && post.cfg.seniorShares === BT_DEAD_SHARES && parseTrReceipt(await acct(recB.kp.publicKey)).shares === 0n, `bob redeemed ${rb0.shares} shares for ${U(paid)}; only the ${BT_DEAD_SHARES} dead shares remain (senior value ${post.cfg.sv} atoms)`); }
  await send([closeReceipt(BT, { receipt: recB.kp.publicKey, owner: bob.publicKey })], [bob]);
  check("X10.receipt-closed", (await conn.getAccountInfo(recB.kp.publicKey, "confirmed")) === null || (await acct(recB.kp.publicKey)).readUInt32LE(0) === 0x44454144, "CloseReceipt reclaims the empty receipt (magic DEAD)");
  await invariants("X11");
  { // council r1 #7: once no real senior is left, a gain goes to the junior, not to the dead shares
    // donate more than the junior's own deficit, so the split step is reached (otherwise the junior restore takes it all anyway)
    const pre = await snap(); const jdef = pre.cfg.jclaim > pre.cfg.jv ? pre.cfg.jclaim - pre.cfg.jv : 0n, don = jdef + 2_000_000n;
    await send([depositBuffer(P, V, { market: MKT, depositor: donor.publicKey, sourceToken: donorTok, amount: don })], [donor]); await send([sync(env)], []);
    const post = await snap(); const exp = settle(hasRealSenior(pre.cfg.seniorShares), 8000n, pre.led, post.V);
    check("X11b.dead-shares-take-no-gain", post.V - pre.V > jdef && post.cfg.sv === pre.cfg.sv && post.cfg.jv - pre.cfg.jv === post.V - pre.V && ledEq(post.led, exp),
      `donation ${U(don)} (junior deficit ${U(jdef)} + 2.0) with only the dead shares left: junior +${U(post.cfg.jv - pre.cfg.jv)} (all of the NAV gain ${U(post.V - pre.V)}), dead-share sv unchanged ${post.cfg.sv}`); }
  if (V6) { // v6 (council r5 VETO): no real staker, flat market: the junior still leaves only through a matured notice
    const amt0 = (await snap()).cfg.jv;
    await expectFail("X12.v6-no-notice", [await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: creatorTok, amount: amt0 })], [creator], BERR.noticeRequired, "no real staker: an un-announced release is refused (v5 let it land at once)");
    await send([juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: amt0 })], [creator]);
    await waitSlot(parseTrCfg(await acct(env.cfg)).jUnlock); }
  { const pre = await snap(), amt2 = pre.cfg.jv;
    const tokPre = await tokBal(creatorTok); await send([await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: creatorTok, amount: amt2 })], [creator]);
    const post = await snap(), paid = (await tokBal(creatorTok)) - tokPre;
    check("X12.junior-leaves", paid > 0n && paid <= amt2 && amt2 - paid <= 2n * (pre.mkt.buffer / pre.pool.totalShares + 1n) && post.cfg.jv <= 2n * (pre.mkt.buffer / pre.pool.totalShares + 1n),
      `flat market, no real seniors left: the creator takes the whole junior in one JuniorWithdraw${V6 ? " (after its matured notice)" : ""}: asked ${U(amt2)}, paid ${U(paid)}; jv now ${post.cfg.jv} atoms (IM rounding dust), dead-share sv ${post.cfg.sv}`); }
  await invariants("X13");
  const dexEnd = parseDex(await acct(DEX));
  check("Z.final", dexEnd.vaultBalance === (await tokBal(VAULT)), `whole run: SPL vault ${await tokBal(VAULT)} == Dex V ${dexEnd.vaultBalance}`);

  const failed = rows.filter((x) => !x.ok).length;
  const res = { tranche: BT.toBase58(), launcher: LP.toBase58(), cfg: env.cfg.toBase58(), market: MKT.toBase58(), pool: POOL.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nBTRANCHE E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
