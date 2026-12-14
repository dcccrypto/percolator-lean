/**
 * L2 e2e (launcher v5; council lean-launcher-r1 rows F1-F5 are fail-first against the v3 ELF 72a4a31a): our Launcher + FeeSplitter companion next to Toly's deployed Lean stack (UNMODIFIED Core d8dee78) on a local
 * surfpool simnet. Uses Toly's percolator-cli builders/parsers for every Core instruction.
 *
 * Env: SOLANA_RPC_URL, V2_MANIFEST (Toly deploy manifest), LAUNCHER_ID, HOME (isolated; funder = $HOME/.config/solana/id.json,
 *      the test-USDC mint authority), OUT_JSON (results file), PHASE=all|core-only.
 * Exit 1 on any failed assertion.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import {
  deriveDexVault, initPortfolio, depositCollateral, trade, refreshLeg, claimReward, deriveOracleAuth, adapterInit, adapterCrank, startWindDown, resolveMarket,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { pvInitVault, pvDeposit, pvWithdraw, parsePvVault, parsePvReceipt, deriveVaultAuthority, PV_VAULT_SIZE, PV_RECEIPT_SIZE, PV_PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/percolator-vault.js";
import { deriveInsPool, insInitPool, insDeposit, parseInsPool, MODULE_INS_RECEIPT_SIZE } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import {
  LAUNCHER_CFG_SIZE, MARKET_RECORD_SIZE, MARKET_RECORD_SIZE_V3, LERR, deriveSplitPda, initLauncher, launchMarket, distribute, activate, bindVault,
  parseLauncherCfg, parseMarketRecord, LaunchParams, isOurMarket,
} from "../client/launcher.js";
const PV_LOCKUP_ACTIVE = 501; // Toly PercolatorVault VErr.lockupActive (PercolatorVault.lean:67, :1393)

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault), OAM = new PublicKey(mani.oracleAmmMatcher);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
/** expect the transaction to fail with custom program error `code` (from the top-level program or a CPI'd one). */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try {
    await send(ixs, signers);
    check(id, false, `${why}: LANDED, expected error ${code}`);
  } catch (e: any) {
    const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
    const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg);
    const got = m ? parseInt(m[1], 16) : null;
    check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + msg.slice(0, 160)} (want ${code})`);
  }
}
async function rentFor(n: number) { return conn.getMinimumBalanceForRentExemption(n); }
const errText = async (e: any) => { const logs: string[] = e?.logs ?? e?.transactionLogs ?? (typeof e?.getLogs === "function" ? await e.getLogs(conn).catch(() => []) : []) ?? []; const m = /custom program error: 0x([0-9a-f]+)/i.exec(`${e?.message ?? e} ${logs.join(" ")}`);
  return `${`${e?.message ?? e}`.slice(0, 120)}${m ? ` custom program error: 0x${m[1]} (${parseInt(m[1], 16)})` : ""} ${logs.filter((l) => /failed|error/i.test(l)).slice(-2).join(" | ").slice(0, 200)}`; };
/** send with `payer` as the fee payer and only signer (a permissionless caller); null on success or the error text. */
async function trySendFrom(payer: Keypair, ixs: TransactionInstruction[]): Promise<string | null> {
  try { const tx = new Transaction().add(...ixs); tx.feePayer = payer.publicKey; await sendAndConfirmTransaction(conn, tx, [payer], { commitment: "confirmed" }); return null; }
  catch (e: any) { return await errText(e); }
}
/** send; returns null on success or the error text (never throws). */
async function trySend(ixs: TransactionInstruction[], signers: Keypair[]): Promise<string | null> {
  try { await send(ixs, signers); return null; } catch (e: any) {
    let simLogs = "";
    try { const sim = await conn.simulateTransaction(new Transaction().add(...ixs), [funder, ...signers.filter((k) => !k.publicKey.equals(funder.publicKey))]);
      simLogs = `sim err ${JSON.stringify(sim.value.err)}: ` + (sim.value.logs ?? []).slice(-4).join(" | "); } catch (se: any) { simLogs = `sim threw ${se?.message ?? se}`.slice(0, 120); }
    return `${await errText(e)} ${simLogs}`.slice(0, 700); }
}
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
/** Dex-level 5-bucket conservation (Toly's invariant): SPL vault == V and V == C + I + R + F + B. */
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum} (F=${d.totalRewards})`);
  return d;
}

async function main() {
  console.log(`launcher e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} launcher ${LP.toBase58()}`);

  // ---------------- C0: Core ELF on chain == Toly's certified mainnet bytes (no Core change)
  {
    const prog = await acct(P); const pd = new PublicKey(prog.subarray(4, 36)); const pdd = await acct(pd);
    const want = LEAN_CODE.percolator; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    const tailZero = pdd.subarray(45 + want.len).every((x) => x === 0);
    check("C0.core-hash", sha === want.sha256 && tailZero, `on-chain Core programdata sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (abi.ts LEAN_CODE, rev d8dee78); tail zero ${tailZero}`);
  }
  await conservation("C1.conservation-start");

  // ---------------- L0: InitLauncher v2 on Toly's Dex, pinned to Toly's InsuranceModule + OracleAdapter
  const protocolOwner = Keypair.generate(), creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate();
  const stranger = Keypair.generate(), carol = Keypair.generate();
  const PROTOCOL_BPS = 2000n, BUFFER_BPS = 1200n, LP_BPS = 3200n, MIN_FEE = 5n; // = our Rust split v16_program.rs:1076-1091
  const LP_LOCKUP = 150n; // cfg.minLpLockup (F4)
  // the feed Toly's own BTC market uses (Pyth PriceUpdateV2 on this simnet), read from his adapter cfg
  const tb = await acct(TOLY_BTC_ADP);
  const FEED_TYPE = tb[5], FEED = new PublicKey(tb.subarray(72, 104)), FEED_OWNER = new PublicKey(tb.subarray(128, 160)), FEED_ID = Buffer.from(tb.subarray(160, 192));
  console.log(`feed ${FEED.toBase58()} type ${FEED_TYPE} owner ${FEED_OWNER.toBase58()} (from Toly's BTC adapter ${TOLY_BTC_ADP.toBase58()})`);
  const initIx = (cfgKey: PublicKey, o: Partial<{ protocolBps: bigint; bufferBps: bigint; lpBps: bigint; feedOwners: PublicKey[]; owner: PublicKey; authority: PublicKey; im: PublicKey; minLpLockup: bigint }> = {}) => initLauncher(LP, {
    cfg: cfgKey, percolator: P, dex: DEX, protocolOwner: o.owner ?? protocolOwner.publicKey, insuranceModule: o.im ?? IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: o.protocolBps ?? PROTOCOL_BPS, bufferBps: o.bufferBps ?? BUFFER_BPS, lpBps: o.lpBps ?? LP_BPS, minTradeFeeBps: MIN_FEE, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY,
    feedOwners: o.feedOwners ?? [FEED_OWNER], authority: o.authority ?? funder.publicKey, minLpLockup: o.minLpLockup ?? LP_LOCKUP });
  { const bad = await newProgAcct(LP, LAUNCHER_CFG_SIZE); await expectFail("L0.bps-sum-over-100pct", [bad.ix, initIx(bad.kp.publicKey, { protocolBps: 9500n, bufferBps: 600n, lpBps: 0n })], [bad.kp], LERR.badParams, "protocolBps 9500 + bufferBps 600 > 10000"); }
  { const bad = await newProgAcct(LP, LAUNCHER_CFG_SIZE); await expectFail("L0.lp-bps-over-100pct", [bad.ix, initIx(bad.kp.publicKey, { lpBps: 6801n })], [bad.kp], LERR.badParams, "protocol 2000 + buffer 1200 + lp 6801 > 10000"); }
  // F2 (council r1 finding 2): only the launcher program's upgrade authority may create a cfg, so no attacker cfg exists under our program id
  await sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: stranger.publicKey, lamports: 200_000_000 })), [funder], { commitment: "confirmed" });
  { const bad = await newProgAcct(LP, LAUNCHER_CFG_SIZE); await expectFail("L0.init-by-stranger", [bad.ix, initIx(bad.kp.publicKey, { authority: stranger.publicKey, owner: Keypair.generate().publicKey })], [bad.kp, stranger], LERR.notAuthorized, "a stranger (not the launcher upgrade authority) signs InitLauncher for a cfg whose protocolOwner is his own key"); }
  { const bad = await newProgAcct(LP, LAUNCHER_CFG_SIZE); await expectFail("L0.fake-insurance-module", [bad.ix, initIx(bad.kp.publicKey, { im: stranger.publicKey })], [bad.kp], LERR.badParams, "insModuleProg = a wallet (not a deployed program)"); }
  { const bad = await newProgAcct(LP, LAUNCHER_CFG_SIZE); await expectFail("L0.lp-lockup-below-floor", [bad.ix, initIx(bad.kp.publicKey, { minLpLockup: 10n })], [bad.kp], LERR.badParams, "minLpLockup 10 < floor 150 slots"); }
  const cfg = await newProgAcct(LP, LAUNCHER_CFG_SIZE);
  await send([cfg.ix, initIx(cfg.kp.publicKey)], [cfg.kp]);
  const c = parseLauncherCfg(await acct(cfg.kp.publicKey));
  const V5 = c.version >= 5; // the program's ABI decides the record size (v3 ELF: 256 B records)
  const REC_SIZE = V5 ? MARKET_RECORD_SIZE : MARKET_RECORD_SIZE_V3;
  check("L0.init", c.version === 5 && c.minLpLockup === LP_LOCKUP && c.lpBps === LP_BPS && c.percolatorVault.equals(PVP) && c.dex.equals(DEX) && c.percolator.equals(P) && c.quoteMint.equals(MINT) && c.protocolOwner.equals(protocolOwner.publicKey) && c.protocolBps === PROTOCOL_BPS && c.bufferBps === BUFFER_BPS && c.minTradeFeeBps === MIN_FEE
    && c.insuranceModule.equals(IM) && c.oracleAdapter.equals(OA) && c.bufCooldown === BUF_COOLDOWN && c.bufDelay === BUF_DELAY && c.feedOwners[0].equals(FEED_OWNER),
    `cfg ${cfg.kp.publicKey.toBase58()} v${c.version} (signed by the upgrade authority): protocolBps ${c.protocolBps}, bufferBps ${c.bufferBps}, lpBps ${c.lpBps}, minLpLockup ${c.minLpLockup}, minTradeFeeBps ${c.minTradeFeeBps}, IM/OA/PV pinned, buffer pool cooldown ${c.bufCooldown} delay ${c.bufDelay}`);
  // accountAlreadyInitialized is a builtin ProgramError (not a custom code): check refused + cfg unchanged
  { let landed = true; try { await send([initIx(cfg.kp.publicKey, { owner: stranger.publicKey, protocolBps: 0n })], [cfg.kp]); } catch { landed = false; }
    const c2 = parseLauncherCfg(await acct(cfg.kp.publicKey));
    check("L0.reinit-refused", !landed && c2.protocolOwner.equals(protocolOwner.publicKey) && c2.protocolBps === PROTOCOL_BPS, `second InitLauncher ${landed ? "LANDED" : "refused"}; cfg unchanged`); }

  // ---------------- L1: LaunchMarket
  const params: LaunchParams = {
    initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n,
    maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n,
  };
  type LOpts = { badSplit?: boolean; bufferAuth?: (mkt: PublicKey) => PublicKey; insuranceAuth?: PublicKey; cfgKey?: PublicKey;
    oracleAuth?: (adp: PublicKey) => PublicKey; oracleCfg?: PublicKey; oracleClass?: 0 | 1 };
  const mkLaunch = async (p: LaunchParams, opts: LOpts = {}) => {
    const rec = await newProgAcct(LP, REC_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [splitPda, sBump] = opts.badSplit ? deriveSplitPda(LP, stranger.publicKey) : [split, bump];
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [adpAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    const oracleAuth = opts.oracleAuth ? opts.oracleAuth(adp.publicKey) : adpAuth;
    const bufferAuth = opts.bufferAuth ? opts.bufferAuth(mkt.kp.publicKey) : bufPool;
    const ixs = [rec.ix, mkt.ix, launchMarket(LP, { cfg: opts.cfgKey ?? cfg.kp.publicKey, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda, bump: sBump, bufBump, params: { ...p, bufferAuth, insuranceAuth: opts.insuranceAuth },
      oracleCfg: opts.oracleCfg ?? adp.publicKey, oracleBump, oracleClass: opts.oracleClass ?? 0 })];
    return { rec, mkt, adp, split: splitPda, bump, bufPool, oracleAuth, ixs, signers: [rec.kp, mkt.kp, creator] };
  };
  /** Toly's own setup steps for a launched market: IM InitPool (buffer kind) and OracleAdapter InitAdapter. */
  const poolIx = (mkt: PublicKey) => insInitPool(IM, { payer: funder.publicKey, market: mkt, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 });
  const adapterIxs = async (adp: Keypair, mkt: PublicKey) => [
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
    adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt, feed: FEED, feedType: FEED_TYPE, maxFeedAge: 9000n, maxConfBps: 500n, fundingBpsPerStep: 0n, feedId: FEED_ID })];
  { const t = await mkLaunch({ ...params, tradeFeeBps: 4n }); await expectFail("L1.fee-below-floor", t.ixs, t.signers, LERR.feeTooLow, "tradeFeeBps 4 < launcher floor 5"); }
  { const t = await mkLaunch(params, { badSplit: true }); await expectFail("L1.foreign-split-pda", t.ixs, t.signers, LERR.badSplitPda, "rewardRecipient not derived from this record"); }
  { const t = await mkLaunch(params, { bufferAuth: () => stranger.publicKey }); await expectFail("L1.foreign-buffer-auth", t.ixs, t.signers, LERR.badBufferAuth, "bufferAuth = a wallet (could withdraw the staker buffer)"); }
  { const t = await mkLaunch(params, { bufferAuth: (m) => deriveInsPool(IM, m, BUF_COOLDOWN, 0n, 1)[0] }); await expectFail("L1.buffer-pool-wrong-delay", t.ixs, t.signers, LERR.badBufferAuth, "bufferAuth = IM buffer pool with delay 0 instead of the launcher's 300"); }
  { const t = await mkLaunch(params, { bufferAuth: (m) => deriveInsPool(IM, m, BUF_COOLDOWN, BUF_DELAY, 0)[0] }); await expectFail("L1.insurance-pool-as-buffer", t.ixs, t.signers, LERR.badBufferAuth, "bufferAuth = the IM *insurance* pool PDA"); }
  { const t = await mkLaunch(params, { insuranceAuth: stranger.publicKey }); await expectFail("L1.insurance-auth-set", t.ixs, t.signers, LERR.badInsuranceAuth, "insuranceAuth nonzero while fronting is off"); }
  { const t = await mkLaunch({ ...params, mmBps: 200n }); await expectFail("L1.core-validates-params", t.ixs, t.signers, 103, "mmBps below the 5-slot envelope: Core CreateMarket (via CPI) rejects 103"); }
  // F5 (council r1 finding 5): oracleAuth is pinned at birth to the PDA of a named Toly OracleAdapter cfg (or a FeedRelay cfg when enabled)
  { const t = await mkLaunch(params, { oracleAuth: () => stranger.publicKey }); await expectFail("L1.oracle-auth-wallet", t.ixs, t.signers, LERR.badAdapter, "oracleAuth = a wallet (could push any price before/without Activate)"); }
  { const other = Keypair.generate().publicKey; const t = await mkLaunch(params, { oracleAuth: () => deriveOracleAuth(OA, other)[0] }); await expectFail("L1.oracle-auth-other-cfg", t.ixs, t.signers, LERR.badAdapter, "oracleAuth = OA PDA of another adapter cfg than the one named at launch"); }
  { const t = await mkLaunch(params, { oracleClass: 1 }); await expectFail("L1.relay-class-off", t.ixs, t.signers, LERR.badAdapter, "oracle class 1 (FeedRelay) on a cfg without a FeedRelay program"); }
  const L = await mkLaunch(params);
  await send(L.ixs, L.signers);
  const MKT = L.mkt.kp.publicKey, REC = L.rec.kp.publicKey, SPLIT = L.split;
  const m0 = parseMarket(await acct(MKT)), r0 = parseMarketRecord(await acct(REC));
  check("L1.launch-birth", m0.rewardRecipient.equals(SPLIT) && m0.maxFrontBps === 0n && m0.tradeFeeBps === params.tradeFeeBps && m0.oracleAuth.equals(L.oracleAuth) && m0.dex.equals(DEX) && m0.statusName === "Active"
    && m0.bufferAuth !== null && m0.bufferAuth.equals(L.bufPool) && m0.insuranceAuth === null,
    `market ${MKT.toBase58()} id ${m0.marketId}: rewardRecipient = split PDA, oracleAuth = OA PDA ${L.oracleAuth.toBase58().slice(0, 8)}…, bufferAuth = IM buf_pool ${L.bufPool.toBase58().slice(0, 8)}…, insuranceAuth 0, maxFrontBps 0, Active`);
  check("L1.record", r0.market.equals(MKT) && r0.creator.equals(creator.publicKey) && r0.marketId === m0.marketId && r0.protocolBps === PROTOCOL_BPS && r0.bufferBps === BUFFER_BPS && r0.lpBps === LP_BPS && r0.lpPortfolio.equals(PublicKey.default) && r0.cfg.equals(cfg.kp.publicKey) && r0.splitBump === L.bump && r0.verified === 0,
    `record ${REC.toBase58()}: protocolBps ${r0.protocolBps}, bufferBps ${r0.bufferBps} (snapshots), marketId ${r0.marketId}, verified ${r0.verified}`);
  check("L1.oracle-pinned-at-birth", r0.adapterCfg.equals(L.adp.publicKey) && r0.oracleClass === 0, `record.adapterCfg = ${r0.adapterCfg.toBase58().slice(0, 8)}… (want the launch's adapter cfg ${L.adp.publicKey.toBase58().slice(0, 8)}…), oracleClass ${r0.oracleClass}`);
  { const recInfo = await conn.getAccountInfo(REC, "confirmed");
    const ours = isOurMarket({ recordOwner: recInfo!.owner, recordData: recInfo!.data as Buffer, market: MKT, launcherId: LP, canonicalCfgs: [cfg.kp.publicKey] });
    const foreign = isOurMarket({ recordOwner: recInfo!.owner, recordData: recInfo!.data as Buffer, market: MKT, launcherId: LP, canonicalCfgs: [Keypair.generate().publicKey] });
    check("L1.client-labels-ours", ours.ours && !foreign.ours, `isOurMarket: canonical cfg -> ${ours.ours}; same record vs another canonical list -> ${foreign.ours} (${foreign.why})`); }
  check("L1.cfg-count", parseLauncherCfg(await acct(cfg.kp.publicKey)).marketCount === 1n, "cfg.marketCount == 1");

  // ---------------- A: Activate (oracle = Toly's adapter for THIS market with an allowed feed owner; buffer = initialized IM pool)
  const actIx = (adapterCfg: PublicKey, o: { rec?: PublicKey; mkt?: PublicKey; cfgKey?: PublicKey; pool?: PublicKey } = {}) =>
    activate(LP, { cfg: o.cfgKey ?? cfg.kp.publicKey, record: o.rec ?? REC, market: o.mkt ?? MKT, adapterCfg, bufPool: o.pool ?? L.bufPool });
  await send(await adapterIxs(L.adp, MKT), [L.adp]);
  await expectFail("A0.pool-not-created", [actIx(L.adp.publicKey)], [], LERR.badBufferAuth, "Activate before Toly's IM InitPool created the buffer pool");
  await send([poolIx(MKT)], []);
  const pool0 = parseInsPool(await acct(L.bufPool));
  check("A0.pool-created", pool0.poolKind === 1 && pool0.market.equals(MKT) && pool0.marketId === m0.marketId && pool0.withdrawDelaySlots === BUF_DELAY, `IM buffer pool ${L.bufPool.toBase58().slice(0, 8)}… kind ${pool0.poolKind}, delay ${pool0.withdrawDelaySlots}, bound to market id ${pool0.marketId}`);
  await expectFail("A1.foreign-adapter", [actIx(TOLY_BTC_ADP)], [], LERR.badAdapter, "Activate with Toly's BTC adapter (bound to another market)");
  await send([actIx(L.adp.publicKey)], []);
  const rA = parseMarketRecord(await acct(REC));
  check("A2.activated", rA.verified === 1 && rA.adapterCfg.equals(L.adp.publicKey), `record verified ${rA.verified}, adapterCfg ${rA.adapterCfg.toBase58().slice(0, 8)}…`);
  await expectFail("A3.activate-twice", [actIx(L.adp.publicKey)], [], LERR.alreadyActive, "second Activate");
  { // a launcher whose feed allowlist does not hold the Pyth owner: its market can never be verified
    const cfg2 = await newProgAcct(LP, LAUNCHER_CFG_SIZE);
    await send([cfg2.ix, initIx(cfg2.kp.publicKey, { feedOwners: [stranger.publicKey] })], [cfg2.kp]);
    const L2 = await mkLaunch(params, { cfgKey: cfg2.kp.publicKey });
    await send(L2.ixs, L2.signers);
    await send([...(await adapterIxs(L2.adp, L2.mkt.kp.publicKey)), poolIx(L2.mkt.kp.publicKey)], [L2.adp]);
    await expectFail("A4.feed-owner-not-allowed", [actIx(L2.adp.publicKey, { cfgKey: cfg2.kp.publicKey, rec: L2.rec.kp.publicKey, mkt: L2.mkt.kp.publicKey, pool: L2.bufPool })], [], LERR.feedNotAllowed, "adapter feed owner (Pyth receiver) not on this launcher's allowlist");
  }

  // token accounts: protocol + creator destinations, user funding
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const protoTok = await tokFor(protocolOwner.publicKey), creatorTok = await tokFor(creator.publicKey), strangerTok = await tokFor(stranger.publicKey);
  const bufTok = await tokFor(SPLIT); // the splitter's own transit account for the buffer and LP shares
  const aliceTok = await tokFor(alice.publicKey), bobTok = await tokFor(bob.publicKey), carolTok = await tokFor(carol.publicKey);
  for (const t of [aliceTok, bobTok, carolTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const NOT_BOUND = Keypair.generate().publicKey; // any distinct account while no vault is bound
  const dIx = (protocolTok: PublicKey, cTok: PublicKey, bTok: PublicKey = bufTok, lpPfl: PublicKey = NOT_BOUND) => distribute(LP, { cfg: cfg.kp.publicKey, record: REC, percolator: P, dex: DEX, market: MKT, splitPda: SPLIT, mint: MINT, dexVault: VAULT, protocolTok, creatorTok: cTok, tokenProgram: TOKEN_PROGRAM_ID, bufTok: bTok, lpPortfolio: lpPfl });

  // ---------------- S: a staker (carol) takes first loss in Toly's buffer pool before any fee is earned
  const carolRec = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE), STAKE = 50_000_000n;
  await send([carolRec.ix, insDeposit(IM, V, { market: MKT, receipt: carolRec.kp.publicKey, owner: carol.publicKey, percolatorProgram: P, poolCooldownSlots: BUF_COOLDOWN, poolWithdrawDelaySlots: BUF_DELAY, poolKind: 1, sourceToken: carolTok, amount: STAKE, receiptSigner: true })], [carolRec.kp, carol]);
  const bufStart = parseMarket(await acct(MKT)).buffer, sharesStart = parseInsPool(await acct(L.bufPool)).totalShares;
  check("S0.staked", bufStart === STAKE && sharesStart > 0n, `carol staked ${STAKE} into the buffer pool: Market.buffer ${bufStart}, pool shares ${sharesStart}`);

  // ---------------- D0: nothing accrued yet
  await expectFail("D0.nothing-accrued", [dIx(protoTok, creatorTok)], [], LERR.nothingAccrued, "Distribute on a fresh market");

  // ---------------- T: users trade on the launched market (Core ops only, Toly's builders)
  const pA = await newProgAcct(P, PORTFOLIO_SIZE), pB = await newProgAcct(P, PORTFOLIO_SIZE);
  await send([pA.ix, initPortfolio(P, { dex: DEX, portfolio: pA.kp.publicKey, owner: alice.publicKey }), pB.ix, initPortfolio(P, { dex: DEX, portfolio: pB.kp.publicKey, owner: bob.publicKey })], [pA.kp, alice, pB.kp, bob]);
  const DEP = 500_000_000n;
  await send([depositCollateral(P, V, { portfolio: pA.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: DEP }), depositCollateral(P, V, { portfolio: pB.kp.publicKey, depositor: bob.publicKey, sourceToken: bobTok, amount: DEP })], [alice, bob]);
  await conservation("T0.conservation-after-deposits");
  const QTY = 10_000_000n; // 10 units at $100 => $1000 notional; fee ceil(1000e6 * 10 / 1e4) = 1_000_000 per side
  const fee = (q: bigint, mark: bigint, bps: bigint) => { const n = (q * mark + 999_999n) / 1_000_000n; return (n * bps + 9_999n) / 10_000n; };
  const eqOf = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return f.capital + f.totalLockedMm; }; // free + locked collateral (a trade moves margin into lockedMm)
  const capBefore = (await eqOf(pA.kp.publicKey)) + (await eqOf(pB.kp.publicKey));
  await send([trade(P, { dex: DEX, market: MKT, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: QTY })], [alice, bob]);
  const m1 = parseMarket(await acct(MKT));
  const want1 = 2n * fee(QTY, m0.markPrice, params.tradeFeeBps);
  const capAfter = (await eqOf(pA.kp.publicKey)) + (await eqOf(pB.kp.publicKey));
  check("T1.open-fee-accrued", m1.rewardAccrued === want1 && capBefore - capAfter === want1 && m1.oiLong === QTY && m1.oiShort === QTY,
    `alice long / bob short ${QTY} at ${m0.markPrice}: rewardAccrued ${m1.rewardAccrued} == 2 x ceil fee ${want1}; capital+lockedMm -${capBefore - capAfter}`);
  // the creator cannot claim directly: only the immutable rewardRecipient (our PDA) may sign Core op 21
  await expectFail("T2.direct-claim-refused", [claimReward(P, V, { market: MKT, rewardAuth: creator.publicKey, destToken: creatorTok, amount: 0n })], [creator], 102, "creator signs Core ClaimReward on the launched market");
  // the oracle is Toly's adapter (oracleAuth = its PDA): a permissionless crank moves the mark toward the feed, clamped by Core
  await send([adapterCrank(OA, { cfg: L.adp.publicKey, market: MKT, feed: FEED, percolator: P })], []);
  const newPrice = parseMarket(await acct(MKT)).markPrice;
  check("T3.adapter-crank", newPrice > m0.markPrice && newPrice <= (m0.markPrice * 10_050n) / 10_000n, `Toly adapter crank (feed far above): mark ${m0.markPrice} -> ${newPrice} (<= +${params.maxMoveBps} bps clamp)`);
  await conservation("T4.conservation-after-trade");

  // ---------------- D1: wrong destinations refused
  await expectFail("D1.protocol-slot-wrong-owner", [dIx(strangerTok, creatorTok)], [], LERR.badDestination, "protocol share to a token account not owned by protocolOwner");
  await expectFail("D1.creator-slot-wrong-owner", [dIx(protoTok, strangerTok)], [], LERR.badDestination, "creator share to a token account not owned by the creator");
  await expectFail("D1.swapped-destinations", [dIx(creatorTok, protoTok)], [], LERR.badDestination, "protocol and creator destinations swapped");
  await expectFail("D1.buffer-transit-wrong-owner", [dIx(protoTok, creatorTok, strangerTok)], [], LERR.badDestination, "buffer transit account not owned by the split PDA");

  // ---------------- E: F3 (council r1 finding 3): Distribute BEFORE any vault is bound. The creator (who may run it) gets only its
  // own 36%; the LP 32% stays held in Core (rewardAccrued, claimable only by the split PDA) and is counted in record.heldLp.
  await sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: 50_000_000 })), [funder], { commitment: "confirmed" });
  const A = parseMarket(await acct(MKT)).rewardAccrued;
  const wantP = (A * PROTOCOL_BPS) / 10_000n, wantB = (A * BUFFER_BPS) / 10_000n, wantL = (A * LP_BPS) / 10_000n, wantC = A - wantP - wantB - wantL;
  const e0 = { p: await tokBal(protoTok), c: await tokBal(creatorTok), bt: await tokBal(bufTok), d: parseDex(await acct(DEX)), buf: parseMarket(await acct(MKT)).buffer };
  { const err = await trySendFrom(creator, [dIx(protoTok, creatorTok)]); // the creator itself runs (and pays for) it, before anyone binds a vault
    const e1 = { p: await tokBal(protoTok), c: await tokBal(creatorTok), bt: await tokBal(bufTok), d: parseDex(await acct(DEX)), buf: parseMarket(await acct(MKT)).buffer };
    const mE = parseMarket(await acct(MKT)), rE = parseMarketRecord(await acct(REC));
    check("E1.creator-gets-only-its-share", err === null && e1.c - e0.c === wantC && e1.p - e0.p === wantP && e1.buf - e0.buf === wantB && e1.bt === e0.bt,
      err ? `Distribute refused: ${err}` : `accrued ${A}, no vault bound: creator +${e1.c - e0.c} (want ${wantC} = 36%, NOT 68%), protocol +${e1.p - e0.p} (want ${wantP}), buffer +${e1.buf - e0.buf} (want ${wantB})`);
    check("E1.lp-leg-held-in-core", mE.rewardAccrued === wantL && rE.heldLp === wantL && rE.cumLp === 0n && rE.cumCreator === wantC && rE.cumProtocol === wantP && rE.cumBuffer === wantB,
      `rewardAccrued ${mE.rewardAccrued} == record.heldLp ${rE.heldLp} == floor(A*${LP_BPS}/1e4) ${wantL}; counters p ${rE.cumProtocol} b ${rE.cumBuffer} c ${rE.cumCreator} lp ${rE.cumLp}`); }
  await conservation("E1.conservation");
  await expectFail("E2.held-not-redistributed", [dIx(protoTok, creatorTok)], [], LERR.nothingAccrued, "Distribute again, nothing new and no vault: the held LP leg is not split again");

  // ---------------- V: Toly's PercolatorVault for THIS market (allowedMarkets is immutable, so it is created after the launch), bound as LP-fee destination
  const tokFor0 = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const mkPv = async (marketIds: bigint[], o: { lockupSlots?: bigint; depositCap?: bigint } = {}) => {
    const vault = await newProgAcct(PVP, PV_VAULT_SIZE), pfl = await newProgAcct(P, PV_PORTFOLIO_SIZE);
    const [auth] = deriveVaultAuthority(PVP, vault.kp.publicKey); const feeTok = await tokFor0(auth);
    await send([vault.ix, pfl.ix, pvInitVault(PVP, { vault: vault.kp.publicKey, payer: funder.publicKey, dex: DEX, vaultPortfolio: pfl.kp.publicKey, vaultFeeTok: feeTok,
      percolatorProgram: P, matcherProgram: OAM, lockupSlots: o.lockupSlots ?? LP_LOCKUP, depositCap: o.depositCap ?? 0n, minDeposit: 1_000_000n, allowedMarketIds: marketIds, withdrawDelaySlots: 0n })], [vault.kp, pfl.kp]);
    return { vault: vault.kp.publicKey, pfl: pfl.kp.publicKey };
  };
  const bvIx = (pv: { vault: PublicKey; pfl: PublicKey }, signer: PublicKey = protocolOwner.publicKey, pfl = pv.pfl) => bindVault(LP, { cfg: cfg.kp.publicKey, record: REC, market: MKT, vault: pv.vault, vaultPortfolio: pfl, protocolOwner: signer });
  for (const k of [protocolOwner, creator]) await sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 50_000_000 })), [funder], { commitment: "confirmed" });
  const PVx = await mkPv([m0.marketId + 1000n]); // lists another market id only
  await expectFail("V0.vault-not-listing-market", [bvIx(PVx)], [protocolOwner], LERR.badVault, "PercolatorVault whose immutable allowedMarkets lacks this market");
  const PV = await mkPv([m0.marketId]);                                 // the protocol's vault: public, lockup >= minLpLockup
  const PVz = await mkPv([m0.marketId], { lockupSlots: 0n });           // a stranger's zero-lockup vault (same-slot skim, finding 4)
  const PVpriv = await mkPv([m0.marketId], { depositCap: 1_000_000n }); // a private vault (depositCap = its own deposit only)
  await expectFail("V0.portfolio-not-vaults", [bvIx(PV, protocolOwner.publicKey, PVx.pfl)], [protocolOwner], LERR.badVault, "portfolio of another vault");
  // F1 (council r1 finding 1): BindVault needs protocolOwner's signature; a stranger or the creator cannot pre-empt it
  await expectFail("V0.bind-by-stranger", [bvIx(PVz, stranger.publicKey)], [stranger], LERR.notAuthorized, "a stranger binds his own zero-lockup vault first (signing only for himself)");
  await expectFail("V0.bind-by-creator", [bvIx(PVpriv, creator.publicKey)], [creator], LERR.notAuthorized, "the creator binds his own private vault");
  await expectFail("V0.private-vault", [bvIx(PVpriv)], [protocolOwner], LERR.badVault, "protocolOwner binds a vault with depositCap > 0 (private)");
  await expectFail("V0.zero-lockup-vault", [bvIx(PVz)], [protocolOwner], LERR.badVault, `protocolOwner binds a vault with lockupSlots 0 < minLpLockup ${LP_LOCKUP}`);
  { const err = await trySend([bvIx(PV)], [protocolOwner]);
    check("V1.bound-by-protocol", err === null && parseMarketRecord(await acct(REC)).lpPortfolio.equals(PV.pfl), err ? `protocolOwner BindVault refused: ${err}` : `record.lpPortfolio = protocol's vault portfolio ${PV.pfl.toBase58().slice(0, 8)}… (lockup ${LP_LOCKUP}, public)`); }
  await expectFail("V1.bind-twice", [bvIx(PV)], [protocolOwner], LERR.vaultAlreadyBound, "second BindVault");
  // whatever vault the program let through is the one the rest of the run uses (on the v3 ELF: the stranger's)
  const boundPfl = parseMarketRecord(await acct(REC)).lpPortfolio;
  const BV = [PV, PVz, PVpriv].find((x) => x.pfl.equals(boundPfl)) ?? PV;
  const dave = Keypair.generate(); const daveTok = await tokFor0(dave.publicKey);
  await mintTo(conn, funder, MINT, daveTok, funder, 100_000_000n, [], { commitment: "confirmed" });
  const daveRec = await newProgAcct(PVP, PV_RECEIPT_SIZE), LP_DEP = 20_000_000n;
  await send([daveRec.ix, pvDeposit(PVP, V, { vault: BV.vault, receipt: daveRec.kp.publicKey, owner: dave.publicKey, vaultPortfolio: BV.pfl, percolatorProgram: P, sourceToken: daveTok, amount: LP_DEP, receiptSigner: true })], [daveRec.kp, dave]);
  const pvShares0 = parsePvVault(await acct(BV.vault)).totalShares, pvCap0 = parsePortfolio(await acct(BV.pfl)).capital;
  check("V2.lp-deposited", pvCap0 === LP_DEP && pvShares0 > 0n, `dave deposited ${LP_DEP} into the bound vault: portfolio capital ${pvCap0}, shares ${pvShares0}`);

  // ---------------- T5: more trading (new fees), with the held LP leg still in Core
  await send([
    refreshLeg(P, { dex: DEX, market: MKT, portfolio: pA.kp.publicKey }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: pB.kp.publicKey }),
    trade(P, { dex: DEX, market: MKT, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: QTY }),
  ], [alice, bob]);
  const heldNow = parseMarketRecord(await acct(REC)).heldLp;
  const A2 = parseMarket(await acct(MKT)).rewardAccrued - heldNow;
  check("T5.second-fees", A2 > 0n, `new accrual ${A2} on top of held LP ${heldNow}`);

  // ---------------- SK: F4 (council r1 finding 4): same-slot deposit -> Distribute -> withdraw skim of the LP donation, in ONE transaction
  { const eve = Keypair.generate(); const eveTok = await tokFor0(eve.publicKey); const EVE_DEP = 80_000_000n;
    await mintTo(conn, funder, MINT, eveTok, funder, EVE_DEP, [], { commitment: "confirmed" });
    const eveRec = await newProgAcct(PVP, PV_RECEIPT_SIZE);
    const vv = parsePvVault(await acct(BV.vault)), cap = parsePortfolio(await acct(BV.pfl)).capital;
    const eveShares = (EVE_DEP * vv.totalShares) / cap; // shares her deposit mints (flat vault: NAV = capital)
    const err = await trySend([eveRec.ix,
      pvDeposit(PVP, V, { vault: BV.vault, receipt: eveRec.kp.publicKey, owner: eve.publicKey, vaultPortfolio: BV.pfl, percolatorProgram: P, sourceToken: eveTok, amount: EVE_DEP, receiptSigner: true }),
      dIx(protoTok, creatorTok, bufTok, BV.pfl),
      pvWithdraw(PVP, V, { vault: BV.vault, receipt: eveRec.kp.publicKey, owner: eve.publicKey, vaultPortfolio: BV.pfl, percolatorProgram: P, destToken: eveTok, burnShares: eveShares })], [eveRec.kp, eve]);
    const eveEnd = await tokBal(eveTok);
    const m = err ? /custom program error: 0x([0-9a-f]+)/i.exec(err) : null; const code = m ? parseInt(m[1], 16) : null;
    check("SK.same-slot-skim-refused", err !== null && code === PV_LOCKUP_ACTIVE && eveEnd === EVE_DEP,
      err ? `eve's deposit+Distribute+withdraw tx refused with ${code ?? err.slice(0, 120)} (want ${PV_LOCKUP_ACTIVE} lockupActive, Toly PV:1393); eve still holds ${eveEnd}` : `SKIM LANDED: eve deposited ${EVE_DEP}, withdrew in the same slot, now holds ${eveEnd} (profit ${eveEnd - EVE_DEP} taken from the LP donation)`); }

  // ---------------- D1 (bound): the LP share only to the bound portfolio
  await expectFail("D1.lp-portfolio-not-bound", [dIx(protoTok, creatorTok, bufTok, PVx.pfl)], [], LERR.badVault, "LP share to a portfolio other than the bound vault's");

  // ---------------- D2: permissionless distribute (stranger pays): exact 4-way split of the new accrual + release of the held LP leg
  const before = { p: await tokBal(protoTok), c: await tokBal(creatorTok), bt: await tokBal(bufTok), d: parseDex(await acct(DEX)), vault: await tokBal(VAULT), buf: parseMarket(await acct(MKT)).buffer, lp: parsePortfolio(await acct(BV.pfl)).capital };
  const held2 = parseMarketRecord(await acct(REC)).heldLp, A2b = parseMarket(await acct(MKT)).rewardAccrued - held2;
  const err2 = await trySendFrom(stranger, [dIx(protoTok, creatorTok, bufTok, BV.pfl)]);
  const after = { p: await tokBal(protoTok), c: await tokBal(creatorTok), bt: await tokBal(bufTok), d: parseDex(await acct(DEX)), vault: await tokBal(VAULT), buf: parseMarket(await acct(MKT)).buffer, lp: parsePortfolio(await acct(BV.pfl)).capital };
  const wP2 = (A2b * PROTOCOL_BPS) / 10_000n, wB2 = (A2b * BUFFER_BPS) / 10_000n, wL2 = (A2b * LP_BPS) / 10_000n, wC2 = A2b - wP2 - wB2 - wL2;
  const m2 = parseMarket(await acct(MKT)), r2 = parseMarketRecord(await acct(REC));
  check("D2.split-exact", err2 === null && after.p - before.p === wP2 && after.c - before.c === wC2 && after.buf - before.buf === wB2 && after.lp - before.lp === held2 + wL2 && after.bt === before.bt,
    err2 ? `Distribute refused: ${err2}` : `new ${A2b}: protocol +${after.p - before.p} (want ${wP2}), buffer +${after.buf - before.buf} (want ${wB2}), vault LP +${after.lp - before.lp} (want held ${held2} + floor(A2*${LP_BPS}/1e4) ${wL2}), creator +${after.c - before.c} (want ${wC2}); transit ${before.bt}->${after.bt}`);
  check("D2.market-drained", m2.rewardAccrued === 0n && r2.heldLp === 0n && before.d.totalRewards - after.d.totalRewards === A2b + held2 && after.d.totalBuffer - before.d.totalBuffer === wB2 && after.d.totalCapital - before.d.totalCapital === held2 + wL2
    && before.vault - after.vault === wP2 + wC2 && before.d.vaultBalance - after.d.vaultBalance === wP2 + wC2,
    `rewardAccrued ${m2.rewardAccrued}, heldLp ${r2.heldLp}; Dex F -${before.d.totalRewards - after.d.totalRewards}, B +${after.d.totalBuffer - before.d.totalBuffer}, C +${after.d.totalCapital - before.d.totalCapital}, V -${before.d.vaultBalance - after.d.vaultBalance}, SPL vault -${before.vault - after.vault} (= protocol + creator)`);
  const totP = wantP + wP2, totB = wantB + wB2, totL = wantL + wL2, totC = wantC + wC2;
  check("D2.record-counters", r2.cumProtocol === totP && r2.cumBuffer === totB && r2.cumLp === totL && r2.cumCreator === totC && r2.distributions === 2n, `record cumProtocol ${r2.cumProtocol} (want ${totP}), cumBuffer ${r2.cumBuffer} (${totB}), cumLp ${r2.cumLp} (${totL}), cumCreator ${r2.cumCreator} (${totC}), distributions ${r2.distributions}`);
  { const sh = parseInsPool(await acct(L.bufPool)).totalShares;
    check("D2.staker-yield", sh === sharesStart && after.buf === bufStart + totB, `pool shares unchanged ${sh}; buffer ${bufStart} -> ${after.buf} (staker yield ${totB})`); }
  { const sh = parsePvVault(await acct(BV.vault)).totalShares;
    check("D2.lp-yield", sh === pvShares0 && after.lp === pvCap0 + totL, `vault shares unchanged ${sh}; vault capital ${pvCap0} -> ${after.lp} (LP yield ${totL}: both legs, the held one included; Toly pv_donation_attack_unprofitable case)`); }
  await conservation("D2.conservation-after-distribute");
  await expectFail("D2.repeat-nothing", [dIx(protoTok, creatorTok, bufTok, BV.pfl)], [], LERR.nothingAccrued, "second Distribute with nothing new accrued");

  // ---------------- D3: dust: protocol share floors to 0 -> the zero share must be skipped (Core reads 0 as "all")
  const DUST_QTY = 1n; // notional ceil(1 * ~100.3e6 / 1e6) = 101 atoms -> fee ceil(101*10/1e4) = 1 per side -> accrued 2
  await send([
    refreshLeg(P, { dex: DEX, market: MKT, portfolio: pA.kp.publicKey }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: pB.kp.publicKey }),
    trade(P, { dex: DEX, market: MKT, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: DUST_QTY }),
  ], [alice, bob]);
  const Ad = parseMarket(await acct(MKT)).rewardAccrued;
  check("D3.dust-accrued", Ad === 2n * fee(DUST_QTY, newPrice, params.tradeFeeBps) && (Ad * PROTOCOL_BPS) / 10_000n === 0n && (Ad * BUFFER_BPS) / 10_000n === 0n && (Ad * LP_BPS) / 10_000n === 0n, `dust accrued ${Ad} atoms; protocol, buffer and LP shares floor to 0`);
  const bd = { p: await tokBal(protoTok), c: await tokBal(creatorTok) };
  const dustErr = await trySend([dIx(protoTok, creatorTok, bufTok, BV.pfl)], []);
  const ad = { p: await tokBal(protoTok), c: await tokBal(creatorTok) };
  const r3 = parseMarketRecord(await acct(REC));
  check("D3.dust-split", dustErr === null && ad.p === bd.p && ad.c - bd.c === Ad && parseMarket(await acct(MKT)).rewardAccrued === 0n && r3.cumProtocol === totP && r3.cumBuffer === totB && r3.cumLp === totL && r3.cumCreator === totC + Ad && r3.distributions === 3n,
    dustErr === null ? `protocol +${ad.p - bd.p} (want 0), creator +${ad.c - bd.c} (want ${Ad}); counters ${r3.cumProtocol}/${r3.cumCreator}/${r3.distributions}` : `Distribute REFUSED: ${dustErr}`);

  // ---------------- Z: whole-run conservation of the fee flow
  const totalFees = A + A2b + Ad, bufEnd = parseMarket(await acct(MKT)).buffer;
  const lpEnd = parsePortfolio(await acct(BV.pfl)).capital;
  const received = (await tokBal(protoTok)) + (await tokBal(creatorTok)) + (bufEnd - bufStart) + (lpEnd - pvCap0);
  check("Z.fees-conserved", received === totalFees && r3.cumProtocol + r3.cumBuffer + r3.cumLp + r3.cumCreator === totalFees && r3.heldLp === 0n, `fees accrued ${totalFees} == protocol+creator received + buffer + vault LP donated ${received} == record counters ${r3.cumProtocol + r3.cumBuffer + r3.cumLp + r3.cumCreator}; held ${r3.heldLp}`);
  await conservation("Z.conservation-end");

  // ---------------- R: F3 on a terminal market: a market launched, traded flat, wound down (stale oracle, permissionless Op 14) and RESOLVED.
  // Op 24 is refused after RESOLVED (VaultOps.lean:191), so the 12% buffer leg goes to the PROTOCOL; no vault, so the LP leg is held; the creator gets only its 36%.
  {
    const STALE = 20n;
    const R = await mkLaunch({ ...params, maxStaleness: STALE });
    await send(R.ixs, R.signers);
    const RMKT = R.mkt.kp.publicKey, RREC = R.rec.kp.publicKey;
    const fred = Keypair.generate(), gina = Keypair.generate(); const fredTok = await tokFor(fred.publicKey), ginaTok = await tokFor(gina.publicKey);
    for (const t of [fredTok, ginaTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
    const pF = await newProgAcct(P, PORTFOLIO_SIZE), pG = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pF.ix, initPortfolio(P, { dex: DEX, portfolio: pF.kp.publicKey, owner: fred.publicKey }), pG.ix, initPortfolio(P, { dex: DEX, portfolio: pG.kp.publicKey, owner: gina.publicKey }),
      depositCollateral(P, V, { portfolio: pF.kp.publicKey, depositor: fred.publicKey, sourceToken: fredTok, amount: DEP }), depositCollateral(P, V, { portfolio: pG.kp.publicKey, depositor: gina.publicKey, sourceToken: ginaTok, amount: DEP })], [pF.kp, fred, pG.kp, gina]);
    const rErr = await trySend([
      trade(P, { dex: DEX, market: RMKT, longPortfolio: pF.kp.publicKey, longOwner: fred.publicKey, shortPortfolio: pG.kp.publicKey, shortOwner: gina.publicKey, mode: TRADE_MODE.OPEN, qty: QTY }),
      trade(P, { dex: DEX, market: RMKT, longPortfolio: pF.kp.publicKey, longOwner: fred.publicKey, shortPortfolio: pG.kp.publicKey, shortOwner: gina.publicKey, mode: TRADE_MODE.CLOSE, qty: QTY }),
    ], [fred, gina]);
    const mo = parseMarket(await acct(RMKT));
    check("R0.traded-flat", rErr === null && mo.oiLong === 0n && mo.oiShort === 0n && mo.rewardAccrued > 0n, rErr ? `open+close refused: ${rErr}` : `open + close ${QTY}: OI ${mo.oiLong}/${mo.oiShort}, fees accrued ${mo.rewardAccrued}`);
    const lastOracle = BigInt(await conn.getSlot("confirmed")); // >= the market's lastOracleSlot (stamped at birth, SO:123; no crank since)
    for (let i = 0; i < 120 && BigInt(await conn.getSlot("confirmed")) <= lastOracle + STALE + 2n; i++) await new Promise((r) => setTimeout(r, 500));
    const wErr = await trySend([startWindDown(P, { market: RMKT }), resolveMarket(P, { dex: DEX, market: RMKT })], []);
    const mr = parseMarket(await acct(RMKT));
    check("R0.resolved", wErr === null && mr.statusName === "Resolved", wErr ? `wind-down/resolve refused: ${wErr}` : `stale oracle > ${STALE} slots: permissionless Op 14 + ResolveMarket -> ${mr.statusName}`);
    const Ar = mr.rewardAccrued;
    const rp = (Ar * PROTOCOL_BPS) / 10_000n, rb = (Ar * BUFFER_BPS) / 10_000n, rl = (Ar * LP_BPS) / 10_000n, rc = Ar - rp - rb - rl;
    const [rSplit] = deriveSplitPda(LP, RREC); const rBufTok = await tokFor(rSplit);
    const b0 = { p: await tokBal(protoTok), c: await tokBal(creatorTok), buf: mr.buffer };
    const dErr = await trySendFrom(creator, [distribute(LP, { cfg: cfg.kp.publicKey, record: RREC, percolator: P, dex: DEX, market: RMKT, splitPda: rSplit, mint: MINT, dexVault: VAULT,
      protocolTok: protoTok, creatorTok, tokenProgram: TOKEN_PROGRAM_ID, bufTok: rBufTok, lpPortfolio: NOT_BOUND })]);
    const b1 = { p: await tokBal(protoTok), c: await tokBal(creatorTok), buf: parseMarket(await acct(RMKT)).buffer };
    const rr = parseMarketRecord(await acct(RREC)), m3 = parseMarket(await acct(RMKT));
    check("R1.resolved-buffer-leg-to-protocol", dErr === null && b1.p - b0.p === rp + rb && b1.c - b0.c === rc && b1.buf === b0.buf && m3.rewardAccrued === rl && rr.heldLp === rl,
      dErr ? `Distribute refused: ${dErr}` : `RESOLVED, accrued ${Ar}: protocol +${b1.p - b0.p} (want 20% + the 12% buffer leg = ${rp + rb}), creator +${b1.c - b0.c} (want 36% = ${rc}), buffer +${b1.buf - b0.buf}, LP held ${rr.heldLp} (want ${rl})`);
    await conservation("R1.conservation");
  }

  const failed = rows.filter((x) => !x.ok).length;
  const res = { launcher: LP.toBase58(), cfg: cfg.kp.publicKey.toBase58(), market: MKT.toBase58(), record: REC.toBase58(), splitPda: SPLIT.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nLAUNCHER E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
