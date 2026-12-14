/**
 * L2 e2e (launcher v3): our Launcher + FeeSplitter companion next to Toly's deployed Lean stack (UNMODIFIED Core d8dee78) on a local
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
  deriveDexVault, initPortfolio, depositCollateral, trade, refreshLeg, claimReward, deriveOracleAuth, adapterInit, adapterCrank,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { pvInitVault, pvDeposit, parsePvVault, deriveVaultAuthority, PV_VAULT_SIZE, PV_RECEIPT_SIZE, PV_PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/percolator-vault.js";
import { deriveInsPool, insInitPool, insDeposit, parseInsPool, MODULE_INS_RECEIPT_SIZE } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import {
  LAUNCHER_CFG_SIZE, MARKET_RECORD_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, distribute, activate, bindVault,
  parseLauncherCfg, parseMarketRecord, LaunchParams,
} from "../client/launcher.js";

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
  // the feed Toly's own BTC market uses (Pyth PriceUpdateV2 on this simnet), read from his adapter cfg
  const tb = await acct(TOLY_BTC_ADP);
  const FEED_TYPE = tb[5], FEED = new PublicKey(tb.subarray(72, 104)), FEED_OWNER = new PublicKey(tb.subarray(128, 160)), FEED_ID = Buffer.from(tb.subarray(160, 192));
  console.log(`feed ${FEED.toBase58()} type ${FEED_TYPE} owner ${FEED_OWNER.toBase58()} (from Toly's BTC adapter ${TOLY_BTC_ADP.toBase58()})`);
  const initIx = (cfgKey: PublicKey, o: Partial<{ protocolBps: bigint; bufferBps: bigint; lpBps: bigint; feedOwners: PublicKey[]; owner: PublicKey }> = {}) => initLauncher(LP, {
    cfg: cfgKey, percolator: P, dex: DEX, protocolOwner: o.owner ?? protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: o.protocolBps ?? PROTOCOL_BPS, bufferBps: o.bufferBps ?? BUFFER_BPS, lpBps: o.lpBps ?? LP_BPS, minTradeFeeBps: MIN_FEE, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY,
    feedOwners: o.feedOwners ?? [FEED_OWNER] });
  { const bad = await newProgAcct(LP, LAUNCHER_CFG_SIZE); await expectFail("L0.bps-sum-over-100pct", [bad.ix, initIx(bad.kp.publicKey, { protocolBps: 9500n, bufferBps: 600n, lpBps: 0n })], [bad.kp], LERR.badParams, "protocolBps 9500 + bufferBps 600 > 10000"); }
  { const bad = await newProgAcct(LP, LAUNCHER_CFG_SIZE); await expectFail("L0.lp-bps-over-100pct", [bad.ix, initIx(bad.kp.publicKey, { lpBps: 6801n })], [bad.kp], LERR.badParams, "protocol 2000 + buffer 1200 + lp 6801 > 10000"); }
  const cfg = await newProgAcct(LP, LAUNCHER_CFG_SIZE);
  await send([cfg.ix, initIx(cfg.kp.publicKey)], [cfg.kp]);
  const c = parseLauncherCfg(await acct(cfg.kp.publicKey));
  check("L0.init", c.version === 3 && c.lpBps === LP_BPS && c.percolatorVault.equals(PVP) && c.dex.equals(DEX) && c.percolator.equals(P) && c.quoteMint.equals(MINT) && c.protocolOwner.equals(protocolOwner.publicKey) && c.protocolBps === PROTOCOL_BPS && c.bufferBps === BUFFER_BPS && c.minTradeFeeBps === MIN_FEE
    && c.insuranceModule.equals(IM) && c.oracleAdapter.equals(OA) && c.bufCooldown === BUF_COOLDOWN && c.bufDelay === BUF_DELAY && c.feedOwners[0].equals(FEED_OWNER),
    `cfg ${cfg.kp.publicKey.toBase58()} v${c.version}: protocolBps ${c.protocolBps}, bufferBps ${c.bufferBps}, minTradeFeeBps ${c.minTradeFeeBps}, IM/OA pinned, buffer pool cooldown ${c.bufCooldown} delay ${c.bufDelay}`);
  // accountAlreadyInitialized is a builtin ProgramError (not a custom code): check refused + cfg unchanged
  { let landed = true; try { await send([initIx(cfg.kp.publicKey, { owner: stranger.publicKey, protocolBps: 0n })], [cfg.kp]); } catch { landed = false; }
    const c2 = parseLauncherCfg(await acct(cfg.kp.publicKey));
    check("L0.reinit-refused", !landed && c2.protocolOwner.equals(protocolOwner.publicKey) && c2.protocolBps === PROTOCOL_BPS, `second InitLauncher ${landed ? "LANDED" : "refused"}; cfg unchanged`); }

  // ---------------- L1: LaunchMarket
  const params: LaunchParams = {
    initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n,
    maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n,
  };
  type LOpts = { badSplit?: boolean; bufferAuth?: (mkt: PublicKey) => PublicKey; insuranceAuth?: PublicKey; cfgKey?: PublicKey };
  const mkLaunch = async (p: LaunchParams, opts: LOpts = {}) => {
    const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [splitPda, sBump] = opts.badSplit ? deriveSplitPda(LP, stranger.publicKey) : [split, bump];
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [oracleAuth] = deriveOracleAuth(OA, adp.publicKey);
    const bufferAuth = opts.bufferAuth ? opts.bufferAuth(mkt.kp.publicKey) : bufPool;
    const ixs = [rec.ix, mkt.ix, launchMarket(LP, { cfg: opts.cfgKey ?? cfg.kp.publicKey, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda, bump: sBump, bufBump, params: { ...p, bufferAuth, insuranceAuth: opts.insuranceAuth } })];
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
  const L = await mkLaunch(params);
  await send(L.ixs, L.signers);
  const MKT = L.mkt.kp.publicKey, REC = L.rec.kp.publicKey, SPLIT = L.split;
  const m0 = parseMarket(await acct(MKT)), r0 = parseMarketRecord(await acct(REC));
  check("L1.launch-birth", m0.rewardRecipient.equals(SPLIT) && m0.maxFrontBps === 0n && m0.tradeFeeBps === params.tradeFeeBps && m0.oracleAuth.equals(L.oracleAuth) && m0.dex.equals(DEX) && m0.statusName === "Active"
    && m0.bufferAuth !== null && m0.bufferAuth.equals(L.bufPool) && m0.insuranceAuth === null,
    `market ${MKT.toBase58()} id ${m0.marketId}: rewardRecipient = split PDA, oracleAuth = OA PDA ${L.oracleAuth.toBase58().slice(0, 8)}…, bufferAuth = IM buf_pool ${L.bufPool.toBase58().slice(0, 8)}…, insuranceAuth 0, maxFrontBps 0, Active`);
  check("L1.record", r0.market.equals(MKT) && r0.creator.equals(creator.publicKey) && r0.marketId === m0.marketId && r0.protocolBps === PROTOCOL_BPS && r0.bufferBps === BUFFER_BPS && r0.lpBps === LP_BPS && r0.lpPortfolio.equals(PublicKey.default) && r0.cfg.equals(cfg.kp.publicKey) && r0.splitBump === L.bump && r0.verified === 0,
    `record ${REC.toBase58()}: protocolBps ${r0.protocolBps}, bufferBps ${r0.bufferBps} (snapshots), marketId ${r0.marketId}, verified ${r0.verified}`);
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

  // ---------------- V: Toly's PercolatorVault for THIS market (allowedMarkets is immutable, so it is created after the launch), bound as LP-fee destination
  const tokFor0 = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const mkPv = async (marketIds: bigint[]) => {
    const vault = await newProgAcct(PVP, PV_VAULT_SIZE), pfl = await newProgAcct(P, PV_PORTFOLIO_SIZE);
    const [auth] = deriveVaultAuthority(PVP, vault.kp.publicKey); const feeTok = await tokFor0(auth);
    await send([vault.ix, pfl.ix, pvInitVault(PVP, { vault: vault.kp.publicKey, payer: funder.publicKey, dex: DEX, vaultPortfolio: pfl.kp.publicKey, vaultFeeTok: feeTok,
      percolatorProgram: P, matcherProgram: OAM, lockupSlots: 0n, depositCap: 0n, minDeposit: 1_000_000n, allowedMarketIds: marketIds, withdrawDelaySlots: 0n })], [vault.kp, pfl.kp]);
    return { vault: vault.kp.publicKey, pfl: pfl.kp.publicKey };
  };
  const bvIx = (pv: { vault: PublicKey; pfl: PublicKey }, pfl = pv.pfl) => bindVault(LP, { cfg: cfg.kp.publicKey, record: REC, market: MKT, vault: pv.vault, vaultPortfolio: pfl });
  const PVx = await mkPv([m0.marketId + 1000n]); // lists another market id only
  await expectFail("V0.vault-not-listing-market", [bvIx(PVx)], [], LERR.badVault, "PercolatorVault whose immutable allowedMarkets lacks this market");
  const PV = await mkPv([m0.marketId]);
  await expectFail("V0.portfolio-not-vaults", [bvIx(PV, PVx.pfl)], [], LERR.badVault, "portfolio of another vault");
  await send([bvIx(PV)], []);
  check("V1.bound", parseMarketRecord(await acct(REC)).lpPortfolio.equals(PV.pfl) && parsePvVault(await acct(PV.vault)).allowedMarketIds[0] === m0.marketId, `record.lpPortfolio = vault portfolio ${PV.pfl.toBase58().slice(0, 8)}…`);
  await expectFail("V1.bind-twice", [bvIx(PV)], [], LERR.vaultAlreadyBound, "second BindVault");
  const dave = Keypair.generate(); const daveTok = await tokFor0(dave.publicKey);
  await mintTo(conn, funder, MINT, daveTok, funder, 100_000_000n, [], { commitment: "confirmed" });
  const daveRec = await newProgAcct(PVP, PV_RECEIPT_SIZE), LP_DEP = 20_000_000n;
  await send([daveRec.ix, pvDeposit(PVP, V, { vault: PV.vault, receipt: daveRec.kp.publicKey, owner: dave.publicKey, vaultPortfolio: PV.pfl, percolatorProgram: P, sourceToken: daveTok, amount: LP_DEP, receiptSigner: true })], [daveRec.kp, dave]);
  const pvShares0 = parsePvVault(await acct(PV.vault)).totalShares, pvCap0 = parsePortfolio(await acct(PV.pfl)).capital;
  check("V2.lp-deposited", pvCap0 === LP_DEP && pvShares0 > 0n, `dave deposited ${LP_DEP} into Toly's vault: portfolio capital ${pvCap0}, shares ${pvShares0}`);

  // token accounts: protocol + creator destinations, user funding
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const protoTok = await tokFor(protocolOwner.publicKey), creatorTok = await tokFor(creator.publicKey), strangerTok = await tokFor(stranger.publicKey);
  const bufTok = await tokFor(SPLIT); // the splitter's own transit account for the buffer share
  const aliceTok = await tokFor(alice.publicKey), bobTok = await tokFor(bob.publicKey), carolTok = await tokFor(carol.publicKey);
  for (const t of [aliceTok, bobTok, carolTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const dIx = (protocolTok: PublicKey, cTok: PublicKey, bTok: PublicKey = bufTok, lpPfl: PublicKey = PV.pfl) => distribute(LP, { cfg: cfg.kp.publicKey, record: REC, percolator: P, dex: DEX, market: MKT, splitPda: SPLIT, mint: MINT, dexVault: VAULT, protocolTok, creatorTok: cTok, tokenProgram: TOKEN_PROGRAM_ID, bufTok: bTok, lpPortfolio: lpPfl });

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
  await expectFail("D1.lp-portfolio-not-bound", [dIx(protoTok, creatorTok, bufTok, PVx.pfl)], [], LERR.badVault, "LP share to a portfolio other than the bound vault's");
  await expectFail("D1.buffer-transit-wrong-owner", [dIx(protoTok, creatorTok, strangerTok)], [], LERR.badDestination, "buffer transit account not owned by the split PDA");

  // ---------------- D2: permissionless distribute (stranger pays), exact 3-way split, buffer donation, conservation
  const before = { p: await tokBal(protoTok), c: await tokBal(creatorTok), bt: await tokBal(bufTok), d: parseDex(await acct(DEX)), vault: await tokBal(VAULT), buf: parseMarket(await acct(MKT)).buffer, lp: parsePortfolio(await acct(PV.pfl)).capital };
  const A = parseMarket(await acct(MKT)).rewardAccrued;
  await sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: stranger.publicKey, lamports: 50_000_000 })), [funder], { commitment: "confirmed" });
  await sendAndConfirmTransaction(conn, new Transaction().add(dIx(protoTok, creatorTok)), [stranger], { commitment: "confirmed" });
  const after = { p: await tokBal(protoTok), c: await tokBal(creatorTok), bt: await tokBal(bufTok), d: parseDex(await acct(DEX)), vault: await tokBal(VAULT), buf: parseMarket(await acct(MKT)).buffer, lp: parsePortfolio(await acct(PV.pfl)).capital };
  const wantP = (A * PROTOCOL_BPS) / 10_000n, wantB = (A * BUFFER_BPS) / 10_000n, wantL = (A * LP_BPS) / 10_000n, wantC = A - wantP - wantB - wantL;
  const m2 = parseMarket(await acct(MKT)), r2 = parseMarketRecord(await acct(REC));
  check("D2.split-exact", after.p - before.p === wantP && after.c - before.c === wantC && after.buf - before.buf === wantB && after.lp - before.lp === wantL && after.bt === before.bt,
    `accrued ${A}: protocol +${after.p - before.p} (want ${wantP}), buffer +${after.buf - before.buf} (want ${wantB}), vault LP +${after.lp - before.lp} (want floor(A*${LP_BPS}/1e4) = ${wantL}), creator +${after.c - before.c} (want ${wantC}); transit ${before.bt}->${after.bt}`);
  check("D2.market-drained", m2.rewardAccrued === 0n && before.d.totalRewards - after.d.totalRewards === A && after.d.totalBuffer - before.d.totalBuffer === wantB && after.d.totalCapital - before.d.totalCapital === wantL
    && before.vault - after.vault === wantP + wantC && before.d.vaultBalance - after.d.vaultBalance === wantP + wantC,
    `rewardAccrued 0; Dex F -${before.d.totalRewards - after.d.totalRewards}, B +${after.d.totalBuffer - before.d.totalBuffer}, C +${after.d.totalCapital - before.d.totalCapital}, V -${before.d.vaultBalance - after.d.vaultBalance}, SPL vault -${before.vault - after.vault} (= protocol + creator)`);
  check("D2.record-counters", r2.cumProtocol === wantP && r2.cumBuffer === wantB && r2.cumLp === wantL && r2.cumCreator === wantC && r2.distributions === 1n, `record cumProtocol ${r2.cumProtocol}, cumBuffer ${r2.cumBuffer}, cumLp ${r2.cumLp}, cumCreator ${r2.cumCreator}, distributions ${r2.distributions}`);
  { const sh = parseInsPool(await acct(L.bufPool)).totalShares;
    check("D2.staker-yield", sh === sharesStart && after.buf === bufStart + wantB, `pool shares unchanged ${sh}; buffer per share ${bufStart}/${sh} -> ${after.buf}/${sh} (staker yield ${wantB})`); }
  { const sh = parsePvVault(await acct(PV.vault)).totalShares;
    check("D2.lp-yield", sh === pvShares0 && after.lp === pvCap0 + wantL, `vault shares unchanged ${sh}; vault capital ${pvCap0} -> ${after.lp} (LP yield ${wantL}, Toly pv_donation_attack_unprofitable case)`); }
  await conservation("D2.conservation-after-distribute");
  await expectFail("D2.repeat-nothing", [dIx(protoTok, creatorTok)], [], LERR.nothingAccrued, "second Distribute with nothing new accrued");

  // ---------------- D3: dust: protocol share floors to 0 -> the zero share must be skipped (Core reads 0 as "all")
  const DUST_QTY = 1n; // notional ceil(1 * ~100.3e6 / 1e6) = 101 atoms -> fee ceil(101*10/1e4) = 1 per side -> accrued 2
  await send([
    refreshLeg(P, { dex: DEX, market: MKT, portfolio: pA.kp.publicKey }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: pB.kp.publicKey }),
    trade(P, { dex: DEX, market: MKT, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: DUST_QTY }),
  ], [alice, bob]);
  const Ad = parseMarket(await acct(MKT)).rewardAccrued;
  check("D3.dust-accrued", Ad === 2n * fee(DUST_QTY, newPrice, params.tradeFeeBps) && (Ad * PROTOCOL_BPS) / 10_000n === 0n && (Ad * BUFFER_BPS) / 10_000n === 0n && (Ad * LP_BPS) / 10_000n === 0n, `dust accrued ${Ad} atoms; protocol, buffer and LP shares floor to 0`);
  const bd = { p: await tokBal(protoTok), c: await tokBal(creatorTok) };
  let dustLanded = true, dustErr = "";
  try { await send([dIx(protoTok, creatorTok)], []); } catch (e: any) { dustLanded = false; dustErr = String(e?.message ?? e).slice(0, 200); }
  const ad = { p: await tokBal(protoTok), c: await tokBal(creatorTok) };
  const r3 = parseMarketRecord(await acct(REC));
  check("D3.dust-split", dustLanded && ad.p === bd.p && ad.c - bd.c === Ad && parseMarket(await acct(MKT)).rewardAccrued === 0n && r3.cumProtocol === wantP && r3.cumBuffer === wantB && r3.cumLp === wantL && r3.cumCreator === wantC + Ad && r3.distributions === 2n,
    dustLanded ? `protocol +${ad.p - bd.p} (want 0), creator +${ad.c - bd.c} (want ${Ad}); counters ${r3.cumProtocol}/${r3.cumCreator}/${r3.distributions}` : `Distribute REFUSED: ${dustErr}`);

  // ---------------- Z: whole-run conservation of the fee flow
  const totalFees = A + Ad, bufEnd = parseMarket(await acct(MKT)).buffer;
  const lpEnd = parsePortfolio(await acct(PV.pfl)).capital;
  const received = (await tokBal(protoTok)) + (await tokBal(creatorTok)) + (bufEnd - bufStart) + (lpEnd - pvCap0);
  check("Z.fees-conserved", received === totalFees && r3.cumProtocol + r3.cumBuffer + r3.cumLp + r3.cumCreator === totalFees, `fees accrued ${totalFees} == protocol+creator received + buffer + vault LP donated ${received} == record counters ${r3.cumProtocol + r3.cumBuffer + r3.cumLp + r3.cumCreator}`);
  await conservation("Z.conservation-end");

  const failed = rows.filter((x) => !x.ok).length;
  const res = { launcher: LP.toBase58(), cfg: cfg.kp.publicKey.toBase58(), market: MKT.toBase58(), record: REC.toBase58(), splitPda: SPLIT.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nLAUNCHER E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
