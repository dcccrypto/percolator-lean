/**
 * L2 e2e (launcher v8, council lean-launcher-r4: Activate needs the Core mark within one clamp step of the registered feed (honest flow:
 * crank + Activate in one tx), Pyth push feeds only (U0/U1: Chainlink / Switchboard refused 1131), RefreshFeed re-attests (U8-U11), the
 * client label needs verified + live legs (L1, U4); the legs are the REAL Pyth push PDAs under the real push program with controlled
 * prices. Earlier: launcher v7, council lean-launcher-r3: our markets' Pyth legs are push-oracle PDAs registered in the cfg's FeedRegistry; rows FR*
 * (registry administration), U* (Unverify after a controller change / retirement), L0.drip-below-8-lockups, DR.capped-drip; the r3
 * finding rows that also run on the v6 ELF are in launcher-findings3-e2e.ts. Earlier: launcher v6; council lean-launcher-r2 rows O*, V0.empty-vault, ATK.jit, D2.drip, DR, LV, R1, L0.version/drip are
 * fail-first against the v5 ELF 39ac0ca2; council lean-launcher-r1 rows F1-F5 were fail-first against the v3 ELF 72a4a31a): our Launcher + FeeSplitter companion next to Toly's deployed Lean stack (UNMODIFIED, certified six ELFs: d8dee78 by default, the a653dcf set via e2e/e2e-on-core.sh; each run log names its set) on a local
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
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, MARKET_RECORD_SIZE_V5, MARKET_RECORD_SIZE_V3, LERR, deriveSplitPda, initLauncher, launchMarket, distribute, activate, bindVault,
  parseLauncherCfg, parseMarketRecord, LaunchParams, isOurMarket, oracleLegKeys,
  FEED_REGISTRY_SIZE, derivePushFeed, registerFeed, retireFeed, unverify, parseFeedRegistry, registryIndex,
  refreshFeed as refreshFeedIx, PYTH_PUSH_PROGRAM, PYTH_RECEIVER, LAUNCHER_VERSION,
} from "../client/launcher.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, readMockFeed } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { SYSVAR_CLOCK_PUBKEY } from "@solana/web3.js";
const PV_LOCKUP_ACTIVE = 501; // Toly PercolatorVault VErr.lockupActive (PercolatorVault.lean:67, :1393)

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault), OAM = new PublicKey(mani.oracleAmmMatcher);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg), TOLY_ETH_ADP = new PublicKey(mani.markets.ETH.adapterCfg);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const feedsOfCfg = async (cfgKey: PublicKey): Promise<Buffer[] | undefined> => { const d = await acct(cfgKey); return d && d.length > 192 ? Promise.all(oracleLegKeys(0, d).map((k) => acct(k))) : undefined; }; // v10 r7: live leg accounts for isOurMarket
const feedInfoOf = async (cfgKey: PublicKey): Promise<{ feedAccounts?: { key: PublicKey; owner: PublicKey; data: Buffer }[]; curTs?: bigint }> => { // v10 r8: legs as the chain reads them + cluster time
  const d = await acct(cfgKey); if (!d || d.length <= 192) return {}; const keys = oracleLegKeys(0, d); const infos = await Promise.all(keys.map((k) => conn.getAccountInfo(k, "confirmed")));
  const c = (await conn.getAccountInfo(new PublicKey("SysvarC1ock11111111111111111111111111111111"), "confirmed"))!.data as Buffer;
  return { feedAccounts: infos.map((i, j) => ({ key: keys[j], owner: i!.owner, data: i!.data as Buffer })), curTs: c.readBigInt64LE(32) }; };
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
/** expectFail without landing: the same tx is simulated (same program, same accounts), so a mutant that wrongly accepts
 *  it shows a FAIL row but does not change the state the later rows depend on (r2 LOW: NoVaultTerms aborted before SK). */
async function expectFailSim(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  const sim = await conn.simulateTransaction(new Transaction().add(...ixs), [funder, ...signers.filter((k) => !k.publicKey.equals(funder.publicKey))]);
  const err: any = sim.value.err;
  if (err === null) { check(id, false, `${why}: would LAND (simulated, not sent), expected error ${code}`); return; }
  const got = typeof err?.InstructionError?.[1]?.Custom === "number" ? err.InstructionError[1].Custom : null;
  check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + JSON.stringify(err).slice(0, 160)} (want ${code}; simulated)`);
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

/** the cluster Clock sysvar (slot, unix_timestamp): what the programs compare ages against */
async function clockNow() { const c = await acct(SYSVAR_CLOCK_PUBKEY); return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; }
/** re-post a mock Pyth PriceUpdateV2 (Toly's local fixture) at the same price with a fresh publish time (canonical age 60 s) */
async function refreshFeed(feed: PublicKey, priceE6?: bigint) {
  const ai = await conn.getAccountInfo(feed, "confirmed"); const b = ai!.data as Buffer; const m = readMockFeed(b); const { slot, ts } = await clockNow(); const px = priceE6 ?? m.priceE6;
  const d = mockPythBytes({ authority: new PublicKey(b.subarray(8, 40)), feedId: b.subarray(41, 73).toString("hex"), priceE6: px, confE6: (px * 4n) / 10_000n, publishTime: ts, postedSlot: slot - 1n });
  if (ai!.owner.equals(PYTH_RECEIVER)) await setRawAccount(feed, PYTH_RECEIVER, d); else await localSetFeed(conn, feed, d);
}
/** an arbitrary data account (surfpool cheatcode): e.g. a creator's own Custom FEED owned by a program he controls */
async function setRawAccount(key: PublicKey, owner: PublicKey, data: Buffer, lamports = 10_000_000) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
async function waitSlot(target: bigint) { for (let i = 0; i < 1200 && BigInt(await conn.getSlot("confirmed")) < target; i++) await new Promise((r) => setTimeout(r, 400)); }

async function main() {
  console.log(`launcher e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} launcher ${LP.toBase58()}`);

  // ---------------- C0: Core ELF on chain == Toly's certified mainnet bytes (no Core change)
  {
    const prog = await acct(P); const pd = new PublicKey(prog.subarray(4, 36)); const pdd = await acct(pd);
    const want = (process.env.UB_PINS ? JSON.parse(fs.readFileSync(process.env.UB_PINS, "utf8")).code.percolator : LEAN_CODE.percolator) as { len: number; sha256: string }; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    const tailZero = pdd.subarray(45 + want.len).every((x) => x === 0);
    check("C0.core-hash", sha === want.sha256 && tailZero, `on-chain Core programdata sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (the run's hash-gated pins file, Core ${process.env.CORE_LABEL ?? "d8dee78"}); tail zero ${tailZero}`);
  }
  await conservation("C1.conservation-start");

  // ---------------- L0: InitLauncher v2 on Toly's Dex, pinned to Toly's InsuranceModule + OracleAdapter
  const protocolOwner = Keypair.generate(), creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate();
  const stranger = Keypair.generate(), carol = Keypair.generate();
  const PROTOCOL_BPS = 2000n, BUFFER_BPS = 1200n, LP_BPS = 3200n, MIN_FEE = 5n; // = our Rust split v16_program.rs:1076-1091
  const LP_LOCKUP = 150n; // cfg.minLpLockup (F4)
  const LP_DRIP = 1200n;  // v7 cfg.lpDripSlots = 8 x minLpLockup, the shortest allowed (production default 9000)
  // the feed Toly's own BTC market uses (Pyth PriceUpdateV2 on this simnet), read from his adapter cfg
  const tb = await acct(TOLY_BTC_ADP), te = await acct(TOLY_ETH_ADP);
  const FEED_TYPE = tb[5], FEED = new PublicKey(tb.subarray(72, 104)), FEED_ID = Buffer.from(tb.subarray(160, 192));
  const FEED_OWNER = PYTH_RECEIVER; // v8: our legs are the REAL push-feed PDAs, owned by the real Pyth receiver id
  const QFEED = new PublicKey(te.subarray(72, 104)), QFEED_ID = Buffer.from(te.subarray(160, 192)); // Toly's ETH feed: a second allowlisted Pyth leg
  console.log(`feed ${FEED.toBase58()} type ${FEED_TYPE} owner ${FEED_OWNER.toBase58()} (from Toly's BTC adapter ${TOLY_BTC_ADP.toBase58()})`);
  // v7 (r3 #2): our markets' Pyth legs are push-oracle price-feed PDAs [shard 0, feed_id] (Toly's local feeds are keypair accounts the
  // deployer posts, which v7 never registers). MOCK_PUSH stands in for the Pyth push-oracle program on this simnet; the account is owned
  // by the (mock) Pyth receiver exactly as on devnet and carries the same mock PriceUpdateV2 bytes as Toly's local feed.
  // v8: the cfg pins the REAL Pyth push program, so PFEED / PQFEED are the real BTC/USD and ETH/USD shard-0 push PDAs (as on devnet and
  // mainnet), owned by the real receiver id. This suite controls their PRICES (mock PriceUpdateV2 bytes); launcher-findings4-e2e.ts runs on
  // the real devnet bytes. BTC starts at $100 (the launch price), then moves to Toly's BTC price (far above) once the main market is verified.
  const MOCK_PUSH = PYTH_PUSH_PROGRAM;
  const [PFEED, PBUMP] = derivePushFeed(MOCK_PUSH, 0, FEED_ID), [PQFEED, PQBUMP] = derivePushFeed(MOCK_PUSH, 0, QFEED_ID);
  const PX_FAR = readMockFeed(await acct(FEED)).priceE6;
  for (const [k, fid, px] of [[PFEED, FEED_ID, 100_000_000n], [PQFEED, QFEED_ID, readMockFeed(await acct(QFEED)).priceE6]] as [PublicKey, Buffer, bigint][]) {
    const { slot, ts } = await clockNow();
    await setRawAccount(k, PYTH_RECEIVER, mockPythBytes({ authority: k, feedId: fid.toString("hex"), priceE6: px, confE6: (px * 4n) / 10_000n, publishTime: ts, postedSlot: slot - 1n })); }
  console.log(`push feeds: BTC ${PFEED.toBase58()} (bump ${PBUMP}), ETH ${PQFEED.toBase58()} (bump ${PQBUMP}) under ${PYTH_PUSH_PROGRAM.toBase58()}`);
  // stand-ins for the Chainlink store and Switchboard On-Demand programs (allowlisted owners); feeds under them are set with the cheatcode
  const FAKE_STORE = Keypair.generate().publicKey, FAKE_SB = Keypair.generate().publicKey;
  const clBytes = (owner: PublicKey, writer: PublicKey) => { const d = Buffer.alloc(248); d.writeBigUInt64LE(0x754981804245b360n, 0); d[8] = 2; owner.toBuffer().copy(d, 10); writer.toBuffer().copy(d, 74); d[138] = 8; return d; };
  const sbBytes = (authority: PublicKey, feedHash: Buffer) => { const d = Buffer.alloc(2392); d.writeBigUInt64LE(0x28dbd70ac46c1bc4n, 0); authority.toBuffer().copy(d, 2056); feedHash.copy(d, 2120); return d; };
  type Cf = { kp: Keypair; reg: Keypair; ix: TransactionInstruction[] };
  /** a fresh cfg account and its fresh FeedRegistry account (v7 InitLauncher account 10) */
  const newCfg = async (): Promise<Cf> => { const c = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), g = await newProgAcct(LP, FEED_REGISTRY_SIZE); return { kp: c.kp, reg: g.kp, ix: [c.ix, g.ix] }; };
  const initIx = (cf: Cf, o: Partial<{ protocolBps: bigint; bufferBps: bigint; lpBps: bigint; feedOwners: PublicKey[]; owner: PublicKey; authority: PublicKey; im: PublicKey; minLpLockup: bigint; lpDripSlots: bigint }> = {}) => initLauncher(LP, {
    cfg: cf.kp.publicKey, registry: cf.reg.publicKey, pythPushProg: MOCK_PUSH, percolator: P, dex: DEX, protocolOwner: o.owner ?? protocolOwner.publicKey, insuranceModule: o.im ?? IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: o.protocolBps ?? PROTOCOL_BPS, bufferBps: o.bufferBps ?? BUFFER_BPS, lpBps: o.lpBps ?? LP_BPS, minTradeFeeBps: MIN_FEE, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY,
    feedOwners: o.feedOwners ?? [FEED_OWNER, FAKE_STORE, FAKE_SB], authority: o.authority ?? funder.publicKey, minLpLockup: o.minLpLockup ?? LP_LOCKUP, lpDripSlots: o.lpDripSlots ?? LP_DRIP });
  { const bad = await newCfg(); await expectFail("L0.bps-sum-over-100pct", [...bad.ix, initIx(bad, { protocolBps: 9500n, bufferBps: 600n, lpBps: 0n })], [bad.kp, bad.reg], LERR.badParams, "protocolBps 9500 + bufferBps 600 > 10000"); }
  { const bad = await newCfg(); await expectFail("L0.lp-bps-over-100pct", [...bad.ix, initIx(bad, { lpBps: 6801n })], [bad.kp, bad.reg], LERR.badParams, "protocol 2000 + buffer 1200 + lp 6801 > 10000"); }
  // F2 (council r1 finding 2): only the launcher program's upgrade authority may create a cfg, so no attacker cfg exists under our program id
  await sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: stranger.publicKey, lamports: 200_000_000 })), [funder], { commitment: "confirmed" });
  { const bad = await newCfg(); await expectFail("L0.init-by-stranger", [...bad.ix, initIx(bad, { authority: stranger.publicKey, owner: Keypair.generate().publicKey })], [bad.kp, bad.reg, stranger], LERR.notAuthorized, "a stranger (not the launcher upgrade authority) signs InitLauncher for a cfg whose protocolOwner is his own key"); }
  { const bad = await newCfg(); await expectFail("L0.fake-insurance-module", [...bad.ix, initIx(bad, { im: stranger.publicKey })], [bad.kp, bad.reg], LERR.badParams, "insModuleProg = a wallet (not a deployed program)"); }
  { const bad = await newCfg(); await expectFail("L0.lp-lockup-below-floor", [...bad.ix, initIx(bad, { minLpLockup: 10n })], [bad.kp, bad.reg], LERR.badParams, "minLpLockup 10 < floor 150 slots"); }
  { const bad = await newCfg(); await expectFail("L0.drip-below-8-lockups", [...bad.ix, initIx(bad, { lpDripSlots: 8n * LP_LOCKUP - 1n })], [bad.kp, bad.reg], LERR.badParams, `lpDripSlots ${8n * LP_LOCKUP - 1n} < 8 x minLpLockup ${LP_LOCKUP} (r3 #5: one Distribute pays at most 1/8 of the bucket)`); }
  const cfg = await newCfg();
  await send([...cfg.ix, initIx(cfg)], [cfg.kp, cfg.reg]);
  const c = parseLauncherCfg(await acct(cfg.kp.publicKey));
  // the program's ABI decides the record size (v3 ELF: 256 B, v5: 264 B, v6: 272 B); the RED run on v5 uses this too
  const REC_SIZE = c.version >= 6 ? MARKET_RECORD_SIZE : c.version === 5 ? MARKET_RECORD_SIZE_V5 : MARKET_RECORD_SIZE_V3;
  check("L0.init", c.version === LAUNCHER_VERSION && c.feedRegistry.equals(cfg.reg.publicKey) && c.pythPushProg.equals(MOCK_PUSH) && c.lpDripSlots === LP_DRIP && c.minLpLockup === LP_LOCKUP && c.lpBps === LP_BPS && c.percolatorVault.equals(PVP) && c.dex.equals(DEX) && c.percolator.equals(P) && c.quoteMint.equals(MINT) && c.protocolOwner.equals(protocolOwner.publicKey) && c.protocolBps === PROTOCOL_BPS && c.bufferBps === BUFFER_BPS && c.minTradeFeeBps === MIN_FEE
    && c.insuranceModule.equals(IM) && c.oracleAdapter.equals(OA) && c.bufCooldown === BUF_COOLDOWN && c.bufDelay === BUF_DELAY && c.feedOwners[0].equals(FEED_OWNER),
    `cfg ${cfg.kp.publicKey.toBase58()} v${c.version} (want ${LAUNCHER_VERSION}; registry ${c.feedRegistry.toBase58().slice(0, 8)}…, push program pinned; signed by the upgrade authority): lpDripSlots ${c.lpDripSlots}, protocolBps ${c.protocolBps}, bufferBps ${c.bufferBps}, lpBps ${c.lpBps}, minLpLockup ${c.minLpLockup}, minTradeFeeBps ${c.minTradeFeeBps}, IM/OA/PV pinned, buffer pool cooldown ${c.bufCooldown} delay ${c.bufDelay}`);
  // accountAlreadyInitialized is a builtin ProgramError (not a custom code): check refused + cfg unchanged
  { let landed = true; try { await send([initIx(cfg, { owner: stranger.publicKey, protocolBps: 0n })], [cfg.kp, cfg.reg]); } catch { landed = false; }
    const c2 = parseLauncherCfg(await acct(cfg.kp.publicKey));
    check("L0.reinit-refused", !landed && c2.protocolOwner.equals(protocolOwner.publicKey) && c2.protocolBps === PROTOCOL_BPS, `second InitLauncher ${landed ? "LANDED" : "refused"}; cfg unchanged`); }

  // ---------------- FR: v7 FeedRegistry (council r3 #1, #2): protocolOwner registers exact feed ACCOUNTS; a Pyth leg must be the push-oracle PDA
  const REG = cfg.reg.publicKey;
  const regIx = (feed: PublicKey, feedType: number, bump = 0, signer: PublicKey = protocolOwner.publicKey) =>
    registerFeed(LP, { cfg: cfg.kp.publicKey, registry: REG, protocolOwner: signer, feed, feedType, shard: 0, bump });
  { const g = parseFeedRegistry(await acct(REG));
    check("FR0.registry-initialized", g.version === LAUNCHER_VERSION && g.count === 0 && g.cfg.equals(cfg.kp.publicKey), `registry ${REG.toBase58().slice(0, 8)}… v${g.version}, ${g.count} entries, cfg back-pointer ${g.cfg.equals(cfg.kp.publicKey)}`); }
  await expectFail("FR1.register-by-stranger", [regIx(PFEED, 1, PBUMP, stranger.publicKey)], [stranger], LERR.notAuthorized, "a stranger registers a feed");
  { const K = Keypair.generate().publicKey; await setRawAccount(K, PYTH_RECEIVER, Buffer.from(await acct(PFEED)));
    await expectFail("FR2.pyth-keypair-account", [regIx(K, 1, 255)], [protocolOwner], LERR.notPushFeed, "protocolOwner registers a receiver-owned keypair PriceUpdateV2 (a poster's own account: its write_authority alone refreshes it)"); }
  await send([regIx(PFEED, 1, PBUMP), regIx(PQFEED, 1, PQBUMP)], [protocolOwner]);
  { const g = parseFeedRegistry(await acct(REG)); const e0 = g.entries[0], e1 = g.entries[1];
    check("FR3.push-feeds-registered", g.count === 2 && e0.feed.equals(PFEED) && e0.feedType === 1 && e0.status === 1 && e0.feedId.equals(FEED_ID) && e0.owner.equals(FEED_OWNER) && e1.feed.equals(PQFEED) && e1.feedId.equals(QFEED_ID),
      `entries: [0] ${e0?.feed.toBase58().slice(0, 8)}… Pyth BTC push PDA (status ${e0?.status}), [1] ${e1?.feed.toBase58().slice(0, 8)}… Pyth ETH push PDA`); }
  await expectFail("FR4.duplicate", [regIx(PFEED, 1, PBUMP)], [protocolOwner], LERR.badRegistry, "the same feed account registered twice");
  { const k = Keypair.generate().publicKey; await setRawAccount(k, stranger.publicKey, Buffer.from(await acct(PFEED)));
    await expectFail("FR5.owner-not-allowlisted", [regIx(k, 1, 255)], [protocolOwner], LERR.feedNotAllowed, "a Pyth-format account owned by a program not on the allowlist"); }
  { const k = Keypair.generate().publicKey; await setRawAccount(k, FAKE_STORE, clBytes(protocolOwner.publicKey, protocolOwner.publicKey));
    await expectFail("FR6.chainlink-type-not-pinnable", [regIx(k, 2)], [protocolOwner], LERR.notPinnable, "v8 (r4 #2): a Chainlink store feed under the allowlisted store program"); }
  await expectFail("FR7.retire-by-stranger", [retireFeed(LP, { cfg: cfg.kp.publicKey, registry: REG, protocolOwner: stranger.publicKey, idx: 0 })], [stranger], LERR.notAuthorized, "a stranger retires an entry");
  const idxOf = async (feed: PublicKey) => { const i = registryIndex(await acct(REG), feed); return i < 0 ? 0 : i; };

  // ---------------- L1: LaunchMarket (v7: Core mark terms inside the canonical ranges, CANON_MARK, so the market can be verified)
  const params: LaunchParams = {
    initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n,
    maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n,
  };
  type LOpts = { badSplit?: boolean; splitOv?: (rec: PublicKey) => [PublicKey, number]; bufOv?: (mkt: PublicKey) => [PublicKey, number];
    oracleOv?: (adp: PublicKey) => [PublicKey, number]; bufferAuth?: (mkt: PublicKey) => PublicKey; insuranceAuth?: PublicKey; cfgKey?: PublicKey;
    oracleAuth?: (adp: PublicKey) => PublicKey; oracleCfg?: PublicKey; oracleClass?: 0 | 1 };
  const mkLaunch = async (p: LaunchParams, opts: LOpts = {}) => {
    const rec = await newProgAcct(LP, REC_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [splitPda, sBump] = opts.splitOv ? opts.splitOv(rec.kp.publicKey) : opts.badSplit ? deriveSplitPda(LP, stranger.publicKey) : [split, bump];
    const [bufPool, bufBump] = opts.bufOv ? opts.bufOv(mkt.kp.publicKey) : deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [adpAuth, oracleBump] = opts.oracleOv ? opts.oracleOv(adp.publicKey) : deriveOracleAuth(OA, adp.publicKey);
    const oracleAuth = opts.oracleAuth ? opts.oracleAuth(adp.publicKey) : adpAuth;
    const bufferAuth = opts.bufferAuth ? opts.bufferAuth(mkt.kp.publicKey) : bufPool;
    const ixs = [rec.ix, mkt.ix, launchMarket(LP, { cfg: opts.cfgKey ?? cfg.kp.publicKey, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda, bump: sBump, bufBump, params: { ...p, bufferAuth, insuranceAuth: opts.insuranceAuth },
      oracleCfg: opts.oracleCfg ?? adp.publicKey, oracleBump, oracleClass: opts.oracleClass ?? 0 })];
    return { rec, mkt, adp, split: splitPda, bump, bufPool, oracleAuth, ixs, signers: [rec.kp, mkt.kp, creator] };
  };
  /** Toly's own setup steps for a launched market: IM InitPool (buffer kind) and OracleAdapter InitAdapter. */
  const poolIx = (mkt: PublicKey) => insInitPool(IM, { payer: funder.publicKey, market: mkt, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 });
  /** Toly's InitAdapter with any terms: `ewma` appends the optional birth-only bytes 92..117 (OA:615-631) */
  type AdpOpts = { feedType?: number; feed?: PublicKey; maxFeedAge?: bigint; maxConfBps?: bigint; feedId?: Buffer | null; quote?: { feed: PublicKey; type: number; id?: Buffer };
    ewma?: { hybrid?: boolean; alpha: bigint; maxDev: bigint; init: bigint } };
  const adapterIxs = async (adp: Keypair, mkt: PublicKey, o: AdpOpts = {}) => {
    const size = o.ewma?.hybrid ? 328 : ADAPTER_CFG_SIZE;
    const ix = adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt, feed: o.feed ?? PFEED, feedType: o.feedType ?? FEED_TYPE,
      maxFeedAge: o.maxFeedAge ?? 60n, maxConfBps: o.maxConfBps ?? 50n, fundingBpsPerStep: 0n, feedId: o.feedId === null ? undefined : (o.feedId ?? FEED_ID),
      quoteFeed: o.quote?.feed, quoteFeedType: o.quote?.type, quoteFeedId: o.quote?.id });
    if (o.ewma) { const d = Buffer.alloc(117); ix.data.copy(d, 0, 0, Math.min(ix.data.length, 92)); d.writeUInt8(o.ewma.hybrid ? 1 : 0, 92);
      d.writeBigUInt64LE(o.ewma.alpha, 93); d.writeBigUInt64LE(o.ewma.maxDev, 101); d.writeBigUInt64LE(o.ewma.init, 109); ix.data = d; }
    return [SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(size), space: size, programId: OA }), ix];
  };
  { const t = await mkLaunch({ ...params, tradeFeeBps: 4n }); await expectFail("L1.fee-below-floor", t.ixs, t.signers, LERR.feeTooLow, "tradeFeeBps 4 < launcher floor 5"); }
  { const t = await mkLaunch(params, { badSplit: true }); await expectFail("L1.foreign-split-pda", t.ixs, t.signers, LERR.badSplitPda, "rewardRecipient not derived from this record"); }
  // council lean-checklist-launcher-r1 veto A6: every PDA fixed at LaunchMarket that a program later signs for is the canonical one
  // (sol_try_find_program_address), so never on the ed25519 curve. A sha256-only check accepted the ~1/2 of bumps whose hash is on the
  // curve: the market launched and activated, then every Distribute failed ("Could not create program address") and its fees froze.
  { const pdaHash = (seeds: Buffer[], b: number, prog: PublicKey) => crypto.createHash("sha256").update(Buffer.concat([...seeds, Buffer.from([b]), prog.toBuffer(), Buffer.from("ProgramDerivedAddress")])).digest();
    const altBump = (seeds: Buffer[], prog: PublicKey, want: "oncurve" | "noncanon"): [PublicKey, number] => {
      let offSeen = 0;
      for (let b = 255; b >= 1; b--) { const h = pdaHash(seeds, b, prog); const on = PublicKey.isOnCurve(h); if (!on) offSeen++;
        if ((want === "oncurve" && on) || (want === "noncanon" && !on && offSeen === 2)) return [new PublicKey(h), b]; }
      throw new Error(`no ${want} bump`); };
    const le8 = (v: bigint) => { const x = Buffer.alloc(8); x.writeBigUInt64LE(v); return x; };
    const splitSeeds = (rec: PublicKey) => [Buffer.from("lspl"), rec.toBuffer()];
    const bufSeeds = (m: PublicKey) => BUF_DELAY > 0n ? [Buffer.from("buf_pool"), m.toBuffer(), le8(BUF_COOLDOWN), le8(BUF_DELAY)] : [Buffer.from("buf_pool"), m.toBuffer(), le8(BUF_COOLDOWN)];
    const oracSeeds = (a: PublicKey) => [Buffer.from("orac"), a.toBuffer()];
    { const t = await mkLaunch(params, { splitOv: (r) => altBump(splitSeeds(r), LP, "oncurve") });
      await expectFail("L1.split-pda-oncurve", t.ixs, t.signers, LERR.badSplitPda, "split bump whose hash is ON the curve (sha256 matches the key): no program can sign for it, Distribute could never pay"); }
    { const t = await mkLaunch(params, { splitOv: (r) => altBump(splitSeeds(r), LP, "noncanon") });
      await expectFail("L1.split-pda-noncanonical", t.ixs, t.signers, LERR.badSplitPda, "an off-curve split bump below the canonical one: one split address per record"); }
    { const t = await mkLaunch(params, { bufOv: (m) => altBump(bufSeeds(m), IM, "oncurve") });
      await expectFail("L1.buffer-pool-oncurve", t.ixs, t.signers, LERR.badBufferAuth, "IM buffer pool bump on the curve: IM InitPool (PDA-signed Allocate) could never create it"); }
    { const t = await mkLaunch(params, { oracleOv: (a) => altBump(oracSeeds(a), OA, "oncurve") });
      await expectFail("L1.oracle-auth-oncurve", t.ixs, t.signers, LERR.badAdapter, "OracleAdapter oracleAuth bump on the curve: the adapter could never sign UpdateOracle"); }
    { const t = await mkLaunch(params, { oracleOv: (a) => altBump(oracSeeds(a), OA, "noncanon") });
      await expectFail("L1.oracle-auth-noncanonical", t.ixs, t.signers, LERR.badAdapter, "an off-curve oracleAuth bump below the canonical one"); }
    // the canonical ADDRESS with another bump byte: the launcher stores the ix bump and signs with it later, so the byte must equal the derived bump too
    const wrongByte = ([k, b]: [PublicKey, number]): [PublicKey, number] => [k, b > 1 ? b - 1 : 255];
    { const t = await mkLaunch(params, { splitOv: (r) => wrongByte(deriveSplitPda(LP, r)) });
      await expectFail("L1.split-bump-byte-mismatch", t.ixs, t.signers, LERR.badSplitPda, "canonical split address with bump byte canonical-1: the stored byte would sign for another (or no) address"); }
    { const t = await mkLaunch(params, { bufOv: (m) => wrongByte(deriveInsPool(IM, m, BUF_COOLDOWN, BUF_DELAY, 1)) });
      await expectFail("L1.buffer-bump-byte-mismatch", t.ixs, t.signers, LERR.badBufferAuth, "canonical IM buffer pool address with bump byte canonical-1"); }
    { const t = await mkLaunch(params, { oracleOv: (a) => wrongByte(deriveOracleAuth(OA, a)) });
      await expectFail("L1.oracle-bump-byte-mismatch", t.ixs, t.signers, LERR.badAdapter, "canonical oracleAuth address with bump byte canonical-1"); }
  }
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
  /** v8 (r4 #3): the client label, with the registry + oracle cfg data it needs */
  const labelOf = async (rec: PublicKey, mkt: PublicKey, adp: PublicKey, cfgs: PublicKey[] = [cfg.kp.publicKey]) => { const ri = await conn.getAccountInfo(rec, "confirmed");
    return isOurMarket({ recordOwner: ri!.owner, recordData: ri!.data as Buffer, market: mkt, launcherId: LP, canonicalCfgs: cfgs, registryData: await acct(cfg.reg.publicKey), oracleCfgData: (await acct(adp)) ?? Buffer.alloc(0), marketData: await acct(mkt), marketOwner: (await conn.getAccountInfo(mkt, "confirmed"))?.owner, cfgData: await acct(parseMarketRecord(ri!.data as Buffer).cfg), curSlot: (await acct(SYSVAR_CLOCK_PUBKEY)).readBigUInt64LE(0), feedData: await feedsOfCfg(adp), ...(await feedInfoOf(adp)) }); };
  { const l = await labelOf(REC, MKT, L.adp.publicKey);
    check("L1.client-unverified-not-ours", !l.ours && !l.listable && l.launchedByUs, `isOurMarket before Activate: ours ${l.ours}, listable ${l.listable}, launchedByUs ${l.launchedByUs} (${l.why})`); }
  check("L1.cfg-count", parseLauncherCfg(await acct(cfg.kp.publicKey)).marketCount === 1n, "cfg.marketCount == 1");

  // ---------------- A: Activate (oracle = Toly's adapter for THIS market with an allowed feed owner; buffer = initialized IM pool)
  const actIx = (adapterCfg: PublicKey, o: { rec?: PublicKey; mkt?: PublicKey; cfgKey?: PublicKey; pool?: PublicKey; reg?: PublicKey; legs?: { feed: PublicKey; idx: number }[] } = {}) =>
    activate(LP, { cfg: o.cfgKey ?? cfg.kp.publicKey, record: o.rec ?? REC, market: o.mkt ?? MKT, adapterCfg, bufPool: o.pool ?? L.bufPool,
      registry: o.reg ?? REG, legs: o.legs ?? [{ feed: PFEED, idx: 0 }] });
  await send(await adapterIxs(L.adp, MKT), [L.adp]);
  await expectFail("A0.pool-not-created", [actIx(L.adp.publicKey)], [], LERR.badBufferAuth, "Activate before Toly's IM InitPool created the buffer pool");
  await send([poolIx(MKT)], []);
  const pool0 = parseInsPool(await acct(L.bufPool));
  check("A0.pool-created", pool0.poolKind === 1 && pool0.market.equals(MKT) && pool0.marketId === m0.marketId && pool0.withdrawDelaySlots === BUF_DELAY, `IM buffer pool ${L.bufPool.toBase58().slice(0, 8)}… kind ${pool0.poolKind}, delay ${pool0.withdrawDelaySlots}, bound to market id ${pool0.marketId}`);
  await expectFail("A1.foreign-adapter", [actIx(TOLY_BTC_ADP)], [], LERR.badAdapter, "Activate with Toly's BTC adapter (bound to another market)");
  await refreshFeed(PFEED);
  await send([adapterCrank(OA, { cfg: L.adp.publicKey, market: MKT, feed: PFEED, percolator: P }), actIx(L.adp.publicKey)], []); // v8 honest flow: crank + Activate in one tx
  const rA = parseMarketRecord(await acct(REC));
  check("A2.activated", rA.verified === 1 && rA.adapterCfg.equals(L.adp.publicKey) && parseMarket(await acct(MKT)).markPrice === params.initPrice, `record verified ${rA.verified}, adapterCfg ${rA.adapterCfg.toBase58().slice(0, 8)}…, mark ${parseMarket(await acct(MKT)).markPrice} = feed`);
  { const l = await labelOf(REC, MKT, L.adp.publicKey), f = await labelOf(REC, MKT, L.adp.publicKey, [Keypair.generate().publicKey]);
    check("L1.client-labels-ours", l.ours && l.listable && !f.ours, `isOurMarket after Activate: ours ${l.ours}; same record vs another canonical list -> ${f.ours} (${f.why})`); }
  await refreshFeed(PFEED, PX_FAR); // from here on the feed is far above the main market's mark (T3, keepFresh)
  await expectFail("A3.activate-twice", [actIx(L.adp.publicKey)], [], LERR.alreadyActive, "second Activate");
  { // a launcher whose feed allowlist does not hold the Pyth owner: its market can never be verified
    const cfg2 = await newCfg();
    await send([...cfg2.ix, initIx(cfg2, { feedOwners: [stranger.publicKey] })], [cfg2.kp, cfg2.reg]);
    const L2 = await mkLaunch(params, { cfgKey: cfg2.kp.publicKey });
    await send(L2.ixs, L2.signers);
    await send([...(await adapterIxs(L2.adp, L2.mkt.kp.publicKey)), poolIx(L2.mkt.kp.publicKey)], [L2.adp]);
    await expectFail("A4.feed-owner-not-allowed", [actIx(L2.adp.publicKey, { cfgKey: cfg2.kp.publicKey, rec: L2.rec.kp.publicKey, mkt: L2.mkt.kp.publicKey, pool: L2.bufPool, reg: cfg2.reg.publicKey })], [], LERR.feedNotAllowed, "adapter feed owner (Pyth receiver) not on this launcher's allowlist");
  }

  // ---------------- O: r2 #1 (veto): `verified` means the WHOLE price path is a canonical signed-oracle path, not only the base feed owner.
  // Each row: a market launched through our cfg, Toly's InitAdapter with the named terms, IM InitPool, then Activate.
  const oRow = async (id: string, o: AdpOpts, code: number | null, why: string, extra?: (adp: Keypair, mkt: PublicKey) => Promise<void>) => {
    const T = await mkLaunch(params); await send(T.ixs, T.signers);
    await send([...(await adapterIxs(T.adp, T.mkt.kp.publicKey, o)), poolIx(T.mkt.kp.publicKey)], [T.adp]);
    const legs = [{ feed: o.feed ?? PFEED, idx: await idxOf(o.feed ?? PFEED) }, ...(o.quote ? [{ feed: o.quote.feed, idx: await idxOf(o.quote.feed) }] : [])];
    const ix = actIx(T.adp.publicKey, { rec: T.rec.kp.publicKey, mkt: T.mkt.kp.publicKey, pool: T.bufPool, legs });
    if (code !== null) await expectFail(id, [ix], [], code, why);
    else { await refreshFeed(PFEED); if (o.quote) await refreshFeed(o.quote.feed);
      const crank = adapterCrank(OA, { cfg: T.adp.publicKey, market: T.mkt.kp.publicKey, feed: o.feed ?? PFEED, percolator: P, ...(o.quote ? { quoteFeed: o.quote.feed } : {}) });
      const err = await trySend([crank, ix], []); const r = parseMarketRecord(await acct(T.rec.kp.publicKey));
      check(id, err === null && r.verified === 1, err ? `${why}: Activate refused: ${err}` : `${why}: verified ${r.verified}`); if (!err && extra) await extra(T.adp, T.mkt.kp.publicKey); }
  };
  const creatorProg = Keypair.generate().publicKey; // a program the creator controls (owner of his own Custom FEED)
  const myFeed = Keypair.generate().publicKey;
  { const f = Buffer.alloc(32); f.writeUInt32LE(0x44454546, 0); f.writeBigUInt64LE(1_000_000n, 8); f.writeBigUInt64LE(0n, 16); f.writeBigUInt64LE((await clockNow()).slot, 24);
    await setRawAccount(myFeed, creatorProg, f); }
  await oRow("O1.quote-leg-creator-custom-feed", { quote: { feed: myFeed, type: 0 } }, LERR.feedNotAllowed, "base = allowlisted Pyth BTC (pinned) / quote = the creator's own Custom FEED: the creator would set the mark of a verified market");
  await oRow("O2.quote-leg-pyth-unpinned", { quote: { feed: PQFEED, type: 1 } }, LERR.feedNotPinned, "quote = allowlisted Pyth account without its feed-id pin (anyone can repost any Pyth price into an account)");
  await oRow("O3.base-pyth-unpinned", { feedId: null }, LERR.feedNotPinned, "base = allowlisted Pyth account, no feed-id pin");
  await oRow("O4.base-custom-type", { feedType: 0 }, LERR.feedNotAllowed, "base feed type Custom (an unsigned FEED) on an allowlisted owner");
  await oRow("O5.feed-age-9000s", { maxFeedAge: 9000n }, LERR.oracleTerms, "maxFeedAge 9000 s > canonical 60 s (a poster could pick among stale prices)");
  await oRow("O6.conf-5000bps", { maxConfBps: 5000n }, LERR.oracleTerms, "maxConfBps 5000 > canonical 200");
  await refreshFeed(PFEED, params.initPrice); // the feed at the launch price, so only the creator-seeded EWMA is off the feed
  await oRow("O7.ewma-seeded-by-creator", { ewma: { alpha: 5_000n, maxDev: 100n, init: 1_000n } }, LERR.markOffFeed, "EWMA on (v9 terms) with initEwma 1000 chosen by the creator (the mark would start at his price): refused as off the feed");
  await refreshFeed(PFEED, PX_FAR);
  await oRow("O8.ewma-alpha-1bps", { ewma: { alpha: 1n, maxDev: 0n, init: 0n } }, LERR.oracleTerms, "EWMA alpha 1 bps < canonical 5000 (the mark would barely follow the feed)");
  await oRow("O9.hybrid-after-hours", { ewma: { hybrid: true, alpha: 500n, maxDev: 100n, init: 0n } }, LERR.oracleTerms, "Hybrid After-Hours (carries the stored EWMA while the feed is stale)");
  await oRow("O10.two-pinned-pyth-legs-ok", { quote: { feed: PQFEED, type: 1, id: QFEED_ID } }, null, "base Pyth BTC + quote Pyth ETH, both owners allowlisted and both feed ids pinned");
  await oRow("O11.ewma-unseeded-ok", { ewma: { alpha: 5_000n, maxDev: 100n, init: 0n } }, null, "EWMA alpha 5000 / maxDev 100 (alpha*maxDev = maxMoveBps*1e4) unseeded: crank (seeds it from the feed) + Activate in one tx",
    async (adp) => { const a = await acct(adp.publicKey), seeded = a.readBigUInt64LE(296), live = readMockFeed(await acct(PFEED)).priceE6;
      check("O11.first-crank-seeds-from-feed", seeded === live, `ewmaPrice after the first crank ${seeded} == live feed ${live}`); });

  // ---------------- L0v: r2 #5: a cfg of another version under this program id (in-place upgrade over an older cfg) is refused everywhere
  { const old = Buffer.from(await acct(cfg.kp.publicKey)); old[4] = 5; const oldCfg = Keypair.generate().publicKey;
    await setRawAccount(oldCfg, LP, old);
    const t = await mkLaunch(params, { cfgKey: oldCfg });
    await expectFail("L0.old-version-cfg-refused", t.ixs, t.signers, LERR.badVersion, "LaunchMarket on a byte-identical cfg with version 5 (as an old cfg would be after an in-place upgrade)"); }

  // ---------------- U: v8 (council r4 #2, #4): Chainlink / Switchboard cannot be registered (who controls their price is not pinned by
  // account bytes); a Pyth entry the protocol retires un-labels its markets at once (client) and on chain (permissionless Unverify);
  // RefreshFeed (op 8, protocolOwner) re-attests it and the market can be activated again. FAKE_STORE / FAKE_SB stand in for the programs.
  { const CLa = Keypair.generate().publicKey, SBa = Keypair.generate().publicKey, keeper = Keypair.generate().publicKey;
    await setRawAccount(CLa, FAKE_STORE, clBytes(protocolOwner.publicKey, keeper));
    await setRawAccount(SBa, FAKE_SB, sbBytes(protocolOwner.publicKey, crypto.randomBytes(32)));
    await expectFail("U0.chainlink-not-registrable", [regIx(CLa, 2)], [protocolOwner], LERR.notPinnable, "a Chainlink store feed (store owner transferable, writer swappable in one tx)");
    await expectFail("U1.switchboard-not-registrable", [regIx(SBa, 3)], [protocolOwner], LERR.notPinnable, "a Switchboard pull feed (queue / config not pinned)");
    // U1b (defence in depth, NoPinnableLeg): a Chainlink entry already in the registry (raw write: v8 RegisterFeed cannot produce it, a v7-era
    // registry could hold one) still cannot verify a market: the leg check refuses non-Pyth types before the registry lookup
    { const g0 = Buffer.from(await acct(REG)); const n = Number(g0.readBigUInt64LE(8)), e = 64 + n * 176;
      CLa.toBuffer().copy(g0, e); FAKE_STORE.toBuffer().copy(g0, e + 32); protocolOwner.publicKey.toBuffer().copy(g0, e + 96); keeper.toBuffer().copy(g0, e + 128);
      g0[e + 160] = 2; g0[e + 161] = 1; g0.writeBigUInt64LE(BigInt(await conn.getSlot("confirmed")), e + 168); g0.writeBigUInt64LE(BigInt(n + 1), 8);
      await setRawAccount(REG, LP, g0, (await conn.getAccountInfo(REG, "confirmed"))!.lamports);
      const T = await mkLaunch(params); await send(T.ixs, T.signers);
      await send([...(await adapterIxs(T.adp, T.mkt.kp.publicKey, { feed: CLa, feedType: 2, feedId: null, maxFeedAge: 150n })), poolIx(T.mkt.kp.publicKey)], [T.adp]);
      await expectFail("U1b.legacy-chainlink-entry-not-verifiable", [actIx(T.adp.publicKey, { rec: T.rec.kp.publicKey, mkt: T.mkt.kp.publicKey, pool: T.bufPool, legs: [{ feed: CLa, idx: n }] })], [],
        LERR.notPinnable, `a live Chainlink entry ${n} (controller snapshot matches) written into the registry: Activate on it`); }
    // a market whose only leg is the ETH push feed (registry entry iE)
    const iE = await idxOf(PQFEED);
    const T = await mkLaunch(params); await send(T.ixs, T.signers);
    await send([...(await adapterIxs(T.adp, T.mkt.kp.publicKey, { feed: PQFEED, feedId: QFEED_ID })), poolIx(T.mkt.kp.publicKey)], [T.adp]);
    const legs = [{ feed: PQFEED, idx: iE }];
    const act = () => [adapterCrank(OA, { cfg: T.adp.publicKey, market: T.mkt.kp.publicKey, feed: PQFEED, percolator: P }),
      actIx(T.adp.publicKey, { rec: T.rec.kp.publicKey, mkt: T.mkt.kp.publicKey, pool: T.bufPool, legs })];
    const uv = unverify(LP, { cfg: cfg.kp.publicKey, record: T.rec.kp.publicKey, oracleCfg: T.adp.publicKey, registry: REG, legs });
    const ver = async () => parseMarketRecord(await acct(T.rec.kp.publicKey)).verified;
    await refreshFeed(PQFEED);
    { const err = await trySend(act(), []); check("U2.pyth-market-verified", err === null && (await ver()) === 1, err ? `crank + Activate refused: ${err}` : "ETH push-feed market: crank + Activate in one tx, verified"); }
    await expectFail("U3.unverify-still-valid", [uv], [], LERR.stillValid, "Unverify while the entry is live");
    await send([retireFeed(LP, { cfg: cfg.kp.publicKey, registry: REG, protocolOwner: protocolOwner.publicKey, idx: iE })], [protocolOwner]);
    { const l = await labelOf(T.rec.kp.publicKey, T.mkt.kp.publicKey, T.adp.publicKey);
      check("U4.label-drops-at-retire", !l.ours && (await ver()) === 1, `entry ${iE} retired, record still verified (no Unverify yet): isOurMarket ours ${l.ours} (${l.why})`); }
    { const err = await trySendFrom(stranger, [uv]); check("U5.unverify-after-retire", err === null && (await ver()) === 0, err ? `Unverify refused: ${err}` : `a stranger's Unverify cleared verified (${await ver()})`); }
    await refreshFeed(PQFEED);
    await expectFail("U6.activate-retired", act(), [], LERR.feedNotRegistered, "crank + Activate while the entry is retired");
    await expectFail("U7.reregister-retired", [regIx(PQFEED, 1, PQBUMP)], [protocolOwner], LERR.badRegistry, "register the retired account a second time (RefreshFeed revives it in place)");
    const rf = (signer: Keypair, feed = PQFEED, bump = PQBUMP) => refreshFeedIx(LP, { cfg: cfg.kp.publicKey, registry: REG, protocolOwner: signer.publicKey, feed, idx: iE, bump });
    await expectFail("U8.refresh-by-stranger", [rf(stranger)], [stranger], LERR.notAuthorized, "a stranger re-attests the entry");
    await expectFail("U9.refresh-other-account", [rf(protocolOwner, PFEED, PBUMP)], [protocolOwner], LERR.badRegistry, "re-attest the ETH entry with the BTC account");
    { const err = await trySend([rf(protocolOwner)], [protocolOwner]); const e = parseFeedRegistry(await acct(REG)).entries[iE];
      check("U10.refresh-revives", err === null && e.status === 1, err ? `RefreshFeed refused: ${err}` : `protocolOwner re-attested entry ${iE}: status ${e.status} (live)`); }
    await refreshFeed(PQFEED);
    { const err = await trySend(act(), []); const l = await labelOf(T.rec.kp.publicKey, T.mkt.kp.publicKey, T.adp.publicKey);
      check("U11.reactivate-after-refresh", err === null && (await ver()) === 1 && l.ours, err ? `re-Activate refused: ${err}` : `crank + Activate again: verified ${await ver()}, ours ${l.ours}`); } }

  // token accounts: protocol + creator destinations, user funding
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const protoTok = await tokFor(protocolOwner.publicKey), creatorTok = await tokFor(creator.publicKey), strangerTok = await tokFor(stranger.publicKey);
  const bufTok = await tokFor(SPLIT); // the splitter's own transit account for the buffer and LP shares
  const aliceTok = await tokFor(alice.publicKey), bobTok = await tokFor(bob.publicKey), carolTok = await tokFor(carol.publicKey);
  for (const t of [aliceTok, bobTok, carolTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const NOT_BOUND = Keypair.generate().publicKey, NOT_BOUND_V = Keypair.generate().publicKey; // any distinct accounts while no vault is bound
  const dIx = (protocolTok: PublicKey, cTok: PublicKey, bTok: PublicKey = bufTok, lpPfl: PublicKey = NOT_BOUND, lpVault: PublicKey = NOT_BOUND_V) => distribute(LP, { cfg: cfg.kp.publicKey, record: REC, percolator: P, dex: DEX, market: MKT, splitPda: SPLIT, mint: MINT, dexVault: VAULT, protocolTok, creatorTok: cTok, tokenProgram: TOKEN_PROGRAM_ID, bufTok: bTok, lpPortfolio: lpPfl, lpVault });

  // ---------------- S: a staker (carol) takes first loss in Toly's buffer pool before any fee is earned
  const carolRec = await newProgAcct(IM, MODULE_INS_RECEIPT_SIZE), STAKE = 50_000_000n;
  await send([carolRec.ix, insDeposit(IM, V, { market: MKT, receipt: carolRec.kp.publicKey, owner: carol.publicKey, percolatorProgram: P, poolCooldownSlots: BUF_COOLDOWN, poolWithdrawDelaySlots: BUF_DELAY, poolKind: 1, sourceToken: carolTok, amount: STAKE, receiptSigner: true })], [carolRec.kp, carol]);
  const bufStart = parseMarket(await acct(MKT)).buffer, sharesStart = parseInsPool(await acct(L.bufPool)).totalShares;
  check("S0.staked", bufStart === STAKE && sharesStart > 0n, `carol staked ${STAKE} into the buffer pool: Market.buffer ${bufStart}, pool shares ${sharesStart}`);

  // ---------------- D0: nothing accrued yet
  await expectFail("D0.nothing-accrued", [dIx(protoTok, creatorTok)], [], LERR.nothingAccrued, "Distribute on a fresh market");

  /** v7: maxStaleness 1500 slots (canonical); crank the adapter when the mark gets old so later trades stay inside it */
  const keepFresh = async () => { const m = parseMarket(await acct(MKT)); const now = BigInt(await conn.getSlot("confirmed"));
    if (now - m.lastOracleSlot > 900n) { await refreshFeed(PFEED); await send([adapterCrank(OA, { cfg: L.adp.publicKey, market: MKT, feed: PFEED, percolator: P })], []); } };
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
  await refreshFeed(PFEED); // canonical maxFeedAge 60 s: re-post the (mock) push-oracle price with a fresh publish time
  await send([adapterCrank(OA, { cfg: L.adp.publicKey, market: MKT, feed: PFEED, percolator: P })], []);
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
  let SEED_RCPT = NOT_BOUND; // v7: the seed LP's VaultReceipt (any distinct account until the seed deposit exists)
  const bvIx = (pv: { vault: PublicKey; pfl: PublicKey }, signer: PublicKey = protocolOwner.publicKey, pfl = pv.pfl) => bindVault(LP, { cfg: cfg.kp.publicKey, record: REC, market: MKT, vault: pv.vault, vaultPortfolio: pfl, protocolOwner: signer, seedReceipt: SEED_RCPT });
  for (const k of [protocolOwner, creator]) await sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 50_000_000 })), [funder], { commitment: "confirmed" });
  const PVx = await mkPv([m0.marketId + 1000n]); // lists another market id only
  await expectFailSim("V0.vault-not-listing-market", [bvIx(PVx)], [protocolOwner], LERR.badVault, "PercolatorVault whose immutable allowedMarkets lacks this market");
  const PV = await mkPv([m0.marketId]);                                 // the protocol's vault: public, lockup >= minLpLockup
  const PVz = await mkPv([m0.marketId], { lockupSlots: 0n });           // a stranger's zero-lockup vault (same-slot skim, finding 4)
  const PVpriv = await mkPv([m0.marketId], { depositCap: 1_000_000n }); // a private vault (depositCap = its own deposit only)
  await expectFailSim("V0.portfolio-not-vaults", [bvIx(PV, protocolOwner.publicKey, PVx.pfl)], [protocolOwner], LERR.badVault, "portfolio of another vault");
  // F1 (council r1 finding 1): BindVault needs protocolOwner's signature; a stranger or the creator cannot pre-empt it
  await expectFailSim("V0.bind-by-stranger", [bvIx(PVz, stranger.publicKey)], [stranger], LERR.notAuthorized, "a stranger binds his own zero-lockup vault first (signing only for himself)");
  await expectFailSim("V0.bind-by-creator", [bvIx(PVpriv, creator.publicKey)], [creator], LERR.notAuthorized, "the creator binds his own private vault");
  await expectFailSim("V0.private-vault", [bvIx(PVpriv)], [protocolOwner], LERR.badVault, "protocolOwner binds a vault with depositCap > 0 (private)");
  await expectFailSim("V0.zero-lockup-vault", [bvIx(PVz)], [protocolOwner], LERR.badVault, `protocolOwner binds a vault with lockupSlots 0 < minLpLockup ${LP_LOCKUP}`);
  // r2 #2 (Risk): a vault with no live LP shares: the next Distribute would donate the held bucket into dead shares, locked for good
  await expectFailSim("V0.empty-vault", [bvIx(PV)], [protocolOwner], LERR.vaultEmpty, "protocolOwner binds its own vault before anyone deposited (totalShares 0)");
  // the protocol seeds its vault first (operational rule): dave is the seed LP
  const dave = Keypair.generate(); const daveTok = await tokFor0(dave.publicKey);
  await mintTo(conn, funder, MINT, daveTok, funder, 100_000_000n, [], { commitment: "confirmed" });
  const daveRec = await newProgAcct(PVP, PV_RECEIPT_SIZE), LP_DEP = 20_000_000n;
  // on the v5 ELF the empty-vault bind above LANDED: the rest of the run uses whatever vault the program bound
  const BV0 = parseMarketRecord(await acct(REC)).lpPortfolio;
  const BV = [PV, PVz, PVpriv].find((x) => x.pfl.equals(BV0)) ?? PV;
  await send([daveRec.ix, pvDeposit(PVP, V, { vault: BV.vault, receipt: daveRec.kp.publicKey, owner: dave.publicKey, vaultPortfolio: BV.pfl, percolatorProgram: P, sourceToken: daveTok, amount: LP_DEP, receiptSigner: true })], [daveRec.kp, dave]);
  SEED_RCPT = daveRec.kp.publicKey;
  const pvShares0 = parsePvVault(await acct(BV.vault)).totalShares, pvCap0 = parsePortfolio(await acct(BV.pfl)).capital;
  check("V2.lp-deposited", pvCap0 === LP_DEP && pvShares0 > 1000n, `dave (seed LP) deposited ${LP_DEP} into the protocol's vault: portfolio capital ${pvCap0}, shares ${pvShares0} (> 1000 dead)`);
  { const err = await trySend([bvIx(PV)], [protocolOwner]); const r = parseMarketRecord(await acct(REC));
    check("V1.bound-by-protocol", err === null && r.lpPortfolio.equals(PV.pfl), err ? `protocolOwner BindVault refused: ${err}` : `record.lpPortfolio = protocol's seeded vault portfolio ${PV.pfl.toBase58().slice(0, 8)}… (lockup ${LP_LOCKUP}, public, live shares)`);
    const now = (await clockNow()).slot;
    check("V1.drip-clock-at-bind", r.lastLpSlot > 0n && r.lastLpSlot <= now && now - r.lastLpSlot < 50n, `record.lastLpSlot ${r.lastLpSlot} (the bind slot; now ${now}): the held bucket drips from the bind on`); }
  await expectFail("V1.bind-twice", [bvIx(PV)], [protocolOwner], LERR.vaultAlreadyBound, "second BindVault");
  const lpPaid: bigint[] = []; // vault LP donations measured at each Distribute (portfolio capital delta, no deposit in between)

  // ---------------- T5: more trading (new fees), with the held LP leg still in Core
  await keepFresh();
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
      dIx(protoTok, creatorTok, bufTok, BV.pfl, BV.vault),
      pvWithdraw(PVP, V, { vault: BV.vault, receipt: eveRec.kp.publicKey, owner: eve.publicKey, vaultPortfolio: BV.pfl, percolatorProgram: P, destToken: eveTok, burnShares: eveShares })], [eveRec.kp, eve]);
    const eveEnd = await tokBal(eveTok);
    const m = err ? /custom program error: 0x([0-9a-f]+)/i.exec(err) : null; const code = m ? parseInt(m[1], 16) : null;
    check("SK.same-slot-skim-refused", err !== null && code === PV_LOCKUP_ACTIVE && eveEnd === EVE_DEP,
      err ? `eve's deposit+Distribute+withdraw tx refused with ${code ?? err.slice(0, 120)} (want ${PV_LOCKUP_ACTIVE} lockupActive, Toly PV:1393); eve still holds ${eveEnd}` : `SKIM LANDED: eve deposited ${EVE_DEP}, withdrew in the same slot, now holds ${eveEnd} (profit ${eveEnd - EVE_DEP} taken from the LP donation)`); }

  // ---------------- D1 (bound): the LP share only to the bound vault
  await expectFail("D1.lp-portfolio-not-bound", [dIx(protoTok, creatorTok, bufTok, PVx.pfl, BV.vault)], [], LERR.badVault, "LP share to a portfolio other than the bound vault's");
  await expectFail("D1.vault-not-bound", [dIx(protoTok, creatorTok, bufTok, BV.pfl, PVx.vault)], [], LERR.badVault, "bound portfolio but another vault account (its live-share count would be read from the wrong vault)");

  // shared bookkeeping for the Distributes below (the expected values follow the v6 plan; the v5 ELF pays the whole bucket at once)
  type Snap = { p: bigint; c: bigint; bt: bigint; d: ReturnType<typeof parseDex>; vault: bigint; buf: bigint; lp: bigint; rec: ReturnType<typeof parseMarketRecord>; accrued: bigint };
  const snap = async (): Promise<Snap> => ({ p: await tokBal(protoTok), c: await tokBal(creatorTok), bt: await tokBal(bufTok), d: parseDex(await acct(DEX)), vault: await tokBal(VAULT),
    buf: parseMarket(await acct(MKT)).buffer, lp: parsePortfolio(await acct(BV.pfl)).capital, rec: parseMarketRecord(await acct(REC)), accrued: parseMarket(await acct(MKT)).rewardAccrued });
  /** the v7 plan for one Distribute on an ACTIVE market with the vault bound and live: drip min(dt, W, minLpLockup)/W since the last LP payment */
  const planOf = (b: Snap, nowSlot: bigint) => { const a = b.accrued - b.rec.heldLp; const wP = (a * PROTOCOL_BPS) / 10_000n, wB = (a * BUFFER_BPS) / 10_000n, wL = (a * LP_BPS) / 10_000n;
    const bucket = b.rec.heldLp + wL, dt = nowSlot > b.rec.lastLpSlot ? nowSlot - b.rec.lastLpSlot : 0n, dtw = dt < LP_DRIP ? dt : LP_DRIP, num = dtw < LP_LOCKUP ? dtw : LP_LOCKUP;
    const lPay = num === 0n ? 0n : bucket <= LP_DRIP ? bucket : (bucket * num) / LP_DRIP; // v7: capped drip, dust tail paid whole
    return { a, wP, wB, wL, wC: a - wP - wB - wL, bucket, dt, num, lPay, held: bucket - lPay }; };

  // ---------------- ATK: r2 #4 (Attacker seat, atk-jit-run2.log:75-76): JIT capture of the held LP lump. Mal deposits a lot and runs the first
  // Distribute after the bind in the same tx (deposit is not locked), waits minLpLockup, withdraws. v5: one Distribute released the whole lump
  // (mal took 99%). v6: that Distribute pays only the drip since the bind, `bucket * dt / W`, so mal's take is bounded by it.
  { const mal = Keypair.generate(); const malTok = await tokFor0(mal.publicKey); const MAL_DEP = 2_000_000_000n;
    await mintTo(conn, funder, MINT, malTok, funder, MAL_DEP, [], { commitment: "confirmed" });
    const malRec = await newProgAcct(PVP, PV_RECEIPT_SIZE);
    const b = await snap();
    const errA = await trySend([malRec.ix,
      pvDeposit(PVP, V, { vault: BV.vault, receipt: malRec.kp.publicKey, owner: mal.publicKey, vaultPortfolio: BV.pfl, percolatorProgram: P, sourceToken: malTok, amount: MAL_DEP, receiptSigner: true }),
      dIx(protoTok, creatorTok, bufTok, BV.pfl, BV.vault)], [malRec.kp, mal]);
    if (errA !== null) { check("ATK.jit-capture-bounded", false, `mal's deposit + Distribute tx refused: ${errA}`); check("ATK.lump-stays-held", false, "no JIT Distribute landed"); }
    else {
    const a1 = await snap(); const paid = a1.lp - b.lp - MAL_DEP; lpPaid.push(paid);
    const rcpt = parsePvReceipt(await acct(malRec.kp.publicKey)), x = planOf(b, rcpt.lastDepositSlot);
    await waitSlot(rcpt.lastDepositSlot + LP_LOCKUP + 2n);
    const errB = await trySend([pvWithdraw(PVP, V, { vault: BV.vault, receipt: malRec.kp.publicKey, owner: mal.publicKey, vaultPortfolio: BV.pfl, percolatorProgram: P, destToken: malTok, burnShares: rcpt.shares })], [mal]);
    const profit = (await tokBal(malTok)) - MAL_DEP;
    console.log(`ATK-JIT detail: bucket ${x.bucket} (held ${b.rec.heldLp} + new LP ${x.wL}); bind slot ${b.rec.lastLpSlot}, Distribute slot ${rcpt.lastDepositSlot} (dt ${x.dt}); vault donation ${paid} (plan ${x.lPay}); errA ${errA} errB ${errB}`);
    check("ATK.jit-capture-bounded", errA === null && errB === null && paid === x.lPay && paid * LP_DRIP <= x.bucket * x.num && profit <= paid,
      `mal deposit ${MAL_DEP} + first Distribute after the bind (same tx), withdraw after ${LP_LOCKUP} slots: vault donation ${paid} (want the drip ${x.lPay} = bucket ${x.bucket} * ${x.num}/${LP_DRIP}), mal profit ${profit} (${x.bucket > 0n ? (profit * 10000n) / x.bucket : 0n} bps of the lump; v5: ~9900 bps)`);
    check("ATK.lump-stays-held", a1.rec.heldLp === x.held && a1.accrued === x.held, `held after the JIT Distribute ${a1.rec.heldLp} == rewardAccrued ${a1.accrued} (want bucket - drip ${x.held})`); } }

  // ---------------- D2: permissionless distribute (stranger pays): exact 3-way split of the new accrual + a drip of the LP bucket
  await keepFresh();
  await send([
    refreshLeg(P, { dex: DEX, market: MKT, portfolio: pA.kp.publicKey }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: pB.kp.publicKey }),
    trade(P, { dex: DEX, market: MKT, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: QTY }),
  ], [alice, bob]);
  const before = await snap();
  const err2 = await trySendFrom(stranger, [dIx(protoTok, creatorTok, bufTok, BV.pfl, BV.vault)]);
  const after = await snap(); const lp2 = after.lp - before.lp; lpPaid.push(lp2);
  const x2 = planOf(before, after.rec.lastLpSlot);
  check("D2.split-exact", err2 === null && after.p - before.p === x2.wP && after.c - before.c === x2.wC && after.buf - before.buf === x2.wB && after.bt === before.bt,
    err2 ? `Distribute refused: ${err2}` : `new ${x2.a}: protocol +${after.p - before.p} (want ${x2.wP}), buffer +${after.buf - before.buf} (want ${x2.wB}), creator +${after.c - before.c} (want ${x2.wC}); transit ${before.bt}->${after.bt}`);
  check("D2.drip", err2 === null && lp2 === x2.lPay && lp2 < x2.bucket && after.rec.heldLp === x2.held && after.accrued === x2.held,
    `LP bucket ${x2.bucket} (held ${before.rec.heldLp} + new ${x2.wL}): vault +${lp2} (want drip ${x2.lPay} = bucket * ${x2.num}/${LP_DRIP}, dt ${x2.dt} since ${before.rec.lastLpSlot}), held ${after.rec.heldLp} == rewardAccrued ${after.accrued} (want ${x2.held})`);
  check("D2.dex-buckets", before.d.totalRewards - after.d.totalRewards === x2.a + before.rec.heldLp - x2.held && after.d.totalBuffer - before.d.totalBuffer === x2.wB && after.d.totalCapital - before.d.totalCapital === lp2
    && before.vault - after.vault === x2.wP + x2.wC && before.d.vaultBalance - after.d.vaultBalance === x2.wP + x2.wC,
    `Dex F -${before.d.totalRewards - after.d.totalRewards}, B +${after.d.totalBuffer - before.d.totalBuffer}, C +${after.d.totalCapital - before.d.totalCapital}, V -${before.d.vaultBalance - after.d.vaultBalance}, SPL vault -${before.vault - after.vault} (= protocol + creator)`);
  await conservation("D2.conservation-after-distribute");

  // ---------------- DR: r3 #5: after a gap longer than minLpLockup, one Distribute pays only minLpLockup slots of drip (bucket * 150 / 1200 = 1/8)
  await waitSlot(after.rec.lastLpSlot + LP_LOCKUP + 30n);
  { const b = await snap(); const err = await trySend([dIx(protoTok, creatorTok, bufTok, BV.pfl, BV.vault)], []); const a = await snap(); const lp = a.lp - b.lp; lpPaid.push(lp);
    const want = b.rec.heldLp <= LP_DRIP ? b.rec.heldLp : (b.rec.heldLp * LP_LOCKUP) / LP_DRIP, gap = a.rec.lastLpSlot - b.rec.lastLpSlot;
    check("DR.capped-drip", err === null && b.rec.heldLp > LP_DRIP && gap > LP_LOCKUP && lp === want && a.rec.heldLp === b.rec.heldLp - want && a.accrued === a.rec.heldLp && lp * 8n <= b.rec.heldLp,
      err ? `Distribute refused: ${err} (held ${b.rec.heldLp})` : `gap ${gap} > ${LP_LOCKUP} slots: vault +${lp} (want bucket ${b.rec.heldLp} * ${LP_LOCKUP}/${LP_DRIP} = ${want}, at most 1/8), held ${a.rec.heldLp} == rewardAccrued ${a.accrued}`); }

  // ---------------- LV: r2 #2 (Distribute side): every LP leaves the bound vault; new LP legs are held in Core, never donated into dead shares
  { const dr = parsePvReceipt(await acct(daveRec.kp.publicKey));
    const errW = await trySend([pvWithdraw(PVP, V, { vault: BV.vault, receipt: daveRec.kp.publicKey, owner: dave.publicKey, vaultPortfolio: BV.pfl, percolatorProgram: P, destToken: daveTok, burnShares: dr.shares })], [dave]);
    const sh = parsePvVault(await acct(BV.vault)).totalShares;
    check("LV.vault-emptied", errW === null && sh === 1000n, errW ? `dave's full withdraw refused: ${errW}` : `dave withdrew all ${dr.shares} shares: vault totalShares ${sh} (dead only)`);
    await keepFresh();
    await send([
      refreshLeg(P, { dex: DEX, market: MKT, portfolio: pA.kp.publicKey }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: pB.kp.publicKey }),
      trade(P, { dex: DEX, market: MKT, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: QTY }),
    ], [alice, bob]);
    const b = await snap(); const a0 = b.accrued - b.rec.heldLp, wL = (a0 * LP_BPS) / 10_000n;
    const err = await trySend([dIx(protoTok, creatorTok, bufTok, BV.pfl, BV.vault)], []); const a = await snap(); const lp = a.lp - b.lp; lpPaid.push(lp);
    check("LV.dead-vault-holds", err === null && lp === 0n && a.rec.heldLp === b.rec.heldLp + wL && a.accrued === a.rec.heldLp && a.rec.lastLpSlot > b.rec.lastLpSlot,
      err ? `Distribute refused: ${err}` : `vault without live LP: donation ${lp} (want 0, v5 donated into dead shares), held ${a.rec.heldLp} == rewardAccrued ${a.accrued} (want the undripped ${b.rec.heldLp} + the new LP leg ${wL}); drip clock restarted ${b.rec.lastLpSlot} -> ${a.rec.lastLpSlot}`); }

  // ---------------- D3: dust: protocol share floors to 0 -> the zero share must be skipped (Core reads 0 as "all")
  const DUST_QTY = 1n; // notional ceil(1 * ~100.3e6 / 1e6) = 101 atoms -> fee ceil(101*10/1e4) = 1 per side -> accrued 2
  await keepFresh(); const dustMark = parseMarket(await acct(MKT)).markPrice;
  await send([
    refreshLeg(P, { dex: DEX, market: MKT, portfolio: pA.kp.publicKey }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: pB.kp.publicKey }),
    trade(P, { dex: DEX, market: MKT, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: DUST_QTY }),
  ], [alice, bob]);
  { const b = await snap(); const Ad = b.accrued - b.rec.heldLp;
    check("D3.dust-accrued", Ad === 2n * fee(DUST_QTY, dustMark, params.tradeFeeBps) && (Ad * PROTOCOL_BPS) / 10_000n === 0n && (Ad * BUFFER_BPS) / 10_000n === 0n && (Ad * LP_BPS) / 10_000n === 0n, `dust accrued ${Ad} atoms; protocol, buffer and LP shares floor to 0`);
    const dustErr = await trySend([dIx(protoTok, creatorTok, bufTok, BV.pfl, BV.vault)], []); const a = await snap(); lpPaid.push(a.lp - b.lp);
    check("D3.dust-split", dustErr === null && a.p === b.p && a.c - b.c === Ad && a.accrued === b.rec.heldLp && a.rec.cumCreator === b.rec.cumCreator + Ad && a.rec.distributions === b.rec.distributions + 1n,
      dustErr === null ? `protocol +${a.p - b.p} (want 0), creator +${a.c - b.c} (want ${Ad}); rewardAccrued ${a.accrued} == held ${b.rec.heldLp}` : `Distribute REFUSED: ${dustErr}`); }

  // ---------------- Z: whole-run conservation of the fee flow: every fee atom is paid out (protocol, creator, buffer, vault) or held
  { const r = parseMarketRecord(await acct(REC)), mz = parseMarket(await acct(MKT)), bufEnd = mz.buffer;
    const totalFees = r.cumProtocol + r.cumBuffer + r.cumLp + r.cumCreator + r.heldLp;
    const paidTok = (await tokBal(protoTok)) + (await tokBal(creatorTok)), lpSum = lpPaid.reduce((x, y) => x + y, 0n);
    check("Z.fees-conserved", paidTok === r.cumProtocol + r.cumCreator && bufEnd - bufStart === r.cumBuffer && lpSum === r.cumLp && mz.rewardAccrued === r.heldLp,
      `fees ${totalFees}: protocol+creator tokens ${paidTok} == counters ${r.cumProtocol + r.cumCreator}; buffer +${bufEnd - bufStart} == ${r.cumBuffer}; vault donations ${lpSum} == cumLp ${r.cumLp}; held ${r.heldLp} == rewardAccrued ${mz.rewardAccrued}`); }
  await conservation("Z.conservation-end");

  // ---------------- R: F3 + r2 #5 on a terminal market: launched, traded flat, wound down (stale oracle, permissionless Op 14) and RESOLVED.
  // Op 24 is refused after RESOLVED (VaultOps.lean:191), so the 12% buffer leg goes to the PROTOCOL; no vault is bound, so (v6) the LP bucket
  // goes to the protocol too (end state: rewardAccrued 0, the Core market can close); the creator gets only its 36%.
  {
    const STALE = 316n; // r12 (council r12 #4): the adapter-class maxStaleness floor is Launcher.lean THEOREM 41a (was 20)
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
    for (let i = 0; i < 1200 && BigInt(await conn.getSlot("confirmed")) <= lastOracle + STALE + 2n; i++) await new Promise((r) => setTimeout(r, 500));
    const wErr = await trySend([startWindDown(P, { market: RMKT }), resolveMarket(P, { dex: DEX, market: RMKT })], []);
    const mr = parseMarket(await acct(RMKT));
    check("R0.resolved", wErr === null && mr.statusName === "Resolved", wErr ? `wind-down/resolve refused: ${wErr}` : `stale oracle > ${STALE} slots: permissionless Op 14 + ResolveMarket -> ${mr.statusName}`);
    const Ar = mr.rewardAccrued;
    const rp = (Ar * PROTOCOL_BPS) / 10_000n, rb = (Ar * BUFFER_BPS) / 10_000n, rl = (Ar * LP_BPS) / 10_000n, rc = Ar - rp - rb - rl;
    const [rSplit] = deriveSplitPda(LP, RREC); const rBufTok = await tokFor(rSplit);
    const b0 = { p: await tokBal(protoTok), c: await tokBal(creatorTok), buf: mr.buffer };
    const dErr = await trySendFrom(creator, [distribute(LP, { cfg: cfg.kp.publicKey, record: RREC, percolator: P, dex: DEX, market: RMKT, splitPda: rSplit, mint: MINT, dexVault: VAULT,
      protocolTok: protoTok, creatorTok, tokenProgram: TOKEN_PROGRAM_ID, bufTok: rBufTok, lpPortfolio: NOT_BOUND, lpVault: NOT_BOUND_V })]);
    const b1 = { p: await tokBal(protoTok), c: await tokBal(creatorTok), buf: parseMarket(await acct(RMKT)).buffer };
    const rr = parseMarketRecord(await acct(RREC)), m3 = parseMarket(await acct(RMKT));
    check("R1.resolved-buffer-and-lp-to-protocol", dErr === null && b1.p - b0.p === rp + rb + rl && b1.c - b0.c === rc && b1.buf === b0.buf && m3.rewardAccrued === 0n && rr.heldLp === 0n,
      dErr ? `Distribute refused: ${dErr}` : `RESOLVED, no vault, accrued ${Ar}: protocol +${b1.p - b0.p} (want 20% + the 12% buffer leg + the 32% LP bucket = ${rp + rb + rl}), creator +${b1.c - b0.c} (want 36% = ${rc}), buffer +${b1.buf - b0.buf}; rewardAccrued ${m3.rewardAccrued}, held ${rr.heldLp} (want 0: end state, v5 kept ${rl} forever)`);
    await conservation("R1.conservation");
  }

  const failed = rows.filter((x) => !x.ok).length;
  const res = { launcher: LP.toBase58(), cfg: cfg.kp.publicKey.toBase58(), market: MKT.toBase58(), record: REC.toBase58(), splitPda: SPLIT.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nLAUNCHER E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
