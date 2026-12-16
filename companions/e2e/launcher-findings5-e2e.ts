/**
 * Council lean-launcher-r5 finding rows (launcher v9 fixes), runnable on the r5-reviewed v8 ELF (c2946546, LAUNCHER_V=8: expected RED on
 * the finding rows, with the v8 client) and on v9 (default: GREEN). Every row asserts the SAFE behaviour.
 * Feed: the registered leg is the real Pyth SOL/USD push PDA (registered through RegisterFeed: push PDA, Full, feed id) holding MOCK
 * PriceUpdateV2 bytes written at that address with the receiver as owner (surfnet_setAccount; the price source is the cheatcode, the
 * checks under test are not): the rows need prices that no live feed has (sub-cent E6 levels). Rows:
 *   Z  (r5 #1 veto + LOW band): Activate refuses a market whose Core step is 0 at the halved rate (1500 E6 at maxMoveBps 2 / 6, 7000 at 2);
 *        on v8 the row also shows the freeze (verified, OI open, feed moves, mark does not). Z0 / Z6 are the moving controls.
 *   UM (r5 #1 "Unverify when the price falls below"): a verified market whose mark falls below resolution is un-verified by anyone.
 *   X  (r5 #2): a seeded EWMA must be within half a Core step of the feed (creator initEwma 0.6% off at mv 100; honest crank then a
 *        0.3% feed drift at mv 50; X4 alpha 10000, 3x); X3: re-activation after convergence works; X5: re-activation on a live feed
 *        (+1 bps per crank) works (RED on the exact-equality dev build 52600128).
 *   EW (r5 #3): v8's EWMA floors (alpha 100 / maxDev 10) and a clamp reach below one Core step are refused; EW3 control shows a v9-term
 *        verified mark reaching the feed after a 1% move within 10 cranks.
 *   ST (r5 LOW): Activate refuses a WINDDOWN market; UnverifyMark clears a verified market that wound down.
 *   C  (client): isOurMarket drops ours once the mark lost resolution or the market is not ACTIVE.
 * Rows marked [v9-only] test a guard of the new Op 9 (mutant kill rows); on v8 they print SKIP and are not RED evidence.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON) + LAUNCHER_V=8|9|10 (default 10).
 * v10 (council lean-launcher-r6 #4): Activate needs resolution HEADROOM (halved step >= 2), so the Z6 edge control moves from 10000 to
 * 20000 E6 at maxMoveBps 2 on v10 (10000 is now refused, launcher-findings6 R1); every other row is unchanged.
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, initPortfolio, depositCollateral, trade, deriveOracleAuth, adapterInit, adapterCrank, startWindDown } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { pvInitVault, pvDeposit, pvWithdraw, parsePvVault, parsePvReceipt, deriveVaultAuthority, PV_VAULT_SIZE, PV_RECEIPT_SIZE, PV_PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/percolator-vault.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import {
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, distribute, activate, bindVault, unverify, retireFeed,
  parseMarketRecord, parseFeedRegistry, LaunchParams, FEED_REGISTRY_SIZE, derivePushFeed, registerFeed, refreshFeed, PYTH_PUSH_PROGRAM, PYTH_RECEIVER, PYTH_DEVNET_FEEDS,
} from "../client/launcher.js";
import * as clientV10 from "../client/launcher.js";
import * as clientV9 from "./legacy/launcher-client-v9.js";
import * as clientV8 from "./legacy/launcher-client-v8.js";
import { oracleLegKeys } from "../client/launcher.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const LV = process.env.LAUNCHER_V === "8" ? 8 : process.env.LAUNCHER_V === "9" ? 9 : 10;
const CL: any = LV === 10 ? clientV10 : LV === 9 ? clientV9 : clientV8; // the client reviewed with each ELF (isOurMarket rows)
const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault), OAM = new PublicKey(mani.oracleAmmMatcher);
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
const errCode = (msg: string) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg); return m ? parseInt(m[1], 16) : null; };
async function trySend(ixs: TransactionInstruction[], signers: Keypair[]): Promise<string | null> {
  try { await send(ixs, signers); return null; } catch (e: any) {
    let logs: string[] = e?.logs ?? e?.transactionLogs ?? [];
    if (!logs.length) { try { const sim = await conn.simulateTransaction(new Transaction().add(...ixs), [funder, ...signers.filter((k) => !k.publicKey.equals(funder.publicKey))]);
      logs = sim.value.logs ?? []; if (sim.value.err && (sim.value.err as any).InstructionError?.[1]?.Custom !== undefined) logs.push(`custom program error: 0x${(sim.value.err as any).InstructionError[1].Custom.toString(16)}`); } catch { /* ignore */ } }
    return `${`${e?.message ?? e}`.slice(0, 160)} ${logs.filter((l) => /error|failed/i.test(l)).slice(-2).join(" | ")}`.slice(0, 500); }
}
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  const err = await trySend(ixs, signers);
  if (err === null) { check(id, false, `${why}: LANDED, expected error ${code}`); return false; }
  const got = errCode(err); check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + err.slice(0, 160)} (want ${code})`); return true;
}
async function rentFor(n: number) { return conn.getMinimumBalanceForRentExemption(n); }
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
async function clockNow() { const c = await acct(SYSVAR_CLOCK_PUBKEY); return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; }
async function setRawAccount(key: PublicKey, owner: PublicKey, data: Buffer) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports: 30_000_000, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
async function waitSlot(target: bigint) { for (let i = 0; i < 3000 && BigInt(await conn.getSlot("confirmed")) < target; i++) await new Promise((r) => setTimeout(r, 400)); }
const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
const fund = async (k: PublicKey, lamports = 50_000_000) => sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k, lamports })), [funder], { commitment: "confirmed" });

/** PriceUpdateV2 price in E6 (i64 price @73, i32 expo @89), as Toly's parser scales it (floor) */
function pythE6(b: Buffer): bigint {
  const price = b.readBigInt64LE(73), expo = b.readInt32LE(89);
  return expo < 0 ? (price * 1_000_000n) / 10n ** BigInt(-expo) : price * 1_000_000n * 10n ** BigInt(expo);
}


const EWMA_OFF = 296; // OracleAdapter AdpOff.ewmaPrice (percolator-cli constants.ts)
type Feed = { sym: "SOL"; key: PublicKey; bump: number; feedId: Buffer; last?: Buffer };
async function setPx(f: Feed, priceE6: bigint, confBps = 4n): Promise<bigint> {
  const { slot, ts } = await clockNow();
  const b = mockPythBytes({ authority: f.key, feedId: f.feedId.toString("hex"), priceE6, confE6: (priceE6 * confBps) / 10_000n, publishTime: ts, postedSlot: slot > 0n ? slot - 1n : 0n });
  f.last = b; await setRawAccount(f.key, PYTH_RECEIVER, b); return priceE6;
}

async function main() {
  console.log(`launcher r5 findings e2e (launcher v${LV}, mock Pyth bytes at the real SOL push PDA): RPC ${(() => { try { return new URL(RPC).host; } catch { return "?"; } })()} core ${P.toBase58()} launcher ${LP.toBase58()}`);
  const protocolOwner = Keypair.generate(), creator = Keypair.generate(), stranger = Keypair.generate();
  for (const k of [protocolOwner, creator, stranger]) await fund(k.publicKey);
  const SOL: Feed = { sym: "SOL", key: new PublicKey(PYTH_DEVNET_FEEDS.SOL.pda), bump: PYTH_DEVNET_FEEDS.SOL.bump, feedId: Buffer.from(PYTH_DEVNET_FEEDS.SOL.feedId, "hex") };
  await setPx(SOL, 55_000_000n);
  const cfg = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), reg = await newProgAcct(LP, FEED_REGISTRY_SIZE);
  const REG = reg.kp.publicKey, CFG = cfg.kp.publicKey;
  await send([cfg.ix, reg.ix, initLauncher(LP, { cfg: CFG, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 3200n, minTradeFeeBps: 5n, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY, feedOwners: [PYTH_RECEIVER, Keypair.generate().publicKey, Keypair.generate().publicKey],
    authority: funder.publicKey, minLpLockup: 150n, lpDripSlots: 1200n, registry: REG, pythPushProg: PYTH_PUSH_PROGRAM })], [cfg.kp, reg.kp]);
  { const e = await trySend([registerFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, feed: SOL.key, feedType: 1, shard: 0, bump: SOL.bump })], [protocolOwner]);
    if (e) throw new Error(`RegisterFeed SOL push PDA refused: ${e}`); }

  const base: LaunchParams = { initPrice: 1n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 1n, maxStaleness: 1500n, minMm: 1000n };
  const MAXOI = 10_000_000_000_000n;
  const withPrice = (p: LaunchParams, initPrice: bigint): LaunchParams => { const mo = 10n ** 18n / initPrice; return { ...p, initPrice, maxOi: mo > MAXOI ? MAXOI : mo }; };
  const mkLaunch = async (p: LaunchParams) => {
    const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [splitPda, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: CFG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda, bump, bufBump, params: { ...p, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
    return { REC: rec.kp.publicKey, MKT: mkt.kp.publicKey, adp, split: splitPda, bufPool };
  };
  type Mk = Awaited<ReturnType<typeof mkLaunch>>;
  type Ewma = { alpha: bigint; maxDev: bigint; init: bigint };
  const setupOracle = async (T: Mk, ewma?: Ewma) => {
    const ix = adapterInit(OA, { cfg: T.adp.publicKey, payer: funder.publicKey, percolator: P, market: T.MKT, feed: SOL.key, feedType: 1, maxFeedAge: 60n, maxConfBps: 50n, fundingBpsPerStep: 0n, feedId: SOL.feedId });
    if (ewma) { const d = Buffer.alloc(117); ix.data.copy(d, 0, 0, Math.min(ix.data.length, 92)); d.writeUInt8(0, 92); d.writeBigUInt64LE(ewma.alpha, 93); d.writeBigUInt64LE(ewma.maxDev, 101); d.writeBigUInt64LE(ewma.init, 109); ix.data = d; }
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: T.adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }), ix,
      insInitPool(IM, { payer: funder.publicKey, market: T.MKT, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 })], [T.adp]);
  };
  const crankIx = (T: Mk) => adapterCrank(OA, { cfg: T.adp.publicKey, market: T.MKT, feed: SOL.key, percolator: P });
  const actIx = (T: Mk) => activate(LP, { cfg: CFG, record: T.REC, market: T.MKT, adapterCfg: T.adp.publicKey, bufPool: T.bufPool, registry: REG, legs: [{ feed: SOL.key, idx: 0 }] });
  const uvIx = (T: Mk) => unverify(LP, { cfg: CFG, record: T.REC, oracleCfg: T.adp.publicKey, registry: REG, legs: [{ feed: SOL.key, idx: 0 }] });
  // Op 9 bytes built here (the v8 client has no builder): [9], accounts cfg, record (W), market
  const umIx = (T: Mk, market?: PublicKey) => new TransactionInstruction({ programId: LP, keys: [{ pubkey: CFG, isSigner: false, isWritable: false }, { pubkey: T.REC, isSigner: false, isWritable: true },
    { pubkey: market ?? T.MKT, isSigner: false, isWritable: false }], data: Buffer.from([9]) });
  const verifiedOf = async (T: Mk) => parseMarketRecord(await acct(T.REC)).verified;
  const mk = async (T: Mk) => parseMarket(await acct(T.MKT));
  const label = async (T: Mk) => { const ri = await conn.getAccountInfo(T.REC, "confirmed");
    return CL.isOurMarket({ recordOwner: ri!.owner, recordData: ri!.data as Buffer, market: T.MKT, launcherId: LP, canonicalCfgs: [CFG], registryData: await acct(REG),
      oracleCfgData: await acct(T.adp.publicKey), marketData: await acct(T.MKT), marketOwner: (await conn.getAccountInfo(T.MKT, "confirmed"))?.owner, cfgData: await acct(CFG), curSlot: (await clockNow()).slot, feedData: await feedsOfCfg(T.adp.publicKey), ...(await feedInfoOf(T.adp.publicKey)) }); };
  const alice = Keypair.generate(), bob = Keypair.generate();
  const [aliceTok, bobTok] = [await tokFor(alice.publicKey), await tokFor(bob.publicKey)];
  for (const t of [aliceTok, bobTok]) await mintTo(conn, funder, MINT, t, funder, 40_000_000_000n, [], { commitment: "confirmed" });
  const pfl2 = async (amt = 500_000_000n) => { const pA = await newProgAcct(P, PORTFOLIO_SIZE), pB = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pA.ix, initPortfolio(P, { dex: DEX, portfolio: pA.kp.publicKey, owner: alice.publicKey }), pB.ix, initPortfolio(P, { dex: DEX, portfolio: pB.kp.publicKey, owner: bob.publicKey }),
      depositCollateral(P, V, { portfolio: pA.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: amt }), depositCollateral(P, V, { portfolio: pB.kp.publicKey, depositor: bob.publicKey, sourceToken: bobTok, amount: amt })], [pA.kp, alice, pB.kp, bob]);
    return [pA.kp.publicKey, pB.kp.publicKey]; };
  /** alice long / bob short open ~$1,000 of OI at the current mark (capped at the market's maxOi) */
  const openOi = async (T: Mk) => { const m = await mk(T); let qty = 10n ** 15n / m.markPrice; if (qty > m.maxOi / 2n) qty = m.maxOi / 2n; const [sA, sB] = await pfl2();
    return trySend([trade(P, { dex: DEX, market: T.MKT, longPortfolio: sA, longOwner: alice.publicKey, shortPortfolio: sB, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty })], [alice, bob]); };
  /** a crank at least 3 slots after the last one (Core's full step, not the consecutive-slot half step), feed re-stamped fresh */
  const crankLater = async (T: Mk) => { const m = await mk(T); await waitSlot(m.lastOracleSlot + 3n); await setPx(SOL, pythE6(SOL.last!)); return trySend([crankIx(T)], []); };
  const offBps = (mark: bigint, px: bigint) => ((mark > px ? mark - px : px - mark) * 10_000n) / px;
  const v9only = (id: string) => { if (LV < 9) { console.log(`SKIP ${id}: [v9-only] guard of Op 9 (absent on v8; not RED evidence)`); return false; } return true; };

  // ST markets first (they need maxStaleness = 316 slots (r12 adapter minimum) of oracle silence before Op 14 can wind them down; the other rows run meanwhile)
  const stTerms = { ...base, maxStaleness: 316n }; // r12: the adapter-class minimum (LaunchMarket refuses < 316)
  await setPx(SOL, 55_000_000n);
  const ST_V = await mkLaunch(withPrice(stTerms, 55_000_000n)); await setupOracle(ST_V); await setPx(SOL, 55_000_000n);
  const stVe = await trySend([crankIx(ST_V), actIx(ST_V)], []);
  const ST_U = await mkLaunch(withPrice(stTerms, 55_000_000n)); await setupOracle(ST_U); await setPx(SOL, 55_000_000n);
  await trySend([crankIx(ST_U)], []);

  // ---------------- Z (r5 #1 veto): clamp resolution at Activate
  const zRow = async (id: string, px: bigint, mv: bigint, moves: bigint[], wantRefused: boolean, why: string) => {
    await setPx(SOL, px); const T = await mkLaunch(withPrice({ ...base, maxMoveBps: mv }, px)); await setupOracle(T); await setPx(SOL, px);
    const ae = await trySend([crankIx(T), actIx(T)], []); const v = await verifiedOf(T);
    const step = (px * mv) / 10_000n, half = (px * (mv >> 1n)) / 10_000n;
    let tail = "";
    if (ae === null && v !== 0) { // verified: open OI and move the feed; report whether the mark follows
      const te = await openOi(T); const m0 = await mk(T); const marks: bigint[] = [];
      for (const f of moves) { await setPx(SOL, f); for (let i = 0; i < 3; i++) await crankLater(T); marks.push((await mk(T)).markPrice); }
      tail = `; verified with OI ${m0.oiLong} (${te ?? "trade ok"}): feed ${moves.join("/")} -> mark after 3 spaced cranks each ${marks.join("/")}${marks.every((x) => x === m0.markPrice) ? " (FROZEN)" : ""}`;
    }
    if (wantRefused) check(id, ae !== null && errCode(ae) === LERR.markResolution && v === 0,
      `${why}: price ${px} E6, maxMoveBps ${mv}: Core step ${step}, halved ${half}; [crank, Activate] ${ae ? `refused ${errCode(ae)}` : "LANDED"} -> verified ${v} (want refused ${LERR.markResolution})${tail}`);
    else check(id, ae === null && v === 1 && /mark after/.test(tail) && !/FROZEN/.test(tail),
      `${why}: price ${px} E6, maxMoveBps ${mv}: Core step ${step}, halved ${half}; [crank, Activate] ${ae ?? "ok"} -> verified ${v}${tail}`);
    return T;
  };
  await zRow("Z0.control-55usd-move2-moves", 55_000_000n, 2n, [55_550_000n], false, "control: SOL-like price");
  await zRow("Z1.freeze-1500-move2-refused", 1_500n, 2n, [1_650n, 3_000n, 750n], true, "veto row: $0.0015 at the minimum canonical maxMoveBps");
  await zRow("Z3.freeze-1500-move6-refused", 1_500n, 6n, [3_000n], true, "threshold row: step 1500*6/1e4 = 0");
  await zRow("Z5.halved-7000-move2-refused", 7_000n, 2n, [7_700n], true, "LOW band [5000, 10000): full step 1, consecutive-slot step 0");
  if (LV >= 10) await zRow("Z6.edge-20000-move2-moves", 20_000n, 2n, [22_000n], false, "edge control (v10 headroom): halved step exactly 2");
  else await zRow("Z6.edge-10000-move2-moves", 10_000n, 2n, [11_000n], false, "edge control: halved step exactly 1");

  // ---------------- UM (r5 #1): a verified market whose mark falls below resolution is un-verified by anyone
  { await setPx(SOL, 20_000n); const T = await mkLaunch(withPrice({ ...base, maxMoveBps: 2n }, 20_000n)); await setupOracle(T); await setPx(SOL, 20_000n);
    const ae = await trySend([crankIx(T), actIx(T)], []); const v0 = await verifiedOf(T);
    await setPx(SOL, 5_000n); const ce = await crankLater(T); const m = await mk(T); // empty market: the crank snaps the mark to the feed
    const l = await label(T);
    check("C5.label-drops-below-resolution", ae === null && v0 === 1 && m.markPrice === 5_000n && l.ours === false,
      `verified at 20000 E6 (${ae ?? "ok"}), feed falls to 5000, crank (${ce ?? "ok"}) -> mark ${m.markPrice} (halved step ${(m.markPrice * 1n) / 10_000n}): isOurMarket ours ${l.ours} (want false: a trade now would freeze it) ${l.why ?? ""}`);
    const e7 = await trySend([uvIx(T)], []); const e9 = await trySend([umIx(T)], []); const v1 = await verifiedOf(T);
    check("UM1.unverify-below-resolution", v0 === 1 && v1 === 0,
      `mark ${m.markPrice} below resolution on a verified market: Unverify (op 7) ${e7 ? `refused ${errCode(e7)}` : "ok"}, UnverifyMark (op 9) ${e9 ? `refused ${errCode(e9) ?? e9.slice(0, 60)}` : "ok"} -> verified ${v1} (want 0: anyone can withdraw the label)`);
    if (v9only("UM2.unverify-mark-healthy-refused")) {
      await setPx(SOL, 55_000_000n); const H = await mkLaunch(withPrice({ ...base, maxMoveBps: 2n }, 55_000_000n)); await setupOracle(H); await setPx(SOL, 55_000_000n);
      const he = await trySend([crankIx(H), actIx(H)], []);
      await expectFail("UM2.unverify-mark-healthy-refused", [umIx(H)], [], LERR.stillValid, `healthy verified market (${he ?? "ok"}): UnverifyMark`);
      if (v9only("UM3.unverify-mark-other-market")) await expectFail("UM3.unverify-mark-other-market", [umIx(H, T.MKT)], [], LERR.mktMismatch, "UnverifyMark of a healthy record with another (low-priced) market account");
      const l2 = await label(H); check("C6.healthy-verified-is-ours", l2.ours === true, `healthy verified market: isOurMarket ours ${l2.ours} ${l2.why ?? ""}`);
    }
  }

  // ---------------- X (r5 #2): a seeded EWMA must be within half a Core step of the raw feed at Activate (v9 terms, so v9 reaches the EWMA check)
  const XT = { alpha: 5_000n, maxDev: 100n };
  { const px = await setPx(SOL, 55_000_000n); const T = await mkLaunch(withPrice({ ...base, maxMoveBps: 100n, imBps: 2000n, mmBps: 1000n }, px));
    await setupOracle(T, { ...XT, maxDev: 200n, init: (px * 10_060n) / 10_000n }); await setPx(SOL, px);
    await expectFail("X1.creator-ewma-60bps-refused", [actIx(T)], [], LERR.markOffFeed, `mark ${(await mk(T)).markPrice} == feed ${px}, creator initEwma +60 bps (inside v8's one-step band at maxMoveBps 100), Activate alone`); }
  { const px = await setPx(SOL, 55_000_000n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, { ...XT, init: 0n }); await setPx(SOL, px);
    const ce = await trySend([crankIx(T)], []); const px2 = await setPx(SOL, (px * 10_030n) / 10_000n);
    const ae = await trySend([actIx(T)], []); const v = await verifiedOf(T);
    check("X2.ewma-drift-30bps-refused", ce === null && ae !== null && errCode(ae) === LERR.markOffFeed && v === 0,
      `honest crank seeded the EWMA at ${px} (${ce ?? "ok"}); feed drifts to ${px2} (+30 bps); Activate without a crank ${ae ? `refused ${errCode(ae)}` : "LANDED"} -> verified ${v} (want ${LERR.markOffFeed})`);
  }
  // X4 (guard): alpha 10000 still runs OA's outlier clamp around the stored EWMA, so a seeded EWMA must equal the feed there too
  { const px = await setPx(SOL, 55_000_000n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, { alpha: 10_000n, maxDev: 100n, init: px * 3n }); await setPx(SOL, px);
    await expectFail("X4.alpha-10000-seeded-ewma-refused", [actIx(T)], [], LERR.markOffFeed, `alpha 10000 / maxDev 100, creator initEwma 3x, mark ${(await mk(T)).markPrice} == feed ${px}, Activate alone (each crank would push prev±1% toward 3x)`); }
  // X3 liveness (same state as X2 on a fresh market): crank on the flat feed until the EWMA has converged, then [crank, Activate] lands
  { const px = await setPx(SOL, 55_000_000n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, { ...XT, init: 0n }); await setPx(SOL, px);
    await trySend([crankIx(T)], []); const px2 = await setPx(SOL, (px * 10_030n) / 10_000n);
    let n = 0; for (; n < 40; n++) { await crankLater(T); const a = await acct(T.adp.publicKey); if (a.readBigUInt64LE(EWMA_OFF) === px2) break; }
    const m = await mk(T); await waitSlot(m.lastOracleSlot + 2n); await setPx(SOL, px2);
    const e3 = await trySend([crankIx(T), actIx(T)], []); const v3 = await verifiedOf(T);
    check("X3.reactivate-after-convergence", e3 === null && v3 === 1, `feed drifted +30 bps after the seed; after ${n + 1} cranks on the flat feed the EWMA == feed: [crank, Activate] ${e3 ?? "ok"} -> verified ${v3}`); }

  // X5 (liveness, attacker re-read of v9 dev build 52600128; r7 revision, council lean-launcher-r7 #1): Activate needs the seeded EWMA to EQUAL the
  // feed (no tolerance, so a creator's seed cannot pull the mark). On a feed that ticks +1 bps before EVERY crank the EWMA always lags by about one
  // tick, so Activate is refused 1130 while the ticking lasts (accepted, documented: someone must pay a Pyth update per slot to keep it up, no money
  // moves, the label stays off); once the feed is flat the every-slot cranks settle the EWMA (ceiling blend) and the same Activate lands.
  { const px = await setPx(SOL, 55_000_000n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, { ...XT, init: 0n }); await setPx(SOL, px);
    await trySend([crankIx(T)], []); let f = await setPx(SOL, (px * 10_030n) / 10_000n);
    for (let i = 0; i < 8; i++) { f = await setPx(SOL, f + f / 10_000n); await crankLater(T); }
    const m = await mk(T); await waitSlot(m.lastOracleSlot + 3n); f = await setPx(SOL, f + f / 10_000n);
    const e5 = await trySend([crankIx(T), actIx(T)], []); const v5 = await verifiedOf(T); const ew = (await acct(T.adp.publicKey)).readBigUInt64LE(EWMA_OFF);
    check("X5.live-ticking-feed-refused-until-settled", e5 !== null && errCode(e5) === LERR.markOffFeed && v5 === 0,
      `feed +30 bps after the seed, then +1 bps before each of 8 cranks (live feed): [crank, Activate] ${e5 ? `refused ${errCode(e5)}` : "ok"} -> verified ${v5} (want ${LERR.markOffFeed} and 0); EWMA ${ew} vs feed ${f} (gap ${f > ew ? f - ew : ew - f})`);
    let n = 0; for (; n < 40; n++) { await crankLater(T); if ((await acct(T.adp.publicKey)).readBigUInt64LE(EWMA_OFF) === f) break; }
    const m2 = await mk(T); await waitSlot(m2.lastOracleSlot + 2n); await setPx(SOL, f);
    const e6 = await trySend([crankIx(T), actIx(T)], []); const v6 = await verifiedOf(T);
    check("X5b.flat-feed-settles-then-activates", e6 === null && v6 === 1, `the feed stops ticking: after ${n + 1} cranks EWMA == feed: [crank, Activate] ${e6 ? `refused ${errCode(e6)}` : "ok"} -> verified ${v6} (want 1)`); }

  // ---------------- EW (r5 #3): EWMA terms whose one-crank reach is below one Core step are refused
  for (const [id, a, d, mv, why] of [["EW1.v8-floors-refused", 100n, 10n, 50n, "v8 canonical floors alpha 100 / maxDev 10 (10 ppm per crank)"],
      ["EW2.reach-below-step-refused", 5_000n, 10n, 50n, "alpha 5000 / maxDev 10: alpha*maxDev 5e4 < maxMoveBps*1e4 5e5 (clamp reach 5 bps per crank < Core step 50 bps)"]] as [string, bigint, bigint, bigint, string][]) {
    const px = await setPx(SOL, 55_000_000n); const T = await mkLaunch(withPrice({ ...base, maxMoveBps: mv }, px)); await setupOracle(T, { alpha: a, maxDev: d, init: 0n }); await setPx(SOL, px);
    const ae = await trySend([crankIx(T), actIx(T)], []); const v = await verifiedOf(T); let tail = "";
    if (ae === null && v !== 0) { const te = await openOi(T); const f = await setPx(SOL, (px * 10_100n) / 10_000n); for (let i = 0; i < 10; i++) await crankLater(T);
      tail = `; verified with OI (${te ?? "trade ok"}), feed +1% -> after 10 cranks mark ${offBps((await mk(T)).markPrice, f)} bps off the feed`; }
    check(id, ae !== null && errCode(ae) === LERR.oracleTerms && v === 0, `${why}, maxMoveBps ${mv}: [crank, Activate] ${ae ? `refused ${errCode(ae)}` : "LANDED"} -> verified ${v} (want ${LERR.oracleTerms})${tail}`);
  }
  { const px = await setPx(SOL, 55_000_000n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, { alpha: 5_000n, maxDev: 100n, init: 0n }); await setPx(SOL, px);
    const ae = await trySend([crankIx(T), actIx(T)], []); const te = await openOi(T); const f = await setPx(SOL, (px * 10_100n) / 10_000n); const offs: bigint[] = [];
    for (let i = 0; i < 10; i++) { await crankLater(T); offs.push(offBps((await mk(T)).markPrice, f)); }
    check("EW3.v9-terms-reach-feed", ae === null && te === null && offs[offs.length - 1] <= 2n,
      `alpha 5000 / maxDev 100 at maxMoveBps 50 (alpha*maxDev = 5e5 = mv*1e4): [crank, Activate] ${ae ?? "ok"}, OI ${te ?? "ok"}; feed +1% -> bps off after each crank ${offs.join(",")} (want <= 2 after 10)`); }

  // ---------------- ST (r5 LOW): Core status at Activate, and UnverifyMark of a wound-down market
  { const m = await mk(ST_U); await waitSlot(m.lastOracleSlot + m.maxStaleness + 2n);
    const w1 = await trySend([startWindDown(P, { market: ST_U.MKT })], []); const w2 = await trySend([startWindDown(P, { market: ST_V.MKT })], []);
    const su = (await mk(ST_U)).status, sv = (await mk(ST_V)).status; await setPx(SOL, 55_000_000n);
    const ae = await trySend([actIx(ST_U)], []); const v = await verifiedOf(ST_U);
    check("ST1.activate-winddown-refused", w1 === null && su === 1 && ae !== null && errCode(ae) === LERR.mktNotActive && v === 0,
      `market wound down by Op 14 (${w1 ?? "ok"}, status ${su}); mark on the feed: Activate ${ae ? `refused ${errCode(ae)}` : "LANDED"} -> verified ${v} (want ${LERR.mktNotActive})`);
    const l = await label(ST_V);
    check("C7.label-drops-winddown", stVe === null && w2 === null && sv === 1 && l.ours === false, `verified market (${stVe ?? "ok"}) wound down (${w2 ?? "ok"}, status ${sv}): isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}`);
    const e9 = await trySend([umIx(ST_V)], []); const v2 = await verifiedOf(ST_V);
    check("UM4.unverify-winddown", stVe === null && sv === 1 && v2 === 0, `verified, then WINDDOWN: UnverifyMark ${e9 ? `refused ${errCode(e9) ?? e9.slice(0, 60)}` : "ok"} -> verified ${v2} (want 0)`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ launcherV: LV, launcher: LP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER R5 FINDINGS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER R5 FINDINGS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
