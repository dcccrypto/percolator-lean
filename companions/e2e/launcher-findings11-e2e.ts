/**
 * findings11 (lane lean-launcher-fix11, council lean-launcher-r11 #3 / #7, owner decision PROD-009; supersedes findings10, whose rows are
 * carried with these changes). ONE grace origin (the last moment a readable price existed): path A strips a print older than
 * maxFeedAge + 120 s = 180 s (r10: 2 x 60 s from the publish time); path B (the state rule) strips a mark older than 316 slots (r10: 300;
 * 316 slots >= 120 s at 380 ms slots). F11_REVIEWED=1 marks a run on the r11-reviewed ELF 7028afb3, RED exactly on
 * U1n U6n A5n G0G1 G3 W1 S1b S1 (G2 / W2 / S2 run on their own markets). U1 / U6 / A5 now at 181 s (stripped on both ELFs). G0G1 / W1 at 179 / 180 s, G2 / W2 at 181 s, G3 121 s.
 * S0 200 / S1b 301 / S1 316 kept, S2 317 stripped. U5's forged / wrong-feed-id bytes are 200 s old (past the grace; fix10 126 s), so
 * a build that reads them strips (kills UrNoPin).
 * Council lean-launcher-r10 finding rows + owner decision PROD-009 (launcher v10 r10 revision, adapter class; chain rows only), runnable on the
 * r10-reviewed ELF (1aebb524, F10_REVIEWED=1: expected RED on the rows marked [RED]) and on the revised ELF (default: GREEN). Every row asserts
 * the SAFE behaviour. Supersedes launcher-findings9-e2e.ts: its rows U1 U2 U2c U3c U4c U5 U6 E1-E3 are carried unchanged; U3 / U4 / U7 are
 * inverted by PROD-009 (W0 / W3 / W4). Feeds: the real Pyth SOL / BTC push PDAs holding MOCK PriceUpdateV2 bytes (as findings6-9).
 * Exact-edge rows run at a FROZEN cluster clock (surfnet_pauseClock: the transaction executes at the frozen slot / unix time, and confirms
 * after surfnet_resumeClock); the mark-age rows use surfnet_timeTravel (absoluteSlot) at a frozen clock.
 *   A  (r10 #1): a fresh pinned print Toly's parser cannot scale is a BAD print, not a revert: A1 [RED] raw price 0, A2 [RED] raw price < 0,
 *        A2b [RED] raw < 0 at expo -18 (its u64 bits would scale into range: kills a missing sign check), A3 [RED] scales to 0 (expo -15), A4 [RED] single leg 2e12 E6 > MAX_PRICE, A6 [RED] quote leg raw 0: Op 9 refused stillValid (1097),
 *        label kept; A5 [RED] raw price 0 published 121 s ago: stripped (past the grace).
 *   G / W (PROD-009, exact edges at maxFeedAge 60, grace 120): G0/G1 a good print 119 / 120 s old kept, G2 121 s stripped; W0 [RED] one wide
 *        print (80 bps, maxConfBps 50) kept; W1 a wide print 120 s old kept, W2 121 s stripped; W3 [RED] ratio above MAX_PRICE (two fresh
 *        legs) kept; W4 [RED] quote leg wide kept; W5 [RED] a print 31 s / 1000 s ahead of the clock kept (Toly refuses it: a bad fresh print).
 *   C  (conf bound, inclusive; mark held 55,000,000, feed 56,500,000 = 265 bps off): C0 conf exactly the bound (282,500 E6): readable, the
 *        band strips; C1 [RED] conf 1 E6 unit over the bound: a bad print, kept.
 *   S  (PROD-009 state rule, r11 Op 9 age limit CANON_GRACE_SLOTS = 316 slots, r10 2 x 150): a run of wide prints (Toly's Crank refuses
 *        each, the mark stops): S0 mark age 200 kept; S1b mark age 301 kept [RED on r10]; S1 mark age 316 kept [RED]; S2 mark age 317
 *        stripped (state, event 255; own market). S3: the crank refuses the wide print (feedWideConf), so the mark really stops.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo } from "@solana/spl-token";
import { deriveDexVault, initPortfolio, depositCollateral, trade, deriveOracleAuth, adapterInit, adapterCrank, liquidate } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import {
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, deriveSplitPda, initLauncher, launchMarket, activate, parseMarketRecord, LaunchParams, FEED_REGISTRY_SIZE,
  registerFeed, PYTH_PUSH_PROGRAM, PYTH_RECEIVER, PYTH_DEVNET_FEEDS,
} from "../client/launcher.js";
import * as clientNew from "../client/launcher.js";
import * as clientR8 from "./legacy/launcher-client-r8.js";
import { oracleLegKeys, unverifyMarkDeviation } from "../client/launcher.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const REVIEWED = process.env.F11_REVIEWED === "1";
const CL: any = clientNew; // r9: chain rows only (the client is unchanged for these rows)
// error codes (v9 has no 1134 / 1135; the rows that want them are RED on v9 by design)
const E = { oracleTerms: 1090, stillValid: 1097, markOffFeed: 1130 };
const MARK_AGE = 150n, MAX_MARK = 500_000_000_000n;
const R7 = process.env.LAUNCHER_R7 !== "0"; // the r7 revision (exact EWMA seed); LAUNCHER_R7=0: the reviewed v10 ELF
const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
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
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errCode = (msg: string | null) => { if (!msg) return null; const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg); return m ? parseInt(m[1], 16) : null; };
async function trySend(ixs: TransactionInstruction[], signers: Keypair[]): Promise<string | null> {
  try { await send(ixs, signers); return null; } catch (e: any) {
    let logs: string[] = e?.logs ?? e?.transactionLogs ?? [];
    if (!logs.length) { try { const sim = await conn.simulateTransaction(new Transaction().add(...ixs), [funder, ...signers.filter((k) => !k.publicKey.equals(funder.publicKey))]);
      logs = sim.value.logs ?? []; if (sim.value.err && (sim.value.err as any).InstructionError?.[1]?.Custom !== undefined) logs.push(`custom program error: 0x${(sim.value.err as any).InstructionError[1].Custom.toString(16)}`); } catch { /* ignore */ } }
    return `${`${e?.message ?? e}`.slice(0, 160)} ${logs.filter((l) => /error|failed/i.test(l)).slice(-2).join(" | ")}`.slice(0, 500); }
}
const fmt = (e: string | null) => (e === null ? "ok" : `refused ${errCode(e) ?? e.slice(0, 80)}`);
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
async function rpc(method: string, params: any[]) { const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const j: any = await r.json(); if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`); return j.result; }
async function clockProcessed() { const c = (await conn.getAccountInfo(SYSVAR_CLOCK_PUBKEY, "processed"))!.data as Buffer; return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; }
/** r10: run `prep` and ONE transaction at a frozen cluster clock (optionally after travelling to `travelTo`); the transaction executes at the
 *  frozen slot / unix time (`c`), so a publish time `c.ts - N` is exactly N s old at execution. Returns the refusal (null: landed) and `c`. */
async function atFrozen(prep: (c: { slot: bigint; ts: bigint }) => Promise<TransactionInstruction[]>, signers: Keypair[] = [], travelTo?: bigint) {
  await rpc("surfnet_pauseClock", []); let sig: string | null = null, err: string | null = null; let c = { slot: 0n, ts: 0n };
  try {
    if (travelTo !== undefined) await rpc("surfnet_timeTravel", [{ absoluteSlot: Number(travelTo) }]);
    c = await clockProcessed(); const ixs = await prep(c);
    const tx = new Transaction().add(...ixs); tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("processed")).blockhash;
    tx.sign(funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey)));
    try { sig = await conn.sendRawTransaction(tx.serialize(), { preflightCommitment: "processed" }); }
    catch (e: any) { const logs: string[] = e?.logs ?? []; err = `${`${e?.message ?? e}`.slice(0, 160)} ${logs.filter((l) => /error|failed/i.test(l)).slice(-2).join(" | ")}`.slice(0, 500); }
  } finally { await rpc("surfnet_resumeClock", []); }
  if (sig) { const r = await conn.confirmTransaction(sig, "confirmed"); if (r.value.err) err = `landed with error ${JSON.stringify(r.value.err)}`; }
  return { e: err, c };
}
async function waitSlot(target: bigint) { for (let i = 0; i < 3000 && (await clockNow()).slot < target; i++) await new Promise((r) => setTimeout(r, 400)); }
const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
const fund = async (k: PublicKey, lamports = 50_000_000) => sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k, lamports })), [funder], { commitment: "confirmed" });

type Feed = { sym: "SOL" | "BTC"; key: PublicKey; bump: number; feedId: Buffer; last?: Buffer; confBps: bigint };
/** PriceUpdateV2 price in E6 (i64 price @73, i32 expo @89), as Toly's parser scales it (floor) */
function pythE6(b: Buffer): bigint { const price = b.readBigInt64LE(73), expo = b.readInt32LE(89); return expo < 0 ? (price * 1_000_000n) / 10n ** BigInt(-expo) : price * 1_000_000n * 10n ** BigInt(expo); }
/** fresh mock Pyth bytes at `priceE6` with confidence `confBps` of the price (default: the feed's current conf, 4 bps at start) */
async function setPx(f: Feed, priceE6: bigint, confBps?: bigint): Promise<bigint> {
  if (confBps !== undefined) f.confBps = confBps;
  const { slot, ts } = await clockNow();
  if (priceE6 > 1_000_000_000_000n) { // above MAX_PRICE: same layout, without mockPythBytes's parse-back guard (r6 attacker setPxRaw)
    const d = Buffer.from(f.last!); const price = priceE6 * 100n, conf = ((priceE6 * f.confBps) / 10_000n) * 100n;
    d.writeBigInt64LE(price, 73); d.writeBigUInt64LE(conf, 81); d.writeInt32LE(-8, 89); d.writeBigInt64LE(ts, 93); d.writeBigInt64LE(ts - 1n, 101);
    d.writeBigInt64LE(price, 109); d.writeBigUInt64LE(conf, 117); d.writeBigUInt64LE(slot > 0n ? slot - 1n : 0n, 125);
    f.last = d; await setRawAccount(f.key, PYTH_RECEIVER, d); return priceE6;
  }
  const b = mockPythBytes({ authority: f.key, feedId: f.feedId.toString("hex"), priceE6, confE6: (priceE6 * f.confBps) / 10_000n, publishTime: ts, postedSlot: slot > 0n ? slot - 1n : 0n });
  f.last = b; await setRawAccount(f.key, PYTH_RECEIVER, b); return priceE6;
}
const restamp = async (...fs_: Feed[]) => { for (const f of fs_) await setPx(f, pythE6(f.last!)); };
const EWMA_OFF = 296; // OracleAdapter AdpOff.ewmaPrice (percolator-cli constants.ts)

async function main() {
  console.log(`launcher r11 findings e2e (${REVIEWED ? "reviewed r11 7028afb3" : "revised"} ELF, mock Pyth bytes at the real SOL / BTC push PDAs): core ${P.toBase58()} launcher ${LP.toBase58()}`);
  const protocolOwner = Keypair.generate(), creator = Keypair.generate(), stranger = Keypair.generate();
  for (const k of [protocolOwner, creator, stranger]) await fund(k.publicKey);
  const SOL: Feed = { sym: "SOL", key: new PublicKey(PYTH_DEVNET_FEEDS.SOL.pda), bump: PYTH_DEVNET_FEEDS.SOL.bump, feedId: Buffer.from(PYTH_DEVNET_FEEDS.SOL.feedId, "hex"), confBps: 4n };
  const BTC: Feed = { sym: "BTC", key: new PublicKey(PYTH_DEVNET_FEEDS.BTC.pda), bump: PYTH_DEVNET_FEEDS.BTC.bump, feedId: Buffer.from(PYTH_DEVNET_FEEDS.BTC.feedId, "hex"), confBps: 4n };
  await setPx(SOL, 55_000_000n); await setPx(BTC, 100_000_000_000n);
  const cfg = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), reg = await newProgAcct(LP, FEED_REGISTRY_SIZE);
  const REG = reg.kp.publicKey, CFG = cfg.kp.publicKey;
  await send([cfg.ix, reg.ix, initLauncher(LP, { cfg: CFG, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 3200n, minTradeFeeBps: 5n, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY, feedOwners: [PYTH_RECEIVER, Keypair.generate().publicKey, Keypair.generate().publicKey],
    authority: funder.publicKey, minLpLockup: 150n, lpDripSlots: 1200n, registry: REG, pythPushProg: PYTH_PUSH_PROGRAM })], [cfg.kp, reg.kp]);
  for (const f of [SOL, BTC]) { const e = await trySend([registerFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, feed: f.key, feedType: 1, shard: 0, bump: f.bump })], [protocolOwner]);
    if (e) throw new Error(`RegisterFeed ${f.sym} refused: ${e}`); }
  const IDX: Record<string, number> = { SOL: 0, BTC: 1 };

  const base: LaunchParams = { initPrice: 1n, imBps: 2000n, mmBps: 1000n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 100n, maxOi: 1n, maxStaleness: 1500n, minMm: 1000n };
  const MAXOI = 10_000_000_000_000n;
  const withPrice = (p: LaunchParams, initPrice: bigint): LaunchParams => { const mo = 10n ** 18n / initPrice; return { ...p, initPrice, maxOi: mo > MAXOI ? MAXOI : mo }; };
  const mkLaunch = async (p: LaunchParams) => {
    const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [splitPda, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: CFG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda, bump, bufBump, params: { ...p, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
    return { REC: rec.kp.publicKey, MKT: mkt.kp.publicKey, adp, split: splitPda, bufPool, b: SOL as Feed, q: undefined as Feed | undefined };
  };
  type Mk = Awaited<ReturnType<typeof mkLaunch>>;
  type Opts = { maxConfBps?: bigint; maxFeedAge?: bigint; ewma?: { alpha: bigint; maxDev: bigint; init: bigint } };
  const setupOracle = async (T: Mk, b: Feed, q?: Feed, o: Opts = {}) => {
    T.b = b; T.q = q;
    const ix = adapterInit(OA, { cfg: T.adp.publicKey, payer: funder.publicKey, percolator: P, market: T.MKT, feed: b.key, feedType: 1, maxFeedAge: o.maxFeedAge ?? 60n, maxConfBps: o.maxConfBps ?? 50n,
      fundingBpsPerStep: 0n, feedId: b.feedId, ...(q ? { quoteFeed: q.key, quoteFeedType: 1, quoteFeedId: q.feedId } : {}) });
    if (o.ewma) { if (q) throw new Error("ewma rows are single-leg"); const d = Buffer.alloc(117); ix.data.copy(d, 0, 0, Math.min(ix.data.length, 92)); d.writeUInt8(0, 92);
      d.writeBigUInt64LE(o.ewma.alpha, 93); d.writeBigUInt64LE(o.ewma.maxDev, 101); d.writeBigUInt64LE(o.ewma.init, 109); ix.data = d; }
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: T.adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }), ix,
      insInitPool(IM, { payer: funder.publicKey, market: T.MKT, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 })], [T.adp]);
  };
  const crankIx = (T: Mk) => adapterCrank(OA, { cfg: T.adp.publicKey, market: T.MKT, feed: T.b.key, percolator: P, ...(T.q ? { quoteFeed: T.q.key } : {}) });
  const actIx = (T: Mk) => activate(LP, { cfg: CFG, record: T.REC, market: T.MKT, adapterCfg: T.adp.publicKey, bufPool: T.bufPool, registry: REG,
    legs: [{ feed: T.b.key, idx: IDX[T.b.sym] }, ...(T.q ? [{ feed: T.q.key, idx: IDX[T.q.sym] }] : [])] });
  // Op 9 bytes built here: [9], accounts cfg, record (W), market (no signer: anyone)
  const umIx = (T: Mk) => new TransactionInstruction({ programId: LP, keys: [{ pubkey: CFG, isSigner: false, isWritable: false }, { pubkey: T.REC, isSigner: false, isWritable: true },
    { pubkey: T.MKT, isSigner: false, isWritable: false }], data: Buffer.from([9]) });
  // Op 9 extended form (r7): + oracle cfg + the live feed account(s)
  const umxIx = (T: Mk, feeds?: PublicKey[]) => unverifyMarkDeviation(LP, { cfg: CFG, record: T.REC, market: T.MKT, oracleCfg: T.adp.publicKey, feeds: feeds ?? [T.b.key, ...(T.q ? [T.q.key] : [])] });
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
  /** alice long / bob short open ~$1,000 of OI at the current mark (capped at the market's maxOi, at least 1) */
  const openOi = async (T: Mk) => { const m = await mk(T); let qty = 10n ** 15n / m.markPrice; if (qty > m.maxOi / 2n) qty = m.maxOi / 2n; if (qty < 1n) qty = 1n; const [sA, sB] = await pfl2();
    return trySend([trade(P, { dex: DEX, market: T.MKT, longPortfolio: sA, longOwner: alice.publicKey, shortPortfolio: sB, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty })], [alice, bob]); };
  /** a crank at least 3 slots after the last one (Core's full step), legs re-stamped fresh */
  const crankLater = async (T: Mk) => { const m = await mk(T); await waitSlot(m.lastOracleSlot + 3n); await restamp(T.b, ...(T.q ? [T.q] : [])); return trySend([crankIx(T)], []); };
  const offBps = (mark: bigint, px: bigint) => ((mark > px ? mark - px : px - mark) * 10_000n) / px;
  const v10only = (id: string) => { if (false) { console.log(`SKIP ${id}: [v10-only] guard of a v10 rule (not RED evidence)`); return false; } return true; };
  /** a verified market: [crank, Activate] must land (setup step; a refusal makes the row's later checks fail) */
  const verify = async (T: Mk) => { await restamp(T.b, ...(T.q ? [T.q] : [])); const e = await trySend([crankIx(T), actIx(T)], []); return { e, v: await verifiedOf(T) }; };

  /** isOurMarket with explicit leg accounts (K rows): `accts` as the caller passes them (r8 client reads `feedData` only) */
  const labelWith = async (T: Mk, accts: { key: PublicKey; owner: PublicKey; data: Buffer }[]) => { const ri = await conn.getAccountInfo(T.REC, "confirmed");
    const c = await clockNow();
    return CL.isOurMarket({ recordOwner: ri!.owner, recordData: ri!.data as Buffer, market: T.MKT, launcherId: LP, canonicalCfgs: [CFG], registryData: await acct(REG),
      oracleCfgData: await acct(T.adp.publicKey), marketData: await acct(T.MKT), marketOwner: (await conn.getAccountInfo(T.MKT, "confirmed"))?.owner, cfgData: await acct(CFG), curSlot: c.slot, curTs: c.ts, feedData: accts.map((x) => x.data), feedAccounts: accts }); };
  const legAcct = async (k: PublicKey) => { const i = (await conn.getAccountInfo(k, "confirmed"))!; return { key: k, owner: i.owner, data: i.data as Buffer }; };
  /** a verified SOL market at maxMoveBps `mv` with OI open; the feed moves to `px`; `n` spaced cranks land; then a stranger's Op 9 extended */
  const deviate = async (mv: bigint, px: bigint, n: number) => {
    await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice({ ...base, maxMoveBps: mv }, 55_000_000n)); await setupOracle(T, SOL);
    const a = await verify(T); const oi = await openOi(T);
    await setPx(SOL, px); const errs: string[] = []; for (let i = 0; i < n; i++) errs.push(fmt(await crankLater(T)));
    const m = await mk(T); const age = (await clockNow()).slot - m.lastOracleSlot; await restamp(SOL); const l = await label(T);
    const e9 = await trySend([umxIx(T)], []); const v = await verifiedOf(T);
    const off = offBps(m.markPrice, px);
    const pre = `verified mv-${mv} market (${fmt(a.e)} -> ${a.v}), OI (${oi ?? "ok"}); feed 55000000 -> ${px}: cranks ${errs.join(",")}; mark ${m.markPrice} = ${off} bps of the feed off (age ${age})`;
    return { T, a, oi, errs, m, age, l, e9, v, off, pre, setupOk: a.e === null && a.v === 1 && oi === null && errs.every((x) => x === "ok") && age <= MARK_AGE };
  };
  const strip = (id: string, r: Awaited<ReturnType<typeof deviate>>, minOff: bigint) =>
    check(id, r.setupOk && r.off > minOff && r.e9 === null && r.v === 0 && r.l.ours === false,
      `${r.pre}: stranger Op 9 extended ${fmt(r.e9)} -> verified ${r.v} (want ok, 0: more than 200 bps of the source); isOurMarket ours ${r.l.ours} (want false) ${r.l.why ?? ""}`);
  const keep = (id: string, r: Awaited<ReturnType<typeof deviate>>, maxOff: bigint) =>
    check(id, r.setupOk && r.off <= maxOff && errCode(r.e9) === E.stillValid && r.v === 1 && r.l.ours === true,
      `control: ${r.pre}: stranger Op 9 extended ${fmt(r.e9)} -> verified ${r.v} (want ${E.stillValid}, 1: inside 200 bps); isOurMarket ours ${r.l.ours} (want true) ${r.l.why ?? ""}`);

  // ---------------- helpers (r9)
  /** a verified market with NO OI (the mark is the feed): single SOL leg, or BTC / SOL ratio; feed(s) fresh */
  const fresh = async (ratio = false) => {
    await setPx(SOL, 55_000_000n, 4n); await setPx(BTC, 100_000_000_000n, 4n);
    const px = ratio ? (100_000_000_000n * 1_000_000n) / 55_000_000n : 55_000_000n;
    const T = await mkLaunch(withPrice(base, px)); if (ratio) await setupOracle(T, BTC, SOL); else await setupOracle(T, SOL);
    const a = await verify(T); const m = await mk(T); return { T, a, m, ok: a.e === null && a.v === 1 && m.markPrice === px, pre: `verified ${ratio ? "BTC/SOL ratio" : "SOL"} market (${fmt(a.e)} -> ${a.v}), mark ${m.markPrice}` }; };
  /** the leg `f` holds its current price with publishTime `ageS` seconds old (confidence 4 bps); `key`: write the bytes there instead */
  const ageLeg = async (f: Feed, ageS: bigint, key?: PublicKey, feedId?: Buffer, priceE6?: bigint) => { const { slot, ts } = await clockNow(); const p = priceE6 ?? pythE6(f.last!);
    const b = mockPythBytes({ authority: key ?? f.key, feedId: (feedId ?? f.feedId).toString("hex"), priceE6: p, confE6: (p * 4n) / 10_000n, publishTime: ts - ageS, postedSlot: slot > 0n ? slot - 1n : 0n });
    await setRawAccount(key ?? f.key, PYTH_RECEIVER, b); };
  const op9 = async (T: Mk, feeds?: PublicKey[]) => { const age = (await clockNow()).slot - (await mk(T)).lastOracleSlot; const e = await trySend([umxIx(T, feeds)], []); return { e, v: await verifiedOf(T), age }; };
  const stripped = (id: string, s: { ok: boolean; pre: string }, what: string, r: { e: string | null; v: number; age: bigint }) =>
    check(id, s.ok && r.age <= MARK_AGE && r.e === null && r.v === 0, `${s.pre}; ${what} (mark age ${r.age} <= 150): stranger Op 9 extended ${fmt(r.e)} -> verified ${r.v} (want ok, 0: unreadable)`);
  const kept = (id: string, s: { ok: boolean; pre: string }, what: string, r: { e: string | null; v: number; age: bigint }, code?: number) =>
    check(id, s.ok && r.age <= MARK_AGE && r.e !== null && (code === undefined || errCode(r.e) === code) && r.v === 1, `control: ${s.pre}; ${what}: stranger Op 9 extended ${fmt(r.e)} -> verified ${r.v} (want refused${code ? " " + code : ""}, 1)`);

  /** raw PriceUpdateV2 bytes of feed `f` (its pinned key / feed id) with the given raw i64 price, u64 conf, i32 expo, publish time, posted slot */
  const rawBytes = (f: Feed, o: { price: bigint; conf: bigint; expo?: number; pubTime: bigint; postSlot: bigint; key?: PublicKey }) => {
    const d = mockPythBytes({ authority: o.key ?? f.key, feedId: f.feedId.toString("hex"), priceE6: 1_000_000n, confE6: 0n, publishTime: o.pubTime, postedSlot: o.postSlot });
    d.writeBigInt64LE(o.price, 73); d.writeBigUInt64LE(o.conf, 81); d.writeInt32LE(o.expo ?? -8, 89); d.writeBigInt64LE(o.price, 109); d.writeBigUInt64LE(o.conf, 117); return d; };
  const putRaw = async (f: Feed, o: Parameters<typeof rawBytes>[1]) => setRawAccount(o.key ?? f.key, PYTH_RECEIVER, rawBytes(f, o));
  /** E6 price `px` (raw = px * 100 at expo -8) with raw confidence `confRaw`, `ageS` seconds before `ts` (negative: ahead of the clock) */
  const putPx = (f: Feed, c: { slot: bigint; ts: bigint }, px: bigint, confRaw: bigint, ageS: bigint) =>
    putRaw(f, { price: px * 100n, conf: confRaw, pubTime: c.ts - ageS, postSlot: c.slot > 10n ? c.slot - 10n : 0n });
  const bps = (px: bigint, b: bigint) => (px * b) / 100n; // raw conf (expo -8) of `b` bps of an E6 price: px * 100 * b / 1e4
  /** Op 9 extended at a frozen clock after `prep`; mark age at execution */
  const op9F = async (T: Mk, prep: (c: { slot: bigint; ts: bigint }) => Promise<void>, travelTo?: bigint, short = false) => {
    const last = (await mk(T)).lastOracleSlot;
    const r = await atFrozen(async (c) => { await prep(c); return [short ? umIx(T) : umxIx(T)]; }, [], travelTo);
    return { e: r.e, v: await verifiedOf(T), age: r.c.slot - last }; };
  const keptF = (id: string, s: { ok: boolean; pre: string }, what: string, r: { e: string | null; v: number; age: bigint }, maxAge = MARK_AGE) =>
    check(id, s.ok && r.age <= maxAge && errCode(r.e) === E.stillValid && r.v === 1, `control: ${s.pre}; ${what} (mark age ${r.age}): stranger Op 9 ${fmt(r.e)} -> verified ${r.v} (want refused ${E.stillValid}, 1)`);
  const stripF = (id: string, s: { ok: boolean; pre: string }, what: string, r: { e: string | null; v: number; age: bigint }, maxAge = MARK_AGE) =>
    check(id, s.ok && r.age <= maxAge && r.e === null && r.v === 0, `${s.pre}; ${what} (mark age ${r.age}): stranger Op 9 ${fmt(r.e)} -> verified ${r.v} (want ok, 0)`);
  const PX = 55_000_000n, C4 = bps(PX, 4n);

  // ---------------- carried from findings9 (U1 U2 U2c U3c U4c U5 U6, unchanged)
  // r11: U1 / U6 at 181 s (past maxFeedAge 60 + grace 120); U1n / U6n [RED on 7028afb3] at 126 s: a readable price existed 66 s ago, kept
  { const s = await fresh(); await ageLeg(SOL, 126n); kept("U1n.leg-126s-inside-grace-kept", s, "the leg's publishTime is 126 s old (readable until 60 s: no readable price for 66 s, inside the 120 s grace)", await op9(s.T), E.stillValid); }
  { const s = await fresh(); await ageLeg(SOL, 181n); stripped("U1.leg-181s-beyond-grace-stripped", s, "the leg's publishTime is 181 s old (maxFeedAge 60 + grace 120)", await op9(s.T)); }
  { const s = await fresh(); const res: string[] = []; let ok = true;
    for (const ageS of [66n, 115n]) { await ageLeg(SOL, ageS); const r = await op9(s.T); res.push(`${ageS} s: ${fmt(r.e)} -> ${r.v} (age ${r.age})`); ok &&= r.e !== null && r.v === 1 && r.age <= MARK_AGE; }
    await restamp(SOL); const rC = await op9(s.T);
    check("U2.gap-under-grace-kept", s.ok && ok && errCode(rC.e) === E.stillValid && rC.v === 1, `control: ${s.pre}; a plain gap, price unchanged: stranger Op 9 extended at ${res.join("; ")} (want refused, 1); fresh again: ${fmt(rC.e)} -> ${rC.v} (want ${E.stillValid}, 1)`); }
  { const s = await fresh(); await ageLeg(SOL, 66n, undefined, undefined, 52_000_000n); const r = await op9(s.T);
    kept("U2c.gap-66s-price-off-band-kept", s, "a 66 s gap whose last price 52,000,000 is 545 bps off the mark (not readable now: the band waits for a fresh price or the grace)", r); }
  { const s = await fresh(); await setPx(SOL, 55_000_000n, 50n); kept("U3c.conf-at-bound-kept", s, "confidence exactly 50 bps (the bound, inclusive), fresh, in band", await op9(s.T), E.stillValid); }
  { const s = await fresh(true); await restamp(BTC, SOL); kept("U4c.ratio-readable-in-band-kept", s, "both legs fresh, ratio unchanged", await op9(s.T), E.stillValid); }
  { const s = await fresh(); const forged = Keypair.generate().publicKey; await ageLeg(SOL, 200n, forged); await restamp(SOL);
    const r1 = await op9(s.T, [forged]);
    // r11: 200 s (past the 180 s grace; fix10 126 s), so a build that reads the forged bytes would strip (UrNoPin is RED here)
    await ageLeg(SOL, 200n, undefined, BTC.feedId); const r2 = await op9(s.T); await restamp(SOL);
    check("U5.forged-or-wrong-feed-id-stale-leg-refused", s.ok && r1.e !== null && r1.v === 1 && r2.e !== null && r2.v === 1,
      `control: ${s.pre}; a forged leg (another key, Pyth bytes 200 s old): stranger Op 9 extended ${fmt(r1.e)} -> ${r1.v}; the pinned key holding 200 s old bytes of ANOTHER feed id: ${fmt(r2.e)} -> ${r2.v} (want refused, 1 both: identity before freshness)`); }
  { const s = await fresh(true); await restamp(BTC); await ageLeg(SOL, 126n); await restamp(BTC);
    kept("U6n.ratio-quote-leg-126s-kept", s, "BTC (base) fresh, SOL (quote) 126 s old (inside the grace)", await op9(s.T), E.stillValid); }
  { const s = await fresh(true); await restamp(BTC); await ageLeg(SOL, 181n); await restamp(BTC);
    stripped("U6.ratio-quote-leg-181s-stripped", s, "BTC (base) fresh, SOL (quote) 181 s old", await op9(s.T)); }
  // forged key holding a raw-0 print: still refused on identity (r10 reads the print after identity)
  { const s = await fresh(); const forged = Keypair.generate().publicKey;
    const r = await op9F(s.T, async (c) => { await putRaw(SOL, { key: forged, price: 0n, conf: 0n, pubTime: c.ts - 200n, postSlot: c.slot - 1n }); }, undefined);
    const r2 = await atFrozen(async () => [umxIx(s.T, [forged])]); const v2 = await verifiedOf(s.T);
    check("U5b.forged-key-raw-0-old-refused", s.ok && r2.e !== null && v2 === 1, `control: ${s.pre}; a forged leg account holding a raw-0 print 200 s old: stranger Op 9 extended ${fmt(r2.e)} -> ${v2} (want refused, 1)`); void r; }

  // ---------------- A (r10 #1): a fresh print Toly's parser cannot scale is a bad print (kept), not a revert
  for (const [id, o, what] of [
    ["A1.raw-price-0-fresh-kept", { price: 0n, conf: 0n }, "raw price 0, fresh"],
    ["A2.raw-price-negative-fresh-kept", { price: -5_500_000_000n, conf: C4 }, "raw price -5.5e9 (i64 < 0), fresh"],
    ["A2b.raw-price-negative-expo-18-fresh-kept", { price: -5_500_000_000n, conf: 0n, expo: -18 }, "raw price -5.5e9 (i64 < 0) at expo -18: as a u64 it would scale to 18,446,744 E6, inside (0, MAX_PRICE]; fresh"],
    ["A3.price-scales-to-0-fresh-kept", { price: 5n, conf: 0n, expo: -15 }, "raw price 5 at expo -15 (scales to 0 E6), fresh"],
    ["A4.leg-above-max-price-fresh-kept", { price: 200_000_000_000_000n, conf: 0n }, "single leg 2e12 E6 > MAX_PRICE 1e12, fresh"],
  ] as const) {
    const s = await fresh(); const r = await op9F(s.T, async (c) => { await putRaw(SOL, { ...o, pubTime: c.ts, postSlot: c.slot - 1n }); });
    keptF(id, s, what, r); }
  { const s = await fresh(); const r = await op9F(s.T, async (c) => { await putRaw(SOL, { price: 0n, conf: 0n, pubTime: c.ts - 121n, postSlot: c.slot - 1n }); });
    keptF("A5n.raw-price-0-121s-kept", s, "raw price 0 published 121 s ago (r10 grace + 1 s; r11: inside maxFeedAge + 120 s)", r); }
  { const s = await fresh(); const r = await op9F(s.T, async (c) => { await putRaw(SOL, { price: 0n, conf: 0n, pubTime: c.ts - 181n, postSlot: c.slot - 1n }); });
    stripF("A5.raw-price-0-181s-stripped", s, "raw price 0 published 181 s ago (past the grace)", r); }
  { const s = await fresh(true); const r = await op9F(s.T, async (c) => { await putPx(BTC, c, 100_000_000_000n, bps(100_000_000_000n, 4n), 0n);
      await putRaw(SOL, { price: 0n, conf: 0n, pubTime: c.ts, postSlot: c.slot - 1n }); });
    keptF("A6.quote-leg-raw-0-fresh-kept", s, "BTC (base) fresh, SOL (quote) raw price 0, fresh", r); }

  // ---------------- G / W (PROD-009, exact edges at a frozen clock)
  { const s = await fresh(); const res: string[] = []; let ok = s.ok;
    for (const ageS of [179n, 180n]) { const r = await op9F(s.T, async (c) => putPx(SOL, c, PX, C4, ageS)); res.push(`${ageS} s: ${fmt(r.e)} -> ${r.v}`); ok &&= errCode(r.e) === E.stillValid && r.v === 1 && r.age <= MARK_AGE; }
    check("G0G1.good-print-179s-180s-kept", ok, `control: ${s.pre}; a good print (price unchanged, 4 bps) exactly N s old at execution (maxFeedAge 60 + grace 120 = 180): ${res.join("; ")} (want ${E.stillValid}, 1 both)`);
  }
  // G2 / W2 / S2 on their own market (r11: on the reviewed ELF the edge rows above strip first, which would cascade into these)
  { const s = await fresh(); stripF("G2.good-print-181s-stripped", s, "a good print 181 s old (one second past the grace)", await op9F(s.T, async (c) => putPx(SOL, c, PX, C4, 181n))); }
  { const s = await fresh(); keptF("G3.good-print-121s-kept", s, "a good print 121 s old (the r10 strip edge; a readable price existed 61 s ago)", await op9F(s.T, async (c) => putPx(SOL, c, PX, C4, 121n))); }
  { const s = await fresh(); keptF("W0.one-wide-print-fresh-kept", s, "one fresh print with confidence 80 bps (maxConfBps 50)", await op9F(s.T, async (c) => putPx(SOL, c, PX, bps(PX, 80n), 0n))); }
  { const s = await fresh(); const res: string[] = []; let ok = s.ok;
    for (const ageS of [179n, 180n]) { const r = await op9F(s.T, async (c) => putPx(SOL, c, PX, bps(PX, 80n), ageS)); res.push(`${ageS} s: ${fmt(r.e)} -> ${r.v}`); ok &&= errCode(r.e) === E.stillValid && r.v === 1; }
    check("W1.wide-print-179s-180s-kept", ok, `control: ${s.pre}; a wide print (80 bps) exactly N s old: ${res.join("; ")} (want ${E.stillValid}, 1 both)`);
  }
  { const s = await fresh(); stripF("W2.wide-print-181s-stripped", s, "a wide print 181 s old (no print of any kind for 181 s: no readable price for more than 120 s)", await op9F(s.T, async (c) => putPx(SOL, c, PX, bps(PX, 80n), 181n))); }
  { const s = await fresh(true); const r = await op9F(s.T, async (c) => { await putPx(BTC, c, 100_000_000_000n, bps(100_000_000_000n, 4n), 0n); await putPx(SOL, c, 50_000n, bps(50_000n, 4n), 0n); });
    keptF("W3.ratio-above-max-price-fresh-kept", s, "SOL (quote) at $0.05, BTC fresh: base / quote = 2e12 E6 > MAX_PRICE, both legs fresh and tight (a bad ratio print)", r); }
  { const s = await fresh(true); const r = await op9F(s.T, async (c) => { await putPx(BTC, c, 100_000_000_000n, bps(100_000_000_000n, 4n), 0n); await putPx(SOL, c, PX, bps(PX, 80n), 0n); });
    keptF("W4.quote-leg-wide-fresh-kept", s, "BTC (base) fresh and tight, SOL (quote) fresh with confidence 80 bps", r); }
  { const s = await fresh(); const res: string[] = []; let ok = s.ok;
    for (const ahead of [31n, 1000n]) { const r = await op9F(s.T, async (c) => putPx(SOL, c, PX, C4, -ahead)); res.push(`${ahead} s ahead: ${fmt(r.e)} -> ${r.v}`); ok &&= errCode(r.e) === E.stillValid && r.v === 1; }
    check("W5.future-print-kept", ok, `control: ${s.pre}; a print published ahead of the cluster clock (Toly's test refuses > 30 s ahead; never past the grace): ${res.join("; ")} (want ${E.stillValid}, 1 both)`); }

  // ---------------- C (conf bound edges; mark held 55,000,000; feed 56,500,000 = 265 bps off the mark: a READABLE print strips by the band)
  { const s = await fresh(); const r = await op9F(s.T, async (c) => putPx(SOL, c, 56_500_000n, 28_250_000n, 0n));
    stripF("C0.conf-exactly-bound-readable-band-strips", s, "feed 56,500,000 with conf exactly 50 bps (282,500 E6, raw 28,250,000): readable, the mark is 265 bps off", r); }
  { const s = await fresh(); const r = await op9F(s.T, async (c) => putPx(SOL, c, 56_500_000n, 28_250_001n, 0n));
    keptF("C1.conf-1-unit-over-bound-kept", s, "feed 56,500,000 with conf 282,501 E6 (raw 28,250,001, 1 unit over the bound): a bad print, the band does not apply", r); }

  // ---------------- E (r9 #1): the band at its exact edges (mark 55,000,000 held: no crank after Activate)
  { const s = await fresh(); const res: string[] = []; let ok = s.ok;
    for (const px of [56_122_448n, 53_921_569n]) { await setPx(SOL, px, 4n); const r = await op9(s.T); res.push(`${px} (${offBps(s.m.markPrice, px)} bps floor): ${fmt(r.e)} -> ${r.v}`); ok &&= errCode(r.e) === E.stillValid && r.v === 1 && (await mk(s.T)).markPrice === 55_000_000n; }
    check("E1.band-edges-exactly-200bps-kept", ok, `control: ${s.pre}; feed at the edges |mark - feed| * 1e4 <= 200 * feed: ${res.join("; ")} (want ${E.stillValid}, 1 both)`); }
  for (const [id, px] of [["E2.band-1-unit-above-edge-stripped", 56_122_449n], ["E3.band-1-unit-below-edge-stripped", 53_921_568n]] as const) {
    const s = await fresh(); await setPx(SOL, px, 4n); const r = await op9(s.T);
    check(id, s.ok && r.e === null && r.v === 0, `${s.pre}; feed ${px} (1 unit past the 200 bps edge; mark ${s.m.markPrice} ${px > s.m.markPrice ? "below" : "above"} the feed): stranger Op 9 extended ${fmt(r.e)} -> verified ${r.v} (want ok, 0)`); }

  // ---------------- S (PROD-009 state rule: Op 9 judges the mark age at 316 slots (r10: 2 x 150); time travel at a frozen clock; LAST: it moves the clock)
  { const s = await fresh(); const L = (await mk(s.T)).lastOracleSlot; const wide = (c: { slot: bigint; ts: bigint }) => putPx(SOL, c, PX, bps(PX, 80n), 0n);
    const cr = await atFrozen(async (c) => { await wide(c); return [crankIx(s.T)]; });
    check("S3.crank-refuses-wide-print", s.ok && cr.e !== null && (await mk(s.T)).lastOracleSlot === L, `control: ${s.pre}; a fresh wide print (80 bps): Toly's Crank ${fmt(cr.e)} (want refused feedWideConf), lastOracleSlot unchanged`);
    const r0s = await op9F(s.T, wide, L + 200n, true); const r0x = await op9F(s.T, wide, undefined, false);
    check("S0.bad-run-mark-age-200-kept", s.ok && r0s.age === 200n && errCode(r0s.e) === E.stillValid && errCode(r0x.e) === E.stillValid && r0x.v === 1,
      `control: ${s.pre}; wide prints since, the mark stopped; at mark age ${r0s.age}: stranger Op 9 short ${fmt(r0s.e)}, extended (age ${r0x.age}) ${fmt(r0x.e)} -> verified ${r0x.v} (want ${E.stillValid} both, 1: inside Op 9's 316-slot limit)`);
    // r11 (council r11 #3): Op 9's adapter limit is 316 slots (>= 120 s at 380 ms slots); r10 stripped past 300
    const r1b = await op9F(s.T, wide, L + 301n);
    check("S1b.bad-run-mark-age-301-kept", s.ok && r1b.age === 301n && errCode(r1b.e) === E.stillValid && r1b.v === 1, `control: ${s.pre}; wide prints, mark age exactly ${r1b.age} (the r10 strip edge): stranger Op 9 extended ${fmt(r1b.e)} -> verified ${r1b.v} (want ${E.stillValid}, 1)`);
    const r1 = await op9F(s.T, wide, L + 316n);
    check("S1.bad-run-mark-age-316-kept", s.ok && r1.age === 316n && errCode(r1.e) === E.stillValid && r1.v === 1, `control: ${s.pre}; wide prints, mark age exactly ${r1.age}: stranger Op 9 extended ${fmt(r1.e)} -> verified ${r1.v} (want ${E.stillValid}, 1)`);
  }
  { const s = await fresh(); const L = (await mk(s.T)).lastOracleSlot; const wide = (c: { slot: bigint; ts: bigint }) => putPx(SOL, c, PX, bps(PX, 80n), 0n);
    const r2 = await op9F(s.T, wide, L + 317n);
    check("S2.bad-run-mark-age-317-stripped", s.ok && r2.age === 317n && r2.e === null && r2.v === 0, `${s.pre}; wide prints since Activate, mark age exactly ${r2.age}: stranger Op 9 extended ${fmt(r2.e)} -> verified ${r2.v} (want ok, 0: the state rule past 316 slots)`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ reviewed: REVIEWED, launcher: LP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER R11 FINDINGS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER R11 FINDINGS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
