/**
 * Council lean-launcher-r7 finding rows (launcher v10 r7 revision), runnable on the r7-reviewed v10 ELF (06b68f0f, F7_REVIEWED=1, the v10
 * client: expected RED on the finding rows) and on the revised ELF (default: GREEN). Every row asserts the SAFE behaviour.
 * Feeds: the real Pyth SOL / BTC push PDAs (registered through RegisterFeed) holding MOCK PriceUpdateV2 bytes (as findings6).
 *   E  (r7 #1, G3): a creator-seeded EWMA must EQUAL the raw feed at Activate. E1: seed -49 bps with a 100 bps confidence print
 *        (inside min(conf, half a Core step): v10 passed it), Activate alone; E2: same seed, [crank, Activate] (the crank halves the gap
 *        to 24 bps, still inside conf); E3: seed == feed passes (control); E4: unseeded passes and the crank seeds EWMA == feed (control);
 *        E5: honest re-activation: a seeded market whose every-slot cranks converged the EWMA onto a flat feed can Activate.
 *   D  (r7 #2): deviation. D1: mv 2, feed -10%, OI open, 4 landed cranks: the mark is ~990 bps off and still moving (age <= 15): Op 9
 *        extended (oracle cfg + feed) by anyone clears the label and the client drops it; the plain 3-account Op 9 still refuses (state live).
 *        D0 (control): a +1% move (inside 150 slots of catch-up at mv 2) keeps the label. D2: a forged / wrong feed account cannot strip a
 *        label. D3: another market's adapter cfg cannot strip it either. D6: ratio market (base / quote): the quote leg account is part of the rule.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON) + F7_REVIEWED=1 for the reviewed v10 ELF.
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
import * as clientV10 from "./legacy/launcher-client-v10.js";
import { oracleLegKeys, unverifyMarkDeviation } from "../client/launcher.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const REVIEWED = process.env.F7_REVIEWED === "1";
const CL: any = REVIEWED ? clientV10 : clientNew; // the client reviewed with each ELF (isOurMarket rows)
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
  console.log(`launcher r7 findings e2e (${REVIEWED ? "reviewed v10" : "revised"} ELF, mock Pyth bytes at the real SOL / BTC push PDAs): core ${P.toBase58()} launcher ${LP.toBase58()}`);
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

  const ET = { alpha: 5_000n, maxDev: 200n };
  const ewmaOf = async (T: Mk) => (await acct(T.adp.publicKey)).readBigUInt64LE(EWMA_OFF);
  // ---------------- E (r7 #1, G3): the seeded EWMA is the feed's own price
  { const px = await setPx(SOL, 55_000_000n, 100n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, SOL, undefined, { maxConfBps: 200n, ewma: { ...ET, init: (px * 9_951n) / 10_000n } });
    await restamp(SOL); const e = await trySend([actIx(T)], []); const v = await verifiedOf(T);
    check("E1.seed-49bps-conf-100-refused", errCode(e) === E.markOffFeed && v === 0,
      `mark ${(await mk(T)).markPrice} == feed ${px} (conf 100 bps), maxMoveBps 100, creator initEwma -49 bps (inside min(conf, half step = 50 bps): r7 A1 / K1): Activate alone ${fmt(e)} -> verified ${v} (want ${E.markOffFeed})`); }
  { const px = await setPx(SOL, 55_000_000n, 100n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, SOL, undefined, { maxConfBps: 200n, ewma: { ...ET, init: (px * 9_951n) / 10_000n } });
    const a = await verify(T); const m = await mk(T); const ew = await ewmaOf(T);
    check("E2.seed-after-crank-refused", errCode(a.e) === E.markOffFeed && a.v === 0,
      `same seed, [crank, Activate]: ${fmt(a.e)} -> verified ${a.v} (want ${E.markOffFeed}); ${a.e === null ? `the crank left the EWMA ${ew} (${offBps(ew, px)} bps off the feed), mark ${m.markPrice}` : "tx rolled back"}`); }
  { const px = await setPx(SOL, 55_000_000n, 100n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, SOL, undefined, { maxConfBps: 200n, ewma: { ...ET, init: px } });
    await restamp(SOL); const e = await trySend([actIx(T)], []); const v = await verifiedOf(T);
    check("E3.seed-equals-feed-ok", e === null && v === 1, `control: initEwma == feed ${px}: Activate alone ${fmt(e)} -> verified ${v} (want 1)`); }
  { const px = await setPx(SOL, 55_000_000n, 100n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, SOL, undefined, { maxConfBps: 200n, ewma: { ...ET, init: 0n } });
    const a = await verify(T); const ew = await ewmaOf(T);
    check("E4.unseeded-ok-and-seeded-by-crank", a.e === null && a.v === 1 && ew === px, `control: unseeded EWMA: [crank, Activate] ${fmt(a.e)} -> verified ${a.v}, EWMA ${ew} (want == feed ${px})`); }
  { const px = await setPx(SOL, 55_000_000n, 100n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, SOL, undefined, { maxConfBps: 200n, ewma: { ...ET, init: (px * 9_951n) / 10_000n } });
    const n: string[] = []; let ew = await ewmaOf(T);
    for (let i = 0; i < 40 && ew !== px; i++) { const e = await crankLater(T); if (e) { n.push(fmt(e)); break; } ew = await ewmaOf(T); }
    const m = await mk(T); await restamp(SOL); const e = await trySend([actIx(T)], []); const v = await verifiedOf(T);
    check("E5.converged-ewma-activates", n.length === 0 && ew === px && e === null && v === 1,
      `seed -49 bps; spaced cranks on a flat feed until EWMA == feed (${ew} vs ${px}), mark ${m.markPrice} (${offBps(m.markPrice, px)} bps off): Activate alone ${fmt(e)} -> verified ${v} (want 1: the honest re-activation path)`); }

  // ---------------- D (r7 #2): a mark far from the feed that still moves
  const mv2 = { ...base, maxMoveBps: 2n };
  { await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(mv2, 55_000_000n)); await setupOracle(T, SOL); const a = await verify(T); const oi = await openOi(T);
    await setPx(SOL, 55_550_000n); const errs: string[] = []; for (let i = 0; i < 3; i++) errs.push(fmt(await crankLater(T)));
    const m = await mk(T); const l = await label(T); const e9 = await trySend([umxIx(T)], []); const v = await verifiedOf(T);
    check("D0.small-move-keeps-label", a.e === null && a.v === 1 && oi === null && errCode(e9) === E.stillValid && v === 1 && l.ours === true,
      `control: verified mv-2 market (${fmt(a.e)}), OI (${oi ?? "ok"}); feed +1%, cranks ${errs.join(",")}, mark ${m.markPrice} (${offBps(m.markPrice, 55_550_000n)} bps off, bound 150): Op 9 extended ${fmt(e9)} (want ${E.stillValid}); isOurMarket ours ${l.ours} ${l.why ?? ""}`); }
  { await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(mv2, 55_000_000n)); await setupOracle(T, SOL); const a = await verify(T); const oi = await openOi(T);
    await setPx(SOL, 49_500_000n); const errs: string[] = []; for (let i = 0; i < 4; i++) errs.push(fmt(await crankLater(T)));
    const m = await mk(T); const age = (await clockNow()).slot - m.lastOracleSlot; const l = await label(T);
    const e3 = await trySend([umIx(T)], []); const v3 = await verifiedOf(T); const e9 = await trySend([umxIx(T)], []); const v = await verifiedOf(T);
    check("D1.unverify-far-moving-mark", a.e === null && a.v === 1 && oi === null && errs.every((x) => x === "ok") && age <= MARK_AGE && offBps(m.markPrice, 49_500_000n) > 800n && e9 === null && v === 0,
      `verified mv-2 market (${fmt(a.e)}), OI (${oi ?? "ok"}); feed -10%: cranks ${errs.join(",")}, mark ${m.markPrice} (${offBps(m.markPrice, 49_500_000n)} bps off the feed, age ${age} <= ${MARK_AGE}, still moving): stranger Op 9 extended ${fmt(e9)} -> verified ${v} (want 0)`);
    check("D1a.plain-op9-state-rule-unchanged", errCode(e3) === E.stillValid && v3 === 1, `the 3-account Op 9 on the same market: ${fmt(e3)} -> verified ${v3} (want ${E.stillValid} and 1: its state rule is unchanged; deviation needs the feed)`);
    check("C-D1.label-drops-far-mark", l.ours === false, `mark ${m.markPrice} vs feed 49500000: isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}`); }
  { await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(mv2, 55_000_000n)); await setupOracle(T, SOL); const a = await verify(T); await setPx(BTC, 100_000_000_000n);
    const e9 = await trySend([umxIx(T, [BTC.key])], []); const v = await verifiedOf(T);
    check("D2.forged-feed-cannot-strip-label", a.e === null && e9 !== null && v === 1, `verified market (${fmt(a.e)}); a stranger passes the BTC feed (a real Pyth account, but not the adapter's feed) as the leg: Op 9 extended ${fmt(e9)} -> verified ${v} (want refused, 1)`); }
  { await setPx(SOL, 55_000_000n, 4n); await setPx(BTC, 100_000_000_000n);
    const T = await mkLaunch(withPrice(mv2, 55_000_000n)); await setupOracle(T, SOL); const a = await verify(T);
    const T2 = await mkLaunch(withPrice(base, 100_000_000_000n)); await setupOracle(T2, BTC);   // another market's adapter cfg, honest, on the BTC feed
    const e9 = await trySend([unverifyMarkDeviation(LP, { cfg: CFG, record: T.REC, market: T.MKT, oracleCfg: T2.adp.publicKey, feeds: [BTC.key] })], []); const v = await verifiedOf(T);
    check("D3.other-oracle-cfg-cannot-strip-label", a.e === null && e9 !== null && v === 1, `verified SOL market (${fmt(a.e)}); a stranger passes ANOTHER market's adapter cfg (BTC feed, an honest cfg and feed) as the oracle cfg: Op 9 extended ${fmt(e9)} -> verified ${v} (want refused, 1)`); }
  { await setPx(BTC, 100_000_000_000n); await setPx(SOL, 55_000_000n); const r0 = (100_000_000_000n * 1_000_000n) / 55_000_000n;
    const T = await mkLaunch(withPrice(mv2, r0)); await setupOracle(T, BTC, SOL); const a = await verify(T); const oi = await openOi(T);
    await setPx(SOL, 49_500_000n); const r1 = (100_000_000_000n * 1_000_000n) / 49_500_000n; const errs: string[] = []; for (let i = 0; i < 4; i++) errs.push(fmt(await crankLater(T)));
    const m = await mk(T); const l = await label(T); const e9 = await trySend([umxIx(T)], []); const v = await verifiedOf(T);
    check("D6.ratio-quote-leg-deviation", a.e === null && a.v === 1 && oi === null && offBps(m.markPrice, r1) > 800n && e9 === null && v === 0 && l.ours === false,
      `verified ratio market ${r0} (${fmt(a.e)}), OI (${oi ?? "ok"}); quote -10% -> ratio ${r1}: cranks ${errs.join(",")}, mark ${m.markPrice} (${offBps(m.markPrice, r1)} bps off); stranger Op 9 extended with both legs ${fmt(e9)} -> verified ${v} (want 0); label ours ${l.ours}`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ reviewed: REVIEWED, launcher: LP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER R7 FINDINGS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER R7 FINDINGS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
