/**
 * Council lean-launcher-r6 finding rows (launcher v10 fixes), runnable on the r6-reviewed v9 ELF (462da63d, LAUNCHER_V=9: expected RED on
 * the finding rows, with the v9 client) and on v10 (default: GREEN). Every row asserts the SAFE behaviour.
 * Feeds: the real Pyth SOL / BTC push PDAs (registered through RegisterFeed) holding MOCK PriceUpdateV2 bytes written at those addresses with
 * the receiver as owner (surfnet_setAccount; the price source is the cheatcode, the checks under test are not). Rows:
 *   V  (r6 #1 veto, MAX_PRICE ceiling): Activate refuses a mark / feed above CANON_MAX_MARK (5e11, half of MAX_PRICE) on the ratio and the
 *        single-leg path (V1, V2; V0 is the edge control); a verified mark that rises past 5e11 is un-verified by anyone before it can reach
 *        the ceiling (V3); a verified ratio market whose feed passes MAX_PRICE (every crank refused 103) is un-verified by anyone once its
 *        mark is older than the mark-age limit (Launcher.lean `markAgeLimitU`) and the client drops it (V4; V4a: not before).
 *   H  (r6 #2, creator-chosen terms): Activate refuses adapter maxConfBps 3 and maxFeedAge 5 (H1, H2); a verified market at the canonical
 *        floor whose feed confidence widens past its bound (every crank refused 301) is un-verified once its mark is stale (H3).
 *   E  (r6 #3): a creator-seeded EWMA inside half a Core step but outside the feed's confidence is refused, alone (E1) and after the
 *        same-tx crank (E2); E3: an EWMA inside the feed's confidence passes (control).
 *   R  (r6 #4): Activate needs resolution HEADROOM (Core's halved step >= 2) at the mark (R1) and at the feed (R2, the spot-side clause);
 *        a verified mark that loses headroom is un-verified by anyone while it still moves (R3).
 *   N  (r6 LOW #5): a verified market whose OI sits at Core's notional cap (every crank refused 114 oiLimitExceeded once the price rises)
 *        is un-verified by anyone once its mark is stale, and the client drops it (N1, C5).
 *   W  (status clause guard): Core winds a market down with a FRESH mark when a bankrupt leg's shortfall empties the buffer; UnverifyMark
 *        clears it on status alone and the client drops it (W1, C8; kills NoUmStatus, which the age clause would otherwise mask).
 *   S  (r6 root, Activate side): Activate refuses a mark older than the mark-age limit (Launcher.lean `markAgeLimitU`) (S1); [Crank, Activate] lands (S2).
 *   C  (client): isOurMarket drops ours for V3 / V4 / H3 / R3 / N1 (with the current slot), and keeps a healthy verified market (C0).
 * Rows marked [v10-only] are guards of the new rules (mutant-kill rows); on v9 they print SKIP and are not RED evidence.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON) + LAUNCHER_V=9|10 (default 10).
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
import * as clientV10 from "../client/launcher.js";
import * as clientV9 from "./legacy/launcher-client-v9.js";
import { oracleLegKeys } from "../client/launcher.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const LV = process.env.LAUNCHER_V === "9" ? 9 : 10;
const CL: any = LV === 10 ? clientV10 : clientV9; // the client reviewed with each ELF (isOurMarket rows)
// error codes (v9 has no 1134 / 1135; the rows that want them are RED on v9 by design)
const E = { oracleTerms: 1090, stillValid: 1097, markOffFeed: 1130, markResolution: 1132, markHeadroom: 1134, markStale: 1135 };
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
  console.log(`launcher r6 findings e2e (launcher v${LV}, mock Pyth bytes at the real SOL / BTC push PDAs): core ${P.toBase58()} launcher ${LP.toBase58()}`);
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
  const v10only = (id: string) => { if (LV !== 10) { console.log(`SKIP ${id}: [v10-only] guard of a v10 rule (not RED evidence)`); return false; } return true; };
  /** a verified market: [crank, Activate] must land (setup step; a refusal makes the row's later checks fail) */
  const verify = async (T: Mk) => { await restamp(T.b, ...(T.q ? [T.q] : [])); const e = await trySend([crankIx(T), actIx(T)], []); return { e, v: await verifiedOf(T) }; };

  // ---------------- aging markets first (V4, H3, S1 need mark silence past the mark-age limit; the other rows run meanwhile)
  // V4: verified ratio market (BTC / q) at ~4.9e11 with OI; the quote halves so the ratio passes MAX_PRICE (OA:833-834 refuses every crank 103)
  await setPx(BTC, 100_000_000_000n); await setPx(SOL, 204_100n);
  const V4 = await mkLaunch(withPrice(base, (100_000_000_000n * 1_000_000n) / 204_100n)); await setupOracle(V4, BTC, SOL);
  const v4a = await verify(V4); const v4oi = await openOi(V4); const v4m0 = await mk(V4);
  await setPx(SOL, 90_000n); const v4ratio = (100_000_000_000n * 1_000_000n) / 90_000n;
  const v4errs: string[] = []; for (let i = 0; i < 2; i++) v4errs.push(fmt(await crankLater(V4)));
  const v4m1 = await mk(V4);
  if (v10only("V4a.unverify-before-mark-age-refused")) {
    const e = await trySend([umIx(V4)], []);
    check("V4a.unverify-before-mark-age-refused", errCode(e) === E.stillValid && (await verifiedOf(V4)) !== 0,
      `ratio feed ${v4ratio} > MAX_PRICE, cranks ${v4errs.join(",")}, mark ${v4m1.markPrice} (age ${(await clockNow()).slot - v4m1.lastOracleSlot} <= ${MARK_AGE}): UnverifyMark ${fmt(e)} (want ${E.stillValid}: not yet stale)`); }
  // H3: verified SOL market at the canonical floor maxConfBps 50 with OI; the feed's confidence widens to 60 bps (OA:818 refuses every crank 301)
  await setPx(SOL, 55_000_000n, 4n);
  const H3 = await mkLaunch(withPrice(base, 55_000_000n)); await setupOracle(H3, SOL, undefined, { maxConfBps: 50n });
  const h3a = await verify(H3); const h3oi = await openOi(H3);
  await setPx(SOL, 55_550_000n, 60n); const h3errs: string[] = []; for (let i = 0; i < 2; i++) h3errs.push(fmt(await crankLater(H3)));
  const h3m1 = await mk(H3); SOL.confBps = 4n;
  // S1: an unverified SOL market cranked once; its mark then ages with a flat, fresh feed
  await setPx(SOL, 55_000_000n);
  const S1 = await mkLaunch(withPrice(base, 55_000_000n)); await setupOracle(S1, SOL); const s1c = await trySend([crankIx(S1)], []); const s1m0 = await mk(S1);
  // N1 (r6 LOW #5): a verified BTC market at 1e10 E6 (maxOi = Core MAX_OI 1e13) with OI 9.95e12 (notional 9.95e16, under Core's
  // MAX_MKT_NOTIONAL 1e17); the feed rises 1.5%, so Core's step (1%) would put the notional at 1.005e17: every crank is refused 114
  // oiLimitExceeded (SimpleOps.lean:231-234) and the mark freezes under the feed with the label on (v9)
  await setPx(BTC, 10_000_000_000n);
  const N1 = await mkLaunch({ ...base, initPrice: 10_000_000_000n, maxOi: MAXOI }); await setupOracle(N1, BTC);
  const n1a = await verify(N1);
  for (const t of [aliceTok, bobTok]) await mintTo(conn, funder, MINT, t, funder, 21_000_000_000_000_000n, [], { commitment: "confirmed" });
  const n1oi = await (async () => { const [sA, sB] = await pfl2(21_000_000_000_000_000n);
    return trySend([trade(P, { dex: DEX, market: N1.MKT, longPortfolio: sA, longOwner: alice.publicKey, shortPortfolio: sB, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: 9_950_000_000_000n })], [alice, bob]); })();
  const n1m0 = await mk(N1);
  await setPx(BTC, 10_150_000_000n); const n1errs: (number | null)[] = []; for (let i = 0; i < 2; i++) n1errs.push(errCode(await crankLater(N1)));
  const n1m1 = await mk(N1);

  // ---------------- V (r6 #1 veto): headroom below MAX_PRICE at Activate
  { await setPx(BTC, 100_000_000_000n); await setPx(SOL, 101_500n); const ratio = (100_000_000_000n * 1_000_000n) / 101_500n;
    const T = await mkLaunch(withPrice(base, ratio)); await setupOracle(T, BTC, SOL); const a = await verify(T);
    check("V1.ratio-near-ceiling-refused", errCode(a.e) === E.markHeadroom && a.v === 0,
      `BTC / q ratio ${ratio} E6 (MAX_PRICE 1e12; r6 A1 market): [crank, Activate] ${fmt(a.e)} -> verified ${a.v} (want ${E.markHeadroom}: above ${MAX_MARK})`); }
  { await setPx(BTC, 999_000_000_000n); const T = await mkLaunch(withPrice(base, 999_000_000_000n)); await setupOracle(T, BTC); const a = await verify(T);
    check("V2.single-leg-near-ceiling-refused", errCode(a.e) === E.markHeadroom && a.v === 0, `BTC leg at 999000000000 E6: [crank, Activate] ${fmt(a.e)} -> verified ${a.v} (want ${E.markHeadroom})`); }
  { await setPx(BTC, MAX_MARK); const T = await mkLaunch(withPrice(base, MAX_MARK)); await setupOracle(T, BTC); const a = await verify(T);
    check("V0.at-headroom-edge-ok", a.e === null && a.v === 1, `control: BTC leg at exactly ${MAX_MARK} E6: [crank, Activate] ${fmt(a.e)} -> verified ${a.v} (want 1)`); }
  // V3: a verified ratio market rising past 5e11 is un-verified by anyone, before the ceiling
  let V3: Mk;
  { await setPx(BTC, 100_000_000_000n); await setPx(SOL, 204_100n); const r0 = (100_000_000_000n * 1_000_000n) / 204_100n;
    V3 = await mkLaunch(withPrice(base, r0)); await setupOracle(V3, BTC, SOL); const a = await verify(V3); const oi = await openOi(V3);
    await setPx(SOL, 194_000n); const r1 = (100_000_000_000n * 1_000_000n) / 194_000n; const errs: string[] = [];
    for (let i = 0; i < 4; i++) errs.push(fmt(await crankLater(V3)));
    const m = await mk(V3); const l = await label(V3); const e9 = await trySend([umIx(V3)], []); const v = await verifiedOf(V3);
    check("V3.unverify-past-headroom", a.e === null && a.v === 1 && oi === null && m.markPrice > MAX_MARK && m.markPrice < 1_000_000_000_000n && v === 0,
      `ratio ${r0} verified (${fmt(a.e)}), OI (${oi ?? "ok"}); quote falls, ratio ${r1}; 4 spaced cranks ${errs.join(",")}: mark ${m.markPrice} > ${MAX_MARK} (still moving, under MAX_PRICE); stranger UnverifyMark ${fmt(e9)} -> verified ${v} (want 0)`);
    check("C3.label-drops-past-headroom", l.ours === false, `mark ${m.markPrice} > ${MAX_MARK}: isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}`); }

  // ---------------- H (r6 #2): two-sided oracle terms
  { await setPx(SOL, 55_000_000n, 2n); const T = await mkLaunch(withPrice(base, 55_000_000n)); await setupOracle(T, SOL, undefined, { maxConfBps: 3n }); const a = await verify(T);
    check("H1.adapter-conf-3bps-refused", errCode(a.e) === E.oracleTerms && a.v === 0, `adapter maxConfBps 3 (feed conf 2 bps): [crank, Activate] ${fmt(a.e)} -> verified ${a.v} (want ${E.oracleTerms}: below CANON_MIN_CONF_BPS 50)`); }
  { await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(base, 55_000_000n)); await setupOracle(T, SOL, undefined, { maxFeedAge: 5n }); const a = await verify(T);
    check("H2.adapter-age-5s-refused", errCode(a.e) === E.oracleTerms && a.v === 0, `adapter maxFeedAge 5 s (fresh feed): [crank, Activate] ${fmt(a.e)} -> verified ${a.v} (want ${E.oracleTerms}: the age bound must be the canonical 60 s)`); }
  if (v10only("H0.conf-floor-50-ok")) { await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(base, 55_000_000n)); await setupOracle(T, SOL, undefined, { maxConfBps: 50n }); const a = await verify(T);
    check("H0.conf-floor-50-ok", a.e === null && a.v === 1, `control: maxConfBps 50 (the floor), maxFeedAge 60: [crank, Activate] ${fmt(a.e)} -> verified ${a.v}`); }

  // ---------------- E (r6 #3): a creator-seeded EWMA inside half a Core step but outside the feed's confidence
  const ET = { alpha: 5_000n, maxDev: 200n };
  { const px = await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, SOL, undefined, { ewma: { ...ET, init: (px * 9_950n) / 10_000n } });
    await restamp(SOL); const e = await trySend([actIx(T)], []); const v = await verifiedOf(T);
    check("E1.creator-ewma-half-step-refused", errCode(e) === E.markOffFeed && v === 0,
      `mark ${(await mk(T)).markPrice} == feed ${px} (conf 4 bps), maxMoveBps 100, creator initEwma -50 bps (= half a Core step, outside the conf): Activate alone ${fmt(e)} -> verified ${v} (want ${E.markOffFeed})`); }
  { const px = await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, SOL, undefined, { ewma: { ...ET, init: (px * 9_950n) / 10_000n } });
    const a = await verify(T); const ew = (await acct(T.adp.publicKey)).readBigUInt64LE(EWMA_OFF); const m = await mk(T);
    check("E2.creator-ewma-after-crank-refused", errCode(a.e) === E.markOffFeed && a.v === 0,
      `same seed, [crank, Activate]: ${fmt(a.e)} -> verified ${a.v} (want ${E.markOffFeed}); ${a.e === null ? `the crank pulled the mark to ${m.markPrice} (${offBps(m.markPrice, px)} bps off the feed), EWMA ${ew}` : "tx rolled back"}`); }
  { const px = await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, SOL, undefined, { ewma: { ...ET, init: (px * 9_997n) / 10_000n } });
    await restamp(SOL); const e = await trySend([actIx(T)], []); const v = await verifiedOf(T);
    // r7 revision (council lean-launcher-r7 #1): a seeded EWMA must equal the feed, so even -3 bps (inside the 4 bps conf) is refused; LAUNCHER_R7=0 runs the v10 expectation
    if (R7) check("E3.ewma-inside-conf-refused-r7", errCode(e) === E.markOffFeed && v === 0, `r7: initEwma -3 bps (inside the feed's 4 bps conf, v10 passed it): Activate alone ${fmt(e)} -> verified ${v} (want ${E.markOffFeed}; the exact-seed control is findings7 E3)`);
    else check("E3.ewma-inside-conf-ok", e === null && v === 1, `control: initEwma -3 bps (inside the feed's 4 bps conf): Activate alone ${fmt(e)} -> verified ${v}`); }

  // ---------------- R (r6 #4): resolution headroom
  { await setPx(SOL, 10_000n); const T = await mkLaunch(withPrice({ ...base, maxMoveBps: 2n }, 10_000n)); await setupOracle(T, SOL); const a = await verify(T);
    check("R1.no-headroom-mark-refused", errCode(a.e) === E.markResolution && a.v === 0,
      `price 10000 E6, maxMoveBps 2: halved step ${(10_000n * 1n) / 10_000n} (no headroom; r6 Risk market): [crank, Activate] ${fmt(a.e)} -> verified ${a.v} (want ${E.markResolution})`); }
  { await setPx(SOL, 20_000n); const T = await mkLaunch(withPrice({ ...base, maxMoveBps: 2n }, 20_000n)); await setupOracle(T, SOL); const c = await trySend([crankIx(T)], []);
    await setPx(SOL, 19_999n); const e = await trySend([actIx(T)], []); const v = await verifiedOf(T);
    check("R2.no-headroom-feed-refused", c === null && (await mk(T)).markPrice === 20_000n && errCode(e) === E.markResolution && v === 0,
      `mark 20000 (halved step 2), feed 19999 (halved step 1), maxMoveBps 2: Activate alone ${fmt(e)} -> verified ${v} (want ${E.markResolution}: the spot-side clause)`); }
  let R3: Mk;
  { await setPx(SOL, 20_000n); R3 = await mkLaunch(withPrice({ ...base, maxMoveBps: 2n }, 20_000n)); await setupOracle(R3, SOL); const a = await verify(R3); const oi = await openOi(R3);
    await setPx(SOL, 19_000n); const c1 = await crankLater(R3); const m1 = await mk(R3);
    const l = await label(R3); const e9 = await trySend([umIx(R3)], []); const v = await verifiedOf(R3);
    const c2 = await crankLater(R3); const m2 = await mk(R3);
    check("R3.unverify-on-headroom-loss", a.e === null && a.v === 1 && oi === null && c1 === null && m1.markPrice < 20_000n && v === 0 && m2.markPrice < m1.markPrice,
      `verified at 20000 E6 / mv 2 (${fmt(a.e)}), OI (${oi ?? "ok"}); feed 19000: crank ${fmt(c1)} -> mark ${m1.markPrice} (halved step ${m1.markPrice / 10_000n}); stranger UnverifyMark ${fmt(e9)} -> verified ${v} (want 0); next crank ${fmt(c2)} -> mark ${m2.markPrice} (still moving)`);
    check("C4.label-drops-on-headroom-loss", l.ours === false, `mark ${m1.markPrice} without headroom: isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}`); }

  // ---------------- healthy control for the label and Op 9
  { await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(base, 55_000_000n)); await setupOracle(T, SOL); const a = await verify(T);
    const l = await label(T); const e9 = await trySend([umIx(T)], []);
    check("C0.healthy-verified-is-ours", a.e === null && l.ours === true && errCode(e9) === E.stillValid,
      `healthy verified market (${fmt(a.e)}): isOurMarket ours ${l.ours} ${l.why ?? ""}; UnverifyMark ${fmt(e9)} (want ${E.stillValid})`); }

  // ---------------- the aging rows: wait until every aging mark is older than CANON_MAX_MARK_AGE
  const lastMax = [v4m1.lastOracleSlot, h3m1.lastOracleSlot, s1m0.lastOracleSlot, n1m1.lastOracleSlot].reduce((x, y) => (x > y ? x : y));
  // r11 (PROD-009, one strip-grace origin): the Op 9 limit is Launcher.lean `unverifyAgeLimitU`; Activate (S1) and the client label (C1 C2 C5) use the mark-age
  // limit of Launcher.lean `markAgeLimitU`. OP9_LIMIT below is the value the rows wait past.
  const OP9_LIMIT = 316n;
  console.log(`waiting for slot ${lastMax + OP9_LIMIT + 2n} (mark age > ${OP9_LIMIT})`); await waitSlot(lastMax + OP9_LIMIT + 2n);
  { const l = await label(V4); const e9 = await trySend([umIx(V4)], []); const v = await verifiedOf(V4); const m = await mk(V4);
    check("V4.unverify-frozen-ratio-at-ceiling", v4a.e === null && v4a.v === 1 && v4oi === null && v4m1.markPrice === v4m0.markPrice && v === 0,
      `verified ratio market (${fmt(v4a.e)}), OI (${v4oi ?? "ok"}); quote halves: ratio ${v4ratio} > MAX_PRICE, cranks ${v4errs.join(",")}, mark frozen at ${v4m1.markPrice} (${offBps(v4m1.markPrice, v4ratio)} bps under the feed); after ${(await clockNow()).slot - m.lastOracleSlot} slots: stranger UnverifyMark ${fmt(e9)} -> verified ${v} (want 0)`);
    check("C1.label-drops-stale-mark", l.ours === false, `frozen ratio mark, age > ${MARK_AGE}: isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}`); }
  { const l = await label(N1); const e9 = await trySend([umIx(N1)], []); const v = await verifiedOf(N1);
    check("N1.unverify-frozen-oi-cap", n1a.e === null && n1a.v === 1 && n1oi === null && n1errs.every((x) => x === 114) && n1m1.markPrice === n1m0.markPrice && v === 0,
      `verified BTC market at 1e10 (${fmt(n1a.e)}), OI 9.95e12 (${n1oi ? fmt(n1oi) : "ok"}); feed +1.5%: cranks ${n1errs.join(",")} (want 114 oiLimitExceeded), mark frozen at ${n1m1.markPrice} (${offBps(n1m1.markPrice, 10_150_000_000n)} bps under the feed); after > ${MARK_AGE} slots: stranger UnverifyMark ${fmt(e9)} -> verified ${v} (want 0)`);
    check("C5.label-drops-oi-cap", l.ours === false, `mark frozen at Core's OI notional cap: isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}`); }
  { const l = await label(H3); const e9 = await trySend([umIx(H3)], []); const v = await verifiedOf(H3);
    check("H3.unverify-frozen-wide-conf", h3a.e === null && h3a.v === 1 && h3oi === null && h3errs.every((x) => x !== "ok") && v === 0,
      `verified at maxConfBps 50 (${fmt(h3a.e)}), OI (${h3oi ?? "ok"}); feed +1% at conf 60 bps: cranks ${h3errs.join(",")}, mark ${h3m1.markPrice}; after > ${MARK_AGE} slots: stranger UnverifyMark ${fmt(e9)} -> verified ${v} (want 0)`);
    check("C2.label-drops-wide-conf", l.ours === false, `mark stale behind a wide-conf feed: isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}`); }
  { await setPx(SOL, 55_000_000n, 4n); const e = await trySend([actIx(S1)], []); const v = await verifiedOf(S1); const m = await mk(S1);
    check("S1.activate-stale-mark-refused", s1c === null && errCode(e) === E.markStale && v === 0,
      `mark ${m.markPrice} == fresh flat feed, last updated ${(await clockNow()).slot - m.lastOracleSlot} slots ago (> ${MARK_AGE}): Activate alone ${fmt(e)} -> verified ${v} (want ${E.markStale})`);
    if (v === 0) { const a = await verify(S1); // control (only meaningful once S1 refused: on v9 S1's Activate already verified it)
      check("S2.crank-then-activate-ok", a.e === null && a.v === 1, `control: [crank, Activate] on the same market ${fmt(a.e)} -> verified ${a.v}`); }
    else console.log(`skip S2.crank-then-activate-ok: S1 left the market verified ${v}`); }

  // ---------------- W (status clause; guard row, mutant NoUmStatus): Core winds a market down with a FRESH mark when a bankrupt leg's
  // shortfall empties the market buffer (Kernels.lean:807-813, TradeAndLiqOps.lean:328-336 on Liquidate). The age clause cannot see it; UnverifyMark must clear on status alone.
  { await setPx(SOL, 55_000_000n, 4n); const T = await mkLaunch(withPrice(base, 55_000_000n)); await setupOracle(T, SOL); const a = await verify(T);
    const [sA, sB] = await pfl2(210_000_000n); const qty = 10n ** 15n / 55_000_000n; // ~$1,000 long on $210 (IM 20%)
    const eo = await trySend([trade(P, { dex: DEX, market: T.MKT, longPortfolio: sA, longOwner: alice.publicKey, shortPortfolio: sB, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty })], [alice, bob]);
    await setPx(SOL, 38_500_000n); const ce: string[] = [];
    for (let i = 0; i < 45 && (await mk(T)).markPrice > 38_500_000n; i++) { const e = await crankLater(T); if (e) { ce.push(fmt(e)); break; } }
    const er = await trySend([liquidate(P, V, { market: T.MKT, portfolio: sA, liquidatorToken: bobTok, mode: 0 })], []); const m = await mk(T);
    const age = (await clockNow()).slot - m.lastOracleSlot; const l = await label(T);
    const e9 = await trySend([umIx(T)], []); const v = await verifiedOf(T);
    check("W1.unverify-winddown-fresh-mark", a.e === null && a.v === 1 && eo === null && er === null && m.status === 1 && age <= MARK_AGE && v === 0,
      `verified SOL market (${fmt(a.e)}), long ~$1000 on $210 (${fmt(eo)}); feed -30%, ${ce.length ? `crank ${ce[0]}` : "cranks ok"}, mark ${m.markPrice}; liquidate the bankrupt long, anyone (${fmt(er)}) -> Core status ${m.status} (want 1 WINDDOWN) with the mark ${age} slots old (<= ${MARK_AGE}); stranger UnverifyMark ${fmt(e9)} -> verified ${v} (want 0)`);
    check("C8.label-drops-winddown-fresh-mark", l.ours === false, `WINDDOWN with a fresh mark: isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ launcherV: LV, launcher: LP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER R6 FINDINGS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER R6 FINDINGS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
