/**
 * SUPERSEDED by launcher-findings11-e2e.ts (owner decision PROD-009, grace limit `graceAgeU`): the edges below are an older rule; this suite
 * is not run on the pinned ELF (ci/elf-hashes.txt) and has no line in e2e/out/launcher-r17-summary.txt. Kept as the record of round r9.
 * Council lean-launcher-r9 finding rows (launcher v10 r9 revision, adapter class; chain rows only), runnable on the r9-reviewed ELF (10bd10b8,
 * expected RED on the U rows marked [RED]) and on the revised ELF (default: GREEN). Every row asserts the SAFE behaviour. The launcher cfg has
 * NO FeedRelay program (adapter class standing alone). Relay rows: relay suite (RD0, RU*); BufferTranche rows: btranche-findings8-e2e.ts.
 * Feeds: the real Pyth SOL / BTC push PDAs (registered through RegisterFeed) holding MOCK PriceUpdateV2 bytes (as findings6-8).
 *   U  (r9 #4, owner decision): Op 9 strips when the pinned price is GENUINELY unreadable (Launcher.lean THEOREM 31, 33 and 35; rows below: older print, confidence wider
 *        than maxConfBps, a base / quote ratio above MAX_PRICE); a plain gap under 120 s does not strip; a forged or wrong account never strips.
 *        U1 [RED] leg 126 s old; U2 gap 66 s and 115 s kept; U3 [RED] conf 80 bps (maxConfBps 50); U3c conf exactly 50 bps kept;
 *        U4 [RED] ratio BTC / SOL with SOL at $0.05: 2e12 > MAX_PRICE; U4c ratio readable in band kept; U5 forged key / wrong feed id with
 *        126 s old bytes refused, label kept; U6 [RED] ratio market, quote leg 126 s old (base fresh); U7 [RED] quote leg conf 80 bps;
 *        U2c a 66 s gap whose last price is 545 bps off the mark: kept (the band needs a readable price).
 *   E  (r9 #1, exact band edges, mark 55,000,000 held, no crank): feed 56,122,448 / 53,921,569 kept (exactly 200 bps of the source on each
 *        side, floor); 56,122,449 / 53,921,568 stripped. Kill Band201 / Band199 / one-sided band mutants.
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

const REVIEWED = process.env.F9_REVIEWED === "1";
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
  console.log(`launcher r9 findings e2e (${REVIEWED ? "reviewed r9 10bd10b8" : "revised"} ELF, mock Pyth bytes at the real SOL / BTC push PDAs): core ${P.toBase58()} launcher ${LP.toBase58()}`);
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

  // ---------------- U (r9 #4, owner decision): genuinely unreadable strips, a plain gap keeps, identity first
  { const s = await fresh(); await ageLeg(SOL, 126n); stripped("U1.leg-126s-beyond-grace-stripped", s, "the leg's publishTime is 126 s old (maxFeedAge 60, grace 120)", await op9(s.T)); }
  { const s = await fresh(); const res: string[] = []; let ok = true;
    for (const ageS of [66n, 115n]) { await ageLeg(SOL, ageS); const r = await op9(s.T); res.push(`${ageS} s: ${fmt(r.e)} -> ${r.v} (age ${r.age})`); ok &&= r.e !== null && r.v === 1 && r.age <= MARK_AGE; }
    await restamp(SOL); const rC = await op9(s.T);
    check("U2.gap-under-grace-kept", s.ok && ok && errCode(rC.e) === E.stillValid && rC.v === 1, `control: ${s.pre}; a plain gap, price unchanged: stranger Op 9 extended at ${res.join("; ")} (want refused, 1); fresh again: ${fmt(rC.e)} -> ${rC.v} (want ${E.stillValid}, 1)`); }
  { const s = await fresh(); await ageLeg(SOL, 66n, undefined, undefined, 52_000_000n); const r = await op9(s.T);
    kept("U2c.gap-66s-price-off-band-kept", s, "a 66 s gap whose last price 52,000,000 is 545 bps off the mark (not readable now: the band waits for a fresh price or the grace)", r); }
  { const s = await fresh(); await setPx(SOL, 55_000_000n, 80n); stripped("U3.wide-conf-80bps-stripped", s, "the leg's confidence is 80 bps of the price (maxConfBps 50), fresh", await op9(s.T)); }
  { const s = await fresh(); await setPx(SOL, 55_000_000n, 50n); kept("U3c.conf-at-bound-kept", s, "confidence exactly 50 bps (the bound, inclusive), fresh, in band", await op9(s.T), E.stillValid); }
  { const s = await fresh(true); await setPx(SOL, 50_000n, 4n); await restamp(BTC);
    stripped("U4.ratio-above-max-price-stripped", s, "SOL (quote) at $0.05, BTC fresh: base / quote = 2e12 E6 > MAX_PRICE 1e12, both legs fresh and tight", await op9(s.T)); }
  { const s = await fresh(true); await restamp(BTC, SOL); kept("U4c.ratio-readable-in-band-kept", s, "both legs fresh, ratio unchanged", await op9(s.T), E.stillValid); }
  { const s = await fresh(); const forged = Keypair.generate().publicKey; await ageLeg(SOL, 126n, forged); await restamp(SOL);
    const r1 = await op9(s.T, [forged]);
    await ageLeg(SOL, 126n, undefined, BTC.feedId); const r2 = await op9(s.T); await restamp(SOL);
    check("U5.forged-or-wrong-feed-id-stale-leg-refused", s.ok && r1.e !== null && r1.v === 1 && r2.e !== null && r2.v === 1,
      `control: ${s.pre}; a forged leg (another key, Pyth bytes 126 s old): stranger Op 9 extended ${fmt(r1.e)} -> ${r1.v}; the pinned key holding 126 s old bytes of ANOTHER feed id: ${fmt(r2.e)} -> ${r2.v} (want refused, 1 both: identity before freshness)`); }
  { const s = await fresh(true); await restamp(BTC); await ageLeg(SOL, 126n); await restamp(BTC);
    stripped("U6.ratio-quote-leg-126s-stripped", s, "BTC (base) fresh, SOL (quote) 126 s old", await op9(s.T)); }

  { const s = await fresh(true); await restamp(BTC); await setPx(SOL, 55_000_000n, 80n); await restamp(BTC);
    stripped("U7.ratio-quote-leg-wide-conf-stripped", s, "BTC (base) fresh and tight, SOL (quote) fresh with confidence 80 bps (maxConfBps 50)", await op9(s.T)); }

  // ---------------- E (r9 #1): the band at its exact edges (mark 55,000,000 held: no crank after Activate)
  { const s = await fresh(); const res: string[] = []; let ok = s.ok;
    for (const px of [56_122_448n, 53_921_569n]) { await setPx(SOL, px, 4n); const r = await op9(s.T); res.push(`${px} (${offBps(s.m.markPrice, px)} bps floor): ${fmt(r.e)} -> ${r.v}`); ok &&= errCode(r.e) === E.stillValid && r.v === 1 && (await mk(s.T)).markPrice === 55_000_000n; }
    check("E1.band-edges-exactly-200bps-kept", ok, `control: ${s.pre}; feed at the edges |mark - feed| * 1e4 <= 200 * feed: ${res.join("; ")} (want ${E.stillValid}, 1 both)`); }
  for (const [id, px] of [["E2.band-1-unit-above-edge-stripped", 56_122_449n], ["E3.band-1-unit-below-edge-stripped", 53_921_568n]] as const) {
    const s = await fresh(); await setPx(SOL, px, 4n); const r = await op9(s.T);
    check(id, s.ok && r.e === null && r.v === 0, `${s.pre}; feed ${px} (1 unit past the 200 bps edge; mark ${s.m.markPrice} ${px > s.m.markPrice ? "below" : "above"} the feed): stranger Op 9 extended ${fmt(r.e)} -> verified ${r.v} (want ok, 0)`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ reviewed: REVIEWED, launcher: LP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER R9 FINDINGS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER R9 FINDINGS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
