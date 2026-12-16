/**
 * findings12 (lane lean-launcher-fix12, council lean-launcher-r12 #1 veto, #2, #4): the verified label is bound to the market's IDENTITY
 * (Launcher.lean `identityU`: the account at record.market exists as a Core market, on cfg.dex, with record.marketId, and its oracleAuth is
 * PDA[tag, record.adapterCfg, record.oracleBump]), not to its address; adapter-class LaunchMarket refuses maxStaleness < 316.
 * F12_REVIEWED=1 marks a run on the r12-reviewed launcher 7be44d61 with the r12-reviewed client (legacy/launcher-client-r11.ts):
 * expected RED exactly on the rows marked [RED]; default: the revised ELF + client, every row GREEN. Every row asserts the SAFE behaviour.
 *   L  (#4): L1 [RED] adapter ms 315 LaunchMarket refused 1095; L2 adapter ms 316 lands (control).
 *   I0 [RED] Activate records the oracleAuth bump (record byte 7); honest Op 9 short / extended refused 1097; client ours (control part).
 *   W  (#4, THEOREM 41): ms 316, mark age 316: Op 9 keeps AND Op 14 refused; age 317: Op 9 strips (state) at the first slot Op 14 opens (control).
 *   I1 [RED] the council's attack tx [Op14, Op16, Op19] at age 317 (first tx; nobody stripped): the market account is gone; Op 9 SHORT strips
 *        (event 252) instead of reverting. I1b [RED] the same with Op 9 EXTENDED.
 *   I2 [RED] gone, then the creator re-creates the SAME address on the SAME dex with oracleAuth = OUR adapter PDA (marketId new): client
 *        ours false, Op 9 extended strips (kills IdNoMarketId: dex and oracleAuth match).
 *   I3 [RED] gone, then re-created on a FRESH dex whose counter was moved to the recorded marketId, oracleAuth = OUR PDA (marketId EQUAL):
 *        client ours false, Op 9 short strips (kills IdNoDex).
 *   I4 [RED] a live verified market whose oracleAuth bytes are rewritten to the creator's wallet (surfnet_setAccount: models a Core upgrade
 *        that could move oracleAuth; under Core d8dee78 only CreateMarket writes it), dex and marketId unchanged: client ours false, Op 9
 *        extended strips (kills IdNoAuth); the wallet can then UpdateOracle (why the conjunct matters).
 *   I5 [RED] the council's X4-X6 path: re-created with the creator's WALLET as oracleAuth: client ours false, Op 9 strips.
 *   A0 [RED] (self-attack SA-1) the I3 instance (fresh dex, recorded marketId, OUR oracle PDA, the OLD buffer pool as bufferAuth), stripped
 *        by Op 9: [crank, Activate] refused mktMismatch 903 (Activate grants only under `instanceBound`; kills ActNoIdentity).
 *   A1 [RED] (self-attack A5) an unverified adapter market whose maxStaleness reads 315 (surfnet_setAccount: the state a pre-r12 launch
 *        leaves): Activate refused markTerms 1095 (kills ActNoStale / ActStale315); the same market at 316 activates (control, vmk).
 * r13 (lane lean-launcher-fix13, council lean-launcher-r13 G3): the council's seat rows committed:
 *   X1 [RED] a legacy record (byte 7 = 0, the oracle cfg's bump not 0): client ours false, Op 9 strips 252, [crank, Activate] restores the bump.
 *   X3 [RED] a Core-owned zombie (closed, rent sent back in the same tx): Op 9 strips 252, Activate refused.
 *   X5 [RED] the original bytes at the same address under a NON-Core owner: client ours false, Op 9 short strips 252, Activate refused
 *        (the named killing row of mutant IdNoOwner: only the owner conjunct differs).
 *   X6 control: the same bytes Core-owned are kept (1097).
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo } from "@solana/spl-token";
import { deriveDexVault, initDex, initPortfolio, depositCollateral, trade, deriveOracleAuth, adapterInit, adapterCrank, liquidate, createMarket, updateOracle, startWindDown, resolveMarket, closeAccount } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { DEX_SIZE, MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import {
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, deriveSplitPda, initLauncher, launchMarket, activate, parseMarketRecord, LaunchParams, FEED_REGISTRY_SIZE,
  registerFeed, PYTH_PUSH_PROGRAM, PYTH_RECEIVER, PYTH_DEVNET_FEEDS,
} from "../client/launcher_mut_noident.js";
import * as clientNew from "../client/launcher_mut_noident.js";
import * as clientR11 from "./legacy/launcher-client-r11.js";
import { oracleLegKeys, unverifyMarkDeviation } from "../client/launcher_mut_noident.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const REVIEWED = process.env.F12_REVIEWED === "1";
const CL: any = REVIEWED ? clientR11 : clientNew; // the client reviewed with each ELF (isOurMarket rows)
// error codes (v9 has no 1134 / 1135; the rows that want them are RED on v9 by design)
const E = { oracleTerms: 1090, markTerms: 1095, stillValid: 1097, markOffFeed: 1130 };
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
  console.log(`launcher r12 findings e2e (${REVIEWED ? "reviewed r12 7be44d61 + r11 client" : "revised"} ELF, mock Pyth bytes at the real SOL / BTC push PDAs): core ${P.toBase58()} launcher ${LP.toBase58()}`);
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
    return { REC: rec.kp.publicKey, MKT: mkt.kp.publicKey, mktKp: mkt.kp, oracleAuth, oracleBump, adp, split: splitPda, bufPool, b: SOL as Feed, q: undefined as Feed | undefined };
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

  // ---------------- r12 helpers
  const p316 = withPrice({ ...base, maxStaleness: 316n }, PX);
  /** send and return the program logs (null error: landed) */
  const sendLogs = async (ixs: TransactionInstruction[], signers: Keypair[] = []) => {
    try { const sig = await send(ixs, signers); const t = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
      return { e: null as string | null, logs: t?.meta?.logMessages ?? [] }; } catch (e: any) { return { e: `${e?.message ?? e}`.slice(0, 200) as string | null, logs: [] as string[] }; } };
  /** the EVT_UNVERIFY line of Op 9 with reason code `code` (sol_log_64: "Program log: 0x<evt>, 0x<marketId>, 0x<code>, ...") */
  const hasEvt = (logs: string[], code: number) => logs.some((l) => new RegExp(`^Program log: 0x[0-9a-f]+, 0x[0-9a-f]+, 0x${code.toString(16)}, `).test(l));
  const evtLine = (logs: string[]) => logs.filter((l) => /^Program log: 0x/.test(l)).slice(-1)[0] ?? "-";
  /** a verified adapter market at ms 316 (SOL), with the record bump */
  const vmk = async () => { await setPx(SOL, PX, 4n); const T = await mkLaunch(p316); await setupOracle(T, SOL); const a = await verify(T);
    const r = parseMarketRecord(await acct(T.REC)) as any; return { T, a, r, ok: a.e === null && a.v === 1, pre: `verified ms-316 market (${fmt(a.e)} -> ${a.v}, marketId ${r.marketId})` }; };
  /** the council's attack: no crank for 317 slots (age > ms 316), then ONE stranger tx [Op14, Op16, Op19] as the first tx at that slot */
  const killTx = async (T: Mk) => { const L = (await mk(T)).lastOracleSlot;
    const r = await atFrozen(async (c) => { await putPx(SOL, c, PX, C4, 0n); return [startWindDown(P, { market: T.MKT }), resolveMarket(P, { dex: DEX, market: T.MKT }),
      closeAccount(P, { account: T.MKT, authority: stranger.publicKey, destination: stranger.publicKey })]; }, [stranger], L + 317n);
    const gone = await conn.getAccountInfo(T.MKT, "confirmed"); return { e: r.e, gone: gone === null, age: r.c.slot - L, v: await verifiedOf(T) }; };
  /** re-create the SAME market address (the creator holds its keypair) on `dex` with `oracleAuth` (Core CreateMarket: no admin) */
  const recreate = async (T: Mk, dex: PublicKey, oracleAuth: PublicKey) => trySend([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: T.MKT,
    lamports: await rentFor(MARKET_SIZE), space: MARKET_SIZE, programId: P }), createMarket(P, { dex, market: T.MKT, mint: MINT, oracleAuth, params: { ...p316, rewardRecipient: creator.publicKey } as any })], [T.mktKp]);
  const ident = (m: any) => `dex ${m.dex.toBase58().slice(0, 8)}…, marketId ${m.marketId}, oracleAuth ${m.oracleAuth.toBase58().slice(0, 8)}…`;

  // ---------------- L (#4): adapter-class LaunchMarket refuses maxStaleness < 316
  { await setPx(SOL, PX, 4n); let e315: string | null = null; try { await mkLaunch(withPrice({ ...base, maxStaleness: 315n }, PX)); } catch (e: any) { e315 = `${e?.message ?? e} ${(e?.logs ?? []).join(" ")}`; }
    check("L1.adapter-ms315-launch-refused", errCode(e315) === E.markTerms, `adapter-class LaunchMarket at maxStaleness 315: ${e315 === null ? "LANDED" : `refused ${errCode(e315) ?? e315.slice(0, 120)}`} (want ${E.markTerms}: Op 9's 316-slot grace must fit inside Core's wind-down horizon)`);
    let e316: string | null = null; try { await mkLaunch(p316); } catch (e: any) { e316 = `${e?.message ?? e}`; }
    check("L2.adapter-ms316-launch-ok", e316 === null, `control: adapter-class LaunchMarket at maxStaleness 316: ${e316 === null ? "ok" : `refused ${errCode(e316) ?? e316.slice(0, 120)}`}`); }

  // ---------------- I0: Activate records the oracle authority's bump; an honest label is kept by both forms; the client says ours
  const A = await vmk();
  { const l = await label(A.T); const s9 = await trySend([umIx(A.T)], []); const x9 = await trySend([umxIx(A.T)], []); const v = await verifiedOf(A.T);
    check("I0.activate-records-bump-honest-kept", A.ok && A.r.oracleBump === A.T.oracleBump && errCode(s9) === E.stillValid && errCode(x9) === E.stillValid && v === 1 && l.ours === true,
      `${A.pre}: record.oracleBump ${A.r.oracleBump} (want the adapter PDA bump ${A.T.oracleBump}); stranger Op 9 short ${fmt(s9)}, extended ${fmt(x9)} -> verified ${v} (want ${E.stillValid}, ${E.stillValid}, 1); isOurMarket ours ${l.ours} ${l.why ?? ""}`); }

  // ---------------- W (#4, THEOREM 41): at ms 316 Op 9's state rule opens at the same slot as Core's Op 14
  { const W = await vmk(); const L = (await mk(W.T)).lastOracleSlot;
    const k316 = await op9F(W.T, (c) => putPx(SOL, c, PX, C4, 0n), L + 316n, true);
    const w316 = await atFrozen(async (c) => [startWindDown(P, { market: W.T.MKT })], []);
    check("W0.age316-op9-keeps-op14-refused", W.ok && k316.age === 316n && errCode(k316.e) === E.stillValid && k316.v === 1 && w316.e !== null && (await mk(W.T)).status === 0,
      `control: ${W.pre}; mark age ${k316.age}: stranger Op 9 short ${fmt(k316.e)} -> verified ${k316.v} (want ${E.stillValid}, 1); Op 14 ${fmt(w316.e)} (want refused: age not > 316)`);
    const s317 = await op9F(W.T, (c) => putPx(SOL, c, PX, C4, 0n), L + 317n, true);
    check("W1.age317-op9-strips-when-op14-opens", s317.age === 317n && s317.e === null && s317.v === 0,
      `control: mark age ${s317.age} > ms 316 (Op 14 opens): stranger Op 9 short ${fmt(s317.e)} -> verified ${s317.v} (want ok, 0: the label is strippable at every age Op 14 can wind the market down)`); }

  // ---------------- I1 / I1b [RED]: the market account is GONE (council attack tx); Op 9 short / extended strip instead of reverting
  for (const [id, ext] of [["I1.gone-op9-short-strips", false], ["I1b.gone-op9-extended-strips", true]] as const) {
    const G = await vmk(); const k = await killTx(G.T);
    const l = await label(G.T); const r = await sendLogs([ext ? umxIx(G.T) : umIx(G.T)]); const v = await verifiedOf(G.T);
    check(id, G.ok && k.e === null && k.gone && k.v === 1 && r.e === null && v === 0 && hasEvt(r.logs, 252) && l.ours === false,
      `${G.pre}; stranger [Op14, Op16, Op19] at age ${k.age}: ${fmt(k.e)}, account ${k.gone ? "deleted" : "still there"}, verified ${k.v}; stranger Op 9 ${ext ? "extended" : "short"} ${fmt(r.e)} -> verified ${v} (want ok, 0, event 252: ${evtLine(r.logs)}); isOurMarket ours ${l.ours} (want false)`); }

  // ---------------- I2 [RED]: re-created on the SAME dex with OUR adapter PDA as oracleAuth (only marketId differs)
  { const B = await vmk(); const k = await killTx(B.T); const re = await recreate(B.T, DEX, B.T.oracleAuth);
    const m: any = re === null ? await mk(B.T) : undefined;
    await restamp(SOL); const ck = re === null ? await trySend([crankIx(B.T)], []) : "skip"; await restamp(SOL);
    const l = await label(B.T); const r = await sendLogs([umxIx(B.T)]); const v = await verifiedOf(B.T);
    check("I2.recreated-same-dex-our-pda-stripped", B.ok && k.gone && re === null && m && m.marketId !== B.r.marketId && m.dex.equals(DEX) && m.oracleAuth.equals(B.T.oracleAuth) && l.ours === false && r.e === null && v === 0 && hasEvt(r.logs, 252),
      `${B.pre}; closed (${fmt(k.e)}); re-created ${fmt(re)}: ${m ? ident(m) : "-"} (record marketId ${B.r.marketId}); adapter crank ${fmt(ck)}; isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}; stranger Op 9 extended ${fmt(r.e)} -> verified ${v} (want ok, 0, event 252: ${evtLine(r.logs)})`); }

  // ---------------- I3 [RED]: re-created on a FRESH dex numbered up to the recorded marketId, OUR PDA as oracleAuth (only dex differs)
  { const C = await vmk(); const k = await killTx(C.T);
    const d2 = await newProgAcct(P, DEX_SIZE); const de = await trySend([d2.ix, initDex(P, { dex: d2.kp.publicKey, admin: funder.publicKey, mint: MINT, decimals: 6 })], [d2.kp]);
    const D2 = d2.kp.publicKey; let filler = 0; const fillErrs: string[] = [];
    while (de === null && filler < 64) { const next = (await acct(D2)).readBigUInt64LE(72); if (next >= C.r.marketId) break;
      const xs = [] as TransactionInstruction[]; const ks = [] as Keypair[];
      for (let i = 0n; i < 3n && next + i < C.r.marketId; i++) { const mm = await newProgAcct(P, MARKET_SIZE); xs.push(mm.ix, createMarket(P, { dex: D2, market: mm.kp.publicKey, mint: MINT, oracleAuth: funder.publicKey, params: { ...p316, rewardRecipient: creator.publicKey } as any })); ks.push(mm.kp); filler++; }
      const fe = await trySend(xs, ks); if (fe) { fillErrs.push(fmt(fe)); break; } }
    const re = await recreate(C.T, D2, C.T.oracleAuth); const m: any = re === null ? await mk(C.T) : undefined;
    await restamp(SOL); const l = await label(C.T); const r = await sendLogs([umIx(C.T)]); const v = await verifiedOf(C.T);
    check("I3.recreated-fresh-dex-same-id-stripped", C.ok && k.gone && de === null && re === null && m && m.marketId === C.r.marketId && m.dex.equals(D2) && m.oracleAuth.equals(C.T.oracleAuth) && l.ours === false && r.e === null && v === 0 && hasEvt(r.logs, 252),
      `${C.pre}; closed (${fmt(k.e)}); fresh dex ${fmt(de)} + ${filler} filler markets ${fillErrs.join(",")}; re-created ${fmt(re)}: ${m ? ident(m) : "-"} (record marketId ${C.r.marketId}, launcher dex ${DEX.toBase58().slice(0, 8)}…); isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}; stranger Op 9 short ${fmt(r.e)} -> verified ${v} (want ok, 0, event 252: ${evtLine(r.logs)})`); }

  // ---------------- I4 [RED]: a live verified market's oracleAuth moved to the creator's wallet (dex and marketId unchanged)
  { const D = await vmk(); const d = Buffer.from(await acct(D.T.MKT)); creator.publicKey.toBuffer().copy(d, 48);
    let inj = "ok"; try { await setRawAccount(D.T.MKT, P, d); } catch (e: any) { inj = `${e?.message ?? e}`.slice(0, 120); }
    const m: any = await mk(D.T); await restamp(SOL);
    const l = await label(D.T); const r = await sendLogs([umxIx(D.T)]); const v = await verifiedOf(D.T);
    await waitSlot((await clockNow()).slot + 3n); const up = await trySend([updateOracle(P, { market: D.T.MKT, oracleAuth: creator.publicKey, price: PX + PX / 200n })], [creator]);
    check("I4.oracleauth-moved-stripped", D.ok && inj === "ok" && m.marketId === D.r.marketId && m.dex.equals(DEX) && m.oracleAuth.equals(creator.publicKey) && l.ours === false && r.e === null && v === 0 && hasEvt(r.logs, 252),
      `${D.pre}; market oracleAuth rewritten to the creator's wallet (surfnet_setAccount ${inj}; models a Core upgrade): ${ident(m)}; isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}; stranger Op 9 extended ${fmt(r.e)} -> verified ${v} (want ok, 0, event 252: ${evtLine(r.logs)}); the wallet's UpdateOracle then ${fmt(up)}`); }

  // ---------------- I5: the council's X4-X6 path (re-created with the creator's WALLET as oracleAuth, same dex) on the revised ELF
  { const X = await vmk(); const k = await killTx(X.T); const re = await recreate(X.T, DEX, creator.publicKey); const m: any = re === null ? await mk(X.T) : undefined;
    await waitSlot((await clockNow()).slot + 3n); await restamp(SOL); const up = re === null ? await trySend([updateOracle(P, { market: X.T.MKT, oracleAuth: creator.publicKey, price: PX })], [creator]) : "skip";
    const l = await label(X.T); const r = await sendLogs([umIx(X.T)]); const v = await verifiedOf(X.T);
    check("I5.recreated-wallet-oracle-stripped", X.ok && k.gone && re === null && m && l.ours === false && r.e === null && v === 0 && hasEvt(r.logs, 252),
      `${X.pre}; closed (${fmt(k.e)}); re-created ${fmt(re)}: ${m ? ident(m) : "-"}; wallet UpdateOracle ${fmt(up)}; isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}; stranger Op 9 short ${fmt(r.e)} -> verified ${v} (want ok, 0, event 252)`); }

  // ---------------- A0 [RED] (self-attack SA-1): re-Activate on a re-created instance on a FOREIGN dex (only dex differs) is refused
  { const C = await vmk(); const k = await killTx(C.T);
    const d2 = await newProgAcct(P, DEX_SIZE); const de = await trySend([d2.ix, initDex(P, { dex: d2.kp.publicKey, admin: funder.publicKey, mint: MINT, decimals: 6 })], [d2.kp]);
    const D2 = d2.kp.publicKey; let filler = 0; const fillErrs: string[] = [];
    while (de === null && filler < 64) { const next = (await acct(D2)).readBigUInt64LE(72); if (next >= C.r.marketId) break;
      const xs = [] as TransactionInstruction[]; const ks = [] as Keypair[];
      for (let i = 0n; i < 3n && next + i < C.r.marketId; i++) { const mm = await newProgAcct(P, MARKET_SIZE); xs.push(mm.ix, createMarket(P, { dex: D2, market: mm.kp.publicKey, mint: MINT, oracleAuth: funder.publicKey, params: { ...p316, rewardRecipient: creator.publicKey } as any })); ks.push(mm.kp); filler++; }
      const fe = await trySend(xs, ks); if (fe) { fillErrs.push(fmt(fe)); break; } }
    const poolInfo = await conn.getAccountInfo(C.T.bufPool, "confirmed");
    const re = await trySend([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: C.T.MKT, lamports: await rentFor(MARKET_SIZE), space: MARKET_SIZE, programId: P }),
      createMarket(P, { dex: D2, market: C.T.MKT, mint: MINT, oracleAuth: C.T.oracleAuth, params: { ...p316, rewardRecipient: creator.publicKey, bufferAuth: C.T.bufPool } as any })], [C.T.mktKp]);
    const m: any = re === null ? await mk(C.T) : undefined;
    await restamp(SOL); const s1 = await sendLogs([umIx(C.T)]); const v1 = await verifiedOf(C.T);
    await waitSlot((await clockNow()).slot + 3n);
    const a = await verify(C.T); const l = await label(C.T);
    check("A0.reactivate-foreign-dex-refused", C.ok && k.gone && de === null && re === null && !!m && m.marketId === C.r.marketId && m.dex.equals(D2) && m.oracleAuth.equals(C.T.oracleAuth) &&
      poolInfo !== null && s1.e === null && v1 === 0 && a.e !== null && errCode(a.e) === 903 && a.v === 0 && l.ours === false,
      `${C.pre}; closed (${fmt(k.e)}); fresh dex ${fmt(de)} + ${filler} filler ${fillErrs.join(",")}; re-created ${fmt(re)}: ${m ? ident(m) : "-"}, bufferAuth = the old pool (${poolInfo ? "exists" : "MISSING"}); stranger Op 9 short ${fmt(s1.e)} -> ${v1} ${evtLine(s1.logs)}; [crank, Activate] ${fmt(a.e)} -> verified ${a.v} (want refused 903, 0); isOurMarket ours ${l.ours}`); }

  // ---------------- A1 [RED] (self-attack A5): Activate applies the adapter-class staleness floor too (a pre-r12 launch can leave ms 300-315)
  { await setPx(SOL, PX, 4n); const T = await mkLaunch(p316); await setupOracle(T, SOL);
    const d = Buffer.from(await acct(T.MKT)); d.writeBigUInt64LE(315n, 112);
    let inj = "ok"; try { await setRawAccount(T.MKT, P, d); } catch (e: any) { inj = `${e?.message ?? e}`.slice(0, 120); }
    const ms = (await mk(T)).maxStaleness; const a = await verify(T);
    check("A1.activate-adapter-ms315-refused", inj === "ok" && ms === 315n && a.e !== null && errCode(a.e) === 1095 && a.v === 0,
      `unverified adapter market, Core maxStaleness rewritten 316 -> ${ms} (surfnet_setAccount ${inj}; the state a pre-r12 LaunchMarket leaves); [crank, Activate] ${fmt(a.e)} -> verified ${a.v} (want refused 1095 markTerms, 0)`); }

  // ================= r13 (lane lean-launcher-fix13): council lean-launcher-r13 seat rows, committed (Attacker X1, X3, X5, X6; seat file
  // seats/attacker-evidence/r13-attacker-e2e.ts, text unchanged but the label prefix). X5 is the named killing row of mutant IdNoOwner.
  const fmtE = (e: string | null) => (e === null ? "ok" : `refused ${errCode(e) ?? e.slice(0, 80)}`);
  // X1 [RED] legacy record: record byte 7 (oracleBump) = 0 on an honest live verified market (what a pre-r12 Activate leaves)
  { const Lg = await vmk(); const d = Buffer.from(await acct(Lg.T.REC)); const realBump = d[7]; d[7] = 0;
    let inj = "ok"; try { await setRawAccount(Lg.T.REC, LP, d); } catch (e: any) { inj = `${e?.message ?? e}`.slice(0, 120); }
    await restamp(SOL); const l = await label(Lg.T); const x = await sendLogs([umxIx(Lg.T)]); const v = await verifiedOf(Lg.T);
    await waitSlot((await clockNow()).slot + 3n); const a = await verify(Lg.T); const r2 = parseMarketRecord(await acct(Lg.T.REC)); const l2 = await label(Lg.T);
    check("X1.legacy-bump0-fails-closed-then-reactivates", Lg.ok && inj === "ok" && realBump !== 0 && l.ours === false && x.e === null && v === 0 && hasEvt(x.logs, 252) && a.e === null && a.v === 1 && r2.oracleBump === realBump && l2.ours === true,
      `${Lg.pre}; record byte7 ${realBump} -> 0 (setAccount ${inj}); isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}; stranger Op 9 extended ${fmtE(x.e)} -> verified ${v} ${evtLine(x.logs)} (want ok, 0, 252); [crank, Activate] ${fmtE(a.e)} -> ${a.v}, bump ${r2.oracleBump} (want ok, 1, ${realBump}); ours ${l2.ours} (want true)`); }
  // X3 [RED] zombie: stranger [Op14, Op16, Op19, transfer rent back] in ONE tx keeps the closed account alive (Core-owned, size 464, magic CLOSED)
  { const Z = await vmk(); const L = (await mk(Z.T)).lastOracleSlot; const rent = await rentFor(MARKET_SIZE);
    const r = await atFrozen(async (c) => { await putPx(SOL, c, PX, C4, 0n); return [startWindDown(P, { market: Z.T.MKT }), resolveMarket(P, { dex: DEX, market: Z.T.MKT }),
      closeAccount(P, { account: Z.T.MKT, authority: stranger.publicKey, destination: stranger.publicKey }), SystemProgram.transfer({ fromPubkey: stranger.publicKey, toPubkey: Z.T.MKT, lamports: rent })]; }, [stranger], L + 317n);
    const zi = await conn.getAccountInfo(Z.T.MKT, "confirmed"); const zmag = zi ? (zi.data as Buffer).readUInt32LE(0).toString(16) : "-";
    const l = await label(Z.T); const s = await sendLogs([umIx(Z.T)]); const v = await verifiedOf(Z.T);
    const re = await trySend([createMarket(P, { dex: DEX, market: Z.T.MKT, mint: MINT, oracleAuth: Z.T.oracleAuth, params: { ...p316, rewardRecipient: creator.publicKey } as any })], [Z.T.mktKp]);
    const a = await trySend([actIx(Z.T)], []); const va = await verifiedOf(Z.T);
    check("X3.zombie-core-owned-closed-strips", Z.ok && r.e === null && !!zi && zi.owner.equals(P) && zi.data.length === MARKET_SIZE && l.ours === false && s.e === null && v === 0 && hasEvt(s.logs, 252) && a !== null && va === 0,
      `${Z.pre}; stranger [Op14, Op16, Op19, transfer ${rent}] ${fmtE(r.e)}: account ${zi ? `alive owner ${zi.owner.toBase58().slice(0, 8)}… size ${zi.data.length} magic 0x${zmag}` : "gone"}; isOurMarket ours ${l.ours} ${l.why ?? ""}; stranger Op 9 short ${fmtE(s.e)} -> ${v} ${evtLine(s.logs)} (want ok, 0, 252); Core CreateMarket over the zombie ${fmtE(re)}; Activate ${fmtE(a)} -> ${va} (want refused, 0)`); }
  // X5 [RED] lookalike: after close, the address holds the ORIGINAL market bytes (dex, marketId, oracleAuth, status ACTIVE, fresh mark) under a
  //    NON-Core owner (OracleAdapter; models the creator's own program re-creating it). Only the owner conjunct of `ex` distinguishes it.
  { const K = await vmk(); const orig = Buffer.from(await acct(K.T.MKT)); const k = await killTx(K.T);
    const c0 = await clockNow(); orig.writeBigUInt64LE(c0.slot, 88);
    let inj = "ok"; try { await setRawAccount(K.T.MKT, OA, orig); } catch (e: any) { inj = `${e?.message ?? e}`.slice(0, 120); }
    await restamp(SOL); const l = await label(K.T); const s = await sendLogs([umIx(K.T)]); const v = await verifiedOf(K.T);
    const a = await trySend([actIx(K.T)], []); const va = await verifiedOf(K.T);
    check("X5.lookalike-foreign-owner-strips", K.ok && k.gone && inj === "ok" && l.ours === false && s.e === null && v === 0 && hasEvt(s.logs, 252) && a !== null && va === 0,
      `${K.pre}; closed (${fmtE(k.e)}); original bytes re-injected under owner OracleAdapter (setAccount ${inj}); isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}; stranger Op 9 short ${fmtE(s.e)} -> ${v} ${evtLine(s.logs)} (want ok, 0, 252); Activate ${fmtE(a)} -> ${va} (want refused, 0)`); }
  // X6 control: the same lookalike but Core-owned and live (models Core writing it): identity intact, so the label is KEPT (X5 turned on the owner only)
  { const K = await vmk(); const orig = Buffer.from(await acct(K.T.MKT)); const k = await killTx(K.T);
    const c0 = await clockNow(); orig.writeBigUInt64LE(c0.slot, 88);
    let inj = "ok"; try { await setRawAccount(K.T.MKT, P, orig); } catch (e: any) { inj = `${e?.message ?? e}`.slice(0, 120); }
    const s = await trySend([umIx(K.T)], []); const v = await verifiedOf(K.T);
    check("X6.control-core-owned-lookalike-kept", K.ok && k.gone && inj === "ok" && errCode(s) === E.stillValid && v === 1,
      `control: ${K.pre}; closed; original bytes re-injected under Core (setAccount ${inj}); stranger Op 9 short ${fmtE(s)} -> ${v} (want ${E.stillValid}, 1)`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ launcher: LP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER FINDINGS12 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER FINDINGS12 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
