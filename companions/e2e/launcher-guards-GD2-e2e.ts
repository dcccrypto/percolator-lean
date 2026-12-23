/**
 * launcher guard rows GD2 (lane checklist-launcher, PROD-052 item 4): the oracle-read path of Op 9 `UnverifyMark` (extended form: cfg, record, market,
 * oracle cfg, leg feeds): legReadInto, adapterReadInto, relayReadInto, adapterClassReadInto, relayClassReadInto, oracleReadNowInto, oracleAuthBound,
 * instanceBound, marketBound; and the adapterSpotInto branch / guard of Op 3 `Activate`.
 * Every row is SIMULATE-ONLY (nothing lands; rows do not depend on each other). One cfg (InitLauncher, with a relay program), one real launched market
 * (and its real buffer pool) are the donors; every Op 9 scenario writes COPIES of the record / the Core market (surfnet_setAccount, new keys), a raw
 * oracle cfg (adapter 312 B or relay 352 B) and raw Pyth PriceUpdateV2 feed accounts. The mark is 100.000000, live and fresh, so an Op 9 read that is
 * readable and in band KEEPS (refused 1097 stillValid) and a strip is an accepted simulation whose event log carries the reason code
 * (252 market not bound, 253 unreadable, 254 outside the band) and the spot read. Each row violates exactly one guard / branch (every earlier guard
 * passes) and asserts the guard's own error: a custom code or the built-in InstructionError name.
 * Activate rows: the real market is rewritten in place (surfnet_setAccount) with the adapter's oracleAuth PDA, a fresh mark and the registry gets
 * raw entries for the raw feeds.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY, TransactionInstruction } from "@solana/web3.js";
import { deriveOracleAuth } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { MARKET_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import {
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, activate, unverifyMarkDeviation,
  LaunchParams, FEED_REGISTRY_SIZE, PYTH_PUSH_PROGRAM,
} from "../client/launcher.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(size), space: size, programId: owner }) };
}
async function setRawAccount(key: PublicKey, owner: PublicKey, data: Buffer, lamports = 20_000_000) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
const ekind = (err: any): string => err === null || err === undefined ? "ok" : typeof err === "string" ? err
  : err.InstructionError ? (typeof err.InstructionError[1] === "string" ? err.InstructionError[1] : typeof err.InstructionError[1]?.Custom === "number" ? `custom ${err.InstructionError[1].Custom}` : JSON.stringify(err.InstructionError[1])) : JSON.stringify(err);
const clock = async () => { const d = await acct(SYSVAR_CLOCK_PUBKEY); return { slot: d.readBigUInt64LE(0), ts: d.readBigInt64LE(32) }; };

// ---- layouts (Launcher.lean RecOff / CfgOff; Percolator MktOff; OracleAdapter AdpOff / PythOff; FeedRelay CfgOff)
const RO = { verified: 5, oracleClass: 6, oracleBump: 7, cfg: 8, market: 40, adapterCfg: 176 };
const MK = { status: 4, dex: 16, oracleAuth: 48, markPrice: 80, lastOracleSlot: 88, maxStaleness: 112, maxMoveBps: 160 };
const AO = { size: 312, pdaBump: 4, feedType: 5, quoteFeedType: 6, flags: 7, percProg: 8, market: 40, feedAccount: 72, maxFeedAge: 104, maxConfBps: 112, feedOwner: 128, feedId: 160,
  quoteFeed: 192, quoteFeedOwner: 224, quoteFeedId: 256 };
const RL = { size: 352, version: 4, sourceType: 5, mode: 6, halt: 7, percProg: 8, sourceAccount: 72, sourceOwner: 104, sourceFeedId: 136, maxSourceAge: 200, maxConfBps: 208, market: 232, pdaBump: 272 };
const FLAG_Q = 1, FLAG_PF = 2, FLAG_PQ = 4;
const DISC_PYTH = 0xCDF47E9D6323F122n;
const E = { stillValid: 1097, markOffFeed: 1130, markResolution: 1132 };
const OERR = { feedMismatch: 302, badFeedFormat: 304, badFeedId: 305 };
const u64put = (b: Buffer, o: number, v: bigint) => b.writeBigUInt64LE(v, o);

async function main() {
  console.log(`launcher guards GD2: RPC ${RPC} launcher ${LP.toBase58()}`);
  const protocolOwner = Keypair.generate(), creator = Keypair.generate();
  const OWN = Keypair.generate().publicKey;                 // owner program of the raw Pyth feed accounts (an allowed feed owner in the cfg)
  const RELAY_PROG = Keypair.generate().publicKey;
  const rk = () => Keypair.generate().publicKey;

  // ---------------- state prefix: cfg (with relay program and registry), one real launch + its buffer pool
  const cfgA = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), regA = await newProgAcct(LP, FEED_REGISTRY_SIZE);
  await send([cfgA.ix, regA.ix, initLauncher(LP, { cfg: cfgA.kp.publicKey, registry: regA.kp.publicKey, pythPushProg: PYTH_PUSH_PROGRAM, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey,
    insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP, feedRelay: RELAY_PROG, protocolBps: 2000n, bufferBps: 1200n, lpBps: 3200n, minTradeFeeBps: 5n, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY,
    feedOwners: [OWN, rk(), rk()], authority: funder.publicKey, minLpLockup: 150n, lpDripSlots: 1200n })], [cfgA.kp, regA.kp]);
  const CFG = cfgA.kp.publicKey, REG = regA.kp.publicKey;
  const params: LaunchParams = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n };
  const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp0 = Keypair.generate();
  const [split, sbump] = deriveSplitPda(LP, rec.kp.publicKey);
  const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
  const [adpAuth0, oracleBump0] = deriveOracleAuth(OA, adp0.publicKey);
  await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: CFG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
    oracleAuth: adpAuth0, splitPda: split, bump: sbump, bufBump, params: { ...params, bufferAuth: bufPool }, oracleCfg: adp0.publicKey, oracleBump: oracleBump0, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
  await send([insInitPool(IM, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 })], []);
  const REC0 = rec.kp.publicKey, MKT0 = mkt.kp.publicKey;
  const recData0 = Buffer.from(await acct(REC0)), mktData0 = Buffer.from(await acct(MKT0));
  const cfgData = Buffer.from(await acct(CFG));
  const recLam = (await conn.getAccountInfo(REC0))!.lamports, mktLam = (await conn.getAccountInfo(MKT0))!.lamports;
  check("GD2.init", recData0.length === MARKET_RECORD_SIZE && mktData0.length === MARKET_SIZE, `cfg ${CFG.toBase58().slice(0, 8)} market ${MKT0.toBase58().slice(0, 8)} (real launch + buffer pool)`);

  // ---------------- raw fixtures
  const MARK = 100_000_000n;
  type FeedO = { price?: bigint; confBps?: bigint; ageSecs?: bigint; fid?: Buffer; disc?: bigint; ver?: number; len?: number; owner?: PublicKey };
  /** a raw Pyth PriceUpdateV2 account (price E6 at expo -8), publishTime = cluster time - ageSecs */
  const mkFeed = async (o: FeedO, c: { slot: bigint; ts: bigint }, fixedFid?: Buffer) => {
    const key = rk(), price = o.price ?? MARK, conf = (price * (o.confBps ?? 4n)) / 10_000n, fid = o.fid ?? fixedFid ?? Buffer.alloc(32, 7);
    const d = Buffer.alloc(133);
    d.writeBigUInt64LE(o.disc ?? DISC_PYTH, 0); d[40] = o.ver ?? 1; fid.copy(d, 41);
    d.writeBigInt64LE(price * 100n, 73); d.writeBigUInt64LE(conf * 100n, 81); d.writeInt32LE(-8, 89);
    d.writeBigInt64LE(c.ts - (o.ageSecs ?? 2n), 93); d.writeBigUInt64LE(c.slot > 0n ? c.slot - 1n : 0n, 125);
    const data = d.subarray(0, o.len ?? 133); const owner = o.owner ?? OWN;
    await setRawAccount(key, owner, Buffer.from(data));
    return { key, fid, owner, data: Buffer.from(data) };
  };
  const BASE_FID = Buffer.alloc(32, 7), QUOTE_FID = Buffer.alloc(32, 9);
  const adapterRaw = (adpKey: PublicKey, mktKey: PublicKey, bump: number, b: { key: PublicKey; owner: PublicKey }, q: { key: PublicKey; owner: PublicKey } | undefined, flags: number) => {
    const d = Buffer.alloc(AO.size);
    d.writeUInt32LE(0x5044414f, 0); d[AO.pdaBump] = bump; d[AO.feedType] = 1; d[AO.quoteFeedType] = 1; d[AO.flags] = flags;
    P.toBuffer().copy(d, AO.percProg); mktKey.toBuffer().copy(d, AO.market); b.key.toBuffer().copy(d, AO.feedAccount); b.owner.toBuffer().copy(d, AO.feedOwner); BASE_FID.copy(d, AO.feedId);
    u64put(d, AO.maxFeedAge, 60n); u64put(d, AO.maxConfBps, 100n);
    if (q) { q.key.toBuffer().copy(d, AO.quoteFeed); q.owner.toBuffer().copy(d, AO.quoteFeedOwner); QUOTE_FID.copy(d, 256); }
    return d;
  };
  const relayRaw = (mktKey: PublicKey, bump: number, src: { key: PublicKey; owner: PublicKey }, halt: number) => {
    const d = Buffer.alloc(RL.size);
    d.writeUInt32LE(0x594c5246, 0); d[RL.version] = 3; d[RL.sourceType] = 1; d[RL.mode] = 1; d[RL.halt] = halt; P.toBuffer().copy(d, RL.percProg);
    src.key.toBuffer().copy(d, RL.sourceAccount); src.owner.toBuffer().copy(d, RL.sourceOwner); BASE_FID.copy(d, RL.sourceFeedId);
    u64put(d, RL.maxSourceAge, 60n); u64put(d, RL.maxConfBps, 100n); mktKey.toBuffer().copy(d, RL.market); d[RL.pdaBump] = bump;
    return d;
  };

  // ---------------- Op 9 scenario
  type O = {
    cls?: 0 | 1; quote?: boolean; flags?: number; base?: FeedO; quoteF?: FeedO; adapterMod?: (b: Buffer) => void;
    dropF1?: boolean; altBase?: boolean; ocOwner?: PublicKey; ocLen?: number; ocKeyDiff?: boolean; halt?: number; relayLen?: number;
    mktOwner?: PublicKey; mktDex?: PublicKey; mark?: bigint;
  };
  const op9 = async (o: O = {}) => {
    const c = await clock(), cls = o.cls ?? 0;
    const base = await mkFeed(o.base ?? {}, c, BASE_FID);
    const quote = o.quote ? await mkFeed({ price: 2_000_000n, ...(o.quoteF ?? {}) }, c, QUOTE_FID) : undefined;
    const ocKey = rk(), mk = rk(), recK = rk();
    const [auth, bump] = cls === 1 ? PublicKey.findProgramAddressSync([Buffer.from("frly"), ocKey.toBuffer()], RELAY_PROG) : deriveOracleAuth(OA, ocKey);
    const flags = o.flags ?? (FLAG_PF | (o.quote ? FLAG_Q | FLAG_PQ : 0));
    let ocData = cls === 1 ? relayRaw(mk, bump, { key: base.key, owner: OWN }, o.halt ?? 0) : adapterRaw(ocKey, mk, bump, { key: base.key, owner: OWN }, quote, flags);
    if (cls === 0) o.adapterMod?.(ocData);
    if (o.ocLen !== undefined && cls === 0) ocData = ocData.subarray(0, o.ocLen);
    if (o.relayLen !== undefined && cls === 1) ocData = Buffer.concat([ocData, Buffer.alloc(o.relayLen - RL.size)]);
    const ocPassed = o.ocKeyDiff ? rk() : ocKey;
    await setRawAccount(ocPassed, o.ocOwner ?? (cls === 1 ? RELAY_PROG : OA), Buffer.from(ocData));
    const md = Buffer.from(mktData0); auth.toBuffer().copy(md, MK.oracleAuth); u64put(md, MK.markPrice, o.mark ?? MARK); u64put(md, MK.lastOracleSlot, c.slot + 1n); md[MK.status] = 0;
    u64put(md, MK.maxMoveBps, 50n); u64put(md, MK.maxStaleness, 1500n); if (o.mktDex) o.mktDex.toBuffer().copy(md, MK.dex);
    await setRawAccount(mk, o.mktOwner ?? P, md, mktLam);
    const rd = Buffer.from(recData0); rd[RO.verified] = cls === 1 ? 2 : 1; rd[RO.oracleClass] = cls; rd[RO.oracleBump] = bump; mk.toBuffer().copy(rd, RO.market); ocKey.toBuffer().copy(rd, RO.adapterCfg);
    await setRawAccount(recK, LP, rd, recLam);
    const feeds = [o.altBase ? (await mkFeed(o.base ?? {}, c, BASE_FID)).key : base.key, ...(quote && !o.dropF1 ? [quote.key] : [])];
    const ix = unverifyMarkDeviation(LP, { cfg: CFG, record: recK, market: mk, oracleCfg: ocPassed, feeds });
    const sim = await conn.simulateTransaction(new Transaction().add(ix), [funder], [recK]);
    const logs = sim.value.logs ?? [];
    // log64 EVT_UNVERIFY (98 = 0x62): marketId, reason code, spot, mark
    let ev: { code: bigint; spot: bigint; p: bigint } | undefined;
    for (const l of logs) { const m = /Program log: ((?:0x[0-9a-f]+(?:, )?){5})/.exec(l); if (m) { const v = m[1].split(", ").map((x) => BigInt(x)); if (v[0] === 98n) ev = { code: v[2], spot: v[3], p: v[4] }; } }
    return { kind: ekind(sim.value.err), logs: logs.slice(-3).join(" | ").slice(0, 260), ev };
  };
  const want = (id: string, r: Awaited<ReturnType<typeof op9>>, w: number | string, why: string) => {
    const ws = typeof w === "number" ? `custom ${w}` : w;
    check(id, r.kind === ws, `${why}: ${r.kind === "ok" ? "accepted (simulated)" : "refused " + r.kind} (want ${ws}; ${r.logs})`);
  };
  /** a strip: the simulation is accepted and the event carries reason `code`, and (when given) the spot read `spot` */
  const strip = (id: string, r: Awaited<ReturnType<typeof op9>>, code: bigint, spot: bigint | undefined, why: string) => {
    check(id, r.kind === "ok" && r.ev?.code === code && (spot === undefined || r.ev?.spot === spot),
      `${why}: ${r.kind === "ok" ? "accepted (simulated)" : "refused " + r.kind}, event code ${r.ev?.code} spot ${r.ev?.spot} (want strip code ${code}${spot !== undefined ? ` spot ${spot}` : ""}; ${r.logs})`);
  };
  const KEEP = E.stillValid;

  // ================= controls: the readable, in-band reads KEEP (kills the IF of oracleReadNowInto 2320, oracleAuthBound 2325, instanceBound 2331, marketBound 2341)
  want("GD2.op9.adapter-keep", await op9(), KEEP, "class 0, single-leg adapter, fresh good feed at the mark: kept");
  want("GD2.op9.relay-keep", await op9({ cls: 1 }), KEEP, "class 1, relay source fresh good at the mark: kept");
  want("GD2.op9.quote-keep", await op9({ quote: true, base: { price: 200_000_000n } }), KEEP, "quote adapter 200 / 2 = 100: in band, kept (2290 IT, 2283)");

  // ================= marketBound / instanceBound (2331, 2337, 2341)
  strip("GD2.op9.dex-differs", await op9({ mktDex: rk() }), 252n, 0n, "market.dex is not cfg.dex (all else bound): stripped, event 252");
  strip("GD2.op9.market-owner", await op9({ mktOwner: SystemProgram.programId }), 252n, 0n, "market (right size, magic, ids) not owned by Core: stripped, event 252");

  // ================= oracleReadNowInto / adapterClassReadInto / relayClassReadInto guards (2307-2319)
  want("GD2.op9.adapter-key", await op9({ ocKeyDiff: true }), LERR.badAdapter, "oracle cfg passed under a key other than record.adapterCfg (a byte-identical adapter)");
  want("GD2.op9.adapter-owner", await op9({ ocOwner: rk() }), LERR.badAdapter, "adapter cfg not owned by cfg.oracleAdapterProg");
  want("GD2.op9.adapter-size", await op9({ ocLen: AO.size - 1 }), LERR.badAdapter, "adapter cfg 311 B < 312");
  want("GD2.op9.adapter-no-f1", await op9({ quote: true, dropF1: true, base: { price: 200_000_000n } }), "NotEnoughAccountKeys", "quote adapter but only the base feed passed (n = 5)");
  want("GD2.op9.relay-owner", await op9({ cls: 1, ocOwner: rk() }), LERR.badRelay, "relay cfg not owned by cfg.feedRelayProg");
  want("GD2.op9.relay-size", await op9({ cls: 1, relayLen: RL.size + 1 }), LERR.badRelay, "relay cfg 353 B != 352");

  // ================= relayReadInto halt (2298)
  strip("GD2.op9.relay-halt", await op9({ cls: 1, halt: 1 }), 253n, 0n, "relay halted: unreadable, stripped (253), spot 0");

  // ================= legReadInto guards (2254-2262), single-leg class 0
  want("GD2.leg.not-pinnable", await op9({ adapterMod: (b) => { b[AO.feedType] = 2; } }), LERR.notPinnable, "adapter base feed type 2 (not Pyth V2)");
  want("GD2.leg.feed-mismatch", await op9({ altBase: true }), OERR.feedMismatch, "feed account passed is a copy under another key than adapter.feedAccount");
  want("GD2.leg.owner", await op9({ base: { owner: rk() } }), "IllegalOwner", "feed account not owned by adapter.feedOwner");
  want("GD2.leg.short", await op9({ base: { len: 132, disc: 0n } }), "AccountDataTooSmall", "feed data 132 B < 133 (and a wrong discriminator: without the size guard the disc check, 304, would answer first; the later postedSlot load at 125..133 would fault the same error)");
  want("GD2.leg.disc", await op9({ base: { disc: 0n } }), OERR.badFeedFormat, "feed data with a wrong discriminator");
  want("GD2.leg.ver", await op9({ base: { ver: 0 } }), OERR.badFeedFormat, "feed verification level 0, not Full");
  want("GD2.leg.fid-pinned", await op9({ base: { fid: Buffer.alloc(32, 8) } }), OERR.badFeedId, "FLAG_PIN_FID set, the feed's id is not the pinned one");
  want("GD2.leg.fid-unpinned-ok", await op9({ flags: 0, base: { fid: Buffer.alloc(32, 8) } }), KEEP, "FLAG_PIN_FID clear: the feed id is not compared (kept)");

  // ================= legReadInto conf / price class (2266, 2269) and the strip reasons
  strip("GD2.leg.good-out-of-band", await op9({ base: { price: 110_000_000n } }), 254n, 110_000_000n, "good fresh feed 10% off the mark: band strip (254), spot is the feed price");
  want("GD2.leg.wide-conf-gap", await op9({ base: { price: 110_000_000n, confBps: 500n } }), KEEP, "conf 5% > maxConfBps 1%: a GAP, kept although the price is 10% off");
  strip("GD2.leg.old-good", await op9({ base: { ageSecs: 400n } }), 253n, MARK, "feed 400 s old (past grace), conf good: unreadable (253), spot = the scaled price");
  strip("GD2.leg.old-wide-conf", await op9({ base: { ageSecs: 400n, confBps: 500n } }), 253n, 0n, "feed 400 s old and conf wide: unreadable (253), spot 0 (not good)");

  // scale fails (price above MAX_PRICE) so sOk is false but pg is non-zero: the conf check must use 0, not pg (2266: with pg and a huge maxConfBps mulDiv64 overflows)
  want("GD2.leg.scale-fail-conf", await op9({ base: { price: 2_000_000_000_000n }, adapterMod: (b) => u64put(b, AO.maxConfBps, 1_000_000_000_000n) }), KEEP, "price 2e12 > MAX_PRICE (not good, pg 2e12), adapter maxConfBps 1e12: a GAP, kept (no overflow in the conf bound)");

  // ================= adapterReadInto quote leg (2283, 2290, 2293)
  strip("GD2.quote.leg-unreadable", await op9({ quote: true, base: { price: 200_000_000n }, quoteF: { ageSecs: 400n } }), 253n, 0n, "quote feed past grace: the worst class is unreadable (253), spot 0");
  want("GD2.quote.ratio-over-max", await op9({ quote: true, base: { price: 500_000_000_000n }, quoteF: { price: 100_000n } }), KEEP, "base 500000 / quote 0.1 = 5e12 > MAX_PRICE: a GAP, kept");
  strip("GD2.quote.out-of-band", await op9({ quote: true, base: { price: 220_000_000n } }), 254n, 110_000_000n, "base 220 / quote 2 = 110: band strip (254), spot 110000000");

  // ================= Activate: adapterSpotInto (2234, 2238)
  const act = async (o: { quote: boolean; basePrice: bigint; quotePrice?: bigint; mark: bigint }) => {
    const c = await clock();
    const base = await mkFeed({ price: o.basePrice }, c, BASE_FID), quote = o.quote ? await mkFeed({ price: o.quotePrice ?? 2_000_000n }, c, QUOTE_FID) : undefined;
    const adpKey = rk(), [auth, bump] = deriveOracleAuth(OA, adpKey);
    await setRawAccount(adpKey, OA, adapterRaw(adpKey, MKT0, bump, base, quote, FLAG_PF | (quote ? FLAG_Q | FLAG_PQ : 0)));
    const reg = Buffer.from(await acct(REG)); u64put(reg, 8, quote ? 2n : 1n);
    const ent = (i: number, f: { key: PublicKey; owner: PublicKey; fid: Buffer }) => { const e = 64 + i * 176; f.key.toBuffer().copy(reg, e); f.owner.toBuffer().copy(reg, e + 32); f.fid.copy(reg, e + 64); reg[e + 160] = 1; reg[e + 161] = 1; };
    ent(0, base); if (quote) ent(1, quote);
    await setRawAccount(REG, LP, reg, (await conn.getAccountInfo(REG))!.lamports);
    const md = Buffer.from(mktData0); auth.toBuffer().copy(md, MK.oracleAuth); u64put(md, MK.markPrice, o.mark); u64put(md, MK.lastOracleSlot, c.slot + 1n); md[MK.status] = 0;
    await setRawAccount(MKT0, P, md, mktLam);
    const recK = rk(), rd = Buffer.from(recData0); rd[RO.verified] = 0; adpKey.toBuffer().copy(rd, RO.adapterCfg); await setRawAccount(recK, LP, rd, recLam);
    const ix = activate(LP, { cfg: CFG, record: recK, market: MKT0, adapterCfg: adpKey, bufPool, registry: REG, legs: [{ feed: base.key, idx: 0 }, ...(quote ? [{ feed: quote.key, idx: 1 }] : [])] });
    const sim = await conn.simulateTransaction(new Transaction().add(ix), [funder], [recK]);
    const acc = sim.value.accounts?.[0]; const verified = acc?.data ? Buffer.from(acc.data[0], "base64")[RO.verified] : undefined;
    return { kind: ekind(sim.value.err), verified, logs: (sim.value.logs ?? []).slice(-3).join(" | ").slice(0, 260) };
  };
  { const r = await act({ quote: false, basePrice: MARK, mark: MARK });
    check("GD2.act.single-leg", r.kind === "ok" && r.verified === 1, `single-leg adapter at the mark: Activate accepted, verified ${r.verified} (${r.kind}; ${r.logs})`); }
  { const r = await act({ quote: true, basePrice: 200_000_000n, mark: MARK });
    check("GD2.act.quote", r.kind === "ok" && r.verified === 1, `quote adapter 200 / 2 = 100 = the mark: Activate accepted, verified ${r.verified} (${r.kind}; ${r.logs})`); }
  { const r = await act({ quote: true, basePrice: 1n, mark: 0n });
    check("GD2.act.quote-ratio-zero", r.kind === `custom ${E.markOffFeed}`, `quote adapter 1e-6 / 2 floors to 0 (mark 0): refused by the spot range guard (want custom ${E.markOffFeed}, not ${E.markResolution}; got ${r.kind}; ${r.logs})`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER GD2 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER GD2 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
