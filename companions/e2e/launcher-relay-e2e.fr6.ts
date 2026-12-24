/**
 * fr6 (lane lean-launcher-fix12, council lean-launcher-r12 #1, #6; supersedes fr5, every fr5 row carried unchanged):
 *   A4c the honest relay-class Activate lands (named row: r12c Activate checks the identity, so identity mutants die here, 903).
 *   RI0 [RED on launcher 7be44d61] relay-class Activate records the relay PDA bump (oracleBump, the record's byte 7) and the relay label is kept by Op 9
 *        (identity intact; kills IdAuthOneClass / NoStoreBump on the relay class).
 *   RL0 control: a relay-class LaunchMarket at maxStaleness 300 lands (the r12 adapter-class floor; kills LaunchStaleBoth).
 *   RA4 a REAL relay hold followed by a bad source run (r12 #6; RA0-RA2 start the bad source at Activate): minFundDt 300 (= ms/2, the
 *        longest flat-price hold Activate admits at ms 600): a fresh, flat, readable source -> every crank at mark age 10 / 150 / 299 is HELD (it
 *        lands without the Core CPI, FeedRelay EVT_HOLD; the gate's minFundDt rule) and Core's mark ages; from age 300 the source turns bad (80 bps > 50) -> the crank is refused wideConf (965).
 *        Op 9's limit is `unverifyAgeLimitU` (rows RA0-RA2 measure its edges). Core Op 14
 *        opens at mark age ms + 1 = 601, after a bad run of 301 slots (the FeedRelay lane's residual, r12 #3).
 * fr5 (lane lean-launcher-fix11, council lean-launcher-r11 #1 / #7, owner decisions PROD-009 / PROD-011: the relay class ships in the beta):
 * Op 9's state rule for the relay class (limit stated once: Launcher.lean `unverifyAgeLimitU`, THEOREM 41b; rows below measure the edges).
 * Path A (the source's publish time) is stated in the spec too. New rows: RH1n (565 slots, kept), RU2n / RU7n (126 / 121 s,
 * kept), RG0 / RG1 (179-180 / 181 s exact edges), RA0-RA2 (mark age 564 / 840 / 841 kept, 842 stripped, at a frozen clock), RA3 (Core
 * Op 14 winds the market down: Op 9 strips at once). RU2 / RU7 now at 181 s; RU5's forged source 200 s old (past the grace, kills UrNoPin).
 * Rows RED on launcher 7028afb3: RH1n RU2n RU7n RG0 RA0 RA1 RA3.
 * fr4 (lane lean-launcher-fix10, council lean-launcher-r10): runs on the head relay (FeedRelay r6+, ci/feedrelay-elf-hashes.txt): the fill
 * goes alone after a refused crank (r6 G9, 971); RT0 / RT1 lag premise = a source jump (the r6 relay no longer holds the price); r10 rows RD0b, RD0c, RD0c2,
 * RU4 (inverted by PROD-009: one wide print keeps), RU7, RU8, RV1 / RV1c (relay cfg version check at Activate).
 * Launcher v8 (council lean-launcher-r4 #1): MR1 = a relay-class market whose mark is off the registered source cannot be verified;
 * MR0 = relay crank + Activate in one tx (positive control). Runs with FeedRelay fix3 (v2 cfg + relay root).
 * L2 e2e (STEER stf1): Launcher v4 + FeedRelay mode 1. A market launched through our Launcher is bound to the FeedRelay PDA as its
 * oracleAuth (the OracleAdapter path stays the default), activated by the launcher, traded to build a Core premium, and cranked by the
 * relay: funding sign and size are checked against the spec formula, Core's own K-index and Toly's CLI cap function.
 * Next to Toly's stack (UNMODIFIED, certified six ELFs: d8dee78 by default, the a653dcf set via e2e/e2e-on-core.sh; each run log names its set) on a local surfpool simnet; Toly's builders for every Core / InsuranceModule instruction.
 *
 * v7 (council lean-launcher-r3 #1, #9): the relay source is a registered push-oracle feed account (A5: an unregistered source is
 *   refused 1094) and 2 * minFundDt <= maxStaleness (RB7). LAUNCHER_V=6 runs the v6 ABI (RED evidence on 803e4ea9).
 * Env: SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, FEED_RELAY_ID, HOME (isolated funder), OUT_JSON, LEAN_LOCAL_OK=1, LAUNCHER_V.
 * Run: LAUNCHER_SO=.../percolator_launcher_v4.so FEED_RELAY_SO=... TEST=launcher-relay-e2e.ts ./e2e-feedrelay.sh <label>
 */
import fs from "node:fs";
import crypto from "node:crypto";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, initPortfolio, depositCollateral, trade, refreshLeg, startWindDown } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, K_ZERO, ADL_ONE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE, oracleFundingCapE6 } from "../../work/percolator-cli-local/src/lean/abi.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  LAUNCHER_CFG_SIZE_V7, LAUNCHER_CFG_SIZE_V6, FEED_REGISTRY_SIZE, derivePushFeed, registerFeed, MARKET_RECORD_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, activate, parseLauncherCfg, parseMarketRecord, LaunchParams, markLive, markAgeLimit,
} from "../client/launcher.js";
import { unverifyMarkDeviation, unverifyAgeLimit, relayHoldDt } from "../client/launcher.js";
import { RELAY_CFG_SIZE, RERR, SOURCE_PYTH_V2, initRelay, setHalt, crank, deriveRelayPda, parseRelayCfg, initRoot, registerSource } from "../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!), RP = new PublicKey(process.env.FEED_RELAY_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const [VAULT] = deriveDexVault(P, DEX);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number | null, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected ${code ?? "a refusal"}`); }
  catch (e: any) {
    const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
    const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg), got = m ? parseInt(m[1], 16) : null;
    check(id, code === null ? true : got === code, `${why}: refused with ${got ?? "non-custom error: " + msg.slice(0, 140)} (want ${code ?? "any"})`);
  }
}
async function trySend(ixs: TransactionInstruction[], signers: Keypair[]): Promise<string | null> {
  try { await send(ixs, signers); return null; } catch (e: any) { return `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`.slice(0, 400); }
}
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(size), space: size, programId: owner }) };
}
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum} (F=${d.totalRewards})`);
}
const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
async function rpc(method: string, params: any[]) { const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const j: any = await r.json(); if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`); return j.result; }
async function clockProcessed() { const c = (await conn.getAccountInfo(new PublicKey("SysvarC1ock11111111111111111111111111111111"), "processed"))!.data as Buffer; return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; }
/** fr5 (as findings10): `prep` and ONE transaction at a FROZEN cluster clock (optionally after travelling to `travelTo`): the transaction
 *  executes at the frozen slot / unix time `c`, so a mark updated at slot L is exactly `travelTo - L` slots old at execution. */
async function atFrozen(prep: (c: { slot: bigint; ts: bigint }) => Promise<TransactionInstruction[]>, travelTo?: bigint) {
  await rpc("surfnet_pauseClock", []); let sig: string | null = null, err: string | null = null; let c = { slot: 0n, ts: 0n };
  try {
    if (travelTo !== undefined) { await rpc("surfnet_timeTravel", [{ absoluteSlot: Number(travelTo) }]); travelled = true; }
    c = await clockProcessed(); const ixs = await prep(c);
    const tx = new Transaction().add(...ixs); tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("processed")).blockhash;
    tx.sign(funder);
    try { sig = await conn.sendRawTransaction(tx.serialize(), { preflightCommitment: "processed" }); }
    catch (e: any) { const logs: string[] = e?.logs ?? []; err = `${`${e?.message ?? e}`.slice(0, 160)} ${logs.filter((l) => /error|failed/i.test(l)).slice(-2).join(" | ")}`.slice(0, 500); }
  } finally { await rpc("surfnet_resumeClock", []); }
  if (sig) { const r = await conn.confirmTransaction(sig, "confirmed"); if (r.value.err) err = `landed with error ${JSON.stringify(r.value.err)}`; }
  return { e: err, c };
}
/** fr5: a source print (price, conf in bps) published `ageS` seconds before the frozen clock `c` */
async function sourceAt(src: PublicKey, c: { slot: bigint; ts: bigint }, priceE6: bigint, confBps: bigint, ageS: bigint) {
  await localSetFeed(conn, src, mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * confBps) / 10_000n, publishTime: c.ts - ageS, postedSlot: c.slot > 10n ? c.slot - 10n : 0n }));
}
async function waitUntilSlot(target: bigint) { while ((await slotNow()) < target) await sleep(150); }

const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
/** fr5: once a row has time-travelled, clusterClock's cached host-time offset (20 s) is stale: read the Clock sysvar instead */
let travelled = false;
const srcClock = async () => { if (!travelled) return clusterClock(conn); const c = await clockProcessed(); return { slot: c.slot, unixTs: c.ts }; };
async function writeSource(src: PublicKey, priceE6: bigint, confBps = 4n) {
  const { slot, unixTs } = await srcClock();
  await localSetFeed(conn, src, mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * confBps) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}
/** r10: a source print with a RAW i64 price and u64 conf (expo -8), `ageSecs` old: prices Toly's parser refuses (raw <= 0) included */
async function rawSource(src: PublicKey, rawPrice: bigint, rawConf: bigint, ageSecs = 0n) {
  const { slot, unixTs } = await srcClock();
  const d = mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6: 1_000_000n, confE6: 0n, publishTime: unixTs - ageSecs, postedSlot: slot - 1n });
  d.writeBigInt64LE(rawPrice, 73); d.writeBigUInt64LE(rawConf, 81); d.writeBigInt64LE(rawPrice, 109); d.writeBigUInt64LE(rawConf, 117);
  await localSetFeed(conn, src, d);
}
/** r10: overwrite one byte of a program-owned account (surfnet_setAccount, same owner and lamports): simulated cfg states */
async function setByte(key: PublicKey, off: number, val: number) {
  const i = (await conn.getAccountInfo(key, "confirmed"))!; const d = Buffer.from(i.data); d[off] = val;
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports: i.lamports, data: d.toString("hex"), owner: i.owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
const PREM_ZERO = 1n << 62n;
const packFund = (dead: bigint, base: bigint, cap: bigint, decay = 0n) => base | (dead << 16n) | (cap << 32n) | (decay << 48n);
const premOf = (b: Buffer) => b.readBigUInt64LE(352); // Market.premiumEwma @352 (Layout.lean:168)
/** independent TS re-implementation of the spec formula (specs/feed-relay.md): [sign, fundK, rate] */
function expectFund(a: { oldP: bigint; prem: bigint; fundingCfg: bigint; mult: bigint; dt: bigint; maxMove: bigint; diff: bigint; empty: boolean; carry?: bigint }): [number, bigint, bigint] {
  const stored = a.prem === 0n ? PREM_ZERO : a.prem, dead = (a.fundingCfg >> 16n) & 0xffffn, base = a.fundingCfg & 0xffffn, cap = ((a.fundingCfg >> 32n) & 0xffffn) * 100n;
  const pos = stored >= PREM_ZERO, abs = pos ? stored - PREM_ZERO : PREM_ZERO - stored;
  const mag = ((abs > dead ? abs - dead : 0n) * a.mult) / 10_000n;
  let sign = 0, rate: bigint;
  if (pos) rate = mag + base; else if (base >= mag) rate = base - mag; else { rate = mag - base; sign = 1; }
  if (rate > cap) rate = cap;
  const eff = a.dt === 1n && a.maxMove > 1n ? a.maxMove >> 1n : a.maxMove, maxAllowed = (a.oldP * eff) / 10_000n;
  const rem = (maxAllowed > a.diff ? maxAllowed - a.diff : 0n) * 10_000n, dtCap = a.dt < 720_000n ? a.dt : 720_000n;
  const byCfg = dtCap === 0n || rem === 0n ? 0n : (a.oldP * (cap * dtCap)) / 7_200_000n;
  const fundCap = byCfg < rem ? byCfg : rem;
  const raw = a.empty || a.fundingCfg === 0n || rate === 0n || dtCap === 0n ? 0n : ((a.carry ?? 0n) + a.oldP * rate * dtCap) / 7_200_000n;   // carry: same direction only (R2 checks it)
  const f = raw < fundCap ? raw : fundCap;
  return [f === 0n ? 0 : sign, f, rate];
}
/** Core's net funding in K units (the CLI's oracleFundingNetE6 returns null unless it is a whole price unit); null = a side was ADL-reduced */
const netK = (k: ReturnType<typeof parseMarket>, initPrice: bigint) => k.adlLong !== ADL_ONE || k.adlShort !== ADL_ONE || k.kLong - K_ZERO !== K_ZERO - k.kShort ? null : k.kLong - K_ZERO - (k.markPrice - initPrice) * 10_000n;
const eqOfP = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return f.capital + f.totalLockedMm + f.legs.reduce((a, l) => a + l.posPnl, 0n); };

const RELAY_OFF_MIN_FUND_DT = 312; // FeedRelay CfgOff.minFundDt (Companions/FeedRelay.lean:101)
const RELAY_OFF_SOURCE_TYPE = 5; // FeedRelay CfgOff.sourceType (u8)
async function setRawAccount(key: PublicKey, owner: PublicKey, data: Buffer, lamports: number) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
async function main() {
  console.log(`launcher-relay e2e: RPC ${RPC} core ${P.toBase58()} launcher ${LP.toBase58()} relay ${RP.toBase58()}`);
  {
    const prog = await acct(P); const pd = new PublicKey(prog.subarray(4, 36)); const pdd = await acct(pd);
    const want = (process.env.UB_PINS ? JSON.parse(fs.readFileSync(process.env.UB_PINS, "utf8")).code.percolator : LEAN_CODE.percolator) as { len: number; sha256: string }; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core programdata sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (the run's hash-gated pins file, Core ${process.env.CORE_LABEL ?? "d8dee78"})`);
  }
  await conservation("C1.conservation-start");

  const protocolOwner = Keypair.generate(), creator = Keypair.generate(), stranger = Keypair.generate();
  await sendAndConfirmTransaction(conn, new Transaction().add(
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: protocolOwner.publicKey, lamports: 50_000_000 }),
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: stranger.publicKey, lamports: 50_000_000 })), [funder], { commitment: "confirmed" });
  const MIN_FEE = 5n;
  // v7: each cfg has its own FeedRegistry; the relay source is the push-oracle PDA [shard 0, BTC feed id] of a stand-in push program
  const LV = Number(process.env.LAUNCHER_V ?? "10");
  const V7 = process.env.LAUNCHER_V !== "6", MOCK_PUSH = Keypair.generate().publicKey;
  const [SRC, SRC_BUMP] = derivePushFeed(MOCK_PUSH, 0, FEED_ID);
  const REGS = new Map<string, PublicKey>();
  const mkInit = async (o: { feedRelay?: PublicKey; feedOwners: PublicKey[] }) => {
    const cfg = await newProgAcct(LP, V7 ? LAUNCHER_CFG_SIZE_V7 : LAUNCHER_CFG_SIZE_V6), reg = await newProgAcct(LP, FEED_REGISTRY_SIZE);
    await send([cfg.ix, ...(V7 ? [reg.ix] : []), initLauncher(LP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
      protocolBps: 2000n, bufferBps: 1200n, lpBps: 0n, minTradeFeeBps: MIN_FEE, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY, feedOwners: o.feedOwners, feedRelay: o.feedRelay, authority: funder.publicKey,
      ...(V7 ? { registry: reg.kp.publicKey, pythPushProg: MOCK_PUSH } : {}) })], V7 ? [cfg.kp, reg.kp] : [cfg.kp]);
    REGS.set(cfg.kp.publicKey.toBase58(), reg.kp.publicKey);
    return cfg.kp.publicKey;
  };
  const LCFG = await mkInit({ feedRelay: RP, feedOwners: [MOCK_PYTH] });
  const c0 = parseLauncherCfg(await acct(LCFG));
  check("L0.init-v4-relay-pinned", c0.feedRelay.equals(RP) && c0.oracleAdapter.equals(OA) && c0.feedOwners[0].equals(MOCK_PYTH), `launcher cfg ${LCFG.toBase58().slice(0, 8)}…: feedRelayProg ${c0.feedRelay.toBase58().slice(0, 8)}… pinned, OracleAdapter ${c0.oracleAdapter.toBase58().slice(0, 8)}… still pinned, source-owner allowlist = [mock Pyth owner]`);
  const LCFG_NORELAY = await mkInit({ feedOwners: [MOCK_PYTH] }); // 184-byte v3 init data: relay class off (default-compatible)
  check("L0.relay-off-by-default", parseLauncherCfg(await acct(LCFG_NORELAY)).feedRelay.equals(PublicKey.default), "InitLauncher with a zero FeedRelay slot leaves feedRelayProg = 0 (relay class off)");
  const LCFG_BADOWN = await mkInit({ feedRelay: RP, feedOwners: [stranger.publicKey] });

  // ---------------- a launched market bound to the relay
  const FC = packFund(100n, 0n, 100n); // deadband 1 bps, base 0, cap 1%/8h
  const MP: LaunchParams = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 600n, minMm: 1000n, fundingCfg: FC };
  const SRC_AGE = 60n;
  const src = { publicKey: SRC }; await writeSource(SRC, 100_000_000n);
  // FeedRelay fix3 (v2 cfg): the relay's own root registers the same push-oracle PDA (entry 0) under the same push program
  await send([initRoot(RP, { authority: funder.publicKey, registrar: protocolOwner.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
  await send([registerSource(RP, { registrar: protocolOwner.publicKey, source: SRC, sourceType: SOURCE_PYTH_V2, shard: 0, bump: SRC_BUMP })], [protocolOwner]);
  check("FR3.relay-root-registered", true, "relay root initialised by the relay upgrade authority; SRC registered as entry 0 (Pyth push PDA)");
  if (V7) await send([registerFeed(LP, { cfg: LCFG, registry: REGS.get(LCFG.toBase58())!, protocolOwner: protocolOwner.publicKey, feed: SRC, feedType: 1, shard: 0, bump: SRC_BUMP })], [protocolOwner]);
  // v6 (FeedRelay r1 #3): the relay's birth terms must be canonical for Activate; the happy path uses them (minFundDt 1 = CANON_MIN_FUND_DT)
  type RelayTerms = { maxSourceAge: bigint; maxConfBps: bigint; ewmaAlphaBps: bigint; ewmaMaxDevBps: bigint; multBps: bigint; minFundDt: bigint };
  const CANON_RELAY: RelayTerms = { maxSourceAge: SRC_AGE, maxConfBps: 50n, ewmaAlphaBps: 0n, ewmaMaxDevBps: 500n, multBps: 10_000n, minFundDt: 1n };
  const REC_SIZE = c0.version >= 6 ? MARKET_RECORD_SIZE : 264; // the RED run on the v5 ELF uses 264-byte records
  const mkRelayMarket = async (o: { lcfg?: PublicKey; guardian?: PublicKey; relayFor?: "self" | "none"; terms?: Partial<RelayTerms>; source?: PublicKey; mp?: LaunchParams } = {}) => {
    const rec = await newProgAcct(LP, REC_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), relay = await newProgAcct(RP, RELAY_CFG_SIZE);
    const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [relayPda, relayBump] = deriveRelayPda(RP, relay.kp.publicKey);
    const launch = launchMarket(LP, { cfg: o.lcfg ?? LCFG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth: relayPda, splitPda: split, bump, bufBump, params: { ...(o.mp ?? MP), bufferAuth: bufPool },
      oracleCfg: relay.kp.publicKey, oracleBump: relayBump, oracleClass: 1 }); // launcher v5: the relay cfg is pinned at birth
    const init = initRelay(RP, { cfg: relay.kp.publicKey, percolator: P, source: o.source ?? src.publicKey, guardian: o.guardian ?? protocolOwner.publicKey, feedOrMarket: mkt.kp.publicKey,
      params: { sourceType: SOURCE_PYTH_V2, mode: 1, feedId: FEED_ID, pdaBump: relayBump, rootIdx: 0, ...CANON_RELAY, ...(o.terms ?? {}) } });
    const pool = insInitPool(IM, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 });
    return { rec, mkt, relay, split, bufPool, relayPda, relayBump, launchIxs: [rec.ix, mkt.ix, relay.ix, launch], launchSigners: [rec.kp, mkt.kp, relay.kp, creator], init, pool,
      REC: rec.kp.publicKey, MKT: mkt.kp.publicKey, RELAY: relay.kp.publicKey };
  };
  const actIx = (m: { REC: PublicKey; MKT: PublicKey; bufPool: PublicKey }, relayCfg: PublicKey, lcfg = LCFG, source: PublicKey = SRC) => activate(LP, { cfg: lcfg, record: m.REC, market: m.MKT, adapterCfg: relayCfg, bufPool: m.bufPool,
    ...(V7 ? { registry: REGS.get(lcfg.toBase58())!, legs: [{ feed: source, idx: 0 }] } : {}) });

  const M = await mkRelayMarket();
  await send(M.launchIxs, M.launchSigners);
  const m0 = parseMarket(await acct(M.MKT));
  check("L1.launch-bound-to-relay-pda", m0.oracleAuth.equals(M.relayPda) && m0.rewardRecipient.equals(M.split) && m0.fundingCfg === FC && m0.maxFrontBps === 0n && m0.statusName === "Active" && m0.tradeFeeBps === MP.tradeFeeBps,
    `market ${M.MKT.toBase58().slice(0, 8)}… id ${m0.marketId}: oracleAuth = PDA["frly", relayCfg] ${M.relayPda.toBase58().slice(0, 8)}…, rewardRecipient = launcher split PDA, fundingCfg cap ${m0.maxFund8hBps} bps/8h, tradeFeeBps ${m0.tradeFeeBps}`);
  // Activate refuses until the relay is initialised and the buffer pool exists (RED rows)
  await expectFail("A0.relay-not-initialised", [actIx(M, M.RELAY)], [], LERR.badRelay, "Activate with a relay cfg that has no magic yet (owner = FeedRelay program, size ok)");
  await send([M.init, M.pool], [M.relay.kp]);
  const rc0 = parseRelayCfg(await acct(M.RELAY));
  check("A0.relay-init-mode1", rc0.mode === 1 && rc0.market.equals(M.MKT) && rc0.marketId === m0.marketId && rc0.guardian.equals(protocolOwner.publicKey) && rc0.percolator.equals(P), `FeedRelay cfg ${M.RELAY.toBase58().slice(0, 8)}… mode 1, bound to the launched market and Core, guardian = launcher protocolOwner`);
  { // wrong guardian: a relay guarded by the creator's chosen key is not the protocol's halt lever
    const G = await mkRelayMarket({ guardian: stranger.publicKey }); await send(G.launchIxs, G.launchSigners); await send([G.init, G.pool], [G.relay.kp]);
    await expectFail("A1.guardian-is-not-protocol", [actIx(G, G.RELAY)], [], LERR.badRelay, "relay guardian is a stranger, not the launcher's protocolOwner");
    // relay of market M passed for market G
    await expectFail("A1.relay-bound-to-other-market", [actIx(G, M.RELAY)], [], LERR.badRelay, "Activate market G with the relay cfg bound to market M");
  }
  { // source owner not allowlisted by this launcher
    const B = await mkRelayMarket({ lcfg: LCFG_BADOWN }); await send(B.launchIxs, B.launchSigners); await send([B.init, B.pool], [B.relay.kp]);
    await expectFail("A2.source-owner-not-allowed", [actIx(B, B.RELAY, LCFG_BADOWN)], [], LERR.feedNotAllowed, "relay source owner (mock Pyth) not on this launcher's allowlist");
  }
  // ---------------- RB: FeedRelay r1 #3: a relay whose birth terms are outside the canonical ranges never makes a verified market
  for (const [id, terms, why] of [
    ["RB1.min-fund-dt-0", { minFundDt: 0n }, "minFundDt 0 < 1"],
    ["RB2.min-fund-dt-not-below-staleness", { minFundDt: 600n }, `minFundDt 600 >= market maxStaleness ${MP.maxStaleness} (a flat source lets anyone force WINDDOWN via Op 14)`],
    ["RB3.mult-100x", { multBps: 1_000_000n }, "multBps 1,000,000 (100x) > 20,000"],
    ["RB4.source-age-9000s", { maxSourceAge: 9000n }, "maxSourceAge 9000 s > 60 s"],
    ["RB5.conf-5000bps", { maxConfBps: 5000n }, "maxConfBps 5000 > 200"],
    ["RB6.ewma-alpha-1bps", { ewmaAlphaBps: 1n }, "EWMA alpha 1 bps < 5000 (v9; 100 before)"],
    ["RB8.ewma-v8-floors", { ewmaAlphaBps: 100n, ewmaMaxDevBps: 10n }, "EWMA alpha 100 / maxDev 10 (v8 floors: 10 ppm per crank; v9 needs alpha >= 5000 and alpha * maxDev >= maxMoveBps * 1e4, council r5 #3)"],
    // launcher v10 (council r6 #2, relay sibling): two-sided terms (a creator's tighter bound refuses later cranks, freezing the mark)
    ["RB9.conf-3bps", { maxConfBps: 3n }, "maxConfBps 3 < CANON_MIN_CONF_BPS 50 (r6 #2: Activate on a tight print, then every wider print refused)"],
    ["RB10.source-age-5s", { maxSourceAge: 5n }, "maxSourceAge 5 s != the canonical 60 s (r6 #2 sibling)"],
    ["RB7.min-fund-dt-above-half-staleness", { minFundDt: 400n }, `minFundDt 400 > market maxStaleness ${MP.maxStaleness} / 2 (r3 #9: FeedRelay's own bound; v6 only required < maxStaleness)`],
  ] as [string, Partial<RelayTerms>, string][]) {
    // RB2: the r1-fixed FeedRelay (8eb83fd0) already refuses minFundDt > maxStaleness/2 at InitRelay (963), so that cfg is
    // written in place (surfnet_setAccount, owner = FeedRelay) as an older relay build would have left it: the launcher bound
    // holds for any relay cfg it is shown.
    // FeedRelay fix2 (e7b17f4c) also refuses minFundDt 0 at InitRelay (minFundDtOk), so RB1 is written in place too (STEER-from-feedrelay-fix2).
    const raw = id.startsWith("RB1.") || id.startsWith("RB2.") || id.startsWith("RB7.");
    const X = await mkRelayMarket({ terms: raw ? {} : terms }); await send(X.launchIxs, X.launchSigners); await send([X.init, X.pool], [X.relay.kp]);
    if (raw) { const ai = await conn.getAccountInfo(X.RELAY, "confirmed"); const d = Buffer.from(ai!.data); d.writeBigUInt64LE(terms.minFundDt!, RELAY_OFF_MIN_FUND_DT);
      await setRawAccount(X.RELAY, RP, d, ai!.lamports); }
    // launcher v10 rows: a FRESH, TIGHT print (2 bps conf, published now) that the creator's own terms accept, so the row tests the
    // launcher's term check and not the print (v9 lands these)
    if (id.startsWith("RB9.") || id.startsWith("RB10.")) await writeSource(src.publicKey, 100_000_000n, 2n);
    await expectFail(id, [actIx(X, X.RELAY)], [], LERR.oracleTerms, `relay ${why}${raw ? " (cfg written in place)" : ""}`);
    if (id.startsWith("RB9.") || id.startsWith("RB10.")) await writeSource(src.publicKey, 100_000_000n);
  }
  { // RS1 (council r5 LOW: Launcher.lean relay non-Pyth refusal had no row): a relay cfg whose source type is Switchboard (cfg written in
    // place: the launcher must refuse it whatever relay build wrote it) is refused notPinnable before the registry check
    const X = await mkRelayMarket(); await send(X.launchIxs, X.launchSigners); await send([X.init, X.pool], [X.relay.kp]);
    const ai = await conn.getAccountInfo(X.RELAY, "confirmed"); const d = Buffer.from(ai!.data); d[RELAY_OFF_SOURCE_TYPE] = 3;
    await setRawAccount(X.RELAY, RP, d, ai!.lamports);
    await expectFail("RS1.relay-switchboard-source", [actIx(X, X.RELAY)], [], LERR.notPinnable, "relay cfg source type 3 (Switchboard), otherwise the canonical relay (cfg written in place)");
  }
  { // default-compatible: a launcher without feedRelayProg treats the relay cfg as a wrong OracleAdapter
    const N = await mkRelayMarket({ lcfg: LCFG_NORELAY });
    await expectFail("A3.relay-class-off-by-default", N.launchIxs, N.launchSigners, LERR.badAdapter, "launcher with feedRelayProg = 0: a FeedRelay-class launch is refused at birth (v5 oracle pin, 913)");
  }
  { // v7 (r3 #1): a relay whose source is a Pyth-owned account the creator posted (not a registered feed account) is not verified
    const K = Keypair.generate().publicKey; await writeSource(K, 100_000_000n);
    const U = await mkRelayMarket({ source: K }); await send(U.launchIxs, U.launchSigners);
    // FeedRelay fix3: the relay itself now refuses an unregistered source at InitRelay (976), so the cfg never reaches Activate
    await expectFail("A5.source-not-registered-relay-refuses", [U.init], [U.relay.kp], RERR.notRegistered, "relay source = a keypair PriceUpdateV2 (mock Pyth owner, BTC feed id) that is not in the relay root");
  }
  if (V7) { // A6 (launcher v7/v8 own registry, NoRelayRegistry): the relay accepts SRC (relay root entry 0) but this launcher cfg's registry is empty
    const LCFG_EMPTY = await mkInit({ feedRelay: RP, feedOwners: [MOCK_PYTH] });
    const W = await mkRelayMarket({ lcfg: LCFG_EMPTY }); await send(W.launchIxs, W.launchSigners); await writeSource(SRC, 100_000_000n); await send([W.init, W.pool], [W.relay.kp]);
    await expectFail("A6.source-not-in-launcher-registry", [crank(RP, { cfg: W.RELAY, market: W.MKT, source: SRC, relayPda: W.relayPda, percolator: P }), actIx(W, W.RELAY, LCFG_EMPTY)], [],
      LERR.feedNotRegistered, "relay source registered in the relay root (InitRelay + crank land) but not in this launcher cfg's own registry (empty): relay crank + Activate");
  }
  // A4c (fr6, lane fix12 r12c): the honest relay-class Activate is a named row (Launcher.lean THEOREM 40f; an identity
  // mutant is refused HERE, 903, before RI0; the rest of the suite needs this verified market, so a refusal ends the run after the row)
  { const eA0 = await trySend([actIx(M, M.RELAY)], []); const m0 = eA0 ? /0x([0-9a-f]+)/i.exec(eA0) : null;
    check("A4c.relay-activate-lands", eA0 === null, `honest relay-class [Activate] on the suite market M: ${eA0 === null ? "landed" : "refused " + (m0 ? parseInt(m0[1], 16) : eA0.slice(0, 80))}`);
    if (eA0 !== null) throw new Error("A4c: the honest relay Activate was refused; every later row needs the verified relay market"); }
  const rA = parseMarketRecord(await acct(M.REC));
  check("A4.activated-relay-class", rA.verified === 2 && rA.adapterCfg.equals(M.RELAY), `record verified ${rA.verified} (2 = FeedRelay class; OracleAdapter class stays 1), oracle cfg ${rA.adapterCfg.toBase58().slice(0, 8)}…`);
  await expectFail("A4.activate-twice", [actIx(M, M.RELAY)], [], LERR.alreadyActive, "second Activate");

  // ---------------- trade through the launched market, build a premium, crank through the relay
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const alice = Keypair.generate(), bob = Keypair.generate();
  const aT = await tokFor(alice.publicKey), bT = await tokFor(bob.publicKey);
  for (const t of [aT, bT]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const pA = await newProgAcct(P, PORTFOLIO_SIZE), pB = await newProgAcct(P, PORTFOLIO_SIZE);
  await send([pA.ix, initPortfolio(P, { dex: DEX, portfolio: pA.kp.publicKey, owner: alice.publicKey }), pB.ix, initPortfolio(P, { dex: DEX, portfolio: pB.kp.publicKey, owner: bob.publicKey })], [pA.kp, alice, pB.kp, bob]);
  const V = { dex: DEX, mint: MINT, vault: VAULT };
  await send([depositCollateral(P, V, { portfolio: pA.kp.publicKey, depositor: alice.publicKey, sourceToken: aT, amount: 500_000_000n }), depositCollateral(P, V, { portfolio: pB.kp.publicKey, depositor: bob.publicKey, sourceToken: bT, amount: 500_000_000n })], [alice, bob]);
  const crankIx = () => crank(RP, { cfg: M.RELAY, market: M.MKT, source: src.publicKey, relayPda: M.relayPda, percolator: P });
  const tradeIx = (qty: bigint, execPrice?: bigint) => trade(P, { dex: DEX, market: M.MKT, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty, execPrice });
  await writeSource(src.publicKey, 100_000_000n);
  await send([crankIx()], []); // empty market: relay price update with (fundSign, fundK) = (0, 0)
  const z = parseRelayCfg(await acct(M.RELAY));
  check("R0.empty-market-crank", z.crankCount === 1n && z.cumFundK === 0n, `first Crank on the empty launched market landed, fundK 0`);
  const Q = 10_000_000n, execP = 100_040_000n; // exec 4 bps above the mark -> positive premium
  for (let i = 0; i < 4; i++) {
    const ixs = [crankIx(), tradeIx(Q / 4n, execP)];
    // fr4 (FeedRelay r6 G9): a price-unchanged crank that pays 0 while funding is owed is refused (971); then the fill goes alone
    try { await send(ixs, [alice, bob]); } catch { await sleep(600); await send([tradeIx(Q / 4n, execP)], [alice, bob]); }
  }
  const pre = await acct(M.MKT), pm = parseMarket(pre);
  check("R1.premium-built", pm.oiLong === Q && premOf(pre) > PREM_ZERO, `4 fills at exec ${execP} vs mark ${pm.markPrice}: Core premiumEwma +${premOf(pre) - PREM_ZERO} E6 (positive: mark above index)`);
  const settled = async () => { await send([refreshLeg(P, { dex: DEX, market: M.MKT, portfolio: pA.kp.publicKey }), refreshLeg(P, { dex: DEX, market: M.MKT, portfolio: pB.kp.publicKey })], []); return { l: await eqOfP(pA.kp.publicKey), s: await eqOfP(pB.kp.publicKey) }; };
  await waitUntilSlot((await slotNow()) + 40n);
  const eq0 = await settled(), pre2 = await acct(M.MKT), pm2 = parseMarket(pre2), F0 = netK(pm2, MP.initPrice)!, cB = parseRelayCfg(await acct(M.RELAY));
  await send([crankIx()], []);
  const post = parseMarket(await acct(M.MKT)), cA = parseRelayCfg(await acct(M.RELAY)), F1 = netK(post, MP.initPrice)!, eq1 = await settled();
  const dt = post.lastOracleSlot - pm2.lastOracleSlot, sent = cA.cumFundK - cB.cumFundK;
  const [wantSign, wantF, rate] = expectFund({ oldP: pm2.markPrice, prem: premOf(pre2), fundingCfg: FC, mult: 10_000n, dt, maxMove: pm2.maxMoveBps, diff: post.markPrice - pm2.markPrice, empty: false, carry: cB.fundCarry });
  const tolyCap = oracleFundingCapE6({ ...pm2, markPrice: pm2.markPrice * 10_000n }, post.markPrice * 10_000n, post.lastOracleSlot); // Toly's CLI cap function, independent of ours; prices x 10,000 give the cap in K units
  check("R2.funding-size-exact", sent === wantF && sent > 0n && (cB.fundCarry === 0n || cB.carrySign === wantSign) && post.markPrice === pm2.markPrice, `dt ${dt} slots: relay sent fundK ${sent} == formula ${wantF} (rate ${rate} E6/8h from premium ${premOf(pre2) - PREM_ZERO}, mult 1x, carry in ${cB.fundCarry})`);
  check("R2.core-cap-respected", sent <= tolyCap, `fundK ${sent} <= Core fundCap ${tolyCap} (Toly's oracleFundingCapE6 at slot ${post.lastOracleSlot}); Core accepted the update`);
  const atoms = (Q * wantF) / 10_000_000_000n, near = (x: bigint, y: bigint) => x >= y - 2n && x <= y + 2n;
  check("R3.longs-pay-sign-and-money", wantSign === 0 && F1 - F0 === -wantF && near(eq1.l - eq0.l, -atoms) && near(eq1.s - eq0.s, atoms),
    `premium > 0 => longs pay: Core K-index net funding ${F0} -> ${F1} (Δ ${F1 - F0}); long equity ${eq1.l - eq0.l}, short equity ${eq1.s - eq0.s} (want ∓${atoms} = qty·fundK/(1e6·1e4))`);
  check("R3.conserved-between-sides", near((eq1.l - eq0.l) + (eq1.s - eq0.s), 0n), `long Δ + short Δ = ${(eq1.l - eq0.l) + (eq1.s - eq0.s)} atoms (dust ≤ 2)`);
  await conservation("R3.conservation");

  // ---------------- halt lever: guardian = launcher's protocolOwner
  await expectFail("H0.creator-cannot-halt", [setHalt(RP, { cfg: M.RELAY, guardian: creator.publicKey, halt: true })], [creator], RERR.notGuardian, "the market creator tries to halt its own market");
  await send([setHalt(RP, { cfg: M.RELAY, guardian: protocolOwner.publicKey, halt: true })], [protocolOwner]);
  const lastBefore = parseMarket(await acct(M.MKT)).lastOracleSlot;
  await expectFail("H1.crank-refused-while-halted", [crankIx()], [], RERR.halted, "launched market halted by the protocol key: Crank refused, Core's mark ages");
  check("H1.core-untouched", parseMarket(await acct(M.MKT)).lastOracleSlot === lastBefore, `lastOracleSlot unchanged ${lastBefore}`);
  // RH (launcher v10, council r6 LOW #5 + root): a halted relay stops the mark; once it is older than the relay-class limit
  // (maxStaleness - maxStaleness/16; adapter class 150) anyone clears `verified` with UnverifyMark (Op 9); v9 kept the label (Op 9 read only resolution and status)
  const umIx = () => new TransactionInstruction({ programId: LP, keys: [{ pubkey: LCFG, isSigner: false, isWritable: false }, { pubkey: M.REC, isSigner: false, isWritable: true },
    { pubkey: M.MKT, isSigner: false, isWritable: false }], data: Buffer.from([9]) });
  if (V7) {
    const vH = parseMarketRecord(await acct(M.REC)).verified;
    const e0 = await trySend([umIx()], []);
    const code = (e: string | null) => e === null ? "ok" : `refused ${/0x([0-9a-f]+)/i.exec(e)?.[1] ? parseInt(/0x([0-9a-f]+)/i.exec(e)![1], 16) : e.slice(0, 60)}`;
    const codeOf0 = code;
    const waitPast = async (s: bigint) => { for (let i = 0; i < 5000 && (await clusterClock(conn)).slot <= s; i++) await new Promise((r) => setTimeout(r, 400)); };
    // the relay-class limit (Launcher.lean markAgeLimitU, THEOREM 26): maxStaleness - maxStaleness/16, above FeedRelay's own hold
    // window maxStaleness - maxStaleness/8 (an honest relay may refuse cranks that long), below Core's Op 14 wind-down
    const lim = markAgeLimit(1, MP.maxStaleness);
    if (LV >= 10) { // RH0 (v10 guard): past 150 slots but inside the relay limit, the label stays (a flat 150 would strip honest relay holds)
      await waitPast(lastBefore + 200n);
      const em = await trySend([umIx()], []); const vM = parseMarketRecord(await acct(M.REC)).verified;
      const md = await acct(M.MKT), cs = (await clusterClock(conn)).slot;
      const why = markLive(md[4], md.readBigUInt64LE(80), md.readBigUInt64LE(160), cs, md.readBigUInt64LE(88), 1, md.readBigUInt64LE(112));
      check("RH0.relay-hold-past-150-keeps-label", em !== null && code(em) === "refused 1097" && vM === 2 && why === null,
        `relay mark not updated for ${cs - lastBefore} slots (> 150, <= relay limit ${lim}): UnverifyMark ${code(em)} (want 1097 stillValid), verified ${vM} (want 2), client markLive ${why ?? "live"} (want live)`);
    }
    await waitPast(lastBefore + lim + 2n);
    // fr5 (r11, PROD-011): past the r10 limit (ms - ms/16 = 563) the 3-account Op 9 now KEEPS the label: its state rule waits the relay's
    // past the Op 9 limit (Launcher.lean `unverifyAgeLimitU`); the halt itself is unreadable, so the extended form strips at once (RH1)
    const u = unverifyAgeLimit(1, MP.maxStaleness), a1 = (await clusterClock(conn)).slot - lastBefore;
    const e1 = await trySend([umIx()], []); const vA = parseMarketRecord(await acct(M.REC)).verified;
    check("RH1n.halted-relay-past-r10-limit-short-op9-kept", vH === 2 && e0 !== null && a1 > lim && a1 <= u && codeOf0(e1) === "refused 1097" && vA === 2,
      `verified relay market (${vH}) halted at slot ${lastBefore}: UnverifyMark at once ${code(e0)} (want refused); after ${a1} slots (> r10 limit ${lim}, <= Op 9 limit ${u} = holdDt ${relayHoldDt(MP.maxStaleness)} + 316): 3-account ${code(e1)} -> verified ${vA} (want 1097, 2)`);
    const e1x = await trySend([unverifyMarkDeviation(LP, { cfg: LCFG, record: M.REC, market: M.MKT, oracleCfg: M.RELAY, feeds: [SRC] })], []); const vAx = parseMarketRecord(await acct(M.REC)).verified;
    // (on a build that already stripped at RH1n the extended form has nothing left to strip: the row then asserts only that no label remains)
    check("RH1.unverify-halted-relay-extended", vA === 2 ? e1x === null && vAx === 0 : vAx === 0, `the same halted relay (verified ${vA}): stranger Op 9 extended ${code(e1x)} -> verified ${vAx} (want ok, 0: a halted relay is unreadable, any mark age)`);
  }
  await send([setHalt(RP, { cfg: M.RELAY, guardian: protocolOwner.publicKey, halt: false })], [protocolOwner]);
  await writeSource(src.publicKey, 100_000_000n); // a fresh print: the RH wait (past the relay limit) outlasts the 60 s source age
  await send([crankIx()], []);
  check("H2.unhalt-resumes", parseMarket(await acct(M.MKT)).lastOracleSlot > lastBefore, "after unhalt Crank lands again");
  if (V7 && parseMarketRecord(await acct(M.REC)).verified === 0) { // re-Activate after the unhalt crank (same flow as any re-activation)
    const e = await trySend([actIx(M, M.RELAY)], []); const v = parseMarketRecord(await acct(M.REC)).verified;
    check("RH2.reactivate-after-unhalt", e === null && v === 2, `unhalted, cranked: Activate ${e ?? "ok"} -> verified ${v}`); }
  // ---------------- MR (launcher v8, council r4 #1 on the relay class): launched at 3x the registered source with OI opened before the first
  // relay crank, the market is never verified (launcher v7 lands Activate: verified 2 with the mark at 3x the source)
  { const X = await mkRelayMarket({ mp: { ...MP, initPrice: 300_000_000n } }); await send(X.launchIxs, X.launchSigners);
    // fresh portfolios (Core refuses a trade while another leg of the portfolio is stale, 122)
    const qA = await newProgAcct(P, PORTFOLIO_SIZE), qB = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([qA.ix, initPortfolio(P, { dex: DEX, portfolio: qA.kp.publicKey, owner: alice.publicKey }), qB.ix, initPortfolio(P, { dex: DEX, portfolio: qB.kp.publicKey, owner: bob.publicKey }),
      depositCollateral(P, V, { portfolio: qA.kp.publicKey, depositor: alice.publicKey, sourceToken: aT, amount: 200_000_000n }), depositCollateral(P, V, { portfolio: qB.kp.publicKey, depositor: bob.publicKey, sourceToken: bT, amount: 200_000_000n })], [qA.kp, alice, qB.kp, bob]);
    const te = await trySend([trade(P, { dex: DEX, market: X.MKT, longPortfolio: qA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: qB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: 3_000_000n })], [alice, bob]);
    check("MR1.oi-before-first-crank", te === null && parseMarket(await acct(X.MKT)).oiLong > 0n, te ? `trade refused: ${te}` : `the creator's wallets opened OI ${parseMarket(await acct(X.MKT)).oiLong} at 3x the source before any relay crank`);
    await writeSource(src.publicKey, 100_000_000n); await send([X.init, X.pool], [X.relay.kp]);
    await expectFail("MR1.relay-mark-off-source", [actIx(X, X.RELAY)], [], LERR.markOffFeed, `relay-class market at initPrice 3x the registered source (100), OI ${parseMarket(await acct(X.MKT)).oiLong} opened before the first crank (${te ?? "ok"})`);
    const Y = await mkRelayMarket({ mp: { ...MP, initPrice: 300_000_000n } }); await send(Y.launchIxs, Y.launchSigners); await writeSource(src.publicKey, 100_000_000n); await send([Y.init, Y.pool], [Y.relay.kp]);
    const e = await trySend([crank(RP, { cfg: Y.RELAY, market: Y.MKT, source: src.publicKey, relayPda: Y.relayPda, percolator: P }), actIx(Y, Y.RELAY)], []);
    const r = parseMarketRecord(await acct(Y.REC)), m = parseMarket(await acct(Y.MKT));
    check("MR0.relay-crank-then-activate-ok", e === null && r.verified === 2 && m.markPrice === 100_000_000n, e ? `refused: ${e}` : `empty relay market at 3x: relay crank (fast-snap to the source) + Activate in one tx: verified ${r.verified}, mark ${m.markPrice}`);
    // MR2 (launcher v9, council r5 #1 on the relay class): source and mark at 300 E6 with maxMoveBps 50: Core's halved step 300*25/1e4 = 0
    if (process.env.LAUNCHER_V !== "6" && process.env.LAUNCHER_V !== "7") {
      const Z = await mkRelayMarket({ mp: { ...MP, initPrice: 300n } }); await send(Z.launchIxs, Z.launchSigners); await writeSource(src.publicKey, 300n); await send([Z.init, Z.pool], [Z.relay.kp]);
      await expectFail("MR2.relay-no-clamp-resolution", [crank(RP, { cfg: Z.RELAY, market: Z.MKT, source: src.publicKey, relayPda: Z.relayPda, percolator: P }), actIx(Z, Z.RELAY)], [], LERR.markResolution,
        `relay market at 300 E6 (source 300), maxMoveBps 50: Core step ${(300n * 50n) / 10_000n}, halved ${(300n * 25n) / 10_000n}: relay crank + Activate`);
      await writeSource(src.publicKey, 100_000_000n); } }
  await conservation("Z.conservation-end");

  // ---------------- RD (launcher v10 r7, council lean-launcher-r7 #3): a frozen relay mark with a MOVING source, measured against the deviation rule
  // (Launcher.lean `markBandU`) and the relay-class age window (THEOREM 26).
  // v10 r9 (owner decision on council lean-launcher-r9 #4): a HALTED relay is genuinely unreadable (no crank lands, the mark is frozen): Op 9
  // extended strips at once, whatever the source (r8: RD0 kept the label with the source unchanged, refused 1097; RD2c kept it 150 bps off).
  const codeOf = (e: string | null) => e === null ? "ok" : `refused ${/0x([0-9a-f]+)/i.exec(e)?.[1] ? parseInt(/0x([0-9a-f]+)/i.exec(e)![1], 16) : e.slice(0, 60)}`;
  const pctOff = (mark: bigint, px: bigint) => ((mark > px ? mark - px : px - mark) * 10_000n) / px;
  /** a verified relay market at maxMoveBps `mv`, source 100 fresh: [Activate] lands, verified 2 */
  const relayVerified = async (mv: bigint) => { const D = await mkRelayMarket({ mp: { ...MP, maxMoveBps: mv } }); await send(D.launchIxs, D.launchSigners); await writeSource(SRC, 100_000_000n);
    await send([D.init, D.pool], [D.relay.kp]); const eA = await trySend([actIx(D, D.RELAY)], []); return { D, eA, vD: parseMarketRecord(await acct(D.REC)).verified }; };
  const umxOf = (D: { REC: PublicKey; MKT: PublicKey; RELAY: PublicKey }, feeds: PublicKey[] = [SRC]) => unverifyMarkDeviation(LP, { cfg: LCFG, record: D.REC, market: D.MKT, oracleCfg: D.RELAY, feeds });
  const vOf = async (D: { REC: PublicKey }) => parseMarketRecord(await acct(D.REC)).verified;
  const ageOf = async (D: { MKT: PublicKey }) => (await clusterClock(conn)).slot - parseMarket(await acct(D.MKT)).lastOracleSlot;
  const halt = (D: { RELAY: PublicKey }, h: boolean) => send([setHalt(RP, { cfg: D.RELAY, guardian: protocolOwner.publicKey, halt: h })], [protocolOwner]);
  if (V7 && LV >= 10) {
    { const { D, eA, vD } = await relayVerified(2n); await halt(D, true);
      const e0 = await trySend([umxOf(D)], []); const v0 = await vOf(D); const a0 = await ageOf(D);
      check("RD0.halted-relay-source-unchanged-unverified", eA === null && vD === 2 && a0 <= 150n && e0 === null && v0 === 0,
        `verified relay market at maxMoveBps 2 (${codeOf(eA)} -> ${vD}), halted, source unchanged (mark age ${a0}): stranger Op 9 extended ${codeOf(e0)} -> verified ${v0} (want ok, 0: a halted relay is unreadable)`);
      await halt(D, false); }
    // RD0b (council lean-launcher-r10 #1): the halt byte is read BEFORE the source, so a halted relay whose source holds a print Toly cannot
    // parse (raw price 0) is stripped (1aebb524: the source read reverted first, 304, and the halted relay kept the label)
    { const { D, eA, vD } = await relayVerified(2n); await halt(D, true); await rawSource(SRC, 0n, 0n);
      const e0 = await trySend([umxOf(D)], []); const v0 = await vOf(D); await writeSource(SRC, 100_000_000n);
      check("RD0b.halted-relay-unparseable-source-stripped", eA === null && vD === 2 && e0 === null && v0 === 0,
        `verified relay market (${codeOf(eA)} -> ${vD}), halted, source raw price 0 (Toly refuses it): stranger Op 9 extended ${codeOf(e0)} -> verified ${v0} (want ok, 0: halt read first)`);
      await halt(D, false); }
    // RD0c (fix10): r10's reader no longer reverts on a bad price, so only an identity / format check on the source can still revert. A halted
    // relay whose source is a partially verified update (verification level byte 40 = 0, Toly: badFeedFormat) is stripped: halt read first
    // (halt-last mutant UrHaltLast and 1aebb524: the source check reverts and the halted relay keeps the label). RD0c2 control: the same
    // source on a running relay is refused (identity checks still revert) and the label stays.
    { const { D, eA, vD } = await relayVerified(2n); await halt(D, true); await setByte(SRC, 40, 0);
      const e0 = await trySend([umxOf(D)], []); const v0 = await vOf(D);
      await halt(D, false); const e1 = await trySend([umxOf(D)], []); const v1 = await vOf(D); await writeSource(SRC, 100_000_000n);
      check("RD0c.halted-relay-partial-verified-source-stripped", eA === null && vD === 2 && e0 === null && v0 === 0,
        `verified relay market (${codeOf(eA)} -> ${vD}), halted, source verification level 0 (partial): stranger Op 9 extended ${codeOf(e0)} -> verified ${v0} (want ok, 0: halt read first)`);
      const { D: D2, eA: eA2, vD: vD2 } = await relayVerified(2n); await setByte(SRC, 40, 0);
      const e2 = await trySend([umxOf(D2)], []); const v2 = await vOf(D2); await writeSource(SRC, 100_000_000n);
      check("RD0c2.running-relay-partial-verified-source-refused", eA2 === null && vD2 === 2 && e2 !== null && v2 === 2,
        `verified relay market (${codeOf(eA2)} -> ${vD2}), running, source verification level 0: stranger Op 9 extended ${codeOf(e2)} -> verified ${v2} (want refused, 2: the source format check still reverts; after RD0c un-halt: ${codeOf(e1)} -> ${v1})`); }
    { const { D, eA, vD } = await relayVerified(2n); await halt(D, true);
      await writeSource(SRC, 110_000_000n);   // the source +10%; the relay is halted, so the mark stays at 100
      const mD = parseMarket(await acct(D.MKT)); const ageD = await ageOf(D);
      const e1 = await trySend([umxOf(D)], []); const v1 = await vOf(D);
      check("RD1.frozen-relay-mark-moving-source-unverified", eA === null && vD === 2 && mD.markPrice === 100_000_000n && ageD <= 150n && e1 === null && v1 === 0,
        `halted relay, mark ${mD.markPrice} (age ${ageD} <= 150, inside the relay window), source +10% (110000000): stranger Op 9 extended ${codeOf(e1)} -> verified ${v1} (want 0)`);
      await halt(D, false); await writeSource(SRC, 100_000_000n); }
  }
  // ---------------- RD2 / RT (launcher v10 r8, council lean-launcher-r8 veto + #1): the relay class keeps the label only while the mark is within
  // 2% of the relay's SOURCE. r7's trackingU allowed 150 * floor(mv/2) bps of the mark (3% at mv 5): a held / halted relay mark 2-3% behind kept it.
  const LV8 = process.env.LAUNCHER_R8 !== "0";   // LAUNCHER_R8=0: the r8-reviewed ELF (65c875a5) with the r8 client (rows expected RED)
  if (V7 && LV >= 10) {
    // RD2: halted relay at maxMoveBps 5 (r7 bound 3% of the mark), source +2.5% (outside the band); RU1 (r9): +1.5% (inside the band) strips
    // too, because the relay is halted (r8 row RD2c kept the label here)
    for (const [id, px] of [["RD2.halted-relay-mv5-source+2.5pct-unverified", 102_500_000n], ["RU1.halted-relay-mv5-source+1.5pct-in-band-unverified", 101_500_000n]] as const) {
      const { D, eA, vD } = await relayVerified(5n); await halt(D, true);
      await writeSource(SRC, px);
      const mD = parseMarket(await acct(D.MKT)); const ageD = await ageOf(D);
      const e1 = await trySend([umxOf(D)], []); const v1 = await vOf(D);
      const off = pctOff(mD.markPrice, px);
      check(id, eA === null && vD === 2 && ageD <= 150n && e1 === null && v1 === 0,
        `verified relay market mv 5 (${codeOf(eA)} -> ${vD}), halted; mark ${mD.markPrice} (age ${ageD}), source ${px} = ${off} bps off: stranger Op 9 extended ${codeOf(e1)} -> verified ${v1} (want ok, 0)`);
      await halt(D, false); await writeSource(SRC, 100_000_000n);
    }
    // ---------------- RU (v10 r9, owner decision on council lean-launcher-r9 #4): an UNHALTED relay whose Pyth source is genuinely unreadable
    // (older than 2 x maxSourceAge = 120 s, or a confidence wider than the relay's maxConfBps 50) loses the label (r8: refused, the byte stayed
    // until the relay age window ran out); a plain gap under 120 s keeps it (no flapping on 66 s Pyth gaps); identity is still pinned.
    const aged = async (ageSecs: bigint, confBps = 4n, key: PublicKey = SRC) => { const { slot, unixTs } = await clusterClock(conn);
      await localSetFeed(conn, key, mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6: 100_000_000n, confE6: (100_000_000n * confBps) / 10_000n, publishTime: unixTs - ageSecs, postedSlot: slot - 1n })); };
    // r10 (owner decision PROD-009): one wide print does not strip (RU4 kept, below); a wide print older than the grace does (RU7)
    // fr5 (r11): the grace on the source's publish time is maxSourceAge + 120 s = 180 s (one origin: the last readable moment, publish + 60 s)
    for (const [id, ageS, conf] of [["RU2n.relay-source-126s-inside-grace-kept", 126n, 4n], ["RU7n.relay-source-wide-121s-inside-grace-kept", 121n, 80n]] as const) {
      const { D, eA, vD } = await relayVerified(5n); await aged(ageS, conf);
      const a = await ageOf(D); const e = await trySend([umxOf(D)], []); const v = await vOf(D);
      check(id, eA === null && vD === 2 && codeOf(e) === "refused 1097" && v === 2,
        `verified relay market (${codeOf(eA)} -> ${vD}), not halted, mark age ${a}; source price unchanged, publishTime ${ageS} s old, conf ${conf} bps: stranger Op 9 extended ${codeOf(e)} -> verified ${v} (want 1097, 2: a readable source price existed ${ageS - 60n} s ago, inside 120 s)`);
      await writeSource(SRC, 100_000_000n);
    }
    for (const [id, ageS, conf] of [["RU2.relay-source-181s-beyond-grace-unverified", 181n, 4n], ["RU7.relay-source-wide-181s-beyond-grace-unverified", 181n, 80n]] as const) {
      const { D, eA, vD } = await relayVerified(5n); await aged(ageS, conf);
      const a = await ageOf(D); const e = await trySend([umxOf(D)], []); const v = await vOf(D);
      check(id, eA === null && vD === 2 && e === null && v === 0,
        `verified relay market (${codeOf(eA)} -> ${vD}), not halted, mark age ${a}; source price unchanged, publishTime ${ageS} s old, conf ${conf} bps (relay maxSourceAge 60, maxConfBps 50): stranger Op 9 extended ${codeOf(e)} -> verified ${v} (want ok, 0: unreadable)`);
      await writeSource(SRC, 100_000_000n);
    }
    { const { D, eA, vD } = await relayVerified(5n); await aged(0n, 80n); const e = await trySend([umxOf(D)], []); const v = await vOf(D);
      await rawSource(SRC, 0n, 0n); const e8 = await trySend([umxOf(D)], []); const v8 = await vOf(D); await writeSource(SRC, 100_000_000n);
      check("RU4.relay-source-one-wide-print-kept", eA === null && vD === 2 && codeOf(e) === "refused 1097" && v === 2,
        `verified relay market (${codeOf(eA)} -> ${vD}), not halted; ONE fresh source print with conf 80 bps (relay maxConfBps 50): stranger Op 9 extended ${codeOf(e)} -> verified ${v} (want 1097, 2: PROD-009)`);
      check("RU8.relay-source-raw-0-fresh-kept", eA === null && vD === 2 && codeOf(e8) === "refused 1097" && v8 === 2,
        `the same market, source raw price 0 fresh (Toly refuses it: a bad print, not a revert): stranger Op 9 extended ${codeOf(e8)} -> verified ${v8} (want 1097, 2)`); }
    // RV1 (relay lane fix6 hand-off, council lean-feedrelay-r6 #5): Activate refuses a relay cfg whose version is not RELAY_VERSION (3)
    { const D = await mkRelayMarket({ mp: { ...MP, maxMoveBps: 5n } }); await send(D.launchIxs, D.launchSigners); await writeSource(SRC, 100_000_000n);
      await send([D.init, D.pool], [D.relay.kp]); const v0 = (await acct(D.RELAY))[4]; await setByte(D.RELAY, 4, 2);
      const e2 = await trySend([actIx(D, D.RELAY)], []); const vb = await vOf(D); await setByte(D.RELAY, 4, v0); await writeSource(SRC, 100_000_000n);
      const e3 = await trySend([actIx(D, D.RELAY)], []); const vc = await vOf(D);
      check("RV1.activate-relay-cfg-version-2-refused", v0 === 3 && codeOf(e2) === `refused ${LERR.badRelay ?? 913}` && vb === 0,
        `relay cfg version byte ${v0} -> 2 (a cfg an older relay build created; the relay refuses it on every Push / Crank, 968): Activate ${codeOf(e2)} -> verified ${vb} (want ${LERR.badRelay ?? 913}, 0)`);
      check("RV1c.activate-relay-cfg-version-3-ok", codeOf(e3) === "ok" && vc === 2, `control: the version byte restored to ${v0}: Activate ${codeOf(e3)} -> verified ${vc} (want ok, 2)`); }
    { const { D, eA, vD } = await relayVerified(5n); const res: string[] = []; let ok = eA === null && vD === 2;
      for (const ageS of [66n, 115n]) { await aged(ageS); const e = await trySend([umxOf(D)], []); const v = await vOf(D); res.push(`${ageS} s: ${codeOf(e)} -> ${v}`); ok &&= e !== null && v === 2; }
      check("RU3.relay-source-gap-under-grace-keeps-label", ok, `verified relay market (${codeOf(eA)} -> ${vD}), source price unchanged, a plain gap: stranger Op 9 extended at ${res.join("; ")} (want refused, 2: under 60 + 120 s)`);
      const forged = Keypair.generate().publicKey; await aged(200n, 4n, forged); await writeSource(SRC, 100_000_000n); // r11: past 180 s
      const eF = await trySend([umxOf(D, [forged])], []); const vF = await vOf(D);
      check("RU5.forged-stale-source-refused-keeps-label", ok && eF !== null && vF === 2, `a forged source account (another key, Pyth bytes 200 s old, past the grace) in place of the pinned source: stranger Op 9 extended ${codeOf(eF)} -> verified ${vF} (want refused, 2: identity first)`);
      const eC = await trySend([umxOf(D)], []); const vC = await vOf(D);
      check("RU6.relay-source-readable-in-band-keeps-label", ok && codeOf(eC) === "refused 1097" && vC === 2, `control: fresh source, mark in band: stranger Op 9 extended ${codeOf(eC)} -> verified ${vC} (want 1097, 2)`); }
    // RL0 (fr6, lane fix12, council r12 #4): the adapter-class staleness floor (316) does not apply to the relay class
    { let e: string | null = null; try { const X = await mkRelayMarket({ mp: { ...MP, maxStaleness: 300n } }); await send(X.launchIxs, X.launchSigners); } catch (er: any) { e = `${er?.message ?? er}`; }
      check("RL0.relay-ms300-launch-ok", e === null, `control: relay-class LaunchMarket at maxStaleness 300 (Activate's canonical minimum; the r12 adapter floor 316 is adapter-only): ${e === null ? "ok" : "refused " + e.slice(0, 160)}`); }
    // RT (the r8 veto; r10: premise reworked for the relay that no longer holds the price, FeedRelay r6+): the relay class keeps the label only
    // while the mark is within 2% of the SOURCE, whatever keeps the mark behind. Lag source: a source JUMP far larger than Core's clamp step
    // (maxMoveBps 5 with OI: at most 5 bps of the mark per slot of dt), so honest cranks land and the mark age stays under the relay limit
    // while the mark trails the source. RT0: +1.5% (inside the band) keeps the label; RT1: +6% (outside it) is cleared by a stranger.
    { const TMP: LaunchParams = { ...MP, maxMoveBps: 5n, maxStaleness: 300n };
      const X = await mkRelayMarket({ mp: TMP }); await send(X.launchIxs, X.launchSigners); await writeSource(SRC, 100_000_000n); await send([X.init, X.pool], [X.relay.kp]);
      const crankX = () => crank(RP, { cfg: X.RELAY, market: X.MKT, source: SRC, relayPda: X.relayPda, percolator: P });
      await send([crankX()], []);
      const qA = await newProgAcct(P, PORTFOLIO_SIZE), qB = await newProgAcct(P, PORTFOLIO_SIZE);
      await send([qA.ix, initPortfolio(P, { dex: DEX, portfolio: qA.kp.publicKey, owner: alice.publicKey }), qB.ix, initPortfolio(P, { dex: DEX, portfolio: qB.kp.publicKey, owner: bob.publicKey }),
        depositCollateral(P, V, { portfolio: qA.kp.publicKey, depositor: alice.publicKey, sourceToken: aT, amount: 100_000_000n }), depositCollateral(P, V, { portfolio: qB.kp.publicKey, depositor: bob.publicKey, sourceToken: bT, amount: 100_000_000n })], [qA.kp, alice, qB.kp, bob]);
      const te = await trySend([trade(P, { dex: DEX, market: X.MKT, longPortfolio: qA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: qB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: 1_000_000n })], [alice, bob]);
      await writeSource(SRC, 100_000_000n); const eA = await trySend([crankX(), actIx(X, X.RELAY)], []); const vX = parseMarketRecord(await acct(X.REC)).verified;
      const umx = () => unverifyMarkDeviation(LP, { cfg: LCFG, record: X.REC, market: X.MKT, oracleCfg: X.RELAY, feeds: [SRC] });
      const lim = 300n - (300n >> 4n);
      /** the source jumps to `px`; `n` honest crank attempts, one per slot; then a stranger's Op 9 extended */
      const jump = async (px: bigint, n: number) => { const cr: string[] = []; let last = await slotNow();
        for (let i = 0; i < n; i++) { await waitUntilSlot(last + 1n); last = await slotNow(); await writeSource(SRC, px); cr.push(codeOf(await trySend([crankX()], []))); }
        const m = parseMarket(await acct(X.MKT)); const age = (await slotNow()) - m.lastOracleSlot; const off = pctOff(m.markPrice, px);
        const e = await trySend([umx()], []); const v = parseMarketRecord(await acct(X.REC)).verified; return { cr, m, age, off, e, v }; };
      const pre = `relay market maxStaleness 300 (relay limit ${lim}), mv 5, OI (${te ?? "ok"}); [crank, Activate] ${codeOf(eA)} -> ${vX}`;
      const r0 = await jump(101_500_000n, 4);
      check("RT0.relay-lag-inside-band-keeps-label", eA === null && vX === 2 && te === null && r0.off <= 200n && r0.age <= lim && codeOf(r0.e) === "refused 1097" && r0.v === 2,
        `control: ${pre}; source +1.5%, cranks ${r0.cr.join(",")}: mark ${r0.m.markPrice} = ${r0.off} bps behind (age ${r0.age}): stranger Op 9 extended ${codeOf(r0.e)} -> verified ${r0.v} (want 1097, 2)`);
      // RT1 lag between the 2% band and r7's catch-up tolerance (150 x step(mv/2) = 3% of the mark at mv 5): the r8 band strips it, UmDevR7 keeps it
      const r1 = await jump(102_700_000n, 1);
      check("RT1.relay-lag-past-band-unverified", eA === null && vX === 2 && r1.off > 200n && r1.off < 290n && r1.age <= lim && r1.e === null && r1.v === 0,
        `${pre}; source jumps to +2.7% (want 200 < lag < 290 bps: past the band, inside r7's 3% tolerance), cranks ${r1.cr.join(",")}: mark ${r1.m.markPrice} = ${r1.off} bps behind, mark age ${r1.age} <= ${lim} (the age rule cannot fire): stranger Op 9 extended ${codeOf(r1.e)} -> verified ${r1.v} (want ok, 0)`); }
  }
  // ---------------- RG / RA (fr5, r11: PROD-009 for the relay class, exact edges at a FROZEN clock; LAST: time travel moves the clock)
  if (V7 && LV >= 10) {
    const u = unverifyAgeLimit(1, MP.maxStaleness), hd = relayHoldDt(MP.maxStaleness), r10lim = markAgeLimit(1, MP.maxStaleness);
    /** stranger Op 9 (extended, or the 3-account form) at a frozen clock after `prep`, optionally at slot `to`; mark age at execution */
    const op9F = async (D: { REC: PublicKey; MKT: PublicKey; RELAY: PublicKey }, prep: (c: { slot: bigint; ts: bigint }) => Promise<void>, to?: bigint, short = false) => {
      const L = parseMarket(await acct(D.MKT)).lastOracleSlot;
      const ix = short ? new TransactionInstruction({ programId: LP, keys: [{ pubkey: LCFG, isSigner: false, isWritable: false }, { pubkey: D.REC, isSigner: false, isWritable: true },
        { pubkey: D.MKT, isSigner: false, isWritable: false }], data: Buffer.from([9]) }) : umxOf(D);
      const r = await atFrozen(async (c) => { await prep(c); return [ix]; }, to); return { e: r.e, v: await vOf(D), age: r.c.slot - L }; };
    const kept = (r: { e: string | null; v: number }) => codeOf(r.e) === "refused 1097" && r.v === 2;
    // RG: path A edges on the relay's SOURCE (good print, 4 bps, price unchanged): 179 / 180 s keep, 181 s strips
    { const { D, eA, vD } = await relayVerified(5n); const res: string[] = []; let ok = eA === null && vD === 2;
      for (const ageS of [179n, 180n]) { const r = await op9F(D, async (c) => sourceAt(SRC, c, 100_000_000n, 4n, ageS)); res.push(`${ageS} s: ${codeOf(r.e)} -> ${r.v} (mark age ${r.age})`); ok &&= kept(r); }
      check("RG0.relay-source-179s-180s-kept", ok, `verified relay market (${codeOf(eA)} -> ${vD}); the source's good print exactly N s old at execution (maxSourceAge 60 + grace 120 = 180): ${res.join("; ")} (want 1097, 2 both)`);
      await writeSource(SRC, 100_000_000n); }
    { const { D, eA, vD } = await relayVerified(5n); const r = await op9F(D, async (c) => sourceAt(SRC, c, 100_000_000n, 4n, 181n));
      check("RG1.relay-source-181s-stripped", eA === null && vD === 2 && r.e === null && r.v === 0, `verified relay market (${codeOf(eA)} -> ${vD}); the source's good print 181 s old at execution: stranger Op 9 extended ${codeOf(r.e)} -> verified ${r.v} (want ok, 0)`);
      await writeSource(SRC, 100_000_000n); }
    // RA: the state rule. A verified relay market whose source turns BAD (fresh prints, conf 80 bps > maxConfBps 50): the relay's Crank refuses
    // every one (wideConf), so the Core mark stops. Op 9 keeps the label up to its limit (Launcher.lean `unverifyAgeLimitU`; an honest relay may hold to
    // holdDt while the source is readable, so only the slots after it count), then strips. r10 (7028afb3) stripped past ms - ms/16.
    { const { D, eA, vD } = await relayVerified(5n); const wide = (c: { slot: bigint; ts: bigint }) => sourceAt(SRC, c, 100_000_000n, 80n, 0n);
      const L = parseMarket(await acct(D.MKT)).lastOracleSlot;
      const cr = await atFrozen(async (c) => { await wide(c); return [crank(RP, { cfg: D.RELAY, market: D.MKT, source: SRC, relayPda: D.relayPda, percolator: P })]; });
      const L1 = parseMarket(await acct(D.MKT)).lastOracleSlot;
      const pre = `verified relay market ms ${MP.maxStaleness} (${codeOf(eA)} -> ${vD}; relay holdDt ${hd}, r10 limit ${r10lim}, Op 9 limit ${u}); a fresh wide source print: relay Crank ${codeOf(cr.e)} (want refused), lastOracleSlot ${L} -> ${L1}`;
      const base = eA === null && vD === 2 && cr.e !== null && L1 === L;
      const r0s = await op9F(D, wide, L + r10lim + 1n, true); const r0x = await op9F(D, wide);
      check("RA0.relay-bad-run-mark-age-past-r10-limit-kept", base && r0s.age === r10lim + 1n && kept(r0s) && r0x.age <= u && kept(r0x),
        `${pre}; at mark age ${r0s.age} (the r10 limit + 1; a bad run of ${r0s.age - hd} slots after a full hold): stranger Op 9 3-account ${codeOf(r0s.e)} -> ${r0s.v}, extended (age ${r0x.age}) ${codeOf(r0x.e)} -> ${r0x.v} (want 1097, 2 both)`);
      const r1a = await op9F(D, wide, L + u - 1n), r1b = await op9F(D, wide, L + u);
      check("RA1.relay-bad-run-mark-age-grace-minus-1-and-grace-kept", base && r1a.age === u - 1n && r1b.age === u && kept(r1a) && kept(r1b),
        `${pre}; mark age exactly ${r1a.age} (holdDt + 315): stranger Op 9 extended ${codeOf(r1a.e)} -> ${r1a.v}; exactly ${r1b.age} (holdDt + 316): ${codeOf(r1b.e)} -> ${r1b.v} (want 1097, 2 both)`);
      await writeSource(SRC, 100_000_000n); }
    // RA2 on its own market (on the reviewed ELF RA0 strips first)
    { const { D, eA, vD } = await relayVerified(5n); const wide = (c: { slot: bigint; ts: bigint }) => sourceAt(SRC, c, 100_000_000n, 80n, 0n);
      const L = parseMarket(await acct(D.MKT)).lastOracleSlot; const r2 = await op9F(D, wide, L + u + 1n);
      check("RA2.relay-bad-run-mark-age-grace-plus-1-stripped", eA === null && vD === 2 && r2.age === u + 1n && r2.e === null && r2.v === 0,
        `verified relay market (${codeOf(eA)} -> ${vD}), wide source prints since Activate; mark age exactly ${r2.age} (holdDt ${hd} + 317: no readable source price beyond the hold, past the Op 9 limit): stranger Op 9 extended ${codeOf(r2.e)} -> verified ${r2.v} (want ok, 0)`);
      await writeSource(SRC, 100_000_000n); }
    // RI0 / RA4 (fr6, lane fix12)
    { const D = await mkRelayMarket({ mp: { ...MP, maxMoveBps: 5n }, terms: { minFundDt: 300n } }); await send(D.launchIxs, D.launchSigners); await writeSource(SRC, 100_000_000n);
      await send([D.init, D.pool], [D.relay.kp]); const eA = await trySend([actIx(D, D.RELAY)], []); const rec = parseMarketRecord(await acct(D.REC)) as any;
      const L = parseMarket(await acct(D.MKT)).lastOracleSlot; const ec = (e: string | null) => { const m = e ? /0x([0-9a-f]+)/i.exec(e) : null; return m ? parseInt(m[1], 16) : null; };
      const crankD = () => crank(RP, { cfg: D.RELAY, market: D.MKT, source: SRC, relayPda: D.relayPda, percolator: P });
      const good = (c: { slot: bigint; ts: bigint }) => sourceAt(SRC, c, 100_000_000n, 4n, 0n), wide = (c: { slot: bigint; ts: bigint }) => sourceAt(SRC, c, 100_000_000n, 80n, 0n);
      const k0 = await op9F(D, good);
      check("RI0.relay-activate-records-bump-kept", eA === null && rec.verified === 2 && rec.oracleBump === D.relayBump && kept(k0),
        `relay market minFundDt 300: Activate ${codeOf(eA)} -> verified ${rec.verified}; record.oracleBump ${rec.oracleBump} (want the relay PDA bump ${D.relayBump}); stranger Op 9 extended (identity intact, source fresh) ${codeOf(k0.e)} -> ${k0.v} (want 1097, 2)`);
      const holds: string[] = []; let held = eA === null && rec.verified === 2;
      for (const a of [10n, 150n, 299n]) { const r = await atFrozen(async (c) => { await good(c); return [crankD()]; }, L + a); const la = parseMarket(await acct(D.MKT)).lastOracleSlot;
        holds.push(`age ${a}: ${codeOf(r.e)}, Core lastOracleSlot ${la === L ? "unchanged" : la}`); held &&= r.e === null && la === L; }
      const k299 = await op9F(D, good); held &&= parseMarket(await acct(D.MKT)).lastOracleSlot === L && kept(k299);
      const b300 = await atFrozen(async (c) => { await wide(c); return [crankD()]; }, L + 300n);
      const bad = ec(b300.e) === RERR.wideConf && parseMarket(await acct(D.MKT)).lastOracleSlot === L;
      const k601 = await op9F(D, wide, L + MP.maxStaleness + 1n, true);
      const kU = await op9F(D, wide, L + u), sU = await op9F(D, wide, L + u + 1n);
      check("RA4.relay-real-hold-then-bad-run", held && bad && kept(k601) && kU.age === u && kept(kU) && sU.age === u + 1n && sU.e === null && sU.v === 0 && u + 1n - 300n >= 316n,
        `relay ms ${MP.maxStaleness}, minFundDt 300, holdDt ${hd}: flat readable source, relay cranks HELD (${holds.join(", ")}; want ok with no Core update: FeedRelay's hold, EVT_HOLD), Core mark not updated; Op 9 extended at age ${k299.age} ${codeOf(k299.e)} (want 1097); `
        + `from age 300 the source is wide: crank ${codeOf(b300.e)} (want 965); Op 9 3-account at age ${k601.age} (Op 14 open: a bad run of ${k601.age - 300n} slots) ${codeOf(k601.e)} -> ${k601.v} (want 1097, 2); `
        + `extended at age ${kU.age} (holdDt + 316) ${codeOf(kU.e)} -> ${kU.v} (want 1097, 2); at age ${sU.age} ${codeOf(sU.e)} -> ${sU.v} (want ok, 0; bad run before the strip ${sU.age - 300n} slots >= 316)`);
      await writeSource(SRC, 100_000_000n); }
    // RA3 (control): Core's wind-down horizon. Past ms the market can be wound down by anyone (Op 14, permanent); once it is, the market is
    // not ACTIVE and the 3-account Op 9 strips at once (the rule: Launcher.lean header and theorems; this row measures it).
    { const { D, eA, vD } = await relayVerified(5n); const L = parseMarket(await acct(D.MKT)).lastOracleSlot;
      const rk = await op9F(D, async () => {}, L + MP.maxStaleness + 2n, true);
      const wd = await atFrozen(async () => [startWindDown(P, { market: D.MKT })]); const st = parseMarket(await acct(D.MKT)).status;
      const rs = await op9F(D, async () => {}, undefined, true);
      check("RA3.core-winddown-then-op9-strips-at-once", eA === null && vD === 2 && rk.age === MP.maxStaleness + 2n && kept(rk) && wd.e === null && st !== 0 && rs.e === null && rs.v === 0,
        `verified relay market (${codeOf(eA)} -> ${vD}), mark age ${rk.age} (> ms ${MP.maxStaleness}, < Op 9 limit ${u}): 3-account Op 9 ${codeOf(rk.e)} -> ${rk.v} (want 1097, 2); Core Op 14 StartWindDown ${codeOf(wd.e)} -> status ${st} (want ok, not ACTIVE); then 3-account Op 9 ${codeOf(rs.e)} -> verified ${rs.v} (want ok, 0)`); }
  }
  const failed = rows.filter((x) => !x.ok).length;
  const res = { launcher: LP.toBase58(), relay: RP.toBase58(), market: M.MKT.toBase58(), record: M.REC.toBase58(), relayCfg: M.RELAY.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nLAUNCHER-RELAY E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER-RELAY E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
