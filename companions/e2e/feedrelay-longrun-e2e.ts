/**
 * Long-run funding e2e (council lean-feedrelay-r5 findings 1, 3, 4): for several markets AT THE SAME TIME, a keeper cranks EVERY slot for
 * thousands of slots (LONG_ATTEMPTS, default 2500) over a range of prices, rates and source paths (flat, trending +-9%/h, +-1 bp/slot walk,
 * rate == cap, 0.999 cap, 0.95 cap), on the relay ELF under test next to Toly's UNMODIFIED Core. It measures cumulative funding PAID
 * (cfg.cumFundE6) against the formula floor((carry0 + sum over landed cranks of oldP * rate * dtCap) / (1e6 * 72000)) taken along the
 * relay's own mark path, and asserts (Lean `fundRunB_gap_le`, `held_landing_grow`, `trk_run_bound`; spec "Exact residual", fix round 6):
 *   exact     : gap <= sum over landings of max(0, need - fundE6)              (always: the unpaid units are counted per landing)
 *   per-landing: every landing leaves <= 1 unit unpaid, and a gated landing 0 (only the exemptions tracking / heartbeat / fit / >= 256 units /
 *               capHold = 0 / pCap = 0 can lose); so gap <= the number of lossy landings
 *   holds     : no refused attempt with the source a full clamp step away, the next slot not fitting, or Core's cap >= 256 units; no landing
 *               before holdDt that moved nothing and paid nothing (r6 #4)
 *   tracking  : the mark within one clamp step + the per-attempt source move of the target (T1; slack x2 for slots the keeper misses)
 *   exactness : every landing's fundE6 / carry / direction == the independent TS formula (round-6 gate); the mark moved exactly the reserved
 *               step; paid*D + carry + dropped*D == carry0 + sum accruals (conservation of the carry).
 * Scenarios T1, T2 (Toly's terms), K1 ($60k), FT1 / FT2 (launcher maxMove 2 / maxStaleness 1500 at $100 / $1.37) are round 6. The same file runs on the r6 ELF
 * 1c690195 (RED: T1 / T2 / L1 / L3-L5 tracking and holds, FT1 loss per landing, L6-L7 no-op landings).
 * Env: as feedrelay-e2e.ts, plus LONG_ATTEMPTS, LONG_ONLY (comma list of scenario ids).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import {
  deriveDexVault, initPortfolio, depositCollateral, trade, refreshLeg, createMarket, deriveOracleAuth, adapterInit, adapterCrank, startWindDown,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { oracleFundingNetE6, oracleFundingCapE6 } from "../../work/percolator-cli-local/src/lean/abi.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  RELAY_CFG_SIZE, FEED_SIZE, RERR, OERR, SOURCE_PYTH_V2, SOURCE_CHAINLINK, SOURCE_SWITCHBOARD, ROOT_SIZE, initRelay, push, setHalt, crank, deriveRelayPda,
  parseRelayCfg, parseFeed, initRoot, registerSource, retireSource, parseRelayRoot, deriveRelayRoot, derivePushFeed, holdSlots, fundingRegime, RELAY_VERSION, MIN_MOVE_BPS, fundingGapSlots,
} from "../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc), OA = new PublicKey(mani.oracleAdapter);
const RP = new PublicKey(process.env.FEED_RELAY_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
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
/** expect the transaction to be refused; `code` = custom program error (from the top-level program or a CPI'd one), null = any refusal. */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number | null, why: string) {
  try {
    await send(ixs, signers);
    check(id, false, `${why}: LANDED, expected ${code ?? "a refusal"}`);
  } catch (e: any) {
    const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
    const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg);
    const got = m ? parseInt(m[1], 16) : null;
    check(id, code === null ? true : got === code, `${why}: refused with ${got ?? "non-custom error: " + msg.slice(0, 140)} (want ${code ?? "any"})`);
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
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
  return d;
}
const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
async function waitUntilSlot(target: bigint) { while ((await slotNow()) < target) await sleep(150); }

// ------------------------------------------------------------------ mock sources (local simnet: surfnet_setAccount)
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
// stand-ins for the Pyth push-oracle program and the Switchboard / Chainlink owner programs (only their keys matter to the relay)
const MOCK_PUSH = Keypair.generate().publicKey, MOCK_SB = Keypair.generate().publicKey, MOCK_CL = Keypair.generate().publicKey;
const [ROOT] = deriveRelayRoot(RP);
const registrar = Keypair.generate();
type Src = { publicKey: PublicKey; shard: number; bump: number; idx: number };
let nextShard = 1, regFails = 0;
/** a Pyth source = the push-oracle PDA [shard, BTC feed id] of MOCK_PUSH (fix round 3: only such accounts can be registered) */
async function newSource(): Promise<Src> { const shard = nextShard++; const [k, bump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID); return { publicKey: k, shard, bump, idx: -1 }; }
async function rootCount() { const b = await conn.getAccountInfo(ROOT, "confirmed"); return b && b.data.length === ROOT_SIZE && b.data.readUInt32LE(0) === 0x54525246 ? parseRelayRoot(b.data as Buffer).count : -1; }
/** RegisterSource by the registrar; records the entry index. Never fatal (the reviewed ELF has no root: rows ID* show it). */
async function regSource(src: { publicKey: PublicKey; shard?: number; bump?: number; idx: number }, sourceType = SOURCE_PYTH_V2) {
  const before = await rootCount();
  try { await send([registerSource(RP, { registrar: registrar.publicKey, source: src.publicKey, sourceType, shard: src.shard, bump: src.bump })], [registrar]); src.idx = before; }
  catch { regFails++; src.idx = 0; }
  return src;
}
async function setAcct(k: PublicKey, data: Buffer, owner: PublicKey) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [k.toBase58(), { lamports: 50_000_000, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
const i128 = (b: Buffer, o: number, v: bigint) => { b.writeBigUInt64LE(v & ((1n << 64n) - 1n), o); b.writeBigUInt64LE(v >> 64n, o + 8); };
/** Switchboard On-Demand PullFeedAccountData (OracleAdapter.lean SwitchboardOff): disc, authority@2056, feed_hash@2120, value/std (1e18), samples, slot */
async function writeSb(k: PublicKey, priceE6: bigint, a: { authority: PublicKey; feedHash: Buffer; owner?: PublicKey }) {
  const { slot } = await clusterClock(conn); const b = Buffer.alloc(2392);
  b.writeBigUInt64LE(0x28DBD70AC46C1BC4n, 0); a.authority.toBuffer().copy(b, 2056); a.feedHash.copy(b, 2120);
  i128(b, 2264, priceE6 * 1_000_000_000_000n); i128(b, 2280, (priceE6 / 10_000n) * 1_000_000_000_000n); b.writeUInt8(3, 2360); b.writeBigUInt64LE(slot, 2368);
  await setAcct(k, b, a.owner ?? MOCK_SB);
}
/** Chainlink OCR2 Transmissions v2 (OracleAdapter.lean ChainlinkOff): disc, version 2, owner@10, writer@74, decimals 8, round 1, one live entry */
async function writeCl(k: PublicKey, priceE6: bigint, a: { owner: PublicKey; writer: PublicKey }) {
  const { slot } = await clusterClock(conn); const b = Buffer.alloc(248);
  b.writeBigUInt64LE(0x754981804245B360n, 0); b.writeUInt8(2, 8); a.owner.toBuffer().copy(b, 10); a.writer.toBuffer().copy(b, 74);
  b.writeUInt8(8, 138); b.writeUInt32LE(1, 143); b.writeUInt32LE(1, 148); b.writeUInt32LE(1, 152);
  b.writeBigUInt64LE(slot, 200); i128(b, 216, priceE6 * 100n);
  await setAcct(k, b, MOCK_CL);
}
/** (re)write the source with `priceE6` published "now" on the cluster clock. conf = 4 bps. */
async function writeSource(src: PublicKey, priceE6: bigint, confE6?: bigint, feedId: Buffer = FEED_ID) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, src, mockPythBytes({ authority: funder.publicKey, feedId: feedId.toString("hex"), priceE6, confE6: confE6 ?? (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}


async function main() {
  console.log(`feedrelay long-run e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} relay ${RP.toBase58()}`);
  const guardian = Keypair.generate(), stranger = Keypair.generate();
  await sendAndConfirmTransaction(conn, new Transaction().add(
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: guardian.publicKey, lamports: 50_000_000 }),
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: stranger.publicKey, lamports: 200_000_000 })), [funder], { commitment: "confirmed" });
  if (process.env.FEED_RELAY_SO) {
    const file = fs.readFileSync(process.env.FEED_RELAY_SO), want = crypto.createHash("sha256").update(file).digest("hex");
    const prog = await acct(RP); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const got = crypto.createHash("sha256").update(pdd.subarray(45, 45 + file.length)).digest("hex");
    check("C0.relay-elf-hash", got === want, `relay ELF under test sha256 ${want} (${file.length} B); on-chain programdata ${got === want ? "==" : "!= " + got}`);
  }
  await send([initRoot(RP, { authority: funder.publicKey, registrar: registrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
  const SRC_AGE = 60n;
  const MARKET_PARAMS = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 50n, tradeFeeBps: 0n, maxMoveBps: 5n, maxOi: 10_000_000_000n, maxStaleness: 60n, minMm: 1000n };
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const DEP = 500_000_000n, SEND_FUND_Q = 10_000_000n;
  const PREM_ZERO = 1n << 62n;
  const packFund = (dead: bigint, base: bigint, cap: bigint, decay = 0n) => base | (dead << 16n) | (cap << 32n) | (decay << 48n);
  const premOf = (b: Buffer) => b.readBigUInt64LE(352); // Market.premiumEwma @352 (Layout.lean:168)
  const FUND_D = 1_000_000n * 72_000n; // POS_SCALE * SLOTS_PER_8H: the funding carry denominator
  /** independent TS re-implementation of the spec formula (specs/feed-relay.md "Lean design" + "Funding carry and crank gate") incl.
   *  r1 fixes (decay-aware average premium, carry) and the r2 fixes (FULL carry netted by sign and kept up to capHold whole units;
   *  cap gate until maxStaleness - max(1, maxStaleness/8) since fix round 3). Signed amounts are plain BigInts here (longs pay = positive), unlike the runtime's pairs.
   *  Returns [fundSign, fundE6, rate, carryOut, owedWhole, rateSign, need, held, carrySignOut, accrual, trackLim, fits, pCap, capHold, holdDt]. */
  function expectFund(a: { oldP: bigint; prem: bigint; fundingCfg: bigint; mult: bigint; dt: bigint; maxMove: bigint; diff: bigint; empty: boolean; carry?: bigint; carrySign?: number; maxStal?: bigint; minFundDt?: bigint; priceUnchanged?: boolean }): [number, bigint, bigint, bigint, bigint, number, bigint, boolean, number, bigint, boolean, boolean, bigint, bigint, bigint] {
    const stored = a.prem === 0n ? PREM_ZERO : a.prem, dead = (a.fundingCfg >> 16n) & 0xffffn, base = a.fundingCfg & 0xffffn, cap = ((a.fundingCfg >> 32n) & 0xffffn) * 100n, S = (a.fundingCfg >> 48n) & 0xffffn;
    const pos = stored >= PREM_ZERO; let abs = pos ? stored - PREM_ZERO : PREM_ZERO - stored;
    // Core decays the premium linearly over S slots at the END of each update; the relay charges the time-weighted average over the elapsed dt
    if (S !== 0n && a.dt !== 0n) abs = a.dt <= S ? (abs * (2n * S - a.dt)) / (2n * S) : (abs * S) / (2n * a.dt);
    const mag = ((abs > dead ? abs - dead : 0n) * a.mult) / 10_000n;
    let sign = 0, rate: bigint;
    if (pos) rate = mag + base; else if (base >= mag) rate = base - mag; else { rate = mag - base; sign = 1; }
    if (rate > cap) rate = cap;
    const eff = a.dt === 1n && a.maxMove > 1n ? a.maxMove >> 1n : a.maxMove, maxAllowed = (a.oldP * eff) / 10_000n;
    const rem = maxAllowed > a.diff ? maxAllowed - a.diff : 0n, dtCap = a.dt < 720_000n ? a.dt : 720_000n;
    const pCap = dtCap === 0n ? 0n : (a.oldP * (cap * dtCap)) / FUND_D;
    const byCfg = rem === 0n ? 0n : pCap;
    const fundCap = byCfg < rem ? byCfg : rem;
    const maxStal = a.maxStal ?? 600n, holdDt = holdSlots(maxStal), holdCap = holdDt < 720_000n ? holdDt : 720_000n; // fix round 3: maxStal - max(1, maxStal/8)
    const capHold = holdCap === 0n ? 0n : (a.oldP * (cap * holdCap)) / FUND_D, keepMax = capHold < (1n << 27n) ? capHold : (1n << 27n);
    const active = !(a.empty || a.fundingCfg === 0n);
    const accr = active && rate !== 0n && dtCap !== 0n ? a.oldP * rate * dtCap : 0n;
    const cIn = active ? (a.carry ?? 0n) : 0n, cDir = a.carrySign ?? 0;
    const sv = (d: number, x: bigint) => (d === 0 ? x : -x);
    const net = sv(cDir, cIn) + sv(sign, accr), o = net < 0n ? -net : net;
    const oDir = cDir === sign ? sign : cIn >= accr ? cDir : sign;
    const oW = o / FUND_D, oF = o % FUND_D;
    const f = oW < fundCap ? oW : fundCap;
    const keepW = oW - f < keepMax ? oW - f : keepMax;
    const carryOut = active ? keepW * FUND_D + oF : 0n;
    const cW = cIn / FUND_D, need = oW > cW ? oW - cW : 0n;
    // fix round 6 (council r6 veto, #2, #4): the hold needs the source within one reserved step (`!trackLim`; the reserved step is
    // min(dist, room), so dist >= room <=> the mark moved the whole room), the next slot to fit (2 pCap(dt+1) <= maxAllowed at the full
    // clamp) and Core's cap below 256 units; a crank before holdDt that moves nothing and pays nothing while funding is owed is refused (no-op)
    const reserve = reserveOf(pCap, oW, maxAllowed), room = maxAllowed > reserve ? maxAllowed - reserve : 0n, trackLim = a.diff >= room;
    const maxFull = (a.oldP * a.maxMove) / 10_000n, dtNext = dtCap < 720_000n ? dtCap + 1n : dtCap, fits = (a.oldP * (cap * dtNext)) / FUND_D <= maxFull >> 1n;
    const noopHeld = a.dt < holdDt && (a.priceUnchanged ?? false) && f === 0n && o !== 0n;   // only while funding is owed (netted carry != 0)
    const capHeld = a.dt < holdDt && !trackLim && fits && pCap < 256n && rem > 0n && pCap <= rem && pCap < need && capHold > 0n;
    // fix round 4 (council r4 #2): a halved dt = 1 crank is refused unless Core's cap pays its new whole units (no exemption)
    const halvedHeld = a.dt === 1n && a.maxMove > 1n && a.dt < holdDt && (pCap < rem ? pCap : rem) < need;
    const held = (a.dt < (a.minFundDt ?? 1n) && (a.priceUnchanged ?? false)) || noopHeld || capHeld || halvedHeld;
    return [f === 0n ? 0 : oDir, f, rate, carryOut, oW, sign, need, held, active ? oDir : 0, accr, trackLim, fits, pCap, capHold, holdDt];
  }

  /** fix round 5: the reserve the relay holds back from the price step, min(pCap, owedWhole, maxAllowed / 2) (Lean `reserveOf`) */
  const reserveOf = (pCap: bigint, oW: bigint, maxA: bigint): bigint => { const r = pCap < oW ? pCap : oW, h = maxA / 2n; return r < h ? r : h; };
  async function newPair() {
    const a = Keypair.generate(), b = Keypair.generate();
    const at = await tokFor(a.publicKey), bt = await tokFor(b.publicKey);
    for (const t of [at, bt]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
    const pa = await newProgAcct(P, PORTFOLIO_SIZE), pb = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pa.ix, initPortfolio(P, { dex: DEX, portfolio: pa.kp.publicKey, owner: a.publicKey }), pb.ix, initPortfolio(P, { dex: DEX, portfolio: pb.kp.publicKey, owner: b.publicKey })], [pa.kp, a, pb.kp, b]);
    await send([depositCollateral(P, V, { portfolio: pa.kp.publicKey, depositor: a.publicKey, sourceToken: at, amount: DEP }), depositCollateral(P, V, { portfolio: pb.kp.publicKey, depositor: b.publicKey, sourceToken: bt, amount: DEP })], [a, b]);
    return { a, b, pa: pa.kp.publicKey, pb: pb.kp.publicKey };
  }
  async function relay1Market(o: { fundingCfg: bigint; mult: bigint; minFundDt?: bigint; alpha?: bigint; srcPrice?: bigint; oracleAuthOverride?: PublicKey; maxStaleness?: bigint; initPrice?: bigint; maxMove?: bigint }) {
    const cfg = await newProgAcct(RP, RELAY_CFG_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), srcK = await newSource();
    const [pda, bump] = deriveRelayPda(RP, cfg.kp.publicKey);
    await writeSource(srcK.publicKey, o.srcPrice ?? o.initPrice ?? 100_000_000n); await regSource(srcK);
    const cm = createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: o.oracleAuthOverride ?? pda, params: { ...MARKET_PARAMS, initPrice: o.initPrice ?? MARKET_PARAMS.initPrice, maxMoveBps: o.maxMove ?? MARKET_PARAMS.maxMoveBps, maxStaleness: o.maxStaleness ?? 600n, fundingCfg: o.fundingCfg, tradeFeeBps: 2n, rewardRecipient: stranger.publicKey } });
    const ini = initRelay(RP, { cfg: cfg.kp.publicKey, percolator: P, source: srcK.publicKey, guardian: guardian.publicKey, feedOrMarket: mkt.kp.publicKey,
      params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: SRC_AGE, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: o.alpha ?? 0n, ewmaMaxDevBps: 500n, multBps: o.mult, minFundDt: o.minFundDt ?? 1n, rootIdx: Math.max(srcK.idx, 0) } });
    return { cfg, mkt, srcK, pda, bump, ixs: [cfg.ix, mkt.ix, cm, ini], signers: [cfg.kp, mkt.kp], CFG: cfg.kp.publicKey, MKT: mkt.kp.publicKey };
  }
  const crankR = (m: { CFG: PublicKey; MKT: PublicKey; srcK: { publicKey: PublicKey }; pda: PublicKey }) => crank(RP, { cfg: m.CFG, market: m.MKT, source: m.srcK.publicKey, relayPda: m.pda, percolator: P });

  // ---------------------------------------------------------------- source paths (price at slot offset k from the start)
  type PathFn = (k: number) => bigint;
  const flat = (p0: bigint): PathFn => () => p0;
  /** linear drift of `ppb` parts per billion of p0 per slot (negative = down): -10000 ppb/slot = -9%/h at 0.4 s slots */
  const trend = (p0: bigint, ppb: bigint): PathFn => (k) => { const v = p0 + (p0 * ppb * BigInt(k)) / 1_000_000_000n; return v < 1n ? 1n : v; };
  /** +-`bp` basis points per slot, xorshift64 sign, fixed seed (a deterministic walk: the same path on every ELF) */
  const walk = (p0: bigint, bp: bigint, seed = 88172645463325252n): PathFn => {
    const MASK = (1n << 64n) - 1n; let x = seed, p = p0; const cache: bigint[] = [];
    return (k) => { while (cache.length <= k) { x ^= (x << 13n) & MASK; x ^= x >> 7n; x ^= (x << 17n) & MASK; const d = (p * bp) / 10_000n; p = x % 2n === 0n ? p + d : (p > d + 1n ? p - d : 1n); cache.push(p); } return cache[k]; };
  };
  const ATT = Number(process.env.LONG_ATTEMPTS ?? 2500);
  type Scn = { id: string; name: string; p0: bigint; base: bigint; capField: bigint; maxStal: bigint; maxMove: bigint; path: PathFn; zero?: boolean; qty?: bigint };
  const P100 = 100_000_000n;
  const all: Scn[] = [
    { id: "L1", name: "$100 rate=cap source -9%/h (council headline)", p0: P100, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n) },
    { id: "L2", name: "$100 rate=0.95 cap source -9%/h", p0: P100, base: 9_500n, capField: 100n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n) },
    { id: "L3", name: "$100 rate=cap source +9%/h", p0: P100, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 5n, path: trend(P100, 10_000n) },
    { id: "L4", name: "$5 rate=cap source -9%/h", p0: 5_000_000n, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 5n, path: trend(5_000_000n, -10_000n) },
    { id: "L5", name: "$100 rate=cap +-1bp/slot walk", p0: P100, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 5n, path: walk(P100, 1n) },
    { id: "L6", name: "$0.13 rate=0.999 cap flat price (council finding 3)", p0: 130_000n, base: 9_990n, capField: 100n, maxStal: 300n, maxMove: 5n, path: flat(130_000n) },
    { id: "L7", name: "$1 rate=cap flat price", p0: 1_000_000n, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 5n, path: flat(1_000_000n) },
    { id: "L8", name: "$100 rate=cap flat price", p0: P100, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 5n, path: flat(P100) },
    { id: "L9", name: "$1 rate=cap +-1bp/slot walk", p0: 1_000_000n, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 5n, path: walk(1_000_000n, 1n) },
    { id: "Z1", name: "$1 rate=cap 5 bps cap (G = 144), +-1bp/slot walk: the tracking-priority zero", p0: 1_000_000n, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: walk(1_000_000n, 1n), zero: true },
    // fix round 6 (council r6): Toly's terms (maxMove 5, cap 5 bps/8h, maxStaleness 300) at rate == cap on a trend and a walk (veto: the r6
    // mark fell 263-452 bp behind on -9%/h); a $60k market (Core's cap >= 256 units a slot: never held); the launcher's extreme accepted
    // terms maxMove 2 / maxStaleness 1500 / cap 1%/8h (r6 #2: 15 units lost on one landing)
    { id: "T1", name: "Toly terms $100 5 bps cap rate=cap source -9%/h (r6 veto)", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n) },
    { id: "T2", name: "Toly terms $100 5 bps cap rate=cap +-1bp/slot walk", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: walk(P100, 1n) },
    { id: "K1", name: "Toly terms $60k 5 bps cap rate=cap +-1bp/slot walk (Core cap >= 256 units: never held)", p0: 60_000_000_000n, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: walk(60_000_000_000n, 1n), qty: 10_000n },
    { id: "FT1", name: "launcher corner maxMove 2 maxStaleness 1500 cap 1%/8h $100 rate=cap -9%/h (r6 #2)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: trend(P100, -10_000n) },
    // FT2: the same corner at $1.37, where a clamp step (274 atoms) is under 2 x 256 units, so `fits` (2 pCap(dt+1) <= maxAllowed) ends the hold
    // near dt 720, before HOLD_UNITS or holdDt 1313; a -5 bp/h drift keeps the source inside the band (no tracking exemption) but moves the mark
    // ~100 atoms by holdDt, so a hold past `fits` would land with the reserve capped at half a clamp and lose units (r6 #2 at a low price)
    { id: "FT2", name: "launcher corner maxMove 2 maxStaleness 1500 cap 1%/8h $1.37 rate=cap -5bp/h (fits binds)", p0: 1_370_000n, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: trend(1_370_000n, -56n) },
  ];
  const only = process.env.LONG_ONLY?.split(",");
  const scns = only ? all.filter((x) => only.includes(x.id)) : all;

  /** sequential setup (RegisterSource indexes the shared root), parallel run: returns the scenario's keeper loop */
  async function setupScn(sc: Scn) {
    const fcfg = packFund(0n, sc.base, sc.capField);
    const m = await relay1Market({ fundingCfg: fcfg, mult: 10_000n, minFundDt: 1n, initPrice: sc.p0, srcPrice: sc.p0 + 10n, maxStaleness: sc.maxStal, maxMove: sc.maxMove });
    await send(m.ixs, m.signers); await send([crankR(m)], []);   // empty market: first crank snaps
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: sc.qty ?? SEND_FUND_Q })], [pr.a, pr.b]);
    const holdDt = holdSlots(sc.maxStal), capE6 = sc.capField * 100n;
    let pre = await acct(m.MKT), pm = parseMarket(pre), cB = parseRelayCfg(await acct(m.CFG));
    const c0 = cB.fundCarry, cum0 = cB.cumFundE6, start = pm.lastOracleSlot, startSlot = await slotNow();
    let srcStale = 0, landed = 0, refused = 0, sumAccr = 0n, dropped = 0n, grow = 0n, growRelay = 0n, growZero = 0n, growNoRoom = 0n, maxLag = 0n, maxGap = 0n, lastTry = startSlot, lastLand = start;
    // fix round 6: per-landing unpaid units by kind, the largest, no-op landings, holds the new gate never makes, and the tracking lag
    const loss = { trk: 0n, hb: 0n, fit: 0n, big: 0n, cap0: 0n, zero: 0n, halved: 0n, gated: 0n }; let maxG = 0n, lossyLandings = 0, noopLand = 0, badHold = "", nBadHold = 0;
    let prevTarget = sc.p0 + 10n, vObs = 0n, lagExcess = -(1n << 62n), lagBpMax = 0n, lagBad = "";
    return async () => {
    let exactBad = "", reserveBad = "", nExact = 0, nReserve = 0;
    for (let i = 0; i < ATT; i++) {
      await waitUntilSlot(lastTry + 1n);
      lastTry = await slotNow();
      const target = sc.path(Number(lastTry - startSlot));
      await writeSource(m.srcK.publicKey, target);
      const vStep = target > prevTarget ? target - prevTarget : prevTarget - target; if (vStep > vObs) vObs = vStep; prevTarget = target;
      try { await send([crankR(m)], []); } catch (e: any) {
        const msg = `${e?.message} ${(e?.logs ?? []).join(" ")}`;
        if (/custom program error: 0x3cb\b/i.test(msg)) {
          refused++;
          // the crank ran at a slot >= lastTry, so its gap is >= dtLo. With dtLo >= 2 it was not halved, and with the source away from the
          // mark the price moves (room >= maxAllowed / 2 > 0): only the hold term can refuse it, and that term needs !trackLim, fits and
          // pCap < 256, each monotone in dt. A refusal with dist >= one full clamp step, 2 pCap(dtLo + 1) > maxFull or pCap(dtLo) >= 256 is one
          // the round-6 gate never makes (the r6 gate makes thousands).
          const dtLo = lastTry - pm.lastOracleSlot, maxFull = (pm.markPrice * pm.maxMoveBps) / 10_000n, dist = target > pm.markPrice ? target - pm.markPrice : pm.markPrice - target;
          const pc = (d: bigint) => (pm.markPrice * capE6 * (d < 720_000n ? d : 720_000n)) / FUND_D;
          if (dtLo >= 2n && dist > 0n && maxFull >= 2n && (dist >= maxFull || 2n * pc(dtLo + 1n) > maxFull || pc(dtLo) >= 256n)) {
            nBadHold++; badHold ||= `attempt ${i} dt >= ${dtLo}: refused with the source ${dist} atoms away (full clamp ${maxFull}), 2 pCap(dt+1) ${2n * pc(dtLo + 1n)}, pCap ${pc(dtLo)}`;
          }
          const lg = dist, ex = lg - (maxFull + vObs); if (ex > lagExcess) lagExcess = ex;
          const bp = (lg * 10_000n) / (target > 0n ? target : 1n); if (bp > lagBpMax) lagBpMax = bp;
          if (ex > vObs) lagBad ||= `attempt ${i} (held): mark ${pm.markPrice} is ${lg} atoms from the target ${target} > one clamp step ${maxFull} + 2 x the largest per-attempt source move ${vObs}`;
          continue;
        }
        if (/custom program error: 0x7e\b/i.test(msg)) continue;
        if (/custom program error: 0x12c\b/i.test(msg)) { srcStale++; continue; }   // the source's wall-clock publishTime ran ahead of the cluster clock (load): the next attempt rewrites it
        throw e;
      }
      landed++;
      const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG)), dt = post.lastOracleSlot - pm.lastOracleSlot;
      const diff = post.markPrice > pm.markPrice ? post.markPrice - pm.markPrice : pm.markPrice - post.markPrice;
      const [, f, rate, carryOut, oW, , need, held, dirOut, accr, trackLim, fits, pCapF, capHoldF, holdDtF] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: fcfg, mult: 10_000n, dt, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign, minFundDt: 1n, priceUnchanged: post.markPrice === pm.markPrice });
      const sent = cA.cumFundE6 - cB.cumFundE6;
      sumAccr += accr; if (dt > maxGap) maxGap = dt; lastLand = post.lastOracleSlot;
      nExact++; if (sent !== f || cA.fundCarry !== carryOut || cA.carrySign !== dirOut || held) exactBad ||= `crank ${i} dt ${dt}: sent ${sent} vs ${f}, carry ${cA.fundCarry} vs ${carryOut}, formula says held ${held}`;
      // the reserved step: mark = oldP -+ min(|target - oldP|, maxAllowed - min(reserve, maxAllowed)), reserve = min(pCap, owedWhole)
      const eff = dt === 1n && pm.maxMoveBps > 1n ? pm.maxMoveBps >> 1n : pm.maxMoveBps, maxA = (pm.markPrice * eff) / 10_000n;
      const pCap = (pm.markPrice * capE6 * (dt < 720_000n ? dt : 720_000n)) / FUND_D, reserve = reserveOf(pCap, oW, maxA);
      const room = maxA > (reserve < maxA ? reserve : maxA) ? maxA - (reserve < maxA ? reserve : maxA) : 0n, dist = target > pm.markPrice ? target - pm.markPrice : pm.markPrice - target;
      const step = dist < room ? dist : room, wantNp = target > pm.markPrice ? pm.markPrice + step : (pm.markPrice > step ? pm.markPrice - step : 1n);
      nReserve++; if (post.markPrice !== wantNp) reserveBad ||= `crank ${i} dt ${dt}: mark ${pm.markPrice} -> ${post.markPrice}, want ${wantNp} (target ${target}, maxAllowed ${maxA}, reserve ${reserve})`;
      const fullStep = dist < maxA ? dist : maxA, lag = fullStep > step ? fullStep - step : 0n; if (lag > maxLag) maxLag = lag;
      // per-landing accounting: units this landing could not cover (need - fundE6), and the units dropped (above the carry bound)
      const g = need > sent ? need - sent : 0n; grow += g;
      if (pCap > 0n) { growRelay += g; if (dt < holdDt && (maxA > diff ? maxA - diff : 0n) < pCap) growNoRoom += g; } else growZero += g;
      // fix round 6: which exemption let this landing through (the sim's labels; a gated landing must leave nothing unpaid)
      const halvedL = dt === 1n && pm.maxMoveBps > 1n;
      const kind = dt >= holdDtF ? "hb" : trackLim ? "trk" : !fits ? "fit" : pCapF >= 256n ? "big" : capHoldF === 0n ? "cap0" : pCapF === 0n ? "zero" : halvedL ? "halved" : "gated";
      loss[kind as keyof typeof loss] += g; if (g > maxG) maxG = g; if (g > 0n && kind !== "gated") lossyLandings++;
      if (post.markPrice === pm.markPrice && sent === 0n && dt < holdDtF) noopLand++;
      const lg = post.markPrice > target ? post.markPrice - target : target - post.markPrice, cStep = (post.markPrice * pm.maxMoveBps) / 10_000n;
      const ex = lg - (cStep + vObs); if (ex > lagExcess) lagExcess = ex;
      const bp = (lg * 10_000n) / (target > 0n ? target : 1n); if (bp > lagBpMax) lagBpMax = bp;
      if (ex > vObs) lagBad ||= `crank ${i} dt ${dt}: mark ${post.markPrice} is ${lg} atoms from the target ${target} > one clamp step ${cStep} + 2 x the largest per-attempt source move ${vObs}`;
      dropped += (oW - sent) - carryOut / FUND_D;
      pre = await acct(m.MKT); pm = parseMarket(pre); cB = cA;
    }
    const cE = parseRelayCfg(await acct(m.CFG)), paid = cE.cumFundE6 - cum0, formula = (c0 + sumAccr) / FUND_D, gap = formula - paid, span = lastLand - start;
    const bound = holdDt === 0n ? 0n : span / holdDt, carryW = cE.fundCarry / FUND_D;
    const pct = formula === 0n ? "-" : `${Number((paid * 1000n) / formula) / 10}%`;
    const cons = paid * FUND_D + cE.fundCarry + dropped * FUND_D === c0 + sumAccr;
    const line = `${sc.id} ${sc.name}: ${ATT} attempts over ${lastTry - startSlot} slots, ${landed} landed, ${refused} held (${srcStale} attempts skipped: source clock); paid ${paid} of formula ${formula} (${pct}), gap ${gap} (carry ${carryW} + dropped ${dropped}); unpaid-landing units: relay (pCap>0) ${growRelay}, Core-zero (pCap=0) ${growZero}, no-room ${growNoRoom}; lossy landings ${lossyLandings}; longest gap ${maxGap}; reserve lag <= ${maxLag} atoms; mark-target lag <= ${lagBpMax} bp`;
    check(`${sc.id}.conservation`, cons, `paid*D + carry + dropped*D == carry0 + sum accruals: ${paid} * D + ${cE.fundCarry} + ${dropped} * D == ${c0} + ${sumAccr}`);
    check(`${sc.id}.every-landing-exact`, landed > 0 && exactBad === "", `${nExact} landed cranks: fundE6 / carry / direction == the TS formula and none was one the formula holds ${exactBad}`);
    check(`${sc.id}.mark-step-reserved`, landed > 0 && reserveBad === "", `${nReserve} landed cranks: mark moved exactly min(|target - oldP|, maxAllowed - min(pCap, owedWhole)) ${reserveBad}`);
    check(`${sc.id}.gap-exact-bound`, gap <= grow, `${line}; gap ${gap} <= sum of per-landing unpaid units ${grow} (fundRunB_gap_le)`);
    const lossTxt = `unpaid units by landing kind: tracking ${loss.trk}, heartbeat ${loss.hb}, fit ${loss.fit}, >=256 ${loss.big}, capHold=0 ${loss.cap0}, pCap=0 ${loss.zero}, halved ${loss.halved}, gated ${loss.gated}`;
    // fix round 6 (spec "Exact residual" 2): a gated landing leaves nothing unpaid, any landing at most ONE unit (held_landing_grow), so the gap
    // is at most the number of lossy landings (plus the start carry, 0 here)
    check(`${sc.id}.loss-per-landing`, maxG <= 1n && loss.gated === 0n, `largest per-landing unpaid ${maxG} <= 1; ${lossTxt}`);
    check(`${sc.id}.gap-within-stated-bound`, gap <= BigInt(lossyLandings) + c0 / FUND_D, `paid ${paid} of ${formula} (${pct}): gap ${gap} <= lossy landings ${lossyLandings} + start carry ${c0 / FUND_D} (heartbeat landings <= floor(span/holdSlots) ${bound})`);
    check(`${sc.id}.no-noop-landing`, noopLand === 0, `${noopLand} landing(s) before holdDt moved nothing and paid nothing (r6 #4: refused now)`);
    check(`${sc.id}.no-hold-outside-band`, nBadHold === 0, `${nBadHold} refused attempt(s) with the source a full clamp step away, the next slot not fitting, or Core's cap >= 256 units ${badHold}`);
    check(`${sc.id}.tracking-bound`, lagBad === "", `mark within one clamp step + the per-attempt source move of the target (T1 trk_run_bound, slack: x2 for missed slots): worst excess ${lagExcess} atoms over C + v (v = ${vObs}); worst lag ${lagBpMax} bp ${lagBad}`);
    console.log(line);
    return { id: sc.id, paid, formula, gap, bound, pct };
    };
  }
  const running: Promise<{ id: string; paid: bigint; formula: bigint; gap: bigint; bound: bigint; pct: string }>[] = [];
  const t0 = Date.now();
  for (const sc of scns) { const loop = await setupScn(sc); running.push(loop()); }   // each keeper loop starts right after its own setup
  const results = await Promise.all(running);
  console.log(`long-run: ${scns.length} scenarios x ${ATT} attempts in ${Math.round((Date.now() - t0) / 1000)} s`);
  for (const r of results) console.log(`  ${r.id}: paid ${r.paid} / formula ${r.formula} (${r.pct}), gap ${r.gap}, bound ${r.bound}`);
  await conservation("LONG.conservation");

  const failed = rows.filter((x) => !x.ok).length;
  const res = { relay: RP.toBase58(), rows, passed: rows.length - failed, failed, results: results.map((r) => ({ ...r, paid: String(r.paid), formula: String(r.formula), gap: String(r.gap), bound: String(r.bound) })) };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nFEEDRELAY E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nFEEDRELAY E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
