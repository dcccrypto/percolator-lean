/**
 * Long-run e2e (councils lean-feedrelay-r5 to r11): for several markets AT THE SAME TIME, a keeper cranks once per slot for LONG_ATTEMPTS
 * (default 2500) attempts over a range of prices, rates and source paths, on the relay ELF under test next to Toly's UNMODIFIED Core.
 * What each row CHECKS (fix round 11, PROD-021: every check is an exact rule / formula equality, an exact instance of a kernel-checked
 * theorem, or a named-row fact; there is no fitted bound and no slack; anything else is printed as a NOTE). Fix round 12 (single source):
 * a theorem is cited here by NAME only; its statement and every premise are in the spec, `~/orch-lab/kb/lean/specs/feed-relay.md`
 * §Theorems, and the named-row facts are in its §Named-row facts. Nothing below restates either.
 *   conservation(-signed)  instance of `fundRunB_conserve` (spec §Theorems R-CONS); signed on premium flips
 *   every-landing-exact    each landing's fundK / carry / direction == the TS formula (the round-6+ gate), and no landing is one it holds
 *   mark-step-reserved     each landing moved the mark exactly min(|target - oldP|, maxAllowed - reserve) (the round-8 price plan)
 *   every-hold-exact       each hold, re-derived at its own gap (tx slot), is one the formula holds; its EVT_HOLD target / dt / need / fundK match
 *   holds-write-only-ewma  a hold succeeds and changes nothing but the EWMA + tag; Core is not called
 *   ewma-advances          (alpha > 0) the stored EWMA == smoothSource(previous, source) once per new slot, held or landed
 *   gap-exact-bound        instance of `fundRunB_gap_le` (spec §Theorems R-GAP)
 *   loss-per-landing       named-row check on landings that are not `cut` (motivated by `held_landing_grow`, spec §Theorems R2) and 0 on a gated landing; `cut` landings (beyond the move budget) are counted apart
 *   gap-within-stated-bound gap <= lossy landings + cut-landing units + start carry (the two rows above, summed)
 *   no-noop-landing / zero-pay-landings / no-hold-outside-band / no-far-hold / within-horizon   the gate rules G9-G16, at each hold's exact gap
 *   T1R / T1S / T1H / T1H-C   EXACT instances of `trk_gate_run_bound`, `trk_raw_bound` (alpha > 0), `trk_hold_dist_bound`, `relay_vs_core_alone`
 *                          (spec §Theorems T1R, T1S, T1H, T1H-C) on the prefix of attempts: the free constants are chosen as the running
 *                          maximum of the per-attempt requirement, every hypothesis of the signature is checked on every attempt so far
 *                          (running minima), and the oracle switches off for the rest of the row at the first attempt where one fails,
 *                          INCLUDING the every-slot keeper (spec §Theorems, scope): an attempt more than one slot
 *                          after the previous one switches all four off (council r11 #4). The row says on how many attempts it was checked
 *                          and why it stopped; an oracle never active on a row is a NOTE, not an ok.
 *   max-lag-le-full-step   (FALL rows) a named-row fact (spec §Named-row facts: the row selection, what is and is not asserted)
 * NOTE lines (nothing asserted): `<id>.vs-core-alone-h-counter` (rows marked `rev`: REV5, REV3, ZZ11, TINY, REVL) prints how far the relay
 * exceeds Core-alone lag + H (on the every-slot prefix and over the whole row; the keeper here misses executed slots under load, so the
 * counter-example is asserted only in the sim, which cranks every slot); `<id>.lag-info` prints the relay's and Core alone's lag vs the target and the raw source, how often the
 * relay is further than Core alone, and the keeper's missed slots. Core alone = Toly's adapter model with the same EWMA, updated at the same
 * attempts with Core's clamp (half at a 1-slot gap). Deleted in fix round 11 (PROD-021): FARB (`far-regime-bound`), every fitted-slack form of the tracking / raw-tracking /
 * hold-dist-bound / vs-core-alone rows, and the outside-premise comparison (spec §Named-row facts); their numbers are in the NOTE line.
 * Scenarios: round 6 (L1-L9, Z1, T1, T2, K1, FT1, FT2), round 7 (E1-E7, V1, V2, R1, M1, M2, S1, X1-X3), round 8 (G4L, A10, X4, E8), round 9
 * (FT10, FT20, FT45, FR10, FR45, RS2, HZ1, V1F), round 10 (REV5, REV3, ZZ11, TINY, REVL, FEDGE), round 11 (FALL5, FALL7, FALL9: the source
 * falls floor(fF(mark) / 2) every attempt).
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
import { oracleFundingCapE6 } from "../../work/percolator-cli-local/src/lean/abi.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  RELAY_CFG_SIZE, FEED_SIZE, RERR, OERR, SOURCE_PYTH_V2, SOURCE_CHAINLINK, SOURCE_SWITCHBOARD, ROOT_SIZE, initRelay, push, setHalt, crank, deriveRelayPda,
  parseRelayCfg, parseFeed, initRoot, registerSource, retireSource, parseRelayRoot, deriveRelayRoot, derivePushFeed, holdSlots, farTrack, fundingRegime, RELAY_VERSION, MIN_MOVE_BPS, fundingGapSlots,
  smoothSource as smoothTS, ewmaLagAtoms,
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
  const KS = 10_000n, FUND_D = (1_000_000n * 72_000n) / KS; // the funding carry denominator, in K units (1/10,000 price unit; Core FUND_DEN_K)
  /** independent TS re-implementation of the spec formula (specs/feed-relay.md "Lean design" + "Funding carry and crank gate") incl.
   *  r1 fixes (decay-aware average premium, carry) and the r2 fixes (FULL carry netted by sign and kept up to capHold whole units;
   *  cap gate until maxStaleness - max(1, maxStaleness/8) since fix round 3). Signed amounts are plain BigInts here (longs pay = positive), unlike the runtime's pairs.
   *  Returns [fundSign, fundK, rate, carryOut, owedWhole, rateSign, need, held, carrySignOut, accrual, trackLim, fits, pCap, capHold, holdDt]. */
  function expectFund(a: { oldP: bigint; prem: bigint; fundingCfg: bigint; mult: bigint; dt: bigint; maxMove: bigint; diff: bigint; empty: boolean; carry?: bigint; carrySign?: number; maxStal?: bigint; minFundDt?: bigint; priceUnchanged?: boolean; dist?: bigint }): [number, bigint, bigint, bigint, bigint, number, bigint, boolean, number, bigint, boolean, boolean, bigint, bigint, bigint, boolean] {
    const stored = a.prem === 0n ? PREM_ZERO : a.prem, dead = (a.fundingCfg >> 16n) & 0xffffn, base = a.fundingCfg & 0xffffn, cap = ((a.fundingCfg >> 32n) & 0xffffn) * 100n, S = (a.fundingCfg >> 48n) & 0xffffn;
    const pos = stored >= PREM_ZERO; let abs = pos ? stored - PREM_ZERO : PREM_ZERO - stored;
    // Core decays the premium linearly over S slots at the END of each update; the relay charges the time-weighted average over the elapsed dt
    if (S !== 0n && a.dt !== 0n) abs = a.dt <= S ? (abs * (2n * S - a.dt)) / (2n * S) : (abs * S) / (2n * a.dt);
    const mag = ((abs > dead ? abs - dead : 0n) * a.mult) / 10_000n;
    let sign = 0, rate: bigint;
    if (pos) rate = mag + base; else if (base >= mag) rate = base - mag; else { rate = mag - base; sign = 1; }
    if (rate > cap) rate = cap;
    const maxAllowed = (a.oldP * a.maxMove) / (a.dt === 1n && a.maxMove > 1n ? 20_000n : 10_000n);
    const rem = (maxAllowed > a.diff ? maxAllowed - a.diff : 0n) * KS, dtCap = a.dt < 720_000n ? a.dt : 720_000n;
    const pCap = dtCap === 0n ? 0n : (a.oldP * (cap * dtCap)) / FUND_D;
    const byCfg = rem === 0n ? 0n : pCap;
    const fundCap = byCfg < rem ? byCfg : rem;
    const maxStal = a.maxStal ?? 600n, holdDt = holdSlots(maxStal), holdCap = holdDt < 720_000n ? holdDt : 720_000n; // fix round 3: maxStal - max(1, maxStal/8)
    const capHold = holdCap === 0n ? 0n : (a.oldP * (cap * holdCap)) / FUND_D, keepMax = capHold < (1n << 27n) * KS ? capHold : (1n << 27n) * KS;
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
    // fix round 8: trackLim from the price plan (Lean `pricePlanU`) at the source distance `dist` (callers without it: dist = the step taken)
    const trackLim = planOf(a.oldP, a.dist ?? a.diff, maxAllowed, pCap, oW, a.dt === 1n && a.maxMove > 1n && !a.empty).trackLim;
    const maxFull = (a.oldP * a.maxMove) / 10_000n, dtNext = dtCap < 720_000n ? dtCap + 1n : dtCap, fits = ((a.oldP * (cap * dtNext)) / FUND_D + KS - 1n) / KS <= maxFull >> 1n;
    // fix round 7: the no-op hold needs capHold > 0; H2: a crank paying 0 while whole units are owed is held inside the band; G10: a halved
    // crank one half-clamp room away is held (it lands a slot later with the full clamp)
    const noopHeld = a.dt < holdDt && (a.priceUnchanged ?? false) && f === 0n && o !== 0n && capHold > 0n;   // only while funding is owed (netted carry != 0)
    const capHeld = a.dt < holdDt && !trackLim && fits && pCap < 256n && capHold > 0n && ((rem > 0n && pCap <= rem && pCap < need) || (f === 0n && oW > 0n));
    const halvedHeld = a.dt === 1n && a.maxMove > 1n && !a.empty && a.dt < holdDt && ((pCap < rem ? pCap : rem) < need || trackLim);
    // fix round 9 (council r9 #1): the hold-distance rule (G15, spec §Theorems G15), mirrored: the target < ceil(5 bp) from the mark,
    // or through the far tracking hold (`farTrack`)
    const nearHd = (a.dist ?? a.diff) < (a.oldP * 5n + 9_999n) / 10_000n || farTrack(a.oldP, (a.dist ?? a.diff), maxAllowed, (a.oldP * a.maxMove) / 10_000n, a.dt === 1n && a.maxMove > 1n && !a.empty, trackLim);   // fix round 9b: + the bounded far tracking hold
    const held = (a.dt === 1n && a.maxMove > 1n && !a.empty && maxAllowed === 0n) || (nearHd && ((a.dt < (a.minFundDt ?? 1n) && (a.priceUnchanged ?? false)) || noopHeld || capHeld || halvedHeld));   // #405: a half step of 0 units is held (FR-HD6)
    return [f === 0n ? 0 : oDir, f, rate, carryOut, oW, sign, need, held, active ? oDir : 0, accr, trackLim, fits, pCap, capHold, holdDt, o !== 0n];
  }

  /** fix round 5: the reserve the relay holds back from the price step, min(pCap, owed) rounded up to price units, at most maxAllowed / 2 (Lean `reserveOf`, `unitsCeil`) */
  const reserveOf = (pCapK: bigint, oWK: bigint, maxA: bigint): bigint => { const m = pCapK < oWK ? pCapK : oWK, r = (m + KS - 1n) / KS, h = maxA / 2n; return r < h ? r : h; };
  /** fix round 8: TS mirror of Lean `pricePlanU` (reserve cut to the lag budget lc = min(ceil(5 bp), maxAllowed / 2); 0 beyond maxAllowed + lc); trackLim = dist >= the hold threshold (halved: the reserved room; else min(ceil(5 bp), room)) */
  const holdCapOf = (p: bigint) => (p * 5n + 9_999n) / 10_000n;
  const planOf = (oldP: bigint, dist: bigint, maxA: bigint, pCap: bigint, oW: bigint, halved: boolean) => {
    const holdCap = holdCapOf(oldP), half = maxA / 2n, lc = holdCap < half ? holdCap : half, r0 = reserveOf(pCap, oW, maxA);
    const r = dist > maxA + lc ? 0n : (r0 < maxA + lc - dist ? r0 : maxA + lc - dist), room = maxA > r ? maxA - r : 0n;
    const thr = halved ? room : (holdCap < room ? holdCap : room);
    return { reserve: r, r0, room, thr, lc, trackLim: dist >= thr, step: dist < room ? dist : room };
  };
  async function newPair() {
    const a = Keypair.generate(), b = Keypair.generate();
    const at = await tokFor(a.publicKey), bt = await tokFor(b.publicKey);
    for (const t of [at, bt]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
    const pa = await newProgAcct(P, PORTFOLIO_SIZE), pb = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pa.ix, initPortfolio(P, { dex: DEX, portfolio: pa.kp.publicKey, owner: a.publicKey }), pb.ix, initPortfolio(P, { dex: DEX, portfolio: pb.kp.publicKey, owner: b.publicKey })], [pa.kp, a, pb.kp, b]);
    await send([depositCollateral(P, V, { portfolio: pa.kp.publicKey, depositor: a.publicKey, sourceToken: at, amount: DEP }), depositCollateral(P, V, { portfolio: pb.kp.publicKey, depositor: b.publicKey, sourceToken: bt, amount: DEP })], [a, b]);
    return { a, b, pa: pa.kp.publicKey, pb: pb.kp.publicKey };
  }
  async function relay1Market(o: { fundingCfg: bigint; mult: bigint; minFundDt?: bigint; alpha?: bigint; maxDev?: bigint; mmBps?: bigint; srcPrice?: bigint; oracleAuthOverride?: PublicKey; maxStaleness?: bigint; initPrice?: bigint; maxMove?: bigint }) {
    const cfg = await newProgAcct(RP, RELAY_CFG_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), srcK = await newSource();
    const [pda, bump] = deriveRelayPda(RP, cfg.kp.publicKey);
    await writeSource(srcK.publicKey, o.srcPrice ?? o.initPrice ?? 100_000_000n); await regSource(srcK);
    const cm = createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: o.oracleAuthOverride ?? pda, params: { ...MARKET_PARAMS, ...(o.mmBps ? { mmBps: o.mmBps, imBps: 2n * o.mmBps } : {}), initPrice: o.initPrice ?? MARKET_PARAMS.initPrice, maxMoveBps: o.maxMove ?? MARKET_PARAMS.maxMoveBps, maxStaleness: o.maxStaleness ?? 600n, fundingCfg: o.fundingCfg, tradeFeeBps: 2n, rewardRecipient: stranger.publicKey } });
    const ini = initRelay(RP, { cfg: cfg.kp.publicKey, percolator: P, source: srcK.publicKey, guardian: guardian.publicKey, feedOrMarket: mkt.kp.publicKey,
      params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: SRC_AGE, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: o.alpha ?? 0n, ewmaMaxDevBps: o.maxDev ?? 500n, multBps: o.mult, minFundDt: o.minFundDt ?? 1n, rootIdx: Math.max(srcK.idx, 0) } });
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
  /** geometric drift of `ppm` parts per million of the CURRENT price per slot (constant bps per slot; fix round 7 V rows: a linear drift in atoms
   *  gets faster in bp as the price falls and leaves T1's premise 2 v <= one clamp step half way through the run) */
  const geo = (p0: bigint, ppm: bigint): PathFn => { const cache: bigint[] = [p0]; return (k) => { while (cache.length <= k) { const p = cache[cache.length - 1]; cache.push(p + (p * ppm) / 1_000_000n); } return cache[k]; }; };
  /** a step of `bp` basis points at attempt slot `at` (fix round 7: the r7 council's -3% step) */
  /** geo for n slots, then flat (fast trends without running the price to 0 over the whole run) */
  const geoN = (p0: bigint, ppm: bigint, n: number): PathFn => { const g = geo(p0, ppm); return (k) => g(k < n ? k : n); };
  const step = (p0: bigint, bp: bigint, at: number): PathFn => (k) => (k < at ? p0 : (p0 * (10_000n + bp)) / 10_000n);
  /** fix round 10: the r10 Attacker's mean-reverting jumps (the sim's `jpPath`: LCG, (100 - zeroPct)% of slots move up to +-maxJ tenths of a bp) */
  const jp = (p0: bigint, maxJ: bigint, zeroPct: bigint, seed: bigint): PathFn => { const cache: bigint[] = []; let p = p0, x = seed;
    return (k) => { while (cache.length <= k) { cache.push(p); x = (x * 6364136223846793005n + 1442695040888963407n) % 18446744073709551616n;
      const r = (x / 65536n) % 1_000_000n; if (r % 100n >= zeroPct) { const j = (r / 100n) % (2n * maxJ + 1n); p = j >= maxJ ? p + (p * (j - maxJ)) / 100_000n : p - (p * (maxJ - j)) / 100_000n; } }
      return cache[k]; }; };
  /** fix round 10: the r10 Risk zigzag (the sim's `zigPath`: d atoms per slot for `half` slots, then -d; floor 1) */
  const zig = (p0: bigint, d: bigint, half: number): PathFn => { const cache: bigint[] = [p0]; return (k) => { while (cache.length <= k) { const t = cache.length;
    const q = cache[t - 1] + (Math.floor(t / half) % 2 === 0 ? d : -d); cache.push(q < 1n ? 1n : q); } return cache[k]; }; };
  /** fix round 10: geometric -ppm per slot for n slots, then one jump back by `back` per mille of the fall, flat after (the sim's `revertPath`) */
  const revert = (p0: bigint, ppm: bigint, n: number, back: bigint): PathFn => { const g = geo(p0, ppm); return (k) => { if (k < n) return g(k); const pn = g(n - 1); return pn + ((p0 - pn) * back) / 1000n; }; };
  const ATT = Number(process.env.LONG_ATTEMPTS ?? 2500);
  /** alpha / maxDev (relay EWMA), mult + premBps (rate from Core's premium: the pair opens at exec = mark (1 + premBps/1e4) in 4 fills),
   *  flipAt (attempt at which 7 fills at the opposite side flip the premium's sign), minFundDt, signed (premium flips: the unsigned gap rows do
   *  not apply), rev (a stated counter-example row), adapt (fix round 11: the source falls floor(fF(mark)/2) for this many attempts) */
  type Scn = { id: string; name: string; p0: bigint; base: bigint; capField: bigint; maxStal: bigint; maxMove: bigint; path: PathFn; zero?: boolean; qty?: bigint; rev?: boolean;
    alpha?: bigint; maxDev?: bigint; mult?: bigint; premBps?: bigint; flipAt?: number; minFundDt?: bigint; signed?: boolean; adapt?: number; off?: bigint };   // off: the first source is p0 + off atoms (default 10; 1 on the cheap rows, so that it stays inside a clamp step)
  const P100 = 100_000_000n, P1 = 1_000_000n;
  const all: Scn[] = [
    { id: "L1", name: "$1 rate=cap 1 bp cap source -9%/h (council headline)", p0: P1, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: trend(P1, -10_000n) },
    { id: "L2", name: "$1 rate=0.95 of a 1 bp cap source -9%/h", p0: P1, base: 95n, capField: 1n, maxStal: 300n, maxMove: 5n, path: trend(P1, -10_000n) },
    { id: "L3", name: "$1 rate=cap 1 bp cap source +9%/h", p0: P1, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: trend(P1, 10_000n) },
    { id: "L4", name: "$0.05 rate=cap 1 bp cap source -9%/h", p0: 50_000n, off: 1n, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: trend(50_000n, -10_000n) },
    { id: "L5", name: "$1 rate=cap 1 bp cap +-1bp/slot walk", p0: P1, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: walk(P1, 1n) },
    { id: "L6", name: "$0.0013 rate=0.99 of a 1 bp cap flat price (council finding 3)", p0: 1_300n, off: 1n, base: 99n, capField: 1n, maxStal: 300n, maxMove: 100n, path: flat(1_300n) },
    { id: "L7", name: "$0.01 rate=cap 1 bp cap flat price", p0: 10_000n, off: 1n, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: flat(10_000n) },
    { id: "L8", name: "$1 rate=cap 1 bp cap flat price", p0: P1, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: flat(P1) },
    { id: "L9", name: "$0.0101 rate=cap 1 bp cap +-1bp/slot walk", p0: 10_100n, off: 1n, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: walk(10_100n, 1n) },
    // G just inside the horizon (29 of 30; was 144 of 150 at $1): the price is raised to 2,500 so that H is 2 atoms, and maxStaleness lowered with G
    { id: "Z1", name: "$0.0025 rate=cap 1 bp cap (G = 29, horizon 30), +-1 atom/slot walk", p0: 2_500n, off: 1n, base: 100n, capField: 1n, maxStal: 60n, maxMove: 100n, path: walk(2_500n, 4n), zero: true },
    // fix round 6 (council r6): Toly's terms (maxMove 5, cap 5 bps/8h, maxStaleness 300) at rate == cap on a trend and a walk (veto: the r6
    // mark fell 263-452 bp behind on -9%/h); a $60k market (Core's cap >= 256 units a slot); the launcher's extreme accepted
    // terms maxMove 2 / maxStaleness 1500 / cap 1%/8h (r6 #2: 15 units lost on one landing)
    { id: "T1", name: "$0.05 1 bp cap rate=cap source -9%/h (r6 veto; Toly terms scaled)", p0: 50_000n, off: 1n, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: trend(50_000n, -10_000n) },
    { id: "T2", name: "$0.05 1 bp cap rate=cap +-1bp/slot walk (Toly terms scaled)", p0: 50_000n, off: 1n, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: walk(50_000n, 1n) },
    { id: "K1", name: "$30 1 bp cap rate=cap +-1bp/slot walk (Core cap 416 K units a slot, just >= 256)", p0: 30_000_000n, base: 100n, capField: 1n, maxStal: 300n, maxMove: 5n, path: walk(30_000_000n, 1n) },
    { id: "FT1", name: "launcher corner maxMove 2 maxStaleness 1500 cap 0.01%/8h $1 rate=cap -9%/h (r6 #2)", p0: P1, base: 100n, capField: 1n, maxStal: 1500n, maxMove: 2n, path: trend(P1, -10_000n) },
    // FT2: the same corner where `fits` (pCap(dt + 1) rounded up to atoms <= half a clamp step) ends the hold. In K units a hold has pCap < 256 K = 1 atom,
    // so `fits` binds only where the clamp step is 1 atom: $0.007 at maxMove 2. Core's cap reaches 1 K unit at dt 11, so the hold ends at dt 10 (was
    // $1.37 at cap 1%: a 274-atom step, ended near dt 720). The price is flat: a landing that moves the mark by the whole 1-atom clamp has no budget left (reserve cap 1 / 2 = 0), sends 0 and carries what
    // it owes, which is outside R2's premise 2 pCap <= maxAllowed (with a 1-atom drift per 300 slots: 2 K units unpaid on such a landing, none dropped)
    { id: "FT2", name: "launcher corner maxMove 2 maxStaleness 1500 cap 0.01%/8h $0.007 rate=cap flat (fits binds)", p0: 7_000n, off: 1n, base: 100n, capField: 1n, maxStal: 1500n, maxMove: 2n, path: flat(7_000n) },
    // ===== fix round 7 (council r7): the relay EWMA (alpha 1..5000 is what LTV v4 accepts; 10000 = pass-through), fast sources, Risk, premium mult, flips
    { id: "E1", name: "Toly terms $100 rate=cap alpha 100 step -3% (r7 veto headline)", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: step(P100, -300n, 100), alpha: 100n },
    { id: "E2", name: "Toly terms $100 rate=cap ms1500 alpha 100 step +3%", p0: P100, base: 500n, capField: 5n, maxStal: 1500n, maxMove: 5n, path: step(P100, 300n, 100), alpha: 100n },
    { id: "E3", name: "Toly terms $100 rate=cap alpha 100 -2%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -2_222n), alpha: 100n },
    { id: "E4", name: "Toly terms $100 rate=cap alpha 1000 -9%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n), alpha: 1_000n },
    { id: "E5", name: "Toly terms $100 rate=cap alpha 5000 maxDev 10 -9%/h (launcher minimum maxDev)", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n), alpha: 5_000n, maxDev: 10n },
    { id: "E6", name: "$1.37 mm100 cap1% ms1500 rate=cap alpha 5000 -9%/h", p0: 1_370_000n, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: trend(1_370_000n, -10_000n), alpha: 5_000n },
    { id: "E7", name: "Toly terms $100 rate=cap alpha 10000 (pass-through) -9%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n), alpha: 10_000n },
    { id: "V1", name: "$100 mm5 rate 0 source -2.3bp/slot (odd maxMove: an every-slot relay vs a cadence-2 keeper)", p0: P100, base: 0n, capField: 5n, maxStal: 300n, maxMove: 5n, path: geo(P100, -230n) },
    { id: "V2", name: "$100 mm3 cap1% ms1500 rate=cap source -1.4bp/slot", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 3n, path: geo(P100, -140n) },
    { id: "R1", name: "r7 Risk $0.0137 mm4 cap 1 bp ms1000 rate=cap -9%/h", p0: 13_700n, off: 1n, base: 100n, capField: 1n, maxStal: 1000n, maxMove: 4n, path: trend(13_700n, -10_000n) },
    { id: "M1", name: "$100 premium funding mult 5000 (base 0, open +4 bp off mark) cap1% +-1bp walk", p0: P100, base: 0n, capField: 100n, maxStal: 300n, maxMove: 5n, path: walk(P100, 1n, 7n), mult: 5_000n, premBps: 4n },
    { id: "M2", name: "$100 premium funding mult 20000 (base 0, open +4 bp off mark) cap1% -9%/h alpha 1000", p0: P100, base: 0n, capField: 100n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n), mult: 20_000n, premBps: 4n, alpha: 1_000n },
    { id: "S1", name: "$100 premium funding mult 10000, premium sign flipped mid-run (shorts pay after), +-1bp walk", p0: P100, base: 0n, capField: 100n, maxStal: 300n, maxMove: 5n, path: walk(P100, 1n, 99n), mult: 10_000n, premBps: 4n, flipAt: Math.floor(ATT / 2), signed: true },
    { id: "X1", name: "launcher extreme mm100 ms300 $100 rate=cap alpha 5000 -9%/h", p0: P100, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 100n, path: trend(P100, -10_000n), alpha: 5_000n },
    { id: "X2", name: "launcher extreme mm2 ms1500 cap1% $100 mult 20000 premium alpha 5000 -9%/h", p0: P100, base: 0n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: trend(P100, -10_000n), mult: 20_000n, premBps: 4n, alpha: 5_000n },
    { id: "X3", name: "launcher extreme minFundDt 600 ms1500 $0.01 rate=cap 1 bp cap flat", p0: 10_000n, off: 1n, base: 100n, capField: 1n, maxStal: 1500n, maxMove: 5n, path: flat(10_000n), minFundDt: 600n },
    // ===== fix round 8 (council r8): a source at Core's own speed limit (r8 Risk: the reserve drifted the mark 7.3 bp behind and growing), small
    // alphas, the launcher's widest clamp without an EWMA, and a step where maxDev binds
    { id: "G4L", name: "r8 Risk mm2 cap1% ms1500 rate=cap source -1bp/slot (Core's speed limit)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: geo(P100, -100n) },
    { id: "A10", name: "Toly terms $100 rate=cap alpha 10 -2%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -2_222n), alpha: 10n },
    { id: "X4", name: "launcher extreme mm100 cap5bps ms300 $100 rate=cap alpha 0 -9%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 100n, path: trend(P100, -10_000n) },
    { id: "E8", name: "Toly terms $100 rate=cap alpha 100 maxDev 500 step -8% (maxDev binds)", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: step(P100, -800n, 100), alpha: 100n },   // maxDev 500 x alpha 100: the EWMA target moves 5 bp a slot = one clamp step, outside T1R's 2v <= clamp (Core alone too): vs-core-alone binds
    // ===== fix round 9 (council r9 #1 / #5 / #6): mm100 rate=cap fast trends (the r9 halved hold left the mark up to 49 bp behind), rising rows,
    // the rising speed limit at mm2, and the hold horizon (launcher hand-off: a full hold left 15-75 s before Core's Op 14 window)
    { id: "FT10", name: "r9 Attacker mm100 cap1% ms1500 $100 rate=cap -10bp/slot for 1500 slots", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, -1_000n, 1500) },
    { id: "FT20", name: "mm100 cap1% ms1500 $100 rate=cap -20bp/slot for 1000 slots", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, -2_000n, 1000) },
    { id: "FT45", name: "mm100 cap1% ms1500 $100 rate=cap -45bp/slot for 500 slots", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, -4_500n, 500) },
    { id: "FR10", name: "mm100 cap1% ms1500 $100 rate=cap +10bp/slot for 1500 slots (rising)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, 1_000n, 1500) },
    { id: "FR45", name: "mm100 cap1% ms1500 $100 rate=cap +45bp/slot for 500 slots (rising)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, 4_500n, 500) },
    { id: "RS2", name: "r9 Risk mm2 cap1% ms1500 $100 rate=cap +1bp/slot (rising speed limit)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: geo(P100, 100n) },
    { id: "HZ1", name: "hand-off $0.00035 mm100 cap 1 bp ms300 rate=cap flat (G = 206 > horizon 150)", p0: 350n, off: 1n, base: 100n, capField: 1n, maxStal: 300n, maxMove: 100n, path: flat(350n) },
    // fix round 9b: the far regime deterministically: a -20 bp step puts the source beyond H, then -2.3 bp/slot (faster than Core's 2 bp dt = 1
    // half clamp at maxMove 5): the row exercises the far tracking hold (a named row; INFO, nothing is asserted about the lag here)
    { id: "V1F", name: "$100 mm5 rate 0 step -20 bp then -2.3bp/slot (far regime: the bounded far tracking hold)", p0: P100, base: 0n, capField: 5n, maxStal: 300n, maxMove: 5n, path: (k) => (k < 30 ? P100 : geo((P100 * 9_980n) / 10_000n, -230n)(k - 30)) },
    // fix round 10 (council r10 #1, #2): the seats' traces, named. `rev` = a named counter-example row (spec §Named-row facts; must
    // show the excess); every other check of the row still applies (vs-core-alone, the r7 raw comparison, is off on them: it is the same kind
    // of statement)
    { id: "REV5", name: "r10 Attacker $100 mm5 rate 0 mean-reverting jumps <= 25 bp (seed 1)", p0: P100, base: 0n, capField: 5n, maxStal: 1500n, maxMove: 5n, path: jp(P100, 250n, 50n, 1n), rev: true },
    { id: "REV3", name: "r10 Attacker $100 mm3 cap1% rate=cap mean-reverting jumps <= 25 bp (seed 1)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 3n, path: jp(P100, 250n, 50n, 1n), rev: true },
    { id: "ZZ11", name: "r10 Risk $100 mm11 cap1% rate=cap zigzag -5.5 bp/slot, half period 60", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 11n, path: zig(P100, -55_001n, 60), rev: true },
    { id: "TINY", name: "r10 Risk 1000 atoms mm10 cap 1 bp rate=cap zigzag 1 atom/slot, half period 37 (H = 1 atom = 10 bp)", p0: 1_000n, base: 100n, capField: 1n, maxStal: 1500n, maxMove: 10n, path: zig(1_000n, 1n, 37), rev: true },
    { id: "REVL", name: "$100 mm5 rate 0 -2.3bp/slot for 1000 slots, then back 13% of the fall (to about Core alone's mark)", p0: P100, base: 0n, capField: 5n, maxStal: 300n, maxMove: 5n, path: revert(P100, -230n, 1000, 130n), rev: true },
    { id: "FEDGE", name: "r10 Risk $0.137 mm2 cap1% rate=cap +14 atoms/slot (the r10 far bound's edge)", p0: 137_000n, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: (k) => 137_000n + 14n * BigInt(k) },
    // fix round 11 (council r11 #1, PROD-021): the seats' FARB counter-example source, an INFO row: at each attempt the source falls
    // floor(fF(mark) / 2), fF at the relay's mark before the attempt (adaptive), funding at the cap (the sim's FALL rows)
    { id: "FALL5", name: "r11 Attacker $100 mm5 cap1% rate=cap source falls floor(fF(mark)/2) every attempt", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 5n, path: flat(P100), adapt: ATT },
    { id: "FALL7", name: "r11 Attacker $100 mm7 cap1% rate=cap source falls floor(fF(mark)/2) every attempt", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 7n, path: flat(P100), adapt: ATT },
    // K units: the terms every-slot cranks could not fund before (floor(price * rate / 72e9) = 0): Core's cap is hundreds of K units a slot, so every
    // landing pays and no hold waits for a unit. The planned SOL market, and $100 at the 1% cap (L8's old terms).
    { id: "SOL", name: "SOL $58 Toly terms 5 bps cap rate=0.2 cap +-1bp/slot walk", p0: 58_000_000n, base: 100n, capField: 5n, maxStal: 300n, maxMove: 5n, path: walk(58_000_000n, 1n) },
    { id: "BIG", name: "$100 cap 1% rate=cap flat price", p0: P100, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 5n, path: flat(P100) },
    { id: "FALL9", name: "r11 Attacker $123.456789 mm9 cap1% rate=cap source falls floor(fF(mark)/2) every attempt", p0: 123_456_789n, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 9n, path: flat(123_456_789n), adapt: ATT },
  ];
  const only = process.env.LONG_ONLY?.split(",");
  const scns = only ? all.filter((x) => only.includes(x.id)) : all;

  /** sequential setup (RegisterSource indexes the shared root), parallel run: returns the scenario's keeper loop */
  async function setupScn(sc: Scn) {
    const fcfg = packFund(0n, sc.base, sc.capField), mult = sc.mult ?? 10_000n, alpha = sc.alpha ?? 0n, maxDev = sc.maxDev ?? 500n, minFD = sc.minFundDt ?? 1n;
    // Core requires mmBps > 5 slots of maxMove + the liquidation fee (createMarket): maxMove 100 needs mmBps 600 (im 1200)
    const m = await relay1Market({ fundingCfg: fcfg, mult, minFundDt: minFD, initPrice: sc.p0, srcPrice: sc.p0 + (sc.off ?? 10n), maxStaleness: sc.maxStal, maxMove: sc.maxMove, alpha, maxDev, mmBps: 5n * sc.maxMove + 50n > 250n ? 5n * sc.maxMove + 100n : undefined });
    await send(m.ixs, m.signers); await send([crankR(m)], []);   // empty market: first crank snaps
    const pr = await newPair(), Q = sc.qty ?? SEND_FUND_Q;
    const openAt = async (bps: bigint, q: bigint) => { const mk = parseMarket(await acct(m.MKT)).markPrice;
      await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: q, ...(bps === 0n ? {} : { execPrice: (mk * (10_000n + bps)) / 10_000n }) })], [pr.a, pr.b]); };
    if (sc.premBps) { for (let j = 0; j < 4; j++) await openAt(sc.premBps, Q / 4n); }   // Core's premiumEwma moves on fee-charging opens off the mark
    else await openAt(0n, Q);
    const holdDt = holdSlots(sc.maxStal), capE6 = sc.capField * 100n;
    let pre = await acct(m.MKT), pm = parseMarket(pre), cB = parseRelayCfg(await acct(m.CFG));
    const c0 = cB.fundCarry, cum0 = cB.cumFundK, start = pm.lastOracleSlot, startSlot = await slotNow();
    let srcStale = 0, landed = 0, refused = 0, sumAccr = 0n, dropped = 0n, grow = 0n, growRelay = 0n, growZero = 0n, growNoRoom = 0n, maxLag = 0n, maxGap = 0n, lastTry = startSlot, lastLand = start;
    // fix round 6: per-landing unpaid units by kind, the largest, no-op landings, holds the new gate never makes, and the tracking lag
    const loss = { cut: 0n, trk: 0n, hb: 0n, fit: 0n, big: 0n, cap0: 0n, zero: 0n, halved: 0n, gated: 0n }; let maxG = 0n, lossyLandings = 0, noopLand = 0, badHold = "", nBadHold = 0;
    let prevTarget = alpha > 0n && cB.ewmaPrice > 0n ? cB.ewmaPrice : sc.p0 + (sc.off ?? 10n), lagBpMax = 0n, dt0 = 0n, aRaw = sc.p0 + (sc.off ?? 10n);
    // fix round 7: signed funding (premium flips), the EWMA per attempt, the raw-source lag, the Core-alone model, zero-pay landings
    const sv = (d: number, x: bigint) => (d === 0 ? x : -x);
    let sPaid = 0n, sAccr = 0n, sDrop = 0n, c0s = sv(cB.carrySign, cB.fundCarry), flipped = 0;
    let prevRaw = sc.p0 + (sc.off ?? 10n), ewmaBad = "", nEwma = 0, nEwmaBad = 0, rawBpMax = 0n, rawBpSum = 0n, nRaw = 0;
    let cEw = cB.ewmaPrice > 0n ? cB.ewmaPrice : pm.markPrice, cMark = pm.markPrice, cLast = pm.lastOracleSlot, cBpMax = 0n, cBpSum = 0n, cHPre = 0n;
    // fix round 9: holds far from the target, holds past the horizon
    let nFarHold = 0, nNoRoom = 0, curI = 0, farHold = 0, farTxt = "", hzOver = 0, hzTxt = "", prevTryA = startSlot, gapA = 1n;
    let zeroPay = 0, zeroPayTxt = "", heldBad = "", nHoldExact = 0, nHoldBad = 0, holdExactBad = "";
    // fix round 11 (PROD-021): exact theorem instances (see thm below) and INFO accumulators
    const T = { vX: 0n, vR: 0n, mxRmF: 0n, mxLr: 0n, mxHd: 0n, mnFF: 1n << 120n, mnFH: 1n << 120n, mnHd: 1n << 120n, mnHC: 1n << 120n, mnCH: 1n << 120n };
    const O = (nm: string) => ({ nm, on: true, n: 0, m: -(1n << 120n), bad: "", off: "" });
    const oR = O("T1R"), oS = O("T1S"), oH = O("T1H"), oHC = O("T1H-C");
    let everySlot = true, firstMiss = -1, missed = 0n, vcO = -(1n << 120n), vcOAt = -1, nO = 0, rLagMax = 0n, cLagMax = 0n, rLagSum = 0n, cLagSum = 0n, gtCore = 0, gtCoreAt = -1, nInfo = 0;
    const x0 = prevTarget, r0 = prevRaw, e0 = cB.ewmaPrice, m0 = pm.markPrice, c0m = pm.markPrice;
    return async () => {
    let exactBad = "", reserveBad = "", nExact = 0, nReserve = 0;
    const dAbs = (a: bigint, b: bigint) => (a > b ? a - b : b - a);
    const mn = (a: bigint, b: bigint) => (a < b ? a : b), mx = (a: bigint, b: bigint) => (a > b ? a : b);
    /** fix round 11 (PROD-021): EXACT instances of T1R, T1S, T1H and T1H-C (statements: spec §Theorems) on the prefix of attempts so far,
     *  checked only while every attempt so far came one slot after the previous one (a missed slot switches all four off: r11 #4). The
     *  free constants are the running maximum of the per-attempt requirement (GSlot terms at the PRE-crank mark: fF = full clamp, fH = Core's
     *  dt = 1 half clamp, hd = ceil(5 bp), rmF = min(fF, hd), lr = min(hd, fF / 2)); every hypothesis is checked against running minima
     *  over the prefix (a sufficient form) and latched; no slack. Off = not checked; the row prints where and why. */
    // fix round 11 (self-attack P2): the every-slot test uses the slot each crank EXECUTED in (a hold's tx slot, a landing's Core
    // lastOracleSlot) as well as the slot the keeper read; an attempt skipped by the harness (0x7e / 0x12c) is a slot without a crank and
    // also switches the oracles off. `exec` < 0 (unknown) counts as a miss.
    let prevExec = -1n, k0E: boolean | undefined = undefined, vcOE = -(1n << 120n), vcOEAt = -1;
    const miss = (i: number, why: bigint) => { if (everySlot) firstMiss = i; everySlot = false; missed += why > 0n ? why : 1n; };
    const thm = (i: number, what: string, mPre: bigint, mPost: bigint, tgt: bigint, raw: bigint, vS: bigint, vRs: bigint, eBefore: bigint, exec: bigint, lastOracle: bigint) => {
      const mm = sc.maxMove, fF = (mPre * mm) / 10_000n, fH = (mPre * mm) / 20_000n, hd = holdCapOf(mPre), rmF = mn(fF, hd), lr = mn(hd, fF / 2n);
      if (gapA !== 1n) miss(i, gapA > 1n ? gapA - 1n : 0n);
      if (exec < 0n) miss(i, 1n); else { if (prevExec >= 0n && exec - prevExec !== 1n) miss(i, exec - prevExec > 1n ? exec - prevExec - 1n : 0n); prevExec = exec; }
      if (k0E === undefined) k0E = exec >= 0n && exec - lastOracle === 1n;
      T.vX = mx(T.vX, vS); T.vR = mx(T.vR, vRs); T.mxRmF = mx(T.mxRmF, rmF); T.mxLr = mx(T.mxLr, lr); T.mxHd = mx(T.mxHd, hd);
      T.mnFF = mn(T.mnFF, fF); T.mnFH = mn(T.mnFH, fH); T.mnHd = mn(T.mnHd, hd); T.mnHC = mn(T.mnHC, hd + fF - fH); T.mnCH = mn(T.mnCH, cHPre);
      const k0 = k0E === true;   // the state before attempt 0: s.2 = 0 iff Core's last update was the slot before attempt 0's EXECUTED slot
      const latch = (o: ReturnType<typeof O>, ok: boolean, why: string) => { if (o.on && !ok) { o.on = false; o.off = `off from attempt ${i}: ${why}`; } return o.on; };
      const evW = everySlot ? "" : `a missed slot (attempt ${firstMiss}: ${missed} slot(s) missed so far)`;
      const lag = dAbs(mPost, tgt), rl = dAbs(mPost, raw);
      // T1R (spec §Theorems T1R): B = max(max rmF, max lr + v); the hypotheses of the signature below, the start state `gInv B v`
      const B = mx(T.mxRmF, T.mxLr + T.vX), sR = dAbs(m0, x0) + (k0 ? T.vX : 0n) <= B;
      if (latch(oR, everySlot && holdDt >= 2n && 2n * T.vX <= T.mnFF && (T.vX <= T.mnFH || B < T.mnHd) && sR,
        evW || (holdDt < 2n ? `holdDt ${holdDt} < 2` : !sR ? `start: mark ${m0} is ${dAbs(m0, x0)} from the target ${x0} (B ${B}, v ${T.vX})` : 2n * T.vX > T.mnFF ? `2v ${2n * T.vX} > min fF ${T.mnFF}` : `v ${T.vX} > min fH ${T.mnFH} and B ${B} >= min H ${T.mnHd}`))) {
        oR.n++; const m = lag - B; if (m > oR.m) oR.m = m; if (m > 0n) oR.bad ||= `attempt ${i} (${what}): mark ${mPost} is ${lag} atoms from the target ${tgt} > B ${B} (v ${T.vX})`; }
      // T1S (alpha > 0; spec §Theorems T1S): v = the raw source's largest move, L = ceil((1e4 - a) v / a), ve = ceil((L + v) a / 1e4),
      // C = max(max rmF, max lr + ve); the hypotheses of the signature, no outlier clamp so far (the target is the plain blend), the start state
      { const a = alpha, L = ewmaLagAtoms(a, T.vR), vE = ((L + T.vR) * a + 9_999n) / 10_000n, C = mx(T.mxRmF, T.mxLr + vE);
        const md = (eBefore * maxDev + 9_999n) / 10_000n, clampB = maxDev > 0n && eBefore > 0n && dAbs(raw, eBefore) > md;
        const sS = dAbs(e0, r0) <= L && dAbs(m0, e0) + (k0 ? vE : 0n) <= C;
        if (latch(oS, a > 0n && everySlot && holdDt >= 2n && raw > 0n && !clampB && sS && 2n * vE <= T.mnFF && (vE <= T.mnFH || C < T.mnHd),
          a === 0n ? "alpha 0: T1S0 is T1R (the target is the raw source)" : evW || (holdDt < 2n ? `holdDt ${holdDt} < 2` : clampB ? "the maxDev outlier clamp binds (the target is not the plain blend)" : !sS ? `start: EWMA ${e0}, raw ${r0}, mark ${m0} (L ${L}, C ${C})` : 2n * vE > T.mnFF ? `2ve ${2n * vE} > min fF ${T.mnFF}` : `ve ${vE} > min fH ${T.mnFH} and C ${C} >= min H ${T.mnHd}`))) {
          oS.n++; const m = rl - (C + L); if (m > oS.m) oS.m = m; if (m > 0n) oS.bad ||= `attempt ${i} (${what}): mark ${mPost} is ${rl} atoms from the raw source ${raw} > C ${C} + L ${L}`; } }
      // T1H (spec §Theorems T1H): H = max hd; the hypotheses of the signature on every attempt, the start state
      const H = T.mxHd, sH = dAbs(m0, x0) <= H;
      const pH = everySlot && T.vX <= T.mnFH && H <= T.mnHC && sH;
      if (latch(oH, pH, evW || (!sH ? `start: mark ${m0} is ${dAbs(m0, x0)} from the target ${x0} > H ${H}` : T.vX > T.mnFH ? `target move ${T.vX} > min fH ${T.mnFH}` : `H ${H} > min(hd + fF - fH) ${T.mnHC}`))) {
        oH.n++; const m = lag - H; if (m > oH.m) oH.m = m; if (m > 0n) oH.bad ||= `attempt ${i} (${what}): mark ${mPost} is ${lag} atoms from the target ${tgt} > H ${H}`; }
      // T1H-C (spec §Theorems T1H-C): Core alone's half clamp at its own mark is `p.2`; the same target; Core alone's mark starts at x0
      const cTgt = alpha > 0n ? cEw : raw;
      if (latch(oHC, pH && T.vX <= T.mnCH && tgt === cTgt && c0m === x0,
        !pH ? (oH.off ? "T1H off: " + oH.off.replace(/^off from attempt \d+: /, "") : "T1H's hypotheses") : c0m !== x0 ? `start: Core alone's mark ${c0m} is not on the target ${x0}` : tgt !== cTgt ? `relay target ${tgt} != Core alone's ${cTgt}` : `v ${T.vX} > min Core-alone half clamp ${T.mnCH}`)) {
        oHC.n++; const m = dAbs(mPost, cMark) - H; if (m > oHC.m) oHC.m = m; if (m > 0n) oHC.bad ||= `attempt ${i} (${what}): relay mark ${mPost}, Core alone ${cMark}: ${dAbs(mPost, cMark)} > H ${H}`; }
      // the counter-example quantity (spec §Named-row facts: relay lag against Core alone's lag + H at the current mark, no slack), for the `rev` rows
      const cl = dAbs(cMark, cTgt), cx = lag - (cl + hd); nO++; if (cx > vcO) { vcO = cx; vcOAt = i; }
      if (everySlot && cx > vcOE) { vcOE = cx; vcOEAt = i; }   // the counter-example counts only on the every-slot prefix
      // INFO
      nInfo++; if (lag > rLagMax) rLagMax = lag; if (cl > cLagMax) cLagMax = cl; rLagSum += (lag * 10_000_000n) / (tgt > 0n ? tgt : 1n); cLagSum += (cl * 10_000_000n) / (cTgt > 0n ? cTgt : 1n);
      if (lag > cl) { gtCore++; if (gtCoreAt < 0) gtCoreAt = i; }
      const bp = (lag * 10_000n) / (tgt > 0n ? tgt : 1n); if (bp > lagBpMax) lagBpMax = bp;
      const rbp = (rl * 10_000_000n) / (raw > 0n ? raw : 1n); if (rbp > rawBpMax) rawBpMax = rbp; rawBpSum += rbp; nRaw++;
      const crl = dAbs(cMark, raw), cbp = (crl * 10_000_000n) / (raw > 0n ? raw : 1n); if (cbp > cBpMax) cBpMax = cbp; cBpSum += cbp;
    };
    for (let i = 0; i < ATT; i++) {
      curI = i;
      await waitUntilSlot(lastTry + 1n);
      if (sc.flipAt !== undefined && i === sc.flipAt) { for (let j = 0; j < 7; j++) { try { await openAt(-(sc.premBps ?? 4n), Q / 4n); flipped++; } catch { /* a fill refused by margin: the premium still moves on the others */ } } pre = await acct(m.MKT); pm = parseMarket(pre); }
      lastTry = await slotNow(); gapA = lastTry - prevTryA; prevTryA = lastTry;
      if (i === 0) dt0 = lastTry - pm.lastOracleSlot;
      // fix round 11: an adaptive (FALL) row falls floor(fF(mark) / 2) per attempt at the relay's mark before the attempt
      if (sc.adapt !== undefined && i < sc.adapt) { const d = (pm.markPrice * sc.maxMove) / 10_000n / 2n; aRaw = aRaw > d + 1n ? aRaw - d : 1n; }
      const raw = sc.adapt !== undefined ? aRaw : sc.path(Number(lastTry - startSlot));
      await writeSource(m.srcK.publicKey, raw);
      const vRs = dAbs(raw, prevRaw); prevRaw = raw;
      // Core alone (Toly's OracleAdapter updating every attempt with the same EWMA): blend once, then Core's clamp (halved at a 1-slot gap)
      { cEw = smoothTS(cEw, raw, alpha, maxDev); const g = lastTry - cLast, cl = (cMark * sc.maxMove) / (g === 1n && sc.maxMove > 1n ? 20_000n : 10_000n); cHPre = cl;
        cMark = cEw > cMark ? (cEw - cMark < cl ? cEw : cMark + cl) : (cMark - cEw < cl ? cEw : cMark - cl); cLast = lastTry; }
      const cfgBB = Buffer.from(await acct(m.CFG)), eB = parseRelayCfg(cfgBB), mBB = await acct(m.MKT);
      let held = false, sig = "";
      try { sig = await send([crankR(m)], []); } catch (e: any) {
        const msg = `${e?.message} ${(e?.logs ?? []).join(" ")}`;
        if (/custom program error: 0x7e\b/i.test(msg)) { miss(i, 1n); continue; }
        if (/custom program error: 0x12c\b/i.test(msg)) { srcStale++; miss(i, 1n); continue; }   // the source's wall-clock publishTime ran ahead of the cluster clock (load): the next attempt rewrites it
        if (!/custom program error: 0x3cb\b/i.test(msg)) throw e;
        // r6 / r7 ELFs: the hold FAILED the transaction (tooSoon 971), so the EWMA it blended was reverted (the r7 veto)
        held = true; if (alpha > 0n) { nEwma++; nEwmaBad++; ewmaBad ||= `attempt ${i}: the hold failed its transaction (971): the EWMA blend was reverted`; }
      }
      const cfgAA = await acct(m.CFG), eA = parseRelayCfg(cfgAA);
      if (!held) {
        held = eA.crankCount === eB.crankCount;   // fix round 7: a hold succeeds and leaves crankCount alone
        if (alpha > 0n) {   // the EWMA advances on EVERY crank at a new slot, landed or held, to exactly smoothSource(previous EWMA, source)
          nEwma++; const want = smoothTS(eB.ewmaPrice, raw, alpha, maxDev);
          if (eA.ewmaTag === eB.ewmaTag && eA.ewmaPrice === eB.ewmaPrice) { nEwma--; }   // the attempt ran in the slot of the previous one (the tag says it blended there already)
          else if (eA.ewmaTag === eB.ewmaTag || eA.ewmaPrice !== want) { nEwmaBad++; ewmaBad ||= `attempt ${i} (${held ? "held" : "landed"}): EWMA ${eB.ewmaPrice} -> ${eA.ewmaPrice} (want ${want}), tag ${eB.ewmaTag} -> ${eA.ewmaTag}`; }
        }
        if (held) {   // nothing but the EWMA + tag changes, and Core is not called
          const mk = (b: Buffer) => { const c = Buffer.from(b); c.fill(0, 296, 304); c.fill(0, 348, 352); return c; };
          if (Buffer.compare(mk(cfgAA), mk(cfgBB)) !== 0 || Buffer.compare(await acct(m.MKT), mBB) !== 0) heldBad ||= `attempt ${i}: a hold changed the cfg (beyond the EWMA) or the market`;
        }
      }
      // the gate's target: the relay EWMA after this attempt (alpha > 0), else the raw source
      const target = alpha > 0n ? eA.ewmaPrice : raw;
      const vStep = target > prevTarget ? target - prevTarget : prevTarget - target; prevTarget = target;
      if (held) {
        {
          refused++;
          // the crank ran at a slot >= lastTry, so its gap is >= dtLo. With dtLo >= 2 it was not halved, and with the source away from the
          // mark the price moves (room >= maxAllowed / 2 > 0): only the hold term can refuse it, and that term needs !trackLim, fits and
          // pCap < 256, each monotone in dt. A refusal with dist >= one full clamp step, pCap(dtLo + 1) in atoms > maxFull / 2 or pCap(dtLo) >= 256 is one
          // the round-6 gate never makes (the r6 gate makes thousands).
          const dtLo = lastTry - pm.lastOracleSlot, maxFull = (pm.markPrice * pm.maxMoveBps) / 10_000n, dist = target > pm.markPrice ? target - pm.markPrice : pm.markPrice - target;
          const pc = (d: bigint) => (pm.markPrice * capE6 * (d < 720_000n ? d : 720_000n)) / FUND_D, noFit = (d: bigint) => (pc(d) + KS - 1n) / KS > maxFull / 2n;
          // fix round 8: at the full clamp the hold threshold is min(clamp - reserve, ceil(5 bp)), so a source min(clamp, ceil(5 bp)) away is never held
          const hcF = holdCapOf(pm.markPrice), thrF = maxFull < hcF ? maxFull : hcF;
          if (dtLo >= 2n && dist > 0n && maxFull >= 2n && (dist >= thrF || noFit(dtLo + 1n) || pc(dtLo) >= 256n)) {
            nBadHold++; badHold ||= `attempt ${i} dt >= ${dtLo}: refused with the source ${dist} atoms away (hold threshold <= min(full clamp ${maxFull}, 5 bp ${hcF})), pCap(dt+1) ${pc(dtLo + 1n)} K, pCap ${pc(dtLo)}`;
          }
          const txH = sig ? await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }) : null;
          thm(i, "held", pm.markPrice, pm.markPrice, target, raw, vStep, vRs, eB.ewmaPrice, txH?.slot !== undefined ? BigInt(txH.slot) : -1n, pm.lastOracleSlot);
          if (!sig && dtLo >= 2n && dist >= hcF) { farHold++; farTxt ||= `attempt ${i} dt >= ${dtLo}: held with the target ${dist} atoms away >= H ${hcF}`; }
          if (!sig && dtLo >= holdDt) { hzOver++; hzTxt ||= `attempt ${i}: held at gap >= ${dtLo} >= horizon ${holdDt}`; }
          if (sig) {   // fix7 (mutants NoRoom, NoopNoPu): every HOLD is one the formula holds, re-derived at the hold's own gap (its tx slot) with
            // the step the crank would have taken (min(dist, maxAllowed - reserve)); the EVT_HOLD log's target / dt / need / fundK must match
            nHoldExact++;
            const tx = txH;
            const hl = (tx?.meta?.logMessages ?? []).find((l) => /Program log: 0x7f, /.test(l));
            const hv = hl ? hl.replace(/^.*Program log: /, "").split(", ").map((x) => BigInt(x.trim())) : [];
            const dtH = BigInt(tx?.slot ?? 0) - pm.lastOracleSlot;
            // fix round 9 (G15 / G16): at its exact gap, a hold at dt >= 1 has the target < H away, and no hold is at or past the horizon
            const farT = dtH === 1n && farTrack(pm.markPrice, dist, (pm.markPrice * pm.maxMoveBps) / (pm.maxMoveBps > 1n ? 20_000n : 10_000n), maxFull, pm.maxMoveBps > 1n, true);
            const noRoom = dtH === 1n && pm.maxMoveBps > 1n && (pm.markPrice * pm.maxMoveBps) / 20_000n === 0n;   // #405: the half step is 0 units (positions are open in every scenario)
            if (farT) nFarHold++; else if (noRoom && dist >= hcF) nNoRoom++;
            if (dtH >= 1n && dist >= hcF && !farT && !noRoom) { farHold++; farTxt ||= `attempt ${i} slot ${tx?.slot}: held at dt ${dtH} with the target ${dist} atoms away >= H ${hcF}`; }
            if (dtH >= holdDt) { hzOver++; hzTxt ||= `attempt ${i} slot ${tx?.slot}: held at gap ${dtH} >= horizon ${holdDt}`; }
            // fix round 8 (r8 #3, mutant dtnext0): the hold band at the hold's EXACT gap (its tx slot), from Core's terms alone (no formula mirror):
            // a hold at dt with pCap(dt + 1), rounded up to atoms, > half the full clamp (the next slot would not fit) or pCap(dt) >= 256 is outside it
            // (a clamp step of 1 atom, FT2 / TINY at rate == cap: only once Core's cap pays a unit, since before that the no-op hold applies)
            const rate0Cap = sc.base === capE6;
            if (dtH >= 2n && ((maxFull >= 2n && (noFit(dtH + 1n) || pc(dtH) >= 256n)) || (maxFull === 1n && pc(dtH) >= 1n && rate0Cap && noFit(dtH + 1n)))) {
              nBadHold++; badHold ||= `attempt ${i} slot ${tx?.slot}: held at exact dt ${dtH} with pCap(dt+1) ${pc(dtH + 1n)} K rounded up > half the clamp ${maxFull} atoms or pCap ${pc(dtH)} >= 256`;
            }
            const base = { oldP: pm.markPrice, prem: premOf(pre), fundingCfg: fcfg, mult, dt: dtH, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign, minFundDt: minFD };
            const e0 = expectFund({ ...base, diff: 0n, priceUnchanged: true });
            const maxAH = (pm.markPrice * pm.maxMoveBps) / (dtH === 1n && pm.maxMoveBps > 1n ? 20_000n : 10_000n);
            const plH = planOf(pm.markPrice, dist, maxAH, e0[12], e0[4], dtH === 1n && pm.maxMoveBps > 1n), resH = plH.reserve, roomH = plH.room, distH = dist, stepH = plH.step;
            // #405: the hold for a half step of 0 units comes before the funding is computed, so it logs need 0 and fundK 0
            const eH = expectFund({ ...base, diff: stepH, dist, priceUnchanged: stepH === 0n });
            if (hv.length !== 5 || hv[1] !== target || hv[2] !== dtH || !eH[7] || hv[3] !== (noRoom ? 0n : eH[6]) || hv[4] !== (noRoom ? 0n : eH[1])) {
              nHoldBad++; holdExactBad ||= `attempt ${i} slot ${tx?.slot}: held at dt ${dtH} (log ${hl ?? "none"}), target ${target}, dist ${distH}, room ${roomH} (reserve ${resH}), step ${stepH}: formula says held ${eH[7]}, need ${eH[6]}, fundK ${eH[1]}`;
            }
          }
          continue;
        }
      }
      landed++;
      const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG)), dt = post.lastOracleSlot - pm.lastOracleSlot;
      const diff = post.markPrice > pm.markPrice ? post.markPrice - pm.markPrice : pm.markPrice - post.markPrice, distT = target > pm.markPrice ? target - pm.markPrice : pm.markPrice - target;
      const [fSign, f, rate, carryOut, oW, rSign, need, heldF, dirOut, accr, trackLim, fits, pCapF, capHoldF, holdDtF, owes] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: fcfg, mult, dt, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign, minFundDt: minFD, priceUnchanged: post.markPrice === pm.markPrice, dist: distT });
      const sent = cA.cumFundK - cB.cumFundK;
      sumAccr += accr; if (dt > maxGap) maxGap = dt; lastLand = post.lastOracleSlot;
      nExact++; if (sent !== f || cA.fundCarry !== carryOut || cA.carrySign !== dirOut || heldF) exactBad ||= `crank ${i} dt ${dt}: sent ${sent} vs ${f}, carry ${cA.fundCarry} vs ${carryOut}, formula says held ${heldF}`;
      sPaid += sv(fSign, sent); sAccr += sv(rSign, accr);
      // G12 (round 7): inside the band (before holdDt, source within one reserved step, next slot fits, < 256 units, capHold > 0) no landing pays 0 while whole units are owed
      if (sent === 0n && oW > 0n && dt < holdDtF && !trackLim && fits && pCapF < 256n && capHoldF > 0n) { zeroPay++; zeroPayTxt ||= `crank ${i} dt ${dt}: paid 0 with ${oW} whole unit(s) owed, pCap ${pCapF}`; }
      // the reserved step: mark = oldP -+ min(|target - oldP|, maxAllowed - min(reserve, maxAllowed)), reserve = min(pCap, owedWhole)
      const maxA = (pm.markPrice * pm.maxMoveBps) / (dt === 1n && pm.maxMoveBps > 1n ? 20_000n : 10_000n);
      // fix round 8: the reserve from the price plan (cut to the lag budget; 0 beyond maxAllowed + lc)
      const pCap = (pm.markPrice * capE6 * (dt < 720_000n ? dt : 720_000n)) / FUND_D, pl = planOf(pm.markPrice, distT, maxA, pCap, oW, dt === 1n && pm.maxMoveBps > 1n), reserve = pl.reserve;
      const dist = distT, step = pl.step, cutL = pl.reserve < pl.r0, wantNp = target > pm.markPrice ? pm.markPrice + step : (pm.markPrice > step ? pm.markPrice - step : 1n);
      nReserve++; if (post.markPrice !== wantNp) reserveBad ||= `crank ${i} dt ${dt}: mark ${pm.markPrice} -> ${post.markPrice}, want ${wantNp} (target ${target}, maxAllowed ${maxA}, reserve ${reserve})`;
      const fullStep = dist < maxA ? dist : maxA, lag = fullStep > step ? fullStep - step : 0n; if (lag > maxLag) maxLag = lag;
      // per-landing accounting: units this landing could not cover (need - fundK), and the units dropped (above the carry bound)
      const g = need > sent ? need - sent : 0n; grow += g;
      if (pCap > 0n) { growRelay += g; if (dt < holdDt && (maxA > diff ? maxA - diff : 0n) * KS < pCap) growNoRoom += g; } else growZero += g;
      // fix round 6: which exemption let this landing through (the sim's labels; a gated landing must leave nothing unpaid)
      const halvedL = dt === 1n && pm.maxMoveBps > 1n;
      const kind = cutL ? "cut" : dt >= holdDtF ? "hb" : trackLim ? "trk" : !fits ? "fit" : pCapF >= 256n ? "big" : capHoldF === 0n ? "cap0" : pCapF === 0n ? "zero" : halvedL ? "halved" : "gated";
      // fix round 8: a "cut" landing (the reserve cut below min(pCap, owed, clamp/2) so the price takes Core's budget) carries the units it
      // cannot pay up to `carryMaxW` and `fundSplitU` drops the rest, as at any landing (spec §Named-row facts, Cut landings); it is excluded from the `held_landing_grow` instance (spec §Theorems R2) and counted alone
      loss[kind as keyof typeof loss] += g; if (g > maxG && kind !== "cut") maxG = g; if (g > 0n && kind !== "gated" && kind !== "cut") lossyLandings++;
      if (post.markPrice === pm.markPrice && sent === 0n && dt < holdDtF && owes && capHoldF > 0n) noopLand++;   // round 7: the no-op hold needs capHold > 0
      thm(i, `landed dt ${dt}`, pm.markPrice, post.markPrice, target, raw, vStep, vRs, eB.ewmaPrice, post.lastOracleSlot, pm.lastOracleSlot);
      const dU = (oW - sent) - carryOut / FUND_D; dropped += dU; sDrop += sv(dirOut, dU);
      pre = await acct(m.MKT); pm = parseMarket(pre); cB = cA;
    }
    const cE = parseRelayCfg(await acct(m.CFG)), paid = cE.cumFundK - cum0, formula = (c0 + sumAccr) / FUND_D, gap = formula - paid, span = lastLand - start;
    const bound = holdDt === 0n ? 0n : span / holdDt, carryW = cE.fundCarry / FUND_D;
    const pct = formula === 0n ? "-" : `${Number((paid * 1000n) / formula) / 10}%`;
    const cons = paid * FUND_D + cE.fundCarry + dropped * FUND_D === c0 + sumAccr;
    const consS = sPaid * FUND_D + sv(cE.carrySign, cE.fundCarry) + sDrop * FUND_D === c0s + sAccr;
    const b1000 = (x: bigint) => `${Number(x) / 1000}`;
    const line = `${sc.id} ${sc.name}: ${ATT} attempts over ${lastTry - startSlot} slots, ${landed} landed, ${refused} held (${srcStale} attempts skipped: source clock); paid ${paid} of formula ${formula} (${pct}), gap ${gap} (carry ${carryW} + dropped ${dropped}); unpaid-landing units: relay (pCap>0) ${growRelay}, Core-zero (pCap=0) ${growZero}, no-room ${growNoRoom}; lossy landings ${lossyLandings}; longest gap ${maxGap}; reserve lag <= ${maxLag} atoms; mark-target lag <= ${lagBpMax} bp`;
    if (sc.signed) check(`${sc.id}.conservation-signed`, consS && flipped > 0, `premium flipped at attempt ${sc.flipAt} (${flipped} opposite fills): signed paid*D + signed carry + signed dropped*D == signed carry0 + signed accruals: ${sPaid} * D + ${sv(cE.carrySign, cE.fundCarry)} + ${sDrop} * D == ${c0s} + ${sAccr}`);
    else check(`${sc.id}.conservation`, cons && consS, `fundRunB_conserve instance (spec §Theorems R-CONS): ${paid} * D + ${cE.fundCarry} + ${dropped} * D == ${c0} + ${sumAccr} (signed form too)`);
    check(`${sc.id}.every-landing-exact`, landed > 0 && exactBad === "", `${nExact} landed cranks: fundK / carry / direction == the TS formula and none was one the formula holds ${exactBad}`);
    check(`${sc.id}.mark-step-reserved`, landed > 0 && reserveBad === "", `${nReserve} landed cranks: mark moved exactly min(|target - oldP|, maxAllowed - reserve), reserve = the round-8 plan (min(pCap, owedWhole, maxAllowed/2) cut to maxAllowed + lc - dist, 0 beyond) ${reserveBad}`);
    if (!sc.signed) check(`${sc.id}.gap-exact-bound`, gap <= grow, `${line}; fundRunB_gap_le instance (spec §Theorems R-GAP): gap ${gap}, bound ${grow}`);
    const lossTxt = `unpaid units by landing kind: cut (carried) ${loss.cut}, tracking ${loss.trk}, heartbeat ${loss.hb}, fit ${loss.fit}, >=256 ${loss.big}, capHold=0 ${loss.cap0}, pCap=0 ${loss.zero}, halved ${loss.halved}, gated ${loss.gated}`;
    // fix round 6: the per-landing unpaid-units check on landings that are NOT `cut` (the check `held_landing_grow`, spec §Theorems R2, motivates;
    // R2's own hypotheses are not tested per landing here), and a gated landing leaves nothing unpaid; `cut` landings are excluded and counted
    // apart in the gap row below
    check(`${sc.id}.loss-per-landing`, maxG <= 1n && loss.gated === 0n, `named-row check on landings not cut (motivated by held_landing_grow, spec §Theorems R2): largest unpaid on a landing ${maxG}; ${lossTxt}`);
    if (!sc.signed) check(`${sc.id}.gap-within-stated-bound`, gap <= BigInt(lossyLandings) + loss.cut + c0 / FUND_D, `paid ${paid} of ${formula} (${pct}): gap ${gap} <= lossy landings ${lossyLandings} + cut-landing units ${loss.cut} + start carry ${c0 / FUND_D} (heartbeat landings <= floor(span/holdSlots) ${bound})`);
    check(`${sc.id}.no-noop-landing`, noopLand === 0, `${noopLand} landing(s) before holdDt moved nothing and paid nothing (r6 #4: refused now)`);
    check(`${sc.id}.no-hold-outside-band`, nBadHold === 0, `${nBadHold} refused attempt(s) with the source a full clamp step away, the next slot not fitting, or Core's cap >= 256 units ${badHold}`);
    // fix round 7
    check(`${sc.id}.zero-pay-landings`, zeroPay === 0, `${zeroPay} landing(s) inside the band paid 0 while whole units were owed (G12; r7: the 'lossy' zero-pay landings) ${zeroPayTxt}`);
    check(`${sc.id}.every-hold-exact`, nHoldBad === 0, `${nHoldExact} holds re-derived at their own gap (tx slot) with the step they would take: each is one the formula holds and its EVT_HOLD target / dt / need / fundK match; ${nHoldBad} not ${holdExactBad}`);
    check(`${sc.id}.holds-write-only-ewma`, heldBad === "", `${refused} holds: each succeeded and changed nothing but the EWMA + tag; Core not called ${heldBad}`);
    if (alpha > 0n) check(`${sc.id}.ewma-advances`, nEwma > 0 && nEwmaBad === 0, `alpha ${alpha} maxDev ${maxDev}: ${nEwma} crank attempts at new slots, ${nEwmaBad} where the stored EWMA != smoothSource(previous, source) or the slot tag did not move ${ewmaBad}`);
    const rawTxt = `raw-source lag <= ${b1000(rawBpMax)} bp (avg ${nRaw ? b1000(rawBpSum / BigInt(nRaw)) : "-"}), Core alone with the same EWMA <= ${b1000(cBpMax)} bp (avg ${nRaw ? b1000(cBpSum / BigInt(nRaw)) : "-"}); L = ${ewmaLagAtoms(alpha, T.vR)} atoms at v = ${T.vR}`;
    check(`${sc.id}.no-far-hold`, farHold === 0, `${refused} holds; ${farHold} at dt >= 1 with the target H = ceil(5 bp of the mark) or more away (r9: one hold distance on every path, G15), other than ${nFarHold} bounded far tracking hold(s) (dt 1, beyond H + full clamp, odd maxMove <= 11: farTrackU) and ${nNoRoom} hold(s) at dt 1 whose half step is 0 units ${farTxt}`);
    // fix round 11 (PROD-021): the theorem instances. A check row only where the oracle was active on at least one attempt; otherwise a
    // NOTE (not a check, nothing claimed for the row). max(lag - bound) <= 0 is the check; a positive value is a FAIL, never an ok.
    const orow = (o: ReturnType<typeof O>, thmName: string, what: string) => {
      const cov = `${o.n} of ${nInfo} attempts${o.on ? " (every attempt)" : ` (attempts 0-${o.n - 1}; ${o.off})`}`;
      if (o.n === 0) console.log(`NOTE ${sc.id}.${o.nm} not checked: ${thmName}'s hypotheses fail from attempt 0 (${o.off.replace(/^off from attempt 0: /, "")})`);
      else check(`${sc.id}.${o.nm}`, o.bad === "", `${thmName} exact instance (no slack; statement: spec §Theorems): ${what} on ${cov}: max(lag - bound) ${o.m} ${o.bad}`);
    };
    orow(oR, "T1R trk_gate_run_bound", "B = max(max rmF, max lr + v)");
    if (alpha > 0n) orow(oS, "T1S trk_raw_bound", "C = max(max rmF, max lr + ve), L = the EWMA lag");
    orow(oH, "T1H trk_hold_dist_bound", "H = max hd");
    orow(oHC, "T1H-C relay_vs_core_alone", "H = max hd, Core alone with the same EWMA and Core's clamp every attempt");
    // the `rev` rows: a named counter-example (spec §Named-row facts)
    // fix round 11: a NOTE, not a check. The counter-example needs an every-slot keeper; this harness's keeper misses executed slots under
    // load (52 markets at once), so the assertion would not hold on every run. The every-slot counter-examples are the sim rows (r10claim).
    if (sc.rev) console.log(`NOTE ${sc.id}.vs-core-alone-h-counter (INFO, nothing asserted; the counter-example evidence is the sim's every-slot rows): relay lag - (Core-alone lag + H) ${vcOEAt < 0 ? "not measured on an every-slot prefix (the first attempt already missed a slot)" : `up to ${vcOE} atoms on the every-slot prefix (attempts 0-${everySlot ? nInfo - 1 : firstMiss - 1})`}, up to ${vcO} atoms (attempt ${vcOAt}) over the whole row with this run's missed slots`);
    // fix round 11: the FALL rows (council r11 #1): a named-row fact, no bound (spec §Named-row facts)
    if (sc.adapt !== undefined) check(`${sc.id}.max-lag-le-full-step`, rLagMax <= (sc.p0 * sc.maxMove) / 10_000n, `row fact (no bound claimed): relay's largest lag ${rLagMax} atoms <= one full move step at the start price, ${(sc.p0 * sc.maxMove) / 10_000n} atoms (Core alone's largest lag ${cLagMax}) over ${nInfo} attempts (spec §Named-row facts; relay further than Core alone on ${gtCore} attempts${gtCoreAt >= 0 ? `, first ${gtCoreAt}` : ""})`);
    console.log(`NOTE ${sc.id}.lag-info (INFO, nothing asserted): lag vs target relay <= ${rLagMax} atoms (${lagBpMax} bp, avg ${nInfo ? b1000(rLagSum / BigInt(nInfo)) : "-"} bp), Core alone <= ${cLagMax} atoms (avg ${nInfo ? b1000(cLagSum / BigInt(nInfo)) : "-"} bp); relay further than Core alone on ${gtCore} of ${nInfo} attempts${gtCoreAt >= 0 ? ` (first ${gtCoreAt})` : ""}; ${rawTxt}; keeper: ${missed} slot(s) missed${firstMiss >= 0 ? `, first at attempt ${firstMiss}` : ""}`);
    check(`${sc.id}.within-horizon`, hzOver === 0, `${hzOver} hold(s) at a gap >= the hold horizon holdSlots(${sc.maxStal}) = ${holdDt} (G16) ${hzTxt}; largest landing gap ${maxGap}`);
    console.log(`${line}; ${rawTxt}; zero-pay landings ${zeroPay}`);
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
