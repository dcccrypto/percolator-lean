// HISTORICAL: the fix round 10 self-attack harness, kept as the record of that round's run. Its FARB (`far-regime-bound`) check and its
// slack forms ("+1% +2", "+ v / + 2 v after a missed slot") were withdrawn in fix round 11 (PROD-021). It is not run and is not evidence for any
// current claim; the current long-run checks are e2e/feedrelay-longrun-e2e.ts.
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
 * Fix round 7 (council r7 veto + #2-#7): a hold is a successful crank (crankCount unchanged); the relay's EWMA must advance on EVERY crank attempt,
 * once per slot (cfg ewmaTag), to exactly smoothSource(previous EWMA, source) (`ewma-advances`); the mark is checked against the RAW source,
 * within one clamp step + the EWMA's own lag L = ceil((1e4 - alpha) v / alpha) + 2 v (T1S `trk_raw_bound`, `raw-tracking`), and against a
 * Core-alone model with the same EWMA updated at the same attempts (`vs-core-alone`, for source steps where maxDev binds); no landing pays 0 while
 * whole units are owed inside the band (`zero-pay-landings`, G12); funding is conserved SIGNED (premium sign flips). New scenarios E1-E7 (alpha
 * 100 / 1000 / 5000 / 10000, trends and +-3% steps), V1 / V2 (fast sources at odd maxMove), R1 (r7 Risk $1.37 mm4), M1 / M2 (mult 5000 / 20000 from
 * Core's premium), S1 (premium sign flip), X1-X3 (launcher extremes with alpha and mult). The r7 ELF ce0bddf5 is RED on ewma-advances, raw-tracking,
 * vs-core-alone and zero-pay-landings.
 * Fix round 8 (council r8): a crank in a slot Core already updated is a hold (dt = 0); the reserve follows the price plan (`pricePlanU`: cut so
 * the reserved step leaves the mark at most lc = min(ceil(5 bp), clamp/2) behind, 0 beyond clamp + lc; full-clamp hold threshold min(room, ceil(5 bp))).
 * tracking-bound / raw-tracking / vs-core-alone take their bounds at the CURRENT mark (r8 kept the run's largest clamp step, loose on a falling
 * price): B = max(min(clamp, 5 bp), lc + v) (T1R `trk_gate_run_bound`). New scenarios G4L (r8 Risk: mm2 cap1% at Core's speed limit), A10
 * (alpha 10), X4 (mm100 without an EWMA), E8 (-8% step, maxDev binds). The r8 ELF a46d0c9f is RED on G4L tracking.
 * Fix round 9 (council r9): ONE hold distance on every hold path: a crank at dt >= 1 is held only while the target is less than H = ceil(5 bp of
 * the mark) away or through the far tracking hold (`no-far-hold`, G15), so the mark stays within H of the target while the target moves no
 * faster than Core's dt = 1 half clamp (`hold-dist-bound`, T1H `trk_hold_dist_bound`) and within Core alone's lag + H there (`vs-core-alone-h`,
 * T1H-C `relay_vs_core_alone`; fix round 10: outside that premise nothing is claimed: `vs-core-alone-h-out` is a reported NOTE, `-counter` asserts the r10 statement false on the rev rows); no hold at a gap at or past the hold horizon holdSlots(maxStaleness) = ms - max(max(1, ms/8), min(ms/2, 300))
 * (`within-horizon`, G16: leaves Core's Op 14 window room). New scenarios FT10 / FT20 / FT45 (mm100 rate=cap fast falls), FR10 / FR45 (fast
 * rises), RS2 (mm2 +1 bp/slot: the rising speed limit), HZ1 ($0.035 ms300 flat: the horizon). The r9 ELF 1269e52b is RED on no-far-hold /
 * hold-dist-bound (FT / FR rows) and within-horizon (HZ1).
 * Fix round 9b: the one bounded exception, the cadence-2 tracking hold beyond H + one full clamp where 2 half < full and half < H (`farTrackU`: odd maxMove <= 11, even <= 10 at
 * about half of prices, any maxMove at tiny prices); raw-tracking
 * is asserted under T1R's premise (v <= Core's dt = 1 half clamp) and `far-regime-bound` covers faster targets there (V1, V1F).
 * Fix round 10 (council r10 #1, #2): "relay lag <= Core-alone lag + H" is not a property (false on reversing sources, with or without the far
 * hold; no fixed bound). `vs-core-alone-h` asserts T1H-C exactly: inside T1H's premise (the target moved <= Core's dt = 1 half clamp on every
 * attempt so far) relay lag <= Core-alone lag + H (+1% +2 rounding, + v after a missed slot), no other slack (r10: + 2 v); outside the
 * premise the comparison is only reported (NOTE `vs-core-alone-h-out`: probe2 saw G4L / RS2 exceed it by 3-6 bp after missed slots), and the `rev` rows (the council
 * seats' traces: REV5 / REV3 mean-reverting jumps, ZZ11 zigzag, TINY, REVL trend-then-revert) must show the excess (`vs-core-alone-h`
 * counter-example: the r10 statement is false there). `far-regime-bound` is FARB (the sim's): in the far scope (2 fH < fF, fH < H at the
 * mark), once a landing is within H + fF of the target, landings stay within H + fF and held attempts within H + fF + v while every
 * attempt's target move is <= fF / 2 (otherwise it disarms until a landing is within H + fF again); no "not growing" fallback (r10).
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
  const FUND_D = 1_000_000n * 72_000n; // POS_SCALE * SLOTS_PER_8H: the funding carry denominator
  /** independent TS re-implementation of the spec formula (specs/feed-relay.md "Lean design" + "Funding carry and crank gate") incl.
   *  r1 fixes (decay-aware average premium, carry) and the r2 fixes (FULL carry netted by sign and kept up to capHold whole units;
   *  cap gate until maxStaleness - max(1, maxStaleness/8) since fix round 3). Signed amounts are plain BigInts here (longs pay = positive), unlike the runtime's pairs.
   *  Returns [fundSign, fundE6, rate, carryOut, owedWhole, rateSign, need, held, carrySignOut, accrual, trackLim, fits, pCap, capHold, holdDt]. */
  function expectFund(a: { oldP: bigint; prem: bigint; fundingCfg: bigint; mult: bigint; dt: bigint; maxMove: bigint; diff: bigint; empty: boolean; carry?: bigint; carrySign?: number; maxStal?: bigint; minFundDt?: bigint; priceUnchanged?: boolean; dist?: bigint }): [number, bigint, bigint, bigint, bigint, number, bigint, boolean, number, bigint, boolean, boolean, bigint, bigint, bigint, boolean] {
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
    // fix round 8: trackLim from the price plan (Lean `pricePlanU`) at the source distance `dist` (callers without it: dist = the step taken)
    const trackLim = planOf(a.oldP, a.dist ?? a.diff, maxAllowed, pCap, oW, a.dt === 1n && a.maxMove > 1n && !a.empty).trackLim;
    const maxFull = (a.oldP * a.maxMove) / 10_000n, dtNext = dtCap < 720_000n ? dtCap + 1n : dtCap, fits = (a.oldP * (cap * dtNext)) / FUND_D <= maxFull >> 1n;
    // fix round 7: the no-op hold needs capHold > 0; H2: a crank paying 0 while whole units are owed is held inside the band; G10: a halved
    // crank one half-clamp room away is held (it lands a slot later with the full clamp)
    const noopHeld = a.dt < holdDt && (a.priceUnchanged ?? false) && f === 0n && o !== 0n && capHold > 0n;   // only while funding is owed (netted carry != 0)
    const capHeld = a.dt < holdDt && !trackLim && fits && pCap < 256n && capHold > 0n && ((rem > 0n && pCap <= rem && pCap < need) || (f === 0n && oW > 0n));
    const halvedHeld = a.dt === 1n && a.maxMove > 1n && !a.empty && a.dt < holdDt && ((pCap < rem ? pCap : rem) < need || trackLim);
    // fix round 9 (council r9 #1): ONE hold-distance rule on every hold path at dt >= 1: held only while the target is < ceil(5 bp) from the mark,
    // or through the far tracking hold (`farTrack`)
    const nearHd = (a.dist ?? a.diff) < (a.oldP * 5n + 9_999n) / 10_000n || farTrack(a.oldP, (a.dist ?? a.diff), maxAllowed, (a.oldP * a.maxMove) / 10_000n, a.dt === 1n && a.maxMove > 1n && !a.empty, trackLim);   // fix round 9b: + the bounded far tracking hold
    const held = nearHd && ((a.dt < (a.minFundDt ?? 1n) && (a.priceUnchanged ?? false)) || noopHeld || capHeld || halvedHeld);
    return [f === 0n ? 0 : oDir, f, rate, carryOut, oW, sign, need, held, active ? oDir : 0, accr, trackLim, fits, pCap, capHold, holdDt, o !== 0n];
  }

  /** fix round 5: the reserve the relay holds back from the price step, min(pCap, owedWhole, maxAllowed / 2) (Lean `reserveOf`) */
  const reserveOf = (pCap: bigint, oW: bigint, maxA: bigint): bigint => { const r = pCap < oW ? pCap : oW, h = maxA / 2n; return r < h ? r : h; };
  /** fix round 8 (Lean `pricePlanU`): the reserve cut so the reserved step leaves the mark at most the lag budget lc = min(ceil(5 bp), maxAllowed/2)
   *  behind (0 beyond maxAllowed + lc); trackLim = dist >= the hold threshold (halved: the reserved room; else min(ceil(5 bp), room)) */
  const holdCapOf = (p: bigint) => (p * 5n + 9_999n) / 10_000n;
  const planOf = (oldP: bigint, dist: bigint, maxA: bigint, pCap: bigint, oW: bigint, halved: boolean) => {
    const holdCap = holdCapOf(oldP), half = maxA / 2n, lc = holdCap < half ? holdCap : half, r0 = reserveOf(pCap, oW, maxA);
    const r = dist > maxA + lc ? 0n : (r0 < maxA + lc - dist ? r0 : maxA + lc - dist), room = maxA > r ? maxA - r : 0n;
    const thr = halved ? room : (holdCap < room ? holdCap : room);
    return { reserve: r, r0, room, thr, lc, trackLim: dist >= thr, step: dist < room ? dist : room };
  };
  /** fix round 8: the per-attempt tracking bound at mark p (Lean T1R `trk_gate_run_bound`): B = max(min(clamp, ceil(5 bp)), lc + v), lc =
   *  min(ceil(5 bp), clamp / 2) at the FULL clamp, + 1% + 2 atoms for the rounding the run model does not carry (the sim's bNow) */
  const trkB = (p: bigint, maxMove: bigint, v: bigint) => {
    const cl = (p * maxMove) / 10_000n, hc = holdCapOf(p), thr = cl < hc ? cl : hc, lc = hc < cl / 2n ? hc : cl / 2n, b = thr > lc + v ? thr : lc + v;
    return b + b / 100n + 2n;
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
  /** fix round 7: alpha / maxDev (relay EWMA), mult + premBps (rate from Core's premium: the pair opens at exec = mark (1 + premBps/1e4) in 4 fills),
   *  flipAt (attempt at which 7 fills at the opposite side flip the premium's sign), minFundDt, raw (T1S raw-source bound applies: maxDev not binding),
   *  cmp (compare with the Core-alone model: steps), signed (premium flips: the unsigned gap rows do not apply), fast (a source near Core's clamp rate:
   *  under load the keeper reaches the market only every few slots, so the per-attempt move can exceed T1 / T1S's premise 2 v <= one clamp step; the
   *  target / raw bounds are then asserted only on attempts where the premise holds, and vs-core-alone is the binding check; the sim runs V1 / V2 every slot) */
  type Scn = { id: string; name: string; p0: bigint; base: bigint; capField: bigint; maxStal: bigint; maxMove: bigint; path: PathFn; zero?: boolean; qty?: bigint; rev?: boolean;
    alpha?: bigint; maxDev?: bigint; mult?: bigint; premBps?: bigint; flipAt?: number; minFundDt?: bigint; raw?: boolean; cmp?: boolean; signed?: boolean; fast?: boolean };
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
    // ===== fix round 7 (council r7): the relay EWMA (alpha 1..5000 is what LTV v4 accepts; 10000 = pass-through), fast sources, Risk, premium mult, flips
    { id: "E1", name: "Toly terms $100 rate=cap alpha 100 step -3% (r7 veto headline)", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: step(P100, -300n, 100), alpha: 100n, cmp: true },
    { id: "E2", name: "Toly terms $100 rate=cap ms1500 alpha 100 step +3%", p0: P100, base: 500n, capField: 5n, maxStal: 1500n, maxMove: 5n, path: step(P100, 300n, 100), alpha: 100n, cmp: true },
    { id: "E3", name: "Toly terms $100 rate=cap alpha 100 -2%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -2_222n), alpha: 100n, raw: true, cmp: true },
    { id: "E4", name: "Toly terms $100 rate=cap alpha 1000 -9%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n), alpha: 1_000n, raw: true, cmp: true },
    { id: "E5", name: "Toly terms $100 rate=cap alpha 5000 maxDev 10 -9%/h (launcher minimum maxDev)", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n), alpha: 5_000n, maxDev: 10n, raw: true, cmp: true },
    { id: "E6", name: "$1.37 mm100 cap1% ms1500 rate=cap alpha 5000 -9%/h", p0: 1_370_000n, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: trend(1_370_000n, -10_000n), alpha: 5_000n, raw: true, cmp: true },
    { id: "E7", name: "Toly terms $100 rate=cap alpha 10000 (pass-through) -9%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n), alpha: 10_000n, raw: true, cmp: true },
    { id: "V1", name: "$100 mm5 rate 0 source -2.3bp/slot (odd maxMove: an every-slot relay vs a cadence-2 keeper)", p0: P100, base: 0n, capField: 5n, maxStal: 300n, maxMove: 5n, path: geo(P100, -230n), raw: true, cmp: true, fast: true },
    { id: "V2", name: "$100 mm3 cap1% ms1500 rate=cap source -1.4bp/slot", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 3n, path: geo(P100, -140n), raw: true, cmp: true, fast: true },
    { id: "R1", name: "r7 Risk $1.37 mm4 cap25bps ms1000 rate=cap -9%/h", p0: 1_370_000n, base: 2_500n, capField: 25n, maxStal: 1000n, maxMove: 4n, path: trend(1_370_000n, -10_000n), raw: true },
    { id: "M1", name: "$100 premium funding mult 5000 (base 0, open +4 bp off mark) cap1% +-1bp walk", p0: P100, base: 0n, capField: 100n, maxStal: 300n, maxMove: 5n, path: walk(P100, 1n, 7n), mult: 5_000n, premBps: 4n, raw: true },
    { id: "M2", name: "$100 premium funding mult 20000 (base 0, open +4 bp off mark) cap1% -9%/h alpha 1000", p0: P100, base: 0n, capField: 100n, maxStal: 300n, maxMove: 5n, path: trend(P100, -10_000n), mult: 20_000n, premBps: 4n, alpha: 1_000n, raw: true },
    { id: "S1", name: "$100 premium funding mult 10000, premium sign flipped mid-run (shorts pay after), +-1bp walk", p0: P100, base: 0n, capField: 100n, maxStal: 300n, maxMove: 5n, path: walk(P100, 1n, 99n), mult: 10_000n, premBps: 4n, flipAt: Math.floor(ATT / 2), signed: true },
    { id: "X1", name: "launcher extreme mm100 ms300 $100 rate=cap alpha 5000 -9%/h", p0: P100, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 100n, path: trend(P100, -10_000n), alpha: 5_000n, raw: true, cmp: true },
    { id: "X2", name: "launcher extreme mm2 ms1500 cap1% $100 mult 20000 premium alpha 5000 -9%/h", p0: P100, base: 0n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: trend(P100, -10_000n), mult: 20_000n, premBps: 4n, alpha: 5_000n, raw: true },
    { id: "X3", name: "launcher extreme minFundDt 600 ms1500 $1 rate=cap flat", p0: 1_000_000n, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 5n, path: flat(1_000_000n), minFundDt: 600n },
    // ===== fix round 8 (council r8): a source at Core's own speed limit (r8 Risk: the reserve drifted the mark 7.3 bp behind and growing), small
    // alphas, the launcher's widest clamp without an EWMA, and a step where maxDev binds
    { id: "G4L", name: "r8 Risk mm2 cap1% ms1500 rate=cap source -1bp/slot (Core's speed limit)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: geo(P100, -100n), raw: true, cmp: true, fast: true },
    { id: "A10", name: "Toly terms $100 rate=cap alpha 10 -2%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: trend(P100, -2_222n), alpha: 10n, raw: true, cmp: true },
    { id: "X4", name: "launcher extreme mm100 cap5bps ms300 $100 rate=cap alpha 0 -9%/h", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 100n, path: trend(P100, -10_000n), raw: true, cmp: true },
    { id: "E8", name: "Toly terms $100 rate=cap alpha 100 maxDev 500 step -8% (maxDev binds)", p0: P100, base: 500n, capField: 5n, maxStal: 300n, maxMove: 5n, path: step(P100, -800n, 100), alpha: 100n, cmp: true, fast: true },   // maxDev 500 x alpha 100: the EWMA target moves 5 bp a slot = one clamp step, outside T1R's 2v <= clamp (Core alone too): vs-core-alone binds
    // ===== fix round 9 (council r9 #1 / #5 / #6): mm100 rate=cap fast trends (the r9 halved hold left the mark up to 49 bp behind), rising rows,
    // the rising speed limit at mm2, and the hold horizon (launcher hand-off: a full hold left 15-75 s before Core's Op 14 window)
    { id: "FT10", name: "r9 Attacker mm100 cap1% ms1500 $100 rate=cap -10bp/slot for 1500 slots", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, -1_000n, 1500), raw: true, cmp: true },
    { id: "FT20", name: "mm100 cap1% ms1500 $100 rate=cap -20bp/slot for 1000 slots", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, -2_000n, 1000), raw: true, cmp: true },
    { id: "FT45", name: "mm100 cap1% ms1500 $100 rate=cap -45bp/slot for 500 slots", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, -4_500n, 500), raw: true, cmp: true, fast: true },
    { id: "FR10", name: "mm100 cap1% ms1500 $100 rate=cap +10bp/slot for 1500 slots (rising)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, 1_000n, 1500), raw: true, cmp: true },
    { id: "FR45", name: "mm100 cap1% ms1500 $100 rate=cap +45bp/slot for 500 slots (rising)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 100n, path: geoN(P100, 4_500n, 500), raw: true, cmp: true, fast: true },
    { id: "RS2", name: "r9 Risk mm2 cap1% ms1500 $100 rate=cap +1bp/slot (rising speed limit)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: geo(P100, 100n), raw: true, cmp: true, fast: true },
    { id: "HZ1", name: "hand-off $0.035 mm5 cap1% ms300 rate=cap flat (G = 206 > horizon 150)", p0: 35_000n, base: 10_000n, capField: 100n, maxStal: 300n, maxMove: 5n, path: flat(35_000n) },
    // fix round 9b: the far regime deterministically: a -20 bp step puts the source beyond H, then -2.3 bp/slot (faster than Core's 2 bp dt = 1
    // half clamp at maxMove 5): the bounded far tracking hold must bring the mark back within H + one full clamp (r9 G2/G3 c30ead9e: once beyond
    // H the mark fell to Core alone's speed, 717 bp behind)
    { id: "V1F", name: "$100 mm5 rate 0 step -20 bp then -2.3bp/slot (far regime: the bounded far tracking hold)", p0: P100, base: 0n, capField: 5n, maxStal: 300n, maxMove: 5n, path: (k) => (k < 30 ? P100 : geo((P100 * 9_980n) / 10_000n, -230n)(k - 30)), raw: true, cmp: true, fast: true },
    // fix round 10 (council r10 #1, #2): the seats' traces, named. `rev` = a stated counter-example to "relay lag <= Core-alone lag + H" (must
    // show the excess); every other check of the row still applies (vs-core-alone, the r7 raw comparison, is off on them: it is the same kind
    // of statement)
    { id: "REV5", name: "r10 Attacker $100 mm5 rate 0 mean-reverting jumps <= 25 bp (seed 1)", p0: P100, base: 0n, capField: 5n, maxStal: 1500n, maxMove: 5n, path: jp(P100, 250n, 50n, 1n), raw: true, rev: true },
    { id: "REV3", name: "r10 Attacker $100 mm3 cap1% rate=cap mean-reverting jumps <= 25 bp (seed 1)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 3n, path: jp(P100, 250n, 50n, 1n), raw: true, rev: true },
    { id: "ZZ11", name: "r10 Risk $100 mm11 cap1% rate=cap zigzag -5.5 bp/slot, half period 60", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 11n, path: zig(P100, -55_001n, 60), raw: true, rev: true },
    { id: "TINY", name: "r10 Risk 1000 atoms mm10 cap1% rate=cap zigzag 1 atom/slot, half period 37 (H = 1 atom = 10 bp)", p0: 1_000n, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 10n, path: zig(1_000n, 1n, 37), raw: true, rev: true },
    { id: "REVL", name: "$100 mm5 rate 0 -2.3bp/slot for 1000 slots, then back 13% of the fall (to about Core alone's mark)", p0: P100, base: 0n, capField: 5n, maxStal: 300n, maxMove: 5n, path: revert(P100, -230n, 1000, 130n), raw: true, rev: true },
    // SELF-ATTACK r10: sources inside FARB's premise (every slot |v| <= fF/2), in the far scope
    { id: "SAW5", name: "SA10 $100 mm5 cap1% rate=cap walk |v| <= 2.5 bp every slot (seed 1)", p0: P100, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 5n, path: jp(P100, 25n, 0n, 1n), raw: true },
    { id: "SAW3", name: "SA10 $100 mm3 rate 0 walk |v| <= 1.5 bp every slot (seed 2)", p0: P100, base: 0n, capField: 5n, maxStal: 300n, maxMove: 3n, path: jp(P100, 15n, 0n, 2n), raw: true },
    { id: "SAL5", name: "SA10 $100 mm5 rate 0 -2.5 bp/slot geometric (FARB edge, far hold every other slot)", p0: P100, base: 0n, capField: 5n, maxStal: 300n, maxMove: 5n, path: geo(P100, -249n), raw: true },
    { id: "FEDGE", name: "r10 Risk $0.137 mm2 cap1% rate=cap +14 atoms/slot (the far bound's premise edge)", p0: 137_000n, base: 10_000n, capField: 100n, maxStal: 1500n, maxMove: 2n, path: (k) => 137_000n + 14n * BigInt(k), raw: true },
  ];
  const only = process.env.LONG_ONLY?.split(",");
  const scns = only ? all.filter((x) => only.includes(x.id)) : all;

  /** sequential setup (RegisterSource indexes the shared root), parallel run: returns the scenario's keeper loop */
  async function setupScn(sc: Scn) {
    const fcfg = packFund(0n, sc.base, sc.capField), mult = sc.mult ?? 10_000n, alpha = sc.alpha ?? 0n, maxDev = sc.maxDev ?? 500n, minFD = sc.minFundDt ?? 1n;
    // Core requires mmBps > 5 slots of maxMove + the liquidation fee (createMarket): maxMove 100 needs mmBps 600 (im 1200)
    const m = await relay1Market({ fundingCfg: fcfg, mult, minFundDt: minFD, initPrice: sc.p0, srcPrice: sc.p0 + 10n, maxStaleness: sc.maxStal, maxMove: sc.maxMove, alpha, maxDev, mmBps: 5n * sc.maxMove + 50n > 250n ? 5n * sc.maxMove + 100n : undefined });
    await send(m.ixs, m.signers); await send([crankR(m)], []);   // empty market: first crank snaps
    const pr = await newPair(), Q = sc.qty ?? SEND_FUND_Q;
    const openAt = async (bps: bigint, q: bigint) => { const mk = parseMarket(await acct(m.MKT)).markPrice;
      await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: q, ...(bps === 0n ? {} : { execPrice: (mk * (10_000n + bps)) / 10_000n }) })], [pr.a, pr.b]); };
    if (sc.premBps) { for (let j = 0; j < 4; j++) await openAt(sc.premBps, Q / 4n); }   // Core's premiumEwma moves on fee-charging opens off the mark
    else await openAt(0n, Q);
    const holdDt = holdSlots(sc.maxStal), capE6 = sc.capField * 100n;
    let pre = await acct(m.MKT), pm = parseMarket(pre), cB = parseRelayCfg(await acct(m.CFG));
    const c0 = cB.fundCarry, cum0 = cB.cumFundE6, start = pm.lastOracleSlot, startSlot = await slotNow();
    let srcStale = 0, landed = 0, refused = 0, sumAccr = 0n, dropped = 0n, grow = 0n, growRelay = 0n, growZero = 0n, growNoRoom = 0n, maxLag = 0n, maxGap = 0n, lastTry = startSlot, lastLand = start;
    // fix round 6: per-landing unpaid units by kind, the largest, no-op landings, holds the new gate never makes, and the tracking lag
    const loss = { cut: 0n, trk: 0n, hb: 0n, fit: 0n, big: 0n, cap0: 0n, zero: 0n, halved: 0n, gated: 0n }; let maxG = 0n, lossyLandings = 0, noopLand = 0, badHold = "", nBadHold = 0;
    let prevTarget = sc.p0 + 10n, vObs = 0n, lagExcess = -(1n << 62n), lagBpMax = 0n, lagBad = "";
    // fix round 7: signed funding (premium flips), the EWMA per attempt, the raw-source lag, the Core-alone model, zero-pay landings
    const sv = (d: number, x: bigint) => (d === 0 ? x : -x);
    let sPaid = 0n, sAccr = 0n, sDrop = 0n, c0s = sv(cB.carrySign, cB.fundCarry), flipped = 0;
    let prevRaw = sc.p0 + 10n, vRaw = 0n, ewmaBad = "", nEwma = 0, nEwmaBad = 0, rawExcess = -(1n << 62n), rawBpMax = 0n, rawBpSum = 0n, nRaw = 0, rawBad = "";
    let cEw = cB.ewmaPrice > 0n ? cB.ewmaPrice : pm.markPrice, cMark = pm.markPrice, cLast = pm.lastOracleSlot, cBpMax = 0n, cBpSum = 0n, cmpExcess = -(1n << 62n), cmpBad = "", cMax = 0n;
    // fix round 9: holds far from the target, holds past the horizon, T1H (sticky premise: the target moves <= Core's dt = 1 half clamp) and T1H-C
    let vFarMax = 0n, lagM1 = 1n << 62n, lagM2 = 1n << 62n, nFarOut = 0;
    let nFarHold = 0, nFar = 0, farExcess = -(1n << 62n), farBad = "";
    let curI = 0, farHold = 0, farTxt = "", hzOver = 0, hzTxt = "", inH = true, hOff = "", nH = 0, hExcess = -(1n << 62n), hBad = "", vcH = -(1n << 62n), vcHBad = "", prevTryA = startSlot, gapA = 1n;
    let zeroPay = 0, zeroPayTxt = "", heldBad = "", outPrem = 0, vNow = 0n, nHoldExact = 0, nHoldBad = 0, holdExactBad = "";
    // fix round 10: T1H-C inside the premise (vcH / vcHBad), the same inequality outside it (vcO), and FARB (armed state, its largest move)
    let saFarH = 0, saHeldArmed = 0, saEx0 = -(1n << 62n), saEx0Held = -(1n << 62n), saEx0Txt = "";
    let vcO = -(1n << 62n), vcOBad = "", vcOAt = -1, nO = 0, fArm = true, fV = 0n, nFB = 0, fbEx = -(1n << 62n), fbBad = "", fbDis = 0;
    return async () => {
    let exactBad = "", reserveBad = "", nExact = 0, nReserve = 0;
    /** T1S (`trk_raw_bound`): the mark within one clamp step C + the EWMA lag L of the RAW source (slack 2 v for slots the keeper misses), and
     *  never more than one clamp step worse than Core alone with the same EWMA at the same attempts */
    const rawLagCheck = (i: number, what: string, mark: bigint, raw: bigint, C: bigint, L: bigint) => {
      // fix round 8 (r8 #2): the bounds are taken at the CURRENT mark (the r8 check kept the run's largest clamp step cMax, loose on a falling
      // price): raw lag <= B(v_target) + L + 2 v_raw (T1S with the round-8 B), and vs Core alone <= Core's lag + one current clamp step + 2 v
      cMax = trkB(mark, sc.maxMove, vObs); const cNow = C + C / 100n + 2n;
      const rl = mark > raw ? mark - raw : raw - mark, ex = rl - (cMax + L + 2n * vRaw); if (ex > rawExcess) rawExcess = ex;
      const bp = (rl * 10_000_000n) / (raw > 0n ? raw : 1n); if (bp > rawBpMax) rawBpMax = bp; rawBpSum += bp; nRaw++;
      // fast rows: T1S's premise for this attempt, 2 x this attempt's source move <= the clamp step at the CURRENT mark (an attempt after a slot the
      // keeper missed moves the source two slots' worth and is out of the premise)
      // fix round 9b: and T1R's premise (v <= Core's dt = 1 half clamp); a faster target is judged by far-regime-bound / vs-core-alone-h
      const prem = (!sc.fast || 2n * vNow <= C) && t1rPrem(mark); if (!prem) outPrem++;
      // fix round 9b: the far regime (2 half < full and half < H: the bounded far tracking hold): even a target faster than Core's dt = 1 half clamp
      // (Core alone's lag then grows without bound) is followed within H + one full clamp + 2 v (+ L, + v after a missed slot)
      // v here is the largest per-attempt move that is not a jump (2 v <= full clamp); after a jump the lag may exceed the bound but must
      // not grow: beyond it, the lag two attempts later is no larger (+ v after a missed slot), since a hold + a full-clamp landing gain fF - 2 v
      { const full = (mark * sc.maxMove) / 10_000n, fH = (mark * (sc.maxMove >> 1n)) / 10_000n, hN = holdCapOf(mark);
        if (2n * vNow <= full && vNow > vFarMax) vFarMax = vNow;
        if (sc.raw && sc.maxMove > 1n && 2n * fH < full && fH < hN && 2n * vNow <= full) {
          nFar++; const fb = hN + full + 2n * vFarMax + L + (gapA > 1n ? vNow : 0n) + hN / 100n + 2n, fx = rl - fb; if (fx > farExcess) farExcess = fx;
          if (fx > 0n && rl > lagM2 + (gapA > 1n ? vNow : 0n) + 2n) farBad ||= `attempt ${i} (${what}): mark ${mark} is ${rl} atoms from the raw source > H ${hN} + full clamp ${full} + 2 v ${2n * vFarMax} + L ${L}, and grew from ${lagM2} two attempts earlier`;
          if (fx > 0n) nFarOut++;
        }
        if (2n * vNow > full) { lagM1 = 1n << 62n; lagM2 = 1n << 62n; } else { lagM2 = lagM1; lagM1 = rl; } }   // a jump starts a new excursion
      if (sc.raw && prem && ex > 0n) rawBad ||= `attempt ${i} (${what}): mark ${mark} is ${rl} atoms from the raw source ${raw} > B ${cMax} + L ${L} + 2 v ${2n * vRaw}`;
      const crl = cMark > raw ? cMark - raw : raw - cMark, cbp = (crl * 10_000_000n) / (raw > 0n ? raw : 1n); if (cbp > cBpMax) cBpMax = cbp; cBpSum += cbp;
      const cx = rl - (crl + cNow + 2n * vRaw); if (cx > cmpExcess) cmpExcess = cx;
      if (sc.cmp && cx > 0n) cmpBad ||= `attempt ${i} (${what}): relay mark ${mark} is ${rl} atoms from the raw source, Core alone ${cMark} is ${crl} (+ C ${cNow} + 2 v ${2n * vRaw})`;
    };
    /** fix round 9: T1H (mark within H of the target while the target moves no faster than Core's dt = 1 half clamp; + v when the keeper missed
     *  a slot) and T1H-C (relay lag <= Core-alone lag + H + 2 v), at the mark after this attempt */
    /** fix round 9 (council r9 #5): T1R is asserted where its premise holds: 2 v <= the full clamp and v <= Core's dt = 1 half clamp (the r9
     *  G10 dt = 1 hold let rows outside it pass; with one hold distance a far dt = 1 crank lands with the half clamp, as Core alone does, and those
     *  rows (E1 / E2: the EWMA moves 3 bp a slot at maxMove 5) are judged by vs-core-alone / vs-core-alone-h) */
    const t1rPrem0 = (mark: bigint) => { const full = (mark * sc.maxMove) / 10_000n, fH = (mark * (sc.maxMove > 1n ? sc.maxMove >> 1n : sc.maxMove)) / 10_000n; return 2n * vObs <= full && vObs <= fH; };
    // fix round 10 (r10 #2): T1R is a run statement: its premise must hold on EVERY slot from the start, so once it fails it stays off for the
    // row (r10: FEDGE / RS2 came back into it as the mark rose, where the run had already left T1R's invariant)
    let t1rOn = true, t1rOffAt = -1;
    const t1rPrem = (mark: bigint) => { if (t1rOn && !t1rPrem0(mark)) { t1rOn = false; t1rOffAt = curI; } return t1rOn; };
    const hCheck = (i: number, what: string, mark: bigint, tgt: bigint, vS: bigint, cTgt: bigint) => {
      const lag = mark > tgt ? mark - tgt : tgt - mark, fH = (mark * (sc.maxMove > 1n ? sc.maxMove >> 1n : sc.maxMove)) / 10_000n, hN = holdCapOf(mark), hNow = hN + hN / 100n + 2n, sl = gapA > 1n ? vS : 0n;
      // fix round 10: T1H also needs the run to START within H of the target (xPrev := attempt 0's target): a row whose setup mark is
      // further (TINY: 1010 vs 1001 at H = 1) is outside the premise from attempt 0
      if (inH && i === 0) { const d0 = hStart > tgt ? hStart - tgt : tgt - hStart, h0 = holdCapOf(hStart); if (d0 > h0) { inH = false; hOff = ` (premise off from attempt 0: the starting mark ${hStart} is ${d0} atoms from the target ${tgt} > H ${h0})`; } }
      if (inH && i > 0 && vS > fH) { inH = false; hOff = ` (premise off from attempt ${i}: target move ${vS} > Core's dt = 1 half clamp ${fH})`; }
      if (inH) { nH++; const ex = lag - (hNow + sl); if (ex > hExcess) hExcess = ex; if (ex > 0n) hBad ||= `attempt ${i} (${what}): mark ${mark} is ${lag} atoms from the target ${tgt} > H ${hN} (+1% +2${sl ? ` + v ${sl}: missed slot` : ""})`; }
      // fix round 10: T1H-C exactly (no + 2 v): relay lag <= Core-alone lag + H (+1% +2, + v after a missed slot); inside the premise on every row,
      // outside it only REPORTED (vs-core-alone-h-out NOTE); a `rev` row must show the excess outside it (vs-core-alone-h-counter)
      const cl = cMark > cTgt ? cMark - cTgt : cTgt - cMark, cx = lag - (cl + hNow + sl);
      if (inH) { if (cx > vcH) vcH = cx; if (cx > 0n) vcHBad ||= `attempt ${i} (${what}): relay mark ${mark} is ${lag} atoms from its target ${tgt}, Core alone ${cMark} is ${cl} from ${cTgt} (+ H ${hNow}${sl ? ` + v ${sl}` : ""})`; }
      else { nO++; if (cx > vcO) { vcO = cx; vcOAt = i; } if (cx > 0n && !sc.rev) vcOBad ||= `attempt ${i} (${what}, outside T1H's premise): relay mark ${mark} is ${lag} atoms from its target ${tgt}, Core alone ${cMark} is ${cl} from ${cTgt} (+ H ${hNow}${sl ? ` + v ${sl}` : ""})`; }
      // fix round 10 (council r10 #2): FARB at this attempt (the target-side far-regime statement; see the header)
      { const full = (mark * sc.maxMove) / 10_000n, scope = sc.maxMove > 1n && 2n * fH < full && fH < hN, prem = fArm && scope && 2n * vS <= full, rnd = (hN + full) / 100n + 2n;
        const held = what.startsWith("held");
        if (prem) { if (vS > fV) fV = vS; { const e0 = lag - (hN + full + (held ? fV : 0n)); if (held) { saHeldArmed++; if (lag > hN) saFarH++; if (e0 > saEx0Held) saEx0Held = e0; } if (e0 > saEx0) { saEx0 = e0; saEx0Txt = `attempt ${i} (${what}) lag ${lag} H ${hN} fF ${full} fV ${fV}`; } } nFB++; const fb = hN + full + (held ? fV : 0n) + rnd, ex = lag - fb; if (ex > fbEx) fbEx = ex;
          if (ex > 0n) fbBad ||= `attempt ${i} (${what}): mark ${mark} is ${lag} atoms from the target ${tgt} > H ${hN} + full clamp ${full}${held ? ` + v ${fV}` : ""} (+${rnd} rounding), armed`; }
        else { if (fArm) fbDis++; fArm = false; fV = 0n; }
        if (!prem && !held && scope && 2n * vS <= full && lag <= hN + full) { fArm = true; fV = 0n; } }
    };
    const hStart = pm.markPrice;
    for (let i = 0; i < ATT; i++) {
      curI = i;
      await waitUntilSlot(lastTry + 1n);
      if (sc.flipAt !== undefined && i === sc.flipAt) { for (let j = 0; j < 7; j++) { try { await openAt(-(sc.premBps ?? 4n), Q / 4n); flipped++; } catch { /* a fill refused by margin: the premium still moves on the others */ } } pre = await acct(m.MKT); pm = parseMarket(pre); }
      lastTry = await slotNow(); gapA = lastTry - prevTryA; prevTryA = lastTry;
      const raw = sc.path(Number(lastTry - startSlot));
      await writeSource(m.srcK.publicKey, raw);
      const vR = raw > prevRaw ? raw - prevRaw : prevRaw - raw; if (vR > vRaw) vRaw = vR; prevRaw = raw; vNow = vR;
      // Core alone (Toly's OracleAdapter updating every attempt with the same EWMA): blend once, then Core's clamp (halved at a 1-slot gap)
      { cEw = smoothTS(cEw, raw, alpha, maxDev); const g = lastTry - cLast, eff = g === 1n && sc.maxMove > 1n ? sc.maxMove >> 1n : sc.maxMove, cl = (cMark * eff) / 10_000n;
        cMark = cEw > cMark ? (cEw - cMark < cl ? cEw : cMark + cl) : (cMark - cEw < cl ? cEw : cMark - cl); cLast = lastTry; }
      const cfgBB = Buffer.from(await acct(m.CFG)), eB = parseRelayCfg(cfgBB), mBB = await acct(m.MKT);
      let held = false, sig = "";
      try { sig = await send([crankR(m)], []); } catch (e: any) {
        const msg = `${e?.message} ${(e?.logs ?? []).join(" ")}`;
        if (/custom program error: 0x7e\b/i.test(msg)) continue;
        if (/custom program error: 0x12c\b/i.test(msg)) { srcStale++; continue; }   // the source's wall-clock publishTime ran ahead of the cluster clock (load): the next attempt rewrites it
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
      const vStep = target > prevTarget ? target - prevTarget : prevTarget - target; if (vStep > vObs) vObs = vStep; prevTarget = target;
      const Lr = ewmaLagAtoms(alpha, vRaw);
      if (held) {
        {
          refused++;
          // the crank ran at a slot >= lastTry, so its gap is >= dtLo. With dtLo >= 2 it was not halved, and with the source away from the
          // mark the price moves (room >= maxAllowed / 2 > 0): only the hold term can refuse it, and that term needs !trackLim, fits and
          // pCap < 256, each monotone in dt. A refusal with dist >= one full clamp step, 2 pCap(dtLo + 1) > maxFull or pCap(dtLo) >= 256 is one
          // the round-6 gate never makes (the r6 gate makes thousands).
          const dtLo = lastTry - pm.lastOracleSlot, maxFull = (pm.markPrice * pm.maxMoveBps) / 10_000n, dist = target > pm.markPrice ? target - pm.markPrice : pm.markPrice - target;
          const pc = (d: bigint) => (pm.markPrice * capE6 * (d < 720_000n ? d : 720_000n)) / FUND_D;
          // fix round 8: at the full clamp the hold threshold is min(clamp - reserve, ceil(5 bp)), so a source min(clamp, ceil(5 bp)) away is never held
          const hcF = holdCapOf(pm.markPrice), thrF = maxFull < hcF ? maxFull : hcF;
          if (dtLo >= 2n && dist > 0n && maxFull >= 2n && (dist >= thrF || 2n * pc(dtLo + 1n) > maxFull || pc(dtLo) >= 256n)) {
            nBadHold++; badHold ||= `attempt ${i} dt >= ${dtLo}: refused with the source ${dist} atoms away (hold threshold <= min(full clamp ${maxFull}, 5 bp ${hcF})), 2 pCap(dt+1) ${2n * pc(dtLo + 1n)}, pCap ${pc(dtLo)}`;
          }
          const bH = trkB(pm.markPrice, pm.maxMoveBps, vObs), lg = dist, ex = lg - bH; if (ex > lagExcess) lagExcess = ex;
          const bp = (lg * 10_000n) / (target > 0n ? target : 1n); if (bp > lagBpMax) lagBpMax = bp;
          if (ex > vObs && t1rPrem(pm.markPrice)) lagBad ||= `attempt ${i} (held): mark ${pm.markPrice} is ${lg} atoms from the target ${target} > B ${bH} + the largest per-attempt source move ${vObs}`;
          rawLagCheck(i, "held", pm.markPrice, raw, maxFull, Lr);
          hCheck(i, "held", pm.markPrice, target, vStep, alpha > 0n ? cEw : raw);
          if (!sig && dtLo >= 2n && dist >= hcF) { farHold++; farTxt ||= `attempt ${i} dt >= ${dtLo}: held with the target ${dist} atoms away >= H ${hcF}`; }
          if (!sig && dtLo >= holdDt) { hzOver++; hzTxt ||= `attempt ${i}: held at gap >= ${dtLo} >= horizon ${holdDt}`; }
          if (sig) {   // fix7 (mutants NoRoom, NoopNoPu): every HOLD is one the formula holds, re-derived at the hold's own gap (its tx slot) with
            // the step the crank would have taken (min(dist, maxAllowed - reserve)); the EVT_HOLD log's target / dt / need / fundE6 must match
            nHoldExact++;
            const tx = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
            const hl = (tx?.meta?.logMessages ?? []).find((l) => /Program log: 0x7f, /.test(l));
            const hv = hl ? hl.replace(/^.*Program log: /, "").split(", ").map((x) => BigInt(x.trim())) : [];
            const dtH = BigInt(tx?.slot ?? 0) - pm.lastOracleSlot;
            // fix round 9 (G15 / G16): at its exact gap, a hold at dt >= 1 has the target < H away, and no hold is at or past the horizon
            const farT = dtH === 1n && farTrack(pm.markPrice, dist, (pm.markPrice * (pm.maxMoveBps > 1n ? pm.maxMoveBps >> 1n : pm.maxMoveBps)) / 10_000n, maxFull, pm.maxMoveBps > 1n, true);
            if (farT) nFarHold++;
            if (dtH >= 1n && dist >= hcF && !farT) { farHold++; farTxt ||= `attempt ${i} slot ${tx?.slot}: held at dt ${dtH} with the target ${dist} atoms away >= H ${hcF}`; }
            if (dtH >= holdDt) { hzOver++; hzTxt ||= `attempt ${i} slot ${tx?.slot}: held at gap ${dtH} >= horizon ${holdDt}`; }
            // fix round 8 (r8 #3, mutant dtnext0): the hold band at the hold's EXACT gap (its tx slot), from Core's terms alone (no formula mirror):
            // a hold at dt with 2 pCap(dt + 1) > the full clamp (the next slot would not fit) or pCap(dt) >= 256 is outside it
            if (dtH >= 2n && maxFull >= 2n && (2n * pc(dtH + 1n) > maxFull || pc(dtH) >= 256n)) {
              nBadHold++; badHold ||= `attempt ${i} slot ${tx?.slot}: held at exact dt ${dtH} with 2 pCap(dt+1) ${2n * pc(dtH + 1n)} > full clamp ${maxFull} or pCap ${pc(dtH)} >= 256`;
            }
            const base = { oldP: pm.markPrice, prem: premOf(pre), fundingCfg: fcfg, mult, dt: dtH, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign, minFundDt: minFD };
            const e0 = expectFund({ ...base, diff: 0n, priceUnchanged: true });
            const effH = dtH === 1n && pm.maxMoveBps > 1n ? pm.maxMoveBps >> 1n : pm.maxMoveBps, maxAH = (pm.markPrice * effH) / 10_000n;
            const plH = planOf(pm.markPrice, dist, maxAH, e0[12], e0[4], dtH === 1n && pm.maxMoveBps > 1n), resH = plH.reserve, roomH = plH.room, distH = dist, stepH = plH.step;
            const eH = expectFund({ ...base, diff: stepH, dist, priceUnchanged: stepH === 0n });
            if (hv.length !== 5 || hv[1] !== target || hv[2] !== dtH || !eH[7] || hv[3] !== eH[6] || hv[4] !== eH[1]) {
              nHoldBad++; holdExactBad ||= `attempt ${i} slot ${tx?.slot}: held at dt ${dtH} (log ${hl ?? "none"}), target ${target}, dist ${distH}, room ${roomH} (reserve ${resH}), step ${stepH}: formula says held ${eH[7]}, need ${eH[6]}, fundE6 ${eH[1]}`;
            }
          }
          continue;
        }
      }
      landed++;
      const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG)), dt = post.lastOracleSlot - pm.lastOracleSlot;
      const diff = post.markPrice > pm.markPrice ? post.markPrice - pm.markPrice : pm.markPrice - post.markPrice, distT = target > pm.markPrice ? target - pm.markPrice : pm.markPrice - target;
      const [fSign, f, rate, carryOut, oW, rSign, need, heldF, dirOut, accr, trackLim, fits, pCapF, capHoldF, holdDtF, owes] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: fcfg, mult, dt, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign, minFundDt: minFD, priceUnchanged: post.markPrice === pm.markPrice, dist: distT });
      const sent = cA.cumFundE6 - cB.cumFundE6;
      sumAccr += accr; if (dt > maxGap) maxGap = dt; lastLand = post.lastOracleSlot;
      nExact++; if (sent !== f || cA.fundCarry !== carryOut || cA.carrySign !== dirOut || heldF) exactBad ||= `crank ${i} dt ${dt}: sent ${sent} vs ${f}, carry ${cA.fundCarry} vs ${carryOut}, formula says held ${heldF}`;
      sPaid += sv(fSign, sent); sAccr += sv(rSign, accr);
      // G12 (round 7): inside the band (before holdDt, source within one reserved step, next slot fits, < 256 units, capHold > 0) no landing pays 0 while whole units are owed
      if (sent === 0n && oW > 0n && dt < holdDtF && !trackLim && fits && pCapF < 256n && capHoldF > 0n) { zeroPay++; zeroPayTxt ||= `crank ${i} dt ${dt}: paid 0 with ${oW} whole unit(s) owed, pCap ${pCapF}`; }
      // the reserved step: mark = oldP -+ min(|target - oldP|, maxAllowed - min(reserve, maxAllowed)), reserve = min(pCap, owedWhole)
      const eff = dt === 1n && pm.maxMoveBps > 1n ? pm.maxMoveBps >> 1n : pm.maxMoveBps, maxA = (pm.markPrice * eff) / 10_000n;
      // fix round 8: the reserve from the price plan (cut to the lag budget; 0 beyond maxAllowed + lc)
      const pCap = (pm.markPrice * capE6 * (dt < 720_000n ? dt : 720_000n)) / FUND_D, pl = planOf(pm.markPrice, distT, maxA, pCap, oW, dt === 1n && pm.maxMoveBps > 1n), reserve = pl.reserve;
      const dist = distT, step = pl.step, cutL = pl.reserve < pl.r0, wantNp = target > pm.markPrice ? pm.markPrice + step : (pm.markPrice > step ? pm.markPrice - step : 1n);
      nReserve++; if (post.markPrice !== wantNp) reserveBad ||= `crank ${i} dt ${dt}: mark ${pm.markPrice} -> ${post.markPrice}, want ${wantNp} (target ${target}, maxAllowed ${maxA}, reserve ${reserve})`;
      const fullStep = dist < maxA ? dist : maxA, lag = fullStep > step ? fullStep - step : 0n; if (lag > maxLag) maxLag = lag;
      // per-landing accounting: units this landing could not cover (need - fundE6), and the units dropped (above the carry bound)
      const g = need > sent ? need - sent : 0n; grow += g;
      if (pCap > 0n) { growRelay += g; if (dt < holdDt && (maxA > diff ? maxA - diff : 0n) < pCap) growNoRoom += g; } else growZero += g;
      // fix round 6: which exemption let this landing through (the sim's labels; a gated landing must leave nothing unpaid)
      const halvedL = dt === 1n && pm.maxMoveBps > 1n;
      const kind = cutL ? "cut" : dt >= holdDtF ? "hb" : trackLim ? "trk" : !fits ? "fit" : pCapF >= 256n ? "big" : capHoldF === 0n ? "cap0" : pCapF === 0n ? "zero" : halvedL ? "halved" : "gated";
      // fix round 8: a "cut" landing (the reserve cut below min(pCap, owed, clamp/2) so the price takes Core's budget) carries the units it
      // cannot pay (never drops them: dropped is checked by conservation); it is excluded from the <= 1 unit per landing bound and counted alone
      loss[kind as keyof typeof loss] += g; if (g > maxG && kind !== "cut") maxG = g; if (g > 0n && kind !== "gated" && kind !== "cut") lossyLandings++;
      if (post.markPrice === pm.markPrice && sent === 0n && dt < holdDtF && owes && capHoldF > 0n) noopLand++;   // round 7: the no-op hold needs capHold > 0
      const lg = post.markPrice > target ? post.markPrice - target : target - post.markPrice, cStep = (post.markPrice * pm.maxMoveBps) / 10_000n, bL = trkB(post.markPrice, pm.maxMoveBps, vObs);
      const ex = lg - bL; if (ex > lagExcess) lagExcess = ex;
      const bp = (lg * 10_000n) / (target > 0n ? target : 1n); if (bp > lagBpMax) lagBpMax = bp;
      if (ex > vObs && t1rPrem(post.markPrice)) lagBad ||= `crank ${i} dt ${dt}: mark ${post.markPrice} is ${lg} atoms from the target ${target} > B ${bL} + the largest per-attempt source move ${vObs}`;
      rawLagCheck(i, `landed dt ${dt}`, post.markPrice, raw, cStep, Lr);
      hCheck(i, `landed dt ${dt}`, post.markPrice, target, vStep, alpha > 0n ? cEw : raw);
      const dU = (oW - sent) - carryOut / FUND_D; dropped += dU; sDrop += sv(dirOut, dU);
      pre = await acct(m.MKT); pm = parseMarket(pre); cB = cA;
    }
    const cE = parseRelayCfg(await acct(m.CFG)), paid = cE.cumFundE6 - cum0, formula = (c0 + sumAccr) / FUND_D, gap = formula - paid, span = lastLand - start;
    const bound = holdDt === 0n ? 0n : span / holdDt, carryW = cE.fundCarry / FUND_D;
    const pct = formula === 0n ? "-" : `${Number((paid * 1000n) / formula) / 10}%`;
    const cons = paid * FUND_D + cE.fundCarry + dropped * FUND_D === c0 + sumAccr;
    const consS = sPaid * FUND_D + sv(cE.carrySign, cE.fundCarry) + sDrop * FUND_D === c0s + sAccr;
    const b1000 = (x: bigint) => `${Number(x) / 1000}`;
    const line = `${sc.id} ${sc.name}: ${ATT} attempts over ${lastTry - startSlot} slots, ${landed} landed, ${refused} held (${srcStale} attempts skipped: source clock); paid ${paid} of formula ${formula} (${pct}), gap ${gap} (carry ${carryW} + dropped ${dropped}); unpaid-landing units: relay (pCap>0) ${growRelay}, Core-zero (pCap=0) ${growZero}, no-room ${growNoRoom}; lossy landings ${lossyLandings}; longest gap ${maxGap}; reserve lag <= ${maxLag} atoms; mark-target lag <= ${lagBpMax} bp`;
    if (sc.signed) check(`${sc.id}.conservation-signed`, consS && flipped > 0, `premium flipped at attempt ${sc.flipAt} (${flipped} opposite fills): signed paid*D + signed carry + signed dropped*D == signed carry0 + signed accruals: ${sPaid} * D + ${sv(cE.carrySign, cE.fundCarry)} + ${sDrop} * D == ${c0s} + ${sAccr}`);
    else check(`${sc.id}.conservation`, cons && consS, `paid*D + carry + dropped*D == carry0 + sum accruals: ${paid} * D + ${cE.fundCarry} + ${dropped} * D == ${c0} + ${sumAccr} (signed form too)`);
    check(`${sc.id}.every-landing-exact`, landed > 0 && exactBad === "", `${nExact} landed cranks: fundE6 / carry / direction == the TS formula and none was one the formula holds ${exactBad}`);
    check(`${sc.id}.mark-step-reserved`, landed > 0 && reserveBad === "", `${nReserve} landed cranks: mark moved exactly min(|target - oldP|, maxAllowed - reserve), reserve = the round-8 plan (min(pCap, owedWhole, maxAllowed/2) cut to maxAllowed + lc - dist, 0 beyond) ${reserveBad}`);
    if (!sc.signed) check(`${sc.id}.gap-exact-bound`, gap <= grow, `${line}; gap ${gap} <= sum of per-landing unpaid units ${grow} (fundRunB_gap_le)`);
    const lossTxt = `unpaid units by landing kind: cut (carried) ${loss.cut}, tracking ${loss.trk}, heartbeat ${loss.hb}, fit ${loss.fit}, >=256 ${loss.big}, capHold=0 ${loss.cap0}, pCap=0 ${loss.zero}, halved ${loss.halved}, gated ${loss.gated}`;
    // fix round 6 (spec "Exact residual" 2): a gated landing leaves nothing unpaid, any landing at most ONE unit (held_landing_grow), so the gap
    // is at most the number of lossy landings (plus the start carry, 0 here)
    check(`${sc.id}.loss-per-landing`, maxG <= 1n && loss.gated === 0n, `largest per-landing unpaid ${maxG} <= 1; ${lossTxt}`);
    if (!sc.signed) check(`${sc.id}.gap-within-stated-bound`, gap <= BigInt(lossyLandings) + loss.cut + c0 / FUND_D, `paid ${paid} of ${formula} (${pct}): gap ${gap} <= lossy landings ${lossyLandings} + cut-landing units ${loss.cut} + start carry ${c0 / FUND_D} (heartbeat landings <= floor(span/holdSlots) ${bound})`);
    check(`${sc.id}.no-noop-landing`, noopLand === 0, `${noopLand} landing(s) before holdDt moved nothing and paid nothing (r6 #4: refused now)`);
    check(`${sc.id}.no-hold-outside-band`, nBadHold === 0, `${nBadHold} refused attempt(s) with the source a full clamp step away, the next slot not fitting, or Core's cap >= 256 units ${badHold}`);
    check(`${sc.id}.tracking-bound`, lagBad === "", `mark within B = max(min(clamp, 5 bp), lc + v) of the target at the current mark while T1R's premise has held on every attempt (2 v <= clamp, v <= Core's dt = 1 half clamp, at the mark: ${t1rOn ? "held throughout" : `off from attempt ${t1rOffAt}: see far-regime-bound / vs-core-alone-h-*`}) (T1R trk_gate_run_bound, round 8; slack: + v for missed slots): worst excess ${lagExcess} atoms over B (v = ${vObs}); worst lag ${lagBpMax} bp ${lagBad}`);
    // fix round 7
    check(`${sc.id}.zero-pay-landings`, zeroPay === 0, `${zeroPay} landing(s) inside the band paid 0 while whole units were owed (G12; r7: the 'lossy' zero-pay landings) ${zeroPayTxt}`);
    check(`${sc.id}.every-hold-exact`, nHoldBad === 0, `${nHoldExact} holds re-derived at their own gap (tx slot) with the step they would take: each is one the formula holds and its EVT_HOLD target / dt / need / fundE6 match; ${nHoldBad} not ${holdExactBad}`);
    check(`${sc.id}.holds-write-only-ewma`, heldBad === "", `${refused} holds: each succeeded and changed nothing but the EWMA + tag; Core not called ${heldBad}`);
    if (alpha > 0n) check(`${sc.id}.ewma-advances`, nEwma > 0 && nEwmaBad === 0, `alpha ${alpha} maxDev ${maxDev}: ${nEwma} crank attempts at new slots, ${nEwmaBad} where the stored EWMA != smoothSource(previous, source) or the slot tag did not move ${ewmaBad}`);
    const rawTxt = `raw-source lag <= ${b1000(rawBpMax)} bp (avg ${nRaw ? b1000(rawBpSum / BigInt(nRaw)) : "-"}), Core alone with the same EWMA <= ${b1000(cBpMax)} bp (avg ${nRaw ? b1000(cBpSum / BigInt(nRaw)) : "-"}); L = ${ewmaLagAtoms(alpha, vRaw)} atoms at v = ${vRaw}`;
    if (sc.raw) check(`${sc.id}.raw-tracking`, rawBad === "", `T1S: mark within B + L + 2 v of the RAW source (B at the current mark) on every attempt${sc.fast ? ` where the premise 2 v <= C held (outside it on ${outPrem} of ${nRaw} attempts: a missed slot doubles that attempt's move)` : ""}: worst excess ${rawExcess}; ${rawTxt} ${rawBad}`);
    if (sc.cmp) check(`${sc.id}.vs-core-alone`, cmpBad === "", `relay raw lag <= Core-alone raw lag + one CURRENT clamp step + 2 v on every attempt: worst excess ${cmpExcess}; ${rawTxt} ${cmpBad}`);
    check(`${sc.id}.no-far-hold`, farHold === 0, `${refused} holds; ${farHold} at dt >= 1 with the target H = ceil(5 bp of the mark) or more away (r9: one hold distance on every path, G15), other than ${nFarHold} bounded far tracking hold(s) (dt 1, beyond H + full clamp, odd maxMove <= 11: farTrackU) ${farTxt}`);
    // fix round 10 (council r10 #2): FARB replaces "within H + full clamp + 2 v of the RAW source, or not growing after a jump" (r10 far.txt: the
    // bound broke by 14 atoms where its premise had failed earlier; the fallback was not a bound). The r10 measure is still printed.
    check(`${sc.id}.far-regime-bound`, fbBad === "", `FARB on ${nFB} armed attempts (far scope 2 fH < fF and fH < H at the mark, every attempt's target move <= fF / 2 since a landing within H + fF; disarmed ${fbDis} times): landings within H + full clamp, held attempts within H + full clamp + v (+1% +2 rounding): worst excess ${fbEx}; r10 measure (raw, H + full + 2 v + L, ${nFar} attempts): worst ${farExcess} ${fbBad}`);
    check(`${sc.id}.sa10-farb-coverage`, true, `armed attempts ${nFB}, armed held ${saHeldArmed}, armed far-held (lag > H) ${saFarH}, disarmed ${fbDis}; strict FARB excess (no rounding slack) ${saEx0} (held ${saEx0Held}) at ${saEx0Txt}`);
    check(`${sc.id}.hold-dist-bound`, hBad === "", `T1H: mark within H (+1% +2 rounding, + v after a missed slot) of the target on ${nH} of ${landed + refused} attempts (the premise: target moves <= Core's dt = 1 half clamp)${hOff}; worst excess ${hExcess} ${hBad}`);
    check(`${sc.id}.vs-core-alone-h`, vcHBad === "", `T1H-C: relay target lag <= Core-alone target lag + H (+1% +2, + v after a missed slot) on the ${nH} attempts inside T1H's premise: worst excess ${vcH} ${vcHBad}`);
    if (sc.rev) check(`${sc.id}.vs-core-alone-h-counter`, vcO > 0n, `stated counter-example (r10): outside T1H's premise (${nO} attempts) relay lag exceeds Core-alone lag + H by up to ${vcO} atoms (attempt ${vcOAt}): "relay lag <= Core-alone lag + H" is false on this source`);
    // fix round 10 (probe2: G4L / RS2 break it by 3-6 bp after missed slots): outside T1H's premise nothing is claimed against Core alone,
    // so the comparison is REPORTED (a NOTE line, not a check row); the `rev` rows above assert that the r10 statement is false
    else console.log(`NOTE ${sc.id}.vs-core-alone-h-out (reported, not asserted): outside T1H's premise (${nO} attempts): largest relay lag - (Core-alone lag + H) = ${vcO} atoms${vcOAt >= 0 ? ` at attempt ${vcOAt}` : ""}${vcOBad ? `; first excess: ${vcOBad}` : ""}`);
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
