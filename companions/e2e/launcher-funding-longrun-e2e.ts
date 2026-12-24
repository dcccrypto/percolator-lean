/**
 * Long-run funding + liveness e2e on launcher-VERIFIED OracleAdapter markets (launcher v10, council lean-launcher-r6 lane brief).
 * An honest keeper cranks every market in EVERY slot for SLOTS slots (default 2000; ~10,000 cranks) while the mock Pyth feeds move:
 *   A  SOL random walk (+-1.5 bps / slot)   maxMoveBps 50   fundingBpsPerStep 5   Core cap 100 bps/8h  (canonical maxima)
 *   B  SOL                                  maxMoveBps 5    fundingBpsPerStep 1   Core cap 5 bps/8h    (Toly's deployment terms)
 *   C  BTC oscillating +-0.5 bps around 4.99e11 (just under CANON_MAX_MARK)   maxMoveBps 100  fund 5  cap 100
 *   D  ETH FLAT at 4.99e11 (flat price near the cap: funding is due here too)                       maxMoveBps 100  fund 5  cap 100
 *   E  SOL                                  maxMoveBps 2    fundingBpsPerStep 5   Core cap 100         (moves exceed the halved clamp)
 * The one fill of each market is at the highest price Core allows, so its trade premium is positive and the longs owe funding all the time.
 * Measured from each crank's CPI into Core UpdateOracle (newPrice, fundSign, fundK), replayed against an independent TS port of the
 * adapter's crankStepAndFunding from the market's own previous mark and slot. Asserts:
 *   F1  every crank's (newPrice, fundSign, fundK) == the formula (gap 0) and Core's final mark == the replayed mark;
 *   F2  cumulative funding paid == cumulative formula (gap 0 K units, 1/10,000 price unit);
 *   F3  the stated bound: paid <= the same formula without rounding, sum(oldP * rate * dt / (1e6 * 72000)), and the difference
 *       < 1 K unit per crank (floor only); the per-market gap (absolute and %) is reported;
 *   L1  liveness of the v10 rule: no crank refused, `verified` stays 1, the client's markLive holds at every sample, UnverifyMark is
 *       refused (stillValid) at the end: an honest every-slot keeper never loses the label, including next to CANON_MAX_MARK.
 * Env as launcher-e2e.ts + SLOTS.
 */
import fs from "node:fs";
import bs58 from "bs58";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo } from "@solana/spl-token";
import { deriveDexVault, initPortfolio, depositCollateral, trade, deriveOracleAuth, adapterInit, adapterCrank } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import {
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, deriveSplitPda, initLauncher, launchMarket, activate, parseMarketRecord, LaunchParams, FEED_REGISTRY_SIZE,
  registerFeed, PYTH_PUSH_PROGRAM, PYTH_RECEIVER, PYTH_DEVNET_FEEDS, markLive, LERR,
} from "../client/launcher.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const SLOTS = BigInt(process.env.SLOTS ?? "2000");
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
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errCode = (msg: string | null) => { if (!msg) return null; const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg); return m ? parseInt(m[1], 16) : null; };
async function trySend(ixs: TransactionInstruction[], signers: Keypair[]): Promise<string | null> {
  try { await send(ixs, signers); return null; } catch (e: any) { return `${e?.message ?? e}`.slice(0, 300); }
}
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
const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
const fund = async (k: PublicKey, lamports = 50_000_000) => sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k, lamports })), [funder], { commitment: "confirmed" });
type Feed = { sym: "SOL" | "BTC" | "ETH"; key: PublicKey; bump: number; feedId: Buffer; px: bigint };
async function setPx(f: Feed, priceE6: bigint, slotTs?: { slot: bigint; ts: bigint }) {
  const { slot, ts } = slotTs ?? (await clockNow()); f.px = priceE6;
  await setRawAccount(f.key, PYTH_RECEIVER, mockPythBytes({ authority: f.key, feedId: f.feedId.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: ts, postedSlot: slot > 0n ? slot - 1n : 0n }));
}
const PREM_ZERO = 1n << 62n;
/** independent TS port of the adapter's crankStepAndFunding (OracleAdapter.lean) on a non-empty market: funding in K units (1/10,000 price unit)
 *  from the market's trade premium for every slot since the last update, at most half of the largest step, then the price moves within the rest */
function crankStep(oldP: bigint, feed: bigint, mv: bigint, fundBps: bigint, fcfg: bigint, prem: bigint, cur: bigint, last: bigint): [bigint, number, bigint, number] {
  const maxAllowed = (oldP * mv) / (cur === last + 1n && mv > 1n ? 20_000n : 10_000n);
  let sign = 0, fK = 0n, cont = -1;   // cont: the same amount without rounding down (-1 = no funding branch)
  if (fcfg !== 0n && fundBps > 0n && maxAllowed >= 2n) {
    const [base, dead, cap, decay] = [fcfg & 0xffffn, (fcfg >> 16n) & 0xffffn, ((fcfg >> 32n) & 0xffffn) * 100n, fcfg >> 48n];
    const p = (prem === 0n ? PREM_ZERO : prem) - PREM_ZERO, size = p < 0n ? -p : p;
    const dt0 = cur > last ? cur - last : 0n, dt = dt0 < 720_000n ? dt0 : 720_000n;
    const avg = decay === 0n || dt === 0n ? size : dt <= decay ? (size * (2n * decay - dt)) / (2n * decay) : (size * decay) / (2n * dt);
    const mag = avg > dead ? avg - dead : 0n, owed = (p < 0n ? -mag : mag) + base;   // > 0: the longs pay
    const rate = [owed < 0n ? -owed : owed, cap].reduce((a, b) => (a < b ? a : b)), half = (maxAllowed / 2n) * 10_000n;
    const due = (oldP * rate * dt) / 7_200_000n; fK = due < half ? due : half; sign = fK > 0n && owed < 0n ? 1 : 0;
    cont = Math.min((Number(oldP) * Number(rate) * Number(dt)) / 7_200_000, Number(half));
  }
  const room = maxAllowed - (fK + 9_999n) / 10_000n, dist = feed >= oldP ? feed - oldP : oldP - feed, step = dist < room ? dist : room;
  return [feed >= oldP ? oldP + step : oldP - step, sign, fK, cont];
}
// deterministic PRNG (mulberry32) so a run is reproducible from its seed
function prng(seed: number) { return () => { seed |= 0; seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }

async function main() {
  const SEED = Number(process.env.SEED ?? "6061");
  console.log(`launcher funding long-run e2e (v10, ${SLOTS} every-slot cranks per market, seed ${SEED}): core ${P.toBase58()} launcher ${LP.toBase58()}`);
  const rnd = prng(SEED);
  const protocolOwner = Keypair.generate(), creator = Keypair.generate();
  for (const k of [protocolOwner, creator]) await fund(k.publicKey);
  const mkFeed = (sym: "SOL" | "BTC" | "ETH"): Feed => ({ sym, key: new PublicKey(PYTH_DEVNET_FEEDS[sym].pda), bump: PYTH_DEVNET_FEEDS[sym].bump, feedId: Buffer.from(PYTH_DEVNET_FEEDS[sym].feedId, "hex"), px: 0n });
  const SOL = mkFeed("SOL"), BTC = mkFeed("BTC"), ETH = mkFeed("ETH");
  const NEAR_CAP = 499_000_000_000n;
  await setPx(SOL, 55_000_000n); await setPx(BTC, NEAR_CAP); await setPx(ETH, NEAR_CAP);
  const cfg = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), reg = await newProgAcct(LP, FEED_REGISTRY_SIZE);
  const REG = reg.kp.publicKey, CFG = cfg.kp.publicKey;
  await send([cfg.ix, reg.ix, initLauncher(LP, { cfg: CFG, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 3200n, minTradeFeeBps: 5n, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY, feedOwners: [PYTH_RECEIVER, Keypair.generate().publicKey, Keypair.generate().publicKey],
    authority: funder.publicKey, minLpLockup: 150n, lpDripSlots: 1200n, registry: REG, pythPushProg: PYTH_PUSH_PROGRAM })], [cfg.kp, reg.kp]);
  const IDX: Record<string, number> = {};
  for (const [i, f] of [SOL, BTC, ETH].entries()) { const e = await trySend([registerFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, feed: f.key, feedType: 1, shard: 0, bump: f.bump })], [protocolOwner]);
    if (e) throw new Error(`RegisterFeed ${f.sym} refused: ${e}`); IDX[f.sym] = i; }
  const packFund = (dead: bigint, base: bigint, cap: bigint) => base | (dead << 16n) | (cap << 32n);
  type Spec = { id: string; feed: Feed; mv: bigint; fundBps: bigint; cap: bigint };
  const SPECS: Spec[] = [
    { id: "A", feed: SOL, mv: 50n, fundBps: 5n, cap: 100n }, { id: "B", feed: SOL, mv: 5n, fundBps: 1n, cap: 5n },
    { id: "C", feed: BTC, mv: 100n, fundBps: 5n, cap: 100n }, { id: "D", feed: ETH, mv: 100n, fundBps: 5n, cap: 100n },
    { id: "E", feed: SOL, mv: 2n, fundBps: 5n, cap: 100n },
  ];
  const alice = Keypair.generate(), bob = Keypair.generate();
  const [aliceTok, bobTok] = [await tokFor(alice.publicKey), await tokFor(bob.publicKey)];
  for (const t of [aliceTok, bobTok]) await mintTo(conn, funder, MINT, t, funder, 40_000_000_000n, [], { commitment: "confirmed" });
  type Mk = Spec & { REC: PublicKey; MKT: PublicKey; adp: Keypair; bufPool: PublicKey; fcfg: bigint };
  const mks: Mk[] = [];
  for (const s of SPECS) {
    const px = s.feed.px, mo = 10n ** 18n / px, fcfg = packFund(10n, 0n, s.cap);
    const p: LaunchParams = { initPrice: px, imBps: 2000n, mmBps: 1000n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: s.mv, maxOi: mo > 10_000_000_000_000n ? 10_000_000_000_000n : mo, maxStaleness: 1500n, minMm: 1000n, fundingCfg: fcfg };
    const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [splitPda, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: CFG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda, bump, bufBump, params: { ...p, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
      adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: s.feed.key, feedType: 1, maxFeedAge: 60n, maxConfBps: 50n, fundingBpsPerStep: s.fundBps, feedId: s.feed.feedId }),
      insInitPool(IM, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 })], [adp]);
    const M: Mk = { ...s, REC: rec.kp.publicKey, MKT: mkt.kp.publicKey, adp, bufPool, fcfg };
    await setPx(s.feed, px);
    const ae = await trySend([adapterCrank(OA, { cfg: adp.publicKey, market: M.MKT, feed: s.feed.key, percolator: P }),
      activate(LP, { cfg: CFG, record: M.REC, market: M.MKT, adapterCfg: adp.publicKey, bufPool, registry: REG, legs: [{ feed: s.feed.key, idx: IDX[s.feed.sym] }] })], []);
    const m = parseMarket(await acct(M.MKT)); let qty = 10n ** 15n / m.markPrice; if (qty > m.maxOi / 2n) qty = m.maxOi / 2n; if (qty < 1n) qty = 1n;
    const pA = await newProgAcct(P, PORTFOLIO_SIZE), pB = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pA.ix, initPortfolio(P, { dex: DEX, portfolio: pA.kp.publicKey, owner: alice.publicKey }), pB.ix, initPortfolio(P, { dex: DEX, portfolio: pB.kp.publicKey, owner: bob.publicKey }),
      depositCollateral(P, V, { portfolio: pA.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 2_000_000_000n }), depositCollateral(P, V, { portfolio: pB.kp.publicKey, depositor: bob.publicKey, sourceToken: bobTok, amount: 2_000_000_000n })], [pA.kp, alice, pB.kp, bob]);
    const te = await trySend([trade(P, { dex: DEX, market: M.MKT, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty, execPrice: m.markPrice + (m.markPrice * s.mv) / 10_000n })], [alice, bob]);
    const v = parseMarketRecord(await acct(M.REC)).verified;
    check(`S.${s.id}.verified-with-oi`, ae === null && te === null && v === 1, `market ${s.id} (${s.feed.sym} ${px} E6, mv ${s.mv}, fund ${s.fundBps} bps/step, cap ${s.cap} bps/8h): [crank, Activate] ${ae ?? "ok"}, OI qty ${qty} (${te ?? "ok"}), verified ${v}`);
    mks.push(M);
  }
  // the run: every slot, move the feeds, then crank every market once (one tx each, concurrently)
  type Rec = { sig: string; feed: bigint };
  const log = new Map<string, Rec[]>(mks.map((m) => [m.id, []]));
  const refused = new Map<string, string[]>(mks.map((m) => [m.id, []]));
  const start = await Promise.all(mks.map(async (m) => { const d = await acct(m.MKT); return { ...parseMarket(d), premiumEwma: d.readBigUInt64LE(352) }; }));
  const liveFails: string[] = []; let samples = 0;
  let { slot: prev } = await clockNow(); let ticks = 0n, solTrend = 1;
  const t0 = Date.now();
  while (ticks < SLOTS) {
    let now = await clockNow(); while (now.slot <= prev) { await new Promise((r) => setTimeout(r, 25)); now = await clockNow(); }
    prev = now.slot; ticks++;
    if (ticks % 400n === 0n) solTrend = -solTrend; // trend segments both ways
    const solStep = (SOL.px * BigInt(Math.floor((rnd() * 3 - 1.5 + 0.3 * solTrend) * 1000))) / 10_000_000n; // +-1.5 bps around a +-0.3 bps drift
    await Promise.all([setPx(SOL, SOL.px + solStep, now),
      setPx(BTC, NEAR_CAP + (NEAR_CAP * BigInt(Math.round(Math.sin(Number(ticks) / 7) * 500))) / 10_000_000n, now), setPx(ETH, NEAR_CAP, now)]);
    await Promise.all(mks.map(async (m) => {
      // a per-tick compute-unit limit makes every crank tx unique: two ticks under one blockhash would otherwise build the same
      // signature, and the cluster drops the second as a duplicate (it then double-counts in the replay)
      const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 400_000 + Number(ticks) }),
        adapterCrank(OA, { cfg: m.adp.publicKey, market: m.MKT, feed: m.feed.key, percolator: P }));
      try { const sig = await sendAndConfirmTransaction(conn, tx, [funder], { commitment: "confirmed", skipPreflight: true }); log.get(m.id)!.push({ sig, feed: m.feed.px }); }
      catch (e: any) { refused.get(m.id)!.push(`${ticks}:${`${e?.message ?? e}`.slice(0, 80)}`); }
    }));
    if (ticks % 100n === 0n) { // liveness sample: the v10 rule (markLive) and the record flag, at the current slot
      const c = (await clockNow()).slot; samples++;
      for (const m of mks) { const d = await acct(m.MKT); const why = markLive(d[4], d.readBigUInt64LE(80), d.readBigUInt64LE(160), c, d.readBigUInt64LE(88));
        const v = parseMarketRecord(await acct(m.REC)).verified; if (why || v !== 1) liveFails.push(`${m.id}@${ticks}: ${why ?? ""} verified ${v}`); }
      console.log(`  tick ${ticks}/${SLOTS} slot ${c} (${((Date.now() - t0) / 1000).toFixed(0)} s) SOL ${SOL.px} BTC ${BTC.px}`);
    }
  }
  // replay every crank from its CPI data
  const pull = async (sig: string) => { for (let i = 0; i < 20; i++) { const t = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }); if (t) return t; await new Promise((r) => setTimeout(r, 200)); } throw new Error(`tx ${sig} not found`); };
  for (const [i, m] of mks.entries()) {
    const recs = log.get(m.id)!; const txs: any[] = [];
    const uniq = new Set(recs.map((r) => r.sig)).size;
    check(`F0.${m.id}.distinct-cranks`, uniq === recs.length, `${recs.length} landed cranks, ${uniq} distinct signatures`);
    for (let k = 0; k < recs.length; k += 25) txs.push(...(await Promise.all(recs.slice(k, k + 25).map((r) => pull(r.sig)))));
    let oldP = start[i].markPrice, last = start[i].lastOracleSlot; let mism = 0, firstMism = "";
    let paid = 0n, formula = 0n, net = 0n, allowed = 0, branch = 0, worstGap = 0, funded = 0, fullStep = 0;
    for (const [k, t] of txs.entries()) {
      const keys: PublicKey[] = (t.transaction.message as any).staticAccountKeys ?? (t.transaction.message as any).accountKeys;
      const inner = (t.meta?.innerInstructions ?? []).flatMap((x: any) => x.instructions).find((ix: any) => keys[ix.programIdIndex].equals(P));
      if (!inner) { mism++; firstMism ||= `crank ${k}: no Core CPI`; continue; }
      const d = Buffer.from(bs58.decode(inner.data));
      const np = d.readBigUInt64LE(1), fs_ = d[9], fe = d.readBigUInt64LE(10);
      const cur = BigInt(t.slot); if (cur !== last + 1n) fullStep++;
      const [wp, ws, wf, cont] = crankStep(oldP, recs[k].feed, m.mv, m.fundBps, m.fcfg, start[i].premiumEwma, cur, last);
      if (np !== wp || fs_ !== ws || fe !== wf) { mism++; firstMism ||= `crank ${k} slot ${cur}: got (${np},${fs_},${fe}) want (${wp},${ws},${wf})`; }
      paid += fe; formula += wf; net += fs_ === 1 ? fe : -fe; if (fe > 0n) funded++;
      if (cont >= 0) { branch++; allowed += cont; const g = cont - Number(fe); if (g > worstGap) worstGap = g; if (g < -1e-6) worstGap = Math.max(worstGap, 1e9); }
      oldP = np; last = cur;
    }
    const fin = parseMarket(await acct(m.MKT));
    check(`F1.${m.id}.per-crank-exact`, mism === 0 && fin.markPrice === oldP && txs.length === recs.length,
      `${txs.length} cranks (${fullStep} not at consecutive slots): ${mism} mismatches vs crankStepAndFunding ${firstMism}; Core mark ${fin.markPrice} == replay ${oldP}`);
    check(`F2.${m.id}.cumulative-gap-0`, paid === formula && funded === txs.length && start[i].premiumEwma > PREM_ZERO && net === -paid, `cumulative funding paid (K units) ${paid} == formula ${formula} (gap ${paid - formula}); net long-pays ${net}; ${funded} of ${txs.length} cranks paid funding; premium ${start[i].premiumEwma - PREM_ZERO}`);
    const gap = allowed - Number(paid), gapPct = allowed > 0 ? (100 * gap) / allowed : 0;
    check(`F3.${m.id}.within-stated-bound`, Number(paid) <= allowed + 1e-6 && worstGap < 1 && gap < Math.max(branch, 1),
      `paid ${paid} K vs the unrounded premium rate (cap ${m.cap} bps/8h) x dt = ${allowed.toFixed(1)} over ${branch} funding cranks: gap ${gap.toFixed(1)} K units (${gapPct.toFixed(2)}%), worst per crank ${worstGap.toFixed(3)} (bound: 0 <= gap < 1 unit per crank, floor only)`);
  }
  // liveness of the v10 rule under an honest every-slot keeper
  const nRef = [...refused.values()].reduce((a, x) => a + x.length, 0);
  check("L1.no-crank-refused", nRef === 0, `${nRef} refused cranks over ${SLOTS} slots x ${mks.length} markets ${[...refused.entries()].filter(([, x]) => x.length).map(([k, x]) => `${k}: ${x.slice(0, 2).join("; ")}`).join(" | ")}`);
  check("L1.label-live-every-sample", liveFails.length === 0 && samples > 0, `${samples} samples x ${mks.length} markets: markLive + verified 1 ${liveFails.length ? `FAILED ${liveFails.slice(0, 4).join("; ")}` : "held at every sample"}`);
  for (const m of mks) {
    const e = await trySend([new TransactionInstruction({ programId: LP, keys: [{ pubkey: CFG, isSigner: false, isWritable: false }, { pubkey: m.REC, isSigner: false, isWritable: true },
      { pubkey: m.MKT, isSigner: false, isWritable: false }], data: Buffer.from([9]) })], []);
    check(`L1.${m.id}.unverify-refused-at-end`, errCode(e) === LERR.stillValid, `after the run (mark ${parseMarket(await acct(m.MKT)).markPrice}): UnverifyMark ${e === null ? "LANDED" : `refused ${errCode(e)}`} (want ${LERR.stillValid})`);
  }
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ slots: Number(SLOTS), seed: SEED, rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER FUNDING LONG-RUN E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? ""); console.log(`\nLAUNCHER FUNDING LONG-RUN E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
