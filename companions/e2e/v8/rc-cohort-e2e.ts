/**
 * RC option A (cohort ranges, DECISION-rc-anchor-1219): the PREREVIEW-v8f attack paths re-run, plus the cohort mechanics.
 * Harness = rc-ratchet-e2e.ts lines 2-253 (setup), with the cfg size taken from RC_LEGACY (1 = a v8f/v8e ELF: 552 B cfg) so the same
 * rows run on the old ELF for fail-on-old. Defensive, local surfpool only.
 *   DR3 / DR10 (HIGH-1 drift): alice 1 u long at 100 stays open; the mark goes to 300 / 1000; an honest hedged pair opens there and closes;
 *     the mark returns to 100. DRCTL: the same book with no excursion. Rows: back at 100 the LP's withdrawable and the largest new opens
 *     equal DRCTL (1 USDC / 1 u); a new hedged 20/20 pair at 100 lands on both sides with the LP's withdrawable equal to DRCTL's.
 *   PINF (free pin): the same with eve's 1-atom open-and-close at 300 instead of the pair. PINCTL: control.
 *   PINH (residual, measured): eve HOLDS her atom from 300: her cohort's ends stay; her close returns the LP to PINCTL.
 *   SIG (HIGH-2): σ 5000 → alice 20 u long → LP to its bound → σ lowering to 2000 refused 1035 while alice is open; alice closes at 140.
 *   COH (mechanics): cohort creation by width, joins, empty cohorts dropping out, a merge of the two oldest on overflow, record epochs.
 *   GROW (upgrade in place, A only): a 552 B cfg with an open v2 record (crafted from the v8f layout) grows to 720 B; the legacy cohort holds
 *     the records; the v2 record exits; an open on it needs InitRec's upgrade (1032 before, lands after).
 * Env: SCEN=comma list (DR3,DR10,DRCTL,PINF,PINCTL,PINH,SIG,FEE,DRM,XCO,COH,GROW; default all). RC_LEGACY=1 for a v8f/v8e ELF.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, marketParamsProblem, trade as coreTrade } from "../../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../../work/percolator-cli-local/src/lean/pyth.js";
import { mockPythBytes, clusterClock, MOCK_PYTH } from "../../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import * as rc from "../../client/risk.js";
import { RC_CFG_SIZE, RC_CFG_SIZE_V8, deriveRcPda, Dials, RERR, parseRiskCfg } from "../../client/risk.js";
import * as rx from "../../client/risk-exit.js";
import { exitWithSplitFallback } from "../../client/risk-exit-fallback.js";
import * as ltv from "../../client/ltv.js";
import { LTV_CFG_SIZE, ROOT_SIZE, deriveLtvPda, parseLtvCfg, programDataOf } from "../../client/ltv.js";
import { RELAY_CFG_SIZE, SOURCE_PYTH_V2, initRelay, crank as relayCrank, deriveRelayPda, initRoot, registerSource, derivePushFeed } from "../../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!), LP_ID = new PublicKey(process.env.LTV_ID!), FR = new PublicKey(process.env.FEEDRELAY_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const U = 1_000_000n;
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
const MOCK_PUSH = Keypair.generate().publicKey, relayRegistrar = Keypair.generate();
let nextShard = 1, relayRegCount = 0;
const only = (process.env.SCEN ?? "").split(",").filter(Boolean);
const LEGACY = !!process.env.RC_LEGACY; const CFG_SIZE = LEGACY ? RC_CFG_SIZE_V8 : RC_CFG_SIZE;

type Row = { id: string; ok: boolean | null; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const info = (id: string, detail: string) => { rows.push({ id, ok: null, detail }); console.log(`info ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
const code = async (ixs: TransactionInstruction[], signers: Keypair[]) => { try { await send(ixs, signers); return "LANDED"; } catch (e: any) { return String(errCode(e) ?? errText(e).replace(/\s+/g, " ").slice(0, 160)); } };
/** Simulate (no state change): "LANDED" or the custom error code / error text. */
async function sim(ixs: TransactionInstruction[], signers: Keypair[]) {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
  tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  tx.sign(funder, ...signers.filter((x) => !x.publicKey.equals(funder.publicKey)));
  const r = await conn.simulateTransaction(tx);
  if (r.value.err === null) return "LANDED";
  const m = /custom program error: 0x([0-9a-f]+)/i.exec((r.value.logs ?? []).join(" ")); return m ? String(parseInt(m[1], 16)) : `ERR ${JSON.stringify(r.value.err)}`;
}
/** compute units of a simulated tx (whole tx, the RC call and its Core CPIs) */
async function cuOf(ixs: TransactionInstruction[], signers: Keypair[]) {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
  tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  tx.sign(funder, ...signers.filter((x) => !x.publicKey.equals(funder.publicKey)));
  const r = await conn.simulateTransaction(tx); return { ok: r.value.err === null, cu: BigInt(r.value.unitsConsumed ?? 0) };
}
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
}
const slotNow = () => conn.getSlot("confirmed").then(BigInt);
async function waitUntil(slot: bigint) { while ((await slotNow()) < slot) await new Promise((r) => setTimeout(r, 300)); }
async function writeSource(src: PublicKey, priceE6: bigint, owner: PublicKey = MOCK_PYTH) {
  const { slot, unixTs } = await clusterClock(conn);
  const data = mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n });
  const pad = Buffer.concat([data, Buffer.alloc(Math.max(0, 134 - data.length))]);
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [src.toBase58(), { lamports: 2_000_000, data: pad.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
const usd = (x: bigint) => `${x / U}.${String((x < 0n ? -x : x) % U).padStart(6, "0").slice(0, 2)}`;

type Variant = { name: string; im: bigint; mm: bigint; maxMove?: bigint; lam: bigint; lLaunch: bigint; lev: [bigint, bigint, bigint] };
const VARS: Record<string, Variant> = {
  S: { name: "standard", im: 3000n, mm: 1500n, lam: 30_000n, lLaunch: 300n, lev: [300n, 320n, 333n] },
  M: { name: "max-leverage", im: 1000n, mm: 600n, maxMove: 100n, lam: 99_000n, lLaunch: 300n, lev: [300n, 320n, 333n] },
};
const OILOCK = String(RERR.oiLock);
const TOL = 1_000_000n; // 1 USDC: model (client lpModel) vs the chain's bisected bound

async function main() {
  console.log(`rc-cohort e2e (${LEGACY ? "legacy 552 B cfg" : "A 720 B cfg"}): RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} ltv ${LP_ID.toBase58()} relay ${FR.toBase58()}`);
  {
    const sha = (b: Buffer, n: number) => crypto.createHash("sha256").update(b.subarray(45, 45 + n)).digest("hex");
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const wantLen = Number(process.env.CORE_LEN ?? 0); const h = sha(pdd, wantLen);
    check("C0.core-hash", h === process.env.CORE_SHA, `on-chain Core sha256 ${h.slice(0, 16)}… (${process.env.CORE_LABEL}) ${h === process.env.CORE_SHA ? "==" : "!="} pinned`);
    for (const [nm, id, so] of [["risk", RP, process.env.RISK_SO!], ["ltv", LP_ID, process.env.LTV_SO!], ["feedrelay", FR, process.env.FEED_RELAY_SO!]] as const) {
      const p = await acct(id); const pd = await acct(new PublicKey(p.subarray(4, 36))); const local = fs.readFileSync(so);
      const hh = sha(pd, local.length); const hl = crypto.createHash("sha256").update(local).digest("hex");
      check(`C0.${nm}-hash`, hh === hl, `${nm} ELF on chain sha256 ${hh} (${local.length} B) ${hh === hl ? "==" : "!="} file`);
    }
  }
  await conservation("C1.conservation-start");

  const [creator, oracle, riskAuth, riskKey, lpk] = Array.from({ length: 5 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: owner, lamports: 20_000_000 })], []); const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const creatorTok = await tokFor(creator.publicKey, 200_000_000n * U);
  const funderTok = await tokFor(funder.publicKey, 1_000_000n * U);
  const lpTok = await tokFor(lpk.publicKey);

  await send([initRoot(FR, { authority: funder.publicKey, registrar: relayRegistrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
  type RM = { market: PublicKey; relayCfg: PublicKey; src: PublicKey; pda: PublicKey };
  const mkRelayMarket = async (vr: Variant): Promise<RM> => {
    const mp = { initPrice: 100_000_000n, imBps: vr.im, mmBps: vr.mm, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: vr.maxMove ?? 150n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: funder.publicKey };
    const prob = marketParamsProblem(mp as any); if (prob) throw new Error(`market params: ${prob}`);
    const rcfg = await newAcct(FR, RELAY_CFG_SIZE), m = await newAcct(P, MARKET_SIZE);
    const shard = nextShard++; const [srcKey, srcBump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID);
    const [pda, bump] = deriveRelayPda(FR, rcfg.kp.publicKey);
    await writeSource(srcKey, mp.initPrice);
    const rootIdx = relayRegCount; await send([registerSource(FR, { registrar: relayRegistrar.publicKey, source: srcKey, sourceType: SOURCE_PYTH_V2, shard, bump: srcBump })], [relayRegistrar]); relayRegCount++;
    await send([rcfg.ix, m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: pda, params: mp }),
      initRelay(FR, { cfg: rcfg.kp.publicKey, percolator: P, source: srcKey, guardian: oracle.publicKey, feedOrMarket: m.kp.publicKey,
        params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: 5000n, ewmaMaxDevBps: 500n, multBps: 0n, minFundDt: 1n, rootIdx } })], [rcfg.kp, m.kp]);
    return { market: m.kp.publicKey, relayCfg: rcfg.kp.publicKey, src: srcKey, pda };
  };
  const crankIx = (M: RM) => relayCrank(FR, { cfg: M.relayCfg, market: M.market, source: M.src, relayPda: M.pda, percolator: P });
  const moveTo = async (M: RM, target: bigint) => {
    for (let i = 0; i < 250; i++) {
      const mk = parseMarket(await acct(M.market)).markPrice; if (mk === target) return i;
      await writeSource(M.src, target); await send([crankIx(M)], []); await waitUntil((await slotNow()) + 1n);
    }
    throw new Error(`mark did not reach ${target}`);
  };
  const dials = (lpAuth: PublicKey, vr: Variant): Dials => ({
    lambdaBps: vr.lam, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: vr.lLaunch,
    thr: [1_000_000_000n, 10_000_000_000n, 100_000_000_000n], lev: vr.lev, epochSlots: 9_000n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1, riskAuth: riskAuth.publicKey, lpAuth, riskKey: riskKey.publicKey });
  type RCX = { cfg: PublicKey; lp: PublicKey; rxL: PublicKey; rxS: PublicKey; pda: PublicKey; lam: bigint };
  const mkRc = async (market: PublicKey, lpAuth: PublicKey, vr: Variant): Promise<RCX> => {
    const cfg = await newAcct(RP, CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE), xl = await newAcct(P, PORTFOLIO_SIZE), xs = await newAcct(P, PORTFOLIO_SIZE);
    const [pda, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials: dials(lpAuth, vr) })], [cfg.kp, lp.kp]);
    await send([xl.ix, xs.ix, rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xl.kp.publicKey, rcPda: pda, long: true }),
      rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xs.kp.publicKey, rcPda: pda, long: false })], [xl.kp, xs.kp]);
    await send([xl.kp.publicKey, xs.kp.publicKey].map((k) => depositCollateral(P, V, { portfolio: k, depositor: funder.publicKey, sourceToken: funderTok, amount: 5n * U })), []);
    return { cfg: cfg.kp.publicKey, lp: lp.kp.publicKey, rxL: xl.kp.publicKey, rxS: xs.kp.publicKey, pda, lam: vr.lam };
  };
  const DEC = Keypair.generate().publicKey;
  let ROOT: PublicKey | null = null;
  const root = async () => { if (ROOT) return ROOT; const r = await newAcct(LP_ID, ROOT_SIZE);
    await send([r.ix, ltv.initRoot(LP_ID, { root: r.kp.publicKey, authority: funder.publicKey, programData: programDataOf(LP_ID), percolator: P, riskProgram: RP, feedRelay: FR,
      oracleGuardian: oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: [DEC, MOCK_PYTH], exitLane: false })], [r.kp]); ROOT = r.kp.publicKey; return ROOT; };

  // A "book": an RC on a fresh relay market whose LP is either a plain lpAuth key (kind "rc") or an LTV v6 vault (kind "ltv").
  type BK = { kind: "rc" | "ltv"; rc: RCX; M: RM; vr: Variant; ltvCfg?: PublicKey; ltvPda?: PublicKey };
  const mkBook = async (kind: "rc" | "ltv", vr: Variant, dep: bigint): Promise<BK> => {
    const M = await mkRelayMarket(vr);
    if (kind === "rc") {
      const rcx = await mkRc(M.market, lpk.publicKey, vr);
      await send([depositCollateral(P, V, { portfolio: rcx.lp, depositor: funder.publicKey, sourceToken: funderTok, amount: dep })], []);
      return { kind, rc: rcx, M, vr };
    }
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey);
    const rcx = await mkRc(M.market, pda, vr); const R = await root();
    await send([c.ix, ltv.initVault(LP_ID, { cfg: c.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: M.market, lpPortfolio: rcx.lp, riskProgram: RP, riskCfg: rcx.cfg, ltvPda: pda, bump,
      allowOutside: false, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: creator.publicKey, root: R, relayCfg: M.relayCfg })], [c.kp]);
    const b: BK = { kind, rc: rcx, M, vr, ltvCfg: c.kp.publicKey, ltvPda: pda };
    await send([ltv.depositJunior(LP_ID, { ...coreOf(b), cfg: c.kp.publicKey, juniorOwner: creator.publicKey, tok: creatorTok, amount: dep })], [creator]);
    return b;
  };
  const coreOf = (b: BK) => ({ percolator: P, dex: DEX, lpPortfolio: b.rc.lp, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID });
  const legIn = async (pfl: PublicKey, mk: PublicKey) => parsePortfolio(await acct(pfl)).legs.find((l: any) => l.market.equals(mk) && l.sideName !== "flat" && l.rawBasis > 0n);
  const refreshHeld = async (b: BK) => { const out: TransactionInstruction[] = []; for (const k of [b.rc.lp, b.rc.rxL, b.rc.rxS]) if (await legIn(k, b.M.market)) out.push(refreshLeg(P, { dex: DEX, market: b.M.market, portfolio: k })); return out; };
  const destOf = (b: BK) => (b.kind === "rc" ? lpTok : creatorTok);
  const signerOf = (b: BK) => (b.kind === "rc" ? lpk : creator);
  /** the LP-side withdrawal: RC op 5 from the LP signed by the lpAuth key, or LTV v6 WithdrawJunior (the LTV signs op 5 with its PDA) */
  const wdIxs = async (b: BK, amount: bigint, cfgWritable = true) => {
    if (b.kind === "rc") {
      const ix = rc.lpWithdraw(RP, { cfg: b.rc.cfg, percolator: P, dex: DEX, lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS, rcPda: b.rc.pda, lpAuth: lpk.publicKey,
        destTok: lpTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: b.M.market, amount });
      if (!cfgWritable) ix.keys[0] = { ...ix.keys[0], isWritable: false };
      return [...(await refreshHeld(b)), ix];
    }
    return [...(await refreshHeld(b)), ltv.withdrawJunior(LP_ID, { ...coreOf(b), cfg: b.ltvCfg!, ltvPda: b.ltvPda!, riskProgram: RP, riskCfg: b.rc.cfg, rcPda: b.rc.pda, market: b.M.market, destTok: creatorTok,
      juniorOwner: creator.publicKey, amount, rcExtras: [{ pubkey: b.rc.rxL, isSigner: false, isWritable: true }, { pubkey: b.rc.rxS, isSigner: false, isWritable: true }] })];
  };
  const lpOf = async (b: BK) => parsePortfolio(await acct(b.rc.lp));
  const stOf = async (b: BK) => { const f = await lpOf(b); const m = parseMarket(await acct(b.M.market)); const c = parseRiskCfg(await acct(b.rc.cfg));
    const lm = rc.lpModel(m, c, f, parsePortfolio(await acct(b.rc.rxL)), parsePortfolio(await acct(b.rc.rxS)), b.M.market);
    const l = f.legs.find((x: any) => x.market.equals(b.M.market) && x.sideName !== "flat");
    return { f, m, c, lm, V: f.capital + f.totalLockedMm, mark: m.markPrice, p0: c.anchorP0, hi: lm.lp.hi, head: lm.lp.head, lpLeg: l ? `${l.sideName} ${l.rawBasis}` : "flat" }; };
  /** |a − b| ≤ TOL (model vs chain; the detail prints both) */
  const near = (a: bigint, b: bigint) => (a > b ? a - b : b - a) <= TOL;
  /** largest amount the RC admits now (simulation bisection), then the first refused amount's code */
  const bisect = async (b: BK) => {
    const s = await stOf(b); let lo = 0n, hi = s.V;
    if (hi === 0n) return { aMax: 0n, overCode: "n/a (V = 0)" };
    if ((await sim(await wdIxs(b, hi), [signerOf(b)])) === "LANDED") return { aMax: hi, overCode: "n/a (the whole V lands)" };
    if ((await sim(await wdIxs(b, 1n), [signerOf(b)])) !== "LANDED") return { aMax: 0n, overCode: await sim(await wdIxs(b, 1n), [signerOf(b)]) };
    while (hi - lo > 1n) { const mid = (lo + hi) / 2n; if ((await sim(await wdIxs(b, mid), [signerOf(b)])) === "LANDED") lo = mid; else hi = mid; }
    return { aMax: lo, overCode: await sim(await wdIxs(b, lo + 1n), [signerOf(b)]) };
  };
  /** withdraw the largest admitted amount (if any); returns what left the LP and the codes */
  const wdMax = async (b: BK) => { const bs = await bisect(b); const t0 = await tokBal(destOf(b));
    const c = bs.aMax > 0n ? await code(await wdIxs(b, bs.aMax), [signerOf(b)]) : `NOTHING-ADMITTED(1 atom: ${bs.overCode})`;
    return { aMax: bs.aMax, over: bs.overCode, code: c, took: (await tokBal(destOf(b))) - t0 }; };
  const mkTaker = async (cap: bigint) => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  type TK = Awaited<ReturnType<typeof mkTaker>>;
  const acctsOf = (b: BK) => ({ cfg: b.rc.cfg, percolator: P, dex: DEX, market: b.M.market, lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS, rcPda: b.rc.pda });
  const open = (b: BK, t: TK, buys: boolean, qty: bigint) => rc.trade(RP, { ...acctsOf(b), takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty });
  const exitIxs = (b: BK, t: TK, qty?: bigint) => rx.buildExit(conn, { ...acctsOf(b), program: RP, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey, topUp: { vault: V, sourceToken: t.tok } }, qty);
  const exitCode = async (b: BK, t: TK, qty?: bigint) => { const r = await exitIxs(b, t, qty); if (!r.ixs.length) return "NOLEG"; return code(r.ixs, [t.kp]); };
  const takerLeg = async (b: BK, t: TK) => { const l = await legIn(t.pfl, b.M.market); return l ? `${l.sideName} ${l.rawBasis}` : "flat"; };
  const setAcct = async (k: PublicKey, data: Buffer) => { const inf = await conn.getAccountInfo(k, "confirmed"); if (!inf) throw new Error("no account");
    const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
      params: [k.toBase58(), { lamports: inf.lamports, data: data.toString("hex"), owner: inf.owner.toBase58(), executable: false }] }) });
    const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`); };
  const want = (id: string) => !only.length || only.includes(id);
  const crash = (id: string, e: any) => check(`${id}.SETUP-CRASH`, false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 300)}`);
  /** the LP's full exit once the holders are flat (records at zero: the budget does not apply) */
  const fullExit = async (b: BK, tag: string) => { const s = await stOf(b); const t0 = await tokBal(destOf(b)); const r = await code(await wdIxs(b, s.V), [signerOf(b)]); const tk = (await tokBal(destOf(b))) - t0;
    check(`${tag}.lp-full-exit-when-flat`, s.c.rcLong === 0n && s.c.rcShort === 0n && s.lpLeg === "flat" && r === "LANDED" && tk === s.V, `rcLong ${s.c.rcLong} rcShort ${s.c.rcShort}; LP ${s.lpLeg}; withdraw all ${s.V} (${usd(s.V)}): ${r}, took ${tk}`); };

  /** bisect the largest open of `t` the RC admits now (qty step 1000) */
  const maxOpen = async (b: BK, t: TK, buys: boolean) => { let lo = 0n, hi = 1_000_000_000n;
    while (hi - lo > 1000n) { const mid = (lo + hi) / 2n; if ((await sim([open(b, t, buys, mid)], [t.kp])) === "LANDED") lo = mid; else hi = mid; } return lo; };
  const refresh = (b: BK, ...pfls: PublicKey[]) => send(pfls.map((k) => refreshLeg(P, { dex: DEX, market: b.M.market, portfolio: k })), []);

  // ======================= A rows =======================
  const LPLOCK = String(RERR.lpLock);
  const coStr = (c: any) => (c.cohorts ? c.cohorts.filter((k: any) => k.live).map((k: any) => `#${k.slot}{fe ${k.fe} L ${k.aL} S ${k.aS} [${k.lo},${k.hi}]}`).join(" ") || "none" : `range [${c.anchorP0}, ${c.anchorHi}]`);
  const hd = (s: any) => `mark ${s.mark} ${coStr(s.c)} V ${usd(s.V)} | live req ${usd(s.lm.lp.reqS)} eq ${usd(s.lm.lp.eq)} | binding end ${s.lm.lp.bindAt ?? "-"} | W ${s.lm.lp.W} L* ${s.lm.lp.L} LP ${s.lpLeg}`;
  const liveHead = (s: any) => (s.lm.lp.eq > s.lm.lp.reqS ? s.lm.lp.eq - s.lm.lp.reqS : 0n);
  const u = (q: bigint) => usd(q);
  const nearU = (a: bigint, b: bigint) => (a > b ? a - b : b - a) <= 1_000_000n;
  const moveTo2 = async (M: RM, target: bigint) => {
    for (let i = 0; i < 1500; i++) {
      const mk = parseMarket(await acct(M.market)).markPrice; if (mk === target) return i;
      await writeSource(M.src, target); await send([crankIx(M)], []); await waitUntil((await slotNow()) + 1n);
    }
    throw new Error(`mark did not reach ${target}`);
  };
  const measure = async (id: string, b: BK, bob: TK, erin: TK, note: string) => {
    const s = await stOf(b); const bs = await bisect(b); const qL = await maxOpen(b, bob, true); const qS = await maxOpen(b, erin, false);
    info(id, `${note}: ${hd(s)} | LP aMax ${usd(bs.aMax)} (1 more ${bs.overCode}) vs live headroom ${usd(liveHead(s))} | largest new open long ${u(qL)} u, short ${u(qS)} u`);
    return { s, aMax: bs.aMax, live: liveHead(s), qL, qS };
  };
  /** the "back at 100" measurements and the hedged 20/20 pair after, for a book whose excursion (if any) is over */
  const tail = async (id: string, b: BK, bob: TK, erin: TK) => {
    const m3 = await measure(`${id}3.back-at-100`, b, bob, erin, `at 100`);
    const ob = await code([open(b, bob, true, 20_000_000n)], [bob.kp]); const oe = await code([open(b, erin, false, 20_000_000n)], [erin.kp]);
    const s4 = await stOf(b); const b4 = await bisect(b);
    info(`${id}4.hedged-20-20-at-100`, `bob long 20 u ${ob}, erin short 20 u ${oe}; ${hd(s4)} | LP aMax ${usd(b4.aMax)} (1 more ${b4.overCode}) vs live ${usd(liveHead(s4))}`);
    return { m3, ob, oe, a4: b4.aMax, s4 };
  };
  const ctl: Record<string, Awaited<ReturnType<typeof tail>>> = {};
  const cmp = (id: string, t: Awaited<ReturnType<typeof tail>>, c: Awaited<ReturnType<typeof tail>> | undefined, what: string) => {
    if (!c) { info(`${id}8.no-control`, "control scenario not run"); return; }
    // V-independent (the LP's settled V differs between runs: it was short alice's 1 u while the mark was away, and a pending gain
    // may exceed the lock): (5) the anchor state equals the control's, the chain's bound is not below the live lock (or the whole V),
    // and the largest opens are not smaller; (6) the amount the lock keeps (V − aMax) on the hedged book equals the control's.
    const rng = (st: any) => (st.c.cohorts ? st.c.cohorts.filter((k: any) => k.live).map((k: any) => `[${k.lo},${k.hi}]`).sort().join(" ") : `[${st.c.anchorP0},${st.c.anchorHi}]`);
    const lh = t.m3.live < 0n ? 0n : t.m3.live, cap = lh < t.m3.s.V ? lh : t.m3.s.V;
    const ge = (a: bigint, b: bigint) => a * 100n >= b * 99n;
    check(`${id}5.back-at-100-equals-control`, rng(t.m3.s) === rng(c.m3.s) && t.m3.aMax + TOL >= cap && ge(t.m3.qL, c.m3.qL) && ge(t.m3.qS, c.m3.qS),
      `${what}: anchors ${rng(t.m3.s)} vs control ${rng(c.m3.s)}; LP aMax ${usd(t.m3.aMax)} vs min(V ${usd(t.m3.s.V)}, live headroom ${usd(lh)}) (control aMax ${usd(c.m3.aMax)}, V ${usd(c.m3.s.V)}); largest open L/S ${u(t.m3.qL)}/${u(t.m3.qS)} u vs ${u(c.m3.qL)}/${u(c.m3.qS)} u`);
    const kt = t.s4.V - t.a4, kc = c.s4.V - c.a4;
    check(`${id}6.hedged-pair-lands-as-control`, t.ob === "LANDED" && t.oe === "LANDED" && (kt > kc ? kt - kc : kc - kt) <= TOL,
      `bob/erin 20/20 at 100: ${t.ob}/${t.oe} (control ${c.ob}/${c.oe}); the lock keeps V − aMax = ${usd(kt)} (V ${usd(t.s4.V)}, aMax ${usd(t.a4)}) vs control ${usd(kc)} (V ${usd(c.s4.V)}, aMax ${usd(c.a4)})`);
  };
  // ---- DRCTL / DR3 / DR10 (PREREVIEW-v8f HIGH-1, ordinary drift; LP 20,000) ----
  for (const [id, peak, y] of [["DRCTL", 0n, 0n], ["DR3", 300_000_000n, 5_000_000n], ["DR10", 1_000_000_000n, 2_000_000n]] as const) if (want(id) || (id === "DRCTL" && (want("DR3") || want("DR10") || want("DRM")))) {
    try {
      const b = await mkBook("rc", VARS.S, 20_000n * U);
      const [alice, carol, dave, bob, erin] = await Promise.all([0, 1, 2, 3, 4].map(() => mkTaker(60_000n * U)));
      const oa = await code([open(b, alice, true, 1_000_000n)], [alice.kp]);
      const m0 = await measure(`${id}0.at-100-alice-only`, b, bob, erin, `alice 1 u long at 100 ${oa}`);
      if (peak) {
        const n1 = await moveTo2(b.M, peak);
        const oc = await code([open(b, carol, true, y)], [carol.kp]); const od = await code([open(b, dave, false, y)], [dave.kp]);
        await measure(`${id}1.at-peak-with-pair`, b, bob, erin, `${n1} cranks to ${peak}; carol long / dave short ${u(y)} u: ${oc}/${od}`);
        const cc = await exitCode(b, carol), cd = await exitCode(b, dave);
        await measure(`${id}2.at-peak-pair-closed`, b, bob, erin, `carol/dave close ${cc}/${cd}`);
        await moveTo2(b.M, 100_000_000n);
      }
      const t = await tail(id, b, bob, erin);
      if (id === "DRCTL") ctl.DR = t; else cmp(id, t, ctl.DR, `peak ${peak}, pair closed, alice still open`);
      info(`${id}9.summary`, `start aMax ${usd(m0.aMax)}, open L/S ${u(m0.qL)}/${u(m0.qS)}; back at 100 aMax ${usd(t.m3.aMax)}, open L/S ${u(t.m3.qL)}/${u(t.m3.qS)}; hedged ${t.ob}/${t.oe} then aMax ${usd(t.a4)}`);
    } catch (e: any) { crash(id, e); }
    await conservation(`${id}Z.conservation`);
  }
  // ---- DRM (PREREVIEW-A HIGH-1): four 1-atom cohorts on the way down from 300 force an overflow merge; after eve closes, back at 100
  //      equals DRCTL (A merges the narrowest epoch-adjacent pair, eve's own; the two-oldest rule folded alice's [100] into [100,300]) ----
  if (want("DRM") && !LEGACY) {
    try {
      const b = await mkBook("rc", VARS.S, 20_000n * U);
      const [alice, bob, erin, ...eves] = await Promise.all([0, 1, 2, 3, 4, 5, 6].map(() => mkTaker(60_000n * U)));
      const oa = await code([open(b, alice, true, 1_000_000n)], [alice.kp]);
      await measure("DRM0.at-100-alice-only", b, bob, erin, `alice 1 u long at 100 ${oa}`);
      const marks = [300_000_000n, 240_000_000n, 190_000_000n, 150_000_000n]; const eo: string[] = [];
      for (let i = 0; i < 4; i++) { await moveTo2(b.M, marks[i]); eo.push(await code([open(b, eves[i], true, 1n)], [eves[i].kp])); }
      const sM = await stOf(b); const alk = (sM.c.cohorts ?? []).find((k: any) => k.live && k.lo === 100_000_000n);
      check("DRM1.merge-spares-alices-cohort", eo.every((x) => x === "LANDED") && !!alk && alk.hi === 100_000_000n && (sM.c.cohorts ?? []).filter((k: any) => k.live).length === 4,
        `eve atoms at 300/240/190/150: ${eo.join("/")}; ${coStr(sM.c)}`);
      const ec: string[] = []; for (const e of eves.slice(0, 4)) ec.push(await exitCode(b, e));
      const sE = await stOf(b);
      info("DRM2.eves-closed", `eve closes ${ec.join("/")}; ${coStr(sE.c)}`);
      await moveTo2(b.M, 100_000_000n);
      const t = await tail("DRM", b, bob, erin); cmp("DRM", t, ctl.DR, "four eve atoms on the way down (one overflow merge), all closed, alice still open");
    } catch (e: any) { crash("DRM", e); }
    await conservation("DRMZ.conservation");
  }
  // ---- XCO (PREREVIEW-A MED-1): an older cohort's record exits inside a younger cohort's band (outside its own); the younger cohort's
  //      lock is kept because every cohort is charged on the hull of its band and the evaluated cohort's (LP 5,000) ----
  if (want("XCO") && !LEGACY) {
    try {
      const b = await mkBook("rc", VARS.S, 5_000n * U);
      const [syb, h] = await Promise.all([0, 1].map(() => mkTaker(60_000n * U)));
      await moveTo2(b.M, 125_000_000n); const os = await code([open(b, syb, false, 20_000_000n)], [syb.kp]);
      await moveTo2(b.M, 100_000_000n); const oh1 = await code([open(b, h, true, 10_000_000n)], [h.kp]);
      await moveTo2(b.M, 115_000_000n); const oh2 = await code([open(b, h, true, 10_000_000n)], [h.kp]);
      const s1 = await stOf(b); const w = await wdMax(b); const s2 = await stOf(b);
      check("XCO1.chain-bound-equals-hull-model", os === "LANDED" && oh1 === "LANDED" && oh2 === "LANDED" && w.code === "LANDED" && near(w.took, s1.head) && w.over === OILOCK,
        `sybil 20 u short at 125, h 10+10 u long at 100/115: ${os}/${oh1}/${oh2}; ${coStr(s1.c)}; LP withdraws ${usd(w.took)} (model ${usd(s1.head)}, bind at ${s1.lm.lp.bindAt}; 1 more ${w.over}); V after ${usd(s2.V)}`);
      await moveTo2(b.M, 81_000_000n); const xs = await exitCode(b, syb); const s3 = await stOf(b);
      const hk = (s3.c.cohorts ?? []).find((k: any) => k.live && k.lo === 100_000_000n);
      check("XCO2.younger-cohort-lock-kept-after-cross-exit", xs === "LANDED" && !!hk && s3.lm.lp.ok0,
        `mark 81 (inside h's band, outside the sybil's): sybil exits ${xs}; ${coStr(s3.c)}; lock at every cohort end: ${s3.lm.lp.ok0} (binding ${s3.lm.lp.bindAt}: head ${usd(s3.lm.lp.head)})`);
      const ch = await exitCode(b, h); info("XCO3.h-closes", `h closes at 81: ${ch}`);
    } catch (e: any) { crash("XCO", e); }
    await conservation("XCOZ.conservation");
  }
  // ---- PINCTL / PINF (free pin) / PINH (held pin: the disclosed residual) (LP 5,000) ----
  for (const [id, mode] of [["PINCTL", 0], ["PINF", 1], ["PINH", 2]] as const) if (want(id) || (id === "PINCTL" && (want("PINF") || want("PINH")))) {
    try {
      const b = await mkBook("rc", VARS.S, 5_000n * U);
      const [alice, eve, bob, erin] = await Promise.all([0, 1, 2, 3].map(() => mkTaker(60_000n * U)));
      const oa = await code([open(b, alice, true, 1_000_000n)], [alice.kp]);
      await measure(`${id}0.start`, b, bob, erin, `alice 1 u long at 100 ${oa}`);
      await moveTo2(b.M, 300_000_000n);
      let eo = "skip", ec = "skip"; const t0 = parsePortfolio(await acct(eve.pfl)).capital;
      if (mode) { eo = await code([open(b, eve, true, 1n)], [eve.kp]); if (mode === 1) ec = await exitCode(b, eve); }
      const t1 = parsePortfolio(await acct(eve.pfl)) as any; const sP = await stOf(b);
      info(`${id}1.eve-at-300`, `eve 1 atom long ${eo}, close ${ec}; eve leg ${await takerLeg(b, eve)}, IM held ${usd(t1.totalIm ?? 0n)}, capital spent ${usd(t0 - t1.capital)}; ${hd(sP)}`);
      await moveTo2(b.M, 100_000_000n);
      const t = await tail(id, b, bob, erin);
      if (id === "PINCTL") ctl.PIN = t;
      else if (mode === 1) cmp(id, t, ctl.PIN, `eve's 1-atom round trip at 300, holds nothing (${await takerLeg(b, eve)})`);
      else {
        info(`${id}5.held-atom-pins-its-own-cohort`, `eve holds 1 atom from 300 (${await takerLeg(b, eve)}): back at 100 LP aMax ${usd(t.m3.aMax)} vs control ${usd(ctl.PIN?.m3.aMax ?? 0n)}; open L/S ${u(t.m3.qL)}/${u(t.m3.qS)} u vs ${u(ctl.PIN?.m3.qL ?? 0n)}/${u(ctl.PIN?.m3.qS ?? 0n)} u; hedged ${t.ob}/${t.oe}, aMax ${usd(t.a4)} vs ${usd(ctl.PIN?.a4 ?? 0n)}`);
        const ce = await exitCode(b, eve); const s6 = await stOf(b); const b6 = await bisect(b);
        const ok = ce === "LANDED" && !(s6.c.cohorts ?? []).some((k: any) => k.live && k.hi >= 300_000_000n);
        check(`${id}6.eve-close-drops-her-cohort`, ok, `eve closes ${ce}; ${hd(s6)}; LP aMax ${usd(b6.aMax)} vs live ${usd(liveHead(s6))}`);
      }
    } catch (e: any) { crash(id, e); }
    await conservation(`${id}Z.conservation`);
  }
  // ---- SIG (PREREVIEW-v8f HIGH-2): σ lowering under open records; variant M, LP 2,000 ----
  if (want("SIG")) {
    try {
      const b = await mkBook("rc", VARS.M, 2000n * U);
      const alice = await mkTaker(30_000n * U);
      const s0 = await stOf(b);
      const sd = (pad: bigint, lock: boolean) => rc.setDials(RP, { cfg: b.rc.cfg, riskAuth: riskAuth.publicKey, market: b.M.market, lambdaBps: s0.c.lambdaBps, kinkBps: s0.c.kinkBps, utilMaxBps: s0.c.utilMaxBps,
        thr: s0.c.thr as [bigint, bigint, bigint], lev: s0.c.lev as [bigint, bigint, bigint], padBps: pad, ...(lock ? { lock: { lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS } } : {}) });
      const r1 = await code([sd(5000n, true)], [riskAuth]);
      const oa = await code([open(b, alice, true, 20_000_000n)], [alice.kp]);
      const w1 = await wdMax(b); const s1 = await stOf(b);
      const r2 = await code([sd(2000n, false)], [riskAuth]); const w2 = await wdMax(b); const s2 = await stOf(b);
      info(`SIG1.path`, `σ→5000 ${r1}; alice 20 u long ${oa}; LP takes ${usd(w1.took)} (${w1.code}, 1 more ${w1.over}); ${hd(s1)}; σ→2000 ${r2}; LP takes ${usd(w2.took)} more; σ now ${s2.c.padBps}`);
      check("SIG2.sigma-lowering-refused-while-open", r1 === "LANDED" && oa === "LANDED" && r2 === LPLOCK && s2.c.padBps === 5000n && w2.took === 0n, `σ lowering under alice's record: ${r2} (want ${LPLOCK}); σ ${s2.c.padBps}; LP took ${usd(w2.took)} after it`);
      await moveTo2(b.M, 140_000_000n); const s3 = await stOf(b);
      const ca = await exitCode(b, alice); const s4 = await stOf(b);
      check("SIG3.alice-closes-at-140", ca === "LANDED", `${hd(s3)}; alice close ${ca}; leg after ${await takerLeg(b, alice)}; LP V after ${usd(s4.V)}`);
      const r3 = await code([sd(2000n, false)], [riskAuth]); const s5 = await stOf(b);
      check("SIG4.lowering-lands-when-flat", r3 === "LANDED" && s5.c.padBps === 2000n, `records ${s5.c.rcLong}/${s5.c.rcShort}: σ→2000 ${r3}, σ ${s5.c.padBps}`);
    } catch (e: any) { crash("SIG", e); }
    await conservation("SIGZ.conservation");
  }
  // ---- FEE (PREREVIEW-v8f MED-1): the chain's LpWithdraw bound equals the client model WITH the exit fee in the charge; the fee term
  //      at the binding end is larger than TOL, so a charge without it is caught (A only; LP 20,000) ----
  if (want("FEE") && !LEGACY) {
    try {
      const b = await mkBook("rc", VARS.S, 20_000n * U);
      const [alice, bob] = await Promise.all([0, 1].map(() => mkTaker(60_000n * U)));
      const oa = await code([open(b, alice, true, 20_000_000n)], [alice.kp]); const ob = await code([open(b, bob, false, 5_000_000n)], [bob.kp]);
      // mark 90: the LP (short 15 u) gains live, so the cohort end 100 binds; there the band terms are 0 and only the fee is charged
      const n1 = await moveTo2(b.M, 90_000_000n);
      const s = await stOf(b); const bs = await bisect(b);
      const x = s.lm.lp.bindAt ?? s.mark; const cos = (s.c.cohorts ?? []).filter((k: any) => k.live);
      const fee = cos.reduce((t: bigint, k: any) => t + rc.coChargeOne(k.lo, k.hi, x, k.aL, k.aS, s.c.padBps, s.m.tradeFeeBps) - rc.coChargeOne(k.lo, k.hi, x, k.aL, k.aS, s.c.padBps, 0n), 0n);
      check("FEE1.chain-bound-equals-model-with-fee", oa === "LANDED" && ob === "LANDED" && near(bs.aMax, s.head) && fee > TOL && bs.overCode === OILOCK && s.lm.lp.bindAt === 100_000_000n && s.head + TOL < liveHead(s),
        `alice 20 u long, bob 5 u short at 100: ${oa}/${ob}; ${n1} cranks to ${s.mark}; ${coStr(s.c)}; chain aMax ${usd(bs.aMax)} (1 more ${bs.overCode}) vs model ${usd(s.head)} (bind at ${x}); fee term ${usd(fee)} (fee ${s.m.tradeFeeBps} bps); live headroom ${usd(liveHead(s))}`);
      const ca = await exitCode(b, alice), cb = await exitCode(b, bob);
      const s2 = await stOf(b); check("FEE2.holders-close", ca === "LANDED" && cb === "LANDED" && (s2.c.cohorts ?? []).every((k: any) => !k.live), `alice ${ca}, bob ${cb}; ${coStr(s2.c)}`);
    } catch (e: any) { crash("FEE", e); }
    await conservation("FEEZ.conservation");
  }
  // ---- COH (A mechanics): width rule, joins, drop-out, overflow merge, record epochs (A only) ----
  if (want("COH") && !LEGACY) {
    try {
      const b = await mkBook("rc", VARS.S, 50_000n * U);
      const ts = await Promise.all([0, 1, 2, 3, 4, 5, 6, 7].map(() => mkTaker(60_000n * U)));
      const rec = async (t: TK) => rc.parseTakerRec(await acct(rc.deriveTakerRec(RP, b.rc.cfg, t.pfl)[0]));
      const live = (s: any) => (s.c.cohorts ?? []).filter((k: any) => k.live);
      const o0 = await code([open(b, ts[0], true, 1_000_000n)], [ts[0].kp]); const s0 = await stOf(b);
      const o1 = await code([open(b, ts[1], false, 1_000_000n)], [ts[1].kp]); const s1 = await stOf(b);
      check("COH1.fresh-opens-join-the-newest", o0 === "LANDED" && o1 === "LANDED" && live(s1).length === 1 && live(s1)[0].aL === 1_000_000n && live(s1)[0].aS === 1_000_000n && (await rec(ts[0])).epoch === (await rec(ts[1])).epoch,
        `t0 long / t1 short 1 u at 100: ${o0}/${o1}; ${coStr(s1.c)}; epochs ${(await rec(ts[0])).epoch}/${(await rec(ts[1])).epoch}`);
      await moveTo2(b.M, 115_000_000n); const o2 = await code([open(b, ts[2], true, 1_000_000n)], [ts[2].kp]); const s2 = await stOf(b);
      check("COH2.within-width-extends", o2 === "LANDED" && live(s2).length === 1 && live(s2)[0].lo === 100_000_000n && live(s2)[0].hi === 115_000_000n, `t2 at 115: ${o2}; ${coStr(s2.c)}`);
      await moveTo2(b.M, 125_000_000n); const o3 = await code([open(b, ts[3], true, 1_000_000n)], [ts[3].kp]); const s3 = await stOf(b);
      check("COH3.beyond-width-new-cohort", o3 === "LANDED" && live(s3).length === 2 && live(s3).some((k: any) => k.lo === 125_000_000n && k.hi === 125_000_000n) && (await rec(ts[3])).epoch === s3.c.coEpoch,
        `t3 at 125 (100·1.2 < 125): ${o3}; ${coStr(s3.c)}; t3 epoch ${(await rec(ts[3])).epoch}, coEpoch ${s3.c.coEpoch}`);
      await moveTo2(b.M, 160_000_000n); const o4 = await code([open(b, ts[4], true, 1_000_000n)], [ts[4].kp]);
      await moveTo2(b.M, 195_000_000n); const o5 = await code([open(b, ts[5], true, 1_000_000n)], [ts[5].kp]); const s5 = await stOf(b);
      check("COH4.four-cohorts", o4 === "LANDED" && o5 === "LANDED" && live(s5).length === 4, `t4 at 160 ${o4}, t5 at 195 (160·1.2 < 195) ${o5}; ${coStr(s5.c)}`);
      // overflow: the narrowest epoch-adjacent pair ([160] + [195]: 1.219 < [100,115]+[125]: 1.25) merges, not the two oldest
      await moveTo2(b.M, 250_000_000n); const o6 = await code([open(b, ts[6], true, 1_000_000n)], [ts[6].kp]); const s6 = await stOf(b);
      const merged = live(s6).find((k: any) => k.lo === 160_000_000n);
      check("COH5.overflow-merges-the-narrowest-adjacent-pair", o6 === "LANDED" && live(s6).length === 4 && !!merged && merged.hi === 195_000_000n && merged.aL === 2_000_000n &&
        live(s6).some((k: any) => k.lo === 100_000_000n && k.hi === 115_000_000n) && live(s6).some((k: any) => k.lo === 125_000_000n && k.hi === 125_000_000n) && (await rec(ts[6])).epoch === s6.c.coEpoch,
        `t6 at 250: ${o6}; ${coStr(s6.c)} (want [160,195] merged; [100,115] and [125] untouched)`);
      // a fresh open joins ANY live cohort within the width (here the oldest), not only the newest: no slot burned, no merge
      await moveTo2(b.M, 100_000_000n); const o7 = await code([open(b, ts[7], false, 1_000_000n)], [ts[7].kp]); const s6b = await stOf(b);
      const a6 = live(s6b).find((k: any) => k.lo === 100_000_000n);
      check("COH5b.fresh-open-joins-an-older-cohort-within-width", o7 === "LANDED" && live(s6b).length === 4 && !!a6 && a6.aS === 2_000_000n && (await rec(ts[7])).epoch === a6.fe && s6b.c.coEpoch === s6.c.coEpoch,
        `t7 short 1 u at 100: ${o7}; ${coStr(s6b.c)}; t7 epoch ${(await rec(ts[7])).epoch}`);
      const c3 = await exitCode(b, ts[3]); const s7 = await stOf(b);
      check("COH6.empty-cohort-drops-out", c3 === "LANDED" && !live(s7).some((k: any) => k.lo === 125_000_000n), `t3 closes (alone in [125]): ${c3}; ${coStr(s7.c)}`);
      const c5 = await exitCode(b, ts[5]); const s8 = await stOf(b); const m8 = live(s8).find((k: any) => k.lo === 160_000_000n);
      check("COH7.merged-cohort-keeps-counting", c5 === "LANDED" && !!m8 && m8.aL === 1_000_000n && m8.hi === 195_000_000n, `t5 (merged in) closes: ${c5}; ${coStr(s8.c)}`);
      // a continuing record within the width extends its own cohort in place
      await moveTo2(b.M, 110_000_000n); const oA = await code([open(b, ts[0], true, 1_000_000n)], [ts[0].kp]); const s9 = await stOf(b);
      check("COH8.continuing-record-joins-own-cohort-within-width", oA === "LANDED" && (await rec(ts[0])).mag === 2_000_000n && live(s9).some((k: any) => k.lo === 100_000_000n && k.hi === 115_000_000n && k.aL === 3_000_000n), `t0 adds 1 u at 110: ${oA}; ${coStr(s9.c)}`);
      // beyond the width (not sole) it moves alone to a new hull cohort; its old cohort keeps its range
      await moveTo2(b.M, 125_000_000n); const oB = await code([open(b, ts[2], true, 1_000_000n)], [ts[2].kp]); const s10 = await stOf(b);
      check("COH8b.continuing-record-beyond-width-moves-alone", oB === "LANDED" && (await rec(ts[2])).epoch === s10.c.coEpoch && live(s10).some((k: any) => k.lo === 100_000_000n && k.hi === 125_000_000n && k.aL === 2_000_000n && k.aS === 0n) &&
        live(s10).some((k: any) => k.lo === 100_000_000n && k.hi === 115_000_000n && k.aL === 2_000_000n), `t2 adds 1 u at 125: ${oB}; ${coStr(s10.c)}`);
      // compute units with 4 live cohorts, 3 of them wide (7 lock ends, each with the 4-slot hull charge): a gated open and an LpWithdraw
      { const cOpen = await cuOf([open(b, ts[1], false, 1_000_000n)], [ts[1].kp]); const cWd = await cuOf(await wdIxs(b, 1n), [signerOf(b)]);
        check("COH10.compute-units-within-budget", cOpen.ok && cWd.ok && cOpen.cu < 1_000_000n && cWd.cu < 1_000_000n,
          `${coStr((await stOf(b)).c)}; gated open 1 u: ${cOpen.cu} CU (${cOpen.ok ? "ok" : "fails"}); LpWithdraw 1 atom: ${cWd.cu} CU (${cWd.ok ? "ok" : "fails"}); tx limit 1,400,000`); }
      await conservation("COH9.conservation-mid");
      for (const t of ts) if (await takerLeg(b, t) !== "flat") await exitCode(b, t);
      const sZ = await stOf(b);
      check("COH9.all-flat-no-cohort", sZ.c.rcLong === 0n && sZ.c.rcShort === 0n && live(sZ).length === 0, `everyone closed: records ${sZ.c.rcLong}/${sZ.c.rcShort}; ${coStr(sZ.c)}`);
    } catch (e: any) { crash("COH", e); }
    await conservation("COHZ.conservation");
  }
  // ---- GROW (A only): a 552 B cfg grows in place; v2 record in the legacy cohort ----
  if (want("GROW") && !LEGACY) {
    try {
      const b = await mkBook("rc", VARS.S, 5_000n * U);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, 2_000_000n)], [alice.kp]); const ob = await code([open(b, bob, false, 1_000_000n)], [bob.kp]);
      const recA = rc.deriveTakerRec(RP, b.rc.cfg, alice.pfl)[0];
      // craft the v8f layout: cfg 552 B with the range word (lo = hi = 100 via p0 tag), records v2 (80 B)
      const cfgD = await acct(b.rc.cfg); const c552 = Buffer.from(cfgD.subarray(0, 552));
      const w496 = (0xe8n << 56n) | (100_000_000n << 16n) | (c552.readBigUInt64LE(496) & 0xffffn); c552.writeBigUInt64LE(w496, 496);
      await setAcct(b.rc.cfg, c552);
      for (const t of [alice, bob]) { const k = rc.deriveTakerRec(RP, b.rc.cfg, t.pfl)[0]; const d = Buffer.from((await acct(k)).subarray(0, 80)); d.writeUInt8(2, 6); await setAcct(k, d); }
      const tr = await code([open(b, bob, false, 1_000_000n)], [bob.kp]);
      const need = await rentFor(rc.RC_CFG_SIZE); const cur = (await conn.getAccountInfo(b.rc.cfg))!.lamports;
      const gr = await code([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: b.rc.cfg, lamports: rc.topUpFor(cur, need) }), rc.growCfg(RP, { cfg: b.rc.cfg, market: b.M.market })], []);
      const s1 = await stOf(b); const lg = (s1.c.cohorts ?? []).filter((k: any) => k.live);
      check("GROW1.trade-refused-before-grow", tr !== "LANDED", `552 B cfg: a trade before GrowCfg: ${tr}`);
      check("GROW2.grow-lands-legacy-cohort-holds-records", oa === "LANDED" && ob === "LANDED" && gr === "LANDED" && (await acct(b.rc.cfg)).length === rc.RC_CFG_SIZE && lg.length === 1 && lg[0].fe === 0n && lg[0].aL === 2_000_000n && lg[0].aS === 1_000_000n && lg[0].lo === 100_000_000n && lg[0].hi === 100_000_000n && s1.c.padBps === 2000n,
        `GrowCfg ${gr}; size ${(await acct(b.rc.cfg)).length}; ${coStr(s1.c)}; σ ${s1.c.padBps}`);
      const ca = await exitCode(b, alice, 1_000_000n); const s2 = await stOf(b);
      check("GROW3.v2-record-exits-from-legacy-cohort", ca === "LANDED" && (s2.c.cohorts ?? []).some((k: any) => k.live && k.fe === 0n && k.aL === 1_000_000n), `alice (v2 record) reduces 1 u: ${ca}; ${coStr(s2.c)}`);
      await moveTo2(b.M, 130_000_000n);
      const o2 = await code([open(b, alice, true, 1_000_000n)], [alice.kp]);
      const need2 = await rentFor(rc.REC_SIZE); const cur2 = (await conn.getAccountInfo(recA))!.lamports;
      const up = await code([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: recA, lamports: rc.topUpFor(cur2, need2) }), rc.initRec(RP, { cfg: b.rc.cfg, payer: funder.publicKey, takerPortfolio: alice.pfl })], []);
      const o3 = await code([open(b, alice, true, 1_000_000n)], [alice.kp]); const s3 = await stOf(b); const r3 = rc.parseTakerRec(await acct(recA));
      check("GROW4.v2-open-needs-upgrade", o2 === String(RERR.recMismatch) && up === "LANDED" && o3 === "LANDED" && r3.version === 3 && r3.epoch === s3.c.coEpoch && r3.epoch > 0n,
        `alice opens at 130 (beyond the legacy cohort's width) on the v2 record: ${o2} (want ${RERR.recMismatch}); InitRec upgrade ${up}; open again ${o3}; record v${r3.version} epoch ${r3.epoch}; ${coStr(s3.c)}`);
      await moveTo2(b.M, 100_000_000n);
      const ca2 = await exitCode(b, alice), cb2 = await exitCode(b, bob); const s4 = await stOf(b);
      check("GROW5.everyone-closes", ca2 === "LANDED" && cb2 === "LANDED" && s4.c.rcLong === 0n && s4.c.rcShort === 0n, `alice ${ca2}, bob ${cb2}; ${coStr(s4.c)}`);
    } catch (e: any) { crash("GROW", e); }
    await conservation("GROWZ.conservation");
  }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => x.ok === false).length, ok = rows.filter((x) => x.ok === true).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ risk: RP.toBase58(), rows, passed: ok, failed }, null, 1));
  console.log(`\nRC-COHORT E2E: ${ok} ok / ${failed} failed / ${rows.filter((x) => x.ok === null).length} info`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nRC-COHORT E2E: ${rows.filter((x) => x.ok === true).length} ok / ${rows.filter((x) => x.ok === false).length + 1} failed (fatal)`); process.exit(1); });
