/**
 * RC v8e: the LpWithdraw anchor mark p0. While the RC cfg has open holder records (rcLong + rcShort > 0) on a market that is not
 * RESOLVED / TOMBSTONED, an LpWithdraw from the LP must leave the LP lock holding at the anchor mark p0 (the mark of the fill that opened
 * the records, stored in the cfg word @496 bits 16-55, `RiskController.lean` `anchorP0` / `lpHeadP`) as well as at the live mark: the
 * requirement at p0 on the CURRENT exposure, within the settled equity re-marked to p0. Fills never move p0; records at zero clear it.
 * Spec: docs/risk-spec-2.11.md "The anchor". Two-sided (ROOTCAUSE-v8d-anchor.md): ratchet rows (council lean-ltv-r6) must stay closed and
 * liveness rows (council lean-ltv-r8 XGR, peak OI, realized gains, many fills) must open. P* = plain RC LP (lpAuth = a key);
 * L* = under an LTV with no creator lock of its own (LTV v6 ad3be625; the LTV v7 lock 1128 would hide the RC). Defensive, local surfpool only.
 *   PRW / LRW: hedged pair alice long / bob short 20 u at mark 100; the LP withdraws to the bound (bisected by simulation), then at 84 / 70.56 /
 *     59.27 / 49.79 / 41.82, then the mark returns to 119 and both holders close in full.   RKD: same book, second withdrawal at 81, closes at 119.
 *     RKM: max-leverage market, alice long only, second withdrawal at 85, close at 115.
 *   PWT: no withdrawal at the anchor; the first withdrawal after the mark falls to 84 is bounded by the headroom at p0.
 *   PDO: a dust open at 84 by a third party does not move p0.   PSD: a σ raise (SetDials) checks the lock at p0 at the new σ (PSD2: refused
 *     when only the lock at p0 fails).   PUL: a leg that lost since p0 is credited back by the re-mark (only the live lock binds).
 *   PUP (CHEAT): a v8c / v8d cfg upgraded in place (no p0 stored): the first withdrawal under open records stores p0 at its own check.
 *   PRO: under open records the cfg must be passed writable (1029); flat, a read-only cfg still works (the LTV passes it read-only).
 *   PRV (CHEAT): records open on a RESOLVED market: the anchor rule does not apply.   PRKM4a / PRKM6: records at zero clear p0; a new holder
 *     stores a new p0.
 *   XGR (council r8 attacker): eve's transient max open, a covered close and a 1-atom hold no longer lock the LP: it withdraws to the
 *     requirement for the CURRENT exposure.   PKO: the same with ordinary peak OI and no attacker.   PRG: gains the LP realized from a
 *     holder's losing close are withdrawable while another holder stays open.   PMF: many fills across a drifted mark keep p0; the LP is
 *     held to the lock at p0 on the whole exposure; every holder closes at 119.
 * Env: SCEN=comma list (PRW,PRKD,PRKM,PWT,PDO,PSD,PUP,PRO,PRV,LRW,LRKD,LRKM,XGR,PKO,PRG,PMF,PUL; default all). LTV_ID = an LTV v6 (ad3be625) program.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, marketParamsProblem } from "../../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE } from "../../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../../work/percolator-cli-local/src/lean/pyth.js";
import { mockPythBytes, clusterClock, MOCK_PYTH } from "../../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import * as rc from "../../client/risk.js";
import { RC_CFG_SIZE, deriveRcPda, Dials, RERR, parseRiskCfg } from "../../client/risk.js";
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
  console.log(`rc-ratchet e2e: RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} ltv ${LP_ID.toBase58()} relay ${FR.toBase58()}`);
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
    const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE), xl = await newAcct(P, PORTFOLIO_SIZE), xs = await newAcct(P, PORTFOLIO_SIZE);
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
    return { f, m, c, lm, V: f.capital + f.totalLockedMm, mark: m.markPrice, p0: c.anchorP0, head: lm.lp.head, lpLeg: l ? `${l.sideName} ${l.rawBasis}` : "flat" }; };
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
  // ---- RW (council lean-ltv-r6 attacker): the walk down, for a plain RC LP (PRW) and under an LTV v6 (LRW) ----
  for (const [id, kind] of [["PRW", "rc"], ["LRW", "ltv"]] as const) if (want(id)) {
    try {
      const b = await mkBook(kind, VARS.S, 2000n * U);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U); const X = 20_000_000n;
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]);
      const s0 = await stOf(b);
      const w1 = await wdMax(b);
      if (kind === "rc") check(`${id}1.first-withdrawal-to-the-bound`, oa === "LANDED" && ob === "LANDED" && w1.code === "LANDED" && w1.took === w1.aMax && w1.aMax > 0n,
        `opens ${oa}/${ob}; V ${usd(s0.V)}, p0 ${s0.p0} (mark ${s0.mark}), model headroom ${usd(s0.head)}; withdraw aMax ${w1.aMax} (${usd(w1.aMax)}): ${w1.code}, took ${w1.took}; 1 more atom: ${w1.over}`);
      else info(`${id}1.first-withdrawal`, `opens ${oa}/${ob}; V ${usd(s0.V)}; WithdrawJunior aMax ${w1.aMax}: ${w1.code}, took ${w1.took} (1 atom: ${w1.over}; the LTV passes the RC cfg read-only, so under open records the RC refuses ${OILOCK})`);
      const steps = [84_000_000n, 70_560_000n, 59_270_000n, 49_790_000n, 41_820_000n]; const took: bigint[] = [];
      for (let k = 0; k < steps.length; k++) {
        await moveTo(b.M, steps[k]); const w = await wdMax(b); took.push(w.took); const s = await stOf(b);
        check(`${id}2.${k}.withdrawal-after-down-move-admits-0`, w.took === 0n && w.aMax === 0n && w.over === OILOCK,
          `mark ${s.mark}: aMax ${w.aMax} (1 atom: ${w.over}) ${w.code}, took ${w.took}; V ${usd(s.V)} live req ${s.lm.lp.reqS} eq ${s.lm.lp.eq}; p0 ${s.p0}: req ${s.lm.lp.req0} eq ${s.lm.lp.eq0}`);
      }
      const later = took.reduce((x, y) => x + y, 0n);
      check(`${id}2t.later-take-is-zero`, later === 0n, `taken after the first: ${took.join(" + ")} = ${later} (${usd(later)}); first ${usd(w1.took)}; total ${usd(w1.took + later)} (RC 54f02ed6 + LTV v6: 1,369.33 of 2,006)`);
      const n = await moveTo(b.M, 119_000_000n); const s2 = await stOf(b);
      const ca = await exitCode(b, alice); const aA = await takerLeg(b, alice); const cb = await exitCode(b, bob); const bA = await takerLeg(b, bob);
      check(`${id}3.holders-full-closes-at-119`, ca === "LANDED" && cb === "LANDED" && aA === "flat" && bA === "flat", `mark -> ${s2.mark} in ${n} cranks (+19% vs the anchor 100); V ${usd(s2.V)}; alice ${ca} (${aA}), bob ${cb} (${bA})`);
      if (ca === "LANDED" && cb === "LANDED") await fullExit(b, `${id}4`);
    } catch (e: any) { crash(id, e); }
    await conservation(`${id}5.conservation`);
  }
  // ---- RKD / RKM (council lean-ltv-r6 risk seat): one move in the LP's favour, a second withdrawal, then a move back inside the first anchor's band ----
  for (const [id, kind, vk, oneSided, down, back] of [
     ["PRKD", "rc", "S", false, 81_000_000n, 119_000_000n], ["LRKD", "ltv", "S", false, 81_000_000n, 119_000_000n],
     ["PRKM", "rc", "M", true, 85_000_000n, 115_000_000n], ["LRKM", "ltv", "M", true, 85_000_000n, 115_000_000n]] as const) if (want(id)) {
    try {
      const b = await mkBook(kind, VARS[vk], 2000n * U);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U); const X = 20_000_000n;
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = oneSided ? "n/a" : await code([open(b, bob, false, X)], [bob.kp]);
      const w1 = await wdMax(b); const s1 = await stOf(b);
      info(`${id}1.first-withdrawal`, `${b.vr.name}; opens ${oa}/${ob}; withdraw aMax ${w1.aMax} (${usd(w1.aMax)}) at mark ${s1.mark}: ${w1.code}, took ${w1.took} (1 atom more: ${w1.over}); p0 ${s1.p0}`);
      const n1 = await moveTo(b.M, down); const w2 = await wdMax(b); const s2 = await stOf(b);
      check(`${id}2.second-withdrawal-admits-0`, w2.took === 0n && w2.over === OILOCK, `mark -> ${down} in ${n1}: aMax ${w2.aMax} (${usd(w2.aMax)}), 1 atom: ${w2.over}, ${w2.code}, took ${w2.took} (RC 54f02ed6: RKD 289.25, RKM 96.36); live req ${s2.lm.lp.reqS} eq ${s2.lm.lp.eq}; p0 ${s2.p0}: req ${s2.lm.lp.req0} eq ${s2.lm.lp.eq0}`);
      const n2 = await moveTo(b.M, back);
      const ca = await exitCode(b, alice); const aA = await takerLeg(b, alice);
      const cb = oneSided ? "n/a" : await exitCode(b, bob); const bA = oneSided ? "flat" : await takerLeg(b, bob);
      check(`${id}3.holders-full-closes`, ca === "LANDED" && (oneSided || cb === "LANDED") && aA === "flat" && bA === "flat", `mark ${down} -> ${back} in ${n2}; alice ${ca} (${aA}), bob ${cb} (${bA}); creator took ${usd(w1.took + w2.took)}`);
      if (id === "PRKM" && aA === "flat" && bA === "flat") {
        // records at zero clear p0; a new holder stores a new p0 at its own open
        const sf = await stOf(b);
        check("PRKM4a.records-flat-clear-p0", sf.c.rcLong === 0n && sf.c.rcShort === 0n && sf.p0 === 0n, `rcLong ${sf.c.rcLong} rcShort ${sf.c.rcShort}; p0 ${sf.p0} (want 0)`);
        const part = sf.V / 10n; const t0 = await tokBal(lpTok); const h1 = await code(await wdIxs(b, part), [lpk]); const th = (await tokBal(lpTok)) - t0;
        check("PRKM4b.flat-withdrawal-unbounded-by-the-old-budget", h1 === "LANDED" && th === part, `records flat, LP ${sf.lpLeg}: withdraw a tenth ${usd(part)}: ${h1}, took ${th}`);
        const carol = await mkTaker(30_000n * U); const oc = await code([open(b, carol, true, 2_000_000n)], [carol.kp]); const sc = await stOf(b);
        const w3 = await wdMax(b); const s3 = await stOf(b);
        check("PRKM6.new-holder-new-p0", oc === "LANDED" && sc.p0 === sc.mark && w3.code === "LANDED" && w3.took === w3.aMax && near(w3.took, sc.head) && w3.over === OILOCK && s3.p0 === sc.p0,
          `carol opens 2 u at ${sc.mark}: ${oc}; p0 ${sc.p0}; model headroom ${usd(sc.head)}; LP withdraws aMax ${w3.aMax} (${usd(w3.aMax)}): ${w3.code}, took ${w3.took}, 1 atom more: ${w3.over}; p0 after ${s3.p0}`);
        const cc = await exitCode(b, carol); info("PRKM6c.carol-close", `${cc} (${await takerLeg(b, carol)})`);
      } else if (aA === "flat" && bA === "flat") await fullExit(b, `${id}4`);
    } catch (e: any) { crash(id, e); }
    await conservation(`${id}5.conservation`);
  }
  // ---- PWT: no withdrawal at the anchor; after the mark falls, the first withdrawal is bounded by the budget stored at the opens ----
  if (want("PWT")) {
    try {
      const b = await mkBook("rc", VARS.S, 2000n * U);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U); const X = 20_000_000n;
      await code([open(b, alice, true, X)], [alice.kp]); await code([open(b, bob, false, X)], [bob.kp]);
      const s0 = await stOf(b); const budget = s0.head;
      await moveTo(b.M, 84_000_000n); const s1 = await stOf(b); const live = s1.lm.lp.eq - s1.lm.lp.reqS;
      const w = await wdMax(b);
      check("PWT1.first-withdrawal-after-fall-bounded-by-the-headroom-at-p0", s0.p0 === s0.mark && s1.p0 === s0.p0 && w.code === "LANDED" && near(w.took, budget) && w.over === OILOCK && w.took + TOL < live,
        `p0 ${s0.p0} stored at the opens (headroom there ${usd(budget)}); mark -> ${s1.mark}: live headroom (client model) ${usd(live)}, at p0 ${usd(s1.lm.lp.eq0 - s1.lm.lp.req0)}; withdraw aMax ${w.aMax}: ${w.code}, took ${w.took}, 1 atom more: ${w.over}`);
      await moveTo(b.M, 119_000_000n);
      const ca = await exitCode(b, alice), cb = await exitCode(b, bob);
      check("PWT3.holders-full-closes-at-119", ca === "LANDED" && cb === "LANDED", `alice ${ca} (${await takerLeg(b, alice)}), bob ${cb} (${await takerLeg(b, bob)})`);
    } catch (e: any) { crash("PWT", e); }
    await conservation("PWT5.conservation");
  }
  // ---- PDO: a dust open after the fall (any third party can send one) does not raise the budget ----
  if (want("PDO")) {
    try {
      const b = await mkBook("rc", VARS.S, 2000n * U);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U), eve = await mkTaker(1_000n * U); const X = 20_000_000n;
      await code([open(b, alice, true, X)], [alice.kp]); await code([open(b, bob, false, X)], [bob.kp]);
      const w1 = await wdMax(b); await moveTo(b.M, 84_000_000n);
      const oe = await code([open(b, eve, true, 1n)], [eve.kp]); const s = await stOf(b);
      const w2 = await wdMax(b);
      check("PDO2.dust-open-does-not-move-p0", oe === "LANDED" && s.p0 === 100_000_000n && w2.took === 0n && w2.over === OILOCK,
        `first withdrawal ${usd(w1.took)} at 100; mark 84; eve opens 1 atom: ${oe}; p0 ${s.p0}; live headroom (model) ${usd(s.lm.lp.eq - s.lm.lp.reqS)}, at p0 ${usd(s.lm.lp.eq0 - s.lm.lp.req0)}; withdraw aMax ${w2.aMax}, took ${w2.took}, 1 atom: ${w2.over}`);
    } catch (e: any) { crash("PDO", e); }
    await conservation("PDO5.conservation");
  }
  // ---- PSD: a σ raise (SetDials 2000 -> 3000, an anchor) lowers the budget to its own headroom ----
  if (want("PSD")) {
    try {
      const vr = VARS.S; const b = await mkBook("rc", vr, 4000n * U);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U); const X = 20_000_000n;
      await code([open(b, alice, true, X)], [alice.kp]); await code([open(b, bob, false, X)], [bob.kp]);
      const s0 = await stOf(b);
      const sd = await code([rc.setDials(RP, { cfg: b.rc.cfg, riskAuth: riskAuth.publicKey, market: b.M.market, lambdaBps: s0.c.lambdaBps, kinkBps: s0.c.kinkBps, utilMaxBps: s0.c.utilMaxBps,
        thr: s0.c.thr as [bigint, bigint, bigint], lev: s0.c.lev as [bigint, bigint, bigint], padBps: 3000n, lock: { lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS } })], [riskAuth]);
      const s1 = await stOf(b); const budget = s1.head;
      await moveTo(b.M, 84_000_000n); const w = await wdMax(b); const s2 = await stOf(b);
      check("PSD1.sigma-raise-held-at-p0", sd === "LANDED" && s1.c.padBps === 3000n && s1.p0 === s0.p0 && s0.p0 === s0.mark && budget + TOL < s0.head && w.code === "LANDED" && near(w.took, budget) && w.over === OILOCK,
        `p0 ${s0.p0}, headroom ${usd(s0.head)} at σ ${s0.c.padBps}; SetDials σ 3000 with the lock accounts: ${sd}; σ ${s1.c.padBps}, p0 ${s1.p0}, headroom ${usd(budget)}; mark -> ${s2.mark}: withdraw aMax ${w.aMax} (${usd(w.aMax)}): ${w.code}, took ${w.took}, 1 atom more: ${w.over}`);
    } catch (e: any) { crash("PSD", e); }
    await conservation("PSD5.conservation");
  }
  // ---- PSD2: after the mark moved in the LP's favour and it withdrew to the lock at p0, a σ raise that the live lock admits but the lock at
  //      p0 does not is refused (1035) ----
  if (want("PSD")) {
    try {
      const b = await mkBook("rc", VARS.S, 2000n * U);
      const alice = await mkTaker(30_000n * U); const oa = await code([open(b, alice, true, 20_000_000n)], [alice.kp]);
      await moveTo(b.M, 84_000_000n); const w = await wdMax(b); const s0 = await stOf(b);
      const live3 = rc.stressReq(s0.m, s0.lm.lp.W, 3000n, s0.lm.lp.L), at03 = rc.stressReq({ ...s0.m, markPrice: s0.p0 }, s0.lm.lp.W, 3000n, s0.lm.lp.L);
      const sd = await code([rc.setDials(RP, { cfg: b.rc.cfg, riskAuth: riskAuth.publicKey, market: b.M.market, lambdaBps: s0.c.lambdaBps, kinkBps: s0.c.kinkBps, utilMaxBps: s0.c.utilMaxBps,
        thr: s0.c.thr as [bigint, bigint, bigint], lev: s0.c.lev as [bigint, bigint, bigint], padBps: 3000n, lock: { lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS } })], [riskAuth]);
      const s1 = await stOf(b);
      check("PSD2.sigma-raise-refused-at-p0", oa === "LANDED" && w.code === "LANDED" && live3 <= s0.lm.lp.eq && at03 > s0.lm.lp.eq0 && sd === String(RERR.lpLock) && s1.c.padBps === 2000n,
        `alice 20 u long at 100 (p0 ${s0.p0}); mark 84: LP withdrew ${usd(w.took)} to its bound; σ 3000 would need live ${usd(live3)} of ${usd(s0.lm.lp.eq)}, at p0 ${usd(at03)} of ${usd(s0.lm.lp.eq0)}; SetDials σ 3000: ${sd} (want ${RERR.lpLock}); σ now ${s1.c.padBps}`);
    } catch (e: any) { crash("PSD2", e); }
    await conservation("PSD6.conservation");
  }
  // ---- PUL: the LP is long against a short holder and the mark fell (the leg lost since p0): the re-mark to p0 credits the loss back, so only
  //      the live lock binds ----
  if (want("PUL")) {
    try {
      const b = await mkBook("rc", VARS.S, 2000n * U);
      const bob = await mkTaker(30_000n * U); const ob = await code([open(b, bob, false, 20_000_000n)], [bob.kp]);
      await moveTo(b.M, 90_000_000n); await refresh(b, b.rc.lp); const s = await stOf(b); const live = s.lm.lp.eq - s.lm.lp.reqS, at0 = s.lm.lp.eq0 - s.lm.lp.req0;
      const noCredit = s.lm.lp.eq - s.lm.lp.req0; const w = await wdMax(b);
      check("PUL1.remark-credits-the-loss-since-p0", ob === "LANDED" && at0 > live && noCredit + TOL < live && w.code === "LANDED" && near(w.took, live) && w.over === OILOCK,
        `bob 20 u short at 100; mark ${s.mark}, LP ${s.lpLeg}; live headroom ${usd(live)}, at p0 ${usd(at0)} (without the credit ${usd(noCredit)}); LP withdraws aMax ${usd(w.aMax)}: ${w.code}, took ${usd(w.took)}; 1 atom more: ${w.over}`);
      await moveTo(b.M, 81_000_000n); const cb = await exitCode(b, bob);
      check("PUL2.bob-closes-at-81", cb === "LANDED", `bob ${cb} (${await takerLeg(b, bob)})`);
    } catch (e: any) { crash("PUL", e); }
    await conservation("PUL5.conservation");
  }
  // ---- PUP (CHEAT, surfnet_setAccount): a v8c cfg upgraded in place has code 0; the first withdrawal under open records anchors at its own check ----
  if (want("PUP")) {
    try {
      const b = await mkBook("rc", VARS.S, 2000n * U);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U); const X = 20_000_000n;
      await code([open(b, alice, true, X)], [alice.kp]); await code([open(b, bob, false, X)], [bob.kp]);
      const d = Buffer.from(await acct(b.rc.cfg)); const word = d.readBigUInt64LE(496); d.writeBigUInt64LE(word & 0xffffn, 496); await setAcct(b.rc.cfg, d);
      const s0 = await stOf(b);
      const w1 = await wdMax(b); const s1 = await stOf(b);
      check("PUP1.first-withdrawal-anchors-at-its-check", word >> 56n === 0xe8n && s0.p0 === 0n && w1.code === "LANDED" && w1.took > 0n && s1.p0 === s0.mark && w1.over === OILOCK,
        `word @496 ${word} -> ${word & 0xffffn} (a v8c word: p0 ${s0.p0}, σ ${s0.c.padBps}); withdraw aMax ${w1.aMax} (${usd(w1.aMax)}): ${w1.code}, took ${w1.took}; p0 after ${s1.p0}`);
      await moveTo(b.M, 84_000_000n); const w2 = await wdMax(b);
      check("PUP2.later-withdrawal-admits-0", w2.took === 0n && w2.over === OILOCK, `mark 84: aMax ${w2.aMax}, took ${w2.took}, 1 atom: ${w2.over}`);
      await moveTo(b.M, 119_000_000n); const ca = await exitCode(b, alice), cb = await exitCode(b, bob);
      check("PUP3.holders-full-closes-at-119", ca === "LANDED" && cb === "LANDED", `alice ${ca}, bob ${cb}`);
      // a v8d word (bits 16-63 = an old budget code, here a spent one: 1) reads as no p0: the first lock check under open records anchors
      const carol = await mkTaker(30_000n * U), dave = await mkTaker(30_000n * U);
      await moveTo(b.M, 100_000_000n); await code([open(b, carol, true, X)], [carol.kp]); await code([open(b, dave, false, X)], [dave.kp]);
      const d4 = Buffer.from(await acct(b.rc.cfg)); const w4 = d4.readBigUInt64LE(496); d4.writeBigUInt64LE((1n << 16n) | (w4 & 0xffffn), 496); await setAcct(b.rc.cfg, d4);
      const s4 = await stOf(b); const w5 = await wdMax(b); const s5 = await stOf(b); await moveTo(b.M, 84_000_000n); const w6 = await wdMax(b);
      check("PUP4.v8d-word-anchors-once", s4.p0 === 0n && w5.code === "LANDED" && s5.p0 === s4.mark && w6.took === 0n && w6.over === OILOCK,
        `v8d word (code 1, σ ${s4.c.padBps}): p0 ${s4.p0}; first withdrawal at ${s4.mark}: aMax ${usd(w5.aMax)} ${w5.code}; p0 after ${s5.p0}; at 84: aMax ${w6.aMax}, 1 atom: ${w6.over}`);
      await moveTo(b.M, 119_000_000n); const cc = await exitCode(b, carol), cd = await exitCode(b, dave);
      check("PUP5.holders-full-closes-at-119", cc === "LANDED" && cd === "LANDED", `carol ${cc}, dave ${cd}`);
    } catch (e: any) { crash("PUP", e); }
    await conservation("PUP5.conservation");
  }
  // ---- PRO: under open records the cfg must be writable (1029); flat, a read-only cfg works (the LTV's CPI passes it read-only) ----
  if (want("PRO")) {
    try {
      const b = await mkBook("rc", VARS.S, 2000n * U);
      const alice = await mkTaker(30_000n * U); const X = 20_000_000n;
      await code([open(b, alice, true, X)], [alice.kp]);
      const r1 = await code(await wdIxs(b, 1n * U, false), [lpk]); const r2 = await code(await wdIxs(b, 1n * U, true), [lpk]);
      check("PRO1.records-open-readonly-cfg-refused", r1 === OILOCK, `alice open; LP withdraw 1 USDC with the cfg read-only: ${r1} (want ${OILOCK})`);
      check("PRO2.records-open-writable-cfg-lands", r2 === "LANDED", `the same with the cfg writable: ${r2}`);
      const ca = await exitCode(b, alice); const r3 = await code(await wdIxs(b, 1n * U, false), [lpk]);
      check("PRO3.flat-readonly-cfg-lands", ca === "LANDED" && r3 === "LANDED", `alice closes: ${ca}; LP withdraw 1 USDC, cfg read-only: ${r3}`);
    } catch (e: any) { crash("PRO", e); }
    await conservation("PRO5.conservation");
  }
  // ---- PRV (CHEAT): records open (rcLong forced to 1) and the budget spent (code 1); the market status byte set to RESOLVED / TOMBSTONED ----
  if (want("PRV")) {
    try {
      const b = await mkBook("rc", VARS.S, 2000n * U);
      const d = Buffer.from(await acct(b.rc.cfg)); d.writeBigUInt64LE(1n, 440); await setAcct(b.rc.cfg, d);
      const r0 = await code(await wdIxs(b, 1n, false), [lpk]);
      check("PRV0.active-anchor-rule-applies", r0 === OILOCK, `ACTIVE, rcLong 1: withdraw 1 atom with the cfg read-only: ${r0} (want ${OILOCK})`);
      const mk = Buffer.from(await acct(b.M.market)); const st = async (x: number) => { const m2 = Buffer.from(mk); m2[4] = x; await setAcct(b.M.market, m2); };
      await st(2); const s = await stOf(b); const half = s.V / 2n; const t0 = await tokBal(lpTok); const r1 = await code(await wdIxs(b, half, false), [lpk]); const tk = (await tokBal(lpTok)) - t0;
      check("PRV1.resolved-anchor-rule-does-not-apply", r1 === "LANDED" && tk === half, `status RESOLVED, rcLong 1, cfg read-only: withdraw ${usd(half)}: ${r1}, took ${tk}`);
      await st(3); const r2 = await code(await wdIxs(b, 1n * U, false), [lpk]);
      info("PRV2.tombstoned", `status TOMBSTONED (Core a653dcf never writes it), rcLong 1, cfg read-only: withdraw 1 USDC: ${r2}`);
      await st(0);
    } catch (e: any) { crash("PRV", e); }
    await conservation("PRV5.conservation");
  }

  // ---- XGR (council lean-ltv-r8 attacker, atk-r8-grief.ts): a third party's transient max open, a covered close and a 1-atom hold ----
  if (want("XGR")) {
    try {
      const b = await mkBook("rc", VARS.S, 10_000n * U);
      const alice = await mkTaker(30_000n * U), eve = await mkTaker(60_000n * U), carol = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, 2_000_000n)], [alice.kp]);
      const s0 = await stOf(b); const bs0 = await bisect(b);
      info("XGR0.honest-state", `alice opens 2 u long: ${oa}; V ${usd(s0.V)}; p0 ${s0.p0}; model headroom ${usd(s0.head)}; LP aMax now ${usd(bs0.aMax)} (1 more: ${bs0.overCode})`);
      const q = await maxOpen(b, eve, true); const eCap0 = parsePortfolio(await acct(eve.pfl)).capital;
      const oe = await code([open(b, eve, true, q)], [eve.kp]); const s1 = await stOf(b);
      info("XGR1.eve-max-open", `eve opens ${q} qty (${usd(q)} u) long: ${oe}; p0 ${s1.p0}; records L ${s1.c.rcLong} S ${s1.c.rcShort}; model headroom ${usd(s1.head)}; refused above: ${await sim([open(b, eve, true, q + 1000n)], [eve.kp])}`);
      const ce = await exitCode(b, eve); const eL = await takerLeg(b, eve); const s2 = await stOf(b); const eCap1 = parsePortfolio(await acct(eve.pfl)).capital;
      const live2 = s2.lm.lp.eq - s2.lm.lp.reqS; const bs2 = await bisect(b);
      check("XGR2.after-eve-closes-lp-withdraws-to-the-current-requirement", ce === "LANDED" && eL === "flat" && s2.p0 === s0.p0 && near(bs2.aMax, s2.head) && bs2.aMax * 100n >= live2 * 99n && bs2.overCode === OILOCK,
        `eve covered close: ${ce} (${eL}); records L ${s2.c.rcLong} S ${s2.c.rcShort}; p0 ${s2.p0}; live headroom (model) ${usd(live2)}, model headroom ${usd(s2.head)}; LP aMax ${usd(bs2.aMax)} (v8d f61ecde4: 0.04; 1 more: ${bs2.overCode}); eve cost ${usd(eCap0 - eCap1)}`);
      const oc = await code([open(b, carol, true, 1_000_000n)], [carol.kp]); const od = await code([open(b, eve, true, 1n)], [eve.kp]);
      info("XGR3.carol-open-eve-dust", `carol opens 1 u: ${oc}; eve opens 1 atom: ${od} (${await takerLeg(b, eve)})`);
      const ca = await exitCode(b, alice); const cc = await exitCode(b, carol); const s4 = await stOf(b); const live4 = s4.lm.lp.eq - s4.lm.lp.reqS;
      const w4 = await wdMax(b); const s5 = await stOf(b);
      check("XGR5.eve-dust-hold-lp-withdraws-to-the-requirement", ca === "LANDED" && cc === "LANDED" && s4.c.rcLong > 0n && w4.code === "LANDED" && w4.took === w4.aMax && near(w4.took, s4.head) && w4.took * 100n >= live4 * 99n && w4.over === OILOCK && s5.lm.lp.ok && s5.lm.lp.ok0,
        `alice ${ca}, carol ${cc}; records L ${s4.c.rcLong} S ${s4.c.rcShort} (eve's atom); V ${usd(s4.V)}; live headroom ${usd(live4)}, model headroom ${usd(s4.head)}; LP withdraws aMax ${usd(w4.aMax)}: ${w4.code}, took ${usd(w4.took)} (v8d f61ecde4: 0.04), 1 atom more: ${w4.over}; after: V ${usd(s5.V)}, live req ${usd(s5.lm.lp.reqS)}, req at p0 ${usd(s5.lm.lp.req0)}`);
      const ed = await exitCode(b, eve); const s6 = await stOf(b);
      check("XGR7.eve-dust-close-lands", ed === "LANDED" && s6.c.rcLong === 0n && s6.p0 === 0n, `eve closes dust: ${ed}; records L ${s6.c.rcLong} S ${s6.c.rcShort}; p0 ${s6.p0}`);
      if (s6.c.rcLong === 0n && s6.c.rcShort === 0n) await fullExit(b, "XGR8");
    } catch (e: any) { crash("XGR", e); }
    await conservation("XGR9.conservation");
  }
  // ---- PKO: ordinary peak OI (no attacker): two honest holders fill the lock, then close; the LP's withdrawable follows exposure down ----
  if (want("PKO")) {
    try {
      const b = await mkBook("rc", VARS.S, 10_000n * U);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(60_000n * U), carol = await mkTaker(60_000n * U);
      const oa = await code([open(b, alice, true, 2_000_000n)], [alice.kp]); const s0 = await stOf(b);
      const qb = (await maxOpen(b, bob, true)) / 2n; const ob = await code([open(b, bob, true, qb)], [bob.kp]);
      const qc = await maxOpen(b, carol, true); const oc = await code([open(b, carol, true, qc)], [carol.kp]); const s1 = await stOf(b); const bs1 = await bisect(b);
      info("PKO1.peak", `alice 2 u: ${oa}; bob ${usd(qb)} u: ${ob}; carol ${usd(qc)} u: ${oc}; records L ${s1.c.rcLong}; p0 ${s1.p0}; model headroom ${usd(s1.head)}; LP aMax at the peak ${usd(bs1.aMax)}`);
      const cb = await exitCode(b, bob); const cc = await exitCode(b, carol); const s2 = await stOf(b); const live2 = s2.lm.lp.eq - s2.lm.lp.reqS;
      const w2 = await wdMax(b);
      check("PKO2.after-peak-closes-lp-withdraws-to-the-current-requirement", cb === "LANDED" && cc === "LANDED" && s2.p0 === s0.p0 && w2.code === "LANDED" && near(w2.took, s2.head) && w2.took * 100n >= live2 * 99n && w2.over === OILOCK,
        `bob ${cb}, carol ${cc} close; records L ${s2.c.rcLong} (alice); live headroom ${usd(live2)}, model headroom ${usd(s2.head)}; LP withdraws aMax ${usd(w2.aMax)}: ${w2.code}, took ${usd(w2.took)} (peak aMax ${usd(bs1.aMax)}); 1 atom more: ${w2.over}`);
      await moveTo(b.M, 119_000_000n); const ca = await exitCode(b, alice);
      check("PKO3.alice-closes-at-119", ca === "LANDED", `alice ${ca} (${await takerLeg(b, alice)})`);
    } catch (e: any) { crash("PKO", e); }
    await conservation("PKO5.conservation");
  }
  // ---- PRG: gains the LP realized from a holder's losing close are withdrawable while another holder stays open ----
  if (want("PRG")) {
    try {
      const b = await mkBook("rc", VARS.S, 2000n * U);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, 20_000_000n)], [alice.kp]); const ob = await code([open(b, bob, true, 1_000_000n)], [bob.kp]);
      const w1 = await wdMax(b); const s1 = await stOf(b);
      info("PRG1.withdraw-to-the-bound-at-p0", `alice 20 u ${oa}, bob 1 u ${ob} long at ${s1.mark}; p0 ${s1.p0}; LP withdraws ${usd(w1.took)} (${w1.code}); V ${usd(s1.V)}`);
      await moveTo(b.M, 90_000_000n); const ca = await exitCode(b, alice);
      await refresh(b, bob.pfl, b.rc.lp); const s2 = await stOf(b); const gain = s2.V - s1.V;
      const w2 = await wdMax(b); const s3 = await stOf(b);
      check("PRG2.realized-gains-withdrawable", ca === "LANDED" && gain > 0n && s2.p0 === s1.p0 && w2.code === "LANDED" && w2.took >= gain && near(w2.took, s2.head) && w2.over === OILOCK && s3.lm.lp.ok0,
        `mark 90: alice closes in full ${ca}; LP realized ${usd(gain)} (V ${usd(s1.V)} -> ${usd(s2.V)}); bob 1 u still open, p0 ${s2.p0}; live headroom ${usd(s2.lm.lp.eq - s2.lm.lp.reqS)}, at p0 ${usd(s2.lm.lp.eq0 - s2.lm.lp.req0)}; LP withdraws ${usd(w2.took)} (${w2.code}; v8d: 0, budget spent), 1 atom more: ${w2.over}`);
      await moveTo(b.M, 119_000_000n); const cb = await exitCode(b, bob);
      check("PRG3.bob-closes-at-119", cb === "LANDED", `bob ${cb} (${await takerLeg(b, bob)})`);
    } catch (e: any) { crash("PRG", e); }
    await conservation("PRG5.conservation");
  }
  // ---- PMF: many fills across a drifted mark; p0 stays; the LP is held to the lock at p0 on the whole exposure; closes at 119 ----
  if (want("PMF")) {
    try {
      const b = await mkBook("rc", VARS.S, 4000n * U);
      const T = await Promise.all(Array.from({ length: 5 }, () => mkTaker(30_000n * U)));
      const plan: [number, bigint, boolean, bigint][] = [[0, 100_000_000n, true, 10_000_000n], [1, 95_000_000n, true, 5_000_000n], [2, 90_000_000n, true, 5_000_000n],
        [3, 85_000_000n, true, 5_000_000n], [4, 85_000_000n, false, 3_000_000n], [1, 80_000_000n, true, 2_000_000n]];
      const p0s: bigint[] = []; const codes: string[] = [];
      for (const [i, px, buys, q] of plan) { await moveTo(b.M, px); codes.push(await code([open(b, T[i], buys, q)], [T[i].kp])); p0s.push((await stOf(b)).p0); }
      const pc = await exitCode(b, T[0], 2_000_000n); p0s.push((await stOf(b)).p0);
      check("PMF1.fills-never-move-p0", codes.every((c) => c === "LANDED") && pc === "LANDED" && p0s.every((x) => x === 100_000_000n), `fills ${codes.join(",")} at 100/95/90/85/85/80, alice partial close ${pc}; p0 after each: ${p0s.join(",")}`);
      const s = await stOf(b); const live = s.lm.lp.eq - s.lm.lp.reqS, at0 = s.lm.lp.eq0 - s.lm.lp.req0; const w = await wdMax(b);
      check("PMF2.withdrawal-held-to-the-lock-at-p0", at0 < live && w.code === "LANDED" && near(w.took, s.head) && w.over === OILOCK,
        `mark ${s.mark}, LP ${s.lpLeg}; live headroom ${usd(live)} (v8c would take this), at p0 ${usd(at0)}; LP withdraws aMax ${usd(w.aMax)}: ${w.code}, took ${usd(w.took)}; 1 atom more: ${w.over}`);
      await moveTo(b.M, 119_000_000n); const cs: string[] = []; for (const t of T) cs.push(await exitCode(b, t));
      check("PMF3.every-holder-closes-at-119", cs.every((c) => c === "LANDED"), `closes at 119: ${cs.join(",")}`);
    } catch (e: any) { crash("PMF", e); }
    await conservation("PMF5.conservation");
  }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => x.ok === false).length, ok = rows.filter((x) => x.ok === true).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ ltv: LP_ID.toBase58(), risk: RP.toBase58(), rows, passed: ok, failed }, null, 1));
  console.log(`\nRC-RATCHET E2E: ${ok} ok / ${failed} failed / ${rows.filter((x) => x.ok === null).length} info`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nRC-RATCHET E2E: ${rows.filter((x) => x.ok === true).length} ok / ${rows.filter((x) => x.ok === false).length + 1} failed (fatal)`); process.exit(1); });
