/**
 * RC v8h, option B (PROD-032): the LP lock while holder records are open. While the RC cfg has an open holder record (rcLong + rcShort > 0) on an
 * ACTIVE market, LpWithdraw from the LP (src 0) and a SetDials σ lowering are refused with RErr.recordsOpen = 1036 (`lpWdUnlocked`,
 * RiskController.lean). The escapes: the holders close (records at zero, also by SyncRec), WINDDOWN / RESOLVED / TOMBSTONED, a closed bound market.
 * Spec: docs/risk-spec-2.11.md "The LP lock while records are open (v8h)". Every attack row of the earlier anchor designs is re-shaped here to the
 * new surface (the withdrawal the attack needs is the refused step); the A6 cost of B is measured (OBA, OBE). Defensive, local surfpool only.
 *   OBA   hedged alice / bob 20 u on a 20,000 USDC LP: the LP is locked in full; what the v8c live lock would admit; holders close; full exit.
 *   OBE   one 1-atom record locks the whole LP (A6 maximum); the attacker's cost; the close lifts the lock.
 *   OBR   (council lean-ltv-r6 A2 walk) withdrawals at 100, 84, 70.56, 59.27, 49.79, 41.82 refused; holders close at 119.
 *   OBL   (v8e HIGH-1 late holder) a 1-atom record at 40, then the honest holders at 100 and the walk.
 *   OBX20 / OBX40  (v8e HIGH-2 sybil exit round trip).   OBMIR (mirror route).   OBHTD (hedged to directional).
 *   OBHC  (r9 HTD4C without a withdrawal: the LP sits at its bound through its deposit, the out-of-band exit, the in-band close).
 *   OBMT  (r9 MTIE shape: four 1-atom outsider records, a drift to 300, eve flat).
 *   OBD   σ lowering refused while open (HIGH-2); raise / same σ / lowering after flat.
 *   OBW   WINDDOWN with open records: the guard is released.   OBV (CHEAT: rcLong forced) RESOLVED releases, ACTIVE refuses.
 *   OBS   receivers (src 1): the same code as before (not 1036).   OBY  a stale record (position moved P2P) locks until SyncRec; SyncRec lifts it.
 * Env: SCEN=comma list (default all).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, marketParamsProblem, startWindDown, resolveMarket, trade as coreTrade } from "../../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../../work/percolator-cli-local/src/lean/pyth.js";
import { mockPythBytes, clusterClock, MOCK_PYTH } from "../../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import * as rc from "../../client/risk.js";
import { RC_CFG_SIZE, deriveRcPda, Dials, RERR, parseRiskCfg } from "../../client/risk.js";
import * as rx from "../../client/risk-exit.js";
import { exitWithSplitFallback } from "../../client/risk-exit-fallback.js";
import { RELAY_CFG_SIZE, SOURCE_PYTH_V2, initRelay, crank as relayCrank, deriveRelayPda, initRoot, registerSource, derivePushFeed } from "../../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!), FR = new PublicKey(process.env.FEEDRELAY_ID!);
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

type Variant = { name: string; im: bigint; mm: bigint; maxMove?: bigint; maxStale?: bigint; fee?: bigint; spread?: bigint; lam: bigint; lLaunch: bigint; lev: [bigint, bigint, bigint] };
const VARS: Record<string, Variant> = {
  S: { name: "standard", im: 3000n, mm: 1500n, lam: 30_000n, lLaunch: 300n, lev: [300n, 320n, 333n] },
  F0: { name: "fee-50-spread-0", im: 3000n, mm: 1500n, lam: 30_000n, lLaunch: 300n, lev: [300n, 320n, 333n], fee: 50n, spread: 0n },
  F1: { name: "fee-50-spread-100", im: 3000n, mm: 1500n, lam: 30_000n, lLaunch: 300n, lev: [300n, 320n, 333n], fee: 50n, spread: 100n },
  M: { name: "max-leverage", im: 1000n, mm: 600n, maxMove: 100n, lam: 99_000n, lLaunch: 300n, lev: [300n, 320n, 333n] },
};
const OILOCK = String(RERR.oiLock);
const TOL = 1_000_000n; // 1 USDC: model (client lpModel) vs the chain's bisected bound

async function main() {
  console.log(`rc-optb e2e: RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} relay ${FR.toBase58()}`);
  {
    const sha = (b: Buffer, n: number) => crypto.createHash("sha256").update(b.subarray(45, 45 + n)).digest("hex");
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const wantLen = Number(process.env.CORE_LEN ?? 0); const h = sha(pdd, wantLen);
    check("C0.core-hash", h === process.env.CORE_SHA, `on-chain Core sha256 ${h.slice(0, 16)}… (${process.env.CORE_LABEL}) ${h === process.env.CORE_SHA ? "==" : "!="} pinned`);
    for (const [nm, id, so] of [["risk", RP, process.env.RISK_SO!], ["feedrelay", FR, process.env.FEED_RELAY_SO!]] as const) {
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
    const mp = { initPrice: 100_000_000n, imBps: vr.im, mmBps: vr.mm, liqFeeBps: 50n, tradeFeeBps: vr.fee ?? 10n, maxMoveBps: vr.maxMove ?? 150n, maxOi: 10_000_000_000n, maxStaleness: vr.maxStale ?? 9000n, minMm: 1_000_000n, rewardRecipient: funder.publicKey };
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
    lambdaBps: vr.lam, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: vr.spread ?? 20n, lLaunch: vr.lLaunch,
    thr: [1_000_000_000n, 10_000_000_000n, 100_000_000_000n], lev: vr.lev, epochSlots: 9_000n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1, riskAuth: riskAuth.publicKey, lpAuth, riskKey: riskKey.publicKey });
  type RCX = { cfg: PublicKey; lp: PublicKey; rxL: PublicKey; rxS: PublicKey; pda: PublicKey; lam: bigint };
  const mkRc = async (market: PublicKey, lpAuth: PublicKey, vr: Variant, pad?: bigint): Promise<RCX> => {
    const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE), xl = await newAcct(P, PORTFOLIO_SIZE), xs = await newAcct(P, PORTFOLIO_SIZE);
    const [pda, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials: { ...dials(lpAuth, vr), padBps: pad } })], [cfg.kp, lp.kp]);
    await send([xl.ix, xs.ix, rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xl.kp.publicKey, rcPda: pda, long: true }),
      rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xs.kp.publicKey, rcPda: pda, long: false })], [xl.kp, xs.kp]);
    await send([xl.kp.publicKey, xs.kp.publicKey].map((k) => depositCollateral(P, V, { portfolio: k, depositor: funder.publicKey, sourceToken: funderTok, amount: 5n * U })), []);
    return { cfg: cfg.kp.publicKey, lp: lp.kp.publicKey, rxL: xl.kp.publicKey, rxS: xs.kp.publicKey, pda, lam: vr.lam };
  };
  // A "book": an RC on a fresh relay market whose LP is a plain lpAuth key (every RC LP is locked by option B; an LTV-bound LP is covered by the LTV suites).
  type BK = { rc: RCX; M: RM; vr: Variant };
  const mkBook = async (vr: Variant, dep: bigint, pad?: bigint): Promise<BK> => {
    const M = await mkRelayMarket(vr);
    const rcx = await mkRc(M.market, lpk.publicKey, vr, pad);
    await send([depositCollateral(P, V, { portfolio: rcx.lp, depositor: funder.publicKey, sourceToken: funderTok, amount: dep })], []);
    return { rc: rcx, M, vr };
  };
  const legIn = async (pfl: PublicKey, mk: PublicKey) => parsePortfolio(await acct(pfl)).legs.find((l: any) => l.market.equals(mk) && l.sideName !== "flat" && l.rawBasis > 0n);
  const refreshHeld = async (b: BK) => { const out: TransactionInstruction[] = []; for (const k of [b.rc.lp, b.rc.rxL, b.rc.rxS]) if (await legIn(k, b.M.market)) out.push(refreshLeg(P, { dex: DEX, market: b.M.market, portfolio: k })); return out; };
  const destOf = (_b: BK) => lpTok;
  const signerOf = (_b: BK) => lpk;
  /** the LP-side withdrawal: RC op 5 from the LP (src 0) signed by the lpAuth key (refreshing the held legs first, as the client does) */
  const wdIxs = async (b: BK, amount: bigint, src: 0 | 1 | 2 = 0) => {
    const ix = rc.lpWithdraw(RP, { cfg: b.rc.cfg, percolator: P, dex: DEX, lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS, rcPda: b.rc.pda, lpAuth: lpk.publicKey,
      destTok: lpTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: b.M.market, amount, src });
    return [...(await refreshHeld(b)), ix];
  };
  const lpOf = async (b: BK) => parsePortfolio(await acct(b.rc.lp));
  const stOf = async (b: BK) => { const f = await lpOf(b); const m = parseMarket(await acct(b.M.market)); const c = parseRiskCfg(await acct(b.rc.cfg));
    const lm = rc.lpModel(m, c, f, parsePortfolio(await acct(b.rc.rxL)), parsePortfolio(await acct(b.rc.rxS)), b.M.market);
    const l = f.legs.find((x: any) => x.market.equals(b.M.market) && x.sideName !== "flat");
    const head = lm.lp.eq > lm.lp.reqS ? lm.lp.eq - lm.lp.reqS : 0n; // what the v8h-free live lock (lpCovers, 1029) would admit
    return { f, m, c, lm, V: f.capital + f.totalLockedMm, mark: m.markPrice, head, lpLeg: l ? `${l.sideName} ${l.rawBasis}` : "flat" }; };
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
  const refresh = (b: BK, ...pfls: PublicKey[]) => send(pfls.map((k) => refreshLeg(P, { dex: DEX, market: b.M.market, portfolio: k })), []);  // ======================= option B rows =======================
  const RECOPEN = String(RERR.recordsOpen);
  const X = 20_000_000n;
  const pct = (a: bigint, b: bigint) => (b === 0n ? "n/a" : `${Number((a * 10000n) / b) / 100}%`);
  const hd = (s: any) => `mark ${s.mark} V ${usd(s.V)} | live req ${usd(s.lm.lp.reqS)} eq ${usd(s.lm.lp.eq)} v8c-head ${usd(s.head)} | rcLong ${s.c.rcLong} rcShort ${s.c.rcShort} LP ${s.lpLeg}`;
  const lockProbe = async (b: BK) => { const s = await stOf(b); return [await sim(await wdIxs(b, 1n), [lpk]), await sim(await wdIxs(b, s.V / 2n), [lpk]), await sim(await wdIxs(b, s.V), [lpk])]; };
  const allLocked = (cs: string[]) => cs.every((c) => c === RECOPEN);
  const p2p = (b: BK, l: TK, sh: TK, qty: bigint, mode: number = TRADE_MODE.OPEN) => coreTrade(P, { dex: DEX, market: b.M.market, longPortfolio: l.pfl, longOwner: l.kp.publicKey, shortPortfolio: sh.pfl, shortOwner: sh.kp.publicKey, mode, qty });
  /** an actual (landing-or-not) withdrawal attempt of `amt`: the code and what left the LP */
  const tryWd = async (b: BK, amt: bigint) => { const t0 = await tokBal(lpTok); const c = await code(await wdIxs(b, amt), [lpk]); return { code: c, took: (await tokBal(lpTok)) - t0 }; };
  const exitSim = async (b: BK, t: TK, qty?: bigint) => { const r = await exitIxs(b, t, qty); if (!r.ixs.length) return "NOLEG"; return sim(r.ixs, [t.kp]); };

  // ---- OBA: the A6 cost on the standard 20/20 hedged book ----
  if (want("OBA")) {
    try {
      const b = await mkBook(VARS.S, 20_000n * U); const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]);
      const s = await stOf(b); const pr = await lockProbe(b); const w = await tryWd(b, 1n); const s2 = await stOf(b);
      check("OBA1.lp-fully-locked-while-the-hedged-pair-is-open", oa === "LANDED" && ob === "LANDED" && allLocked(pr) && w.code === RECOPEN && w.took === 0n && s2.f.capital === s.f.capital,
        `opens ${oa}/${ob}; ${hd(s)}; 1 atom / V/2 / V: ${pr.join("/")}; real 1-atom attempt ${w.code}, took ${w.took}; LP capital unchanged ${s.f.capital} -> ${s2.f.capital}`);
      info("OBA2.cost-in-numbers", `LP V ${usd(s.V)}: LOCKED by B ${usd(s.V)} (100%); the v8c live lock would hold ${usd(s.V - s.head)} (${pct(s.V - s.head, s.V)}) and let ${usd(s.head)} (${pct(s.head, s.V)}) out; extra locked by B ${usd(s.head)}`);
      const ca = await exitCode(b, alice); const cb = await exitCode(b, bob); const s3 = await stOf(b);
      check("OBA3.holders-close-lifts-the-lock", ca === "LANDED" && cb === "LANDED" && s3.c.rcLong === 0n && s3.c.rcShort === 0n, `alice ${ca}, bob ${cb}; ${hd(s3)}`);
      if (ca === "LANDED" && cb === "LANDED") await fullExit(b, "OBA4");
    } catch (e: any) { crash("OBA", e); }
    await conservation("OBA9.conservation");
  }
  // ---- OBE: one atom locks all of the LP, the attacker's cost, the close lifts it ----
  if (want("OBE")) {
    try {
      const b = await mkBook(VARS.S, 2_000n * U); const eve = await mkTaker(1_000n * U);
      const lam0 = (await conn.getBalance(eve.kp.publicKey, "confirmed")); const cap0 = parsePortfolio(await acct(eve.pfl)).capital;
      const oe = await code([open(b, eve, true, 1n)], [eve.kp]); const s = await stOf(b); const pr = await lockProbe(b);
      const recKey = rc.deriveTakerRec(RP, b.rc.cfg, eve.pfl)[0]; const recInfo = await conn.getAccountInfo(recKey, "confirmed");
      check("OBE1.one-atom-locks-all-of-the-lp", oe === "LANDED" && s.c.rcLong + s.c.rcShort > 0n && allLocked(pr),
        `eve opens 1 atom long: ${oe}; ${hd(s)}; 1 atom / V/2 / V: ${pr.join("/")}; v8c would admit ${usd(s.head)} (${pct(s.head, s.V)} of V); B admits 0 until eve closes`);
      const ce = await exitCode(b, eve); const capE = parsePortfolio(await acct(eve.pfl)).capital; const lamE = await conn.getBalance(eve.kp.publicKey, "confirmed");
      info("OBE2.attacker-cost", `USDC atoms spent by eve on open+close of 1 atom: ${cap0 - capE} (capital ${cap0} -> ${capE}); record account ${80} B holds ${recInfo?.lamports ?? "?"} lamports (rent, not reclaimable: no op closes a record); eve SOL balance ${lam0} -> ${lamE} lamports (rent + fees; her token account / portfolio rent included)`);
      const s2 = await stOf(b);
      check("OBE3.close-lifts-the-lock", ce === "LANDED" && s2.c.rcLong === 0n && s2.c.rcShort === 0n, `eve close ${ce}; ${hd(s2)}`);
      if (ce === "LANDED") await fullExit(b, "OBE4");
    } catch (e: any) { crash("OBE", e); }
    await conservation("OBE9.conservation");
  }
  // ---- OBR: the council lean-ltv-r6 walk ----
  if (want("OBR")) {
    try {
      const b = await mkBook(VARS.S, 2_000n * U); const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]);
      const s0 = await stOf(b); const w1 = await tryWd(b, s0.head > 0n ? s0.head : 1n);
      check("OBR1.first-withdrawal-refused-even-inside-the-v8c-headroom", oa === "LANDED" && ob === "LANDED" && w1.code === RECOPEN && w1.took === 0n, `opens ${oa}/${ob}; ${hd(s0)}; withdraw the v8c headroom ${usd(s0.head)}: ${w1.code}, took ${w1.took} (v8c: lands)`);
      const steps = [84_000_000n, 70_560_000n, 59_270_000n, 49_790_000n, 41_820_000n]; let took = 0n; const codes: string[] = [];
      for (const px of steps) { await moveTo(b.M, px); const s = await stOf(b); const w = await tryWd(b, s.head > 0n ? s.head : 1n); took += w.took; codes.push(`${px / 1_000_000n}:${w.code}`); }
      check("OBR2.walk-takes-nothing", took === 0n && codes.every((c) => c.endsWith(":" + RECOPEN)), `withdrawals at marks 84, 70.56, 59.27, 49.79, 41.82: ${codes.join(" ")}; taken ${took} (v8c: 1,369.33 of 2,006 over the six)`);
      const n = await moveTo(b.M, 119_000_000n); const s2 = await stOf(b);
      const ca = await exitCode(b, alice); const cb = await exitCode(b, bob);
      check("OBR3.holders-full-closes-at-119", ca === "LANDED" && cb === "LANDED" && (await takerLeg(b, alice)) === "flat" && (await takerLeg(b, bob)) === "flat", `mark -> ${s2.mark} in ${n} cranks; ${hd(s2)}; alice ${ca}, bob ${cb} (v8c after the walk: 107)`);
      if (ca === "LANDED" && cb === "LANDED") await fullExit(b, "OBR4");
    } catch (e: any) { crash("OBR", e); }
    await conservation("OBR9.conservation");
  }
  // ---- OBL: v8e HIGH-1 late holder ----
  if (want("OBL")) {
    try {
      const b = await mkBook(VARS.S, 2_000n * U); const syb = await mkTaker(1_000n * U), alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      await moveTo(b.M, 40_000_000n); const os = await code([open(b, syb, true, 1n)], [syb.kp]); await moveTo(b.M, 100_000_000n);
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]); const s0 = await stOf(b);
      let took = 0n; const codes: string[] = [];
      for (const px of [100_000_000n, 84_000_000n, 70_560_000n, 59_270_000n, 49_790_000n, 41_820_000n]) { if (px !== 100_000_000n) await moveTo(b.M, px); const s = await stOf(b); const w = await tryWd(b, s.head > 0n ? s.head : 1n); took += w.took; codes.push(w.code); }
      check("OBL1.late-record-no-walk", os === "LANDED" && oa === "LANDED" && ob === "LANDED" && took === 0n && codes.every((c) => c === RECOPEN), `sybil 1 atom long at 40 ${os}; alice/bob at 100 ${oa}/${ob}; ${hd(s0)}; withdrawals at 100..41.82: ${codes.join(",")}; taken ${took} (v8c / v8e 8697c226: 885.73 more after the first)`);
      await moveTo(b.M, 119_000_000n); const ca = await exitCode(b, alice), cb = await exitCode(b, bob), cs = await exitCode(b, syb);
      check("OBL2.closes-at-119", ca === "LANDED" && cb === "LANDED" && (cs === "LANDED" || cs === "NOLEG"), `alice ${ca}, bob ${cb}, sybil ${cs} (v8e: 107/107)`);
    } catch (e: any) { crash("OBL", e); }
    await conservation("OBL9.conservation");
  }
  // ---- OBX20 / OBX40: v8e HIGH-2 sybil exit round trip ----
  for (const [id, low, x] of [["OBX20", 20_000_000n, 34_500_000n], ["OBX40", 40_000_000n, 34_000_000n]] as const) if (want(id)) {
    try {
      const b = await mkBook(VARS.S, 2_000n * U); const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U), syb = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]);
      const w1 = await tryWd(b, 1n); await moveTo(b.M, low);
      let os = await code([open(b, syb, false, x)], [syb.kp]);
      if (os !== "LANDED") { const q = await maxOpen(b, syb, false); os = `${os}; largest admitted ${usd(q)} u: ${q > 0n ? await code([open(b, syb, false, q)], [syb.kp]) : "none"}`; }
      const sB = await stOf(b); const w2 = await tryWd(b, sB.head > 0n ? sB.head : 1n);
      const cs = await exitCode(b, syb); const w3 = await tryWd(b, 1n); const sD = await stOf(b);
      check(`${id}1.no-withdrawal-lands-around-the-sybil-round-trip`, w1.code === RECOPEN && w2.code === RECOPEN && w3.code === RECOPEN && w1.took + w2.took + w3.took === 0n,
        `opens ${oa}/${ob}; withdraw at 100 ${w1.code}; mark ${low}: sybil short ${usd(x)} u ${os}; withdraw ${w2.code}; sybil covered close ${cs} (${await takerLeg(b, syb)}); withdraw ${w3.code}; ${hd(sD)} (v8e 8697c226: EXIT20 824.54, EXIT40 133.27 taken)`);
      await moveTo(b.M, 119_000_000n); const sE = await stOf(b);
      const ca = await exitCode(b, alice), cb = await exitCode(b, bob);
      check(`${id}2.holders-close-at-119`, ca === "LANDED" && cb === "LANDED", `mark 119: ${hd(sE)}; alice ${ca} (${await takerLeg(b, alice)}), bob ${cb} (${await takerLeg(b, bob)}) (v8e: 107/107)`);
    } catch (e: any) { crash(id, e); }
    await conservation(`${id}9.conservation`);
  }
  // ---- OBMIR: mirror route ----
  if (want("OBMIR")) {
    try {
      const b = await mkBook(VARS.S, 2_000n * U); const alice = await mkTaker(30_000n * U), s1 = await mkTaker(30_000n * U), s2 = await mkTaker(30_000n * U), s3 = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const w1 = await tryWd(b, 1n); const a0 = await stOf(b);
      await moveTo(b.M, 60_000_000n); await refresh(b, alice.pfl, b.rc.lp);
      const pp = await code([p2p(b, s1, s3, X)], [s1.kp, s3.kp]); const ho = await code([open(b, s1, false, X)], [s1.kp]); const sH = await stOf(b);
      const w2 = await tryWd(b, sH.head > 0n ? sH.head : 1n); const ro = await code([open(b, s2, true, X)], [s2.kp]); const sR = await stOf(b); const w3 = await tryWd(b, 1n);
      check("OBMIR1.no-withdrawal-lands-on-the-mirror-route", oa === "LANDED" && w1.code === RECOPEN && w2.code === RECOPEN && w3.code === RECOPEN, `alice long ${oa}; withdraw at 100 ${w1.code} (${hd(a0)}); mark 60: P2P ${pp}; s1 sells 20 u into the RC ${ho}: ${hd(sH)}; withdraw ${w2.code}; s2 re-opens ${ro}: ${hd(sR)}; withdraw ${w3.code}`);
      await moveTo(b.M, 100_000_000n); const ca = await exitCode(b, alice); const c2 = ro === "LANDED" ? await exitCode(b, s2) : "n/a";
      check("OBMIR2.holders-close-at-100", ca === "LANDED" && (c2 === "LANDED" || c2 === "n/a"), `alice ${ca} (${await takerLeg(b, alice)}), s2 ${c2}`);
    } catch (e: any) { crash("OBMIR", e); }
    await conservation("OBMIR9.conservation");
  }
  // ---- OBHTD: hedged to directional ----
  if (want("OBHTD")) {
    try {
      const b = await mkBook(VARS.S, 6_000n * U); const [alice, bob, carol, dave] = await Promise.all([0, 1, 2, 3].map(() => mkTaker(30_000n * U)));
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]); await moveTo(b.M, 60_000_000n);
      const oc = await code([open(b, carol, true, X)], [carol.kp]); const od = await code([open(b, dave, false, X)], [dave.kp]); const s0 = await stOf(b);
      const w = await tryWd(b, s0.head > 0n ? s0.head : 1n); const cb = await exitCode(b, bob); const s2 = await stOf(b);
      check("OBHTD1.withdrawal-refused-and-the-covered-close-lands", oc === "LANDED" && od === "LANDED" && w.code === RECOPEN && w.took === 0n && cb === "LANDED", `alice/bob at 100 ${oa}/${ob}; carol/dave at 60 ${oc}/${od}; ${hd(s0)}; withdraw ${w.code}; bob's covered close at 60 ${cb}: LP now ${s2.lpLeg}`);
      await moveTo(b.M, 100_000_000n); const cs = [await exitCode(b, alice), await exitCode(b, carol), await exitCode(b, dave)];
      check("OBHTD2.holders-close-at-100", cs.every((c) => c === "LANDED"), `alice/carol/dave at 100: ${cs.join(",")}`);
    } catch (e: any) { crash("OBHTD", e); }
    await conservation("OBHTD9.conservation");
  }
  // ---- OBF (pre-review F1): trade fees are the other way LP money leaves while records are open. Core charges the LP the buyer fee on every open and on every
  //      hand-off into it; the exec spread is what it earns back. InitRisk / SetDials therefore require spread >= 2 * tradeFeeBps (dialsOk, theorem
  //      dialsOk_spread_fee). OBF1: a market with fee 50 / spread 0 is refused (1023). OBF2: with spread = 2 * fee the open+close loops do not take LP money.
  //      OBF3 (info, only where OBF1 would have failed): the same loops on the refused config, i.e. what the creator could pump out before the rule ----
  if (want("OBF")) {
    const loops = async (b: BK, n: number) => {
      const s0 = await stOf(b); const eve = await mkTaker(2_000n * U), alice = await mkTaker(2_000n * U), bob = await mkTaker(2_000n * U); const cs: string[] = [];
      for (let i = 0; i < n; i++) { cs.push(await code([open(b, eve, true, 5_000_000n)], [eve.kp])); cs.push(await exitCode(b, eve)); }
      for (let i = 0; i < n; i++) { cs.push(await code([open(b, alice, true, 5_000_000n)], [alice.kp])); cs.push(await code([open(b, bob, false, 5_000_000n)], [bob.kp])); cs.push(await exitCode(b, alice)); cs.push(await exitCode(b, bob)); }
      const s1 = await stOf(b); return { s0, s1, cs };
    };
    try {
      const M0 = await mkRelayMarket(VARS.F0); let b0: BK | undefined; let r0 = "LANDED";
      try { const rcx = await mkRc(M0.market, lpk.publicKey, VARS.F0); await send([depositCollateral(P, V, { portfolio: rcx.lp, depositor: funder.publicKey, sourceToken: funderTok, amount: 2_000n * U })], []); b0 = { rc: rcx, M: M0, vr: VARS.F0 }; }
      catch (e: any) { r0 = /0x3ff|\b1023\b/.test(String(e?.message ?? e)) ? "1023" : `other: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 160)}`; }
      check("OBF1.spread-below-two-fees-refused-at-initrisk", r0 === String(RERR.badParams), `InitRisk with tradeFeeBps 50 and spreadBps 0 (< 2 * 50): ${r0} (want ${RERR.badParams}); on a build without the rule the config is accepted`);
      if (b0) { const l = await loops(b0, 3); const ok = l.cs.filter((c) => c !== "LANDED").length;
        info("OBF3.what-the-refused-config-would-pump", `fee 50 / spread 0 accepted (no rule): 3 loops of sybil open+close and a hedged pair: ${l.cs.length} txs, ${ok} not landed; LP V ${usd(l.s0.V)} -> ${usd(l.s1.V)} (${l.s1.V < l.s0.V ? "LP LOST " + usd(l.s0.V - l.s1.V) : "no loss"}); rcLong ${l.s1.c.rcLong} rcShort ${l.s1.c.rcShort}`); }
    } catch (e: any) { crash("OBF1", e); }
    try {
      const b = await mkBook(VARS.F1, 2_000n * U); const l = await loops(b, 3); const bad = l.cs.filter((c) => c !== "LANDED");
      check("OBF2.spread-two-fees-loops-take-nothing-from-the-lp", bad.length === 0 && l.s1.V >= l.s0.V && l.s1.c.rcLong === 0n && l.s1.c.rcShort === 0n,
        `fee 50 / spread 100 (= 2 * fee): 3 loops of sybil open+close and a hedged pair, ${l.cs.length} txs, not landed: ${bad.join(",") || "none"}; LP V ${usd(l.s0.V)} -> ${usd(l.s1.V)} (${l.s1.V >= l.s0.V ? "+" + usd(l.s1.V - l.s0.V) : "-" + usd(l.s0.V - l.s1.V)}); rcLong ${l.s1.c.rcLong} rcShort ${l.s1.c.rcShort}`);
    } catch (e: any) { crash("OBF2", e); }
    await conservation("OBF9.conservation");
  }
  // ---- OBHC: r9 HTD4C without a withdrawal. The LP deposit sits just above the lock of the 20/20 book at 100 (the LP "at its bound" by deposit);
  //      the mark falls to 40 (outside the band of 100), bob closes there, the mark rises to 120, alice closes 1 u in band, then the rest ----
  if (want("OBHC")) {
    try {
      const b = await mkBook(VARS.S, 1_700n * U); const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]); const s0 = await stOf(b);
      await moveTo(b.M, 40_000_000n); const cb = await exitCode(b, bob); const s1 = await stOf(b);
      await moveTo(b.M, 120_000_000n); const s2 = await stOf(b);
      const c1 = await exitSim(b, alice, 1_000_000n); const c1r = c1 === "LANDED" ? await exitCode(b, alice, 1_000_000n) : "(not sent)"; const cAll = await exitSim(b, alice);
      info("OBHC1.r9-htd4c-without-a-withdrawal", `LP deposit 1,700 USDC; opens ${oa}/${ob}: ${hd(s0)}; mark 40 (outside the 20% band of 100): bob closes ${cb}: ${hd(s1)}; mark 120: ${hd(s2)}; alice's in-band 1 u close ${c1}${c1 === "LANDED" ? ` (sent ${c1r})` : ""}; rest ${cAll}${cAll === "LANDED" ? " (no refusal: the r9 HTD4C close is not refused here)" : ` (${cAll} = outside the risk window: K left the band at 40, docs/risk-spec-2.11.md "The risk window", hb)`}`);
      check("OBHC2.no-withdrawal-in-the-path", oa === "LANDED" && ob === "LANDED", `the path has no LpWithdraw: B cannot have caused the result above (it is the same on the v8c ELF: the shape needs no withdrawal when the LP deposit is at the bound)`);
    } catch (e: any) { crash("OBHC", e); }
    await conservation("OBHC9.conservation");
  }
  // ---- OBMT: r9 MTIE shape ----
  if (want("OBMT")) {
    try {
      const b = await mkBook(VARS.S, 20_000n * U); const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U), eve = await mkTaker(1_000n * U);
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]); const sCtl = await stOf(b);
      const oes: string[] = []; for (let i = 0; i < 4; i++) oes.push(await code([open(b, eve, true, 1n)], [eve.kp]));
      await moveTo(b.M, 300_000_000n); const s1 = await stOf(b); const wE = await tryWd(b, 1n);
      const ce = await exitCode(b, eve); const s2 = await stOf(b); const wF = await tryWd(b, s2.head > 0n ? s2.head : 1n);
      check("OBMT1.outsider-adds-nothing-beyond-the-holders-own-lock", oa === "LANDED" && ob === "LANDED" && wE.code === RECOPEN && wF.code === RECOPEN && wF.took === 0n,
        `control book (no eve) at 100: ${hd(sCtl)}; eve four 1-atom opens ${oes.join("/")}; mark 300: withdraw ${wE.code}; eve closes flat ${ce}; ${hd(s2)}; withdraw the v8c headroom ${usd(s2.head)}: ${wF.code}, took ${wF.took}. B holds ${usd(s2.V)} (100%) with or without eve; option A held ${"8,149.12"} vs control ${"1,583.04"} on the same book (r9 veto)`);
      const ca = await exitCode(b, alice), cb = await exitCode(b, bob);
      check("OBMT2.holders-close-at-300", ca === "LANDED" && cb === "LANDED", `alice ${ca}, bob ${cb}`);
      if (ca === "LANDED" && cb === "LANDED") await fullExit(b, "OBMT3");
    } catch (e: any) { crash("OBMT", e); }
    await conservation("OBMT9.conservation");
  }
  // ---- OBD: sigma lowering ----
  if (want("OBD")) {
    try {
      const vr = VARS.S; const b = await mkBook(vr, 6_000n * U, 3_000n); const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const sd = (pad: bigint, lock = false) => rc.setDials(RP, { cfg: b.rc.cfg, riskAuth: riskAuth.publicKey, market: b.M.market, lambdaBps: vr.lam, kinkBps: 5_000n, utilMaxBps: 200n,
        thr: [1_000_000_000n, 10_000_000_000n, 100_000_000_000n], lev: vr.lev, padBps: pad, lock: lock ? { lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS } : undefined });
      const pad0 = parseRiskCfg(await acct(b.rc.cfg)).padBps;
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]);
      const same = await code([sd(3_000n)], [riskAuth]); const low = await code([sd(2_000n)], [riskAuth]); const padLow = parseRiskCfg(await acct(b.rc.cfg)).padBps;
      const raise = await code([sd(4_000n, true)], [riskAuth]);
      check("OBD1.lowering-refused-while-open", pad0 === 3_000n && oa === "LANDED" && ob === "LANDED" && same === "LANDED" && low === RECOPEN && padLow === 3_000n, `sigma ${pad0}; opens ${oa}/${ob}; same sigma ${same}; lowering to 2000: ${low}; sigma after ${padLow}`);
      info("OBD2.raise-unchanged", `raise to 4000 with [lp, rxL, rxS]: ${raise} (the lock at the new sigma decides: 1035 or landed; not 1036)`);
      const ca = await exitCode(b, alice), cb = await exitCode(b, bob); const low2 = await code([sd(2_000n)], [riskAuth]); const padFin = parseRiskCfg(await acct(b.rc.cfg)).padBps;
      check("OBD3.lowering-lands-after-the-holders-close", ca === "LANDED" && cb === "LANDED" && low2 === "LANDED" && (padFin === 2_000n), `alice ${ca}, bob ${cb}; lowering ${low2}; sigma ${padFin}`);
    } catch (e: any) { crash("OBD", e); }
    await conservation("OBD9.conservation");
  }
  // ---- OBW: WINDDOWN with open records (the guard is released; the old checks decide) ----
  if (want("OBW")) {
    try {
      const b = await mkBook({ ...VARS.S, maxStale: 100n }, 2_000n * U); const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]);
      const s0 = await stOf(b); const ixLive = rc.lpWithdraw(RP, { cfg: b.rc.cfg, percolator: P, dex: DEX, lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS, rcPda: b.rc.pda, lpAuth: lpk.publicKey, destTok: lpTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: b.M.market, amount: 1n });
      const wA = await sim([ixLive], [lpk]);
      await waitUntil((await slotNow()) + 130n);
      const sw = await code([startWindDown(P, { market: b.M.market })], []); const st = parseMarket(await acct(b.M.market)).status;
      const wB = await sim([ixLive], [lpk]); const s1 = await stOf(b);
      check("OBW1.winddown-releases-the-guard", oa === "LANDED" && ob === "LANDED" && wA === RECOPEN && sw === "LANDED" && st === 1 && wB !== RECOPEN, `ACTIVE with records open: ${wA}; StartWindDown ${sw}, status ${st}; 1-atom withdrawal now: ${wB} (not ${RECOPEN}: the guard is released; Core / the old W <= N and lpCovers checks decide, as on v8c); ${hd(s1)}`);
      const bigW = await sim([rc.lpWithdraw(RP, { cfg: b.rc.cfg, percolator: P, dex: DEX, lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS, rcPda: b.rc.pda, lpAuth: lpk.publicKey, destTok: lpTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: b.M.market, amount: s1.V })], [lpk]);
      info("OBW2.winddown-full-principal", `withdraw all ${usd(s1.V)} in WINDDOWN with records open: ${bigW} (not ${RECOPEN}); LTV v7 keeps its own 1128 here (WINDDOWN is not final for it)`);
      // OBW3: in WINDDOWN the LP's own stress lock (lpCovers, 1029) is the edge: bisect the largest landing withdrawal on chain and compare with the model's headroom
      {
        const wdAt = (amt: bigint) => rc.lpWithdraw(RP, { cfg: b.rc.cfg, percolator: P, dex: DEX, lpPortfolio: b.rc.lp, rxLong: b.rc.rxL, rxShort: b.rc.rxS, rcPda: b.rc.pda, lpAuth: lpk.publicKey, destTok: lpTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: b.M.market, amount: amt });
        let lo = 0n, hi = s1.V;
        if ((await sim([wdAt(1n)], [lpk])) === "LANDED") { while (hi - lo > 1n) { const mid = (lo + hi) / 2n; if ((await sim([wdAt(mid)], [lpk])) === "LANDED") lo = mid; else hi = mid; } }
        const over = await sim([wdAt(lo + 1n)], [lpk]);
        check("OBW3.winddown-edge-is-the-stress-lock", lo > 0n && over === OILOCK && near(lo, s1.head), `WINDDOWN, records open: largest landing withdrawal ${lo} (${usd(lo)}), next atom ${over} (want ${OILOCK}); model headroom V - stress lock ${usd(s1.head)} (${hd(s1)}); within ${TOL} atoms of the model: ${near(lo, s1.head)}`);
      }
    } catch (e: any) { crash("OBW", e); }
    await conservation("OBW9.conservation");
  }
  // ---- OBV (CHEAT): rcLong forced to 1 with surfnet_setAccount: ACTIVE refuses 1036, RESOLVED releases ----
  if (want("OBV")) {
    try {
      const mkFlat = async (maxStale: bigint) => { const b = await mkBook({ ...VARS.S, maxStale }, 2_000n * U); return b; };
      const force = async (b: BK) => { const d = Buffer.from(await acct(b.rc.cfg)); d.writeBigUInt64LE(1n, 440); await setAcct(b.rc.cfg, d); };
      const a = await mkFlat(9000n); const flat0 = await sim(await wdIxs(a, 1n), [lpk]); await force(a); const forced = await sim(await wdIxs(a, 1n), [lpk]);
      check("OBV1.active-refuses-with-a-forced-record", flat0 === "LANDED" && forced === RECOPEN, `flat LP: 1-atom withdrawal ${flat0}; rcLong forced to 1 (CHEAT): ${forced}`);
      const r = await mkFlat(100n); await waitUntil((await slotNow()) + 130n);
      const w1 = await code([startWindDown(P, { market: r.M.market })], []); const rs = await code([resolveMarket(P, { dex: DEX, market: r.M.market })], []); const st = parseMarket(await acct(r.M.market)).status;
      await force(r); const cfgNow = parseRiskCfg(await acct(r.rc.cfg)); const t0 = await tokBal(lpTok);
      const s = await stOf(r); const wr = await code([rc.lpWithdraw(RP, { cfg: r.rc.cfg, percolator: P, dex: DEX, lpPortfolio: r.rc.lp, rxLong: r.rc.rxL, rxShort: r.rc.rxS, rcPda: r.rc.pda, lpAuth: lpk.publicKey, destTok: lpTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: r.M.market, amount: s.V })], [lpk]);
      check("OBV2.resolved-releases-the-guard", w1 === "LANDED" && rs === "LANDED" && st === 2 && cfgNow.rcLong === 1n && wr === "LANDED" && (await tokBal(lpTok)) - t0 === s.V, `StartWindDown ${w1}, ResolveMarket ${rs}, status ${st}; rcLong forced to ${cfgNow.rcLong} (CHEAT); LP withdraws all ${usd(s.V)}: ${wr}, took ${(await tokBal(lpTok)) - t0}`);
    } catch (e: any) { crash("OBV", e); }
    await conservation("OBV9.conservation");
  }
  // ---- OBS: receivers (src 1) are not LP principal: the code is not 1036 ----
  if (want("OBS")) {
    try {
      const b = await mkBook(VARS.S, 2_000n * U); const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const oa = await code([open(b, alice, true, X)], [alice.kp]); const ob = await code([open(b, bob, false, X)], [bob.kp]);
      const r1 = await sim(await wdIxs(b, 1n, 1), [lpk]); const r2 = await sim(await wdIxs(b, 1n, 2), [lpk]); const lp0 = await sim(await wdIxs(b, 1n, 0), [lpk]);
      check("OBS1.receiver-withdrawals-keep-their-old-gate", oa === "LANDED" && ob === "LANDED" && lp0 === RECOPEN && r1 !== RECOPEN && r2 !== RECOPEN, `records open: LP src 0 ${lp0}; receiver src 1 ${r1}; src 2 ${r2} (rxWdOk / rxCovers decide, 1037 or landed; rxHeld stays)`);
    } catch (e: any) { crash("OBS", e); }
    await conservation("OBS9.conservation");
  }
  // ---- OBY: a stale record locks until SyncRec ----
  if (want("OBY")) {
    try {
      const b = await mkBook(VARS.S, 3_000n * U); const bob = await mkTaker(30_000n * U), zed = await mkTaker(30_000n * U);
      const ob = await code([open(b, bob, false, X)], [bob.kp]);
      const pp = await code([p2p(b, bob, zed, X, TRADE_MODE.NETTED)], [bob.kp, zed.kp]); const s0 = await stOf(b); const w0 = await sim(await wdIxs(b, 1n), [lpk]);
      const sy = await code([rc.syncRec(RP, { cfg: b.rc.cfg, takerPortfolio: bob.pfl, market: b.M.market })], []); await refresh(b, b.rc.lp);
      const s1 = await stOf(b); const w1 = await tryWd(b, s1.head > 1n ? s1.head / 2n : 1n);
      check("OBY1.syncrec-lifts-a-stale-record-lock", ob === "LANDED" && pp === "LANDED" && s0.c.rcShort > 0n && w0 === RECOPEN && sy === "LANDED" && s1.c.rcShort === 0n && w1.code === "LANDED",
        `bob short ${ob}; bob buys back P2P from zed ${pp}; record still open: ${hd(s0)}: withdraw ${w0}; SyncRec (anyone) ${sy}; ${hd(s1)}; withdraw ${usd(w1.took)}: ${w1.code}`);
    } catch (e: any) { crash("OBY", e); }
    await conservation("OBY9.conservation");
  }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => x.ok === false).length, ok = rows.filter((x) => x.ok === true).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ risk: RP.toBase58(), rows, passed: ok, failed }, null, 1));
  console.log(`\nRC-OPTB E2E: ${ok} ok / ${failed} failed / ${rows.filter((x) => x.ok === null).length} info`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nRC-OPTB E2E: ${rows.filter((x) => x.ok === true).length} ok / ${rows.filter((x) => x.ok === false).length + 1} failed (fatal)`); process.exit(1); });
