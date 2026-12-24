/**
 * FUND rows (lane lean-risk-v8c, owner decision PROD-018) on RiskController v8b, Core a653dcf. FUND / HF rows: written on ELF
 * 9caf1d01 (no money-path change through v8e); SD / SDC (lane v8f) are the SetDials σ guard of the v8f ELF.
 * Helpers copied verbatim from e2e/v8/sa4-attack-e2e.ts (self-attack r4), except `send`, which retries ONLY the harness fault
 * "Blockhash not found" that follows a surfnet_timeTravel warp (r4 FUND.fatal); a program error is never retried.
 * What these rows measure, and what the risk window is: docs/risk-spec-2.11.md only (no promise is restated here). Rows FUND20-23
 * exercise the K band `hb` and `hp`. A row that lands is evidence that the ELF covered that path, not that every binder held.
 *   FUND20: in the band; lands. FUND21: K past +20%; refused 107. FUND22: K below −20% at the trough; refused 107, not claimed.
 *   FUND23: K stays in the band, but `hbook` is literally FALSE there (an LP funding gain is pending), so FUND23 is NOT inside
 *   the risk window; it lands, which is evidence about the ELF only. HF1 / HFC: `hfees`. SD / SDC: σ (SetDials).
 *   Book: the R9S shape (LP short 296, short records alice 2 + bo 2: W 300, L* 304), the LP withdrawn to its stress lock,
 *   on a funding market (fundingCfg 1000<<32: cap 10%/8h). Then UpdateOracle every 1500 simulated slots: the mark +0.1% and
 *   MAXIMUM adverse funding (shorts pay longs) = the whole maxMove budget left after the price step (SO:211-229), so K moves
 *   0.2% per update, half price and half funding.
 *   FUND20: K move <= 20% (95 updates, about +19.9% K, mark +9.96%): alice and bo both exit, no deposit.
 *   FUND21: K move about 21.5% (102 updates, mark +10.7%): alice is refused 107 (Core buyer IM on the LP).
 *   Calibration (Lean, Core's integer rules): ~/leanmig/lanes/lean-risk-v8c/scratch/FundWalk.lean: lands through 100 updates
 *   (21.02%), first refusal at 101 (21.24%).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, trade as coreTrade, marketParamsProblem, updateOracle } from "../../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../../work/percolator-cli-local/src/lean/constants.js";
import * as rc from "../../client/risk.js";
import { RERR, RC_CFG_SIZE, deriveRcPda, parseRiskCfg, Dials } from "../../client/risk.js";
// RED runs on a v8 (536 B cfg) ELF set RC_CFG_ALLOC=536
const RC_CFG_ALLOC = Number(process.env.RC_CFG_ALLOC ?? RC_CFG_SIZE);
import * as rp from "../../client/risk-plan.js";
import { burnLpCapital } from "./lp-burn.js";
import * as rx from "../../client/risk-exit.js";
import * as kp from "../../client/risk-keeper.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean | null; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const info = (id: string, detail: string) => { rows.push({ id, ok: null, detail }); console.log(`info ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
let bhRetries = 0;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  for (let i = 0; ; i++) {
    try { return await sendAndConfirmTransaction(conn, new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" }); }
    catch (e: any) { const t = `${e?.message ?? e}`; if (i >= 8 || !/Blockhash not found/i.test(t) || /custom program error/i.test(t)) throw e; bhRetries++; await new Promise((r) => setTimeout(r, 400)); }
  }
}
async function rcLogs(sig: string) {
  const tx = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
  const l64 = (tx?.meta?.logMessages ?? []).map((x) => /^Program log: (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+)$/.exec(x)).filter((m): m is RegExpExecArray => !!m).map((m) => m.slice(1, 6).map((v) => BigInt(v)));
  const last = (t: number) => l64.filter((v) => v[0] === BigInt(t)).pop();
  const rt = last(rc.EVT_ROUTE), sp = last(rc.EVT_SPLIT), dr = last(rc.EVT_DRAIN), tu = last(rc.EVT_TOPUP);
  const fill = l64.filter((v) => v[0] === 152n && (v[4] === 0n || v[4] === 1n)).pop();
  return { route: rt ? { ec: Number(rt[1]), qty: rt[2], c: rt[3], burn: rt[4] } : null, split: sp ? { j: sp[1], q: sp[2], c: sp[3], burn: sp[4] } : null,
    drain: dr ? { landed: dr[1] === 1n, qty: dr[2], ec: Number(dr[3]), side: Number(dr[4]) } : null,
    topUp: tu ? { amount: tu[1], side: Number(tu[2]), held: tu[3] } : null,
    fill: fill ? { qty: fill[1], px: fill[2], uf: fill[3], buys: fill[4] === 1n } : null, cu: tx?.meta?.computeUnitsConsumed ?? null };
}
async function simOk(ixs: TransactionInstruction[], signers: Keypair[]) {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
  tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  tx.sign(funder, ...signers.filter((x) => !x.publicKey.equals(funder.publicKey)));
  const r = await conn.simulateTransaction(tx); return r.value.err === null;
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number | number[], why: string) {
  const want = Array.isArray(code) ? code : [code];
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected error ${want.join("/")}`); }
  catch (e: any) { const got = errCode(e); check(id, got !== null && want.includes(got), `${why}: refused with ${got ?? "non-custom error: " + errText(e).slice(0, 160)} (want ${want.join("/")})`); }
}
async function expectLand(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  try { const sig = await send(ixs, signers); check(id, true, `${why}: landed`); return sig; }
  catch (e: any) { check(id, false, `${why}: REFUSED ${errCode(e) ?? ""} ${errText(e).replace(/\s+/g, " ").slice(0, 200)}`); return null; }
}
const attempt = async (ixs: TransactionInstruction[], signers: Keypair[]) => { const need = new Set(ixs.flatMap((ix) => ix.keys.filter((k) => k.isSigner).map((k) => k.pubkey.toBase58())));
  try { const sig = await send(ixs, signers.filter((k) => need.has(k.publicKey.toBase58()))); return { landed: true, code: null as number | null, sig }; }
  catch (e: any) { const code = errCode(e); if (code === null) console.log(`     (attempt: non-custom error: ${errText(e).slice(0, 200)})`); return { landed: false, code, sig: "" }; } };
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newAcct(owner: PublicKey, size: number) {
  const k = Keypair.generate();
  return { kp: k, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: k.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
}
const U = 1_000_000n;
const fx = (q: bigint) => `${q < 0n ? "-" : ""}${(q < 0n ? -q : q) / U}.${((q < 0n ? -q : q) % U).toString().padStart(6, "0")}`;
type Taker = { kp: Keypair; pfl: PublicKey; tok: PublicKey };

let lpbN = 0;
async function main() {
  console.log(`risk v8 e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} risk ${RP.toBase58()}`);
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = { sha256: process.env.CORE_SHA ?? "", len: Number(process.env.CORE_LEN ?? 0) };
    const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", want.sha256.length === 64 && sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} pinned ${want.sha256.slice(0, 16)}… (${process.env.CORE_LABEL}, ${want.len} B)`);
    const rpa = await acct(RP); const rpd = await acct(new PublicKey(rpa.subarray(4, 36))); const local = fs.readFileSync(process.env.RISK_SO!);
    const rsha = crypto.createHash("sha256").update(rpd.subarray(45, 45 + local.length)).digest("hex");
    const wantR = process.env.EXPECT_RISK_SHA ?? "";
    check("C0.risk-hash", wantR.length === 64 && rsha === wantR && rpd.subarray(45 + local.length).every((x) => x === 0),
      `on-chain RiskController sha256 ${rsha} ${rsha === wantR ? "==" : "!="} pinned ${wantR.slice(0, 16)}… (${local.length} B)`);
  }
  await conservation("C1.conservation-start");
  const [riskAuth, lpAuth, riskKey, feeSink, oracle, lpFunder] = Array.from({ length: 6 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const lpFunderTok = await tokFor(lpFunder.publicKey, 1_000_000_000_000n), lpAuthTok = await tokFor(lpAuth.publicKey);
  const params = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 25n, tradeFeeBps: 10n, maxMoveBps: 20n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: funder.publicKey /* M4b: InitRisk is authorised by the market fee recipient (RErr.notAuthority); funder is the InitRisk payer */ };
  const mkMarket = async (o: Partial<typeof params> = {}) => { const pr = { ...params, ...o }; const pb = marketParamsProblem(pr as any); if (pb) throw new Error(`market params: ${pb}`);
    const m = await newAcct(P, MARKET_SIZE); await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params: pr })], [m.kp]); return m.kp.publicKey; };
  const dials = (o: Partial<Dials> = {}): Dials => ({
    lambdaBps: 10_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 200n,
    thr: [5_000_000_000n, 20_000_000_000n, 100_000_000_000n], lev: [500n, 1000n, 2000n], epochSlots: 12n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1,
    riskAuth: riskAuth.publicKey, lpAuth: lpAuth.publicKey, riskKey: riskKey.publicKey, ...o });
  const mkTaker = async (cap: bigint): Promise<Taker> => {
    const k = Keypair.generate(); const tok = await tokFor(k.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: k.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: k.publicKey, sourceToken: tok, amount: cap }),
      SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 10_000_000 })], [p.kp, k]);
    return { kp: k, pfl: p.kp.publicKey, tok };
  };
  const legIn = async (pfl: PublicKey, MK: PublicKey) => parsePortfolio(await acct(pfl)).legs.find((l) => l.market.equals(MK) && l.sideName !== "flat" && l.rawBasis > 0n);
  const legStr = (l: Awaited<ReturnType<typeof legIn>>) => (l ? `${l.sideName} raw ${l.rawBasis}` : "flat");
  // one book = fresh market + RC cfg + LP + RX_L + RX_S (LP 10,000 USDC, each receiver 5 USDC unless told otherwise)
  const mkBook = async (o: { mkt?: Partial<typeof params>; d?: Partial<Dials>; lpCap?: bigint; rxCap?: bigint } = {}) => {
    const MK = await mkMarket(o.mkt ?? {});
    const cfg = await newAcct(RP, RC_CFG_ALLOC), lp = await newAcct(P, PORTFOLIO_SIZE), xl = await newAcct(P, PORTFOLIO_SIZE), xs = await newAcct(P, PORTFOLIO_SIZE);
    const [PDA, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: MK, lpPortfolio: lp.kp.publicKey, rcPda: PDA, bump, dials: dials(o.d ?? {}) })], [cfg.kp, lp.kp]);
    await send([xl.ix, xs.ix, rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xl.kp.publicKey, rcPda: PDA, long: true }),
      rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xs.kp.publicKey, rcPda: PDA, long: false })], [xl.kp, xs.kp]);
    const CFG = cfg.kp.publicKey, LP = lp.kp.publicKey, RXL = xl.kp.publicKey, RXS = xs.kp.publicKey;
    const cap = o.lpCap ?? 10_000_000_000n, rxCap = o.rxCap ?? 5_000_000n;
    const src = cap > 50_000_000_000n ? await tokFor(lpFunder.publicKey, cap + 2n * rxCap) : lpFunderTok;
    await send([depositCollateral(P, V, { portfolio: LP, depositor: lpFunder.publicKey, sourceToken: src, amount: cap }),
      ...(rxCap > 0n ? [RXL, RXS].map((k) => depositCollateral(P, V, { portfolio: k, depositor: lpFunder.publicKey, sourceToken: src, amount: rxCap })) : [])], [lpFunder]);
    const accts = { cfg: CFG, percolator: P, dex: DEX, market: MK, lpPortfolio: LP, rxLong: RXL, rxShort: RXS, rcPda: PDA };
    const tr = (t: Taker, buys: boolean, qty: bigint, x: { reduceOnly?: boolean; flags?: number } = {}) => rc.trade(RP, { ...accts, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty, ...x });
    const st = async () => { const m = parseMarket(await acct(MK)), c = parseRiskCfg(await acct(CFG));
      const lm = rc.lpModel(m, c, parsePortfolio(await acct(LP)), parsePortfolio(await acct(RXL)), parsePortfolio(await acct(RXS)), MK);
      return { m, c, lm, mark: m.markPrice, N: rc.nCap(parsePortfolio(await acct(LP)).capital + parsePortfolio(await acct(LP)).totalLockedMm, c.lambdaBps, m.markPrice) }; };
    const refreshHeld = async () => { const out: TransactionInstruction[] = []; for (const k of [LP, RXL, RXS]) if (await legIn(k, MK)) out.push(refreshLeg(P, { dex: DEX, market: MK, portfolio: k })); return out; };
    const lpw = async (amount: bigint, src: 0 | 1 | 2 = 0) => [...(await refreshHeld()), rc.lpWithdraw(RP, { ...accts, lpAuth: lpAuth.publicKey, destTok: lpAuthTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount, src })];
    const p2p = (l: Taker, sh: Taker, qty: bigint, mode: number = TRADE_MODE.OPEN) => coreTrade(P, { dex: DEX, market: MK, longPortfolio: l.pfl, longOwner: l.kp.publicKey, shortPortfolio: sh.pfl, shortOwner: sh.kp.publicKey, mode, qty });
    const rec = async (t: Taker) => { const b = await acct(rc.deriveTakerRec(RP, CFG, t.pfl)[0]); return b ? rc.parseTakerRec(b) : null; };
    const sync = (t: Taker) => rc.syncRec(RP, { cfg: CFG, takerPortfolio: t.pfl, market: MK });
    const exitOf = (t: Taker, qty?: bigint) => rx.buildExit(conn, { ...accts, program: RP, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey, topUp: { vault: V, sourceToken: t.tok } }, qty);
    const splitIx = (t: Taker) => rc.split(RP, { ...accts, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey });
    const drainIx = (long: boolean) => rc.drain(RP, { ...accts, long });
    const lpStr = async () => `LP ${legStr(await legIn(LP, MK))}, RX_L ${legStr(await legIn(RXL, MK))}, RX_S ${legStr(await legIn(RXS, MK))}`;
    return { MK, CFG, LP, RXL, RXS, PDA, accts, tr, st, lpw, p2p, rec, sync, exitOf, splitIx, drainIx, lpStr, refreshHeld };
  };
  type Book = Awaited<ReturnType<typeof mkBook>>;
  const only = (process.env.RC_SECTIONS ?? "").split(",").filter(Boolean);
  const section = async (name: string, f: () => Promise<void>) => { if (only.length && !only.includes(name)) return; try { await f(); } catch (e: any) { check(`${name}.fatal`, false, `book ${name} aborted: ${errText(e).replace(/\s+/g, " ").slice(0, 300)}`); } };
  // the v8 client exit (client/risk-exit.ts) of a holder, in ONE tx signed by the holder alone; `ec` = the exit case it must take
  const runExit = async (id: string, B: Book, t: Taker, why: string, o: { ec?: number; refusedWith?: number[] } = {}) => {
    let r: Awaited<ReturnType<Book["exitOf"]>>;
    try { r = await B.exitOf(t); } catch (e: any) { check(id, false, `${why}: the client cannot build the exit: ${e?.message ?? e}`); return null; }
    if (!r.ixs.length) { check(id, false, `${why}: holder has no leg in this market`); return null; }
    const a = await attempt(r.ixs, [t.kp]); const l = await legIn(t.pfl, B.MK); const rec = await B.rec(t);
    let rs = ""; let evOk = true;
    if (a.landed) { const lg = await rcLogs(a.sig); const tr = r.steps.find((x) => x.op === "trade");
      if (tr) { evOk = !!lg.route && (o.ec === undefined || r.ec === 5 || r.ec === 1 || lg.route.ec === o.ec); rs = `; on-chain exit case ${lg.route?.ec ?? "none"} qty ${lg.route?.qty ?? "-"}`; }
      if (lg.split) rs += `; split j ${lg.split.j} (q ${lg.split.q}, c ${lg.split.c})`; rs += `; ${lg.cu} CU`; }
    if (o.refusedWith) { check(id, !a.landed && o.refusedWith.includes(a.code ?? -1), `${why}: client [${r.desc.join(" + ")}]: ${a.landed ? "LANDED" : "refused " + a.code} (want Core ${o.refusedWith.join("/")}); holder ${legStr(l)}`); return { r, a }; }
    const caseOk = o.ec === undefined || r.ec === o.ec;
    check(id, a.landed && !l && (!rec || rec.mag === 0n) && evOk && caseOk && r.ixs.length <= 4,
      `${why}: client [${r.desc.join(" + ")}] (client case ${r.ec}${o.ec !== undefined ? `, want ${o.ec}` : ""}): ${a.landed ? "landed" : "REFUSED " + a.code}${rs}; holder ${legStr(l)}, record ${rec?.mag ?? "none"}`);
    return { r, a };
  };
  const slotNow = () => conn.getSlot("confirmed").then(BigInt);
  const pushDir = async (MK: PublicKey, target: bigint) => {
    let pushes = 0;
    for (let i = 0; i < 600; i++) {
      const m = parseMarket(await acct(MK)); if (m.markPrice === target) break;
      const up = target > m.markPrice; let landed = false;
      for (const bps of [20n, 10n]) {
        const step = (m.markPrice * bps) / 10_000n; let next = up ? m.markPrice + step : m.markPrice - step;
        if (up ? next > target : next < target) next = target;
        try { await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: next })], [oracle]); pushes++; landed = true; break; }
        catch (e: any) { const c = errCode(e); if (c !== 104 && c !== 126) throw e; }
      }
      if (!landed) await new Promise((r) => setTimeout(r, 250));
    }
    return pushes;
  };
  const fresh = async (MK: PublicKey) => { const m = parseMarket(await acct(MK)); await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: m.markPrice })], [oracle]).catch(() => undefined); };
  void slotNow; void rp; void kp;

  // surfpool cheatcode: advance the simulated clock (no account state is written; Core sees dt = curSlot - lastOracleSlot)
  const warpTo = async (slot: bigint) => {
    const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_timeTravel", params: [{ absoluteSlot: Number(slot) }] }) });
    const j: any = await r.json(); if (j.error) throw new Error(`surfnet_timeTravel: ${JSON.stringify(j.error)}`);
    for (let i = 0; i < 40 && (await slotNow()) < slot; i++) await new Promise((res) => setTimeout(res, 100));
  };

  // ============ FUND (PROD-018): the funding-inclusive band edge (`hb`) on the R9S book
  const maxFundStep = async (MK: PublicKey, dt = 1500n) => {
    const m0 = parseMarket(await acct(MK)); await warpTo((await slotNow()) + dt);
    const step = (m0.markPrice * 10n) / 10_000n, maxAllowed = (m0.markPrice * 20n) / 10_000n;
    const maxFundDelta = (m0.markPrice * (100_000n * dt)) / (1_000_000n * 72_000n);   // fundingCfg 1000<<32: maxFundE6 1e5
    const f = maxAllowed - step < maxFundDelta ? maxAllowed - step : maxFundDelta;       // the whole budget left: maximum funding
    await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: m0.markPrice + step, fundingSign: 1, fundingE6: f * 10_000n })], [oracle]);
    return { step, f };
  };
  const fund = async (tag: string, o: { n: number; want: "land" | "refuse" }) => {
    const B = await mkBook({ mkt: { fundingCfg: 1000n << 32n } as any, lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n } });
    info(`${tag}0.market`, `funding market fundingCfg ${1000n << 32n} (cap 10%/8h); InitRisk and both receivers accepted it`);
    const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), lg = await mkTaker(40_000_000_000n), zed = await mkTaker(40_000_000_000n);
    await expectLand(`${tag}1.alice-short-2`, [B.tr(al, false, 2n * U)], [al.kp], "alice sells 2 through the RC");
    await expectLand(`${tag}1b.bo-short-2`, [B.tr(bo, false, 2n * U)], [bo.kp], "bo sells 2 through the RC");
    await expectLand(`${tag}2.lg-long-300`, [B.tr(lg, true, 300n * U)], [lg.kp], "outsider lg buys 300 through the RC (LP short 296)");
    await expectLand(`${tag}2b.lg-out-p2p`, [B.p2p(zed, lg, 300n * U, TRADE_MODE.NETTED)], [lg.kp, zed.kp], "lg sells 300 P2P to accomplice zed (Core, no RC)");
    await expectLand(`${tag}2c.sync-lg`, [B.sync(lg)], [], "SyncRec(lg): record -> 0");
    let x = await B.st();
    check(`${tag}2d.state`, x.lm.lp.W === 300n * U && x.lm.lp.L === 304n * U, `W ${fx(x.lm.lp.W)} L* ${fx(x.lm.lp.L)} (want 300 / 304); ${await B.lpStr()}`);
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); the state "LP at its stress lock" that this row needs is made
    // by an off-protocol capital burn that keeps V == SPL == ΣC (CHEAT, lp-burn.ts; reachable on B by deposit sizing or LP losses)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const a = { landed: lo > 0n, code: "burn" } as any;
    x = await B.st(); const p0 = x.mark, e0 = x.lm.lp.eq;
    check(`${tag}3.lp-withdraws-to-lock`, a.landed && x.lm.lp.eq >= x.lm.lp.reqS && x.lm.lp.eq - x.lm.lp.reqS <= 1_000_000n, `LP withdraws ${fx(lo)}: LP settled ${fx(x.lm.lp.eq)}, stress lock ${fx(x.lm.lp.reqS)}, σ ${x.c.padBps}, mark ${p0}`);
    let fSum = 0n, sSum = 0n;
    for (let i = 1; i <= o.n; i++) { const r = await maxFundStep(B.MK); fSum += r.f; sSum += r.step; }
    await fresh(B.MK); x = await B.st();
    const kBps = ((sSum + fSum) * 10_000n) / p0, mBps = ((x.mark - p0) * 10_000n) / p0, drop = e0 - x.lm.lp.eq, want = 296n * (sSum + fSum);
    check(`${tag}4.k-move`, x.mark === p0 + sSum && (o.want === "land" ? 5n * (sSum + fSum) <= p0 : 5n * (sSum + fSum) > p0),
      `${o.n} updates: mark ${x.mark} (+${Number(mBps) / 100}%), price Σ ${fx(sSum)} + funding Σ ${fx(fSum)} per unit (shorts pay) = K move +${Number(kBps) / 100}% of the lock mark ${p0} (${o.want === "land" ? "<= 20%: inside" : "> 20%: outside"} the combined band); harness blockhash retries ${bhRetries}`);
    check(`${tag}4b.drain-is-K`, drop >= want - 2n * BigInt(o.n) && drop <= want + 2n * BigInt(o.n), `LP settled ${fx(e0)} -> ${fx(x.lm.lp.eq)}: drop ${fx(drop)} vs 296 × K move ${fx(want)} (Core charges price + funding through K; ≤ 2 atoms/update rounding)`);
    const ta = await tokBal(al.tok), tb = await tokBal(bo.tok);
    if (o.want === "land") {
      await runExit(`${tag}5.alice-exit`, B, al, `alice's one-tx client exit at K +${Number(kBps) / 100}% (inside 20%), mark +${Number(mBps) / 100}%`);
      await runExit(`${tag}6.bo-exit`, B, bo, "bo's one-tx client exit");
    } else {
      await runExit(`${tag}5.alice-exit`, B, al, `alice's one-tx client exit at K +${Number(kBps) / 100}% (outside 20%), mark only +${Number(mBps) / 100}%`, { refusedWith: [107] });
    }
    check(`${tag}7.no-deposit`, (await tokBal(al.tok)) === ta && (await tokBal(bo.tok)) === tb, "alice / bo token balances unchanged (no holder deposit)");
    await conservation(`${tag}.conservation`);
  };
  await section("FUND20", () => fund("FUND20.", { n: Number(process.env.FUND_LAND_N ?? 95), want: "land" }));
  await section("FUND21", () => fund("FUND21.", { n: Number(process.env.FUND_REFUSE_N ?? 102), want: "refuse" }));

  // ============ FUND22 / FUND23 (lane v8d, owner decision PROD-020: the band `hb` is TWO-SIDED on K). Council r11 veto (Attacker A3,
  // Risk S1b): funding paid TO the LP's side takes K below p0 − 20% (the LP gains), a same-side holder hands off into the LP down
  // there (covered, ungated: no lock check, the anchor does not move), then K comes back up to the top of the band. The units
  // handed in at the trough ride more than the 2σ the lock covers. `hb` is false on this path: K left [p0 − 20%, p0 + 20%].
  //   Book: LP short 296, short records alice 2 + mallory 100 (W 398, L* 500), the LP withdrawn to its stress lock.
  //   1. n1 UpdateOracles, mark flat, maximum funding paid by LONGS to shorts (the LP's side): K falls 0.2% of p0 per update.
  //   2. mallory's one-tx client exit (case 0: her 100 handed into the LP, LP short 396; no lpCovers).
  //   3. n1 updates, mark flat, the same funding paid back by shorts (Σ funding since the lock = 0, K back at p0).
  //   4. price-only updates to the mark p0 + 19.9% (K +19.9%: inside the band on the top side).
  //   5. alice's one-tx client exit (case 0, LP post leg 398 at mark +19.9%).
  //   FUND22 (n1 115: trough K −23%, `hb` FALSE: outside the risk window, not claimed): refused 107 (model: Risk S1b, Attacker path2).
  //   FUND23 (n1 99: trough K −19.8%, `hb` holds; same steps 2-5): lands with no deposit. NOT inside the risk window: `hbook` is
  //   literally false (the LP's funding gain from the trough is pending), so window_path does not apply; ELF evidence only.
  const fundStep = async (MK: PublicKey, sign: 0 | 1, dt = 1500n) => {
    const m0 = parseMarket(await acct(MK)); await warpTo((await slotNow()) + dt);
    const maxAllowed = (m0.markPrice * 20n) / 10_000n, maxFundDelta = (m0.markPrice * (100_000n * dt)) / (1_000_000n * 72_000n);
    const f = maxAllowed < maxFundDelta ? maxAllowed : maxFundDelta;
    await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: m0.markPrice, fundingSign: sign, fundingE6: f * 10_000n })], [oracle]);
    return f;
  };
  const priceStepTo = async (MK: PublicKey, target: bigint, dt = 1500n) => {
    const m0 = parseMarket(await acct(MK)); if (m0.markPrice >= target) return 0n; await warpTo((await slotNow()) + dt);
    let next = m0.markPrice + (m0.markPrice * 20n) / 10_000n; if (next > target) next = target;
    await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: next })], [oracle]);
    return next - m0.markPrice;
  };
  const excursion = async (tag: string, o: { n1: number; want: "land" | "refuse" }) => {
    const B = await mkBook({ mkt: { fundingCfg: 1000n << 32n } as any, lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n } });
    info(`${tag}0.market`, `funding market fundingCfg ${1000n << 32n} (cap 10%/8h)`);
    const al = await mkTaker(2_000_000_000n), mal = await mkTaker(20_000_000_000n), lg = await mkTaker(60_000_000_000n), zed = await mkTaker(80_000_000_000n);
    await expectLand(`${tag}1.alice-short-2`, [B.tr(al, false, 2n * U)], [al.kp], "alice sells 2 through the RC");
    await expectLand(`${tag}1b.mallory-short-100`, [B.tr(mal, false, 100n * U)], [mal.kp], "mallory sells 100 through the RC");
    await expectLand(`${tag}2.lg-long-398`, [B.tr(lg, true, 398n * U)], [lg.kp], "outsider lg buys 398 through the RC (LP short 296)");
    await expectLand(`${tag}2b.lg-out-p2p`, [B.p2p(zed, lg, 398n * U, TRADE_MODE.NETTED)], [lg.kp, zed.kp], "lg sells 398 P2P to accomplice zed (Core, no RC)");
    await expectLand(`${tag}2c.sync-lg`, [B.sync(lg)], [], "SyncRec(lg): record -> 0");
    let x = await B.st();
    check(`${tag}2d.state`, x.lm.lp.W === 398n * U && x.lm.lp.L === 500n * U, `W ${fx(x.lm.lp.W)} L* ${fx(x.lm.lp.L)} (want 398 / 500); ${await B.lpStr()}`);
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); the state "LP at its stress lock" that this row needs is made
    // by an off-protocol capital burn that keeps V == SPL == ΣC (CHEAT, lp-burn.ts; reachable on B by deposit sizing or LP losses)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const a = { landed: lo > 0n, code: "burn" } as any;
    x = await B.st(); const p0 = x.mark, e0 = x.lm.lp.eq, up = (p0 * 2000n + 9_999n) / 10_000n;
    check(`${tag}3.lp-withdraws-to-lock`, a.landed && x.lm.lp.eq >= x.lm.lp.reqS && x.lm.lp.eq - x.lm.lp.reqS <= 1_000_000n, `LP withdraws ${fx(lo)}: LP settled ${fx(x.lm.lp.eq)}, stress lock ${fx(x.lm.lp.reqS)}, σ ${x.c.padBps}, mark ${p0} (the last landed lock check = the anchor; band K in [${p0 - up}, ${p0 + up}])`);
    let f1 = 0n; for (let i = 0; i < o.n1; i++) f1 += await fundStep(B.MK, 0);
    await fresh(B.MK); x = await B.st();
    const troughBps = (f1 * 10_000n) / p0, outside = p0 - f1 < p0 - up;
    check(`${tag}4.trough`, x.mark === p0 && (o.want === "refuse" ? outside : !outside),
      `${o.n1} updates, mark flat ${x.mark}, longs pay ${fx(f1)} per unit to shorts (the LP's side): K at the trough = p0 − ${Number(troughBps) / 100}% (${outside ? "BELOW p0 − 20%: hb FALSE, outside the risk window, not claimed from here on" : ">= p0 − 20%: hb holds (in the band); hbook is false while the LP's funding gain is pending, so NOT inside the risk window"}); LP settled ${fx(e0)} -> ${fx(x.lm.lp.eq)}; harness blockhash retries ${bhRetries}`);
    await runExit(`${tag}5.mallory-exit-at-trough`, B, mal, `mallory's one-tx client exit at the trough (hand-off of 100 into the LP; covered, no lock check)`, { ec: 0 });
    info(`${tag}5b.book`, `${await B.lpStr()}; LP settled ${fx((await B.st()).lm.lp.eq)}`);
    let f2 = 0n; for (let i = 0; i < o.n1; i++) f2 += await fundStep(B.MK, 1);
    const target = p0 + (p0 * 1_990n) / 10_000n; let s2 = 0n, n2 = 0;
    for (let i = 0; i < 400; i++) { const d = await priceStepTo(B.MK, target); if (d === 0n) break; s2 += d; n2++; }
    await fresh(B.MK); x = await B.st();
    const kEnd = p0 + s2 + (f2 - f1); // K = p0 + price Σ + funding Σ paid to longs (−f1 + f2)
    const kEndOk = f2 === f1 && x.mark === target && x.mark === p0 + s2 && kEnd - p0 <= up;
    check(`${tag}6.k-end`, kEndOk, `${o.n1} funding updates back (shorts pay ${fx(f2)}; Σ funding since the lock ${fx(f2 - f1)}), then ${n2} price updates: mark ${x.mark} (+${Number(((x.mark - p0) * 10_000n) / p0) / 100}%), K = p0 + ${Number(((kEnd - p0) * 10_000n) / p0) / 100}% (inside the top of the band; the only event outside the band is the trough)`);
    const lpP = parsePortfolio(await acct(B.LP));
    info(`${tag}6b.lp`, `before alice's exit: LP settled ${fx(x.lm.lp.eq)} (lock was ${fx(e0)}; drop ${fx(e0 - x.lm.lp.eq)}), capital ${fx(lpP.capital)}, pending posPnl ${fx(lpP.legs.reduce((a, l) => a + l.posPnl, 0n))}; model drop 100 × trough + 396 × 19.9 + fee 10 = ${fx(100n * f1 + 396n * s2 + 10n * U)}`);
    const ta = await tokBal(al.tok);
    if (o.want === "land") await runExit(`${tag}7.alice-exit`, B, al, `alice's one-tx client exit at mark +19.9% after a trough inside the band (−${Number(troughBps) / 100}%; hbook false: not inside the risk window, ELF evidence only)`, { ec: 0 });
    else await runExit(`${tag}7.alice-exit-not-claimed`, B, al, `alice's one-tx client exit at mark +19.9% after a trough outside the band (−${Number(troughBps) / 100}%; hb false: outside the risk window, not claimed)`, { refusedWith: [107] });
    check(`${tag}8.no-deposit`, (await tokBal(al.tok)) === ta, "alice's token balance unchanged (no holder deposit)");
    await conservation(`${tag}.conservation`);
  };
  await section("FUND22", () => excursion("FUND22.", { n1: Number(process.env.FUND_EXC_N ?? 115), want: "refuse" }));
  await section("FUND23", () => excursion("FUND23.", { n1: Number(process.env.FUND_CTL_N ?? 99), want: "land" }));

  // ============ HF1 / HFC (council lean-risk-r12 veto, Risk seat; lane v8e, owner decision PROD-022). Others' hand-offs at a mark
  // ABOVE the stressed mark p0 + 20% while funding paid by longs holds K inside the band: Core charges each hand-off fee at the current
  // mark from LP capital and a covered hand-off runs no lock check, so `hfees` fails (by USDC, not atoms). `hb`, `hp` and no ADL
  // all hold (docs/risk-spec-2.11.md, binder table). HF1 is therefore NOT claimed (refused 107/108 recorded).
  //   HF1: mallory hands 1000 off at mark +40% (K at the band bottom), then K back to +20% and the mark to +20%: alice refused.
  //   HFC: the same with mallory's hand-off at +20% (hfees holds with equality: fees 120,000,000 + 12,000 atoms = one fee on W
  //   1000.1 at +20%): alice lands, no deposit.
  const MAXMOVE = 40n, DT = 3000n;
  const upd = async (MK: PublicKey, price: bigint, sign: 0 | 1, f: bigint) => {
    await warpTo((await slotNow()) + DT);
    await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price, fundingSign: sign, fundingE6: f * 10_000n })], [oracle]);
  };
  const hf = async (tag: string, o: { mh: bigint; want: "land" | "refuse" }) => {
    const B = await mkBook({ mkt: { fundingCfg: 1000n << 32n, maxMoveBps: MAXMOVE } as any, lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n } });
    const al = await mkTaker(2_000_000_000n), mal = await mkTaker(200_000_000_000n), lg = await mkTaker(150_000_000_000n), zed = await mkTaker(200_000_000_000n);
    const qA = U / 10n, V = 1000n * U;
    await expectLand(`${tag}1.alice-short-0.1`, [B.tr(al, false, qA)], [al.kp], "alice sells 0.1 through the RC");
    await expectLand(`${tag}1b.mallory-short-1000`, [B.tr(mal, false, V)], [mal.kp], "mallory sells 1000 through the RC");
    await expectLand(`${tag}2.lg-long`, [B.tr(lg, true, V + qA)], [lg.kp], "outsider lg buys 1000.1 through the RC (LP flat)");
    await expectLand(`${tag}2b.lg-out-p2p`, [B.p2p(zed, lg, V + qA, TRADE_MODE.NETTED)], [lg.kp, zed.kp], "lg sells 1000.1 P2P to zed (Core, no RC)");
    await expectLand(`${tag}2c.sync-lg`, [B.sync(lg)], [], "SyncRec(lg): record -> 0");
    let x = await B.st();
    check(`${tag}2d.state`, x.lm.lp.W === V + qA && x.lm.lp.L === 2n * (V + qA), `W ${fx(x.lm.lp.W)} L* ${fx(x.lm.lp.L)}; ${await B.lpStr()}`);
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); the state "LP at its stress lock" that this row needs is made
    // by an off-protocol capital burn that keeps V == SPL == ΣC (CHEAT, lp-burn.ts; reachable on B by deposit sizing or LP losses)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const a = { landed: lo > 0n, code: "burn" } as any;
    x = await B.st(); const p0 = x.mark, e0 = x.lm.lp.eq, up = (p0 * 2000n + 9_999n) / 10_000n;
    check(`${tag}3.lp-withdraws-to-lock`, a.landed && x.lm.lp.eq >= x.lm.lp.reqS && x.lm.lp.eq - x.lm.lp.reqS <= 1_000_000n, `LP settled ${fx(e0)}, stress lock ${fx(x.lm.lp.reqS)}, mark ${p0}, band K in [${p0 - up}, ${p0 + up}]`);
    let k = 0n, n = 0, inBand = true, kMin = 0n, kMax = 0n; const note = () => { if (k < -up || k > up) inBand = false; if (k < kMin) kMin = k; if (k > kMax) kMax = k; n++; };
    // A: funding only (longs pay shorts), K -> p0 - up
    while (k > -up) { const m = parseMarket(await acct(B.MK)).markPrice; const f0 = (m * MAXMOVE) / 10_000n; const f = f0 < k + up ? f0 : k + up; await upd(B.MK, m, 0, f); k -= f; note(); }
    // A2: mark -> mh with equal funding paid by longs each update (Core nets to 0: K unchanged)
    for (;;) { const m = parseMarket(await acct(B.MK)).markPrice; if (m >= o.mh) break; const h = (m * MAXMOVE) / 10_000n / 2n; const d = h < o.mh - m ? h : o.mh - m; await upd(B.MK, m + d, 0, d); note(); }
    x = await B.st();
    check(`${tag}4.at-handin`, x.mark === o.mh && k === -up && inBand, `${n} updates: mark ${x.mark} (+${Number(((x.mark - p0) * 10_000n) / p0) / 100}%), K = p0 ${k} (band bottom), every update in band ${inBand}; LP settled ${fx(x.lm.lp.eq)}`);
    await runExit(`${tag}5.mallory-exit`, B, mal, `mallory's one-tx client exit at mark ${x.mark} (hand-off of 1000 into the flat LP; covered)`, { ec: 0 });
    x = await B.st(); info(`${tag}5b.book`, `${await B.lpStr()}; LP settled ${fx(x.lm.lp.eq)} (hand-off fee at mark ${x.mark})`);
    // C: mark -> p0 + up, K -> p0 + up (funding paid by shorts), K monotone up, never above p0 + up
    const pS = p0 + up;
    for (let i = 0; i < 2000; i++) {
      const m = parseMarket(await acct(B.MK)).markPrice; const dm = m - pS, dk = up - k; if (dm <= 0n && dk <= 0n) break;
      const Bud = (m * MAXMOVE) / 10_000n; const d = dm < Bud / 4n ? dm : Bud / 4n; const ks = dk < Bud - 2n * d ? dk : Bud - 2n * d;
      await upd(B.MK, m - d, 1, d + ks); k += ks; note();
    }
    await fresh(B.MK); x = await B.st();
    check(`${tag}6.band-hb-hp`, x.mark === pS && k === up && inBand && kMin >= -up && kMax <= up, `${n} updates total; after EVERY one K - p0 in [${kMin}, ${kMax}] within ±${up} (20% of p0): ${inBand}; mark at the exit ${x.mark} = p0 + 20% (hp holds); no liquidation / ADL`);
    const lpP = parsePortfolio(await acct(B.LP));
    info(`${tag}6b.lp`, `before alice's exit: LP settled ${fx(x.lm.lp.eq)} (lock was ${fx(e0)}), capital ${fx(lpP.capital)}; alice's hand-off needs IM(LP 1000.1 at ${x.mark}) + fee(0.1) ≈ ${fx(cdiv((V + qA) * x.mark, 1_000_000n) * 500n / 10_000n)}`);
    const ta = await tokBal(al.tok);
    if (o.want === "land") await runExit(`${tag}7.alice-exit`, B, al, `alice's one-tx client exit with hb, hp and hfees (equality) holding`, { ec: 0 });
    else await runExit(`${tag}7.alice-exit-not-claimed`, B, al, `alice's one-tx client exit with hb + hp holding but hfees FALSE (mallory's hand-off fee at +40% > the lock's fee term at +20%; PROD-022: outside the risk window, not claimed)`, { refusedWith: [107, 108] });
    check(`${tag}8.no-deposit`, (await tokBal(al.tok)) === ta, "alice's token balance unchanged");
    await conservation(`${tag}.conservation`);
  };
  const cdiv = (a: bigint, b: bigint) => (a + b - 1n) / b;
  await section("HF1", () => hf("HF1.", { mh: 140_000_000n, want: "refuse" }));
  await section("HFC", () => hf("HFC.", { mh: 120_000_000n, want: "land" }));

  // ============ SD (council lean-risk-r13 #1, Attacker; lane v8f): SetDials and σ (the σ row and "The anchor" of docs/risk-spec-2.11.md).
  // On ELF 9caf1d01 SetDials rewrote padBps with no lock check (seats/attacker-evidence/attacker-r13-sigma.lean: R9S locked at
  // σ 2000, raised to 3000, mark +25%: the hand-off needs 1,862.75 vs 516 USDC, refused 107). These rows test what dddc00ba does.
  //   SD (the attacker's book): SD.5 / SD.6 / SD.6b RED on 9caf1d01 (the raise lands, σ 3000), GREEN on v8f; SD.8 RED on 9caf1d01 (a
  //   refusal at a mark the stored σ's band covers: the r13 #1 gap on the ELF). SDC (controls): a covered raise lands (an anchor), a lowering lands, a raise without accounts never does.
  const sdIx = async (B: Book, pad: bigint, lock: boolean, swap = false) => { const c = parseRiskCfg(await acct(B.CFG));
    return rc.setDials(RP, { cfg: B.CFG, riskAuth: riskAuth.publicKey, market: B.MK, lambdaBps: c.lambdaBps, kinkBps: c.kinkBps, utilMaxBps: c.utilMaxBps,
      thr: [c.thr[0], c.thr[1], c.thr[2]], lev: [c.lev[0], c.lev[1], c.lev[2]], padBps: pad,
      lock: lock ? (swap ? { lpPortfolio: B.RXL, rxLong: B.LP, rxShort: B.RXS } : { lpPortfolio: B.LP, rxLong: B.RXL, rxShort: B.RXS }) : undefined }); };
  const reqAt = async (B: Book, pad: bigint) => { const m = parseMarket(await acct(B.MK)), c = parseRiskCfg(await acct(B.CFG));
    const lm = rc.lpModel(m, { ...c, padBps: pad }, parsePortfolio(await acct(B.LP)), parsePortfolio(await acct(B.RXL)), parsePortfolio(await acct(B.RXS)), B.MK);
    return { eq: lm.lp.eq, req: lm.lp.reqS > lm.lp.reqL ? lm.lp.reqS : lm.lp.reqL }; };
  const upOf = (p: bigint, pad: bigint) => (p * pad + 9_999n) / 10_000n;
  const r9sLocked = async (tag: string) => {
    const B = await mkBook({ lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n } });
    const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), lg = await mkTaker(40_000_000_000n), zed = await mkTaker(40_000_000_000n);
    await expectLand(`${tag}1.alice-short-2`, [B.tr(al, false, 2n * U)], [al.kp], "alice sells 2 through the RC");
    await expectLand(`${tag}1b.bo-short-2`, [B.tr(bo, false, 2n * U)], [bo.kp], "bo sells 2 through the RC");
    await expectLand(`${tag}2.lg-long-300`, [B.tr(lg, true, 300n * U)], [lg.kp], "outsider lg buys 300 through the RC (LP short 296)");
    await expectLand(`${tag}2b.lg-out-p2p`, [B.p2p(zed, lg, 300n * U, TRADE_MODE.NETTED)], [lg.kp, zed.kp], "lg sells 300 P2P to accomplice zed (Core, no RC)");
    await expectLand(`${tag}2c.sync-lg`, [B.sync(lg)], [], "SyncRec(lg): record -> 0");
    let x = await B.st();
    check(`${tag}2d.state`, x.lm.lp.W === 300n * U && x.lm.lp.L === 304n * U, `W ${fx(x.lm.lp.W)} L* ${fx(x.lm.lp.L)} (want 300 / 304); ${await B.lpStr()}`);
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); the state "LP at its stress lock" that this row needs is made
    // by an off-protocol capital burn that keeps V == SPL == ΣC (CHEAT, lp-burn.ts; reachable on B by deposit sizing or LP losses)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const a = { landed: lo > 0n, code: "burn" } as any;
    x = await B.st();
    check(`${tag}3.lp-withdraws-to-lock`, a.landed && x.c.padBps === 2000n && x.lm.lp.eq >= x.lm.lp.reqS && x.lm.lp.eq - x.lm.lp.reqS <= 1_000_000n,
      `LP withdraws ${fx(lo)}: LP settled ${fx(x.lm.lp.eq)}, stress lock ${fx(x.lm.lp.reqS)} at σ ${x.c.padBps}, mark ${x.mark} (the anchor: LpWithdraw src 0)`);
    return { B, al, bo, p0: x.mark };
  };
  await section("SD", async () => {
    const { B, al, p0 } = await r9sLocked("SD.");
    const r3 = await reqAt(B, 3000n);
    info("SD.3b.lock-at-3000", `at σ 3000 the same book needs ${fx(r3.req)} > settled ${fx(r3.eq)}: the lock holds at 2000 only (attacker-r13-sigma (1))`);
    await expectLand("SD.4.same-sigma-no-accounts", [await sdIx(B, 2000n, false)], [riskAuth], "SetDials at the stored σ 2000 with no extra accounts (not a raise; λ / tiers unchanged)");
    await expectFail("SD.5.raise-uncovered-refused", [await sdIx(B, 3000n, true)], [riskAuth], RERR.lpLock, "riskAuth raises σ 2000 -> 3000 with [lp, rxL, rxS] while the LP covers only σ 2000 (r13 #1: on 9caf1d01 this landed with no lock check)");
    await expectFail("SD.6.raise-no-accounts-refused", [await sdIx(B, 3000n, false)], [riskAuth], RERR.lpLock, "riskAuth raises σ 2000 -> 3000 with no LP / receiver accounts (a raise cannot be lock-checked without them)");
    let x = await B.st();
    check("SD.6b.sigma-unchanged", x.c.padBps === 2000n, `padBps ${x.c.padBps} after SD.4-6 (want 2000: σ = padBps is still the σ the lock was checked at)`);
    const pushes = await pushDir(B.MK, 125_000_000n); await fresh(B.MK); x = await B.st();
    const sig = x.c.padBps, top = p0 + upOf(p0, sig);
    info("SD.7.mark-plus-25", `${pushes} price-only UpdateOracles (fundingCfg 0: K = mark): mark ${p0} -> ${x.mark} (+${Number(((x.mark - p0) * 10_000n) / p0) / 100}%); stored σ ${sig}, its band top p0 + up = ${top}; LP settled ${fx(x.lm.lp.eq)}`);
    const ta = await tokBal(al.tok);
    const r = await runExit("SD.8a.alice-exit", B, al, `alice's one-tx client exit at mark ${x.mark}`, { refusedWith: [107, 108] });
    const refused = !!r && !r.a.landed;
    check("SD.8.refusal-outside-window", !refused || x.mark > top,
      `alice ${refused ? "refused " + r?.a.code : "landed"} at mark ${x.mark}; the stored σ ${sig} puts the band top at ${top}: ${x.mark > top ? "the mark is above it (hp false), outside the risk window, not claimed" : "the mark is INSIDE the stored σ's band, so a refusal here is the r13 #1 gap"}`);
    check("SD.9.no-deposit", (await tokBal(al.tok)) === ta, "alice's token balance unchanged");
    await conservation("SD.conservation");
  });
  await section("SDC", async () => {
    const { B } = await r9sLocked("SDC.");
    const r3 = await reqAt(B, 3000n); const dep = r3.req - r3.eq + 1_000_000n;
    await expectLand("SDC.4.lp-deposits", [depositCollateral(P, V, { portfolio: B.LP, depositor: lpFunder.publicKey, sourceToken: lpFunderTok, amount: dep })], [lpFunder], `LP deposits ${fx(dep)} (σ 3000 lock ${fx(r3.req)} − settled ${fx(r3.eq)} + 1 USDC)`);
    await expectFail("SDC.5.raise-swapped-accounts", [await sdIx(B, 3000n, true, true)], [riskAuth], RERR.bindMismatch, "σ raise with RX_L passed as the LP and the LP as RX_L (checkLp / checkRx bind the cfg's keys)");
    await expectFail("SDC.6.raise-covered-no-accounts", [await sdIx(B, 3000n, false)], [riskAuth], RERR.lpLock, "σ raise with no accounts, even though the LP now covers σ 3000");
    await expectLand("SDC.7.raise-covered-lands", [await sdIx(B, 3000n, true)], [riskAuth], "σ raise 2000 -> 3000 with [lp, rxL, rxS] and the LP covering σ 3000 (a lock check: the anchor moves here)");
    let x = await B.st(); let q = await reqAt(B, 3000n);
    check("SDC.7b.sigma-3000-covered", x.c.padBps === 3000n && q.eq >= q.req, `padBps ${x.c.padBps}; LP settled ${fx(q.eq)} >= lock at σ 3000 ${fx(q.req)}`);
    await expectFail("SDC.8.lower-refused-while-records-open", [await sdIx(B, 2000n, false)], [riskAuth], RERR.recordsOpen, "σ lowered 3000 -> 2000 with the book's records open: refused 1036 (v8h option B, HIGH-2: no σ lowering while a record is open; v8c landed it by CapitalV8.lock_lowered)");
    x = await B.st(); q = await reqAt(B, 2000n); const q3 = await reqAt(B, 3000n);
    check("SDC.8b.sigma-stays-3000-and-covered", x.c.padBps === 3000n && q3.req <= q3.eq, `padBps ${x.c.padBps} (want 3000: the lowering was refused); lock at σ 3000 ${fx(q3.req)} <= settled ${fx(q3.eq)}`);
    await conservation("SDC.conservation");
  });

  await conservation("Z.conservation-end");
  const bad = rows.filter((r) => r.ok === false);
  console.log(`\nRISK FUND E2E: ${rows.filter((r) => r.ok === true).length} ok / ${bad.length} failed`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows }, null, 1));
  process.exit(bad.length ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(2); });
