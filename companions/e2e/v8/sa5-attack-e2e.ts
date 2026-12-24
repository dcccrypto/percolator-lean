/**
 * Self-attack r5 A3 (timing / re-anchor) on RiskController v8b; written on ELF 9caf1d01, re-run on the current ELF (the log binds the
 * ELF hash; Drain / LpWithdraw code is identical in both), Core a653dcf. Defensive, local simnet.
 * Helpers copied verbatim from e2e/v8/risk-fund-e2e.ts (incl. the blockhash-only send retry and surfnet_timeTravel warp).
 * Question (r5 A3): do these calls land WITHOUT re-checking the lock: the no-op Drain, the case-3 Drain (handleDrain checks
 * lpCovers only `if ec != 3`) and a receiver LpWithdraw (src 1/2: rxWdOk only)? If so they are not anchors. Which calls ARE anchors, and
 * what an anchor means for the risk window, is stated in docs/risk-spec-2.11.md ("The anchor") only; this file restates neither.
 *   RANCH: FUND book (funding cap 10%/8h) shaped like R9S (LP short ~301, short holders alice 2 / bo 2) plus RX_L long 3 atoms
 *   (DRF recipe). LP withdrawn to its stress lock at p0. 90 max-funding updates (K ~+18%). At that point: a gated LP withdrawal of
 *   1 atom (control, must be refused), a no-op Drain, a receiver withdrawal (src 2) and a case-3 Drain (all expected to land).
 *   Then 14 more updates (mark ~+1.4%, K ~+2.8% since then): alice's one-tx client exit.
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


  // ============ RANCH (A3 re-anchor)
  const maxFundStep = async (MK: PublicKey, dt = 1500n) => {
    const m0 = parseMarket(await acct(MK)); await warpTo((await slotNow()) + dt);
    const step = (m0.markPrice * 10n) / 10_000n, maxAllowed = (m0.markPrice * 20n) / 10_000n;
    const maxFundDelta = (m0.markPrice * (100_000n * dt)) / (1_000_000n * 72_000n);
    const f = maxAllowed - step < maxFundDelta ? maxAllowed - step : maxFundDelta;
    await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: m0.markPrice + step, fundingSign: 1, fundingE6: f * 10_000n })], [oracle]);
    return { step, f };
  };
  const eqOf = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return f.capital + f.totalLockedMm; };
  const ctxOf = (B: Book, t: Taker) => ({ ...B.accts, program: RP, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey, topUp: { vault: V, sourceToken: t.tok } });
  const wallet = async (t: Taker, amt = 50_000_000n) => { await mintTo(conn, funder, MINT, t.tok, funder, amt, [], { commitment: "confirmed" }); };
  await section("RANCH", async () => {
    const n1 = Number(process.env.N1 ?? 90), n2 = Number(process.env.N2 ?? 14);
    const B = await mkBook({ mkt: { fundingCfg: 1000n << 32n } as any, lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n } });
    const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), lg = await mkTaker(40_000_000_000n), zed = await mkTaker(40_000_000_000n);
    const a2 = await mkTaker(2_000_000_000n), mal = await mkTaker(2_000_000_000n), acc = await mkTaker(2_000_000_000n), zz = await mkTaker(2_000_000_000n);
    await wallet(mal);
    // RX_L long atoms (DRF recipe): two long buyers of 5, an accomplice sells 5000001 (LP short 4999999), mallory Splits (case 5)
    await expectLand("RANCH.0a", [B.tr(a2, true, 5n * U)], [a2.kp], "a2 buys 5 via the RC");
    await expectLand("RANCH.0b", [B.tr(mal, true, 5n * U)], [mal.kp], "mallory buys 5 via the RC");
    await expectLand("RANCH.0c", [B.tr(acc, false, 5n * U + 1n)], [acc.kp], "accomplice sells 5000001 (LP short 4999999)");
    await expectLand("RANCH.0d.split", (await rx.buildSplit(conn, ctxOf(B, mal))).ixs, [mal.kp], "mallory Splits (RX_L long atoms)");
    await expectLand("RANCH.0e.acc-out", [B.p2p(acc, zz, 5n * U + 1n, TRADE_MODE.NETTED)], [acc.kp, zz.kp], "accomplice buys back 5000001 P2P from zz (Core)");
    await expectLand("RANCH.0f.sync-acc", [B.sync(acc)], [], "SyncRec(acc)");
    info("RANCH.0g", await B.lpStr());
    // the R9S shape on top
    await expectLand("RANCH.1a", [B.tr(al, false, 2n * U)], [al.kp], "alice sells 2 via the RC");
    await expectLand("RANCH.1b", [B.tr(bo, false, 2n * U)], [bo.kp], "bo sells 2 via the RC");
    await expectLand("RANCH.1c", [B.tr(lg, true, 300n * U)], [lg.kp], "outsider lg buys 300 via the RC");
    await expectLand("RANCH.1d", [B.p2p(zed, lg, 300n * U, TRADE_MODE.NETTED)], [lg.kp, zed.kp], "lg sells 300 P2P to zed");
    await expectLand("RANCH.1e", [B.sync(lg)], [], "SyncRec(lg)");
    let x = await B.st();
    info("RANCH.1f.state", `W ${fx(x.lm.lp.W)} L* ${fx(x.lm.lp.L)}; ${await B.lpStr()}`);
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); the state "LP at its stress lock" that this row needs is made
    // by an off-protocol capital burn that keeps V == SPL == ΣC (CHEAT, lp-burn.ts; reachable on B by deposit sizing or LP losses)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const a = { landed: lo > 0n, code: "burn" } as any;
    x = await B.st(); const p0 = x.mark;
    check("RANCH.2.lock", a.landed && x.lm.lp.eq >= x.lm.lp.reqS && x.lm.lp.eq - x.lm.lp.reqS <= 1_000_000n, `LP withdraws ${fx(lo)} to its lock: settled ${fx(x.lm.lp.eq)}, stress lock ${fx(x.lm.lp.reqS)}, σ ${x.c.padBps}, lock mark p0 ${p0}`);
    let fSum = 0n, sSum = 0n;
    for (let i = 1; i <= n1; i++) { const r = await maxFundStep(B.MK); fSum += r.f; sSum += r.step; }
    await fresh(B.MK); x = await B.st(); const pd = x.mark, kd = sSum + fSum;
    info("RANCH.3.after-funding", `after ${n1} updates: mark ${pd} (+${Number(((pd - p0) * 10_000n) / p0) / 100}% of p0), K move +${Number((kd * 10_000n) / p0) / 100}% of p0; LP settled ${fx(x.lm.lp.eq)} vs lock-at-this-mark ${fx(x.lm.lp.reqS)}`);
    // control: a gated action here must re-check the lock and is refused (the lock is not met at this mark)
    // v8h (option B): with records open the LP guard answers before the gated checks (1029 / 1035 still guard a released market: rc-optb-e2e.ts OBW)
    await expectFail("RANCH.4.control-gated-wd", await B.lpw(1n, 0), [lpAuth], [RERR.recordsOpen], "gated LP withdrawal of 1 atom (src 0) at this point (records open: 1036)");
    // the actions the text names that land WITHOUT the LP lock
    { const d = await attempt([B.drainIx(false)], []); const dl = d.landed ? await rcLogs(d.sig) : null;
      check("RANCH.5.noop-drain-lands", d.landed, `permissionless Drain RX_S (flat): ${d.landed ? `tx landed, event landed=${dl?.drain?.landed} ec ${dl?.drain?.ec}` : "refused " + d.code}`); }
    { x = await B.st(); const amt = x.lm.rxS.wdMax > 0n ? 1n : 0n;
      if (amt) await expectLand("RANCH.6.rx-withdraw-lands", await B.lpw(1n, 2), [lpAuth], `LP withdrawal src 2 (RX_S, 1 atom; wdMax ${x.lm.rxS.wdMax}) at this point`);
      else info("RANCH.6.rx-withdraw", `RX_S wdMax 0 (eq ${x.lm.rxS.eq} req ${x.lm.rxS.req}): skipped`); }
    { const d = await attempt([B.drainIx(true)], []); const dl = d.landed ? await rcLogs(d.sig) : null;
      check("RANCH.7.case3-drain-lands", d.landed && dl?.drain?.landed === true && dl?.drain?.ec === 3, `permissionless Drain RX_L vs LP short: ${d.landed ? `landed=${dl?.drain?.landed} ec ${dl?.drain?.ec} qty ${dl?.drain?.qty}` : "refused " + d.code}; ${await B.lpStr()}`); }
    x = await B.st(); const pA = x.mark;
    info("RANCH.7b.post-drain", `LP settled ${fx(x.lm.lp.eq)} vs lock at the mark of these calls ${fx(x.lm.lp.reqS)} (${x.lm.lp.ok ? "met" : "NOT met"})`);
    let fS2 = 0n, sS2 = 0n;
    for (let i = 1; i <= n2; i++) { const r = await maxFundStep(B.MK); fS2 += r.f; sS2 += r.step; }
    await fresh(B.MK); x = await B.st();
    const kAll = sSum + fSum + sS2 + fS2;
    info("RANCH.8.moves", `since the last call that landed without a lock check (drain/withdrawal at mark ${pA}): mark +${Number(((x.mark - pA) * 10_000n) / pA) / 100}%, price+funding (K) +${Number(((sS2 + fS2) * 10_000n) / pA) / 100}%; since the real lock p0 ${p0}: mark +${Number(((x.mark - p0) * 10_000n) / p0) / 100}%, K +${Number((kAll * 10_000n) / p0) / 100}%`);
    const ta = await tokBal(al.tok);
    const r = await runExit("RANCH.9.alice-exit", B, al, "alice's one-tx client exit after the no-op / case-3 Drain and the receiver withdrawal (none of them re-checks the lock)", { refusedWith: [107] });
    check("RANCH.9b.no-deposit", (await tokBal(al.tok)) === ta, "alice token balance unchanged");
    info("RANCH.9c", `alice exit ${r?.a.landed ? "LANDED" : "refused " + r?.a.code}`);
    await conservation("RANCH.conservation");
  });

  await conservation("Z.conservation-end");
  const bad = rows.filter((r) => r.ok === false);
  console.log(`\nSA5 E2E: ${rows.filter((r) => r.ok === true).length} ok / ${bad.length} failed`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows }, null, 1));
  process.exit(bad.length ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(2); });
