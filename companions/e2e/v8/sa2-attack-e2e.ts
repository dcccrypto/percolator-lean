/**
 * Self-attack round 2 e2e on RiskController v8 at c300ba69 (pre-council gate, ~/leanmig/selfattack-rcv8/r2/BRIEF.md). NEW file;
 * helpers copied from e2e/v8/sa-attack-e2e.ts (round 1, itself from risk-v8-e2e.ts). Sections (each its own market / cfg / LP / receivers):
 *   RXF  A6 fix: a plan built before another holder's Split (stale top-up) -> retry; receiver at its floor + a mark move -> opens 1037
 *   PX   PROP: exits at a MOVED mark (+3%) realise exactly mark (equity delta 0 after a fresh settle), cases 5 / 3 / 0
 *   DRF  A1/A6: a permissionless Drain between a holder's plan and its send changes her exit case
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
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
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
  // ---------------- self-attack helpers
  const MAXQ = (1n << 64n) - 1n;
  // v8d (council r11 #4): count posPnl on EVERY active leg, flat ones included. Core leaves a winner's gain pending on the
  // now-flat leg until the market's realized pool covers it (realizeWinnerPnl K:646-668; freeLegIfEmpty keeps a leg with
  // pnl != 0, K:450-458), so the old sum (non-flat legs only) dropped exactly qty × Δmark from a winner's equity (rows PX.1.case5b.fair / PX.2.case0b.fair).
  const eqOf = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return f.capital + f.totalLockedMm + f.legs.reduce((a, l) => a + l.posPnl, 0n); };
  const pflStr = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return `capital ${f.capital} locked ${f.totalLockedMm} totalIm ${f.totalIm}`; };
  const waitStale = async (MK: PublicKey) => {
    for (let i = 0; i < 240; i++) { const m = parseMarket(await acct(MK)); const s = BigInt(await conn.getSlot("confirmed"));
      if (s > m.lastOracleSlot + m.maxStaleness + 1n) return s - m.lastOracleSlot;
      await new Promise((r) => setTimeout(r, 500)); }
    return -1n; };

  // ---------------- round-2 helpers
  const ctxOf = (B: Book, t: Taker) => ({ ...B.accts, program: RP, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey, topUp: { vault: V, sourceToken: t.tok } });
  const wallet = async (t: Taker, amt = 50_000_000n) => { await mintTo(conn, funder, MINT, t.tok, funder, amt, [], { commitment: "confirmed" }); };
  const refreshIx = (B: Book, t: Taker) => refreshLeg(P, { dex: DEX, market: B.MK, portfolio: t.pfl });

  // ============ RXF (A6 fix): a plan built before another holder's Split; then the rebuilt exit. Retry or lock?
  await section("RXF", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n), mal = await mkTaker(2_000_000_000n), acc = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n);
    await wallet(al); await wallet(mal);
    const anyK = Keypair.generate(); const anyTok = await tokFor(anyK.publicKey, 10n);
    await expectLand("RXF.0a", [B.tr(al, true, 5n * U)], [al.kp], "victim alice buys 5 via the RC");
    await expectLand("RXF.0b", [B.tr(mal, true, 5n * U)], [mal.kp], "outsider mallory buys 5 via the RC");
    await expectLand("RXF.0c", [B.tr(acc, false, 5n * U + 1n)], [acc.kp], "accomplice sells 5000001 via the RC (LP short 4999999: alice and mallory both case 5)");
    const m0 = parseMarket(await acct(B.MK)); const floor = rc.bookReq(m0 as any, true, 4n, 0n); const e0 = await eqOf(B.RXL);
    await expectLand("RXF.1.rx-at-floor", await B.lpw(e0 - floor, 1), [lpAuth], `lpAuth withdraws RX_L to exactly the gate floor ${floor}`);
    // alice's client builds her exit now (top-up sized for the current RX_L)
    const aPlan = await rx.buildExit(conn, ctxOf(B, al));
    const aTop = aPlan.steps.find((x) => x.op === "split") as { topUp: bigint } | undefined;
    info("RXF.2a", `alice's plan [${aPlan.desc.join(" + ")}] case ${aPlan.ec}; top-up ${aTop?.topUp ?? 0n} atoms`);
    // mallory front-runs with her own client exit (her own top-up + Split + Trade)
    const mPlan = await rx.buildExit(conn, ctxOf(B, mal)); const mTop = mPlan.steps.find((x) => x.op === "split") as { topUp: bigint } | undefined;
    const mw0 = await tokBal(mal.tok);
    await expectLand("RXF.2b.outsider-exit-first", mPlan.ixs, [mal.kp], `mallory's client exit lands first [${mPlan.desc.join(" + ")}], top-up ${mTop?.topUp ?? 0n}`);
    info("RXF.2c", `mallory wallet delta ${(await tokBal(mal.tok)) - mw0}; RX_L ${legStr(await legIn(B.RXL, B.MK))} equity ${await eqOf(B.RXL)}`);
    const aw0 = await tokBal(al.tok); const ae0 = await eqOf(al.pfl);
    const st1 = await attempt(aPlan.ixs, [al.kp]);
    // v8b (council r10c #7, asserted): the RC sizes the top-up at execution, so a plan built before another holder's exit still lands
    // v8d (council r11 #4): info, not an asserted fix row. A stale plan lands on 450063d1 too: the post-Split rxCovers keeps
    // RX_ATOMS of headroom, so this row never discriminated the v8b on-chain top-up sizing. That fix's fail-first evidence is
    // TOPD.3 (RED on 450063d1) and the mutants Rc8NoTopUp / Rc8NoDebt (risk-v8-e2e.ts).
    info("RXF.3.stale-plan", `alice's pre-built plan after mallory's exit: ${st1.landed ? "LANDED" : "refused " + st1.code} (observed on both 450063d1 and 9caf1d01; not fix evidence)`);
    if (!st1.landed) await runExit("RXF.4.rebuilt-exit", B, al, "alice rebuilds and sends her client exit");
    const aw1 = await tokBal(al.tok);
    check("RXF.4b.cost", aw0 - aw1 <= 1_000n, `alice's out-of-pocket top-up ${aw0 - aw1} atoms (want <= 1000 atoms = 0.001 USDC); her equity delta ${(await eqOf(al.pfl)) - ae0}`);
    // receiver at its floor + a mark move: do RC opens stall (1037) until someone deposits?
    const lm = (await B.st()).lm; const rxEq = lm.rxL.eq, rxReq = lm.rxL.req;
    info("RXF.5a", `RX_L ${legStr(await legIn(B.RXL, B.MK))} eq ${rxEq} req ${rxReq} held ${lm.rxL.held} (lpAuth may take ${lm.rxL.wdMax})`);
    if (lm.rxL.wdMax > 0n) await expectLand("RXF.5b.rx-to-floor", await B.lpw(lm.rxL.wdMax, 1), [lpAuth], `lpAuth trims RX_L to its floor + held top-ups again (${lm.rxL.wdMax})`);
    const pushes = await pushDir(B.MK, (parseMarket(await acct(B.MK)).markPrice * 9_900n) / 10_000n);
    const lm2 = (await B.st()).lm; info("RXF.5c", `mark -1% (${pushes} pushes): RX_L eq ${lm2.rxL.eq} req ${lm2.rxL.req} ok ${lm2.rxL.ok}`);
    const op = await attempt([B.tr(bo, true, U)], [bo.kp]);
    info("RXF.6.open-after-move", `bo's RC open after RX_L fell below its floor by the move: ${op.landed ? "landed" : "refused " + op.code} (1037 = every RC open waits for any deposit)`);
    if (!op.landed) await expectLand("RXF.7.deposit-cures", [depositCollateral(P, V, { portfolio: B.RXL, depositor: anyK.publicKey, sourceToken: anyTok, amount: 10n }), B.tr(bo, true, U)], [anyK, bo.kp],
      "a third party deposits 10 atoms into RX_L, then bo's RC open");
    await conservation("RXF.conservation"); });

  // ============ PX (PROP): exits at a MOVED mark realise exactly mark (equity delta 0 after a pre-exit RefreshLeg)
  await section("PX", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n), cy = await mkTaker(2_000_000_000n);
    await wallet(al); await wallet(bo); await wallet(cy);
    await expectLand("PX.0a", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 via the RC");
    await expectLand("PX.0b", [B.tr(bo, true, 2n * U)], [bo.kp], "bo buys 2 via the RC (LP short 7)");
    await expectLand("PX.0c", [B.tr(sh, false, 2n * U + 1n)], [sh.kp], "sh sells 2000001 via the RC (LP short 4999999)");
    const pushes = await pushDir(B.MK, 103_000_000n); info("PX.0d", `mark +3% to ${parseMarket(await acct(B.MK)).markPrice} (${pushes} pushes); ${await B.lpStr()}`);
    const fairExit = async (id: string, t: Taker, ec: number, why: string) => {
      await send([refreshIx(B, t)], []).catch(() => undefined);
      const e0 = await eqOf(t.pfl); const w0 = await tokBal(t.tok); const mk0 = parseMarket(await acct(B.MK)).markPrice;
      const r = await runExit(id, B, t, why, { ec });
      const e1 = await eqOf(t.pfl); const w1 = await tokBal(t.tok); const mk1 = parseMarket(await acct(B.MK)).markPrice;
      check(`${id}b.fair`, !!r?.a.landed && e1 === e0 && mk0 === mk1, `equity after a fresh settle ${e0} -> ${e1} (delta ${e1 - e0}; want 0: exit at mark, seller pays no fee), wallet delta ${w1 - w0}, mark ${mk0} -> ${mk1}`);
    };
    await fairExit("PX.1.case5", al, 5, "alice exits at mark +3% (case 5: top-up? + Split + mode 1)");
    await fairExit("PX.2.case0", bo, 0, "bo exits at mark +3% (case 0: alice's case-5 exit left the LP long 1 atom, bo's side; v8d: the old want 3 was an oracle error)");
    await expectLand("PX.3a", [B.tr(cy, false, 3n * U)], [cy.kp], "cy sells 3 via the RC");
    await fairExit("PX.3.case3-short", sh, 3, "sh exits (short) against the LP long 3 (case 3, mode 1)");
    await conservation("PX.conservation"); });

  // ============ DRF (A1/A6): a permissionless Drain between a holder's plan and its send changes her case
  await section("DRF", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n), mal = await mkTaker(2_000_000_000n), acc = await mkTaker(2_000_000_000n);
    await wallet(al); await wallet(mal);
    await expectLand("DRF.0a", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 via the RC");
    await expectLand("DRF.0b", [B.tr(mal, true, 5n * U)], [mal.kp], "mallory buys 5 via the RC");
    await expectLand("DRF.0c", [B.tr(acc, false, 5n * U + 1n)], [acc.kp], "accomplice sells 5000001 (LP short 4999999)");
    await expectLand("DRF.1.mal-split", (await rx.buildSplit(conn, ctxOf(B, mal))).ixs, [mal.kp], "mallory Splits (RX_L long 3 atoms)");
    info("DRF.1b", await B.lpStr());
    const aPlan = await rx.buildExit(conn, ctxOf(B, al)); info("DRF.2a", `alice's plan [${aPlan.desc.join(" + ")}] case ${aPlan.ec}`);
    const d = await attempt([B.drainIx(true)], []); const dl = d.landed ? await rcLogs(d.sig) : null;
    info("DRF.2b.outsider-drain", `permissionless Drain RX_L: ${d.landed ? `landed=${dl?.drain?.landed} ec ${dl?.drain?.ec} qty ${dl?.drain?.qty}` : "refused " + d.code}; ${await B.lpStr()}`);
    const st = await attempt(aPlan.ixs, [al.kp]);
    // council r10c #7 (asserted): alice's plan is one reduce-only close-all (Core nets her case-5 leg whole); the RC sizes it on-chain
    // at execution, so the Drain between plan and send (LP short 4999999 -> 4999996: case 5 -> case 4) does not invalidate it
    // v8d (council r11 #4): info, not an asserted fix row: Trade recomputes the exit case on-chain on both 450063d1 and 9caf1d01.
    info("DRF.3.stale-plan", `alice's pre-built plan (case ${aPlan.ec}, ${aPlan.steps.length} step) after the Drain: ${st.landed ? "LANDED" : "refused " + st.code}; alice ${(await legIn(al.pfl, B.MK)) ? "NOT flat" : "flat"} (observed on both ELFs; not fix evidence)`);
    if (!st.landed) await runExit("DRF.4.rebuilt-exit", B, al, "alice rebuilds and sends her client exit");
    await runExit("DRF.5.mal-exit", B, mal, "mallory's remaining leg exits");
    await conservation("DRF.conservation"); });

  await conservation("Z.conservation-end");
  const bad = rows.filter((r) => r.ok === false);
  console.log(`\nSA2 RCV8 E2E: ${rows.filter((r) => r.ok === true).length} ok / ${bad.length} failed`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows }, null, 1));
  process.exit(bad.length ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(2); });
