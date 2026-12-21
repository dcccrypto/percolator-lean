/**
 * v8 e2e (lane lean-risk-v8): RiskController v8 (one LP + two receivers RX_L / RX_S, exact close-all by exit case, Split, Drain)
 * on Toly's Core a653dcf (local surfpool simnet, his deploy runbook; e2e/v8/e2e-risk-v8.sh). Every section has its own market,
 * RC cfg, LP and receivers and runs in its own try/catch, so one section cannot cascade into another.
 *   BASE  opens, refusals of retired flags, an unfunded receiver refuses opens (1037)
 *   EC0 / EC3A / EC3B / EC4 / EC5 / SPLIT / EC3E  one row per exit case of `exitCase` (DESIGN §3; ExitV8.solo_exit_v8)
 *   DRAIN the permissionless receiver drain (no-op cases, mode 1 case)
 *   LPW   LpWithdraw locks: LP (1029/1035), receiver (1037)
 *   R9    the council lean-risk-r9 veto scenario (seats/attacker-evidence ATKZ) on v8: λ 10x, default pad, alice + bo long 2,
 *         an outsider sells 300 through the RC, buys it back P2P from an accomplice + SyncRec, the LP withdraws to its lock, the
 *         mark falls 6%: both holders' one-tx client exits must land with no outside capital (on v7b 2db3685b: refused 107).
 *   R9X   the same at −9% (inside the 9.51% band of v8's pad 1000; a v8-era row) and the documented bounds: −12% at pad 1000 and −6% at
 *         pad 500 are refused by Core (LP solvency, DESIGN §1: no design with finite LP capital avoids it).
 * Env: SOLANA_RPC_URL, V2_MANIFEST, RISK_ID, RISK_SO, EXPECT_RISK_SHA, CORE_SHA, CORE_LEN, CORE_LABEL, HOME, OUT_JSON, RC_SECTIONS.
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

  // ============ BASE: opens, retired flags, receivers' gate on opens
  await section("BASE", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n);
    const s = await expectLand("BASE1.alice-long-2", [B.tr(al, true, 2n * U)], [al.kp], "alice buys 2 through the RC (LP short 2, record 2)");
    const r = await B.rec(al); check("BASE1b.record", !!r && r.isLong && r.mag === 2n * U, `record ${r ? `${r.isLong ? "long" : "short"} ${r.mag}` : "none"} (want long 2000000)`);
    if (s) info("BASE1c.cu", `${(await rcLogs(s)).cu} CU; ${await B.lpStr()}`);
    await expectFail("BASE2.flag-own-only-retired", [B.tr(al, true, U, { flags: 4 })], [al.kp], RERR.badParams, "flags bit 2 (v7 own-side book) is refused");
    await expectFail("BASE2b.flag-lift-retired", [B.tr(al, true, U, { flags: 2 })], [al.kp], RERR.badParams, "flags bit 1 (v5 LIFT) is refused");
    await expectFail("BASE2c.ro-not-reducing", [B.tr(al, true, U, { reduceOnly: true })], [al.kp], RERR.badParams, "a reduce-only order that does not reduce is refused");
    const B2 = await mkBook({ rxCap: 0n }); const bo = await mkTaker(2_000_000_000n);
    await expectFail("BASE3.unfunded-receiver-refuses-open", [B2.tr(bo, true, 2n * U)], [bo.kp], RERR.rxIm, "an open with the receivers unfunded (each needs IM(leg + 4) + fee, minMm floor)");
    await conservation("BASE.conservation"); });

  // ============ exit cases (DESIGN §3, Lean `exitCase`): one row per case, each in its own book
  await section("EC3A", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n);
    await expectLand("EC3A.0", [B.tr(al, true, 2n * U)], [al.kp], "alice buys 2 (LP short 2)");
    await runExit("EC3A.1.exit-mode1-c-eq-q", B, al, "alice exits: c = q = 2, Core mode 1 of q (case 3a)", { ec: 3 });
    info("EC3A.2", await B.lpStr()); });
  await section("EC3B", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n);
    await expectLand("EC3B.0", [B.tr(al, true, 2n * U)], [al.kp], "alice buys 2");
    await expectLand("EC3B.0b", [B.tr(bo, true, 3n * U)], [bo.kp], "bo buys 3 (LP short 5)");
    await runExit("EC3B.1.exit-mode1-c-ge-q2", B, al, "alice exits: q = 2, c = 5 >= q + 2, Core mode 1 (case 3b)", { ec: 3 });
    await runExit("EC3B.2.bo-exit", B, bo, "bo exits: q = 3, c = 3 (case 3a)", { ec: 3 }); });
  await section("EC0", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n);
    await expectLand("EC0.0", [B.tr(al, true, 2n * U)], [al.kp], "alice buys 2 (LP short 2)");
    await expectLand("EC0.0b", [B.tr(sh, false, 10n * U)], [sh.kp], "sh sells 10 (LP long 8)");
    await runExit("EC0.1.exit-handoff-same-side-lp", B, al, "alice exits with the LP long (same side): her whole cap handed into the LP (case 2)", { ec: 0 });
    info("EC0.2", await B.lpStr());
    await runExit("EC0.3.sh-exit", B, sh, "sh exits: LP long 10 vs his short 10 (case 3a)", { ec: 3 }); });
  await section("EC4", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n);
    await expectLand("EC4.0", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 (LP short 5)");
    await expectLand("EC4.0b", [B.tr(sh, false, 2n * U)], [sh.kp], "sh sells 2 (LP short 3)");
    const r = await runExit("EC4.1.exit-mode4-c-plus-q2", B, al, "alice exits: q = 5, c = 3 <= q - 2: Core mode 4 of c + q2 (case 3c)", { ec: 4 });
    if (r?.a.landed) { const lg = await rcLogs(r.a.sig); check("EC4.2.qty", lg.route?.qty === 5n * U, `RC sent ${lg.route?.qty} (want c + q2 = 5000000)`); }
    info("EC4.3", await B.lpStr()); });
  await section("EC5", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n);
    await expectLand("EC5.0", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 (LP short 5)");
    await expectLand("EC5.0b", [B.tr(sh, false, 1n)], [sh.kp], "sh sells 1 atom (LP short 5000000 − 1)");
    // |q − c| = 1 atom on a side with oi = raw: Core's own netting closes the leg, so the plain close-all lands (exact simulation)
    await runExit("EC5.1.exit-plain-when-core-nets", B, al, "alice exits: q = 5000000, c = 4999999 (case 5; Core nets it whole, no Split needed)", { ec: 5 }); });
  await section("SPLIT", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n);
    await expectLand("SPLIT.0", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 (LP short 5)");
    await expectLand("SPLIT.0b", [B.tr(sh, false, 1n)], [sh.kp], "sh sells 1 atom (LP short 5000000 − 1)");
    const s = await expectLand("SPLIT.1.split-3d", [B.splitIx(al)], [al.kp], "alice Splits (case 3d, |q − c| = 1 atom): j = q − c + 2 = 3 atoms into RX_L at mark");
    if (s) { const lg = await rcLogs(s); const l = await legIn(al.pfl, B.MK), x = await legIn(B.RXL, B.MK), r = await B.rec(al);
      check("SPLIT.2.state", lg.split?.j === 3n && l?.rawBasis === 5n * U - 3n && x?.sideName === "long" && x.rawBasis === 3n && r?.mag === 5n * U - 3n,
        `split j ${lg.split?.j}; alice ${legStr(l)} record ${r?.mag}; RX_L ${legStr(x)} (want j 3, alice 4999997, RX_L long 3, record 4999997)`); }
    await expectFail("SPLIT.3.split-outside-case5", [B.splitIx(al)], [al.kp], RERR.splitFirst, "a second Split (now q = 4999997, c = 4999999: case 3b) is refused");
    await runExit("SPLIT.4.exit-after-split", B, al, "alice exits the rest: q' = c − 2 (case 3b, mode 1)", { ec: 3 });
    // DRAIN: RX_L long 3 atoms vs LP short 2 atoms: |q − c| = 1 -> a no-op event; after bo buys 3 (LP short 3000002): mode 1 of 3 lands
    { const a = await attempt([B.drainIx(true)], []); const lg = a.landed ? await rcLogs(a.sig) : null;
      check("DRAIN.1.noop-case5", a.landed && lg?.drain?.landed === false && lg?.drain?.ec === 5, `Drain RX_L (long 3) vs LP short 2: ${a.landed ? `event landed=${lg?.drain?.landed} ec ${lg?.drain?.ec}` : "REFUSED " + a.code} (want a no-op, case 5)`); }
    await expectLand("DRAIN.2.bo-long-3", [B.tr(bo, true, 3n * U)], [bo.kp], "bo buys 3 (LP short 3000002 atoms)");
    { const a = await attempt([B.drainIx(true)], []); const lg = a.landed ? await rcLogs(a.sig) : null; const x = await legIn(B.RXL, B.MK);
      check("DRAIN.3.mode1", a.landed && lg?.drain?.landed === true && lg?.drain?.ec === 3 && !x, `Drain RX_L (long 3 atoms) vs LP short 3000002: ${a.landed ? `event landed=${lg?.drain?.landed} ec ${lg?.drain?.ec} qty ${lg?.drain?.qty}` : "REFUSED " + a.code}; RX_L ${legStr(x)} (want mode 1, RX_L flat)`); }
    { const a = await attempt([B.drainIx(false)], []); const lg = a.landed ? await rcLogs(a.sig) : null;
      check("DRAIN.4.empty-noop", a.landed && lg?.drain?.landed === false, `Drain RX_S (flat): ${a.landed ? `event landed=${lg?.drain?.landed}` : "REFUSED " + a.code} (want a no-op)`); }
    const steps = await kp.keeperTick(conn, { ...B.accts, program: RP, payer: funder.publicKey });
    check("DRAIN.5.keeper", steps.length >= 1 && steps[0].what === "crank" && steps[0].lands, `keeper tick: ${steps.map((x) => `${x.what} ${x.lands ? "lands" : "refused"}`).join(", ")}`);
    await runExit("SPLIT.5.bo-exit", B, bo, "bo exits: q = 3000000 vs LP short 2999999 (case 5, Core nets it whole)", { ec: 5 });
    await conservation("SPLIT.conservation"); });
  await section("EC3E", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n);
    await expectLand("EC3E.0", [B.tr(al, true, 3n)], [al.kp], "alice buys 3 atoms (LP short 3)");
    await expectLand("EC3E.0b", [B.tr(sh, false, 1n)], [sh.kp], "sh sells 1 atom (LP short 2)");
    const s = await expectLand("EC3E.1.split-whole", [B.splitIx(al)], [al.kp], "alice Splits (case 3e, c < 4): her whole cap q = 3 atoms into RX_L");
    const l = await legIn(al.pfl, B.MK), x = await legIn(B.RXL, B.MK), r = await B.rec(al);
    check("EC3E.2.flat", !!s && !l && (!r || r.mag === 0n) && x?.rawBasis === 3n, `alice ${legStr(l)} record ${r?.mag ?? "none"}; RX_L ${legStr(x)} (want flat, RX_L long 3 atoms)`);
    await conservation("EC3E.conservation"); });

  // ============ RXG (self-attack A6): an outsider's Split must not spend the receiver headroom the gate left for the next exit
  await section("RXG", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n), mal = await mkTaker(2_000_000_000n), acc = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n);
    for (const t of [al, mal]) await mintTo(conn, funder, MINT, t.tok, funder, 1_000n, [], { commitment: "confirmed" }); // top-up money (1,000 atoms)
    await expectLand("RXG.0a", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 via the RC (record 5)");
    await expectLand("RXG.0b", [B.tr(mal, true, 5n * U)], [mal.kp], "mallory buys 5 via the RC (LP short 10)");
    await expectLand("RXG.0c", [B.tr(acc, false, 5n * U + 1n)], [acc.kp], "accomplice sells 5000001 via the RC (LP short 4999999: alice and mallory both |q − c| = 1)");
    const m0 = parseMarket(await acct(B.MK)); const floor = rc.bookReq(m0 as any, true, rc.RX_ATOMS, 0n);
    const e0 = rc.freshEq(m0 as any, parsePortfolio(await acct(B.RXL)), B.MK);
    await expectLand("RXG.1.rx-at-floor", await B.lpw(e0 - floor, 1), [lpAuth], `lpAuth withdraws RX_L to exactly the receiver gate floor ${floor} (IM(0 + 4) + fee, minMm)`);
    await expectFail("RXG.2.outsider-split-refused", [B.splitIx(mal)], [mal.kp], RERR.rxIm, "mallory's bare Split (case 5) would leave RX_L short of one more exit");
    await expectFail("RXG.3.victim-bare-split-refused", [B.splitIx(al)], [al.kp], RERR.rxIm, "alice's bare Split (no top-up) is refused the same way");
    const ctx = (t: Taker) => ({ ...B.accts, program: RP, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey, topUp: { vault: V, sourceToken: t.tok } });
    const sp = await rx.buildSplit(conn, ctx(al)); const top0 = sp.steps.find((x) => x.op === "split") as { op: "split"; topUp: bigint } | undefined;
    const top = top0 && top0.topUp > 0n ? { amount: top0.topUp } : undefined;
    const ab0 = await tokBal(al.tok), rq0 = await B.rec(al);
    await expectLand("RXG.4.victim-split-topup", sp.ixs, [al.kp], `alice's client Split step [${sp.desc.join(" + ")}]`);
    const spent = ab0 - (await tokBal(al.tok)), rq1 = await B.rec(al);
    check("RXG.5.solo-exit-cost", !!top && spent === top.amount && spent > 0n && spent <= 10n && rq1?.mag === (rq0?.mag ?? 0n) - sp.j,
      `alice paid ${spent} atoms (${Number(spent) / 1e6} USDC) into RX_L from her own token account for j ${sp.j} (client top-up ${top?.amount ?? "none"}; want 1..10 atoms); record ${rq0?.mag} -> ${rq1?.mag}`);
    await runExit("RXG.6.victim-exit-rest", B, al, "alice's client exit of the rest after her Split");
    await expectLand("RXG.7.opens-not-blocked", [B.tr(bo, true, U)], [bo.kp], "an RC open after alice's exit (RX_L still covers one more exit)");
    await runExit("RXG.8.mal-exit", B, mal, "mallory's client exit");
    await conservation("RXG.conservation"); });

  // ============ LPW: withdrawal locks
  await section("LPW", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n);
    await expectLand("LPW.0", [B.tr(al, true, 2n * U)], [al.kp], "alice buys 2 (LP short 2)");
    const capL = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): with alice's record open the LP guard answers first (1036); was 1029 (W <= N). The W <= N / lpCovers checks still run once the guard is released (rc-optb-e2e.ts OBW)
    await expectFail("LPW.1.lp-past-lock-refused", await B.lpw(capL - 100_000_000n), [lpAuth], RERR.recordsOpen, "the LP withdraws all but 100 USDC with W = 2 (records open: refused 1036; was 1029: W <= N needs C >= 200)");
    await expectFail("LPW.2.lp-some", await B.lpw(1_000_000_000n), [lpAuth], RERR.recordsOpen, "the LP withdraws 1,000 USDC (the v8c lock would hold; records open: refused 1036, was: lands)");
    await expectFail("LPW.3.rx-all-refused", await B.lpw(5_000_000n, 1), [lpAuth], RERR.rxIm, "RX_L withdraws all 5 USDC (gate needs IM(4) + fee, minMm floor 1 USDC)");
    await expectLand("LPW.4.rx-some", await B.lpw(3_000_000n, 2), [lpAuth], "RX_S withdraws 3 of 5 USDC (gate holds)");
    await expectFail("LPW.5.rxs-all-refused", await B.lpw(2_000_000n, 2), [lpAuth], RERR.rxIm, "RX_S withdraws its last 2 USDC (flat: gate needs IM(4) + fee, minMm floor 1 USDC)");
    await conservation("LPW.conservation"); });

  // ============ LOCK: the LP lock (1035) binds below N at λ 10x (opens and LpWithdraw), and a Split of an uncovered part (1032)
  await section("LOCK", async () => { const B = await mkBook({ lpCap: 1_000_000_000n, d: { lambdaBps: 100_000n } });
    const big = await mkTaker(20_000_000_000n), al = await mkTaker(10_000_000_000n);
    let x = await B.st(); info("LOCK0", `N ${fx(x.N)} (λ 10x, C 1000), pad ${x.c.padBps}`);
    // v8b stress lock (σ 20%): IM 5% at $120 + fee 0.1% at $120 + the $20 move = $26.12 per unit of W (lev_cap: LP <= 3.83x)
    await expectFail("LOCK1.open-past-lock-below-N", [B.tr(big, true, 80n * U)], [big.kp], RERR.lpLock, "a taker buys 80 (W 80 <= N 100, but the stress lock needs 80·$26.12 = $2,089.6 > C)");
    await expectLand("LOCK2.open-30", [B.tr(al, true, 30n * U)], [al.kp], "alice buys 30 (stress lock $783.6 <= C 1000)");
    x = await B.st(); const want30 = 26_120_000n * 30n + 15n; // + the worst-case ADL dust margin ⌊(W − 1)/2e6⌋ + 1 = 15 atoms
    check("LOCK2b.model", x.lm.lp.W === 30n * U && x.lm.lp.reqS === want30 && x.lm.lp.reqL === want30, `W ${fx(x.lm.lp.W)} N ${fx(x.N)} stress lock ${x.lm.lp.reqS} (want ${want30}) eq ${fx(x.lm.lp.eq)}`);
    await expectFail("LOCK2c.open-past-stress-lock", [B.tr(big, true, 9n * U)], [big.kp], RERR.lpLock, "a taker buys 9 more (W 39: stress lock $1,018.7 > C 1000; the v8 15.1% pad lock was $589)");
    await expectFail("LOCK3.lpw-past-lock-inside-N", await B.lpw(300_000_000n), [lpAuth], RERR.recordsOpen, "the LP withdraws 300 (C 700: W 30 <= N 70, stress lock 783.6 > 700; v8h: records open: 1036, was 1029)");
    await expectFail("LOCK4.lpw-to-stress-lock", await B.lpw(200_000_000n), [lpAuth], RERR.recordsOpen, "the LP withdraws 200 (C 800 >= stress lock 783.6; v8h: records open: refused 1036, was: lands)");
    await conservation("LOCK.conservation"); });
  await section("SPLITUNC", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), mal = await mkTaker(2_000_000_000n);
    await expectLand("SPLITUNC.0", [B.tr(al, true, 2n)], [al.kp], "alice buys 2 atoms via the RC (record 2)");
    await expectLand("SPLITUNC.0b", [B.tr(bo, true, 5n * U - 3n)], [bo.kp], "bo buys 4999997 via the RC (LP short 4999999)");
    await expectLand("SPLITUNC.0c", [B.p2p(al, mal, 5n * U - 2n)], [al.kp, mal.kp], "alice buys 4999998 more P2P (leg 5000000, record 2)");
    await expectFail("SPLITUNC.1.split-past-record", [B.splitIx(al)], [al.kp], RERR.recMismatch, "alice Splits (q 5000000, c 4999999: j 3 > record 2): a receiver takes only covered legs");
    await runExit("SPLITUNC.2.exit", B, al, "alice exits the mixed leg anyway (Core nets it whole at oi = raw)", {}); });

  // ============ R9: council lean-risk-r9 veto scenario (ATKZ) on v8
  const r9 = async (tag: string, o: { drop: bigint; pad?: bigint; want: "land" | "refuse" }) => { const B = await mkBook({ lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n, ...(o.pad ? { padBps: o.pad } : {}) } });
    const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), sh = await mkTaker(40_000_000_000n), zed = await mkTaker(40_000_000_000n);
    await expectLand(`${tag}0.alice-long-2`, [B.tr(al, true, 2n * U)], [al.kp], "alice buys 2 through the RC (LP short 2, record 2)");
    await expectLand(`${tag}0b.bo-long-2`, [B.tr(bo, true, 2n * U)], [bo.kp], "bo buys 2 through the RC (LP short 4)");
    let q = 0n; for (const t of [300n, 200n, 100n, 50n]) { const a = await attempt([B.tr(sh, false, t * U)], [sh.kp]); info(`${tag}1.try`, `outsider sh sells ${t} via RC: ${a.landed ? "landed" : "refused " + a.code}`); if (a.landed) { q = t * U; break; } }
    check(`${tag}1.outsider-short-open`, q > 0n, `outsider sh opened short ${fx(q)} via RC; ${await B.lpStr()}`);
    await expectLand(`${tag}2.sh-closes-p2p`, [B.p2p(sh, zed, q, TRADE_MODE.NETTED)], [sh.kp, zed.kp], `sh buys back ${fx(q)} P2P from his accomplice zed (Core Op 11, no RC)`);
    await expectLand(`${tag}2b.sync-sh`, [B.sync(sh)], [], "SyncRec(sh): record -> 0 (permissionless)");
    let x = await B.st(); info(`${tag}2c.state`, `rcLong ${fx(x.c.rcLong)} rcShort ${fx(x.c.rcShort)}; W ${fx(x.lm.lp.W)}; ${await B.lpStr()}`);
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); the state "LP at its stress lock" that this row needs is made
    // by an off-protocol capital burn that keeps V == SPL == ΣC (CHEAT, lp-burn.ts; reachable on B by deposit sizing or LP losses)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const a = { landed: lo > 0n, code: "burn" } as any;
    x = await B.st();
    check(`${tag}3.lp-withdraws-to-lock`, a.landed && x.lm.lp.eq >= x.lm.lp.reqL && x.lm.lp.eq - x.lm.lp.reqL <= 1_000_000n, `LP withdraws ${fx(lo)} (to its lock): ${a.landed ? "landed" : "refused " + a.code}; LP settled ${fx(x.lm.lp.eq)}, stress lock ${fx(x.lm.lp.reqL)} / ${fx(x.lm.lp.reqS)} (no pad ${fx(x.lm.lp.req0L)}), W ${fx(x.lm.lp.W)} N ${fx(x.N)}, σ ${x.c.padBps}`);
    const pushes = await pushDir(B.MK, (100_000_000n * (10_000n - o.drop)) / 10_000n); await fresh(B.MK);
    x = await B.st(); info(`${tag}4.after-drop`, `mark ${x.mark} (−${Number(o.drop) / 100}%, ${pushes} updates); LP settled ${fx(x.lm.lp.eq)} vs no-pad req ${fx(x.lm.lp.req0L)}; ${await B.lpStr()}`);
    const tb0 = await tokBal(al.tok);
    const opt = o.want === "land" ? {} : { refusedWith: [107, 108] };
    const r = await runExit(`${tag}5.alice-exit`, B, al, `alice's one-tx client exit after −${Number(o.drop) / 100}% (LP at its lock, no outside capital)`, opt);
    info(`${tag}5b.alice-steps`, `${r ? r.r.desc.join(" + ") : "none"}; alice tokens ${tb0} -> ${await tokBal(al.tok)} (no deposit)`);
    await runExit(`${tag}6.bo-exit`, B, bo, "bo's one-tx client exit", opt);
    await conservation(`${tag}.conservation`); };
  // ============ DRLOCK: a Drain hand-off into the LP (LP on the receiver's side) is post-checked by the LP lock (1035): after the LP
  // withdrew to its lock and the mark fell 6%, the hand-off is refused even though W is unchanged (the receiver counts in W already)
  await section("DRLOCK", async () => { const B = await mkBook({ lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n } });
    const al = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n), big = await mkTaker(40_000_000_000n);
    await expectLand("DRLOCK.0", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 (LP short 5)");
    await expectLand("DRLOCK.0b", [B.tr(sh, false, 1n)], [sh.kp], "sh sells 1 atom (LP short 5000000 − 1)");
    await expectLand("DRLOCK.1.split", [B.splitIx(al)], [al.kp], "alice Splits: 3 atoms into RX_L (RX_L long 3)");
    await expectLand("DRLOCK.2.lp-long", [B.tr(big, false, 300n * U)], [big.kp], "big sells 300 through the RC (LP long ~295: same side as RX_L)");
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); "LP at its lock" is made by a capital burn (CHEAT, lp-burn.ts)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const w = { landed: lo > 0n, code: "burn" } as any;
    let x = await B.st(); info("DRLOCK.3.lp-to-lock", `LP withdraws ${fx(lo)} (to its lock): ${w.landed ? "landed" : "refused " + w.code}; LP settled ${fx(x.lm.lp.eq)}, lock ${fx(x.lm.lp.reqL)} / ${fx(x.lm.lp.reqS)}; ${await B.lpStr()}`);
    const pushes = await pushDir(B.MK, 94_000_000n); await fresh(B.MK); x = await B.st();
    info("DRLOCK.4.after-drop", `mark ${x.mark} (−6%, ${pushes} updates); LP settled ${fx(x.lm.lp.eq)} vs lock ${fx(x.lm.lp.reqL)}; ${await B.lpStr()}`);
    const rx0 = await legIn(B.RXL, B.MK);
    await expectFail("DRLOCK.5.drain-past-lock-refused", [B.drainIx(true)], [], RERR.lpLock, `Drain RX_L (${legStr(rx0)}) into the LP (long, same side: a hand-off) with the LP past its lock`);
    await conservation("DRLOCK.conservation"); });
  await section("R9", () => r9("R9.", { drop: 600n, want: "land" }));
  await section("R9X", async () => {
    await r9("R9X9.", { drop: 900n, want: "land" });
    await r9("R9X12.", { drop: 1200n, want: "land" }); });
  // v8b (PROD-016): the long-side refusal edge (LP long, holders long, mark falls) at σ 20%: d* ≈ 22.55% (bo) for this book
  await section("R9L", async () => {
    await r9("R9L22.", { drop: 2200n, want: "land" });
    await r9("R9L23.", { drop: 2300n, want: "refuse" }); });

  // ============ R9S (council r10c #6): the binding short-side refusal edge (LP short, holders short, mark RISES) on the shipped ELF.
  // W = 300 (records 4 + LP short 296), L* = 304; the LP withdraws to its stress lock $7,916; after +r its settled equity is
  // 7,916 − 29,600·r and alice's / bo's hand-off needs IM(298 / 300 at 100(1+r)) + fee: lands through +20% (σ) and +20.5%,
  // refused 107 from ≈ +20.63%.
  const r9s = async (tag: string, o: { rise: bigint; want: "land" | "refuse" }) => { const B = await mkBook({ lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n } });
    const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), lg = await mkTaker(40_000_000_000n), zed = await mkTaker(40_000_000_000n);
    await expectLand(`${tag}0.alice-short-2`, [B.tr(al, false, 2n * U)], [al.kp], "alice sells 2 through the RC (LP long 2, record 2)");
    await expectLand(`${tag}0b.bo-short-2`, [B.tr(bo, false, 2n * U)], [bo.kp], "bo sells 2 through the RC (LP long 4)");
    let q = 0n; for (const t of [300n, 200n, 100n, 50n]) { const a = await attempt([B.tr(lg, true, t * U)], [lg.kp]); info(`${tag}1.try`, `outsider lg buys ${t} via RC: ${a.landed ? "landed" : "refused " + a.code}`); if (a.landed) { q = t * U; break; } }
    check(`${tag}1.outsider-long-open`, q === 300n * U, `outsider lg opened long ${fx(q)} via RC (want 300); ${await B.lpStr()}`);
    await expectLand(`${tag}2.lg-closes-p2p`, [B.p2p(zed, lg, q, TRADE_MODE.NETTED)], [lg.kp, zed.kp], `lg sells ${fx(q)} P2P to his accomplice zed (Core Op 11, no RC)`);
    await expectLand(`${tag}2b.sync-lg`, [B.sync(lg)], [], "SyncRec(lg): record -> 0 (permissionless)");
    let x = await B.st(); info(`${tag}2c.state`, `rcLong ${fx(x.c.rcLong)} rcShort ${fx(x.c.rcShort)}; W ${fx(x.lm.lp.W)}; ${await B.lpStr()}`);
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); the state "LP at its stress lock" that this row needs is made
    // by an off-protocol capital burn that keeps V == SPL == ΣC (CHEAT, lp-burn.ts; reachable on B by deposit sizing or LP losses)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const a = { landed: lo > 0n, code: "burn" } as any;
    x = await B.st();
    check(`${tag}3.lp-withdraws-to-lock`, a.landed && x.lm.lp.eq >= x.lm.lp.reqS && x.lm.lp.eq - x.lm.lp.reqS <= 1_000_000n, `LP withdraws ${fx(lo)} (to its lock): ${a.landed ? "landed" : "refused " + a.code}; LP settled ${fx(x.lm.lp.eq)}, stress lock ${fx(x.lm.lp.reqS)} (no pad ${fx(x.lm.lp.req0S)}), W ${fx(x.lm.lp.W)} N ${fx(x.N)}, σ ${x.c.padBps}`);
    const pushes = await pushDir(B.MK, (100_000_000n * (10_000n + o.rise)) / 10_000n); await fresh(B.MK);
    x = await B.st(); info(`${tag}4.after-rise`, `mark ${x.mark} (+${Number(o.rise) / 100}%, ${pushes} updates); LP settled ${fx(x.lm.lp.eq)} vs no-pad req ${fx(x.lm.lp.req0S)}; ${await B.lpStr()}`);
    const tb0 = await tokBal(al.tok), tc0 = await tokBal(bo.tok);
    const opt = o.want === "land" ? {} : { refusedWith: [107, 108] };
    const r = await runExit(`${tag}5.alice-exit`, B, al, `alice's one-tx client exit after +${Number(o.rise) / 100}% (LP at its lock, no outside capital)`, opt);
    await runExit(`${tag}6.bo-exit`, B, bo, "bo's one-tx client exit", opt);
    check(`${tag}7.no-deposit`, (await tokBal(al.tok)) === tb0 && (await tokBal(bo.tok)) === tc0, `${r ? r.r.desc.join(" + ") : "none"}; alice / bo token balances unchanged (no deposit by any holder)`);
    await conservation(`${tag}.conservation`); };
  await section("R9S", async () => {
    await r9s("R9S20.", { rise: 2000n, want: "land" });
    await r9s("R9S205.", { rise: 2050n, want: "land" });
    await r9s("R9S21.", { rise: 2100n, want: "refuse" }); });

  // ============ OSC (self-attack r3, ROOTCAUSE.md): a two-way path inside the band. The outsider leaves the LP a naked short 95,
  // mallory sells 200 (LP long 105, short records 205: W 105, L* 305), the LP withdraws to its lock; the mark falls `swing`,
  // mallory's covered exit flips the LP to short 95, the mark rises to +`swing` of the lock mark. Alice (short 5) must still exit
  // with no deposit: v8b-1 (loss on W) refused her 107 at ±8%; the v8b lock takes the loss on L* (docs/risk-spec-2.11.md, "Why L*").
  const osc = async (tag: string, swing: bigint) => { const B = await mkBook({ lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n } });
    const al = await mkTaker(2_000_000_000n), lg = await mkTaker(40_000_000_000n), zed = await mkTaker(40_000_000_000n), mal = await mkTaker(40_000_000_000n);
    await expectLand(`${tag}0.alice-short-5`, [B.tr(al, false, 5n * U)], [al.kp], "alice sells 5 through the RC (LP long 5, record 5)");
    await expectLand(`${tag}1.lg-long-100`, [B.tr(lg, true, 100n * U)], [lg.kp], "outsider lg buys 100 through the RC (LP short 95)");
    await expectLand(`${tag}1b.lg-out-p2p`, [B.p2p(zed, lg, 100n * U, TRADE_MODE.NETTED)], [lg.kp, zed.kp], "lg sells 100 P2P to accomplice zed (Core, no RC)");
    await expectLand(`${tag}1c.sync-lg`, [B.sync(lg)], [], "SyncRec(lg): record -> 0; the LP keeps a naked short 95");
    await expectLand(`${tag}2.mal-short-200`, [B.tr(mal, false, 200n * U)], [mal.kp], "mallory sells 200 through the RC (LP long 105, records short 205)");
    let x = await B.st();
    check(`${tag}2b.state`, x.lm.lp.W === 105n * U && x.lm.lp.L === 305n * U, `rcShort ${fx(x.c.rcShort)}; wL ${fx(x.lm.lp.wL)} wS ${fx(x.lm.lp.wS)} W ${fx(x.lm.lp.W)} L* ${fx(x.lm.lp.L)} (want 105 / 305)`);
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); the state "LP at its stress lock" that this row needs is made
    // by an off-protocol capital burn that keeps V == SPL == ΣC (CHEAT, lp-burn.ts; reachable on B by deposit sizing or LP losses)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const a = { landed: lo > 0n, code: "burn" } as any;
    x = await B.st(); const p0 = x.mark;
    check(`${tag}3.lp-withdraws-to-lock`, a.landed && x.lm.lp.eq >= x.lm.lp.reqL && x.lm.lp.eq - x.lm.lp.reqL <= 1_000_000n, `LP withdraws ${fx(lo)}: ${a.landed ? "landed" : "refused " + a.code}; LP settled ${fx(x.lm.lp.eq)}, stress lock ${fx(x.lm.lp.reqL)}, σ ${x.c.padBps}`);
    // v8h: the burn above is a CHEAT state at the MODEL's lock, so the chain's own gate is probed here instead of the old bisected withdrawal: with the LP 0.1 USDC above the L* lock
    // (W 105, L* 305), one more unit of LP exposure must be refused 1035 (lpCovers). A lock computed on W (Rc8LossW) has far more room and lands it.
    { const pr = await attempt([B.tr(lg, false, 1n * U)], [lg.kp]); check(`${tag}3b.chain-lock-refuses-an-open`, !pr.landed && pr.code === RERR.lpLock, `mallory-side open of 1 unit with the LP at its L* lock: ${pr.landed ? "LANDED" : "refused " + pr.code} (want ${RERR.lpLock})`); }
    const n1 = await pushDir(B.MK, (p0 * (10_000n - swing)) / 10_000n); await fresh(B.MK);
    x = await B.st(); info(`${tag}4.after-fall`, `mark ${x.mark} (−${Number(swing) / 100}%, ${n1} updates); LP settled ${fx(x.lm.lp.eq)}; ${await B.lpStr()}`);
    await runExit(`${tag}5.mallory-takes-profit`, B, mal, `mallory's covered exit of her short 200 at −${Number(swing) / 100}% (LP long 105 -> short 95)`);
    const n2 = await pushDir(B.MK, (p0 * (10_000n + swing)) / 10_000n); await fresh(B.MK);
    x = await B.st(); info(`${tag}6.after-rise`, `mark ${x.mark} (+${Number(swing) / 100}% of the lock mark, ${n2} updates); LP settled ${fx(x.lm.lp.eq)}; ${await B.lpStr()}`);
    const tb0 = await tokBal(al.tok);
    await runExit(`${tag}7.alice-exit`, B, al, `alice's one-tx client exit at +${Number(swing) / 100}% after the −${Number(swing) / 100}% leg (mark never left ±${Number(swing) / 100}%)`);
    check(`${tag}7b.no-deposit`, (await tokBal(al.tok)) === tb0, "alice's token balance unchanged (no deposit by anyone)");
    await conservation(`${tag}.conservation`); };
  await section("OSC", async () => { await osc("OSC8.", 800n); await osc("OSC20.", 2000n); });

  // ============ TOPD (council r10c #3 / #4): a receiver in settle DEBT (minMm 1 atom market, mark −20%) and a case-5 exit. The RC
  // tops the receiver up inside the Split from the holder's tokens (debt included), books it in rxHeld, and lpAuth cannot take it.
  await section("TOPD", async () => { const B = await mkBook({ mkt: { minMm: 1n } });
    const al = await mkTaker(2_000_000_000n), mal = await mkTaker(2_000_000_000n), acc = await mkTaker(2_000_000_000n);
    for (const t of [al, mal]) await mintTo(conn, funder, MINT, t.tok, funder, 50_000_000n, [], { commitment: "confirmed" });
    await expectLand("TOPD.0a", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 via the RC");
    await expectLand("TOPD.0b", [B.tr(mal, true, 5n * U)], [mal.kp], "mallory buys 5 via the RC");
    await expectLand("TOPD.0c", [B.tr(acc, false, 5n * U + 1n)], [acc.kp], "acc sells 5000001 via the RC (LP short 4999999: alice and mallory case 5)");
    await expectLand("TOPD.1a.alice-split", [B.splitIx(al)], [al.kp], "alice Splits (bare): RX_L takes j atoms");
    let x = await B.st(); const w0 = x.lm.rxL.wdMax;
    await expectLand("TOPD.1b.rx-to-floor", await B.lpw(w0, 1), [lpAuth], `lpAuth withdraws RX_L to its gate floor (${w0} atoms; RX_L ${legStr(await legIn(B.RXL, B.MK))})`);
    const pushes = await pushDir(B.MK, 80_000_000n); await fresh(B.MK);
    const rx0 = rc.freshState(parseMarket(await acct(B.MK)) as any, parsePortfolio(await acct(B.RXL)), B.MK);
    check("TOPD.2.rx-in-debt", rx0.debt > 0n, `mark −20% (${pushes} pushes): RX_L settled equity ${rx0.eq}, settle debt ${rx0.debt} atoms (net loss beyond its equity)`);
    const mw0 = await tokBal(mal.tok); const mIm = rc.marginReq(5n * U, parseMarket(await acct(B.MK)).markPrice, 500n);
    const sp = await rx.buildSplit(conn, { ...B.accts, program: RP, holderPortfolio: mal.pfl, holderOwner: mal.kp.publicKey, topUp: { vault: V, sourceToken: mal.tok } });
    const st = sp.steps.find((s) => s.op === "split") as { op: "split"; j: bigint; topUp: bigint } | undefined;
    const sig = await expectLand("TOPD.3.case5-exit-debt", sp.ixs, [mal.kp], `mallory's client Split step [${sp.desc.join(" + ")}] into RX_L in debt`);
    const lg = sig ? await rcLogs(sig) : null; const spent = mw0 - (await tokBal(mal.tok)); const c1 = parseRiskCfg(await acct(B.CFG));
    check("TOPD.3b.topup-includes-debt", !!st && !!lg?.topUp && lg.topUp.amount === st.topUp && spent === st.topUp && st.topUp > rx0.debt && lg.topUp.side === 1 && c1.rxHeldL === st.topUp && lg.topUp.held === c1.rxHeldL,
      `client top-up ${st?.topUp} (debt ${rx0.debt} included) == RC event 168 ${lg?.topUp?.amount} == mallory's token delta ${spent}; cfg.rxHeldL ${c1.rxHeldL}`);
    check("TOPD.3c.prod016", spent <= mIm, `mallory's deposit ${spent} atoms <= her own position's IM ${mIm} (PROD-016)`);
    await runExit("TOPD.3d.mal-exit-rest", B, mal, "mallory's one-tx client exit of the rest after her Split");
    const d = await attempt([B.drainIx(true)], []); const dl = d.landed ? await rcLogs(d.sig) : null;
    info("TOPD.4.drain", `permissionless Drain RX_L: ${d.landed ? `landed=${dl?.drain?.landed} ec ${dl?.drain?.ec} qty ${dl?.drain?.qty}` : "refused " + d.code}; RX_L ${legStr(await legIn(B.RXL, B.MK))}`);
    x = await B.st(); const old = x.lm.rxL.eq > x.lm.rxL.req ? x.lm.rxL.eq - x.lm.rxL.req : 0n;
    check("TOPD.5a.held", x.c.rxHeldL > 0n && old > x.lm.rxL.wdMax, `RX_L eq ${x.lm.rxL.eq} gate ${x.lm.rxL.req} held ${x.c.rxHeldL}: v8 allowance ${old} vs v8b ${x.lm.rxL.wdMax}`);
    await expectFail("TOPD.5.lpauth-cannot-take-topup", await B.lpw(old, 1), [lpAuth], RERR.rxIm, `lpAuth withdraws ${old} atoms from RX_L (its equity above the gate, the holder top-up included)`);
    // v8d (council r11 #5): TOPD.6 always runs. A third party adds 100 atoms to RX_L, so lpAuth has something above gate + held;
    // it can take exactly that (TOPD.6), not one atom more (TOPD.6b), and the held top-up stays in RX_L (TOPD.6c).
    const anyK = Keypair.generate(); const anyTok = await tokFor(anyK.publicKey, 100n);
    await expectLand("TOPD.6a.third-party-deposit", [depositCollateral(P, V, { portfolio: B.RXL, depositor: anyK.publicKey, sourceToken: anyTok, amount: 100n })], [anyK], "a third party deposits 100 atoms into RX_L");
    x = await B.st(); const wd6 = x.lm.rxL.wdMax;
    check("TOPD.6pre.wdmax", wd6 > 0n && wd6 <= 100n, `RX_L eq ${x.lm.rxL.eq} gate ${x.lm.rxL.req} held ${x.c.rxHeldL}: lpAuth may take ${wd6} atoms (> 0, ≤ the 100 deposited)`);
    if (wd6 > 1n) await expectFail("TOPD.6b.lpauth-one-more", await B.lpw(wd6 + 1n, 1), [lpAuth], RERR.rxIm, `lpAuth withdraws ${wd6 + 1n} atoms (one above gate + held)`);
    await expectLand("TOPD.6.lpauth-rest", await B.lpw(wd6, 1), [lpAuth], `lpAuth withdraws ${wd6} atoms (all above gate + held)`);
    x = await B.st();
    check("TOPD.6c.held-stays", x.c.rxHeldL > 0n && x.lm.rxL.eq >= x.lm.rxL.req + x.c.rxHeldL && x.lm.rxL.wdMax === 0n, `after: RX_L eq ${x.lm.rxL.eq} >= gate ${x.lm.rxL.req} + held ${x.c.rxHeldL}; lpAuth may take ${x.lm.rxL.wdMax}`);
    await runExit("TOPD.7.alice-exit", B, al, "alice's one-tx client exit of her rest");
    await conservation("TOPD.conservation"); });

  await conservation("Z.conservation-end");
  const bad = rows.filter((r) => r.ok === false);
  console.log(`\nRISK V8 E2E: ${rows.filter((r) => r.ok === true).length} ok / ${bad.length} failed`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows }, null, 1));
  process.exit(bad.length ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(2); });
