/**
 * Self-attack e2e on RiskController v8 (pre-council gate, ~/leanmig/selfattack-rcv8/BRIEF.md). NEW file; helpers copied verbatim
 * from e2e/v8/risk-v8-e2e.ts (lines 17-189). Sections (each its own market / cfg / LP / receivers):
 *   RXG    A6/PROP: rxCovers guarantees ONE split per gated fill, not one per exit; an outsider's Split consumes it
 *   FAIR   PROP: a covered exit leaves the holder's equity unchanged at an unchanged mark (exit at fair value, not only "landed")
 *   MAXOI  A2 + A4: exits at maxOi (Core 114 on opens only); identity substitution (Split / Trade / SyncRec / InitReceiver)
 *   STALE  A3: stale oracle: case 5 vs case 3, and the client's wind-down route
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
    const exitOf = (t: Taker, qty?: bigint) => rx.buildExit(conn, { ...accts, program: RP, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey }, qty);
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
  const eqOf = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return f.capital + f.totalLockedMm + f.legs.reduce((a, l) => a + (l.sideName !== "flat" ? l.posPnl : 0n), 0n); };
  const pflStr = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return `capital ${f.capital} locked ${f.totalLockedMm} totalIm ${f.totalIm}`; };
  const waitStale = async (MK: PublicKey) => {
    for (let i = 0; i < 240; i++) { const m = parseMarket(await acct(MK)); const s = BigInt(await conn.getSlot("confirmed"));
      if (s > m.lastOracleSlot + m.maxStaleness + 1n) return s - m.lastOracleSlot;
      await new Promise((r) => setTimeout(r, 500)); }
    return -1n; };

  // ============ RXG (A6 / PROP): the receiver gate covers one split per gated fill; an outsider's Split consumes it
  await section("RXG", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n), mal = await mkTaker(2_000_000_000n), acc = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n); const anyK = Keypair.generate(); const anyTok = await tokFor(anyK.publicKey, 10n);
    await expectLand("RXG.0a", [B.tr(al, true, 5n * U)], [al.kp], "victim alice buys 5 via the RC (record 5)");
    await expectLand("RXG.0b", [B.tr(mal, true, 5n * U)], [mal.kp], "attacker mallory buys 5 via the RC (LP short 10)");
    await expectLand("RXG.0c", [B.tr(acc, false, 5n * U + 1n)], [acc.kp], "mallory's accomplice sells 5000001 via the RC (LP short 4999999: alice and mallory both |q - c| = 1)");
    info("RXG.0d", await B.lpStr());
    // the operator trims RX_L to the floor the RC's own receiver gate admits (LpWithdraw src 1 is post-checked by rxCovers only)
    const m0 = parseMarket(await acct(B.MK)); const floor = rc.bookReq(m0 as any, true, 4n, 0n); const e0 = await eqOf(B.RXL);
    info("RXG.1a", `RX_L equity ${e0}; rxCovers floor (IM(0+4) + fee, minMm) = ${floor}`);
    await expectFail("RXG.1b.rx-below-floor-refused", await B.lpw(e0 - floor + 1n, 1), [lpAuth], RERR.rxIm, "lpAuth withdraws RX_L to floor - 1");
    await expectLand("RXG.1c.rx-at-floor", await B.lpw(e0 - floor, 1), [lpAuth], `lpAuth withdraws RX_L to exactly the gate floor ${floor}`);
    const mEq0 = await eqOf(mal.pfl);
    const s1 = await expectLand("RXG.2.outsider-split", [B.splitIx(mal)], [mal.kp], "OUTSIDER mallory Splits her own covered leg (case 5): j atoms into RX_L at mark");
    if (s1) { const lg = await rcLogs(s1); const x = await legIn(B.RXL, B.MK);
      info("RXG.2b", `split j ${lg.split?.j} q ${lg.split?.q} c ${lg.split?.c}; RX_L ${legStr(x)}, equity ${await eqOf(B.RXL)} (${await pflStr(B.RXL)}); mallory equity delta ${(await eqOf(mal.pfl)) - mEq0}`); }
    await expectFail("RXG.3.victim-split-refused", [B.splitIx(al)], [al.kp], [108, 107], "victim alice (case 5, q 5000000 c 4999999) Splits next: RX_L has no fee/IM headroom left");
    await expectFail("RXG.4.opens-blocked", [B.tr(bo, true, U)], [bo.kp], RERR.rxIm, "any RC open after the outsider's Split (RX_L below IM(e+4)+fee)");
    const d = await attempt([B.drainIx(true)], []); const dl = d.landed ? await rcLogs(d.sig) : null;
    check("RXG.5.drain", d.landed && dl?.drain?.landed === true, `permissionless Drain RX_L: ${d.landed ? `landed=${dl?.drain?.landed} ec ${dl?.drain?.ec} qty ${dl?.drain?.qty}` : "REFUSED " + d.code}; RX_L ${legStr(await legIn(B.RXL, B.MK))} equity ${await eqOf(B.RXL)}`);
    await expectFail("RXG.6.opens-still-blocked-after-drain", [B.tr(bo, true, U)], [bo.kp], RERR.rxIm, "RC open after the Drain (Drain moves the leg, not the fee it paid)");
    await expectLand("RXG.7.deposit-cures", [depositCollateral(P, V, { portfolio: B.RXL, depositor: anyK.publicKey, sourceToken: anyTok, amount: 1n }), B.tr(bo, true, U)], [anyK, bo.kp],
      "a third party deposits 1 atom into RX_L, then bo's RC open");
    await runExit("RXG.8.alice-exit", B, al, "alice's client exit after all that");
    await runExit("RXG.9.mal-exit", B, mal, "mallory's client exit");
    await conservation("RXG.conservation"); });

  // ============ FAIR (PROP): a covered exit at an unchanged mark leaves the holder's equity unchanged (fair value, no fee)
  await section("FAIR", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n), a2 = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n);
    await expectLand("FAIR.0", [B.tr(al, true, 2n * U)], [al.kp], "alice buys 2 via the RC");
    const e0 = await eqOf(al.pfl); await runExit("FAIR.1.exit-case3", B, al, "alice exits (case 3, mode 1 at mark)", { ec: 3 }); const e1 = await eqOf(al.pfl);
    check("FAIR.1b.equity-unchanged", e1 === e0, `alice equity ${e0} -> ${e1} (delta ${e1 - e0}; want 0: mode 1 at mark, no fee)`);
    await expectLand("FAIR.2", [B.tr(a2, true, 2n * U)], [a2.kp], "a2 buys 2 via the RC (LP short 2)");
    await expectLand("FAIR.2b", [B.tr(sh, false, 10n * U)], [sh.kp], "sh sells 10 via the RC (LP long 8)");
    const lp0 = await eqOf(B.LP); const f0 = await eqOf(a2.pfl);
    await runExit("FAIR.3.exit-case0", B, a2, "a2 exits into the same-side LP (case 0 hand-off)", { ec: 0 });
    const f1 = await eqOf(a2.pfl); const lp1 = await eqOf(B.LP);
    check("FAIR.3b.equity-unchanged", f1 === f0, `a2 equity ${f0} -> ${f1} (delta ${f1 - f0}; want 0: seller of a hand-off pays no fee); LP delta ${lp1 - lp0} (buyer fee)`);
    await conservation("FAIR.conservation"); });

  // ============ MAXOI (A2) + ID (A4)
  await section("MAXOI", async () => { const B = await mkBook({ mkt: { maxOi: 6_000_000n } });
    const al = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n), m = await mkTaker(2_000_000_000n), z = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), mal = await mkTaker(2_000_000_000n);
    await expectLand("MAXOI.0", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 via the RC");
    await expectLand("MAXOI.0b", [B.tr(sh, false, 1n)], [sh.kp], "sh sells 1 atom via the RC (LP short 4999999)");
    await expectLand("MAXOI.0c", [B.p2p(m, z, U)], [m.kp, z.kp], "outsiders m/z open a 1.0 P2P pair: OI 6 = maxOi");
    const mk = parseMarket(await acct(B.MK)); info("MAXOI.0d", `oiL ${mk.oiLong} oiS ${mk.oiShort} maxOi 6000000; ${await B.lpStr()}`);
    await expectFail("MAXOI.1.open-114", [B.tr(bo, true, 1n)], [bo.kp], 114, "an RC open of 1 atom at maxOi");
    // A4 identity substitution
    await expectFail("ID.1.split-foreign-owner", [rc.split(RP, { ...B.accts, holderPortfolio: al.pfl, holderOwner: mal.kp.publicKey })], [mal.kp], [111, 1028, 1032], "mallory signs a Split of alice's portfolio (alice's record)");
    await expectFail("ID.2.trade-foreign-owner", [rc.trade(RP, { ...B.accts, takerPortfolio: al.pfl, takerOwner: mal.kp.publicKey, takerBuys: false, qty: MAXQ, reduceOnly: true })], [mal.kp], [111, 1028, 1032],
      "mallory signs a reduce-only close-all of alice's portfolio");
    await expectFail("ID.3.syncrec-foreign-pfl", [rc.syncRec(RP, { cfg: B.CFG, takerPortfolio: mal.pfl, market: B.MK, takerRec: rc.deriveTakerRec(RP, B.CFG, al.pfl)[0] })], [], RERR.recMismatch,
      "SyncRec of alice's record against mallory's (flat) portfolio");
    { const x = await newAcct(P, PORTFOLIO_SIZE);
      await expectFail("ID.4.reinit-receiver", [x.ix, rc.initRx(RP, { cfg: B.CFG, percolator: P, dex: DEX, rx: x.kp.publicKey, rcPda: B.PDA, long: true })], [x.kp], 1033, "an outsider re-inits RX_L with a fresh portfolio"); }
    await expectFail("ID.5.trade-rec-of-other", [rc.trade(RP, { ...B.accts, takerPortfolio: mal.pfl, takerOwner: mal.kp.publicKey, takerBuys: true, qty: 1n, takerRec: rc.deriveTakerRec(RP, B.CFG, al.pfl)[0] })], [mal.kp], [1032, 1022],
      "mallory trades with alice's record");
    const e0 = await eqOf(al.pfl);
    await runExit("MAXOI.2.alice-exit-at-maxoi", B, al, "alice's client exit at maxOi (case 5: |q - c| = 1)", { ec: 5 });
    info("MAXOI.2b", `alice equity delta ${(await eqOf(al.pfl)) - e0}; ${await B.lpStr()}`);
    await runExit("MAXOI.3.sh-exit-at-maxoi", B, sh, "sh's client exit at maxOi (LP short, same side: case 0 hand-off)", { ec: 0 });
    await conservation("MAXOI.conservation"); });

  // ============ STALE (A3): oracle older than maxStaleness
  await section("STALE", async () => { const B = await mkBook({ mkt: { maxStaleness: 40n } });
    const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), sh = await mkTaker(2_000_000_000n);
    await fresh(B.MK);
    await expectLand("STALE.0", [B.tr(al, true, 5n * U)], [al.kp], "alice 5 long via the RC");
    await expectLand("STALE.0a", [B.tr(bo, true, U)], [bo.kp], "bo 1 long via the RC");
    await expectLand("STALE.0b0", [B.tr(sh, false, U + 1n)], [sh.kp], "sh 1000001 short via the RC (LP short 4999999)");
    info("STALE.0b", await B.lpStr());
    const age = await waitStale(B.MK); info("STALE.0c", `oracle age ${age} slots (> maxStaleness 40)`);
    await expectFail("STALE.1.split-stale", [B.splitIx(al)], [al.kp], 106, "alice's Split (case 5, a hand-off) on a stale oracle");
    await expectFail("STALE.2.case5-plain-stale", [B.tr(al, false, MAXQ, { reduceOnly: true })], [al.kp], [106, 1038], "alice's plain close-all (case 5: mode 1 + a 1-atom hand-off) on a stale oracle");
    const be0 = await eqOf(bo.pfl);
    await expectLand("STALE.3.case3-stale", [B.tr(bo, false, MAXQ, { reduceOnly: true })], [bo.kp], "bo's close-all (case 3, mode 1) on a stale oracle");
    info("STALE.3b", `bo ${legStr(await legIn(bo.pfl, B.MK))}, equity delta ${(await eqOf(bo.pfl)) - be0}`);
    const e0 = await eqOf(al.pfl);
    await runExit("STALE.4.alice-client-exit", B, al, "alice's client exit on a stale oracle (StartWindDown + ClearDeadLeg own leg + SyncRec)");
    const mk = parseMarket(await acct(B.MK));
    info("STALE.4b", `market status ${mk.statusName} after alice's exit; alice equity delta ${(await eqOf(al.pfl)) - e0}; ${await B.lpStr()}`);
    await conservation("STALE.conservation"); });

  await conservation("Z.conservation-end");
  const bad = rows.filter((r) => r.ok === false);
  console.log(`\nSA RCV8 E2E: ${rows.filter((r) => r.ok === true).length} ok / ${bad.length} failed`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows }, null, 1));
  process.exit(bad.length ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(2); });
