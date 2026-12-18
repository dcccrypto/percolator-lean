/**
 * v8 ADL e2e (lane lean-risk-v8; self-attack round 2 PROP-1): the exit routes that only arise on an ADL'd side, on Toly's Core a653dcf
 * (local surfpool simnet; e2e/v8/e2e-risk-v8.sh). ADL is made the way Core makes it: a thin P2P position is liquidated by Core
 * Liquidate mode 0, which takes its effective size off BOTH sides' oi but its raw only off its own side (PROOFS.md:317), so the
 * opposite side ends with oi < raw. Same harness as risk-v8-e2e.ts (helpers copied verbatim); separate file so the hash-bound
 * logs of the main suites stay valid.
 *   ADL5  long side ADL'd, holder at |q − c| = 1 where Core cannot net the close-all (client plan Split): RX_L at its gate
 *         floor, the holder's one-tx client exit = top-up + Split + Trade; then the receiver's ADL'd leg drained / cleared
 *   ADL1  short side ADL'd so the LP's 1-atom short is Core dust (cap 0): the holder's client exit = Core ClearDeadLeg of the
 *         LP's leg (F1) + RC Trade (exit case 1)
 * Env: as risk-v8-e2e.ts.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, trade as coreTrade, marketParamsProblem, updateOracle, liquidate, clearDeadLeg, depositBuffer } from "../../../work/percolator-cli-local/src/lean/instructions.js";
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
  console.log(`risk v8 ADL e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} risk ${RP.toBase58()}`);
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

  // ---------------- ADL helpers
  const liqTok = await tokFor(funder.publicKey);
  const sideStr = async (MK: PublicKey) => { const m = parseMarket(await acct(MK)); return `oi L ${m.oiLong} / raw L ${m.rawBasisLong}, oi S ${m.oiShort} / raw S ${m.rawBasisShort}, mark ${m.markPrice}`; };
  // Core Liquidate mode 0 of a thin P2P leg past bankruptcy (mode 0 needs shortfall > 0, TradeAndLiqOps.lean:255); Liquidate settles the leg itself (a RefreshLeg of a bankrupt leg is refused 107)
  const liq = async (id: string, B: Book, t: Taker, why: string) =>
    expectLand(id, [liquidate(P, V, { market: B.MK, portfolio: t.pfl, liquidatorToken: liqTok, mode: 0, reqQty: 0n })], [], why);
  // a bankruptcy is ACTIVE proportional ADL only while the market's bad-debt buffer covers it (else WINDDOWN; TradeAndLiqOps.lean:327-340)
  const buf = (B: Book) => depositBuffer(P, V, { market: B.MK, depositor: lpFunder.publicKey, sourceToken: lpFunderTok, amount: 100_000_000n });
  const planOf = async (B: Book, t: Taker) => { const m = parseMarket(await acct(B.MK)); const h = await legIn(t.pfl, B.MK); return rp.closeAllPlan(rp.simFrom(m, h!, await legIn(B.LP, B.MK))); };

  // ============ ADL5: Split needed on an ADL'd side, receiver at its floor -> top-up + Split + Trade
  await section("ADL5", async () => { const B = await mkBook();
    // sizes from lanes/lean-risk-v8/scratch/adl_search.py (client closeAllPlan model): after the ADL, mode 1 of c = q − 1 would leave
    // alice a Core-dust remainder (103), so the close-all is not netted and the client must Split
    const H = 3_656_009n, X = 1_405_055n;
    const al = await mkTaker(2_000_000_000n), l1 = await mkTaker(2_000_000_000n), s1 = await mkTaker(8_000_000n), sh = await mkTaker(2_000_000_000n);
    await mintTo(conn, funder, MINT, al.tok, funder, 1_000n, [], { commitment: "confirmed" });
    await expectLand("ADL5.0a", [B.tr(al, true, H)], [al.kp], `alice buys ${H} atoms via the RC (LP short ${H})`);
    await expectLand("ADL5.0b", [B.p2p(l1, s1, X)], [l1.kp, s1.kp], `P2P: l1 long ${X} vs s1 short ${X} atoms (s1 thin: 8 USDC)`);
    await expectLand("ADL5.0c", [buf(B)], [lpFunder], "100 USDC into the market's bad-debt buffer");
    const pushes = await pushDir(B.MK, 108_000_000n); await fresh(B.MK);
    await liq("ADL5.1.liquidate-s1", B, s1, `mark +8% (bankrupt: loss > 8 USDC; ${pushes} updates): Core Liquidate mode 0 of s1's short`);
    const m1 = parseMarket(await acct(B.MK));
    check("ADL5.2.long-side-adl", m1.oiLong < m1.rawBasisLong, `after the liquidation: ${await sideStr(B.MK)} (want oi L < raw L)`);
    let p = await planOf(B, al); info("ADL5.2b.plan", `alice q ${p.q} vs LP c ${p.c}: exit case ${p.ec}`);
    // make the LP's short c = q ± 1 with an RC short of sh (the LP buys), until the client plan needs the Split
    for (const d of [-1n, 1n]) { if (p.ec === 5 && p.qty === null) break;
      const k = p.c - (p.q + d); if (k <= 0n) continue;
      await expectLand(`ADL5.3${d > 0n ? "a" : "b"}`, [B.tr(sh, false, k)], [sh.kp], `sh sells ${k} atoms via the RC (LP short -> q ${d > 0n ? "+" : "−"} 1)`);
      p = await planOf(B, al); info(`ADL5.3${d > 0n ? "a" : "b"}.plan`, `alice q ${p.q} vs LP c ${p.c}: exit case ${p.ec}, Core nets the close-all: ${p.qty !== null}`); }
    check("ADL5.4.split-needed", p.ec === 5 && p.qty === null, `client plan: exit case ${p.ec}, j ${p.j}, plain close-all ${p.qty === null ? "not netted by Core (Split needed)" : "netted"}`);
    const mR = parseMarket(await acct(B.MK)); const floor = rc.bookReq(mR as any, true, rc.RX_ATOMS, 0n); const e0 = rc.freshEq(mR as any, parsePortfolio(await acct(B.RXL)), B.MK);
    await expectLand("ADL5.5.rx-at-floor", await B.lpw(e0 - floor, 1), [lpAuth], `lpAuth withdraws RX_L to its gate floor ${floor}`);
    const ab0 = await tokBal(al.tok); const eq0 = rc.freshEq(mR as any, parsePortfolio(await acct(al.pfl)), B.MK);
    const r = await runExit("ADL5.6.exit-topup-split-trade", B, al, "alice's one-tx client exit on the ADL'd side (RX_L at its floor)", { ec: 5 });
    const steps = r?.r.steps.map((s) => s.op).join("+") ?? "none"; const spent = ab0 - (await tokBal(al.tok));
    const sp = r?.r.steps.find((s) => s.op === "split") as { op: "split"; topUp: bigint } | undefined; const lg = r?.a.landed ? await rcLogs(r.a.sig) : null;
    check("ADL5.7.route", steps === "split+trade" && !!sp && sp.topUp > 0n && spent === sp.topUp && lg?.topUp?.amount === sp.topUp && spent <= 10n,
      `client steps ${steps}; the RC deposited ${spent} atoms (${Number(spent) / 1e6} USDC) of alice's into RX_L inside the Split (event 168 ${lg?.topUp?.amount}; want split+trade, 1..10 atoms)`);
    const mA = parseMarket(await acct(B.MK)); const eq1 = rc.freshEq(mA as any, parsePortfolio(await acct(al.pfl)), B.MK);
    info("ADL5.7b.alice-equity", `alice settled equity ${eq0} -> ${eq1} (delta ${eq1 - eq0}; capital-only view, pending PnL not counted)`);
    const x = await legIn(B.RXL, B.MK); info("ADL5.8.rx", `RX_L ${legStr(x)}; ${await sideStr(B.MK)}`);
    if (x) { const a = await attempt([B.drainIx(true)], []); const lg = a.landed ? await rcLogs(a.sig) : null;
      info("ADL5.9.drain", `Drain RX_L: ${a.landed ? `event landed=${lg?.drain?.landed} ec ${lg?.drain?.ec} qty ${lg?.drain?.qty}` : "REFUSED " + a.code}; RX_L ${legStr(await legIn(B.RXL, B.MK))}`);
      const y = await legIn(B.RXL, B.MK);
      if (y) await expectLand("ADL5.10.rx-dust-cleared", [clearDeadLeg(P, { dex: DEX, market: B.MK, portfolio: B.RXL, otherMarkets: [] })], [], `Core ClearDeadLeg of RX_L's leftover (${legStr(y)}), permissionless`);
      check("ADL5.11.rx-flat", !(await legIn(B.RXL, B.MK)), `RX_L ${legStr(await legIn(B.RXL, B.MK))} after Drain / ClearDeadLeg (want flat)`); }
    await conservation("ADL5.conservation"); });

  // ============ ADL1: the LP's opposite leg is Core dust (cap 0) after ADL -> ClearDeadLeg(LP) + RC Trade (exit case 1)
  await section("ADL1", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n), l1 = await mkTaker(5_500_000n), s1 = await mkTaker(2_000_000_000n), l2 = await mkTaker(2_000_000_000n), s2 = await mkTaker(2_000_000_000n);
    await expectLand("ADL1.0a", [B.tr(al, true, 1n)], [al.kp], "alice buys 1 atom via the RC (LP short 1 atom)");
    await expectLand("ADL1.0b", [B.p2p(l1, s1, U), B.p2p(l2, s2, 9n * U)], [l1.kp, s1.kp, l2.kp, s2.kp], "P2P: l1 long 1 (thin: 5.5 USDC) vs s1 short 1; l2 long 9 vs s2 short 9");
    await expectLand("ADL1.0c", [buf(B)], [lpFunder], "100 USDC into the market's bad-debt buffer");
    const pushes = await pushDir(B.MK, 92_000_000n); await fresh(B.MK);
    await liq("ADL1.1.liquidate-l1", B, l1, `mark −8% (bankrupt; ${pushes} updates): Core Liquidate mode 0 of l1's long`);
    const m1 = parseMarket(await acct(B.MK)); const lp = await legIn(B.LP, B.MK);
    const cLp = lp ? rc.closeCap(lp.rawBasis, m1.oiShort, m1.rawBasisShort) : -1n;
    check("ADL1.2.lp-dust", m1.oiShort < m1.rawBasisShort && !!lp && cLp === 0n, `after the liquidation: ${await sideStr(B.MK)}; LP ${legStr(lp)} close cap ${cLp} (want short side ADL'd, LP cap 0)`);
    const r = await runExit("ADL1.3.exit-case1", B, al, "alice's one-tx client exit: Core ClearDeadLeg of the LP's dust leg (F1) + RC Trade", { ec: 1 });
    const steps = r?.r.steps.map((s) => s.op).join("+") ?? "none";
    check("ADL1.4.route", steps === "clearLp+trade", `client steps ${steps} (want clearLp+trade)`);
    await conservation("ADL1.conservation"); });

  await conservation("Z.conservation-end");
  const bad = rows.filter((r) => r.ok === false);
  console.log(`\nRISK V8 ADL E2E: ${rows.filter((r) => r.ok === true).length} ok / ${bad.length} failed`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows }, null, 1));
  process.exit(bad.length ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(2); });
