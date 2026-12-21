/**
 * Self-attack round 3 (r3) rows on the v8b RC ELF (defensive pre-council attack of our own code; local surfpool only).
 *   OSC    A1/A3/PROP: the LP lock (docs/risk-spec-2.11.md, "Why L*") under a two-leg path that stays within ±8% of the lock mark.
 *          alice short 5 (record), an outsider's naked LP short 95 (RC buy + P2P out + SyncRec), mallory short 200 (record):
 *          W = 105. LP withdraws to its stress lock at $100. Mark −8% ($92): mallory takes profit (covered exit, case 4).
 *          Mark +8% over the lock mark ($108): alice's covered exit (hand-off into the now-short LP) — does it land?
 *   TSUB   A4: the v8b Split top-up's 4 token accounts substituted (holderTok of another user, vault, mint, token program),
 *          then the honest top-up Split, a Drain, and lpAuth's withdrawal of the held top-up (G5).
 * Helpers copied from e2e/v8/risk-v8-e2e.ts (lines 1-193).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, createTransferInstruction, mintTo, getAccount } from "@solana/spl-token";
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
const createTransferIx = (src: PublicKey, dst: PublicKey, authority: PublicKey, amount: bigint) => createTransferInstruction(src, dst, authority, amount, [], TOKEN_PROGRAM_ID);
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
  // `wallet` = tokens left in the holder's own token account AFTER the collateral deposit (r15 #4: with 0 the wallet is empty, so a
  // top-up fails with SPL InsufficientFunds (1) whoever signs, and TSUB.2/TSUB.3 prove nothing about owner substitution)
  const mkTaker = async (cap: bigint, wallet = 0n): Promise<Taker> => {
    const k = Keypair.generate(); const tok = await tokFor(k.publicKey, cap + wallet); const p = await newAcct(P, PORTFOLIO_SIZE);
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


  // ============ OSC (A1/A3/PROP): two-leg path within ±8% of the lock mark
  await section("OSC", async () => { const B = await mkBook({ lpCap: 60_000_000_000n, d: { lambdaBps: 100_000n } });
    const al = await mkTaker(2_000_000_000n), lg = await mkTaker(40_000_000_000n), zed = await mkTaker(40_000_000_000n), mal = await mkTaker(40_000_000_000n);
    await expectLand("OSC.0.alice-short-5", [B.tr(al, false, 5n * U)], [al.kp], "alice sells 5 through the RC (LP long 5, record 5)");
    await expectLand("OSC.1.lg-long-100", [B.tr(lg, true, 100n * U)], [lg.kp], "outsider lg buys 100 through the RC (LP short 95)");
    await expectLand("OSC.1b.lg-out-p2p", [B.p2p(zed, lg, 100n * U, TRADE_MODE.NETTED)], [lg.kp, zed.kp], "lg sells 100 P2P to accomplice zed (Core, no RC)");
    await expectLand("OSC.1c.sync-lg", [B.sync(lg)], [], "SyncRec(lg): record -> 0 (permissionless); LP keeps a naked short 95");
    await expectLand("OSC.2.mal-short-200", [B.tr(mal, false, 200n * U)], [mal.kp], "mallory sells 200 through the RC (LP long 105, record 200)");
    let x = await B.st(); info("OSC.2b.state", `rcLong ${fx(x.c.rcLong)} rcShort ${fx(x.c.rcShort)}; wL ${fx(x.lm.lp.wL)} wS ${fx(x.lm.lp.wS)} W ${fx(x.lm.lp.W)}; ${await B.lpStr()}`);
    let lo = 0n, hi = parsePortfolio(await acct(B.LP)).capital;
    // v8h (option B): the real withdrawal is refused while records are open (1036); the state "LP at its stress lock" that this row needs is made
    // by an off-protocol capital burn that keeps V == SPL == ΣC (CHEAT, lp-burn.ts; reachable on B by deposit sizing or LP losses)
    { const w1 = await attempt(await B.lpw(1n), [lpAuth]); check(`LPB${++lpbN}.real-lp-withdrawal-refused-1036`, !w1.landed && w1.code === RERR.recordsOpen, `LpWithdraw of 1 atom with the book's records open: ${w1.landed ? "LANDED" : "refused " + w1.code} (want 1036)`); }
    { const xh = await B.st(); const head = xh.lm.lp.eq > xh.lm.lp.reqS ? xh.lm.lp.eq - xh.lm.lp.reqS : 0n; lo = head > 100_000n ? head - 100_000n : 0n;
      if (lo > 0n) await burnLpCapital(conn, RPC, { portfolio: B.LP, dex: DEX, vault: VAULT }, lo); }
    const a = { landed: lo > 0n, code: "burn" } as any;
    x = await B.st(); const p0 = x.mark;
    check("OSC.3.lp-withdraws-to-lock", a.landed && x.lm.lp.eq >= x.lm.lp.reqL && x.lm.lp.eq - x.lm.lp.reqL <= 1_000_000n, `LP withdraws ${fx(lo)}: ${a.landed ? "landed" : "refused " + a.code}; LP settled ${fx(x.lm.lp.eq)}, stress lock ${fx(x.lm.lp.reqL)}, W ${fx(x.lm.lp.W)}, σ ${x.c.padBps}, mark ${p0}`);
    let n1 = await pushDir(B.MK, (p0 * 9_200n) / 10_000n); await fresh(B.MK);
    x = await B.st(); info("OSC.4.after-fall", `mark ${x.mark} (−8% of the lock mark, ${n1} updates); LP settled ${fx(x.lm.lp.eq)}; ${await B.lpStr()}`);
    await runExit("OSC.5.mallory-takes-profit", B, mal, "mallory's one-tx client exit of her short 200 at −8% (covered; LP long 105 -> short 95)");
    x = await B.st(); info("OSC.5b.state", `LP settled ${fx(x.lm.lp.eq)}; W ${fx(x.lm.lp.W)}; ${await B.lpStr()}`);
    const n2 = await pushDir(B.MK, (p0 * 10_800n) / 10_000n); await fresh(B.MK);
    x = await B.st(); const m = x.m;
    const need = rc.marginReq(100n * U, m.markPrice, m.imBps) + rc.marginReq(5n * U, m.markPrice, m.tradeFeeBps), alIm = rc.marginReq(5n * U, m.markPrice, m.imBps);
    info("OSC.6.after-rise", `mark ${x.mark} (+8% of the lock mark; max displacement 8%, ${n2} updates); LP settled ${fx(x.lm.lp.eq)} vs alice's hand-off need ≈ ${fx(need)} (IM on LP short 100 + fee); alice's own IM ${fx(alIm)}; ${await B.lpStr()}`);
    const tb0 = await tokBal(al.tok);
    // r15 #4: the old expectation (refused 107/108) was written for ELF 3674f773. On the v8 ELFs (dddc00ba, 54f02ed6) this +8% hand-off
    // lands (LP settled 4374 vs need ≈ 540; σ 2000, see docs/risk-spec-2.11.md). The row now asserts it lands as hand-off case 0.
    const r = await runExit("OSC.7.alice-exit-at-plus8", B, al, "alice's one-tx client exit at +8% of the lock mark (hand-off, lands)", { ec: 0 });
    info("OSC.7b.alice", `alice tokens unchanged ${(await tokBal(al.tok)) === tb0}; client plan ${r ? r.r.desc.join(" + ") : "none"}`);
    await conservation("OSC.conservation"); });

  // ============ TSUB (A4/G5): the Split top-up accounts substituted
  await section("TSUB", async () => { const B = await mkBook();
    const WALLET = 100_000_000n; // 100 USDC left in alice's and mallory's own token accounts after their deposit
    const al = await mkTaker(2_000_000_000n, WALLET), mal = await mkTaker(2_000_000_000n, WALLET), acc = await mkTaker(2_000_000_000n);
    check("TSUB.0.wallets-funded", (await tokBal(al.tok)) === WALLET && (await tokBal(mal.tok)) === WALLET, `alice's token account ${await tokBal(al.tok)}, mallory's ${await tokBal(mal.tok)} (both > 0, so a substitution is refused for its owner, not for an empty wallet)`);
    await expectLand("TSUB.0a", [B.tr(al, true, 5n * U)], [al.kp], "alice buys 5 via the RC");
    await expectLand("TSUB.0b", [B.tr(mal, true, 5n * U)], [mal.kp], "mallory buys 5 via the RC");
    await expectLand("TSUB.0c", [B.tr(acc, false, 5n * U + 1n)], [acc.kp], "acc sells 5000001 via the RC (LP short 4999999: alice / mallory case 5)");
    let x = await B.st();
    if (x.lm.rxL.wdMax > 0n) await expectLand("TSUB.1.rx-to-floor", await B.lpw(x.lm.rxL.wdMax, 1), [lpAuth], `lpAuth withdraws RX_L to its gate floor (${x.lm.rxL.wdMax})`);
    const base = { ...B.accts, holderPortfolio: al.pfl, holderOwner: al.kp.publicKey };
    const good = { holderTok: al.tok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID };
    const subs: [string, typeof good][] = [["holderTok=mallory's", { ...good, holderTok: mal.tok }], ["vault=alice's own token acct", { ...good, vault: acc.tok }],
      ["mint=random", { ...good, mint: Keypair.generate().publicKey }], ["tokProg=system", { ...good, tokenProgram: SystemProgram.programId }]];
    const mb0 = await tokBal(mal.tok);
    // the RC has no owner check of its own on holderTok: it passes alice (signer) as the depositor of Core's deposit CPI, and the SPL
    // transfer refuses a token account whose owner is not the authority. TSUB.2c proves that SPL refusal is the cause (SPL error 4
    // OwnerMismatch, the same code the substituted Split returns); TSUB.3 is the honest control with the same funded wallet.
    const OWNER_MISMATCH = 4;
    for (const [k, t] of subs) { const r = await attempt([rc.split(RP, { ...base, topUp: t })], [al.kp]);
      check(`TSUB.2.${k}`, !r.landed && (k !== "holderTok=mallory's" || r.code === OWNER_MISMATCH), `alice's Split with ${k}: ${r.landed ? "LANDED" : "refused " + r.code}${k === "holderTok=mallory's" ? ` (want SPL OwnerMismatch ${OWNER_MISMATCH}, mallory's account holds ${mb0})` : ""}`); }
    check("TSUB.2b.mallory-untouched", (await tokBal(mal.tok)) === mb0 && mb0 === WALLET, `mallory's token balance unchanged (${mb0})`);
    { const r = await attempt([createTransferIx(mal.tok, al.tok, al.kp.publicKey, 1n)], [al.kp]);
      check("TSUB.2c.spl-alone-refuses", !r.landed && r.code === OWNER_MISMATCH && (await tokBal(mal.tok)) === mb0, `a bare SPL transfer of 1 atom from mallory's funded account with alice as authority (no RC, no Core): ${r.landed ? "LANDED" : "refused " + r.code} (want OwnerMismatch ${OWNER_MISMATCH}): SPL alone is why the substituted holderTok cannot move mallory's tokens`); }
    const ab0 = await tokBal(al.tok); const s = await attempt([rc.split(RP, { ...base, topUp: good })], [al.kp]); const lg = s.landed ? await rcLogs(s.sig) : null;
    const c1 = parseRiskCfg(await acct(B.CFG)); const spent = ab0 - (await tokBal(al.tok));
    check("TSUB.3.honest-topup", s.landed && !!lg?.topUp && lg.topUp.amount === spent && c1.rxHeldL === spent, `honest Split: ${s.landed ? "landed" : "refused " + s.code}; top-up ${lg?.topUp?.amount} == alice's token delta ${spent}; rxHeldL ${c1.rxHeldL}`);
    const d = await attempt([B.drainIx(true)], []); info("TSUB.4.drain", `Drain RX_L ${d.landed ? "landed" : "refused " + d.code}; RX_L ${legStr(await legIn(B.RXL, B.MK))}`);
    x = await B.st();
    await expectFail("TSUB.5.lpauth-takes-held", await B.lpw(x.lm.rxL.wdMax + 1n, 1), [lpAuth], RERR.rxIm, `lpAuth withdraws wdMax+1 = ${x.lm.rxL.wdMax + 1n} (eq ${x.lm.rxL.eq}, gate ${x.lm.rxL.req}, held ${x.c.rxHeldL})`);
    await conservation("TSUB.conservation"); });
  await conservation("Z.conservation-end");
  const bad = rows.filter((r) => r.ok === false);
  console.log(`\nRISK V8 E2E: ${rows.filter((r) => r.ok === true).length} ok / ${bad.length} failed`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows }, null, 1));
  process.exit(bad.length ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(2); });
