/**
 * L2 e2e (RiskController v2, council lean-risk-r2 findings): the rows check that the RC's own gates do not refuse covered exits, the LP grows only through RC opens,
 * no outsider can freeze LP withdrawals, and the r2 low-mark / overflow rows. Local surfpool simnet, Toly's UNMODIFIED Core
 * d8dee78, our RC ELF (pinned hash). EVERY scenario ("book") has its own market, RC cfg and LP portfolio and runs in its own
 * try/catch, so a row that behaves differently on a reviewed ELF cannot cascade into another book (council r2 #5).
 * Rows K/V/N/M port the r2 attacker (seats/attacker-evidence, K1-K8) and the Fable veto check (V/N/M) to GREEN expectations.
 * RC_LEGACY=1 = v1 Trade layout for RED runs on the reviewed v1 ELFs (record rows are skipped there).
 * RC_PRE3=1 = a pre-v3 ELF (a70153fc, council r3): rows of NEW v3 features only (reduce-only flag) are skipped; every
 * council-r3 finding row (AD/LQ/AP/TL/UC/SO) runs on it unchanged, each in its own book (v3 rows: lane lean-risk-fix3).
 * Env: SOLANA_RPC_URL, V2_MANIFEST, RISK_ID, RISK_SO, EXPECT_RISK_SHA, HOME (funder = test-USDC mint authority), OUT_JSON.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, trade as coreTrade, marketParamsProblem, updateOracle, startWindDown, liquidate, depositBuffer, withdrawCollateral, clearDeadLeg } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import * as rc from "../client/risk.js";
import { RERR, RC_CFG_SIZE, deriveRcPda, parseRiskCfg, Dials } from "../client/risk.js";
import * as rp from "../client/risk-plan.js";
import * as rx from "../client/risk-exit.js";
import * as kp from "../client/risk-keeper.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const LEGACY = !!process.env.RC_LEGACY;
const PRE3 = LEGACY || !!process.env.RC_PRE3;
/** RC_V6=1: the reviewed v6 ELF (454f6902): v6 layouts (one LP, cfg 464 B). Rows of v7 behaviour then show the v6 result (RED). */
const V6 = LEGACY || PRE3 || !!process.env.RC_V6;
/** RC_NOCURE=1: the exit client never adds the v7b Rebalance cure (rows that show the bare Core refusal set it per call). */
const NOCURE = !!process.env.RC_NOCURE;
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean | null; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const info = (id: string, detail: string) => { rows.push({ id, ok: null, detail }); console.log(`info ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
// v4 (council lean-risk-r4): an exit plan can be two Core fills in one RC instruction, so every tx asks for 1.4M CU
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
// the RC's v4 plan event [158, kind, q1, last order, taker raw burn] and fill event [152, qty, px, utilFee, buys] from a tx's logs
async function rcLogs(sig: string) {
  const tx = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
  const l64 = (tx?.meta?.logMessages ?? []).map((x) => /^Program log: (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+)$/.exec(x)).filter((m): m is RegExpExecArray => !!m).map((m) => m.slice(1, 6).map((v) => BigInt(v)));
  const plan = l64.filter((v) => v[0] === 158n).pop(); const fill = l64.filter((v) => v[0] === 152n).pop();
  const plans = l64.filter((v) => v[0] === 158n).map((v) => ({ kind: Number(v[1]), q1: v[2], q2: v[3], burn: v[4] }));
  const fills = l64.filter((v) => v[0] === 152n && (v[4] === 0n || v[4] === 1n)).map((v) => ({ qty: v[1], px: v[2], uf: v[3], buys: v[4] === 1n }));
  const res = l64.filter((v) => v[0] === 160n).map((v) => ({ kind: Number(v[1]), qty: v[2], side: Number(v[3]), x: v[4] }));
  const rt = l64.filter((v) => v[0] === 161n).pop(); const nt = l64.filter((v) => v[0] === 162n).pop();
  const route = rt ? { opp: rt[1] === 1n, qty: rt[2], book: Number(rt[3]), burn: rt[4] } : null;
  const net = nt ? { landed: nt[1] === 1n, qty: nt[2], capL: nt[3], capS: nt[4] } : null;
  const rb = l64.filter((v) => v[0] === 164n).pop(); const rebal = rb ? { amount: rb[1], eqSrc: rb[2], eqDst: rb[3], srcLong: rb[4] === 1n } : null;
  return { route, net, rebal, res, plans, fills, plan: plan ? { kind: Number(plan[1]), q1: plan[2], q2: plan[3], burn: plan[4] } : null, fill: fill ? { qty: fill[1], px: fill[2], uf: fill[3], buys: fill[4] === 1n } : null,
    cu: tx?.meta?.computeUnitsConsumed ?? null };
}
const planStr = (p: Awaited<ReturnType<typeof rcLogs>>["plan"]) => (p ? (p.kind === 5 ? `LIFT ${p.q2} (dust-exempt ${p.q1}) at mark ${p.burn}` : `plan ${["single", "split", "needs-cure", "ClearDeadLeg-sweep", "none"][p.kind]} (q1 ${p.q1}), order sent ${p.q2}`) : "no plan event (pre-v4 ELF)");
// v5: simulate a tx (no landing) — used to find the exact LP withdrawal that brings N down to W
async function simOk(ixs: TransactionInstruction[], signers: Keypair[]) {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
  tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  tx.sign(funder, ...signers.filter((x) => !x.publicKey.equals(funder.publicKey)));
  const r = await conn.simulateTransaction(tx); return r.value.err === null;
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected error ${code}`); }
  catch (e: any) { const got = errCode(e); check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + errText(e).slice(0, 160)} (want ${code})`); }
}
async function expectLand(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  try { await send(ixs, signers); check(id, true, `${why}: landed`); return true; }
  catch (e: any) { check(id, false, `${why}: REFUSED ${errCode(e) ?? ""} ${errText(e).replace(/\s+/g, " ").slice(0, 200)}`); return false; }
}
// signers not named by any instruction are dropped (a route that needs no helper must not fail client-side on "unknown signer")
const attempt = async (ixs: TransactionInstruction[], signers: Keypair[]) => { const need = new Set(ixs.flatMap((ix) => ix.keys.filter((k) => k.isSigner).map((k) => k.pubkey.toBase58())));
  try { const sig = await send(ixs, signers.filter((k) => need.has(k.publicKey.toBase58()))); return { landed: true, code: null as number | null, sig }; }
  catch (e: any) { const code = errCode(e); if (code === null) console.log(`     (attempt: non-custom error: ${errText(e).slice(0, 200)})`); return { landed: false, code, sig: "" }; } };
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
async function waitSlots(n: bigint) { const s0 = await slotNow(); while ((await slotNow()) < s0 + n) await new Promise((r) => setTimeout(r, 300)); }
const U = 1_000_000n;
const fx = (q: bigint) => `${q < 0n ? "-" : ""}${(q < 0n ? -q : q) / U}.${((q < 0n ? -q : q) % U).toString().padStart(6, "0")}`;
type Taker = { kp: Keypair; pfl: PublicKey; tok: PublicKey };

async function main() {
  console.log(`risk exits e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} risk ${RP.toBase58()} legacy=${LEGACY}`);
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = LEAN_CODE.percolator; const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (d8dee78)`);
    const rp = await acct(RP); const rpd = await acct(new PublicKey(rp.subarray(4, 36))); const local = fs.readFileSync(process.env.RISK_SO!);
    const rsha = crypto.createHash("sha256").update(rpd.subarray(45, 45 + local.length)).digest("hex");
    const wantR = process.env.EXPECT_RISK_SHA ?? "";
    check("C0.risk-hash", wantR.length === 64 && rsha === wantR && rpd.subarray(45 + local.length).every((x) => x === 0),
      `on-chain RiskController sha256 ${rsha} ${rsha === wantR ? "==" : "!="} pinned ${wantR.slice(0, 16)}… (${local.length} B)`);
  }
  await conservation("C1.conservation-start");
  const [riskAuth, lpAuth, riskKey, eve, feeSink, oracle, lpFunder] = Array.from({ length: 7 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const lpFunderTok = await tokFor(lpFunder.publicKey, 1_000_000_000_000n), lpAuthTok = await tokFor(lpAuth.publicKey);
  // same market parameters as risk-e2e.ts: 20x Core ceiling (im 500 / mm 250), mark $100, 20 bps oracle clamp
  const params = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 25n, tradeFeeBps: 10n, maxMoveBps: 20n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: feeSink.publicKey };
  const mkMarket = async (o: Partial<typeof params> = {}) => { const pr = { ...params, ...o }; const pb = marketParamsProblem(pr as any); if (pb) throw new Error(`market params: ${pb}`);
    const m = await newAcct(P, MARKET_SIZE); await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params: pr })], [m.kp]); return m.kp.publicKey; };
  // same dials as risk-e2e.ts (λ = 1x, kink 50%, util max 200 bps, spread 20 bps, launch 2x)
  const dials = (o: Partial<Dials> = {}): Dials => ({
    lambdaBps: 10_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 200n,
    thr: [5_000_000_000n, 20_000_000_000n, 100_000_000_000n], lev: [500n, 1000n, 2000n], epochSlots: 12n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1,
    riskAuth: riskAuth.publicKey, lpAuth: lpAuth.publicKey, riskKey: riskKey.publicKey, ...o });
  const mkTaker = async (cap: bigint): Promise<Taker> => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    // takers hold a little SOL: the first RC fill creates their coverage record and they pay its rent
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap }),
      SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: kp.publicKey, lamports: 10_000_000 })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  const posOf = async (t: Taker) => { const f = parsePortfolio(await acct(t.pfl)); const leg = f.legs[0]; return { mag: leg ? leg.rawBasis : 0n, long: leg?.sideName === "long", side: leg?.sideName ?? "flat", eq: f.capital + f.totalLockedMm }; };
  // one book = fresh market + RC cfg + LP (10,000 USDC unless told otherwise)
  const mkBook = async (o: { mkt?: Partial<typeof params>; d?: Partial<Dials>; lpCap?: bigint; capS?: bigint } = {}) => {
    const MK = await mkMarket(o.mkt ?? {});
    const cfg = await newAcct(RP, V6 ? rc.RC_CFG_SIZE_V6 : RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE), ls = await newAcct(P, PORTFOLIO_SIZE); const [PDA, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: MK, lpPortfolio: lp.kp.publicKey, rcPda: PDA, bump, dials: dials(o.d ?? {}), v6: V6 })], [cfg.kp, lp.kp]);
    // v7: the short book LP_S (op 12, anyone); the LP capital is split between the two books (C = C_L + C_S as before)
    if (!V6) await send([ls.ix, rc.initBook(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, lpShort: ls.kp.publicKey, rcPda: PDA })], [ls.kp]);
    const CFG = cfg.kp.publicKey, LP = lp.kp.publicKey, LS = V6 ? lp.kp.publicKey : ls.kp.publicKey; const cap = o.lpCap ?? 10_000_000_000n;
    const capS = V6 ? 0n : (o.capS ?? cap / 2n), capL = cap - capS;
    const src = cap > 50_000_000_000n ? await tokFor(lpFunder.publicKey, cap) : lpFunderTok;
    await send([depositCollateral(P, V, { portfolio: LP, depositor: lpFunder.publicKey, sourceToken: src, amount: capL }),
      ...(capS > 0n ? [depositCollateral(P, V, { portfolio: LS, depositor: lpFunder.publicKey, sourceToken: src, amount: capS })] : [])], [lpFunder]);
    const books = { lpPortfolio: LP, ...(V6 ? {} : { lpShort: LS }) };
    const tr = (t: Taker, buys: boolean, qty: bigint) => rc.trade(RP, { cfg: CFG, percolator: P, dex: DEX, market: MK, ...books, rcPda: PDA, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty, legacy: LEGACY });
    // the LP = both books: net s = LP_L − LP_S (effective units, Core effQtyCeil), C = C_L + C_S (v6: one LP)
    const bookLeg = async (k: PublicKey, m: ReturnType<typeof parseMarket>) => { const f = parsePortfolio(await acct(k)); const leg = f.legs.find((l) => l.market.equals(MK) && l.sideName !== "flat" && l.rawBasis > 0n);
      const long = leg?.sideName === "long"; const eff = leg ? rc.effCeil(leg.rawBasis, long ? m.oiLong : m.oiShort, long ? m.rawBasisLong : m.rawBasisShort) : 0n;
      return { f, s: long ? eff : -eff, raw: leg?.rawBasis ?? 0n, side: leg?.sideName ?? "flat", C: f.capital + f.totalLockedMm }; };
    const st = async () => {
      const m = parseMarket(await acct(MK)), c = parseRiskCfg(await acct(CFG));
      const bl = await bookLeg(LP, m), bs = V6 ? { f: bl.f, s: 0n, raw: 0n, side: "flat", C: 0n } : await bookLeg(LS, m);
      const f = bl.f; const sNet = bl.s + bs.s; const lpLong = sNet > 0n; const lpMag = sNet < 0n ? -sNet : sNet;
      const C = bl.C + bs.C; const N = rc.nCap(C, c.lambdaBps, m.markPrice);
      // v3 cfg (version >= 3): record aggregates in raw units, converted per side; v2 cfg: already effective
      const W = LEGACY ? -1n : rc.wLive(m, lpLong, lpMag, c.rcLong, c.rcShort, c.version >= 3);
      return { m, f, c, C, N, W, lpMag, lpLong, mark: m.markPrice, bl, bs };
    };
    // Core refreshLeg fails (125) on a portfolio with no leg, so a flat LP withdraws without it
    // refresh every book that holds a leg (Core refreshLeg fails 125 on a portfolio with no leg)
    const rfBooks = async () => { const out: TransactionInstruction[] = []; for (const k of V6 ? [LP] : [LP, LS]) if (parsePortfolio(await acct(k)).legs.length) out.push(refreshLeg(P, { dex: DEX, market: MK, portfolio: k })); return out; };
    // v7: withdraw from `from` (default LP_L), the other book is read for the locks
    const lpw = async (amount: bigint, from: "L" | "S" = "L") => [...(await rfBooks()), rc.lpWithdraw(RP, { cfg: CFG, percolator: P, dex: DEX, lpPortfolio: from === "L" ? LP : LS, ...(V6 ? {} : { otherBook: from === "L" ? LS : LP }), rcPda: PDA, lpAuth: lpAuth.publicKey, destTok: lpAuthTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: MK, amount })];
    const rf = (t: { pfl: PublicKey }) => refreshLeg(P, { dex: DEX, market: MK, portfolio: t.pfl });
    const p2p = (l: Taker, sh: Taker, qty: bigint, mode: number = TRADE_MODE.OPEN) => coreTrade(P, { dex: DEX, market: MK, longPortfolio: l.pfl, longOwner: l.kp.publicKey, shortPortfolio: sh.pfl, shortOwner: sh.kp.publicKey, mode, qty });
    const rec = async (t: Taker) => { const b = await acct(rc.deriveTakerRec(RP, CFG, t.pfl)[0]); return b ? rc.parseTakerRec(b) : null; };
    const sync = (t: Taker) => rc.syncRec(RP, { cfg: CFG, takerPortfolio: t.pfl, market: MK });
    const trRO = (t: Taker, buys: boolean, qty: bigint) => rc.trade(RP, { cfg: CFG, percolator: P, dex: DEX, market: MK, ...books, rcPda: PDA, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty, reduceOnly: true });
    // v7 exit client (client/risk-exit.ts): on a v6 ELF (RC_V6) the trade is built in the v6 layout (one LP)
    const ctxOf = (t: Taker): rx.ExitCtx => ({ program: RP, cfg: CFG, percolator: P, dex: DEX, market: MK, lpPortfolio: LP, lpShort: LS, rcPda: PDA, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey,
      ...(V6 || NOCURE ? {} : { cure: { escrow: ESC, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID } }) });
    const exitOf = (t: Taker, qty?: bigint, extra: Partial<rx.ExitCtx> = {}) => rx.buildExit(conn, { ...ctxOf(t), ...extra }, qty);
    const crankIx = () => rc.crank(RP, { cfg: CFG, market: MK, ...books });
    const netIx = (qty = 0n) => rc.net(RP, { cfg: CFG, percolator: P, dex: DEX, market: MK, lpPortfolio: LP, lpShort: LS, rcPda: PDA, qty });
    // v7b: the rcPda-authority escrow token account a Rebalance passes through (anyone may create it; here the funder does)
    const ESC = V6 ? PDA : await tokFor(PDA);
    const cure = { escrow: ESC, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID };
    // RC Rebalance (op 14) from book `src` into the other one, preceded by a Core RefreshLeg of `src` when it holds a leg
    const rebalIx = async (src: "L" | "S", amount: bigint, o: { lp?: boolean; caller?: PublicKey; escrow?: PublicKey } = {}) => {
      const sK = src === "L" ? LP : LS, dK = src === "L" ? LS : LP; const out: TransactionInstruction[] = [];
      if (parsePortfolio(await acct(sK)).legs.length) out.push(refreshLeg(P, { dex: DEX, market: MK, portfolio: sK }));
      out.push(rc.rebalance(RP, { cfg: CFG, percolator: P, dex: DEX, market: MK, src: sK, dst: dK, rcPda: PDA, escrow: o.escrow ?? ESC, mint: MINT, vault: VAULT,
        tokenProgram: TOKEN_PROGRAM_ID, caller: o.lp ? lpAuth.publicKey : (o.caller ?? funder.publicKey), callerSigns: !!o.lp, amount })); return out; };
    // the v7b model of both books (settled equity, rule requirement with / without the pad)
    const bm = async () => { const m = parseMarket(await acct(MK)), c = parseRiskCfg(await acct(CFG)); return rc.booksModel(m, c, parsePortfolio(await acct(LP)), parsePortfolio(await acct(LS)), MK); };
    return { MK, CFG, LP, LS, PDA, ESC, cure, books, tr, trRO, st, lpw, rf, rfBooks, p2p, rec, sync, ctxOf, exitOf, crankIx, netIx, rebalIx, bm };
  };
  type Book = Awaited<ReturnType<typeof mkBook>>;
  const lpStr = (x: Awaited<ReturnType<Book["st"]>>) => `LP ${x.lpMag === 0n ? "flat" : (x.lpLong ? "long " : "short ") + fx(x.lpMag)}, C=${fx(x.C)}, mark ${x.mark}, N=${fx(x.N)}${LEGACY ? "" : `, W=${fx(x.W)} (rcL ${fx(x.c.rcLong)}, rcS ${fx(x.c.rcShort)})`}`;
  const only = (process.env.RC_SECTIONS ?? "").split(",").filter(Boolean);
  const section = async (name: string, f: () => Promise<void>) => { if (only.length && !only.includes(name)) return; try { await f(); } catch (e: any) { check(`${name}.fatal`, false, `book ${name} aborted: ${errText(e).replace(/\s+/g, " ").slice(0, 300)}`); } };
  // The largest dump of a P2P long into the LP that THIS ELF admits: v1 admits |LP| up to N; v2 admits no W growth.
  const dumpMax = async (B: Book, t: Taker, tries: bigint[], id: string) => {
    for (const q of tries) { if (q <= 0n) continue; const a = await attempt([B.tr(t, false, q)], [t.kp]); if (a.landed) { info(id, `admitted dump ${fx(q)}; ${lpStr(await B.st())}`); return q; } info(`${id}.try`, `dump ${fx(q)} refused ${a.code}`); }
    info(id, "no dump admitted"); return 0n;
  };
  // oracle pushes inside Core's clamp (20 bps per update, 10 bps one slot after the previous one; one update per slot)
  const pushTo = async (MK: PublicKey, target: bigint) => {
    let pushes = 0;
    for (let i = 0; i < 300; i++) {
      const m = parseMarket(await acct(MK)); if (m.markPrice >= target) break;
      let landed = false;
      for (const bps of [20n, 10n]) {
        let next = m.markPrice + (m.markPrice * bps) / 10_000n; if (next > target) next = target;
        try { await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: next })], [oracle]); pushes++; landed = true; break; }
        catch (e: any) { const c = errCode(e); if (c !== 104 && c !== 126) throw e; }
      }
      if (!landed) await new Promise((r) => setTimeout(r, 250));
    }
    return pushes;
  };

  // ============ K: council r2 attacker, exact numbers: alice RC-long 30, mallory P2P pair 200 dumps 129 into the LP
  await section("K", async () => { const B = await mkBook();
    let x = await B.st(); info("K0", lpStr(x));
    const alice = await mkTaker(2_000_000_000n); const qa = 30n * U;
    await expectLand("K1.alice-opens-long-via-rc", [B.tr(alice, true, qa)], [alice.kp], `honest alice buys ${fx(qa)} from the RC LP`);
    const mA = await mkTaker(2_000_000_000n), mB = await mkTaker(2_000_000_000n);
    await expectLand("K2.mallory-p2p-open", [B.p2p(mA, mB, 200n * U)], [mA.kp, mB.kp], "mallory A long / B short 200 P2P (Core Op 11, no RC)");
    x = await B.st(); const sellQ = x.lpMag + x.N - U;
    await expectFail("K3.mallory-dump-to-N-refused", [B.tr(mA, false, sellQ)], [mA.kp], RERR.lpCapacity,
      `mallory-A sells ${fx(sellQ)} of her P2P long into the LP (LP short ${fx(x.lpMag)} -> long ${fx(x.N - U)} ≤ N, but it grows the LP's worst case W: r2 landed)`);
    x = await B.st(); check("K4.lp-within-N", x.lpMag <= x.N, lpStr(x)); });
  // ============ K': alice's exits after the LARGEST dump this ELF admits (v1: |LP| -> N; v2: W may not grow)
  await section("Kx", async () => { const B = await mkBook();
    const alice = await mkTaker(2_000_000_000n); const qa = 30n * U;
    await expectLand("K1x.alice-opens-long-via-rc", [B.tr(alice, true, qa)], [alice.kp], `alice buys ${fx(qa)} from the RC LP`);
    const mA = await mkTaker(2_000_000_000n), mB = await mkTaker(2_000_000_000n);
    await expectLand("K2x.mallory-p2p-open", [B.p2p(mA, mB, 200n * U)], [mA.kp, mB.kp], "mallory P2P pair 200");
    let x = await B.st();
    await dumpMax(B, mA, [x.lpMag + x.N - U, x.lpMag + x.N / 2n, 2n * qa, qa], "K3x.largest-dump");
    await expectLand("K6.alice-partial-close", [B.tr(alice, false, 2n * U)], [alice.kp], "alice sells 2 units (partial close of her RC-opened long) [r2: refused 1031]");
    const p = await posOf(alice);
    await expectLand("K5.alice-full-close", [B.tr(alice, false, p.mag)], [alice.kp], `alice sells her remaining ${fx(p.mag)} [r2: refused 1031]`);
    const p2 = await posOf(alice); x = await B.st();
    check("K7.alice-flat", p2.mag === 0n, `alice ${p2.side} ${fx(p2.mag)}; ${lpStr(x)}`);
    check("K8.lp-within-N", x.lpMag <= x.N, lpStr(x)); });

  // ============ V: veto check attacker sequence (u1 RC-long 50; mallory dumps; u1 tries tiny / 1 / after crank / full)
  await section("V", async () => { const B = await mkBook();
    const u1 = await mkTaker(5_000_000_000n);
    await expectLand("V1.u1-opens-long-via-rc", [B.tr(u1, true, 51n * U)], [u1.kp], "U1 buys 51 units from the RC LP");
    await expectLand("V1b.control-partial-close", [B.tr(u1, false, U)], [u1.kp], "control: U1 sells 1 unit back before any P2P flow");
    let x = await B.st(); const s0 = (await posOf(u1)).mag;
    const mA = await mkTaker(2_000_000_000n), mB = await mkTaker(2_000_000_000n);
    await expectLand("V2.mallory-p2p-pair", [B.p2p(mA, mB, s0 + x.N + 10n * U)], [mA.kp, mB.kp], `mallory P2P pair ${fx(s0 + x.N + 10n * U)}`);
    await dumpMax(B, mA, [s0 + x.N - 2n * U, s0 + x.N / 2n, s0], "V3.largest-dump");
    x = await B.st(); const room = x.N > x.lpMag ? x.N - x.lpMag : 0n;
    // veto-check row: a close just past the |LP| room (capped at half her long so it stays a pure reduction on every ELF)
    const half = (await posOf(u1)).mag / 2n; const qT = room * 3n + 10_000n < half ? room * 3n + 10_000n : half;
    await expectLand("V4c.u1-close-tiny", [B.tr(u1, false, qT)], [u1.kp], `U1 sells ${fx(qT)} (|LP| room ${fx(room)}) [r2: refused 1031]`);
    await expectLand("V4.u1-close-1-unit", [B.tr(u1, false, U)], [u1.kp], "U1 sells 1 unit [r2: refused 1031]");
    await waitSlots(15n); await send([B.crankIx()], []);
    await expectLand("V4d.u1-close-after-crank", [B.tr(u1, false, U)], [u1.kp], "15 slots later, after a crank, U1 sells 1 unit [r2: refused 1031]");
    const p = await posOf(u1);
    await expectLand("V4b.u1-close-full", [B.tr(u1, false, p.mag)], [u1.kp], `U1 sells her remaining ${fx(p.mag)} [r2: refused 1031]`);
    const p2 = await posOf(u1); x = await B.st();
    check("V4e.u1-flat", p2.mag === 0n, `U1 ${p2.side} ${fx(p2.mag)}; ${lpStr(x)}`);
    check("V5.lp-within-N", x.lpMag <= x.N, lpStr(x)); });

  // ============ A5: r2 #3, a P2P pair can no longer freeze LP withdrawals by dumping into the LP
  await section("A5", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n);
    await expectLand("A5.0.alice-rc-long", [B.tr(al, true, 20n * U)], [al.kp], "alice buys 20 through the RC (LP short 20)");
    let x = await B.st();
    const mA = await mkTaker(2_000_000_000n), mB = await mkTaker(2_000_000_000n);
    await expectLand("A5.1.mallory-p2p-pair", [B.p2p(mA, mB, x.N * 2n)], [mA.kp, mB.kp], `mallory P2P pair ${fx(x.N * 2n)}`);
    await dumpMax(B, mA, [x.lpMag + x.N - U / 10n, 2n * 20n * U, 20n * U], "A5.2.largest-dump");
    x = await B.st();
    await expectLand("A5.3.lp-withdraw-not-frozen-by-p2p-dump", await B.lpw(100_000_000n), [lpAuth], `the LP authority withdraws 100 of ~10,000 USDC after mallory's dump (${lpStr(x)}) [r2: frozen 1029]`); });

  // ============ N: no attacker, RC-only flow; LP short near N, the mark rises 5%: the losing short's closes land
  await section("N", async () => { const B = await mkBook();
    const s1 = await mkTaker(1_000_000_000n), whale = await mkTaker(200_000_000_000n);
    await expectLand("N1.s1-opens-short-via-rc", [B.tr(s1, false, 5n * U)], [s1.kp], "S1 sells 5 units to the RC LP");
    let x = await B.st(); const uL = x.m.oiLong - (x.lpLong ? x.lpMag : 0n);
    await expectLand("N2.whale-opens-long-via-rc", [B.tr(whale, true, x.N - uL)], [whale.kp], `whale buys ${fx(x.N - uL)} (users long -> N)`);
    await expectLand("N3.control-s1-partial-close", [B.tr(s1, true, U)], [s1.kp], "control: S1 buys back 1 unit at the opening mark");
    x = await B.st(); const mark0 = x.mark; const target = (mark0 * 105n) / 100n; const pushes = await pushTo(B.MK, target);
    await send([...(await B.rfBooks())], []); x = await B.st();
    check("N4.mark-up-lp-over-N", x.mark === target && !x.lpLong && x.lpMag > x.N, `mark ${mark0} -> ${x.mark} in ${pushes} updates: ${lpStr(x)}`);
    await expectLand("N5.s1-close-1-unit", [...(await B.rfBooks()), B.rf(s1), B.tr(s1, true, U)], [s1.kp], "S1 (short, losing) buys back 1 unit [r2: refused 1031]");
    const p = await posOf(s1);
    await expectLand("N5b.s1-close-full", [...(await B.rfBooks()), B.rf(s1), B.tr(s1, true, p.mag)], [s1.kp], `S1 buys back her remaining ${fx(p.mag)} [r2: refused 1031]`);
    await expectLand("N6.winning-side-can-close", [...(await B.rfBooks()), B.rf(whale), B.tr(whale, false, U)], [whale.kp], "the whale (long, winning) sells 1 unit");
    await expectFail("N7.no-new-opens-past-N", [...(await B.rfBooks()), B.rf(whale), B.tr(whale, true, U)], [whale.kp], RERR.capacityFull, "the whale buys 1 more unit while users long > N (an open: refused)"); });

  // ============ M: no attacker; LP net LONG, the mark rises 5%: the RC long's closes land
  await section("M", async () => { const B = await mkBook();
    const u2 = await mkTaker(1_000_000_000n), whaleS = await mkTaker(200_000_000_000n);
    await expectLand("M1.u2-opens-long-via-rc", [B.tr(u2, true, 5n * U)], [u2.kp], "U2 buys 5 units");
    let x = await B.st(); const uS = x.m.oiShort - (!x.lpLong ? x.lpMag : 0n);
    await expectLand("M2.whale-opens-short-via-rc", [B.tr(whaleS, false, x.N - uS)], [whaleS.kp], `whale sells ${fx(x.N - uS)} (users short -> N)`);
    await expectLand("M3.control-u2-partial-close", [B.tr(u2, false, U)], [u2.kp], "control: U2 sells 1 unit");
    x = await B.st(); const mark0 = x.mark; const pushes = await pushTo(B.MK, (mark0 * 105n) / 100n);
    await send([...(await B.rfBooks())], []); x = await B.st(); info("M4.after-mark-up", `${pushes} updates: ${lpStr(x)}`);
    await expectLand("M5.u2-close-1-unit", [...(await B.rfBooks()), B.rf(u2), B.tr(u2, false, U)], [u2.kp], "U2 (long, winning) sells 1 unit");
    const p = await posOf(u2);
    await expectLand("M5b.u2-close-full", [...(await B.rfBooks()), B.rf(u2), B.tr(u2, false, p.mag)], [u2.kp], `U2 sells her remaining ${fx(p.mag)}`); });

  // ============ WD: market in WindDown (stale oracle): RC-opened closes land even when they grow |LP|; hand-offs may not grow W
  await section("WD", async () => { const B = await mkBook({ mkt: { maxStaleness: 40n } });
    const fresh = async () => { const m = parseMarket(await acct(B.MK)); await send([updateOracle(P, { market: B.MK, oracleAuth: oracle.publicKey, price: m.markPrice })], [oracle]).catch(() => undefined); };
    const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), mA = await mkTaker(2_000_000_000n), mB = await mkTaker(2_000_000_000n);
    await fresh();
    await expectLand("WD0.alice-long", [B.tr(al, true, 10n * U)], [al.kp], "alice buys 10 through the RC");
    await expectLand("WD0.bob-short", [B.tr(bo, false, 10n * U)], [bo.kp], "bob sells 10 through the RC (LP flat)");
    await expectLand("WD0.mallory-p2p", [B.p2p(mA, mB, 5n * U)], [mA.kp, mB.kp], "mallory P2P pair 5 (opened while ACTIVE)");
    await waitSlots(45n);
    await expectLand("WD0.start-wind-down", [startWindDown(P, { market: B.MK })], [], "permissionless Core Op 14 after the oracle went stale");
    let x = await B.st(); info("WD0.state", `status ${x.m.status} (1 = WindDown); ${lpStr(x)}`);
    await expectLand("WD1.alice-close-grows-lp-off-active", [B.tr(al, false, 10n * U)], [al.kp], "alice closes her RC long (LP flat -> long 10, market not ACTIVE) [r2: refused 1031]");
    await expectFail("WD2.handoff-off-active-refused", [B.tr(mA, false, 5n * U)], [mA.kp], RERR.lpCapacity, "mallory-A sells her P2P long into the LP off-ACTIVE (W would grow)");
    await expectLand("WD3.bob-close", [B.tr(bo, true, 10n * U)], [bo.kp], "bob closes his RC short");
    x = await B.st(); info("WD9", lpStr(x)); });

  // ============ LM: r2 #4, at a tiny mark the rounded exec price stays inside Core's clamp (|px - mark| <= mark·(im-mm)/1e4)
  await section("LM", async () => { const B = await mkBook({ mkt: { initPrice: 27n, maxOi: 10_000_000_000_000n } });
    const t1 = await mkTaker(100_000_000n), t2 = await mkTaker(100_000_000n); const q = 1_000_000_000n;
    await expectLand("LM1.open-long-at-mark-27", [B.tr(t1, true, q)], [t1.kp], `t1 buys ${fx(q)} at mark 27 (E6): ceil(27·1.002) = 28 is outside Core's clamp 27 ± 0 [r2: execPriceClamp]`);
    await expectLand("LM2.open-short-at-mark-27", [B.tr(t2, false, q)], [t2.kp], `t2 sells ${fx(q)} at mark 27 [r2: execPriceClamp]`); });

  // ============ NC: r2 #6, N is total over u64 (C·λ/1e4 >= 2^64: C = 2e18 atoms at λ 10x)
  await section("NC", async () => { const B = await mkBook({ d: { lambdaBps: 100_000n }, lpCap: 2_000_000_000_000_000_000n });
    const x = await B.st(); info("NC0", `C·λ/1e4 = ${x.C * 100_000n / 10_000n} ≥ 2^64 = ${1n << 64n}; ${lpStr(x)}`);
    const t = await mkTaker(1_000_000_000n);
    await expectLand("NC1.fill-with-huge-capital", [B.tr(t, true, U)], [t.kp], "t buys 1 unit from an LP with 2e18 atoms of capital at λ 10x [r2: arithmetic overflow in nCap]"); });

  // ============ RC: v2 coverage records (not on the v1 ELFs)
  if (!LEGACY) {
    await section("RC", async () => { const B = await mkBook();
      const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n);
      await expectLand("RC1.first-fill-creates-record", [B.tr(al, true, 10n * U)], [al.kp], "alice's first RC fill (the program creates her record; she pays its rent)");
      let r0 = await B.rec(al); let x = await B.st();
      check("RC1b.record", !!r0 && r0.isLong && r0.mag === 10n * U && x.c.rcLong === 10n * U && x.c.rcShort === 0n, `record ${r0 ? (r0.isLong ? "+" : "-") + fx(r0.mag) : "none"}; ${lpStr(x)}`);
      await expectFail("RC2.foreign-record-refused", [rc.trade(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, ...B.books, rcPda: B.PDA, takerPortfolio: bo.pfl, takerOwner: bo.kp.publicKey, takerBuys: false, qty: U, takerRec: rc.deriveTakerRec(RP, B.CFG, al.pfl)[0] })], [bo.kp], RERR.recMismatch, "bob trades with alice's record");
      // alice hands her RC long to bob P2P: her record is stale until anyone syncs it
      await expectLand("RC3.p2p-transfer", [B.p2p(bo, al, 10n * U, TRADE_MODE.NETTED)], [bo.kp, al.kp], "alice sells her 10 long to bob P2P (Core Op 11 mode 4)");
      x = await B.st(); const wStale = x.W;
      await expectLand("RC4.sync-by-anyone", [B.sync(al)], [], "a third party (fee payer only) syncs alice's record");
      r0 = await B.rec(al); x = await B.st();
      check("RC4b.stale-record-cleared", !!r0 && r0.mag === 0n && x.c.rcLong === 0n && x.W === x.lpMag, `record ${fx(r0?.mag ?? -1n)}, W ${fx(wStale)} -> ${fx(x.W)} = |LP| ${fx(x.lpMag)}`);
      await expectLand("RC5.transferee-handoff-shrinking-W", [B.tr(bo, false, 10n * U)], [bo.kp], "bob (no RC record) sells the 10 into the LP: W 10 -> 0");
      await expectLand("RC5b.transferee-rc-open", [B.tr(bo, false, U)], [bo.kp], "bob sells 1 more: that part is an RC open (record -1, W 0 -> 1 ≤ N)");
      await expectLand("RC5c.transferee-covered-exit", [B.tr(bo, true, U)], [bo.kp], "bob buys it back: a covered exit (record 0, LP flat)");
      // a stale record cannot lock the LP: anyone clears it
      const ca = await mkTaker(20_000_000_000n), da = await mkTaker(20_000_000_000n), kA = await mkTaker(500_000_000n), kB = await mkTaker(500_000_000n);
      // v3: W counts the records at their side's live (oi, raw), so a stale record counts only while its side has open interest;
      // a 1-unit P2P pair keeps the long side open for this row (on an empty side a stale record locks nothing, correctly)
      await expectLand("RC6a.p2p-pair-keeps-long-side-open", [B.p2p(kA, kB, U)], [kA.kp, kB.kp], "a third pair holds 1 unit long/short P2P");
      x = await B.st(); const qc = (x.N * 80n) / 100n;
      await expectLand("RC6.carol-opens-80pct", [B.tr(ca, true, qc)], [ca.kp], `carol buys ${fx(qc)} through the RC`);
      await expectLand("RC6b.carol-p2p-to-dave", [B.p2p(da, ca, qc, TRADE_MODE.NETTED)], [da.kp, ca.kp], "carol hands it to dave P2P");
      await expectLand("RC6c.dave-handoff", [B.tr(da, false, qc)], [da.kp], "dave sells it into the LP (W unchanged while carol's record is stale)");
      x = await B.st();
      const lam = x.c.lambdaBps * 100n; const cMinW = (x.W * x.mark + lam - 1n) / lam; const amt = x.C - cMinW + 50n * U;
      if (amt > 0n) await expectFail("RC7.stale-record-locks-withdraw", await B.lpw(amt), [lpAuth], RERR.oiLock, `LP flat but W ${fx(x.W)} (carol's stale record): withdraw ${fx(amt)} refused`);
      await expectLand("RC7b.sync-carol", [B.sync(ca)], [], "anyone syncs carol's record");
      await expectLand("RC7c.withdraw-after-sync", await B.lpw(amt > 0n ? amt : U), [lpAuth], `the same withdrawal lands (W ${fx((await B.st()).W)})`);
      // pre-funded record address: InitRec in two single-CPI steps
      const ev = await mkTaker(1_000_000_000n); const [evRec] = rc.deriveTakerRec(RP, B.CFG, ev.pfl);
      // the smallest pre-fund the runtime accepts is the 0-byte rent minimum (890,880 lamports)
      await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: evRec, lamports: 890_880 })], []);
      await expectFail("RC8.prefunded-record-trade", [B.tr(ev, true, U)], [ev.kp], RERR.recMismatch, "someone pre-funded ev's record address: Trade asks for InitRec");
      await expectLand("RC8b.initrec-allocate", [SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: evRec, lamports: Number(rc.REC_RENT) }), rc.initRec(RP, { cfg: B.CFG, payer: funder.publicKey, takerPortfolio: ev.pfl })], [], "top up + InitRec (Allocate)");
      await expectLand("RC8c.initrec-assign", [rc.initRec(RP, { cfg: B.CFG, payer: funder.publicKey, takerPortfolio: ev.pfl })], [], "InitRec (Assign + header)");
      await expectLand("RC8d.trade-after-initrec", [B.tr(ev, true, U)], [ev.kp], "ev's RC fill lands");
      const re = await B.rec(ev); check("RC8e.record", !!re && re.isLong && re.mag === U, `record ${re ? fx(re.mag) : "none"}`);
      const fr = await mkTaker(1_000_000_000n);
      await expectLand("RC9.initrec-fresh", [rc.initRec(RP, { cfg: B.CFG, payer: funder.publicKey, takerPortfolio: fr.pfl })], [], "InitRec ahead of a first fill (CreateAccount)");
      await expectLand("RC9b.trade", [B.tr(fr, false, U)], [fr.kp], "fr's RC fill lands");
      x = await B.st();
      let sl = 0n, ss = 0n; for (const t of [al, bo, ca, da, ev, fr]) { const r1 = await B.rec(t); if (r1) { if (r1.isLong) sl += r1.mag; else ss += r1.mag; } }
      check("RC10.aggregates-match-records", sl === x.c.rcLong && ss === x.c.rcShort && x.W >= x.lpMag && x.W <= x.N, `Σ records +${fx(sl)} / -${fx(ss)} == cfg +${fx(x.c.rcLong)} / -${fx(x.c.rcShort)}; ${lpStr(x)}`); });
  }

  // ======================= council lean-risk-r3 rows (lane lean-risk-fix3); each book is independent =======================
  const pushDir = async (MK: PublicKey, target: bigint) => {
    let pushes = 0;
    for (let i = 0; i < 400; i++) {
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
  const legOf = async (pfl: PublicKey) => parsePortfolio(await acct(pfl)).legs.find((l: any) => l.sideName !== "flat");
  const capOf = async (MK: PublicKey, pfl: PublicKey) => { const m = parseMarket(await acct(MK)); const l = await legOf(pfl); if (!l) return 0n; const lg = l.sideName === "long";
    return rc.closeCap(l.rawBasis, lg ? m.oiLong : m.oiShort, lg ? m.rawBasisLong : m.rawBasisShort); };
  // lever a taker up to Core's own IM (the RC gates opens, not later withdrawals): withdraw all free capital above IM + slack
  const levUp = async (B: Book, t: Taker, slack: bigint) => { const f = parsePortfolio(await acct(t.pfl)); let a = f.capital + f.totalLockedMm - f.totalIm - slack; if (a > f.capital) a = f.capital;
    if (a > 0n) { const w = withdrawCollateral(P, V, { portfolio: t.pfl, owner: t.kp.publicKey, destToken: t.tok, amount: a }); w.keys.push({ pubkey: B.MK, isSigner: false, isWritable: false }); // Core VO:78 open legs' Markets trail
      await send([B.rf(t), w], [t.kp]); } return a; };
  // the same, found exactly by simulation (Core's own withdraw check, incl. unrealised PnL), then withdraw the max less `slack`
  const levMax = async (B: Book, t: Taker, slack: bigint) => { const wx = (a: bigint) => { const w = withdrawCollateral(P, V, { portfolio: t.pfl, owner: t.kp.publicKey, destToken: t.tok, amount: a });
      w.keys.push({ pubkey: B.MK, isSigner: false, isWritable: false }); return [B.rf(t), w]; };
    let lo = 0n, hi = parsePortfolio(await acct(t.pfl)).capital + 1n;
    while (hi - lo > 1n) { const mid = (lo + hi) / 2n; if (await simOk(wx(mid), [t.kp])) lo = mid; else hi = mid; }
    const a = lo > slack ? lo - slack : 0n; if (a > 0n) await send(wx(a), [t.kp]); return a; };
  const sgn = (x: Awaited<ReturnType<Book["st"]>>) => (x.lpLong ? x.lpMag : -x.lpMag);

  // ============ AD: r3 #1 (VETO) + #5. A bankrupt liquidation ADLs the long side; others' fills drift the effective legs; the
  // RC-only holder's full close must land (v2: effective records drift below the live leg -> 1031 when W's long branch dominates)
  await section("AD", async () => { const B = await mkBook();
    const bob = await mkTaker(10_000_000_000n), al = await mkTaker(5_000_000_000n), eve = await mkTaker(1_000_000_000n), vic = await mkTaker(1_000_000_000n);
    const mal = await mkTaker(500_000_000n), zed = await mkTaker(500_000_000n);
    const donor = await tokFor(funder.publicKey, 1_000_000_000n), liqTok = await tokFor(funder.publicKey);
    await expectLand("AD0.bob-rc-short-80", [B.tr(bob, false, 80n * U)], [bob.kp], "bob sells 80 through the RC (LP long 80)");
    await expectLand("AD0.alice-rc-long-60", [B.tr(al, true, 60n * U)], [al.kp], "alice buys 60 through the RC (LP long 20)");
    await expectLand("AD0.eve-rc-long-5", [B.tr(eve, true, 5n * U)], [eve.kp], "eve buys 5 through the RC");
    await expectLand("AD0.victim-rc-short-10", [B.tr(vic, false, 10n * U)], [vic.kp], "the victim sells 10 through the RC");
    const wd = await levUp(B, vic, 6n * U);
    await send([depositBuffer(P, V, { market: B.MK, depositor: funder.publicKey, sourceToken: donor, amount: 300_000_000n })], []);
    let x = await B.st(); const s0 = sgn(x), w0 = x.W; info("AD0.state", `victim withdrew ${fx(wd)} (now at Core IM); ${lpStr(x)}`);
    const pushes = await pushDir(B.MK, (x.mark * 108n) / 100n);
    await expectLand("AD1.victim-bankrupt-liquidation", [liquidate(P, V, { market: B.MK, portfolio: vic.pfl, liquidatorToken: liqTok, mode: 0 })], [], `mark +8% in ${pushes} updates; Core Op 12 mode 0 (bankrupt: buffer pays, the winning long side is ADL'd)`);
    x = await B.st(); const s1 = sgn(x); const ds = s0 > s1 ? s0 - s1 : s1 - s0;
    check("AD1b.long-side-adl", x.m.status === 0 && x.m.oiLong < x.m.rawBasisLong, `status ${x.m.status}; long oi ${fx(x.m.oiLong)} < raw ${fx(x.m.rawBasisLong)}; ${lpStr(x)}`);
    check("AD1c.w-core-move-bound", x.W <= w0 + ds, `r3 #5: W ${fx(w0)} -> ${fx(x.W)} across Core's liquidation/ADL (no RC fill); LP ${fx(s0)} -> ${fx(s1)}: bound W + |Δs| = ${fx(w0 + ds)} (w_core_move_bound, spec R15)`);
    await expectLand("AD2.sync-alice-after-adl", [B.sync(al)], [], "anyone syncs alice's record after the ADL (v2: clamps it to her ADL'd effective leg; v3: her raw leg did not move)");
    let fills = 0;
    for (let i = 0; i < 30; i++) { const m = parseMarket(await acct(B.MK)); let best = 1n, bv = -1n;
      for (let q = 1n; q <= 60n; q++) { const v = (q * m.rawBasisLong) % m.oiLong; if (v > bv) { bv = v; best = q; } }
      const a = await attempt([B.p2p(mal, zed, best)], [mal.kp, zed.kp]); if (a.landed) fills++; }
    const la = await legOf(al.pfl); x = await B.st(); const r = await B.rec(al);
    const effA = la ? rc.effCeil(la.rawBasis, x.m.oiLong, x.m.rawBasisLong) : 0n;
    info("AD3.drift", `${fills} P2P opens by others on the ADL'd long side (rounding-maximising sizes); alice raw ${la?.rawBasis}, live effective ${effA}, record ${r?.mag} (record v${r?.version}); ${lpStr(x)}`);
    check("AD3b.record-tracks-leg", !!r && !!la && r.mag === la.rawBasis, `record ${r?.mag} == alice's raw leg ${la?.rawBasis} (her live effective leg is ${effA}; a v2 effective record synced after the ADL sits below it)`);
    const q = await capOf(B.MK, al.pfl);
    await expectLand("AD4.alice-full-close-on-adl-side", [B.tr(al, false, q)], [al.kp], `alice sells her whole leg (Core close cap ${fx(q)}) on the ADL'd side, LP long, W's long branch dominant [r3 veto: refused 1031]`);
    const p2 = await legOf(al.pfl); x = await B.st(); const r2 = await B.rec(al);
    check("AD5.alice-flat-record-0", !p2 && !!r2 && r2.mag === 0n, `alice ${p2 ? p2.sideName + " " + p2.rawBasis : "flat"}, record ${r2?.mag}; ${lpStr(x)}`);
    await expectLand("AD6.sync-liquidated-victim", [B.sync(vic)], [], "anyone clears the liquidated victim's stale record");
    const rv = await B.rec(vic); x = await B.st();
    check("AD6b.stale-record-cleared", !!rv && rv.mag === 0n && x.W >= x.lpMag, `victim record ${rv?.mag}; ${lpStr(x)}`);
    const qb = await capOf(B.MK, bob.pfl);
    await expectLand("AD7.bob-full-close", [B.tr(bob, true, qb)], [bob.kp], `bob buys back his whole short ${fx(qb)}`);
    if (!PRE3) {
      await expectLand("AD8.eve-reduce-only-close-all", [B.trRO(eve, false, (1n << 64n) - 1n)], [eve.kp], "eve sends a reduce-only sell of u64::MAX on the ADL'd side (the RC clamps to Core's close cap)");
      const pe = await legOf(eve.pfl); const re = await B.rec(eve); check("AD8b.eve-flat", !pe && !!re && re.mag === 0n, `eve ${pe ? pe.sideName + " " + pe.rawBasis : "flat"}, record ${re?.mag}`);
    }
    x = await B.st(); info("AD9", lpStr(x)); });

  // ============ LQ: liquidations of RC-covered takers (partial takeover, full takeover); their exits and the stale records
  await section("LQ", async () => { const B = await mkBook();
    const ca = await mkTaker(2_000_000_000n), da = await mkTaker(1_000_000_000n), lq = await mkTaker(5_000_000_000n);
    await expectLand("LQ0.carol-rc-long-20", [B.tr(ca, true, 20n * U)], [ca.kp], "carol buys 20 through the RC");
    await expectLand("LQ0.dave-rc-long-10", [B.tr(da, true, 10n * U)], [da.kp], "dave buys 10 through the RC");
    await levUp(B, ca, 10n * U); await levUp(B, da, 5n * U);
    let x = await B.st(); const pushes = await pushDir(B.MK, (x.mark * 955n) / 1000n); info("LQ0.state", `mark -4.5% in ${pushes} updates; ${lpStr(await B.st())}`);
    const lqIx = (t: Taker, reqQty: bigint) => liquidate(P, V, { market: B.MK, portfolio: t.pfl, liquidatorToken: lq.tok, mode: 1, reqQty, liqPortfolio: lq.pfl, liqOwner: lq.kp.publicKey });
    let part = 0n;
    for (const rq of [15n * U, 18n * U, 19n * U]) { const a = await attempt([lqIx(ca, rq)], [lq.kp]); if (a.landed) { part = rq; break; } info("LQ1.try", `partial takeover ${fx(rq)} refused ${a.code}`); }
    const lc = await legOf(ca.pfl); const rcA = await B.rec(ca);
    check("LQ1.carol-partially-liquidated", part > 0n && !!lc && !!rcA && rcA.mag > lc.rawBasis, `Core Op 12 mode 1 takeover of ${fx(part)}: carol keeps ${lc ? fx(lc.rawBasis) : "nothing"}, record ${rcA ? fx(rcA.mag) : "none"} (record ≥ leg: the rest is covered)`);
    const qc = await capOf(B.MK, ca.pfl);
    await expectLand("LQ2.carol-closes-rest-after-liquidation", [...(await B.rfBooks()), B.rf(ca), B.tr(ca, false, qc)], [ca.kp], `carol sells her remaining ${fx(qc)}`);
    const lc2 = await legOf(ca.pfl); const rc2 = await B.rec(ca); check("LQ2b.carol-flat-record-0", !lc2 && !!rc2 && rc2.mag === 0n, `carol ${lc2 ? "holds " + lc2.rawBasis : "flat"}, record ${rc2?.mag}`);
    x = await B.st(); const wPre = x.W;
    await expectLand("LQ3.dave-full-takeover", [lqIx(da, 0n)], [lq.kp], "Core Op 12 mode 1 takes dave's whole leg");
    const rd = await B.rec(da); x = await B.st();
    check("LQ3b.stale-record-overstates-w", !!rd && rd.mag > 0n && x.W >= wPre, `dave flat, record still ${rd ? fx(rd.mag) : "none"}: W ${fx(wPre)} -> ${fx(x.W)} (conservative until synced)`);
    await expectLand("LQ4.sync-dave", [B.sync(da)], [], "anyone clears dave's stale record");
    const rd2 = await B.rec(da); const x2 = await B.st();
    check("LQ4b.aggregate-after-sync", !!rd && !!rd2 && rd2.mag === 0n && x2.c.rcLong === x.c.rcLong - rd.mag && x2.W <= x.W && x2.W >= x2.lpMag, `record ${rd2?.mag}; rcL ${fx(x.c.rcLong)} -> ${fx(x2.c.rcLong)}; W ${fx(x.W)} -> ${fx(x2.W)}; ${lpStr(x2)}`); });

  // ============ AP: r3 #3. RC-opened short at the Core ceiling (in-force 20x), mark +1.5%: covered partial exits quoted at mark
  await section("AP", async () => { const B = await mkBook({ lpCap: 100_000_000_000n, d: { lLaunch: 2000n, lev: [2000n, 2000n, 2000n] } });
    const al = await mkTaker(1_000_000_000n);
    let q = 0n;
    for (const u of [180n, 170n, 160n, 150n, 120n]) { const a = await attempt([B.tr(al, false, u * U)], [al.kp]); if (a.landed) { q = u * U; break; } info("AP0.try", `open short ${u} refused ${a.code}`); }
    let x = await B.st(); check("AP1.open", q > 0n, `alice RC short ${fx(q)} (capital 1000 USDC); ${lpStr(x)}`);
    await expectLand("AP2.control-partial-close-at-open-mark", [...(await B.rfBooks()), B.rf(al), B.tr(al, true, U)], [al.kp], "alice buys back 1 unit at the opening mark");
    const m0 = x.mark; const pushes = await pushDir(B.MK, (m0 * 1015n) / 1000n);
    await send([...(await B.rfBooks()), B.rf(al)], []); x = await B.st();
    const f = parsePortfolio(await acct(al.pfl)); info("AP3.after-mark-up", `${pushes} pushes, mark ${m0} -> ${x.mark}; alice capital ${f.capital} lockedMm ${f.totalLockedMm} totalIm ${f.totalIm} (below Core IM, above MM)`);
    await expectLand("AP4.covered-partial-exit-under-im", [...(await B.rfBooks()), B.rf(al), B.tr(al, true, U)], [al.kp], "alice (RC-opened short, covered) buys back 1 unit while below Core IM [r3 #3: Core 107, the RC charged her the spread]");
    await expectLand("AP5.covered-half", [...(await B.rfBooks()), B.rf(al), B.tr(al, true, (await capOf(B.MK, al.pfl)) / 2n)], [al.kp], "alice buys back half");
    const qf = await capOf(B.MK, al.pfl);
    await expectLand("AP6.covered-full", [...(await B.rfBooks()), B.rf(al), B.tr(al, true, qf)], [al.kp], `alice buys back all ${fx(qf)}`); });

  // ============ TL: r3 #2. λ tied to the market IM: λ·(im + fee) ≤ 1e8, so W ≤ N stays within the LP's IM on covered exits
  await section("TL", async () => {
    const mk = { imBps: 2000n, mmBps: 1000n }; const dl = { lLaunch: 200n, lev: [500n, 500n, 500n] as [bigint, bigint, bigint] };
    let B: Book | null = null; let code: number | null = null;
    try { B = await mkBook({ mkt: mk, d: { ...dl, lambdaBps: 100_000n } }); } catch (e: any) { code = errCode(e); }
    check("TL1.init-lambda-tied-to-im", B === null && code === RERR.badParams, `InitRisk λ 10x on a 5x-IM market (λ·(im+fee) = 1e5·2010 > 1e8): ${B ? "LANDED" : "refused " + code} (want 1023) [r3: landed]`);
    const lamMax = 100_000_000n / 2010n;
    if (!B) B = await mkBook({ mkt: mk, d: { ...dl, lambdaBps: lamMax } });
    const Bk = B;
    await expectFail("TL2.setdials-lambda-tied-to-im", [rc.setDials(RP, { cfg: Bk.CFG, riskAuth: riskAuth.publicKey, market: Bk.MK, lambdaBps: 100_000n, kinkBps: 5_000n, utilMaxBps: 200n, thr: [5_000_000_000n, 20_000_000_000n, 100_000_000_000n], lev: dl.lev })], [riskAuth], RERR.badParams, "SetDials λ 10x on the same market [r3: landed]");
    const al = await mkTaker(25_000_000_000n), bo = await mkTaker(25_000_000_000n), ca = await mkTaker(25_000_000_000n), da = await mkTaker(25_000_000_000n);
    const opens: [Taker, boolean, string][] = [[al, true, "alice long"], [bo, false, "bob short"], [ca, true, "carol long"], [da, false, "dave short"]];
    for (const [t, b, nm] of opens) { const a = await attempt([Bk.tr(t, b, 300n * U)], [t.kp]); info(`TL3.open`, `${nm} 300 via RC: ${a.landed ? "landed" : "refused " + a.code}; ${lpStr(await Bk.st())}`); }
    const res: string[] = []; let allOk = true;
    for (const [t, b, nm] of [[al, true, "alice"], [ca, true, "carol"], [bo, false, "bob"], [da, false, "dave"]] as [Taker, boolean, string][]) {
      const q = await capOf(Bk.MK, t.pfl); if (q === 0n) { res.push(`${nm} none`); continue; }
      const a = await attempt([Bk.tr(t, !b, q)], [t.kp]); if (!a.landed) allOk = false; res.push(`${nm} ${fx(q)} ${a.landed ? "closed" : "REFUSED " + a.code}`); }
    check("TL3.every-covered-exit-lands", allOk, `after the largest book this ELF admits: ${res.join("; ")} [r3 #2: λ 10x let W reach 600 > LP IM capacity 500, carol's covered exit Core 107]`); });

  // ============ UC: r3 #4. No rounding tolerance: a full close whose 1-atom P2P part would grow W is a hand-off and is gated
  const MAXQ0 = (1n << 64n) - 1n;
  await section("UC", async () => { const B = await mkBook();
    const bo = await mkTaker(2_000_000_000n), al = await mkTaker(2_000_000_000n), mal = await mkTaker(500_000_000n);
    await expectLand("UC0.bob-rc-short-5", [B.tr(bo, false, 5n * U)], [bo.kp], "bob sells 5 through the RC (LP long 5)");
    await expectLand("UC0.alice-rc-long-1", [B.tr(al, true, U)], [al.kp], "alice buys 1 through the RC (LP long 4)");
    await expectLand("UC1.alice-p2p-topup-1-atom", [B.p2p(al, mal, 1n)], [al.kp, mal.kp], "alice buys 1 atom more P2P (not covered)");
    let x = await B.st(); const w0 = x.W; const q = await capOf(B.MK, al.pfl);
    const a = await attempt([B.tr(al, false, q)], [al.kp]); x = await B.st();
    check("UC2.uncovered-atom-may-not-grow-w", (!a.landed && a.code === RERR.lpCapacity) || x.W <= w0, `alice sells ${fx(q)} (record 1.000000 + 1 P2P atom), W's long branch dominant: ${a.landed ? "LANDED" : "refused " + a.code}; W ${fx(w0)} -> ${fx(x.W)} [r3 #4: landed, W +1 atom per cycle with no N check]`);
    if (!a.landed && V6) await expectLand("UC3.covered-part-lands", [B.tr(al, false, U)], [al.kp], "alice sells the covered 1.000000 (the P2P atom stays a hand-off)");
    if (!a.landed && !V6) { // v7 (4): the covered part alone would leave her a 1-raw leg (< RAW_MIN): refused; she closes her P2P atom P2P first
      await expectFail("UC3.covered-part-leaves-dust-1034", [B.tr(al, false, U)], [al.kp], RERR.legMin, "alice sells the covered 1.000000: her P2P atom would stay as a 1-raw leg (v7 min leg)");
      await expectLand("UC3b.p2p-atom-closed-p2p", [B.p2p(al, mal, 1n, TRADE_MODE.CLOSE)], [al.kp, mal.kp], "alice closes her 1 P2P atom with mal (Core mode 1, no RC)");
      await expectLand("UC3c.covered-close-lands", [B.trRO(al, false, MAXQ0)], [al.kp], "alice's reduce-only close-all of her covered 1.000000"); }
    x = await B.st(); check("UC4.w-not-grown", x.W <= w0, `W ${fx(w0)} -> ${fx(x.W)}`); });

  // ============ SO: r3 #2 disclosure. LP flat after a W-neutral hand-off + oracle stale on ACTIVE: Core mode 2 refuses (106, Core,
  // not the RC); permissionless startWindDown is the way out. Control: LP opposite -> Core mode 1 lands with the stale oracle.
  for (const variant of ["ctl", "atk"]) {
    await section(`SO-${variant}`, async () => { const B = await mkBook({ mkt: { maxStaleness: 40n } });
      const fresh = async () => { const m = parseMarket(await acct(B.MK)); await send([updateOracle(P, { market: B.MK, oracleAuth: oracle.publicKey, price: m.markPrice })], [oracle]).catch(() => undefined); };
      const al = await mkTaker(2_000_000_000n), mA = await mkTaker(2_000_000_000n), mB = await mkTaker(2_000_000_000n);
      await fresh();
      await expectLand(`SO-${variant}.1.alice-long`, [B.tr(al, true, 10n * U)], [al.kp], "alice buys 10 via RC");
      if (variant === "atk") { await fresh();
        await expectLand(`SO-atk.2.p2p`, [B.p2p(mA, mB, 10n * U)], [mA.kp, mB.kp], "mallory P2P pair 10");
        await expectLand(`SO-atk.3.handoff-flattens-lp`, [B.tr(mA, false, 10n * U)], [mA.kp], "mallory-A sells her P2P long 10 into the LP (W-neutral hand-off; LP flat)"); }
      await waitSlots(50n);
      if (variant === "ctl") await expectLand("SO-ctl.6.covered-close-stale-lp-opposite", [B.tr(al, false, 2n * U)], [al.kp], "alice sells 2 (covered) with the oracle stale: Core mode 1 against the LP's short");
      else await expectFail("SO-atk.6.core-stale-oracle-disclosed", [B.tr(al, false, 2n * U)], [al.kp], 106, "alice sells 2 (covered) with the oracle stale and the LP flat: Core mode 2 needs a fresh oracle on ACTIVE (Core 106; spec §2.6 R22)");
      await expectLand(`SO-${variant}.7.start-wind-down`, [startWindDown(P, { market: B.MK })], [], "permissionless Core Op 14 after maxStaleness");
      await expectLand(`SO-${variant}.8.covered-close-in-wind-down`, [B.tr(al, false, 2n * U)], [al.kp], "alice sells 2 in WindDown"); });
  }

  // ============ RO: v3 reduce-only flag (new feature; skipped on pre-v3 ELFs)
  if (!PRE3) await section("RO", async () => { const B = await mkBook();
    const al = await mkTaker(2_000_000_000n), fl = await mkTaker(1_000_000_000n);
    await expectLand("RO0.alice-rc-long-10", [B.tr(al, true, 10n * U)], [al.kp], "alice buys 10 through the RC");
    await expectFail("RO1.reduce-only-wrong-direction", [B.trRO(al, true, U)], [al.kp], RERR.badParams, "a reduce-only BUY on a long leg does not reduce");
    await expectFail("RO2.reduce-only-flat", [B.trRO(fl, false, U)], [fl.kp], RERR.badParams, "a reduce-only order of a flat portfolio");
    await expectLand("RO3.reduce-only-close-all", [B.trRO(al, false, (1n << 64n) - 1n)], [al.kp], "reduce-only sell of u64::MAX closes exactly the leg");
    const p = await legOf(al.pfl); const r = await B.rec(al); { check("RO3b.flat", !p && !!r && r.mag === 0n, `alice ${p ? p.sideName + " " + p.rawBasis : "flat"}, record ${r?.mag}`); } });

  // ======================= RC v7 rows (decision PROD-010, lane lean-risk-v7): two books, own-side exits =======================
  // v7: LP_L (long or flat) and LP_S (short or flat); opens go to the book on the side the RC takes; a reducing order goes to the
  // opposite book as ONE Core mode 1 when the exact simulation lands it, else the holder's whole close cap is handed at mark into
  // the book on her own side (Core mode 2/3, OI-neutral). RED rows: the reviewed v6 ELF 454f6902 (RC_V6=1: one LP, v6 layouts).
  const MAXQ = (1n << 64n) - 1n; const big = (_: any, v: any) => (typeof v === "bigint" ? v.toString() : v);
  const legIn = async (pfl: PublicKey, MK: PublicKey) => parsePortfolio(await acct(pfl)).legs.find((l: any) => l.sideName !== "flat" && l.rawBasis > 0n && l.market.equals(MK));
  const legStr = (l: any) => (l ? `${l.sideName} raw ${l.rawBasis}` : "flat");
  const bookStr = async (B: Book) => V6 ? `LP (v6) ${legStr(await legIn(B.LP, B.MK))}` : `LP_L ${legStr(await legIn(B.LP, B.MK))} cap ${await capOf(B.MK, B.LP)}, LP_S ${legStr(await legIn(B.LS, B.MK))} cap ${await capOf(B.MK, B.LS)}`;
  // v7 (1): LP_L is long or flat, LP_S short or flat (a v6 ELF has one LP: never "sided")
  const booksSided = async (B: Book) => { if (V6) return false; const l = await legIn(B.LP, B.MK), s = await legIn(B.LS, B.MK); return (!l || l.sideName === "long") && (!s || s.sideName === "short"); };
  // r8 #7: on the v6 ELF (RC_V6) a row about v7 STRUCTURE only (two sided books, the route event, ops 12-14, flags bit 2) is info, so
  // every RED row of the v6 run is real behaviour (a refusal or a wrong state), never a missing v7 feature
  const structural = (id: string, ok: boolean, msg: string) => V6 ? info(id, `[v7 structure; not a v6 behaviour row] ${msg}`) : check(id, ok, msg);
  const sidedRow = async (id: string, B: Book) => structural(id, await booksSided(B), `v7 (1) book sides: ${await bookStr(B)}`);
  const routeRow = async (id: string, a: { landed: boolean; sig: string; code: number | null }, want: { opp: boolean; book: 1 | 2 }, why: string) => {
    const lg = a.landed ? await rcLogs(a.sig) : null; const r = lg?.route;
    (V6 && (a.landed || a.code === 1023) ? structural : check)(id, !!r && r.opp === want.opp && r.book === want.book, `${why}: ${a.landed ? (r ? `route ${r.opp ? "1 (mode 1 vs the opposite book)" : "0 (own-side book)"} into ${r.book === 1 ? "LP_L" : "LP_S"}, qty ${r.qty}, burn ${r.burn}` : "landed, no v7 route event") : "REFUSED " + a.code} (want ${want.opp ? "opposite" : "own-side"} ${want.book === 1 ? "LP_L" : "LP_S"})`); };
  // the v7 client exit (client/risk-exit.ts) of a holder, in ONE tx signed by the holder alone
  const runExit = async (id: string, B: Book, t: Taker, why: string, o: { qty?: bigint; want?: "opp" | "own" | "clear"; partialTo?: bigint; refusedWith?: number[]; extra?: Partial<rx.ExitCtx> } = {}) => {
    let r: Awaited<ReturnType<Book["exitOf"]>>;
    try { r = await B.exitOf(t, o.qty, o.extra); } catch (e: any) { check(id, false, `${why}: the client cannot build the exit: ${e?.message ?? e}`); return null; }
    if (!r.ixs.length) { check(id, false, `${why}: holder has no leg in this market`); return null; }
    const tr = r.steps.find((x) => x.op === "trade") as Extract<rx.ExitStep, { op: "trade" }> | undefined;
    const kind = r.steps.some((x) => x.op === "clearOwn") ? "clear" : tr?.opp ? "opp" : "own";
    const a = await attempt(r.ixs, [t.kp]); const l = await legIn(t.pfl, B.MK); const rec = await B.rec(t);
    const shapeOk = o.partialTo === undefined ? !l && (!rec || rec.mag === 0n) : (!!l && l.rawBasis === o.partialTo);
    let rs = "", modelOk = true;
    if (a.landed) { const lg = await rcLogs(a.sig); if (lg.route && tr) { modelOk = tr.opp === lg.route.opp && tr.bookLong === (lg.route.book === 1);
      rs = `; on-chain route ${lg.route.opp ? "mode 1 vs the opposite book" : "own-side hand-off"} into ${lg.route.book === 1 ? "LP_L" : "LP_S"} qty ${lg.route.qty}${modelOk ? " (= client model)" : " (!= client model)"}`; } rs += `; ${lg.cu} CU`; }
    if (o.refusedWith) { check(id, !a.landed && o.refusedWith.includes(a.code ?? -1) && (!o.want || o.want === kind), `${why}: client [${r.desc.join(" + ")}]: ${a.landed ? "LANDED" : "refused " + a.code} (want Core ${o.refusedWith.join("/")}); holder ${legStr(l)}`); return { r, a }; }
    check(id, a.landed && shapeOk && modelOk && (!o.want || o.want === kind), `${why}: client [${r.desc.join(" + ")}]: ${a.landed ? "landed" : "REFUSED " + a.code}${rs}; holder ${legStr(l)}, record ${rec?.mag ?? "none"}${o.want ? ` (want ${o.want})` : ""}`);
    return { r, a }; };
  const fresh = async (MK: PublicKey) => { const m = parseMarket(await acct(MK)); await send([updateOracle(P, { market: MK, oracleAuth: oracle.publicKey, price: m.markPrice })], [oracle]).catch(() => undefined); };

  // ============ MX: r4 #5 (Clerk C15) mixed leg: record 10 + 5 P2P. A close inside the record is quoted at mark; a close past it
  // pays the spread on the whole order (v7: the uncovered part goes to the book on her own side, still at mark - spread)
  await section("MX", async () => { const B = await mkBook();
    const al = await mkTaker(3_000_000_000n), mal = await mkTaker(1_000_000_000n);
    await expectLand("MX0.alice-rc-long-10", [B.tr(al, true, 10n * U)], [al.kp], "alice buys 10 through the RC (record 10)");
    await expectLand("MX0b.alice-p2p-topup-5", [B.p2p(al, mal, 5n * U)], [al.kp, mal.kp], "alice buys 5 more P2P (leg 15, record 10)");
    let x = await B.st(); const mark = x.mark;
    const a1 = await attempt([B.tr(al, false, 4n * U)], [al.kp]); const l1 = a1.landed ? await rcLogs(a1.sig) : null;
    check("MX1.inside-record-at-mark", a1.landed && l1?.fill?.px === mark, `alice sells 4 (record covers the burn): ${a1.landed ? "px " + l1?.fill?.px : "REFUSED " + a1.code} (mark ${mark})`);
    const r1 = await B.rec(al);
    const a2 = await attempt([B.tr(al, false, 8n * U)], [al.kp]); const l2 = a2.landed ? await rcLogs(a2.sig) : null;
    const want = (mark * (10_000n - x.c.spreadBps)) / 10_000n;
    check("MX2.past-record-pays-spread", a2.landed && l2?.fill?.px === want, `alice sells 8 with record ${r1 ? fx(r1.mag) : "?"} (2 units uncovered): ${a2.landed ? "px " + l2?.fill?.px : "REFUSED " + a2.code} (want mark − spread ${want})`);
    const r2 = await B.rec(al); const pa = await legOf(al.pfl);
    check("MX3.record-and-leg", !!r2 && r2.mag === 0n && !!pa && pa.rawBasis === 3n * U, `alice long ${pa ? fx(pa.rawBasis) : "flat"} (P2P rest), record ${r2?.mag}; ${await bookStr(B)}`); });

  // ============ RT: v7 routing + Net. Opens go to the book that takes the RC's side; a reducing order nets against the opposite
  // book (mode 1) when it lands whole, else hands into the holder's own-side book; Net (op 13, anyone) closes LP_S against LP_L
  await section("RT", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), bob = await mkTaker(2_000_000_000n), cy = await mkTaker(2_000_000_000n);
    let a = await attempt([B.tr(al, true, 10n * U)], [al.kp]); await routeRow("RT1.open-buy-to-LP_S", a, { opp: false, book: 2 }, "alice buys 10 (an open): LP_S takes the short");
    a = await attempt([B.tr(bob, false, 10n * U)], [bob.kp]); await routeRow("RT2.open-sell-to-LP_L", a, { opp: false, book: 1 }, "bob sells 10 (an open): LP_L takes the long");
    await sidedRow("RT2b.sided", B);
    a = await attempt([B.tr(al, false, 2n * U)], [al.kp]); await routeRow("RT3.reduce-long-vs-LP_S-mode1", a, { opp: true, book: 2 }, "alice sells 2 (reducing): mode 1 against LP_S's short");
    a = await attempt([B.tr(bob, true, 2n * U)], [bob.kp]); await routeRow("RT4.reduce-short-vs-LP_L-mode1", a, { opp: true, book: 1 }, "bob buys back 2 (reducing): mode 1 against LP_L's long");
    a = await attempt([B.netIx()], []); { const lg = a.landed ? await rcLogs(a.sig) : null;
      structural("RT5.net-crank", a.landed && !!lg?.net && lg.net.landed && lg.net.qty === 8n * U && !(await legIn(B.LP, B.MK)) && !(await legIn(B.LS, B.MK)),
        `Net (op 13, no signer): ${a.landed ? `landed, event ${JSON.stringify(lg?.net, big)}` : "REFUSED " + a.code}; ${await bookStr(B)}`); }
    a = await attempt([B.netIx()], []); { const lg = a.landed ? await rcLogs(a.sig) : null;
      structural("RT6.net-skip-lands", a.landed && !!lg?.net && !lg.net.landed, `Net on flat books: ${a.landed ? `landed, skipped (event ${JSON.stringify(lg?.net, big)})` : "REFUSED " + a.code} (liveness never depends on it)`); }
    await runExit("RT7.long-exit-own-side-LP_L", B, al, "alice's full exit with LP_S flat: her whole leg handed into LP_L", { want: "own" });
    await runExit("RT8.short-exit-vs-LP_L-mode1", B, bob, "bob's full exit: mode 1 against LP_L's long (alice's handed leg)", { want: "opp" });
    await sidedRow("RT8b.sided", B);
    await expectLand("RT9.cy-open-short", [B.tr(cy, false, 3n * U)], [cy.kp], "cy sells 3 (LP_L long 3)");
    await runExit("RT10.short-exit-own-side-LP_S", B, cy, "cy's full exit: opposite book LP_L long 3 takes it by mode 1", { want: "opp" });
    await sidedRow("RT11.sided-end", B); await conservation("RT.conservation"); });

  // ============ OO: v7 flags bit 2 (own-side only): the holder's exit never touches the opposite book
  await section("OO", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), bob = await mkTaker(2_000_000_000n), cy = await mkTaker(2_000_000_000n);
    await expectLand("OO0.opens", [B.tr(al, true, 10n * U), B.tr(bob, false, 10n * U)], [al.kp, bob.kp], "alice buys 10 (LP_S short 10), bob sells 10 (LP_L long 10)");
    const ownIx = (t: Taker, buys: boolean, qty: bigint, ro = true) => rc.trade(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, ...B.books, rcPda: B.PDA, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty, reduceOnly: ro, ownOnly: true });
    const a = await attempt([ownIx(al, false, 3n * U)], [al.kp]); await routeRow("OO1.own-only-partial", a, { opp: false, book: 1 }, "alice sells 3 with flags 5 (reduce-only + own-side only) while LP_S could take it by mode 1");
    await runExit("OO2.own-only-full-exit", B, al, "alice's full exit with ownOnly", { want: "own", extra: { ownOnly: true } });
    await expectFail("OO3.own-only-opening-refused", [ownIx(cy, true, U, false)], [cy.kp], RERR.badParams, "flags 4 on an opening order (nothing to hand off)");
    const lift = rc.trade(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, ...B.books, rcPda: B.PDA, takerPortfolio: bob.pfl, takerOwner: bob.kp.publicKey, takerBuys: true, qty: 1n, lift: true });
    await expectFail("OO4.lift-bit-refused", [lift], [bob.kp], RERR.badParams, "flags 2 (the removed v5 LIFT)");
    await sidedRow("OO5.sided", B); });

  // ============ LG: v7 (4) min leg. RC fills leave the taker's leg 0 or >= 1000 raw; a partial leaving 0 < raw < 1000 is 1034;
  // close-all is always admitted
  await section("LG", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), t2 = await mkTaker(500_000_000n), t3 = await mkTaker(500_000_000n);
    await expectLand("LG0.alice-long-10", [B.tr(al, true, 10n * U)], [al.kp], "alice buys 10");
    await expectFail("LG1.open-below-min", [B.tr(t2, true, 500n)], [t2.kp], RERR.legMin, "a fresh taker opens 500 atoms (raw 500 < 1000)");
    await expectFail("LG2.partial-leaves-dust", [B.tr(al, false, 10n * U - 500n)], [al.kp], RERR.legMin, "alice sells all but 500 atoms (would leave raw 500)");
    await expectFail("LG2b.reduce-only-partial-leaves-dust", [B.trRO(al, false, 10n * U - 999n)], [al.kp], RERR.legMin, "reduce-only: all but 999 atoms");
    await expectLand("LG3.partial-leaves-1000", [B.tr(al, false, 10n * U - 1000n)], [al.kp], "alice sells all but 1000 atoms (raw 1000 = RAW_MIN)");
    await expectLand("LG4.open-at-min", [B.tr(t3, false, 1000n)], [t3.kp], "a fresh taker opens exactly 1000 atoms short");
    await runExit("LG5.close-all-min-leg", B, al, "alice's close-all of her 1000-raw leg");
    await runExit("LG6.close-all-t3", B, t3, "t3's close-all of 1000 atoms"); });

  // ============ BI: v7 (6) per-book IM rule with a stress pad gates OPENS only (1035); the RC does not gate exits by it
  await section("BI", async () => { const B = await mkBook({ lpCap: 5_060_000_000n, capS: 60_000_000n }); const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n);
    await expectFail("BI1.open-over-book-im", [B.tr(al, true, 10n * U)], [al.kp], RERR.bookIm, "alice buys 10 ($1000): LP_S has 60 USDC < IM 5% + fee + pad 5% of the short side it could receive");
    await expectLand("BI2.open-within-book-im", [B.tr(al, true, 4n * U)], [al.kp], "alice buys 4 ($400): within LP_S's 60 USDC");
    await expectFail("BI3.second-open-over", [B.tr(bo, true, 3n * U)], [bo.kp], RERR.bookIm, "bob buys 3 more: LP_S would carry 7 units");
    await runExit("BI4.exit-not-gated", B, al, "alice's full exit (mode 1 against LP_S)");
    const x = await B.st(); info("BI5.after", `${await bookStr(B)}; ${lpStr(x)}`); });

  // ============ PD: the pad covers a mark move up to padBps; a move past it leaves the receiving book under IM: Core refuses the
  // hand-off (107/108) until anyone deposits into that book (stated residual R1)
  const padRow = async (id: string, pad: bigint, move: bigint, wantLand: boolean) => { const B = await mkBook({ d: { padBps: pad } });
    const al = await mkTaker(2_000_000_000n), pl = await mkTaker(2_000_000_000n), ps = await mkTaker(2_000_000_000n), al2 = await mkTaker(2_000_000_000n);
    await expectLand(`${id}0.alice-long-10`, [B.tr(al, true, 10n * U)], [al.kp], "alice buys 10 (LP_S short 10; her record covers it)");
    await expectLand(`${id}0b.al2-long-5`, [B.tr(al2, true, 5n * U)], [al2.kp], "al2 buys 5 (LP_S short 15)");
    await expectLand(`${id}1.p2p-pair`, [B.p2p(pl, ps, 15n * U)], [pl.kp, ps.kp], "a P2P pair pl long / ps short 15");
    await expectLand(`${id}2.p2p-long-closes-into-LP_S`, [B.tr(pl, false, 15n * U)], [pl.kp], "pl sells 15 through the RC: mode 1 against LP_S (W does not grow); LP_S flat");
    // LP_L (flat) withdraws down to the lock: the per-book rule keeps IM + fee + pad of the long side it may receive (alice's 10)
    let lo = 0n, hi = (await B.st()).bl.f.capital, code: number | null = null;
    while (hi - lo > 1_000n) { const mid = (lo + hi) / 2n; if (await simOk(await B.lpw(mid, "L"), [lpAuth])) lo = mid; else hi = mid; }
    const last = await attempt(await B.lpw(hi, "L"), [lpAuth]); code = last.code;
    check(`${id}3.withdraw-lock-1029`, !last.landed && code === RERR.oiLock, `LP_L withdraws ${fx(hi)} (over the lock): ${last.landed ? "LANDED" : "refused " + code} (want 1029)`);
    await expectLand(`${id}3b.withdraw-to-lock`, await B.lpw(lo, "L"), [lpAuth], `LP_L withdraws ${fx(lo)} (to the lock); LP_L capital now ${fx((await B.st()).bl.f.capital - lo)}`);
    const x0 = await B.st(); const pushes = await pushTo(B.MK, (x0.mark * (10_000n + move)) / 10_000n);
    await runExit(`${id}4a.al2-exit`, B, al2, `mark +${move} bps in ${pushes} updates, pad ${pad} bps: al2's full exit (5) into LP_L`, { want: "own", extra: { cure: undefined } });
    const b0 = await B.bm(); info(`${id}4b.books`, `LP_L settled ${fx(b0.L.eq)} rule ${fx(b0.L.req)} (no pad ${fx(b0.L.req0)}); LP_S settled ${fx(b0.S.eq)} rule ${fx(b0.S.req)}`);
    // r8 #7: past the pad, v6 (one LP, no per-book rule, no op 14) is a different structure, not a behaviour to compare
    if (V6 && !wantLand) { info(`${id}4.v6`, "[v7 structure; not a v6 behaviour row] the past-pad / Rebalance rows need two books and op 14"); await conservation(`${id}7.conservation`); return; }
    await runExit(`${id}4.${wantLand ? "pad-covers" : "past-pad-refused"}`, B, al, `alice's full exit into LP_L with NO cure step`, { want: "own", extra: { cure: undefined }, ...(wantLand ? {} : { refusedWith: [107, 108] }) });
    if (!wantLand) {
      // v7b (council lean-risk-r8 #3): the cure is the LP's other book (RC Rebalance, permissionless, in the holder's own exit tx), not a gift
      const r = await runExit(`${id}5.exit-with-rebalance-one-tx`, B, al, "alice's client exit: RefreshLeg + RC Rebalance LP_S->LP_L + hand-off, one tx, signed by alice alone, no deposit", { want: "own" });
      const ev = r?.a.landed ? (await rcLogs(r.a.sig)).rebal : null;
      check(`${id}5b.rebalance-was-the-cure`, !!ev && ev.amount > 0n && ev.srcLong === false, `rebalance event ${ev ? `${fx(ev.amount)} from LP_S (LP_L settled ${fx(ev.eqDst)} before)` : "none"}`);
      { // the rule counts the buyer fee on the book's whole side, so the hand-off's own fee leaves LP_L that fee under its rule:
        // a stranger may top that up (moves at most the fee), then nothing is left to cure
        const b6 = await B.bm(); const fee6 = b6.L.req > b6.L.eq ? b6.L.req - b6.L.eq : 0n;
        const a6 = await attempt(await B.rebalIx("S", MAXQ), []); const e6 = a6.landed ? (await rcLogs(a6.sig)).rebal : null;
        check(`${id}6a.fee-top-up`, fee6 === 0n ? !a6.landed : (a6.landed && e6?.amount === fee6), `after the exit LP_L is ${fx(fee6)} under its rule (the hand-off fee it paid); a stranger asks u64::MAX: ${a6.landed ? `moved ${fx(e6?.amount ?? 0n)}` : "refused " + a6.code}`); }
      await expectFail(`${id}6.nothing-left-to-cure`, await B.rebalIx("S", 1_000_000n), [], RERR.rebalance, "a stranger's Rebalance LP_S->LP_L once LP_L passes its rule again");
      await conservation(`${id}7.conservation`);
    } };
  await section("PD", async () => { await padRow("PD", 500n, 200n, true); });
  // v7b: pad 0 is no longer admitted (PAD_MIN 100): the residual run uses the smallest pad and a move past it (records-only LP_L
  // passes its rule up to a rise of pad/(im + fee) = 100/510 = 19.6%)
  await section("PR", async () => { await padRow("PR", 100n, 2500n, false); });

  // ============ IB: v7 op 12 InitBook (once, anyone) and the removed ops 8-11
  await section("IB", async () => { const B = await mkBook(); const z = await newAcct(P, PORTFOLIO_SIZE);
    await expectFail("IB1.second-init-book", [z.ix, rc.initBook(RP, { cfg: B.CFG, percolator: P, dex: DEX, lpShort: z.kp.publicKey, rcPda: B.PDA })], [z.kp], RERR.bookMismatch, "a second InitBook on a cfg that has LP_S");
    const z2 = await newAcct(P, PORTFOLIO_SIZE); const a8 = await attempt([z2.ix, rc.initReserve(RP, { cfg: B.CFG, percolator: P, dex: DEX, reserve: z2.kp.publicKey, rcPda: B.PDA })], [z2.kp]);
    check("IB2.op8-removed", !a8.landed, `v6 InitReserve (op 8): ${a8.landed ? "LANDED" : "refused " + a8.code} (v7 removed reserves ops 8-11)`);
    for (const op of [9, 10, 11]) { const ix = new TransactionInstruction({ programId: RP, data: Buffer.alloc(32, 0).fill(op, 0, 1), keys: [{ pubkey: B.CFG, isSigner: false, isWritable: true }] });
      const a = await attempt([ix], []); check(`IB3.op${op}-removed`, !a.landed, `op ${op}: ${a.landed ? "LANDED" : "refused " + a.code}`); }
    // a cfg created without InitBook: every Trade is refused until LP_S exists
    const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [PDA, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: B.MK, lpPortfolio: lp.kp.publicKey, rcPda: PDA, bump, dials: dials(), v6: V6 })], [cfg.kp, lp.kp]);
    const t = await mkTaker(1_000_000_000n); const q = await mkTaker(1_000_000n); // q: a real Core portfolio, not the cfg's LP_S
    const a = await attempt([rc.trade(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, market: B.MK, lpPortfolio: lp.kp.publicKey, lpShort: q.pfl, rcPda: PDA, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: true, qty: U })], [t.kp]);
    check("IB4.trade-before-init-book", !a.landed && a.code === RERR.bindMismatch, `Trade naming a Core portfolio as LP_S before InitBook: ${a.landed ? "LANDED" : "refused " + a.code} (want 1021)`);
    const a2 = await attempt([rc.initBook(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, lpShort: lp.kp.publicKey, rcPda: PDA })], []);
    check("IB5.init-book-same-as-LP_L", !a2.landed && a2.code === RERR.bookMismatch, `InitBook with LP_S = LP_L: ${a2.landed ? "LANDED" : "refused " + a2.code} (want 1033)`); });

  // ============ AX: ADL of a book and of holders >= 1000 raw (council r3 AD construction on two books): a bankrupt short is
  // liquidated, the long side is ADL'd (LP_L, alice, eve); every holder's full exit lands, each alone, in one tx
  const adlBook = async (id: string, o: { mkt?: Partial<typeof params> } = {}) => { const B = await mkBook({ mkt: o.mkt });
    const bob = await mkTaker(10_000_000_000n), al = await mkTaker(10_000_000_000n), eve = await mkTaker(1_000_000_000n), vic = await mkTaker(1_000_000_000n);
    const donor = await tokFor(funder.publicKey, 1_000_000_000n), liqTok = await tokFor(funder.publicKey);
    await send([B.tr(bob, false, 80n * U)], [bob.kp]); await send([B.tr(al, true, 60n * U)], [al.kp]);
    await send([B.tr(eve, true, 5n * U)], [eve.kp]); await send([B.tr(vic, false, 10n * U)], [vic.kp]);
    await levUp(B, vic, 6n * U);
    await send([depositBuffer(P, V, { market: B.MK, depositor: funder.publicKey, sourceToken: donor, amount: 300_000_000n })], []);
    const x0 = await B.st(); const pushes = await pushDir(B.MK, (x0.mark * 108n) / 100n);
    await send([liquidate(P, V, { market: B.MK, portfolio: vic.pfl, liquidatorToken: liqTok, mode: 0 })], []);
    await send([B.sync(vic)], []); await fresh(B.MK);
    const m = parseMarket(await acct(B.MK));
    info(`${id}.adl`, `mark +8% in ${pushes} updates, bankrupt short liquidated: long oi ${m.oiLong} raw ${m.rawBasisLong}; ${await bookStr(B)}; bob cap ${await capOf(B.MK, bob.pfl)}, alice cap ${await capOf(B.MK, al.pfl)} raw ${(await legOf(al.pfl))?.rawBasis}`);
    return { B, bob, al, eve, liqTok }; };
  await section("AX", async () => { const { B, bob, al, eve } = await adlBook("AX");
    check("AX1.long-side-adl", (() => true)(), "state built");
    await runExit("AX2.adl-long-holder-exit", B, al, "alice (ADL'd long, raw >= 1000) full exit");
    await runExit("AX3.short-holder-exit", B, bob, "bob (RC short 80) full exit after the ADL");
    await runExit("AX4.small-adl-long-exit", B, eve, "eve (ADL'd long 5) full exit");
    await sidedRow("AX5.sided", B); await conservation("AX.conservation"); });

  // ============ OS: opposite-book shaping. The short side is ADL'd (a bankrupt P2P long liquidated); alice reduces by q chosen so
  // that a mode 1 against LP_S would leave LP_S 1 raw of close-cap-0 dust (Core 103). The RC's exact simulation sees it and
  // hands alice's q into LP_L instead; the Net crank then skips the 103 size and lands one atom less
  await section("OS", async () => { const B = await mkBook(); const al = await mkTaker(10_000_000_000n), vic = await mkTaker(1_000_000_000n), mS = await mkTaker(10_000_000_000n);
    const donor = await tokFor(funder.publicKey, 1_000_000_000n), liqTok = await tokFor(funder.publicKey);
    await expectLand("OS0.alice-long-50", [B.tr(al, true, 50n * U)], [al.kp], "alice buys 50 (LP_S short 50)");
    await expectLand("OS0b.p2p-long-vic", [B.p2p(vic, mS, 10n * U)], [vic.kp, mS.kp], "vic P2P long 10 / mS P2P short 10");
    await levUp(B, vic, 6n * U);
    await send([depositBuffer(P, V, { market: B.MK, depositor: funder.publicKey, sourceToken: donor, amount: 300_000_000n })], []);
    const x0 = await B.st(); const pushes = await pushDir(B.MK, (x0.mark * 92n) / 100n);
    await send([liquidate(P, V, { market: B.MK, portfolio: vic.pfl, liquidatorToken: liqTok, mode: 0 })], []); await fresh(B.MK);
    let m = parseMarket(await acct(B.MK)); info("OS1.adl", `mark -8% in ${pushes} updates, bankrupt P2P long liquidated: short oi ${m.oiShort} raw ${m.rawBasisShort}; ${await bookStr(B)}`);
    // q: Core's proportional burn of LP_S (ceil(q·rawS/oiS), K:514) leaves exactly 1 raw. If no q exists at this (oi, raw), an
    // attacker shapes LP_S with RC buys (opens of >= 1000 atoms: LP_S short += floor(a·rawS/oiS)) until one does
    const att = await mkTaker(2_000_000_000n); let q = 0n, lS: any, RS = 0n, capOpp = 0n, capA = 0n, alRaw = 0n, buys = 0n;
    for (let k = 0n; k < 40n && !q; k++) {
      if (k > 0n) { await send([B.tr(att, true, 1000n + k)], [att.kp]); buys += 1000n + k; }
      m = parseMarket(await acct(B.MK)); lS = await legIn(B.LS, B.MK); RS = lS?.rawBasis ?? 0n;
      capOpp = await capOf(B.MK, B.LS); capA = await capOf(B.MK, al.pfl); alRaw = (await legOf(al.pfl))!.rawBasis;
      const g = ((RS - 1n) * m.oiShort) / m.rawBasisShort;
      for (let c = g - 3n; c <= g + 3n; c++) if (c > 0n && c <= capOpp && c <= capA && alRaw - c >= 1000n && (c * m.rawBasisShort + m.oiShort - 1n) / m.oiShort === RS - 1n) { q = c; break; } }
    info("OS1b.attacker-shapes-LP_S", `attacker RC buys ${buys} atoms in total; LP_S short raw ${RS} cap ${capOpp}; short oi ${m.oiShort} raw ${m.rawBasisShort}`);
    if (!q) { check("OS2.shape", false, `no q (LP_S raw ${RS}, cap ${capOpp}, alice cap ${capA})`); return; }
    const s0 = rp.simFrom(m, await legOf(al.pfl), lS); const mdl = rp.rcRoute(s0, q, false); const w1 = { ...s0, t: { ...s0.t }, lp: { ...s0.lp } };
    const e1 = rp.m1(w1, "t", "lp", q);
    check("OS2.shaped", e1 === 103 && !mdl.opp, `alice sells ${q} (cap ${capA}) with LP_S cap ${capOpp}: model mode 1 vs LP_S ${e1 === null ? "lands" : "refused " + e1} (want 103: LP_S would keep 1 raw of cap 0); client route ${mdl.opp ? "opposite" : "own-side"}`);
    const a = await attempt([B.tr(al, false, q)], [al.kp]); await routeRow("OS3.sim-guard-own-side", a, { opp: false, book: 1 }, `alice sells ${q}: the RC's simulation refuses the mode 1, her q is handed into LP_L`);
    check("OS3b.alice-left", (await legOf(al.pfl))?.rawBasis === alRaw - q, `alice raw ${(await legOf(al.pfl))?.rawBasis} (want ${alRaw - q}); ${await bookStr(B)}`);
    const cL = await capOf(B.MK, B.LP), cS = await capOf(B.MK, B.LS); const n = await attempt([B.netIx()], []); const lg = n.landed ? (await rcLogs(n.sig)).net : null;
    structural("OS4.net-skips-103-size", n.landed && !!lg && lg.landed && lg.qty < (cL < cS ? cL : cS) && lg.qty > 0n, `Net with caps LP_L ${cL} / LP_S ${cS}: ${n.landed ? `landed qty ${lg?.qty} (the full ${cL < cS ? cL : cS} would leave a dust book: Core 103)` : "REFUSED " + n.code}; ${await bookStr(B)}`);
    await runExit("OS5.alice-full-exit", B, al, "alice's full exit after the shaping");
    await sidedRow("OS6.sided", B); await conservation("OS.conservation"); });

  // ============ ST: stale oracle. The client winds the market down (permissionless) and clears the holder's own leg; in WindDown
  // an RC reduce-only close-all is a hand-off (no fresh oracle needed)
  await section("ST", async () => { const B = await mkBook({ mkt: { maxStaleness: 150n } }); const al = await mkTaker(2_000_000_000n), bob = await mkTaker(2_000_000_000n), cy = await mkTaker(2_000_000_000n);
    await expectLand("ST0.opens", [B.tr(al, true, 10n * U), B.tr(bob, false, 4n * U), B.tr(cy, false, 3n * U)], [al.kp, bob.kp, cy.kp], "alice buys 10, bob sells 4, cy sells 3");
    await waitSlots(160n);
    await runExit("ST1.stale-client-exit", B, bob, "oracle stale (ACTIVE): bob's client exit = StartWindDown + ClearDeadLeg(own) + SyncRec", { want: "clear" });
    const a = await attempt([B.trRO(al, false, MAXQ)], [al.kp]); await routeRow("ST2.winddown-close-all", a, { opp: true, book: 2 }, "WindDown: alice's reduce-only close-all");
    check("ST2b.alice-flat", !(await legIn(al.pfl, B.MK)), `alice ${legStr(await legIn(al.pfl, B.MK))}`);
    await runExit("ST3.winddown-client-exit", B, cy, "WindDown: cy's client exit (ClearDeadLeg own leg + SyncRec)", { want: "clear" }); });

  // ============ VC: council lean-risk-r7 veto check (~/percolator-ops/ledger/council/2026-12-15-lean-risk-r7/veto-check), ported:
  // the same attacker-only actions (RC open that shapes the RC's exposure to 1 atom long, Net, a P2P pair at maxOi, a thin short
  // liquidated with the ADL and the refill to maxOi in ONE tx). Then bob (RC short 80, record covers the leg) exits ALONE.
  await section("VC", async () => {
    const M = 40_000n * U, MAXOI = 50_000n * U;
    const B = await mkBook({ mkt: { maxOi: MAXOI } });
    const bob = await mkTaker(10_000_000_000n), sh = await mkTaker(10_000_000_000n), al = await mkTaker(1_000_000_000n), vic = await mkTaker(1_000_000_000n);
    await expectLand("VC0.bob-rc-short-80", [B.tr(bob, false, 80n * U)], [bob.kp], "honest bob sells 80 units to the RC");
    await expectLand("VC0c.al-long-5", [B.tr(al, true, 5n * U)], [al.kp], "honest al buys 5"); await expectLand("VC0d.vic-short-5", [B.tr(vic, false, 5n * U)], [vic.kp], "honest vic sells 5");
    await expectLand("VC0b.attacker-shapes", [B.tr(sh, true, 80n * U - 1n)], [sh.kp], "attacker sh buys 80U-1 through the RC: the RC's net exposure is 1 atom long");
    if (!V6) { const a = await attempt([B.netIx()], []); info("VC0e.attacker-net", `attacker cranks Net (op 13): ${a.landed ? JSON.stringify((await rcLogs(a.sig)).net, big) : "refused " + a.code}; ${await bookStr(B)}`); }
    const mL = await mkTaker(1_000_000_000_000n), mS = await mkTaker(300_000_000_000n), mA = await mkTaker(1_000_000_000_000n), mB = await mkTaker(1_000_000_000_000n); const BUF = 100_000n * U;
    await expectLand("VC1.attacker-p2p-pair", [B.p2p(mL, mS, M)], [mL.kp, mS.kp], `attacker P2P pair ${fx(M)} (mL long / mS short)`);
    const wd = await levUp(B, mS, 1n * U); info("VC1b.thin-short", `mS withdrew ${fx(wd)} down to Core IM + 1 USDC`);
    const donor = await tokFor(funder.publicKey, BUF), liqTok = await tokFor(funder.publicKey);
    await send([depositBuffer(P, V, { market: B.MK, depositor: funder.publicKey, sourceToken: donor, amount: BUF })], []);
    const x0 = await B.st(); const pushes = await pushDir(B.MK, (x0.mark * 106n) / 100n);
    const m0 = parseMarket(await acct(B.MK)); const pumpPred = MAXOI - (m0.oiLong - M);
    const atom = await attempt([liquidate(P, V, { market: B.MK, portfolio: mS.pfl, liquidatorToken: liqTok, mode: 0 }), B.p2p(mA, mB, pumpPred)], [mA.kp, mB.kp]);
    info("VC2.atomic-liq+refill", `mark +6% in ${pushes} updates; ONE tx [Liquidate mS mode 0, attacker P2P pair ${fx(pumpPred)}]: ${atom.landed ? "landed" : "refused " + atom.code}`);
    if (!atom.landed) { await expectLand("VC2.seq-liquidate", [liquidate(P, V, { market: B.MK, portfolio: mS.pfl, liquidatorToken: liqTok, mode: 0 })], [], "sequential: Liquidate mS");
      await fresh(B.MK); const mm = parseMarket(await acct(B.MK)); await expectLand("VC2.seq-refill", [B.p2p(mA, mB, MAXOI - mm.oiLong)], [mA.kp, mB.kp], "sequential: refill to maxOi"); }
    await fresh(B.MK);
    const m = parseMarket(await acct(B.MK));
    check("VC3.state", m.status === 0 && m.oiLong === MAXOI && m.oiShort === MAXOI && m.oiLong < m.rawBasisLong,
      `status ${m.status} (ACTIVE); oiLong ${m.oiLong} oiShort ${m.oiShort} = maxOi ${MAXOI}; long side ADL'd (raw ${m.rawBasisLong}); ${await bookStr(B)}; bob short cap ${await capOf(B.MK, bob.pfl)} record ${(await B.rec(bob))?.mag}; mark ${m.markPrice}`);
    // the r7 escapes that were refused on v6, now: bob's partials and his client exit, alone
    for (const q of [1n, 1000n, 1n * U]) { const a = await attempt([B.trRO(bob, true, q)], [bob.kp]); info(`VC4.partial-${q}`, `reduce-only partial ${q} atoms: ${a.landed ? "LANDED" : "refused " + a.code}; bob raw ${(await legOf(bob.pfl))?.rawBasis}`); }
    await runExit("VC5.bob-solo-exit", B, bob, "bob's full exit, alone, one tx, at maxOi after the ADL [r7 veto V1]");
    await runExit("VC6.al-exit", B, al, "al (ADL'd long 5) full exit"); await runExit("VC7.vic-exit", B, vic, "vic (short 5) full exit");
    await runExit("VC8.attacker-sh-exit", B, sh, "attacker sh (RC long) full exit");
    await sidedRow("VC9.sided", B); await conservation("VC.conservation"); });

  // ======================================================================================================================
  // v7b (council lean-risk-r8, lane lean-risk-v7b). Every row below is RED on the v7 ELF 6dd446ba unless marked "(same on v7)".
  // ======================================================================================================================
  // ============ ATK: council r8 Attacker (attacker-evidence/atk-section.ts) ported. LP_L holds a big long from an outsider's RC
  // shorts, the LP keeps most capital in LP_S and LP_L at its per-book lock, mark -7% (pad 500): LP_L is under IM, not liquidatable.
  // v7b: Net may not strip the route-1 exit (1035), and the own-side exit is cured from LP_S in the holder's own tx.
  await section("ATK", async () => { const B = await mkBook({ lpCap: 60_000_000_000n, capS: 50_000_000_000n });
    const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), sh = await mkTaker(40_000_000_000n); const liqTok = await tokFor(funder.publicKey);
    await expectLand("ATK0.alice-long-2", [B.tr(al, true, 2n * U)], [al.kp], "alice buys 2 through the RC (LP_S short 2, record 2)");
    await expectLand("ATK0b.bo-long-2", [B.tr(bo, true, 2n * U)], [bo.kp], "bo buys 2 through the RC (LP_S short 4)");
    let ok = false; for (const q of [300n, 200n, 100n, 50n]) { const a = await attempt([B.tr(sh, false, q * U)], [sh.kp]); info("ATK1.try", `outsider sh sells ${q} via RC: ${a.landed ? "landed" : "refused " + a.code}`); if (a.landed) { ok = true; break; } }
    check("ATK1.outsider-short-open", ok, `outsider sh opened short via RC (same on v7); ${await bookStr(B)}`);
    let lo = 0n, hi = (await B.st()).bl.f.capital;
    while (hi - lo > 1_000_000n) { const mid = (lo + hi) / 2n; if (await simOk(await B.lpw(mid, "L"), [lpAuth])) lo = mid; else hi = mid; }
    await expectLand("ATK2.lp-withdraws-LP_L-to-lock", await B.lpw(lo, "L"), [lpAuth], `LP_L withdraws ${fx(lo)} (to the per-book lock; LP_S keeps its capital) (same on v7)`);
    let x = await B.st(); info("ATK2.state", `${await bookStr(B)}; C_L ${fx(x.bl.C)} C_S ${fx(x.bs.C)}; ${lpStr(x)}`);
    const pushes = await pushDir(B.MK, (x.mark * 9_300n) / 10_000n); await fresh(B.MK);
    x = await B.st(); const b0 = await B.bm(); info("ATK3.after-drop", `mark ${x.mark} (-7% in ${pushes} updates, pad 500); LP_L stored ${fx(x.bl.C)} settled ${fx(b0.L.eq)} rule ${fx(b0.L.req)} (no pad ${fx(b0.L.req0)}); LP_S settled ${fx(b0.S.eq)}; ${await bookStr(B)}`);
    { const r = await B.exitOf(al); const s = await simOk(r.ixs, [al.kp]); const tr = r.steps.find((y) => y.op === "trade") as any;
      check("ATK4.pre-net-exit-would-land", s && !!tr?.opp, `before Net: alice's client exit [${r.desc.join(" + ")}]: simulate ${s ? "LANDS" : "refused"} (route 1 vs LP_S) (same on v7)`); }
    { const a = await attempt([B.netIx()], []); check("ATK5.outsider-net-refused-1035", !a.landed && a.code === RERR.bookIm, `outsider Net while LP_L is under its rule: ${a.landed ? "LANDED (strips route 1)" : "refused " + a.code} (want 1035); ${await bookStr(B)}`); }
    await runExit("ATK6.alice-exit-lands", B, al, "after the outsider's Net attempt: alice's full exit");
    { const a = await attempt([liquidate(P, V, { market: B.MK, portfolio: B.LP, liquidatorToken: liqTok, mode: 0 })], []); check("ATK7.lp_l-not-liquidatable", !a.landed && a.code === 116, `permissionless Liquidate of LP_L (MM < equity < IM): ${a.landed ? "LANDED" : "refused " + a.code} (Core 116; same on v7)`); }
    await runExit("ATK8.bo-own-side-no-cure-refused", B, bo, "bo's own-side exit (flags bit 2) with NO cure step (Core: LP_L under IM; same on v7)", { want: "own", refusedWith: [107, 108], extra: { ownOnly: true, cure: undefined } });
    const tb0 = await tokBal(bo.tok);
    const r9 = await runExit("ATK9.bo-own-side-cured-one-tx", B, bo, "bo's own-side exit with the client's cure (RefreshLeg LP_S + RC Rebalance LP_S->LP_L + hand-off), one tx, bo signs alone", { want: "own", extra: { ownOnly: true } });
    const ev = r9?.a.landed ? (await rcLogs(r9.a.sig)).rebal : null; const tb1 = await tokBal(bo.tok);
    check("ATK9b.no-gift", !!ev && ev.amount > 0n && tb1 === tb0, `cure = ${ev ? fx(ev.amount) : "none"} USDC of the LP's own LP_S capital; bo's token balance ${tb0} -> ${tb1} (was a 444.95 USDC gift on v7)`);
    const b1 = await B.bm(); info("ATK9c.books", `LP_L settled ${fx(b1.L.eq)} rule ${fx(b1.L.req)}; LP_S settled ${fx(b1.S.eq)} rule ${fx(b1.S.req)}`);
    await sidedRow("ATK10.sided", B); await conservation("ATK.conservation"); });

  // ============ SE: council r8 Risk (risk-evidence/risk-stale-e2e.ts) ported. LP_S short 10 after Net, mark +12%: LP_S's STORED
  // capital still passes the rule, its settled equity does not. v7b reads the settled equity of both books.
  await section("SE", async () => { const B = await mkBook({ capS: 320_000_000n });
    const T = await mkTaker(2_000_000_000n), H = await mkTaker(2_000_000_000n), O = await mkTaker(2_000_000_000n);
    await expectLand("SE0.T-long-20", [B.tr(T, true, 20n * U)], [T.kp], "T buys 20 through the RC (LP_S short 20, rcL 20) (same on v7)");
    await expectLand("SE1.H-short-10", [B.tr(H, false, 10n * U)], [H.kp], "H sells 10 through the RC (LP_L long 10, rcS 10) (same on v7)");
    const n = await attempt([B.netIx()], []); check("SE2.net", n.landed, `Net with both books inside their rule: ${n.landed ? "landed" : "refused " + n.code}; ${await bookStr(B)} (same on v7)`);
    const x0 = await B.st(); const pushes = await pushTo(B.MK, (x0.mark * 11_200n) / 10_000n);
    const x1 = await B.st(); const b1 = await B.bm();
    info("SE3.mark", `mark ${x0.mark} -> ${x1.mark} in ${pushes} updates; LP_S stored ${fx(x1.bs.C)}, settled ${fx(b1.S.eq)}, rule ${fx(b1.S.req)}`);
    const wd = (amt: bigint) => rc.lpWithdraw(RP, { cfg: B.CFG, percolator: P, dex: DEX, lpPortfolio: B.LP, otherBook: B.LS, rcPda: B.PDA, lpAuth: lpAuth.publicKey, destTok: lpAuthTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: B.MK, amount: amt });
    await expectFail("SE4.withdraw-stale-other-book-refused", [wd(U)], [lpAuth], RERR.oiLock, "LpWithdraw 1 USDC from the flat LP_L while LP_S (not settled since the move) is under its rule [v7: admitted on stored equity]");
    await expectFail("SE5.open-stale-book-refused", [B.tr(O, false, 3n * U)], [O.kp], RERR.bookIm, "outsider O sells 3 (rcS grows, LP_S must take it) [v7: admitted on stored equity]");
    await expectFail("SE6.same-after-refresh", [B.rf({ pfl: B.LS }), B.tr(O, false, 3n * U)], [O.kp], RERR.bookIm, "the same open after a RefreshLeg of LP_S in the same tx (stored == settled) (same on v7)");
    const a = await attempt(await B.rebalIx("L", MAXQ), []); const ev = a.landed ? (await rcLogs(a.sig)).rebal : null; const b2 = await B.bm();
    check("SE7.anyone-cures-LP_S", a.landed && !!ev && b2.S.eq >= b2.S.req, `a stranger's Rebalance LP_L->LP_S: ${a.landed ? `moved ${fx(ev?.amount ?? 0n)}; LP_S settled ${fx(b2.S.eq)} >= rule ${fx(b2.S.req)}` : "refused " + a.code}`);
    await runExit("SE8.H-exit", B, H, "H's full exit (short, own-side LP_S)");
    await conservation("SE9.conservation"); });

  // ============ RB: v7b op 14 Rebalance admission (rebalAmt / rebalOk / escrow / book binding)
  await section("RB", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), bo = await mkTaker(2_000_000_000n), stranger = Keypair.generate();
    await expectLand("RB0.opens", [B.tr(al, true, 10n * U), B.tr(bo, false, 10n * U)], [al.kp, bo.kp], "alice buys 10 (LP_S short 10), bo sells 10 (LP_L long 10)");
    await expectFail("RB1.nothing-to-cure", await B.rebalIx("L", 1_000_000_000n, { caller: stranger.publicKey }), [], RERR.rebalance, "a stranger moves 1000 USDC LP_L->LP_S while LP_S passes its rule");
    const a2 = await attempt(await B.rebalIx("L", 1_000_000_000n, { lp: true }), [lpAuth]); const e2 = a2.landed ? (await rcLogs(a2.sig)).rebal : null;
    check("RB2.lp-moves-freely", a2.landed && e2?.amount === 1_000_000_000n, `the LP authority moves 1000 USDC LP_L->LP_S (no deficit needed): ${a2.landed ? `moved ${fx(e2?.amount ?? 0n)}` : "refused " + a2.code}`);
    const b = await B.bm(); const over = b.L.eq - b.L.req + 1_000_000n;
    await expectFail("RB2b.lp-key-unsigned-is-a-stranger", await B.rebalIx("L", 1_000_000_000n, { caller: lpAuth.publicKey }), [], RERR.rebalance, "the LP authority's key as caller WITHOUT its signature moves 1000 USDC LP_L->LP_S while LP_S passes its rule (treated as a stranger)");
    await expectFail("RB3.lp-may-not-break-source", await B.rebalIx("L", over, { lp: true }), [lpAuth], RERR.rebalance, `the LP authority moves ${fx(over)} (1 USDC more than LP_L's surplus over its rule)`);
    const bad = await tokFor(funder.publicKey);
    await expectFail("RB4.escrow-not-rcPda", await B.rebalIx("L", 1_000_000n, { lp: true, escrow: bad }), [lpAuth], RERR.badPda, "escrow token account whose authority is not rcPda");
    const foreign = await mkTaker(10_000_000n);
    { const ixs = await B.rebalIx("L", 1_000_000n, { lp: true }); const k = ixs[ixs.length - 1]; k.keys[5] = { pubkey: foreign.pfl, isSigner: false, isWritable: true };
      await expectFail("RB5.dst-not-a-book", ixs, [lpAuth], RERR.bindMismatch, "a Core portfolio that is not the cfg's other book as destination"); }
    // the deficit cap: LP_S at its lock, mark +6% (LP_S short 10 loses 60): LP_S under its rule; a stranger asks for everything
    let lo = 0n, hi = (await B.st()).bs.f.capital; while (hi - lo > 1_000n) { const mid = (lo + hi) / 2n; if (await simOk(await B.lpw(mid, "S"), [lpAuth])) lo = mid; else hi = mid; }
    await expectLand("RB6.lp-withdraws-LP_S-to-lock", await B.lpw(lo, "S"), [lpAuth], `LP_S withdraws ${fx(lo)} (to its lock)`);
    const x0 = await B.st(); const pushes = await pushTo(B.MK, (x0.mark * 10_600n) / 10_000n); const bb = await B.bm();
    const want = bb.S.req - bb.S.eq + bb.S.debt;
    const a7 = await attempt(await B.rebalIx("L", MAXQ, { caller: stranger.publicKey }), []); const e7 = a7.landed ? (await rcLogs(a7.sig)).rebal : null; const ba = await B.bm();
    check("RB7.stranger-moves-only-the-deficit", a7.landed && e7?.amount === want && ba.S.eq >= ba.S.req, `mark +6% in ${pushes} updates: LP_S settled ${fx(bb.S.eq)} < rule ${fx(bb.S.req)}; a stranger asks u64::MAX: ${a7.landed ? `moved ${fx(e7?.amount ?? 0n)} (deficit ${fx(want)}); LP_S now ${fx(ba.S.eq)} / ${fx(ba.S.req)}` : "refused " + a7.code}`);
    await expectFail("RB8.second-stranger-refused", await B.rebalIx("L", MAXQ, { caller: stranger.publicKey }), [], RERR.rebalance, "a second stranger call: nothing left to cure");
    await sidedRow("RB9.sided", B); await conservation("RB.conservation"); });

  // ============ T2: v7b Rebalance tier 2. LP_L (records only) is under its rule WITHOUT the pad (its covered exits get Core 107/108);
  // LP_S's surplus over its full rule is less than LP_L's need, its surplus over its no-pad rule is more: the cure may use LP_S's pad
  await section("T2", async () => { const pad = 100n; const B = await mkBook({ d: { padBps: pad, lambdaBps: 100_000n } }); const al = await mkTaker(2_000_000_000n);
    await expectLand("T20.alice-long-10", [B.tr(al, true, 10n * U)], [al.kp], "alice buys 10 (LP_S short 10, rcL 10; LP_L flat)");
    let lo = 0n, hi = (await B.st()).bl.f.capital; while (hi - lo > 1_000n) { const mid = (lo + hi) / 2n; if (await simOk(await B.lpw(mid, "L"), [lpAuth])) lo = mid; else hi = mid; }
    await expectLand("T21.LP_L-to-lock", await B.lpw(lo, "L"), [lpAuth], `LP_L withdraws ${fx(lo)} (to its lock)`);
    // LP_S target: after a +25% move (LP_S short 10 loses 250), its settled equity sits mid-way in [rule0 + d0, rule + d0)
    const m0 = parseMarket(await acct(B.MK)); const P1 = (m0.markPrice * 12_500n) / 10_000n; const mm = { ...m0, markPrice: P1 };
    const bmd = await B.bm(); const lossS = (10n * U * (P1 - m0.markPrice)) / U;
    const reqS1 = rc.bookReq(mm, false, bmd.S.w, pad), reqS01 = rc.bookReq(mm, false, bmd.S.w, 0n), reqL01 = rc.bookReq(mm, true, bmd.L.w, 0n);
    const d0 = reqL01 - bmd.L.eq; const targetS = lossS + reqS01 + d0 + (reqS1 - reqS01) / 2n;
    const cutS = bmd.S.eq - targetS;
    await expectLand("T22.LP_S-down", await B.lpw(cutS, "S"), [lpAuth], `LP_S withdraws ${fx(cutS)} (LP_S equity ${fx(bmd.S.eq)} -> ${fx(targetS)}; LP_L's no-pad need at +25% ${fx(d0)})`);
    const pushes = await pushTo(B.MK, P1); const b = await B.bm();
    const d = b.L.req0 - b.L.eq, t1 = b.S.eq > b.S.req ? b.S.eq - b.S.req : 0n, t2 = b.S.eq - b.S.req0;
    check("T23.state", b.L.eq < b.L.req0 && t1 < d && d <= t2, `mark +25% in ${pushes} updates: LP_L settled ${fx(b.L.eq)} < no-pad rule ${fx(b.L.req0)} (need ${fx(d)}); LP_S surplus over rule ${fx(t1)} < need <= over no-pad rule ${fx(t2)}`);
    const a = await attempt(await B.rebalIx("S", d), []); const ev = a.landed ? (await rcLogs(a.sig)).rebal : null; const b2 = await B.bm();
    check("T24.tier2-cure", a.landed && ev?.amount === d && b2.S.eq >= b2.S.req0 && b2.L.eq >= b2.L.req0, `a stranger moves LP_L's no-pad need ${fx(d)} from LP_S: ${a.landed ? `moved ${fx(ev?.amount ?? 0n)}; LP_S ${fx(b2.S.eq)} >= no-pad rule ${fx(b2.S.req0)} (rule ${fx(b2.S.req)}); LP_L ${fx(b2.L.eq)} >= ${fx(b2.L.req0)}` : "refused " + a.code}`);
    await runExit("T25.alice-own-side-exit", B, al, "alice's own-side exit (flags bit 2, no cure step) into the cured LP_L", { want: "own", extra: { ownOnly: true, cure: undefined } });
    await conservation("T2.conservation"); });

  // ============ WN: the exact V7-R1 window. Same book as T2, but LP_S is cut so that, after +25%, the two books together are 1 USDC
  // short of both no-pad rules (settled L + settled S = req0_L + req0_S - 1 USDC). The client's cure moves all LP_S may give (its
  // no-pad surplus) and the hand-off is still refused by Core; a 1 USDC deposit from anyone is the residual cure
  await section("WN", async () => { const pad = 100n; const B = await mkBook({ d: { padBps: pad, lambdaBps: 100_000n } }); const al = await mkTaker(2_000_000_000n);
    const gifter = Keypair.generate(); const gTok = await tokFor(gifter.publicKey, 10_000_000n);
    await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: gifter.publicKey, lamports: 10_000_000 })], []);
    await expectLand("WN0.alice-long-10", [B.tr(al, true, 10n * U)], [al.kp], "alice buys 10 (LP_S short 10, rcL 10; LP_L flat)");
    let lo = 0n, hi = (await B.st()).bl.f.capital; while (hi - lo > 1_000n) { const mid = (lo + hi) / 2n; if (await simOk(await B.lpw(mid, "L"), [lpAuth])) lo = mid; else hi = mid; }
    await expectLand("WN1.LP_L-to-lock", await B.lpw(lo, "L"), [lpAuth], `LP_L withdraws ${fx(lo)} (to its lock)`);
    const m0 = parseMarket(await acct(B.MK)); const P1 = (m0.markPrice * 12_500n) / 10_000n; const mm = { ...m0, markPrice: P1 };
    const bmd = await B.bm(); const lossS = (10n * U * (P1 - m0.markPrice)) / U;
    const reqS01 = rc.bookReq(mm, false, bmd.S.w, 0n), reqL01 = rc.bookReq(mm, true, bmd.L.w, 0n);
    const d0 = reqL01 - bmd.L.eq; const targetS = lossS + reqS01 + d0 - U; const cutS = bmd.S.eq - targetS;
    await expectLand("WN2.LP_S-down", await B.lpw(cutS, "S"), [lpAuth], `LP_S withdraws ${fx(cutS)} (LP_S equity -> ${fx(targetS)}: 1 USDC short of covering LP_L's no-pad need at +25%)`);
    const pushes = await pushTo(B.MK, P1); const b = await B.bm();
    const short = b.L.req0 + b.S.req0 - b.L.eq - b.S.eq;
    check("WN3.window", short === U, `mark +25% in ${pushes} updates: settled LP_L ${fx(b.L.eq)} + LP_S ${fx(b.S.eq)} = ${fx(b.L.eq + b.S.eq)} vs no-pad rules ${fx(b.L.req0)} + ${fx(b.S.req0)} = ${fx(b.L.req0 + b.S.req0)}: short ${fx(short)} (want 1.000000)`);
    await runExit("WN4.cured-exit-still-refused", B, al, "alice's own-side exit WITH the client's cure (it moves LP_S's whole no-pad surplus): inside the V7-R1 window (v7 two-book design; not the v8 risk window)", { want: "own", refusedWith: [107, 108], extra: { ownOnly: true } });
    await expectLand("WN5.deposit-1-usdc", [depositCollateral(P, V, { portfolio: B.LP, depositor: gifter.publicKey, sourceToken: gTok, amount: U })], [gifter], "anyone deposits the 1 USDC shortfall into LP_L (Core Op 6): the residual cure");
    await runExit("WN6.exit-lands", B, al, "alice's own-side exit with the client's cure after the deposit", { want: "own", extra: { ownOnly: true } });
    await conservation("WN.conservation"); });

  // ============ BB: 107 from a BANKRUPT receiving book (Core settles the book with allowBankrupt = false, K:697-699 via K:1084). The
  // v7b cure also fills the book's bad debt (`settledDebt`); without that the move would be eaten by the settle (pad 100, -8%)
  await section("BB", async () => { const pad = 100n; const B = await mkBook({ lpCap: 60_000_000_000n, capS: 50_000_000_000n, d: { padBps: pad } });
    const bo = await mkTaker(2_000_000_000n), sh = await mkTaker(40_000_000_000n);
    await expectLand("BB0.bo-long-2", [B.tr(bo, true, 2n * U)], [bo.kp], "bo buys 2 (LP_S short 2)");
    await expectLand("BB0b.outsider-short-300", [B.tr(sh, false, 300n * U)], [sh.kp], "outsider sh sells 300 via the RC (LP_L long 300)");
    let lo = 0n, hi = (await B.st()).bl.f.capital; while (hi - lo > 1_000_000n) { const mid = (lo + hi) / 2n; if (await simOk(await B.lpw(mid, "L"), [lpAuth])) lo = mid; else hi = mid; }
    await expectLand("BB1.LP_L-to-lock", await B.lpw(lo, "L"), [lpAuth], `LP_L withdraws ${fx(lo)} (to its lock, pad ${pad})`);
    const x = await B.st(); const pushes = await pushDir(B.MK, (x.mark * 9_200n) / 10_000n); await fresh(B.MK); const b = await B.bm();
    check("BB2.LP_L-bankrupt", b.L.eq === 0n && b.L.debt > 0n, `mark -8% in ${pushes} updates: LP_L settled equity ${fx(b.L.eq)}, bad debt ${fx(b.L.debt)} (> its pad part)`);
    await runExit("BB3.no-cure-core-107", B, bo, "bo's own-side exit into the bankrupt LP_L, NO cure (Core settle of the book, allowBankrupt = false; same on v7)", { want: "own", refusedWith: [107], extra: { ownOnly: true, cure: undefined } });
    const r = await runExit("BB4.cured-one-tx", B, bo, "bo's own-side exit with the client's cure (Rebalance fills LP_L's debt + rule from LP_S), one tx", { want: "own", extra: { ownOnly: true } });
    const ev = r?.a.landed ? (await rcLogs(r.a.sig)).rebal : null;
    check("BB4b.cure-covers-debt", !!ev && ev.amount > b.L.debt, `moved ${ev ? fx(ev.amount) : "nothing"} (debt ${fx(b.L.debt)} + rule ${fx(b.L.req)})`);
    await sidedRow("BB5.sided", B); await conservation("BB.conservation"); });

  // ============ R2: V7-R2 also from an outsider's partial Core Liquidate (mode 1 takeover, TL:209 / :255-269): the liquidator picks the
  // size and can leave an RC holder 0 < raw < 1000. The RC cannot refuse it (it is not an RC fill). Her leg still has close cap >= 1
  // while her side is not ADL'd below 1/raw, so her exit lands; only a later ADL with oi/raw < 1/raw makes it Core dust (#192).
  await section("R2", async () => { const B = await mkBook(); const ca = await mkTaker(2_000_000_000n), lq = await mkTaker(5_000_000_000n);
    await expectLand("R20.carol-rc-long-20", [B.tr(ca, true, 20n * U)], [ca.kp], "carol buys 20 through the RC (record 20)");
    await levUp(B, ca, 10n * U);
    const x = await B.st(); const pushes = await pushDir(B.MK, (x.mark * 955n) / 1000n);
    const lqIx = (reqQty: bigint) => liquidate(P, V, { market: B.MK, portfolio: ca.pfl, liquidatorToken: lq.tok, mode: 1, reqQty, liqPortfolio: lq.pfl, liqOwner: lq.kp.publicKey });
    let left = 0n; for (const keep of [500n, 999n, 300n, 900n]) { const a = await attempt([lqIx(20n * U - keep)], [lq.kp]); if (a.landed) { left = keep; break; } info("R21.try", `takeover leaving ${keep} raw refused ${a.code}`); }
    const lc = await legOf(ca.pfl); const m = parseMarket(await acct(B.MK));
    check("R21.outsider-leaves-sub-1000", left > 0n && !!lc && lc.rawBasis > 0n && lc.rawBasis < 1000n, `mark -4.5% in ${pushes} updates; an outsider's Core Op 12 mode 1 takeover leaves carol raw ${lc?.rawBasis ?? 0} (< RAW_MIN; Core, not an RC fill)`);
    const cap = await capOf(B.MK, ca.pfl);
    info("R22.cap", `carol raw ${lc?.rawBasis} close cap ${cap}; long side oi ${m.oiLong} raw ${m.rawBasisLong}: cap stays >= 1 while oi/raw >= 1/${lc?.rawBasis} (an ADL below that ratio makes it Core dust: #192)`);
    await expectLand("R23.sync", [B.sync(ca)], [], "anyone syncs carol's record to her leg");
    await runExit("R24.carol-sub-1000-exit", B, ca, `carol's full exit of her ${lc?.rawBasis}-raw leg (whole close cap into LP_L or mode 1)`);
    await conservation("R2.conservation"); });

  // ============ CD: 122 on the holder's OWN ClearDeadLeg (TL:403-414): in WINDDOWN her leg settles with a shortfall, so Core wants every
  // other leg of hers fresh this slot. The bare ClearDeadLeg is refused 122; the client refreshes her other markets first and lands
  await section("CD", async () => { const B = await mkBook({ mkt: { maxStaleness: 150n }, d: { lLaunch: 2000n, lev: [2000n, 2000n, 2000n] } });
    const MK2 = await mkMarket(); const h = await mkTaker(100_000_000n), cp = await mkTaker(1_000_000_000n);
    await expectLand("CD0.h-rc-long-10", [B.tr(h, true, 10n * U)], [h.kp], "h buys 10 through the RC (20x)");
    { const t2 = coreTrade(P, { dex: DEX, market: MK2, longPortfolio: h.pfl, longOwner: h.kp.publicKey, shortPortfolio: cp.pfl, shortOwner: cp.kp.publicKey, mode: TRADE_MODE.OPEN, qty: 5n * U });
      t2.keys.push({ pubkey: B.MK, isSigner: false, isWritable: false }); // Core resolves h's other leg's market from the trailing accounts (K:381)
      await expectLand("CD0b.h-p2p-mk2", [B.rf(h), t2], [h.kp, cp.kp], "h P2P long 5 on a second market"); }
    { const f = parsePortfolio(await acct(h.pfl)); const a = f.capital + f.totalLockedMm - f.totalIm - U; const wv = withdrawCollateral(P, V, { portfolio: h.pfl, owner: h.kp.publicKey, destToken: h.tok, amount: a < f.capital ? a : f.capital });
      wv.keys.push({ pubkey: B.MK, isSigner: false, isWritable: false }, { pubkey: MK2, isSigner: false, isWritable: false });
      await expectLand("CD0c.h-levers-up", [B.rf(h), refreshLeg(P, { dex: DEX, market: MK2, portfolio: h.pfl }), wv], [h.kp], "h withdraws down to Core IM + 1 USDC"); }
    const x = await B.st(); const pushes = await pushDir(B.MK, (x.mark * 9_300n) / 10_000n);
    await waitSlots(160n); await expectLand("CD1.wind-down", [startWindDown(P, { market: B.MK })], [], `mark -7% in ${pushes} updates, then the oracle goes stale: StartWindDown`);
    await expectFail("CD2.bare-clear-122", [clearDeadLeg(P, { dex: DEX, market: B.MK, portfolio: h.pfl })], [], 122, "h's own ClearDeadLeg with no refresh of her other market (her leg settles with a shortfall)");
    await runExit("CD3.client-exit-lands", B, h, "h's client exit: RefreshLeg(other market) + ClearDeadLeg(own, trailing markets) + SyncRec", { want: "clear" });
    await conservation("CD.conservation"); });

  // ============ PF: v7b pad floor PAD_MIN 100 (council r8 #9) and the PAD_MAX bound
  await section("PF", async () => { const MK = await mkMarket();
    const init = async (pad: bigint) => { const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [PDA, bump] = deriveRcPda(RP, cfg.kp.publicKey);
      return { cfg, ixs: [cfg.ix, lp.ix, rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: MK, lpPortfolio: lp.kp.publicKey, rcPda: PDA, bump, dials: dials({ padBps: pad }), v6: V6 })], signers: [cfg.kp, lp.kp] }; };
    { const a = await init(0n); await expectFail("PF1.init-pad-0-refused", a.ixs, a.signers, RERR.badParams, "InitRisk with pad 0"); }
    { const a = await init(99n); await expectFail("PF2.init-pad-99-refused", a.ixs, a.signers, RERR.badParams, "InitRisk with pad 99 bps"); }
    const g = await init(100n); await expectLand("PF3.init-pad-100", g.ixs, g.signers, "InitRisk with pad 100 bps (PAD_MIN)");
    const d = dials(); const sd = (pad: bigint) => rc.setDials(RP, { cfg: g.cfg.kp.publicKey, riskAuth: riskAuth.publicKey, market: MK, lambdaBps: d.lambdaBps, kinkBps: d.kinkBps, utilMaxBps: d.utilMaxBps, thr: d.thr, lev: d.lev, padBps: pad });
    await expectFail("PF4.setdials-pad-50-refused", [sd(50n)], [riskAuth], RERR.badParams, "SetDials pad 50 bps");
    await expectFail("PF5.setdials-pad-5001-refused", [sd(5001n)], [riskAuth], RERR.badParams, "SetDials pad 5001 bps (> PAD_MAX; same on v7)");
    await expectLand("PF6.setdials-pad-5000", [sd(5000n)], [riskAuth], "SetDials pad 5000 bps (PAD_MAX)"); });

  // ============ LW: LpWithdraw's other book is bound to the cfg (a foreign portfolio cannot stand in for it; same on v7)
  await section("LW", async () => { const B = await mkBook(); const foreign = await mkTaker(10_000_000n);
    const ixs = await B.lpw(1_000_000n, "L"); const k = ixs[ixs.length - 1]; k.keys[11] = { pubkey: foreign.pfl, isSigner: false, isWritable: false };
    await expectFail("LW1.foreign-other-book", ixs, [lpAuth], RERR.bindMismatch, "LpWithdraw from LP_L naming a foreign Core portfolio as the other book");
    await expectLand("LW2.real-other-book", await B.lpw(1_000_000n, "L"), [lpAuth], "the same withdrawal with the cfg's LP_S"); });

  // ============ KP: v7b keeper tick (client/risk-keeper.ts): Crank, Rebalance of an under-rule book, Net when it lands
  await section("KP", async () => { const B = await mkBook({ capS: 320_000_000n }); const T = await mkTaker(2_000_000_000n), H = await mkTaker(2_000_000_000n);
    await send([B.tr(T, true, 20n * U)], [T.kp]); await send([B.tr(H, false, 10n * U)], [H.kp]);
    const x0 = await B.st(); await pushTo(B.MK, (x0.mark * 11_200n) / 10_000n);
    const kctx = { program: RP, cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, lpPortfolio: B.LP, lpShort: B.LS, rcPda: B.PDA, payer: funder.publicKey, cure: B.cure };
    const steps = await kp.keeperTick(conn, kctx); info("KP1.plan", steps.map((s) => `${s.what}:${s.lands ? "lands" : "refused"} (${s.note})`).join("; "));
    const rb = steps.find((s) => s.what === "rebalance");
    check("KP2.keeper-cures", !!rb && rb.lands, `the keeper's Rebalance into the under-rule LP_S ${rb ? (rb.lands ? "simulates" : "is refused") : "is missing"}`);
    for (const s of steps) if (s.lands) { const a = await attempt(s.ixs, []); info(`KP2b.${s.what}`, a.landed ? "sent" : `refused ${a.code} after the earlier steps`); }
    const b = await B.bm(); check("KP3.books-ok", b.ok, `after the tick: LP_L ${fx(b.L.eq)} / ${fx(b.L.req)}, LP_S ${fx(b.S.eq)} / ${fx(b.S.req)}`); });

  // ============ BK: r4 #4 disclosure. Core settles both legs with allowBankrupt = false (K:697-699 via K:809): a BANKRUPT taker's
  // covered close is refused 107 by Core (not the RC) on every ELF; the way out is permissionless Liquidate (Core Op 12)
  await section("BK", async () => { const B = await mkBook();
    const vic = await mkTaker(1_000_000_000n); const donor = await tokFor(funder.publicKey, 1_000_000_000n), liqTok = await tokFor(funder.publicKey);
    await expectLand("BK0.rc-short-10", [B.tr(vic, false, 10n * U)], [vic.kp], "vic sells 10 through the RC (record 10)");
    await levUp(B, vic, 6n * U);
    await send([depositBuffer(P, V, { market: B.MK, depositor: funder.publicKey, sourceToken: donor, amount: 300_000_000n })], []);
    const x = await B.st(); const pushes = await pushDir(B.MK, (x.mark * 108n) / 100n);
    const q = await capOf(B.MK, vic.pfl);
    await expectFail("BK1.bankrupt-covered-close-core-107", [B.tr(vic, true, q)], [vic.kp], 107, `mark +8% in ${pushes} updates: vic's loss exceeds her equity; her covered close is refused by Core's settle (spec §2.6 R22 v)`);
    await expectLand("BK2.liquidate-way-out", [liquidate(P, V, { market: B.MK, portfolio: vic.pfl, liquidatorToken: liqTok, mode: 0 })], [], "permissionless Core Op 12 mode 0 closes the bankrupt leg (buffer pays)"); });

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => x.ok === false).length, passed = rows.filter((x) => x.ok === true).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ risk: RP.toBase58(), legacy: LEGACY, rows, passed, failed }, null, 1));
  console.log(`\nRISK EXITS E2E: ${passed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nRISK EXITS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => x.ok === false).length + 1} failed (fatal)`); process.exit(1); });
