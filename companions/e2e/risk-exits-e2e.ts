/**
 * L2 e2e (RiskController v2, council lean-risk-r2 findings): exits are never refused, the LP grows only through RC opens,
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

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const LEGACY = !!process.env.RC_LEGACY;
const PRE3 = LEGACY || !!process.env.RC_PRE3;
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
  return { res, plans, fills, plan: plan ? { kind: Number(plan[1]), q1: plan[2], q2: plan[3], burn: plan[4] } : null, fill: fill ? { qty: fill[1], px: fill[2], uf: fill[3], buys: fill[4] === 1n } : null,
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
  const mkBook = async (o: { mkt?: Partial<typeof params>; d?: Partial<Dials>; lpCap?: bigint } = {}) => {
    const MK = await mkMarket(o.mkt ?? {});
    const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [PDA, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: MK, lpPortfolio: lp.kp.publicKey, rcPda: PDA, bump, dials: dials(o.d ?? {}) })], [cfg.kp, lp.kp]);
    const CFG = cfg.kp.publicKey, LP = lp.kp.publicKey; const cap = o.lpCap ?? 10_000_000_000n;
    const src = cap > 50_000_000_000n ? await tokFor(lpFunder.publicKey, cap) : lpFunderTok;
    await send([depositCollateral(P, V, { portfolio: LP, depositor: lpFunder.publicKey, sourceToken: src, amount: cap })], [lpFunder]);
    const tr = (t: Taker, buys: boolean, qty: bigint) => rc.trade(RP, { cfg: CFG, percolator: P, dex: DEX, market: MK, lpPortfolio: LP, rcPda: PDA, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty, legacy: LEGACY });
    const st = async () => {
      const m = parseMarket(await acct(MK)), f = parsePortfolio(await acct(LP)), c = parseRiskCfg(await acct(CFG));
      // LP leg in effective units (Core effQtyCeil; == raw on a side without ADL)
      const leg = f.legs[0]; const lpLong = leg?.sideName === "long";
      const lpMag = leg ? rc.effCeil(leg.rawBasis, lpLong ? m.oiLong : m.oiShort, lpLong ? m.rawBasisLong : m.rawBasisShort) : 0n;
      const C = f.capital + f.totalLockedMm; const N = rc.nCap(C, c.lambdaBps, m.markPrice);
      // v3 cfg (version 3): record aggregates in raw units, converted per side; v2 cfg: already effective
      const W = LEGACY ? -1n : rc.wLive(m, lpLong, lpMag, c.rcLong, c.rcShort, c.version >= 3);
      return { m, f, c, C, N, W, lpMag, lpLong, mark: m.markPrice };
    };
    // Core refreshLeg fails (125) on a portfolio with no leg, so a flat LP withdraws without it
    const lpw = async (amount: bigint) => [...(parsePortfolio(await acct(LP)).legs.length ? [refreshLeg(P, { dex: DEX, market: MK, portfolio: LP })] : []), rc.lpWithdraw(RP, { cfg: CFG, percolator: P, dex: DEX, lpPortfolio: LP, rcPda: PDA, lpAuth: lpAuth.publicKey, destTok: lpAuthTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: MK, amount })];
    const rf = (t: { pfl: PublicKey }) => refreshLeg(P, { dex: DEX, market: MK, portfolio: t.pfl });
    const p2p = (l: Taker, sh: Taker, qty: bigint, mode: number = TRADE_MODE.OPEN) => coreTrade(P, { dex: DEX, market: MK, longPortfolio: l.pfl, longOwner: l.kp.publicKey, shortPortfolio: sh.pfl, shortOwner: sh.kp.publicKey, mode, qty });
    const rec = async (t: Taker) => { const b = await acct(rc.deriveTakerRec(RP, CFG, t.pfl)[0]); return b ? rc.parseTakerRec(b) : null; };
    const sync = (t: Taker) => rc.syncRec(RP, { cfg: CFG, takerPortfolio: t.pfl, market: MK });
    const trRO = (t: Taker, buys: boolean, qty: bigint) => rc.trade(RP, { cfg: CFG, percolator: P, dex: DEX, market: MK, lpPortfolio: LP, rcPda: PDA, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty, reduceOnly: true });
    // v5 LIFT (flags 2): ≤ 3 atoms that grow the LP's leg (or the taker's own Core-dust leg), at mark, no RC open gate
    const trLift = (t: Taker, buys: boolean, qty: bigint) => rc.trade(RP, { cfg: CFG, percolator: P, dex: DEX, market: MK, lpPortfolio: LP, rcPda: PDA, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty, lift: true });
    // v6 reserves (ops 8/9): two Core portfolios owned by rcPda, funded by the keeper (here: the funder), seeded long/short.
    // Returns null when the ELF has no op 8 (the r6 ELF: RED rows then report the r6 route instead).
    let R: { RL: PublicKey; RS: PublicKey } | null = null;
    const mkRes = async (o: { seed?: bigint; fund?: bigint } = {}) => {
      const a = await newAcct(P, PORTFOLIO_SIZE), b = await newAcct(P, PORTFOLIO_SIZE); const fund = o.fund ?? 20_000_000n;
      const init = await attempt([a.ix, b.ix, rc.initReserve(RP, { cfg: CFG, percolator: P, dex: DEX, reserve: a.kp.publicKey, rcPda: PDA }),
        rc.initReserve(RP, { cfg: CFG, percolator: P, dex: DEX, reserve: b.kp.publicKey, rcPda: PDA })], [a.kp, b.kp]);
      if (!init.landed) { info("RES.init", `InitReserve refused ${init.code} (no v6 reserves on this ELF)`); return null; }
      const tk = await tokFor(funder.publicKey, 2n * fund);
      await send([depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: funder.publicKey, sourceToken: tk, amount: fund }),
        depositCollateral(P, V, { portfolio: b.kp.publicKey, depositor: funder.publicKey, sourceToken: tk, amount: fund })], []);
      const sd = await attempt([rc.seed(RP, { cfg: CFG, percolator: P, dex: DEX, market: MK, rcPda: PDA, resLong: a.kp.publicKey, resShort: b.kp.publicKey, qty: o.seed ?? 1000n })], []);
      if (!sd.landed) { info("RES.seed", `Seed refused ${sd.code}`); return null; }
      R = { RL: a.kp.publicKey, RS: b.kp.publicKey }; return R; };
    const ctxOf = (t: Taker): rx.ExitCtx => ({ program: RP, cfg: CFG, percolator: P, dex: DEX, market: MK, lpPortfolio: LP, rcPda: PDA, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey,
      reserves: R ? [R.RL, R.RS] : [] });
    const exitOf = (t: Taker, qty?: bigint, extra: Partial<rx.ExitCtx> = {}) => rx.buildExit(conn, { ...ctxOf(t), ...extra }, qty);
    return { MK, CFG, LP, PDA, tr, trRO, trLift, st, lpw, rf, p2p, rec, sync, mkRes, ctxOf, exitOf, res: () => R };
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
    await waitSlots(15n); await send([rc.crank(RP, { cfg: B.CFG, market: B.MK, lpPortfolio: B.LP })], []);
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
    await send([B.rf({ pfl: B.LP })], []); x = await B.st();
    check("N4.mark-up-lp-over-N", x.mark === target && !x.lpLong && x.lpMag > x.N, `mark ${mark0} -> ${x.mark} in ${pushes} updates: ${lpStr(x)}`);
    await expectLand("N5.s1-close-1-unit", [B.rf({ pfl: B.LP }), B.rf(s1), B.tr(s1, true, U)], [s1.kp], "S1 (short, losing) buys back 1 unit [r2: refused 1031]");
    const p = await posOf(s1);
    await expectLand("N5b.s1-close-full", [B.rf({ pfl: B.LP }), B.rf(s1), B.tr(s1, true, p.mag)], [s1.kp], `S1 buys back her remaining ${fx(p.mag)} [r2: refused 1031]`);
    await expectLand("N6.winning-side-can-close", [B.rf({ pfl: B.LP }), B.rf(whale), B.tr(whale, false, U)], [whale.kp], "the whale (long, winning) sells 1 unit");
    await expectFail("N7.no-new-opens-past-N", [B.rf({ pfl: B.LP }), B.rf(whale), B.tr(whale, true, U)], [whale.kp], RERR.capacityFull, "the whale buys 1 more unit while users long > N (an open: refused)"); });

  // ============ M: no attacker; LP net LONG, the mark rises 5%: the RC long's closes land
  await section("M", async () => { const B = await mkBook();
    const u2 = await mkTaker(1_000_000_000n), whaleS = await mkTaker(200_000_000_000n);
    await expectLand("M1.u2-opens-long-via-rc", [B.tr(u2, true, 5n * U)], [u2.kp], "U2 buys 5 units");
    let x = await B.st(); const uS = x.m.oiShort - (!x.lpLong ? x.lpMag : 0n);
    await expectLand("M2.whale-opens-short-via-rc", [B.tr(whaleS, false, x.N - uS)], [whaleS.kp], `whale sells ${fx(x.N - uS)} (users short -> N)`);
    await expectLand("M3.control-u2-partial-close", [B.tr(u2, false, U)], [u2.kp], "control: U2 sells 1 unit");
    x = await B.st(); const mark0 = x.mark; const pushes = await pushTo(B.MK, (mark0 * 105n) / 100n);
    await send([B.rf({ pfl: B.LP })], []); x = await B.st(); info("M4.after-mark-up", `${pushes} updates: ${lpStr(x)}`);
    await expectLand("M5.u2-close-1-unit", [B.rf({ pfl: B.LP }), B.rf(u2), B.tr(u2, false, U)], [u2.kp], "U2 (long, winning) sells 1 unit");
    const p = await posOf(u2);
    await expectLand("M5b.u2-close-full", [B.rf({ pfl: B.LP }), B.rf(u2), B.tr(u2, false, p.mag)], [u2.kp], `U2 sells her remaining ${fx(p.mag)}`); });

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
      await expectFail("RC2.foreign-record-refused", [rc.trade(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, lpPortfolio: B.LP, rcPda: B.PDA, takerPortfolio: bo.pfl, takerOwner: bo.kp.publicKey, takerBuys: false, qty: U, takerRec: rc.deriveTakerRec(RP, B.CFG, al.pfl)[0] })], [bo.kp], RERR.recMismatch, "bob trades with alice's record");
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
    await expectLand("LQ2.carol-closes-rest-after-liquidation", [B.rf({ pfl: B.LP }), B.rf(ca), B.tr(ca, false, qc)], [ca.kp], `carol sells her remaining ${fx(qc)}`);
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
    await expectLand("AP2.control-partial-close-at-open-mark", [B.rf({ pfl: B.LP }), B.rf(al), B.tr(al, true, U)], [al.kp], "alice buys back 1 unit at the opening mark");
    const m0 = x.mark; const pushes = await pushDir(B.MK, (m0 * 1015n) / 1000n);
    await send([B.rf({ pfl: B.LP }), B.rf(al)], []); x = await B.st();
    const f = parsePortfolio(await acct(al.pfl)); info("AP3.after-mark-up", `${pushes} pushes, mark ${m0} -> ${x.mark}; alice capital ${f.capital} lockedMm ${f.totalLockedMm} totalIm ${f.totalIm} (below Core IM, above MM)`);
    await expectLand("AP4.covered-partial-exit-under-im", [B.rf({ pfl: B.LP }), B.rf(al), B.tr(al, true, U)], [al.kp], "alice (RC-opened short, covered) buys back 1 unit while below Core IM [r3 #3: Core 107, the RC charged her the spread]");
    await expectLand("AP5.covered-half", [B.rf({ pfl: B.LP }), B.rf(al), B.tr(al, true, (await capOf(B.MK, al.pfl)) / 2n)], [al.kp], "alice buys back half");
    const qf = await capOf(B.MK, al.pfl);
    await expectLand("AP6.covered-full", [B.rf({ pfl: B.LP }), B.rf(al), B.tr(al, true, qf)], [al.kp], `alice buys back all ${fx(qf)}`); });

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
  await section("UC", async () => { const B = await mkBook();
    const bo = await mkTaker(2_000_000_000n), al = await mkTaker(2_000_000_000n), mal = await mkTaker(500_000_000n);
    await expectLand("UC0.bob-rc-short-5", [B.tr(bo, false, 5n * U)], [bo.kp], "bob sells 5 through the RC (LP long 5)");
    await expectLand("UC0.alice-rc-long-1", [B.tr(al, true, U)], [al.kp], "alice buys 1 through the RC (LP long 4)");
    await expectLand("UC1.alice-p2p-topup-1-atom", [B.p2p(al, mal, 1n)], [al.kp, mal.kp], "alice buys 1 atom more P2P (not covered)");
    let x = await B.st(); const w0 = x.W; const q = await capOf(B.MK, al.pfl);
    const a = await attempt([B.tr(al, false, q)], [al.kp]); x = await B.st();
    check("UC2.uncovered-atom-may-not-grow-w", (!a.landed && a.code === RERR.lpCapacity) || x.W <= w0, `alice sells ${fx(q)} (record 1.000000 + 1 P2P atom), W's long branch dominant: ${a.landed ? "LANDED" : "refused " + a.code}; W ${fx(w0)} -> ${fx(x.W)} [r3 #4: landed, W +1 atom per cycle with no N check]`);
    if (!a.landed) await expectLand("UC3.covered-part-lands", [B.tr(al, false, U)], [al.kp], "alice sells the covered 1.000000 (the P2P atom stays a hand-off)");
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

  // ======================= council lean-risk-r4 rows (lane lean-risk-fix4); each book is independent =======================
  // A covered exit of an RC-only position must land in the states where Core's single mode-4 order is refused (103 LP/taker
  // dust remainder, 121 LP dust leg): the v4 RC routes it (split, ClearDeadLeg sweep, 1-atom grow sweep). RED rows: the
  // reviewed ELF 8feb7658 (council r4 head 1f88116e). The model in client/risk-plan.ts predicts each plan.
  const legRawOf = async (pfl: PublicKey) => { const l = await legOf(pfl); return l ? { side: l.sideName as string, raw: l.rawBasis as bigint } : null; };
  const simOf = async (B: Book, t: Taker) => rp.simFrom(parseMarket(await acct(B.MK)), await legOf(t.pfl), await legOf(B.LP));
  // the TS model of what ONE RC Trade instruction sends (client/risk-plan.ts rcOrder), made BEFORE the tx from the live accounts
  const MAXQ = (1n << 64n) - 1n;
  const predict = async (B: Book, t: Taker, qty: bigint, tBuys: boolean, ro = false) => { const m = parseMarket(await acct(B.MK)); const s0 = rp.simFrom(m, await legOf(t.pfl), await legOf(B.LP));
    const cap = s0.t.side ? rp.simCap(s0, "t", s0.t.side) : 0n; const q = ro && qty > cap ? cap : qty;
    return rp.rcOrder(s0, q, 0n, tBuys, ro, m.status === 0, m.status === 1); };
  const landInfo = async (id: string, a: { landed: boolean; code: number | null; sig: string }, pred?: Awaited<ReturnType<typeof predict>>) => {
    if (!a.landed) return null; const lg = await rcLogs(a.sig); info(`${id}.plan`, `${planStr(lg.plan)}; ${lg.cu ?? "?"} CU`);
    if (pred && lg.plan) check(`${id}.plan-matches-model`, lg.plan.kind === pred.kind && lg.plan.q1 === pred.q1 && lg.plan.q2 === pred.order, `on-chain ${planStr(lg.plan)} vs client/risk-plan.ts rcOrder kind ${pred.kind} q1 ${pred.q1} order ${pred.order}`);
    return lg; };
  // ADL'd long side with RC books (council r3 AD construction): bob RC short 80, alice RC long `alQ`, eve RC long 5, victim RC
  // short 10 is levered to Core IM; mark +8%; Core Op 12 mode 0 liquidates the bankrupt victim (buffer pays), the long side is ADL'd
  const adlBook = async (o: { mkt?: Partial<typeof params>; alQ?: bigint; id: string; tiny?: boolean; tinyP?: boolean; res?: boolean; resSeed?: bigint }) => { const B = await mkBook({ mkt: o.mkt });
    const bob = await mkTaker(10_000_000_000n), al = await mkTaker(10_000_000_000n), eve = await mkTaker(1_000_000_000n), vic = await mkTaker(1_000_000_000n);
    const donor = await tokFor(funder.publicKey, 1_000_000_000n), liqTok = await tokFor(funder.publicKey);
    const fresh = async () => { const m = parseMarket(await acct(B.MK)); await send([updateOracle(P, { market: B.MK, oracleAuth: oracle.publicKey, price: m.markPrice })], [oracle]).catch(() => undefined); };
    await send([B.tr(bob, false, 80n * U)], [bob.kp]); await send([B.tr(al, true, o.alQ ?? 60n * U)], [al.kp]);
    await send([B.tr(eve, true, 5n * U)], [eve.kp]); await send([B.tr(vic, false, 10n * U)], [vic.kp]);
    // v5 own-dust book: tiny holds a 1-atom RC long; the ADL leaves it raw 1 with close cap 0 (Core dust)
    const tiny = o.tiny ? await mkTaker(100_000_000n) : null; if (tiny) await send([B.tr(tiny, true, 1n)], [tiny.kp]);
    const tinyP = o.tinyP ? await mkTaker(100_000_000n) : null; const cpP = o.tinyP ? await mkTaker(100_000_000n) : null;
    if (tinyP && cpP) await send([B.p2p(tinyP, cpP, 1n)], [tinyP.kp, cpP.kp]);
    await levUp(B, vic, 6n * U);
    await send([depositBuffer(P, V, { market: B.MK, depositor: funder.publicKey, sourceToken: donor, amount: 300_000_000n })], []);
    const x0 = await B.st(); const pushes = await pushDir(B.MK, (x0.mark * 108n) / 100n);
    await send([liquidate(P, V, { market: B.MK, portfolio: vic.pfl, liquidatorToken: liqTok, mode: 0 })], []);
    await send([B.sync(vic)], []); await fresh();
    if (o.res) { const R0 = await B.mkRes({ seed: o.resSeed }); if (R0) info(`${o.id}.reserves`, `reserves seeded after the ADL: long ${R0.RL.toBase58().slice(0, 8)} cap ${await capOf(B.MK, R0.RL)}, short ${R0.RS.toBase58().slice(0, 8)} cap ${await capOf(B.MK, R0.RS)}`); }
    const x = await B.st(); info(`${o.id}.adl`, `mark +8% in ${pushes} updates, bankrupt short liquidated: long oi ${x.m.oiLong} < raw ${x.m.rawBasisLong}; LP ${JSON.stringify(await legRawOf(B.LP), (_, v) => typeof v === "bigint" ? v.toString() : v)}; ${lpStr(x)}`);
    return { B, bob, al, eve, fresh, tiny, tinyP }; };

  const lpCapNow = async (B: Book) => { const ll = await legOf(B.LP); if (!ll) return { side: "flat", raw: 0n, cap: 0n }; const m = parseMarket(await acct(B.MK)); const lg = ll.sideName === "long";
    return { side: ll.sideName as string, raw: ll.rawBasis as bigint, cap: rc.closeCap(ll.rawBasis, lg ? m.oiLong : m.oiShort, lg ? m.rawBasisLong : m.rawBasisShort) }; };
  const legIn = async (pfl: PublicKey, MK: PublicKey) => parsePortfolio(await acct(pfl)).legs.find((l: any) => l.sideName !== "flat" && l.rawBasis > 0n && l.market.equals(MK));
  const legStr = (l: any) => (l ? `${l.sideName} raw ${l.rawBasis}` : "flat");
  // the client's whole exit (client/risk-exit.ts buildExit: route + InitRec / deposits / RefreshLeg / StartWindDown / reserve ops) in ONE tx
  const runExit = async (id: string, B: Book, t: Taker, why: string, o: { qty?: bigint; extra?: Partial<rx.ExitCtx>; want?: string; signers?: Keypair[]; partialTo?: bigint } = {}) => {
    let r: Awaited<ReturnType<Book["exitOf"]>>;
    try { r = await B.exitOf(t, o.qty, o.extra); } catch (e: any) { check(id, false, `${why}: the client cannot build the exit: ${e?.message ?? e}`); return null; }
    const route = r.steps.map((x) => x.op === "trade" ? (x.closeAll ? "close" : "trade") : x.op).join("+");
    if (!r.ixs.length) { check(id, false, `${why}: no route (${route || "none"})`); return null; }
    const a = await attempt(r.ixs, [t.kp, ...(o.signers ?? [])]); const l = await legIn(t.pfl, B.MK);
    const shapeOk = o.partialTo === undefined ? !l : (!!l && l.rawBasis === o.partialTo);
    check(id, a.landed && shapeOk && (!o.want || route === o.want),
      `${why}: client route [${route}] = ${r.desc.join(" + ")}: ${a.landed ? "landed" : "REFUSED " + a.code}; holder ${legStr(l)} in this market${o.want ? ` (want route ${o.want})` : ""}`);
    if (a.landed) { const lg = await rcLogs(a.sig); info(`${id}.logs`, `reserve events ${JSON.stringify(lg.res, (_, v) => typeof v === "bigint" ? v.toString() : v)}; ${lg.cu} CU`); }
    return { r, a, route }; };
  // the r6 client's route (v5/r6 helper LIFT: an RC Trade flags 2 = Core mode 0 from a fresh helper, then the close): v6 refuses flags 2
  const r6Route = async (B: Book, t: Taker, hp: Taker, buys: boolean) => { for (const x of [1n, 2n, 3n]) { const a = await attempt([B.trLift(hp, buys, x), B.trRO(t, !buys, MAXQ)], [t.kp, hp.kp]); if (a.landed) return a; if (x === 3n) return a; } return null as any; };

  // ============ LD: r4 #1 (attacker). One outsider RC open shapes the LP leg on the ADL'd side 1 effective atom above an RC-only
  // short's leg; Core mode 1 then refuses her full close (103: the LP's remainder would have close cap 0, K:921-925)
  const ldShape = async (B: Book, id: string) => {
    const vee = await mkTaker(1_000_000_000n), mal = await mkTaker(8_000_000_000n);
    let x = await B.st(); const lpLeg0 = await legOf(B.LP); const O0 = x.m.oiLong, R0 = x.m.rawBasisLong, rLP0 = lpLeg0!.rawBasis;
    const cdiv = (a: bigint, b: bigint) => (a + b - 1n) / b;
    let plan: { qV: bigint; qa: bigint; rLP2: bigint } | null = null;
    for (let qV = 3n * U; qV < 3n * U + 400n && !plan; qV++) {
      const add = O0 === R0 ? qV : ((qV * R0) / O0 < qV ? qV : (qV * R0) / O0);
      const O1 = O0 + qV, R1 = R0 + add, rLP1 = rLP0 + add; const red = cdiv(qV * R1, O1); const rLP2 = red + 1n; const D = rLP1 - rLP2;
      if ((rLP2 * O1) / R1 < qV + 1n) continue; const O2 = O1 - qV, R2 = R1 - red; if ((1n * O2) / R2 !== 0n) continue;
      const qa0 = (D * O1) / R1;
      for (let qa = qa0 - 3n; qa <= qa0 + 3n; qa++) { if (qa > 0n && cdiv(qa * R1, O1) === D && qa < (rLP1 * O1) / R1) { plan = { qV, qa, rLP2 }; break; } } }
    if (!plan) { check(`${id}.shape`, false, "no (qV, qa) shape found"); return null; }
    await expectLand(`${id}3.vee-rc-short`, [B.tr(vee, false, plan.qV)], [vee.kp], `honest vee sells ${fx(plan.qV)} through the RC (record = her whole raw leg)`);
    await expectLand(`${id}4.outsider-rc-buy`, [B.tr(mal, true, plan.qa)], [mal.kp], `outsider mal buys ${fx(plan.qa)} through the RC (an RC open)`);
    x = await B.st(); const lpLeg = await legOf(B.LP); const pv = await legOf(vee.pfl); const rv = await B.rec(vee);
    const s0 = await simOf(B, vee); const capV = await capOf(B.MK, vee.pfl); const w = { ...s0, t: { ...s0.t }, lp: { ...s0.lp } };
    const single = rp.m4(w, "t", "lp", capV);
    check(`${id}5.shaped`, !!lpLeg && lpLeg.rawBasis === plan.rLP2 && !!pv && !!rv && rv.mag === pv.rawBasis && single === 103,
      `LP raw ${lpLeg?.rawBasis} (want ${plan.rLP2}), LP close cap ${rc.closeCap(lpLeg?.rawBasis ?? 0n, x.m.oiLong, x.m.rawBasisLong)}; vee raw ${pv?.rawBasis} record ${rv?.mag}; model: Core's single order ${single === null ? "lands" : "refused " + single}; ${lpStr(x)}`);
    return { vee, mal, capV }; };
  await section("LD", async () => { const { B } = await adlBook({ id: "LD", res: true });
    const sh = await ldShape(B, "LD"); if (!sh) return;
    await expectFail("LD6.single-order-core-103", [B.tr(sh.vee, true, sh.capV)], [sh.vee.kp], 103, `vee's whole close as ONE order: Core mode 1 would leave the LP 1 raw of close-cap-0 dust (K:921-926; spec R22 iii)`);
    await runExit("LD7.full-close-routed", B, sh.vee, "vee's full exit on the shaped book (c = q + 1) [r4 #1: Core 103]", { want: "sink+close" });
    const pv = await legOf(sh.vee.pfl); const rv = await B.rec(sh.vee); const x = await B.st();
    check("LD7b.vee-flat-record-0", !pv && !!rv && rv.mag === 0n, `vee ${pv ? pv.sideName + " " + pv.rawBasis : "flat"}, record ${rv?.mag}; ${lpStr(x)}`); });
  // LDR: the same shape, reduce-only close-all. ONE instruction sends the split's first order (Core accepts it); a second
  // close-all closes the rest, so [close-all, close-all] in one tx ends flat
  await section("LDR", async () => { const { B } = await adlBook({ id: "LDR" });
    const sh = await ldShape(B, "LDR"); if (!sh) return;
    const pr = await predict(B, sh.vee, MAXQ, true, true); const a2 = await attempt([B.trRO(sh.vee, true, MAXQ)], [sh.vee.kp]);
    check("LDR7.reduce-only-close-all-lands", a2.landed, `reduce-only close-all on the shaped book [r4 #1: Core 103]: ${a2.landed ? "landed" : "REFUSED " + a2.code}`);
    await landInfo("LDR7", a2, pr);
    let pv = await legOf(sh.vee.pfl); info("LDR7b.after-one", `vee ${pv ? pv.sideName + " " + pv.rawBasis : "flat"} (the split's first order leaves a remainder Core can close)`);
    const a3 = await attempt([B.trRO(sh.vee, true, MAXQ)], [sh.vee.kp]);
    check("LDR8.second-close-all-flat", a3.landed && !(await legOf(sh.vee.pfl)), `a second reduce-only close-all: ${a3.landed ? "landed" : "REFUSED " + a3.code}; vee ${(pv = await legOf(sh.vee.pfl)) ? pv.sideName + " " + pv.rawBasis : "flat"}`); });
  // LDS: the same shape with the oracle STALE (> maxStaleness, ACTIVE): no Core mode 0 / 2 / 3, only mode 1; the split route is pure mode 1
  await section("LDS", async () => { const { B } = await adlBook({ id: "LDS", mkt: { maxStaleness: 150n }, res: true });
    const sh = await ldShape(B, "LDS"); if (!sh) return;
    await waitSlots(160n);
    await runExit("LDS6.full-close-stale-oracle-routed", B, sh.vee, "oracle stale on the shaped book: vee's full exit", { want: "windDown+clearOwn" }); });

  // ============ DU: r4 #2 (Risk seat). After the ADL the LP's long leg is 1 raw (close cap 0): Core mode 4 nets 0 and its hand-off
  // into an LP holding the opposite leg is refused 121 (K:1082) for every short record holder. v6: CURE (op 10) then the close.
  const duBook = async (id: string, mkt?: Partial<typeof params>, o: { res?: boolean; resSeed?: bigint; tiny?: boolean } = {}) => {
    const r = await adlBook({ id, mkt, alQ: 85n * U - 1n - (o.tiny ? 1n : 0n), res: o.res ?? true, resSeed: o.resSeed, tiny: o.tiny });
    const ll = await legOf(r.B.LP); const m = parseMarket(await acct(r.B.MK));
    const cap = ll ? rc.closeCap(ll.rawBasis, ll.sideName === "long" ? m.oiLong : m.oiShort, ll.sideName === "long" ? m.rawBasisLong : m.rawBasisShort) : -1n;
    check(`${id}1.lp-dust-cap-0`, !!ll && ll.sideName === "long" && cap === 0n, `LP ${ll ? ll.sideName + " raw " + ll.rawBasis : "flat"} close cap ${cap} on the ADL'd long side`);
    return r; };
  await section("DU", async () => { const { B, bob } = await duBook("DU");
    const q = await capOf(B.MK, bob.pfl); const rb = await B.rec(bob);
    await expectFail("DU2.single-order-core-121", [B.rf({ pfl: B.LP }), B.rf(bob), B.tr(bob, true, q)], [bob.kp], 121, `bob's whole close (record ${rb?.mag} = raw leg) as ONE order: Core's hand-off must enter the LP's 1-raw dust long (K:1082; spec R22 iv)`);
    await runExit("DU3.full-close-cure-routed", B, bob, "bob's full exit, fresh oracle, ACTIVE [r6: helper LIFT, Core mode 0]", { want: "cure+close" });
    const rb2 = await B.rec(bob); check("DU3b.record-0", !!rb2 && rb2.mag === 0n, `bob record ${rb2?.mag}; ${lpStr(await B.st())}`); });
  await section("DUP", async () => { const { B, bob } = await duBook("DUP");
    await expectFail("DUP2.single-partial-core-121", [B.rf({ pfl: B.LP }), B.rf(bob), B.tr(bob, true, U)], [bob.kp], 121, "bob buys back 1 unit as ONE order (LP dust long in the way)");
    const pb0 = await legOf(bob.pfl);
    await runExit("DUP3.partial-close-cure-routed", B, bob, "bob buys back 1 unit: CURE then the partial", { qty: U, partialTo: (pb0?.rawBasis ?? 0n) - U, want: "cure+trade" }); });
  await section("DUR", async () => { const { B, bob } = await duBook("DUR");
    const pr = await predict(B, bob, MAXQ, true, true);
    const a0 = await attempt([B.rf({ pfl: B.LP }), B.rf(bob), B.trRO(bob, true, MAXQ)], [bob.kp]);
    check("DUR4.single-close-all-core-121", !a0.landed && a0.code === 121 && pr.kind === 2, `bob's reduce-only close-all as ONE instruction: ${a0.landed ? "LANDED" : "refused " + a0.code} (want 121: one Core fill per instruction; model plan kind ${pr.kind} = needs a cure first; spec R22 iv)`);
    await runExit("DUR5.close-all-routed-flat", B, bob, "bob's full exit", { want: "cure+close" }); });
  // DUW: the same dust leg on a WINDDOWN market (Core mode 0 is ACTIVE-only: an open is 101); the route is Core Op 13 on bob's own leg
  await section("DUW", async () => { const { B, bob } = await duBook("DUW", { maxStaleness: 150n });
    await waitSlots(160n);
    await expectLand("DUW2.start-wind-down", [startWindDown(P, { market: B.MK })], [], "permissionless Core Op 14 after maxStaleness");
    const q = await capOf(B.MK, bob.pfl); const z = await mkTaker(100_000_000n);
    await expectFail("DUW3.single-order-core-121", [B.tr(bob, true, q)], [bob.kp], 121, "WINDDOWN: bob's whole close as ONE order with the LP's 1-raw dust long in the way");
    await expectFail("DUW3b.open-core-101", [B.tr(z, true, U)], [z.kp], 101, "WINDDOWN: any open (Core mode 0) is refused invalidStatus (K:957) — so no exit route may contain one");
    await runExit("DUW4.cleardeadleg-own-route", B, bob, "WINDDOWN: bob's full exit", { want: "clearOwn" });
    const rb = await B.rec(bob); check("DUW4b.record-synced", !!rb && rb.mag === 0n, `bob record ${rb?.mag} after SyncRec; ${lpStr(await B.st())}`); });

  // ======================= council lean-risk-r6 rows (lane lean-risk-fix6, RC v6 reserves); each book is independent =======================
  // VX: r6 VETO. LP 1-raw dust long after the ADL; an outsider P2P pair holds OI at maxOi. The r6 route (a helper LIFT = Core
  // mode 0) is refused 114 (K:977); v6's route is OI-neutral (CURE + close, Core mode 2/3 + 1) and lands. RED: the r6 ELF cd650f37.
  await section("VX", async () => { const { B, bob } = await duBook("VX", { maxOi: 100_000_000n }); const hp = await mkTaker(100_000_000n), z = await mkTaker(100_000_000n);
    const mA = await mkTaker(3_000_000_000n), mB = await mkTaker(3_000_000_000n);
    let x = await B.st(); const pump = 100_000_000n - (x.m.oiLong > x.m.oiShort ? x.m.oiLong : x.m.oiShort);
    await expectLand("VX1.outsider-p2p-to-maxoi", [B.p2p(mA, mB, pump)], [mA.kp, mB.kp], `outsider P2P pair ${fx(pump)} between his own portfolios: OI long ${fx(x.m.oiLong + pump)} = maxOi 100`);
    const z2 = await mkTaker(100_000_000n);
    await expectFail("VX2.any-open-core-114", [B.p2p(z, z2, 1n)], [z.kp, z2.kp], 114, "any 1-atom open at maxOi (Core mode 0, K:977): no exit step may be one");
    const found = await rx.findReserves(conn, P, DEX, B.PDA, B.LP); const R = B.res();
    check("VX3.client-finds-reserves", !!R && found.length === 2 && found.some((k) => k.equals(R.RL)) && found.some((k) => k.equals(R.RS)), `findReserves (Core portfolios of the dex owned by rcPda, LP excluded): ${found.length} found`);
    const a6 = await r6Route(B, bob, hp, false);
    info("VX4.r6-route", `the r6 route (helper LIFT 1-3 atoms + close-all): ${a6?.landed ? "LANDED" : "refused " + a6?.code} (r6 ELF: 114 maxOi; v6 ELF: 1023, flags 2 removed)`);
    const w0 = (await B.st()).W;
    await runExit("VX5.bob-solo-exit-at-maxoi", B, bob, "bob's full exit with OI held at maxOi [r6 veto: 114]", { want: "cure+close" });
    x = await B.st(); const rb = await B.rec(bob);
    check("VX6.oi-unchanged-w-bound", x.m.oiLong <= 100_000_000n && !!rb && rb.mag === 0n && x.W <= w0 + 2n, `OI long ${fx(x.m.oiLong)} ≤ maxOi; bob record ${rb?.mag}; W ${w0} -> ${x.W} (cure_W_bound: ≤ +2); outsider legs still open (${(await legOf(mA.pfl))?.rawBasis ?? 0n} / ${(await legOf(mB.pfl))?.rawBasis ?? 0n})`); });
  // LFA: r5 VETO shape (P2P pump past N): the r5 route (bob's own RC open) is gated 1024 on every ELF; v6 CURE + close lands
  await section("LFA", async () => { const { B, bob } = await duBook("LFA");
    const mA = await mkTaker(3_000_000_000n), mB = await mkTaker(3_000_000_000n);
    let x = await B.st(); const pump = (x.N > x.m.oiShort ? x.N - x.m.oiShort : 0n) + 20n * U;
    await expectLand("LFA1.outsider-p2p-pump", [B.p2p(mA, mB, pump)], [mA.kp, mB.kp], `outsider P2P pair ${fx(pump)}: users short ${fx(x.m.oiShort + pump)} > N ${fx(x.N)}`);
    const a2 = await attempt([B.rf({ pfl: B.LP }), B.rf(bob), B.tr(bob, false, 1n), B.trRO(bob, true, MAXQ)], [bob.kp]);
    check("LFA2.r5-route-own-open-gated", !a2.landed && a2.code === RERR.capacityFull, `the r5 route (bob's own 1-atom RC open + close-all): ${a2.landed ? "LANDED" : "refused " + a2.code} (want 1024 on every ELF)`);
    await runExit("LFA3.bob-exits-under-pump", B, bob, "bob's full exit, pump held", { want: "cure+close" }); });
  // LFL: r5 #2. bob withdraws to Core IM + 1 USDC: no step of the v6 route checks bob's margin (he is a seller at mark)
  await section("LFL", async () => { const { B, bob } = await duBook("LFL");
    const wd = await levMax(B, bob, U); const f = parsePortfolio(await acct(bob.pfl));
    info("LFL1.bob-at-core-im", `bob withdrew ${fx(wd)}: equity ${fx(f.capital + f.totalLockedMm)} vs Core IM ${fx(f.totalIm)}`);
    await runExit("LFL2.exit-at-core-im", B, bob, "bob's full exit at Core IM", { want: "cure+close" }); });
  // the LP withdraws the most the RC lock admits (W ≤ N(C_after) and lpImCovers), found exactly by simulation: then N == W
  const lpToLock = async (B: Book) => { let x = await B.st(); let lo = 0n, hi = x.f.capital;
    while (hi - lo > 1n) { const mid = (lo + hi) / 2n; if (await simOk(await B.lpw(mid), [lpAuth])) lo = mid; else hi = mid; }
    if (lo > 0n) await send(await B.lpw(lo), [lpAuth]); x = await B.st(); return { amount: lo, x }; };
  // LFW: r6 #3/#6. The LP withdraws to the lock (N == W): an ordinary helper open is refused; the CURE is not W-gated and grows W ≤ 2
  await section("LFW", async () => { const { B, bob } = await duBook("LFW"); const hq = await mkTaker(100_000_000n);
    const { amount, x } = await lpToLock(B); info("LFW1.lp-at-lock", `LP withdrew ${fx(amount)}: ${lpStr(x)} (N - W = ${x.N - x.W})`);
    const a2 = await attempt([B.rf({ pfl: B.LP }), B.tr(hq, false, 1n)], [hq.kp]);
    check("LFW2.ordinary-open-refused", !a2.landed && (a2.code === RERR.lpCapacity || a2.code === RERR.capacityFull), `an ordinary 1-atom RC open at N == W: ${a2.landed ? "LANDED" : "refused " + a2.code} (want 1024/1031)`);
    const R = B.res(); const w0 = x.W;
    const a3 = R ? await attempt([rc.cure(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, lpPortfolio: B.LP, rcPda: B.PDA, reserve: R.RL })], []) : { landed: false, code: null as number | null, sig: "" };
    const lp1 = await lpCapNow(B); const w1 = (await B.st()).W;
    check("LFW3.cure-at-lock", a3.landed && lp1.cap > 0n && w1 <= w0 + 2n, `permissionless CURE at N == W: ${a3.landed ? "landed" : "REFUSED " + a3.code}; LP ${lp1.side} raw ${lp1.raw} cap ${lp1.cap}; W ${w0} -> ${w1} (≤ +2, cure_W_bound)`);
    await runExit("LFW4.bob-closes", B, bob, "bob's full exit after the cure", { want: "close" }); });
  // LFN: v6 removed the LIFT: Trade flags 2 is refused 1023 on every state
  await section("LFN", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n); const h1 = await mkTaker(100_000_000n);
    await expectLand("LFN0.alice-rc-short-10", [B.tr(al, false, 10n * U)], [al.kp], "alice sells 10 through the RC (LP long 10)");
    await expectFail("LFN1.flags2-removed", [B.trLift(h1, false, 1n)], [h1.kp], RERR.badParams, "an RC Trade with flags 2 (the r5/r6 LIFT, a Core mode-0 open with no RC gate)"); });
  // LFO: own dust. tiny's 1-atom RC long is raw 1 / close cap 0 after the ADL: GIVE 1 atom from the same-side reserve, then SINK it all
  await section("LFO", async () => { const { B, tiny } = await adlBook({ id: "LFO", tiny: true, res: true });
    const tl = await legOf(tiny!.pfl); const tc = await capOf(B.MK, tiny!.pfl);
    check("LFO1.tiny-own-dust", !!tl && tl.sideName === "long" && tc === 0n, `tiny ${legStr(tl)}, close cap ${tc}`);
    await expectFail("LFO2.reduce-only-nothing-to-close", [B.rf(tiny!), B.trRO(tiny!, false, MAXQ)], [tiny!.kp], RERR.badParams, "tiny's reduce-only close-all: close cap 0");
    await runExit("LFO3.give-sink-route-flat", B, tiny!, "tiny's full exit [r6: self LIFT, Core mode 0]", { want: "give+sink" });
    const rt = await B.rec(tiny!); check("LFO3b.record-0", !!rt && rt.mag === 0n, `tiny record ${rt?.mag}`); });
  // R108: a reserve with no free capital receives a SINK (it is the buyer: Core fee K:1104-1106 → 108, or IM K:1114 → 107);
  // the client deposits into the receiver first (Core Op 6, anyone) and the exit lands
  await section("R108", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n);
    const R = await B.mkRes({ fund: 1_000_100n }); if (!R) { check("R108.reserves", false, "no reserves funded to minMm + the seed fee on this ELF"); return; }
    const f = parsePortfolio(await acct(R.RL)); info("R108.0", `long reserve after Seed: capital ${f.capital}, IM ${f.totalIm}`);
    await send([B.tr(al, true, 3n)], [al.kp]);
    const sk = await attempt([rc.resTaker(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, reserve: R.RL, takerPortfolio: al.pfl, takerOwner: al.kp.publicKey, kind: "sink" })], [al.kp]);
    check("R108.1.sink-into-broke-reserve-core-refuses", !sk.landed && (sk.code === 108 || sk.code === 107), `SINK 3 into a reserve with free capital ${f.capital - f.totalIm}: ${sk.landed ? "LANDED" : "refused " + sk.code} (want Core 108 fee / 107 IM)`);
    const ft = await tokFor(funder.publicKey, 10_000_000n);
    await runExit("R108.2.client-deposits-then-exits", B, al, "alice's full exit with a client deposit into the receiver (108/107 cure)", { want: "sink",
      extra: { fund: { depositor: funder.publicKey, sourceToken: ft, mint: MINT, vault: VAULT, amount: 1_000_000n, minFree: f.capital + 1n } } }); });
  // RX: anyone may create reserves (op 8). An outsider donates a pair with the top cap and NO free capital; the client skips it
  // for a SINK (the reserve is the buyer: 108) and the holder's exit lands through the funded pair
  await section("RX", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n);
    const Rb = await B.mkRes({ fund: 1_000_100n }); const Rg = await B.mkRes({ seed: 999n }); if (!Rb || !Rg) { check("RX.reserves", false, "no reserves on this ELF"); return; }
    await send([B.tr(al, true, 3n)], [al.kp]);
    const all = await rx.findReserves(conn, P, DEX, B.PDA, B.LP);
    const r = await runExit("RX1.skips-broke-donated-reserve", B, al, `alice's full exit with ${all.length} reserves (the unfunded donated pair has the larger cap 1000 vs 999)`, { want: "sink", extra: { reserves: all } });
    check("RX2.funded-reserve-chosen", !!r && r.r.desc.some((d) => d.includes(Rg.RL.toBase58().slice(0, 8))), `the SINK went to ${r?.r.desc.find((d) => d.startsWith("RC Sink")) ?? "?"} (funded long reserve ${Rg.RL.toBase58().slice(0, 8)}, broke ${Rb.RL.toBase58().slice(0, 8)})`); });
  // R122: own dust + a leg on another market: GIVE checks tiny's whole-portfolio IM (K:420), so every other leg must be refreshed
  // this slot (122, K:397); the client prefixes RefreshLeg for each and passes the markets
  await section("R122", async () => { const { B, tiny } = await adlBook({ id: "R122", tiny: true, res: true });
    const R = B.res(); if (!R) { check("R122.reserves", false, "no reserves on this ELF"); return; }
    const B2 = await mkBook(); const cp = await mkTaker(1_000_000_000n);
    const p2 = coreTrade(P, { dex: DEX, market: B2.MK, longPortfolio: tiny!.pfl, longOwner: tiny!.kp.publicKey, shortPortfolio: cp.pfl, shortOwner: cp.kp.publicKey, mode: TRADE_MODE.OPEN, qty: U });
    p2.keys.push({ pubkey: B.MK, isSigner: false, isWritable: false }); // Core verifies tiny's other leg against its live Market (trailing account)
    await expectLand("R122.0.tiny-second-market", [B.rf(tiny!), p2], [tiny!.kp, cp.kp], "tiny opens 1 unit long P2P on a second market (her first leg refreshed: Core checks her whole-portfolio IM)");
    await waitSlots(2n);
    const g = await attempt([rc.resTaker(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, reserve: R.RL, takerPortfolio: tiny!.pfl, takerOwner: tiny!.kp.publicKey, kind: "give", markets: [B2.MK] })], [tiny!.kp]);
    check("R122.1.give-stale-leg-core-122", !g.landed && g.code === 122, `GIVE without refreshing the other leg: ${g.landed ? "LANDED" : "refused " + g.code} (want Core 122)`);
    await runExit("R122.2.client-refreshes-then-exits", B, tiny!, "tiny's full exit (RefreshLeg of the other market first)", { want: "give+sink" });
    const l2 = await legIn(tiny!.pfl, B2.MK); check("R122.3.other-leg-untouched", !!l2 && l2.rawBasis === U, `tiny's other-market leg ${legStr(l2)}`); });
  // R115: a 100%-ADL'd side (oi 0, raw > 0): any open there is Core 115 (K:529); the holder's route is Core Op 13 on her own leg (ACTIVE, oi 0)
  await section("R115", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), vic = await mkTaker(1_000_000_000n), z = await mkTaker(1_000_000_000n);
    const donor = await tokFor(funder.publicKey, 1_000_000_000n), liqTok = await tokFor(funder.publicKey);
    await expectLand("R115.0a.alice-rc-long-10", [B.tr(al, true, 10n * U)], [al.kp], "alice buys 10 through the RC (LP short 10)");
    await expectLand("R115.0b.vic-rc-short-10", [B.tr(vic, false, 10n * U)], [vic.kp], "vic sells 10 through the RC (LP flat; vic is the only short)");
    await levUp(B, vic, 6n * U);
    await send([depositBuffer(P, V, { market: B.MK, depositor: funder.publicKey, sourceToken: donor, amount: 300_000_000n })], []);
    const x0 = await B.st(); const pushes = await pushDir(B.MK, (x0.mark * 108n) / 100n);
    await expectLand("R115.1.vic-bankrupt", [liquidate(P, V, { market: B.MK, portfolio: vic.pfl, liquidatorToken: liqTok, mode: 0 })], [], `mark +8% in ${pushes} updates; the only short is liquidated bankrupt`);
    await send([B.sync(vic)], []).catch(() => undefined);
    const m = parseMarket(await acct(B.MK)); check("R115.2.long-side-wiped", m.oiLong === 0n && m.rawBasisLong > 0n, `long oi ${m.oiLong}, raw ${m.rawBasisLong}`);
    await expectFail("R115.3.open-core-115", [B.tr(z, true, U)], [z.kp], 115, "an RC open buying on the wiped long side (Core postAdlRawAdd, K:529)");
    await runExit("R115.4.cleardeadleg-own", B, al, "alice's full exit on the wiped side", { want: "clearOwn" });
    const ra = await B.rec(al); check("R115.5.record-synced", !!ra && ra.mag === 0n, `alice record ${ra?.mag}; ${lpStr(await B.st())}`); });
  // R106: oracle stale (> maxStaleness) on ACTIVE: mode 2/3 needs a fresh oracle (K:1067, 106); the route is StartWindDown + Op 13 own leg
  await section("R106", async () => { const { B, bob } = await duBook("R106", { maxStaleness: 150n });
    await waitSlots(160n);
    const R = B.res();
    if (R) { const c = await attempt([rc.cure(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, lpPortfolio: B.LP, rcPda: B.PDA, reserve: R.RL })], []);
      check("R106.1.cure-stale-core-106", !c.landed && c.code === 106, `CURE with the oracle stale: ${c.landed ? "LANDED" : "refused " + c.code} (want Core 106)`); }
    await runExit("R106.2.winddown-route", B, bob, "bob's full exit with a stale oracle", { want: "windDown+clearOwn" }); });
  // R1032: a SINK with someone else's record is refused (1032); with her own it lands (the client derives it)
  await section("R1032", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), ev = await mkTaker(2_000_000_000n);
    const R = await B.mkRes(); if (!R) { check("R1032.reserves", false, "no reserves on this ELF"); return; }
    await send([B.tr(al, true, 3n)], [al.kp]); await send([B.tr(ev, true, 2n)], [ev.kp]);
    const sk = (rec?: PublicKey) => rc.resTaker(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, reserve: R.RL, takerPortfolio: al.pfl, takerOwner: al.kp.publicKey, kind: "sink", takerRec: rec });
    await expectFail("R1032.1.foreign-record", [sk(rc.deriveTakerRec(RP, B.CFG, ev.pfl)[0])], [al.kp], RERR.recMismatch, "alice's SINK naming eve's record");
    await runExit("R1032.2.own-record", B, al, "alice's full exit (3 atoms ≤ SINK_MAX)", { want: "sink" });
    const ra = await B.rec(al); check("R1032.3.record-follows", !!ra && ra.mag === 0n, `alice record ${ra?.mag} after sinking her whole leg`);
    // mixed leg: eve's record 2 (RC) of a 5-atom leg (3 P2P); a SINK of 1 lowers the record by the covered burn (1)
    const cp = await mkTaker(1_000_000_000n); await send([B.p2p(ev, cp, 3n)], [ev.kp, cp.kp]);
    await expectLand("R1032.4a.mixed-sink-1", [rc.resTaker(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, reserve: R.RL, takerPortfolio: ev.pfl, takerOwner: ev.kp.publicKey, kind: "sink", qty: 1n })], [ev.kp], "eve (leg 5, record 2) sinks 1 atom");
    const re = await B.rec(ev); const le = await legIn(ev.pfl, B.MK);
    check("R1032.4.mixed-sink-record", !!re && re.mag === 1n && !!le && le.rawBasis === 4n, `eve leg ${legStr(le)}, record ${re?.mag} (want 4 / 1: the covered burn leaves the record)`);
    const x = await B.st(); check("R1032.5.aggregates", x.c.rcLong === 1n, `cfg rcLong ${x.c.rcLong} == Σ long records (eve 1, alice 0)`); });
  // RB: reserve drain guards and bounds (each 1023 = RErr.badParams unless named)
  await section("RB", async () => { const B = await mkBook(); const al = await mkTaker(2_000_000_000n), sm = await mkTaker(2_000_000_000n);
    const R = await B.mkRes(); if (!R) { check("RB.reserves", false, "no reserves on this ELF"); return; }
    await send([B.tr(al, false, 10n * U)], [al.kp]); await send([B.tr(sm, true, 20n)], [sm.kp]);
    const cureIx = (res: PublicKey) => rc.cure(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, lpPortfolio: B.LP, rcPda: B.PDA, reserve: res });
    const rt = (t: Taker, res: PublicKey, kind: "sink" | "give", qty?: bigint) => rc.resTaker(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, reserve: res, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, kind, qty });
    await expectFail("RB1.cure-no-dust", [cureIx(R.RL)], [], RERR.badParams, "CURE when the LP's leg is not Core dust (LP long 10)");
    await expectFail("RB2.sink-over-max", [rt(sm, R.RL, "sink", 5n)], [sm.kp], RERR.badParams, "SINK of 5 atoms (> SINK_MAX 4)");
    await expectFail("RB3.sink-wrong-side", [rt(sm, R.RS, "sink", 1n)], [sm.kp], RERR.badParams, "SINK of a long into the SHORT reserve (Core would net, not hand off)");
    await expectFail("RB4.give-not-dust", [rt(sm, R.RL, "give")], [sm.kp], RERR.badParams, "GIVE to a holder whose leg is not Core dust");
    await expectFail("RB5.reserve-is-lp", [rt(sm, B.LP, "sink", 1n)], [sm.kp], RERR.resMismatch, "the LP named as the reserve");
    await expectFail("RB6.reserve-not-rc-owned", [rt(sm, al.pfl, "sink", 1n)], [sm.kp], RERR.resMismatch, "a user portfolio named as the reserve");
    await expectFail("RB7.seed-over-max", [rc.seed(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, resLong: R.RL, resShort: R.RS, qty: 1001n })], [], RERR.badParams, "Seed of 1001 (> RES_SEED_MAX 1000)");
    await expectFail("RB7b.seed-total-cap", [rc.seed(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, resLong: R.RL, resShort: R.RS, qty: 1n })], [], RERR.badParams, "Seed of 1 more onto reserves already at cap 1000 (inventory ≤ RES_SEED_MAX)");
    await expectFail("RB7c.seed-huge-rc-refuses", [rc.seed(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, resLong: R.RL, resShort: R.RS, qty: 1_000_000_000n })], [], RERR.badParams, "Seed of 1e9 atoms: the RC's own qty bound refuses it (1023) before the CPI (without it Core refuses with its own code)");
    const B2 = await mkBook(); const R2 = await B2.mkRes();
    if (R2) await expectFail("RB8.other-cfg-reserve", [rt(sm, R2.RL, "sink", 1n)], [sm.kp], RERR.resMismatch, "another cfg's reserve");
    await runExit("RB10.small-holder-exits", B, sm, "sm's full exit (20 atoms > SINK_MAX; the LP is on her side: a plain hand-off)", { want: "close" }); });
  // RF: a reserve AT the floor (cap ≤ RES_FLOOR 256) cannot GIVE: its inventory is kept for CUREs (own-dust holder, ADL'd book)
  await section("RF", async () => { const { B, tiny } = await adlBook({ id: "RF", tiny: true, res: true, resSeed: 256n }); const R = B.res();
    if (!R) { check("RF.reserves", false, "no reserves on this ELF"); return; }
    const c = await capOf(B.MK, R.RL); const tc = await capOf(B.MK, tiny!.pfl);
    await expectFail("RF1.give-at-floor", [rc.resTaker(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, reserve: R.RL, takerPortfolio: tiny!.pfl, takerOwner: tiny!.kp.publicKey, kind: "give" })], [tiny!.kp], RERR.badParams,
      `GIVE into tiny's dust leg (cap ${tc}) from a reserve with cap ${c} ≤ RES_FLOOR 256`); });
  // RU: GIVE needs the dust leg to be RC-covered (a P2P-only dust holder is outside the RC: Core's own dust rules apply)
  await section("RU", async () => { const { B, tinyP } = await adlBook({ id: "RU", tinyP: true, res: true }); const R = B.res();
    if (!R) { check("RU.reserves", false, "no reserves on this ELF"); return; }
    const tl = await legOf(tinyP!.pfl); const tc = await capOf(B.MK, tinyP!.pfl);
    await expectLand("RU0.initrec", [rc.initRec(RP, { cfg: B.CFG, payer: tinyP!.kp.publicKey, takerPortfolio: tinyP!.pfl })], [tinyP!.kp], `P2P-only tinyP (${legStr(tl)}, cap ${tc}) creates an empty record`);
    await expectFail("RU1.give-uncovered", [rc.resTaker(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, reserve: R.RL, takerPortfolio: tinyP!.pfl, takerOwner: tinyP!.kp.publicKey, kind: "give" })], [tinyP!.kp], RERR.badParams, "GIVE into a dust leg the record does not cover"); });
  // RM: a reserve below RES_MIN (cap 2) cannot CURE
  await section("RM", async () => { const { B } = await duBook("RM", undefined, { resSeed: 2n }); const R = B.res();
    if (!R) { check("RM.reserves", false, "no reserves on this ELF"); return; }
    const c = await capOf(B.MK, R.RL);
    await expectFail("RM1.cure-below-min", [rc.cure(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, lpPortfolio: B.LP, rcPda: B.PDA, reserve: R.RL })], [], RERR.badParams, `CURE from a long reserve with cap ${c} < RES_MIN 3`); });
  // RW: WINDDOWN: CURE and GIVE are ACTIVE-only (1023); both holders exit by Core Op 13 on their own legs
  await section("RW", async () => { const { B, bob, tiny } = await duBook("RW", { maxStaleness: 150n }, { tiny: true }); const R = B.res();
    if (!R) { check("RW.reserves", false, "no reserves on this ELF"); return; }
    await waitSlots(160n);
    await expectLand("RW0.start-wind-down", [startWindDown(P, { market: B.MK })], [], "permissionless Core Op 14 after maxStaleness");
    await expectFail("RW1.cure-winddown", [rc.cure(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, lpPortfolio: B.LP, rcPda: B.PDA, reserve: R.RL })], [], RERR.badParams, "CURE on WINDDOWN");
    await expectFail("RW2.give-winddown", [rc.resTaker(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, rcPda: B.PDA, reserve: R.RL, takerPortfolio: tiny!.pfl, takerOwner: tiny!.kp.publicKey, kind: "give" })], [tiny!.kp], RERR.badParams, "GIVE on WINDDOWN");
    await runExit("RW3.tiny-exits", B, tiny!, "WINDDOWN: tiny's full exit", { want: "clearOwn" });
    await runExit("RW4.bob-exits", B, bob, "WINDDOWN: bob's full exit", { want: "clearOwn" }); });
  // RG: a 2nd CURE on the same dust event is refused (the first left the LP's cap > 0)
  await section("RG", async () => { const { B } = await duBook("RG"); const R = B.res(); if (!R) { check("RG.reserves", false, "no reserves on this ELF"); return; }
    const c = () => rc.cure(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, lpPortfolio: B.LP, rcPda: B.PDA, reserve: R.RL });
    // RG3 runs first, while the LP's leg is still Core dust, so only the same-side check can refuse it
    await expectFail("RG3.cure-wrong-side-reserve", [rc.cure(RP, { cfg: B.CFG, percolator: P, dex: DEX, market: B.MK, lpPortfolio: B.LP, rcPda: B.PDA, reserve: R.RS })], [], RERR.badParams, "CURE from the short reserve into the LP's long Core-dust leg (cap 0)");
    await expectLand("RG1.first-cure", [c()], [], "permissionless CURE of the LP's dust long");
    await expectFail("RG2.second-cure", [c()], [], RERR.badParams, "a second CURE (the LP's cap is now > 0)"); });


  // ============ SP: r4 #5 (Clerk C15) reduceQty's split path: the LP's short absorbs only part of alice's full close on the ADL'd
  // long side; Core's netting would hand off her remaining close cap and OPEN the 1-atom remainder (a flip). The RC caps the order.
  await section("SP", async () => { const { B, al } = await adlBook({ id: "SP", alQ: 60n * U - 6n });
    const zed = await mkTaker(20_000_000_000n);
    // alice's raw 59.999994 on the ADL'd long side (oi 80 / raw 90) and an LP short of 1 atom: Core's mode-1 netting of that atom burns
    // ⌈1·90/80⌉ = 2 raw of hers, which lowers her remaining close cap by 1 more than the atom it closed (client model, lane model/rq-find.ts)
    const lpCap = rp.simCap(await simOf(B, al), "lp", 1);
    await expectLand("SP1.zed-rc-buy", [B.tr(zed, true, lpCap + 1n)], [zed.kp], `zed buys ${fx(lpCap + 1n)} through the RC (the LP's long ${fx(lpCap)} -> short 1 atom)`);
    const ll = await legOf(B.LP); check("SP1b.lp-short-1", !!ll && ll.sideName === "short" && ll.rawBasis === 1n, `LP ${ll ? ll.sideName + " raw " + ll.rawBasis : "flat"}`);
    const s = await simOf(B, al); const capT = rp.simCap(s, "t", 1); const w = { ...s, t: { ...s.t }, lp: { ...s.lp } }; const e = rp.m4(w, "lp", "t", capT);
    const rq = rp.reduceQty(s, true, capT, capT);
    check("SP1c.model-flip-state", e === null && w.t.side === 2 && rq === capT - 1n, `alice raw ${s.t.raw}, close cap ${capT}; Core's netting of a plain ${fx(capT)} sell: ${e === null ? (w.t.side === 2 ? "lands and FLIPS alice short " + w.t.raw + " raw" : "lands, no flip") : "refused " + e}; reduceQty sizing ${rq}`);
    const pr = await predict(B, al, capT, false); const a = await attempt([B.rf({ pfl: B.LP }), B.rf(al), B.tr(al, false, capT)], [al.kp]);
    check("SP2.full-close-no-flip", a.landed, `alice sells her whole leg ${fx(capT)} against the LP's 1-atom short: ${a.landed ? "landed" : "REFUSED " + a.code}`);
    const lg = await landInfo("SP2", a, pr); const pa = await legOf(al.pfl); const ra = await B.rec(al);
    check("SP2b.alice-flat-no-open", !pa && !!ra && ra.mag === 0n, `alice ${pa ? pa.sideName + " " + pa.rawBasis : "flat"}, record ${ra?.mag} (a flip would leave her short)`);
    check("SP2c.reduceqty-split-path", !a.landed || !lg?.plan || (lg.plan.kind === 0 && lg.plan.q2 === rq), `the RC's last order ${lg?.plan?.q2 ?? "?"} = reduceQty's split-path sizing ${rq} (< close cap ${capT}); ${planStr(lg?.plan ?? null)}`); });

  // ============ MX: r4 #5 (Clerk C15) mixed leg: record 10 + 5 P2P. A close inside the record is quoted at mark; a close past it
  // pays the spread on the whole order (the uncovered part is a hand-off, W-gated)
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
    x = await B.st(); const r2 = await B.rec(al); const pa = await legOf(al.pfl);
    check("MX3.record-and-w", !!r2 && r2.mag === 0n && !!pa && pa.rawBasis === 3n * U && x.W >= x.lpMag, `alice long ${pa ? fx(pa.rawBasis) : "flat"} (P2P rest), record ${r2?.mag}; ${lpStr(x)}`); });

  // ============ TLB: r4 #3. λ tie exact (λ 10x · im 10% = 1e8, fee 0). The v3 lock lets the LP withdraw down to W ≤ N(C), where its IM
  // for W on the NON-ADL'd side is exactly C; a covered exit that hands W to the LP on the ADL'd side needs that IM PLUS Core's ADL dust
  // margin ⌈W/2e6⌉ (K:263, K:282), so Core refuses it 107. v4 locks C at Core's own requirement (`lpImCovers`) and the exit lands.
  await section("TLB", async () => {
    const B = await mkBook({ mkt: { imBps: 1000n, mmBps: 500n, tradeFeeBps: 0n }, d: { lambdaBps: 100_000n, spreadBps: 0n, utilMaxBps: 0n, lev: [500n, 1000n, 1000n] } });
    const mA = await mkTaker(2_000_000_000n), vic = await mkTaker(1_000_000_000n), al = await mkTaker(10_000_000_000n), bo = await mkTaker(10_000_000_000n);
    const mB = await mkTaker(2_000_000_000n), yy = await mkTaker(2_000_000_000n);
    const donor = await tokFor(funder.publicKey, 1_000_000_000n), liqTok = await tokFor(funder.publicKey);
    // P2P only: mallory long / vic short 10 and a healthy pair mB long / yy short 5 (keeps the long side's oi > 0 after the ADL),
    // vic levered to Core IM, mark +14%, vic liquidated bankrupt -> the long side is ADL'd (oi 5 < raw 15)
    await send([B.p2p(mA, vic, 10n * U)], [mA.kp, vic.kp]); await send([B.p2p(mB, yy, 5n * U)], [mB.kp, yy.kp]); await levUp(B, vic, 6n * U);
    await send([depositBuffer(P, V, { market: B.MK, depositor: funder.publicKey, sourceToken: donor, amount: 300_000_000n })], []);
    let x = await B.st(); const pushes = await pushDir(B.MK, (x.mark * 114n) / 100n);
    await expectLand("TLB0.p2p-adl", [liquidate(P, V, { market: B.MK, portfolio: vic.pfl, liquidatorToken: liqTok, mode: 0 })], [], `P2P victim liquidated bankrupt after ${pushes} updates (long side ADL'd, LP flat)`);
    await expectLand("TLB0b.alice-rc-long-50", [B.tr(al, true, 50n * U)], [al.kp], "alice buys 50 through the RC (LP short 50, short side not ADL'd)");
    await expectLand("TLB0c.bob-rc-short-50", [B.tr(bo, false, 50n * U)], [bo.kp], "bob sells 50 through the RC (LP flat; W = 50 from the two records)");
    x = await B.st(); const W = x.W, Px = x.mark, lam = x.c.lambdaBps;
    const cdiv = (a: bigint, b: bigint) => (a + b - 1n) / b;
    let cMin = cdiv(W * Px, lam * 100n); while (rc.nCap(cMin - 1n, lam, Px) >= W) cMin--; while (rc.nCap(cMin, lam, Px) < W) cMin++;
    const adl = x.m.oiLong < x.m.rawBasisLong; const imL = cdiv(cdiv(W * Px, 1_000_000n) * x.m.imBps, 10_000n) + (adl ? (W - 1n) / 2_000_000n + 1n : 0n);
    const req = imL < x.m.minMm ? x.m.minMm : imL;
    info("TLB0d.state", `long oi ${x.m.oiLong} raw ${x.m.rawBasisLong}; W ${W}; λ lock C ≥ ${cMin}; Core's IM for W on the ADL'd long side ${req} (dust margin ${adl ? (W - 1n) / 2_000_000n + 1n : 0n}); ${lpStr(x)}`);
    if (x.C > cMin) await expectFail("TLB1.withdraw-to-lambda-limit-refused", await B.lpw(x.C - cMin), [lpAuth], RERR.oiLock, `the LP withdraws down to C = ${cMin} (W ≤ N(C) holds; its long-side IM at W would be ${req}) [r4 #3: landed]`);
    x = await B.st();
    if (x.C > req) await expectLand("TLB2.withdraw-to-core-requirement", await B.lpw(x.C - req), [lpAuth], `the LP withdraws down to C = ${req} = Core's own IM for W on the ADL'd side`);
    else info("TLB2.withdraw-to-core-requirement", `skipped: C ${x.C} already ≤ ${req} (the λ-limit withdrawal landed)`);
    const a = await attempt([B.rf(al), B.tr(al, false, 50n * U)], [al.kp]);
    check("TLB3.covered-exit-after-max-withdraw", a.landed, `alice's covered close 50 hands her long to the flat LP on the ADL'd side (Core mode 2: LP IM + dust margin): ${a.landed ? "landed" : "REFUSED " + a.code} [r4 #3: Core 107]`);
    x = await B.st(); info("TLB3b.state", lpStr(x)); });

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
