/**
 * L2 e2e (RiskController v1): the v2.2 growth controller + LevGuard overlay as a companion next to Toly's deployed Lean stack
 * (UNMODIFIED Core d8dee78) on a local surfpool simnet. Toly's percolator-cli builders/parsers for every Core instruction.
 * Shows: dynamic leverage caps applied post-fill and UPDATED by the permissionless crank (ratchet, +1x per epoch, never past target,
 * falls at once), capital-derived capacity N = λ·C/P (refusal, then the same order lands after an LP deposit), kinked IMR at high
 * utilisation, thin-side base IMR, utilisation fee paid to the LP, LevGuard report overlay (size and leverage), dial update by the
 * risk authority, LP withdrawal OI lock, age gate, Init validation, the residual (P2P Core trade bypasses the RC), conservation.
 * Env: SOLANA_RPC_URL, V2_MANIFEST, RISK_ID, RISK_SO, HOME (funder = test-USDC mint authority), OUT_JSON.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, trade as coreTrade, marketParamsProblem } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import * as rc from "../client/risk.js";
import { RERR, RC_CFG_SIZE, deriveRcPda, parseRiskCfg, Dials } from "../client/risk.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected error ${code}`); }
  catch (e: any) {
    const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); const got = m ? parseInt(m[1], 16) : null;
    check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + errText(e).slice(0, 160)} (want ${code})`);
  }
}
async function expectLand(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  try { await send(ixs, signers); check(id, true, `${why}: landed`); return true; }
  catch (e: any) { check(id, false, `${why}: REFUSED ${errText(e).replace(/\s+/g, " ").slice(0, 220)}`); return false; }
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
async function waitSlots(n: bigint) { const s0 = await slotNow(); while ((await slotNow()) < s0 + n) await new Promise((r) => setTimeout(r, 300)); }

async function main() {
  console.log(`risk e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} risk ${RP.toBase58()}`);
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = LEAN_CODE.percolator; const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (d8dee78)`);
    const rp = await acct(RP); const rpd = await acct(new PublicKey(rp.subarray(4, 36))); const local = fs.readFileSync(process.env.RISK_SO!);
    const rsha = crypto.createHash("sha256").update(rpd.subarray(45, 45 + local.length)).digest("hex");
    check("C0.risk-hash", rsha === crypto.createHash("sha256").update(local).digest("hex"), `on-chain RiskController sha256 ${rsha.slice(0, 16)}… == local build (${local.length} B)`);
  }
  await conservation("C1.conservation-start");

  const [riskAuth, lpAuth, riskKey, eve, feeSink, oracle, lpFunder] = Array.from({ length: 7 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const lpFunderTok = await tokFor(lpFunder.publicKey, 100_000_000_000n), lpAuthTok = await tokFor(lpAuth.publicKey);

  // ---------------- market: 20x Core ceiling (im 500), m = 20 bps/update, oracle never pushed (mark stays $100)
  const params = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 25n, tradeFeeBps: 10n, maxMoveBps: 20n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: feeSink.publicKey };
  const prob = marketParamsProblem(params as any); if (prob) throw new Error(`market params: ${prob}`);
  const mkMarket = async () => { const m = await newAcct(P, MARKET_SIZE); await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params })], [m.kp]); return m.kp.publicKey; };
  const MKT = await mkMarket(), MKT2 = await mkMarket();
  const dials = (o: Partial<Dials> = {}): Dials => ({
    lambdaBps: 10_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 200n,
    thr: [5_000_000_000n, 20_000_000_000n, 100_000_000_000n], lev: [500n, 1000n, 2000n], epochSlots: 12n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1,
    riskAuth: riskAuth.publicKey, lpAuth: lpAuth.publicKey, riskKey: riskKey.publicKey, ...o });
  const mkInit = async (market: PublicKey, d: Dials, o: { pdaOverride?: PublicKey } = {}) => {
    const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    const ix = rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: o.pdaOverride ?? pda, bump, dials: d });
    return { cfg, lp, pda, bump, ixs: [cfg.ix, lp.ix, ix], signers: [cfg.kp, lp.kp] };
  };

  // ---------------- I0: Init validation (dials inside Core's envelope and the v2.2 bounds)
  { const t = await mkInit(MKT2, dials({ lLaunch: 2500n })); await expectFail("I0.launch-above-core-ceiling", t.ixs, t.signers, RERR.badParams, "L_launch 25x > L_tier = 1e6/imBps = 20x"); }
  { const t = await mkInit(MKT2, dials({ spreadBps: 60n, utilMaxBps: 200n })); await expectFail("I0.fee-exceeds-exec-clamp", t.ixs, t.signers, RERR.badParams, "spread 60 + util max 200 >= im-mm 250 (Core exec-price clamp K:836)"); }
  { const t = await mkInit(MKT2, dials({ lev: [500n, 400n, 2000n] })); await expectFail("I0.tier-table-not-monotone", t.ixs, t.signers, RERR.badParams, "tier leverage 5x/4x/20x"); }
  { const other = await newAcct(RP, RC_CFG_SIZE); const t = await mkInit(MKT2, dials(), { pdaOverride: deriveRcPda(RP, other.kp.publicKey)[0] });
    await expectFail("I0.pda-of-another-cfg", t.ixs, t.signers, RERR.badPda, "LP owner PDA derived from a different cfg"); }

  const I1 = await mkInit(MKT, dials());
  await send(I1.ixs, I1.signers);
  const CFG = I1.cfg.kp.publicKey, LP = I1.lp.kp.publicKey, PDA = I1.pda;
  {
    const c = parseRiskCfg(await acct(CFG)), f = parsePortfolio(await acct(LP));
    check("I1.init-birth", f.owner.equals(PDA) && c.lpPortfolio.equals(LP) && c.market.equals(MKT) && c.lTier === 2000n && c.ceilX100 === 200n && c.lLaunch === 200n,
      `LP portfolio owner = RC PDA ${PDA.toBase58().slice(0, 8)}…; L_tier ${c.lTier} (=1e6/500), stored ceiling ${c.ceilX100} = L_launch`);
  }
  const cfg = async () => parseRiskCfg(await acct(CFG));
  const lpEq = async () => { const f = parsePortfolio(await acct(LP)); return f.capital + f.totalLockedMm; };
  const state = async () => {
    const m = parseMarket(await acct(MKT)), f = parsePortfolio(await acct(LP)), c = await cfg();
    const leg = f.legs[0]; const lpMag = leg ? leg.rawBasis : 0n; const lpLong = leg?.sideName === "long";
    const C = f.capital + f.totalLockedMm; const N = rc.nCap(C, c.lambdaBps, m.markPrice);
    const uL = m.oiLong - (lpLong ? lpMag : 0n), uS = m.oiShort - (!lpLong ? lpMag : 0n);
    return { m, f, c, C, N, uL, uS, lpMag, lpLong, mark: m.markPrice };
  };
  // LP capital: Core Op 6 is permissionless
  await send([depositCollateral(P, V, { portfolio: LP, depositor: lpFunder.publicKey, sourceToken: lpFunderTok, amount: 10_000_000_000n })], [lpFunder]);
  check("D1.lp-deposit-permissionless", (await lpEq()) === 10_000_000_000n, `LP equity ${await lpEq()} after a plain Core DepositCollateral (no RC op)`);

  const mkTaker = async (cap: bigint) => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  const tr = (t: { kp: Keypair; pfl: PublicKey }, buys: boolean, qty: bigint, o: { cfgKey?: PublicKey; lp?: PublicKey; pda?: PublicKey; market?: PublicKey; limitPx?: bigint } = {}) =>
    rc.trade(RP, { cfg: o.cfgKey ?? CFG, percolator: P, dex: DEX, market: o.market ?? MKT, lpPortfolio: o.lp ?? LP, rcPda: o.pda ?? PDA, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty, limitPx: o.limitPx });
  const lInForce = (c: rc.RiskCfg) => (c.ceilX100 < c.lastTarget ? c.ceilX100 : c.lastTarget);
  const U = 1_000_000n;

  // ---------------- A: leverage cap in force (post-fill on Core's state) and Core's envelope for the same order
  const alice = await mkTaker(1_000_000_000n), bob = await mkTaker(1_000_000_000n);
  await expectLand("A1.small-open", [tr(alice, true, 5n * U)], [alice.kp], "alice buys 5 units ($500) against the RC LP at ≤ 2x");
  await expectFail("A1.limit-price", [tr(alice, true, 1n * U, { limitPx: 100_000_000n })], [alice.kp], RERR.limitPrice, "limit $100.00 below the LP's ask (mark + spread)");
  let c0 = await cfg(); const L0 = lInForce(c0);
  const qA = (1_000_000_000n * L0 * 115n / 10_000n) * U / 100_000_000n; // notional = 1.15 × (L/100) × equity
  await expectFail("A2.leverage-cap-refuses", [tr(bob, true, qA)], [bob.kp], RERR.leverage,
    `bob ($1000) buys ${qA / U} units = 1.15× his limit at the in-force ${L0}x100 (base IMR ${rc.baseImr(500n, L0)} bps); Core alone needs only 5%`);
  { const dave = await mkTaker(1_000_000_000n), carol = await mkTaker(1_000_000_000n);
    await expectLand("A2b.core-envelope-same-order-p2p", [coreTrade(P, { dex: DEX, market: MKT, longPortfolio: dave.pfl, longOwner: dave.kp.publicKey, shortPortfolio: carol.pfl, shortOwner: carol.kp.publicKey, mode: TRADE_MODE.OPEN, qty: qA })], [dave.kp, carol.kp],
      `RESIDUAL R1: the same ${qA / U}-unit open as a direct P2P Core Op 11 (no RC) is bound only by Core's 20x envelope`); }

  // ---------------- K: the permissionless crank updates the cap (ratchet: +1x per epoch, never past target, falls at once)
  const ck = () => rc.crank(RP, { cfg: CFG, market: MKT, lpPortfolio: LP });
  await send([ck()], []); const k1 = await cfg(); await send([ck()], []); const k2 = await cfg();
  check("K0.no-rise-within-epoch", k2.ceilX100 === k1.ceilX100 && k1.ceilX100 < k1.lastTarget, `two back-to-back cranks: ceiling ${k1.ceilX100} -> ${k2.ceilX100} (target ${k1.lastTarget}; epoch ${k1.epochSlots} slots)`);
  await waitSlots(k2.epochSlots + 1n); await send([ck()], []); const k3 = await cfg();
  check("K1.rise-one-step-per-epoch", k3.ceilX100 === (k2.ceilX100 + 100n < k3.lastTarget ? k2.ceilX100 + 100n : k3.lastTarget),
    `after one epoch the crank raised the ceiling ${k2.ceilX100} -> ${k3.ceilX100} (+1x, not straight to target ${k3.lastTarget})`);
  await expectLand("A3.same-order-lands-after-update", [tr(bob, true, qA)], [bob.kp], `bob's ${qA / U}-unit order now lands at the raised ceiling ${lInForce(await cfg())}x100`);
  for (let i = 0; i < 6; i++) { const c = await cfg(); if (c.ceilX100 >= c.lastTarget) break; await waitSlots(c.epochSlots + 1n); await send([ck()], []); }
  { const c = await cfg(); await waitSlots(c.epochSlots + 1n); await send([ck()], []); const c2 = await cfg();
    check("K2.never-past-target", c.ceilX100 === c.lastTarget && c2.ceilX100 === c.lastTarget && c2.ceilX100 === 500n,
      `ceiling climbed to the target ${c.lastTarget} (tier 1 = 5x: book depth C=${(await lpEq()) / U} USDC ≥ $5k) and stays there after another epoch (${c2.ceilX100})`); }

  // ---------------- B: capacity from LP capital, kinked IMR, thin side, utilisation fee to the LP
  const whale = await mkTaker(200_000_000_000n), erin = await mkTaker(1_000_000_000n);
  let s = await state();
  const roomPlus = s.N - s.uL + 5n * U;
  await expectFail("B1.capacity-full", [tr(whale, true, roomPlus)], [whale.kp], RERR.capacityFull, `whale buys ${roomPlus / U} units: users long ${s.uL / U} + that > N = λ·C/P = ${s.N / U} units`);
  const qB = (s.N * 85n) / 100n - s.uL; const eq0 = await lpEq(); const kink = s.c.kinkBps;
  const ufPred = rc.utilFee(s.uL + qB, s.N, kink, s.c.utilMaxBps); const pxPred = (s.mark * (10_000n + s.c.spreadBps + ufPred) + 9_999n) / 10_000n;
  await expectLand("B2.crowd-open-at-85pct", [tr(whale, true, qB)], [whale.kp], `whale buys ${qB / U} units -> u = 85%: kinked IMR ${rc.dynImr(s.uL + qB, s.N, rc.baseImr(500n, 500n), kink)} bps (base ${rc.baseImr(500n, 500n)})`);
  { const spread = (qB * (pxPred - s.mark) + U - 1n) / U; const fee = ((((qB * s.mark) + U - 1n) / U) * 10n + 9_999n) / 10_000n; const d = (await lpEq()) - eq0;
    check("U1.util-fee-paid-to-lp", d === spread - fee && ufPred > 0n, `LP equity +${d} = exec spread ${spread} (px ${pxPred} = mark·(1 + ${s.c.spreadBps} spread + ${ufPred} util bps)) − its Core trade fee ${fee}`); }
  s = await state();
  const qE = s.N - s.uL; // fills capacity exactly: u = 100% -> IMR 100%
  await expectFail("B3.kinked-imr-refuses", [tr(erin, true, qE)], [erin.kp], RERR.leverage,
    `erin ($1000) buys ${qE / U} units ($${qE * 100n / U}): u -> 100% so IMR_dyn = ${rc.dynImr(s.uL + qE, s.N, 2000n, kink)} bps; at base 2000 bps she would need only $${qE * 100n / U / 5n}`);
  await expectLand("B4.thin-side-open-pays-base", [tr(erin, false, qE)], [erin.kp], `erin SELLS ${qE / U} units (the LP's short shrinks: thin side) at base IMR 2000 bps`);

  // ---------------- N: an LP deposit raises capacity; the refused order lands
  s = await state(); const qN = s.N - s.uL + 5n * U;
  await expectFail("N0.over-capacity", [tr(whale, true, qN)], [whale.kp], RERR.capacityFull, `whale +${qN / U} units > N ${s.N / U}`);
  await send([depositCollateral(P, V, { portfolio: LP, depositor: lpFunder.publicKey, sourceToken: lpFunderTok, amount: 20_000_000_000n })], [lpFunder]);
  { const s2 = await state(); await expectLand("N1.lp-deposit-raises-capacity", [tr(whale, true, qN)], [whale.kp], `after +20,000 USDC LP capital N = ${s2.N / U} units: the same ${qN / U}-unit order lands`); }

  // ---------------- L: LevGuard report overlay (risk key), tighten-only; reductions never gated
  const rep = (lCap: bigint, nMult: bigint, key = riskKey) => rc.report(RP, { cfg: CFG, riskKey: key.publicKey, lCapX100: lCap, nMultBps: nMult, attestedDepth: 0n });
  await expectFail("L0.report-needs-risk-key", [rep(0n, 5_000n, eve)], [eve], RERR.unauthorized, "eve signs a report");
  await send([rep(0n, 1_000n)], [riskKey]);
  s = await state();
  await expectFail("L1.report-cuts-capacity", [tr(whale, true, 5n * U)], [whale.kp], RERR.capacityFull, `n_mult 10%: N_eff = ${s.N / 10n / U} units < users long ${s.uL / U} + 5 (N = ${s.N / U})`);
  await expectLand("G1.reduce-never-gated", [tr(alice, false, 5n * U)], [alice.kp], "alice closes her 5-unit long while capacity is over the reported limit");
  await send([rep(250n, 10_000n)], [riskKey]);
  const erin2 = await mkTaker(1_000_000_000n); const qL = 30n * U;
  await expectFail("L2.report-caps-leverage", [tr(erin2, false, qL)], [erin2.kp], RERR.leverage, `l_cap 2.5x: erin2 ($1000) sells ${qL / U} units ($3000, thin side) needs 40% = $1200`);
  await send([rep(0n, 10_000n)], [riskKey]);
  await expectLand("L3.cleared-report-same-order-lands", [tr(erin2, false, qL)], [erin2.kp], "report cleared (l_cap 0, n_mult 100%): the same order lands at 5x (needs $600)");

  // ---------------- D: dials by the risk authority (v2.2 tag 93): a lower table binds at once
  const sd = (key: Keypair, lev: [bigint, bigint, bigint]) => rc.setDials(RP, { cfg: CFG, riskAuth: key.publicKey, market: MKT, lambdaBps: 10_000n, kinkBps: 5_000n, utilMaxBps: 200n, thr: [5_000_000_000n, 20_000_000_000n, 100_000_000_000n], lev });
  await expectFail("D2.dials-need-risk-authority", [sd(eve, [300n, 300n, 300n])], [eve], RERR.unauthorized, "eve sets dials");
  await expectFail("D2.dials-validated", [sd(riskAuth, [300n, 3000n, 3000n])], [riskAuth], RERR.badParams, "tier leverage 30x > L_tier 20x");
  await send([sd(riskAuth, [300n, 300n, 300n])], [riskAuth]); await send([ck()], []);
  { const c = await cfg(); check("D3.lower-table-falls-at-once", c.ceilX100 === 300n && c.lastTarget === 300n, `tier leverage set to 3x: the next crank drops the stored ceiling 500 -> ${c.ceilX100} in one step (target ${c.lastTarget})`); }

  // ---------------- W: LP withdrawals keep the capacity that backs open interest (OI lock)
  const lpw = (key: Keypair, amount: bigint) => [refreshLeg(P, { dex: DEX, market: MKT, portfolio: LP }), rc.lpWithdraw(RP, { cfg: CFG, percolator: P, dex: DEX, lpPortfolio: LP, rcPda: PDA, lpAuth: key.publicKey, destTok: lpAuthTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: MKT, amount })];
  await expectFail("W0.withdraw-needs-lp-authority", lpw(eve, 1_000_000n), [eve], RERR.unauthorized, "eve withdraws LP capital");
  s = await state(); { const mx = [s.uL, s.uS, s.lpMag].reduce((a, b) => (a > b ? a : b)); const cMin = (mx * s.mark) / U; const big = s.C - cMin + 10n * U;
    await expectFail("W1.oi-lock", lpw(lpAuth, big), [lpAuth], RERR.oiLock, `withdraw ${big / U} USDC would leave N < max(users long ${s.uL / U}, users short ${s.uS / U}, |LP| ${s.lpMag / U})`); }
  await expectLand("W2.small-withdraw", lpw(lpAuth, 100_000_000n), [lpAuth], "LP authority withdraws 100 USDC within the lock");
  check("W2.withdraw-arrived", (await tokBal(lpAuthTok)) === 100_000_000n, `LP authority token account ${await tokBal(lpAuthTok)}`);

  // ---------------- S: no side door to the LP; Y: LevGuard age gate on a second market
  { const eveT = await mkTaker(1_000_000_000n);
    await expectFail("S1.lp-only-through-rc", [coreTrade(P, { dex: DEX, market: MKT, longPortfolio: eveT.pfl, longOwner: eveT.kp.publicKey, shortPortfolio: LP, shortOwner: eve.publicKey, mode: TRADE_MODE.OPEN, qty: U })], [eveT.kp, eve], 111, "direct Core Op 11 against the RC LP with eve as 'owner': Core ownerMismatch"); }
  { const Y = await mkInit(MKT2, dials({ minAgeSlots: 1_000_000_000n })); await send(Y.ixs, Y.signers);
    await send([depositCollateral(P, V, { portfolio: Y.lp.kp.publicKey, depositor: lpFunder.publicKey, sourceToken: lpFunderTok, amount: 10_000_000_000n })], [lpFunder]);
    const y = await mkTaker(1_000_000_000n);
    await expectFail("Y1.age-gate", [tr(y, true, U, { cfgKey: Y.cfg.kp.publicKey, lp: Y.lp.kp.publicKey, pda: Y.pda, market: MKT2 })], [y.kp], RERR.tooYoung, "open before t0 + minAge (LevGuard D-j)");
    await expectFail("Y2.cfg-market-binding", [tr(y, true, U, { market: MKT2 })], [y.kp], RERR.bindMismatch, "RC cfg of market 1 with market 2's account"); }

  // ---------------- invariant + conservation
  s = await state();
  const mx = s.uL > s.uS ? s.uL : s.uS;
  check("I2.capacity-invariant", s.lpMag <= mx && s.uL <= s.N && s.uS <= s.N, `|LP| ${s.lpMag / U} ≤ max(users long ${s.uL / U}, users short ${s.uS / U}) ≤ N ${s.N / U} (λ·C/P, C=${s.C / U})`);
  check("I3.fills-counted", s.c.fills >= 7n, `RC fills recorded ${s.c.fills}`);
  await conservation("Z.conservation-end");

  const failed = rows.filter((x) => !x.ok).length;
  const res = { risk: RP.toBase58(), cfg: CFG.toBase58(), lp: LP.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nRISK E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nRISK E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
