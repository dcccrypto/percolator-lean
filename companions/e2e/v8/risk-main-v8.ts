/**
 * v8 port (lane lean-risk-v8) of e2e/risk-e2e.ts: one LP + receivers, Core a653dcf (C0 pins CORE_SHA). Rows unchanged otherwise.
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
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, trade as coreTrade, marketParamsProblem } from "../../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../../work/percolator-cli-local/src/lean/constants.js";
import * as rc from "../../client/risk.js";
import { RERR, RC_CFG_SIZE, deriveRcPda, parseRiskCfg, Dials } from "../../client/risk.js";
// RED runs on a v8 (536 B cfg) ELF set RC_CFG_ALLOC=536
const RC_CFG_ALLOC = Number(process.env.RC_CFG_ALLOC ?? RC_CFG_SIZE);

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const LEGACY = false; // v8: no legacy layouts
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
    const want = { sha256: process.env.CORE_SHA ?? "", len: Number(process.env.CORE_LEN ?? 0) }; const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} pinned ${want.sha256.slice(0, 16)}… (${process.env.CORE_LABEL})`);
    const rp = await acct(RP); const rpd = await acct(new PublicKey(rp.subarray(4, 36))); const local = fs.readFileSync(process.env.RISK_SO!);
    const rsha = crypto.createHash("sha256").update(rpd.subarray(45, 45 + local.length)).digest("hex");
    const wantR = process.env.EXPECT_RISK_SHA ?? ""; // pinned claim (e2e/risk-elf.sha256), not the file we just deployed
    check("C0.risk-hash", wantR.length === 64 && rsha === wantR && rpd.subarray(45 + local.length).every((x) => x === 0),
      `on-chain RiskController sha256 ${rsha.slice(0, 16)}… ${rsha === wantR ? "==" : "!="} pinned ${wantR.slice(0, 16)}… (${local.length} B)`);
  }
  await conservation("C1.conservation-start");

  const [riskAuth, lpAuth, riskKey, eve, feeSink, oracle, lpFunder] = Array.from({ length: 7 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const lpFunderTok = await tokFor(lpFunder.publicKey, 100_000_000_000n), lpAuthTok = await tokFor(lpAuth.publicKey);

  // ---------------- market: 20x Core ceiling (im 500), m = 20 bps/update, oracle never pushed (mark stays $100)
  const params = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 25n, tradeFeeBps: 10n, maxMoveBps: 20n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: funder.publicKey /* M4b: InitRisk is authorised by the market fee recipient (RErr.notAuthority); funder is the InitRisk payer */ };
  const prob = marketParamsProblem(params as any); if (prob) throw new Error(`market params: ${prob}`);
  const mkMarket = async (o: Partial<typeof params> = {}) => { const pr = { ...params, ...o }; const pb = marketParamsProblem(pr as any); if (pb) throw new Error(`market params: ${pb}`);
    const m = await newAcct(P, MARKET_SIZE); await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params: pr })], [m.kp]); return m.kp.publicKey; };
  const MKT = await mkMarket(), MKT2 = await mkMarket(), MKT3 = await mkMarket(), MKT4 = await mkMarket({ initPrice: 270n, maxOi: 10_000_000_000_000n });
  const dials = (o: Partial<Dials> = {}): Dials => ({
    lambdaBps: 10_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 200n,
    thr: [5_000_000_000n, 20_000_000_000n, 100_000_000_000n], lev: [500n, 1000n, 2000n], epochSlots: 12n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1,
    riskAuth: riskAuth.publicKey, lpAuth: lpAuth.publicKey, riskKey: riskKey.publicKey, ...o });
  // v8: one LP + the two receivers RX_L / RX_S (op 12, anyone, once per side); `RX` maps cfg -> receivers
  const RX = new Map<string, { l: PublicKey; s: PublicKey }>(); const rxOf = (cfg: PublicKey) => RX.get(cfg.toBase58())!;
  const mkInit = async (market: PublicKey, d: Dials, o: { pdaOverride?: PublicKey } = {}) => {
    const cfg = await newAcct(RP, RC_CFG_ALLOC), lp = await newAcct(P, PORTFOLIO_SIZE), xl = await newAcct(P, PORTFOLIO_SIZE), xs = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    const ix = rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: o.pdaOverride ?? pda, bump, dials: d });
    const rxIxs = [xl.ix, xs.ix, rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xl.kp.publicKey, rcPda: o.pdaOverride ?? pda, long: true }),
      rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xs.kp.publicKey, rcPda: o.pdaOverride ?? pda, long: false })];
    RX.set(cfg.kp.publicKey.toBase58(), { l: xl.kp.publicKey, s: xs.kp.publicKey });
    return { cfg, lp, pda, bump, ixs: [cfg.ix, lp.ix, ix], signers: [cfg.kp, lp.kp], rxIxs, rxSigners: [xl.kp, xs.kp] };
  };
  const initAll = async (t: Awaited<ReturnType<typeof mkInit>>) => { await send(t.ixs, t.signers); await send(t.rxIxs, t.rxSigners); };
  // LP capital goes into the LP; each receiver gets 5 USDC (its gate: IM(leg + 4 atoms) + fee, minMm floor 1 USDC)
  const fund = (cfgKey: PublicKey, lp: PublicKey, amount: bigint, src = lpFunderTok) => send([depositCollateral(P, V, { portfolio: lp, depositor: lpFunder.publicKey, sourceToken: src, amount }),
    ...[rxOf(cfgKey).l, rxOf(cfgKey).s].map((k) => depositCollateral(P, V, { portfolio: k, depositor: lpFunder.publicKey, sourceToken: src, amount: 5_000_000n }))], [lpFunder]);
  const eqOf = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return f.capital + f.totalLockedMm; };
  // LpWithdraw of `amount` from the LP (src 0), RC-signed and lock-checked; Core RefreshLeg of every RC portfolio holding a leg first
  const lpwBooks = async (cfgKey: PublicKey, lp: PublicKey, pda: PublicKey, mk: PublicKey, key: Keypair, amount: bigint) => {
    const x = rxOf(cfgKey); const out: TransactionInstruction[] = [];
    for (const k of [lp, x.l, x.s]) if (parsePortfolio(await acct(k)).legs.length) out.push(refreshLeg(P, { dex: DEX, market: mk, portfolio: k }));
    out.push(rc.lpWithdraw(RP, { cfg: cfgKey, percolator: P, dex: DEX, lpPortfolio: lp, rxLong: x.l, rxShort: x.s, rcPda: pda, lpAuth: key.publicKey, destTok: lpAuthTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: mk, amount }));
    return out; };

  // ---------------- I0: Init validation (dials inside Core's envelope and the v2.2 bounds)
  { const t = await mkInit(MKT2, dials({ lLaunch: 2500n })); await expectFail("I0.launch-above-core-ceiling", t.ixs, t.signers, RERR.badParams, "L_launch 25x > L_tier = 1e6/imBps = 20x"); }
  { const t = await mkInit(MKT2, dials({ spreadBps: 60n, utilMaxBps: 200n })); await expectFail("I0.fee-exceeds-exec-clamp", t.ixs, t.signers, RERR.badParams, "spread 60 + util max 200 >= im-mm 250 (Core exec-price clamp K:836)"); }
  { const t = await mkInit(MKT2, dials({ lev: [500n, 400n, 2000n] })); await expectFail("I0.tier-table-not-monotone", t.ixs, t.signers, RERR.badParams, "tier leverage 5x/4x/20x"); }
  { const other = await newAcct(RP, RC_CFG_ALLOC); const t = await mkInit(MKT2, dials(), { pdaOverride: deriveRcPda(RP, other.kp.publicKey)[0] });
    await expectFail("I0.pda-of-another-cfg", t.ixs, t.signers, RERR.badPda, "LP owner PDA derived from a different cfg"); }
  { const t = await mkInit(MKT2, dials({ lpAuth: PublicKey.default })); await expectFail("I0.lp-auth-zero", t.ixs, t.signers, RERR.badParams, "zero LP authority would lock the LP capital for good (council r1 #5)"); }
  // v8b (PROD-016): the stress σ of the LP lock is at least 20% (PAD_MIN 2000), at most 50%
  { const t = await mkInit(MKT2, dials({ padBps: 1999n })); await expectFail("I0.pad-below-20pct", t.ixs, t.signers, RERR.badParams, "σ 1999 bps < PAD_MIN 2000: the band σ of the lock would be under 20%"); }
  { const t = await mkInit(MKT2, dials({ padBps: 5001n })); await expectFail("I0.pad-above-max", t.ixs, t.signers, RERR.badParams, "σ 5001 bps > PAD_MAX 5000"); }

  const I1 = await mkInit(MKT, dials());
  await initAll(I1);
  const CFG = I1.cfg.kp.publicKey, LP = I1.lp.kp.publicKey, PDA = I1.pda;
  {
    const c = parseRiskCfg(await acct(CFG)), f = parsePortfolio(await acct(LP));
    const fl = parsePortfolio(await acct(rxOf(CFG).l)), fs = parsePortfolio(await acct(rxOf(CFG).s));
    check("I1.init-birth", f.owner.equals(PDA) && fl.owner.equals(PDA) && fs.owner.equals(PDA) && c.rxLong.equals(rxOf(CFG).l) && c.rxShort.equals(rxOf(CFG).s) && c.lpPortfolio.equals(LP) && c.market.equals(MKT) && c.lTier === 2000n && c.ceilX100 === 200n && c.lLaunch === 200n && c.padBps === rc.PAD_DEFAULT && c.padBps === 2000n && c.version === rc.RC_CFG_VERSION,
      `LP, RX_L and RX_S owner = RC PDA ${PDA.toBase58().slice(0, 8)}…, cfg.rxLong/rxShort set; L_tier ${c.lTier} (=1e6/500), stored ceiling ${c.ceilX100} = L_launch; pad ${c.padBps} (default), cfg version ${c.version}`);
    let bound = true; try { rc.assertCfgBound(c, { percolator: P, dex: DEX, market: MKT }); } catch { bound = false; }
    let foreign = false; try { rc.assertCfgBound(c, { percolator: RP }); } catch { foreign = true; }
    check("I1.client-checks-core-binding", bound && foreign, "client assertCfgBound accepts the cfg for our Core/dex/market and rejects it for another program id (cfg.percolator is set at Init)");
  }
  const cfg = async () => parseRiskCfg(await acct(CFG));
  const lpEq = async () => eqOf(LP);
  // v8: one LP (no ADL in this suite: raw = effective; the receivers stay flat here), users per side = oi − the LP's leg on that side
  const stateOf = async (mk: PublicKey, lp: PublicKey, ck: PublicKey) => {
    const m = parseMarket(await acct(mk)), f = parsePortfolio(await acct(lp)), c = parseRiskCfg(await acct(ck));
    const bL = f.legs.find((l) => l.sideName === "long")?.rawBasis ?? 0n, bS = f.legs.find((l) => l.sideName === "short")?.rawBasis ?? 0n;
    const sNet = bL - bS; const lpMag = sNet < 0n ? -sNet : sNet; const lpLong = sNet > 0n;
    const C = f.capital + f.totalLockedMm; const N = rc.nCap(C, c.lambdaBps, m.markPrice);
    const uL = m.oiLong - bL, uS = m.oiShort - bS;
    return { m, f, c, C, N, uL, uS, lpMag, lpLong, mark: m.markPrice };
  };
  const state = () => stateOf(MKT, LP, CFG);
  // LP capital: Core Op 6 is permissionless
  await fund(CFG, LP, 10_000_000_000n);
  check("D1.lp-deposit-permissionless", (await lpEq()) === 10_000_000_000n, `LP equity ${await lpEq()} after a plain Core DepositCollateral (no RC op)`);

  const mkTaker = async (cap: bigint) => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    // takers hold a little SOL: the first RC fill creates their coverage record (v2) and they pay its rent
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap }),
      SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: kp.publicKey, lamports: 10_000_000 })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  const tr = (t: { kp: Keypair; pfl: PublicKey }, buys: boolean, qty: bigint, o: { cfgKey?: PublicKey; lp?: PublicKey; pda?: PublicKey; market?: PublicKey; limitPx?: bigint } = {}) =>
    rc.trade(RP, { cfg: o.cfgKey ?? CFG, percolator: P, dex: DEX, market: o.market ?? MKT, lpPortfolio: o.lp ?? LP, rxLong: rxOf(o.cfgKey ?? CFG).l, rxShort: rxOf(o.cfgKey ?? CFG).s, rcPda: o.pda ?? PDA, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty, limitPx: o.limitPx });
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
  // r4 #5 (Clerk): K1 is only evidence when the ceiling starts below the target (a straight jump would show), so it requires that
  check("K1.rise-one-step-per-epoch", k2.ceilX100 + 100n <= k3.lastTarget && k3.ceilX100 === k2.ceilX100 + 100n,
    `after one epoch the crank raised the ceiling ${k2.ceilX100} -> ${k3.ceilX100} (+1x, not straight to target ${k3.lastTarget})`);
  await expectLand("A3.same-order-lands-after-update", [tr(bob, true, qA)], [bob.kp], `bob's ${qA / U}-unit order now lands at the raised ceiling ${lInForce(await cfg())}x100`);
  for (let i = 0; i < 6; i++) { const c = await cfg(); if (c.ceilX100 >= c.lastTarget) break; await waitSlots(c.epochSlots + 1n); await send([ck()], []); }
  { const c = await cfg(); await waitSlots(c.epochSlots + 1n); await send([ck()], []); const c2 = await cfg();
    check("K2.never-past-target", c.ceilX100 === c.lastTarget && c2.ceilX100 === c.lastTarget && c2.ceilX100 === 500n,
      `ceiling climbed to the target ${c.lastTarget} (tier 1 = 5x: book depth C=${(await lpEq()) / U} USDC ≥ $5k) and stays there after another epoch (${c2.ceilX100})`); }

  // ---------------- B: capacity from LP capital, kinked IMR, thin side, utilisation fee to the LP
  const whale = await mkTaker(200_000_000_000n), erin = await mkTaker(1_000_000_000n);
  let s = await state();
  // quantities stay positive even when a mutant ELF let users past N (council lean-risk-r4 #5: the RcNoGate run must not abort)
  const pos = (q: bigint) => (q > 0n ? q : U);
  const roomPlus = pos(s.N - s.uL + 5n * U);
  await expectFail("B1.capacity-full", [tr(whale, true, roomPlus)], [whale.kp], RERR.capacityFull, `whale buys ${roomPlus / U} units: users long ${s.uL / U} + that > N = λ·C/P = ${s.N / U} units`);
  const qB = pos((s.N * 85n) / 100n - s.uL); const eq0 = await lpEq(); const kink = s.c.kinkBps;
  const ufPred = rc.utilFee(s.uL + qB, s.N, kink, s.c.utilMaxBps); const pxPred = (s.mark * (10_000n + s.c.spreadBps + ufPred) + 9_999n) / 10_000n;
  await expectLand("B2.crowd-open-at-85pct", [tr(whale, true, qB)], [whale.kp], `whale buys ${qB / U} units -> u = 85%: kinked IMR ${rc.dynImr(s.uL + qB, s.N, rc.baseImr(500n, 500n), kink)} bps (base ${rc.baseImr(500n, 500n)})`);
  { const spread = (qB * (pxPred - s.mark) + U - 1n) / U; const fee = ((((qB * s.mark) + U - 1n) / U) * 10n + 9_999n) / 10_000n; const d = (await lpEq()) - eq0;
    check("U1.util-fee-paid-to-lp", d === spread - fee && ufPred > 0n, `LP equity +${d} = exec spread ${spread} (px ${pxPred} = mark·(1 + ${s.c.spreadBps} spread + ${ufPred} util bps)) − its Core trade fee ${fee}`); }
  s = await state();
  const qE = pos(s.N - s.uL); // fills capacity exactly: u = 100% -> IMR 100%
  await expectFail("B3.kinked-imr-refuses", [tr(erin, true, qE)], [erin.kp], RERR.leverage,
    `erin ($1000) buys ${qE / U} units ($${qE * 100n / U}): u -> 100% so IMR_dyn = ${rc.dynImr(s.uL + qE, s.N, 2000n, kink)} bps; at base 2000 bps she would need only $${qE * 100n / U / 5n}`);
  await expectLand("B4.thin-side-open-pays-base", [tr(erin, false, qE)], [erin.kp], `erin SELLS ${qE / U} units (the LP's short shrinks: thin side) at base IMR 2000 bps`);

  // ---------------- N: an LP deposit raises capacity; the refused order lands
  s = await state(); const qN = pos(s.N - s.uL + 5n * U);
  await expectFail("N0.over-capacity", [tr(whale, true, qN)], [whale.kp], RERR.capacityFull, `whale +${qN / U} units > N ${s.N / U}`);
  await fund(CFG, LP, 20_000_000_000n);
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
  { const sp = (pad: bigint) => rc.setDials(RP, { cfg: CFG, riskAuth: riskAuth.publicKey, market: MKT, lambdaBps: 10_000n, kinkBps: 5_000n, utilMaxBps: 200n,
      thr: [5_000_000_000n, 20_000_000_000n, 100_000_000_000n], lev: [500n, 1000n, 2000n], padBps: pad });
    await expectFail("D2.pad-below-20pct", [sp(1999n)], [riskAuth], RERR.badParams, "SetDials σ 1999 bps < PAD_MIN 2000 (PROD-016: the band σ stays >= 20%)"); }
  await send([sd(riskAuth, [300n, 300n, 300n])], [riskAuth]); await send([ck()], []);
  { const c = await cfg(); check("D3.lower-table-falls-at-once", c.ceilX100 === 300n && c.lastTarget === 300n, `tier leverage set to 3x: the next crank drops the stored ceiling 500 -> ${c.ceilX100} in one step (target ${c.lastTarget})`); }
  // ---------------- G: reduce / flip under TIGHTENED leverage (council r1 #7): a reduce always passes, a flip is an open
  await send([rep(200n, 10_000n)], [riskKey]);
  { const fb = parsePortfolio(await acct(bob.pfl)); const bobQ = fb.legs[0]?.rawBasis ?? 0n; const eqB = fb.capital + fb.totalLockedMm;
    await expectLand("G2.reduce-under-tightened-leverage", [tr(bob, false, 5n * U)], [bob.kp],
      `l_cap 2x (in force 200x100; bob long ${bobQ / U} units on ~$${eqB / U}): bob sells 5 units (reduce, never gated)`);
    const qF = 60n * U;
    await expectFail("G3.flip-under-tightened-leverage", [tr(bob, false, qF)], [bob.kp], RERR.leverage,
      `bob sells ${qF / U} units -> short ${(qF - bobQ + 5n * U) / U}: a flip is risk-increasing, needs 50% at 2x > his ~$${eqB / U}`); }
  await send([rep(0n, 10_000n)], [riskKey]);

  // ---------------- W: LP withdrawals keep the capacity that backs open interest (OI lock)
  const lpw = (key: Keypair, amount: bigint) => lpwBooks(CFG, LP, PDA, MKT, key, amount);
  await expectFail("W0.withdraw-needs-lp-authority", await lpw(eve, 1_000_000n), [eve], RERR.unauthorized, "eve withdraws LP capital");
  s = await state(); { // v8: the LP's whole Core-free capital (Core's own withdraw check passes): the LP lock keeps IM + fee + pad
    // on both worst-case sides (its leg + every RC record + receivers), so the RC refuses (1029). v8h (option B): while records are open
    // on an ACTIVE market the LP guard answers first: 1036 (the 1029 check still runs when the guard is released: rc-optb-e2e.ts OBW)
    const fL = parsePortfolio(await acct(LP)); let big = fL.capital + fL.totalLockedMm - fL.totalIm - 10n * U; if (big > fL.capital) big = fL.capital;
    const ix = [refreshLeg(P, { dex: DEX, market: MKT, portfolio: LP }),
      rc.lpWithdraw(RP, { cfg: CFG, percolator: P, dex: DEX, lpPortfolio: LP, rxLong: rxOf(CFG).l, rxShort: rxOf(CFG).s, rcPda: PDA, lpAuth: lpAuth.publicKey, destTok: lpAuthTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market: MKT, amount: big })];
    await expectFail("W1.oi-lock", ix, [lpAuth], RERR.recordsOpen, `the LP withdraws ${big / U} USDC (all its Core-free capital): its IM + fee + pad for the long side it may receive (records long ${s.c.rcLong / U}) would not be covered (users long ${s.uL / U}, short ${s.uS / U})`); }
  // v8h (option B): a withdrawal within the v8c lock is refused too while records are open (was: lands, 100 USDC arrived)
  await expectFail("W2.small-withdraw", await lpw(lpAuth, 100_000_000n), [lpAuth], RERR.recordsOpen, "LP authority withdraws 100 USDC within the v8c lock (records open: refused 1036)");
  check("W2.withdraw-arrived", (await tokBal(lpAuthTok)) === 0n, `LP authority token account ${await tokBal(lpAuthTok)} (nothing left the LP)`);

  // ---------------- S: no side door to the LP; Y: LevGuard age gate on a second market
  { const eveT = await mkTaker(1_000_000_000n);
    await expectFail("S1.lp-only-through-rc", [coreTrade(P, { dex: DEX, market: MKT, longPortfolio: eveT.pfl, longOwner: eveT.kp.publicKey, shortPortfolio: LP, shortOwner: eve.publicKey, mode: TRADE_MODE.OPEN, qty: U })], [eveT.kp, eve], 111, "direct Core Op 11 against the RC LP with eve as 'owner': Core ownerMismatch"); }
  { const Y = await mkInit(MKT2, dials({ minAgeSlots: 1_000_000_000n })); await initAll(Y);
    await fund(Y.cfg.kp.publicKey, Y.lp.kp.publicKey, 10_000_000_000n);
    const y = await mkTaker(1_000_000_000n);
    await expectFail("Y1.age-gate", [tr(y, true, U, { cfgKey: Y.cfg.kp.publicKey, lp: Y.lp.kp.publicKey, pda: Y.pda, market: MKT2 })], [y.kp], RERR.tooYoung, "open before t0 + minAge (LevGuard D-j)");
    await expectFail("Y2.cfg-market-binding", [tr(y, true, U, { market: MKT2 })], [y.kp], RERR.bindMismatch, "RC cfg of market 1 with market 2's account"); }

  // ================= X: council lean-risk-r1 attacker rows (P2P open via Core Op 11, then close INTO the RC LP).
  // Every X book has its own market, cfg and LP, so a row that LANDS on a reviewed ELF cannot cascade into the next book
  // (council lean-risk-r2 #5). v2: a hand-off (closing a position that was not opened through the RC) may never grow
  // the LP's worst-case exposure W = max(s + rcL, rcS - s); only RC opens grow W, up to N.
  const xBook = async () => { const MK = await mkMarket(); const X = await mkInit(MK, dials()); await initAll(X);
    const XC = X.cfg.kp.publicKey, XL = X.lp.kp.publicKey, XP = X.pda;
    await fund(XC, XL, 10_000_000_000n);
    const trX = (t: { kp: Keypair; pfl: PublicKey }, buys: boolean, qty: bigint) => tr(t, buys, qty, { cfgKey: XC, lp: XL, pda: XP, market: MK });
    const st = () => stateOf(MK, XL, XC);
    const lpwX = (amount: bigint) => lpwBooks(XC, XL, XP, MK, lpAuth, amount);
    const p2p = (l: { kp: Keypair; pfl: PublicKey }, sh: { kp: Keypair; pfl: PublicKey }, qty: bigint) =>
      coreTrade(P, { dex: DEX, market: MK, longPortfolio: l.pfl, longOwner: l.kp.publicKey, shortPortfolio: sh.pfl, shortOwner: sh.kp.publicKey, mode: TRADE_MODE.OPEN, qty });
    return { MK, trX, st, lpwX, p2p };
  };
  const section = async (name: string, f: () => Promise<void>) => { try { await f(); } catch (e: any) { check(`${name}.fatal`, false, `book ${name} aborted: ${errText(e).replace(/\s+/g, " ").slice(0, 240)}`); } };
  if (!process.env.SKIP_X) {
    await section("Xa", async () => { const { trX, st, lpwX, p2p } = await xBook();
      let x = await st();
      check("X0.pre", x.N > 0n && x.lpMag === 0n && x.uL === 0n && x.uS === 0n, `LP flat, C=${x.C / U} USDC, mark ${x.mark}, N=${x.N / U} units`);
      const q = 3n * x.N;
      const mA = await mkTaker(2_000_000_000n), mB = await mkTaker(2_000_000_000n);
      await expectFail("X1.rc-open-3N-refused", [trX(mA, true, q)], [mA.kp], 107, `mallory-A buys ${q / U} units (3x N) from the RC LP (Core insufficientMargin after the util-fee price)`);
      await expectLand("X2.p2p-open", [p2p(mA, mB, q)], [mA.kp, mB.kp], `mallory self-trades ${q / U} units P2P (A long / B short, Core 20x envelope, no RC)`);
      await expectLand("X3.lp-withdraw-not-locked-by-p2p", await lpwX(1_000_000n), [lpAuth], "LP flat, only mallory's hedged P2P OI open: LP withdraws 1 USDC (the lock counts no P2P OI; was 1029)");
      x = await st();
      await expectFail("X4.close-into-lp-past-N-refused", [trX(mB, true, q)], [mB.kp], RERR.lpCapacity,
        `mallory-B closes her ${q / U}-unit P2P short by BUYING from the RC LP: |LP| would be ${q / U} > N ${x.N / U} (was: landed, |LP| 3x N)`);
      x = await st();
      check("X5.lp-within-N-after-attack", x.lpMag <= x.N, `|LP| ${x.lpMag / U} units (${x.lpLong ? "long" : "short"}) ≤ N ${x.N / U}`); });
    await section("Xb", async () => { const { trX, st, lpwX, p2p } = await xBook();
      let x = await st(); const q = 3n * x.N; const qIn = (x.N * 60n) / 100n;
      const mA = await mkTaker(2_000_000_000n), mB = await mkTaker(2_000_000_000n), al = await mkTaker(5_000_000_000n);
      // the RC open comes first: once the P2P pair's 3N OI is open, the taker gate (users OI incl. P2P ≤ N) refuses RC opens (R2)
      await expectLand("X6a.rc-open", [trX(al, true, qIn)], [al.kp], `alice opens ${qIn / U} units long THROUGH the RC (LP short ${qIn / U}; W = ${qIn / U} ≤ N ${x.N / U})`);
      await expectLand("X2b.p2p-open", [p2p(mA, mB, q)], [mA.kp, mB.kp], `mallory P2P pair ${q / U} units`);
      await expectFail("X4b.handoff-growing-W-refused-within-N", [trX(mB, true, qIn / 2n)], [mB.kp], RERR.lpCapacity,
        `mallory-B closes ${qIn / 2n / U} units of her P2P short into the LP (LP short ${qIn / U} -> ${(qIn + qIn / 2n) / U} ≤ N ${x.N / U}): a hand-off may not grow W (v2: only RC opens grow the LP; r1/r2 this landed)`);
      await expectFail("X6b.p2p-leveraged-taker-add-gated", [trX(mA, true, U)], [mA.kp], RERR.capacityFull,
        "mallory-A (P2P-opened far above the RC leverage) ADDS 1 unit through the RC: gated on her whole leg (P2P OI already fills N: residual R2)");
      await expectLand("X6.handoff-not-growing-W-lands", [trX(mA, false, qIn)], [mA.kp], `mallory-A sells ${qIn / U} of her P2P long to the RC LP (LP short -> flat; W stays ${qIn / U}): a hand-off that does not grow W lands`);
      await expectFail("X6c.handoff-beyond-refused", [trX(mA, false, U)], [mA.kp], RERR.lpCapacity, "mallory-A sells 1 more unit (W would grow)");
      await expectLand("X7.rc-user-exit-after-handoff", [trX(al, false, qIn)], [al.kp], `alice closes her ${qIn / U}-unit RC long (a covered exit: never gated; LP long ${qIn / U})`);
      x = await st();
      { const cMin = (x.lpMag * x.mark) / U; const big = x.C - cMin + 10n * U;
        if (big > 0n) await expectFail("X7b.lp-withdraw-locked-by-own-exposure", await lpwX(big), [lpAuth], RERR.oiLock, `withdraw ${big / U} USDC would leave N < |LP| ${x.lpMag / U}`);
        else check("X7b.lp-withdraw-locked-by-own-exposure", false, `no withdrawable amount (C ${x.C}, cMin ${cMin})`);
        await expectLand("X7c.lp-withdraw-within-own-exposure", await lpwX(100_000_000n), [lpAuth], `withdraw 100 USDC keeps N ≥ |LP| ${x.lpMag / U}`); } });
    await section("Xc", async () => { const { trX, st, p2p } = await xBook();
      let x = await st(); const q = 3n * x.N;
      const mC = await mkTaker(2_000_000_000n), mD = await mkTaker(2_000_000_000n);
      await expectLand("X8.p2p-open-2", [p2p(mC, mD, q)], [mC.kp, mD.kp], `P2P pair ${q / U} units`);
      await expectFail("X9.full-hand-off-refused", [trX(mD, true, q)], [mD.kp], RERR.lpCapacity, "full hand-off into the RC LP");
      x = await st();
      check("X10.lp-bounded-after-attack", x.lpMag <= x.N, `|LP| ${x.lpMag / U} units ≤ N ${x.N / U} (was 600 units vs N 100)`); });
  }

  // ================= Z: low mark x large C·λ (council r1 #3): no u64 overflow, closes never revert on the RC's own maths
  { const Z = await mkInit(MKT4, dials({ lambdaBps: 100_000n })); await initAll(Z);
    const ZC = Z.cfg.kp.publicKey, ZL = Z.lp.kp.publicKey;
    const bigTok = await tokFor(lpFunder.publicKey, 200_000_000_000n + 10_000_000n); // v8: `fund` also seeds both receivers (2 × 5 USDC)
    await fund(ZC, ZL, 200_000_000_000n, bigTok);
    const trZ = (t: { kp: Keypair; pfl: PublicKey }, buys: boolean, qty: bigint) => tr(t, buys, qty, { cfgKey: ZC, lp: ZL, pda: Z.pda, market: MKT4 });
    const z = await stateOf(MKT4, ZL, ZC);
    check("Z0.pre", z.N * 5_000n > (1n << 64n), `mark ${z.mark} (E6), C=${z.C / U} USDC, λ 10x: N = ${z.N}, kink·N = ${z.N * 5_000n} > 2^64 (the reviewed head's checkedMul64 failed here)`);
    const t1 = await mkTaker(100_000_000n), t2 = await mkTaker(100_000_000n), t3 = await mkTaker(100_000_000n); const qz = 1_000_000_000_000n;
    await expectLand("Z1.p2p-open-low-mark", [coreTrade(P, { dex: DEX, market: MKT4, longPortfolio: t1.pfl, longOwner: t1.kp.publicKey, shortPortfolio: t2.pfl, shortOwner: t2.kp.publicKey, mode: TRADE_MODE.OPEN, qty: qz })], [t1.kp, t2.kp], `t1/t2 open ${qz / U} units P2P at mark ${z.mark}`);
    // v2: t2's P2P short closed into the LP would GROW W (a hand-off), so the low-mark rows use an RC round trip and a
    // W-neutral hand-off; each one ran the u64 maths that overflowed on the r1 head
    await expectLand("Z3.open-at-low-mark-lands", [trZ(t3, true, qz / 10n)], [t3.kp], `t3 opens ${qz / 10n / U} units through the RC (scaled util/IMR maths, exact below N = 1e15)`);
    await expectLand("Z2.handoff-at-low-mark-lands", [trZ(t1, false, qz / 10n)], [t1.kp], "t1 sells part of her P2P long to the LP (LP short -> flat, W unchanged; was: arithmeticOverflow on every RC fill)");
    await expectFail("Z2b.handoff-growing-W-refused", [trZ(t2, true, qz)], [t2.kp], RERR.lpCapacity, "t2 closes her P2P short into the LP: grows W, refused cleanly (no overflow)");
    await expectLand("Z5.close-at-low-mark-lands", [trZ(t3, false, qz / 10n)], [t3.kp], "t3 closes her RC long at the low mark (covered exit)");
    const z2 = await stateOf(MKT4, ZL, ZC);
    check("Z4.lp-within-N", z2.lpMag <= z2.N, `|LP| ${z2.lpMag} ≤ N ${z2.N}`); }

  // ---------------- invariant + conservation
  s = await state();
  const mx = s.uL > s.uS ? s.uL : s.uS;
  check("I2.capacity-invariant", s.lpMag <= s.N && s.lpMag <= mx && s.uL <= s.N && s.uS <= s.N, `|LP| ${s.lpMag / U} ≤ N ${s.N / U} (λ·C/P, C=${s.C / U}); users long ${s.uL / U}, short ${s.uS / U}`);
  if (!LEGACY) { // v2: cfg aggregates == Σ coverage records of the main market's RC takers
    let sl = 0n, ss = 0n; const parts: string[] = [];
    for (const [nm, t] of [["alice", alice], ["bob", bob], ["whale", whale], ["erin", erin], ["erin2", erin2]] as [string, { pfl: PublicKey }][]) {
      const b = await acct(rc.deriveTakerRec(RP, CFG, t.pfl)[0]); if (!b) continue; const r0 = rc.parseTakerRec(b);
      if (r0.isLong) sl += r0.mag; else ss += r0.mag; parts.push(`${nm} ${r0.isLong ? "+" : "-"}${r0.mag / U}`);
    }
    const w = rc.wOf(s.lpLong, s.lpMag, s.c.rcLong, s.c.rcShort);
    check("I3.rc-aggregates-match-records", sl === s.c.rcLong && ss === s.c.rcShort && w >= s.lpMag && w <= s.N,
      `records ${parts.join(", ")}: Σlong ${sl} == cfg ${s.c.rcLong}, Σshort ${ss} == cfg ${s.c.rcShort}; W ${w / U} ≥ |LP| ${s.lpMag / U}, ≤ N ${s.N / U}`);
  }
  await conservation("Z.conservation-end");

  const failed = rows.filter((x) => !x.ok).length;
  const res = { risk: RP.toBase58(), cfg: CFG.toBase58(), lp: LP.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nRISK E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nRISK E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
