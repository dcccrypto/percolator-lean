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
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, trade as coreTrade, marketParamsProblem, updateOracle, startWindDown, liquidate, depositBuffer, withdrawCollateral } from "../../work/percolator-cli-local/src/lean/instructions.js";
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
const LEGACY = !!process.env.RC_LEGACY;
const PRE3 = LEGACY || !!process.env.RC_PRE3;
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean | null; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const info = (id: string, detail: string) => { rows.push({ id, ok: null, detail }); console.log(`info ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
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
const attempt = async (ixs: TransactionInstruction[], signers: Keypair[]) => { try { await send(ixs, signers); return { landed: true, code: null as number | null }; } catch (e: any) { return { landed: false, code: errCode(e) }; } };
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
    return { MK, CFG, LP, PDA, tr, trRO, st, lpw, rf, p2p, rec, sync };
  };
  type Book = Awaited<ReturnType<typeof mkBook>>;
  const lpStr = (x: Awaited<ReturnType<Book["st"]>>) => `LP ${x.lpMag === 0n ? "flat" : (x.lpLong ? "long " : "short ") + fx(x.lpMag)}, C=${fx(x.C)}, mark ${x.mark}, N=${fx(x.N)}${LEGACY ? "" : `, W=${fx(x.W)} (rcL ${fx(x.c.rcLong)}, rcS ${fx(x.c.rcShort)})`}`;
  const section = async (name: string, f: () => Promise<void>) => { try { await f(); } catch (e: any) { check(`${name}.fatal`, false, `book ${name} aborted: ${errText(e).replace(/\s+/g, " ").slice(0, 300)}`); } };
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

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => x.ok === false).length, passed = rows.filter((x) => x.ok === true).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ risk: RP.toBase58(), legacy: LEGACY, rows, passed, failed }, null, 1));
  console.log(`\nRISK EXITS E2E: ${passed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nRISK EXITS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => x.ok === false).length + 1} failed (fatal)`); process.exit(1); });
