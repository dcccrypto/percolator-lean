/**
 * M4b integration e2e (RC v8c + the GENUINE Launcher, Toly's Core a653dcf; e2e/e2e-launcher-rc.sh): InitRisk authority on markets
 * created by the Launcher (T1, T2, T4, T5, T7). The creator launches market M1 (record R1); a stranger launches their own market Ms
 * (record Rs). Rule: InitRisk needs the payer to be the record's creator, the record bound to the market by the PDA ["lspl", record,
 * splitBump] == market.rewardRecipient (the Launcher's own split PDA), no Launcher id pinned in the RC. Rows that expect 1039 are RED on
 * the pre-M4b RC ELF dddc00ba (InitRisk accepted). The wallet / forged-record / field variants are e2e/v8/risk-init-auth-e2e.ts.
 *   LA  InitLauncher + LaunchMarket x2 (birth: rewardRecipient == split PDA, record.creator)
 *   T1  stranger with the creator's record      T2  stranger with their OWN record against the creator's market (and the creator with it)
 *   T5  stranger / creator with no record       T4  creator with their record lands, cfg bound; stranger's own market + own record lands
 *   T7  the creator InitRisks again (allowed); InitRx stays permissionless (no trust effect: the receiver is an rcPda-owned fresh portfolio)
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { deriveOracleAuth } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, FEED_REGISTRY_SIZE, deriveSplitPda, initLauncher, launchMarket, parseMarketRecord, LaunchParams, PYTH_PUSH_PROGRAM, PYTH_RECEIVER } from "../client/launcher.js";
import * as rc from "../client/risk.js";
import { RERR, RC_CFG_SIZE, deriveRcPda, parseRiskCfg, Dials } from "../client/risk.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!), RP = new PublicKey(process.env.RISK_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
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
async function newAcct(owner: PublicKey, size: number) {
  const k = Keypair.generate();
  return { kp: k, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: k.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(size), space: size, programId: owner }) };
}

async function main() {
  console.log(`launcher+rc init-auth e2e: RPC ${RPC} core ${P.toBase58()} launcher ${LP.toBase58()} risk ${RP.toBase58()}`);
  {
    const rpa = await acct(RP); const rpd = await acct(new PublicKey(rpa.subarray(4, 36))); const local = fs.readFileSync(process.env.RISK_SO!);
    const rsha = crypto.createHash("sha256").update(rpd.subarray(45, 45 + local.length)).digest("hex"); const wantR = process.env.EXPECT_RISK_SHA ?? "";
    check("C0.risk-hash", wantR.length === 64 && rsha === wantR, `on-chain RiskController sha256 ${rsha} ${rsha === wantR ? "==" : "!="} pinned ${wantR.slice(0, 16)}…`);
  }
  const [protocolOwner, creator, stranger, riskAuth, lpAuth, riskKey] = Array.from({ length: 6 }, () => Keypair.generate());
  // ---------------- LA: Launcher cfg (no feed registered: InitRisk does not need an Activated market) and two launches
  const cfgA = await newAcct(LP, LAUNCHER_CFG_SIZE_V7), regA = await newAcct(LP, FEED_REGISTRY_SIZE);
  await send([cfgA.ix, regA.ix, initLauncher(LP, { cfg: cfgA.kp.publicKey, registry: regA.kp.publicKey, pythPushProg: PYTH_PUSH_PROGRAM, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey,
    insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP, protocolBps: 2000n, bufferBps: 1200n, lpBps: 3200n, minTradeFeeBps: 5n, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY,
    feedOwners: [PYTH_RECEIVER], authority: funder.publicKey, minLpLockup: 150n, lpDripSlots: 1200n })], [cfgA.kp, regA.kp]);
  const params: LaunchParams = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n };
  const launch = async (who: Keypair) => {
    const rec = await newAcct(LP, MARKET_RECORD_SIZE), mkt = await newAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey), [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1), [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: cfgA.kp.publicKey, record: rec.kp.publicKey, creator: who.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda: split, bump, bufBump, params: { ...params, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, who]);
    return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, split };
  };
  const L1 = await launch(creator), Ls = await launch(stranger);
  { const m = parseMarket(await acct(L1.mkt)), r = parseMarketRecord(await acct(L1.rec));
    check("LA.launch-birth", m.rewardRecipient.equals(L1.split) && r.creator.equals(creator.publicKey) && r.market.equals(L1.mkt), `M1 ${L1.mkt.toBase58().slice(0, 8)}…: rewardRecipient == split PDA of R1 ${L1.rec.toBase58().slice(0, 8)}…, record.creator == creator`); }

  const dials: Dials = { lambdaBps: 10_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 200n,
    thr: [5_000_000_000n, 20_000_000_000n, 100_000_000_000n], lev: [200n, 500n, 1000n], epochSlots: 12n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1, riskAuth: riskAuth.publicKey, lpAuth: lpAuth.publicKey, riskKey: riskKey.publicKey };
  const mkInit = async (market: PublicKey, payer: Keypair, rec?: PublicKey) => {
    const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    const ix = rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: payer.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials, launcherRecord: rec });
    return { cfg: cfg.kp.publicKey, pda, ixs: [cfg.ix, lp.ix, ix], signers: [cfg.kp, lp.kp, payer] };
  };
  const refuse = async (id: string, market: PublicKey, payer: Keypair, rec: PublicKey | undefined, why: string) => { const t = await mkInit(market, payer, rec); await expectFail(id, t.ixs, t.signers, RERR.notAuthority, why); };

  await refuse("T1.stranger-with-creators-record", L1.mkt, stranger, L1.rec, "a stranger passes the creator's genuine Launcher record");
  await refuse("T2.stranger-own-record-on-victim-market", L1.mkt, stranger, Ls.rec, "a stranger passes THEIR OWN genuine record (their own market) against the creator's market");
  await refuse("T2b.creator-with-strangers-record", L1.mkt, creator, Ls.rec, "the creator passes the stranger's record against the creator's market");
  await refuse("T5.stranger-no-record", L1.mkt, stranger, undefined, "a stranger passes no record");
  await refuse("T5b.creator-no-record", L1.mkt, creator, undefined, "the creator signs but passes no record (the recipient is the split PDA, not the payer)");
  const t4 = await mkInit(L1.mkt, creator, L1.rec);
  if (await expectLand("T4.creator-lands", t4.ixs, t4.signers, "the creator InitRisks the launched market with the record")) {
    const c = parseRiskCfg(await acct(t4.cfg)); check("T4b.cfg-bound", c.market.equals(L1.mkt) && c.percolator.equals(P) && c.dex.equals(DEX) && c.lpAuth.equals(lpAuth.publicKey), `cfg bound to M1, Core, dex; lpAuth as given`);
    // InitRx stays permissionless: a stranger initialises a receiver of the creator's cfg (no trust effect: fresh portfolio owned by rcPda)
    const rx = await newAcct(P, PORTFOLIO_SIZE);
    await expectLand("T7b.initrx-permissionless", [rx.ix, rc.initRx(RP, { cfg: t4.cfg, percolator: P, dex: DEX, rx: rx.kp.publicKey, rcPda: t4.pda, long: true })], [rx.kp], "anyone (no signer but the fee payer) runs InitRx on the creator's cfg (documented: permissionless, receiver is an rcPda-owned fresh Core portfolio)");
  }
  { const t = await mkInit(Ls.mkt, stranger, Ls.rec); await expectLand("T4c.stranger-own-market-lands", t.ixs, t.signers, "the stranger InitRisks THEIR OWN launched market with their own record"); }
  { const t = await mkInit(L1.mkt, creator, L1.rec); await expectLand("T7.creator-second-cfg", t.ixs, t.signers, "the creator InitRisks the same market again (allowed: the RC does not enforce one cfg per market)"); }
  const bad = rows.filter((r) => !r.ok);
  console.log(`\nLAUNCHER+RC INIT-AUTH E2E: ${rows.filter((r) => r.ok).length} ok / ${bad.length} failed`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows }, null, 1));
  process.exit(bad.length ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(2); });
