/**
 * L2 e2e (LongTailVault v2): the creator-junior / senior waterfall over the RiskController-owned LP portfolio, next to Toly's deployed Lean
 * stack (UNMODIFIED Core d8dee78) on a local surfpool simnet. Toly's percolator-cli builders/parsers for every Core instruction.
 * v2 (lane lean-ltv-fix): every vault market is priced by our FeedRelay (mode 1, Toly EWMA on) from a mock Pyth source; prices move
 * only through relay Cranks. The LTV root (upgrade authority) pins Core / RC / FeedRelay ids.
 * Env: SOLANA_RPC_URL, V2_MANIFEST, RISK_ID, RISK_SO, LTV_ID, LTV_SO, FEEDRELAY_ID, RC2_ID, HOME (funder = test-USDC mint authority +
 * upgrade authority of the deployed programs), OUT_JSON.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, marketParamsProblem } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import * as rc from "../client/ltv-rc3.js";
import { RC_CFG_SIZE, deriveRcPda, Dials } from "../client/ltv-rc3.js";
import * as ltv from "../client/ltv.js";
import { LERR, LTV_CFG_SIZE, SHARE_SIZE, ROOT_SIZE, DEAD_SHARES, deriveLtvPda, parseLtvCfg, parseShare, parseRoot, seniorVal, juniorVal, depShares, payoutOf, claimOf, floorReq, liveClaim, juniorNeed, programDataOf, assertVaultBound, assertMarketOnRelay } from "../client/ltv.js";
import { RELAY_CFG_SIZE, SOURCE_PYTH_V2, initRelay, crank as relayCrank, deriveRelayPda, initRoot, registerSource, derivePushFeed } from "../client/feedrelay.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { mockPythBytes, localSetFeed, clusterClock, MOCK_PYTH } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const RPC = process.env.SOLANA_RPC_URL!;
const ROOT_SZ = process.env.LTV_ROOT_SIZE ? Number(process.env.LTV_ROOT_SIZE) : ROOT_SIZE; // v3 root = 272 B (144 = the reviewed v2 ELF)
const LANE = process.env.LTV_EXIT_LANE === "1"; // v5: the root declares the RC exit lane (RC-LTV-1 gate 1)
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!), LP_ID = new PublicKey(process.env.LTV_ID!);
const FR = new PublicKey(process.env.FEEDRELAY_ID!), RC2 = new PublicKey(process.env.RC2_ID!);
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
// FeedRelay v3: a Pyth source is the push-oracle PDA [shard, feed id] of MOCK_PUSH, registered in the relay root by the registrar (pattern of feedrelay-longrun-e2e.ts)
const MOCK_PUSH = Keypair.generate().publicKey, relayRegistrar = Keypair.generate();
let nextShard = 1, relayRegCount = 0;
/** (re)write a mock Pyth source with `priceE6` published now on the cluster clock (conf 4 bps). */
async function writeSource(src: PublicKey, priceE6: bigint) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, src, mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const U = 1_000_000n; // 1 USDC / 1 base unit (6 decimals, POS_SCALE 1e6)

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
  catch (e: any) { check(id, false, `${why}: REFUSED ${errText(e).replace(/\s+/g, " ").slice(0, 260)}`); return false; }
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
async function waitSlots(n: bigint) { const s0 = await slotNow(); while ((await slotNow()) < s0 + n) await new Promise((r) => setTimeout(r, 250)); }
const usd = (x: bigint) => `${x / U}.${String(x % U).padStart(6, "0").slice(0, 2)}`;

async function main() {
  console.log(`ltv e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} risk ${RP.toBase58()} ltv ${LP_ID.toBase58()}`);
  // ---------------- C0: ELF hashes (Core == Toly's certified bytes; RC and LTV == the files we deployed)
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = LEAN_CODE.percolator; const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (d8dee78): Core unmodified`);
    for (const [nm, id, so] of [["risk", RP, process.env.RISK_SO!], ["ltv", LP_ID, process.env.LTV_SO!]] as const) {
      const p = await acct(id); const pd = await acct(new PublicKey(p.subarray(4, 36))); const local = fs.readFileSync(so);
      const h = crypto.createHash("sha256").update(pd.subarray(45, 45 + local.length)).digest("hex");
      check(`C0.${nm}-hash`, h === crypto.createHash("sha256").update(local).digest("hex"), `on-chain ${nm} sha256 ${h.slice(0, 16)}… == local build (${local.length} B)`);
    }
  }
  await conservation("C1.conservation-start");

  const [creator, bob, carol, eve, dave, donor, feeSink, oracle, riskAuth, riskKey] = Array.from({ length: 10 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: owner, lamports: 20_000_000 })], []); const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const creatorTok = await tokFor(creator.publicKey, 20_000n * U), bobTok = await tokFor(bob.publicKey, 20_000n * U), carolTok = await tokFor(carol.publicKey, 20_000n * U);
  const eveTok = await tokFor(eve.publicKey, 20_000n * U), daveTok = await tokFor(dave.publicKey, 20_000n * U), donorTok = await tokFor(donor.publicKey, 20_000n * U);

  // ---------------- market: im 30% / mm 15% (Core ceiling 3.33x), 150 bps per oracle update, mark starts at $100
  const params = { initPrice: 100_000_000n, imBps: 3000n, mmBps: 1500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 150n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: feeSink.publicKey };
  const prob = marketParamsProblem(params as any); if (prob) throw new Error(`market params: ${prob}`);
  /** A FeedRelay-priced market (mode 1: the relay PDA is Core's birth-frozen oracleAuth; Toly EWMA alpha 50%). */
  // FeedRelay v3: one relay root per run (identity root): the registrar registers each source; Pyth source owner = MOCK_PYTH
  await send([initRoot(FR, { authority: funder.publicKey, registrar: relayRegistrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
  type RM = { market: PublicKey; relayCfg: PublicKey; src: PublicKey; pda: PublicKey };
  const mkRelayMarket = async (o: { alpha?: bigint; initPrice?: bigint } = {}): Promise<RM> => {
    const rcfg = await newAcct(FR, RELAY_CFG_SIZE), m = await newAcct(P, MARKET_SIZE);
    const shard = nextShard++; const [srcKey, srcBump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID); const src = { publicKey: srcKey };
    const [pda, bump] = deriveRelayPda(FR, rcfg.kp.publicKey); const px = o.initPrice ?? params.initPrice;
    await writeSource(src.publicKey, px);
    const rootIdx = relayRegCount; await send([registerSource(FR, { registrar: relayRegistrar.publicKey, source: src.publicKey, sourceType: SOURCE_PYTH_V2, shard, bump: srcBump })], [relayRegistrar]); relayRegCount++;
    await send([rcfg.ix, m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: pda, params: { ...params, initPrice: px } }),
      initRelay(FR, { cfg: rcfg.kp.publicKey, percolator: P, source: src.publicKey, guardian: oracle.publicKey, feedOrMarket: m.kp.publicKey,
        params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: o.alpha ?? 5000n, ewmaMaxDevBps: 500n, multBps: 0n, minFundDt: 1n, rootIdx } })], [rcfg.kp, m.kp]);
    return { market: m.kp.publicKey, relayCfg: rcfg.kp.publicKey, src: src.publicKey, pda };
  };
  /** A market whose oracleAuth is a plain key (v1-style; v2 InitVault must refuse it). */
  const mkRawMarket = async (): Promise<RM> => {
    const m = await newAcct(P, MARKET_SIZE);
    await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params })], [m.kp]);
    return { market: m.kp.publicKey, relayCfg: PublicKey.default, src: PublicKey.default, pda: oracle.publicKey };
  };
  const crankIx = (M: RM) => relayCrank(FR, { cfg: M.relayCfg, market: M.market, source: M.src, relayPda: M.pda, percolator: P });
  /** Move the relay's source to `target` and crank until Core's mark gets there (Toly EWMA + Core's 150 bps clamp per update). */
  const moveTo = async (M: RM, target: bigint) => {
    for (let i = 0; i < 120; i++) {
      const mk = parseMarket(await acct(M.market)).markPrice; if (mk === target) return i;
      await writeSource(M.src, target); await send([crankIx(M)], []); await waitSlots(1n);
    }
    throw new Error(`mark did not reach ${target}`);
  };
  // ---------------- R: the upgrade-authority root (canonical Core / RC / FeedRelay)
  const rootKp = await newAcct(LP_ID, ROOT_SZ);
  const rootIx = (auth: PublicKey) => ltv.initRoot(LP_ID, { root: rootKp.kp.publicKey, authority: auth, programData: programDataOf(LP_ID), percolator: P, riskProgram: RP, feedRelay: FR, oracleGuardian: oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: [MOCK_PYTH], exitLane: LANE });
  await expectFail("P0.root-not-by-upgrade-authority", [rootKp.ix, rootIx(eve.publicKey)], [rootKp.kp, eve], LERR.notAuthorized, "eve (not the LTV upgrade authority) writes the root");
  await expectLand("P0.root-by-upgrade-authority", [rootKp.ix, rootIx(funder.publicKey)], [rootKp.kp], "the LTV upgrade authority pins Core / RC / FeedRelay");
  const ROOT = rootKp.kp.publicKey;
  { let r0: ReturnType<typeof parseRoot> | null = null; try { r0 = parseRoot(await acct(ROOT)); } catch (e: any) { check("P0b.root-books", false, `client parseRoot: ${String(e.message).slice(0, 80)} (a pre-v5 root layout; the rows below still run)`); }
    if (r0) check("P0b.root-books", r0.percolator.equals(P) && r0.riskProgram.equals(RP) && r0.feedRelay.equals(FR) && r0.authority.equals(funder.publicKey), `root: Core ${P.toBase58().slice(0, 6)}…, RC ${RP.toBase58().slice(0, 6)}…, FeedRelay ${FR.toBase58().slice(0, 6)}…`); }

  const dials = (lpAuth: PublicKey): Dials => ({
    lambdaBps: 30_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 300n,
    thr: [1_000_000_000n, 10_000_000_000n, 100_000_000_000n], lev: [300n, 320n, 333n], epochSlots: 9_000n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1,
    riskAuth: riskAuth.publicKey, lpAuth, riskKey: riskKey.publicKey });

  /** One long-tail vault: market + RC (lpAuth = our PDA) + LTV. `rcLpAuth` / `o` let the refusal rows build bad variants. */
  const mkRc = async (market: PublicKey, lpAuth: PublicKey, rcProg: PublicKey = RP) => {
    const cfg = await newAcct(rcProg, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(rcProg, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(rcProg, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials: dials(lpAuth) })], [cfg.kp, lp.kp]);
    return { cfg: cfg.kp.publicKey, lp: lp.kp.publicKey, pda, prog: rcProg };
  };
  type Init = { cooldown?: bigint; floor?: bigint; minJunior?: bigint; allowOutside?: boolean; juniorOwner?: PublicKey; pdaOverride?: PublicKey; root?: PublicKey; relayCfg?: PublicKey; percolator?: PublicKey };
  const mkLtvInit = async (M: RM, rcx: { cfg: PublicKey; lp: PublicKey; prog: PublicKey }, ltvCfg: { kp: Keypair; ix: TransactionInstruction }, pda: PublicKey, bump: number, o: Init = {}) =>
    ltv.initVault(LP_ID, { cfg: ltvCfg.kp.publicKey, payer: funder.publicKey, percolator: o.percolator ?? P, dex: DEX, market: M.market, lpPortfolio: rcx.lp, riskProgram: rcx.prog, riskCfg: rcx.cfg, ltvPda: o.pdaOverride ?? pda, bump,
      allowOutside: o.allowOutside ?? true, cooldown: o.cooldown ?? 150n, floorBps: o.floor ?? 2000n, minJunior: o.minJunior ?? 500n * U, juniorOwner: o.juniorOwner ?? creator.publicKey,
      root: o.root ?? ROOT, relayCfg: o.relayCfg ?? M.relayCfg });
  const mkVault = async (M: RM, o: Init = {}) => {
    const ltvCfg = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, ltvCfg.kp.publicKey);
    const rcx = await mkRc(M.market, pda);
    await send([ltvCfg.ix, await mkLtvInit(M, rcx, ltvCfg, pda, bump, o)], [ltvCfg.kp]);
    return { cfg: ltvCfg.kp.publicKey, pda, rc: rcx, market: M.market, M };
  };

  const M1 = await mkRelayMarket(), M2 = await mkRelayMarket();
  const MKT = M1.market, MKT2 = M2.market;

  // ---------------- I0: InitVault refuses anything that does not chain back to the RiskController
  {
    const mk = async () => { const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); return { c, pda, bump }; };
    { const t = await mk(); const bad = await mkRc(MKT, eve.publicKey); // RC whose lpAuth is eve, not our PDA
      await expectFail("I0.rc-lpauth-is-not-our-pda", [t.c.ix, await mkLtvInit(M1, bad, t.c, t.pda, t.bump)], [t.c.kp], LERR.bindMismatch, "the RC's LP withdrawal authority is eve: the waterfall would not control the capital"); }
    { const t = await mk(); const rcx = await mkRc(MKT, t.pda); const other = await mkRc(MKT2, t.pda);
      await expectFail("I0.rc-cfg-of-another-market", [t.c.ix, await mkLtvInit(M1, other, t.c, t.pda, t.bump)], [t.c.kp], LERR.bindMismatch, "RC cfg + LP of market 2 passed with market 1"); void rcx; }
    { const t = await mk(); const rcx = await mkRc(MKT, t.pda);
      await expectFail("I0.cooldown-below-150", [t.c.ix, await mkLtvInit(M1, rcx, t.c, t.pda, t.bump, { cooldown: 149n })], [t.c.kp], LERR.badParams, "redemption cooldown 149 < 150 slots"); }
    { const t = await mk(); const rcx = await mkRc(MKT, t.pda);
      await expectFail("I0.floor-below-10pct", [t.c.ix, await mkLtvInit(M1, rcx, t.c, t.pda, t.bump, { floor: 999n })], [t.c.kp], LERR.badParams, "junior floor 9.99% < 10%"); }
    { const t = await mk(); const rcx = await mkRc(MKT, t.pda);
      await expectFail("I0.junior-owner-zero", [t.c.ix, await mkLtvInit(M1, rcx, t.c, t.pda, t.bump, { juniorOwner: PublicKey.default })], [t.c.kp], LERR.badParams, "no junior owner"); }
    { const t = await mk(); const other = await newAcct(LP_ID, LTV_CFG_SIZE); const rcx = await mkRc(MKT, t.pda);
      await expectFail("I0.pda-of-another-cfg", [t.c.ix, await mkLtvInit(M1, rcx, t.c, t.pda, t.bump, { pdaOverride: deriveLtvPda(LP_ID, other.kp.publicKey)[0] })], [t.c.kp], LERR.bindMismatch, "ltvPda derived from a different cfg (also not the RC's lpAuth)"); }
    // v2 pins (council lean-ltv-r1 #4 / #5)
    { const t = await mk(); const rcx = await mkRc(MKT, t.pda, RC2);
      await expectFail("I0.rc-not-canonical", [t.c.ix, await mkLtvInit(M1, rcx, t.c, t.pda, t.bump)], [t.c.kp], LERR.progMismatch, `an RC deployed at another id (${RC2.toBase58().slice(0, 6)}…, same ELF, upgrade authority not ours to vouch for) is not the root's RC`); }
    { const t = await mk(); const rcx = await mkRc(MKT, t.pda);
      await expectFail("I0.core-not-canonical", [t.c.ix, await mkLtvInit(M1, rcx, t.c, t.pda, t.bump, { percolator: RC2 })], [t.c.kp], LERR.progMismatch, "percProg = an executable that is not the root's Core (the depositor's signature would be forwarded to it)"); }
    { const t = await mk(); const rcx = await mkRc(MKT, t.pda); const fake = await newAcct(LP_ID, ROOT_SZ); await send([fake.ix], [fake.kp]);
      await expectFail("I0.root-not-written", [t.c.ix, await mkLtvInit(M1, rcx, t.c, t.pda, t.bump, { root: fake.kp.publicKey })], [t.c.kp], LERR.progMismatch, "a root-sized LTV-owned account that InitRoot never wrote"); }
    { const MR = await mkRawMarket(); const t = await mk(); const rcx = await mkRc(MR.market, t.pda);
      await expectFail("I0.market-on-a-raw-oracle-key", [t.c.ix, await mkLtvInit(MR, rcx, t.c, t.pda, t.bump, { relayCfg: M1.relayCfg })], [t.c.kp], LERR.badOracle, "market whose oracleAuth is a plain key (no FeedRelay TWAP; relay cfg of another market passed)"); }
    { const M0 = await mkRelayMarket({ alpha: 0n }); const t = await mk(); const rcx = await mkRc(M0.market, t.pda);
      await expectFail("I0.relay-without-smoothing", [t.c.ix, await mkLtvInit(M0, rcx, t.c, t.pda, t.bump)], [t.c.kp], LERR.badOracle, "FeedRelay market with ewmaAlphaBps 0 (pass-through, no TWAP)"); }
    { const M9 = await mkRelayMarket({ alpha: 9000n }); const t = await mk(); const rcx = await mkRc(M9.market, t.pda);
      await expectFail("I0.relay-too-little-smoothing", [t.c.ix, await mkLtvInit(M9, rcx, t.c, t.pda, t.bump)], [t.c.kp], LERR.badOracle, "FeedRelay market with ewmaAlphaBps 9000 > 5000"); }
  }
  const A = await mkVault(M1, { allowOutside: true });
  const CFG = A.cfg, LTVPDA = A.pda, RCCFG = A.rc.cfg, LP = A.rc.lp, RCPDA = A.rc.pda;
  {
    const c = parseLtvCfg(await acct(CFG)); const f = parsePortfolio(await acct(LP));
    let pinOk = true; try { assertVaultBound(c, { percolator: P, riskProgram: RP }); assertMarketOnRelay(await acct(MKT), FR, M1.relayCfg); } catch { pinOk = false; }
    let pinRefuses = false; try { assertVaultBound({ ...c, riskProgram: RC2 }, { percolator: P, riskProgram: RP }); } catch { pinRefuses = true; }
    check("I1b.client-pins", pinOk && pinRefuses && c.version === ltv.CFG_VERSION, `client assertVaultBound accepts the canonical (Core, RC), refuses RC ${RC2.toBase58().slice(0, 6)}…; market oracleAuth = FeedRelay PDA; cfg version ${c.version}`);
    check("I1.init-birth", c.percolator.equals(P) && c.dex.equals(DEX) && c.market.equals(MKT) && c.lpPortfolio.equals(LP) && c.riskProgram.equals(RP) && c.riskCfg.equals(RCCFG) && c.juniorOwner.equals(creator.publicKey) &&
      c.cooldown === 150n && c.floorBps === 2000n && c.minJunior === 500n * U && c.seniorClaim === 0n && c.shares === 0n && f.owner.equals(RCPDA),
      `vault binds (core, dex, market, RC ${RP.toBase58().slice(0, 6)}…, LP ${LP.toBase58().slice(0, 6)}…); LP owner = RC PDA ${RCPDA.toBase58().slice(0, 6)}… (not us, not the creator); cooldown 150, floor 20%, min junior $500`);
  }

  // ---------------- helpers over the live chain state
  const lpf = async () => parsePortfolio(await acct(LP));
  const vNow = async () => { const f = await lpf(); return f.capital + f.totalLockedMm; };
  const cfgNow = async () => parseLtvCfg(await acct(CFG));
  const core = { percolator: P, dex: DEX, lpPortfolio: LP, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID };
  const refreshLp = () => refreshLeg(P, { dex: DEX, market: MKT, portfolio: LP });
  const rl = async () => ((await lpf()).legs.some((l) => l.sideName !== "flat") ? [refreshLp()] : []);
  const fresh = async () => { const x = await rl(); if (x.length) await send(x, []); };
  const holders = new Map<string, { kp: Keypair; init: boolean }>();
  const holderOf = async (who: Keypair) => { const k = who.publicKey.toBase58(); if (!holders.has(k)) { const a = await newAcct(LP_ID, SHARE_SIZE); holders.set(k, { kp: a.kp, init: false }); (holders.get(k) as any).ix = a.ix; } return holders.get(k) as { kp: Keypair; init: boolean; ix: TransactionInstruction }; };
  const depSr = async (who: Keypair, tok: PublicKey, amount: bigint, o: { cfg?: PublicKey; core?: typeof core; pre?: TransactionInstruction[] } = {}) => {
    const h = await holderOf(who);
    const ix = ltv.depositSenior(LP_ID, { ...(o.core ?? core), cfg: o.cfg ?? CFG, holder: h.kp.publicKey, holderSigns: !h.init, depositor: who.publicKey, depositorTok: tok, amount, market: MKT });
    const ixs = [...(h.init ? [] : [(h as any).ix]), ...(o.pre ?? []), ix]; const signers = [who, ...(h.init ? [] : [h.kp])];
    return { ixs, signers, markInit: () => { h.init = true; }, h };
  };
  const depJr = (amount: bigint, who = creator, tok = creatorTok) => ltv.depositJunior(LP_ID, { ...core, cfg: CFG, juniorOwner: who.publicKey, tok, amount });
  const out = (destTok: PublicKey) => ({ ...core, cfg: CFG, ltvPda: LTVPDA, riskProgram: RP, riskCfg: RCCFG, rcPda: RCPDA, market: MKT, destTok });
  const shareOf = async (who: Keypair) => parseShare(await acct((await holderOf(who)).kp.publicKey));
  const snap = async () => { const c = await cfgNow(), v = await vNow(); return { c, v, s: c.shares, C: c.seniorClaim, sr: seniorVal(v, c.seniorClaim), jr: juniorVal(v, c.seniorClaim) }; };

  // ---------------- J0/J1: the creator's junior (the first loss)
  await expectFail("J0.non-owner-cannot-deposit-junior", [depJr(500n * U, eve, eveTok)], [eve], LERR.unauthorized, "eve signs a junior deposit");
  await expectFail("J0.below-minimum-junior", [depJr(499n * U)], [creator], LERR.minJunior, "first junior deposit $499 < $500 minimum");
  await expectLand("J1.creator-junior-500", [depJr(500n * U)], [creator], "creator deposits $500 junior (Core Op 6, creator signs; no PDA involved)");
  { const s = await snap(); check("J1.books", s.v === 500n * U && s.C === 0n && s.s === 0n && s.c.juniorNet === 500n * U && s.jr === 500n * U, `V ${usd(s.v)} = junior ${usd(s.jr)}, C ${s.C}, S ${s.s}, juniorNet ${usd(s.c.juniorNet)}`); }

  // ---------------- S: senior deposits
  { const d = await depSr(bob, bobTok, DEAD_SHARES); await expectFail("S0.genesis-needs-more-than-dead-shares", d.ixs, d.signers, LERR.genesis, "first senior deposit of exactly 1,000 atoms = the dead shares: nothing would be left for the depositor"); }
  { const s0 = await snap(); const d = await depSr(bob, bobTok, 1000n * U);
    await send(d.ixs, d.signers); d.markInit();
    const s1 = await snap(), h = await shareOf(bob);
    check("S1.genesis-deposit", s1.C === 1000n * U && s1.s === 1000n * U && h.shares === 1000n * U - DEAD_SHARES && s1.v === s0.v + 1000n * U && s1.jr === s0.jr,
      `bob +$1000: C ${usd(s1.C)}, S ${s1.s} (1,000 dead), bob ${h.shares} shares, V ${usd(s1.v)}, junior unchanged ${usd(s1.jr)}`); }
  { const s0 = await snap(); const d = await depSr(carol, carolTok, 500n * U);
    await send(d.ixs, d.signers); d.markInit();
    const s1 = await snap(), h = await shareOf(carol); const want = depShares(500n * U, s0.s, s0.C);
    check("S2.second-deposit-exact-shares", h.shares === want && s1.s === s0.s + want && s1.C === s0.C + 500n * U, `carol +$500 mints ⌊x·S/C⌋ = ${want} shares (model ${want}, chain ${h.shares}); C ${usd(s1.C)}, S ${s1.s}`); }
  { const d = await depSr(bob, bobTok, 1001n * U); await expectFail("S3.junior-cover-floor", d.ixs, d.signers, LERR.juniorCover,
      `bob +$1001 would make C ${usd(1500n * U + 1001n * U)} and need junior ≥ ⌈20%·live C⌉ = ${usd(floorReq(liveClaim(2501n * U, 2501n * U), 2000n))} > the creator's ${usd(500n * U)}`); }
  { const d = await depSr(bob, bobTok, 1000n * U); await expectLand("S3b.cover-met", d.ixs, d.signers, `bob +$1000: C = $2500 needs ⌈20%·(C - dead claim)⌉ = ${floorReq(liveClaim(2500n * U, 2500n * U), 2000n)} atoms ≤ junior $500`); }
  await conservation("S4.conservation-after-deposits");
  // donation straight into the LP (Core Op 6 is permissionless): lands in the junior, never in the seniors' claim
  { const s0 = await snap(); await send([depositCollateral(P, V, { portfolio: LP, depositor: donor.publicKey, sourceToken: donorTok, amount: 100n * U })], [donor]);
    const s1 = await snap(); check("S5.donation-goes-to-junior", s1.v === s0.v + 100n * U && s1.sr === s0.sr && s1.jr === s0.jr + 100n * U && s1.C === s0.C, `donor +$100 straight into the LP: V ${usd(s0.v)} -> ${usd(s1.v)}; senior value ${usd(s1.sr)} unchanged, junior ${usd(s0.jr)} -> ${usd(s1.jr)} (C ${usd(s1.C)} unchanged)`); }

  // ---------------- R: redemption requests (carol locks her whole position BEFORE the loss; the worse-of rule uses this value)
  const carolSh = (await shareOf(carol)).shares;
  const reqIx = (who: Keypair, sh: bigint) => ltv.requestRedeem(LP_ID, { cfg: CFG, holder: (holders.get(who.publicKey.toBase58()) as any).kp.publicKey, owner: who.publicKey, lpPortfolio: LP, shares: sh });
  await expectFail("R0.cannot-redeem-more-than-held", [reqIx(carol, carolSh + 1n)], [carol], LERR.noShares, "carol requests one share more than she owns");
  await expectFail("R0.not-the-holder", [ltv.requestRedeem(LP_ID, { cfg: CFG, holder: (holders.get(carol.publicKey.toBase58()) as any).kp.publicKey, owner: eve.publicKey, lpPortfolio: LP, shares: 1n })], [eve], LERR.unauthorized, "eve signs a request on carol's share account");
  let reqSlot0 = 0n;
  { const sv = await snap(); await send([reqIx(carol, carolSh)], [carol]); const h = await shareOf(carol); reqSlot0 = h.reqSlot;
    const want = payoutOf(carolSh, sv.v, sv.C, sv.s);
    check("R1.request-locks-shares", h.shares === 0n && h.reqShares === carolSh && h.reqValue === want && want === 500n * U, `carol locks ${carolSh} shares: reqValue ${usd(h.reqValue)} = ⌊sh·min(V,C)/S⌋ (model ${usd(want)}) at slot ${h.reqSlot}`); }
  await expectFail("R2.second-request-while-pending", [reqIx(carol, 1n)], [carol], LERR.pendingRequest, "carol already has a pending request (and no free shares left)");
  { // cancel + re-request round trip for bob (small piece) to prove locking / unlocking
    const b0 = (await shareOf(bob)).shares; await send([reqIx(bob, 1000n * U)], [bob]);
    const h1 = await shareOf(bob); await expectFail("R3.pending-blocks-second-request", [reqIx(bob, 1n)], [bob], LERR.pendingRequest, "bob has a pending request");
    await send([ltv.cancelRedeem(LP_ID, { cfg: CFG, holder: (holders.get(bob.publicKey.toBase58()) as any).kp.publicKey, owner: bob.publicKey })], [bob]);
    const h2 = await shareOf(bob);
    check("R3.cancel-unlocks", h1.reqShares === 1000n * U && h1.shares === b0 - 1000n * U && h2.shares === b0 && h2.reqShares === 0n && h2.reqValue === 0n, `request locked ${h1.reqShares}, cancel restored bob's ${h2.shares} free shares`); }
  { const early = ltv.execRedeem(LP_ID, { ...out(carolTok), holder: (holders.get(carol.publicKey.toBase58()) as any).kp.publicKey, owner: carol.publicKey });
    await expectFail("R4.exec-before-cooldown-refused", [early], [carol], LERR.cooldown, "ExecRedeem right after the request (cooldown 150 slots)"); }

  // ---------------- W: the waterfall under loss. dave goes long 30 units against the RC LP; the oracle pushes the price up 1% at a time.
  const daveP = await newAcct(P, PORTFOLIO_SIZE);
  await send([daveP.ix, initPortfolio(P, { dex: DEX, portfolio: daveP.kp.publicKey, owner: dave.publicKey }), depositCollateral(P, V, { portfolio: daveP.kp.publicKey, depositor: dave.publicKey, sourceToken: daveTok, amount: 2_000n * U })], [daveP.kp, dave]);
  const DAVE = daveP.kp.publicKey;
  const tr = (buys: boolean, qty: bigint) => rc.trade(RP, { cfg: RCCFG, percolator: P, dex: DEX, market: MKT, lpPortfolio: LP, rcPda: RCPDA, takerPortfolio: DAVE, takerOwner: dave.publicKey, takerBuys: buys, qty });
  const sBefore = await snap();
  await expectLand("W0.dave-long-30-against-the-lp", [tr(true, 30n * U)], [dave], "dave buys 30 units ($3,000) from the RC LP (RC capacity N = 3·V/P = 93 units)");
  const sT = await snap();
  // prices move only through the FeedRelay: the mock Pyth source jumps, the relay's Toly EWMA (50%) and Core's 150 bps clamp walk the mark
  { const n = await moveTo(M1, 108_300_000n); check("W0b.price-via-feedrelay-twap", parseMarket(await acct(MKT)).markPrice === 108_300_000n && n > 3, `source 100.00 -> 108.30: the mark followed through ${n} relay Cranks (EWMA + clamp), never a direct oracle write`); }
  { const m = parseMarket(await acct(MKT)); const sv = await snap(); // not yet refreshed: the LP's loss is not in V
    check("W1.loss-not-booked-until-refresh", sv.v === sT.v && m.markPrice > 100_000_000n, `mark ${usd(m.markPrice)}; V is ${usd(sv.v)} until a Core RefreshLeg settles the LP leg (the LTV demands a fresh LP before it prices shares)`); }
  // stale refusal then fresh success on a deposit
  { const d = await depSr(bob, bobTok, 10n * U); await expectFail("W2.stale-lp-refused-for-deposits", d.ixs, d.signers, 122, "bob deposits while the LP leg was not refreshed this slot: Core's stalePortfolioLeg through the LTV (no share is priced on a stale V)"); }
  await send([refreshLp()], []);
  {
    const sv = await snap(); const m = parseMarket(await acct(MKT));
    check("W3.junior-first", sv.sr === 1500n * U + 1000n * U && sv.C === 2500n * U && sv.jr < sBefore.jr && sv.jr > 0n && sv.v < sT.v,
      `mark ${usd(m.markPrice)} (+${((m.markPrice - 100_000_000n) * 100n) / 100_000_000n}%): V ${usd(sv.v)} -> junior ${usd(sv.jr)} (was ${usd(sBefore.jr)}), senior value ${usd(sv.sr)} = C ${usd(sv.C)} UNCHANGED: the creator absorbed the whole loss`);
    const per = (sh: bigint) => payoutOf(sh, sv.v, sv.C, sv.s);
    check("W3b.senior-nav-unchanged", per(1000n * U) === 1000n * U && per(sv.s) === sv.C, `1,000 senior shares redeem for ${usd(per(1000n * U))} (model ⌊sh·min(V,C)/S⌋): NAV/share still 1.000000`);
  }
  { // the PROGRAM prices a redemption at the senior value (par) while the junior is still absorbing: lock a small tranche, compare, cancel
    const sv = await snap(); const sh = 100n * U; const bobHolder = (holders.get(bob.publicKey.toBase58()) as any).kp.publicKey;
    await send([reqIx(bob, sh)], [bob]); const h = await shareOf(bob);
    check("W3c.program-prices-seniors-at-par-under-junior-loss", h.reqValue === payoutOf(sh, sv.v, sv.C, sv.s) && h.reqValue === sh && sv.jr > 0n,
      `bob locks ${sh} shares while the junior (${usd(sv.jr)}) is still absorbing: the program fixes reqValue ${h.reqValue} = par (model ${payoutOf(sh, sv.v, sv.C, sv.s)})`);
    await send([ltv.cancelRedeem(LP_ID, { cfg: CFG, holder: bobHolder, owner: bob.publicKey })], [bob]);
  }
  await moveTo(M1, 124_500_000n); await send([refreshLp()], []);
  {
    const sv = await snap(); const m = parseMarket(await acct(MKT));
    check("W4.loss-exceeds-junior", sv.v < sv.C && sv.jr === 0n && sv.sr === sv.v, `mark ${usd(m.markPrice)}: V ${usd(sv.v)} < C ${usd(sv.C)}: junior ${usd(sv.jr)} (wiped), senior value ${usd(sv.sr)} = V: the seniors now take the excess`);
    const dd = await depSr(bob, bobTok, 10n * U, { pre: [refreshLp()] });
    await expectFail("W5.impaired-no-senior-deposits", dd.ixs, dd.signers, LERR.impaired, "V < C: a senior deposit would buy shares at the old claim");
    const jw = ltv.withdrawJunior(LP_ID, { ...out(creatorTok), juniorOwner: creator.publicKey, amount: 1n });
    await expectFail("W6.no-junior-withdraw-when-wiped", [refreshLp(), jw], [creator], LERR.juniorCover, "junior value is 0: even 1 atom is refused");
  }
  await conservation("W7.conservation-after-loss");

  const exec = (who: Keypair, tok: PublicKey) => ltv.execRedeem(LP_ID, { ...out(tok), holder: (holders.get(who.publicKey.toBase58()) as any).kp.publicKey, owner: who.publicKey });
  const waitFor = async (slot: bigint) => { while ((await slotNow()) <= slot) await new Promise((r) => setTimeout(r, 300)); };
  // carol's cooldown ends first. LP is still OPEN (dave long, LP short 30): her payout is fine with the RC lock, and the worse-of rule pays today's (lower) value
  await waitFor((await shareOf(carol)).reqSlot + 150n);
  await expectFail("R6.exec-wrong-owner-token", [refreshLp(), exec(carol, eveTok)], [carol], LERR.badToken, "payout to eve's token account (the holder's own account is required)");
  {
    await send([refreshLp()], []);
    const sv = await snap(); const h = await shareOf(carol); const tok0 = await tokBal(carolTok), cap0 = (await lpf()).capital;
    const now = payoutOf(h.reqShares, sv.v, sv.C, sv.s), want = h.reqValue < now ? h.reqValue : now, claimRed = claimOf(h.reqShares, sv.C, sv.s);
    await send([refreshLp(), exec(carol, carolTok)], [carol]);
    const s1 = await snap(), h1 = await shareOf(carol), paid = (await tokBal(carolTok)) - tok0;
    check("R7.exec-pays-worse-of", paid === want && want === now && now < h.reqValue, `carol requested at ${usd(h.reqValue)} (pre-loss); now ${usd(now)}: paid ${usd(paid)} = min(request, now) (model ${usd(want)}), LP still open`);
    check("R7b.books", s1.C === sv.C - claimRed && s1.s === sv.s - h.reqShares && h1.reqShares === 0n && h1.reqValue === 0n && cap0 - (await lpf()).capital === paid,
      `C ${usd(sv.C)} -> ${usd(s1.C)} (retired ⌊sh·C/S⌋ = ${usd(claimRed)}), S ${sv.s} -> ${s1.s}, LP capital -${usd(paid)} = payout`);
    check("R7c.remaining-nav-not-diluted", s1.sr * sv.s >= sv.sr * s1.s, `senior value per share before ${sv.sr}/${sv.s}, after ${s1.sr}/${s1.s} (cross-multiplied ≥; theorem redeem_nav_nondecreasing)`);
  }
  await conservation("R8.conservation-after-redeem");
  await expectFail("R9.request-gone-after-exec", [refreshLp(), exec(carol, carolTok)], [carol], LERR.noRequest, "ExecRedeem again: nothing pending");
  // bob queues a PARTIAL redemption while IMPAIRED (his reqValue is the low value); sized so that Core's own margin check passes but the RC's
  // OI lock (N = 3·C_after/P >= max(open interest)) does not
  const bobSh = (await shareOf(bob)).shares;
  let bobReqSh = 0n;
  {
    await send([refreshLp()], []); const sv = await snap(); const f = await lpf(); const m = parseMarket(await acct(MKT));
    const mx = 30n * U; const lockC = (mx * m.markPrice + 3n * U - 1n) / (3n * U); // smallest C with N(C) >= 30 units
    const X = lockC - 15n * U; // capital left after the payout: above Core's IM requirement, below the RC's OI lock
    check("R5.sizing", X > f.totalIm + U && sv.v > X, `LP V ${usd(sv.v)}, Core IM of the open LP leg ${usd(f.totalIm)}, RC lock needs C ≥ ${usd(lockC)}: leave ${usd(X)}`);
    bobReqSh = ((sv.v - X) * sv.s) / sv.sr;
    await send([reqIx(bob, bobReqSh)], [bob]); const h = await shareOf(bob);
    check("R5.request-while-impaired", h.reqValue === payoutOf(bobReqSh, sv.v, sv.C, sv.s) && h.reqValue < bobReqSh, `bob locks ${bobReqSh} of his ${bobSh} shares at the IMPAIRED value ${usd(h.reqValue)} (< par ${usd(bobReqSh)}); shares after the request ${h.shares}`);
  }
  await waitFor((await shareOf(bob)).reqSlot + 150n);
  if (!LANE) {
    await expectFail("R10.oi-lock-through-the-rc", [refreshLp(), exec(bob, bobTok)], [bob], 1029, "bob's payout passes Core's margin check but would leave N = 3·C_after/P below the open interest the LP backs: the RC OI lock (1029) bubbles up and his request stays");
  } else {
    // RC-LTV-1 exit lane (v5): a senior exit is gated only by Core's own withdraw rule, so bob's exit lands over the RC OI lock
    await send([refreshLp()], []);
    const sv = await snap(); const h = await shareOf(bob); const tok0 = await tokBal(bobTok);
    const now = payoutOf(h.reqShares, sv.v, sv.C, sv.s), want = h.reqValue < now ? h.reqValue : now;
    let r = "LANDED"; try { await send([refreshLp(), exec(bob, bobTok)], [bob]); } catch (e: any) { r = String(e?.message ?? e).slice(0, 160); } const paid = (await tokBal(bobTok)) - tok0;
    check("R10.lane-senior-exit-over-the-oi-lock-lands", r === "LANDED" && paid === want && want > 0n, `bob's payout passes Core's margin check and leaves N = 3·C_after/P below the open interest: on the exit lane (gate 1) the RC skips its OI lock: ${r}, paid ${usd(paid)} = min(request ${usd(h.reqValue)}, now ${usd(now)}) (model ${usd(want)})`);
    // re-queue a smaller partial while still impaired, so R12 (worse-of uses the request value) has a low request to test
    const sv2 = await snap(); const sh = (await shareOf(bob)).shares; const q = sh / 4n;
    await send([reqIx(bob, q)], [bob]); const h2 = await shareOf(bob);
    check("R10b.re-request-while-impaired", sv2.v < sv2.C && h2.reqValue === payoutOf(q, sv2.v, sv2.C, sv2.s) && h2.reqValue < q, `V ${usd(sv2.v)} < C ${usd(sv2.C)}: bob locks ${q} shares at ${usd(h2.reqValue)} (< par)`);
    await waitFor(h2.reqSlot + 150n);
  }
  // dave closes (reducing is never gated) -> LP flat
  await send([refreshLp(), refreshLeg(P, { dex: DEX, market: MKT, portfolio: DAVE }), tr(false, 30n * U)], [dave]);
  { const f = await lpf(); check("R11.lp-flat-after-close", f.legs.every((l) => l.sideName === "flat"), `dave closed: LP legs ${f.legs.map((l) => l.sideName).join(",") || "none"}`); }
  // junior tops up above the claim: bob's earlier (low) request value now binds
  { await fresh(); const s0 = await snap(); const need = s0.C > s0.v ? s0.C - s0.v + 900n * U : 900n * U; await send([depJr(need)], [creator]); await fresh(); const s1 = await snap();
    check("J2.topup-restores-and-adds-junior", s1.v >= s1.C && s1.sr === s1.C && s1.jr >= 900n * U, `creator tops up ${usd(need)}: V ${usd(s1.v)} ≥ C ${usd(s1.C)}, junior ${usd(s1.jr)}, senior whole again`); }
  {
    await fresh();
    const sv = await snap(); const h = await shareOf(bob); const tok0 = await tokBal(bobTok);
    const now = payoutOf(h.reqShares, sv.v, sv.C, sv.s), want = h.reqValue < now ? h.reqValue : now;
    await send([...(await rl()), exec(bob, bobTok)], [bob]); const paid = (await tokBal(bobTok)) - tok0;
    check("R12.worse-of-uses-request-value", paid === want && h.reqValue < now, `bob requested while impaired (${usd(h.reqValue)}); the vault is whole now (${usd(now)} at par): paid ${usd(paid)} = min (model ${usd(want)})`);
  }
  // a fresh deposit after redemptions: shares priced ⌊x·S/C⌋ with S != C (rounding favours the vault)
  { const s0 = await snap(); const x = 333n * U + 7n; const d = await depSr(bob, bobTok, x, { pre: await rl() }); await send(d.ixs, d.signers); const s1 = await snap();
    const want = depShares(x, s0.s, s0.C);
    check("S6.deposit-after-redemptions", s1.s - s0.s === want && s1.C === s0.C + x && s0.s === s0.C, `S ${s0.s} = C ${s0.C} (shares are par claim: theorems deposit_par / redeem_par): bob +${x} mints ⌊x·S/C⌋ = ${want} (chain ${s1.s - s0.s}); claim/share did not fall: ${s1.C}*${s0.s} ≥ ${s0.C}*${s1.s} is ${s1.C * s0.s >= s0.C * s1.s}`); }

  // ---------------- J: junior withdrawals (floor, minimum, ownership, destination)
  { await fresh(); const s0 = await snap(); const j = s0.jr, need = juniorNeed(s0.C, s0.s, 2000n, (await lpf()).totalIm);
    const pre = await rl();
    const jw = (a: bigint, who = creator, tok = creatorTok) => [...pre, ltv.withdrawJunior(LP_ID, { ...out(tok), juniorOwner: who.publicKey, amount: a })];
    await expectFail("J3.not-the-junior-owner", jw(1n * U, eve, eveTok), [eve], LERR.unauthorized, "eve signs a junior withdrawal");
    await expectFail("J3.more-than-the-junior", jw(j + 1n), [creator], LERR.juniorCover, `withdraw junior + 1 atom (junior ${usd(j)})`);
    await expectFail("J3.breaks-the-floor", jw(j - need + 1n), [creator], LERR.juniorCover, `leaving ${usd(need - 1n)} < ⌈20%·live C⌉ = ${usd(need)}`);
    await expectFail("J3.min-junior-residual", jw(j - 500n * U + 1n), [creator], LERR.minJunior, `leaving ${usd(500n * U - 1n)}: above the floor ${usd(need)} but below the $500 junior minimum (and not zero)`);
    await expectFail("J3.wrong-destination", jw(1n * U, creator, eveTok), [creator], LERR.badToken, "destination token account belongs to eve");
    const tok0 = await tokBal(creatorTok), cap0 = (await lpf()).capital; const a = j - 500n * U;
    await expectLand("J4.withdraw-down-to-the-minimum", jw(a), [creator], `creator withdraws ${usd(a)} leaving the $500 minimum (floor ${usd(need)})`);
    const s1 = await snap(); check("J4b.books", (await tokBal(creatorTok)) - tok0 === a && cap0 - (await lpf()).capital === a && s1.jr === 500n * U && s1.sr === s0.sr && s1.c.juniorNet === (s0.c.juniorNet > a ? s0.c.juniorNet - a : 0n),
      `paid ${usd(a)}; junior ${usd(s0.jr)} -> ${usd(s1.jr)}, senior value ${usd(s1.sr)} unchanged, juniorNet ${usd(s1.c.juniorNet)}`);
  }
  await conservation("J5.conservation-after-junior-withdraw");

  // ---------------- B: a long-tail vault closed to outside money (RC27-3): only the junior owner holds shares
  {
    const B = await mkVault(M2, { allowOutside: false });
    const coreB = { percolator: P, dex: DEX, lpPortfolio: B.rc.lp, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID };
    const jr = ltv.depositJunior(LP_ID, { ...coreB, cfg: B.cfg, juniorOwner: creator.publicKey, tok: creatorTok, amount: 500n * U });
    await send([jr], [creator]);
    const hb = await newAcct(LP_ID, SHARE_SIZE);
    await expectFail("O1.outsider-refused", [hb.ix, ltv.depositSenior(LP_ID, { ...coreB, cfg: B.cfg, holder: hb.kp.publicKey, holderSigns: true, depositor: eve.publicKey, depositorTok: eveTok, amount: 1000n * U, market: MKT2 })], [eve, hb.kp], LERR.outsideClosed, "eve deposits senior into a vault with allowOutside = 0");
    const hc = await newAcct(LP_ID, SHARE_SIZE);
    await expectLand("O2.junior-owner-may-hold-senior", [hc.ix, ltv.depositSenior(LP_ID, { ...coreB, cfg: B.cfg, holder: hc.kp.publicKey, holderSigns: true, depositor: creator.publicKey, depositorTok: creatorTok, amount: 1000n * U, market: MKT2 })], [creator, hc.kp], "the creator (junior owner) deposits $1000 senior into the closed vault");
    const cB = parseLtvCfg(await acct(B.cfg)); check("O2b.closed-vault-books", cB.allowOutside === 0 && cB.seniorClaim === 1000n * U && cB.shares === 1000n * U, `closed vault: allowOutside ${cB.allowOutside}, C ${usd(cB.seniorClaim)}, S ${cB.shares}`);
  }

  // ---------------- invariants + conservation
  {
    const c = await cfgNow(); const sb = await shareOf(bob), sc = await shareOf(carol);
    const sum = sb.shares + sb.reqShares + sc.shares + sc.reqShares + DEAD_SHARES;
    check("Z0.share-books-balance", sum === c.shares, `Σ holder shares + pending + 1,000 dead = ${sum} == S ${c.shares}`);
    check("Z1.lp-owned-by-rc-only", (await lpf()).owner.equals(RCPDA) && c.cumSeniorPaid > 0n, `LP owner still the RC PDA; senior paid out ${usd(c.cumSeniorPaid)} via redemptions only, junior ${usd(c.cumJuniorPaid)}`);
  }
  await conservation("Z.conservation-end");

  const failed = rows.filter((x) => !x.ok).length;
  const res = { risk: RP.toBase58(), ltv: LP_ID.toBase58(), cfg: CFG.toBase58(), lp: LP.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nLTV E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
